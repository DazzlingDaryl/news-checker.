"""
app.py  -  News Checker web app (Flask + installable PWA)

Paste a headline, claim or short snippet and tap "Check Headline". The app
searches free RSS feeds (BBC News, The Guardian, Sky News, GB News,
The Independent, The Telegraph, Al Jazeera, NPR) plus Google News search
results for Reuters, AP News, BBC and The Guardian. It then shows how widely
trusted outlets are reporting the story.

IMPORTANT: this checks whether a story is being REPORTED by trusted outlets.
It cannot prove that something is true or false.

Run locally:   py -m pip install -r requirements.txt   then   py app.py
On Render:     build  pip install -r requirements.txt   start  gunicorn app:app
"""

import os
import re
import time
import html
import calendar
import datetime
import difflib
import functools
import hashlib
import ipaddress
import threading
import xml.etree.ElementTree as ET
from collections import Counter
from urllib.parse import quote, quote_plus
from concurrent.futures import ThreadPoolExecutor

import requests
import feedparser
from flask import Flask, jsonify, render_template, request, send_from_directory
try:
    from google import genai
    # Gemini's terms only allow apps used in the UK/EEA/Switzerland on the PAID tier,
    # so the AI summary stays off until billing is on and GEMINI_PAID=true is set on Render.
    _gemini_paid = os.environ.get("GEMINI_PAID", "").strip().lower() in ("1", "true", "yes")
    gemini_client = (genai.Client(api_key=os.environ.get("GEMINI_API_KEY"))
                     if os.environ.get("GEMINI_API_KEY") and _gemini_paid else None)
except Exception:
   gemini_client = None
def ask_gemini(claim, matches):

        
    """Ask Gemini for a short, neutral summary of the claim and matched headlines."""
    if not gemini_client:
        return None

    try:
        headlines = "\n".join(f"- {a.get('reputable') or a['outlet']}: {a['title']}" for a in matches[:6])
        prompt = (
            f"A user wants to check this news headline or claim:\n\"{claim}\"\n\n"
            f"Related headlines found from news outlets:\n{headlines or 'None found.'}\n\n"
            "In 2-3 short, neutral sentences, summarise whether the claim looks supported, "
            "partially supported, or unverified based on these headlines, and note any clickbait tone."
        )
        resp = gemini_client.models.generate_content(
            model="gemini-2.5-flash",
            contents=prompt,
        )
        return resp.text.strip()
    except Exception:
        return None  

def safe_error(err):
    """Describe an error WITHOUT any URL, so logs never contain visitors' IP
    addresses, locations or search words."""
    resp = getattr(err, "response", None)
    if resp is not None and getattr(resp, "status_code", None):
        return f"HTTP {resp.status_code}"
    return type(err).__name__


def safe_url(url):
    """A URL without its query string (which can hold search words or coordinates)."""
    return url.split("?", 1)[0]


UTC = datetime.timezone.utc
OLDEST = datetime.datetime.min.replace(tzinfo=UTC)

# ---------------------------------------------------------------------------
# Settings
# ---------------------------------------------------------------------------

TIMEOUT = 8             # seconds to wait for each website (kept short so pages load quickly)
CACHE_MINUTES = 10      # re-use downloaded feeds for this long
STRONG_MATCH = 0.60     # share of key words an article must contain for a strong match
WEAK_MATCH = 0.40       # share needed for a partial match
FUZZY_CUTOFF = 0.85     # how similar two words must be to count as a typo match (0-1)
MIN_KEYWORD_HITS = 2    # an article must share at least this many key words to be shown
MAX_RESULTS_SHOWN = 10
TOP_HEADLINES = 12      # how many headlines to show in "Today's Top Headlines"

# A normal browser identity, so sites like The Guardian don't stall or block us
HEADERS = {
    "User-Agent": ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
                   "(KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36"),
    "Accept": "application/rss+xml, application/xml;q=0.9, text/xml;q=0.8, */*;q=0.5",
    "Accept-Language": "en-GB,en;q=0.9",
}

# Free RSS feeds read directly from each outlet
DIRECT_FEEDS = {
    "BBC News": [
        "https://feeds.bbci.co.uk/news/rss.xml",
        "https://feeds.bbci.co.uk/news/uk/rss.xml",
        "https://feeds.bbci.co.uk/news/world/rss.xml",
        "https://feeds.bbci.co.uk/news/politics/rss.xml",
        "https://feeds.bbci.co.uk/news/business/rss.xml",
        "https://feeds.bbci.co.uk/news/technology/rss.xml",
        "https://feeds.bbci.co.uk/news/science_and_environment/rss.xml",
        "https://feeds.bbci.co.uk/news/health/rss.xml",
        "https://feeds.bbci.co.uk/sport/rss.xml",
    ],
    "The Guardian": [
        "https://www.theguardian.com/uk-news/rss",
        "https://www.theguardian.com/world/rss",
        "https://www.theguardian.com/uk/business/rss",
        "https://www.theguardian.com/uk/technology/rss",
        "https://www.theguardian.com/politics/rss",
        "https://www.theguardian.com/uk/sport/rss",
    ],
    "Sky News": [
        "https://feeds.skynews.com/feeds/rss/home.xml",
        "https://feeds.skynews.com/feeds/rss/uk.xml",
        "https://feeds.skynews.com/feeds/rss/world.xml",
    ],
    "GB News": ["https://www.gbnews.com/feeds/news.rss"],
    "The Independent": ["https://www.independent.co.uk/news/uk/rss"],
    "The Telegraph": ["https://www.telegraph.co.uk/news/rss.xml"],
    "Al Jazeera": ["https://www.aljazeera.com/xml/rss/all.xml"],
    "NPR": ["https://feeds.npr.org/1001/rss.xml"],
}

# Reuters and AP don't offer public RSS feeds any more, so we reach them
# (and older BBC/Guardian stories) through free Google News search feeds.
GOOGLE_NEWS_SITES = ["reuters.com", "apnews.com", "bbc.co.uk", "theguardian.com", "telegraph.co.uk"]

# Some outlets block requests from cloud servers like Render's. When their own
# RSS feed refuses us, their stories still come through Google News search.
FALLBACK_SITES = {"The Guardian": "theguardian.com", "The Telegraph": "telegraph.co.uk"}

# A plain, honest identity to try if a site rejects the browser-style one
PLAIN_HEADERS = {"User-Agent": "UK-News-Checker/1.0 (+https://news-checker-lvvd.onrender.com)",
                 "Accept": "application/rss+xml, application/xml;q=0.9, */*;q=0.5"}

# Outlets on the trusted list. Matching is on the outlet name.
REPUTABLE_EXACT = {
    "bbc": "BBC News", "bbc news": "BBC News", "bbc sport": "BBC News",
    "reuters": "Reuters",
    "ap": "AP News", "ap news": "AP News", "associated press": "AP News",
    "the associated press": "AP News",
    "the guardian": "The Guardian", "guardian": "The Guardian",
    "sky news": "Sky News",
    "gb news": "GB News", "gbnews": "GB News",
    "al jazeera": "Al Jazeera", "al jazeera english": "Al Jazeera",
    "npr": "NPR",
    "financial times": "Financial Times", "ft": "Financial Times",
    "the independent": "The Independent", "independent": "The Independent",
    "the independent uk": "The Independent",
    "the times": "The Times", "the sunday times": "The Times",
    "the telegraph": "The Telegraph", "telegraph": "The Telegraph",
    "the economist": "The Economist",
    "bloomberg": "Bloomberg", "bloomberg.com": "Bloomberg",
    "cnn": "CNN", "nbc news": "NBC News", "abc news": "ABC News",
    "cbs news": "CBS News", "pbs": "PBS", "pbs newshour": "PBS",
    "the new york times": "The New York Times", "new york times": "The New York Times",
    "the washington post": "The Washington Post", "washington post": "The Washington Post",
    "the wall street journal": "The Wall Street Journal", "wsj": "The Wall Street Journal",
    "itv news": "ITV News", "channel 4 news": "Channel 4 News",
    "politico": "Politico", "politico europe": "Politico",
    "dw": "DW", "deutsche welle": "DW", "france 24": "France 24",
    "abc (australia)": "ABC Australia", "abc australia": "ABC Australia",
}

FACT_CHECKERS = [
    "full fact", "snopes", "politifact", "factcheck.org", "afp fact check",
    "reuters fact check", "bbc verify", "lead stories", "logically facts",
    "usa today fact check", "check your fact", "factcheck",
]

DEBUNK_WORDS = re.compile(
    r"\b(false|fake|hoax\w*|debunk\w*|misleading|no evidence|"
    r"not true|doctored|satire|satirical|fabricated|misinformation|disinformation)\b",
    re.I,
)

CLICKBAIT_PHRASES = [
    "you won't believe", "you wont believe", "will shock you", "shocking",
    "what happened next", "this is why", "the truth about", "they don't want you",
    "doctors hate", "one weird trick", "mind-blowing", "mind blowing",
    "jaw-dropping", "jaw dropping", "insane", "unbelievable", "must see",
    "must-see", "goes viral", "breaks the internet", "secret", "exposed",
    "miracle", "100%", "guaranteed", "share before", "before it's deleted",
    "before its deleted", "banned", "wake up",
]

STOPWORDS = set("""
a about above after again against all am an and any are as at be because been
before being below between both but by can could did do does doing down during
each few for from further had has have having he her here hers herself him
himself his how i if in into is it its itself just me more most my myself no nor
now of off on once only or other our ours out over own same she should so some
such than that the their theirs them themselves then there these they this those
through to too under until up very was we were what when where which while who
whom why will with would you your yours yourself says said say new news report
reports reported according also amid may might breaking latest live update
updates watch video exclusive just got gets get one two make makes made like
year years today yesterday week told tells people several many
""".split())

RATING_WELL = "WELL-DOCUMENTED"
RATING_PARTIAL = "PARTIALLY SUPPORTED"
RATING_UNVERIFIED = "UNVERIFIED OR LIKELY CLICKBAIT"

_feed_cache = {}            # url -> (time_fetched, list_of_entries)
_cache_lock = threading.Lock()


# ---------------------------------------------------------------------------
# Text helpers
# ---------------------------------------------------------------------------

def clean_text(text):
    """Remove HTML tags and entities from feed text."""
    text = re.sub(r"<[^>]+>", " ", text or "")
    text = html.unescape(text)
    return re.sub(r"\s+", " ", text).strip()


def tokenize(text):
    return re.findall(r"[A-Za-z0-9][A-Za-z0-9'\u2019\-]*", text or "")


def stem(word):
    """Very light word stemming so 'strikes' matches 'strike', etc."""
    w = word.lower().replace("\u2019", "'")
    if w.endswith("'s"):
        w = w[:-2]
    w = w.strip("'-")
    if len(w) > 4 and w.endswith("ies"):
        w = w[:-3] + "y"
    elif len(w) > 3 and w.endswith("s") and not w.endswith("ss"):
        w = w[:-1]
    return w


def extract_keywords(text, limit=12):
    """Pick the most informative words: names, numbers and longer words first."""
    found = {}
    for pos, tok in enumerate(tokenize(text)):
        low = tok.lower().replace("\u2019", "'")
        base = low[:-2] if low.endswith("'s") else low
        if base in STOPWORDS:
            continue
        if len(base) < 3 and not base.isdigit():
            continue
        s = stem(tok)
        if not s or s in found:
            continue
        score = len(base) / 10.0
        if tok[0].isupper():
            score += 2          # likely a name or place
        if any(ch.isdigit() for ch in tok):
            score += 2          # numbers are distinctive
        found[s] = (score, pos, tok.strip("'\u2019-"))
    ranked = sorted(found.items(), key=lambda kv: (-kv[1][0], kv[1][1]))
    return [(s, info[2]) for s, info in ranked[:limit]]


@functools.lru_cache(maxsize=200000)
def similar(a, b):
    """True if two words are close enough to be the same word with a typo."""
    return difflib.SequenceMatcher(None, a, b).ratio() >= FUZZY_CUTOFF


def word_matches(keyword, words):
    if keyword in words:
        return True
    # Fuzzy match only for longer words (short words and numbers must be exact)
    if len(keyword) < 5 or any(ch.isdigit() for ch in keyword):
        return False
    for w in words:
        if abs(len(w) - len(keyword)) <= 2 and w[:1] == keyword[:1] and similar(keyword, w):
            return True
    return False


def keyword_hits(keyword_stems, text):
    """How many of the key words appear in the text (allowing small typos)."""
    words = {stem(t) for t in tokenize(text)}
    return sum(1 for k in keyword_stems if word_matches(k, words))


def coverage(keyword_stems, text):
    if not keyword_stems:
        return 0.0
    return keyword_hits(keyword_stems, text) / len(keyword_stems)


def canonical_outlet(name):
    """Return a tidy outlet name if it is on the trusted list, else None."""
    n = re.sub(r"\s+", " ", (name or "").strip().lower())
    if n in REPUTABLE_EXACT:
        return REPUTABLE_EXACT[n]
    for key in ("bbc", "reuters", "al jazeera", "bloomberg", "associated press", "gb news"):
        if n.startswith(key):
            return REPUTABLE_EXACT.get(key, name)
    if n.startswith("the guardian"):
        return "The Guardian"
    return None


def is_fact_checker(name, title):
    n = (name or "").lower()
    if any(fc in n for fc in FACT_CHECKERS):
        return True
    return bool(re.search(r"\bfact[- ]?check", title or "", re.I))


def entry_date(entry):
    t = entry.get("published_parsed") or entry.get("updated_parsed")
    if not t:
        return None
    try:
        # Feeds give times in UTC; the browser converts them to the user's local time
        return datetime.datetime.fromtimestamp(calendar.timegm(t), tz=UTC)
    except Exception:
        return None


def title_key(title):
    return re.sub(r"\W+", "", (title or "").lower())[:80]


# ---------------------------------------------------------------------------
# Fetching (runs in a background thread, feeds downloaded in parallel)
# ---------------------------------------------------------------------------

def fetch_feed(url, force=False):
    """Download and parse one RSS feed. Returns a list of entries, or None on failure."""
    now = time.time()
    with _cache_lock:
        cached = _feed_cache.get(url)
    if cached and not force and now - cached[0] < CACHE_MINUTES * 60:
        return cached[1]
    entries = None
    for headers in (HEADERS, PLAIN_HEADERS):
        try:
            resp = requests.get(url, headers=headers, timeout=TIMEOUT)
            if resp.status_code in (401, 403, 406, 429) and headers is HEADERS:
                print(f"[feed] {safe_url(url)} refused with HTTP {resp.status_code}; retrying with plain identity", flush=True)
                continue
            resp.raise_for_status()
            entries = feedparser.parse(resp.content).entries
        except Exception as err:
            print(f"[feed] {safe_url(url)} failed: {safe_error(err)}", flush=True)
        break
    if entries is not None:
        with _cache_lock:
            _feed_cache[url] = (now, entries)
    return entries


def gather_direct_feeds(pool, status):
    """Read the outlets' own RSS feeds (recent stories only)."""
    jobs = [(outlet, pool.submit(fetch_feed, url))
            for outlet, urls in DIRECT_FEEDS.items() for url in urls]
    articles = []
    for outlet, job in jobs:
        entries = job.result()
        status.setdefault(outlet, False)
        if entries is None:
            continue
        status[outlet] = True
        for e in entries:
            articles.append({
                "outlet": outlet,
                "title": clean_text(e.get("title", "")),
                "summary": clean_text(e.get("summary", "")),
                "link": e.get("link", ""),
                "date": entry_date(e),
            })
    return articles


def google_news(query):
    url = ("https://news.google.com/rss/search?q=" + quote_plus(query)
           + "&hl=en-GB&gl=GB&ceid=GB:en")
    entries = fetch_feed(url)
    if entries is None:
        return None
    results = []
    for e in entries:
        src = e.get("source", {})
        outlet = src.get("title", "") if hasattr(src, "get") else ""
        title = clean_text(e.get("title", ""))
        # Google adds " - Outlet Name" to the end of each title
        if outlet and title.endswith(" - " + outlet):
            title = title[: -(len(outlet) + 3)]
        results.append({
            "outlet": outlet or "Unknown",
            "title": title,
            "summary": "",
            "link": e.get("link", ""),
            "date": entry_date(e),
        })
    return results


def gather_google(pool, keywords, status, site_ok=None):
    """Search Google News generally, per trusted site, and for fact-checks."""
    words = [orig for _, orig in keywords]
    query = " ".join(words[:6])
    short_query = " ".join(words[:4])

    general_job = pool.submit(google_news, query)
    site_jobs = [pool.submit(google_news, short_query + " site:" + s) for s in GOOGLE_NEWS_SITES]
    fc_job = pool.submit(google_news, short_query + " fact check")

    articles, worked = [], False
    general = general_job.result()
    if general is not None:
        worked = True
        if len(general) < 3 and len(words) > 4:
            more = google_news(short_query)
            if more:
                general += more
        articles += general
    for site, job in zip(GOOGLE_NEWS_SITES, site_jobs):
        res = job.result()
        if res is not None:
            worked = True
            articles += res
            if site_ok is not None:
                site_ok[site] = True
    factchecks = fc_job.result()
    if factchecks is not None:
        worked = True
    status["Google News search (Reuters, AP & others)"] = worked
    return articles, factchecks or []


# Feeds used for "Today's Top Headlines" (each outlet's main front-page feed)
HEADLINE_FEEDS = {
    "BBC News": "https://feeds.bbci.co.uk/news/rss.xml",
    "Sky News": "https://feeds.skynews.com/feeds/rss/home.xml",
    "GB News": "https://www.gbnews.com/feeds/news.rss",
    "The Independent": "https://www.independent.co.uk/news/uk/rss",
    "The Guardian": "https://www.theguardian.com/uk-news/rss",
    "The Telegraph": "https://www.telegraph.co.uk/news/rss.xml",
}


def top_headlines(force=False, limit=TOP_HEADLINES):
    """Latest headlines, mixed fairly across outlets, newest first."""
    with ThreadPoolExecutor(max_workers=len(HEADLINE_FEEDS)) as pool:
        jobs = {o: pool.submit(fetch_feed, u, force) for o, u in HEADLINE_FEEDS.items()}
        per_outlet = {}
        for outlet, job in jobs.items():
            entries = job.result()
            if entries is None and outlet in FALLBACK_SITES:
                # Feed refused: take the outlet's latest stories from Google News instead
                found = google_news(f"site:{FALLBACK_SITES[outlet]} when:1d") or []
                items = [dict(a, outlet=outlet) for a in found if len(a["title"]) >= 15]
                items.sort(key=lambda a: a["date"] or OLDEST, reverse=True)
                if items:
                    per_outlet[outlet] = items
                continue
            entries = entries or []
            items = []
            for e in entries:
                title = clean_text(e.get("title", ""))
                if len(title) < 15:
                    continue
                items.append({"outlet": outlet, "title": title,
                              "link": e.get("link", ""), "date": entry_date(e)})
            items.sort(key=lambda a: a["date"] or OLDEST, reverse=True)
            if items:
                per_outlet[outlet] = items
    # Take turns from each outlet so one site doesn't fill the whole list
    picked, seen, i = [], set(), 0
    while len(picked) < limit and any(i < len(v) for v in per_outlet.values()):
        for items in per_outlet.values():
            if i < len(items) and len(picked) < limit:
                key = title_key(items[i]["title"])
                if key not in seen:
                    seen.add(key)
                    picked.append(items[i])
        i += 1
    picked.sort(key=lambda a: a["date"] or OLDEST, reverse=True)
    return picked


# ---------------------------------------------------------------------------
# Checking
# ---------------------------------------------------------------------------

def clickbait_signals(claim):
    reasons = []
    low = claim.lower()
    hits = [p for p in CLICKBAIT_PHRASES if p in low]
    if hits:
        reasons.append("uses sensational wording (" + ", ".join(f'"{h}"' for h in hits[:3]) + ")")
    words = re.findall(r"[A-Za-z]{3,}", claim)
    if words:
        caps = sum(1 for w in words if w.isupper())
        if caps / len(words) > 0.3 and caps >= 3:
            reasons.append("has lots of words in CAPITALS")
    if claim.count("!") >= 2:
        reasons.append("has multiple exclamation marks")
    return reasons


# YouTube's own "Upload date: This week" search filter, so the video buttons
# show current coverage rather than old clips on a similar topic
YOUTUBE_THIS_WEEK = "EgIIAw%3D%3D"


def video_links(keywords, claim):
    """YouTube search links for the headline's key words, plus each outlet's name."""
    low = claim.lower()
    words = list(keywords[:5])
    words.sort(key=lambda w: low.find(w.lower()) if w.lower() in low else 9999)
    terms = " ".join(words)
    links = {}
    for label, outlet in (("All YouTube", ""), ("BBC News", "BBC News"),
                          ("GB News", "GB News"), ("Sky News", "Sky News")):
        q = (terms + " " + outlet).strip()
        links[label] = ("https://www.youtube.com/results?search_query=" + quote(q)
                        + "&sp=" + YOUTUBE_THIS_WEEK)
    return links


def analyse(claim):
    """Run the full check. Returns a dict that the web page displays."""
    keywords = extract_keywords(claim)
    if not keywords:
        return {"error": "I couldn't find enough meaningful words in that. "
                         "Try pasting the full headline."}
    kw_stems = [s for s, _ in keywords]
    min_hits = min(MIN_KEYWORD_HITS, len(kw_stems))

    status = {}
    with ThreadPoolExecutor(max_workers=2) as outer, \
            ThreadPoolExecutor(max_workers=24) as pool:
        direct_job = outer.submit(gather_direct_feeds, pool, status)
        site_ok = {}
        google_job = outer.submit(gather_google, pool, keywords, status, site_ok)
        articles = direct_job.result()
        g_articles, factcheck_raw = google_job.result()
    # An outlet whose own feed refused us still counts as searched if
    # Google News search of its website worked
    for outlet, site in FALLBACK_SITES.items():
        if not status.get(outlet) and site_ok.get(site):
            status[outlet] = True
    articles += g_articles

    if not any(status.values()):
        return {"error": "Couldn't reach any news sources. "
                         "Check your internet connection and try again."}

    # Score every article and remove duplicates
    seen, matches = set(), []
    for a in articles:
        key = (canonical_outlet(a["outlet"]) or a["outlet"].lower()) + "|" + title_key(a["title"])
        if key.endswith("|") or key in seen:
            continue
        title_cov = coverage(kw_stems, a["title"])
        full_cov = coverage(kw_stems, a["title"] + " " + a["summary"])
        score = max(title_cov, full_cov * 0.85)
        if score < WEAK_MATCH:
            continue
        # Must share at least 2 key words (or all of them, if there's only 1)
        if keyword_hits(kw_stems, a["title"] + " " + a["summary"]) < min_hits:
            continue
        seen.add(key)
        a["score"] = score
        a["reputable"] = canonical_outlet(a["outlet"])
        a["factcheck"] = is_fact_checker(a["outlet"], a["title"])
        matches.append(a)

    # Fact-check articles (shown separately, not counted as support)
    fact_checks, fc_seen = [], set()
    for a in factcheck_raw:
        if not is_fact_checker(a["outlet"], a["title"]):
            continue
        if coverage(kw_stems, a["title"]) < 0.3:
            continue
        key = title_key(a["title"])
        if key in fc_seen:
            continue
        fc_seen.add(key)
        fact_checks.append(a)
    for a in matches:
        if a["factcheck"] and title_key(a["title"]) not in fc_seen:
            fc_seen.add(title_key(a["title"]))
            fact_checks.append(a)

    support = [a for a in matches if not a["factcheck"]]
    strong_rep = {a["reputable"] for a in support if a["reputable"] and a["score"] >= STRONG_MATCH}
    weak_rep = {a["reputable"] for a in support if a["reputable"]}
    strong_other = {a["outlet"] for a in support if not a["reputable"] and a["score"] >= STRONG_MATCH}
    debunking = [a for a in matches + fact_checks if DEBUNK_WORDS.search(a["title"])]
    bait = clickbait_signals(claim)

    # Decide the rating
    if len(strong_rep) >= 3:
        rating = RATING_WELL
    elif strong_rep or len(weak_rep) >= 2 or len(strong_other) >= 3:
        rating = RATING_PARTIAL
    else:
        rating = RATING_UNVERIFIED

    # Explain why
    reasons = []
    if strong_rep:
        reasons.append(f"{len(strong_rep)} trusted outlet(s) closely match it: "
                       + ", ".join(sorted(strong_rep)) + ".")
    elif weak_rep:
        reasons.append("Trusted outlets have related stories (" + ", ".join(sorted(weak_rep))
                       + "), but none match the wording closely, so details may differ.")
    else:
        reasons.append("None of the trusted outlets checked appear to be reporting this.")
    if strong_other and not strong_rep:
        reasons.append(f"{len(strong_other)} other outlet(s) carry similar headlines. "
                       "Check how reliable they are.")
    if debunking:
        reasons.append("WARNING: some results use words like 'false', 'fake' or 'hoax'. "
                       "The coverage may be DEBUNKING the claim. Read those links first.")
    if fact_checks:
        reasons.append("Fact-checkers have published articles that may be about this. "
                       "They're listed at the bottom of the results.")
    if bait:
        reasons.append("The text " + "; ".join(bait) + ", which is common in clickbait.")
    dated = [a["date"] for a in support if a["date"] and a["score"] >= STRONG_MATCH]
    if dated and max(dated) < datetime.datetime.now(UTC) - datetime.timedelta(days=60):
        reasons.append("The closest matches are more than two months old. "
                       "This may be an old story being reshared.")
    if rating == RATING_UNVERIFIED and not bait:
        reasons.append("It may be too new, too local, or worded differently from how outlets "
                       "reported it. Try a shorter or more neutral version of the headline.")

    # Trusted outlets we searched that had nothing matching
    searched = [o for o in DIRECT_FEEDS if status.get(o)]
    if status.get("Google News search (Reuters, AP & others)"):
        searched += ["Reuters", "AP News"]
    not_found = [o for o in searched if o not in weak_rep]

    shown = sorted(support, key=lambda a: (bool(a["reputable"]), a["score"],
                                           a["date"] or OLDEST), reverse=True)
    return {
        "keywords": [orig for _, orig in keywords],
        "rating": rating,
        "reasons": reasons,
        "matches": shown[:MAX_RESULTS_SHOWN],
        "fact_checks": fact_checks[:4],
        "failed": [name for name, ok in status.items() if not ok],
        "not_found": not_found,
        "claim": claim,
        "videos": video_links([orig for _, orig in keywords], claim),
    }



# ---------------------------------------------------------------------------
# Web app
# ---------------------------------------------------------------------------

app = Flask(__name__, static_folder="static", template_folder="templates")
STATIC_DIR = os.path.join(app.root_path, "static")

LABELS = {
    RATING_WELL: "Well-Documented",
    RATING_PARTIAL: "Partially Supported",
    RATING_UNVERIFIED: "Unverified / Likely Clickbait",
}
LEVELS = {RATING_WELL: "well", RATING_PARTIAL: "partial", RATING_UNVERIFIED: "unverified"}


def article_json(a, fact_check=False):
    if fact_check:
        strength = "Fact-check"
    elif a.get("score", 0) >= STRONG_MATCH:
        strength = "Strong match"
    else:
        strength = "Partial match"
    return {
        "outlet": a.get("reputable") or a["outlet"],
        "trusted": bool(a.get("reputable")) or fact_check,
        "title": a["title"],
        "link": a.get("link", ""),
        "date": a["date"].isoformat() if a.get("date") else None,
        "strength": strength,
    }


# Seasonal Christmas theme. Switches itself off at this time (midnight UK going
# into 2 January; UK time is UTC in winter) and the normal theme returns with no
# redeploy needed. Styling only: nothing here touches the manifest or the Play app.
CHRISTMAS_THEME_UNTIL = datetime.datetime(2027, 1, 1, 19, 0, tzinfo=UTC)   # ended early at Daryl's request


# Developer contact details (Google Play's News & Magazines policy requires a
# clearly labelled "Contact us" in the app and on the website). Change them here.
DEVELOPER_NAME = "Astra North Retail"
CONTACT_EMAIL = "northstargoodsretail@outlook.com"


@app.context_processor
def contact_details():
    return {"developer_name": DEVELOPER_NAME, "contact_email": CONTACT_EMAIL}


@app.route("/")
def index():
    xmas = datetime.datetime.now(UTC) < CHRISTMAS_THEME_UNTIL
    return render_template("index.html", xmas=xmas, xmas_until=CHRISTMAS_THEME_UNTIL.isoformat())


@app.route("/contact")
def contact():
    return render_template("contact.html")


# ---------------------------------------------------------------------------
# Trending Now
# Top UK search trends from Google Trends' free RSS feed. If Google blocks
# the request, fall back to the words that appear most in today's headlines.
# Each chip carries a full headline to check, because a bare trend word such
# as "cricket" is too vague to cross-check on its own.
# ---------------------------------------------------------------------------

TRENDS_URL = "https://trends.google.com/trending/rss?geo=GB"
TRENDS_NS = {"ht": "https://trends.google.com/trending/rss"}
TRENDING_COUNT = 8
TRENDING_CACHE_MINUTES = 20
FALLBACK_CACHE_MINUTES = 5          # retry Google sooner after a fallback
_trending = {"time": 0, "data": None, "ttl": 0}
_trending_lock = threading.Lock()


def _traffic(text):
    """Turn Google's '2K+' or '50,000+' into a number for sorting."""
    m = re.match(r"([\d.,]+)\s*([KM]?)", (text or "").replace(",", ""), re.I)
    if not m:
        return 0
    n = float(m.group(1))
    return int(n * {"K": 1_000, "M": 1_000_000}.get(m.group(2).upper(), 1))


def google_trends():
    """Top UK trends with their lead news headline, or None if Google refuses."""
    for headers in (HEADERS, PLAIN_HEADERS):
        try:
            resp = requests.get(TRENDS_URL, headers=headers, timeout=TIMEOUT)
            if resp.status_code in (401, 403, 406, 429) and headers is HEADERS:
                continue
            resp.raise_for_status()
            root = ET.fromstring(resp.content)
            break
        except Exception as err:
            print(f"[trending] Google Trends failed: {safe_error(err)}", flush=True)
            return None
    else:
        return None
    trends = []
    for pos, item in enumerate(root.iter("item")):
        term = clean_text(item.findtext("title", ""))
        if not term:
            continue
        news = item.find("ht:news_item", TRENDS_NS)
        headline = link = source = ""
        if news is not None:
            headline = clean_text(news.findtext("ht:news_item_title", "", TRENDS_NS))
            link = (news.findtext("ht:news_item_url", "", TRENDS_NS) or "").strip()
            source = clean_text(news.findtext("ht:news_item_source", "", TRENDS_NS))
        traffic = clean_text(item.findtext("ht:approx_traffic", "", TRENDS_NS))
        if len(headline) >= 15:
            query = headline
        else:   # no story attached: search the trend itself (padded so it's long enough to check)
            query = term if len(term) >= 15 else f"{term} latest news"
        trends.append({"label": term, "query": query,
                       "traffic": traffic, "source": source, "link": link,
                       "_rank": (-_traffic(traffic), pos)})
    if not trends:
        return None
    trends.sort(key=lambda t: t["_rank"])
    for t in trends:
        del t["_rank"]
    return trends[:TRENDING_COUNT]


def headline_keyword_trends():
    """Fallback: the names and words that appear most across today's headlines."""
    items = top_headlines(limit=60)          # newest first
    counts, best, capital, lower = Counter(), {}, set(), set()
    for a in items:
        tokens = tokenize(a["title"])
        first = stem(tokens[0]) if tokens else ""
        seen = set()
        for stem_, word in extract_keywords(a["title"], limit=8):
            if stem_ in seen or any(ch.isdigit() for ch in word):
                continue
            seen.add(stem_)
            counts[stem_] += 1
            best.setdefault(stem_, (word, a))   # the newest headline using this word
            if word[:1].isupper():
                capital.add(stem_)
                if stem_ != first:
                    best[stem_] = (word, best[stem_][1])
            elif stem_ != first:
                lower.add(stem_)
    # A word that's always capitalised is probably a name or place
    is_name = capital - lower
    ranked = sorted(counts, key=lambda k: (-counts[k], k not in is_name))

    # One chip per story, labelled with that story's top one or two words
    chips = {}                                   # headline -> list of (stem, word)
    for k in ranked:
        if counts[k] < 2 and (len(chips) >= 4 or k not in is_name):
            continue
        word, a = best[k]
        words = chips.setdefault(a["title"], [])
        if len(words) < 2:
            words.append((k, word if k in is_name else word.lower()))
        if len(chips) >= TRENDING_COUNT:
            break
    trends = []
    for title, words in chips.items():
        a = next(x for x in items if x["title"] == title)
        low = title.lower()
        words.sort(key=lambda kw: low.find(kw[1].lower()) if kw[1].lower() in low else 999)
        n = max(counts[k] for k, _ in words)
        label = " ".join(w for _, w in words)
        trends.append({"label": label[:1].upper() + label[1:], "query": title,
                       "traffic": f"{n} headlines" if n > 1 else "",
                       "source": a["outlet"], "link": a.get("link", "")})
    return trends


def trending_topics(force=False):
    now = time.time()
    with _trending_lock:
        if not force and _trending["data"] and now - _trending["time"] < _trending["ttl"]:
            return _trending["data"]
    topics = google_trends()
    source, ttl = "Google Trends UK", TRENDING_CACHE_MINUTES * 60
    if not topics:
        topics = headline_keyword_trends()
        source, ttl = "Today's headlines", FALLBACK_CACHE_MINUTES * 60
    data = {"source": source, "topics": topics,
            "updated": datetime.datetime.now(UTC).isoformat()}
    if topics:
        with _trending_lock:
            _trending.update(time=now, data=data, ttl=ttl)
    return data


@app.route("/api/trending")
def api_trending():
    try:
        return jsonify(trending_topics(force=request.args.get("refresh") == "1"))
    except Exception as err:
        print(f"[trending] failed: {safe_error(err)}", flush=True)
        return jsonify({"source": "", "topics": []}), 503


@app.route("/api/headlines")
def api_headlines():
    force = request.args.get("refresh") == "1"
    try:
        items = top_headlines(force=force)
    except Exception:
        items = []
    return jsonify([{
        "outlet": a["outlet"], "title": a["title"], "link": a["link"],
        "date": a["date"].isoformat() if a.get("date") else None,
    } for a in items])


@app.route("/api/check", methods=["POST"])
def api_check():
    data = request.get_json(silent=True) or {}
    claim = " ".join(str(data.get("claim", "")).split())[:2000]
    if len(claim) < 8:
        return jsonify({"error": "Please paste a longer headline or claim."}), 400
    try:
        r = analyse(claim)
    except Exception as err:
        return jsonify({"error": f"Something went wrong: {err}. Please try again."}), 500
    if "error" in r:
        return jsonify(r), 502
    return jsonify({
        "claim": r["claim"],
        "rating": LABELS[r["rating"]],
        "level": LEVELS[r["rating"]],
        "reasons": r["reasons"],
        "keywords": r["keywords"],
        "matches": [article_json(a) for a in r["matches"]],
        "fact_checks": [article_json(a, fact_check=True) for a in r["fact_checks"]],
        "not_found": r["not_found"],
        "failed": r["failed"],
        "videos": r["videos"],
        "ai_summary": ask_gemini(r["claim"], r["matches"]),
    })


# ---------------------------------------------------------------------------
# Daily "Real or Overhyped?" poll
# Votes are kept in memory only: they reset each day, and also whenever the
# server restarts (Render's free tier restarts after it has been idle).
# ---------------------------------------------------------------------------

try:
    from zoneinfo import ZoneInfo
    UK_TZ = ZoneInfo("Europe/London")
except Exception:                     # e.g. Windows without time-zone data
    UK_TZ = UTC

_poll = {}                            # date -> {"headline", "link", "outlet", "real", "overhyped", "voters"}
_poll_lock = threading.Lock()


def uk_today():
    return datetime.datetime.now(UK_TZ).date().isoformat()


# Stories the daily poll skips, so "Real or Overhyped?" isn't asked about
# crimes, deaths or abuse cases (those can still be checked as normal).
POLL_SKIP = re.compile(
    r"\b(murder\w*|kill\w*|manslaughter|stab\w*|shot|shooting(?!\s+stars?)\w*|gun\w*|knife|knives|"
    r"rape\w*|sexual\w*|sex|assault\w*|abus\w*|paedophil\w*|groom\w*|indecent|"
    r"jail\w*|prison\w*|sentenc\w*|convict\w*|guilty|court|courts|trial|charged|"
    r"arrest\w*|police|terror\w*|attack\w*|bomb\w*|explosion|war|missile\w*|"
    r"die|dies|died|dead|death\w*|body|bodies|crash\w*|inquest|suicide|funeral|"
    r"missing|victim\w*|hostage\w*|injur\w*|fatal\w*)\b",
    re.I,
)


def poll_friendly(title):
    return len(title) >= 15 and not POLL_SKIP.search(title)


def pick_poll_headline():
    """Today's poll story: the BBC's highest-placed story that isn't about crime,
    death or abuse; else the newest suitable headline from the other outlets."""
    entries = fetch_feed(HEADLINE_FEEDS["BBC News"]) or []
    titles = [(clean_text(e.get("title", "")), e.get("link", "")) for e in entries]
    for title, link in titles:
        if poll_friendly(title):
            return {"headline": title, "link": link, "outlet": "BBC News"}
    items = top_headlines(limit=40)
    for a in items:
        if poll_friendly(a["title"]):
            return {"headline": a["title"], "link": a["link"], "outlet": a["outlet"]}
    # Nothing suitable anywhere (very rare): fall back to the BBC's lead story
    for title, link in titles:
        if len(title) >= 15:
            return {"headline": title, "link": link, "outlet": "BBC News"}
    if items:
        return {"headline": items[0]["title"], "link": items[0]["link"], "outlet": items[0]["outlet"]}
    return None


def todays_poll():
    """Get (or create) today's poll. The headline is fixed for the whole day."""
    today = uk_today()
    with _poll_lock:
        poll = _poll.get(today)
    if poll:
        return today, poll
    picked = pick_poll_headline()           # fetched outside the lock (can be slow)
    if not picked:
        return today, None
    with _poll_lock:
        if today not in _poll:
            _poll.clear()                   # forget previous days
            _poll[today] = dict(picked, real=0, overhyped=0, voters=set())
        return today, _poll[today]


def poll_json(today, poll):
    total = poll["real"] + poll["overhyped"]
    return {
        "date": today, "headline": poll["headline"], "link": poll["link"],
        "outlet": poll["outlet"], "real": poll["real"], "overhyped": poll["overhyped"],
        "total": total,
    }


def voter_id(data):
    """A one-way fingerprint of the browser's random ID, so one browser can't spam votes.
    (IP addresses aren't used: people on the same Wi-Fi or mobile network often share one.)"""
    client = str(data.get("client", ""))[:64]
    if not client:
        client = (request.headers.get("X-Forwarded-For") or request.remote_addr or "").split(",")[0]
    return hashlib.sha256((client + uk_today()).encode()).hexdigest()[:16]


@app.route("/api/poll")
def api_poll():
    today, poll = todays_poll()
    if not poll:
        return jsonify({"error": "No poll today yet. Try again in a moment."}), 503
    with _poll_lock:
        return jsonify(poll_json(today, poll))


@app.route("/api/poll/vote", methods=["POST"])
def api_poll_vote():
    data = request.get_json(silent=True) or {}
    choice = data.get("choice")
    if choice not in ("real", "overhyped"):
        return jsonify({"error": "Choose real or overhyped."}), 400
    today, poll = todays_poll()
    if not poll:
        return jsonify({"error": "No poll today yet."}), 503
    if data.get("date") and data["date"] != today:
        return jsonify(dict(poll_json(today, poll), stale=True)), 409
    vid = voter_id(data)
    with _poll_lock:
        if vid not in poll["voters"]:
            poll["voters"].add(vid)
            poll[choice] += 1
        return jsonify(poll_json(today, poll))


# ---------------------------------------------------------------------------
# Local weather widget
# Location comes from the visitor's IP address (approximate, usually the
# nearest town or city), or from the phone's GPS if they tap "Use my location".
# Weather comes from Open-Meteo. All three services are free and need no key.
# ---------------------------------------------------------------------------

_geo_cache = {}        # ip -> (time, place dict or None)
_weather_cache = {}    # "lat,lon" -> (time, weather dict)
_weather_lock = threading.Lock()
GEO_CACHE_HOURS = 6
WEATHER_CACHE_MINUTES = 15

# WMO weather codes used by Open-Meteo -> (day emoji, night emoji, description)
WEATHER_CODES = {
    0: ("☀️", "🌙", "Clear sky"), 1: ("🌤️", "🌙", "Mainly clear"), 2: ("⛅", "☁️", "Partly cloudy"),
    3: ("☁️", "☁️", "Overcast"), 45: ("🌫️", "🌫️", "Fog"), 48: ("🌫️", "🌫️", "Freezing fog"),
    51: ("🌦️", "🌧️", "Light drizzle"), 53: ("🌦️", "🌧️", "Drizzle"), 55: ("🌧️", "🌧️", "Heavy drizzle"),
    56: ("🌧️", "🌧️", "Freezing drizzle"), 57: ("🌧️", "🌧️", "Freezing drizzle"),
    61: ("🌦️", "🌧️", "Light rain"), 63: ("🌧️", "🌧️", "Rain"), 65: ("🌧️", "🌧️", "Heavy rain"),
    66: ("🌧️", "🌧️", "Freezing rain"), 67: ("🌧️", "🌧️", "Freezing rain"),
    71: ("🌨️", "🌨️", "Light snow"), 73: ("🌨️", "🌨️", "Snow"), 75: ("❄️", "❄️", "Heavy snow"),
    77: ("🌨️", "🌨️", "Snow grains"), 80: ("🌦️", "🌧️", "Light showers"), 81: ("🌧️", "🌧️", "Showers"),
    82: ("⛈️", "⛈️", "Heavy showers"), 85: ("🌨️", "🌨️", "Snow showers"), 86: ("🌨️", "🌨️", "Snow showers"),
    95: ("⛈️", "⛈️", "Thunderstorm"), 96: ("⛈️", "⛈️", "Thunderstorm with hail"),
    99: ("⛈️", "⛈️", "Thunderstorm with hail"),
}


def visitor_ip():
    """The visitor's public IP address (Render passes it in X-Forwarded-For)."""
    raw = (request.headers.get("X-Forwarded-For") or request.remote_addr or "").split(",")[0].strip()
    try:
        ip = ipaddress.ip_address(raw)
        return None if (ip.is_private or ip.is_loopback) else str(ip)
    except ValueError:
        return None


def _json(url):
    resp = requests.get(url, headers=PLAIN_HEADERS, timeout=6)
    resp.raise_for_status()
    return resp.json()


def locate_ip(ip):
    """Approximate town and coordinates for an IP address. Tries two free services."""
    now = time.time()
    key = ip or "server"
    with _weather_lock:
        hit = _geo_cache.get(key)
    if hit and now - hit[0] < GEO_CACHE_HOURS * 3600:
        return hit[1]
    place = None
    try:
        d = _json("https://ipwho.is/" + (ip or ""))
        if d.get("success") and d.get("latitude") is not None:
            place = {"name": d.get("city") or d.get("region") or d.get("country"),
                     "lat": d["latitude"], "lon": d["longitude"]}
    except Exception as err:
        print(f"[weather] ipwho.is failed: {safe_error(err)}", flush=True)
    if not place:
        try:
            d = _json("https://freeipapi.com/api/json/" + (ip or ""))
            if d.get("latitude") is not None:
                place = {"name": d.get("cityName") or d.get("regionName") or d.get("countryName"),
                         "lat": d["latitude"], "lon": d["longitude"]}
        except Exception as err:
            print(f"[weather] freeipapi.com failed: {safe_error(err)}", flush=True)
    with _weather_lock:
        if len(_geo_cache) > 5000:
            _geo_cache.clear()
        _geo_cache[key] = (now, place)
    return place


def get_weather(lat, lon):
    """Current conditions and today's high/low from Open-Meteo (cached for 15 minutes)."""
    key = f"{lat:.2f},{lon:.2f}"
    now = time.time()
    with _weather_lock:
        hit = _weather_cache.get(key)
    if hit and now - hit[0] < WEATHER_CACHE_MINUTES * 60:
        return hit[1]
    try:
        d = _fetch_open_meteo(lat, lon)
    except Exception:
        # Open-Meteo often rate-limits Render's shared addresses: reuse an older reading if we have one
        if hit and now - hit[0] < 3 * 3600:
            return hit[1]
        raise
    return _store_weather(key, now, d)


def _fetch_open_meteo(lat, lon):
    return _json(
        "https://api.open-meteo.com/v1/forecast"
        f"?latitude={lat:.4f}&longitude={lon:.4f}"
        "&current=temperature_2m,apparent_temperature,weather_code,wind_speed_10m,is_day"
        "&daily=temperature_2m_max,temperature_2m_min,precipitation_probability_max"
        "&wind_speed_unit=mph&timezone=auto&forecast_days=1"
    )


def _store_weather(key, now, d):
    cur, daily = d["current"], d.get("daily", {})
    day_emoji, night_emoji, desc = WEATHER_CODES.get(int(cur.get("weather_code", -1)), ("🌡️", "🌡️", "—"))

    def first(name):
        vals = daily.get(name) or [None]
        return None if vals[0] is None else round(vals[0])

    weather = {
        "temp": round(cur["temperature_2m"]),
        "feels": round(cur["apparent_temperature"]) if cur.get("apparent_temperature") is not None else None,
        "emoji": day_emoji if cur.get("is_day", 1) else night_emoji,
        "desc": desc,
        "wind": round(cur["wind_speed_10m"]) if cur.get("wind_speed_10m") is not None else None,
        "high": first("temperature_2m_max"),
        "low": first("temperature_2m_min"),
        "rain": first("precipitation_probability_max"),
    }
    with _weather_lock:
        if len(_weather_cache) > 2000:
            _weather_cache.clear()
        _weather_cache[key] = (now, weather)
    return weather


@app.route("/api/weather")
def api_weather():
    try:
        lat = request.args.get("lat", type=float)
        lon = request.args.get("lon", type=float)
        if lat is not None and lon is not None:     # blur to ~10 km (1 decimal place)
            lat, lon = round(lat, 1), round(lon, 1)
        if lat is not None and lon is not None and -90 <= lat <= 90 and -180 <= lon <= 180:
            place = {"name": None, "lat": lat, "lon": lon}
            precise = True
        else:
            place = locate_ip(visitor_ip())
            precise = False
        if not place:
            return jsonify({"error": "Couldn't work out your location."}), 503
        weather = get_weather(place["lat"], place["lon"])
    except Exception as err:
        print(f"[weather] failed: {safe_error(err)}", flush=True)
        return jsonify({"error": "Weather is unavailable right now."}), 503
    return jsonify(dict(weather, place=place["name"], precise=precise))


# The manifest and service worker are served from the site root so the
# service worker can control every page of the app.
@app.route("/manifest.json")
def manifest():
    return send_from_directory(STATIC_DIR, "manifest.json",
                               mimetype="application/manifest+json")


@app.route("/sw.js")
def service_worker():
    resp = send_from_directory(STATIC_DIR, "sw.js", mimetype="application/javascript")
    resp.headers["Cache-Control"] = "no-cache"
    resp.headers["Service-Worker-Allowed"] = "/"
    return resp


@app.route("/favicon.ico")
def favicon():
    return send_from_directory(STATIC_DIR, "icon-192.png", mimetype="image/png")


@app.route("/.well-known/assetlinks.json")
def assetlinks():
    """Proves to Android that the Play app and this website belong together, so the
    app opens full-screen without a browser address bar. PWABuilder gives you this
    file when it builds the .aab: save it as static/assetlinks.json."""
    path = os.path.join(STATIC_DIR, "assetlinks.json")
    if not os.path.exists(path):
        return jsonify([]), 404
    return send_from_directory(STATIC_DIR, "assetlinks.json", mimetype="application/json")


@app.route("/healthz")
def healthz():
    return "ok"


if __name__ == "__main__":
    # Local testing: open http://127.0.0.1:5000 in your browser
    app.run(host="0.0.0.0", port=int(os.environ.get("PORT", 5000)), debug=False)
