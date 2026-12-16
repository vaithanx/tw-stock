import os
import threading
import time
from datetime import datetime
from zoneinfo import ZoneInfo
import requests
from flask import Flask, jsonify, request, send_from_directory
from flask_cors import CORS

app = Flask(__name__)
CORS(app)

TZ_TW = ZoneInfo("Asia/Taipei")
BASE_DIR = os.path.dirname(os.path.abspath(__file__))
TWSE_URL = "https://mis.twse.com.tw/stock/api/getStockInfo.jsp"
YAHOO_CHART_URL = "https://query1.finance.yahoo.com/v8/finance/chart/{symbol}"

SYMBOLS = "tse_t00.tw|tse_2330.tw|tse_0050.tw|tse_00631L.tw|tse_00632R.tw|tse_1802.tw"
TW_CODES = ("t00", "2330", "0050", "00631L", "00632R", "1802")
ALL_CODES = ("SOX", "t00", "2330", "0050", "00631L", "00632R", "1802")
TARGET_SELECTABLE = ("2330", "0050", "00631L", "00632R", "1802")

CODE_NAMES = {
    "SOX": "費城半導體",
    "t00": "加權指數",
    "2330": "台積電",
    "0050": "元大台灣50",
    "00631L": "0050正2",
    "00632R": "0050反1",
    "1802": "台玻",
}

STRATEGY_MODES = (
    "bottom_rebound",
    "top_reversal",
    "breakout_chase",
    "pullback_support",
    "range_osc",
    "custom",
)

MODE_LABELS = {
    "bottom_rebound": "跌底反彈",
    "top_reversal": "高點反轉",
    "breakout_chase": "突破追價",
    "pullback_support": "回測支撐",
    "range_osc": "區間震盪",
    "custom": "自訂",
}

YAHOO_MAP = {
    "SOX": "^SOX",
    "t00": "^TWII",
    "2330": "2330.TW",
    "0050": "0050.TW",
    "00631L": "00631L.TW",
    "00632R": "00632R.TW",
    "1802": "1802.TW",
}

DEFAULT_CONFIG = {
    "strategy_mode": "bottom_rebound",
    "custom_rules": {
        "entry_above_vwap": True,
        "entry_break_high": False,
        "entry_near_low": True,
        "entry_kd_golden": True,
        "exit_below_vwap": True,
        "exit_kd_dead": True,
        "exit_near_high": True,
    },
    "weights": {
        "trend": 25,
        "volume_vwap": 25,
        "key_orb": 20,
        "indicator": 10,
        "risk_rr": 20,
    },
    "thresholds": {
        "min_bars_eval": 20,
        "min_bars_ma5": 5,
        "min_bars_ma10": 10,
        "min_bars_kd": 9,
        "orb_bars": 6,
        "min_rr": 1.5,
        "ideal_rr": 2.0,
    },
}

state_lock = threading.Lock()
mem_session_date = None
mem_last_cum_vol = {k: None for k in ALL_CODES}
mem_today_ticks = {k: [] for k in ALL_CODES}
mem_today_5m = {k: [] for k in ALL_CODES}
mem_quotes = {k: None for k in ALL_CODES}
mem_5d_5m = {
    k: {
        "fetched_at": "-",
        "effective_date": "-",
        "source": "Yahoo Finance",
        "status": "待抓取",
        "rows": [],
        "_ts": 0.0,
    }
    for k in ALL_CODES
}
mem_last_fetch = {
    k: {
        "trade_time": "-",
        "fetch_time": "-",
        "status": "待抓取",
        "source": "TWSE MIS" if k != "SOX" else "Yahoo Finance",
        "error": "",
    }
    for k in ALL_CODES
}
mem_eval_logs = []
cached_snapshot = None
last_snapshot_ts = 0.0
active_cfg = {
    "strategy_mode": DEFAULT_CONFIG["strategy_mode"],
    "custom_rules": dict(DEFAULT_CONFIG["custom_rules"]),
    "weights": dict(DEFAULT_CONFIG["weights"]),
    "thresholds": dict(DEFAULT_CONFIG["thresholds"]),
}


def now_tw():
    return datetime.now(TZ_TW)


def _f(v, default=0.0):
    if v is None or v in ("-", "", "0.00"):
        return default
    try:
        return float(str(v).replace(",", "").strip())
    except ValueError:
        return default


def _i(v, default=0):
    if v is None or v in ("-", ""):
        return default
    try:
        return int(str(v).replace(",", "").strip())
    except ValueError:
        return default


def _b(v, default=False):
    if isinstance(v, bool):
        return v
    if v is None:
        return default
    s = str(v).strip().lower()
    if s in ("1", "true", "yes", "on"):
        return True
    if s in ("0", "false", "no", "off"):
        return False
    return default


def _sma(vals, n):
    if len(vals) < n:
        return None
    return round(sum(vals[-n:]) / n, 2)


def _calc_vwap_cum(bars, fallback_price):
    pv = 0.0
    tv = 0.0
    vwaps = []
    for b in bars:
        v = max(0.0, float(b.get("volume") or 0.0))
        typical = (b["high"] + b["low"] + b["close"]) / 3.0
        if v > 0:
            pv += typical * v
            tv += v
        vwaps.append(round(pv / tv, 2) if tv > 0 else round(b["close"], 2))
    return vwaps, (vwaps[-1] if vwaps else round(fallback_price, 2))


def _compute_kd_series(bars):
    if not bars:
        return []
    k = 50.0
    d = 50.0
    high_streak = 0
    low_streak = 0
    out = []
    for i, b in enumerate(bars):
        prev_k, prev_d = k, d
        sub = bars[max(0, i - 8) : i + 1]
        hh = max(x["high"] for x in sub)
        ll = min(x["low"] for x in sub)
        rsv = ((b["close"] - ll) / (hh - ll) * 100.0) if hh > ll else 50.0
        k = round((2.0 / 3.0) * prev_k + (1.0 / 3.0) * rsv, 2)
        d = round((2.0 / 3.0) * prev_d + (1.0 / 3.0) * k, 2)

        if k >= 80 and d >= 80:
            high_streak += 1
            low_streak = 0
        elif k <= 20 and d <= 20:
            low_streak += 1
            high_streak = 0
        else:
            high_streak = 0
            low_streak = 0

        is_golden = i > 0 and prev_k <= prev_d and k > d
        is_dead = i > 0 and prev_k >= prev_d and k < d
        is_high_dull = high_streak >= 2
        is_low_dull = low_streak >= 2

        tags = []
        if is_golden:
            tags.append("金叉")
        if is_dead:
            tags.append("死叉")
        if is_high_dull:
            tags.append(f"高檔鈍化({high_streak}根)")
        if is_low_dull:
            tags.append(f"低檔鈍化({low_streak}根)")
        if not tags:
            if k >= 80:
                tags.append("K處80高檔區")
            elif k <= 20:
                tags.append("K處20低檔區")
            else:
                tags.append("K在D上方" if k >= d else "K在D下方")

        out.append({
            "k": k,
            "d": d,
            "prev_k": prev_k,
            "prev_d": prev_d,
            "is_golden": is_golden,
            "is_dead": is_dead,
            "is_high_dull": is_high_dull,
            "is_low_dull": is_low_dull,
            "signal": " / ".join(tags),
        })
    return out


def _enrich_bars(bars):
    if not bars:
        return [], None
    closes = [b["close"] for b in bars]
    vwaps, last_vwap = _calc_vwap_cum(bars, closes[-1])
    kd_list = _compute_kd_series(bars)
    enriched = []
    for idx, b in enumerate(bars):
        sub = closes[: idx + 1]
        m5 = _sma(sub, 5)
        m10 = _sma(sub, 10)
        vw = vwaps[idx]
        kd = kd_list[idx] if idx < len(kd_list) else {}
        if m5 is not None and m10 is not None and b["close"] >= m5 and m5 >= m10 and b["close"] >= vw:
            slot_eval = "偏多順勢（站穩 5MA/10MA/VWAP）"
        elif m5 is not None and m10 is not None and b["close"] <= m5 and m5 <= m10:
            slot_eval = "偏空走弱（均線壓制）"
        else:
            slot_eval = "震盪觀望（待量價與位置確認）"
        enriched.append({
            **b,
            "volume": max(0, _i(b.get("volume"), 0)),
            "ma5": m5,
            "ma10": m10,
            "vwap": vw,
            "k": kd.get("k"),
            "d": kd.get("d"),
            "is_golden": bool(kd.get("is_golden")),
            "is_dead": bool(kd.get("is_dead")),
            "kd_signal": kd.get("signal", "-"),
            "slot_eval": slot_eval,
        })
    return enriched, last_vwap


def _clamp_tw_session_bucket(now_dt):
    day_str = now_dt.strftime("%Y-%m-%d")
    mins = now_dt.hour * 60 + now_dt.minute
    open_mins = 9 * 60
    close_mins = 13 * 60 + 30
    if mins <= open_mins:
        bucket_mins = open_mins
    elif mins >= close_mins:
        bucket_mins = close_mins
    else:
        bucket_mins = (mins // 5) * 5
    hh = bucket_mins // 60
    mm = bucket_mins % 60
    short_t = f"{hh:02d}:{mm:02d}"
    return f"{day_str} {short_t}", short_t, day_str


def _ensure_session_day(now_dt):
    global mem_session_date
    today_str = now_dt.strftime("%Y-%m-%d")
    if mem_session_date != today_str:
        mem_session_date = today_str
        for k in ALL_CODES:
            mem_last_cum_vol[k] = None
            mem_today_ticks[k] = []
            mem_today_5m[k] = []


def update_today_series(code, price, open_px, high_px, low_px, cum_vol, trade_time, fetch_time, now_dt):
    _ensure_session_day(now_dt)
    bar_label, short_t, day_str = _clamp_tw_session_bucket(now_dt)

    prev_cum = mem_last_cum_vol[code]
    if prev_cum is None:
        inc_vol = 0
    else:
        inc_vol = max(0, int(cum_vol) - int(prev_cum))
    mem_last_cum_vol[code] = int(cum_vol)

    ticks = mem_today_ticks[code]
    if not ticks or ticks[-1]["price"] != round(price, 2) or ticks[-1]["time"] != trade_time:
        ticks.append({
            "time": trade_time,
            "label": short_t,
            "price": round(price, 2),
            "volume": inc_vol,
        })
        if len(ticks) > 400:
            ticks.pop(0)

    bars = mem_today_5m[code]
    if not bars:
        bars.append({
            "time": bar_label,
            "short_time": short_t,
            "date": day_str,
            "open": round(open_px or price, 2),
            "high": round(max(open_px or price, price), 2),
            "low": round(min(open_px or price, price), 2),
            "close": round(price, 2),
            "volume": inc_vol,
            "closed": short_t == "13:30",
        })
    elif bars[-1]["time"] != bar_label:
        if bar_label > bars[-1]["time"]:
            bars[-1]["closed"] = True
            prev_close = bars[-1]["close"]
            bars.append({
                "time": bar_label,
                "short_time": short_t,
                "date": day_str,
                "open": round(prev_close, 2),
                "high": round(max(prev_close, price), 2),
                "low": round(min(prev_close, price), 2),
                "close": round(price, 2),
                "volume": inc_vol,
                "closed": short_t == "13:30",
            })
            if len(bars) > 120:
                bars.pop(0)
        else:
            b = bars[-1]
            b["high"] = round(max(b["high"], price), 2)
            b["low"] = round(min(b["low"], price), 2)
            b["close"] = round(price, 2)
            b["volume"] = max(0, int(b.get("volume") or 0)) + inc_vol
    else:
        b = bars[-1]
        b["high"] = round(max(b["high"], price), 2)
        b["low"] = round(min(b["low"], price), 2)
        b["close"] = round(price, 2)
        b["volume"] = max(0, int(b.get("volume") or 0)) + inc_vol
        if short_t == "13:30":
            b["closed"] = True

    enriched, vwap = _enrich_bars(bars)
    mem_last_fetch[code] = {
        "trade_time": trade_time,
        "fetch_time": fetch_time,
        "status": "雲端正常",
        "source": "TWSE MIS",
        "error": "",
    }
    return enriched, vwap


def fetch_yahoo_5d_5m(code, now_dt):
    now_ts = time.time()
    cached = mem_5d_5m[code]
    if cached["rows"] and cached["_ts"] and (now_ts - cached["_ts"] < 120):
        return cached

    y_sym = YAHOO_MAP[code]
    url = YAHOO_CHART_URL.format(symbol=y_sym)
    fetched_str = now_dt.strftime("%H:%M:%S")

    try:
        res = requests.get(
            url,
            params={"range": "5d", "interval": "5m", "includePrePost": "false"},
            headers={"User-Agent": "Mozilla/5.0"},
            timeout=7,
        )
        res.raise_for_status()
        payload = res.json()
        result = (payload.get("chart") or {}).get("result") or []
        if not result:
            raise RuntimeError("Yahoo 無回傳資料")
        r0 = result[0]
        meta = r0.get("meta") or {}
        ts_list = r0.get("timestamp") or []
        quote = ((r0.get("indicators") or {}).get("quote") or [{}])[0]

        opens = quote.get("open") or []
        highs = quote.get("high") or []
        lows = quote.get("low") or []
        closes = quote.get("close") or []
        vols = quote.get("volume") or []

        raw_bars = []
        for idx, ts in enumerate(ts_list):
            c = closes[idx] if idx < len(closes) else None
            o = opens[idx] if idx < len(opens) else None
            h = highs[idx] if idx < len(highs) else None
            l = lows[idx] if idx < len(lows) else None
            v = vols[idx] if idx < len(vols) else 0
            if c is None or h is None or l is None or o is None:
                continue
            dt = datetime.fromtimestamp(ts, TZ_TW)
            short_t = dt.strftime("%H:%M")
            if code != "SOX":
                mins = dt.hour * 60 + dt.minute
                if mins < 9 * 60 or mins > 13 * 60 + 30:
                    continue
            raw_bars.append({
                "time": dt.strftime("%Y-%m-%d %H:%M"),
                "short_time": short_t,
                "date": dt.strftime("%Y-%m-%d"),
                "open": round(float(o), 2),
                "high": round(float(h), 2),
                "low": round(float(l), 2),
                "close": round(float(c), 2),
                "volume": max(0, int(v or 0)),
                "closed": True,
            })

        enriched, last_vwap = _enrich_bars(raw_bars)
        eff_date = f"{enriched[0]['date']} ~ {enriched[-1]['date']}" if enriched else "-"

        if code == "SOX" and enriched:
            prev_close = float(meta.get("chartPreviousClose") or meta.get("previousClose") or enriched[0]["open"])
            last_px = float(meta.get("regularMarketPrice") or enriched[-1]["close"])
            pct = ((last_px - prev_close) / prev_close * 100.0) if prev_close > 0 else 0.0
            last_date = enriched[-1]["date"]
            day_bars = [b for b in enriched if b["date"] == last_date]
            day_open = day_bars[0]["open"] if day_bars else enriched[-1]["open"]
            day_high = max(b["high"] for b in day_bars) if day_bars else enriched[-1]["high"]
            day_low = min(b["low"] for b in day_bars) if day_bars else enriched[-1]["low"]
            day_vol = sum(b["volume"] for b in day_bars) if day_bars else enriched[-1]["volume"]
            mem_quotes["SOX"] = {
                "code": "SOX",
                "name": CODE_NAMES["SOX"],
                "price": round(last_px, 2),
                "open": round(day_open, 2),
                "yesterday": round(prev_close, 2),
                "pct": round(pct, 2),
                "high": round(day_high, 2),
                "low": round(day_low, 2),
                "volume": int(day_vol),
                "trade_time": enriched[-1]["time"],
                "fetch_time": fetched_str,
                "vwap": last_vwap,
                "available": True,
                "health": {
                    "trade_time": enriched[-1]["time"],
                    "fetch_time": fetched_str,
                    "status": "雲端正常",
                    "source": "Yahoo Finance (^SOX)",
                    "error": "",
                },
            }

        if enriched:
            mem_5d_5m[code] = {
                "fetched_at": fetched_str,
                "effective_date": eff_date,
                "source": f"Yahoo Finance ({y_sym})",
                "status": "雲端正常",
                "rows": enriched,
                "vwap": last_vwap,
                "_ts": now_ts,
            }
            return mem_5d_5m[code]

        if cached["rows"]:
            return {**cached, "status": "快取沿用（查無新K線）"}
        return {**cached, "fetched_at": fetched_str, "status": "暫無歷史資料"}
    except Exception as exc:
        if cached["rows"]:
            return {**cached, "status": f"降級沿用快取（{type(exc).__name__}）"}
        return {**cached, "fetched_at": fetched_str, "status": f"抓取失敗（{type(exc).__name__}）"}


def fetch_twse_live(now_dt):
    _ensure_session_day(now_dt)
    now_str = now_dt.strftime("%H:%M:%S")
    live_error = ""
    seen = set()

    try:
        params = {"ex_ch": SYMBOLS, "json": "1", "delay": "0", "_": int(time.time() * 1000)}
        res = requests.get(TWSE_URL, params=params, headers={"User-Agent": "Mozilla/5.0"}, timeout=6)
        res.raise_for_status()
        payload = res.json()

        for item in payload.get("msgArray", []):
            code = (item.get("c") or "").strip()
            if code not in TW_CODES:
                continue
            yesterday = _f(item.get("y"), 0.0)
            open_px = _f(item.get("o"), 0.0)
            z_px = _f(item.get("z"), 0.0)
            b_px = _f((item.get("b") or "").split("_")[0], 0.0)
            px = z_px if z_px > 0 else (b_px if b_px > 0 else 0.0)
            if px <= 0:
                continue
            seen.add(code)
            eff_open = open_px if open_px > 0 else px
            high = _f(item.get("h"), px)
            low = _f(item.get("l"), px)
            cum_vol = _i(item.get("v"), 0)
            pct = ((px - yesterday) / yesterday * 100.0) if yesterday > 0 else 0.0
            trade_t = (item.get("t") or "").strip() or now_str
            name = CODE_NAMES.get(code) or (item.get("n") or code)

            bars_enriched, vwap = update_today_series(code, px, eff_open, high, low, cum_vol, trade_t, now_str, now_dt)
            mem_quotes[code] = {
                "code": code,
                "name": name,
                "price": round(px, 2),
                "open": round(eff_open, 2),
                "yesterday": round(yesterday, 2),
                "pct": round(pct, 2),
                "high": round(high, 2),
                "low": round(low, 2),
                "volume": cum_vol,
                "bar_volume": bars_enriched[-1]["volume"] if bars_enriched else 0,
                "trade_time": trade_t,
                "fetch_time": now_str,
                "vwap": vwap,
                "available": True,
                "health": dict(mem_last_fetch[code]),
            }
    except Exception as exc:
        live_error = f"{type(exc).__name__}: {exc}"

    for code in TW_CODES:
        if code not in seen:
            prev_q = mem_quotes.get(code)
            mem_last_fetch[code] = {
                **(mem_last_fetch[code]),
                "fetch_time": now_str,
                "status": "盤後/沿用快取" if prev_q else ("抓取失敗" if live_error else "待開盤/降級"),
                "error": live_error,
            }
            if prev_q:
                prev_q["health"] = dict(mem_last_fetch[code])

    return live_error


def _normalize_weights(raw_w):
    w = {
        "trend": max(0.0, _f(raw_w.get("trend"), DEFAULT_CONFIG["weights"]["trend"])),
        "volume_vwap": max(0.0, _f(raw_w.get("volume_vwap"), DEFAULT_CONFIG["weights"]["volume_vwap"])),
        "key_orb": max(0.0, _f(raw_w.get("key_orb"), DEFAULT_CONFIG["weights"]["key_orb"])),
        "indicator": max(0.0, _f(raw_w.get("indicator"), DEFAULT_CONFIG["weights"]["indicator"])),
        "risk_rr": max(0.0, _f(raw_w.get("risk_rr"), DEFAULT_CONFIG["weights"]["risk_rr"])),
    }
    total = sum(w.values())
    if total <= 0:
        return dict(DEFAULT_CONFIG["weights"])
    return {k: round(v / total * 100.0, 2) for k, v in w.items()}


def _evaluate_strategy_signals(mode, custom_rules, bars, t00_pct, orb_n):
    mode_label = MODE_LABELS.get(mode, "跌底反彈")
    n = len(bars)
    if n < 3:
        return {
            "mode": mode, "mode_label": mode_label,
            "alert_triggered": False, "alert_label": "資料不足", "alert_detail": f"目前僅 {n} 根 5 分 K",
            "buy_confirmed": False, "buy_label": "資料不足", "buy_detail": "等待足夠 K 線",
            "sell_triggered": False, "sell_label": "資料不足", "sell_detail": "等待足夠 K 線",
        }

    b0 = bars[-1]
    b1 = bars[-2]
    b2 = bars[-3]
    px = b0["close"]
    vwap = b0.get("vwap")
    above_vwap = (vwap is not None and px >= float(vwap))
    vol0 = max(0, _i(b0.get("volume"), 0))
    vol1 = max(0, _i(b1.get("volume"), 0))
    vol_shrinking = vol0 <= vol1 and b0["close"] <= b0["open"]
    vol_expanding = vol0 >= max(1, int(vol1 * 1.15))

    recent_low = min(x["low"] for x in bars[-min(n, 12) :])
    recent_high = max(x["high"] for x in bars[-min(n, 12) :])
    rng = max(recent_high - recent_low, 0.01)

    orb_high = max(x["high"] for x in bars[: min(n, orb_n)]) if n >= orb_n else recent_high
    orb_low = min(x["low"] for x in bars[: min(n, orb_n)]) if n >= orb_n else recent_low

    near_low = (px - recent_low) <= rng * 0.25
    near_high = (recent_high - px) <= rng * 0.20
    rebound_bar = (b0["close"] > b0["open"]) and (b0["close"] > b1["close"]) and (b0["low"] >= min(b1["low"], b2["low"]) * 0.999)
    reject_bar = (b0["close"] < b0["open"]) and (b0["high"] >= recent_high * 0.998)
    break_orb_up = (n > orb_n) and (px > orb_high) and (b1["close"] <= orb_high or b0["close"] >= b1["close"])
    retest_orb_up = (n > orb_n) and any(x["close"] > orb_high for x in bars[orb_n:-1]) and (b0["low"] <= orb_high * 1.002) and (px >= orb_high * 0.998)

    k0 = b0.get("k")
    d0 = b0.get("d")
    kd_up = (k0 is not None and d0 is not None and float(k0) > float(d0))
    kd_down = (k0 is not None and d0 is not None and float(k0) < float(d0))

    if mode == "bottom_rebound":
        alert_ok = near_low and (vol_shrinking or b1["close"] < b1["open"])
        buy_ok = rebound_bar and (b1["low"] <= recent_low * 1.003 or near_low) and (above_vwap or kd_up)
        sell_ok = (near_high and b0["close"] < b0["open"]) or (vwap is not None and px < float(vwap) and kd_down)
        return {
            "mode": mode, "mode_label": mode_label,
            "alert_triggered": alert_ok,
            "alert_label": "底部預警成立" if alert_ok else "尚未出現底部預警",
            "alert_detail": f"前低 {recent_low:.2f} 附近測底，單5分量 {'縮量' if vol_shrinking else '待量縮'}",
            "buy_confirmed": buy_ok,
            "buy_label": "買進訊號確認" if buy_ok else "買進尚未確認",
            "buy_detail": "測底守住並出現反彈確認" if buy_ok else "等待止跌測底後反彈確認",
            "sell_triggered": sell_ok,
            "sell_label": "賣出訊號觸發" if sell_ok else "無賣出訊號",
            "sell_detail": "反彈遇壓轉弱或跌破均價" if sell_ok else "尚未觸發反彈遇壓或轉弱",
        }

    if mode == "top_reversal":
        alert_ok = near_high and (b0["close"] >= b0["open"] or vol_expanding)
        buy_ok = (not near_high) and rebound_bar and above_vwap
        sell_ok = reject_bar and near_high and (kd_down or b0["close"] < b1["low"])
        return {
            "mode": mode, "mode_label": mode_label,
            "alert_triggered": alert_ok,
            "alert_label": "高檔受阻預警" if alert_ok else "尚未接近高檔測壓",
            "alert_detail": f"前高 {recent_high:.2f} 附近測高",
            "buy_confirmed": buy_ok,
            "buy_label": "回落支撐買進確認" if buy_ok else "買進尚未確認",
            "buy_detail": "回落支撐止跌且站穩均價" if buy_ok else "高點反轉模式以高檔轉弱出場／反向觀察為主",
            "sell_triggered": sell_ok,
            "sell_label": "賣出訊號觸發" if sell_ok else "無賣出訊號",
            "sell_detail": "測高受阻收黑轉弱" if sell_ok else "尚未出現明確測高失敗轉弱",
        }

    if mode == "breakout_chase":
        alert_ok = (n > orb_n) and (px >= orb_high * 0.997) and (px <= orb_high * 1.003)
        buy_ok = break_orb_up and vol_expanding and above_vwap
        sell_ok = (n > orb_n) and (px < orb_high) and (b1["close"] >= orb_high)
        return {
            "mode": mode, "mode_label": mode_label,
            "alert_triggered": alert_ok,
            "alert_label": "突破臨界預警" if alert_ok else "尚未靠近突破門檻",
            "alert_detail": f"逼近 ORB 高點 {orb_high:.2f}",
            "buy_confirmed": buy_ok,
            "buy_label": "放量突破買進確認" if buy_ok else "買進尚未確認",
            "buy_detail": "突破壓力、放量且站穩" if buy_ok else "需同時具備突破、放量與站穩",
            "sell_triggered": sell_ok,
            "sell_label": "賣出訊號觸發" if sell_ok else "無賣出訊號",
            "sell_detail": "跌破原突破位置" if sell_ok else "突破位尚未失守",
        }

    if mode == "pullback_support":
        alert_ok = (n > orb_n) and any(x["close"] > orb_high for x in bars[orb_n:]) and (px <= orb_high * 1.004)
        buy_ok = retest_orb_up and rebound_bar and above_vwap
        sell_ok = (n > orb_n) and (px < orb_low or (vwap is not None and px < float(vwap) and b0["close"] < b0["open"]))
        return {
            "mode": mode, "mode_label": mode_label,
            "alert_triggered": alert_ok,
            "alert_label": "回測支撐預警" if alert_ok else "尚未進入回測觀察區",
            "alert_detail": f"突破後回測支撐 {orb_high:.2f} 附近",
            "buy_confirmed": buy_ok,
            "buy_label": "回測守穩買進確認" if buy_ok else "買進尚未確認",
            "buy_detail": "回測成功且重新轉強" if buy_ok else "等待回測止穩轉強確認",
            "sell_triggered": sell_ok,
            "sell_label": "賣出訊號觸發" if sell_ok else "無賣出訊號",
            "sell_detail": "支撐失守" if sell_ok else "支撐尚未失守",
        }

    if mode == "range_osc":
        alert_ok = near_low or near_high
        buy_ok = near_low and rebound_bar
        sell_ok = near_high and (b0["close"] < b0["open"] or kd_down)
        return {
            "mode": mode, "mode_label": mode_label,
            "alert_triggered": alert_ok,
            "alert_label": "區間邊界預警" if alert_ok else "位於區間中段觀察",
            "alert_detail": f"區間 {recent_low:.2f} ~ {recent_high:.2f}",
            "buy_confirmed": buy_ok,
            "buy_label": "區間低點買進確認" if buy_ok else "買進尚未確認",
            "buy_detail": "接近區間低點且止跌" if buy_ok else "未達區間低點止跌條件",
            "sell_triggered": sell_ok,
            "sell_label": "區間高點賣出訊號" if sell_ok else "無賣出訊號",
            "sell_detail": "接近區間高點轉弱" if sell_ok else "未達區間高點轉弱賣出條件",
        }

    cr = {**DEFAULT_CONFIG["custom_rules"], **(custom_rules or {})}
    c_alert = (near_low if cr.get("entry_near_low") else True) and (
        (px >= orb_high * 0.997) if cr.get("entry_break_high") else True
    )
    conds = []
    if cr.get("entry_above_vwap"):
        conds.append(above_vwap)
    if cr.get("entry_break_high"):
        conds.append(break_orb_up)
    if cr.get("entry_near_low"):
        conds.append(near_low and rebound_bar)
    if cr.get("entry_kd_golden"):
        conds.append(bool(b0.get("is_golden")) or kd_up)
    buy_ok = all(conds) if conds else False

    exits = []
    if cr.get("exit_below_vwap") and vwap is not None:
        exits.append(px < float(vwap))
    if cr.get("exit_kd_dead"):
        exits.append(bool(b0.get("is_dead")) or (kd_down and (k0 is not None and float(k0) >= 70)))
    if cr.get("exit_near_high"):
        exits.append(near_high and b0["close"] < b0["open"])
    sell_ok = any(exits) if exits else False

    return {
        "mode": "custom", "mode_label": "自訂",
        "alert_triggered": bool(c_alert),
        "alert_label": "自訂預警成立" if c_alert else "自訂預警未觸發",
        "alert_detail": "依自訂條件掃描盤面中",
        "buy_confirmed": buy_ok,
        "buy_label": "自訂買進訊號確認" if buy_ok else "自訂買進尚未確認",
        "buy_detail": "已勾選之自訂買進條件全數符合" if buy_ok else "尚未滿足全部自訂買進條件",
        "sell_triggered": sell_ok,
        "sell_label": "自訂賣出訊號觸發" if sell_ok else "無自訂賣出訊號",
        "sell_detail": "已勾選之自訂賣出／出場條件被觸發" if sell_ok else "未觸發自訂賣出條件",
    }


def evaluate_v12(code, bars, quote, t00_quote, cfg=None):
    c = cfg or DEFAULT_CONFIG
    w = _normalize_weights((c or {}).get("weights") or {})
    th = {**DEFAULT_CONFIG["thresholds"], **((c or {}).get("thresholds") or {})}
    mode = (c or {}).get("strategy_mode") or DEFAULT_CONFIG["strategy_mode"]
    if mode not in STRATEGY_MODES:
        mode = DEFAULT_CONFIG["strategy_mode"]
    custom_rules = {**DEFAULT_CONFIG["custom_rules"], **((c or {}).get("custom_rules") or {})}

    min_bars = int(th["min_bars_eval"])
    min_ma5 = int(th["min_bars_ma5"])
    min_ma10 = int(th["min_bars_ma10"])
    min_kd = int(th["min_bars_kd"])
    orb_n = max(2, int(th["orb_bars"]))
    min_rr = float(th["min_rr"])
    ideal_rr = float(th["ideal_rr"])

    q = quote or {}
    t00 = t00_quote or {}
    bars_list = bars or []
    n_bars = len(bars_list)

    has_quote = bool(q.get("available") and _f(q.get("price"), 0.0) > 0)
    data_sufficient = has_quote and (n_bars >= min_bars)

    t00_pct = _f(t00.get("pct"), 0.0) if t00.get("available") else 0.0
    strat = _evaluate_strategy_signals(mode, custom_rules, bars_list, t00_pct, orb_n)

    if not data_sufficient:
        missing_parts = []
        if not has_quote:
            missing_parts.append("缺少有效即時報價")
        if n_bars < min_bars:
            missing_parts.append(f"5分K僅 {n_bars}/{min_bars} 根")
        return {
            "score": None, "data_sufficient": False,
            "strategy_mode": mode, "strategy_mode_label": MODE_LABELS[mode], "strategy": strat,
            "permission": "資料不足（不進場）",
            "buy_signal": False, "buy_signal_status": "尚未成立（資料不足）",
            "sell_signal": bool(strat.get("sell_triggered")),
            "sell_signal_status": strat.get("sell_label", "資料不足"),
            "sell_reasons": [strat.get("sell_detail", "資料不足")] if strat.get("sell_triggered") else [],
            "stop": None, "target": None, "rr": None,
            "invalidation": "待資料充足後建立有效停損與失效條件",
            "reason_summary": f"資料不足：{'、'.join(missing_parts)}",
            "weights_applied": w,
            "stages": [
                {"name": "1. 預警觀察", "status": "資料不足", "detail": "、".join(missing_parts)},
                {"name": "2. 買進確認", "status": "資料不足", "detail": "K 線不足，無法確認買進訊號"},
                {"name": "3. 出場判斷", "status": "資料不足", "detail": "缺少完整高低與停損基準"},
            ],
            "factors": [
                {"key": "trend", "name": "大盤與趨勢方向", "weight": f"{w['trend']:.0f}%", "max_score": w["trend"], "score": None, "status": "資料不足", "basis": "、".join(missing_parts), "loss_reason": "資料不足，未計分"},
                {"key": "volume_vwap", "name": "量價與成交結構", "weight": f"{w['volume_vwap']:.0f}%", "max_score": w["volume_vwap"], "score": None, "status": "資料不足", "basis": "、".join(missing_parts), "loss_reason": "資料不足，未計分"},
                {"key": "key_orb", "name": "關鍵價位與 ORB 突破", "weight": f"{w['key_orb']:.0f}%", "max_score": w["key_orb"], "score": None, "status": "資料不足", "basis": "、".join(missing_parts), "loss_reason": "資料不足，未計分"},
                {"key": "indicator", "name": "技術指標與動能", "weight": f"{w['indicator']:.0f}%", "max_score": w["indicator"], "score": None, "status": "資料不足", "basis": "、".join(missing_parts), "loss_reason": "資料不足，未計分"},
                {"key": "risk_rr", "name": "波動與交易風險", "weight": f"{w['risk_rr']:.0f}%", "max_score": w["risk_rr"], "score": None, "status": "資料不足", "basis": "、".join(missing_parts), "loss_reason": "資料不足，未計分"},
            ],
        }

    last_b = bars_list[-1]
    price = _f(last_b.get("close"), _f(q.get("price"), 0.0))

    if t00_pct >= 0.25:
        mkt_dir = "偏多"
    elif t00_pct <= -0.25:
        mkt_dir = "偏空"
    else:
        mkt_dir = "盤整"

    recent_closes = [b["close"] for b in bars_list[-6:]]
    sym_trend_up = recent_closes[-1] >= recent_closes[0]
    dir_match = (mkt_dir == "偏空") if code == "00632R" else (mkt_dir == "偏多")
    env_lenient = mode in ("bottom_rebound", "range_osc", "custom")

    if dir_match and sym_trend_up:
        s_trend = w["trend"]
        st_trend = "符合"
        basis_trend = f"大盤 {mkt_dir}（{t00_pct:+.2f}%）且標的近6根走高"
        loss_trend = "無"
    elif (env_lenient and (mkt_dir != "偏空" or code == "00632R")) or dir_match or sym_trend_up:
        s_trend = round(w["trend"] * 0.6, 2)
        st_trend = "符合" if mode in ("bottom_rebound", "range_osc") and mkt_dir == "盤整" else "不符合"
        basis_trend = f"大盤 {mkt_dir}（{t00_pct:+.2f}%）｜近6根{'走高' if sym_trend_up else '走弱'}（{MODE_LABELS[mode]}）"
        loss_trend = "無" if st_trend == "符合" else "未達完全同向共振"
    else:
        s_trend = 0.0
        st_trend = "不符合"
        basis_trend = f"大盤 {mkt_dir}（{t00_pct:+.2f}%），標的近6根走弱"
        loss_trend = "大盤方向與標的走勢未順勢"

    vwap = last_b.get("vwap")
    has_vwap = vwap is not None and _f(vwap, 0.0) > 0
    vols = [max(0, _i(b.get("volume"), 0)) for b in bars_list]
    avg_vol = (sum(vols[:-1]) / max(1, len(vols) - 1)) if len(vols) > 1 else max(1, vols[-1])
    cur_vol = vols[-1]

    if not has_vwap:
        s_vol = 0.0
        st_vol = "資料不足"
        basis_vol = "缺少當日有效 VWAP 成交資料"
        loss_vol = "資料不足：無當日有效 VWAP"
    else:
        vwap_val = float(vwap)
        above_vwap = price >= vwap_val
        bar_strong = last_b["close"] >= last_b["open"]
        if above_vwap and bar_strong:
            s_vol = w["volume_vwap"]
            st_vol = "符合"
            basis_vol = f"收盤 {price:.2f} 站上 VWAP {vwap_val:.2f}、收紅｜單5分量 {cur_vol:,}"
            loss_vol = "無"
        elif above_vwap or bar_strong or (mode == "bottom_rebound" and cur_vol <= avg_vol):
            s_vol = round(w["volume_vwap"] * 0.5, 2)
            st_vol = "不符合"
            basis_vol = f"收盤 {price:.2f} vs VWAP {vwap_val:.2f}｜單5分量 {cur_vol:,}（均量 {int(avg_vol):,}）"
            loss_vol = "尚未同時站上 VWAP 並收紅轉強"
        else:
            s_vol = 0.0
            st_vol = "不符合"
            basis_vol = f"收盤 {price:.2f} 在 VWAP {vwap_val:.2f} 下方且收黑"
            loss_vol = "量價結構偏弱"

    if n_bars < orb_n + 1:
        s_orb = 0.0
        st_orb = "資料不足"
        basis_orb = f"ORB 需 {orb_n} 根開盤區間＋後續K線，目前僅 {n_bars} 根"
        loss_orb = "資料不足：開盤區間尚未完成"
    else:
        orb_slice = bars_list[:orb_n]
        orb_high = max(b["high"] for b in orb_slice)
        orb_low = min(b["low"] for b in orb_slice)
        post_orb = bars_list[orb_n:]
        broke_high = any(b["close"] > orb_high for b in post_orb)
        retest_held = (price >= orb_high * 0.998) and (last_b["low"] >= orb_high * 0.995 or last_b["close"] > orb_high)

        if broke_high and retest_held:
            s_orb = w["key_orb"]
            st_orb = "符合"
            basis_orb = f"突破 ORB 高 {orb_high:.2f} 且回測守住（現價 {price:.2f}）"
            loss_orb = "無"
        elif broke_high or (price >= orb_high) or (mode in ("bottom_rebound", "range_osc") and strat.get("alert_triggered")):
            s_orb = round(w["key_orb"] * 0.5, 2)
            st_orb = "符合" if mode in ("bottom_rebound", "range_osc") and strat.get("buy_confirmed") else "不符合"
            basis_orb = f"ORB {orb_low:.2f}~{orb_high:.2f}｜現價 {price:.2f}｜{strat.get('buy_detail')}"
            loss_orb = "無" if st_orb == "符合" else "尚未完成突破回測站穩"
        else:
            s_orb = 0.0
            st_orb = "不符合"
            basis_orb = f"ORB {orb_low:.2f}~{orb_high:.2f}｜現價 {price:.2f}"
            loss_orb = "未突破關鍵價位／未達模式觸發位階"

    m5 = last_b.get("ma5") if n_bars >= min_ma5 else None
    m10 = last_b.get("ma10") if n_bars >= min_ma10 else None
    kd_k = last_b.get("k") if n_bars >= min_kd else None
    kd_d = last_b.get("d") if n_bars >= min_kd else None

    if m5 is None or m10 is None or kd_k is None or kd_d is None:
        s_ind = 0.0
        st_ind = "資料不足"
        basis_ind = f"需 5MA({min_ma5})、10MA({min_ma10})、KD({min_kd}) 皆備"
        loss_ind = "資料不足：均線或 KD 根數不足"
    else:
        mom_up = (float(m5) >= float(m10)) and (float(kd_k) >= float(kd_d) or float(kd_k) >= 50)
        mom_weak = (float(kd_k) < float(kd_d) and float(kd_k) < 50)
        if mom_up:
            s_ind = w["indicator"]
            st_ind = "符合"
            basis_ind = f"5MA {m5:.2f} >= 10MA {m10:.2f}｜K {kd_k:.1f} / D {kd_d:.1f}"
            loss_ind = "無"
        elif not mom_weak:
            s_ind = round(w["indicator"] * 0.5, 2)
            st_ind = "不符合"
            basis_ind = f"5MA {m5:.2f} / 10MA {m10:.2f}｜K {kd_k:.1f} / D {kd_d:.1f}"
            loss_ind = "動能尚未明確轉強"
        else:
            s_ind = 0.0
            st_ind = "不符合"
            basis_ind = f"5MA {m5:.2f} / 10MA {m10:.2f}｜K {kd_k:.1f} / D {kd_d:.1f}"
            loss_ind = "動能偏弱或轉弱"

    recent_lows = [b["low"] for b in bars_list[-5:]]
    swing_low = min(recent_lows)
    tick = 0.05 if price >= 50 else 0.01
    raw_stop = min(swing_low - tick, price * 0.992)
    if raw_stop >= price:
        raw_stop = round(price - max(price * 0.006, tick * 2), 2)
    stop_p = round(max(0.01, raw_stop), 2)
    risk_pts = round(max(price - stop_p, tick), 2)

    recent_highs = [b["high"] for b in bars_list[-12:]]
    swing_high = max(recent_highs) if recent_highs else price + risk_pts * 2.0
    target_p = round(max(swing_high, price + risk_pts * ideal_rr), 2)
    reward_pts = round(max(0.0, target_p - price), 2)
    rr_ratio = round(reward_pts / risk_pts, 2) if risk_pts > 0 else 0.0

    stop_valid = (0 < stop_p < price) and (risk_pts / price <= 0.03)
    rr_ok = rr_ratio >= min_rr

    if stop_valid and rr_ratio >= ideal_rr:
        s_risk = w["risk_rr"]
        st_risk = "符合"
        basis_risk = f"停損 {stop_p:.2f}（風險 {risk_pts:.2f}）｜目標 {target_p:.2f}｜風報比 {rr_ratio:.2f}:1"
        loss_risk = "無"
    elif stop_valid and rr_ok:
        s_risk = round(w["risk_rr"] * 0.75, 2)
        st_risk = "符合"
        basis_risk = f"停損 {stop_p:.2f}（風險 {risk_pts:.2f}）｜目標 {target_p:.2f}｜風報比 {rr_ratio:.2f}:1"
        loss_risk = f"風報比 {rr_ratio:.2f} 未達理想 {ideal_rr:.1f}:1"
    else:
        s_risk = 0.0
        st_risk = "不符合"
        basis_risk = f"停損 {stop_p:.2f}（風險 {risk_pts:.2f}）｜目標 {target_p:.2f}｜風報比 {rr_ratio:.2f}:1"
        loss_risk = "停損距離不佳或風報比低於最低門檻"

    total_score = round(s_trend + s_vol + s_orb + s_ind + s_risk, 2)

    trigger_ok = bool(strat.get("buy_confirmed"))
    sell_triggered = bool(strat.get("sell_triggered"))
    buy_signal = bool(data_sufficient and trigger_ok and stop_valid and rr_ok)

    stages = [
        {"name": "1. 預警觀察", "status": "符合" if strat.get("alert_triggered") else "不符合", "detail": f"{strat.get('alert_label')} — {strat.get('alert_detail')}"},
        {"name": "2. 買進確認", "status": "符合" if trigger_ok else "不符合", "detail": f"{strat.get('buy_label')} — {strat.get('buy_detail')}"},
        {"name": "3. 出場判斷", "status": "符合" if sell_triggered else "不符合", "detail": f"{strat.get('sell_label')} — {strat.get('sell_detail')}"},
    ]

    mandatory_gates = [
        {"name": "行情資料完整且即時", "passed": True, "status": "符合", "detail": f"5分K {n_bars} 根（門檻 {min_bars}）"},
        {"name": f"[{MODE_LABELS[mode]}] 買進訊號確認", "passed": trigger_ok, "status": "符合" if trigger_ok else "不符合", "detail": strat.get("buy_detail")},
        {"name": "合理停損位置", "passed": stop_valid, "status": "符合" if stop_valid else "不符合", "detail": f"停損 {stop_p:.2f}"},
        {"name": f"預期風報比 >= {min_rr:.1f}", "passed": rr_ok, "status": "符合" if rr_ok else "不符合", "detail": f"風報比 {rr_ratio:.2f}:1"},
    ]

    failed_gates = [g["name"] for g in mandatory_gates if not g["passed"]]
    if buy_signal:
        permission = f"可考慮進場（{MODE_LABELS[mode]} 訊號與必要條件皆通過）"
        reason_summary = f"[{MODE_LABELS[mode]}] 買進確認與風報比 {rr_ratio:.2f}:1 皆達標"
    elif sell_triggered:
        permission = f"留意賣出／出場訊號（{strat.get('sell_label')}）"
        reason_summary = f"[{MODE_LABELS[mode]}] 觸發賣出訊號：{strat.get('sell_detail')}"
    elif strat.get("alert_triggered"):
        permission = f"預警觀察中（{strat.get('alert_label')}，尚未買進確認）"
        reason_summary = f"[{MODE_LABELS[mode]}] 處於預警階段：{strat.get('alert_detail')}"
    elif failed_gates:
        permission = f"不進場（高分亦不可抵銷：{'、'.join(failed_gates)}）" if total_score >= 65 else "觀望／不進場"
        reason_summary = f"[{MODE_LABELS[mode]}] 總分 {total_score:.1f}/100，未通過：{'、'.join(failed_gates)}"
    else:
        permission = "觀望"
        reason_summary = f"[{MODE_LABELS[mode]}] 總分 {total_score:.1f}/100，等待訊號確認"

    factors = [
        {"key": "trend", "name": "大盤與趨勢方向", "weight": f"{w['trend']:.0f}%", "max_score": w["trend"], "score": s_trend, "status": st_trend, "basis": basis_trend, "loss_reason": loss_trend},
        {"key": "volume_vwap", "name": "量價與成交結構", "weight": f"{w['volume_vwap']:.0f}%", "max_score": w["volume_vwap"], "score": s_vol, "status": st_vol, "basis": basis_vol, "loss_reason": loss_vol},
        {"key": "key_orb", "name": "關鍵價位與 ORB 突破", "weight": f"{w['key_orb']:.0f}%", "max_score": w["key_orb"], "score": s_orb, "status": st_orb, "basis": basis_orb, "loss_reason": loss_orb},
        {"key": "indicator", "name": "技術指標與動能", "weight": f"{w['indicator']:.0f}%", "max_score": w["indicator"], "score": s_ind, "status": st_ind, "basis": basis_ind, "loss_reason": loss_ind},
        {"key": "risk_rr", "name": "波動與交易風險", "weight": f"{w['risk_rr']:.0f}%", "max_score": w["risk_rr"], "score": s_risk, "status": st_risk, "basis": basis_risk, "loss_reason": loss_risk},
    ]

    return {
        "score": total_score, "data_sufficient": True,
        "strategy_mode": mode, "strategy_mode_label": MODE_LABELS[mode], "strategy": strat,
        "permission": permission,
        "buy_signal": buy_signal, "buy_signal_status": strat.get("buy_label", "尚未成立"),
        "sell_signal": sell_triggered, "sell_signal_status": strat.get("sell_label", "無賣出訊號"),
        "sell_reasons": [strat.get("sell_detail")] if sell_triggered else [],
        "stop": stop_p, "target": target_p, "rr": rr_ratio,
        "invalidation": f"跌破停損 {stop_p:.2f} 或觸發[{MODE_LABELS[mode]}]賣出訊號視為原多方結構失效",
        "reason_summary": reason_summary,
        "weights_applied": w,
        "stages": stages,
        "factors": factors,
    }


def _build_snapshot(now_dt, cfg):
    _ensure_session_day(now_dt)
    live_error = fetch_twse_live(now_dt)

    history_5d = {}
    today_charts = {}
    for code in ALL_CODES:
        h5 = fetch_yahoo_5d_5m(code, now_dt)
        rows = h5.get("rows") or []
        history_5d[code] = {
            "fetched_at": h5.get("fetched_at", "-"),
            "effective_date": h5.get("effective_date", "-"),
            "source": h5.get("source", "Yahoo Finance"),
            "status": h5.get("status", "待抓取"),
            "rows": rows,
        }

        tw_bars = [b for b in (mem_today_5m.get(code) or []) if (b.get("short_time") or "09:00") <= "13:30"]
        mem_today_5m[code] = tw_bars

        y_day_bars = []
        if rows:
            last_d = rows[-1].get("date")
            y_day_bars = [b for b in rows if b.get("date") == last_d and (b.get("short_time") or "09:00") <= "13:30"]

        if tw_bars and len(tw_bars) >= 6:
            chosen_today, vwap_val = _enrich_bars(tw_bars)
            src_note = "TWSE 盤中動態(鎖定13:30)"
        elif y_day_bars:
            merged = list(y_day_bars)
            by_t = {x["time"]: x for x in merged}
            for tb in tw_bars:
                by_t[tb["time"]] = tb
            merged = sorted(by_t.values(), key=lambda x: x["time"])
            chosen_today, vwap_val = _enrich_bars(merged)
            src_note = f"{y_day_bars[-1]['date']} 完整5分K + 動態更新"
        elif tw_bars:
            chosen_today, vwap_val = _enrich_bars(tw_bars)
            src_note = "TWSE 盤中動態"
        else:
            chosen_today = []
            vwap_val = None
            src_note = mem_last_fetch[code]["status"]

        today_charts[code] = {
            "bars_5m": chosen_today,
            "ticks": list(mem_today_ticks.get(code) or []),
            "vwap": vwap_val,
            "status": src_note,
            "fetch_time": now_dt.strftime("%H:%M:%S"),
        }

    for code in TW_CODES:
        q = mem_quotes.get(code) or {}
        if (not q.get("available") or not q.get("price")) and today_charts[code]["bars_5m"]:
            t_bars_c = today_charts[code]["bars_5m"]
            last_b = t_bars_c[-1]
            first_b = t_bars_c[0]
            h_rows = history_5d[code]["rows"]
            prev_c = first_b["open"]
            if h_rows:
                dates = sorted(set(b.get("date") for b in h_rows if b.get("date")))
                if len(dates) >= 2:
                    prev_day_bars = [b for b in h_rows if b.get("date") == dates[-2]]
                    if prev_day_bars:
                        prev_c = prev_day_bars[-1]["close"]
            pct = ((last_b["close"] - prev_c) / prev_c * 100.0) if prev_c > 0 else 0.0
            mem_quotes[code] = {
                "code": code,
                "name": CODE_NAMES.get(code, code),
                "price": last_b["close"],
                "open": first_b["open"],
                "yesterday": round(prev_c, 2),
                "pct": round(pct, 2),
                "high": max(b["high"] for b in t_bars_c),
                "low": min(b["low"] for b in t_bars_c),
                "volume": last_b["volume"],
                "trade_time": last_b["time"],
                "fetch_time": now_dt.strftime("%H:%M:%S"),
                "vwap": last_b["vwap"],
                "available": True,
                "health": {
                    "trade_time": last_b["time"],
                    "fetch_time": now_dt.strftime("%H:%M:%S"),
                    "status": "雲端/完整5分K參考",
                    "source": history_5d[code]["source"],
                    "error": live_error,
                },
            }

    t00_q = mem_quotes.get("t00") or {}
    decisions = {}
    for sym in TARGET_SELECTABLE:
        sym_bars = today_charts.get(sym, {}).get("bars_5m") or []
        decisions[sym] = evaluate_v12(sym, sym_bars, mem_quotes.get(sym), t00_q, cfg)

    mem_eval_logs.append({
        "timestamp": now_dt.strftime("%Y-%m-%d %H:%M:%S"),
        "session_date": mem_session_date,
        "strategy_mode": cfg.get("strategy_mode"),
        "weights": decisions.get("0050", {}).get("weights_applied", cfg["weights"]),
        "summary": {
            sym: {
                "score": decisions[sym]["score"],
                "data_sufficient": decisions[sym]["data_sufficient"],
                "buy_signal": decisions[sym]["buy_signal"],
                "sell_signal": decisions[sym]["sell_signal"],
                "rr": decisions[sym]["rr"],
                "permission": decisions[sym]["permission"],
            }
            for sym in TARGET_SELECTABLE
        },
    })
    if len(mem_eval_logs) > 200:
        mem_eval_logs.pop(0)

    return {
        "ok": True,
        "storage": "雲端背景自動同步（Asia/Taipei｜手機開啟直接讀取快取）",
        "session_date": mem_session_date,
        "timestamp": now_dt.strftime("%Y-%m-%d %H:%M:%S"),
        "live_error": live_error,
        "config": cfg,
        "quotes": mem_quotes,
        "today_charts": today_charts,
        "history_5d": history_5d,
        "decisions": decisions,
        "eval_logs_count": len(mem_eval_logs),
    }


def refresh_cache_now(cfg=None):
    global cached_snapshot, last_snapshot_ts
    dt = now_tw()
    with state_lock:
        use_cfg = cfg or active_cfg
        snap = _build_snapshot(dt, use_cfg)
        cached_snapshot = snap
        last_snapshot_ts = time.time()
        return snap


def _is_tw_market_window(dt):
    if dt.weekday() >= 5:
        return False
    mins = dt.hour * 60 + dt.minute
    return (8 * 60 + 45) <= mins <= (13 * 60 + 40)


def _background_worker():
    while True:
        try:
            dt = now_tw()
            interval = 20 if _is_tw_market_window(dt) else 180
            refresh_cache_now()
            time.sleep(interval)
        except Exception:
            time.sleep(30)


worker_thread = threading.Thread(target=_background_worker, daemon=True)
worker_thread.start()


def _parse_cfg_from_request():
    if not request.args:
        with state_lock:
            return {
                "strategy_mode": active_cfg["strategy_mode"],
                "custom_rules": dict(active_cfg["custom_rules"]),
                "weights": dict(active_cfg["weights"]),
                "thresholds": dict(active_cfg["thresholds"]),
            }

    mode = (request.args.get("strategy_mode") or DEFAULT_CONFIG["strategy_mode"]).strip()
    if mode not in STRATEGY_MODES:
        mode = DEFAULT_CONFIG["strategy_mode"]

    cr = dict(DEFAULT_CONFIG["custom_rules"])
    for k in cr:
        if request.args.get(f"cr_{k}") is not None:
            cr[k] = _b(request.args.get(f"cr_{k}"), cr[k])

    w = dict(DEFAULT_CONFIG["weights"])
    th = dict(DEFAULT_CONFIG["thresholds"])
    for k in w:
        if request.args.get(f"w_{k}") is not None:
            w[k] = _f(request.args.get(f"w_{k}"), w[k])
    for k in th:
        if request.args.get(f"th_{k}") is not None:
            th[k] = _f(request.args.get(f"th_{k}"), th[k])

    parsed = {
        "strategy_mode": mode,
        "custom_rules": cr,
        "weights": _normalize_weights(w),
        "thresholds": th,
    }
    with state_lock:
        active_cfg.clear()
        active_cfg.update(parsed)
    return parsed


@app.route("/api/online")
def api_online():
    cfg = _parse_cfg_from_request()
    with state_lock:
        snap = cached_snapshot
        age = time.time() - last_snapshot_ts if cached_snapshot else 9999

    # 若快取尚未建立或策略參數剛被變更，立刻重算一次；一般開啟直接秒回快取
    if snap is None or snap.get("config", {}).get("strategy_mode") != cfg["strategy_mode"] or age > 45:
        snap = refresh_cache_now(cfg)
    return jsonify(snap)


@app.route("/healthz")
def healthz():
    return jsonify({"ok": True, "time": now_tw().strftime("%Y-%m-%d %H:%M:%S")})


@app.route("/manifest.json")
def manifest():
    return send_from_directory(BASE_DIR, "manifest.json", mimetype="application/manifest+json")


@app.route("/m")
def mobile():
    return send_from_directory(BASE_DIR, "mobile.html")


@app.route("/")
def index():
    ua = (request.headers.get("User-Agent") or "").lower()
    if "android" in ua or "mobile" in ua:
        return send_from_directory(BASE_DIR, "mobile.html")
    return send_from_directory(BASE_DIR, "dashboard.html")


if __name__ == "__main__":
    port = int(os.environ.get("PORT", "5000"))
    refresh_cache_now()
    print(f"看盤與決策系統 V1.2（雲端秒開版）已啟動：http://0.0.0.0:{port}/m")
    app.run(host="0.0.0.0", port=port, debug=False)
```[cite: 2]

---

### 2. Android 手機秒開版介面 `mobile.html` 與 PWA 設定 `manifest.json`

`mobile.html` 保留了你原本所有的核心功能（`2330`、`0050`、`00631L`、`00632R`、`1802` 切換、大盤 `t00` 與 `SOX` 摘要、策略模式與自訂條件、權重／門檻、手續費與證交稅試算、5 分 K + 均線/VWAP + KD 圖表、多空訊號與 5 大因子評估），但把版面改成**手機單手垂直滑動＋底部快捷分頁**，打開就直接讀快取秒出畫面[cite: 1, 2]。

#### `mobile.html`
```html
<!DOCTYPE html>
<html lang="zh-Hant">
<head>
  <meta charset="UTF-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1.0, maximum-scale=1.0, user-scalable=no" />
  <meta name="theme-color" content="#0b1017" />
  <link rel="manifest" href="/manifest.json" />
  <title>台股決策 Mobile</title>
  <style>
    :root {
      --bg: #0b1017; --panel: #131b26; --panel-2: #192332;
      --text: #e8eff8; --muted: #93a3b8; --up: #ef4444; --down: #22c55e;
      --accent: #38bdf8; --line: #283648;
    }
    * { box-sizing: border-box; -webkit-tap-highlight-color: transparent; }
    body {
      margin: 0; padding: 10px 10px 74px 10px;
      font-family: "Microsoft JhengHei", "PingFang TC", sans-serif;
      background: var(--bg); color: var(--text); font-size: 13px;
    }
    .up { color: var(--up); } .down { color: var(--down); }
    .tag-ok { color: #86efac; } .tag-warn { color: #fcd34d; } .tag-err { color: #fca5a5; }

    .m-head {
      display: flex; justify-content: space-between; align-items: center; gap: 8px;
      margin-bottom: 8px;
    }
    .m-title { font-size: 16px; font-weight: 800; }
    .m-sub { font-size: 11px; color: var(--muted); }

    .idx-strip {
      display: grid; grid-template-columns: repeat(3, 1fr); gap: 6px; margin-bottom: 8px;
    }
    .idx-box {
      background: var(--panel); border: 1px solid var(--line); border-radius: 8px; padding: 6px 8px;
    }
    .idx-name { font-size: 11px; color: var(--muted); }
    .idx-val { font-size: 13px; font-weight: 800; margin-top: 2px; }

    .sym-scroll {
      display: flex; gap: 6px; overflow-x: auto; padding-bottom: 4px; margin-bottom: 8px;
      scrollbar-width: none;
    }
    .sym-scroll::-webkit-scrollbar { display: none; }
    .sym-pill {
      flex: 0 0 auto; min-width: 108px;
      background: var(--panel-2); border: 1px solid var(--line); border-radius: 9px;
      padding: 7px 9px; color: var(--text); text-align: left;
    }
    .sym-pill.active {
      border-color: var(--accent); background: #13283f; box-shadow: 0 0 0 1px rgba(56,189,248,0.45);
    }
    .sym-pill-top { display: flex; justify-content: space-between; font-size: 12px; font-weight: 700; }
    .sym-pill-px { font-size: 15px; font-weight: 800; margin-top: 2px; }

    .card {
      background: var(--panel); border: 1px solid var(--line); border-radius: 10px;
      padding: 10px; margin-bottom: 8px;
    }
    .card-title { font-size: 13.5px; font-weight: 800; margin-bottom: 6px; display: flex; justify-content: space-between; align-items: center; }
    canvas { width: 100%; background: #090e14; border: 1px solid var(--line); border-radius: 8px; display: block; }
    #mMainCv { height: 220px; }
    #mKdCv { height: 105px; margin-top: 6px; }

    .btn-row { display: flex; flex-wrap: wrap; gap: 5px; margin-bottom: 6px; }
    .btn {
      padding: 5px 8px; border-radius: 7px; border: 1px solid #39506d;
      background: #203046; color: #e2e8f0; font-size: 11.5px; font-weight: 700;
    }
    .btn.active { background: #0284c7; border-color: #7dd3fc; color: #fff; }

    .chk-group { display: flex; flex-wrap: wrap; gap: 5px; }
    .chk-pill {
      display: inline-flex; align-items: center; gap: 4px; padding: 4px 7px;
      border-radius: 6px; background: #1e2d42; border: 1px solid #354c68; font-size: 11px; font-weight: 700;
    }
    .chk-pill:has(input:checked) { background: rgba(56,189,248,0.2); border-color: #38bdf8; color: #bae6fd; }

    .badge { display: inline-block; padding: 2px 7px; border-radius: 999px; font-size: 11px; font-weight: 800; }
    .b-bull { background: rgba(239,68,68,0.25); color: #fecaca; border: 1px solid #ef4444; }
    .b-bear { background: rgba(34,197,94,0.25); color: #bbf7d0; border: 1px solid #22c55e; }
    .b-side { background: rgba(250,204,21,0.22); color: #fef08a; border: 1px solid #facc15; }
    .b-nd { background: rgba(148,163,184,0.2); color: #cbd5e1; border: 1px solid #64748b; }

    .sig-row { display: flex; justify-content: space-between; align-items: center; gap: 6px; padding: 5px 0; border-bottom: 1px dashed rgba(148,163,184,0.16); }
    .sig-row:last-child { border-bottom: none; }
    .f-item { background: var(--panel-2); border: 1px solid var(--line); border-radius: 8px; padding: 7px 8px; margin-top: 6px; font-size: 11.5px; }

    .form-2 { display: grid; grid-template-columns: 1fr 1fr; gap: 6px; margin-bottom: 6px; }
    .param-5 { display: grid; grid-template-columns: repeat(5, 1fr); gap: 4px; margin-bottom: 6px; }
    .param-4 { display: grid; grid-template-columns: repeat(4, 1fr); gap: 4px; margin-bottom: 6px; }
    input[type="number"], select {
      width: 100%; padding: 5px 6px; border-radius: 6px; border: 1px solid #395273;
      background: #0f1722; color: #f8fafc; font-size: 12px; font-weight: 700;
    }

    .tab-page { display: none; }
    .tab-page.active { display: block; }

    .bottom-nav {
      position: fixed; left: 0; right: 0; bottom: 0; height: 56px;
      background: #0f1722; border-top: 1px solid var(--line);
      display: grid; grid-template-columns: repeat(3, 1fr); z-index: 30;
    }
    .nav-btn {
      background: none; border: none; color: var(--muted); font-size: 12px; font-weight: 800;
      display: flex; flex-direction: column; align-items: center; justify-content: center; gap: 2px;
    }
    .nav-btn.active { color: var(--accent); background: rgba(56,189,248,0.08); }
  </style>
</head>
<body>
  <div class="m-head">
    <div>
      <div class="m-title">台股決策 Mobile</div>
      <div class="m-sub" id="mClock">載入快取中...</div>
    </div>
    <button class="btn" onclick="fetchOnline(true)">立即同步</button>
  </div>

  <div class="idx-strip" id="idxStrip"></div>
  <div class="sym-scroll" id="symScroll"></div>

  <!-- 分頁 1：看盤與訊號 -->
  <div class="tab-page active" id="page-chart">
    <div class="card">
      <div class="card-title">
        <span id="mChartTitle">元大台灣50 / 0050 5分K</span>
        <span class="m-sub" id="mChartMeta">-</span>
      </div>
      <div class="btn-row">
        <button class="btn active" id="mm-live" onclick="pickMode('live')">動態5分K</button>
        <button class="btn" id="mm-today" onclick="pickMode('today')">當天5分K</button>
        <button class="btn" id="mm-hist" onclick="pickMode('hist')">近5日5分K</button>
      </div>
      <div class="chk-group" style="margin-bottom:6px;">
        <label class="chk-pill"><input type="checkbox" id="mk-k" checked onchange="renderAll()" /> K線</label>
        <label class="chk-pill"><input type="checkbox" id="mk-m5" checked onchange="renderAll()" /> 5MA</label>
        <label class="chk-pill"><input type="checkbox" id="mk-m10" checked onchange="renderAll()" /> 10MA</label>
        <label class="chk-pill"><input type="checkbox" id="mk-vw" checked onchange="renderAll()" /> VWAP</label>
        <label class="chk-pill"><input type="checkbox" id="mk-vol" checked onchange="renderAll()" /> 量</label>
      </div>
      <canvas id="mMainCv" width="520" height="220"></canvas>
      <div class="m-sub" id="mBarInfo" style="margin-top:5px;">點選或滑動 K 線檢視單根數值</div>
      <canvas id="mKdCv" width="520" height="105"></canvas>
      <div class="m-sub" id="mKdInfo" style="margin-top:4px;">KD(9,3,3) -</div>
    </div>

    <div class="card">
      <div class="card-title">
        <span id="mEvalTitle">訊號與決策評估</span>
        <span id="mBuyBadge"></span>
      </div>
      <div id="mStages"></div>
      <div class="m-sub" id="mSellLine" style="margin-top:6px;"></div>
      <div id="mSummary" style="margin-top:7px; padding-top:7px; border-top:1px solid var(--line); line-height:1.5;"></div>
      <div id="mFactors"></div>
    </div>
  </div>

  <!-- 分頁 2：策略與參數 -->
  <div class="tab-page" id="page-strategy">
    <div class="card">
      <div class="card-title">操作策略模式</div>
      <div class="m-sub" id="mStratDesc" style="margin-bottom:6px;"></div>
      <div class="btn-row" id="mModeBtns">
        <button class="btn active" data-mode="bottom_rebound" onclick="pickStrategy('bottom_rebound')">跌底反彈</button>
        <button class="btn" data-mode="top_reversal" onclick="pickStrategy('top_reversal')">高點反轉</button>
        <button class="btn" data-mode="breakout_chase" onclick="pickStrategy('breakout_chase')">突破追價</button>
        <button class="btn" data-mode="pullback_support" onclick="pickStrategy('pullback_support')">回測支撐</button>
        <button class="btn" data-mode="range_osc" onclick="pickStrategy('range_osc')">區間震盪</button>
        <button class="btn" data-mode="custom" onclick="pickStrategy('custom')">自訂</button>
      </div>
      <div id="mCustomBox" style="display:none; margin-top:6px;">
        <div class="chk-group">
          <label class="chk-pill"><input type="checkbox" id="mcr-vwap" checked onchange="fetchOnline(true)" /> 站上 VWAP</label>
          <label class="chk-pill"><input type="checkbox" id="mcr-break" onchange="fetchOnline(true)" /> 突破高點/ORB</label>
          <label class="chk-pill"><input type="checkbox" id="mcr-low" checked onchange="fetchOnline(true)" /> 接近低點止跌</label>
          <label class="chk-pill"><input type="checkbox" id="mcr-kd" checked onchange="fetchOnline(true)" /> KD 金叉/偏多</label>
          <label class="chk-pill"><input type="checkbox" id="mcr-evwap" checked onchange="fetchOnline(true)" /> [出場] 跌破 VWAP</label>
          <label class="chk-pill"><input type="checkbox" id="mcr-ekd" checked onchange="fetchOnline(true)" /> [出場] 高檔 KD 死叉</label>
          <label class="chk-pill"><input type="checkbox" id="mcr-ehigh" checked onchange="fetchOnline(true)" /> [出場] 高檔遇壓轉弱</label>
        </div>
      </div>
    </div>

    <div class="card">
      <div class="card-title">
        <span>權重與必要條件參數</span>
        <div style="display:flex;gap:4px;">
          <button class="btn active" onclick="fetchOnline(true)">套用</button>
          <button class="btn" onclick="resetParams()">還原</button>
        </div>
      </div>
      <div class="param-5">
        <div><span class="m-sub">趨勢</span><input id="mp-wt" type="number" value="25" /></div>
        <div><span class="m-sub">量價</span><input id="mp-wv" type="number" value="25" /></div>
        <div><span class="m-sub">ORB</span><input id="mp-wo" type="number" value="20" /></div>
        <div><span class="m-sub">動能</span><input id="mp-wi" type="number" value="10" /></div>
        <div><span class="m-sub">風報</span><input id="mp-wr" type="number" value="20" /></div>
      </div>
      <div class="param-4">
        <div><span class="m-sub">最少K</span><input id="mp-tb" type="number" value="20" /></div>
        <div><span class="m-sub">最低RR</span><input id="mp-tr" type="number" step="0.1" value="1.5" /></div>
        <div><span class="m-sub">理想RR</span><input id="mp-ti" type="number" step="0.1" value="2.0" /></div>
        <div><span class="m-sub">ORB根</span><input id="mp-to" type="number" value="6" /></div>
      </div>
      <div class="m-sub" id="mLogCount">累積評估紀錄：0 筆</div>
    </div>
  </div>

  <!-- 分頁 3：成本與損益試算 -->
  <div class="tab-page" id="page-calc">
    <div class="card">
      <div class="card-title">
        <span>進場成本與出場試算</span>
        <span class="m-sub" id="mCalcSym">0050</span>
      </div>
      <div class="form-2">
        <div><span class="m-sub">張數</span><input id="mc-lots" type="number" min="1" value="1" oninput="recalc()" /></div>
        <div><span class="m-sub">進場價（<a href="javascript:void(0)" style="color:#7dd3fc;" onclick="syncPrice(true)">帶入現價</a>）</span><input id="mc-px" type="number" step="0.01" oninput="recalc()" /></div>
      </div>
      <div class="form-2">
        <div><span class="m-sub">手續費折數</span><input id="mc-disc" type="number" step="0.01" value="0.28" oninput="recalc()" /></div>
        <div>
          <span class="m-sub">證交稅率</span>
          <select id="mc-tax" onchange="recalc()">
            <option value="0.001">ETF (0.1%)</option>
            <option value="0.0015">現股當沖 (0.15%)</option>
            <option value="0.003">一般股票 (0.3%)</option>
          </select>
        </div>
      </div>
      <div id="mc-out" style="background:var(--panel-2);border:1px solid var(--line);border-radius:8px;padding:8px;line-height:1.55;"></div>
    </div>
  </div>

  <nav class="bottom-nav">
    <button class="nav-btn active" id="nav-chart" onclick="switchTab('chart')"><span>走勢與訊號</span></button>
    <button class="nav-btn" id="nav-strategy" onclick="switchTab('strategy')"><span>策略參數</span></button>
    <button class="nav-btn" id="nav-calc" onclick="switchTab('calc')"><span>成本試算</span></button>
  </nav>

  <script>
    let dataObj = null;
    let curSym = "0050";
    let curMode = "live";
    let curStrategy = "bottom_rebound";
    let pickIdx = null;
    let lastAutoSym = null;

    const SYM_LABELS = {
      "2330": "台積電",
      "0050": "元大50",
      "00631L": "正2",
      "00632R": "反1",
      "1802": "台玻",
    };
    const STRAT_DESC = {
      bottom_rebound: "跌底反彈：止跌、測底成功、反彈｜出場：反彈遇壓、轉弱",
      top_reversal: "高點反轉：回落支撐、止跌｜出場：測高失敗、轉弱",
      breakout_chase: "突破追價：放量突破、站穩｜出場：跌破突破位",
      pullback_support: "回測支撐：回測成功、轉強｜出場：支撐失守",
      range_osc: "區間震盪：近低止跌｜出場：近高轉弱",
      custom: "自訂條件模式",
    };

    function switchTab(tab) {
      ["chart", "strategy", "calc"].forEach(t => {
        document.getElementById(`page-${t}`).classList.toggle("active", t === tab);
        document.getElementById(`nav-${t}`).classList.toggle("active", t === tab);
      });
      if (tab === "chart") renderAll();
      if (tab === "calc") recalc();
    }

    function badge(txt = "") {
      if (!txt || txt.includes("資料不足")) return `<span class="badge b-nd">${txt || "資料不足"}</span>`;
      if (txt.includes("偏多") || txt.includes("金叉") || txt.includes("高檔鈍化") || txt.includes("符合") || txt.includes("確認"))
        return `<span class="badge b-bull">${txt}</span>`;
      if (txt.includes("偏空") || txt.includes("死叉") || txt.includes("低檔鈍化") || txt.includes("不符合") || txt.includes("賣出"))
        return `<span class="badge b-bear">${txt}</span>`;
      return `<span class="badge b-side">${txt}</span>`;
    }

    function pickSym(s) {
      curSym = s;
      pickIdx = null;
      syncPrice(true);
      renderAll();
    }

    function pickMode(m) {
      curMode = m;
      pickIdx = null;
      ["live", "today", "hist"].forEach(x => document.getElementById(`mm-${x}`).classList.toggle("active", x === m));
      renderAll();
    }

    function pickStrategy(mode) {
      curStrategy = mode;
      document.querySelectorAll("#mModeBtns .btn").forEach(b => b.classList.toggle("active", b.dataset.mode === mode));
      document.getElementById("mCustomBox").style.display = mode === "custom" ? "block" : "none";
      document.getElementById("mStratDesc").textContent = STRAT_DESC[mode] || "";
      fetchOnline(true);
    }

    function resetParams() {
      document.getElementById("mp-wt").value = 25;
      document.getElementById("mp-wv").value = 25;
      document.getElementById("mp-wo").value = 20;
      document.getElementById("mp-wi").value = 10;
      document.getElementById("mp-wr").value = 20;
      document.getElementById("mp-tb").value = 20;
      document.getElementById("mp-tr").value = 1.5;
      document.getElementById("mp-ti").value = 2.0;
      document.getElementById("mp-to").value = 6;
      pickStrategy("bottom_rebound");
    }

    function buildQuery() {
      return new URLSearchParams({
        strategy_mode: curStrategy,
        cr_entry_above_vwap: document.getElementById("mcr-vwap")?.checked ? "1" : "0",
        cr_entry_break_high: document.getElementById("mcr-break")?.checked ? "1" : "0",
        cr_entry_near_low: document.getElementById("mcr-low")?.checked ? "1" : "0",
        cr_entry_kd_golden: document.getElementById("mcr-kd")?.checked ? "1" : "0",
        cr_exit_below_vwap: document.getElementById("mcr-evwap")?.checked ? "1" : "0",
        cr_exit_kd_dead: document.getElementById("mcr-ekd")?.checked ? "1" : "0",
        cr_exit_near_high: document.getElementById("mcr-ehigh")?.checked ? "1" : "0",
        w_trend: document.getElementById("mp-wt")?.value || 25,
        w_volume_vwap: document.getElementById("mp-wv")?.value || 25,
        w_key_orb: document.getElementById("mp-wo")?.value || 20,
        w_indicator: document.getElementById("mp-wi")?.value || 10,
        w_risk_rr: document.getElementById("mp-wr")?.value || 20,
        th_min_bars_eval: document.getElementById("mp-tb")?.value || 20,
        th_min_rr: document.getElementById("mp-tr")?.value || 1.5,
        th_ideal_rr: document.getElementById("mp-ti")?.value || 2.0,
        th_orb_bars: document.getElementById("mp-to")?.value || 6,
      }).toString();
    }

    function getSeries() {
      if (!dataObj) return [];
      const rows = curMode === "hist"
        ? (dataObj.history_5d?.[curSym]?.rows || [])
        : (dataObj.today_charts?.[curSym]?.bars_5m || []);
      return curMode === "hist" ? rows.slice(-120) : rows;
    }

    function syncPrice(force = false) {
      const q = dataObj?.quotes?.[curSym];
      const el = document.getElementById("mc-px");
      if (!q || !q.price) return;
      if (force || !el.value || lastAutoSym !== curSym) {
        el.value = Number(q.price).toFixed(2);
        lastAutoSym = curSym;
      }
    }

    function recalc() {
      document.getElementById("mCalcSym").textContent = `${SYM_LABELS[curSym] || curSym} (${curSym})`;
      syncPrice(false);
      const d = dataObj?.decisions?.[curSym];
      const entry = Number(document.getElementById("mc-px").value || 0);
      const lots = Number(document.getElementById("mc-lots").value || 0);
      const shares = lots * 1000;
      const disc = Number(document.getElementById("mc-disc").value || 1);
      const tax = Number(document.getElementById("mc-tax").value || 0.001);
      const fee = 0.001425 * disc;
      if (shares <= 0 || entry <= 0) {
        document.getElementById("mc-out").innerHTML = "請輸入有效張數與價格";
        return;
      }
      const cost = entry * shares * (1 + fee);
      const be = (entry * (1 + fee)) / (1 - fee - tax);
      const stopP = typeof d?.stop === "number" ? d.stop : Number((entry * 0.992).toFixed(2));
      const tgtP = typeof d?.target === "number" ? d.target : Number((entry * 1.016).toFixed(2));
      const loss = stopP * shares * (1 - fee - tax) - cost;
      const win = tgtP * shares * (1 - fee - tax) - cost;
      document.getElementById("mc-out").innerHTML = `
        <div><b>買進成本：</b>$${Math.round(cost).toLocaleString()}｜<b>兩平價：</b>$${be.toFixed(2)}</div>
        <div style="margin-top:4px;">停損 ${stopP.toFixed(2)}：<span class="down"><b>$${Math.round(loss).toLocaleString()}</b></span>｜停利 ${tgtP.toFixed(2)}：<span class="up"><b>+$${Math.round(win).toLocaleString()}</b></span></div>
      `;
    }

    function drawMain(bars) {
      const cv = document.getElementById("mMainCv");
      const ctx = cv.getContext("2d");
      const w = cv.width, h = cv.height;
      ctx.clearRect(0, 0, w, h);
      if (!bars.length) {
        ctx.fillStyle = "#93a3b8"; ctx.font = "13px sans-serif"; ctx.textAlign = "center";
        ctx.fillText("尚無 5 分 K 資料", w / 2, h / 2); ctx.textAlign = "left";
        return;
      }
      const padL = 8, padR = 64, padT = 10, padB = 18;
      const showVol = document.getElementById("mk-vol").checked;
      const volH = showVol ? 32 : 0;
      const ph = h - padT - padB - volH - (showVol ? 6 : 0);
      const pw = w - padL - padR;
      const highs = bars.map(b => b.high), lows = bars.map(b => b.low);
      const maxP = Math.max(...highs), minP = Math.min(...lows), span = Math.max(maxP - minP, 0.01);
      const toY = v => padT + ph - ((v - minP) / span) * ph;

      ctx.font = "bold 10px sans-serif";
      ctx.fillStyle = "#fca5a5"; ctx.fillText(maxP.toFixed(2), padL + pw + 4, padT + 9);
      ctx.fillStyle = "#86efac"; ctx.fillText(minP.toFixed(2), padL + pw + 4, padT + ph);

      const stepX = pw / bars.length, cw = Math.max(2, Math.min(7, stepX * 0.62));
      if (document.getElementById("mk-k").checked) {
        bars.forEach((b, i) => {
          const cx = padL + i * stepX + stepX / 2;
          const col = b.close >= b.open ? "#ef4444" : "#22c55e";
          ctx.strokeStyle = col; ctx.beginPath(); ctx.moveTo(cx, toY(b.high)); ctx.lineTo(cx, toY(b.low)); ctx.stroke();
          ctx.fillStyle = col;
          ctx.fillRect(cx - cw / 2, Math.min(toY(b.open), toY(b.close)), cw, Math.max(1.5, Math.abs(toY(b.close) - toY(b.open))));
        });
      }
      const drawLine = (key, col, dash = []) => {
        ctx.strokeStyle = col; ctx.lineWidth = 1.4; ctx.setLineDash(dash); ctx.beginPath(); let st = false;
        bars.forEach((b, i) => {
          if (b[key] == null) return;
          const x = padL + i * stepX + stepX / 2, y = toY(b[key]);
          if (!st) { ctx.moveTo(x, y); st = true; } else ctx.lineTo(x, y);
        });
        ctx.stroke(); ctx.setLineDash([]);
      };
      if (document.getElementById("mk-m5").checked) drawLine("ma5", "#facc15");
      if (document.getElementById("mk-m10").checked) drawLine("ma10", "#c084fc");
      if (document.getElementById("mk-vw").checked) drawLine("vwap", "#fb923c", [3, 2]);

      if (showVol) {
        const maxV = Math.max(...bars.map(b => b.volume || 0), 1), vTop = padT + ph + 6;
        bars.forEach((b, i) => {
          const vh = ((b.volume || 0) / maxV) * volH, cx = padL + i * stepX + stepX / 2;
          ctx.fillStyle = b.close >= b.open ? "rgba(239,68,68,0.45)" : "rgba(34,197,94,0.45)";
          ctx.fillRect(cx - cw / 2, vTop + volH - vh, cw, Math.max(1, vh));
        });
      }

      const idx = pickIdx !== null && bars[pickIdx] ? pickIdx : bars.length - 1;
      const b = bars[idx];
      const cx = padL + idx * stepX + stepX / 2;
      ctx.strokeStyle = "#facc15"; ctx.setLineDash([3, 3]); ctx.beginPath(); ctx.moveTo(cx, padT); ctx.lineTo(cx, h - padB); ctx.stroke(); ctx.setLineDash([]);
      document.getElementById("mBarInfo").innerHTML =
        `<b>${b.time}</b>｜開 ${Number(b.open).toFixed(2)} 高 ${Number(b.high).toFixed(2)} 低 ${Number(b.low).toFixed(2)} <b>收 ${Number(b.close).toFixed(2)}</b>｜5MA ${b.ma5 ?? "-"} / 10MA ${b.ma10 ?? "-"} / VWAP ${b.vwap ?? "-"}`;
    }

    function drawKd(bars) {
      const cv = document.getElementById("mKdCv");
      const ctx = cv.getContext("2d");
      const w = cv.width, h = cv.height;
      ctx.clearRect(0, 0, w, h);
      if (bars.length < 9) {
        document.getElementById("mKdInfo").textContent = `KD(9,3,3) 資料不足（${bars.length}/9）`;
        return;
      }
      const padL = 8, padR = 64, padT = 8, padB = 14;
      const ph = h - padT - padB, pw = w - padL - padR;
      const toY = v => padT + ph - (Math.min(100, Math.max(0, v)) / 100) * ph;
      const stepX = pw / bars.length;

      const drawK = (key, col) => {
        ctx.strokeStyle = col; ctx.lineWidth = 1.4; ctx.beginPath();
        bars.forEach((b, i) => {
          if (b[key] == null) return;
          const x = padL + i * stepX + stepX / 2, y = toY(b[key]);
          if (i === 0) ctx.moveTo(x, y); else ctx.lineTo(x, y);
        });
        ctx.stroke();
      };
      drawK("k", "#38bdf8");
      drawK("d", "#fb923c");

      const idx = pickIdx !== null && bars[pickIdx] ? pickIdx : bars.length - 1;
      const b = bars[idx];
      document.getElementById("mKdInfo").innerHTML =
        `<b>${b.short_time || b.time}</b>｜<span style="color:#38bdf8;">K ${b.k ?? "-"}</span> / <span style="color:#fb923c;">D ${b.d ?? "-"}</span> ${badge(b.kd_signal)}`;
    }

    const mMainCv = document.getElementById("mMainCv");
    mMainCv.addEventListener("click", (e) => {
      const bars = getSeries();
      if (!bars.length) return;
      const rect = mMainCv.getBoundingClientRect();
      const cx = (e.clientX - rect.left) * (mMainCv.width / rect.width);
      const pw = mMainCv.width - 72;
      pickIdx = Math.min(bars.length - 1, Math.max(0, Math.floor(((cx - 8) / pw) * bars.length)));
      renderAll();
    });

    function renderAll() {
      if (!dataObj || !dataObj.ok) return;
      document.getElementById("mClock").textContent = `同步 ${dataObj.timestamp}｜${dataObj.session_date}`;

      document.getElementById("idxStrip").innerHTML = [["SOX", "費半"], ["t00", "加權"], ["2330", "台積電"]].map(([c, lbl]) => {
        const q = dataObj.quotes?.[c] || {};
        const cls = q.pct > 0 ? "up" : (q.pct < 0 ? "down" : "");
        return `<div class="idx-box"><div class="idx-name">${lbl}</div><div class="idx-val ${cls}">${q.price ? Number(q.price).toFixed(2) : "-"} (${q.pct >= 0 ? "+" : ""}${Number(q.pct || 0).toFixed(2)}%)</div></div>`;
      }).join("");

      document.getElementById("symScroll").innerHTML = ["2330", "0050", "00631L", "00632R", "1802"].map(s => {
        const q = dataObj.quotes?.[s] || {};
        const d = dataObj.decisions?.[s] || {};
        const cls = q.pct > 0 ? "up" : (q.pct < 0 ? "down" : "");
        return `<button class="sym-pill ${s === curSym ? "active" : ""}" onclick="pickSym('${s}')">
          <div class="sym-pill-top"><span>${SYM_LABELS[s] || s}</span><span class="${cls}">${q.pct >= 0 ? "+" : ""}${Number(q.pct || 0).toFixed(2)}%</span></div>
          <div class="sym-pill-px ${cls}">${q.price ? Number(q.price).toFixed(2) : "-"}</div>
          <div class="m-sub">${d.score !== null && d.score !== undefined ? d.score + "分" : "資料不足"}</div>
        </button>`;
      }).join("");

      const bars = getSeries();
      const tMeta = dataObj.today_charts?.[curSym] || {};
      document.getElementById("mChartTitle").textContent = `${SYM_LABELS[curSym] || curSym} (${curSym}) 5分K`;
      document.getElementById("mChartMeta").textContent = tMeta.fetch_time || "-";
      drawMain(bars);
      drawKd(bars);

      const d = dataObj.decisions?.[curSym] || {};
      document.getElementById("mEvalTitle").textContent = `${SYM_LABELS[curSym] || curSym} [${d.strategy_mode_label || ""}]`;
      document.getElementById("mBuyBadge").innerHTML = badge(d.buy_signal_status);
      document.getElementById("mStages").innerHTML = (d.stages || []).map(st =>
        `<div class="sig-row"><span><b>${st.name}</b> <span class="m-sub">${st.detail}</span></span>${badge(st.status)}</div>`
      ).join("");
      document.getElementById("mSellLine").innerHTML = d.sell_signal
        ? `<span class="tag-err"><b>賣出訊號：</b>${d.sell_signal_status}</span>`
        : `<b>賣出訊號：</b>${d.sell_signal_status || "無"}`;
      document.getElementById("mSummary").innerHTML =
        `<div><b>總分：</b>${d.score !== null && d.score !== undefined ? d.score + "/100" : "資料不足"}｜<b>RR：</b>${d.rr ?? "-"}｜<b>${d.permission || ""}</b></div>`
        + `<div class="m-sub" style="margin-top:3px;">${d.reason_summary || ""}</div>`;
      document.getElementById("mFactors").innerHTML = (d.factors || []).map(f =>
        `<div class="f-item"><b>${f.name} (${f.weight})</b>：${f.status}（${f.score ?? "-"}/${f.max_score}）<div class="m-sub">${f.basis}</div></div>`
      ).join("");

      document.getElementById("mLogCount").textContent = `累積評估紀錄：${dataObj.eval_logs_count ?? 0} 筆`;
      recalc();
    }

    async function fetchOnline(withParams = false) {
      try {
        const url = withParams ? `/api/online?${buildQuery()}` : `/api/online`;
        const res = await fetch(url, { cache: "no-store" });
        const json = await res.json();
        if (json && json.ok) {
          dataObj = json;
          renderAll();
        }
      } catch (e) {
        document.getElementById("mClock").textContent = `連線中斷：${e.message}`;
      }
    }

    document.getElementById("mStratDesc").textContent = STRAT_DESC[curStrategy];
    fetchOnline(false);
    setInterval(() => fetchOnline(false), 10000);
  </script>
</body>
</html>