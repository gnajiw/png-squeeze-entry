// zdef: zopfli-lite DEFLATE in pure JS. API: zdeflate(stream: Uint8Array) -> Buffer (zlib-wrapped).
// Hash-chain matches, greedy-seeded DP optimal parse (single pass), block-split writes.

// ---- tables ----
const LBASE = [3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258];
const LEXTRA = [0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0];
const DBASE = [1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577];
const DEXTRA = [0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13];
function lenCode(len) {
  for (let c = 28; c >= 0; c--) if (len >= LBASE[c]) return c + 257;
  return 257;
}
function distCode(d) {
  for (let c = 29; c >= 0; c--) if (d >= DBASE[c]) return c;
  return 0;
}
// O(1) lookups (hot path: optimal-parse inner loop)
const LCODE = new Uint16Array(259);
for (let l = 0; l <= 258; l++) LCODE[l] = lenCode(l);
const DCODE = new Uint8Array(32769);
for (let d = 0; d <= 32768; d++) DCODE[d] = distCode(d);
// candidate lengths to consider for a match of length L (code bases + L + small), precomputed
const CANDLENS = (() => {
  const t = [];
  for (let L = 0; L <= 258; L++) {
    const s = new Set([L]);
    for (let l = 3; l <= Math.min(7, L); l++) s.add(l);
    for (let c = 0; c < 29; c++) if (LBASE[c] <= L) s.add(Math.min(LBASE[c], L));
    t.push([...s].sort((a, b) => a - b));
  }
  return t;
})();
const candLens = (L) => CANDLENS[L];

// ---- Huffman ----
function huffLengths(freqs, maxBits) {
  // repair loop: halve frequencies until the length limit holds (deterministic)
  let f = freqs.slice ? freqs.slice() : [...freqs];
  for (let attempt = 0; attempt < 24; attempt++) {
    const r = huffLengthsCore(f, maxBits);
    if (r) return r;
    f = f.map((x) => (x > 1 ? x >> 1 : x));
  }
  return null;
}
function huffLengthsCore(freqs, maxBits) {
  const n = freqs.length;
  const heap = [];
  for (let i = 0; i < n; i++) if (freqs[i] > 0) heap.push([freqs[i], i]);
  if (heap.length === 0) return new Uint8Array(n);
  if (heap.length === 1) { const l = new Uint8Array(n); l[heap[0][1]] = 1; return l; }
  // simple O(n^2) huffman (n<=288, fine)
  let nodes = heap.map(([f, i]) => ({ f, syms: [i] }));
  const depth = new Uint8Array(n);
  while (nodes.length > 1) {
    nodes.sort((a, b) => a.f - b.f);
    const a = nodes.shift(), b = nodes.shift();
    for (const s of a.syms) depth[s]++;
    for (const s of b.syms) depth[s]++;
    nodes.push({ f: a.f + b.f, syms: a.syms.concat(b.syms) });
  }
  for (let i = 0; i < n; i++) if (depth[i] > maxBits) return null;
  return depth;
}
function canonCodes(lengths) {
  const n = lengths.length;
  let max = 0;
  for (const l of lengths) if (l > max) max = l;
  const bl = new Array(max + 1).fill(0);
  for (const l of lengths) if (l) bl[l]++;
  const next = new Array(max + 1).fill(0);
  let code = 0;
  for (let b = 1; b <= max; b++) { code = (code + bl[b - 1]) << 1; next[b] = code; }
  const codes = new Array(n).fill(0);
  for (let i = 0; i < n; i++) if (lengths[i]) codes[i] = next[lengths[i]]++;
  return codes;
}
const rev = (code, len) => { let r = 0; for (let i = 0; i < len; i++) { r = (r << 1) | (code & 1); code >>>= 1; } return r >>> 0; };

// ---- bit writer (LSB first) ----
class BW {
  constructor() { this.out = []; this.acc = 0; this.nbits = 0; }
  bits(v, n) {
    this.acc += v * 2 ** this.nbits;
    this.nbits += n;
    while (this.nbits >= 8) { this.out.push(this.acc % 256); this.acc = Math.floor(this.acc / 256); this.nbits -= 8; }
  }
  end() { if (this.nbits) this.out.push(this.acc % 256); return Buffer.from(this.out); }
}

// ---- match finder ----
const WSIZE = 32768;
const MAXCHAIN = 256;
const NICE = 258;
function findMatches(s, maxchain) {
  const n = s.length;
  const MC = maxchain || MAXCHAIN;
  const head = new Int32Array(1 << 15);
  head.fill(-1);
  const prev = new Int32Array(n).fill(-1);
  const bLen = new Uint16Array(n);   // longest
  const bDist = new Uint32Array(n);
  const mLen = new Uint16Array(n);   // longest with dist<=256
  const mDist = new Uint32Array(n);
  const tLen = new Uint16Array(n);   // longest with dist<=32
  const tDist = new Uint32Array(n);
  // nearest dist achieving len>=T (zopfli sublen spirit, cheap)
  const NTS = [3, 5, 9, 17, 33, 65, 129];
  const nDs = NTS.map(() => new Uint32Array(n));
  const h = (i) => (((s[i] << 10) ^ (s[i + 1] << 5) ^ s[i + 2]) & 0x7fff);
  const QB = new Array(NTS.length).fill(0); // scratch: nearest dist per threshold
  let stat258 = 0;
  // run lengths of identical bytes (zopfli HASH_SAME spirit): skip known-equal spans
  const same = new Uint16Array(n);
  if (n > 0) {
    same[n - 1] = 1;
    for (let i = n - 2; i >= 0; i--) same[i] = s[i] === s[i + 1] ? Math.min(same[i + 1] + 1, 65535) : 1;
  }
  for (let i = 0; i < n; i++) {
    let bl = 0, bd = 0, ml = 0, md = 0, tl = 0, td = 0;
    QB.fill(0);
    let nSat = 0;
    if (i + 3 <= n) {
      const hx = h(i);
      let cur = head[hx];
      let chain = MC;
      const maxdist = Math.min(i, WSIZE);
      const maxlen = Math.min(258, n - i);
      while (cur !== -1 && chain-- > 0) {
        const d = i - cur;
        if (d > maxdist) break;
        if (s[cur] === s[i] && s[cur + 1] === s[i + 1]) {
          let l = 2;
          // skip the span both sides are known to repeat identically
          if (same[i] > 2 && same[cur] > 2) {
            const sk = same[i] < same[cur] ? same[i] : same[cur];
            l = sk < maxlen ? sk : maxlen;
          }
          // 4 bytes at a time, then the tail
          while (l + 3 < maxlen) {
            if (s[cur + l] !== s[i + l] || s[cur + l + 1] !== s[i + l + 1] || s[cur + l + 2] !== s[i + l + 2] || s[cur + l + 3] !== s[i + l + 3]) break;
            l += 4;
          }
          while (l < maxlen && s[cur + l] === s[i + l]) l++;
          if (l > bl && l >= 3) { bl = l; bd = d; if (l >= NICE) break; }
          if (MC <= 96 && bl >= 64 && chain > (MC >> 3)) chain = MC >> 3;
          if (l > ml && d <= 256 && l >= 3) { ml = l; md = d; }
          if (l > tl && d <= 32 && l >= 3) { tl = l; td = d; }
          // nearest dist per threshold: candidates most-recent-first, pointer advances once per threshold
          while (nSat < QB.length && l >= NTS[nSat]) { QB[nSat] = d; nSat++; }
        }
        cur = prev[cur];
      }
      prev[i] = head[hx];
      head[hx] = i;
    }
    bLen[i] = bl; bDist[i] = bd; mLen[i] = ml; mDist[i] = md; tLen[i] = tl; tDist[i] = td;
    if (bl === 258) stat258++;
    for (let q = 0; q < QB.length; q++) nDs[q][i] = QB[q];
  }
  return { bLen, bDist, mLen, mDist, tLen, tDist, nDs, NTS, head, prev, stat258 };
}

// optimal parse over [rs, re) with matches contained in-range (may reference before rs)
function parse(s, M, llen, dlen, rs, re) {
  const n = s.length;
  if (rs === undefined) { rs = 0; re = n; }
  const len = re - rs;
  const INF = 1e18;
  const dp = new Float64Array(len + 1).fill(INF);
  const btLen = new Uint16Array(len + 1);
  const btDist = new Uint32Array(len + 1);
  const NQ = M.NTS.length;
  dp[0] = 0;
  for (let i = rs; i < re; i++) {
    const j = i - rs;
    const base = dp[j];
    if (base === INF) continue;
    // literal
    const lc = base + llen[s[i]];
    if (lc < dp[j + 1]) { dp[j + 1] = lc; btLen[j + 1] = 0; }
    // matches: longest, longest<=256, longest<=32 (dedupe equal dists), contained in-range
    const room = re - i;
    const L0 = Math.min(M.bLen[i], room), D0 = M.bDist[i];
    if (L0 >= 3) {
      const dc = DCODE[D0];
      const dcost = dlen[dc] + DEXTRA[dc];
      for (const l of candLens(L0)) {
        const lc2 = LCODE[l];
        const c = base + llen[256 + (lc2 - 257)] + LEXTRA[lc2 - 257] + dcost;
        if (c < dp[j + l]) { dp[j + l] = c; btLen[j + l] = l; btDist[j + l] = D0; }
      }
    }
    const L1 = Math.min(M.mLen[i], room), D1 = M.mDist[i];
    if (L1 >= 3 && D1 !== D0) {
      const dc = DCODE[D1];
      const dcost = dlen[dc] + DEXTRA[dc];
      for (const l of candLens(L1)) {
        const lc2 = LCODE[l];
        const c = base + llen[256 + (lc2 - 257)] + LEXTRA[lc2 - 257] + dcost;
        if (c < dp[j + l]) { dp[j + l] = c; btLen[j + l] = l; btDist[j + l] = D1; }
      }
    }
    const L2 = Math.min(M.tLen[i], room), D2 = M.tDist[i];
    if (L2 >= 3 && D2 !== D0 && D2 !== D1) {
      const dc = DCODE[D2];
      const dcost = dlen[dc] + DEXTRA[dc];
      for (const l of candLens(L2)) {
        const lc2 = LCODE[l];
        const c = base + llen[256 + (lc2 - 257)] + LEXTRA[lc2 - 257] + dcost;
        if (c < dp[j + l]) { dp[j + l] = c; btLen[j + l] = l; btDist[j + l] = D2; }
      }
    }
    // cheap short matches at nearest distances (zopfli sublen spirit)
    for (let q = 0; q < NQ; q++) {
      const T = M.NTS[q];
      if (T > room) continue;
      const qd = M.nDs[q][i];
      if (!qd || qd === D0 || qd === D1 || qd === D2) continue;
      let dup = false;
      for (let w = 0; w < q; w++) if (M.nDs[w][i] === qd) { dup = true; break; }
      if (dup) continue;
      const lcT = LCODE[T];
      const dc = DCODE[qd];
      const c = base + llen[lcT] + LEXTRA[lcT - 257] + dlen[dc] + DEXTRA[dc];
      if (c < dp[j + T]) { dp[j + T] = c; btLen[j + T] = T; btDist[j + T] = qd; }
    }
  }
  // backtrack -> tokens (absolute positions)
  const toks = [];
  let k = len;
  while (k > 0) {
    const l = btLen[k];
    if (l === 0) { toks.push(s[rs + k - 1]); k--; }
    else { toks.push([rs + k - l, l, btDist[k]]); k -= l; }
  }
  toks.reverse();
  return toks;
}

// FollowPath-style: for each emitted match, re-find the NEAREST distance
// achieving its length (most-recent-first walk, first hit wins). Keeps the
// new set only if its self-consistent payload estimate is smaller.
function rederiveDists(s, M, toks) {
  const n = s.length;
  const out = new Array(toks.length);
  const hh = (p) => (((s[p] << 10) ^ (s[p + 1] << 5) ^ s[p + 2]) & 0x7fff);
  for (let ti = 0; ti < toks.length; ti++) {
    const t = toks[ti];
    if (typeof t === 'number' || t[1] < 3) { out[ti] = t; continue; }
    const p = t[0], L = t[1];
    let best = t[2];
    let cur = M.head[hh(p)];
    let steps = 0;
    while (cur !== -1 && steps++ < 1024) {
      if (cur >= p) { cur = M.prev[cur]; continue; }
      const d = p - cur;
      if (d > 32768) break;
      if (d < best && s[cur] === s[p] && s[cur + 1] === s[p + 1] && s[cur + 2] === s[p + 2]) {
        let l = 3;
        while (l < L && s[cur + l] === s[p + l]) l++;
        if (l >= L) { best = d; break; } // most-recent-first: nearest wins
      }
      cur = M.prev[cur];
    }
    out[ti] = best === t[2] ? t : [p, L, best];
  }
  return out;
}

function tokensToFreqs(toks) {
  const lf = new Array(286).fill(0);
  const df = new Array(30).fill(0);
  for (const t of toks) {
    if (typeof t === 'number') lf[t]++;
    else {
      const [, l, d] = t;
      lf[lenCode(l)]++; df[distCode(d)]++;
    }
  }
  lf[256] = 1;
  return { lf, df };
}

// greedy longest-match parse (fast initial frequencies)
function greedy(s, M) {
  const toks = [];
  let i = 0;
  const n = s.length;
  while (i < n) {
    const L = M.bLen[i];
    if (L >= 3) { toks.push([i, L, M.bDist[i]]); i += L; }
    else { toks.push(s[i]); i++; }
  }
  return toks;
}

// split tokens into blocks of ~target raw bytes, cutting at literals only
function payloadBits(toks, llen, dlen) {
  let pay = 0;
  for (const t of toks) {
    if (typeof t === 'number') pay += llen[t];
    else {
      const [, l, d] = t;
      const lc2 = lenCode(l), dc = distCode(d);
      pay += llen[lc2] + LEXTRA[lc2 - 257] + dlen[dc] + DEXTRA[dc];
    }
  }
  return pay + llen[256];
}

function splitBlocks(toks, target) {
  const blocks = [];
  let cur = [], cov = 0;
  for (const t of toks) {
    if (cov >= target && typeof t === 'number' && cur.length) { blocks.push(cur); cur = []; cov = 0; }
    cur.push(t);
    cov += typeof t === 'number' ? 1 : t[1];
  }
  if (cur.length) blocks.push(cur);
  return blocks.length ? blocks : [[]];
}

// greedy-optimal block splitting: recursively halve token ranges where it pays,
// candidate cuts sampled (<=24 per segment, depth<=4). Cuts at token boundaries.
function greedyCuts(toks) {
  const n = toks.length;
  const segCost = (a, b) => {
    const lf = new Array(286).fill(0), df = new Array(30).fill(0);
    for (let i = a; i < b; i++) {
      const t = toks[i];
      if (typeof t === 'number') lf[t]++;
      else { lf[lenCode(t[1])]++; df[distCode(t[2])]++; }
    }
    if (b === n) lf[256] = (lf[256] || 0) + 1;
    const ll = huffLengths(lf, 15), dd = huffLengths(df, 15);
    if (!ll || !dd) return Infinity;
    let pay = 0;
    for (let i = a; i < b; i++) {
      const t = toks[i];
      if (typeof t === 'number') pay += ll[t];
      else {
        const lc2 = lenCode(t[1]), dc = distCode(t[2]);
        pay += ll[lc2] + LEXTRA[lc2 - 257] + dd[dc] + DEXTRA[dc];
      }
    }
    if (b === n) pay += ll[256];
    let hl = 0, hd = 0;
    for (let i = 0; i < 286; i++) if (ll[i]) hl++;
    for (let i = 0; i < 30; i++) if (dd[i]) hd++;
    return pay + 8 * (40 + hl + hd);
  };
  const cuts = [0];
  const rec = (a, b, depth) => {
    if (depth <= 0 || b - a < 128) return;
    const base = segCost(a, b);
    const step = Math.max(1, Math.floor((b - a) / 24));
    let bm = -1, bc = base;
    for (let m = a + step; m < b; m += step) {
      const c = segCost(a, m) + segCost(m, b);
      if (c < bc - 64) { bc = c; bm = m; } // margin: estimates are crude
    }
    if (bm < 0) return;
    rec(a, bm, depth - 1);
    cuts.push(bm);
    rec(bm, b, depth - 1);
  };
  rec(0, n, 4);
  cuts.push(n);
  cuts.sort((x, y) => x - y);
  return cuts;
}

function writeBlocksFromCuts(toks, cuts) {
  const segs = [];
  for (let b = 0; b + 1 < cuts.length; b++) {
    const seg = toks.slice(cuts[b], cuts[b + 1]);
    if (seg.length) segs.push(seg);
  }
  if (!segs.length) return null;
  const bw = new BW();
  for (let b = 0; b < segs.length; b++) {
    const bf = tokensToFreqs(segs[b]);
    const bl = huffLengths(bf.lf, 15), bd = huffLengths(bf.df, 15);
    if (!bl || !bd) return null;
    writeBlock(bw, segs[b], bl, bd, canonCodes(bl), canonCodes(bd), b === segs.length - 1);
  }
  return bw.end();
}

function writeAllBlocks(toks, target) {
  const bw = new BW();
  const blocks = splitBlocks(toks, target);
  for (let b = 0; b < blocks.length; b++) {
    const bf = tokensToFreqs(blocks[b]);
    const bl = huffLengths(bf.lf, 15), bd = huffLengths(bf.df, 15);
    if (!bl || !bd) return null;
    writeBlock(bw, blocks[b], bl, bd, canonCodes(bl), canonCodes(bd), b === blocks.length - 1);
  }
  return bw.end();
}

function writeBlock(bw, toks, llen, dlen, lcode, dcode, isLast) {
  bw.bits(isLast ? 1 : 0, 1); // BFINAL
  bw.bits(2, 2); // BTYPE=10 dynamic
  // count lengths
  let maxL = 285; while (maxL > 256 && !llen[maxL]) maxL--;
  let HLIT = maxL + 1; if (HLIT < 257) HLIT = 257; if (HLIT > 288) HLIT = 288;
  let maxD = 0; for (let i = 29; i >= 1; i--) if (dlen[i]) { maxD = i; break; }
  let HDIST = maxD + 1; if (HDIST < 1) HDIST = 1;
  const order = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
  const cl = [...llen.slice(0, HLIT), ...dlen.slice(0, HDIST)];
  // RLE the code lengths
  const enc = [];
  for (let i = 0; i < cl.length;) {
    const v = cl[i];
    let run = 1;
    while (i + run < cl.length && cl[i + run] === v) run++;
    if (v === 0) {
      while (run > 0) {
        if (run >= 11) { const k = Math.min(run, 138); enc.push([18, k - 11, 7]); run -= k; }
        else if (run >= 3) { const k = Math.min(run, 10); enc.push([17, k - 3, 3]); run -= k; }
        else { enc.push([0, 0, 0]); run--; }
      }
    } else {
      enc.push([v, 0, 0]); run--;
      while (run > 0) {
        if (run >= 3) { const k = Math.min(run, 6); enc.push([16, k - 3, 2]); run -= k; }
        else { enc.push([v, 0, 0]); run--; }
      }
    }
    i += (function () { let r = 1; while (i + r < cl.length && cl[i + r] === v) r++; return r; })();
  }
  const clf = new Array(19).fill(0);
  for (const [c] of enc) clf[c]++;
  const clen = huffLengths(clf, 7);
  const ccode = canonCodes(clen);
  let HCLEN = 19; while (HCLEN > 4 && !clen[order[HCLEN - 1]]) HCLEN--;
  bw.bits(HLIT - 257, 5);
  bw.bits(HDIST - 1, 5);
  bw.bits(HCLEN - 4, 4);
  for (let i = 0; i < HCLEN; i++) bw.bits(clen[order[i]], 3);
  for (const [c, ex, eb] of enc) {
    bw.bits(rev(ccode[c], clen[c]), clen[c]);
    if (eb) bw.bits(ex, eb);
  }
  for (const t of toks) {
    if (typeof t === 'number') bw.bits(rev(lcode[t], llen[t]), llen[t]);
    else {
      const [, l, d] = t;
      const lc2 = lenCode(l);
      bw.bits(rev(lcode[lc2], llen[lc2]), llen[lc2]);
      if (LEXTRA[lc2 - 257]) bw.bits(l - LBASE[lc2 - 257], LEXTRA[lc2 - 257]);
      const dc = distCode(d);
      bw.bits(rev(dcode[dc], dlen[dc]), dlen[dc]);
      if (DEXTRA[dc]) bw.bits(d - DBASE[dc], DEXTRA[dc]);
    }
  }
  // every block (final or not) ends with the 256 end-of-block code; BFINAL says if more follow
  bw.bits(rev(lcode[256], llen[256]), llen[256]);
}

function adler(buf) {
  let a = 1, b = 0;
  for (let i = 0; i < buf.length; i++) { a = (a + buf[i]) % 65521; b = (b + a) % 65521; }
  return ((b << 16) | a) >>> 0;
}

export function zdeflate(stream, maxchain) {
  const s = stream instanceof Uint8Array ? stream : Uint8Array.from(stream);
  const M = findMatches(s, maxchain || MAXCHAIN);
  // greedy longest for initial (global) frequencies (fast)
  const toksG = greedy(s, M);
  const gf = tokensToFreqs(toksG);
  const llen = huffLengths(gf.lf, 15), dlen = huffLengths(gf.df, 15);
  if (!llen || !dlen) return null;
  // single optimal parse with greedy-seeded costs (a refine pass costs ~40%
  // more time for ~1% bytes on these screenshots — outside the wall budget)
  const toks = parse(s, M, llen, dlen, 0, s.length);
  // write candidates: greedy cuts + single block — keep smallest
  const writs = [];
  writs.push(writeBlocksFromCuts(toks, greedyCuts(toks)));
  writs.push(writeAllBlocks(toks, Number.MAX_SAFE_INTEGER));
  let raw = null;
  for (const w of writs) {
    if (!w) continue;
    if (!raw || w.length < raw.length) raw = w;
  }
  if (!raw) return null;
  const out = Buffer.alloc(2 + raw.length + 4);
  out[0] = 0x78; out[1] = 0xda;
  raw.copy(out, 2);
  const a = adler(Buffer.from(s));
  out.writeUInt32BE(a, 2 + raw.length);
  return out;
}
