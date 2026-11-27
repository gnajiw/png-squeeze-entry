// ship/main.ts — png-squeeze-01 entry. node /bot/main.ts (Node 22).
// Workers (up to mem/cpu) with identical bytes to the serial fallback.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { deflateSync, inflateSync, inflateRawSync } from 'node:zlib';
import { Worker, isMainThread, parentPort, workerData } from 'node:worker_threads';
import { cpus, totalmem } from 'node:os';
import { zdeflate } from './zdef.mjs';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const CRC_T = new Uint32Array(256);
for (let n = 0; n < 256; n++) {
  let c = n;
  for (let k = 0; k < 8; k++) c = (c & 1) ? (0xedb88320 ^ (c >>> 1)) : (c >>> 1);
  CRC_T[n] = c >>> 0;
}
function crc32(buf, start, end) {
  let c = 0xffffffff;
  for (let i = start; i < end; i++) c = CRC_T[(c ^ buf[i]) & 0xff] ^ (c >>> 8);
  return (c ^ 0xffffffff) >>> 0;
}
function chunk(out, type, data) {
  const len = data.length;
  const h = out.length;
  out.push((len >>> 24) & 255, (len >>> 16) & 255, (len >>> 8) & 255, len & 255);
  for (let i = 0; i < 4; i++) out.push(type.charCodeAt(i));
  for (let i = 0; i < len; i++) out.push(data[i]);
  const c = crc32(out, h + 4, out.length);
  out.push((c >>> 24) & 255, (c >>> 16) & 255, (c >>> 8) & 255, c & 255);
}

function decodePng(bytes) {
  const sig = [137, 80, 78, 71, 13, 10, 26, 10];
  for (let i = 0; i < 8; i++) if (bytes[i] !== sig[i]) throw new Error('bad signature');
  let pos = 8, width = 0, height = 0, bitDepth = 0, colorType = 0, interlace = 0;
  const idat = [];
  let plte = null, trns = null;
  while (pos < bytes.length) {
    const len = (bytes[pos] << 24) | (bytes[pos + 1] << 16) | (bytes[pos + 2] << 8) | bytes[pos + 3];
    const type = String.fromCharCode(bytes[pos + 4], bytes[pos + 5], bytes[pos + 6], bytes[pos + 7]);
    const data = bytes.subarray(pos + 8, pos + 8 + len);
    if (type === 'IHDR') {
      width = (data[0] << 24) | (data[1] << 16) | (data[2] << 8) | data[3];
      height = (data[4] << 24) | (data[5] << 16) | (data[6] << 8) | data[7];
      bitDepth = data[8]; colorType = data[9]; interlace = data[12];
    } else if (type === 'IDAT') { for (let i = 0; i < data.length; i++) idat.push(data[i]); }
    else if (type === 'PLTE') plte = data;
    else if (type === 'tRNS') trns = data;
    else if (type === 'IEND') break;
    pos += 12 + len;
  }
  if (bitDepth !== 8 || interlace !== 0) throw new Error('unsupported png');
  const ch = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 }[colorType];
  if (!ch) throw new Error('unsupported color type ' + colorType);
  const raw = inflateSync(Buffer.from(idat));
  const stride = width * ch;
  const rgba = new Uint8Array(width * height * 4);
  let p = 0;
  const prev = new Uint8Array(stride);
  for (let y = 0; y < height; y++) {
    const f = raw[p++];
    const cur = new Uint8Array(stride);
    for (let x = 0; x < stride; x++) {
      const a = x >= ch ? cur[x - ch] : 0;
      const b = prev[x];
      const c = x >= ch ? prev[x - ch] : 0;
      let v = raw[p++];
      if (f === 1) v = (v + a) & 255;
      else if (f === 2) v = (v + b) & 255;
      else if (f === 3) v = (v + ((a + b) >> 1)) & 255;
      else if (f === 4) v = (v + paeth(a, b, c)) & 255;
      cur[x] = v;
    }
    prev.set(cur);
    const o = y * width * 4;
    if (colorType === 6) rgba.set(cur, o);
    else if (colorType === 2) for (let x = 0; x < width; x++) { rgba[o + x * 4] = cur[x * 3]; rgba[o + x * 4 + 1] = cur[x * 3 + 1]; rgba[o + x * 4 + 2] = cur[x * 3 + 2]; rgba[o + x * 4 + 3] = 255; }
    else if (colorType === 0) for (let x = 0; x < width; x++) { rgba[o + x * 4] = rgba[o + x * 4 + 1] = rgba[o + x * 4 + 2] = cur[x]; rgba[o + x * 4 + 3] = 255; }
    else if (colorType === 4) for (let x = 0; x < width; x++) { rgba[o + x * 4] = rgba[o + x * 4 + 1] = rgba[o + x * 4 + 2] = cur[x * 2]; rgba[o + x * 4 + 3] = cur[x * 2 + 1]; }
    else if (colorType === 3) for (let x = 0; x < width; x++) {
      const ix = cur[x] * 3;
      rgba[o + x * 4] = plte[ix]; rgba[o + x * 4 + 1] = plte[ix + 1]; rgba[o + x * 4 + 2] = plte[ix + 2];
      rgba[o + x * 4 + 3] = trns && cur[x] < trns.length ? trns[cur[x]] : 255;
    }
  }
  return { width, height, rgba };
}

function paeth(a, b, c) {
  const pa = Math.abs(b - c), pb = Math.abs(a - c), pc = Math.abs(a + b - 2 * c);
  return pa <= pb && pa <= pc ? a : pb <= pc ? b : c;
}
// returns [Uint8Array per mode] — computes only the filters the modes need
function filteredStreams(rows, ch, modes) {
  const out = modes.map(() => ({ parts: [], len: 0 }));
  let prev = null;
  for (const row of rows) {
    const fb = new Map();
    for (const mo of modes) if (typeof mo === 'number' && !fb.has(mo)) fb.set(mo, filterRow(row, prev, ch, mo).out);
    for (let m = 0; m < modes.length; m++) {
      const mo = modes[m];
      const f = mo;
      const fbuf = fb.get(f);
      const part = new Uint8Array(1 + fbuf.length);
      part[0] = f; part.set(fbuf, 1);
      out[m].parts.push(part); out[m].len += part.length;
    }
    prev = row;
  }
  return out.map((o) => {
    const s = new Uint8Array(o.len);
    let p = 0;
    for (const part of o.parts) { s.set(part, p); p += part.length; }
    return s;
  });
}
function filterRow(row, prev, ch, f) {
  const n = row.length;
  const out = new Uint8Array(n);
  let sum = 0;
  for (let x = 0; x < n; x++) {
    const a = x >= ch ? row[x - ch] : 0;
    const b = prev ? prev[x] : 0;
    const c = x >= ch && prev ? prev[x - ch] : 0;
    let fv;
    if (f === 0) fv = row[x];
    else if (f === 1) fv = (row[x] - a) & 255;
    else if (f === 2) fv = (row[x] - b) & 255;
    else if (f === 3) fv = (row[x] - ((a + b) >> 1)) & 255;
    else fv = (row[x] - paeth(a, b, c)) & 255;
    out[x] = fv;
    sum += fv < 128 ? fv : 256 - fv;
  }
  return { out, sum };
}

// greedy brute force with level-1 decision deflates
function streamBrute(rows, ch) {
  const parts = [];
  let prev = null;
  let tail = new Uint8Array(0);
  const buf = Buffer.alloc(32768 + 1 + rows[0].length);
  for (const row of rows) {
    const fb = [];
    for (let f = 0; f < 5; f++) fb.push(filterRow(row, prev, ch, f).out);
    let bf = 0, bs = Infinity;
    for (let f = 0; f < 5; f++) {
      buf.set(tail, 0);
      buf[tail.length] = f;
      buf.set(fb[f], tail.length + 1);
      const z = deflateSync(buf.subarray(0, tail.length + 1 + fb[f].length), { level: 1 });
      if (z.length < bs) { bs = z.length; bf = f; }
    }
    const part = new Uint8Array(1 + fb[bf].length);
    part[0] = bf; part.set(fb[bf], 1);
    parts.push(part);
    const cat = new Uint8Array(tail.length + part.length);
    cat.set(tail, 0); cat.set(part, tail.length);
    tail = cat.length > 32768 ? cat.slice(cat.length - 32768) : cat;
    prev = row;
  }
  let total = 0;
  for (const p of parts) total += p.length;
  const s = new Uint8Array(total);
  let o = 0;
  for (const p of parts) { s.set(p, o); o += p.length; }
  return s;
}

const SCREEN_OPTS = [{ level: 6 }];
const FINAL_OPTS = [{ level: 9 }, { level: 9, strategy: 1 }];

function fileOf(stream, width, height, colorType, plte, trns, final, chain, zoff) {
  const OPTS = final ? FINAL_OPTS : SCREEN_OPTS;
  let best = null;
  for (const opt of OPTS) {
    const z = deflateSync(Buffer.from(stream), opt);
    if (!best || z.length < best.length) best = z;
  }
  if (final && !zoff) {
    try {
      const z = zdeflate(stream, chain);
      // safety: accept custom deflate only if it round-trips byte-exact
      if (z && z.length < best.length && Buffer.compare(Buffer.from(inflateRawSync(z.subarray(2, z.length - 4))), Buffer.from(stream)) === 0) best = z;
    } catch { /* keep zlib best */ }
  }
  const out = [137, 80, 78, 71, 13, 10, 26, 10];
  const ihdr = new Uint8Array(13);
  ihdr[0] = (width >>> 24) & 255; ihdr[1] = (width >>> 16) & 255; ihdr[2] = (width >>> 8) & 255; ihdr[3] = width & 255;
  ihdr[4] = (height >>> 24) & 255; ihdr[5] = (height >>> 16) & 255; ihdr[6] = (height >>> 8) & 255; ihdr[7] = height & 255;
  ihdr[8] = 8; ihdr[9] = colorType; ihdr[10] = 0; ihdr[11] = 0; ihdr[12] = 0;
  chunk(out, 'IHDR', ihdr);
  if (plte) chunk(out, 'PLTE', plte);
  if (trns) chunk(out, 'tRNS', trns);
  chunk(out, 'IDAT', new Uint8Array(best));
  chunk(out, 'IEND', new Uint8Array(0));
  return Buffer.from(out);
}

const keyOf = (r, g, b, a) => ((r * 16777216 + g * 65536 + b * 256 + a) >>> 0);
const lum = (key) => 0.299 * ((key >>> 24) & 255) + 0.587 * ((key >>> 16) & 255) + 0.114 * ((key >>> 8) & 255);
function dist2(k1, k2) {
  const dr = ((k1 >>> 24) & 255) - ((k2 >>> 24) & 255);
  const dg = ((k1 >>> 16) & 255) - ((k2 >>> 16) & 255);
  const db = ((k1 >>> 8) & 255) - ((k2 >>> 8) & 255);
  const da = (k1 & 255) - (k2 & 255);
  return 2 * dr * dr + 4 * dg * dg + 3 * db * db + 8 * da * da;
}

function analyse(rgba) {
  const n = rgba.length >>> 2;
  let opaque = true, grey = true;
  const counts = new Map();
  let many = false;
  for (let i = 0; i < n; i++) {
    const d = i * 4;
    const r = rgba[d], g = rgba[d + 1], b = rgba[d + 2], a = rgba[d + 3];
    if (a !== 255) opaque = false;
    if (r !== g || g !== b) grey = false;
    if (!many) {
      const key = keyOf(r, g, b, a);
      const c = counts.get(key);
      if (c === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(key, 1);
      } else counts.set(key, c + 1);
    }
  }
  let tkey = -1, bad = false;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) { bad = true; break; }
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (tkey === -1) tkey = v;
    else if (tkey !== v) { bad = true; break; }
  }
  if (!bad && tkey !== -1) {
    for (let d = 0; d < rgba.length; d += 4) {
      if (rgba[d + 3] !== 255) continue;
      const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
      if (v === tkey) { bad = true; break; }
    }
  }
  return { opaque, grey, colours: many ? null : counts, tkey: (!bad && tkey !== -1) ? tkey : null };
}

function toRows(rgba, width, height, ch, map) {
  const rows = [];
  for (let y = 0; y < height; y++) {
    const row = new Uint8Array(width * ch);
    const o = y * width * 4;
    for (let x = 0; x < width; x++) {
      const v = map(rgba[o + x * 4], rgba[o + x * 4 + 1], rgba[o + x * 4 + 2], rgba[o + x * 4 + 3]);
      if (ch === 1) row[x] = v;
      else for (let k = 0; k < ch; k++) row[x * ch + k] = v[k];
    }
    rows.push(row);
  }
  return rows;
}

const MODES = [0, 2, 4];

function encodeImage(rgba, width, height) {
  const A = analyse(rgba);
  // candidates: {rows, ch, ct, plte, trns, label}
  const candDefs = [];
  if (A.colours) {
    const keys = [...A.colours.keys()];
    const byCount = [...keys].sort((x, y) => A.colours.get(y) - A.colours.get(x));
    const byLum = [...keys].sort((x, y) => lum(x) - lum(y));
    const byFirst = [...keys]; // Map insertion order = first-seen scan order
    const orders = [[byCount, 'C'], [byLum, 'L'], [byFirst, 'F']];
    if (!A.grey) {
      const used = new Set([byCount[0]]);
      const chain = [byCount[0]];
      while (chain.length < keys.length) {
        const last = chain[chain.length - 1];
        let bn = -1, bd = Infinity;
        for (const k of keys) {
          if (used.has(k)) continue;
          const d = dist2(last, k);
          if (d < bd) { bd = d; bn = k; }
        }
        used.add(bn); chain.push(bn);
      }
      orders.push([chain, 'N']);
    }
    for (const [order, oname] of orders) {
      const t = [], o = [];
      for (const k of order) (((k & 255) !== 255) ? t : o).push(k);
      const ord = t.concat(o);
      const plte = new Uint8Array(ord.length * 3);
      const idx = new Map();
      ord.forEach((key, j) => {
        idx.set(key, j);
        plte[j * 3] = (key >>> 24) & 255; plte[j * 3 + 1] = (key >>> 16) & 255; plte[j * 3 + 2] = (key >>> 8) & 255;
      });
      let trns = null;
      if (t.length > 0) {
        let last = ord.length - 1;
        while (last > 0 && (ord[last] & 255) === 255) last--;
        trns = new Uint8Array(last + 1);
        for (let j = 0; j <= last; j++) trns[j] = ord[j] & 255;
      }
      candDefs.push({
        rows: toRows(rgba, width, height, 1, (r, g, b, a) => idx.get(keyOf(r, g, b, a))),
        ch: 1, ct: 3, plte, trns, label: 'pal' + ord.length + oname,
      });
    }
  }
  if (A.tkey !== null) {
    if (A.grey) {
      const key = A.tkey & 255;
      candDefs.push({ rows: toRows(rgba, width, height, 1, (r) => r), ch: 1, ct: 0, plte: null, trns: new Uint8Array([0, key]), label: 'greyT' });
    } else {
      const t = [(A.tkey >>> 16) & 255, (A.tkey >>> 8) & 255, A.tkey & 255];
      candDefs.push({ rows: toRows(rgba, width, height, 3, (r, g, b) => [r, g, b]), ch: 3, ct: 2, plte: null, trns: new Uint8Array([0, t[0], 0, t[1], 0, t[2]]), label: 'rgbT' });
    }
  }
  if (A.grey && A.opaque) candDefs.push({ rows: toRows(rgba, width, height, 1, (r) => r), ch: 1, ct: 0, plte: null, trns: null, label: 'grey' });
  else if (A.grey) candDefs.push({ rows: toRows(rgba, width, height, 2, (r, g, b, a) => [r, a]), ch: 2, ct: 4, plte: null, trns: null, label: 'greyA' });
  else if (A.opaque) candDefs.push({ rows: toRows(rgba, width, height, 3, (r, g, b) => [r, g, b]), ch: 3, ct: 2, plte: null, trns: null, label: 'rgb' });
  candDefs.push({ rows: toRows(rgba, width, height, 4, (r, g, b, a) => [r, g, b, a]), ch: 4, ct: 6, plte: null, trns: null, label: 'rgba' });

  // screen: all modes, fast deflate — keep the single best stream
  let win = null;
  for (const cd of candDefs) {
    const streams = filteredStreams(cd.rows, cd.ch, MODES);
    for (let m = 0; m < MODES.length; m++) {
      const f = fileOf(streams[m], width, height, cd.ct, cd.plte, cd.trns, false);
      const tag = cd.label + '/' + MODES[m];
      if (!win || f.length < win.bytes.length) win = { bytes: f, tag, cd, stream: streams[m] };
    }
  }
  // brute as one more screen candidate (grey winners only: practice showed
  // only grey gains from row-mixing; palette/big streams waste the time)
  if (win.cd.ct === 0) {
    const bs = streamBrute(win.cd.rows, win.cd.ch);
    const bf = fileOf(bs, width, height, win.cd.ct, win.cd.plte, win.cd.trns, false);
    if (bf.length < win.bytes.length) win = { bytes: bf, tag: win.tag + '+brute', cd: win.cd, stream: bs };
  }
  // final: full zlib sweep + zdef on the winner stream.
  // Work budget (content-derived, identical every run): palette winners get deep
  // chains (768), grey winners moderate (256), big truecolor streams zlib-only —
  // optimal parsing gains ~nothing there for ~35s.
  const ct = win.cd.ct;
  const skipZ = ct !== 3 && ct !== 0;
  const chain = ct === 3 ? 768 : 256;
  const wf = fileOf(win.stream, width, height, ct, win.cd.plte, win.cd.trns, true, chain, skipZ);
  return { bytes: wf, label: win.tag + '+final' };
}

function concurrency() {
  let c = 1;
  try {
    const mem = totalmem();
    c = mem >= 6e9 ? 4 : mem >= 2.5e9 ? 2 : 1;
    const n = typeof cpus === 'function' ? cpus().length : 1;
    if (n > 0) c = Math.min(c, Math.max(1, n));
  } catch { c = 1; }
  return Math.min(c, 4);
}

function runWorker(job) {
  return new Promise((resolve, reject) => {
    let w;
    try {
      w = new Worker(new URL(import.meta.url), { workerData: job });
    } catch (e) { reject(e); return; }
    w.once('message', (m) => { resolve(m); w.terminate(); });
    w.once('error', (e) => { reject(e); });
    w.once('exit', (code) => { if (code !== 0) reject(new Error('worker exit ' + code)); });
  });
}

async function runPool(inputs, conc) {
  const out = new Array(inputs.length);
  let next = 0;
  async function lane() {
    while (next < inputs.length) {
      const i = next++;
      const inp = inputs[i];
      const m = await runWorker({ width: inp.width, height: inp.height, rgba: inp.rgba });
      out[i] = { id: inp.id, bytes: m.bytes, label: m.label };
    }
  }
  const lanes = [];
  for (let k = 0; k < Math.min(conc, inputs.length); k++) lanes.push(lane());
  await Promise.all(lanes);
  return out;
}

async function main() {
  const ids = readdirSync(I).sort();
  const inputs = ids.map((id) => {
    const image = decodePng(new Uint8Array(readFileSync(join(I, id, 'image.png'))));
    return { id, width: image.width, height: image.height, rgba: image.rgba };
  });
  const conc = concurrency();
  let files = null;
  if (conc > 1 && inputs.length > 1) {
    try {
      files = await runPool(inputs, conc);
    } catch (e) {
      console.error('workers unavailable, serial fallback:', e && e.message);
      files = null;
    }
  }
  if (!files) {
    files = inputs.map((inp) => {
      const f = encodeImage(inp.rgba, inp.width, inp.height);
      return { id: inp.id, bytes: f.bytes, label: f.label };
    });
  }
  files.sort((a, b) => (a.id < b.id ? -1 : 1));
  for (const f of files) {
    mkdirSync(join(O, f.id), { recursive: true });
    writeFileSync(join(O, f.id, 'image.png'), Buffer.from(f.bytes));
  }
}

if (!isMainThread) {
  const f = encodeImage(new Uint8Array(workerData.rgba), workerData.width, workerData.height);
  parentPort.postMessage({ bytes: Buffer.from(f.bytes), label: f.label });
} else {
  main().then(
    () => {},
    (e) => { console.error('FATAL', e); process.exit(1); },
  );
}
