'use strict';

/* Ski-Navi St. Anton — eigenständige Seite.
   Routing über den OpenStreetMap-Lift- und Pisten-Graph (ODbL),
   Status-Schnappschuss von skiarlberg.at. Alles rechnet der Browser. */

const M_LAT = 110540;
const M_LON = 111320;

const PISTE_SPEED = { easy: 14, intermediate: 15, advanced: 12 };
const DIFF_PENALTY = { easy: 1, intermediate: 1.8, advanced: 4.5 };
const LIFT_SPEED = {
  gondola: 5, cable_car: 7, chair_lift: 2.6, 't-bar': 2.6, drag_lift: 2.4,
  platter: 2.4, magic_carpet: 0.8, mixed_lift: 4, 'j-bar': 2.4, rope_tow: 2,
};
const DIFF_LABEL = { easy: 'Blau', intermediate: 'Rot', advanced: 'Schwarz' };
const LIFT_LABEL = {
  gondola: 'Gondelbahn', cable_car: 'Kabinenbahn', chair_lift: 'Sesselbahn', 't-bar': 'Schlepplift',
  drag_lift: 'Schlepplift', platter: 'Tellerlift', magic_carpet: 'Zauberteppich', mixed_lift: 'Gondel/Sessel',
  'j-bar': 'Schlepplift', rope_tow: 'Seillift',
};
const PLACE_KIND = { lift: 'Lift', hut: 'Hütte', piste: 'Piste' };

const state = {
  net: null,
  status: null,
  start: null,
  target: null,
  startCat: 'all',
  targetCat: 'all',
  profileIdx: 0,
  mapMode: 'route',
  variants: [],
  liftStatus: new Map(),
  pisteStatus: new Map(),
  pisteRef: new Map(),
  refCount: new Map(),
  refUnique: new Set(),
};

const $ = (id) => document.getElementById(id);

/* ---------- Text helpers ---------- */

function norm(s) {
  return String(s || '')
    .toLowerCase()
    .replace(/ä/g, 'a').replace(/ö/g, 'o').replace(/ü/g, 'u').replace(/ß/g, 'ss')
    .replace(/[^a-z0-9]+/g, ' ')
    .trim();
}

const km = (m) => `${(m / 1000).toFixed(1).replace('.', ',')} km`;
const hm = (m) => `${Math.round(Math.abs(m))} hm`;
const mins = (m) => `ca. ${Math.max(1, Math.round(m))} min`;
const esc = (s) => String(s).replace(/[&<>"]/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c]));

/* ---------- Routing ---------- */

function buildGraph(net, skip) {
  const adj = net.nodes.map(() => []);
  net.ways.forEach((w, wi) => {
    if (w.x) return;
    if (skip && skip(w, wi)) return;
    for (let i = 0; i < w.p.length - 1; i++) {
      const a = w.p[i];
      const b = w.p[i + 1];
      const dx = net.nodes[b][0] - net.nodes[a][0];
      const dy = net.nodes[b][1] - net.nodes[a][1];
      const len = Math.hypot(dx, dy);
      if (len < 0.5) continue;
      const t = w.k === 'p'
        ? len / (((PISTE_SPEED[w.d || ''] || 12) * 1000) / 3600)
        : (w.dur ? w.dur * 60 : len / (LIFT_SPEED[w.y || ''] || 3));
      adj[a].push({ to: b, t, kind: w.k, wi, len });
    }
  });
  for (const [a, b] of net.links) {
    const len = Math.hypot(net.nodes[b][0] - net.nodes[a][0], net.nodes[b][1] - net.nodes[a][1]);
    const t = len / 1.2 + 5;
    adj[a].push({ to: b, t, kind: 'w', wi: -1, len });
    adj[b].push({ to: a, t, kind: 'w', wi: -1, len });
  }
  return adj;
}

class Heap {
  constructor() { this.a = []; }
  get size() { return this.a.length; }
  push(v) {
    const a = this.a;
    a.push(v);
    let i = a.length - 1;
    while (i > 0) {
      const p = (i - 1) >> 1;
      if (a[p][0] <= a[i][0]) break;
      [a[p], a[i]] = [a[i], a[p]];
      i = p;
    }
  }
  pop() {
    const a = this.a;
    const top = a[0];
    const last = a.pop();
    if (a.length) {
      a[0] = last;
      let i = 0;
      for (;;) {
        const l = i * 2 + 1;
        const r = l + 1;
        let m = i;
        if (l < a.length && a[l][0] < a[m][0]) m = l;
        if (r < a.length && a[r][0] < a[m][0]) m = r;
        if (m === i) break;
        [a[m], a[i]] = [a[i], a[m]];
        i = m;
      }
    }
    return top;
  }
}

function edgeCost(e, profile, net) {
  if (e.kind === 'w') return e.t;
  if (profile === 'easy') {
    if (e.kind === 'l') return e.t * 0.5;
    return e.t * (DIFF_PENALTY[net.ways[e.wi].d || ''] || 8) + e.len / 60;
  }
  if (profile === 'lifts') return e.t + (e.kind === 'l' ? 1500 : 0);
  return e.t;
}

function dijkstra(adj, net, src, dst, profile) {
  const n = adj.length;
  const dist = new Float64Array(n).fill(Infinity);
  const prevEdge = new Int32Array(n).fill(-1);
  const prevNode = new Int32Array(n).fill(-1);
  dist[src] = 0;
  const heap = new Heap();
  heap.push([0, src]);
  while (heap.size) {
    const [d, u] = heap.pop();
    if (u === dst) break;
    if (d > dist[u]) continue;
    const list = adj[u];
    for (let i = 0; i < list.length; i++) {
      const e = list[i];
      const nd = d + edgeCost(e, profile, net);
      if (nd < dist[e.to]) {
        dist[e.to] = nd;
        prevEdge[e.to] = i;
        prevNode[e.to] = u;
        heap.push([nd, e.to]);
      }
    }
  }
  if (!isFinite(dist[dst])) return null;
  const path = [];
  let cur = dst;
  let guard = 0;
  while (cur !== src && guard++ < 100000) {
    const p = prevNode[cur];
    if (p < 0) return null;
    path.push({ from: p, e: adj[p][prevEdge[cur]] });
    cur = p;
  }
  return path.reverse();
}

function pisteName(w) {
  const ref = (w.r || '').trim();
  const name = (w.n || '').trim();
  if (ref && name) return { name: `Piste ${ref}`, sub: name };
  if (ref) return { name: `Piste ${ref}`, sub: '' };
  if (name) return { name, sub: 'Piste ohne Nummer' };
  return { name: 'Piste ohne Nummer', sub: '' };
}

function findRoute(adj, net, from, to, profile) {
  if (from === to) return null;
  const path = dijkstra(adj, net, from, to, profile);
  if (!path) return null;

  const raw = [];
  for (const { from: u, e } of path) {
    const dz = net.nodes[e.to][2] - net.nodes[u][2];
    let item;
    if (e.kind === 'w') {
      item = { kind: 'w', key: 'w', name: 'Kurzer Fußweg', sub: 'Verbindung zwischen zwei Anlagen', len: e.len, dz, min: e.t / 60, wi: -1 };
    } else {
      const w = net.ways[e.wi];
      if (e.kind === 'l') {
        item = { kind: 'l', key: 'l:' + w.n, name: w.n, sub: LIFT_LABEL[w.y || ''] || 'Lift', len: e.len, dz, min: e.t / 60, wi: e.wi };
      } else {
        const pn = pisteName(w);
        item = { kind: 'p', key: 'p:' + (w.r || '') + '|' + (w.n || ''), name: pn.name, sub: pn.sub, diff: w.d, len: e.len, dz, min: e.t / 60, wi: e.wi };
      }
    }
    const last = raw[raw.length - 1];
    if (last && last.key === item.key) {
      last.len += item.len;
      last.dz += item.dz;
      last.min += item.min;
      if (item.wi >= 0) last.wi = item.wi;
    } else {
      raw.push(item);
    }
  }

  const folded = [];
  let pending = null;
  for (const item of raw) {
    if (item.len < 120) {
      if (folded.length) {
        const last = folded[folded.length - 1];
        last.len += item.len;
        last.dz += item.dz;
        last.min += item.min;
      } else {
        pending = pending
          ? { ...pending, len: pending.len + item.len, dz: pending.dz + item.dz, min: pending.min + item.min }
          : item;
      }
      continue;
    }
    if (pending) {
      item.len += pending.len;
      item.dz += pending.dz;
      item.min += pending.min;
      if (pending.wi >= 0) item.wi = pending.wi;
      pending = null;
    }
    folded.push(item);
  }
  if (pending) folded.push(pending);
  if (!folded.length) folded.push(...raw);

  const segments = [];
  for (const { from: u, e } of path) {
    const last = segments[segments.length - 1];
    if (last && last.kind === e.kind && last.nodes[last.nodes.length - 1] === u) {
      last.nodes.push(e.to);
    } else {
      segments.push({ kind: e.kind, nodes: [u, e.to] });
    }
  }

  return {
    steps: folded,
    nodes: [from, ...path.map((p) => p.e.to)],
    segments,
    lifts: folded.filter((s) => s.kind === 'l').length,
    runs: folded.reduce((acc, s, i) => acc + (s.kind === 'p' && (i === 0 || folded[i - 1].kind !== 'p') ? 1 : 0), 0),
    km: folded.reduce((a, s) => a + s.len, 0) / 1000,
    minutes: folded.reduce((a, s) => a + s.min, 0),
    climb: folded.reduce((a, s) => a + Math.max(0, s.dz), 0),
    descend: folded.reduce((a, s) => a + Math.max(0, -s.dz), 0),
    signature: folded.map((s) => s.kind + s.name).join('>'),
  };
}

function nearestNode(net, x, y, maxDist) {
  let best = -1;
  let bestD = maxDist;
  for (let i = 0; i < net.nodes.length; i++) {
    const d = Math.hypot(net.nodes[i][0] - x, net.nodes[i][1] - y);
    if (d < bestD) {
      bestD = d;
      best = i;
    }
  }
  return best >= 0 ? { index: best, dist: bestD } : null;
}

/* ---------- Status ---------- */

function buildStatus() {
  const doc = state.status;
  if (!doc) return;
  const officialRefs = new Map();
  for (const region of doc.regions) {
    for (const lift of region.lifts) {
      const key = norm(lift.name);
      if (!state.liftStatus.has(key)) state.liftStatus.set(key, { ...lift, region: region.name });
    }
    for (const piste of region.pistes) {
      const key = norm(piste.name);
      if (!state.pisteStatus.has(key)) state.pisteStatus.set(key, { ...piste, region: region.name });
      if (piste.ref) officialRefs.set(piste.ref, (officialRefs.get(piste.ref) || 0) + 1);
    }
  }
  for (const region of doc.regions) {
    for (const piste of region.pistes) {
      if (piste.ref && officialRefs.get(piste.ref) === 1 && !state.pisteRef.has(piste.ref)) {
        state.pisteRef.set(piste.ref, { ...piste, region: region.name });
      }
    }
  }
  for (const w of state.net.ways) {
    if (w.k === 'p' && w.r) state.refCount.set(w.r, (state.refCount.get(w.r) || 0) + 1);
  }
  for (const [ref, count] of state.refCount) {
    if (count === 1) state.refUnique.add(ref);
  }
}

function liftStatus(name) {
  return state.liftStatus.get(norm(name)) || null;
}

function pisteStatus(name, ref) {
  const byName = name ? state.pisteStatus.get(norm(name)) : null;
  if (byName) return byName;
  if (ref && state.refUnique.has(String(ref)) && state.pisteRef.has(String(ref))) {
    return state.pisteRef.get(String(ref));
  }
  return null;
}

function wayStatus(w) {
  if (w.k === 'l') return liftStatus(w.n);
  return pisteStatus(w.n, w.r);
}

function wayClosed(w) {
  const s = wayStatus(w);
  return Boolean(s && s.state === 'closed');
}

const shortRegion = (region) => String(region || '').split(' – ')[0];

function checkedLabel() {
  const d = new Date(state.status.checkedAt);
  const hh = String(d.getHours()).padStart(2, '0');
  const mm = String(d.getMinutes()).padStart(2, '0');
  return `${d.getDate()}.${d.getMonth() + 1}., ${hh}:${mm} Uhr`;
}

/* ---------- Search ---------- */

function searchPlaces(places, query, category, limit) {
  const max = limit || 7;
  const q = norm(query).trim();
  let list = places;
  if (category && category !== 'all') list = list.filter((p) => p.k === category);
  if (!q) return list.slice(0, max);
  const words = q.split(/\s+/).filter(Boolean);
  const scored = [];
  for (const p of list) {
    const n = norm(p.n);
    if (!words.every((w) => n.includes(w))) continue;
    let score = n.startsWith(q) ? 0 : 1;
    score += Math.min(n.indexOf(q), 40) / 100;
    scored.push({ p, score });
  }
  scored.sort((a, b) => a.score - b.score || a.p.n.length - b.p.n.length);
  return scored.slice(0, max).map((s) => s.p);
}

/* ---------- Rendering ---------- */

function renderChosen(which) {
  const box = $(`${which}-chosen`);
  const place = which === 'start' ? state.start : state.target;
  if (!place) {
    box.hidden = true;
    box.innerHTML = '';
    return;
  }
  box.hidden = false;
  box.innerHTML = `<span class="chosen-name">${esc(place.n)}</span><button type="button" data-clear="${which}">ändern</button>`;
}

function renderResults(which) {
  const input = $(`${which}-input`);
  const box = $(`${which}-results`);
  const category = which === 'start' ? state.startCat : state.targetCat;
  const current = which === 'start' ? state.start : state.target;
  const query = input.value;
  if (!query.trim() && current) {
    box.innerHTML = '';
    return;
  }
  const list = searchPlaces(state.net.places, query, category, 7);
  const reachable = which === 'target' ? reachableSet() : null;
  box.innerHTML = list.map((p) => {
    const meta = [PLACE_KIND[p.k], p.el ? `${p.el} m` : '', p.k === 'piste' && p.d ? (DIFF_LABEL[p.d] || p.d) : '']
      .filter(Boolean).join(' · ');
    let flag = '';
    if (reachable && p.k !== 'hut' && !reachable.has(p.i) && state.start) {
      const a = state.net.nodes[p.i];
      const b = state.net.nodes[state.start.i];
      if (Math.hypot(a[0] - b[0], a[1] - b[1]) > 900) flag = ' · heute kein Weg ab Start';
    }
    return `<button type="button" class="result" data-pick="${which}" data-index="${p.i}">
      <span class="result-name">${esc(p.n)}</span>
      <span class="result-meta">${esc(meta)}${flag}</span>
    </button>`;
  }).join('');
  if (!list.length) {
    box.innerHTML = '<p class="result-empty">Nichts gefunden. Andere Schreibweise probieren.</p>';
  }
}

let reachCache = { key: '', set: null };
function reachableSet() {
  if (!state.start || !state.graphOpen) return null;
  const key = state.start.i;
  if (reachCache.key === key) return reachCache.set;
  const seen = new Set([key]);
  const stack = [key];
  while (stack.length) {
    const u = stack.pop();
    for (const e of state.graphOpen[u]) {
      if (!seen.has(e.to)) {
        seen.add(e.to);
        stack.push(e.to);
      }
    }
  }
  reachCache = { key, set: seen };
  return seen;
}

function computeVariants() {
  state.variants = [];
  state.blockers = [];
  if (!state.start || !state.target || state.start.i === state.target.i) return;
  const profiles = [
    { id: 'easy', label: 'Leichteste', hint: 'so viel blau wie möglich' },
    { id: 'fast', label: 'Schnellste', hint: 'kürzeste Fahrzeit' },
    { id: 'lifts', label: 'Wenigste Lifte', hint: 'so wenig Umstiege wie möglich' },
  ];
  const seen = new Set();
  for (const p of profiles) {
    const route = findRoute(state.graphOpen, state.net, state.start.i, state.target.i, p.id);
    if (!route || seen.has(route.signature)) continue;
    seen.add(route.signature);
    state.variants.push({ ...p, route });
  }
  // Kein Weg über offene Anlagen: nur benennen, was ihn sperrt, aber keine Route darüber zeigen.
  if (!state.variants.length) {
    const only = findRoute(state.graphAll, state.net, state.start.i, state.target.i, 'fast');
    const closed = [];
    if (only) {
      for (const s of only.steps) {
        if (s.wi >= 0 && wayClosed(state.net.ways[s.wi]) && !closed.includes(s.name)) closed.push(s.name);
      }
    }
    state.blockers = closed;
  }
  state.profileIdx = 0;
}

function renderResult() {
  const section = $('result');
  const start = state.start;
  const target = state.target;
  if (!start || !target || start.i === target.i) {
    section.hidden = true;
    return;
  }
  section.hidden = false;
  $('result-title').textContent = `${start.n} → ${target.n}`;

  const variants = state.variants;
  $('variants').innerHTML = variants.length > 1
    ? variants.map((v, i) => `<button type="button" class="btn${i === state.profileIdx ? ' is-on' : ''}" data-variant="${i}">${esc(v.label)}</button>`).join('')
    : '';

  if (!variants.length) {
    $('metrics').innerHTML = '';
    $('summary').textContent = '';
    $('steps').innerHTML = '';
    const blockers = (state.blockers || []).length
      ? ` Auch die kürzeste Verbindung im Datensatz führt über gesperrte Anlagen (${state.blockers.join(', ')}). Ich zeige sie nicht als Route.`
      : '';
    $('closed-warn').hidden = false;
    $('closed-warn').textContent = `Zwischen ${start.n} und ${target.n} finde ich über offene Lifte und Pisten keinen Weg.${blockers} Bei Sektoren wie Rendl oder Warth-Schröcken fehlt die Verbindung ganz im Datensatz.`;
    drawMap(null);
    return;
  }

  const active = variants[Math.min(state.profileIdx, variants.length - 1)];
  const r = active.route;

  const metrics = [
    ['Lifte', String(r.lifts)],
    ['Abfahrten', String(r.runs)],
    ['Länge', km(r.km * 1000)],
    ['Fahrzeit', mins(r.minutes)],
    ['Höhenmeter', `+${Math.round(r.climb)} / −${Math.round(r.descend)}`],
  ];
  $('metrics').innerHTML = metrics.map(([k, v]) => `<div><dt>${k}</dt><dd>${esc(v)}</dd></div>`).join('');

  $('summary').textContent = `${r.lifts} ${r.lifts === 1 ? 'Lift' : 'Lifte'}, ${r.runs} ${r.runs === 1 ? 'Abfahrt' : 'Abfahrten'}, ${km(r.km * 1000)}, ${mins(r.minutes)}.`;

  const warn = $('closed-warn');
  warn.hidden = true;
  warn.textContent = '';

  $('steps').innerHTML = r.steps.map((s) => {
    const w = s.wi >= 0 ? state.net.ways[s.wi] : null;
    const st = w ? wayStatus(w) : null;
    const stateText = st ? (st.state === 'closed' ? 'geschlossen' : 'offen') : '';
    const detail = [s.sub, km(s.len), s.dz < -1 ? hm(s.dz) : s.dz > 1 ? `+${hm(s.dz)}` : '', mins(s.min), stateText]
      .filter(Boolean).join(' · ');
    const kind = s.kind === 'l' ? 'Bergfahrt' : s.kind === 'w' ? 'Fußweg' : (DIFF_LABEL[s.diff || ''] || 'Piste');
    const closedClass = st && st.state === 'closed' ? ' is-closed' : '';
    return `<li>
      <span class="step-name">${esc(s.name)}</span>
      <span class="step-kind${closedClass}">${esc(kind)}</span>
      <span class="step-detail">${esc(detail)}</span>
    </li>`;
  }).join('');

  drawMap(active.route);
}

/* ---------- Map ---------- */

function drawMap(route) {
  const net = state.net;
  const svg = $('map');
  const W = 400;
  const H = 300;
  const b = net.bounds;
  let minx = b[0];
  let miny = b[1];
  let maxx = b[2];
  let maxy = b[3];

  if (route && route.nodes.length > 1) {
    const xs = route.nodes.map((i) => net.nodes[i][0]);
    const ys = route.nodes.map((i) => net.nodes[i][1]);
    minx = Math.min(...xs); maxx = Math.max(...xs);
    miny = Math.min(...ys); maxy = Math.max(...ys);
    const factor = state.mapMode === 'wide' ? 0.9 : 0.16;
    const padX = Math.max((maxx - minx) * factor, state.mapMode === 'wide' ? 1400 : 260);
    const padY = Math.max((maxy - miny) * factor, state.mapMode === 'wide' ? 1400 : 260);
    minx -= padX; maxx += padX; miny -= padY; maxy += padY;
  } else if (state.start && state.mapMode === 'wide') {
    const c = net.nodes[state.start.i];
    minx = c[0] - 2500; maxx = c[0] + 2500; miny = c[1] - 2500; maxy = c[1] + 2500;
  }

  const w = Math.max(maxx - minx, 400);
  const h = Math.max(maxy - miny, 400);
  const u = w / 360;

  const buckets = { easy: [], intermediate: [], advanced: [], other: [], lift: [] };
  for (const way of net.ways) {
    if (way.p.length < 2) continue;
    let d = '';
    for (let i = 0; i < way.p.length; i++) {
      const n = net.nodes[way.p[i]];
      d += (i === 0 ? 'M' : 'L') + n[0].toFixed(0) + ',' + (-n[1]).toFixed(0);
    }
    if (way.k === 'l') buckets.lift.push(d);
    else if (way.x || !way.d) buckets.other.push(d);
    else (buckets[way.d] || buckets.other).push(d);
  }

  const line = (idx) => idx.map((i, k) => {
    const n = net.nodes[i];
    return (k === 0 ? 'M' : 'L') + n[0].toFixed(0) + ',' + (-n[1]).toFixed(0);
  }).join('');

  let routeSvg = '';
  if (route) {
    const segs = route.segments;
    const pistes = segs.filter((s) => s.kind === 'p').map((s) => line(s.nodes)).join('');
    const lifts = segs.filter((s) => s.kind === 'l').map((s) => line(s.nodes)).join('');
    const walks = segs.filter((s) => s.kind === 'w').map((s) => line(s.nodes)).join('');
    routeSvg = `
      <path d="${segs.map((s) => line(s.nodes)).join('')}" fill="none" stroke="#ffffff" stroke-width="${u * 6.5}" stroke-linecap="round" stroke-linejoin="round"/>
      <path d="${pistes}" fill="none" stroke="#4f8d7e" stroke-width="${u * 3.2}" stroke-linecap="round" stroke-linejoin="round"/>
      <path d="${lifts}" fill="none" stroke="#2f6d5f" stroke-width="${u * 3.2}" stroke-linecap="round" stroke-linejoin="round" stroke-dasharray="${u * 9} ${u * 5}"/>
      <path d="${walks}" fill="none" stroke="#8d8688" stroke-width="${u * 2.2}" stroke-linecap="round" stroke-linejoin="round" stroke-dasharray="${u * 2} ${u * 5}"/>`;
  }

  const pos = (i) => ({ x: net.nodes[i][0], y: -net.nodes[i][1] });
  let markers = '';
  if (state.start) {
    const p = pos(state.start.i);
    markers += `<circle cx="${p.x}" cy="${p.y}" r="${u * 7}" fill="#ffffff"/><circle cx="${p.x}" cy="${p.y}" r="${u * 4.6}" fill="#251f21"/>`;
  }
  if (state.target && state.target.i !== (state.start && state.start.i)) {
    const p = pos(state.target.i);
    markers += `<circle cx="${p.x}" cy="${p.y}" r="${u * 7.5}" fill="#ffffff"/><circle cx="${p.x}" cy="${p.y}" r="${u * 6}" fill="none" stroke="#4f8d7e" stroke-width="${u * 2.6}"/>`;
  }

  const shorten = (s) => (s.length > 24 ? s.slice(0, 23).trimEnd() + '…' : s);
  // Start und Ziel beschriften gegenläufig, damit die Namen nicht übereinander liegen,
  // wenn beide Punkte in der Umgebungsansicht nah beieinander stehen.
  const startAbove = !state.start || !state.target
    ? true
    : pos(state.start.i).y <= pos(state.target.i).y;
  const label = (place, dy) => {
    if (!place) return '';
    const p = pos(place.i);
    const right = p.x > minx + w * 0.62;
    return `<text x="${p.x + (right ? -u * 10 : u * 10)}" y="${p.y + dy}" text-anchor="${right ? 'end' : 'start'}" class="map-label" font-size="${u * 12}" stroke-width="${u * 3.5}">${esc(shorten(place.n))}</text>`;
  };

  svg.setAttribute('viewBox', `${minx.toFixed(0)} ${(-maxy).toFixed(0)} ${w.toFixed(0)} ${h.toFixed(0)}`);
  svg.setAttribute('preserveAspectRatio', 'xMidYMid meet');
  svg.classList.toggle('is-pickable', state.mapMode === 'wide');
  svg.innerHTML = `
    <g stroke-linecap="round" stroke-linejoin="round" fill="none" opacity="${route ? 0.55 : 1}">
      <path d="${buckets.other.join(' ')}" stroke="#d9d6d7" stroke-width="${u * 1.2}"/>
      <path d="${buckets.easy.join(' ')}" stroke="#7fa9d4" stroke-width="${u * 1.9}"/>
      <path d="${buckets.intermediate.join(' ')}" stroke="#c1705f" stroke-width="${u * 1.9}"/>
      <path d="${buckets.advanced.join(' ')}" stroke="#3a3336" stroke-width="${u * 1.9}"/>
      <path d="${buckets.lift.join(' ')}" stroke="#9b9597" stroke-width="${u * 1.5}" stroke-dasharray="${u * 6} ${u * 4}"/>
    </g>
    ${routeSvg}
    ${markers}
    ${label(state.start, startAbove ? -u * 10 : u * 19)}
    ${label(state.target, startAbove ? u * 19 : -u * 10)}`;
}

/* ---------- Status section ---------- */

function renderStatus() {
  const doc = state.status;
  if (!doc) return;
  let lifts = 0;
  let liftsOpen = 0;
  let pistes = 0;
  let pistesOpen = 0;
  const closedLifts = [];
  const closedPistes = [];
  for (const region of doc.regions) {
    for (const l of region.lifts) {
      lifts++;
      if (l.state === 'open') liftsOpen++;
      else closedLifts.push({ ...l, region: region.name });
    }
    for (const p of region.pistes) {
      pistes++;
      if (p.state === 'open') pistesOpen++;
      else closedPistes.push({ ...p, region: region.name });
    }
  }

  $('status-line').textContent = `Status ${checkedLabel()}`;
  $('snapshot-note').hidden = false;
  $('snapshot-note').innerHTML = `<strong>Der Status ist ein Schnappschuss.</strong> Offen oder geschlossen kommt von skiarlberg.at, abgerufen am ${checkedLabel()}. Die Seite fragt die Quelle nicht selbst ab, deshalb veraltet der Stand. Am Berg gilt die Beschilderung.`;

  $('status-metrics').innerHTML = [
    ['Lifte offen', `${liftsOpen} von ${lifts}`],
    ['Pisten offen', `${pistesOpen} von ${pistes}`],
  ].map(([k, v]) => `<div><dt>${k}</dt><dd>${esc(v)}</dd></div>`).join('');

  $('closed-lifts').innerHTML = closedLifts.map((l) => `<li>
      <span>${esc(l.name)}<span class="when">${esc(l.type || 'Anlage')} · ${esc(shortRegion(l.region))} · ${esc(l.hours || 'keine Zeiten')}</span></span>
      <span class="state">geschlossen</span>
    </li>`).join('');

  const byRegion = new Map();
  for (const p of closedPistes) {
    const key = shortRegion(p.region);
    if (!byRegion.has(key)) byRegion.set(key, []);
    const value = p.ref || p.label;
    if (!byRegion.get(key).includes(value)) byRegion.get(key).push(value);
  }
  $('closed-pistes').textContent = closedPistes.length
    ? `Geschlossene Pisten: ${[...byRegion].map(([region, nums]) => `${nums.join(', ')} (${region})`).join('; ')}.`
    : 'Alle Pisten sind offen.';

  $('status-source').innerHTML = `Quelle: <a href="${esc(doc.sourceLifts)}" target="_blank" rel="noopener noreferrer nofollow">Anlagen-Status Ski Arlberg</a>, <a href="${esc(doc.sourcePistes)}" target="_blank" rel="noopener noreferrer nofollow">Skiabfahrten-Status Ski Arlberg</a>. Statusgebiete: ${doc.regions.map((r) => esc(r.name)).join(' und ')}.`;

  const meta = state.net.meta;
  const osmDate = new Date(meta.osm);
  const osmLabel = Number.isNaN(osmDate.getTime()) ? meta.osm : `${osmDate.getDate()}.${osmDate.getMonth() + 1}.${osmDate.getFullYear()}`;
  $('sources').textContent = `Pisten, Lifte und Hütten: OpenStreetMap, Datenstand ${osmLabel} (ODbL). Höhen: SRTM 90 m. Status: skiarlberg.at, abgerufen am ${checkedLabel()}. Enthalten ist das zusammenhängende Gebiet um St. Anton mit St. Christoph, Stuben, Zürs und Lech; Rendl und Warth-Schröcken hängen nicht am selben Netz und fehlen als Ziele.`;
  $('foot-meta').textContent = `Privater Ski-Navi für Andreas. ${meta.lifts} Lifte und ${meta.pistes} Pisten im Netz, alles im Browser gerechnet, keine Server-Logs, keine Weitergabe des Standorts.`;
}

/* ---------- Interaction ---------- */

function setStart(place) {
  state.start = place;
  reachCache = { key: '', set: null };
  renderChosen('start');
  renderResults('start');
  renderResults('target');
  computeVariants();
  renderResult();
  drawMap(state.variants.length ? state.variants[Math.min(state.profileIdx, state.variants.length - 1)].route : null);
}

function setTarget(place) {
  state.target = place;
  renderChosen('target');
  renderResults('target');
  computeVariants();
  renderResult();
}

function placeByIndex(index) {
  return state.net.places.find((p) => p.i === index) || null;
}

function geoMessage(err) {
  if (!err) return 'Standort nicht verfügbar. Wähle den Start aus der Liste oder tippe in die Karte.';
  if (err.code === 1) return 'Du hast den Standort nicht freigegeben. Erlaube ihn in den Browser-Einstellungen für diese Seite oder wähle den Start aus der Liste.';
  if (err.code === 2) return 'Kein Standort-Signal. Im Gebäude oder ohne GPS dauert es manchmal; wähle den Start aus der Liste.';
  if (err.code === 3) return 'Der Standort kam zu langsam. Nochmal versuchen oder den Start aus der Liste wählen.';
  return 'Standort nicht verfügbar. Wähle den Start aus der Liste oder tippe in die Karte.';
}

function useLocation() {
  const note = $('geo-note');
  if (!navigator.geolocation) {
    note.textContent = 'Dieser Browser gibt keinen Standort her. Wähle den Start aus der Liste.';
    return;
  }
  note.textContent = 'Standort wird abgefragt …';
  navigator.geolocation.getCurrentPosition(
    (pos) => {
      const x = (pos.coords.longitude - state.net.origin.lon) * (M_LON * Math.cos((state.net.origin.lat * Math.PI) / 180));
      const y = (pos.coords.latitude - state.net.origin.lat) * M_LAT;
      const near = nearestNode(state.net, x, y, 3000);
      if (!near) {
        note.textContent = `Dein Standort liegt außerhalb des Gebiets (${Math.round(pos.coords.accuracy || 0)} m Genauigkeit). Wähle den Start aus der Liste.`;
        return;
      }
      const known = placeByIndex(near.index);
      const label = known ? known.n : 'Punkt auf der Piste';
      setStart({ n: label, k: 'lift', i: near.index, el: Math.round(state.net.nodes[near.index][2]) });
      note.textContent = `Start gesetzt: ${label} (${Math.round(near.dist)} m entfernt, ±${Math.round(pos.coords.accuracy || 0)} m).`;
      $('start-input').value = '';
      renderResults('start');
    },
    (err) => { note.textContent = geoMessage(err); },
    { enableHighAccuracy: true, timeout: 10000, maximumAge: 30000 },
  );
}

function setupVoice() {
  const SR = window.SpeechRecognition || window.webkitSpeechRecognition;
  const btn = $('mic-btn');
  const note = $('mic-note');
  if (!SR) {
    btn.hidden = true;
    note.textContent = 'Dieser Browser bietet keine Spracheingabe. Tippe das Ziel in das Feld.';
    return;
  }
  btn.hidden = false;
  note.textContent = '';
  let rec = null;
  btn.addEventListener('click', () => {
    if (rec) { rec.abort(); rec = null; btn.textContent = 'Ziel sprechen'; return; }
    try {
      rec = new SR();
    } catch (e) {
      note.textContent = 'Spracheingabe startet hier nicht. Tippe das Ziel in das Feld.';
      return;
    }
    rec.lang = 'de-DE';
    rec.interimResults = false;
    rec.maxAlternatives = 3;
    btn.textContent = 'Hört zu …';
    note.textContent = 'Sag dein Ziel, zum Beispiel „Ulmer Hütte“.';
    rec.onresult = (ev) => {
      const said = ev.results[0][0].transcript;
      const hit = searchPlaces(state.net.places, said, state.targetCat, 1)[0];
      if (hit) {
        setTarget(hit);
        note.textContent = `Gehört: „${said}“ – Ziel gesetzt: ${hit.n}.`;
      } else {
        note.textContent = `Gehört: „${said}“ – kein Ziel gefunden. Tippe es in das Feld.`;
        $('target-input').value = said;
        renderResults('target');
      }
    };
    rec.onerror = (ev) => {
      const code = ev && ev.error;
      note.textContent = code === 'not-allowed' || code === 'service-not-allowed'
        ? 'Das Mikrofon ist gesperrt. Erlaube es in den Browser-Einstellungen oder tippe das Ziel.'
        : 'Spracheingabe hat nicht geklappt. Tippe das Ziel in das Feld.';
    };
    rec.onend = () => { btn.textContent = 'Ziel sprechen'; rec = null; };
    try {
      rec.start();
    } catch (e) {
      note.textContent = 'Spracheingabe startet hier nicht. Tippe das Ziel in das Feld.';
      btn.textContent = 'Ziel sprechen';
    }
  });
}

function wire() {
  for (const which of ['start', 'target']) {
    const input = $(`${which}-input`);
    input.addEventListener('input', () => renderResults(which));
    input.addEventListener('focus', () => renderResults(which));
  }

  document.querySelectorAll('[data-cat]').forEach((group) => {
    const which = group.getAttribute('data-cat');
    group.addEventListener('click', (ev) => {
      const btn = ev.target.closest('[data-cat-value]');
      if (!btn) return;
      const value = btn.getAttribute('data-cat-value');
      if (which === 'start') state.startCat = value; else state.targetCat = value;
      group.querySelectorAll('.chip').forEach((c) => c.classList.toggle('is-on', c === btn));
      renderResults(which);
    });
  });

  document.addEventListener('click', (ev) => {
    const pick = ev.target.closest('[data-pick]');
    if (pick) {
      const which = pick.getAttribute('data-pick');
      const place = placeByIndex(Number(pick.getAttribute('data-index')));
      if (!place) return;
      if (which === 'start') { setStart(place); $('start-input').value = ''; }
      else { setTarget(place); $('target-input').value = ''; }
      renderResults(which);
      return;
    }
    const clear = ev.target.closest('[data-clear]');
    if (clear) {
      const which = clear.getAttribute('data-clear');
      if (which === 'start') { state.start = null; renderChosen('start'); renderResult(); }
      else { state.target = null; renderChosen('target'); computeVariants(); renderResult(); }
      return;
    }
    const variant = ev.target.closest('[data-variant]');
    if (variant) {
      state.profileIdx = Number(variant.getAttribute('data-variant'));
      renderResult();
      return;
    }
    const startBtn = ev.target.closest('[data-start]');
    if (startBtn) {
      const name = startBtn.getAttribute('data-start');
      const place = state.net.places.find((p) => p.n === name);
      if (place) setStart(place);
      return;
    }
    const targetBtn = ev.target.closest('[data-target]');
    if (targetBtn) {
      const name = targetBtn.getAttribute('data-target');
      const place = state.net.places.find((p) => p.n === name);
      if (place) setTarget(place);
    }
  });

  $('geo-btn').addEventListener('click', useLocation);

  $('mode-route').addEventListener('click', () => {
    state.mapMode = 'route';
    $('mode-route').classList.add('is-on');
    $('mode-wide').classList.remove('is-on');
    $('map-hint').textContent = '';
    drawMap(state.variants.length ? state.variants[Math.min(state.profileIdx, state.variants.length - 1)].route : null);
  });
  $('mode-wide').addEventListener('click', () => {
    state.mapMode = 'wide';
    $('mode-wide').classList.add('is-on');
    $('mode-route').classList.remove('is-on');
    $('map-hint').textContent = 'Tippe in die Karte, um dort einen Startpunkt zu setzen.';
    drawMap(state.variants.length ? state.variants[Math.min(state.profileIdx, state.variants.length - 1)].route : null);
  });

  $('map').addEventListener('click', (ev) => {
    if (state.mapMode !== 'wide') return;
    const svg = $('map');
    const rect = svg.getBoundingClientRect();
    const vb = svg.viewBox.baseVal;
    const scale = Math.min(rect.width / vb.width, rect.height / vb.height);
    const offsetX = (rect.width - vb.width * scale) / 2;
    const offsetY = (rect.height - vb.height * scale) / 2;
    const mx = (ev.clientX - rect.left - offsetX) / scale + vb.x;
    const my = (ev.clientY - rect.top - offsetY) / scale + vb.y;
    const near = nearestNode(state.net, mx, -my, 600);
    if (!near) return;
    const ele = Math.round(state.net.nodes[near.index][2]);
    const known = placeByIndex(near.index);
    const way = state.net.ways.find((w) => w.k === 'p' && w.p.includes(near.index));
    const onPiste = way ? (way.r ? `Piste ${way.r}${way.n ? ' – ' + way.n : ''}` : (way.n || 'Piste ohne Nummer')) : null;
    const label = known ? known.n : `${onPiste || 'Punkt im Gelände'} (${ele} m)`;
    setStart({ n: label, k: 'lift', i: near.index, el: ele });
    $('geo-note').textContent = `Start gesetzt: ${label}.`;
    state.mapMode = 'route';
    $('mode-route').classList.add('is-on');
    $('mode-wide').classList.remove('is-on');
    $('map-hint').textContent = '';
    drawMap(state.variants.length ? state.variants[Math.min(state.profileIdx, state.variants.length - 1)].route : null);
  });
}

/* ---------- Boot ---------- */

async function boot() {
  try {
    const [netRes, statusRes] = await Promise.all([
      fetch('network.json', { cache: 'force-cache' }),
      fetch('status.json', { cache: 'force-cache' }),
    ]);
    state.net = await netRes.json();
    state.status = await statusRes.json();
  } catch (e) {
    document.querySelector('.intro').textContent = 'Die Netzdaten konnten nicht geladen werden. Seite neu laden.';
    return;
  }

  buildStatus();
  state.graphAll = buildGraph(state.net);
  state.graphOpen = buildGraph(state.net, (w) => wayClosed(w));

  wire();
  setupVoice();
  renderStatus();

  const defaultStart = state.net.places.find((p) => p.n === 'Galzigbahn – Talstation');
  const defaultTarget = state.net.places.find((p) => p.n === 'Ulmer Hütte');
  if (defaultStart) setStart(defaultStart);
  if (defaultTarget) setTarget(defaultTarget);
  renderChosen('start');
  renderChosen('target');

  if ('serviceWorker' in navigator) {
    navigator.serviceWorker.register('sw.js').catch(() => {});
  }
}

boot();
