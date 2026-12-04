/**
 * Rise & Run for Subway Builder
 * Raise, lower or slope a stretch of existing track live, with ramps that spill over into the
 * neighbouring track at one constant grade until they fit the grade limit.
 *
 * How the live update works (checked against the 1.8.4 game code):
 *  - api.gameState.getTracks() returns the game's own track objects, so their elevations can be set.
 *  - The game caches each track's speed profile (which includes the grade slowdown) per track object,
 *    keyed by its track type object. api.trains.modifyTrainType(id, {}) replaces the type object,
 *    which makes the game work those profiles out again.
 *  - api.build.placeBlueprintTracks([]) places nothing, but hands the whole track list back to the game,
 *    which recalculates speeds and stations and sends the new track data to the simulation.
 */
(function () {
  'use strict';

  // ---- settings ---------------------------------------------------------------------------
  var PICK_RADIUS_PX = 25;       // how close a click must be to a track end or station
  var PARALLEL_MAX_M = 30;       // furthest a parallel track may run from the picked track
  var PARALLEL_MAX_ANGLE = 25;   // largest direction difference (degrees) for a parallel track
  var PARALLEL_SAME_TYPE = true; // parallel tracks must use the same track type as the picked one
  var MAX_RAMP_M = 20000;        // a ramp gives up after this much track
  var MAX_PATH_FACTOR = 3;       // path search limit: this times the straight distance, plus 3 km
  var BUTTON_ICON = 'TrendingUp';
  var PANEL_MAX_HEIGHT = 900;    // the panel grows with its content up to this height (px)
  // -----------------------------------------------------------------------------------------

  var TAG = '[Rise & Run]';
  var api = window.SubwayBuilderAPI;
  if (!api) {
    console.error(TAG + ' SubwayBuilderAPI not found.');
    return;
  }

  // =========================================================================================
  // Engine (no UI; also usable from the console as window.RiseAndRun.engine)
  // =========================================================================================

  var LEVEL_TOL = 0.5; // ends at one point within this many metres count as the same level

  function pointKey(c) { return c[0].toFixed(6) + ',' + c[1].toFixed(6); }

  function buildGraph(tracks) {
    var nodes = [];
    var atPoint = new Map();
    var endNode = new Map();
    for (var i = 0; i < tracks.length; i++) {
      var t = tracks[i];
      if (!t || !t.coords || t.coords.length < 2) continue;
      for (var e = 0; e < 2; e++) {
        var end = e === 0 ? 's' : 'e';
        var c = e === 0 ? t.coords[0] : t.coords[t.coords.length - 1];
        var elev = e === 0 ? t.startElevation : t.endElevation;
        var k = pointKey(c);
        var list = atPoint.get(k);
        if (!list) { list = []; atPoint.set(k, list); }
        var n = null;
        for (var j = 0; j < list.length; j++) if (Math.abs(list[j].elev - elev) <= LEVEL_TOL) { n = list[j]; break; }
        if (!n) { n = { id: nodes.length, coord: c, elev: elev, ends: [] }; nodes.push(n); list.push(n); }
        n.ends.push({ t: t, end: end });
        endNode.set(t.id + '|' + end, n);
      }
    }
    return { nodes: nodes, endNode: endNode, byId: new Map(tracks.map(function (t) { return [t.id, t]; })) };
  }

  function nodeAt(g, t, end) { return g.endNode.get(t.id + '|' + end); }
  function farEnd(g, t, n) {
    var s = nodeAt(g, t, 's');
    return s === n ? { node: nodeAt(g, t, 'e'), end: 'e' } : { node: s, end: 's' };
  }
  function trackLen(t) { return t.length > 0 ? t.length : 0.001; }

  // Metres between two [lng, lat] points (equirectangular, fine at track scale)
  function dist(a, b) {
    var R = 6371008.8, rad = Math.PI / 180;
    var x = (b[0] - a[0]) * rad * Math.cos(((a[1] + b[1]) / 2) * rad);
    var y = (b[1] - a[1]) * rad;
    return Math.sqrt(x * x + y * y) * R;
  }

  // Heading (radians) of track t where it touches node n: leaving = pointing away from n into t
  function headingAt(t, n, g, leaving) {
    var atStart = nodeAt(g, t, 's') === n;
    var cs = t.coords, i0 = atStart ? 0 : cs.length - 1, i1 = atStart ? 1 : cs.length - 2;
    var a = cs[i0], b = cs[i1];
    var lat = a[1] * Math.PI / 180;
    var hd = Math.atan2((b[1] - a[1]) * 110540, (b[0] - a[0]) * 111320 * Math.cos(lat));
    return leaving ? hd : hd + Math.PI; // arriving into n = opposite of leaving
  }
  function turnDeg(a, b) { var d = Math.abs(a - b) % (2 * Math.PI); if (d > Math.PI) d = 2 * Math.PI - d; return d * 180 / Math.PI; }
  var MAX_TURN_DEG = 60; // a path may not turn more than this at a joint (no reversing through crossovers)

  // Shortest drivable path along track between two nodes (Dijkstra over [node, arrived-by track])
  function shortestPath(g, from, to, limitM, blocked) {
    var key = function (n, t) { return n.id + '|' + (t ? t.id : ''); };
    var best = new Map([[key(from, null), 0]]);
    var prev = new Map();
    var heap = [[0, from, null]];
    function push(item) {
      heap.push(item); var i = heap.length - 1;
      while (i > 0) { var p = (i - 1) >> 1; if (heap[p][0] <= heap[i][0]) break; var tmp = heap[p]; heap[p] = heap[i]; heap[i] = tmp; i = p; }
    }
    function pop() {
      var top = heap[0], last = heap.pop();
      if (heap.length) {
        heap[0] = last; var i = 0;
        for (;;) {
          var l = 2 * i + 1, r = l + 1, m = i;
          if (l < heap.length && heap[l][0] < heap[m][0]) m = l;
          if (r < heap.length && heap[r][0] < heap[m][0]) m = r;
          if (m === i) break; var tmp = heap[m]; heap[m] = heap[i]; heap[i] = tmp; i = m;
        }
      }
      return top;
    }
    var goal = null;
    while (heap.length) {
      var cur = pop(), d = cur[0], n = cur[1], tin = cur[2], k = key(n, tin);
      if (d > (best.get(k) ?? Infinity)) continue;
      if (n === to) { goal = k; break; }
      if (d > limitM) break;
      var arrive = tin ? headingAt(tin, n, g, false) : null;
      for (var i = 0; i < n.ends.length; i++) {
        var t = n.ends[i].t;
        if (t === tin || (blocked && blocked.has(t.id))) continue;
        if (arrive !== null && turnDeg(arrive, headingAt(t, n, g, true)) > MAX_TURN_DEG) continue;
        var nx = farEnd(g, t, n).node;
        var nk = key(nx, t), nd = d + trackLen(t);
        if (nd < (best.get(nk) ?? Infinity)) { best.set(nk, nd); prev.set(nk, { key: k, node: n, t: t }); push([nd, nx, t]); }
      }
    }
    if (!goal) return null;
    var nodes = [to], tracks = [], ck = goal;
    while (prev.has(ck)) { var p = prev.get(ck); tracks.unshift(p.t); nodes.unshift(p.node); ck = p.key; }
    var s = [0];
    for (var q = 0; q < tracks.length; q++) s.push(s[q] + trackLen(tracks[q]));
    return { nodes: nodes, tracks: tracks, s: s, length: s[s.length - 1] };
  }

  // Project a point onto a path polyline built from its tracks' coordinates; returns distance along it
  function pathPolyline(g, path) {
    var pts = [], acc = [];
    for (var i = 0; i < path.tracks.length; i++) {
      var t = path.tracks[i];
      var fwd = nodeAt(g, t, 's') === path.nodes[i];
      var cs = fwd ? t.coords : t.coords.slice().reverse();
      var startS = path.s[i], geomLen = 0, local = [0];
      for (var j = 1; j < cs.length; j++) { geomLen += dist(cs[j - 1], cs[j]); local.push(geomLen); }
      var scale = geomLen > 0 ? trackLen(t) / geomLen : 0;
      for (var j2 = (i === 0 ? 0 : 1); j2 < cs.length; j2++) { pts.push(cs[j2]); acc.push(startS + local[j2] * scale); }
    }
    return { pts: pts, acc: acc };
  }
  function project(poly, p) {
    var best = { d: Infinity, s: 0, bearing: 0 };
    for (var i = 1; i < poly.pts.length; i++) {
      var a = poly.pts[i - 1], b = poly.pts[i];
      var ab = dist(a, b); if (ab === 0) continue;
      // local planar projection in metres
      var lat = a[1] * Math.PI / 180, kx = 111320 * Math.cos(lat), ky = 110540;
      var bx = (b[0] - a[0]) * kx, by = (b[1] - a[1]) * ky, px = (p[0] - a[0]) * kx, py = (p[1] - a[1]) * ky;
      var f = Math.max(0, Math.min(1, (px * bx + py * by) / (bx * bx + by * by)));
      var dx = px - f * bx, dy = py - f * by, d = Math.sqrt(dx * dx + dy * dy);
      if (d < best.d) best = { d: d, s: poly.acc[i - 1] + f * (poly.acc[i] - poly.acc[i - 1]), bearing: Math.atan2(by, bx) };
    }
    return best;
  }
  function trackBearing(t) {
    var a = t.coords[0], b = t.coords[t.coords.length - 1];
    var lat = a[1] * Math.PI / 180;
    return Math.atan2((b[1] - a[1]) * 110540, (b[0] - a[0]) * 111320 * Math.cos(lat));
  }
  function angleDiffDeg(a, b) {
    var d = Math.abs(a - b) % (2 * Math.PI); if (d > Math.PI) d = 2 * Math.PI - d;
    if (d > Math.PI / 2) d = Math.PI - d; // direction of travel does not matter
    return d * 180 / Math.PI;
  }

  function stationIndex(stations) {
    var byTrack = new Map();
    for (var i = 0; i < stations.length; i++) {
      var st = stations[i];
      (st.trackIds || []).forEach(function (id) { byTrack.set(id, st); });
    }
    return byTrack;
  }
  function stationIsFlat(st, g) {
    var vals = [];
    (st.trackIds || []).forEach(function (id) { var t = g.byId.get(id); if (t) vals.push(t.startElevation, t.endElevation); });
    if (!vals.length) return true;
    var mn = Math.min.apply(null, vals), mx = Math.max.apply(null, vals);
    return mx - mn < 1e-6;
  }

  function slopeLimitFor(trackTypeId, userMax) {
    var lim = userMax > 0 ? userMax : Infinity;
    try {
      var tt = api.trains && api.trains.getTrainType ? api.trains.getTrainType(trackTypeId) : null;
      var m = tt && tt.stats ? tt.stats.maxSlopePercentage : undefined;
      if (typeof m === 'number' && m > 0) lim = Math.min(lim, m);
    } catch (e) { /* ignore */ }
    return lim;
  }

  /**
   * Work out a plan. opts:
   *  selection: 'track' | 'stations'
   *  start, end: node ids (track selection) or station ids (station selection)
   *  parallel: boolean (track selection only)
   *  mode: 'flat' | 'slope'
   *  height (flat), startHeight / endHeight (slope): metres
   *  maxGrade: percent (0 or empty = only the track type limit)
   */
  function plan(opts, tracks, stations) {
    var g = buildGraph(tracks);
    var stByTrack = stationIndex(stations);
    var stById = new Map(stations.map(function (s) { return [s.id, s]; }));
    var result = { ok: false, errors: [], warnings: [], stretch: new Set(), ramps: [], changes: new Map(), lanes: 0 };
    var target = new Map(); // node -> new elevation
    var userMax = Number(opts.maxGrade) > 0 ? Number(opts.maxGrade) : 0;

    function setTarget(n, v, why) {
      if (target.has(n) && Math.abs(target.get(n) - v) > 1e-6) {
        result.warnings.push({ kind: 'conflict', text: 'Two parts of the edit want different heights at one point (' + why + '); kept ' + target.get(n).toFixed(2) + ' m.' , coord: n.coord });
        return;
      }
      target.set(n, v);
    }
    function profile(s, L) {
      if (opts.mode === 'flat') return Number(opts.height);
      if (s < 2) s = 0; else if (s > L - 2) s = L; // ends of parallel tracks sit near, not on, the picks
      var a = Number(opts.startHeight), b = Number(opts.endHeight);
      if (L <= 0) return a;
      var f = Math.max(0, Math.min(1, s / L));
      return a + (b - a) * f;
    }

    // ---- 1. the stretch ----------------------------------------------------------------
    if (opts.selection === 'stations') {
      var A = stById.get(opts.start), B = stById.get(opts.end);
      if (!A || !B) { result.errors.push('Pick both stations.'); return result; }
      if (A === B) { result.errors.push('Pick two different stations.'); return result; }
      var aTracks = (A.trackIds || []).map(function (id) { return g.byId.get(id); }).filter(Boolean);
      var bTracks = (B.trackIds || []).map(function (id) { return g.byId.get(id); }).filter(Boolean);
      var aSet = new Set(aTracks.map(function (t) { return t.id; })), bSet = new Set(bTracks.map(function (t) { return t.id; }));
      var aNodes = new Set(), bNodes = new Set();
      aTracks.forEach(function (t) { aNodes.add(nodeAt(g, t, 's')); aNodes.add(nodeAt(g, t, 'e')); });
      bTracks.forEach(function (t) { bNodes.add(nodeAt(g, t, 's')); bNodes.add(nodeAt(g, t, 'e')); });
      var limitM = MAX_PATH_FACTOR * dist(A.coords, B.coords) + 3000;
      // Every way out of A's platforms that reaches B's platforms without passing other platforms of A or B
      var blocked = new Set([].concat(Array.from(aSet), Array.from(bSet)));
      var lanes = [];
      aNodes.forEach(function (an) {
        bNodes.forEach(function (bn) {
          var p = shortestPath(g, an, bn, limitM, blocked);
          if (p && p.tracks.length) lanes.push(p);
        });
      });
      // drop detours: keep paths close to the shortest one, then one path per set of tracks
      lanes.sort(function (x, y) { return x.length - y.length; });
      if (lanes.length) {
        var maxLen = lanes[0].length * 1.5 + 300;
        lanes = lanes.filter(function (p) { return p.length <= maxLen; });
      }
      var used = new Set();
      var kept = [];
      lanes.forEach(function (p) {
        if (p.tracks.some(function (t) { return used.has(t.id); })) return;
        p.tracks.forEach(function (t) { used.add(t.id); });
        kept.push(p);
      });
      if (!kept.length) { result.errors.push('No track connects ' + A.name + ' and ' + B.name + ' within ' + Math.round(limitM) + ' m.'); return result; }
      result.lanes = kept.length;
      var ha = opts.mode === 'flat' ? Number(opts.height) : Number(opts.startHeight);
      var hb = opts.mode === 'flat' ? Number(opts.height) : Number(opts.endHeight);
      aTracks.forEach(function (t) { result.stretch.add(t.id); setTarget(nodeAt(g, t, 's'), ha, A.name); setTarget(nodeAt(g, t, 'e'), ha, A.name); });
      bTracks.forEach(function (t) { result.stretch.add(t.id); setTarget(nodeAt(g, t, 's'), hb, B.name); setTarget(nodeAt(g, t, 'e'), hb, B.name); });
      kept.forEach(function (p) {
        p.tracks.forEach(function (t) { result.stretch.add(t.id); });
        for (var i = 1; i < p.nodes.length - 1; i++) setTarget(p.nodes[i], ha + (hb - ha) * (p.s[i] / p.length), 'between the stations');
      });
    } else {
      var na = g.nodes[opts.start], nb = g.nodes[opts.end];
      if (!na || !nb) { result.errors.push('Pick a start and an end on the track.'); return result; }
      if (na === nb) { result.errors.push('Start and end are the same point.'); return result; }
      var main = shortestPath(g, na, nb, MAX_PATH_FACTOR * dist(na.coord, nb.coord) + 3000, null);
      if (!main) { result.errors.push('No track a train could run along connects the start and end. They may be on different tracks; pick both on the same one.'); return result; }
      result.lanes = 1;
      main.tracks.forEach(function (t) { result.stretch.add(t.id); });
      main.nodes.forEach(function (n, i) { setTarget(n, profile(main.s[i], main.length), 'picked track'); });

      if (opts.parallel) {
        var poly = pathPolyline(g, main);
        var mainTypes = new Set(main.tracks.map(function (t) { return t.trackType; }));
        var cand = new Set();
        // tracks running alongside: close to the path, same direction, inside the picked span
        tracks.forEach(function (t) {
          if (result.stretch.has(t.id) || !t.coords || t.coords.length < 2) return;
          if (PARALLEL_SAME_TYPE && !mainTypes.has(t.trackType)) return;
          var mid = t.coords[Math.floor(t.coords.length / 2)];
          if (Math.abs(mid[0] - na.coord[0]) > 0.5 || Math.abs(mid[1] - na.coord[1]) > 0.5) return; // quick reject
          var pr = project(poly, mid);
          if (pr.d > PARALLEL_MAX_M || pr.s < 0 || pr.s > main.length) return;
          var p0 = project(poly, t.coords[0]), p1 = project(poly, t.coords[t.coords.length - 1]);
          if (p0.d > PARALLEL_MAX_M * 1.5 || p1.d > PARALLEL_MAX_M * 1.5) return;
          if (angleDiffDeg(trackBearing(t), pr.bearing) > PARALLEL_MAX_ANGLE) return;
          cand.add(t);
        });
        var laneCount = 0, seenNode = new Set();
        cand.forEach(function (t) {
          result.stretch.add(t.id);
          [nodeAt(g, t, 's'), nodeAt(g, t, 'e')].forEach(function (n) {
            var pr = project(poly, n.coord);
            setTarget(n, profile(pr.s, main.length), 'parallel track');
            seenNode.add(n);
          });
        });
        // count lanes as connected groups of parallel tracks
        var comp = new Map(), idx = 0;
        cand.forEach(function (t) {
          if (comp.has(t.id)) return; idx++;
          var stack = [t];
          while (stack.length) {
            var x = stack.pop(); if (comp.has(x.id)) continue; comp.set(x.id, idx);
            [nodeAt(g, x, 's'), nodeAt(g, x, 'e')].forEach(function (n) { n.ends.forEach(function (en) { if (cand.has(en.t) && !comp.has(en.t.id)) stack.push(en.t); }); });
          }
        });
        laneCount = idx;
        result.lanes += laneCount;
      }
    }

    // ---- 2. track joining two edited points (crossovers etc.) joins the stretch --------------
    tracks.forEach(function (t) {
      if (result.stretch.has(t.id)) return;
      var s = nodeAt(g, t, 's'), e = nodeAt(g, t, 'e');
      if (s && e && target.has(s) && target.has(e)) result.stretch.add(t.id);
    });

    // ---- 3. grades inside the stretch and flat stations -------------------------------------
    result.stretch.forEach(function (id) {
      var t = g.byId.get(id);
      var a = target.get(nodeAt(g, t, 's')), b = target.get(nodeAt(g, t, 'e'));
      if (a === undefined || b === undefined) return;
      var grade = Math.abs(b - a) / trackLen(t) * 100;
      var lim = slopeLimitFor(t.trackType, userMax);
      if (grade > lim + 1e-9) {
        result.errors.push('Too steep inside the stretch: ' + grade.toFixed(2) + '% on a ' + Math.round(trackLen(t)) + ' m segment, limit ' + lim + '%. Change the heights or pick a longer stretch.');
      }
    });
    if (result.errors.length) { result.errors = Array.from(new Set(result.errors)).slice(0, 5); }

    var flatStationsWarned = new Set();
    function checkStation(t, newA, newB, where) {
      var st = stByTrack.get(t.id);
      if (!st || flatStationsWarned.has(st.id)) return;
      if (!stationIsFlat(st, g)) return; // already sloped: may be re-sloped freely
      var pieces = (st.trackIds || []).map(function (id) { return g.byId.get(id); }).filter(Boolean);
      var vals = [];
      pieces.forEach(function (p) {
        var a = p === t ? newA : (target.get(nodeAt(g, p, 's')) ?? p.startElevation);
        var b = p === t ? newB : (target.get(nodeAt(g, p, 'e')) ?? p.endElevation);
        vals.push(a, b);
      });
      if (Math.max.apply(null, vals) - Math.min.apply(null, vals) > 1e-6) {
        flatStationsWarned.add(st.id);
        result.warnings.push({ kind: 'station', text: (st.name || 'A station') + ' is flat now and would become sloped (' + where + ').', coord: st.coords });
      }
    }
    result.stretch.forEach(function (id) {
      var t = g.byId.get(id);
      var a = target.get(nodeAt(g, t, 's')), b = target.get(nodeAt(g, t, 'e'));
      if (a !== undefined && b !== undefined) checkStation(t, a, b, 'inside the edited stretch');
    });

    // ---- 4. ramps: every track leaving an edited point gets one ------------------------------
    var rampNodeTarget = new Map();
    target.forEach(function (h, E) {
      E.ends.forEach(function (en) {
        var t0 = en.t;
        if (result.stretch.has(t0.id)) return;
        var oldE = en.end === 's' ? t0.startElevation : t0.endElevation;
        if (Math.abs(h - oldE) < 1e-9) return; // height not changing here
        var items = [], L = 0, cur = E, t = t0, lim = userMax > 0 ? userMax : Infinity, stop = null, steps = 0;
        for (;;) {
          var fe = farEnd(g, t, cur), next = fe.node;
          L += trackLen(t);
          lim = Math.min(lim, slopeLimitFor(t.trackType, userMax));
          items.push({ t: t, from: cur, to: next, sTo: L, fromEnd: fe.end === 'e' ? 's' : 'e' });
          var oldNext = fe.end === 's' ? t.startElevation : t.endElevation;
          var grade = Math.abs(h - oldNext) / L * 100;
          if (target.has(next)) { stop = { why: 'loop', grade: grade, oldEnd: oldNext }; break; }
          if (grade <= lim + 1e-9) { stop = { why: 'fits', grade: grade, oldEnd: oldNext }; break; }
          if (next.ends.length !== 2) { stop = { why: next.ends.length > 2 ? 'junction' : 'deadend', grade: grade, oldEnd: oldNext }; break; }
          if (L >= MAX_RAMP_M) { stop = { why: 'length', grade: grade, oldEnd: oldNext }; break; }
          var other = next.ends[0].t === t ? next.ends[1].t : next.ends[0].t;
          if (result.stretch.has(other.id)) { stop = { why: 'loop', grade: grade, oldEnd: oldNext }; break; }
          cur = next; t = other;
          if (++steps > 5000) { stop = { why: 'length', grade: grade, oldEnd: oldNext }; break; }
        }
        var endNode = items[items.length - 1].to;
        var hEnd = stop.oldEnd;
        if (stop.why === 'loop') {
          result.warnings.push({ kind: 'loop', text: 'A ramp ran back into the edited stretch after ' + Math.round(L) + ' m; that side was left unchanged.', coord: endNode.coord });
          return;
        }
        var ramp = { from: E.coord, length: L, grade: stop.grade, limit: lim, segments: items.length, trackIds: items.map(function (x) { return x.t.id; }), why: stop.why, endCoord: endNode.coord };
        result.ramps.push(ramp);
        if (stop.why !== 'fits') {
          var reason = stop.why === 'junction' ? 'reaches a junction' : stop.why === 'deadend' ? 'reaches the end of the track' : 'is longer than ' + MAX_RAMP_M + ' m';
          result.warnings.push({ kind: 'grade', text: 'A ramp ' + reason + ' after ' + Math.round(L) + ' m and stops there at ' + stop.grade.toFixed(2) + '%, over the ' + (isFinite(lim) ? lim + '%' : 'no') + ' limit.', coord: endNode.coord });
        }
        // heights along the ramp: one constant grade from E to the far end
        items.forEach(function (it, i) {
          var hFrom = i === 0 ? h : rampNodeTarget.get(it.from);
          var hTo = i === items.length - 1 ? hEnd : h + (hEnd - h) * (it.sTo / L);
          if (i < items.length - 1) {
            if (rampNodeTarget.has(it.to) && Math.abs(rampNodeTarget.get(it.to) - hTo) > 1e-6) {
              result.warnings.push({ kind: 'conflict', text: 'Two ramps meet at one point with different heights; kept the first.', coord: it.to.coord });
              hTo = rampNodeTarget.get(it.to);
            }
            rampNodeTarget.set(it.to, hTo);
          }
          var newS = it.fromEnd === 's' ? hFrom : hTo, newE = it.fromEnd === 's' ? hTo : hFrom;
          result.changes.set(it.t.id, { start: newS, end: newE, kind: 'ramp' });
          checkStation(it.t, newS, newE, 'on a ramp');
        });
      });
    });

    // ---- 5. stretch changes ---------------------------------------------------------------
    result.stretch.forEach(function (id) {
      var t = g.byId.get(id);
      var a = target.get(nodeAt(g, t, 's')), b = target.get(nodeAt(g, t, 'e'));
      result.changes.set(id, { start: a !== undefined ? a : t.startElevation, end: b !== undefined ? b : t.endElevation, kind: 'stretch' });
    });
    // drop changes that change nothing
    result.changes.forEach(function (c, id) {
      var t = g.byId.get(id);
      if (Math.abs(c.start - t.startElevation) < 1e-9 && Math.abs(c.end - t.endElevation) < 1e-9 && c.kind === 'ramp') result.changes.delete(id);
    });
    result.ok = result.errors.length === 0;
    return result;
  }

  function refreshGame(changedTracks) {
    // 1. new track type objects, so the game recalculates the cached speed profiles (grade slowdown)
    var types = new Set(changedTracks.map(function (t) { return t.trackType; }));
    types.forEach(function (id) {
      try { if (api.trains && api.trains.getTrainType && api.trains.getTrainType(id)) api.trains.modifyTrainType(id, {}); }
      catch (e) { console.warn(TAG + ' Could not refresh track type ' + id, e); }
    });
    // 2. hand the track list back to the game: speeds, stations and the simulation update
    try {
      var r = api.build.placeBlueprintTracks([]);
      if (r && r.success === false) console.warn(TAG + ' Refresh was refused:', r.error);
    } catch (e) { console.warn(TAG + ' Refresh failed', e); }
  }

  var undoStack = [];
  function applyPlan(p) {
    var tracks = api.gameState.getTracks();
    var byId = new Map(tracks.map(function (t) { return [t.id, t]; }));
    var before = [], changed = [];
    p.changes.forEach(function (c, id) {
      var t = byId.get(id); if (!t) return;
      before.push({ id: id, start: t.startElevation, end: t.endElevation });
      t.startElevation = c.start; t.endElevation = c.end;
      changed.push(t);
    });
    if (!changed.length) return 0;
    undoStack.push(before);
    refreshGame(changed);
    return changed.length;
  }
  function undo() {
    var last = undoStack.pop(); if (!last) return 0;
    var byId = new Map(api.gameState.getTracks().map(function (t) { return [t.id, t]; }));
    var changed = [];
    last.forEach(function (o) { var t = byId.get(o.id); if (t) { t.startElevation = o.start; t.endElevation = o.end; changed.push(t); } });
    refreshGame(changed);
    return changed.length;
  }

  // =========================================================================================
  // Map picking and preview
  // =========================================================================================

  var SRC = 'rise-and-run-preview';
  var state = {
    selection: 'track', parallel: true, mode: 'flat',
    height: '', startHeight: '', endHeight: '', maxGrade: '',
    start: null, end: null,           // { id, label, coord, elev }
    picking: null,                    // 'start' | 'end' | null
    plan: null, accept: false, message: ''
  };
  var listeners = new Set();
  function emit() { listeners.forEach(function (f) { try { f(); } catch (e) { /* ignore */ } }); }
  function set(patch) { Object.assign(state, patch); emit(); }

  function getMap() {
    try { return api.utils && api.utils.getMap ? api.utils.getMap() : null; } catch (e) { return null; }
  }

  var EMPTY = { type: 'FeatureCollection', features: [] };
  function ensureLayers() {
    try {
      api.map.registerSource(SRC, { type: 'geojson', data: EMPTY });
      api.map.registerLayer({ id: SRC + '-lines', type: 'line', source: SRC, filter: ['==', ['geometry-type'], 'LineString'],
        layout: { 'line-cap': 'round', 'line-join': 'round' },
        paint: { 'line-width': 7, 'line-opacity': 0.85,
          'line-color': ['match', ['get', 'kind'], 'stretch', '#22d3ee', 'ramp', '#f59e0b', '#ffffff'] } });
      api.map.registerLayer({ id: SRC + '-points', type: 'circle', source: SRC, filter: ['==', ['geometry-type'], 'Point'],
        paint: { 'circle-radius': 8, 'circle-stroke-width': 2, 'circle-stroke-color': '#000000',
          'circle-color': ['match', ['get', 'kind'], 'start', '#22c55e', 'end', '#3b82f6', 'warning', '#ef4444', '#ffffff'] } });
    } catch (e) { console.warn(TAG + ' Could not add preview layers', e); }
  }
  function drawPreview() {
    var map = getMap(); if (!map) return;
    var fc = { type: 'FeatureCollection', features: [] };
    if (state.plan) {
      var byId = new Map(api.gameState.getTracks().map(function (t) { return [t.id, t]; }));
      state.plan.changes.forEach(function (c, id) {
        var t = byId.get(id); if (!t) return;
        fc.features.push({ type: 'Feature', properties: { kind: c.kind }, geometry: { type: 'LineString', coordinates: t.coords } });
      });
      state.plan.warnings.forEach(function (w) {
        if (w.coord) fc.features.push({ type: 'Feature', properties: { kind: 'warning' }, geometry: { type: 'Point', coordinates: w.coord } });
      });
    }
    if (state.start) fc.features.push({ type: 'Feature', properties: { kind: 'start' }, geometry: { type: 'Point', coordinates: state.start.coord } });
    if (state.end) fc.features.push({ type: 'Feature', properties: { kind: 'end' }, geometry: { type: 'Point', coordinates: state.end.coord } });
    try { var src = map.getSource(SRC); if (src) src.setData(fc); } catch (e) { /* ignore */ }
  }

  function nearestPick(map, point) {
    var tracks = api.gameState.getTracks();
    var best = null;
    if (state.selection === 'stations') {
      api.gameState.getStations().forEach(function (st) {
        if (!st.coords) return;
        var p = map.project(st.coords), d = Math.hypot(p.x - point.x, p.y - point.y);
        if (d <= PICK_RADIUS_PX * 1.6 && (!best || d < best.d)) best = { d: d, id: st.id, label: st.name || 'Station', coord: st.coords, elev: null };
      });
      return best;
    }
    var g = buildGraph(tracks);
    var b = map.getBounds();
    g.nodes.forEach(function (n) {
      if (!b.contains(n.coord)) return;
      var p = map.project(n.coord), d = Math.hypot(p.x - point.x, p.y - point.y);
      if (d <= PICK_RADIUS_PX && (!best || d < best.d)) best = { d: d, id: n.id, label: 'track end at ' + n.elev.toFixed(1) + ' m', coord: n.coord, elev: n.elev };
    });
    return best;
  }

  // While picking, map clicks are caught before the game sees them, so a pick never draws track
  // or opens a panel. Esc cancels.
  var pickListeners = null;
  function startPicking(which) {
    var map = getMap();
    if (!map) { set({ message: 'The map is not ready yet.' }); return; }
    stopPicking();
    var canvas = map.getCanvas();
    var inMap = function (e) { return e.target === canvas || map.getCanvasContainer().contains(e.target); };
    var block = function (e) { if (inMap(e)) { e.stopImmediatePropagation(); e.preventDefault(); } };
    var up = function (e) {
      if (!inMap(e)) return;
      if (!state.picking) { e.stopImmediatePropagation(); e.preventDefault(); return; }
      e.stopImmediatePropagation(); e.preventDefault();
      var r = canvas.getBoundingClientRect();
      var pick = nearestPick(map, { x: e.clientX - r.left, y: e.clientY - r.top });
      if (!pick) { set({ message: 'Nothing close enough there; click closer to a ' + (state.selection === 'stations' ? 'station.' : 'track end.') }); return; }
      var patch = { picking: null, plan: null, accept: false, message: '' };
      patch[which] = pick;
      if (state.selection === 'track' && pick.elev !== null) {
        if (which === 'start' && state.startHeight === '') patch.startHeight = String(pick.elev);
        if (which === 'end' && state.endHeight === '') patch.endHeight = String(pick.elev);
      }
      // the browser still sends mouseup and click after this; keep catching them briefly
      state.picking = null;
      set(patch);
      drawPreview();
      setTimeout(stopPicking, 80);
    };
    var key = function (e) { if (e.key === 'Escape') { stopPicking(); set({ message: 'Picking cancelled.' }); } };
    pickListeners = [['pointerdown', block], ['mousedown', block], ['pointerup', up], ['mouseup', block], ['click', block], ['dblclick', block], ['keydown', key]];
    pickListeners.forEach(function (l) { window.addEventListener(l[0], l[1], true); });
    try { canvas.style.cursor = 'crosshair'; } catch (e) { /* ignore */ }
    set({ picking: which, message: 'Click a ' + (state.selection === 'stations' ? 'station' : 'track end (a joint between segments)') + ' on the map. Esc cancels.' });
  }
  function stopPicking() {
    if (pickListeners) pickListeners.forEach(function (l) { window.removeEventListener(l[0], l[1], true); });
    pickListeners = null;
    var map = getMap();
    if (map) { try { map.getCanvas().style.cursor = ''; } catch (e) { /* ignore */ } }
    if (state.picking) state.picking = null;
  }

  function runPreview() {
    if (!state.start || !state.end) { set({ message: 'Pick a start and an end first.' }); return; }
    var need = state.mode === 'flat' ? [state.height] : [state.startHeight, state.endHeight];
    if (need.some(function (v) { return v === '' || !isFinite(Number(v)); })) { set({ message: 'Enter the height' + (need.length > 1 ? 's' : '') + ' in metres.' }); return; }
    var p = plan({ selection: state.selection, start: state.start.id, end: state.end.id, parallel: state.parallel, mode: state.mode,
      height: state.height, startHeight: state.startHeight, endHeight: state.endHeight, maxGrade: state.maxGrade },
      api.gameState.getTracks(), api.gameState.getStations());
    set({ plan: p, accept: false, message: '' });
    drawPreview();
  }
  function runApply() {
    var p = state.plan; if (!p || !p.ok) return;
    if (p.warnings.length && !state.accept) return; // Apply stays greyed out until warnings are accepted
    var n = applyPlan(p);
    set({ plan: null, accept: false, message: 'Changed ' + n + ' track segments. Undo is in this panel.' });
    drawPreview();
    try { api.ui.showNotification('Changed ' + n + ' track segments.', 'success', 'Rise & Run'); } catch (e) { /* ignore */ }
  }
  function runUndo() {
    var n = undo();
    set({ message: n ? 'Undid the last edit (' + n + ' segments).' : 'Nothing to undo.' });
  }
  function clearAll() {
    stopPicking();
    set({ start: null, end: null, plan: null, accept: false, message: '', startHeight: '', endHeight: '' });
    drawPreview();
  }

  // =========================================================================================
  // Panel
  // =========================================================================================

  // The game owns the floating panel's size and has no API to change it. The panel grows with its
  // content by setting the height of the game's outer panel box directly, up to PANEL_MAX_HEIGHT and
  // the space left on screen. When the game redraws the box (dragging, resizing) it writes its own
  // height back; that height is remembered as the minimum and the content height is applied again.
  function autoSize(rootEl, scrollEl, contentEl) {
    if (!rootEl || !scrollEl || !contentEl) return;
    var box = rootEl.closest('div.fixed');
    if (!box) return;
    var ours = box.__rrApplied;
    var current = parseFloat(box.style.height) || box.offsetHeight;
    if (ours === undefined || Math.abs(current - ours) > 0.5) box.__rrBase = current; // the game's own height
    var base = box.__rrBase || current;
    var chrome = box.offsetHeight - scrollEl.clientHeight;        // everything except the scrolling area
    var needed = chrome + contentEl.offsetHeight;
    var top = box.getBoundingClientRect().top;
    var cap = Math.max(base, Math.min(PANEL_MAX_HEIGHT, window.innerHeight - top - 8));
    var want = Math.round(Math.min(Math.max(base, needed), cap));
    if (Math.abs(want - current) > 0.5) box.style.height = want + 'px';
    box.__rrApplied = want;
    if (!box.__rrObserver) {
      box.__rrObserver = new MutationObserver(function () {
        if (box.__rrApplied !== undefined && Math.abs((parseFloat(box.style.height) || 0) - box.__rrApplied) > 0.5) {
          requestAnimationFrame(function () { autoSize(rootEl, scrollEl, contentEl); });
        }
      });
      box.__rrObserver.observe(box, { attributes: true, attributeFilter: ['style'] });
    }
  }

  function Panel() {
    var React = api.utils.React;
    var h = React.createElement;
    var _s = React.useState(0), bump = _s[1];
    var _m = React.useState(false), moreBelow = _m[0], setMoreBelow = _m[1];
    var rootRef = React.useRef(null), scrollRef = React.useRef(null), contentRef = React.useRef(null);
    React.useEffect(function () {
      var f = function () { bump(function (x) { return x + 1; }); };
      listeners.add(f);
      var onResize = function () { autoSize(rootRef.current, scrollRef.current, contentRef.current); };
      window.addEventListener('resize', onResize);
      return function () { listeners.delete(f); window.removeEventListener('resize', onResize); };
    }, []);
    var checkMore = function () {
      var el = scrollRef.current; if (!el) return;
      var more = el.scrollTop + el.clientHeight < el.scrollHeight - 4;
      if (more !== moreBelow) setMoreBelow(more);
    };
    React.useLayoutEffect(function () {
      autoSize(rootRef.current, scrollRef.current, contentRef.current);
      checkMore();
    });

    var row = { display: 'flex', gap: '6px', alignItems: 'center', flexWrap: 'wrap', marginBottom: '8px' };
    var label = { fontSize: '12px', opacity: 0.75, minWidth: '92px' };
    var btn = function (text, onClick, active, disabled) {
      return h('button', { onClick: onClick, disabled: !!disabled,
        style: { padding: '4px 10px', borderRadius: '6px', border: '1px solid rgba(128,128,128,0.5)', fontSize: '12px', color: 'inherit', font: 'inherit',
          background: active ? 'rgba(34,211,238,0.25)' : 'transparent', opacity: disabled ? 0.4 : 1, cursor: disabled ? 'default' : 'pointer' } }, text);
    };
    var input = function (value, onChange, placeholder) {
      return h('input', { value: value, placeholder: placeholder || '', onChange: function (e) { onChange(e.target.value); },
        style: { width: '80px', padding: '3px 6px', borderRadius: '6px', border: '1px solid rgba(128,128,128,0.5)', background: 'transparent', fontSize: '12px', color: 'inherit' } });
    };
    var changeSel = function (patch) { stopPicking(); set(Object.assign({ start: null, end: null, plan: null, accept: false, message: '' }, patch)); drawPreview(); };
    var p = state.plan;
    var canApply = !!(p && p.ok && p.changes.size) && !(p.warnings.length && !state.accept);

    // ---- scrolling part: settings and results ----
    var body = [
      h('div', { key: 'sel', style: row }, h('span', { style: label }, 'Select by'),
        btn('Track', function () { changeSel({ selection: 'track' }); }, state.selection === 'track'),
        btn('Stations', function () { changeSel({ selection: 'stations' }); }, state.selection === 'stations')),
      state.selection === 'track' ? h('label', { key: 'par', style: Object.assign({}, row, { fontSize: '12px' }) },
        h('input', { type: 'checkbox', checked: state.parallel, onChange: function (e) { set({ parallel: e.target.checked, plan: null }); drawPreview(); } }),
        ' Include parallel tracks (same type, within ' + PARALLEL_MAX_M + ' m)') : null,
      h('div', { key: 'st', style: row }, h('span', { style: label }, 'Start'),
        btn(state.picking === 'start' ? 'Click the map...' : 'Pick', function () { startPicking('start'); }, state.picking === 'start'),
        h('span', { style: { fontSize: '12px' } }, state.start ? state.start.label : 'not set')),
      h('div', { key: 'en', style: row }, h('span', { style: label }, 'End'),
        btn(state.picking === 'end' ? 'Click the map...' : 'Pick', function () { startPicking('end'); }, state.picking === 'end'),
        h('span', { style: { fontSize: '12px' } }, state.end ? state.end.label : 'not set')),
      h('div', { key: 'md', style: row }, h('span', { style: label }, 'Edit'),
        btn('One height', function () { set({ mode: 'flat', plan: null }); drawPreview(); }, state.mode === 'flat'),
        btn('Slope start to end', function () { set({ mode: 'slope', plan: null }); drawPreview(); }, state.mode === 'slope')),
      state.mode === 'flat'
        ? h('div', { key: 'hf', style: row }, h('span', { style: label }, 'Height (m)'), input(state.height, function (v) { set({ height: v, plan: null }); }, 'e.g. 10'))
        : h('div', { key: 'hs', style: row }, h('span', { style: label }, 'Heights (m)'),
            input(state.startHeight, function (v) { set({ startHeight: v, plan: null }); }, 'start'),
            input(state.endHeight, function (v) { set({ endHeight: v, plan: null }); }, 'end')),
      h('div', { key: 'mg', style: row }, h('span', { style: label }, 'Max grade (%)'),
        input(state.maxGrade, function (v) { set({ maxGrade: v, plan: null }); }, 'track limit'),
        h('span', { style: { fontSize: '11px', opacity: 0.6 } }, 'the track type limit always applies'))
    ];

    if (p) {
      var info = [];
      if (p.errors.length) p.errors.forEach(function (e, i) { info.push(h('div', { key: 'e' + i, style: { color: '#ef4444' } }, e)); });
      else {
        var stretchN = 0, rampN = 0;
        p.changes.forEach(function (c) { if (c.kind === 'stretch') stretchN++; else rampN++; });
        info.push(h('div', { key: 'sum' }, stretchN + ' segments in the stretch (' + p.lanes + ' track' + (p.lanes === 1 ? '' : 's') + '), ' + rampN + ' in ' + p.ramps.length + ' ramp' + (p.ramps.length === 1 ? '' : 's') + '. Cyan: stretch, orange: ramps.'));
        p.ramps.forEach(function (r, i) {
          info.push(h('div', { key: 'r' + i, style: { opacity: 0.85 } }, 'Ramp ' + (i + 1) + ': ' + r.segments + ' segment' + (r.segments === 1 ? '' : 's') + ', ' + Math.round(r.length) + ' m at ' + r.grade.toFixed(2) + '%' + (isFinite(r.limit) ? ' (limit ' + r.limit + '%)' : '')));
        });
        p.warnings.forEach(function (w, i) { info.push(h('div', { key: 'w' + i, style: { color: '#f59e0b' } }, 'Warning: ' + w.text)); });
      }
      body.push(h('div', { key: 'plan', style: { fontSize: '12px', display: 'flex', flexDirection: 'column', gap: '3px', borderTop: '1px solid rgba(128,128,128,0.3)', paddingTop: '8px' } }, info));
    }
    if (state.message) body.push(h('div', { key: 'msg', style: { fontSize: '12px', marginTop: '6px', opacity: 0.9 } }, state.message));

    // ---- footer: always visible ----
    var footer = [];
    if (p && p.ok && p.warnings.length) {
      footer.push(h('label', { key: 'acc', style: { display: 'flex', gap: '6px', alignItems: 'center', fontSize: '12px', color: '#f59e0b', marginBottom: '6px' } },
        h('input', { type: 'checkbox', checked: state.accept, onChange: function (e) { set({ accept: e.target.checked }); } }),
        'Apply anyway (' + p.warnings.length + ' warning' + (p.warnings.length === 1 ? '' : 's') + ')'));
    }
    footer.push(h('div', { key: 'act', style: { display: 'flex', gap: '6px', flexWrap: 'wrap' } },
      btn('Preview', runPreview, false),
      btn('Apply', runApply, false, !canApply),
      btn('Undo', runUndo, false, undoStack.length === 0),
      btn('Clear', clearAll, false)));

    return h('div', { ref: rootRef, style: { height: '100%', display: 'flex', flexDirection: 'column', padding: '10px', boxSizing: 'border-box' } },
      h('div', { key: 'scrollwrap', style: { position: 'relative', flex: '1 1 auto', minHeight: 0 } },
        h('div', { ref: scrollRef, onScroll: checkMore, style: { position: 'absolute', inset: 0, overflowY: 'auto' } },
          h('div', { ref: contentRef }, body)),
        moreBelow ? h('div', { key: 'more', style: { position: 'absolute', left: '50%', bottom: '4px', transform: 'translateX(-50%)', fontSize: '11px',
          padding: '2px 10px', borderRadius: '999px', background: 'rgba(0,0,0,0.75)', color: '#fff', pointerEvents: 'none' } }, 'More below ↓') : null),
      h('div', { key: 'footer', style: { flex: '0 0 auto', borderTop: '1px solid rgba(128,128,128,0.3)', paddingTop: '8px', marginTop: '6px' } }, footer));
  }

  // =========================================================================================
  // Start-up
  // =========================================================================================

  var initialized = false;
  function init() {
    if (initialized) return;
    initialized = true;
    ensureLayers();
    if (api.ui && typeof api.ui.addFloatingPanel === 'function') {
      api.ui.addFloatingPanel({ id: 'rise-and-run', icon: BUTTON_ICON, title: 'Rise & Run', tooltip: 'Rise & Run: edit track elevation',
        defaultWidth: 420, defaultHeight: 470, minWidth: 340, minHeight: 300, render: Panel });
    } else {
      console.warn(TAG + ' addFloatingPanel not available.');
    }
    console.log(TAG + ' ready.');
  }

  window.RiseAndRun = { engine: { buildGraph: buildGraph, plan: plan, applyPlan: applyPlan, undo: undo, refreshGame: refreshGame }, state: state };

  if (api.hooks && typeof api.hooks.onMapReady === 'function') {
    api.hooks.onMapReady(init);
  } else {
    init();
  }
})();
