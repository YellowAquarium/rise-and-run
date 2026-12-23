// Self-contained engine test: a straight 2 km line of twenty 100 m segments with a station near the middle.
const vm = require('vm'), fs = require('fs');
const STEP = 100 / 110540; // 100 m of latitude
const tracks = [];
for (let i = 0; i < 20; i++) tracks.push({ id: 't' + i, coords: [[139.8, 35.7 + i * STEP], [139.8, 35.7 + (i + 1) * STEP]], length: 100, startElevation: 0, endElevation: 0, trackType: 'demo' });
tracks[12].type = 'station';
const stations = [{ id: 'st', name: 'Demo', coords: [139.8, 35.7 + 12.5 * STEP], trackIds: ['t12'] }];
let maxSlope = 4;
const win = { SubwayBuilderAPI: { gameState: { getTracks: () => tracks, getStations: () => stations },
  trains: { getTrainType: () => ({ stats: { maxSlopePercentage: maxSlope } }) }, hooks: { onMapReady: () => {} } } };
vm.runInNewContext(fs.readFileSync(__dirname + '/../index.js', 'utf8'), { window: win, console, Map, Set, Math, Number, Array, Object, JSON, isFinite });
const E = win.RiseAndRun.engine;
let failed = 0;
const check = (name, ok, info) => { console.log((ok ? 'ok   ' : 'FAIL ') + name + (ok ? '' : ' ' + JSON.stringify(info))); if (!ok) failed++; };
const g = E.buildGraph(tracks);
const node = (i) => g.endNode.get('t' + i + '|s'); // node i sits at i * 100 m

// Raise 900 m to 1000 m (t9) to 5 m with a 2% limit: 5 m needs 250 m, so each ramp spills over 3 segments at 1.67%
let p = E.plan({ selection: 'track', start: node(9).id, end: node(10).id, mode: 'flat', height: 5, maxGrade: 2 }, tracks, stations);
check('plan ok', p.ok, p.errors);
check('two ramps', p.ramps.length === 2, p.ramps);
check('ramps spill over 3 segments', p.ramps.every(r => r.segments === 3 && Math.abs(r.length - 300) < 1e-6), p.ramps);
check('ramp grade 1.67%', p.ramps.every(r => Math.abs(r.grade - 5 / 3) < 1e-6), p.ramps.map(r => r.grade));
const grades = [...p.changes].filter(([, c]) => c.kind === 'ramp').map(([id, c]) => Math.abs(c.end - c.start));
check('constant grade on every ramp segment', grades.every(x => Math.abs(x - 5 / 3) < 1e-6), grades);
check('flat station on a ramp is warned', p.warnings.some(w => w.kind === 'station'), p.warnings);

// Type limit applies without a user limit: 4% means 5 m needs 125 m, so 2 segments at 2.5%
p = E.plan({ selection: 'track', start: node(9).id, end: node(10).id, mode: 'flat', height: 5, maxGrade: '' }, tracks, stations);
check('type limit spills to 2 segments', p.ramps.every(r => r.segments === 2 && Math.abs(r.grade - 2.5) < 1e-6), p.ramps);

// A slope inside the stretch steeper than the limit is refused
p = E.plan({ selection: 'track', start: node(9).id, end: node(10).id, mode: 'slope', startHeight: 0, endHeight: 10, maxGrade: '' }, tracks, stations);
check('too steep stretch refused', !p.ok, p.errors);

// 5 m at 0.25% needs 2 km, more than is left: the ramp stops at the end of the track and warns
p = E.plan({ selection: 'track', start: node(0).id, end: node(1).id, mode: 'flat', height: 5, maxGrade: 0.25 }, tracks, stations);
check('ramp stops at a dead end with a warning', p.warnings.some(w => w.kind === 'grade'), p.warnings);

// ---- area selection ----
const box = (from, to, west = 139.79, east = 139.81) => { // from and to in metres along the line
  const y = (m) => 35.7 + m / 100 * STEP;
  return [[west, y(from)], [east, y(from)], [east, y(to)], [west, y(to)]];
};
const change = (id) => p.changes.get(id);
p = E.plan({ selection: 'area', area: box(350, 750), mode: 'flat', height: 1, maxGrade: '' }, tracks, stations);
check('box takes the nodes inside it', p.ok && p.nodes === 4, p); // 400, 500, 600 and 700 m
check('track between them goes to the height', ['t4', 't5', 't6'].every(id => change(id).start === 1 && change(id).end === 1), [...p.changes]);
check('track leaving the box is ramped', change('t3').start === 0 && change('t3').end === 1 && change('t7').start === 1 && change('t7').end === 0 && p.changes.size === 5, [...p.changes]);
p = E.plan({ selection: 'area', area: box(350, 750), mode: 'flat', height: 0, maxGrade: '' }, tracks, stations);
check('nothing to change when already at the height', p.ok && p.changes.size === 0, [...p.changes]);
p = E.plan({ selection: 'area', area: box(20, 80), mode: 'flat', height: 5, maxGrade: '' }, tracks, stations);
check('box without nodes is refused', !p.ok, p.errors);

// A turned box (as drawn on a rotated map) only takes what is really inside it
const y5 = 35.7 + 5 * STEP;
p = E.plan({ selection: 'area', area: [[139.8, y5 - 1.5 * STEP], [139.81, y5], [139.8, y5 + 1.5 * STEP], [139.79, y5]], mode: 'flat', height: 1, maxGrade: '' }, tracks, stations);
check('turned box', p.nodes === 3, p.nodes);

// A subway under the line, inside the same box, is left alone by the height filter
const under = { id: 'under', coords: [[139.799, y5], [139.801, y5]], length: 180, startElevation: -15, endElevation: -15, trackType: 'demo' };
p = E.plan({ selection: 'area', area: box(350, 750), mode: 'flat', height: 1, maxGrade: '' }, tracks.concat(under), stations);
check('without the filter the subway is taken too', !!change('under'), [...p.changes]);
p = E.plan({ selection: 'area', area: box(350, 750), areaMin: '-4', areaMax: '', mode: 'flat', height: 1, maxGrade: '' }, tracks.concat(under), stations);
check('height filter leaves the subway alone', p.ok && !change('under') && p.nodes === 4, [...p.changes]);

// Track that leaves the box and comes back joins up level, instead of leaving a step at the edge
const X = 200 / 90000, at = (x, m) => [139.8 + x, 35.7 + m / 100 * STEP];
const loop = [
  { id: 'l1', coords: [at(0, 400), at(X, 450)], length: 210, startElevation: 0, endElevation: 0, trackType: 'demo' },
  { id: 'l2', coords: [at(X, 450), at(X, 650)], length: 200, startElevation: 0, endElevation: 0, trackType: 'demo' },
  { id: 'l3', coords: [at(X, 650), at(0, 700)], length: 210, startElevation: 0, endElevation: 0, trackType: 'demo' }];
p = E.plan({ selection: 'area', area: box(350, 750, 139.7995, 139.8005), mode: 'flat', height: 30, maxGrade: '' }, tracks.concat(loop), stations);
check('loop outside the box joins up level', loop.every(t => change(t.id) && change(t.id).start === 30 && change(t.id).end === 30), [...p.changes]);

// Raising part of a flat platform still warns
p = E.plan({ selection: 'area', area: box(1150, 1250), mode: 'flat', height: 2, maxGrade: '' }, tracks, stations);
check('half a platform in the box is warned', p.warnings.some(w => w.kind === 'station'), p.warnings);

console.log(failed ? failed + ' failed' : 'all passed');
process.exitCode = failed ? 1 : 0;
