'use strict';
// Polar Christmas Clash - authoritative game server.
// Big screen = /  (host)      Phones = /play (controllers)
const http = require('http');
const fs = require('fs');
const path = require('path');
const os = require('os');
const { WebSocketServer } = require('ws');
const QRCode = require('qrcode');

const PORT = process.env.PORT || 3000;
const PUB = path.join(__dirname, 'public');

// ---------------------------------------------------------------- tuning
// All the "feel" of the game lives here. Change numbers, restart, replay.
const W = 1600, H = 900;
const C = {
  gameSeconds: 600,       // match length
  speed: 240,             // player run speed
  accel: 14, lakeAccel: 2.4,
  playerR: 18,
  iceCarry: 3,            // ice blocks per grab
  ammoCap: 8, throwCd: 0.4, ballSpeed: 560, ballLife: 0.85, freezeTime: 2.0,
  baseHP: 2500, turretHP: 200,
  ballDmgBase: 6, ballDmgTurret: 14,
  raidCost: 5, raidDur: 45, raidCooldown: 30,       // cookies / seconds
  rushCost: 3, rushDur: 20, rushCooldown: 40, rushBoost: 1.4,
  bakeTime: 4, burnTime: 6, cookiesPerBatch: 2,
  snowPerIce: 2,          // ice delivered to Armory -> snowballs
  repairCost: 4, repairAmt: 100, turretCost: 10, turretRange: 250, turretCd: 1.3,
  interactR: 72, baseR: 110,
  startCookies: 3, startSnow: 8,
  minY: 150, maxY: H - 40,
};
const TEAM_NAMES = ['North Pole Elves', 'South Pole Penguins'];
const ROLES = ['builder', 'baker', 'soldier'];

// ---------------------------------------------------------------- map
const base0 = {
  base: { x: 110, y: 450 },
  mines: [{ x: 330, y: 200 }, { x: 330, y: 765 }],
  pantry: { x: 240, y: 335 },
  ovens: [{ x: 240, y: 450 }, { x: 240, y: 565 }],
  armory: { x: 400, y: 450 },
  pads: [{ x: 440, y: 275 }, { x: 440, y: 625 }],
};
function mirror(o) {
  if (Array.isArray(o)) return o.map(mirror);
  if (o && typeof o === 'object') {
    if ('x' in o && 'y' in o) return { x: W - o.x, y: o.y };
    const r = {}; for (const k in o) r[k] = mirror(o[k]); return r;
  }
  return o;
}
const ST = [base0, mirror(base0)];
const OBS = [{ x: 640, y: 230, r: 42 }, { x: 960, y: 230, r: 42 }, { x: 640, y: 670, r: 42 }, { x: 960, y: 670, r: 42 }, { x: 800, y: 450, r: 34 }];
const LAKE = { x: 800, y: 450, rx: 210, ry: 140 };
const inLake = (x, y) => ((x - LAKE.x) / LAKE.rx) ** 2 + ((y - LAKE.y) / LAKE.ry) ** 2 < 1;

// ---------------------------------------------------------------- state
const G = { phase: 'lobby', t: 0, endsAt: 0, winner: -1, teams: [], wind: { until: 0, next: 0, vx: 0, vy: 0 }, balls: [], evq: [], lb: null };
const players = new Map();
let nextId = 1;
const hosts = new Set();
const pending = new Set(); // sockets that haven't joined yet

function newTeam(i) {
  return {
    id: i, hp: C.baseHP, ice: 0, cookies: C.startCookies, snow: C.startSnow,
    raidUntil: 0, raidReady: 0, rushUntil: 0, rushReady: 0,
    ovens: [{ state: 'empty', t: 0 }, { state: 'empty', t: 0 }],
    turrets: [null, null],
  };
}
function spawn(p) {
  const x = 150 + Math.random() * 70, y = 300 + Math.random() * 300;
  p.x = p.team === 0 ? x : W - x; p.y = y; p.vx = p.vy = 0;
}
function resetMatch() {
  G.teams = [newTeam(0), newTeam(1)];
  G.balls = []; G.winner = -1; G.lb = null;
  G.wind = { until: 0, next: G.t + 50 + Math.random() * 30, vx: 0, vy: 0 };
  for (const p of players.values()) {
    p.carry = null; p.cn = 0; p.ammo = 0; p.frozen = 0; p.throwCd = 0;
    p.stats = { ice: 0, cookies: 0, hits: 0, builds: 0 };
    spawn(p);
  }
}
resetMatch();

// ---------------------------------------------------------------- helpers
const parse = (raw) => { try { return JSON.parse(raw); } catch { return null; } };
function send(ws, o) { if (ws && ws.readyState === 1) ws.send(JSON.stringify(o)); }
function toHosts(o) { const s = JSON.stringify(o); for (const h of hosts) if (h.readyState === 1) h.send(s); }
function toast(p, text, buzz) { send(p.ws, { t: 'msg', text, buzz: !!buzz }); }
function teamMsg(team, text) { for (const p of players.values()) if (p.team === team) toast(p, text); }
function ev(k, o) { G.evq.push(Object.assign({ k }, o)); }
const dist = (a, b) => Math.hypot(a.x - b.x, a.y - b.y);
const r1 = (n) => Math.round(n * 10) / 10;
const clamp = (v, a, b) => Math.max(a, Math.min(b, v));
const other = (t) => 1 - t;
function counts() { const c = [0, 0]; for (const p of players.values()) c[p.team]++; return c; }
function assignLeader(team) {
  const members = [...players.values()].filter((p) => p.team === team);
  const humans = members.filter((p) => !p.bot && p.connected);
  const cur = members.find((p) => p.leader && p.connected);
  if (cur && (!cur.bot || !humans.length)) return;
  members.forEach((p) => (p.leader = false));
  const next = humans[0] || members.find((p) => p.connected) || members[0];
  if (next) next.leader = true;
}

// ---------------------------------------------------------------- actions (the "A" button)
function actionsFor(p) {
  const T = G.teams[p.team], S = ST[p.team], R = C.interactR, out = [];
  const add = (o, r, label, run) => { const d = dist(p, o); if (d <= r) out.push({ d, label, run }); };
  if (p.role === 'builder') {
    if (!p.carry) {
      S.mines.forEach((m) => add(m, R + 20, 'Grab ice 🧊', () => { p.carry = 'ice'; p.cn = C.iceCarry; }));
      add(S.base, C.baseR, `Repair base (${C.repairCost} 🧊)`, () => {
        if (T.hp >= C.baseHP) return toast(p, 'Base is already at full health');
        if (T.ice < C.repairCost) return toast(p, `Need ${C.repairCost} ice in the base stock`);
        T.ice -= C.repairCost; T.hp = Math.min(C.baseHP, T.hp + C.repairAmt); p.stats.builds++;
        ev('build', { x: S.base.x, y: S.base.y, txt: '+' + C.repairAmt + ' HP' });
      });
      S.pads.forEach((pad, i) => {
        const tu = T.turrets[i];
        if (!tu) add(pad, R, `Build turret (${C.turretCost} 🧊)`, () => {
          if (T.ice < C.turretCost) return toast(p, `Need ${C.turretCost} ice in the base stock`);
          T.ice -= C.turretCost; T.turrets[i] = { hp: C.turretHP, cd: 1 }; p.stats.builds += 3;
          ev('build', { x: pad.x, y: pad.y, txt: 'Turret built!' }); teamMsg(p.team, `${p.name} built a snowman turret ☃️`);
        });
        else if (tu.hp < C.turretHP) add(pad, R, `Repair turret (${C.repairCost} 🧊)`, () => {
          if (T.ice < C.repairCost) return toast(p, `Need ${C.repairCost} ice in the base stock`);
          T.ice -= C.repairCost; tu.hp = Math.min(C.turretHP, tu.hp + C.repairAmt); p.stats.builds++;
          ev('build', { x: pad.x, y: pad.y });
        });
      });
    } else if (p.carry === 'ice') {
      add(S.armory, R + 20, 'Ice → snowballs ❄️', () => {
        const n = p.cn; T.snow += n * C.snowPerIce; p.stats.ice += n; p.carry = null; p.cn = 0; ev('drop', { x: S.armory.x, y: S.armory.y, txt: '+' + (n * C.snowPerIce) + ' ❄️' });
      });
      add(S.base, C.baseR, 'Ice → base stock 🏰', () => {
        const n = p.cn; T.ice += n; p.stats.ice += n; p.carry = null; p.cn = 0; ev('drop', { x: S.base.x, y: S.base.y, txt: '+' + n + ' 🧊' });
      });
    }
  } else if (p.role === 'baker') {
    if (!p.carry) {
      add(S.pantry, R + 15, 'Grab dough 🥣', () => { p.carry = 'dough'; p.cn = 1; });
      S.ovens.forEach((o, i) => {
        const ov = T.ovens[i];
        if (ov.state === 'ready') add(o, R, 'Take cookies 🍪', () => { p.carry = 'cookies'; p.cn = C.cookiesPerBatch; ov.state = 'empty'; ov.t = 0; });
        if (ov.state === 'burnt') add(o, R, 'Clean burnt tray 🔥', () => { ov.state = 'empty'; ov.t = 0; toast(p, 'Tray cleaned!'); });
      });
    } else if (p.carry === 'dough') {
      S.ovens.forEach((o, i) => {
        const ov = T.ovens[i];
        if (ov.state === 'empty') add(o, R, 'Put dough in oven 🔥', () => { ov.state = 'baking'; ov.t = 0; p.carry = null; p.cn = 0; });
      });
    } else if (p.carry === 'cookies') {
      add(S.base, C.baseR, 'Deliver cookies 🍪', () => {
        const n = p.cn; T.cookies += n; p.stats.cookies += n; p.carry = null; p.cn = 0; ev('drop', { x: S.base.x, y: S.base.y, txt: '+' + n + ' 🍪' });
      });
    }
  } else if (p.role === 'soldier') {
    add(S.armory, R + 20, 'Load snowballs ❄️', () => {
      const take = Math.min(C.ammoCap - p.ammo, T.snow);
      if (take <= 0) return toast(p, T.snow <= 0 ? 'Armory empty - builders must bring ice!' : 'Ammo full');
      T.snow -= take; p.ammo += take;
    });
  }
  out.sort((a, b) => a.d - b.d);
  if (p.carry && out.length === 0) out.push({ d: 999, label: 'Drop item', run: () => { p.carry = null; p.cn = 0; } });
  return out;
}
function tipFor(p) {
  if (G.phase === 'lobby') return 'Waiting for start - run around and practice!';
  if (G.phase === 'end') return G.winner < 0 ? "It's a draw!" : `${TEAM_NAMES[G.winner]} win!`;
  if (p.frozen > 0) return '🥶 FROZEN!';
  if (p.role === 'builder') return !p.carry ? 'Grab ice at the 🧊 mine' : 'Take ice to the ❄️ Armory (ammo) or 🏰 Base (build)';
  if (p.role === 'baker') return !p.carry ? 'Grab dough 🥣, bake it, take cookies 🍪 to the base' : p.carry === 'dough' ? 'Put the dough in an empty oven' : 'Deliver cookies to the 🏰 base';
  return p.ammo > 0 ? 'Hold B to throw snowballs!' : 'Load snowballs at the ❄️ Armory';
}

// ---------------------------------------------------------------- game steps
function step(dt) {
  G.t += dt;
  const play = G.phase === 'play';

  // blizzards
  if (play) {
    if (G.t > G.wind.next) {
      const ang = Math.random() * Math.PI * 2;
      G.wind = { until: G.t + 8, next: G.t + 70 + Math.random() * 40, vx: Math.cos(ang) * 130, vy: Math.sin(ang) * 130 };
      ev('blizzard', {}); for (const p of players.values()) toast(p, '🌨️ BLIZZARD! Hold on!');
    }
  }
  const windOn = play && G.wind.until > G.t;

  for (const p of players.values()) {
    const T = G.teams[p.team];
    if (!p.connected) { p.dx = p.dy = 0; p.b = false; }
    if (p.frozen > 0) p.frozen -= dt;
    if (p.throwCd > 0) p.throwCd -= dt;
    const sp = C.speed * (T.rushUntil > G.t ? C.rushBoost : 1);
    const stuck = p.frozen > 0;
    const tx = stuck ? 0 : p.dx * sp, ty = stuck ? 0 : p.dy * sp;
    const acc = inLake(p.x, p.y) ? C.lakeAccel : C.accel;
    p.vx += (tx - p.vx) * Math.min(1, acc * dt);
    p.vy += (ty - p.vy) * Math.min(1, acc * dt);
    p.x += (p.vx + (windOn ? G.wind.vx : 0)) * dt;
    p.y += (p.vy + (windOn ? G.wind.vy : 0)) * dt;
    if (!stuck && Math.hypot(p.dx, p.dy) > 0.2) p.face = Math.atan2(p.dy, p.dx);
    for (const o of OBS) {
      const d = Math.hypot(p.x - o.x, p.y - o.y), min = o.r + C.playerR;
      if (d < min && d > 0.01) { p.x = o.x + ((p.x - o.x) / d) * min; p.y = o.y + ((p.y - o.y) / d) * min; }
    }
    p.x = clamp(p.x, C.playerR, W - C.playerR); p.y = clamp(p.y, C.minY, C.maxY);
    if (p.bot && p.aim !== null) p.face = p.aim;
    // throwing
    if (play && p.role === 'soldier' && p.b && p.throwCd <= 0 && p.ammo > 0 && p.frozen <= 0) {
      p.ammo--; p.throwCd = C.throwCd;
      G.balls.push({ x: p.x + Math.cos(p.face) * 24, y: p.y + Math.sin(p.face) * 24, vx: Math.cos(p.face) * C.ballSpeed, vy: Math.sin(p.face) * C.ballSpeed, life: C.ballLife, team: p.team, owner: p });
    }
  }
  // soft player separation
  const arr = [...players.values()];
  for (let i = 0; i < arr.length; i++) for (let j = i + 1; j < arr.length; j++) {
    const a = arr[i], b = arr[j], d = Math.hypot(a.x - b.x, a.y - b.y), min = C.playerR * 1.7;
    if (d < min && d > 0.01) { const push = (min - d) / 2, nx = (a.x - b.x) / d, ny = (a.y - b.y) / d; a.x += nx * push; a.y += ny * push; b.x -= nx * push; b.y -= ny * push; }
  }
  if (!play) return;

  // ovens
  G.teams.forEach((T, ti) => T.ovens.forEach((ov, i) => {
    if (ov.state === 'baking') { ov.t += dt; if (ov.t >= C.bakeTime) { ov.state = 'ready'; ov.t = 0; ev('ding', { x: ST[ti].ovens[i].x, y: ST[ti].ovens[i].y }); } }
    else if (ov.state === 'ready') { ov.t += dt; if (ov.t >= C.burnTime) { ov.state = 'burnt'; ov.t = 0; ev('burn', { x: ST[ti].ovens[i].x, y: ST[ti].ovens[i].y }); } }
  }));

  // turrets
  G.teams.forEach((T, ti) => T.turrets.forEach((tu, i) => {
    if (!tu) return;
    tu.cd -= dt; if (tu.cd > 0) return;
    const pos = ST[ti].pads[i]; let best = null, bd = C.turretRange;
    for (const p of players.values()) if (p.team !== ti && p.frozen <= 0) { const d = dist(p, pos); if (d < bd) { bd = d; best = p; } }
    if (best) {
      const a = Math.atan2(best.y - pos.y, best.x - pos.x); tu.cd = C.turretCd;
      G.balls.push({ x: pos.x, y: pos.y - 10, vx: Math.cos(a) * C.ballSpeed * 0.9, vy: Math.sin(a) * C.ballSpeed * 0.9, life: 0.8, team: ti, owner: null, turret: true });
    }
  }));

  // snowballs
  G.balls = G.balls.filter((b) => {
    b.x += b.vx * dt; b.y += b.vy * dt; b.life -= dt;
    if (b.life <= 0 || b.x < 0 || b.x > W || b.y < 0 || b.y > H) return false;
    for (const o of OBS) if (Math.hypot(b.x - o.x, b.y - o.y) < o.r + 6) { ev('puff', { x: b.x, y: b.y }); return false; }
    for (const p of players.values()) {
      if (p.team === b.team || p.frozen > 0) continue;
      if (Math.hypot(b.x - p.x, b.y - p.y) < C.playerR + 8) {
        p.frozen = C.freezeTime; p.carry = null; p.cn = 0; p.vx *= 0.3; p.vy *= 0.3;
        if (b.owner) b.owner.stats.hits++;
        ev('hit', { x: p.x, y: p.y }); toast(p, '🥶 You got frozen!', true); return false;
      }
    }
    const E = other(b.team), ET = G.teams[E], raiding = G.teams[b.team].raidUntil > G.t;
    if (dist(b, ST[E].base) <= 80) {
      if (raiding) { ET.hp -= C.ballDmgBase; ev('bhit', { x: b.x, y: b.y }); if (b.owner) b.owner.stats.hits++; }
      else ev('fizzle', { x: b.x, y: b.y });
      return false;
    }
    for (let i = 0; i < 2; i++) {
      const tu = ET.turrets[i];
      if (tu && dist(b, ST[E].pads[i]) <= 30) {
        if (raiding) {
          tu.hp -= C.ballDmgTurret; ev('bhit', { x: b.x, y: b.y });
          if (tu.hp <= 0) { ET.turrets[i] = null; ev('feed', { text: `💥 ${TEAM_NAMES[E]} turret destroyed!` }); }
        } else ev('fizzle', { x: b.x, y: b.y });
        return false;
      }
    }
    return true;
  });

  // win / time
  const hp0 = G.teams[0].hp, hp1 = G.teams[1].hp;
  if (hp0 <= 0 || hp1 <= 0) endGame(hp0 <= 0 ? 1 : 0);
  else if (G.t >= G.endsAt) endGame(hp0 === hp1 ? -1 : hp0 > hp1 ? 0 : 1);
}

function endGame(winner) {
  G.phase = 'end'; G.winner = winner; G.balls = [];
  G.lb = [...players.values()].map((p) => ({ n: p.name, tm: p.team, ro: p.role, ...p.stats, score: p.stats.ice + p.stats.cookies * 3 + p.stats.hits * 2 + p.stats.builds * 3 }))
    .sort((a, b) => b.score - a.score).slice(0, 8);
  ev('end', { winner });
  for (const p of players.values()) toast(p, winner < 0 ? "It's a draw!" : `${TEAM_NAMES[winner]} win!`, true);
}
function startGame() {
  if (G.phase === 'play') return;
  resetMatch(); G.phase = 'play'; G.endsAt = G.t + C.gameSeconds;
  ev('start', {}); for (const p of players.values()) toast(p, '🎄 GAME ON!', true);
}
function toLobby() { resetMatch(); G.phase = 'lobby'; }

// ---------------------------------------------------------------- leader commands
function doRaid(p) {
  const T = G.teams[p.team];
  if (G.phase !== 'play') return;
  if (T.raidUntil > G.t) return toast(p, 'Raid already underway!');
  if (G.t < T.raidReady) return toast(p, `Raid on cooldown (${Math.ceil(T.raidReady - G.t)}s)`);
  if (T.cookies < C.raidCost) return toast(p, `Need ${C.raidCost} 🍪 to launch a raid`);
  T.cookies -= C.raidCost; T.raidUntil = G.t + C.raidDur; T.raidReady = G.t + C.raidDur + C.raidCooldown;
  const E = other(p.team);
  ev('raid', { team: p.team }); ev('feed', { text: `🚨 ${TEAM_NAMES[p.team]} launch a RAID!` });
  teamMsg(p.team, '🚨 RAID! Soldiers - ATTACK their base!'); teamMsg(E, '🚨 You are being RAIDED! Defend the base!');
}
function doRush(p) {
  const T = G.teams[p.team];
  if (G.phase !== 'play') return;
  if (T.rushUntil > G.t) return toast(p, 'Cocoa Rush already active');
  if (G.t < T.rushReady) return toast(p, `Cocoa Rush cooldown (${Math.ceil(T.rushReady - G.t)}s)`);
  if (T.cookies < C.rushCost) return toast(p, `Need ${C.rushCost} 🍪 for Cocoa Rush`);
  T.cookies -= C.rushCost; T.rushUntil = G.t + C.rushDur; T.rushReady = G.t + C.rushDur + C.rushCooldown;
  ev('rush', { team: p.team }); ev('feed', { text: `☕ ${TEAM_NAMES[p.team]} drink hot cocoa - speed boost!` });
  teamMsg(p.team, '☕ COCOA RUSH! Everyone is faster!');
}

// ---------------------------------------------------------------- practice bots (so one person can test alone)
const BOT_NAMES = ['Jingle', 'Tinsel', 'Holly', 'Frosty', 'Nutmeg', 'Pepper', 'Sprout', 'Cocoa', 'Twinkle', 'Mistle', 'Ginger', 'Flake'];
const BOT_ROLES = ['builder', 'baker', 'soldier', 'builder', 'soldier', 'baker'];
let botSeq = 0;
function addBots(n) {
  for (let i = 0; i < n; i++) {
    const c = counts(), team = c[0] <= c[1] ? 0 : 1, k = botSeq++, nth = c[team];
    const p = { id: nextId++, token: 'bot' + k, name: BOT_NAMES[k % BOT_NAMES.length] + (k >= BOT_NAMES.length ? k : ''), team, role: BOT_ROLES[nth % BOT_ROLES.length], leader: false, bot: true, x: 0, y: 0, vx: 0, vy: 0, dx: 0, dy: 0, b: false, face: team === 0 ? 0 : Math.PI, carry: null, cn: 0, ammo: 0, frozen: 0, throwCd: 0, ws: null, connected: true, dropAt: 0, think: Math.random() * 0.3, actT: 0, aim: null, stats: { ice: 0, cookies: 0, hits: 0, builds: 0 } };
    spawn(p); players.set(p.id, p); assignLeader(team);
  }
}
function removeBots() { for (const [id, p] of [...players]) if (p.bot) players.delete(id); assignLeader(0); assignLeader(1); }
function botThink(p, dt) {
  if (G.phase !== 'play') { p.dx = p.dy = 0; p.b = false; return; }
  p.actT -= dt; p.think -= dt; if (p.think > 0) return; p.think = 0.1;
  if (p.frozen > 0) { p.dx = p.dy = 0; p.b = false; return; }
  const T = G.teams[p.team], S = ST[p.team], E = ST[other(p.team)];
  let tg = null; p.aim = null; p.b = false;
  if (p.role === 'builder') {
    if (!p.carry) {
      const pad = T.turrets.findIndex((t) => !t);
      if (pad >= 0 && T.ice >= C.turretCost) tg = S.pads[pad];
      else if (T.hp < C.baseHP - 150 && T.ice >= C.repairCost) tg = S.base;
      else tg = S.mines[p.id % 2];
    } else tg = (T.snow < 40 || T.ice > 30) ? S.armory : S.base;
  } else if (p.role === 'baker') {
    if (!p.carry) { const rd = T.ovens.findIndex((o) => o.state === 'ready' || o.state === 'burnt'); const hasEmpty = T.ovens.some((o) => o.state === 'empty'); tg = rd >= 0 ? S.ovens[rd] : hasEmpty ? S.pantry : { x: S.pantry.x, y: S.pantry.y + 50 }; }
    else if (p.carry === 'dough') { const pref = p.id % 2, em = T.ovens[pref].state === 'empty' ? pref : T.ovens.findIndex((o) => o.state === 'empty'); tg = S.ovens[em >= 0 ? em : pref]; }
    else tg = S.base;
  } else { // soldier
    const raiding = T.raidUntil > G.t, eb = E.base;
    if (p.ammo < 1 || (p.ammo < 3 && !raiding)) tg = S.armory;
    else if (raiding) {
      const side = p.team ? 1 : -1; tg = { x: eb.x + side * (170 + (p.id % 3) * 30), y: eb.y + ((p.id % 5) - 2) * 45 };
      if (dist(p, eb) < 440) { p.aim = Math.atan2(eb.y - p.y, eb.x - p.x); p.b = true; }
    } else {
      let best = null, bd = 380; for (const q of players.values()) if (q.team !== p.team && q.frozen <= 0) { const d = dist(p, q); if (d < bd) { bd = d; best = q; } }
      if (best) { p.aim = Math.atan2(best.y - p.y, best.x - p.x); p.b = true; tg = null; }
      else tg = { x: S.armory.x + (p.team ? -100 : 100) + (p.id % 3) * 20, y: S.armory.y + ((p.id % 5) - 2) * 60 };
    }
  }
  if (tg) {
    const dx = tg.x - p.x, dy = tg.y - p.y, d = Math.hypot(dx, dy);
    if (d > 42) { p.dx = dx / d; p.dy = dy / d; } else {
      p.dx = p.dy = 0;
      if (p.actT <= 0 && p.role !== 'soldier' || (p.role === 'soldier' && p.ammo < 3 && p.actT <= 0)) { p.actT = 0.5; const a = actionsFor(p); if (a.length) a[0].run(); }
    }
  } else p.dx = p.dy = 0;
  if (p.leader) {
    if (T.raidUntil <= G.t && G.t >= T.raidReady && T.cookies >= C.raidCost && Math.random() < 0.04) doRaid(p);
    if (T.rushUntil <= G.t && G.t >= T.rushReady && T.cookies >= C.raidCost + C.rushCost && Math.random() < 0.02) doRush(p);
  }
}

// ---------------------------------------------------------------- broadcast
function hostState() {
  const now = G.t;
  return {
    t: 's', ph: G.phase, rem: G.phase === 'play' ? Math.max(0, G.endsAt - now) : C.gameSeconds, winner: G.winner, lb: G.lb,
    players: [...players.values()].map((p) => ({ i: p.id, n: p.name, x: r1(p.x), y: r1(p.y), tm: p.team, ro: p.role, c: p.carry, cn: p.cn, fz: p.frozen > 0 ? 1 : 0, l: p.leader ? 1 : 0, a: p.ammo, f: Math.round(p.face * 100) / 100, on: p.connected ? 1 : 0, b: p.bot ? 1 : 0 })),
    balls: G.balls.map((b) => [r1(b.x), r1(b.y), b.team]),
    teams: G.teams.map((T) => ({
      hp: Math.max(0, Math.round(T.hp)), ice: T.ice, ck: T.cookies, sn: T.snow,
      raid: Math.max(0, T.raidUntil - now), raidCd: Math.max(0, T.raidReady - now), rush: Math.max(0, T.rushUntil - now),
      ovens: T.ovens.map((o) => [o.state, o.state === 'baking' ? o.t / C.bakeTime : o.state === 'ready' ? 1 - o.t / C.burnTime : 0]),
      turrets: T.turrets.map((t) => (t ? Math.round(t.hp) : null)),
    })),
    wind: G.phase === 'play' && G.wind.until > now ? [G.wind.vx, G.wind.vy] : null,
  };
}
function phoneState(p) {
  const T = G.teams[p.team], E = G.teams[other(p.team)], now = G.t, acts = G.phase === 'play' ? actionsFor(p) : [];
  return {
    t: 'me', ph: G.phase, team: p.team, role: p.role, leader: p.leader, name: p.name, carry: p.carry, cn: p.cn, ammo: p.ammo, fz: p.frozen > 0,
    act: acts.length ? acts[0].label : '', tip: tipFor(p), winner: G.winner,
    my: { hp: Math.max(0, Math.round(T.hp)), ice: T.ice, ck: T.cookies, sn: T.snow, raid: Math.max(0, T.raidUntil - now), raidCd: Math.max(0, T.raidReady - now), rush: Math.max(0, T.rushUntil - now), rushCd: Math.max(0, T.rushReady - now) },
    enemyHp: Math.max(0, Math.round(E.hp)), maxHp: C.baseHP, rem: G.phase === 'play' ? Math.max(0, G.endsAt - now) : 0,
    cfg: { raidCost: C.raidCost, rushCost: C.rushCost },
  };
}

let tick = 0;
setInterval(() => {
  const dt = 1 / 30; tick++;
  for (const p of players.values()) if (p.bot) botThink(p, dt);
  step(dt);
  if (G.evq.length) { for (const e of G.evq) toHosts({ t: 'ev', ...e }); G.evq = []; }
  if (tick % 2 === 0 && hosts.size) toHosts(hostState());
  if (tick % 3 === 0) for (const p of players.values()) if (p.connected && p.ws) send(p.ws, phoneState(p));
  if (tick % 60 === 0) {
    const c = counts(); for (const ws of pending) send(ws, { t: 'counts', counts: c, ph: G.phase });
    // drop long-gone players
    const nowMs = Date.now();
    for (const [id, p] of players) if (!p.connected && nowMs > p.dropAt) { players.delete(id); assignLeader(p.team); }
  }
}, 1000 / 30);

// ---------------------------------------------------------------- http + ws
const MIME = { '.html': 'text/html; charset=utf-8', '.js': 'text/javascript', '.css': 'text/css', '.svg': 'image/svg+xml', '.png': 'image/png', '.json': 'application/json' };
const server = http.createServer(async (req, res) => {
  const u = new URL(req.url, 'http://x');
  if (u.pathname === '/info') {
    const BAD = /^(lo|bridge|vmnet|vnic|vmenet|utun|awdl|llw|anpi|ap|docker|veth|br-|virbr|vboxnet|tun|tap|gif|stf)/i;
    const cands = [];
    for (const [name, list] of Object.entries(os.networkInterfaces())) for (const n of list || []) {
      if (n.family !== 'IPv4' || n.internal) continue;
      const a = n.address; let score = 0;
      if (/^en\d+$/i.test(name) || /^(wi-?fi|wlan|eth)/i.test(name)) score += 50;
      if (BAD.test(name)) score -= 60;
      if (/^192\.168\./.test(a)) score += 30; else if (/^172\.(1[6-9]|2\d|3[01])\./.test(a)) score += 15; else if (/^10\./.test(a)) score += 20;
      if (/^10\.(211\.55|37\.129)\./.test(a) || /^169\.254\./.test(a)) score -= 80; // Parallels / link-local
      cands.push({ name, address: a, score });
    }
    cands.sort((x, y) => y.score - x.score);
    res.writeHead(200, { 'Content-Type': 'application/json' }); return res.end(JSON.stringify({ ips: cands.map((c) => c.address), cands, port: PORT }));
  }
  if (u.pathname === '/qr.svg') {
    const text = (u.searchParams.get('u') || '').slice(0, 300);
    try { const svg = await QRCode.toString(text, { type: 'svg', margin: 1, color: { dark: '#0b1b33', light: '#ffffff' } }); res.writeHead(200, { 'Content-Type': 'image/svg+xml' }); return res.end(svg); }
    catch { res.writeHead(400); return res.end(); }
  }
  let f = u.pathname === '/' ? '/host.html' : u.pathname === '/play' ? '/play.html' : u.pathname;
  const full = path.normalize(path.join(PUB, f));
  if (!full.startsWith(PUB)) { res.writeHead(403); return res.end(); }
  fs.readFile(full, (err, data) => {
    if (err) { res.writeHead(404); return res.end('Not found'); }
    res.writeHead(200, { 'Content-Type': MIME[path.extname(full)] || 'application/octet-stream', 'Cache-Control': 'no-cache' }); res.end(data);
  });
});

const wss = new WebSocketServer({ server });
wss.on('connection', (ws, req) => {
  const url = new URL(req.url, 'http://x');
  ws.isAlive = true; ws.on('pong', () => (ws.isAlive = true));

  if (url.searchParams.get('role') === 'host') {
    hosts.add(ws);
    send(ws, { t: 'cfg', W, H, ST, OBS, LAKE, TEAM_NAMES, C: { baseHP: C.baseHP, turretHP: C.turretHP, raidCost: C.raidCost, interactR: C.interactR, baseR: C.baseR, gameSeconds: C.gameSeconds } });
    ws.on('message', (raw) => { const m = parse(raw); if (!m) return; if (m.t === 'start') startGame(); if (m.t === 'reset') toLobby(); if (m.t === 'bots') addBots(Math.min(12, +m.n || 6)); if (m.t === 'nobots') removeBots(); });
    ws.on('close', () => hosts.delete(ws));
    return;
  }

  let me = null;
  pending.add(ws);
  ws.on('message', (raw) => {
    const m = parse(raw); if (!m || typeof m !== 'object') return;
    if (m.t === 'hello') {
      const p = [...players.values()].find((q) => q.token === m.token);
      if (p) { if (p.ws && p.ws !== ws) try { p.ws.close(); } catch {} p.ws = ws; p.connected = true; me = p; pending.delete(ws); assignLeader(p.team); send(ws, { t: 'welcome', joined: true }); }
      else send(ws, { t: 'welcome', joined: false, counts: counts(), ph: G.phase });
    } else if (m.t === 'join' && !me) {
      const name = String(m.name || 'Elf').replace(/[^\p{L}\p{N} _.-]/gu, '').trim().slice(0, 12) || 'Elf';
      const c = counts();
      let team = m.team === 0 || m.team === 1 ? m.team : c[0] <= c[1] ? 0 : 1;
      const role = ROLES.includes(m.role) ? m.role : 'builder';
      const p = { id: nextId++, token: String(m.token || Math.random()), name, team, role, leader: false, x: 0, y: 0, vx: 0, vy: 0, dx: 0, dy: 0, b: false, face: team === 0 ? 0 : Math.PI, carry: null, cn: 0, ammo: 0, frozen: 0, throwCd: 0, ws, connected: true, dropAt: 0, stats: { ice: 0, cookies: 0, hits: 0, builds: 0 } };
      spawn(p); players.set(p.id, p); me = p; pending.delete(ws); assignLeader(team);
      send(ws, { t: 'welcome', joined: true });
    } else if (!me) { return; }
    else if (m.t === 'role' && ROLES.includes(m.role)) { me.role = m.role; me.carry = null; me.cn = 0; me.ammo = 0; }
    else if (m.t === 'in') { const dx = +m.dx || 0, dy = +m.dy || 0, mag = Math.hypot(dx, dy); const k = mag > 1 ? 1 / mag : 1; me.dx = dx * k; me.dy = dy * k; me.b = !!m.b; }
    else if (m.t === 'act') { if (G.phase === 'play' && me.frozen <= 0) { const a = actionsFor(me); if (a.length) a[0].run(); } }
    else if (m.t === 'raid' && me.leader) doRaid(me);
    else if (m.t === 'rush' && me.leader) doRush(me);
    else if (m.t === 'start' && me.leader) startGame();
    else if (m.t === 'restart' && me.leader && G.phase === 'end') toLobby();
  });
  ws.on('close', () => {
    pending.delete(ws);
    if (me && me.ws === ws) { me.connected = false; me.dx = me.dy = 0; me.b = false; me.dropAt = Date.now() + (G.phase === 'play' ? 90000 : 20000); assignLeader(me.team); }
  });
});
setInterval(() => { for (const ws of wss.clients) { if (!ws.isAlive) { ws.terminate(); continue; } ws.isAlive = false; try { ws.ping(); } catch {} } }, 20000);

server.listen(PORT, () => {
  console.log(`\n🎄 Polar Christmas Clash running on port ${PORT}`);
  console.log(`   Big screen:  http://localhost:${PORT}/`);
  console.log('   (the big-screen page picks the right Wi-Fi address for the QR code automatically)');
});
