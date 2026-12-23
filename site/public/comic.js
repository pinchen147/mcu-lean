// The pictures on the stage: a printed superhero comic, drawn in code. Each function fills one stage and returns nothing;
// all movement is CSS (comic.css), so reduced motion simply switches the scene. Characters are silhouettes, hands, backs and one rat.
const Comic = (() => {
const [PA, INK, Y, R, B, O, V, N, SK] = ['#eeefec', '#0c0b0d', '#ffd200', '#e4251d', '#118ccc', '#ff8a1e', '#6a45c4', '#12305e', '#ffdcae'];
/* ---------- drawing tools ---------- */
const f1=n=>Math.round(n*10)/10;
let sd=7;const rnd=()=>(sd=(sd*16807)%2147483647)/2147483647;
const p=(d,fill=INK,st='none',w=0,x='')=>`<path d="${d}" fill="${fill}" stroke="${st}" stroke-width="${w}" stroke-linejoin="round" stroke-linecap="round" ${x}/>`;
const l=(d,w=2.5,c=INK)=>p(d,'none',c,w);
const c=(x,y,r,fill=INK,st='none',w=0)=>`<circle cx="${x}" cy="${y}" r="${r}" fill="${fill}" stroke="${st}" stroke-width="${w}"/>`;
const e=(x,y,a,b,rot=0,fill=INK,st='none',w=0)=>`<ellipse cx="${x}" cy="${y}" rx="${a}" ry="${b}" transform="rotate(${rot} ${x} ${y})" fill="${fill}" stroke="${st}" stroke-width="${w}"/>`;
const rc=(x,y,w,h,fill=INK,st='none',sw=0)=>`<rect x="${x}" y="${y}" width="${w}" height="${h}" fill="${fill}" stroke="${st}" stroke-width="${sw}"/>`;
const g=(t,s)=>`<g transform="${t}">${s}</g>`;
function burst(x,y,n,a,b,j=.3){let d='';for(let i=0;i<n*2;i++){const t=i*Math.PI/n,q=(i%2?a:b)*(1-j*rnd());d+=(i?'L':'M')+f1(x+q*Math.cos(t))+' '+f1(y+q*Math.sin(t))}return d+'Z'}
function rays(x,y,n,r0,r1,w=.5){let d='';for(let i=0;i<n;i++){const t=(i+rnd()*.4)*2*Math.PI/n,h=Math.PI/n*w*(.5+rnd()),q=r0*(1+rnd()*.5);d+=`M${f1(x+q*Math.cos(t))} ${f1(y+q*Math.sin(t))}L${f1(x+r1*Math.cos(t-h))} ${f1(y+r1*Math.sin(t-h))}L${f1(x+r1*Math.cos(t+h))} ${f1(y+r1*Math.sin(t+h))}Z`}return d}
/* real halftone: dot size follows fn(x,y) in 0..1 */
function dots(x0,y0,w,h,s,ang,fn){let d='';const a=ang*Math.PI/180,C=Math.cos(a),S=Math.sin(a),m=Math.hypot(w,h)/2,cx=x0+w/2,cy=y0+h/2;for(let i=-m;i<m;i+=s)for(let j=-m;j<m;j+=s){const x=cx+i*C-j*S,y=cy+i*S+j*C;if(x<x0-s||y<y0-s||x>x0+w+s||y>y0+h+s)continue;const r=f1(Math.min(1,Math.max(0,fn(x,y)))*s*.72);if(r>.4)d+=`M${f1(x-r)} ${f1(y)}a${r} ${r} 0 1 0 ${2*r} 0a${r} ${r} 0 1 0 ${-2*r} 0`}return d}
/* tapered limb */
function tp(x1,y1,r1,x2,y2,r2){const t=Math.atan2(y2-y1,x2-x1)+Math.PI/2,a=Math.cos(t),b=Math.sin(t);return `M${f1(x1+a*r1)} ${f1(y1+b*r1)}A${r1} ${r1} 0 0 1 ${f1(x1-a*r1)} ${f1(y1-b*r1)}L${f1(x2-a*r2)} ${f1(y2-b*r2)}A${r2} ${r2} 0 0 1 ${f1(x2+a*r2)} ${f1(y2+b*r2)}Z`}
/* a small inked person: joints on a 100-tall figure */
function man(o){const L=(a,b,c2,r)=>tp(a[0],a[1],r,b[0],b[1],r*.8)+tp(b[0],b[1],r*.8,c2[0],c2[1],r*.55);const s=o.s,h=o.h;
 return p(`M${s[0]-12} ${s[1]}Q${s[0]} ${s[1]-8} ${s[0]+12} ${s[1]}L${h[0]+7.5} ${h[1]+3}L${h[0]-7.5} ${h[1]+3}Z`+tp(s[0],s[1]-2,4,o.hd[0],o.hd[1],4)+L([s[0]-10,s[1]+3],...o.la,4.6)+L([s[0]+10,s[1]+3],...o.ra,4.6)+L([h[0]-4,h[1]],...o.ll,6)+L([h[0]+4,h[1]],...o.rl,6),o.c||INK)+e(o.hd[0],o.hd[1],6.6,8.2,o.tilt||0,o.c||INK)}
const FALL={hd:[8,8],s:[2,24],h:[-4,54],la:[[-24,16],[-38,2]],ra:[[28,26],[40,10]],ll:[[-26,66],[-22,90]],rl:[[14,74],[34,86]],tilt:20};
const TALK={hd:[0,8],s:[0,24],h:[0,54],la:[[-24,26],[-40,8]],ra:[[24,26],[40,8]],ll:[[-9,76],[-12,100]],rl:[[9,76],[12,100]]};
const RUN={hd:[10,8],s:[5,24],h:[-2,54],la:[[-14,40],[-24,28]],ra:[[22,38],[36,30]],ll:[[-14,74],[-34,86]],rl:[[16,70],[14,98]],tilt:10};
const STAND={hd:[0,8],s:[0,24],h:[0,54],la:[[-14,42],[-13,58]],ra:[[14,42],[13,58]],ll:[[-6,78],[-7,100]],rl:[[6,78],[8,100]]};
const POINT={hd:[2,8],s:[0,24],h:[-1,54],la:[[-17,40],[-12,56]],ra:[[30,20],[52,17]],ll:[[-9,78],[-13,100]],rl:[[7,78],[12,100]]};
const at=(o,x,y,s,rot=0,col)=>g(`translate(${x} ${y}) rotate(${rot}) scale(${s})`,man({...o,c:col}));

/* ---------- Doom's eyes, one drawing per ink, in the night palette ---------- */
const E=((PA,INK,Y,R,B,O)=>[
{id:'revenge',s:'Doom wants revenge',cap:'Doom wants revenge.',needs:[9],art(){
 const eye=m=>g(m,p('M-54 2C-36 -20 -6 -26 20 -14C34 -8 44 4 52 16C30 28 -8 30 -30 20C-42 14 -50 8 -54 2Z',PA,INK,5)+c(-2,3,23,R,INK,4.5)+c(-2,3,10)+
  p('M-16 16C-20 2 -8 0 -8 -13C2 -7 2 0 6 -4C13 5 10 13 6 19C0 24 -10 23 -16 16Z',Y,INK,2.4)+c(8,-9,4.5,PA)+
  p('M-66 -10C-40 -40 0 -44 34 -24C46 -16 60 2 66 18C44 2 30 -10 14 -13C-14 -20 -40 -14 -54 4Z')+l('M-44 24C-20 38 16 40 44 26M-34 36C-14 46 8 46 26 42',3.2));
 return{r:p(dots(-10,-10,320,220,7,20,(x,y)=>.95-Math.abs(x-149)/230),R),b:'',y:'',
 k:p(dots(-10,-10,320,220,6.4,45,(x,y)=>Math.abs(x-149)/170-.42+(y>150?.2:0)),INK)+
  p('M-10 -10H310V34C260 22 214 40 184 78C172 92 166 86 160 66C154 50 144 50 138 66C132 86 126 92 114 78C84 40 38 22 -10 34Z')+
  eye('translate(72 98) rotate(8)')+eye('translate(226 98) scale(-1 1) rotate(8)')+
  l('M139 92C142 112 134 140 124 158M159 92C156 112 164 140 174 158M144 68C146 78 145 86 142 92M154 68C152 78 153 86 156 92',4)+
  l('M-6 130L34 146M-6 146L42 158M-6 162L50 170M304 130L264 146M304 146L256 158M304 162L248 170',3.4)}}},
])('#e6e3ff','#0b0920','#b9b0ff','#6f52d6','#3f6fd8','#7f78ea');

const NS = 'http://www.w3.org/2000/svg', narrow = matchMedia('(max-width:760px)');
const cl = (name, s, x = '') => `<g class="${name}" ${x}>${s}</g>`;
/* colour printed a little off its line */
const q = (d, fill, w = 5, x = '') => p(d, fill, 'none', 0, `transform="translate(2.6 -2)" ${x}`) + p(d, 'none', INK, w);
const tx = (x, y, s, size, o = {}) => `<text x="${x}" y="${y}" font-size="${size}" text-anchor="${o.a || 'start'}" fill="${o.f || INK}" class="${o.c || 'let'}" ${o.x || ''}>${s}</text>`;
const wrap = (t, w, size, k0 = .5) => { const out = ['']; for (const k of t.split(' ')) { const n = out.length - 1; (out[n] + ' ' + k).trim().length * size * k0 > w && out[n] ? out.push(k) : out[n] = (out[n] + ' ' + k).trim(); } return out; };
/* caption box; anchored at its top left, or its bottom with up:1 */
const cap = (x, y, w, t, o = {}) => { const z = o.z || 18, L = wrap(t, w - 24, z), h = L.length * z * 1.24 + 17; if (o.up) y -= h; return cl('cap ' + (o.c || ''), rc(x + 5, y + 6, w, h, INK) + rc(x, y, w, h, o.f || PA, INK, 3) + L.map((l, i) => tx(x + 12, y + 8 + z * 1.24 * (i + .82), l, z, { f: o.t })).join('')); };
const snd = (x, y, s, size, o = {}) => cl('snd', g(`translate(${x} ${y}) rotate(${o.r ?? -8})`, tx(size * .07, size * .08, s, size, { c: 'sound', a: 'middle', x: `stroke="${INK}" stroke-width="${size * .22}"` }) + tx(0, 0, s, size, { c: 'sound', a: 'middle', f: o.f || Y, x: `stroke="${INK}" stroke-width="${size * .16}"` })), `style="--d:${o.d || 0}s"`);
const pg = P => 'M' + P.map(a => a.map(f1).join(' ')).join('L') + 'Z';
let uid = 0;
const clip = (d, s, x = '') => { const id = 'c' + uid++; return `<clipPath id="${id}"><path d="${d}"/></clipPath><g clip-path="url(#${id})" ${x}>${s}</g>`; };
const frame = P => p(pg(P), 'none', INK, 7, 'stroke-linejoin="miter"');
const svg = (W, H, s, label) => `<svg class="art" viewBox="0 0 ${W} ${H}" role="img" aria-label="${label}">${s}</svg>`;
const pats = [['b', B, 15], ['r', R, 45], ['y', Y, 0], ['k', INK, 45], ['o', O, 30], ['w', PA, 45]].flatMap(([n, col, a]) => [[2, 1.25], [5, 2.15]].map(([k, r]) => `<pattern id="${n}${k}" width="6" height="6" patternUnits="userSpaceOnUse" patternTransform="rotate(${a})"><circle cx="3" cy="3" r="${r}" fill="${col}"/></pattern>`)).join('');
const night = pats.replaceAll('id="', 'id="n').replaceAll(B, '#3f6fd8').replaceAll(R, '#6f52d6').replaceAll(Y, '#b9b0ff').replaceAll(O, '#7f78ea').replaceAll(INK, '#0b0920').replaceAll(PA, '#e6e3ff');
document.body.insertAdjacentHTML('beforeend', `<svg width="0" height="0" style="position:absolute" aria-hidden="true"><defs>${pats}${night}</defs></svg>`);
const again = (el, c) => { el.classList.remove(c); void el.getBoundingClientRect(); el.classList.add(c); };
const press = (el, f) => { el.onclick = f; el.onkeydown = e => { if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); f(e); } }; };

/* ---------- 4. The rat: one switch, one bolt, 13 panels ---------- */
/* a scruffy outline: a smooth closed curve through [x, y, hair length] points, with tufts leaning along it */
function fur(P, step = 15) {
  const n = P.length, C = []; for (let i = 0; i < n; i++) { const [a, b, d, f] = [-1, 0, 1, 2].map(k => P[(i + k + n) % n]); for (let t = 0; t < 1; t += .04) C.push([0, 1, 2].map(k => k === 2 ? b[2] + (d[2] - b[2]) * t : .5 * (2 * b[k] + (d[k] - a[k]) * t + (2 * a[k] - 5 * b[k] + 4 * d[k] - f[k]) * t * t + (3 * b[k] - a[k] - 3 * d[k] + f[k]) * t ** 3))); }
  let d = 'M' + C[0].slice(0, 2).map(f1).join(' '), run = 0; C.forEach((q0, i) => { if (!i) return; const a = C[i - 1], len = Math.hypot(q0[0] - a[0], q0[1] - a[1]); run += len; if (q0[2] > 1 && run > step) { const nx = (q0[1] - a[1]) / (len || 1), ny = -(q0[0] - a[0]) / (len || 1), h = q0[2] * (.55 + rnd() * .75), tx0 = (q0[0] - a[0]) / (len || 1), ty0 = (q0[1] - a[1]) / (len || 1); d += `L${f1(q0[0] + nx * h + tx0 * h * .5)} ${f1(q0[1] + ny * h + ty0 * h * .5)}L${f1(q0[0] + tx0 * 2)} ${f1(q0[1] + ty0 * 2)}`; run = 0; } else d += `L${f1(q0[0])} ${f1(q0[1])}`; });
  return d + 'Z';
}
const FUR = '#8a7466', FUR2 = '#5f4d45', EAR = '#9c6f6b', PAW = '#b48a80', LIT = '#ffcf6b', NI = '#0b0920';
/* 420 x 510. He stands over the switch at 318,420: one paw on it, the other on his hip */
const TORSO = [[196, 214, 0], [150, 236, 7], [112, 290, 10], [92, 360, 10], [84, 430, 10], [92, 530, 0], [272, 530, 0], [278, 450, 5], [286, 380, 6], [292, 316, 7], [286, 262, 6], [262, 224, 0]];
const HEAD = [[150, 214, 9], [138, 168, 9], [152, 122, 8], [196, 92, 9], [244, 88, 5], [282, 108, 0], [326, 138, 0], [362, 158, 0], [372, 178, 0], [360, 196, 0], [326, 212, 0], [290, 232, 5], [246, 250, 11], [196, 246, 11]];
const rat = () => { sd = 11; const torso = fur(TORSO), head = fur(HEAD), ear = 'M168 122C128 108 92 58 104 26C112 2 146 0 172 22C184 32 190 40 194 50L206 46L208 64C216 88 214 106 206 118Z', far = 'M236 94C228 60 246 20 278 14C304 12 310 44 298 72C290 90 274 104 262 106Z';
  return /* the tail, short and thin, one curl */ l('M98 470C60 476 26 452 30 420C34 394 66 392 66 414C66 430 48 432 44 424', 13, NI) + l('M98 470C60 476 26 452 30 420C34 394 66 392 66 414C66 430 48 432 44 424', 6, '#4b3a38') +
  /* far arm, straight down on the switch */ p('M262 268C300 272 326 306 330 346L334 392L296 396C292 362 278 338 250 324Z', FUR2, NI, 7) + p('M296 396C292 362 278 338 250 324L254 300C292 316 312 350 314 394Z', NI) + p('M330 346L334 392L322 393L320 344Z', LIT) +
  p(torso, FUR) + clip(torso, /* spotted black on the back, broken into fur */ p('M60 200L176 210L150 262L166 268L136 316L154 320L126 372L146 380L118 430L138 440L112 540H40Z', NI) + /* light from below */ p('M300 300L276 330L286 344L262 372L278 390L252 420L272 436L240 470L262 490L236 540H320V300Z', LIT) + p('M258 244L236 262L250 270L230 292L250 300L244 322L270 300L292 262Z', NI)) + p(torso, 'none', NI, 8) +
  l('M186 318l10 14M204 350l9 14M184 392l10 13M206 424l8 13', 5, NI) +
  /* near arm, fist on hip */ p(fur([[176, 262, 6], [120, 278, 8], [66, 330, 8], [52, 366, 6], [84, 396, 6], [140, 418, 0], [164, 408, 0], [166, 380, 0], [122, 354, 0], [156, 330, 0], [198, 310, 0], [206, 280, 0]]), FUR, NI, 8) + p('M52 362L84 396L140 418L164 408L160 398C120 398 92 380 78 352Z', NI) + l('M148 288l-12 10M122 304l-12 11', 5, NI) +
  p('M150 372C168 362 190 366 200 380C210 384 212 396 204 402C206 412 196 420 186 416C178 424 164 422 160 414C146 412 140 388 150 372Z', PAW, NI, 6) + l('M204 402C194 398 186 396 180 390M186 416C180 410 174 404 172 398', 4, NI) +
  p(far, FUR2, NI, 8) + p('M246 88C242 60 254 34 276 28C292 28 296 48 286 70C280 82 270 92 260 96Z', NI) +
  p(ear, FUR, NI, 8) + p('M172 112C140 98 112 60 120 34C126 20 148 22 164 38C188 60 200 90 196 114Z', EAR) + p('M172 112C140 98 112 60 120 34C126 20 134 20 142 24C134 52 156 92 196 114Z', NI) +
  p(head, FUR) + clip(head, p('M120 80L190 84L168 112L184 120L156 142L178 152L152 176L176 188L158 210L184 224L170 270H110Z', NI) + p('M374 180L346 194L318 200L292 210L262 214L240 232L222 230L206 262H300L380 210Z', LIT)) + p(head, 'none', NI, 8) + l('M208 196l12 9M224 178l11 7M202 170l11 8', 5, NI) +
  /* nose, whisker dots, a crooked grin with teeth */ p('M348 146C364 144 380 156 380 170C380 184 366 190 354 182C342 174 338 152 348 146Z', PAW, NI, 6) + l('M356 154l9 3', 5, '#f4ddd3') + p('M330 206L334 226L346 222L346 200Z', '#f6f1df', NI, 4) + l('M358 192C346 206 318 212 294 204C276 198 262 190 256 172M246 178C250 170 258 166 266 168', 7, NI) + l('M322 178h.1M308 184h.1M314 168h.1', 7, NI) +
  l('M330 184C360 194 384 210 402 232M326 190C348 206 364 226 374 250M334 176C364 176 392 180 412 190', 3.4, '#f6f1df') +
  /* half-shut eye, one brow up */ p('M238 142C244 122 272 116 292 128C300 138 296 154 284 160C264 166 244 160 238 142Z', '#f6f1df', NI, 6) + c(276, 144, 10.5, NI) + c(279, 140, 3.4, '#fff') + p('M234 144C240 118 274 110 296 130L292 138C276 132 258 134 242 146Z', FUR2, NI, 5) + p('M236 110C250 92 276 86 298 98L290 104L294 110C276 104 256 106 244 118Z', NI); };
const RATLINE = 'M92 530C76 380 100 250 150 236C120 180 140 120 168 118C120 100 90 50 104 26C130 -10 190 20 206 92L236 92C230 50 250 14 278 14C304 20 304 60 290 108L362 158C384 176 370 200 326 212C300 230 286 240 288 262C320 280 332 320 334 392H290L272 530Z';
/* the switch: a big round button; the pressing paw belongs to it so that it covers the top */
const knob = (up) => p('M236 510L246 446H398L410 510Z', '#2b2650', NI, 8) + p('M246 446H398L402 468H242Z', '#4a4389') + p(up ? 'M262 446V420C262 386 382 386 382 420V446Z' : 'M262 446V432C262 412 382 412 382 432V446Z', up ? '#6b6690' : Y, NI, 7) + (up ? '' : p('M282 424C300 418 344 418 362 424', 'none', '#fffbe0', 6));
const paw = () => p('M286 388C300 378 332 378 344 390C358 392 364 404 360 412C364 424 352 432 344 427C342 438 326 440 322 431C316 441 300 440 298 430C288 434 276 426 280 414C274 404 278 392 286 388Z', PAW, NI, 6) + l('M344 427C342 418 340 412 334 408M322 431C322 422 320 416 316 411M298 430C300 422 300 416 298 411', 4.5, NI);
const TALE = ['ratFreesScott', 'scottSuggestsTimeTravel', 'timeHeist', 'steveReturnsStones', 'steveStaysWithPeggy', 'loki2012Escapes', 'lokiMeetsTVA', 'lokiBecomesGod', 'lokiSendsSteveTo828', 'doomsReactorExplodes', 'doomWantsRevenge', 'doomTakesLokisHeart', 'multiverseCollapses'];
const PIC = ['', 'scott', 'heist', 'stones', 'peggy', 'escape', 'tva', 'god', 'send', 'reactor', 'revenge', 'heart', 'end'];
const Up = s => (s[0].toUpperCase() + s.slice(1)).replace(/^(That Loki|He) /, 'Loki ');
/* coastlines: Natural Earth 1:110m (public domain), seen from space over the Americas and over Africa, radius 100 */
const LAND = {"americas":["M-3 -79L-2 -76L1 -79L2 -76L-8 -69L-7 -64L3 -61L6 -55L5 -60L8 -63L6 -71L13 -70L16 -66L17 -69L30 -59L27 -56L21 -55L17 -49L22 -54L24 -49L29 -51L30 -49L25 -45L25 -48L19 -45L20 -41L15 -40L17 -40L13 -37L13 -34L12 -37L13 -31L6 -24L7 -13L1 -21L-13 -21L-19 -18L-21 -9L-18 -2L-11 -2L-9 -5L-3 -6L-7 4L3 5L2 12L5 16L14 16L23 9L23 15L26 9L29 12L39 10L38 12L47 17L56 19L57 25L60 27L71 27L77 29L76 35L65 57L56 63L43 76L37 77L38 80L27 86L18 94L11 94L16 87L14 88L20 77L24 61L23 58L15 54L7 41L9 36L7 33L14 24L12 17L9 16L7 19L4 17L-1 14L-4 8L-30 -2L-43 -28L-39 -11L-45 -21L-43 -22L-45 -30L-48 -34L-49 -41L-43 -56L-42 -54L-41 -55L-43 -60L-40 -71L-43 -77L-48 -76L-44 -78L-58 -75L-50 -77L-51 -78L-49 -81L-36 -88L-31 -88L-28 -83L-23 -83L-16 -78L-13 -79L-8 -77L-6 -82ZM-5 -100L-22 -98L-32 -94L-36 -91L-47 -87L-49 -87L-47 -89L-56 -84L-28 -97L-15 -100L-45 -91L-21 -99L4 -101L35 -95L62 -79L78 -65L90 -46L83 -57L96 -30L101 -9L100 12L95 33L86 52L95 33L100 12L101 -10L98 -0L90 -13L85 -41L80 -51L80 -61L85 -55L81 -61L57 -83L78 -65L70 -72L78 -64L72 -69L80 -54L78 -52L72 -60L72 -64L54 -83L59 -80L57 -83L39 -92L55 -83L47 -85L30 -95L38 -94L16 -100Z","M-1 -83L16 -77L15 -75L12 -76L15 -71L5 -73L8 -77L-2 -80ZM10 -94L15 -94L30 -85L30 -78L33 -72L28 -72L21 -77L19 -81L17 -81L19 -82L4 -88Z"],"africa":["M52 48L45 65L40 66L40 61L43 54L51 46ZM-19 -67L-20 -63L-18 -56L-26 -55L-21 -61L-23 -65ZM-34 -93L-48 -89L-61 -79L-47 -87L-53 -80L-50 -81L-59 -70L-66 -71L-69 -70L-65 -70L-69 -67L-67 -66L-69 -64L-73 -64L-71 -66L-78 -62L-90 -45L-82 -59L-92 -43L-98 -25L-100 -15L-99 -19L-94 11L-81 28L-80 34L-82 39L-80 51L-83 53L-79 62L-81 60L-75 68L-61 80L-74 69L-85 54L-98 24L-101 -1L-98 -25L-84 -56L-60 -81L-45 -90L-29 -97L4 -101L-19 -99ZM23 -93L28 -93L27 -95L31 -95L17 -100L47 -89L63 -79L78 -65L93 -39L99 -20L100 -13L97 -18L101 0L95 -21L94 -19L89 -29L86 -12L86 2L77 -18L75 -16L68 -23L63 -20L58 -20L56 -22L52 -21L45 -25L46 -21L51 -15L54 -16L56 -21L62 -15L58 -4L42 6L40 -1L26 -19L26 -21L25 -18L22 -22L35 2L44 10L54 6L53 13L36 39L38 52L27 61L28 66L23 69L22 73L14 78L2 80L-6 66L-10 59L-7 48L-11 39L-16 33L-15 25L-17 23L-21 23L-24 20L-44 21L-51 13L-57 0L-52 -15L-33 -33L-28 -31L-10 -33L-11 -28L2 -21L5 -26L16 -23L24 -24L25 -34L14 -33L11 -37L20 -42L30 -42L23 -47L25 -51L20 -49L22 -47L20 -46L15 -49L12 -42L14 -40L6 -38L8 -35L7 -32L2 -41L-6 -47L-7 -45L1 -38L-2 -39L-3 -35L-3 -38L-11 -45L-19 -44L-28 -34L-37 -35L-34 -45L-24 -46L-23 -49L-26 -53L-22 -53L-10 -59L-10 -63L-7 -65L-7 -60L2 -60L3 -64L6 -64L5 -67L10 -68L3 -69L4 -75L-0 -71L1 -68L-2 -62L-5 -61L-7 -67L-11 -66L-11 -71L1 -79L6 -81L14 -78L15 -76L10 -76L15 -73L14 -75L18 -76L16 -79L19 -77L21 -80L25 -81L24 -82L29 -82L23 -86L33 -81L25 -87L28 -87L25 -88ZM39 -43L41 -37L46 -37L47 -38L44 -44L46 -44L43 -45L39 -48L41 -50L38 -53L35 -48Z","M-8 -93L-11 -92L-8 -91L-22 -82L-36 -80L-44 -76L-42 -81L-24 -93Z"]};
const globe = (cx, cy, r, view, sick) => { const [land, ice] = LAND[view], w = Math.max(3, 420 / r); return g(`translate(${f1(cx)} ${f1(cy)}) scale(${f1(r) / 100})`, c(0, 0, 100, sick ? '#5d7a3a' : '#2f8fe0') + clip('M-100 0a100 100 0 1 0 200 0a100 100 0 1 0 -200 0', p(land, sick ? '#d3b93c' : '#4fae48', NI, w * .8) + p(ice + 'M-60 -80C-30 -92 30 -92 60 -80L60 -110H-60Z', '#f6f8ff', NI, w * .8) +
  p('M-92 18C-70 6 -52 22 -34 14C-20 8 -8 18 -20 26C-40 38 -76 26 -92 30ZM18 -44C36 -54 52 -40 70 -48C84 -52 92 -42 80 -36C60 -26 34 -34 18 -36ZM-10 66C8 58 24 70 44 62C54 60 58 68 48 74C28 82 4 76 -10 74Z', '#f6f8ff') + p('M40 -100C96 -60 100 40 30 102L110 110V-110Z', NI, 'none', 0, 'opacity=".34"') + p('M66 -84C104 -40 104 40 56 90L110 100V-100Z', NI)) + c(0, 0, 100, 'none', NI, w * 1.5)); };
/* each small picture fills 220 x 110 and keeps its subject in the middle 130 */
const sky = (a, b, x, y, n = 20) => rc(-300, -300, 820, 720, a) + p(rays(x, y, n, 20, 520, .5), b);
const hand = (x, y, s, m = 1) => g(`translate(${x} ${y}) scale(${s * m} ${s})`, p('M-60 60C-58 30 -46 8 -26 -4L14 -22C24 -26 30 -14 20 -8L2 2L34 -8C46 -10 48 4 36 8L10 16L36 14C46 14 46 26 36 28L10 32L28 34C36 36 34 46 26 46L-4 48L-20 72Z', '#d9d4ff', NI, 5));
const ART = {
  scott: () => sky('#33289a', '#4334b4', 110, 50) + p('M34 10C30 -8 188 -10 188 12V66C188 84 160 82 126 82L104 104L104 82C60 82 34 84 34 64Z', '#f3f1ff', NI, 6) + c(110, 38, 32, '#b9b0ff', NI, 6) + Array.from({ length: 12 }, (_, i) => { const t = i * Math.PI / 6; return l(`M${f1(110 + 24 * Math.cos(t))} ${f1(38 + 24 * Math.sin(t))}L${f1(110 + 27 * Math.cos(t))} ${f1(38 + 27 * Math.sin(t))}`, 3, NI); }).join('') + l('M110 38V20M110 38L98 46', 5, NI) + l('M66 60C48 40 54 12 74 8', 6, NI) + p('M70 -4L88 4L74 20Z'),
  heist: () => sky('#241a78', '#3f6fd8', 110, 54, 26) + c(110, 54, 58, '#f3f1ff', NI, 7) + c(110, 54, 46, '#b9b0ff') + Array.from({ length: 12 }, (_, i) => g(`rotate(${i * 30} 110 54)`, rc(107.5, 2, 5, i % 3 ? 8 : 14))).join('') + p('M106 60L110 16L114 60ZM106 50L140 72L134 76L106 60Z') + c(110, 54, 6),
  stones: () => sky('#2a2084', '#4334b4', 110, 40) + p('M26 98L40 0H180L194 98Z', NI, NI, 8) + p('M38 92L50 8H170L182 92Z', '#5b49c8') + [['#7f78ea', 74, 30], ['#f3f1ff', 110, 30], ['#5fa8ff', 146, 30], ['#5fa8ff', 70, 68], ['#b9b0ff', 110, 68], ['#f3f1ff', 150, 68]].map(([f, x, y]) => g(`translate(${x} ${y})`, p('M-15 -8L-7 -17H7L15 -8L0 17Z', f, NI, 4) + l('M-15 -8H15M-5 -8L0 17L5 -8', 2.4, NI))).join('') + p('M92 98H128V110H92Z', '#f3f1ff', NI, 4),
  peggy: () => rc(-300, -300, 820, 720, '#1b1457') + p('M44 -40H176V104H44Z', '#cfc8ff', NI, 7) + l('M110 -40V104M44 20H176', 6, NI) + p('M4 -40C44 0 40 60 18 120H-60V-40ZM216 -40C176 0 180 60 202 120H280V-40Z', '#5b49c8', NI, 6) + g('translate(28 -38) scale(.86)', p('M84 206L88 150C80 134 78 112 84 96C88 88 96 86 101 84C96 74 98 60 109 60C121 60 123 74 118 84C126 88 131 98 130 112L126 150L129 206ZM70 100C76 92 86 92 92 98C97 110 94 122 92 132C104 160 108 180 112 194C92 202 62 202 46 194C54 174 64 154 70 132C66 120 66 108 70 100ZM68 82C64 66 76 56 88 62C98 68 96 82 92 90C88 98 78 98 72 98C64 98 60 90 68 82Z') + p(tp(74, 106, 5, 48, 94, 4) + tp(48, 94, 4, 36, 72, 3) + tp(116, 100, 5, 64, 112, 4))) + l('M152 10V-12L166 -16V6', 3.5) + e(148, 11, 5, 4, -20) + e(162, 7, 5, 4, -20),
  escape: () => sky('#241a78', '#3f6fd8', 110, 46) + g('translate(110 44) scale(.94)', p('M-46 -24L4 -50L50 -22V36L2 62L-46 32Z', '#8fe0ff') + p('M2 4L50 -22V36L2 62Z', '#39a5ee') + p('M-46 -24L4 -50L50 -22L2 4Z', '#fff') + l('M-46 -24L4 -50L50 -22V36L2 62L-46 32ZM-46 -24L2 4L50 -22M2 4V62', 6, NI)) + hand(44, 74, .92) + hand(178, 74, .92, -1),
  tva: () => sky('#33289a', '#4334b4', 128, 84) + p('M66 92H190V110H66Z', '#b9b0ff', NI, 6) + g('translate(120 42) rotate(-28)', p('M-6 0H6L9 92H-9Z', '#7f78ea', NI, 5) + p('M-44 -26H44V22H-44Z', '#f3f1ff', NI, 6) + p('M-56 -32H-40V28H-56ZM40 -32H56V28H40Z', '#b9b0ff', NI, 6)) + l('M44 82L22 74M50 96H26M64 72L52 56', 5, '#f3f1ff'),
  god: () => sky('#241a78', '#6f52d6', 110, 40, 18) + p(burst(110, 40, 14, 62, 96, .2), '#cfc8ff', NI, 5) + at({ ...TALK, la: [[-24, 14], [-34, -10]], ra: [[24, 14], [34, -10]] }, 110, -2, 1.12),
  send: () => rc(-300, -300, 820, 720, '#33289a') + p(rays(148, 46, 20, 20, 520, .5), '#4334b4') + p('M98 -40H198V130H98Z', '#0b0920', '#f3f1ff', 7) + globe(148, 46, 41, 'africa', true) + at(RUN, 58, 13, .76) + '',
  reactor: () => sky('#2a2084', '#4334b4', 128, 20, 18) + p(burst(142, 4, 13, 44, 78), '#f3f1ff', NI, 5) + p(burst(142, 4, 10, 22, 40), '#b9b0ff') + p('M28 112C48 72 46 48 42 26H92C88 48 86 72 106 112ZM102 112C122 78 122 56 116 34L126 44L134 28L146 42L158 26L168 36C162 58 164 80 184 112Z', '#7f78ea', NI, 6) + p('M72 26H92C88 48 86 72 106 112H76C78 80 78 50 72 26ZM150 38L158 26L168 36C162 58 164 80 184 112H154C156 84 156 60 150 38Z') + p('M118 58L134 70L128 82L146 96L138 74L148 64L132 52Z', '#f3f1ff'),
  revenge: () => rc(-300, -300, 820, 360, '#0b0920') + rc(-300, 60, 820, 400, '#4a37a8') + g('translate(24 -6) scale(.58)', (pl => ['b', 'y', 'r', 'k', 'o'].map(k => pl[k] || '').join(''))(E[0].art())),
  heart: () => sky('#241a78', '#6f52d6', 110, 40) + p('M110 92C60 60 44 34 54 8C64 -18 98 -18 110 8C122 -18 156 -18 166 8C176 34 160 60 110 92Z', '#cfc8ff', NI, 7) + p('M110 92C160 60 176 34 166 8C162 -2 154 -8 146 -10C156 24 140 60 100 85Z', '#6f52d6') + l('M110 10L98 30L120 42L106 60', 6, NI) + p('M62 130L58 92C44 76 42 62 52 54L74 74L70 56C70 46 82 46 86 54L96 76L98 62C100 52 112 54 112 62L114 80L122 66C128 58 138 62 136 72L130 88L160 60C170 54 178 64 172 72L146 104L144 130Z', '#5a5f86', NI, 6) + l('M66 98L140 100', 5, NI) };
const earths = (w, h) => { sd = 9; const x = w * .5, y = h * .42, r = Math.min(h * .4, w * .31); return rc(-20, -20, w + 40, h + 40, '#1b1457') + p(rays(x, y, 34, r * .4, w * 1.2, .5), '#33279a') + globe(x - r * .86, y + r * .5, r, 'americas') + globe(x + r * .86, y - r * .5, r, 'africa', true) + p(burst(x, y, 9, r * .16, r * .5), Y, NI, 5) + p(burst(x, y, 8, r * .08, r * .24), '#fffdf0'); };
/* a jagged line from a to b */
const zig = (P, j, step) => { const o = [P[0]]; for (let i = 1; i < P.length; i++) { const a = P[i - 1], b = P[i], L = Math.hypot(b[0] - a[0], b[1] - a[1]), n = Math.max(2, Math.round(L / step)); for (let k = 1; k < n; k++) { const s = (k % 2 ? 1 : -1) * j * (.25 + rnd() * 1.15), t = (k + (rnd() - .5) * .75) / n; o.push([a[0] + (b[0] - a[0]) * t - (b[1] - a[1]) / L * s, a[1] + (b[1] - a[1]) * t + (b[0] - a[0]) / L * s]); } o.push(b); } return 'M' + o.map(a => a.map(f1).join(' ')).join('L'); };
const bolt = (P, w, o = 1) => { const d = zig(P, w * .85 * o, w * 3.4); const m = (k, col, x = '') => `<path d="${d}" fill="none" stroke="${col}" stroke-width="${f1(w * k)}" stroke-linejoin="miter" stroke-miterlimit="6" ${x}/>`; return m(2.6, Y, 'opacity=".22"') + m(1.65, NI) + m(1, Y) + m(.42, '#fffdf0'); };
/* corners of each panel; the page is black, so the gaps are the gutters. `at` is where a panel's number sits, above its left corner;
   `way` is the bolt's path to the next number. Rows read left to right, and the bolt comes back through the upper lane of the gutter */
const PAGE = {
  wide: { w: 1056, h: 550, z: 16.5, bar: 44, q: [[[10, 10], [376, 10], [346, 540], [10, 540]], [[398, 24], [544, 24], [537, 168], [390, 168]], [[560, 24], [694, 24], [702, 168], [553, 168]], [[710, 24], [856, 24], [849, 168], [718, 168]], [[872, 24], [1032, 24], [1032, 168], [865, 168]], [[388, 208], [530, 208], [538, 352], [380, 352]], [[546, 208], [692, 208], [684, 352], [554, 352]], [[708, 208], [850, 208], [858, 352], [700, 352]], [[866, 208], [1032, 208], [1032, 352], [874, 352]], [[378, 392], [548, 392], [540, 540], [370, 540]], [[564, 392], [688, 392], [694, 540], [556, 540]], [[704, 392], [822, 392], [814, 540], [710, 540]], [[838, 392], [1032, 392], [1032, 540], [830, 540]]],
    at: [[34, 519], [398, 14], [560, 14], [710, 14], [872, 14], [404, 198], [562, 198], [724, 198], [882, 198], [394, 382], [580, 382], [720, 382], [854, 382]],
    way: [[[352, 428], [360, 340], [372, 210], [380, 110], [388, 14]], [], [], [], [[1044, 14], [1044, 178], [404, 178]], [], [], [], [[1044, 198], [1044, 362], [394, 362]], [], [], []] },
  slim: { w: 390, h: 1220, z: 14.5, bar: 40, q: [[[8, 8], [382, 8], [382, 318], [8, 330]], [[16, 352], [196, 352], [190, 462], [16, 462]], [[210, 352], [374, 352], [374, 462], [204, 462]], [[16, 500], [190, 500], [196, 606], [16, 606]], [[204, 500], [374, 500], [374, 606], [210, 606]], [[16, 644], [180, 644], [174, 750], [16, 750]], [[194, 644], [374, 644], [374, 750], [188, 750]], [[16, 788], [174, 788], [180, 894], [16, 894]], [[188, 788], [374, 788], [374, 894], [194, 894]], [[16, 932], [196, 932], [190, 1038], [16, 1038]], [[210, 932], [374, 932], [374, 1038], [204, 1038]], [[16, 1076], [130, 1076], [122, 1212], [16, 1212]], [[144, 1076], [374, 1076], [374, 1212], [136, 1212]]],
    at: [[214, 307], [32, 341], [226, 341], [32, 489], [220, 489], [32, 633], [210, 633], [32, 777], [204, 777], [32, 921], [226, 921], [32, 1065], [160, 1065]],
    way: [[[176, 276], [130, 306], [70, 326]], [], [[382, 341], [382, 471], [32, 471]], [], [[382, 489], [382, 615], [32, 615]], [], [[382, 633], [382, 759], [32, 759]], [], [[382, 777], [382, 903], [32, 903]], [], [[382, 921], [382, 1047], [32, 1047]], []] } };
function ratScene(stage, data, say) {
  const { needs, events } = data, rat1 = TALE[0]; let cut = null, root, slim, G;
  const minis = stage.parentElement.querySelectorAll('.mini'), ring = w => p(RATLINE, 'none', INK, w, `stroke-dasharray="${w * 2} ${w * 1.8}"`); minis[0].innerHTML = g('translate(96 4) scale(.84)', rat() + knob() + paw());
  function build() {
    slim = narrow.matches; G = slim ? PAGE.slim : PAGE.wide; const { w: W, h: H, z, bar } = G; sd = 3;
    const num = i => { const [x, y] = G.at[i], r = slim ? 11 : 12; return cl('no', c(x, y, r, '#fffdf0', NI, 3) + tx(x, y + r * .44, i + 1, slim ? 14 : 15, { a: 'middle', f: NI, c: 'let nb num' })); };
    const cells = TALE.map((k, i) => { if (!i) return ''; const P = G.q[i], last = i === 12, x0 = Math.min(P[0][0], P[3][0]), x1 = Math.max(P[1][0], P[2][0]), y0 = Math.min(P[0][1], P[1][1]), y1 = P[2][1], aw = x1 - x0, ah = y1 - y0 - bar, narrowish = !slim && i > 9, s = narrowish ? aw / 150 : Math.max(aw / 220, ah / 110);
      const art = last ? g(`translate(${x0} ${y0})`, earths(aw, y1 - y0 - bar + 10)) : g(`translate(${f1(x0 + aw / 2 - 110 * s)} ${f1(y0 + ah / 2 - 50 * s)}) scale(${f1(s * 1000) / 1000})`, (sd = 17 + i * 31, ART[PIC[i]]()));
      const zz = z, bx = P[3][0] + (slim ? 9 : 12), ls = wrap(Up(events[k]), P[2][0] - bx - 1, zz, slim || last ? .49 : i === 7 || i === 8 ? .53 : .445);
      return `<g class="ev" data-k="${k}" role="button" tabindex="0">` + clip(pg(P), p(pg(P), '#151033') + cl('ink', art) + rc(x0 - 5, y1 - bar, aw + 10, bar + 5, NI)) + cl('txt', ls.map((t, j) => tx(bx, y1 - bar / 2 + 2 + (j - (ls.length - 1) / 2) * zz * 1.12 + zz * .34, t, zz, { f: '#f3f1ff', c: 'let nb' })).join('')) + p(pg(P), 'none', 'none', 4, 'class="edge" stroke-linejoin="miter"') + `</g>`; }).join('');
    const R0 = G.q[0], s = slim ? .6 : .97, ox = slim ? 18 : -12, oy = slim ? -4 : 12, bx = slim ? 212 : 300, by = slim ? 262 : 440;
    const bg = p(pg(R0), '#2b1f86') + p(rays(bx, by, 30, 60, 900, .5), '#3d2fae') + p(dots(0, 0, slim ? 390 : 380, slim ? 330 : 540, slim ? 9 : 11, 30, (x, y) => .72 - Math.hypot(x - bx, y - by) / (slim ? 330 : 520)), '#4a3bc6'), foot = slim ? rc(0, 284, 400, 50, NI) : rc(0, 498, 400, 60, NI), place = q0 => g(`translate(${ox} ${oy}) scale(${s})`, q0);
    const segs = G.way.map((via, j) => { sd = 50 + j * 7; const hit = j === 0, P = [...via, G.at[j + 1]]; if (!hit) P.unshift(G.at[j]); return cl('lk', bolt(P, hit ? (slim ? 7 : 11) : slim ? 3.6 : 4.4, hit ? .75 : .8), `data-to="${j + 1}"`); }).join('');
    stage.innerHTML = svg(W, H, rc(0, 0, W, H, NI) + `<g class="ev one" data-k="${rat1}" role="button" tabindex="0">` + clip(pg(R0), cl('ink', bg) + cl('wasrat', p(pg(R0), '#151033') + place(p(RATLINE, 'none', '#ff4b41', 7, 'stroke-dasharray="16 13"') + knob(true))) + place(cl('ratty', rat()) + cl('sw', knob()) + cl('ratty', paw())) + foot) + cl('txt', tx(slim ? 234 : 56, slim ? 312 : 525, 'The rat frees Scott', slim ? 14.5 : 17.5, { f: '#f3f1ff', c: 'let nb' })) + `</g>` + cells + cl('bolts', segs) + TALE.map((k, i) => `<g class="nm" data-k="${k}">${num(i)}</g>`).join('') +
      cl('clk', g(slim ? 'translate(306 236) rotate(-7)' : 'translate(128 478) rotate(-6)', tx(0, 0, 'CLICK!', slim ? 34 : 42, { c: 'sound', a: 'middle', f: '#fffdf0', x: `stroke="${NI}" stroke-width="10"` }))), '');
    root = stage.firstChild; root.setAttribute('role', 'group'); root.setAttribute('aria-label', 'A comic page. A rat presses a switch. A bolt of energy runs from it past 12 more panels, in order, to the collapse of the multiverse.');
    root.querySelectorAll('.ev').forEach(n => press(n, () => pull(cut === n.dataset.k ? null : n.dataset.k))); paint(true);
  }
  function paint(now) {
    const out = cut ? window.fallen(cut) : new Set(), t0 = TALE.indexOf(cut), end = TALE.findLastIndex(k => !out.has(k)); stage.classList.toggle('now', !!now); root.classList.toggle('noRat', cut === rat1);
    const wait = i => (cut ? .25 + Math.max(0, i - t0) * .11 : i * .05) + 's';
    root.querySelectorAll('.ev,.nm').forEach(n => { const k = n.dataset.k, i = TALE.indexOf(k); n.classList.toggle('dark', out.has(k)); n.style.setProperty('--w', wait(i)); if (n.matches('.nm')) return; n.setAttribute('aria-pressed', k === cut); n.setAttribute('aria-label', `${i + 1}. ${Up(events[k])}. ${k === cut ? 'Put it back' : 'Take it away'}`); });
    /* the bolt reaches as far as the last event that still happens */
    root.querySelectorAll('.lk').forEach(n => { n.style.setProperty('--w', wait(+n.dataset.to)); n.classList.toggle('dead', cut === rat1 || +n.dataset.to > end); });
    const left = TALE.length - out.size, s = stage.parentElement; minis[1].innerHTML = cut && cut !== rat1 ? p('M60 120H500V340H60Z', 'none', INK, 14, 'stroke-dasharray="30 30"') + l('M140 200H420M140 262H330', 14) : g('translate(96 4) scale(.84)', ring(14));
s.querySelector('.cut').textContent = !cut || cut === rat1 ? 'If the rat never frees Scott' : `If “${Up(events[cut])}” never happens`; s.querySelector('.left').textContent = cut ? left : 0;
    if (!now || cut) say(cut ? `${left} of the 13 events still happen. The multiverse does not collapse.` : 'All 13 events happen.', cut ? 'Put it back' : 'Remove the rat');
  }
  function pull(k) { cut = k; paint(); }
  narrow.addEventListener('change', build); build();
  return { next: () => pull(cut ? null : rat1) };
}

/* ---------- the other four pages: two big panels, captions on black, one night colour and one sound each ---------- */
const WHITE = '#f3f1ff', RED = '#ff8078', HUE = { tony: ['#7a4300', '#965a08', '#ab6d14'], cube: ['#054058', '#08566f', '#0e6c86'], call: ['#07463a', '#0b5c4a', '#12705b'], steve: ['#651030', '#841c40', '#9c2a50'] };
const mini = (stage, a, b) => { const m = stage.parentElement.querySelectorAll('.mini'); m[0].innerHTML = a; m[1].innerHTML = b; };
/* builds the page for this width, plays its moment, and replays it on a click */
function still(stage, label, sizes, draw, say) {
  const play = () => again(stage, 'play');
  const build = () => { const slim = narrow.matches, [W, H] = sizes[+slim]; sd = 5; stage.innerHTML = svg(W, H, rc(0, 0, W, H, NI) + draw(slim), label); };
  narrow.addEventListener('change', build); build(); stage.classList.add('play'); stage.onclick = play;
  return { next: () => { play(); say(label); } };
}
/* two panels: side by side with a slanted gutter, or one above the other on a phone */
const PAIR = [{ w: 1056, h: 550, bar: 74, z: 20, q: [[[10, 10], [540, 10], [510, 540], [10, 540]], [[558, 10], [1046, 10], [1046, 540], [528, 540]]] }, { w: 390, h: 620, bar: 58, z: 15.5, q: [[[8, 8], [382, 8], [382, 304], [8, 304]], [[8, 318], [382, 318], [382, 612], [8, 612]]] }];
/* a panel lit from x, y, with two caption lines on black under its picture */
const leaf = (L, i, hue, [x, y], art, a, b, col) => { const P = L.q[i], x0 = P[3][0], y0 = P[0][1], y1 = P[2][1], w = L.w / (L.w > 500 ? 2 : 1), z = L.z;
  return clip(pg(P), p(pg(P), hue[0]) + p(rays(x, y, 26, 40, 1200, .5), hue[1]) + p(dots(x0 - 10, y0, w + 40, y1 - y0, L.w > 500 ? 12 : 9, 30, (u, v) => .7 - Math.hypot(u - x, v - y) / (L.w > 500 ? 420 : 240)), hue[2]) + art) + rc(x0 - 4, y1 - L.bar, P[2][0] - x0 + 14, L.bar + 6, NI) +
    tx(x0 + 14, y1 - L.bar + z * 1.45, a, z * .86, { f: '#b9b7cc', c: 'let nb' }) + tx(x0 + 14, y1 - L.bar + z * 2.78, b, z * 1.08, { f: col || WHITE, c: 'let nb' }); };
const shout = (x, y, t, z, r = -7, cls = 'clk') => cl(cls, g(`translate(${x} ${y}) rotate(${r})`, tx(0, 0, t, z, { c: 'sound', a: 'middle', f: '#fffdf0', x: `stroke="${NI}" stroke-width="${z * .24}"` })));

/* ---------- 1. Tony's birthday ---------- */
/* a waiting mother in profile, neck to thigh, about 330 x 460 */
const DRESS = '#39a5ee', DRESS2 = '#1b6fb8';
function bump(flat) {
  const under = flat ? 'M296 290C300 330 296 380 300 470H100C96 440 92 410 94 380C150 420 250 380 296 290Z' : 'M412 284C412 350 356 392 306 396C300 420 302 446 306 470H100C96 440 92 410 94 380C180 420 360 390 412 284Z';
  const shape = `M148 -20C146 40 126 92 130 150C134 206 98 250 90 320C86 370 92 420 100 470H${flat ? 300 : 306}${flat ? 'C296 380 300 330 296 290C290 240 286 196 292 150C300 118 290 96 282 60L272 -20Z' : 'C302 446 300 420 306 396C356 392 412 350 412 284C412 214 350 164 298 156C314 122 300 96 284 60L274 -20Z'}`;
  const [hx, hy] = flat ? [236, 246] : [312, 236];
  return p(shape, DRESS) + p(under, DRESS2) + p(shape, 'none', INK, 8) + (flat ? '' : l('M298 156C282 172 262 178 244 176', 5)) +
    /* sleeve down the side, bare forearm, a hand resting on the bump */ p(`M190 130C176 170 176 216 196 244L${hx - 20} ${hy - 22}L${hx + 4} ${hy + 14}C${hx - 40} ${hy + 40} 196 306 162 282C126 254 128 170 140 116Z`, SK) + p(`M162 282C196 306 ${hx - 40} ${hy + 40} ${hx + 4} ${hy + 14}L${hx - 6} ${hy - 2}C${hx - 50} ${hy + 22} 200 280 150 262Z`, '#f3a08c') +
    l(`M196 244L${hx - 20} ${hy - 22}M${hx + 4} ${hy + 14}C${hx - 40} ${hy + 40} 196 306 162 282`, 8) +
    p('M132 60C116 130 116 196 134 244C150 254 182 250 196 240C184 196 190 150 208 100C196 54 150 34 132 60Z', DRESS, INK, 8) +
    p(`M${hx - 26} ${hy - 22}C${hx - 6} ${hy - 40} ${hx + 24} ${hy - 44} ${hx + 48} ${hy - 34}C${hx + 62} ${hy - 26} ${hx + 60} ${hy - 14} ${hx + 48} ${hy - 13}C${hx + 60} ${hy - 6} ${hx + 58} ${hy + 8} ${hx + 45} ${hy + 8}C${hx + 52} ${hy + 18} ${hx + 44} ${hy + 28} ${hx + 32} ${hy + 25}C${hx + 30} ${hy + 36} ${hx + 16} ${hy + 38} ${hx + 6} ${hy + 30}C${hx - 6} ${hy + 26} ${hx - 14} ${hy + 14} ${hx - 26} ${hy + 10}Z`, SK, INK, 6) + l(`M${hx + 48} ${hy - 13}C${hx + 36} ${hy - 14} ${hx + 26} ${hy - 12} ${hx + 18} ${hy - 9}M${hx + 45} ${hy + 8}C${hx + 34} ${hy + 6} ${hx + 26} ${hy + 6} ${hx + 18} ${hy + 8}M${hx + 32} ${hy + 25}C${hx + 24} ${hy + 22} ${hx + 18} ${hy + 20} ${hx + 12} ${hy + 20}`, 4);
}
/* a cake for a 14-year-old, standing on 0,0; n candles are lit */
function cake(n) {
  const spot = i => i < 7 ? [-117 + i * 36, -166 - 12 * Math.sin(Math.PI * i / 6)] : [-99 + (i - 7) * 36, -146 + 10 * Math.sin(Math.PI * (i - 7) / 6)];
  const extra = [[-140, -150], [140, -150]];
  const one = (x, y, f, on) => (on ? p(`M${x - 5} ${y}V${y - 46}H${x + 5}V${y}Z`, f, INK, 4) + cl('flame', p(`M${x} ${y - 78}C${x + 13} ${y - 62} ${x + 9} ${y - 50} ${x} ${y - 50}C${x - 9} ${y - 50} ${x - 13} ${y - 62} ${x} ${y - 78}Z`, O, INK, 4)) : '');
  const back = Array.from({ length: 7 }, (_, i) => one(...spot(i), i % 2 ? PA : B, true)).join(''), front = Array.from({ length: 7 }, (_, i) => one(...spot(i + 7), i % 2 ? B : PA, i + 7 < n)).join('');
  return p('M-196 -8C-196 -26 196 -26 196 -8C196 12 110 20 0 20C-110 20 -196 12 -196 -8Z', PA, INK, 7) + p('M-160 -150V-22C-160 12 160 12 160 -22V-150Z', PA) + p('M96 -140V2C130 -2 160 -10 160 -22V-150Z', '#b3b8c2') + p('M-160 -150V-22C-160 12 160 12 160 -22V-150', 'none', INK, 8) +
    p('M-160 -156C-160 -196 160 -196 160 -156V-122C156 -98 128 -100 124 -124C116 -128 104 -126 100 -118C98 -84 64 -84 62 -112C52 -118 40 -116 34 -110C30 -90 4 -90 0 -110C-10 -114 -24 -112 -30 -108C-32 -72 -68 -72 -70 -110C-80 -118 -92 -118 -98 -114C-104 -92 -156 -92 -160 -126Z', R, INK, 7) + l('M-146 -142C-90 -122 90 -122 146 -142', 4) + back + front + (n > 14 ? extra.slice(0, n - 14).map(a => one(...a, Y, true)).join('') : '') + tx(0, -22, 14, 72, { a: 'middle', c: 'sound' });
}
function birthday(stage, _, say) {
  let y = null, root, turn = 0; mini(stage, g('translate(60 -10)', clip('M60 10H460V450H60Z', bump())), g('translate(280 380) scale(1.15)', cake(14)));
  function build() {
    const slim = narrow.matches, L = PAIR[+slim], D = slim ? [328, 372, .56] : [526, 384, .84];
    stage.innerHTML = svg(L.w, L.h, rc(0, 0, L.w, L.h, NI) + `<g class="pa"></g><g class="pb"></g>` + g(`translate(${D[0]} ${D[1]}) scale(${D[2]})`, `<g class="dial" role="slider" tabindex="0" aria-label="Tony’s birth year" aria-valuemin="1966" aria-valuemax="1973">` + c(0, 0, 94, NI) + cl('rim', c(0, 0, 84, Y, NI, 5) + Array.from({ length: 16 }, (_, i) => g(`rotate(${i * 22.5})`, rc(-2.5, -80, 5, i % 2 ? 9 : 15))).join('')) + c(0, 0, 60, PA, NI, 6) + p('M-14 -108H14L0 -78Z', R, NI, 5) + tx(0, -17, 'BORN', 18, { a: 'middle' }) + `<g class="yr"></g></g>`) + (slim ? shout(338, 446, 'TICK!', 23) : shout(530, 278, 'TICK!', 38)), '');
    root = stage.firstChild; root.setAttribute('role', 'group'); root.setAttribute('aria-label', 'Two panels. In 1970, Tony’s mother is pregnant with him. In 1983, a cake with 14 candles. A dial between them sets his birth year.'); root.L = L; root.slim = slim;
    const d = root.querySelector('.dial'); let a0 = null, acc = 0, moved = false; const ang = e => { const r = d.querySelector('.rim').getBoundingClientRect(); return Math.atan2(e.clientY - r.top - r.height / 2, e.clientX - r.left - r.width / 2) * 180 / Math.PI; };
    d.onpointerdown = e => { a0 = ang(e); acc = 0; moved = false; d.setPointerCapture(e.pointerId); }; d.onpointermove = e => { if (a0 === null) return; const t = ang(e); let k = t - a0; if (k > 180) k -= 360; if (k < -180) k += 360; a0 = t; acc += k; if (Math.abs(acc) > 30) { set((y ?? 1969) + Math.sign(acc)); acc = 0; moved = true; } };
    d.onpointerup = d.onpointercancel = () => a0 = null; d.onclick = () => { if (!moved) next(); moved = false; }; d.onkeydown = e => { const k = { ArrowRight: 1, ArrowUp: 1, ArrowLeft: -1, ArrowDown: -1 }[e.key]; if (k) { e.preventDefault(); set((y ?? 1969) + (y ? k : 0)); } }; paint();
  }
  function paint() {
    const { L, slim } = root, set0 = y === null, born = !set0 && y < 1970, age = 1983 - y, wrong = !set0 && y !== 1968 && y !== 1969, If = `If born in ${y}, he `, no = y > 1969 ? `is ${age} at most.` : `is at least ${age - 1}.`; sd = 5;
    root.querySelector('.pa').innerHTML = leaf(L, 0, HUE.tony, slim ? [230, 120] : [330, 250], g(slim ? 'translate(40 6) scale(.56)' : 'translate(40 12)', cl(born ? 'sq' : '', bump(born))) + shout(slim ? 330 : 452, slim ? 58 : 92, 1970, slim ? 34 : 50, 5, 'yy'), '1970, in Endgame', set0 ? 'Tony’s mother is pregnant with him.' : If + (born ? 'is already alive.' : 'is not born yet.'), born && RED);
    root.querySelector('.pb').innerHTML = leaf(L, 1, HUE.tony, slim ? [196, 430] : [800, 280], g(slim ? 'translate(196 536) scale(.66)' : 'translate(812 440)', cl(wrong ? 'sq' : '', cake(wrong ? age : 14))) + shout(slim ? 62 : 960, slim ? 366 : 92, 1983, slim ? 34 : 50, slim ? -5 : 5, 'yy'), '1983, in Iron Man 3', set0 ? 'Tony is 14 years old.' : If + (wrong ? no : 'can be 14.'), wrong && RED);
    root.querySelector('.yr').innerHTML = tx(0, 21, y ?? '19??', y ? 40 : 34, { a: 'middle', c: 'sound' }); root.querySelector('.rim').style.transform = `rotate(${turn * 45}deg)`;
    const t = set0 ? 'No year set' : `Born in ${y}: ${born ? 'he is already alive in 1970, which contradicts Endgame' : 'Endgame fits'}, and ${wrong ? `he ${no.slice(0, -1)} in 1983, which contradicts Iron Man 3` : 'Iron Man 3 fits'}.`, d = root.querySelector('.dial'); d.setAttribute('aria-valuenow', y ?? 1969); d.setAttribute('aria-valuetext', t); return t;
  }
  function set(k) { if (k < 1966 || k > 1973) return; turn += Math.sign(k - (y ?? k - 1)) || 1; y = k; say(paint(), 'Next year'); }
  const next = () => set(y === null ? 1969 : y === 1973 ? 1966 : y + 1);
  narrow.addEventListener('change', build); build(); return { next };
}

/* ---------- 2. The Tesseract ---------- */
const cube = s => g(`scale(${s})`, p('M-50 -28L4 -56L54 -26V34L2 64L-50 32Z', '#8fe0ff') + p('M2 2L54 -26V34L2 64Z', '#39b2ee') + p('M-50 -28L4 -56L54 -26L2 2Z', PA) + l('M-50 -28L4 -56L54 -26V34L2 64L-50 32ZM-50 -28L2 2L54 -26M2 2V64', 8 / s) + l('M-36 -4L-16 7M-36 12L-24 19', 5 / s, PA));
const shine = r => l(Array.from({ length: 9 }, (_, i) => { const t = (i * 22.5 - 180) * Math.PI / 180; return `M${f1(r * Math.cos(t))} ${f1(r * Math.sin(t))}L${f1(r * 1.22 * Math.cos(t))} ${f1(r * 1.22 * Math.sin(t))}`; }).join(''), 7, PA);
const claw = (s) => g(`scale(${s})`, l('M0 -900V-150', 9) + p('M-24 -156H24L34 -112H-34Z', Y, INK, 8 / s) + p('M-34 -114C-92 -92 -104 -30 -78 34L-56 48L-60 20C-74 -30 -62 -66 -20 -84ZM34 -114C92 -92 104 -30 78 34L56 48L60 20C74 -30 62 -66 20 -84Z', Y, INK, 8 / s));
/* the fish that was there first, facing left, about 30 x 24 around 0,0 */
const fish = () => p('M7 0L16 -8V10L7 3Z', O, INK, 2.4) + p('M-11 1C-8 -9 5 -9 10 1C5 12 -8 12 -11 1Z', O, INK, 2.4) + p('M-2 -7L3 -14L5 -5Z', O, INK, 2.2) + c(-4, -2, 5, '#fff', INK, 2) + c(-5.2, -2, 1.7) + e(-8.5, 5, 1.7, 2.3);
const crate = (x, y, w, h) => p(`M${x} ${y}H${x + w}V${y + h}H${x}Z`, '#b98645', NI, 7) + l(`M${x} ${y + h * .3}H${x + w}M${x} ${y + h * .7}H${x + w}`, 5, NI);
function tesseract(stage, _, say) {
  mini(stage, g('translate(280 190)', cube(2)) + p('M60 330H500V376H60Z', '#b98645', INK, 14), g('translate(280 270)', cube(1.7) + claw(1.7)));
  return still(stage, 'The same glowing cube twice. Before 1942, it is on SHIELD’s shelf. In 1945 or later, a claw lifts it from the sea floor.', PAIR.map(L => [L.w, L.h]), slim => {
    const L = PAIR[+slim], k = slim ? .5 : 1, put = (x, y, s) => g(`translate(${x} ${y}) scale(${k})`, s);
    const shelf = put(slim ? 60 : 0, slim ? 4 : 0, g('translate(268 190)', shine(150) + cube(1.75)) + rc(-140, 304, 720, 30, '#7d8aa0', NI, 8) + rc(-140, 20, 60, 440, '#54607a') + p('M42 -20V480M488 -20V480', 'none', NI, 26) + p('M42 -20V480M488 -20V480', 'none', '#7d8aa0', 12) + crate(78, 356, 130, 130) + crate(230, 384, 170, 100) + crate(-110, 214, 118, 90)) + '';
    const tag = g(slim ? 'translate(238 136) scale(.6)' : 'translate(338 244)', l('M-30 -34C-20 -20 -8 -12 0 0', 4) + p('M-14 0L4 -22H128V44H4Z', PA, NI, 6) + c(4, 0, 5, NI) + tx(18, 2, 'Property of', 18) + tx(18, 32, 'SHIELD', 25, { c: 'sound' }));
    const sx = slim ? 170 : 742, sy = slim ? 470 : 316, sea = p(slim ? 'M-9 530C90 508 150 540 240 522C300 510 350 532 400 520V640H-9Z' : 'M500 410C600 376 680 424 800 398C900 376 980 412 1060 392V560H500Z', '#d9b25a', NI, slim ? 5 : 8) +
      l(slim ? 'M30 548C22 520 38 506 28 478M46 548C52 526 42 516 50 496' : 'M592 440C576 386 606 356 588 306M622 440C634 396 612 376 628 336', slim ? 6 : 11, NI) + l(slim ? 'M30 548C22 520 38 506 28 478M46 548C52 526 42 516 50 496' : 'M592 440C576 386 606 356 588 306M622 440C634 396 612 376 628 336', slim ? 2.6 : 5, '#5fc08a') +
      cl('drop', g(`translate(${sx} ${sy})`, cube(1.6 * k) + claw(1.6 * k))) + g(`translate(${slim ? 304 : 946} ${slim ? 472 : 330}) scale(${slim ? 2.1 : 3.9})`, fish()) + l(slim ? 'M272 440L266 424M286 432L286 414' : 'M916 256L908 222M946 252L952 218', slim ? 4 : 7, WHITE) +
      cl('bubs', [[0, 0, 9], [18, -36, 6], [-4, -70, 12]].map(([x, y, r]) => c((slim ? 340 : 1000) + x * k * 1.2, (slim ? 430 : 240) + y * k, r * k * 1.3, 'none', WHITE, slim ? 2.5 : 4)).join(''));
    return leaf(L, 0, HUE.cube, slim ? [194, 100] : [268, 190], shelf + tag, 'Before 1942, says SHIELD’s chief in Endgame', slim ? 'SHIELD has the cube on its shelf.' : 'SHIELD has the cube on its shelf.') +
      leaf(L, 1, HUE.cube, [sx, sy], sea, '1945 or later, in The First Avenger', slim ? 'Howard Stark finds it in the sea.' : 'Howard Stark finds the cube in the sea.') + (slim ? shout(80, 384, 'CLONK!', 30) : shout(908, 128, 'CLONK!', 50, 6));
  }, say);
}

/* ---------- 3. The last call ---------- */
/* a jet's cockpit from the pilot's seat, 520 x 466: a windscreen, a dashboard, a control wheel. bad: rough sky and a warning light */
function cockpit(bad) {
  const glass = 'M36 330L84 40C200 14 320 14 436 40L484 330Z', cloud = (x, y, k, f) => g(`translate(${x} ${y}) scale(${k})`, p('M-70 20C-96 20 -96 -14 -66 -14C-62 -44 -16 -48 -6 -24C14 -44 52 -30 48 -4C78 -8 80 20 58 20Z', f, NI, 5));
  const sky = bad ? rc(0, 0, 520, 340, '#2b3140') + cloud(110, 296, 1.1, '#59627a') + cloud(420, 286, 1.2, '#59627a') + cloud(270, 306, 1, '#7a849c') + p('M426 213L392 270H416L396 326L450 258H424L450 213Z', Y, NI, 5) : rc(0, 0, 520, 340, '#5fb6e8') + c(420, 268, 34, Y, NI, 5) + cloud(118, 300, 1.05, WHITE) + cloud(318, 306, .9, WHITE);
  return rc(-60, -40, 660, 560, '#10332d') + clip(glass, sky) + p(glass, 'none', NI, 26) + p(glass, 'none', '#7d8aa0', 11) + p('M-60 322C120 292 400 292 580 322V520H-60Z', '#3a4456', NI, 8) +
    /* radio, dials, lamp */ rc(214, 324, 92, 44, NI) + l('M228 336H292M228 346H292M228 356H292', 4, '#7d8aa0') + [[44, 372], [102, 366]].map(([x, y], i) => c(x, y, 25, PA, NI, 6) + l(`M${x} ${y}L${x + (bad ? 15 : -9) * (i ? -1 : 1)} ${y - 15}`, 5, R) + c(x, y, 4)).join('') + c(330, 372, 21, bad ? R : '#54c06e', NI, 6) + (bad ? tx(330, 385, '!', 34, { c: 'sound', a: 'middle', f: '#fff' }) : l('M320 373L328 381L341 363', 7, '#fff')) + [[422, 350], [450, 354], [422, 376], [450, 380]].map(([x, y], i) => c(x, y, 9, i % 3 ? B : Y, NI, 4)).join('') +
    /* the wheel */ p('M242 392H278V520H242Z', '#59627a', NI, 7) + l('M150 376C146 440 180 456 214 446H306C340 456 374 440 370 376', 34, NI) + l('M150 376C146 440 180 456 214 446H306C340 456 374 440 370 376', 20, '#59627a');
}
/* what the radio says: a jagged balloon around 0,0 */
const radio = (w, h, lines, z) => { sd = 23; const P = []; const n = 34; for (let i = 0; i < n; i++) { const t = i / n * 2 * Math.PI, k = i % 2 ? .9 : 1.07 + rnd() * .05, q0 = u => Math.sign(u) * Math.abs(u) ** .55; P.push([w * k * q0(Math.cos(t)), h * k * q0(Math.sin(t))]); }
  return p(`M${-w * .1} ${h * .8}L0 ${h * 1.62}L${w * .1} ${h * .8}Z`, PA, NI, 6) + p(pg(P), PA, NI, 6) + p(`M${-w * .085} ${h * .7}L0 ${h * 1.5}L${w * .085} ${h * .7}Z`, PA) + lines.map((t, i) => tx(0, (i - (lines.length - 1) / 2) * z * 1.2 + z * .36, t, z, { a: 'middle' })).join(''); };
function lastCall(stage, _, say) {
  mini(stage, g('translate(180 30) scale(7)', phone(0, 1, Y)), g('translate(180 30) scale(7)', phone(0, 1, '#39b2ee')));
  return still(stage, 'Two cockpits hear the same call. In Age of Ultron, the radio says “We did it. The job is finished.” In Ragnarok, it says “We don’t know where Ultron’s headed”.', PAIR.map(L => [L.w, L.h]), slim => {
    const L = PAIR[+slim], say1 = ['“We did it.', 'The job is finished.”'], say2 = ['“We don’t know', 'where Ultron’s', 'headed ...”'], T = [[slim ? 'translate(36 2) scale(.61)' : 'translate(4 8)', slim ? [195, 86] : [264, 152], say1, 'Age of Ultron shows the call', 'Ultron is beaten.'], [slim ? 'translate(36 312) scale(.61)' : 'translate(530 8)', slim ? [195, 396] : [790, 152], say2, 'Ragnarok shows the same call', 'Ultron is still at large.']];
    return T.map(([t, [x, y], q0, a, b], i) => leaf(L, i, HUE.call, [x, y], g(t, cockpit(i)) + g(`translate(${x} ${y})`, cl('say2 s' + i, slim ? radio(134, 58, q0, 21) : radio(196, 92, q0, 33))), a, b)).join('') + (slim ? shout(80, 190, 'KRRK!', 24) + shout(80, 500, 'KRRK!', 24) : shout(92, 322, 'KRRK!', 38) + shout(616, 322, 'KRRK!', 38));
  }, say);
}

/* ---------- 4. (page order: last) The old Steve ---------- */
/* an old man on a bench, from behind; the seat's feet stand on 0,0 */
const JK = '#2c5fa8';
const bench = () => p('M-158 -96L-170 0H-148L-136 -96ZM158 -96L170 0H148L136 -96Z') +
  p('M-84 -40C-96 -110 -98 -176 -58 -202C-34 -216 34 -216 58 -202C98 -176 96 -110 84 -40Z', JK) + p('M22 -212C40 -210 50 -207 58 -202C98 -176 96 -110 84 -40H40C54 -100 52 -160 22 -212Z', '#1f4580') + p('M-84 -40C-96 -110 -98 -176 -58 -202C-34 -216 34 -216 58 -202C98 -176 96 -110 84 -40Z', 'none', INK, 8) + l('M-62 -160C-70 -130 -70 -110 -66 -92M62 -160C70 -130 70 -110 66 -92', 5) +
  /* collar, neck, ears, combed white hair */ p('M-22 -236H22V-204H-22Z', SK, INK, 6) + p('M-40 -208C-34 -226 34 -226 40 -208C24 -196 -24 -196 -40 -208Z', '#1f4580', INK, 6) + p('M-42 -272C-58 -280 -58 -248 -40 -250ZM42 -272C58 -280 58 -248 40 -250Z', SK, INK, 6) + p('M-42 -262C-48 -306 -26 -326 0 -326C26 -326 48 -306 42 -262C40 -240 28 -228 0 -228C-28 -228 -40 -240 -42 -262Z', PA, INK, 8) + l('M-22 -306C-26 -286 -24 -264 -16 -248M2 -312C-2 -290 0 -266 4 -246M24 -304C28 -286 26 -266 20 -250', 5) +
  [-138, -98, -58].map(y => p(`M-204 ${y}H204V${y + 26}H-204Z`, '#b5652a', INK, 7)).join('') + l('M-150 -138V-30M150 -138V-30', 9);
const ANS = [['The same Steve, much later', 'He escapes Battleworld and grows old.'], ['Another Steve, who stayed with Peggy', 'Nobody ever erased him from time.'], ['Another Steve, who fled', 'He grew old in a different universe.'], ['Not Steve at all', 'An impostor gave Sam the shield.']];
function oldSteve(stage, _, say) {
  mini(stage, g('translate(280 420) scale(1.24)', bench()), g('translate(280 420) scale(1.24)', p('M-84 -40C-96 -110 -98 -176 -58 -202C-34 -216 34 -216 58 -202C98 -176 96 -110 84 -40ZM-42 -262C-48 -306 -26 -326 0 -326C26 -326 48 -306 42 -262C40 -240 28 -228 0 -228C-28 -228 -40 -240 -42 -262Z', 'none', INK, 11, 'stroke-dasharray="24 22"')));
  return still(stage, 'An old man on a bench, from behind, and the four answers that still fit: ' + ANS.map(a => a.join('. ')).join(' ') , [[1056, 550], [390, 690]], slim => {
    const L = slim ? { ...PAIR[1], q: [[[8, 8], [382, 8], [382, 304], [8, 304]]] } : { ...PAIR[0], q: [[[10, 10], [520, 10], [490, 540], [10, 540]]] }, bx = slim ? 195 : 254, by = slim ? 226 : 424, k = slim ? .6 : 1.06, hz = slim ? 150 : 270;
    const lake = c(bx, hz, slim ? 96 : 176, '#ff9a4a', NI, slim ? 4 : 6) + rc(-20, hz, 600, 400, '#3d0a22') + l(slim ? 'M20 172H96M280 166H360M34 196H70M300 200H344' : 'M36 304H124M392 298H470M20 344H84M412 348H486', slim ? 4 : 7, '#ff9a4a') + rc(-20, slim ? 214 : 402, 600, 200, '#1d3a2a', NI, slim ? 4 : 7);
    const y0 = slim ? 346 : 66, h = slim ? 76 : 110, gap = slim ? 10 : 11.3, z = slim ? 17 : 23, nx = slim ? 8 : 532, nw = slim ? 52 : 86;
    const list = ANS.map(([t, u], i) => { const y = y0 + i * (h + gap), off = slim ? 0 : -(y - 10) * .0566 + 8, a = nx + off, b = a + nw, tl = a - (slim ? 0 : h * .0566); return cl('sh h' + i, p(`M${a} ${y}H${b}L${b - 6} ${y + h}H${tl}Z`, HUE.steve[1]) + tx((a + b) / 2 - 4, y + h / 2 + (slim ? 13 : 19), i + 1, slim ? 36 : 54, { c: 'sound', a: 'middle', f: '#ffb27a' })) + tx(b + (slim ? 10 : 18), y + h / 2 - (slim ? 5 : 6), t, z, { f: WHITE, c: 'let nb' }) + tx(b + (slim ? 10 : 18), y + h / 2 + z * (slim ? .98 : 1.05), u, z * (slim ? .82 : .8), { f: '#b9b7cc', c: 'let nb' }); }).join('');
    return leaf(L, 0, HUE.steve, [bx, hz], lake + g(`translate(${bx} ${by}) scale(${k})`, bench()), 'At the end of Endgame', 'An old man gives Sam the shield.') + tx(slim ? 10 : 540, slim ? 333 : 44, 'Four answers still fit. Who is he?', slim ? 19 : 26, { f: '#ffb27a', c: 'let nb' }) + list + (slim ? shout(70, 66, 'CREAK!', 28) : shout(112, 92, 'CREAK!', 44));
  }, say);
}
/* ---------- the drawings on the tiles, 72 x 56, free-standing, in the comic's inks ---------- */
const candle = (x, y, r, f) => g(`translate(${x} ${y}) rotate(${r})`, p('M-2 0V-15H2V0Z', f, INK, 1.8) + p('M0 -26C5 -20 4 -16 0 -16C-4 -16 -5 -20 0 -26Z', O, INK, 1.8));
/* a telephone receiver on its curly cord, its two cups facing right */
const phone = (x, m, f) => g(`translate(${x} 0) scale(${m} 1)`, l('M7 41C1 44 9 47 4 49C0 52 9 52 6 55', 2.2) + p('M16 4C3 7 1 17 1 25C1 33 3 43 16 46L21 44L19 33L12 32C10 28 10 22 12 18L19 17L21 6Z', f, INK, 2.6) + p('M17 3L23 4L21 18L16 18ZM16 32L21 32L23 46L17 47Z', INK, INK, 1.6));
const tiles = [
  /* a cake with far too many candles */
  [[15, 33, -34, B], [18, 30, -26, Y], [24, 28, -17, PA], [30, 27, -9, B], [36, 27, 0, Y], [42, 27, 9, PA], [48, 28, 17, B], [54, 30, 26, Y], [57, 33, 34, PA]].map(a => candle(...a)).join('') +
    p('M12 34C12 24 60 24 60 34V51H12Z', PA, INK, 2.6) + p('M12 34C12 24 60 24 60 34V39C56 45 52 38 48 40C44 47 40 41 36 41C32 41 29 47 25 41C21 38 17 45 12 39Z', R, INK, 2.6) + p('M5 51H67V54.5H5Z', INK),
  /* a blue cube, and the fish that found it */
  p('M4 20L22 10L40 19V41L22 51L4 41Z', '#8fe0ff') + p('M22 29L40 19V41L22 51Z', '#39b2ee') + p('M4 20L22 10L40 19L22 29Z', '#fff') + l('M4 20L22 10L40 19V41L22 51L4 41ZM4 20L22 29L40 19M22 29V51', 2.6) +
    g('translate(55 31)', fish()) + l('M46 19L43 13M52 16V9', 2.4),
  /* two phones shouting at each other */
  phone(0, 1, Y) + phone(72, -1, '#39b2ee') + p('M36 11L39 19L46 14L43 23L50 26L43 29L46 38L39 33L36 41L33 33L26 38L29 29L22 26L29 23L26 14L33 19Z', R, INK, 2.4),
  /* the rat, peeking over the switch */
  [[20, -14], [52, 14]].map(([x, r]) => g(`translate(${x} 15) rotate(${r})`, e(0, 0, 10, 13) + e(0, 0, 7.6, 10.6, 0, FUR) + e(0, 1.5, 4.4, 7.4, 0, EAR))).join('') + p('M17 44C14 22 24 13 31 12L33 8L36 11L40 8L41 12C48 13 58 22 55 44Z', FUR, INK, 2.6) +
    [28, 44].map(x => c(x, 28, 6, '#fff', INK, 2.2) + c(x + 1.4, 30, 2.1) + p(`M${x - 6.6} 28C${x - 6} 19 ${x + 6} 19 ${x + 6.6} 28Z`, FUR2, INK, 2)).join('') + e(36, 37, 4, 3, 0, PAW) + l('M26 37L14 34M46 37L58 34', 1.6) +
    p('M17 48V44C17 38 55 38 55 44V48Z', Y, INK, 2.6) + p('M8 48H64V55H8Z', '#4b3ec0', INK, 2.6) + [20, 52].map(x => p(`M${x - 6} 45V40C${x - 6} 36 ${x + 6} 36 ${x + 6} 40V45Z`, PAW, INK, 2.2) + l(`M${x - 2} 45V41M${x + 2} 45V41`, 1.6)).join(''),
  /* an empty bench, and a round shadow with nothing to cast it */
  e(52, 49, 17, 5.5, 0, '#8a93a6') + p('M8 12V52H12V12ZM48 12V52H52V12Z', INK, INK, 1.5) + [9, 19].map(y => p(`M3 ${y}H57V${y + 7}H3Z`, O, INK, 2.4)).join('') + p('M1 31H59L62 38H-1Z', O, INK, 2.4)];
return { tiles, tony: birthday, cube: tesseract, call: lastCall, rat: ratScene, steve: oldSteve };
})();
