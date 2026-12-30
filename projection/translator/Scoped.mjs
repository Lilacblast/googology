// Preorder of a forest of calls. The three names are the enclosing call,
// an accessible parameter and the owner of that parameter. -1 denotes no name.
function addWeight(x,y) {
    if (typeof x === 'number' && typeof y === 'number' && Number.isSafeInteger(x+y)) return x+y;
    return BigInt(x)+BigInt(y);
}

function put(a, p, q, r) {
    const i = a.length;
    const level = (x, j) => x < 0 ? 0 : a[x].level[j] + 1;
    const node = {p, q, r, level: [level(p, 0), level(q, 1), level(r, 2)]};
    node.middle = addWeight(1 + node.level[2], q < 0 ? 0 : a[q].middle);
    node.weight = addWeight(node.middle, p < 0 ? 0 : a[p].weight);
    a.push(node);
    return i;
}
const none = -1;
const access = (a, top, name, j, field) => {
    if (name === 0) return none;
    let i = top;
    while (i >= 0 && a[i].level[j] + 1 > name) i = a[i][field];
    if (i < 0 || a[i].level[j] + 1 !== name)
        throw new SyntaxError('Name out of scope at call ' + (a.length + 1) + ', ' + field + '=' + name);
    return i;
};
function call(a, p, b, c) {
    const q = access(a, p, b, 1, 'q');
    const r = access(a, q, c, 2, 'r');
    return put(a, p, q, r);
}

export function parse(s) {
    const m = s.replace(/\s/g, '');
    if (m === '0') return [];
    const re = /P\[(\d+),(\d+)\]\(/y;
    const a = [];
    let i = 0, p = none, expect = true;
    while (i < m.length) {
        if (expect) {
            re.lastIndex = i;
            const token = re.exec(m);
            if (!token) throw new SyntaxError('Expected P[b,c]( at ' + i);
            p = call(a, p, Number(token[1]), Number(token[2]));
            i = re.lastIndex;
            if (m[i] === '0') {
                i++;
                if (m[i] !== ')') throw new SyntaxError('Expected ) after 0 at ' + i);
                expect = false;
            }
        } else if (m[i] === ')' && p >= 0) {
            p = a[p].p;
            i++;
        } else if (m[i] === '+') {
            i++;
            expect = true;
        } else throw new SyntaxError('Expected + or ) at ' + i);
    }
    if (p !== none || expect) throw new SyntaxError('Incomplete expression at ' + i);
    return a;
}

export function print(a) {
    if (!a.length) return '0';
    let s = '';
    for (let i = 0; i < a.length; i++) {
        const [d, b, c] = a[i].level;
        const next = a[i + 1]?.level[0] ?? 0;
        s += 'P[' + b + ',' + c + '](';
        if (next <= d) {
            s += '0' + ')'.repeat(1 + d - next);
            if (i + 1 < a.length) s += '+';
        }
    }
    return s;
}

export function decode(columns) {
    const a = [], stack = [];
    for (const col of columns) {
        const [d = 0, b = 0, c = 0] = col;
        if (col.slice(3).some(v => v !== 0) ||
            ![d,b,c].every(v => Number.isSafeInteger(v) && v >= 0) || d > stack.length)
            throw new SyntaxError('Invalid column ' + (a.length + 1));
        const p = d ? stack[d - 1] : none;
        stack.length = d;
        stack.push(call(a, p, b, c));
    }
    return a;
}
export function encode(a) {
    return a.map(x => [...x.level]);
}
const cmp = (x, y) => x.level[0] - y.level[0] || x.level[1] - y.level[1] || x.level[2] - y.level[2];
export function compare(a, b) {
    for (let i = 0; i < Math.min(a.length, b.length); i++) {
        const v = cmp(a[i], b[i]);
        if (v) return v;
    }
    return a.length - b.length;
}

function index(n) {
    if (!Number.isSafeInteger(n) || n < 0) throw new RangeError('Expected a natural number, got ' + n);
}
export function diagonal(n) {
    index(n);
    const a = [];
    for (let i = 0; i <= n; i++) put(a, i - 1, i - 1, i - 1);
    return a;
}
export function isLimit(a) {
    return a.length > 0 && a.at(-1).p !== none;
}
function cut(x) {
    return x.r >= 0 ? x.r : x.q >= 0 ? x.q : x.p;
}

// Remove the last leaf. A fresh copy rebinds the root at the previous hole.
// Only names inside the template change. Captured external names stay fixed.
function unfold(a, n, stop = Infinity) {
    const leaf = a.pop();
    if (!leaf) return;
    const h = cut(leaf);
    if (h < 0) return;
    const end = a.length, width = end - h, start = a[h];
    let delta = 0;
    for (let k = 0; k < n && a.length < stop; k++) {
        const p = leaf.q < 0 ? start.p : leaf.p + delta;
        const q = leaf.r < 0 ? start.q : leaf.q + delta;
        put(a, p, q, start.r);
        delta += width;
        const shift = x => x < h ? x : x + delta;
        for (let j = h + 1; j < end && a.length < stop; j++) {
            const t = a[j];
            put(a, shift(t.p), shift(t.q), shift(t.r));
        }
    }
}
export function FS(a, n) {
    index(n);
    const out = a.slice();
    unfold(out, n);
    return out;
}

// The moving upper bound is needed only through the last letter of the goal.
// Strict column decrease makes the inner loop finite, even off the admitted set.
function scan(length, relation, visit, target) {
    if (!length) return {ok:true, tree:[]};
    const a = diagonal(length - 1);
    let j = 0;
    while (j < length) {
        const order = j === a.length ? -1 : relation(a[j], j);
        if (order < 0) return {ok:false, column:j+1, bound:a[j]?.level};
        if (order === 0) {
            j++;
            continue;
        }
        a.length = j + 1;
        // Lowering r leaves the first two entries unchanged. Lowering q
        // also leaves the depth unchanged. Skip such pivots only when
        // they cannot match and the caller does not need their history.
        if (target && !visit) {
            const x = a[j], goal = target[j].level;
            if (x.q >= 0 && x.level[0] > goal[0]) {
                a.pop();
                put(a, x.p, none, none);
            } else if (x.r >= 0 && x.level[1] > goal[1]) {
                a.pop();
                put(a, x.p, x.q, none);
            }
        }
        const root = cut(a[j]);
        const copies = root < 0 ? 0 : Math.ceil((length - j) / (j - root));
        if (visit) visit(j, root, copies, a[j]);
        // Defer copying the body until the exposed root can match.
        if (root >= 0) {
            const x = a[j], h = a[root];
            a.pop();
            put(a, x.q < 0 ? h.p : x.p, x.r < 0 ? h.q : x.q, h.r);
            if (relation(a[j], j) !== 0 || j+1 === length) continue;
            a[j] = x;
        }
        unfold(a, copies, length);
    }
    return {ok:true, tree:a};
}
export function recognize(t, visit) {
    return scan(t.length, (x,j)=>cmp(x,t[j]), visit, t);
}
export function check(t) {
    const events = [];
    const result = recognize(t, (i,h,n)=>events.push([i,h,n]));
    if (result.ok) return {ok:true,events};
    return {...result,goal:t[result.column-1].level,events};
}
export function fromWeights(w) {
    for (const n of w) {
        if (typeof n === 'bigint' && n > 0n) continue;
        index(n);
        if (n === 0) throw new SyntaxError('Weights start at one');
    }
    const result=scan(w.length, (x,i)=>x.weight<w[i] ? -1 : x.weight>w[i] ? 1 : 0);
    if (!result.ok) throw new SyntaxError('Unattainable weight at position ' + result.column);
    return result.tree;
}

// Longest allowed continuation in the lexicographic order at a fixed length.
export function extend(t, n=1) {
    index(n);
    if (!t.length || t.some((x,i) => i && x.p<0))
        throw new SyntaxError('Extension requires one principal term');
    const r=scan(t.length+n,(x,i)=>i<t.length ? cmp(x,t[i]) : 0);
    if (!r.ok) throw new SyntaxError('Extension from a nonstandard term');
    return r.tree;
}
export function ceiling(t) {
    if (!t.length || t.some((x,i) => i && x.p<0))
        throw new SyntaxError('Ceiling requires one principal term');
    let last;
    const r=scan(t.length,(x,i)=>cmp(x,t[i]),(i,h,m,x)=>{last=[i,x];});
    if (!r.ok) throw new SyntaxError('Ceiling of a nonstandard term');
    return last ? [...t.slice(0,last[0]),last[1]] : null; // null denotes T.
}

// Every strict pivot visited during recognition is one possible ceiling.
// Reverse traversal skips maximal letters with no larger sibling.
export function jump(t, n=1) {
    index(n);
    if (!t.length || t.some((x,i) => i && x.p<0))
        throw new SyntaxError('Jump requires one principal term');
    const path = [];
    const result=scan(t.length, (x,j)=>cmp(x,t[j]), (i,h,m,x)=>path.push([i,x]));
    if (!result.ok) throw new SyntaxError('Jump from a nonstandard term');
    if (n>path.length) throw new RangeError('Jump reaches or exceeds the external boundary');
    if (!n) return t.slice();
    const [i,x] = path[path.length-n];
    return [...t.slice(0,i),x];
}

// Ordered sum at the closed sort. The last component lower than the new
// leading principal term and everything after it are absorbed.
export function add(a, b) {
    if (!a.length || !b.length) return [...a, ...b];
    const end = b.findIndex((t,i) => i && t.p < 0);
    const head = end < 0 ? b : b.slice(0, end);
    let keep = a.length;
    while (keep) {
        let last = keep - 1;
        while (a[last].p >= 0) last--;
        if (compare(a.slice(last, keep), head) >= 0) break;
        keep = last;
    }
    const out = a.slice(0, keep);
    const shift = x => x === none ? none : x + keep;
    for (const node of b) put(out, shift(node.p), shift(node.q), shift(node.r));
    return out;
}

export function nextExponent(a) {
    if (!a.length || a.some((t, i) => i && t.p < 0))
        throw new TypeError('Expected one closed principal call');
    const out = a.slice();
    put(out, 0, none, none);
    return out;
}
