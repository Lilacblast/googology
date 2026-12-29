import * as O from "../src/Ordinal.mjs";
import { print } from "../src/Formula.mjs";
const edge = O.boundary(O.alpha, 1);
const inaccessible = O.indexed("I");
const square = O.times(inaccessible, inaccessible);
const powerD = O.power(edge, edge);
// A completed chain reaches the fixed point of the corresponding enumeration.
const critical = [
    { name: "MFP", place: powerD },
    { name: "IFP", place: edge }
];
for (const rec of critical) {
    rec.gap = O.project(O.alpha, O.times(edge, O.times(rec.place, edge)));
    rec.increment = O.times(rec.place, rec.gap);
}
const mahlo = O.indexed("M");
const atMahlo = O.power(edge, mahlo);
const closedMahlo = O.project(O.alpha, O.power(edge, O.alpha));

function at(v) {
    if (O.same(v, atMahlo)) return closedMahlo;
    if (O.isZero(v)) return O.one;
    if (O.compare(v, inaccessible) < 0) return O.point(1, v);
    if (O.compare(v, square) < 0) return O.project(inaccessible, v);
    if (O.compare(v, edge) < 0) return O.point(1, v);
    for (const rec of critical) {
        if (O.compare(v, rec.increment) < 0) continue;
        const { quotient, rest } = O.divide(v, rec.increment);
        if (O.compare(quotient, rec.gap) < 0) {
            v = O.add(O.times(rec.place, O.indexed(rec.name, quotient)), rest);
            break;
        }
    }
    return O.project(O.alpha, O.times(edge, v));
}
const location = (v) => {
    const x = at(v);
    return O.isZero(v) ? v : x.kind === "point" && x.level === 1 ? x.index : x;
};
const bound = (v) => O.point(1, O.successor(location(v)));

function split(t, threshold) {
    const a = O.terms(t);
    let i = 0;
    while (i < a.length && O.compare(a[i], threshold) >= 0) i++;
    if (!i) return [O.zero, t];
    if (i === a.length) return [t, O.zero];
    return [O.join(a.slice(0, i)), O.join(a.slice(i))];
}

// Resolve the next marker or the visible ancestor with the same second-row parent.
function structure(tree) {
    const nodes = [];
    for (const { level: [d, b, z], p, q } of tree) {
        const x = { d, b, z, p: nodes[p], q: nodes[q], i: nodes.length, kids: [] };
        nodes.push(x);
        x.p?.kids.push(x);
    }
    for (const x of nodes) {
        const next = nodes[x.i + 1];
        if (x.z || !x.b || !next) continue;
        if (next.q === x.q && next.p === x.q && next.z) x.up = next;
        else if (next.d > x.q.d + 1) {
            let y = x;
            while (y.p !== x.q) y = y.p;
            if (y.z && y.q === x.q) {
                x.up = y;
                let t = x;
                while (t.p !== y) t = t.p;
                if (t.z) x.chain = true;
            }
        }
        if (x.up && !x.chain) x.up.used = true;
    }
    for (const x of nodes) {
        let y = x.kids.at(-1), prev = nodes[x.i - 1];
        if (prev?.chain && prev.up === x.p && !x.b && !y) x.skip = true;
        if (x.used && (!y || y.z || y.skip || !y.b && !y.kids.length && nodes[y.i - 1].chain && nodes[y.i - 1].up === x)) x.skip = true;
    }
    return nodes;
}

export function lowForward(tree) {
    const nodes = structure(tree);
    // On re-entry, evaluate the prefix through its first returning leaf only.
    function marker(x, end) {
        if (!end && x.step) return x.step;
        if (end) {
            let y = end;
            for (let t = end; t && t !== x; t = t.p) if (!t.z) y = t;
            end = y;
            if (y.stop) return y.stop;
        }
        function decorate(y) {
            if (y === end) return edge;
            if (!y.z) return value(y, end).x;
            const s2 = O.add(...y.kids.filter((k) => !end || k.i <= end.i).map(decorate));
            return O.omegaPower(O.add(edge, s2));
        }
        let terms = [];
        for (const digit of x.kids) if (digit.z && (!end || digit.i <= end.i)) {
            terms.push(O.omegaPower(O.add(...digit.kids.filter((j) => !end || j.i <= end.i).map(decorate))));
        }
        let s = O.add(...terms);
        if (O.compare(s, edge) < 0) s = O.add(O.one, s);
        else if (!end) {
            let last = x.kids.findLast((t) => t.z && t.kids.length);
            if (last) {
                while (last.z && last.kids.length) last = last.kids.at(-1);
            }
            if ((!last || last.z) && O.compare(split(s, edge)[1], O.omega) < 0) s = O.successor(s);
        }
        const delta = O.omegaPower(s);
        if (!end) x.step = delta;
        else end.stop = delta;
        return delta;
    }
    function index(x) {
        if (!x?.b) return O.zero;
        if (x.v) return x.v;
        const v = index(x.q);
        const d = x.z ? marker(x) : x.up ? marker(x.up, x.chain ? x : void 0) : O.one;
        return x.v = O.add(v, d);
    }
    function value(x, end) {
        if (x.val && !end) return x.val;
        const v = index(x), s = bound(v);
        let a = O.zero;
        for (const k of x.kids) if (!k.skip && !(k.z && x.z) && (!end || k.i <= end.i)) {
            const y = value(k, end);
            if (O.compare(y.x, at(v)) > 0 && O.compare(y.a, a) > 0) {
                const [h, l] = split(y.a, y.s);
                a = O.isZero(l) ? h : O.add(h, y.x);
            } else a = O.add(a, y.x);
        }
        const r = { a, s, v, x: O.project(s, a) };
        if (!end) x.val = r;
        return r;
    }
    let result = O.add(...nodes.filter((x) => !x.p).map((x) => value(x).x));
    return result;
}

function removeFixed(v) {
    for (const record of critical) {
        const unit = O.indexed(record.name);
        const block = O.times(record.place, unit);
        if (O.compare(v, block) < 0) continue;
        const split2 = O.divide(v, record.place);
        const h = O.terms(split2.quotient);
        const f = h[0];
        if (f?.name === record.name) return O.add(O.times(record.increment, f.index), O.times(record.place, O.join(h.slice(1))), split2.rest);
    }
    return v;
}

// Restore the summands hidden by the Ω, I and M enumerations.
function address(index) {
    if (O.compare(index, O.indexed("OFP")) < 0) return index;
    const items = O.terms(index);
    if (!items.length) return index;
    const h = O.unit(items[0]);
    if (O.same(h, closedMahlo)) return O.add(atMahlo, O.join(items.slice(1)));
    if (h.kind === "indexed" && !h.parameters && O.isZero(h.order)) {
        const fac = critical.find((r) => r.name === h.name)?.increment ?? (h.name === "I" ? edge : h.name === "OFP" ? inaccessible : h.name === "M" ? powerD : null);
        if (fac) {
            const idx = O.terms(h.index), top = idx[0];
            if (top?.kind === "indexed" && O.same(O.indexed(h.name, top), top)) {
                return O.add(address(top), O.times(fac, O.join(idx.slice(1))), O.join(items.slice(1)));
            }
            return O.add(O.times(fac, h.index), O.join(items.slice(1)));
        }
    }
    if (h.kind === "projection" && O.same(h.subscript, O.alpha) && O.compare(h.argument, edge) >= 0) {
        const { quotient, rest } = O.divide(h.argument, edge);
        if (O.isZero(rest)) return O.add(removeFixed(quotient), O.join(items.slice(1)));
        if (O.same(rest, O.alpha) && !O.isZero(quotient)) return O.add(quotient, O.one, O.join(items.slice(1)));
    }
    return index;
}

function understand(x) {
    const k = O.baseOf(x);
    if (O.isOmega(k)) return { v: O.zero, body: O.log(x) };
    let v, body = O.difference(k, O.log(x));
    if (k.kind === "projection" && k.subscript.kind === "point" && k.subscript.level === 1) {
        v = address(O.predecessor(k.subscript.index));
        body = O.add(k.argument, body);
    } else if (k.kind === "point" && k.level === 1) v = address(k.index);
    else {
        v = address(k);
        if (O.same(k, v)) throw new RangeError("未能还原投影点 " + print(k) + " 的下标");
    }
    return { v, body };
}

export function lowInverse(value) {
    const result = [], pending = [];
    function size(n) {
        if (n > BigInt(4294967295 - result.length)) throw new RangeError("还原后的列数超过 JavaScript 数组长度上限");
        return n;
    }
    function emit(p, q, z, v, step) {
        const o = { p, q, z, v, step, d: p ? p.d + 1 : 0, b: q ? q.b + 1 : 0 };
        result.push(o);
        return o;
    }
    function lower(a, x, cut) {
        if (O.isZero(x)) return;
        const xs = O.terms(x);
        let carried = O.zero;
        for (let i = 0; i < xs.length; i++) {
            let k = xs[i], n = size(O.coefficient(k)), t = O.unit(k);
            if (O.compare(t, edge) >= 0) {
                for (let j = 0n; j < n; j++) {
                    lower(emit(a, a.q, 1, a.v, a.step), O.difference(edge, O.log(t)), (y) => cut(O.add(carried, O.omegaPower(O.add(edge, y)))));
                    carried = O.add(carried, t);
                }
            } else {
                const { v, body } = understand(t);
                for (let j = 0n; j < n; j++) {
                    write(a, v, body, true, cut(O.add(carried, edge)));
                    carried = O.add(carried, t);
                }
            }
        }
    }
    // An increment is ω^(1 + Σ ω^u). Each u is the forest under one digit.
    function digits(a) {
        let e = O.log(a.step);
        const [high, rest] = split(e, edge);
        if (!O.isZero(high) && !O.isZero(rest) && O.compare(rest, O.omega) < 0) {
            let tail = O.log(O.unit(O.terms(high).at(-1)));
            while (!O.isZero(tail) && O.compare(O.unit(O.terms(tail).at(-1)), edge) >= 0) {
                tail = O.difference(edge, O.log(O.unit(O.terms(tail).at(-1))));
            }
            if (O.isZero(tail)) e = O.predecessor(e);
        } else e = O.difference(O.one, e);
        let prefix = O.zero;
        for (let term of O.terms(e)) {
            const x = O.unit(term), n = size(O.coefficient(term));
            for (let i = 0n; i < n; i++) {
                lower(emit(a, a.q, 1, a.v, a.step), O.log(x), (y) => O.omegaPower(O.add(prefix, O.omegaPower(y))));
                prefix = O.add(prefix, x);
            }
        }
    }
    function pick(p, v, decorated = false) {
        if (O.isZero(v)) return { q: void 0, v, step: O.zero, z: 0 };
        if (!p) throw new RangeError("外层仍含未投影的下标 " + print(v));
        let q = p;
        if (decorated) {
            while (q && q.z) q = q.q;
        } else if (p.z) q = p.q;
        while (q && O.compare(q.v, v) >= 0) q = q.q;
        if (!q) throw new RangeError("下标 " + print(v) + " 没有可引用的父列");
        const delta = O.difference(q.v, v);
        let step = O.unit(O.terms(delta)[0]);
        if (!decorated && p.z && O.compare(v, p.v) >= 0) {
            step = p.step;
            q = p.q;
        }
        return { q, step, v: O.add(q.v, step), z: !O.isOne(step) && p === q ? 1 : 0 };
    }
    function write(p, v, body, decorated = false, cut) {
        const a = pick(p, v, decorated);
        const relay = !O.same(a.v, v);
        if (relay && !decorated) throw new RangeError("当前层只能还原到 " + print(a.v) + "，无法继续到 " + print(v));
        if (relay) {
            v = a.v;
            body = O.zero;
        }
        const o = emit(p, a.q, a.z, v, a.step);
        o.cut = cut;
        o.relay = relay;
        if (o.z) {
            digits(o);
            o.hasBody = !O.isZero(body);
        } else if (!O.isZero(v) && !O.isOne(a.step)) pending.push([o, result.length]);
        list(o, body);
    }
    // Restoring a smaller address can require reusing a higher prefix.
    function list(parent, body, from = 0) {
        if (O.isZero(body)) return;
        const base = result.length;
        const xs = O.terms(body);
        for (let i = from; i < xs.length; i++) {
            const t = O.unit(xs[i]), n = size(O.coefficient(xs[i]));
            let { v, body: inner } = understand(t);
            let top = O.baseOf(t);
            if (parent && O.compare(parent.v, inaccessible) >= 0 && O.compare(top, at(parent.v)) > 0) {
                if (top.level === 1 && O.compare(top.index, location(parent.v)) > 0) {
                    v = O.add(parent.v, O.difference(location(parent.v), top.index));
                } else if (top.kind === "indexed" && top.name === "I" && O.compare(top.index, location(parent.v)) > 0) {
                    v = O.add(parent.v, O.times(edge, O.difference(location(parent.v), top.index)));
                }
                if (top.kind === "indexed" && top.name === "I" && O.same(v, O.add(parent.v, edge))) v = O.add(parent.v, top);
            }
            if (parent && O.compare(parent.v, edge) >= 0 && O.compare(v, parent.v) < 0 && O.compare(at(v), at(parent.v)) > 0) {
                v = O.add(parent.v, v);
            }
            const a = pick(parent, v);
            if (O.compare(a.v, v) < 0) {
                const [h, rest] = split(body, bound(a.v)), first = O.terms(rest)[0];
                if (O.isZero(h)) throw new RangeError("无法提取 " + print(t) + " 在当前投影层的高项");
                if (!first || O.compare(O.unit(first), O.project(bound(a.v), h)) <= 0) write(parent, a.v, h);
                const next = xs.length - O.terms(rest).length;
                if (next <= i) throw new RangeError("高项未包含当前项 " + print(t));
                i = next - 1;
            } else for (let j = 0n; j < n; j++) write(parent, v, inner);
        }
        if (!parent || parent.z) return;
        for (let i = base; i < result.length; i++) {
            const col = result[i], y = result[i + 1];
            if (col.z || col.q !== parent || !col.relay && !O.isOne(col.step) || col.p === parent) continue;
            let root = col;
            while (root.p !== parent) root = root.p;
            if (!col.relay && !(y?.z && y.p === parent) && !(root.z && y?.d > root.d)) continue;
            const [h, rest] = split(body, bound(col.v));
            if (O.isZero(h)) throw new RangeError("无法在 " + print(body) + " 中恢复换层所需的高项");
            const across = col.relay && col.cut && O.compare(col.step, at(col.cut)) >= 0;
            result.length = across ? result.indexOf(root) : i + 1;
            while (pending.length && pending.at(-1)[1] > result.length) pending.pop();
            const first = O.terms(rest)[0];
            if (!first || O.compare(O.unit(first), O.project(bound(col.v), h)) <= 0) write(parent, col.v, h);
            list(parent, body, xs.length - O.terms(rest).length);
            break;
        }
    }
    list(void 0, value);
    // An unaccompanied final leaf needs its own marker. A marker with a body
    // can already be the following term of the sum.
    while (pending.length) {
        const [x, k] = pending.pop();
        const y = result[k];
        let root = x, branch, slot = x;
        while (root.p !== x.q) {
            branch = root;
            if (!root.z) slot = root;
            root = root.p;
        }
        if (branch?.z && slot.cut && O.same(x.step, slot.cut)) {
            const d = x.q.d + 2;
            if (!y || y.d < d || y.d === d && !y.b && (!result[k + 1] || result[k + 1].d <= d)) result.splice(k, 0, { b: 0, z: 0, d });
            continue;
        }
        if (y && (y.d > x.q.d + 1 || y.z && y.d === x.q.d + 1 && y.hasBody && O.same(x.step, y.step))) continue;
        const tail = result.splice(k);
        const m = emit(x.q, x.q, 1, x.v, x.step);
        digits(m);
        for (const item of tail) result.push(item);
    }
    return result.map((x) => [x.d, x.b, x.z]);
}
