import * as O from "./Ordinal.mjs";
import { print } from "./Formula.mjs";
import { after, scopeBelow } from "./Binding.mjs";
import { reassemble } from "./Spelling.mjs";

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

function at(v) {
    if (O.isZero(v)) return O.one;
    if (O.compare(v, inaccessible) < 0) return O.point(1, v);
    if (O.compare(v, square) < 0) return O.project(inaccessible, v);
    if (O.compare(v, O.alpha) < 0) return O.point(1, v);
    // Below the next enumeration, only the part at or above α sets
    // the new origin. The rest still counts points in the Ω index.
    if (O.compare(v, edge) < 0) {
        const [high, low] = split(v, O.alpha);
        const start = O.project(O.alpha, O.times(edge, high));
        return O.isZero(low) ? start : O.point(1, O.add(start, low));
    }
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

// A returning leaf can refer to a different α than its enclosing digit.
// Keep the address of its opening occurrence and both adjacent points.
function bindIndex(x, v, opening) {
    const q = x.scope;
    x.base = opening ? v : q?.base;
    x.start = opening ? q?.bound ?? O.alpha : q?.start;
    x.bound = opening ? after(x.start, 2) : q?.bound;
    x.limit = opening ? O.boundary(x.bound, 1) : q?.limit ?? edge;
}
function ownerOf(x, point) {
    while (x.scope?.base && O.compare(point, x.start) < 0) x = x.scope;
    return x;
}
// The local copy of the Ω enumeration starts at the preceding α point.
// Divide out the local Ω before restoring the opening occurrence.
function enumerationFactor(name, bound, limit) {
    if (name === "OFP") return bound;
    if (name === "I") return limit;
    if (name === "M") return O.power(limit, limit);
}

// A higher fixed point in the index records the preceding summand.
// Only the suffix is a coefficient of the current enumeration.
function unfoldEnumeration(point, factor, scope) {
    const idx = O.terms(point.index), top = idx[0];
    if (top?.kind === "indexed" && O.same(O.indexed(point.name, top), top)) {
        const prefix = scope ? foldedStep(scope, top) : address(top);
        if (prefix) return O.add(prefix, O.times(factor, O.join(idx.slice(1))));
    }
    return O.times(factor, scope ? O.difference(scope.start, point.index) : point.index);
}

function foldedStep(x, point) {
    if (point.kind === "projection" && O.same(point.subscript, x.bound)) {
        const { quotient, rest } = O.divide(point.argument, x.limit);
        if (O.isZero(rest) && O.compare(quotient, x.bound) >= 0) return quotient;
    }
    if (point.kind !== "indexed" || O.compare(point.index, x.start) <= 0 ||
        O.compare(point.index, x.bound) >= 0) return;
    const factor = enumerationFactor(point.name, x.bound, x.limit);
    if (factor) return unfoldEnumeration(point, factor, x);
}
// In a sum the leading point may survive only in the base of a power
// or inside a later Ω subscript. Recover it before undoing the fold.
function addressAt(x, v) {
    const h = O.unit(O.terms(v)[0]);
    let first = O.baseOf(h);
    for (;;) {
        if (first.kind === "point" && first.level === 1) first = O.baseOf(O.unit(O.terms(first.index)[0]));
        else if (first.kind === "projection" && first.subscript.level === 1) first = first.subscript;
        else break;
    }
    const step = foldedStep(x, first);
    if (step) {
        return O.add(x.base, step, h === first ? O.difference(h, v) : v);
    }
    return O.add(x.base, O.difference(x.start, v));
}
function location(v, x) {
    if (x?.base) {
        const step = O.difference(x.base, v);
        // Only the high part crosses the bound. Continue enumerating
        // from the projected point, so the next Ω uses its actual index.
        const [high, low] = split(step, x.bound);
        if (O.isZero(high)) return O.add(x.start, low);
        const argument = O.times(x.limit, high);
        const point = O.project(x.bound, argument);
        // Keep the opening projection visible when arithmetic folds it to I or M.
        const local = point.kind === "indexed" ?
            { ...point, spelling: { kind: "projection", subscript: x.bound, argument } } : point;
        return O.add(local, low);
    }
    if (O.isZero(v)) return v;
    const p = at(v);
    return p.kind === "point" && p.level === 1 ? p.index : p;
}

// The local enumeration is below α. An index at or above α absorbs its
// starting point and must keep its absolute address. Below α a nested Ω
// can hide the start, even when the left difference equals the full index.
function indexTail(v, index, absolute) {
    if (O.compare(index, O.alpha) >= 0) return;
    const start = location(v);
    if (O.compare(index, start) <= 0) return;
    const tail = O.difference(start, index);
    if (O.compare(absolute, v) < 0 || !O.same(tail, index)) return tail;
}

function split(t, threshold) {
    const a = O.terms(t);
    let i = 0;
    while (i < a.length && O.compare(a[i], threshold) >= 0) i++;
    if (!i) return [O.zero, t];
    if (i === a.length) return [t, O.zero];
    return [O.join(a.slice(0, i)), O.join(a.slice(i))];
}

// A marker may also be read through an earlier occurrence in its scope.
function structure(nodes) {
    const path = [];
    for (const x of nodes) {
        path[x.depth] = x;
        const next = nodes[x.i + 1];
        if (x.marker || !x.scope || !next) continue;
        if (next.scope === x.scope && next.parent === x.scope && next.marker) x.up = next;
        else if (next.depth > x.scope.depth + 1) {
            const y = path[x.scope.depth + 1];
            if (y.marker && y.scope === x.scope) {
                x.up = y;
                if (path[y.depth + 1].marker) x.chain = true;
            }
        }
        if (x.up && !x.chain) x.up.used = true;
    }
    for (const x of nodes) {
        let y = x.kids.at(-1), prev = nodes[x.i - 1];
        if (prev?.chain && prev.up === x.parent && !x.scope && !y) x.skip = true;
        if (x.used && (!y || y.marker || y.skip || !y.scope && !y.kids.length && nodes[y.i - 1].chain && nodes[y.i - 1].up === x)) x.skip = true;
    }
}

export function lowForward(nodes) {
    structure(nodes);
    // A return into a digit stops within one occurrence. Right coefficients
    // belong to completed digits only.
    const repeat = (x, t, end) => !end || end.i >= x.end
        ? O.times(t, O.natural(x.copies)) : t;
    // On re-entry, evaluate the prefix through its first returning leaf only.
    function marker(x, end) {
        const limit = x.scope?.limit ?? edge;
        if (!end && x.step) return x.step;
        if (end) {
            let y = end;
            for (let t = end; t && t !== x; t = t.parent) if (!t.marker) y = t;
            end = y;
            if (y.stop) return y.stop;
        }
        function decorate(y) {
            if (y === end) return limit;
            if (!y.marker) return repeat(y, value(y, end).x, end);
            const s2 = O.add(...y.kids.filter((k) => !end || k.i <= end.i).map(decorate));
            return repeat(y, O.omegaPower(O.add(limit, s2)), end);
        }
        let terms = [];
        for (const digit of x.kids) if (digit.marker && (!end || digit.i <= end.i)) {
            terms.push(repeat(digit, O.omegaPower(O.add(...digit.kids.filter((j) => !end || j.i <= end.i).map(decorate))), end));
        }
        let s = O.add(...terms);
        if (O.compare(s, limit) < 0) s = O.add(O.one, s);
        else if (!end) {
            let last = x.kids.findLast((t) => t.marker && t.kids.length);
            if (last) {
                while (last.marker && last.kids.length) last = last.kids.at(-1);
            }
            if ((!last || last.marker) && O.compare(split(s, limit)[1], O.omega) < 0) s = O.successor(s);
        }
        const delta = O.omegaPower(s);
        if (!end) x.step = delta;
        else end.stop = delta;
        return delta;
    }
    function index(x) {
        if (!x?.scope) return O.zero;
        if (x.v) return x.v;
        const v = index(x.scope);
        const d = x.marker ? marker(x) : x.up ? marker(x.up, x.chain ? x : void 0) : O.one;
        return x.v = O.add(v, d);
    }
    function begin(x, end) {
        const v = index(x);
        bindIndex(x, v, x.chain);
        const loc = location(v, x);
        const s = O.point(1, O.successor(loc));
        // A return to the next sibling needs that sibling's whole index.
        // Cache these steps from right to left once their scope is bound.
        if (!end) for (let i = x.kids.length - 1; i > 0; i--) {
            const next = x.kids[i];
            if (nodes[next.i - 1].up === next) marker(next);
        }
        return { node:x, v, loc, s, a:O.zero, next:0 };
    }
    function include(parent, k, y, end) {
        const { node, loc, v, a } = parent;
        if (O.compare(y.x, node.base ? O.point(1, loc) : at(v)) > 0 && O.compare(y.a, a) > 0) {
            const [h, l] = split(y.a, y.s);
            parent.a = O.isZero(l) ? h : O.add(h, y.x);
            if (k.copies > 1n) parent.a = O.add(parent.a, O.times(y.x, O.natural(k.copies - 1n)));
        } else parent.a = O.add(a, repeat(k, y.x, end));
    }
    // Each copy in an index can introduce another pair of nested scopes.
    function value(x, end) {
        if (x.val && !end) return x.val;
        const stack = [begin(x, end)];
        for (;;) {
            const top = stack.at(-1), k = top.node.kids[top.next++];
            if (k && (!end || k.i <= end.i)) {
                if (k.skip || k.marker && top.node.marker) continue;
                if (k.val && !end) include(top, k, k.val, end);
                else stack.push(begin(k, end));
                continue;
            }
            const { node, a, s, v } = stack.pop();
            const r = { a, s, v, x: O.project(s, a) };
            if (!end) node.val = r;
            if (!stack.length) return r;
            include(stack.at(-1), node, r, end);
        }
    }
    return value(nodes[0]).x;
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
function address(index, scope) {
    if (O.compare(index, O.indexed("OFP")) < 0) return index;
    const items = O.terms(index);
    if (!items.length) return index;
    const h = O.unit(items[0]);
    // Only the first copy opens the enumeration. Other copies of the
    // same point still belong to the index, before any smaller summands.
    function suffix() {
        if (O.coefficient(items[0]) > 0xffffffffn)
            throw new RangeError("还原 Ω 下标所需的作用域数超过 JS 数组长度");
        return O.difference(h, index);
    }
    if (h.kind === "indexed") {
        if (scope?.base && foldedStep(ownerOf(scope, h), h)) return index;
        const fac = critical.find((r) => r.name === h.name)?.increment ??
            enumerationFactor(h.name, O.alpha, edge);
        if (fac) return O.add(unfoldEnumeration(h, fac), suffix());
    }
    if (h.kind === "projection" && O.same(h.subscript, O.alpha) && O.compare(h.argument, edge) >= 0) {
        const { quotient, rest } = O.divide(h.argument, edge);
        if (O.isZero(rest)) return O.add(removeFixed(quotient), suffix());
        if (O.same(rest, O.alpha) && !O.isZero(quotient)) return O.add(quotient, O.one, suffix());
    }
    return index;
}

function understand(x, scope) {
    const k = O.baseOf(x);
    if (O.isOmega(k)) return { v: O.zero, body: O.log(x) };
    if (k.kind === "point" && k.level === 2) return { v: k, body: O.difference(k, O.log(x)) };
    let v, body = O.difference(k, O.log(x));
    if (scope?.base && O.compare(k, O.alpha) >= 0 && foldedStep(ownerOf(scope, k), k)) return { v: k, body };
    if (k.kind === "projection" && k.subscript.kind === "point" && k.subscript.level === 1) {
        v = address(O.predecessor(k.subscript.index), scope);
        body = O.add(k.argument, body);
    } else if (k.kind === "point" && k.level === 1) v = address(k.index, scope);
    else {
        v = address(k);
        if (O.same(k, v)) throw new RangeError("未能还原投影点 " + print(k) + " 的下标");
    }
    return { v, body };
}

export function expandIndices(value) {
    const result = [], pending = [];
    // Nested Ω indices can hide the point before the first nontrivial
    // addition. Share the result along a run of indices.
    const heads = new Map();
    function indexHead(t) {
        if (t.kind !== "point" || t.level !== 1) return;
        if (heads.has(t)) return heads.get(t);
        const path = [];
        while (t.kind === "point" && t.level === 1 && !heads.has(t)) {
            path.push(t);
            if (t.index.kind === "sum" || t.index.kind === "multiple") {
                heads.set(t, O.unit(O.terms(t.index)[0]));
                break;
            }
            t = t.index;
        }
        const head = heads.get(t);
        for (const u of path) heads.set(u, head);
        return head;
    }
    function emit(p, q, z, v, step, copies = 1n) {
        const point = q ? after(q.point, z ? 2 : 1) : O.Omega;
        const o = { parent:p, scope:q, point, copies, marker:z, v, step, depth:p ? p.depth+1 : 0 };
        // Only indirect returns to this scope can cause a cut below it.
        if (!z && q && p !== q) q.lastReturn = Math.max(q.lastReturn ?? -1, result.length);
        result.push(o);
        return o;
    }
    function lower(a, x, cut, block) {
        if (O.isZero(x)) return;
        const limit = block.scope?.limit ?? edge;
        const xs = O.terms(x);
        let carried = O.zero;
        for (let i = 0; i < xs.length; i++) {
            let k = xs[i], n = O.coefficient(k), t = O.unit(k);
            if (O.compare(t, limit) >= 0) {
                lower(emit(a, a.scope, 1, a.v, a.step, n), removeEdge(t, limit),
                    (y) => cut(O.add(carried, O.omegaPower(O.add(limit, y)))), block);
            } else {
                const q = a.scope, top = O.baseOf(t);
                const { v, body } = understand(t, q), d = cut(O.add(carried, limit));
                if (v.kind === "point" && v.level === 2 && O.compare(top, v) >= 0) {
                    let root = a;
                    while (root.marker) root = root.scope;
                    if (root.bound && O.compare(v, root.bound) < 0) {
                        root = ownerOf(root, v);
                        writeDigit(a, root.base, body, root.cut, n, true);
                    } else writeDigit(a, O.add(root.v, d), body, d, n, true);
                } else {
                    let local = v;
                    if (q?.base && O.compare(top, O.alpha) >= 0) {
                        const owner = ownerOf(q, top);
                        local = addressAt(owner, v);
                    }
                    if (indexHead(top)?.name === "OFP") {
                        // A higher fixed prefix can sit between the returned
                        // digit and the point that actually opens its index.
                        for (let scope = q; scope && !scope.base && O.compare(scope.v, inaccessible) >= 0; scope = scope.scope) {
                            const tail = indexTail(scope.v, top.index, v);
                            if (!tail) continue;
                            local = O.add(scope.v, tail);
                            break;
                        }
                    }
                    const leaf = writeDigit(a, local, body, d, n);
                    if (leaf.relay) {
                        if (leaf.scope === q) block.deferred = true;
                        // Put the projected leaf back into its prefix. Both sides
                        // of the comparison must be complete addresses.
                        const closed = cut(O.add(carried, at(d)));
                        leaf.across = O.compare(leaf.step, closed) >= 0;
                    }
                }
            }
            carried = O.add(carried, k);
        }
    }
    function removeEdge(t, limit) {
        const e = O.difference(limit, O.log(t));
        if (O.compare(e, t) >= 0) throw new RangeError("不能在当前作用域内消去 " + print(limit) + "，指数仍是 " + print(e));
        return e;
    }
    // An increment is ω^(1 + Σ ω^u). Each u is the forest under one digit.
    function digits(a) {
        const limit = a.scope?.limit ?? edge;
        let e = O.log(a.step);
        const [high, rest] = split(e, limit);
        if (!O.isZero(high) && !O.isZero(rest) && O.compare(rest, O.omega) < 0) {
            let tail = O.log(O.unit(O.terms(high).at(-1)));
            while (!O.isZero(tail) && O.compare(O.unit(O.terms(tail).at(-1)), limit) >= 0) {
                tail = removeEdge(O.unit(O.terms(tail).at(-1)), limit);
            }
            // A final successor closes a digit at this boundary.
            if (O.isZero(tail)) e = O.predecessor(e);
        } else e = O.difference(O.one, e);
        let prefix = O.zero;
        for (let term of O.terms(e)) {
            const x = O.unit(term), n = O.coefficient(term);
            lower(emit(a, a.scope, 1, a.v, a.step, n), O.log(x), (y) => O.omegaPower(O.add(prefix, O.omegaPower(y))), a);
            prefix = O.add(prefix, term);
        }
    }
    function pick(p, v, decorated = false) {
        if (O.isZero(v)) return { scope: void 0, v, step: O.zero, marker:false };
        if (!p) throw new RangeError("外层仍含未投影的下标 " + print(v));
        let q = p;
        if (decorated) {
            while (q && q.marker) q = q.scope;
        } else if (p.marker) q = p.scope;
        q = scopeBelow(q, v, O.compare, "v");
        if (!q) throw new RangeError("下标 " + print(v) + " 没有可引用的投影点");
        const delta = O.difference(q.v, v);
        let step = O.unit(O.terms(delta)[0]);
        if (!decorated && p.marker && O.compare(v, p.v) >= 0) {
            step = p.step;
            q = p.scope;
        }
        return { scope:q, step, v: O.add(q.v, step), marker:!O.isOne(step) && p === q };
    }
    function open(p, v, body, decorated = false, cut, copies = 1n, self = false) {
        const a = pick(p, v, decorated);
        // A nontrivial return carrying its own argument must first restore
        // the enclosing occurrence. Rebuild its body once, in that scope.
        const returns = decorated && !self && a.scope === p.scope && !p.scope?.base &&
            !O.isZero(v) && !O.isOne(a.step) && !O.isZero(body);
        const relay = returns || !O.same(a.v, v);
        if (relay && !decorated) throw new RangeError("当前层只能还原到 " + print(a.v) + "，无法继续到 " + print(v));
        if (relay) {
            v = a.v;
            body = O.zero;
        }
        const o = emit(p, a.scope, a.marker, v, a.step, copies);
        bindIndex(o, v, self);
        o.cut = cut;
        o.relay = relay;
        if (o.marker) {
            digits(o);
            o.hasBody = !O.isZero(body);
        } else if (!O.isZero(v) && !O.isOne(a.step)) pending.push([o, result.length]);
        return o;
    }
    function writeDigit(p, v, body, cut, copies, self) {
        const o = open(p, v, body, true, cut, copies, self);
        if (!o.deferred && !o.relay && !O.isZero(body)) list(o, body);
        return o;
    }
    function visibleBound({ v, scope }) {
        return O.point(1, O.successor(location(v, scope)));
    }
    function completeIndex(x) {
        const m = emit(x.scope, x.scope, 1, x.v, x.step);
        digits(m);
    }
    // Finish the lower points of this index before looking at the next
    // summand. The innermost leaf may itself require a return in list().
    function finishIndex(parent, next) {
        let first, last, following;
        while (pending.length) {
            const [x, k] = pending.at(-1);
            if (k !== result.length || x.scope !== parent || !x.cut || x.relay || O.same(x.step, x.cut)) break;
            // A projection or product with its own body at this same point
            // supplies the marker. A bare summand does not.
            if (next) {
                following ??= understand(O.unit(next), parent);
                if (!O.isZero(following.body) && O.same(following.v, x.v)) break;
            }
            pending.pop();
            completeIndex(x);
            first ??= x;
            last = x;
        }
        if (!last || !next) return;
        // A coefficient repeats the entire point, including its index.
        // Carry the sum at the deepest leaf still bound by this parent.
        const leaf = result.at(-1);
        if (!leaf.marker && leaf.scope === parent) last = leaf;
        if (O.compare(next, visibleBound(last)) >= 0) {
            for (let x = first; x !== parent; x = x.parent) x.copies = 1n;
            last.relay = true;
        }
    }
    // Resume each enclosing sum only after its child has finished. Repeated
    // prefixes need one pending position per scope, even for a short input.
    function list(parent, body) {
        const stack = [entries(parent, body)];
        while (stack.length) {
            const { done, value } = stack.at(-1).next();
            if (done) stack.pop();
            else if (value) stack.push(value);
        }
    }
    function child(p, v, body, copies = 1n, owner) {
        const o = open(p, v, body, false, owner?.cut, copies, !!owner);
        if (!o.deferred && !O.isZero(body)) return entries(o, body);
    }
    // Restoring a smaller address can require reusing a higher prefix.
    function* entries(parent, body, from = 0) {
        const base = result.length;
        const xs = O.terms(body);
        let nested = false, restored;
        for (let i = from; i < xs.length; i++) {
            const t = O.unit(xs[i]), n = O.coefficient(xs[i]);
            const top = O.baseOf(t);
            let { v, body: inner } = understand(t, parent);
            if (parent?.base && O.compare(top, O.alpha) >= 0) {
                let owner = ownerOf(parent, top);
                if (O.same(v, owner.start)) {
                    while (owner.scope?.base && O.same(owner.base, owner.scope.base)) owner = owner.scope;
                    yield child(parent, owner.base, inner, n, owner);
                    continue;
                }
                v = addressAt(owner, v);
            } else if (parent && O.compare(parent.v, inaccessible) >= 0 && O.compare(top, at(parent.v)) > 0) {
                const isI = top.kind === "indexed" && top.name === "I";
                if (top.level === 1 || isI) {
                    const tail = indexTail(parent.v, top.index, v);
                    if (tail) v = O.add(parent.v, isI ? O.times(edge, tail) : tail);
                }
                if (isI && O.same(v, O.add(parent.v, edge))) v = O.add(parent.v, top);
            }
            if (parent && !parent.base) {
                if (O.compare(parent.v, O.alpha) >= 0 && O.compare(v, parent.v) < 0) {
                    // A power can use the same Ω point again in its exponent.
                    const order = O.compare(at(v), at(parent.v));
                    if (!order) v = parent.v;
                    else if (order > 0 && O.compare(parent.v, edge) >= 0) v = O.add(parent.v, v);
                }
                const head = indexHead(top);
                if (head) nested = true;
                if (head?.name === "OFP") {
                    const start = address(head);
                    if (O.compare(parent.v, start) < 0 && O.compare(v, start) < 0) v = O.add(start, v);
                }
            }
            const a = pick(parent, v);
            if (O.compare(a.v, v) < 0) {
                const [h, rest] = split(body, visibleBound(a)), first = O.terms(rest)[0];
                if (O.isZero(h)) throw new RangeError("无法提取 " + print(t) + " 在当前投影层的高项");
                if (!first || O.compare(O.unit(first), O.project(visibleBound(a), h)) <= 0) {
                    const start = result.length;
                    yield child(parent, a.v, h);
                    if (h === body) restored = { start, end:result.length, v:a.v };
                }
                const next = xs.length - O.terms(rest).length;
                if (next <= i) throw new RangeError("高项未包含当前项 " + print(t));
                i = next - 1;
            } else yield child(parent, v, inner, n);
            if (parent && !parent.marker) finishIndex(parent, n > 1n ? t : xs[i + 1]);
        }
        if (!parent || parent.marker) return;
        let tail;
        for (let i = base; i < result.length && i <= (parent.lastReturn ?? -1); i++) {
            const col = result[i];
            if (col.marker || col.scope !== parent || col.parent === parent) continue;
            const inner = !col.relay && !O.isOne(col.step);
            if (inner && (!nested || !col.cut || !col.parent.marker || col.parent.scope !== parent ||
                O.compare(col.step, at(col.cut)) >= 0)) continue;
            // A cut may stop in the first of several identical subterms.
            // Its next occurrence is still inside the sum being restored.
            let root = col, y = result[i + 1];
            for (;;) {
                if (root.copies > 1n && (!y || y.depth <= root.depth)) y = root;
                if (root.parent === parent) break;
                root = root.parent;
            }
            if (inner) {
                const head = indexHead(col.step);
                if ((!head || O.compare(address(head), parent.v) <= 0) && !(y?.depth > root.depth)) continue;
                if (O.compare(col.step, root.step) >= 0) continue;
            } else if (!col.relay && !(y?.marker && y.parent === parent) && !(root.marker && y?.depth > root.depth)) continue;
            const [h, rest] = split(body, visibleBound(col));
            if (O.isZero(h)) throw new RangeError("无法在 " + print(body) + " 中恢复换层所需的高项");
            // A smaller step taken inside another digit reopens only that
            // digit. Keep the leading summand of the enclosing index.
            const across = col.across && (col.parent.scope === parent || O.compare(col.step, root.step) >= 0);
            if (!across) for (let x = col; x !== parent; x = x.parent) x.copies = 1n;
            // The cut can point directly at the complete prefix just written
            // in this scope. Replaying it doubles the work at every return.
            const reuse = !across && tail === undefined && h === body &&
                restored?.start === i + 1 && restored.end === result.length &&
                O.same(restored.v, col.v);
            if (!reuse) {
                result.length = across ? result.indexOf(root) : i + 1;
                while (pending.length && pending.at(-1)[1] > result.length) pending.pop();
                const first = O.terms(rest)[0];
                if (!first || O.compare(O.unit(first), O.project(visibleBound(col), h)) <= 0) yield child(parent, col.v, h);
            }
            tail = xs.length - O.terms(rest).length;
            // The new marker may itself contain a smaller unfinished index.
            if (!nested || across || !result[i + 1]?.marker || result[i + 1].parent !== parent ||
                O.compare(col.step, root.step) >= 0) break;
        }
        if (tail !== undefined && tail < xs.length) yield entries(parent, body, tail);
    }
    list(void 0, value);
    // An unaccompanied final leaf needs its own marker. A marker with a body
    // can already be the following term of the sum.
    while (pending.length) {
        const [x, k] = pending.pop();
        const y = result[k];
        if (y && y.depth > x.scope.depth + 2) continue;
        let root = x, branch, slot = x;
        while (root.parent !== x.scope) {
            branch = root;
            if (!root.marker) slot = root;
            root = root.parent;
        }
        if (branch?.marker && slot.cut && O.same(x.step, slot.cut)) {
            const d = x.scope.depth + 2;
            if (!y || y.depth < d || y.depth === d && !y.scope && (!result[k + 1] || result[k + 1].depth <= d)) result.splice(k, 0, { point:O.Omega, depth:d });
            continue;
        }
        if (y && (y.depth > x.scope.depth + 1 || y.marker && y.depth === x.scope.depth + 1 && y.hasBody && O.same(x.step, y.step))) continue;
        const tail = result.splice(k);
        completeIndex(x);
        for (const item of tail) result.push(item);
    }
    return result;
}

export function lowInverse(value) {
    return reassemble(expandIndices(value));
}
