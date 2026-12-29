import * as O from "../src/Ordinal.mjs";
import { print } from "../src/Formula.mjs";
// A point is determined by a visible second-row parent and the family

// selected along its third-row chain. Reusing a parent reuses its point.
function pointAfter(owner, level) {
    let h = owner;
    while (h) {
        if (h.source && level > 1) h = h.source;
        if (h.point.level >= level) break;
        h = h.owner;
    }
    if (!h) return O.first(level);
    const a = h.point;
    if (a.level === level) return O.point(level, O.successor(a.index));
    if (a.level === level + 1) return O.point(level, O.add(a, O.natural(2)));
    return O.boundary(O.boundary(a, a.level - 1), level);
}

function initial(owner, point) {
    if (!owner) return O.zero;
    const level = point.level, before = owner.point.level;
    if (before > level && owner.series && level === 2) return O.times(O.boundary(point, 1), O.omega);
    if (before > level) return point;
    if (level === 1) return O.zero;
    const edge = O.boundary(point, level - 1);
    return before === level ? owner.owner?.point.level < level && !O.isOne(owner.point.index) ? O.successor(edge) : edge : O.times(edge, O.omega);
}

// A new family starts above the boundary of its enclosing projection.
function make(owner, level) {
    if (level === 2 && owner?.series && owner.point.level > level) {
        const point2 = pointAfter(owner, level), low2 = child(child(owner, 1), 2).sub;
        return { point: point2, owner, low: low2, sub: O.point(1, O.successor(low2.index)), start: O.zero, row: owner.row + 1 };
    }
    if (level === 1 && owner?.series) {
        const sub2 = O.point(1, O.successor(owner.sub.index));
        return { point: sub2, owner, sub: sub2, low: owner.sub, start: O.zero, row: owner.row + 1 };
    }
    const point = pointAfter(owner, level), start = initial(owner, point);
    if (level >= 2 && level === owner?.point.level && !owner.closed && (O.isOne(owner.point.index) || owner.series)) {
        const sub2 = pointAfter({ point, owner }, 1);
        return { series: true, point, owner, sub: sub2, low: O.origin(sub2), start: O.zero, row: owner.row + 1 };
    }
    if (owner?.point?.level === level && owner.sub !== owner.point && !owner.series && level === 2) {
        const sub2 = child(child(owner, 1), 2).sub;
        return { point, owner, low: sub2, sub: O.point(1, O.successor(sub2.index)), start: O.zero, row: owner.row + 1 };
    }
    const low = O.project(point, start);
    const viewed = owner && owner.point.level < level && !O.isOne(point.index);
    const sub = viewed ? O.point(1, O.successor(low.level === 1 ? low.index : low)) : point;
    return { owner, point, start: viewed ? O.zero : start, low, sub, row: owner ? owner.row + 1 : 0 };
}

function child(owner, level) {
    const children = owner.children ??= new Map();
    let descriptor = children.get(level);
    if (!descriptor) children.set(level, descriptor = make(owner, level));
    return descriptor;
}

function split(t, threshold) {
    const a = O.terms(t);
    let i = 0;
    while (i < a.length && O.compare(a[i], threshold) >= 0) i++;
    if (!i) return [O.zero, t];
    if (i === a.length) return [t, O.zero];
    return [O.join(a.slice(0, i)), O.join(a.slice(i))];
}

// Shift only the exposed leading factor, keeping its right multiplier.
function relative(label, t, back = false) {
    if (!label.series || label.point.level !== 2) return t;
    const high = child(label, 2).low;
    const limit = child(child(label, 1), 2).sub;
    if (O.compare(t, back ? limit : high) < 0 || back && O.compare(t, high) >= 0) return t;
    const { quotient, rest } = O.divide(t, back ? limit : high);
    const bound = label.point.level === 2 ? child(label, 2).point : high;
    if (O.compare(rest, limit) >= 0 || O.compare(quotient, bound) >= 0) return t;
    return O.add(O.times(back ? high : limit, quotient), rest);
}

function boundValue(label, t) {
    return O.project(label.sub, relative(label, t));
}

function lift(parent, current, t, seriesHead) {
    if (current.series && parent === current.owner && seriesHead && O.compare(t, current.sub) >= 0) {
        const [high, low] = split(t, child(current, 2).low);
        return O.isZero(low) ? high : O.add(high, boundValue(current, t));
    }
    if (parent && current.owner === parent && current.point.level === 1 && parent.sub.level === 1 && (parent.series || parent.point.level === 1)) {
        const [high, low] = split(t, current.point);
        if (!O.isZero(high)) return O.isZero(low) ? high : O.add(high, boundValue(current, t));
    }
    if (current.sub !== current.point && !current.series && current.owner === parent) return viewValue(current, t);
    return boundValue(current, t);
}

function collect(start, reverse) {
    const a = O.terms(start).slice();
    for (let i = reverse.length - 1; i >= 0; i--) for (const t of O.terms(reverse[i])) {
        const top = O.unit(t);
        while (a.length && O.compare(O.unit(a.at(-1)), top) < 0) a.pop();
        if (a.length && O.same(O.unit(a.at(-1)), top)) {
            a.push(O.multiple(top, O.coefficient(a.pop()) + O.coefficient(t)));
        } else a.push(t);
    }
    return O.join(a);
}

function scaled(label) {
    return label.point.level > 1 && O.isOne(label.point.index);
}

function withHead(label, e) {
    const edge = O.boundary(label.point, label.point.level - 1);
    return O.omegaPower(O.add(edge, e));
}

// Equal-family children are the summands in the exponent of the index.
function active(label, arg) {
    const self = label.low;
    const [top, rest] = split(arg, self);
    if (O.isZero(top)) return O.project(label.point, O.add(label.start, arg));
    const edge = O.boundary(label.point, label.point.level - 1);
    const middle = O.divide(top, self).quotient;
    let q = O.add(O.one, middle);
    if (O.compare(q, edge) >= 0) q = O.successor(q);
    return O.project(label.point, O.add(O.times(edge, O.omegaPower(q)), rest));
}

function virtual(owner) {
    if (owner.virtual) return owner.virtual;
    const p = child(owner, 1).point;
    return owner.virtual = { source: owner, owner: owner.owner, point: p, sub: p, start: O.zero, low: O.origin(p), row: owner.row };
}

function effective(caller, row, l) {
    let p = caller;
    while (p && p.row > row) p = p.owner;
    if (p?.source && p.source.point.level === l) return p;
    return child(p.owner, l);
}

function isRise(label) {
    return label.sub !== label.point && !label.series && !label.owner.owner?.series && label.owner.point.level < label.point.level;
}

function viewValue(label, t, first = true) {
    const x = O.project(label.sub, t);
    if (first && isRise(label) && O.compare(t, label.sub) >= 0) {
        const [high, low] = split(t, label.sub);
        return O.isZero(low) ? high : O.add(high, x);
    }
    return x;
}

function withScope(label, args, tail, first) {
    const e = virtual(label), t = collect(O.zero, args), x = O.project(e.point, t);
    if (label.sub !== label.point && O.compare(t, child(e, 1).point) >= 0 && O.compare(t, child(label, 2).low) < 0) {
        const [h, l] = split(t, e.point);
        if (!O.isZero(h)) return viewValue(label, O.add(h, O.isZero(l) ? O.zero : x, collect(O.zero, tail)), first);
    }
    return viewValue(label, O.add(x, collect(O.zero, tail)), first);
}

// First bind every occurrence in preorder, then evaluate the sums in reverse.
export function forward(tree) {
    const root = make(void 0, 1), outer = [], labels = [], scopes = [], roles = [], args = Array.from(tree, () => []), out = [];
    for (let i = 0; i < tree.length; i++) {
        const { p, q, level } = tree[i];
        const caller = scopes[p];
        let slot = q < 0 ? root : q === p ? child(caller, level[2] + 1) : effective(caller, level[1], level[2] + 1);
        if (slot.point.level > 1 && tree[i + 1]?.q === i && tree[i + 1].level[2] >= level[2] + 1) slot = { ...slot, closed: true, children: void 0 };
        labels.push(slot);
        const next = tree[i + 1];
        const change = !slot.series && slot.point.level > 1 && next?.p === i && next.q === i && !next.level[2];
        scopes.push(change ? virtual(slot) : slot);
        const label = labels[i];
        roles[i] = !scaled(label) ? 0 : labels[p] === label && roles[p] ? Math.min(roles[p] + 1, 3) : tree[i + 1]?.p === i && tree[i + 1].level[1] > level[1] ? 0 : 1;
    }
    for (let i = tree.length - 1; i >= 0; i--) {
        const { p } = tree[i], label = labels[i];
        const argument = collect(label.start, args[i]);
        const z = collect(O.zero, args[i]);
        const x = scopes[i] !== label ? withScope(label, args[i], outer[i] ?? [], i === p + 1) : scopes[p] === label && label.source && scopes[p] !== labels[p] && O.compare(z, label.point) < 0 ? O.omegaPower(z) : roles[i] === 1 ? active(label, z) : roles[i] === 2 ? O.times(label.low, O.omegaPower(z)) : roles[i] === 3 ? withHead(label, z) : i === p + 1 ? lift(scopes[p], label, argument, (tree[i + 1]?.level[2] ?? 0) > 0 && tree[i + 1]?.p === i) : boundValue(label, argument);
        (p < 0 ? out : scopes[p] !== labels[p] && label !== scopes[p] && label.row <= labels[p].row ? outer[p] ??= [] : args[p]).push(x);
    }
    return collect(O.zero, out);
}

function invalid(x) {
    throw new RangeError("在当前投影层无法还原 " + print(x) + "，请检查下标或是否为闭项");
}

// Accessible subscripts are ordered inside each second-row ancestor.
function select(root, parent, x) {
    if (!parent || O.compare(x, O.Omega) < 0) return root;
    let max = parent.point.level + 1;
    for (let p = parent; p; p = p.owner) {
        if (O.compare(x, p.point) >= 0) {
            let lo = 0, hi = max;
            while (lo < hi) {
                const i = Math.ceil((lo + hi) / 2);
                if (O.compare(x, child(p, i).low) >= 0) lo = i;
                else hi = i - 1;
            }
            if (lo) return child(p, lo);
        }
        if (p.source && O.compare(x, p.low) >= 0) return p;
        max = (p.source ?? p).point.level;
    }
    return root;
}

function unpoint(t, s) {
    if (s.level < 2 || !O.isOne(s.index)) return t;
    if (t.kind === "point" && t.level === s.level && t.index.kind === "number" && O.compare(t.index, O.one) > 0) {
        const v2 = O.point(s.level, O.predecessor(t.index));
        const z = pointAfter({ point: v2 }, 1);
        return O.project(z, z);
    }
    const first = O.baseOf(O.unit(O.terms(t)[0]));
    const v = first?.kind === "projection" ? first.subscript : first;
    if (v?.kind !== "point" || v.level !== s.level - 1) return t;
    const prior = O.unit(O.terms(v.index)[0]);
    if (prior.kind !== "point" || prior.level !== s.level) return t;
    const a = O.point(v.level, O.add(prior, O.natural(2)));
    if (O.compare(t, a) < 0) return t;
    const next = O.point(s.level, O.successor(prior.index));
    const { quotient, rest } = O.divide(t, a);
    if (O.compare(quotient, next) >= 0 || O.compare(rest, next) >= 0) return t;
    return O.add(O.times(O.boundary(next, s.level - 1), quotient), rest);
}

function unfold(label, x) {
    const base = O.baseOf(x), s = base.kind === "projection" && O.same(base.subscript, label.point) ? label.point : label.sub;
    if (base.kind === "projection" && O.same(base.subscript, s)) {
        let body = label.series ? base.argument : unpoint(base.argument, s);
        if (label.series && body.kind === "point" && body.level === 1) {
            let prior = body;
            while (prior?.kind === "point" && prior.level < label.point.level) prior = O.unit(O.terms(prior.index)[0]);
            if (prior?.kind === "point" && prior.level === label.point.level && O.compare(prior, label.point) > 0 && O.same(body, pointAfter({ point: prior }, 1)))
                body = O.project(body, body);
            else for (let j = label.point.level; j > 1; --j) {
                const sub = child(label, j);
                const baseValue = sub.series ? O.project(sub.sub, sub.sub) : sub.low;
                if (baseValue.kind === "projection" && O.same(O.project(s, baseValue), base)) {
                    body = baseValue;
                    break;
                }
            }
        }
        if (!label.series && s !== label.point && body.kind === "point") {
            for (let j = 1; j < label.point.level; j++) {
                const low = child(label, j).low;
                if (O.same(base, O.project(s, low))) {
                    body = low;
                    break;
                }
            }
        }
        if (body.kind === "point" && body.level === s.level && s.level > 1 && O.same(body.index, O.successor(s.index))) body = child(label, 1).low;
        return relative(label, O.difference(label.start, O.add(body, O.difference(base, O.log(x)))), true);
    }
    if (!O.same(O.baseOf(label.low), base) && !O.isOne(label.low)) invalid(x);
    if (O.isOne(label.low) && base !== O.omega && !O.isOmega(base)) invalid(x);
    return O.difference(O.log(label.low), O.log(x));
}

// A retained low term may contain the entire lifted prefix already.
function unlift(parent, t, inside) {
    if (parent && !parent.source) {
        const higher = child(parent, parent.point.level + 1);
        if (isRise(higher) && O.compare(t, higher.sub) >= 0) {
            const [high2, rest2] = split(t, higher.sub), first = O.terms(rest2)[0];
            let z = high2;
            if (high2.kind === "point") {
                for (let j = 1; j < higher.point.level; j++) {
                    const a2 = child(higher, j).low;
                    if (a2.kind === "projection" && O.same(O.project(parent.sub, a2), O.project(parent.sub, high2))) {
                        z = a2;
                        break;
                    }
                }
            }
            const extra2 = !first || O.compare(O.unit(first), O.project(higher.sub, z)) <= 0;
            return [extra2 ? { label: higher, body: z, count: 1n } : void 0, rest2];
        }
    }
    if (parent?.point.level > 1 && !parent.closed && (O.isOne(parent.point.index) || parent.series)) {
        const next2 = child(parent, parent.point.level), threshold = child(next2, 2).low;
        if (next2.series && O.compare(t, threshold) >= 0) {
            const [hi, rest2] = split(t, threshold);
            const a2 = O.terms(rest2)[0];
            const extra2 = !a2 || O.compare(O.unit(a2), boundValue(next2, hi)) <= 0;
            return [extra2 ? { label: next2, body: hi, count: 1n } : void 0, rest2];
        }
    }
    if (parent?.point.level !== 1 && !parent?.series) return [void 0, t];
    const head = O.unit(O.terms(t)[0]), next = child(parent, 1);
    if (O.compare(head, next.point) < 0 || !parent.source && O.compare(head, child(parent, 2).low) >= 0) return [void 0, t];
    const [high, rest] = split(t, next.point);
    const a = O.terms(rest)[0];
    const extra = !a || O.compare(O.unit(a), O.project(next.point, high)) <= 0;
    return [extra ? { label: next, body: high, count: 1n } : void 0, rest];
}

function restore(label, x) {
    if (!scaled(label)) return { body: unfold(label, x), role: 0 };
    const base = O.baseOf(x), p = label.point, edge = O.boundary(p, p.level - 1);
    const exponent = O.difference(base, O.log(x));
    let t;
    if (base.kind === "projection" && O.same(base.subscript, p)) {
        if (O.compare(base.argument, child(label, 1).low) >= 0) return { body: unfold(label, x), role: 0 };
        t = base.argument;
    } else if (base.kind === "point" && base.level === p.level - 1) t = O.times(edge, base.index);
    else if (base.kind === "indexed" && !base.parameters && O.isZero(base.order)) {
        let unit = base.name === "I" ? O.times(edge, edge) : base.name === "M" ? O.power(edge, edge) : ["OFP", "αfp"].includes(base.name) ? O.times(edge, p) : invalid(x);
        t = O.times(unit, base.index);
    } else invalid(x);
    const [major, minor] = split(t, edge);
    let q = O.difference(edge, O.log(major));
    if (O.compare(q, edge) >= 0) q = O.predecessor(q);
    const m = O.difference(O.one, q);
    const body = O.add(O.times(label.low, m), minor, exponent);
    return { body, role: 1 };
}

function rolled(label, role, x) {
    if (!label || !role) return;
    const b = role === 1 ? label.low : O.boundary(label.point, label.point.level - 1);
    if (O.compare(x, b) < 0) return;
    const body = O.difference(b, O.log(x));
    if (role >= 3 && O.same(x, body)) invalid(x);
    return { label, body, role: Math.min(3, role + 1) };
}

function rebind(x, alias) {
    if (x.kind === "sum") return O.join(x.terms.map((t) => rebind(t, alias)));
    if (x.kind === "multiple") return O.multiple(rebind(x.unit, alias), O.coefficient(x));
    if (x.kind === "power") return O.omegaPower(rebind(x.exponent, alias));
    return x.kind === "point" && O.same(x, alias.source.point) ? alias.low : x;
}

export function inverse(value) {
    const root = make(void 0, 1), out = [], work = [{ body: value, depth: -1 }];
    while (work.length) {
        let { label, body, depth, count, role, inside } = work.pop();
        if (label && !inside) {
            out.push([depth, label.row, (label.source ?? label).point.level - 1]);
            if (count > 1n) work.push({ label, body, depth, role, count: count - 1n });
        }
        if (O.isZero(body)) continue;
        if (label?.point.level > 1 && !role && O.compare(body, child(label, label.point.level + 1).low) >= 0)
            label = { ...label, closed: true, children: void 0 };
        let [first, t] = unlift(label, body, inside);
        if (label?.point.level > 1 && !label.series && !first && !role) {
            const terms = O.terms(body), a = terms[0], b = O.baseOf(a), e = virtual(label);
            if (label.sub !== label.point && O.compare(a, child(e, 1).point) >= 0 && O.compare(a, child(label, 2).low) < 0) {
                const [hi, lo] = split(t, e.point);
                const unit = O.terms(lo)[0];
                if (unit && O.compare(O.unit(unit), O.project(e.point, hi)) > 0 && O.baseOf(unit).kind === "projection" && O.same(O.baseOf(unit).subscript, e.point)) {
                    const item = O.baseOf(unit);
                    first = { label: e, body: rebind(O.add(item.argument, O.difference(item, O.log(unit))), e), inside: true };
                    t = O.join(O.terms(lo).slice(1));
                } else {
                    first = { label: e, body: hi, inside: true };
                    t = lo;
                }
            } else if (b.kind === "projection" && O.same(b.subscript, e.point)) {
                first = { label: e, body: rebind(O.add(b.argument, O.difference(b, O.log(a))), e), inside: true };
                t = O.join(terms.slice(1));
            }
        }
        const parts = O.terms(t);
        for (let j = parts.length - 1; j >= 0; j--) {
            const x = O.unit(parts[j]), n = O.coefficient(parts[j]), part = rolled(label, role, x);
            if (n > BigInt(4294967295 - out.length)) throw new RangeError("展开后的列数超过 JavaScript 数组长度上限");
            if (inside && O.compare(x, label.point) < 0) {
                const b = O.baseOf(x);
                const z = b.kind === "projection" && O.same(b.subscript, label.point) ? O.add(b.argument, O.difference(b, O.log(x))) : O.log(x);
                work.push({ label, body: z, depth: depth + 1, count: n });
            } else if (part) work.push({ ...part, count: n, depth: depth + 1 });
            else {
                const slot = select(root, label, x);
                work.push({ label: slot, ...restore(slot, x), count: n, depth: depth + 1 });
            }
        }
        if (first) work.push({ ...first, depth: first.inside ? depth : depth + 1 });
    }
    return out;
}
