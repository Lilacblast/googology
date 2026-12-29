import * as O from "./Ordinal.mjs";
import { print } from "./Formula.mjs";
import { after } from "./Binding.mjs";
import { reassemble } from "./Spelling.mjs";

function pointAfter(owner, level) {
    let h = owner;
    while (h) {
        if (h.source && !h.relative && level > 1) h = h.source.relative ? h.source.source : h.source;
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
    if(owner?.relative)return {...make(owner.source,level),owner};
    if (level === 2 && owner?.series && owner.point.level > level) {
        const point2 = pointAfter(owner, level), low2 = child(child(owner, 1), 2).sub;
        return { point: point2, owner, low: low2, sub: O.point(1, O.successor(low2.index)), start: O.zero };
    }
    if (level === 1 && owner?.series) {
        const sub2 = O.point(1, O.successor(owner.sub.index));
        return { point: sub2, owner, sub: sub2, low: owner.sub, start: O.zero };
    }
    const point = pointAfter(owner, level), start = initial(owner, point);
    if (level >= 2 && level === owner?.point.level && !owner.closed && (O.isOne(owner.point.index) || owner.series)) {
        const sub2 = pointAfter({ point, owner }, 1);
        return { series: true, point, owner, sub: sub2, low: O.origin(sub2), start: O.zero };
    }
    if (owner?.point?.level === level && owner.sub !== owner.point && !owner.series && level === 2) {
        const sub2 = child(child(owner, 1), 2).sub;
        return { point, owner, low: sub2, sub: O.point(1, O.successor(sub2.index)), start: O.zero };
    }
    const low = O.project(point, start);
    const viewed = owner && owner.point.level < level && !O.isOne(point.index);
    const sub = viewed ? O.point(1, O.successor(low.level === 1 ? low.index : low)) : point;
    return { owner, point, start: viewed ? O.zero : start, low, sub };
}

function child(owner, level) {
    if(owner.relative && level===1)return secondLower(owner);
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

const alphaBoundary=O.boundary(O.alpha,1);
function multiplies(label,role) {
    return label.series || role===1 && label.point.level>2;
}

function withHead(label, e) {
    const edge = O.boundary(label.point, label.point.level - 1);
    return O.omegaPower(O.add(edge, e));
}

// Equal-family children are the summands in the exponent of the index.
function activeArgument(label, arg) {
    const self = label.low;
    const [top, rest] = split(arg, self);
    if (O.isZero(top)) return O.add(label.start, arg);
    const edge = O.boundary(label.point, label.point.level - 1);
    const middle = O.divide(top, self).quotient;
    let q = O.add(O.one, middle);
    if (O.compare(q, edge) >= 0) q = O.successor(q);
    return O.add(O.times(edge, O.omegaPower(q)), rest);
}

function virtual(owner) {
    if (owner.virtual) return owner.virtual;
    const p = child(owner.relative ? owner.source : owner, 1).point;
    return owner.virtual = { source: owner, owner: owner.owner, point: p, sub: p, start: O.zero, low: O.origin(p) };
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

// Reopen the entire argument at α₂, including repeated summands and
// the prefix of a later sum. A bare return already contributes one.
const secondAlpha=after(O.alpha,2);
const secondBoundary=O.boundary(secondAlpha,1);
function nextAlpha(label) {
    return label.relativePoint??={
        relative:true,source:label,owner:label.owner,point:secondAlpha,sub:secondAlpha,
        start:O.zero,low:alphaBoundary
    };
}

// The new Ω projection in this argument starts above α₂. It must
// stay separate from the Ω projection inside a return to α.
function secondLower(label) {
    return label.lower??={
        owner:label,point:secondBoundary,sub:secondBoundary,start:secondBoundary,
        low:O.project(secondBoundary,secondBoundary)
    };
}

function secondSuccessor(t) {
    const {quotient,rest}=O.divide(t,secondBoundary);
    return O.compare(quotient,alphaBoundary)>=0 || O.compare(rest,alphaBoundary)>=0;
}

// Invert ψ_{α₂} on its point enumerations, starting at D. A completed
// higher enumeration can be the initial index of a lower one.
const secondUnits={
    OFP:O.times(secondBoundary,secondAlpha),
    I:O.power(secondBoundary,O.natural(2)),
    M:O.power(secondBoundary,secondBoundary)
};
export function secondArgument(value) {
    const base=O.baseOf(value),tail=O.difference(base,O.log(value));
    if(O.same(base,alphaBoundary))return tail;
    if(base.kind==='projection' && O.same(base.subscript,secondAlpha))
        return O.add(base.argument,tail);
    const ordinary=base.kind==='point' && base.level===1;
    const step=ordinary ? secondBoundary :
        base.kind==='indexed' && !base.parameters && O.isZero(base.order) && secondUnits[base.name];
    if(!step || O.compare(base,alphaBoundary)<=0)return;
    let start=ordinary ? alphaBoundary.index : O.alpha, prefix=O.zero;
    const first=O.baseOf(O.unit(O.terms(base.index)[0]));
    if(!O.same(base.index,first) && first.kind==='indexed' &&
       (ordinary || base.name==='OFP' && (first.name==='I' || first.name==='M') || base.name==='I' && first.name==='M')) {
        const before=secondArgument(first);
        if(before) {start=first;prefix=before;}
    }
    if(O.compare(base.index,start)<=0)return;
    const offset=O.difference(start,base.index);
    return O.add(prefix,O.times(step,offset),tail);
}

function relativeBody(value,minimum) {
    if(value.kind!=='projection' || !O.same(value.subscript,O.alpha))return;
    const arg=value.argument;
    if(arg.kind!=='power' || !O.isSuccessor(arg.exponent))return;
    const t=secondArgument(O.omegaPower(O.predecessor(arg.exponent)));
    if(t && O.compare(t,minimum)>=0)return t;
}

function secondScope(x) {
    const base=O.baseOf(x);
    if(base.kind!=='projection' || !O.same(base.subscript,O.alpha))return;
    const parts=O.terms(base.argument);
    if(!parts.length || O.coefficient(parts[0])!==1n)return;
    let body=secondArgument(parts[0]);
    if(!body || O.compare(body,secondBoundary)<0)return;
    if(secondSuccessor(body)) {
        if(!O.isSuccessor(body))return;
        body=O.predecessor(body);
    }
    const outer=O.add(O.join(parts.slice(1)),O.difference(base,O.log(x)));
    if(O.compare(outer,O.alpha)>=0)return;
    const head=O.unit(O.terms(body)[0]);
    if(head.kind==='point' && head.level===secondAlpha.level &&
       O.same(head.index,O.successor(secondAlpha.index))) {
        const first=O.terms(body)[0];
        body=O.join([O.multiple(unpoint(head,secondAlpha),O.coefficient(first)),...O.terms(body).slice(1)]);
    } else body=unpoint(body,secondAlpha);
    return {body,outer,relative:true};
}

function endsAtBoundary(t) {
    let terms=O.terms(t),last=terms.at(-1);
    if(last?.kind==='number')last=terms.at(-2);
    while(last) {
        const u=O.unit(last);
        if(u.kind!=='power' && u.kind!=='projection')return O.same(u,alphaBoundary);
        last=O.terms(u.kind==='power' ? u.exponent : u.argument).at(-1);
    }
    return false;
}

// Moving the self point also moves the ordinary points just above it.
// Otherwise an earlier Ω_{α+3} could disappear before a new α₂ summand.
function moveSelf(t,point,back=false) {
    const from=back ? secondAlpha : point,to=back ? point : secondAlpha;
    function move(u) {
        if(O.same(u,from))return to;
        if(u.kind==='projection' && O.compare(u.subscript,from)>0) {
            const sub=move(u.subscript);
            if(sub!==u.subscript)return O.project(sub,O.mapArithmetic(u.argument,move));
        }
        if(u.kind!=='point' || u.level!==1 || O.compare(u,from)<=0)return u;
        const [anchor]=O.terms(u.index);
        if(anchor?.kind!=='point' || anchor.level!==2 || anchor.index.kind!=='number')return u;
        if(O.compare(anchor,back ? secondAlpha : O.alpha)>0) {
            const index=back ? O.predecessor(anchor.index) : O.successor(anchor.index);
            return O.point(1,O.add(O.point(2,index),O.difference(anchor,u.index)));
        }
        if(!O.same(anchor,back ? secondAlpha : O.alpha))return u;
        const oldStart=back ? secondBoundary.index : point.index;
        const newStart=back ? point.index : secondBoundary.index;
        if(O.compare(u.index,oldStart)<=0)return u;
        return O.point(1,O.add(newStart,O.difference(oldStart,u.index)));
    }
    return O.mapArithmetic(t,move);
}

function reopen(t,point,inside=false) {
    const [high,low]=split(t,point);
    // Only a leading self can be written as the free point α₂.
    // Inside a later projection it would absorb the preceding summands.
    const initial=!inside && O.same(high,point);
    const head=initial ? secondAlpha :
        O.project(secondAlpha,moveSelf(high,point));
    const tail=O.mapArithmetic(low,u=>u.kind==='projection' && O.same(u.subscript,point)
        ? reopen(u.argument,point,!initial) : u);
    return O.times(head,O.omegaPower(tail));
}

function closeAgain(x,point) {
    const base=O.baseOf(x);
    let high;
    if(O.same(base,secondAlpha))high=point;
    else if(base.kind==='projection' && O.same(base.subscript,secondAlpha)) {
        // A completed self-projection can already have folded to αₙ.
        let body=base.argument;
        if(body.kind==='point' && body.level===2 && body.index.kind==='number' &&
            O.compare(body,secondAlpha)>0)body=unpoint(body,O.alpha);
        high=moveSelf(body,point,true);
    }
    else return;
    const tail=O.mapArithmetic(O.difference(base,O.log(x)),u=>{
        const nested=closeAgain(u,point);
        return nested ? O.project(point,nested) : u;
    });
    return O.add(high,tail);
}

function withScope(label, args, tail, first, expose, returning) {
    const e = virtual(label), t = collect(O.zero, args), x = O.project(e.point, t);
    if(returning && !tail.length) {
        const high=O.compare(t,child(e,1).point)>=0;
        if(high || endsAtBoundary(t)) {
            returning.changed=true;
            return O.times(high ? x : reopen(t,e.point,true),O.omega);
        }
    }
    if(expose && !tail.length && O.same(label.point,O.alpha) && O.compare(t,e.point)>=0) {
        const value=reopen(t,e.point);
        return viewValue(label,endsAtBoundary(t) ? O.times(value,O.omega) : value,first);
    }
    if (label.sub !== label.point && O.compare(t, child(e, 1).point) >= 0 && O.compare(t, child(label, 2).low) < 0) {
        const [h, l] = split(t, e.point);
        if (!O.isZero(h)) return viewValue(label, O.add(h, O.isZero(l) ? O.zero : x, collect(O.zero, tail)), first);
    }
    return viewValue(label, O.add(x, collect(O.zero, tail)), first);
}

function effective(x) {
    let previous=x.parent;
    while(previous.scope!==x.scope)previous=previous.scope;
    const bound=previous.context;
    if (bound.source?.point.level===x.point.level) return bound;
    return child(bound.owner,x.point.level);
}

// In an α index opened by β the local Ω point belongs to β. Move
// it back to the α scope only after removing the β projection.
const beta=O.first(3),betaBase=O.boundary(beta,2),betaEdge=O.boundary(beta,1);
const firstSelf=after(O.alpha,1),selfValue=O.project(firstSelf,firstSelf);
function inBeta(t,back=false) {
    return O.mapArithmetic(t,u=>{
        if(back) {
            if(u.kind!=='projection' || !O.same(u.subscript,beta) || O.compare(u.argument,betaBase)<0)return u;
            const {quotient,rest}=O.divide(u.argument,betaBase);
            if(!O.isZero(rest))return u;
            const index=O.mapArithmetic(quotient,v=>O.same(v,betaEdge) ? firstSelf : v);
            return index===quotient ? u : O.point(2,index);
        }
        if(u.kind!=='point' || u.level!==2)return u;
        const index=O.mapArithmetic(u.index,v=>O.same(v,firstSelf) ? betaEdge : v);
        return index===u.index ? u : O.project(beta,O.times(betaBase,index));
    });
}

function rightEnd(x) {
    while(!O.isZero(x)) {
        const last=O.unit(O.terms(x).at(-1));
        if(last.kind==='power') {
            if(O.isSuccessor(last.exponent))return last;
            const base=O.baseOf(last);
            if(base.kind==='projection' && O.same(base.subscript,O.alpha))return base;
            x=last.exponent;
        } else if(last.kind==='projection' && !O.same(last.subscript,O.alpha))x=last.argument;
        else return last;
    }
    return O.zero;
}

function omegaEnd(x) {
    const last=rightEnd(x);
    if(last.kind==='power')return true;
    if(last.kind!=='indexed' && last.kind!=='point')return false;
    const end=O.terms(last.index).at(-1);
    return end && O.unit(end).kind==='power' && O.isSuccessor(O.log(end));
}

// The initial self-projection contributes the first copy. With a
// continuation the exponent can be transfinite: solve 1 + t = q.
function repeatedSelf(t,point) {
    const {quotient,rest}=O.divide(t,point);
    const base=O.baseOf(rest);
    if(O.compare(quotient,O.one)>0 && base.kind==='projection' &&
        O.same(base.subscript,O.alpha))return {quotient,rest};
}

// Keep the prefix before collapsing it at α. A subsequent α₂ reading
// needs the original index, including points that α would identify.
function asSecond(arg,context) {
    if(O.compare(arg,secondAlpha)<0 || omegaEnd(arg))return;
    const parts=O.terms(arg),last=O.unit(parts.at(-1));
    const copies=parts.length>1 && O.same(O.baseOf(last),selfValue) && repeatedSelf(O.log(last),selfValue);
    if(copies) {
        const body=O.add(O.times(secondAlpha,copies.quotient),copies.rest);
        const value=O.times(O.project(secondAlpha,body),O.omega);
        context.changed=true;
        return O.project(O.alpha,O.add(O.join(parts.slice(0,-1)),O.multiple(value,O.coefficient(parts.at(-1)))));
    }
    if(last.kind==='projection' && O.same(last.subscript,O.alpha) && omegaEnd(last.argument) &&
        O.same(last,O.project(O.alpha,O.join(parts.slice(0,-1)))))return;
    context.changed=true;
    return O.project(O.alpha,O.times(O.project(secondAlpha,inBeta(arg)),O.omega));
}

function argumentOf(x,first,raising) {
    const {label,context,role,parent,args}=x;
    if(context.relative && context!==label) {
        const body=collect(O.zero,args);
        const whole=O.project(context.point,secondSuccessor(body) ? O.successor(body) : body);
        return viewValue(label,O.add(whole,collect(O.zero,x.outer??[])),first);
    }
    if(context!==label)return withScope(label,args,x.outer??[],first,x.exposed,x.returning);
    const z=collect(O.zero,args);
    if(parent?.context===label && label.source && parent.label!==label && O.compare(z,label.point)<0)
        return O.omegaPower(z);
    if(role===1) {
        const argument=activeArgument(label,z);
        // When the enclosing call itself returns to α, its final +1
        // supplies the right multiplier of that call.
        if(x.exposed && x.end===parent.end && x.copies===1n && O.same(x.point,O.alpha) &&
            parent.parent && O.same(parent.parent.point,O.alpha) && O.isSuccessor(O.log(argument)))
            return O.successor(O.omegaPower(O.predecessor(O.log(argument))));
        return x.exposed ? argument : O.project(label.point,argument);
    }
    if(role===2)return O.times(label.low,O.omegaPower(z));
    if(role===3)return withHead(label,z);
    const argument=collect(label.start,args);
    if(raising) {
        const value=asSecond(argument,raising);
        if(value)return value;
    }
    return first ? lift(parent?.context,label,argument,x.kids[0]?.marker) : boundValue(label,argument);
}

function scope(context) {
    return context.root ??= make(undefined,1);
}

function close(label) {
    return label.nested ??= {...label,closed:true,children:undefined,virtual:undefined};
}

export function forward(nodes,context={}) {
    const root=scope(context);
    for(const x of nodes){
        const {parent,scope,point}=x,first=x.kids[0];
        const opens=first?.scope===x;
        let label=!scope ? root : parent===scope ? child(parent.context,point.level) : effective(x);
        if(context.raised && !first && x.end===nodes.length && O.same(point,O.alpha) &&
            label.source && O.same(label.source.point,O.alpha)) {
            let a=parent;
            while(a && !O.same(a.label.point,O.alpha))a=a.parent;
            if(a?.parent?.point.level===1) {
                label=label.source;
                context.changed=true;
            }
        }
        if(label.point.level>1 && opens && first.point.level>point.level)
            label=close(label);
        const change=!label.series && label.point.level>1 && opens && !first.marker;
        x.label=label;
        const relative=context.relative && opens &&
            O.same(label.point,O.alpha) && O.same(first.point,secondAlpha);
        x.context=relative ? nextAlpha(label) : change ? virtual(label) : label;
        if(relative)context.changed=true;
        if(context.raised && change && x.end===nodes.length && O.same(point,O.alpha) &&
            !parent.label.closed && O.same(parent.point,O.alpha) && parent.kids[0]!==x)
            x.returning=context;
        if(context.expose && change && x.end===nodes.length && O.same(point,O.alpha))
            context.changed=x.exposed=true;
        x.role=!scaled(label) ? 0 : parent?.label===label && parent.role ?
            Math.min(parent.role+1,3) : opens ? 0 : 1;
        // A returning branch is read in the same argument as its siblings.
        // Keep all its preceding summands at that scale, or addition could
        // absorb a longer return immediately to the left.
        if(context.expose && x.role===1 && parent?.end===nodes.length &&
           O.same(parent.point,point) && !parent.role)context.changed=x.exposed=true;
        if(context.expose && x.role===1 && parent?.end===nodes.length &&
           multiplies(parent.label,parent.role) && O.same(point,O.alpha) &&
           O.same(parent.kids.at(-1).point,point)) {
            x.role=3;
            if(x.end===nodes.length) {
                // In an exponent the returns contribute D·ω^u. The final
                // successor belongs to their sum, not to each copy.
                parent.args.push(O.one);
                context.changed=true;
            }
        }
        x.args=[];
    }
    for(let i=nodes.length-1;i>=0;i--){
        const x=nodes[i],p=x.parent;
        const first=!p || p.kids[0]===x;
        const lastAlpha=p===nodes[0] && x.end===nodes.length && O.same(x.point,O.alpha);
        let value=argumentOf(x,first,lastAlpha && context.raised && context);
        if(lastAlpha && (context.expose || context.relative)) {
            const last=rightEnd(value.kind==='projection' ? value.argument : O.log(value));
            if(last.kind==='projection' && O.same(last.subscript,O.alpha))context.returns=true;
        }
        // A lifted prefix belongs only to the first occurrence.
        if(x.copies>1n) {
            value=first ? O.add(value,O.times(argumentOf(x,false),O.natural(x.copies-1n)))
                : O.times(value,O.natural(x.copies));
        }
        if(!p)return value;
        if(p.context!==p.label && x.label!==p.context && x.scope!==p)(p.outer??=[]).push(value);
        else p.args.push(value);
    }
}

function actual(label) {
    let current=label;
    const path=[];
    while(current.owner && !current.actual) {
        path.push(current);
        current=current.owner;
    }
    let s=current.actual??O.Omega;
    while(path.length){
        const t=path.pop();
        s=t.actual=after(s,(t.source??t).point.level);
    }
    return s;
}

function invalid(x) {
    throw new RangeError("在当前投影层无法还原 " + print(x) + "，请检查下标或是否为闭项");
}

// Accessible subscripts are ordered in the current scope.
function select(root, parent, x) {
    if (!parent || O.compare(x, O.Omega) < 0) return root;
    let max = parent.point.level + 1;
    for (let p = parent; p; p = p.owner) {
        if(p.relative && O.compare(x,child(p,1).low)>=0 && O.compare(x,child(p,1).point)<0)
            return child(p,1);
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
    if (s.level < 2 || !O.isOne(s.index) && s!==secondAlpha) return t;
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
    if(label.relative) {
        const body=secondArgument(x);
        if(body)return body;
        const base=O.baseOf(x);
        if(base.kind==='projection' && O.same(base.subscript,virtual(label).point))return x;
    }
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
    if (parent?.point.level > 1 && !parent.closed && (O.isOne(parent.point.index) || parent.series || parent.relative)) {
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
    return restoreArgument(label,t,exponent);
}

function restoreArgument(label,t,exponent) {
    const edge=O.boundary(label.point,label.point.level-1);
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

function restoreReturn(label,x) {
    if(!O.same(label.point,O.alpha) || !O.isSuccessor(O.log(x)))return;
    const base=O.baseOf(x);
    if(base.kind!=='projection')return;
    const e=virtual(label);
    if(!O.same(base.subscript,e.point) && !O.same(base.subscript,secondAlpha))return;
    const prior=O.omegaPower(O.predecessor(O.log(x))),arg=closeAgain(prior,e.point);
    const copies=arg && repeatedSelf(arg,e.point);
    // Opening β closes the α series but leaves its ordinary Ω child accessible.
    if(copies) {
        const slot=child(label,1);
        const body=O.add(O.times(slot.low,O.difference(O.one,copies.quotient)),copies.rest);
        return {label:slot,body,role:0};
    }
    if(!label.closed)return {label,body:arg ? O.project(e.point,arg) : prior,role:0};
}

export function inverse(value,context={}) {
    const root = scope(context), out = [], work = [{ body: value, depth: -1 }];
    while (work.length) {
        let { label, body, depth, count, role, inside, relative, outer } = work.pop();
        if (label && !inside) {
            out.push({depth,point:actual(label),copies:count});
        }
        if (O.isZero(body)) continue;
        if(relative) {
            const tail=O.terms(outer);
            for(let i=tail.length-1;i>=0;i--) {
                const u=O.unit(tail[i]),slot=select(root,label,u);
                work.push({label:slot,...restore(slot,u),count:O.coefficient(tail[i]),depth:depth+1});
            }
            label=nextAlpha(label);
            inside=true;
        }
        if (label?.point.level > 1 && !role && O.compare(body, child(label, label.point.level + 1).low) >= 0)
            label = close(label);
        let [first, t] = unlift(label, body, inside);
        if (label?.point.level > 1 && !label.series && !first && !role) {
            const terms = O.terms(body), a = terms[0], b = O.baseOf(a), e = virtual(label);
            const reopened=context.expose && O.same(label.point,O.alpha) && terms.length===1 &&
                O.isSuccessor(O.log(a)) && closeAgain(a,e.point);
            if(reopened && O.isSuccessor(reopened)) {
                const arg=endsAtBoundary(reopened) ? O.predecessor(reopened) : reopened;
                first={label:e,body:rebind(arg,e),inside:true};
                t=O.zero;
            } else if (label.sub !== label.point && O.compare(a, child(e, 1).point) >= 0 && O.compare(a, child(label, 2).low) < 0) {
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
        let parts=O.terms(t);
        if(context.expose && depth>1 && label && !role && O.same(label.point,O.alpha) &&
            parts.length>1 && O.isOne(parts.at(-1)) && O.same(O.baseOf(parts.at(-2)),alphaBoundary))
            parts=[...parts.slice(0,-2),O.times(parts.at(-2),O.omega)];
        let end=parts.length;
        if(context.expose && label && multiplies(label,role) && end>1 &&
           O.isOne(parts[end-1]) && O.same(O.baseOf(O.unit(parts[end-2])),alphaBoundary)) {
            const point=child(root,2);
            end--;
            while(end && O.same(O.baseOf(O.unit(parts[end-1])),alphaBoundary)) {
                const part=parts[--end];
                work.push({...rolled(point,3,O.unit(part)),count:O.coefficient(part),depth:depth+1});
            }
        }
        for (let j = end - 1; j >= 0; j--) {
            const x = O.unit(parts[j]), n = O.coefficient(parts[j]), part = rolled(label, role, x);
            const returning=context.raised && label && !role && (first || j>0) && restoreReturn(label,x);
            if(returning) {
                work.push({...returning,depth:depth+1,count:n});
            } else if (inside && label?.relative && O.baseOf(x).kind==='projection' &&
                O.same(O.baseOf(x).subscript,secondBoundary)) {
                const lower=secondLower(label);
                work.push({label:lower,...restore(lower,x),count:n,depth:depth+1});
            } else if (context.expose && label && !role && O.same(label.point,O.alpha) &&
                O.same(O.baseOf(x),alphaBoundary) && O.isSuccessor(O.log(x))) {
                work.push({label,...restoreArgument(label,x,O.zero),depth:depth+1,count:n});
            } else if (inside && O.compare(x, label.point) < 0) {
                const b = O.baseOf(x);
                const high=label.relative && O.compare(b,alphaBoundary)>0 && secondArgument(x);
                const z=high || (b.kind === "projection" && O.same(b.subscript, label.point) ? O.add(b.argument, O.difference(b, O.log(x))) : O.log(x));
                work.push({ label, body: z, depth: depth + 1, count: n });
            } else if (part) work.push({ ...part, count: n, depth: depth + 1 });
            else {
                const slot = select(root, label, x);
                if(inside && label?.relative && !first && j===0 && slot!==child(label,2))invalid(x);
                const promoted=context.relative && O.same(slot.point,O.alpha) && secondScope(x);
                const up=context.raised && label===root && j===end-1 &&
                    O.same(slot.point,O.alpha) && relativeBody(x,secondAlpha);
                const restored=promoted ||
                    restore(slot,up ? O.project(O.alpha,inBeta(up,true)) : x);
                work.push({ label: slot, ...restored, count: n, depth: depth + 1 });
            }
        }
        if (first) work.push({ ...first, depth: first.inside ? depth : depth + 1 });
    }
    return reassemble(out);
}
