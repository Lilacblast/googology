import * as O from './Ordinal.mjs';
import {parse,print} from './Formula.mjs';
import {after,comparePoints} from './Binding.mjs';

// Sums of principal values in a common projection argument. A factor
// stores b·ω^v, with b=1 for an ordinary power. Keep ψ and its actual
// parameter intact until the enclosing projection has been read.
export const D=O.boundary(O.alpha,1), second=O.point(2,O.natural(2));
export const edge=O.boundary(second,1), self=O.point(1,O.add(O.alpha,O.natural(2)));
export const factor=(base,exponent=O.zero)=>O.isZero(exponent) ? base : {kind:'factor',base,exponent};
export const call=(subscript,argument)=>O.same(subscript,O.Omega) && O.isZero(argument) ?
    O.one : {kind:'projection',subscript,argument};
export const power=t=>factor(O.one,t);
const plain=x=>O.isOmega(x) ? power(O.one) : x;
export const base=t=>t.kind==='factor' ? t.base : t;
export const exponent=t=>t.kind==='factor' ? t.exponent : O.zero;
const anchor=t=>t.kind==='projection' ? t.subscript : base(t);

// A point has a finite positive index or a higher point plus a finite
// offset. Limit indices have to be expanded by the abbreviation reader.
export function regular(s) {
    while(s?.kind==='point') {
        const i=s.index;
        if(i.kind==='number')return !O.isZero(i);
        if(i.kind!=='sum' || i.terms.length!==2)return false;
        const [p,n]=i.terms;
        if(p.kind!=='point' || p.level<=s.level || n.kind!=='number' || O.isZero(n))return false;
        s=p;
    }
    return false;
}
function position(x,y) {
    if(x===y)return 0;
    if(O.isOne(x))return O.isOne(y) ? 0 : -1;
    if(O.isOne(y))return 1;
    if(!regular(x) || !regular(y))invalid();
    return comparePoints(x,y);
}

// At a fixed argument position, ψ_s has value strictly below s. The
// first factor s·ω^v starts at s. For two ψ terms at the same point
// compare the parameters, and for equal leading factors the exponents.
export function compare(a,b) {
    if(a===b)return 0;
    if(a===O.upper || b===O.upper)return a===O.upper ? 1 : -1;
    // Consume the common part of two right coefficients in one step.
    // The unconsumed copies are compared with the other suffix, even
    // when the list contains an opening parameter before its first term.
    const pair=(x,y)=>({xs:O.terms(x),ys:O.terms(y),i:0,j:0,m:0n,n:0n});
    const todo=[pair(a,b)];
    while(todo.length) {
        const q=todo.at(-1);
        const l=q.xs[q.i],r=q.ys[q.j];
        if(!l || !r) {
            if(l || r)return l ? 1 : -1;
            todo.pop();
            continue;
        }
        const m=q.m || O.coefficient(l),n=q.n || O.coefficient(r);
        const common=m<n ? m : n;
        q.m=m-common;
        q.n=n-common;
        if(!q.m)q.i++;
        if(!q.n)q.j++;
        const x=O.unit(l),y=O.unit(r);
        if(x===y)continue;
        const xc=x.kind==='projection',yc=y.kind==='projection';
        const order=position(anchor(x),anchor(y));
        if(order)return order;
        if(xc!==yc)return xc ? -1 : 1;
        const u=xc ? x.argument : exponent(x),v=yc ? y.argument : exponent(y);
        if(u!==v)todo.push(pair(u,v));
    }
    return 0;
}

export function sum(terms) {
    const out=[];
    for(const term of terms)for(const t of O.terms(term)) {
        const last=out.at(-1),u=O.unit(t);
        if(last && !compare(O.unit(last),u))
            out[out.length-1]=O.multiple(u,O.coefficient(last)+O.coefficient(t));
        else out.push(t);
    }
    return O.join(out);
}

// The initial α₂ call supplies the first successor when its argument
// ends in a bare boundary. The remaining finite suffix counts returns.
// Write that successor inside ψ_{α₂}, and remove it at the same scope.
function initialSuccessor(s,argument,reading) {
    if(s.kind!=='point' || s.level!==2 || !O.isOne(s.index))return argument;
    const outer=O.terms(argument),head=outer[0];
    if(head?.kind!=='projection' || !O.same(head.subscript,second))return argument;
    const inner=O.terms(head.argument),n=inner.at(-1);
    const finite=n?.kind==='number',end=inner.at(finite ? -2 : -1);
    if(!end || O.unit(end).kind!=='point' || !O.same(O.unit(end),edge))return argument;
    if(reading && !finite)invalid();
    const count=finite ? BigInt(n.value) : 0n;
    const prefix=finite ? inner.slice(0,-1) : inner.slice();
    const copies=count+(reading ? -1n : 1n);
    if(copies)prefix.push(O.natural(copies));
    return O.join([call(second,O.join(prefix)),...outer.slice(1)]);
}

const firstUnit=x=>O.unit(O.terms(x)[0]);

// Split one term into an ω-fixed head and the remaining ω exponent.
// A small final argument of ψ contributes to the exponent, even if the
// earlier part of that projection has reached its own point.
function splitMonomial(x,lift) {
    if(x.kind!=='projection')return [base(x),exponent(x)];
    const a=O.terms(x.argument);
    let k=a.length;
    while(k) {
        const u=O.unit(a[k-1]);
        // A lifted Ω index can cross the head of this very projection.
        const order=u===lift?.slot ? O.compare(lift.replacement,x.subscript) : compare(u,x.subscript);
        if(order>=0)break;
        k--;
    }
    if(k===a.length)return [x,O.zero];
    return [call(x.subscript,O.join(a.slice(0,k))),O.join(a.slice(k))];
}

function removeFirst(parts) {
    const n=O.coefficient(parts[0]);
    return n===1n ? O.join(parts.slice(1)) :
        O.join([O.multiple(O.unit(parts[0]),n-1n),...parts.slice(1)]);
}

// A countable collapse can itself return a successor from the next
// Ω. Keep that inner application intact when raising ω to its value.
function countableReturn(t) {
    if(t.kind!=='projection' || !O.same(t.subscript,O.Omega))return false;
    const p=t.argument;
    return p.kind==='projection' && p.subscript.level===1 && O.same(O.origin(p.subscript),O.Omega) &&
        p.argument.kind==='sum' && O.isOne(p.argument.terms.at(-1));
}

// Arithmetic may pass through a change of scope. A projection may not.
// Keep a higher family under its Ω when it descends and reopens above Ω.
function coversReturn(t) {
    if(t.kind!=='projection' || !O.same(t.subscript,edge))return false;
    const todo=[];
    for(const term of O.terms(t.argument)) {
        const p=O.unit(term);
        if(p.kind==='projection' && p.subscript.level>edge.level)todo.push(p);
    }
    while(todo.length) {
        const p=todo.pop(),parts=[p.argument];
        while(parts.length)for(const term of O.terms(parts.pop())) {
            const q=O.unit(term);
            if(q.kind==='factor')parts.push(q.exponent);
            if(q.kind!=='projection')continue;
            if(p.subscript.level===edge.level && q.subscript.level>edge.level &&
               O.terms(q.argument).some(u=>O.unit(u).kind==='projection'))return true;
            todo.push(q);
        }
    }
    return false;
}

function powerHead(t,lift) {
    const raised=t.kind==='factor' && O.isOne(t.base);
    const x=raised ? firstUnit(t.exponent) : t;
    const [head,rest]=splitMonomial(x,lift);
    const scope=countableReturn(head) ? O.Omega : coversReturn(x) ? edge : undefined;
    if(!raised)return [head,rest,scope];
    if(scope || O.isOne(head))return [O.one,t.exponent,scope];
    return [head,O.isZero(rest) ? removeFirst(O.terms(t.exponent)) : t.exponent];
}

// ω^(b·ω^r·n) = b^(ω^r·n). Keep the starting factor in its own
// scope so that a later projection cannot consume an earlier summand.
function factorParts(x,lift) {
    const parts=[],items=O.terms(x.exponent);
    let start=O.isOne(x.base) ? undefined : x.base;
    if(start && O.same(start,edge) && coversReturn(x.exponent))
        return [call(after(edge,1),x.exponent)];
    for(let i=0;i<items.length;i++) {
        const t=O.unit(items[i]),n=O.coefficient(items[i]);
        const [head,tail,scope]=powerHead(t,lift);
        if(scope || O.isOne(head)) {
            if(start)parts.push(start);
            if(parts.length)parts.push('·');
            if(scope) {
                parts.push(call(scope,items[i]));
                start=undefined;
                continue;
            }
            const small=i ? O.join(items.slice(i)) : x.exponent;
            if(O.isOne(small))parts.push('ω');
            else parts.push('ω^{',small,'}');
            break;
        }
        // The first D marks entry into the α enumeration. Keep it when
        // the first digit is a limit power which would absorb that entry.
        const entry=t.kind==='factor' && O.isOne(t.base) && !O.isZero(tail);
        const merge=start && !entry && head.kind==='point' && O.same(start,head);
        if(start && !merge)parts.push(start);
        start=undefined;
        if(parts.length)parts.push('·');
        parts.push(head);
        const e=O.isZero(tail) ? O.natural(n+BigInt(!!merge)) : O.multiple(power(tail),n);
        if(!O.isOne(e))parts.push('^{',e,'}');
    }
    return parts;
}

// Descend through the projected arguments and exponents on a shared stack.
export function explicit(value,slot,replacement) {
    const out=[],todo=[value],lift=slot && {slot,replacement};
    while(todo.length) {
        const x=todo.pop();
        if(x===slot)out.push(print(replacement));
        else if(typeof x==='string')out.push(x);
        else if(x.kind==='sum') {
            for(let i=x.terms.length-1;i>=0;i--) {
                todo.push(x.terms[i]);
                if(i)todo.push('+');
            }
        } else if(x.kind==='multiple')todo.push('·'+x.value,x.unit);
        else if(x.kind==='projection' && x!==O.upper) {
            out.push(O.same(x.subscript,O.Omega) ? 'ψ(' : 'ψ_{'+print(x.subscript)+'}(');
            todo.push(')',initialSuccessor(x.subscript,x.argument,false));
        } else if(x.kind==='factor') {
            const parts=factorParts(x,lift);
            for(let i=parts.length-1;i>=0;i--)todo.push(parts[i]);
        } else out.push(print(x));
    }
    return out.join('');
}

function invalid() {throw new SyntaxError('此式需要先展开投影简写');}
// A product is accumulated as its ordered list of exponents.
// The enclosing projection decides which leading point belongs to it.
function logarithm(t,state) {
    if(O.isOne(t))return O.zero;
    if(t.kind==='factor')return O.isOne(t.base) ? t.exponent : sum([t.base,t.exponent]);
    if(t.kind==='point')return t;
    if(t.kind==='projection') {
        if(O.same(t.subscript,edge) && coversReturn(O.unit(t.argument)))return t.argument;
        const [head,tail]=splitMonomial(t,state);
        return O.isOne(head) ? tail : sum([head,tail]);
    }
    invalid();
}
function readPower(b,e,state) {
    if(O.isOmega(b))return power(e);
    if(b.kind!=='point' && b.kind!=='projection')invalid();
    if(b.kind==='projection' && !O.isZero(splitMonomial(b,state)[1]))invalid();
    state.merged=true;
    const log=logarithm(O.unit(e),state);
    const term=O.isZero(log) ? b : b.kind==='point' ? factor(b,log) : call(b.subscript,sum([b.argument,log]));
    return power(O.multiple(term,O.coefficient(e)));
}

function restorePower(t,state) {
    const x=O.unit(t),n=O.coefficient(t);
    if(O.isOne(base(x)) || x.kind==='point' && !O.same(x,D))return t;
    state.merged=true;
    const [head,tail]=splitMonomial(x,state);
    const log=!O.isZero(tail) && compare(firstUnit(tail),head)>0 ? tail : sum([head,tail]);
    return O.multiple(power(log),n);
}

function readProduct(s,t,state) {
    const x=O.unit(t);
    if(x.kind==='projection' && O.same(s,second) && O.same(x.subscript,after(edge,1)) &&
       coversReturn(x.argument)) {
        state.merged=true;
        return O.multiple(factor(edge,x.argument),O.coefficient(t));
    }
    if(x.kind!=='factor' || !O.isOne(x.base))return t;
    const a=O.terms(x.exponent),h=O.unit(a[0]),b=base(h);
    if(b.kind!=='point' || !regular(b))return t;
    if(O.same(b,D)) {
        if(!O.same(s,O.alpha))return t;
        if(h!==b)invalid();
    }
    const e=h===b ? removeFirst(a) : x.exponent;
    return O.multiple(factor(b,e),O.coefficient(t));
}

function readArgument(s,a,state) {
    const xs=O.terms(a).map(t=>readProduct(s,t,state));
    const h=xs[0];
    if(h && O.same(s,O.alpha)) {
        if(h.kind==='factor' && O.same(h.base,D)) {
            xs[0]=factor(D,sum(O.terms(h.exponent).map(t=>restorePower(t,state))));
        } else if(h.kind==='projection' && (O.same(h.subscript,self) || O.same(h.subscript,second))) {
            const b=O.same(h.subscript,self) ? self : edge;
            const inner=O.terms(h.argument).map(t=>{
                const x=O.unit(t);
                if(x.kind==='projection' ? O.same(x.subscript,edge) : O.same(base(x),b))return t;
                return restorePower(t,state);
            });
            xs[0]=call(h.subscript,sum(inner));
        }
    }
    return initialSuccessor(s,O.join(xs),true);
}

// Read all factors once. Rebuilding the left prefix at each dot would
// make the inverse of a long sum in an exponent quadratic.
function productValue(xs,leaf,state) {
    let k=xs.length,n=1n;
    while(k>1 && xs[k-1].kind==='number')n*=BigInt(xs[--k].value);
    const [a,b]=xs;
    let x;
    if(k===1)x=leaf(plain(a));
    else if(k===2 && a.kind==='point' && O.isOmega(b))x=factor(a,O.one);
    else if(k===2 && a.kind==='point' && b.kind==='factor' && O.isOne(b.base))x=factor(a,b.exponent);
    else {
        state.merged=true;
        const logs=[];
        for(let i=0;i<k;i++)logs.push(logarithm(leaf(plain(xs[i])),state));
        x=power(sum(logs));
    }
    return n===1n ? x : O.multiple(O.unit(x),O.coefficient(x)*n);
}

const literalOps=(leaf,state)=>({
    sum:xs=>sum(xs.map(x=>leaf(plain(x)))),
    project:(s,a)=>call(s,readArgument(s,leaf(plain(a)),state)),
    power:(b,e)=>readPower(leaf(b),leaf(plain(e)),state),
    product:xs=>productValue(xs,leaf,state)
});
export function readExplicit(input,leaf=x=>x,state={}) {
    return plain(parse(input,literalOps(leaf,state)));
}
