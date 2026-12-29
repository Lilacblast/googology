import * as O from './Ordinal.mjs';
import {parse,print} from './Formula.mjs';
import {comparePoints} from './Binding.mjs';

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

// Only the exponent is read recursively. In particular the base is
// a regular point, never a reference to an entry in an external table.
export function explicit(value,slot,replacement) {
    const out=[],todo=[value];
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
            if(!O.isOne(x.base))out.push(print(x.base),'·');
            if(O.isOne(x.exponent))out.push('ω');
            else {out.push('ω^{');todo.push('}',x.exponent);}
        } else out.push(print(x));
    }
    return out.join('');
}

function invalid() {throw new SyntaxError('此式需要先展开投影简写');}
const literalOps=leaf=>({
    sum:xs=>sum(xs.map(x=>leaf(plain(x)))),
    project:(s,a)=>call(s,initialSuccessor(s,leaf(plain(a)),true)),
    power:(b,e)=>O.isOmega(b) ? power(leaf(plain(e))) : invalid(),
    times:(a,b)=>{
        if(b.kind==='number')return O.multiple(O.unit(leaf(plain(a))),O.coefficient(a)*BigInt(b.value));
        if(a.kind!=='point')return invalid();
        if(O.isOmega(b))return factor(a,O.one);
        if(b.kind==='factor' && O.isOne(b.base))return factor(a,b.exponent);
        return invalid();
    }
});
const ops=literalOps(x=>x);
export function readExplicit(input,leaf) {
    return plain(parse(input,leaf ? literalOps(leaf) : ops));
}
