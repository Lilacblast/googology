import * as O from './Ordinal.mjs';
import * as B from './Binding.mjs';
import * as P from './Parameters.mjs';
import {parameters,fromParameters,powers,fromPowers} from './Arguments.mjs';

const lower=B.after(O.Omega,1);
const last=t=>O.unit(O.terms(t).at(-1));
const point=(t,s)=>t.kind==='projected' && !B.comparePoints(t.subscript,s);

// Walk a single right branch. A change of index is made exactly where
// Ω was read, including in an exponent or a subscript of another point.
function replaceIndex(x,replacement,read) {
    const trail=[];
    let v=x;
    while(true) {
        if(v.kind==='sum') {trail.push(v);v=v.terms.at(-1);}
        else if(v.kind==='power') {trail.push(v);v=v.exponent;}
        else if(v.kind==='projection') {trail.push(v);v=v.argument;}
        else if(v.kind==='point' && v.level===1 || v.kind==='indexed') {
            if(read ? O.compare(v,O.Omega)>0 && O.compare(v,P.D)<0 : O.same(v,O.Omega))break;
            if(v.kind==='indexed')return;
            trail.push(v);
            v=v.index;
        } else return;
    }
    const original=v;
    v=replacement;
    while(trail.length) {
        const a=trail.pop();
        if(a.kind==='point')v=O.point(a.level,v);
        else if(a.kind==='power')v=O.omegaPower(v);
        else if(a.kind==='projection')v=O.project(a.subscript,v);
        else v=O.add(...a.terms.slice(0,-1),v);
    }
    return {value:v,original};
}

// An Ω₂ at the end of an argument refers to the outside Ω only if
// there is no intervening Ω binder. Stop before the first such binder.
function openEnd(body) {
    if(O.isZero(body))return false;
    let t=last(body);
    if(!point(t,O.alpha))return false;
    while(!O.isZero(B.body(t))) {
        t=last(B.body(t));
        if(B.atStart(B.name(t)))return false;
    }
    return point(t,lower);
}

function iterate(limit,n) {
    if(O.isOmega(n))return limit;
    const index=Number(n.value)-1;
    if(index>0xffffffff)throw new RangeError('展开 Ω 下标所需的作用域数超过 JS 数组长度');
    return B.fundamental(limit,index);
}

// The fundamental sequence of C[Ω_ω] under the outer ψ consists of
// C[Ω], C[Ω₂], ... . The copies must contain the *whole* rebound C.
export function readLifted(x,read) {
    const cut=replaceIndex(x,O.Omega,true);
    if(!cut)return;
    const original=cut.original,stem=read(cut.value);
    if(original.kind==='point' && (original.index.kind==='number' || O.isOmega(original.index)))
        return liftedValue(stem,original.index);
    const term=fromParameters(stem);
    if(!point(term,O.Omega) || !openEnd(term.argument))return;
    const follow=fromParameters(read(O.project(O.Omega,original)));
    if(point(follow,O.Omega) && point(follow.argument,O.alpha) &&
       B.compare(follow.argument,last(term.argument))<=0)
        return parameters(B.apply(O.Omega,B.sum([term.argument,follow.argument])));
}

export function liftedValue(value,index) {
    const term=fromParameters(value);
    if(!point(term,O.Omega) || !openEnd(term.argument))return;
    const limit=B.apply(O.Omega,B.sum([term.argument,B.apply(O.alpha)]));
    return parameters(iterate(limit,index));
}

function repeated(x,inside=false) {
    if(point(x,O.alpha) && O.isZero(x.argument))return O.omega;
    let base=O.Omega,n=1;
    while(point(x,B.after(base,1)) && !O.isZero(x.argument)) {
        base=x.subscript;
        x=last(x.argument);
        n++;
        if(inside) {
            if(!point(x,O.alpha) || O.isZero(x.argument))return;
            x=last(x.argument);
        }
    }
    if(n>1)return O.natural(n);
}

export function liftedContext(term) {
    if(!point(term,O.Omega))return;
    const xs=O.terms(term.argument);
    if(xs.length<2 || O.coefficient(xs.at(-1))!==1n)return;
    const end=xs.at(-1);
    const n=repeated(end);
    if(!n && !point(end,O.alpha))return;
    const body=O.join(xs.slice(0,-1));
    if(!openEnd(body))return;
    return {stem:B.apply(O.Omega,body),index:n,follow:n ? undefined : B.apply(O.Omega,end)};
}

export function writeLifted(original,index,follow) {
    if(index)return replaceIndex(original,O.point(1,index),false)?.value;
    if(principal(follow,O.Omega))return replaceIndex(original,follow.argument,false)?.value;
}

// Find the leaf itself rather than the last printed token. The enclosing
// exponent may still have a closing successor after this occurrence.
export function liftedLeaf(value) {
    const stack=[value];
    while(stack.length) {
        const x=O.unit(stack.pop());
        if(x.kind==='sum')stack.push(...x.terms);
        else if(x.kind==='factor')stack.push(x.exponent);
        else if(x.kind==='projection') {
            if(O.same(x.subscript,lower) && O.isZero(x.argument))return x;
            stack.push(x.argument);
        }
    }
}

export function readLiftedFull(text,writtenOut) {
    let slot,index;
    const v=P.readExplicit(text,x=>{
        if(x.kind!=='point' || x.level!==1 ||
           !(O.isOmega(x.index) || x.index.kind==='number' && !O.isOne(x.index)))return x;
        if(slot)return x;
        index=x.index;
        return slot=P.call(lower,O.zero);
    });
    if(slot && writtenOut(v) && slot===liftedLeaf(v))return liftedValue(v,index);
    if(!slot)return v;
}

const root=a=>B.apply(O.Omega,B.apply(O.alpha,a));
const principal=(x,s)=>x.kind==='projection' && O.same(x.subscript,s);
const higher=x=>x && B.name(O.unit(x)).level>O.alpha.level;
const exposed=x=>O.terms(B.body(x));
const collapse=(s,a)=>({kind:'projection',subscript:s,argument:a});

function alphaBody(x) {
    if(!principal(x,O.Omega) || O.isZero(x.argument))return;
    const y=x.argument,b=O.baseOf(y);
    if(principal(b,O.alpha))return O.add(b.argument,O.difference(b,O.log(y)));
}

// A nonempty digit ending at an α point has one successor of its own.
// Any empty digits that follow it are additional successors.
function closesDigit(t) {
    const a=O.terms(t);
    if(!a.length)return false;
    let v=O.unit(a.at(-1));
    if(O.isZero(B.body(v))) {
        if(a.length===1)return false;
        v=O.unit(a.at(-2));
    }
    while(!O.isZero(B.body(v)))v=last(B.body(v));
    return B.name(v).level===O.alpha.level;
}

function scalar(v) {
    return O.add(...O.terms(v).map(t=>{
        const x=O.unit(t);
        let a=x;
        if(x.kind==='factor')a=O.times(x.base,O.omegaPower(scalar(x.exponent)));
        else if(x.kind==='projection') {
            if(principal(x,P.self) && x.argument.kind==='point' && O.same(x.argument,P.self))
                a=O.project(P.second,P.second);
            else if(principal(x,O.alpha) && x.argument.kind==='factor' &&
                O.same(x.argument.base,P.D) && O.isOne(x.argument.exponent))a=P.D;
            else {
                a=O.project(x.subscript,scalar(x.argument));
                if(x.subscript.level>O.alpha.level)a=O.project(P.second,a);
            }
        }
        return O.multiple(a,O.coefficient(t));
    }));
}

// A higher family changes the starting value of the next α projection.
// Its common prefix stays outside as well as inside the returned point.
export function writeReturn(term,render) {
    if(!point(term,O.Omega) || !point(term.argument,O.alpha))return;
    const xs=exposed(term.argument);
    let i=0;
    while(higher(xs[i]))i++;
    if(!i || i===xs.length)return;
    const head=alphaBody(render(root(O.join(xs.slice(0,i)))));
    if(!head)return;
    let j=i;
    while(j<xs.length && point(O.unit(xs[j]),O.alpha))j++;
    let value;
    if(i===j) {
        const n=repeated(xs[i],true);
        if(!n || O.isOmega(n) || i+1!==xs.length)return;
        value=O.multiple(collapse(P.second,head),BigInt(n.value)-1n);
        j++;
    } else {
        const digits=O.join(xs.slice(i,j));
        const power=scalar(powers(digits));
        const exponent=closesDigit(digits) ? O.successor(power) : power;
        const tail=O.terms(exponent).at(-1);
        const finite=tail?.kind==='number' ? tail : O.zero;
        const high=O.isZero(finite) ? exponent : O.join(O.terms(exponent).slice(0,-1));
        value=O.times(collapse(P.second,O.add(head,high)),O.omegaPower(finite));
    }
    const rest=scalar(parameters(O.join(xs.slice(j))));
    return collapse(O.Omega,collapse(O.alpha,O.add(head,value,rest)));
}

export function readReturn(x,read,readPowers,readRest) {
    const body=alphaBody(x);
    if(!body)return;
    const a=O.terms(body);
    for(let i=1;i<a.length;i++) {
        const t=O.unit(a[i]),base=O.baseOf(t);
        if(!principal(base,P.second))continue;
        const head=O.join(a.slice(0,i));
        if(O.compare(head,O.point(2,O.omega))<0 || O.compare(base.argument,head)<0)continue;
        const original=fromParameters(read(O.project(O.Omega,O.project(O.alpha,head))));
        if(!point(original,O.Omega) || !point(original.argument,O.alpha))continue;
        const prefix=original.argument.argument;
        if(!O.terms(prefix).every(higher))continue;
        const e=O.add(O.difference(head,base.argument),O.difference(base,O.log(t)));
        if(O.isZero(e)) {
            if(i+1!==a.length)continue;
            const limit=root(B.sum([prefix,B.apply(O.alpha)]));
            return parameters(iterate(limit,O.natural(O.coefficient(a[i])+1n)));
        }
        if(O.coefficient(a[i])!==1n)continue;
        let digits=fromPowers(readPowers(e));
        if(closesDigit(digits)) {
            if(!O.isSuccessor(e))continue;
            digits=fromPowers(readPowers(O.predecessor(e)));
        }
        const outer=readRest(O.join(a.slice(i+1)));
        const before=parameters(root(B.sum([prefix,digits])));
        return P.call(O.Omega,P.call(O.alpha,P.sum([before.argument.argument,outer])));
    }
}
