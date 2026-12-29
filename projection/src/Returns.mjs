import * as O from './Ordinal.mjs';
import * as B from './Binding.mjs';
import * as P from './Parameters.mjs';
import {secondArgument} from './Higher.mjs';
import {parameters,fromParameters,powers,fromPowers} from './Arguments.mjs';

const lower=B.after(O.Omega,1);
const last=t=>O.unit(O.terms(t).at(-1));
const point=(t,s)=>t.kind==='projected' && !B.comparePoints(t.subscript,s);

// Walk a single right branch. A change of index is made exactly where
// Ω was read, including in an exponent or a subscript of another point.
function replaceIndex(x,replacement,read,closing=false) {
    const trail=[];
    let v=x;
    while(true) {
        if(closing && read && O.same(O.unit(v),O.alpha)) {
            replacement=O.add(O.multiple(O.alpha,O.coefficient(v)-1n),replacement);
            break;
        }
        if(closing && principal(O.baseOf(v),P.second))return;
        if(v.kind==='sum') {trail.push(v);v=v.terms.at(-1);}
        else if(closing && v.kind==='multiple') {trail.push(v);v=O.unit(v);}
        else if(v.kind==='power') {trail.push(v);v=v.exponent;}
        else if(v.kind==='projection') {trail.push(v);v=v.argument;}
        else if(v.kind==='point' && v.level===1 || v.kind==='indexed') {
            if(read ? !closing && O.compare(v,O.Omega)>0 && O.compare(v,P.D)<0 : O.same(v,O.Omega))break;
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
        else if(a.kind==='multiple')v=O.add(O.multiple(O.unit(a),O.coefficient(a)-1n),v);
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

function iterate(limit,n,variant) {
    if(O.isOmega(n))return limit;
    const index=Number(n.value)-1;
    if(index>0xffffffff)throw new RangeError('展开 Ω 下标所需的作用域数超过 JS 数组长度');
    return B.fundamental(limit,index,variant);
}

// The fundamental sequence of C[Ω_ω] under the outer ψ consists of
// C[Ω], C[Ω₂], ... . The copies must contain the *whole* rebound C.
export function readLifted(x,read) {
    const product=readProduct(x,read);
    if(product)return product;
    const closed=replaceIndex(x,O.Omega,true,true);
    if(closed) {
        const u=fromParameters(read(closed.value));
        if(highArgument(u) && openEnd(u.argument) && !point(last(u.argument.argument),lower))
            return parameters(root(B.sum([u.argument.argument,O.one])));
    }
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
const aboveSecond=t=>point(t,P.second) && !O.isZero(t.argument) &&
    B.comparePoints(B.name(O.unit(exposed(t)[0])),P.second)>0;
// Once the coefficient of the M enumeration reaches α₂ it no
// longer indexes that enumeration. Continue in the outer argument.
const lastScale=O.power(P.edge,P.edge);
const afterScale=O.times(lastScale,P.second);
function higher(x) {
    if(!x)return false;
    const t=O.unit(x);
    if(B.name(t).level>O.alpha.level || aboveSecond(t))return true;
    if(!point(t,P.second) || O.isZero(t.argument))return false;
    const start=O.unit(exposed(t)[0]);
    if(!point(start,P.second) || O.isZero(start.argument))return false;
    const value=factorValue(t,P.second,undefined,false);
    return !!value && O.compare(value,afterScale)>=0;
}
const exposed=x=>O.terms(B.body(x));
const collapse=(s,a)=>({kind:'projection',subscript:s,argument:a});

// A free Ω at the end of the outer α argument multiplies its value.
// Closing this occurrence with the same argument gives a power. If
// the occurrence was a factor deeper inside, its local upper value is α.
function highArgument(term) {
    if(!point(term,O.Omega) || !point(term.argument,O.alpha))return;
    const parts=exposed(term.argument);
    if(parts.length && B.comparePoints(B.name(O.unit(parts[0])),O.alpha)>0)return parts;
}

function writeProduct(term,render) {
    const parts=highArgument(term);
    if(!parts || parts.length<2)return;
    const tail=parts.at(-1),finite=tail.kind==='number' ? tail : O.zero;
    const body=O.isZero(finite) ? parts : parts.slice(0,-1);
    const part=body.at(-1),slot=O.unit(part);
    if(!point(slot,lower)) {
        if(!O.isOne(finite) || !openEnd(B.apply(O.alpha,O.join(body))))return;
        const stem=render(root(O.join(body)));
        return replaceIndex(stem,O.alpha,false,true)?.value;
    }
    const copies=O.coefficient(part),arg=slot.argument;
    if(O.isZero(arg) && copies===1n && O.isZero(finite))return;
    if(!O.isZero(arg) && (copies!==1n || !O.isZero(finite)))return;
    const prefix=O.join(body.slice(0,-1));
    let stem=render(root(prefix));
    if(!point(last(prefix),lower) && openEnd(B.apply(O.alpha,prefix)))
        stem=replaceIndex(stem,O.alpha,false,true)?.value ?? stem;
    if(!principal(stem,O.Omega) || !principal(stem.argument,O.alpha))return;
    const b=stem.argument;
    let y;
    if(O.isZero(arg))y=O.isZero(finite) ? O.times(O.power(b,O.natural(copies)),O.Omega) :
        O.times(O.power(b,O.natural(copies+1n)),O.omegaPower(finite));
    else if(O.isOne(arg))y=O.power(b,O.omega);
    else if(point(arg,lower) && O.isZero(arg.argument))y=O.power(b,O.Omega);
    else if(point(arg,B.after(lower,1)) && O.isZero(arg.argument))y=collapse(O.alpha,O.add(b.argument,P.D));
    else if(point(arg,O.alpha) && O.isZero(arg.argument))y=collapse(O.alpha,O.add(b.argument,O.times(P.D,O.omega)));
    if(y)return collapse(O.Omega,y);
}

function readProduct(x,read) {
    if(!principal(x,O.Omega))return;
    const y=x.argument,b=O.baseOf(y);
    if(!principal(b,O.alpha))return;
    const exp=O.terms(O.log(y)),lead=exp[0];
    let stem=b,tail,follow;
    if(principal(y,O.alpha)) {
        const ts=O.terms(y.argument),last=ts.at(-1);
        if(ts.length<2 || O.same(ts[0],P.self))return;
        if(O.same(last,P.D) || O.same(last,O.alpha))tail=B.apply(lower,B.apply(B.after(lower,1)));
        else if(O.same(last,O.times(P.D,O.omega))) {
            if(O.compare(ts[0],P.self)<0)return;
            const branch=readHead(O.unit(ts.at(-2)));
            if(branch && endsAtAlpha(branch))return;
            tail=B.apply(lower,B.apply(O.alpha));
        }
        else return;
        stem=O.project(O.alpha,O.join(ts.slice(0,-1)));
    } else if(O.same(y,O.power(b,O.omega)))tail=B.apply(lower,O.one);
    else if(O.same(y,O.power(b,O.Omega)))tail=B.apply(lower,B.apply(lower));
    else if(O.same(O.unit(lead),b)) {
        const n=O.coefficient(lead),end=exp[1];
        if(exp.length===1 && n===2n) {
            tail=B.apply(lower);
            follow=b;
        } else if(exp.length===2 && n>1n && end.kind==='number')
            tail=B.sum([O.multiple(B.apply(lower),n-1n),end]);
        else if(exp.length===2 && n>1n && O.same(end,O.Omega))
            tail=O.multiple(B.apply(lower),n);
        else if(exp.length===2 && n===1n && principal(end,O.alpha) &&
                O.compare(end.argument,P.self)>=0) {
            tail=B.apply(lower);
            follow=end;
        }
    }
    if(!tail)return;
    const closed=O.project(O.Omega,stem);
    const cut=replaceIndex(closed,O.Omega,true);
    if(cut?.original.kind==='point' && O.isOmega(cut.original.index) &&
       liftedValue(read(cut.value),cut.original.index))return;
    const start=fromParameters(read(closed));
    if(!highArgument(start))return;
    const body=B.apply(O.alpha,B.sum([start.argument.argument,tail]));
    if(!follow)return parameters(B.apply(O.Omega,body));
    const next=follow===stem ? start : fromParameters(read(O.project(O.Omega,follow)));
    if(point(next,O.Omega) && point(next.argument,O.alpha) && B.compare(next.argument,body)<=0)
        return parameters(B.apply(O.Omega,B.sum([body,next.argument])));
}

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
    return endsAtAlpha(v);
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

// The α interval above a higher family is read from α₂. Within a
// higher point A, opening the next α starts the Ω enumeration above A.
// Thus the same child of two different points can have different values.
const beta=O.first(3),initial=O.point(2,O.omega),nextSelf=B.after(P.self,1);
const at=(s,t)=>!B.comparePoints(s,t);

function weight(s,origin) {
    if(B.atStart(s))return O.one;
    if(at(s,lower))return O.Omega;
    if(at(s,O.alpha))return P.D;
    if(at(s,P.self))return P.second;
    if(at(s,P.second))return O.boundary(origin,1);
    if(O.same(origin,P.second)) {
        if(s.level===2 && s.index.kind==='number')return O.boundary(s,1);
        const anchor=B.anchor(s);
        if(anchor?.level===2 && at(s,B.after(anchor,1)))return B.after(anchor,2);
    }
}

function source(base,origin) {
    if(O.isOmega(base))return O.Omega;
    if(O.same(base,O.Omega))return lower;
    if(O.same(base,P.D))return O.alpha;
    if(O.same(base,P.second))return P.self;
    if(O.same(base,O.boundary(origin,1)))return P.second;
    if(O.same(origin,P.second) && base.kind==='point') {
        const t=base.level===1 ? B.anchor(base) : base;
        if(t?.level!==2 || t.index.kind!=='number' || O.compare(t,third)<0)return;
        if(base.level===1 && O.same(base,O.boundary(t,1)))return t;
        if(base.level===2)return B.after(O.point(2,O.predecessor(t.index)),1);
    }
}

const third=B.after(P.second,2);
const nested={slot:B.after(P.second,1)};
const afterOrigin=origin=>O.same(origin,P.second) ? third : O.point(1,O.add(origin,O.natural(2)));

// Successive α points enumerate the Ω points above the local origin.
// The next Ω below that rise denotes the corresponding self-projection.
function raisedFactor(x,origin) {
    const s=B.name(x);
    if(!at(s,O.alpha) && !at(s,P.second))return;
    const anchor=at(s,O.alpha) ? O.alpha : origin;
    if(point(x.argument,beta)) {
        const arg=headValue(x.argument);
        if(!arg)return;
        if(O.compare(anchor,initial)<0)return O.project(B.after(s,2),arg);
        if(arg.kind==='point' && arg.level===2)return O.point(2,O.add(anchor.index,arg.index));
        return;
    }
    let y=x,n=1;
    while(point(y.argument,B.after(y.subscript,2))) {
        y=y.argument;
        n++;
    }
    if(n>1 && O.isZero(y.argument))return O.point(1,O.add(anchor,O.natural(n)));
    if(point(y.argument,B.after(y.subscript,1)) && O.isZero(y.argument.argument)) {
        if(n===1 && at(s,O.alpha))return O.project(P.second,P.second);
        if(n===1 && O.same(anchor,P.second))return O.project(third,third);
        if(O.compare(anchor,initial)>=0)return O.point(2,O.add(anchor.index,O.natural(n)));
        const u=O.point(1,O.add(anchor,O.natural(n+1)));
        return O.project(u,u);
    }
}

function readRise(x,origin) {
    if(x.kind==='projection' && O.compare(x.argument,initial)>=0 &&
       (principal(x,P.second) || principal(x,third) && O.same(origin,P.second))) {
        const arg=readHead(x.argument);
        if(arg && point(arg,beta))return B.apply(principal(x,P.second) ? O.alpha : P.second,arg);
    }
    if(x.kind!=='point')return;
    if(x.level===2 && x.index.kind==='multiple' && O.compare(origin,initial)>=0 &&
       O.same(O.unit(x.index),origin.index)) {
        const inner=O.point(2,O.difference(origin.index,x.index));
        const arg=readHead(inner);
        if(arg && point(arg,beta))return B.apply(P.second,arg);
        return;
    }
    if(x.index.kind!=='sum')return;
    const [base,offset]=x.index.terms;
    if(x.index.terms.length!==2 || offset.kind!=='number')return;
    const def=x.level===1 && O.same(base,O.alpha) ? O.alpha :
        x.level===1 && O.same(base,origin) ||
        x.level===2 && O.compare(origin,initial)>=0 && O.same(base,origin.index) ? P.second : undefined;
    if(!def || x.level===1 && O.isOne(offset))return;
    const n=Number(offset.value);
    if(n>0xffffffff)throw new RangeError('展开 Ω 下标所需的作用域数超过 JS 数组长度');
    const top=n+Number(def.index.value)-1;
    const end=O.point(2,O.natural(top));
    let y=B.apply(end,x.level===1 ? O.zero : B.apply(B.after(end,1)));
    for(let i=top-1;i>=def.index.value;i--)y=B.apply(O.point(2,O.natural(i)),y);
    return y;
}

function factorValue(x,origin,scope,final=true) {
    if(point(x,beta))return headValue(x,scope,final);
    const raised=raisedFactor(x,origin);
    if(raised)return raised;
    const s=B.name(x),arg=B.body(x);
    let base=weight(s,origin);
    if(scope?.current && !B.anchor(scope.current)) {
        if(at(s,scope.next)) {
            if(final && O.isZero(arg)) {
                scope.used=true;
                return collapse(O.alpha,scope.entry);
            }
            base=O.alpha;
        }
        if(at(s,scope.current)) {
            if(O.isZero(arg))return O.Omega;
            if(point(arg,O.alpha)) {
                const body=prefixValue(arg.argument,scope);
                if(body)return O.project(O.alpha,body);
            }
        }
    } else if(!scope?.current && at(s,lower) && (!final || !O.isZero(arg)))base=O.alpha;
    if(!base)return;
    if(!O.isZero(arg) && arg.kind==='projected' && O.isZero(arg.argument) &&
       point(arg,B.after(s,1))) {
        if(at(s,P.self))return scope===nested ? O.project(P.edge,P.edge) : O.boundary(origin,1);
        if(O.same(base,O.alpha))return O.project(P.D,P.D);
    }
    const power=factorExponent(exposed(x),origin,scope,final,s);
    if(power)return O.times(base,O.omegaPower(power));
}

function factorExponent(parts,origin,scope,final,parent) {
    const out=[];
    for(let i=0;i<parts.length;i++) {
        const part=parts[i],child=O.unit(part),n=O.coefficient(part);
        if(parent && B.comparePoints(B.name(child),parent)>0)return;
        const open=final && i+1===parts.length;
        const value=factorValue(child,origin,scope,open);
        if(!value)return;
        if(open && n>1n && point(child,scope?.next ?? lower) && O.isZero(child.argument))
            out.push(O.multiple(O.alpha,n-1n),value);
        else out.push(O.multiple(value,n));
    }
    return O.add(...out);
}

function readFactor(x,origin,scope) {
    const rise=readRise(x,origin);
    if(rise)return rise;
    const base=O.baseOf(x);
    let s=source(base,origin);
    const local=scope?.current && !B.anchor(scope.current);
    if(O.same(base,O.alpha))s=local ? scope.next : lower;
    if(local) {
        if(O.same(base,O.Omega))s=scope.current;
        if(principal(x,O.alpha)) {
            if(O.compare(x.argument,scope.entry)>=0) {
                if(scope.used)return;
                const follow=O.difference(scope.entry,x.argument);
                if(!O.isZero(follow))scope.follow=follow;
                scope.used=true;
                return B.apply(scope.next);
            }
            const body=readPrefix(x.argument,undefined,scope);
            if(body)return B.apply(scope.current,B.apply(O.alpha,body));
        }
    }
    if(x.kind==='projection' && O.same(x.subscript,x.argument)) {
        const bound=x.subscript;
        const parent=scope===nested && O.same(bound,P.edge) ? P.self :
            O.same(bound,P.D) ? (local ? scope.next : lower) :
            O.same(bound,P.second) ? O.alpha :
            O.same(bound,afterOrigin(origin)) ? P.second : undefined;
        if(parent)return B.apply(parent,B.apply(B.after(parent,1)));
    }
    if(!s && base.kind==='point' && base.level===2 && O.compare(base,initial)>=0)
        return readHead(x,scope);
    if(!s)return;
    const exponent=B.atStart(s) ? O.log(x) : O.difference(base,O.log(x));
    const children=[];
    for(const part of O.terms(exponent)) {
        const y=readFactor(O.unit(part),origin,scope);
        if(!y || B.comparePoints(B.name(y),s)>0)return;
        children.push(O.multiple(y,O.coefficient(part)));
    }
    return B.apply(s,B.sum(children));
}

// Once an α enumeration has crossed its own upper endpoint, read
// the next pair of points in the enclosing argument. Each further
// rise replaces the leading pair, without adding an extra factor.
function readHigherPoint(x,scope) {
    let base=O.baseOf(x);
    // At the outside ψ, Ω_{α_{n+1}+1} can already have folded to
    // Ω_{α_n+2}. Restore its binder only when reading a closed return.
    const owner=base.kind==='point' && base.level===1 && B.anchor(base);
    if(owner?.level===2 && owner.index.kind==='number' && !O.isOne(owner.index) &&
       O.same(base,B.after(owner,1))) {
        const power=O.difference(base,O.log(x));
        base=O.boundary(B.after(owner,2),1);
        x=O.times(base,O.omegaPower(power));
    }
    const s=source(base,P.second);
    if(!s || B.comparePoints(s,P.second)<=0)return;
    const p=O.difference(base,O.log(x));
    let t;
    if(s.level===1 && !O.isZero(p) && O.compare(p,base)<0) {
        const extra=readFactors(p,P.second,scope);
        if(!extra)return;
        t=B.sum([B.apply(s),extra]);
    } else t=readFactor(x,P.second,scope);
    if(!t)return;
    const anchor=B.anchor(s) ?? O.point(2,O.predecessor(s.index));
    for(let n=BigInt(anchor.index.value);n>1n;n--)t=B.apply(O.point(2,O.natural(n)),t);
    return t;
}

const seriesEdge=O.boundary(beta,2);
const seriesLow=O.boundary(beta,1);
const insideBeta=x=>point(x,beta) && !O.isZero(x.argument);
const leafOf=t=>{while(!O.isZero(B.body(t)))t=last(B.body(t));return t;};

const secondBeta=B.after(beta,3);

// The three possible successors of β_n start the β, Ω and α
// enumerations at the same new bound β_{n+1}.
function seriesWeight(s) {
    const owner=s.level===1 ? B.anchor(s) : s;
    const above=owner && B.anchor(owner);
    if(s.level===3 && s.index.kind==='number' && !O.isOne(s.index))return O.boundary(s,2);
    if(above?.level!==3 || above.index.kind!=='number' || !at(s,B.after(above,s.level)))return;
    const next=B.after(above,3);
    return s.level===1 ? next : O.boundary(next,1);
}

function seriesSource(b) {
    if(b.kind!=='point')return;
    const bound=b.level===3 ? b : B.anchor(b);
    if(bound?.level!==3 || bound.index.kind!=='number' || O.isOne(bound.index))return;
    const owner=O.point(3,O.predecessor(bound.index));
    const s=B.after(owner,b.level===3 ? 1 : b.level+1);
    if(O.same(b,seriesWeight(s)))return {owner,s};
}

function seriesHead(parts) {
    let owner=beta;
    while(parts.length===1 && point(parts[0],B.after(owner,3)) && !O.isZero(parts[0].argument)) {
        const next=exposed(parts[0]);
        if(B.comparePoints(B.name(O.unit(next[0])),parts[0].subscript)<=0)break;
        owner=parts[0].subscript;
        parts=next;
    }
    return parts;
}

const thirdEdge=O.boundary(third,1);
function upperEdge(b) {
    if(b.kind!=='point' || b.level!==1)return false;
    const host=B.anchor(b);
    return host?.level===2 && host.index.kind==='number' && O.compare(host,third)>=0 &&
        O.same(b,O.boundary(host,1));
}

// A bound must see the upper point before its argument is lowered.
// A successor below that point still contributes an ω factor.
export function scopedProject(s,a) {
    if(s.kind!=='point')return O.project(s,a);
    if(O.same(s,O.alpha) && a.kind==='projection' && O.same(a.subscript,a.argument)) {
        const folded=foldedPower(a.subscript);
        if(folded)return O.project(s,O.project(P.second,folded));
    }
    if(s.level===2) {
        if(!((O.same(s,O.alpha) || O.same(s,P.second)) && upperEdge(O.baseOf(O.unit(O.terms(a)[0] ?? O.zero))) ||
            O.same(s,third) && O.compare(a,third)>=0))return O.project(s,a);
    } else if(s.level!==3 || !(O.same(s,beta) || O.same(s,secondBeta)) ||
              O.compare(a,secondBeta)<0)return O.project(s,a);
    const parts=O.terms(a);
    let i=parts.length;
    while(i && O.compare(parts[i-1],s)<0)i--;
    return O.times(collapse(s,O.join(parts.slice(0,i))),O.omegaPower(O.join(parts.slice(i))));
}

// A terminal Ω_{α+2} is open one family above Ω₂. Inside the current
// product it takes the current leading value. At the right edge the
// next β summand supplies that value instead.
function seriesExponent(parts,origin,scope,final,link) {
    const out=[];
    const inner=scope===nested && origin!==beta;
    const marker=inner ? nested.slot : P.self;
    for(let i=0;i<parts.length;i++) {
        const term=parts[i],x=O.unit(term),n=O.coefficient(term);
        const end=i+1===parts.length;
        let value;
        if(point(x,marker)) {
            if(O.isZero(x.argument)) {
                if(n>1n)out.push(O.multiple(origin,n-1n));
                if(!end)value=origin;
                else if(link) {
                    link.used=true;
                    value=link.value;
                } else value=inner ? third : P.second;
                out.push(value);
                continue;
            }
            if(point(O.unit(x.argument),B.after(marker,1)) && O.isZero(O.unit(x.argument).argument)) {
                value=origin===beta ? O.multiple(beta,O.coefficient(x.argument)) : O.boundary(origin,1);
            } else {
                const e=seriesExponent(exposed(x),origin,scope,final && end,end ? link : undefined);
                if(e)value=O.times(origin,O.omegaPower(e));
            }
        } else if(origin===beta && B.comparePoints(B.name(x),beta)>=0) {
            const base=point(x,beta) ? seriesEdge : seriesWeight(x.subscript);
            if(!base)return;
            const e=seriesExponent(exposed(x),origin,scope,final && end,end ? link : undefined);
            if(e)value=O.times(base,O.omegaPower(e));
        } else if(inner && point(x,third) && O.isZero(x.argument)) {
            value=O.boundary(origin,1);
        } else value=factorValue(x,inner ? P.second : origin,scope,final && end);
        if(!value)return;
        if(final && end && n>1n && point(x,scope?.next ?? lower) && O.isZero(x.argument))
            out.push(O.multiple(O.alpha,n-1n),value);
        else out.push(O.multiple(value,n));
    }
    return O.add(...out);
}

// The argument of ψ_β starts at α_{β+1}·ω. A run of β children
// contributes the exponent. A further β leaf closes that exponent.
function seriesDigits(parts,scope,final,link) {
    const digits=[];
    let i=0,closes=false;
    while(i<parts.length && point(O.unit(parts[i]),beta)) {
        const child=O.unit(parts[i]),end=i+1===parts.length;
        const slot=end ? link : {value:beta};
        const value=seriesExponent(exposed(child),beta,scope,final && end,slot);
        if(!value)return;
        digits.push(O.multiple(O.omegaPower(value),O.coefficient(parts[i])));
        if(insideBeta(child))closes=point(leafOf(child),beta);
        i++;
        if(slot?.used && !end && O.isOne(parts[i]))i++;
    }
    if(closes)digits.push(O.one);
    return {power:O.add(...digits),i};
}

function seriesStart(parts,scope,final,link) {
    let k=0;
    while(k<parts.length && B.comparePoints(B.name(O.unit(parts[k])),beta)>0)k++;
    const digits=seriesDigits(parts.slice(k),scope,final,link);
    if(!digits)return;
    let argument;
    if(!k) {
        argument=O.times(seriesEdge,O.omegaPower(O.add(O.one,digits.power)));
    } else {
        const upper=seriesHead(parts.slice(0,k));
        const head=seriesExponent(upper,beta,scope,final && k===parts.length);
        if(!head)return;
        const closes=B.name(leafOf(O.unit(upper.at(-1)))).level===beta.level;
        const power=O.add(closes ? O.one : O.zero,digits.power);
        argument=O.isZero(power) ? head : O.add(head,scopedProject(secondBeta,O.add(head,power)));
    }
    return {base:scopedProject(beta,argument),argument,i:k+digits.i};
}

function betaBase(parts,scope,final,link) {
    const first=seriesStart(parts,scope,final,link);
    if(!first)return;
    let {base,argument,i}=first;
    if(scope!==nested && (principal(base,beta) || base.kind==='indexed')) {
        const start=i;
        while(i<parts.length) {
            const part=O.unit(parts[i]);
            if(!point(part,P.second) && !(point(part,P.self) && point(O.unit(part.argument),nextSelf)))break;
            i++;
        }
        if(start<i) {
            const tail=seriesExponent(parts.slice(start,i),beta,scope,final && i===parts.length);
            if(!tail)return;
            argument=O.add(argument,tail);
            base=scopedProject(beta,argument);
        }
    }
    return {base,argument,i};
}

function betaValue(x,scope,final,link) {
    const parts=exposed(x),first=betaBase(parts,scope,final,link);
    if(!first)return;
    const {base,i}=first;
    const power=seriesExponent(parts.slice(i),base,scope,final,link);
    if(power)return O.times(base,O.omegaPower(power));
}

function headValue(x,scope,final=true,link) {
    if(aboveSecond(x)) {
        let t=x;
        while(t.argument.kind==='projected' && point(t.argument,B.after(t.subscript,2)) &&
              !O.isZero(t.argument.argument) &&
              B.comparePoints(B.name(O.unit(exposed(t.argument)[0])),t.argument.subscript)>0)t=t.argument;
        const parts=exposed(t);
        if(parts.length>1 && B.name(O.unit(parts[0])).level===1) {
            const start=factorValue(O.unit(parts[0]),P.second,scope,false);
            const exp=factorExponent(parts.slice(1),P.second,scope,final);
            if(start && exp)return O.times(O.multiple(start,O.coefficient(parts[0])),O.omegaPower(exp));
            return;
        }
        let k=0;
        while(k<parts.length && B.comparePoints(B.name(O.unit(parts[k])),P.second)>0)k++;
        if(k && k<parts.length && point(O.unit(parts[0]),third)) {
            const head=factorExponent(parts.slice(0,k),P.second,scope,false);
            const low=factorExponent(parts.slice(k),P.second,scope,final);
            if(head && low)return O.add(head,collapse(third,O.add(head,low)));
        }
        return factorExponent(parts,P.second,scope,final);
    }
    if(!point(x,beta))return factorValue(x,P.second,scope,final);
    return betaValue(x,scope,final,link);
}

function readFactors(x,origin,scope) {
    const parts=[];
    for(const t of O.terms(x)) {
        const y=readFactor(O.unit(t),origin,scope);
        if(!y)return;
        parts.push(O.multiple(y,O.coefficient(t)));
    }
    return B.sum(parts);
}

function readSeriesExponent(t,origin,scope,link,inside=false) {
    const parts=O.terms(t),out=[];
    const local=scope===nested && origin!==beta;
    const marker=local ? nested.slot : P.self;
    for(let i=0;i<parts.length;i++) {
        const part=parts[i],x=O.unit(part),b=O.baseOf(x),n=O.coefficient(part);
        const end=i+1===parts.length;
        let u;
        const high=origin===beta && seriesSource(b);
        if(inside && O.same(x,beta)) {
            out.push(B.apply(P.self,O.multiple(B.apply(nextSelf),n)));
            continue;
        }
        if(high) {
            const shift=O.difference(b,O.log(x));
            const extra=readSeriesExponent(shift,origin,scope,end ? link : undefined);
            if(!extra)return;
            u=B.apply(high.s,extra);
            for(let n=BigInt(high.owner.index.value);n>1n;n--)u=B.apply(O.point(3,O.natural(n)),u);
        } else if(O.same(b,origin) || origin===beta && O.same(b,seriesEdge)) {
            const s=O.same(b,origin) ? marker : beta;
            const shift=O.difference(b,O.log(x));
            const extra=readSeriesExponent(shift,origin,scope,end ? link : undefined);
            if(!extra)return;
            if(end && O.isZero(extra) && s===marker && link)link.target=origin;
            u=B.apply(s,extra);
        } else if(end && link && O.compare(x,initial)>=0 && O.compare(x,origin)<0 &&
                  (x.kind==='point' && x.level===2 || principal(x,beta) || x.kind==='indexed') && n===1n) {
            link.target=x;
            u=B.apply(marker);
        } else if(local && O.same(x,O.boundary(origin,1))) {
            u=B.apply(third);
        } else if(origin===beta && principal(x,seriesLow) && O.same(x.argument,seriesLow)) {
            u=B.apply(P.self,B.apply(nextSelf));
        } else u=readFactor(x,local ? P.second : origin,scope);
        if(!u)return;
        out.push(O.multiple(u,n));
    }
    return B.sum(out);
}

function seriesArgument(b) {
    if(principal(b,beta))return b.argument;
    if(b.kind==='indexed' && b.name==='αfp')return O.times(O.times(seriesEdge,beta),b.index);
    if(b.kind!=='point' || b.level!==2 || O.compare(b,initial)<0)return;
    if(!O.same(O.omegaPower(O.log(b.index)),b.index))return;
    return O.times(seriesEdge,b.index);
}

function readBeta(x,base,scope,link) {
    const argument=seriesArgument(base);
    if(!argument)return;
    const terms=O.terms(argument),main=terms[0];
    if(!main)return;
    const out=[];
    let power=O.zero,k=0;
    if(O.compare(main,secondBeta)>=0) {
        while(k<terms.length && O.compare(terms[k],secondBeta)>=0)k++;
        const head=O.join(terms.slice(0,k));
        const high=readSeriesExponent(head,beta,scope);
        if(!high)return;
        out.push(high);
        const closes=B.name(leafOf(last(high))).level===beta.level;
        const term=terms[k],returned=term && O.baseOf(O.unit(term));
        if(returned && principal(returned,secondBeta) && O.compare(returned.argument,head)>=0) {
            if(O.coefficient(term)!==1n)return;
            power=O.add(O.difference(head,returned.argument),O.difference(returned,O.log(term)));
            k++;
        }
        if(closes) {
            if(O.isZero(power))return;
            power=O.difference(O.one,power);
        }
    } else {
        if(!O.same(O.baseOf(main),seriesEdge) || O.coefficient(main)!==1n)return;
        power=O.difference(O.one,O.difference(seriesEdge,O.log(main)));
        k++;
    }
    if(O.compare(power,seriesEdge)>=0 && O.isSuccessor(power))power=O.predecessor(power);
    const digits=O.terms(power);
    let finish=false;
    for(let i=0;i<digits.length;i++) {
        const t=digits[i],current={};
        const body=readSeriesExponent(O.log(O.unit(t)),beta,scope,current);
        if(!body)return;
        out.push(O.multiple(B.apply(beta,body),O.coefficient(t)));
        if(current.target && i+1===digits.length) {
            if(current.target===beta)finish=true;
            else if(link)link.target=current.target;
            else return;
        }
    }
    if(terms.length>k) {
        const inner=readSeriesExponent(O.join(terms.slice(k)),beta,scope,undefined,true);
        if(!inner)return;
        out.push(inner);
        finish=false;
    }
    const extra=readSeriesExponent(O.difference(base,O.log(x)),base,scope,link);
    if(!extra)return;
    if(finish && O.isZero(extra))out.push(O.one);
    return B.apply(beta,B.sum([...out,extra]));
}

function readHead(x,scope,link) {
    let base=O.baseOf(x);
    if(O.compare(base,initial)<0) {
        if(scope===nested)return readFactor(x,P.second,scope);
        if(O.compare(base,P.edge)>0)return readHigherPoint(x,scope);
        const y=readFactor(x,P.second,scope);
        if(y && (point(y,P.self) || point(y,P.second)))return y;
        return;
    }
    if(base.kind==='point' && base.level===1 && base.index.kind==='sum')base=base.index.terms[0];
    if(base.kind==='point' && base.level===2 &&
       (base.index.kind==='sum' || base.index.kind==='multiple'))base=O.point(2,O.unit(O.terms(base.index)[0]));
    return readBeta(x,base,scope,link);
}

const endsAtAlpha=x=>B.name(leafOf(x)).level===O.alpha.level;

// Re-entering α₂ under β binds the two points opened by α. When
// the argument reaches the next α point it replaces the earlier
// prefix. Otherwise it is still protected by ψ_{α₃}.
function readBound(head,read) {
    const terms=O.terms(head);
    if(!terms.length || O.compare(terms[0],initial)<0)return;
    let k=0;
    while(k<terms.length && O.compare(terms[k],initial)>=0)k++;
    let outer,inside,n=k;
    const tail=terms[k] && O.unit(terms[k]),projected=tail && O.baseOf(tail);
    if(projected && principal(projected,third) && O.coefficient(terms[k])===1n) {
        outer=O.join(terms.slice(0,k));
        inside=O.add(projected.argument,O.difference(projected,O.log(tail)));
        n++;
    } else {
        while(n<terms.length && O.compare(terms[n],third)>=0)n++;
        inside=O.join(terms.slice(0,n));
        if(n>k)outer=O.join(terms.slice(0,k));
        for(let i=0;i<k;i++) {
            const t=O.unit(terms[i]),base=O.baseOf(t);
            if(!seriesArgument(base))continue;
            const shift=O.terms(O.difference(base,O.log(t)));
            const j=shift.findIndex(a=>O.compare(a,P.second)>=0 && O.compare(a,initial)<0);
            if(j<0)continue;
            const cut=O.times(base,O.omegaPower(O.add(...shift.slice(0,j),P.second)));
            if(i+1<n || O.coefficient(terms[i])>1n || !O.same(t,cut))
                outer=O.join([...terms.slice(0,i),cut]);
            break;
        }
    }
    if(!outer)return;
    const prefix=readPlainPrefix(outer,read),inner=readPlainPrefix(inside,undefined,nested);
    if(!prefix || !inner || B.comparePoints(B.name(O.unit(O.terms(inner)[0])),P.second)<=0)return;
    const suffix=readFactors(O.join(terms.slice(n)),P.second);
    if(!suffix)return;
    return B.sum([prefix,B.apply(P.second,inner),suffix]);
}

// A sum inside the higher enumeration stays in that enumeration.
// A new copy of the outer call re-enters at the next bound instead.
function readUpper(head) {
    const parts=O.terms(head);
    if(!parts.length)return;
    const base=O.baseOf(O.unit(parts[0]));
    if(!upperEdge(base) && !(base.kind==='point' && base.level===2 &&
       base.index.kind==='number' && O.compare(base,third)>0))return;
    let k=1;
    while(k<parts.length && O.compare(parts[k],third)>=0)k++;
    const argument=O.join(parts.slice(0,k));
    let first=readFactors(argument,P.second);
    if(!first)return;
    const owner=base.level===1 ? B.anchor(base) : base;
    const level=BigInt(owner.index.value);
    let next=O.zero;
    if(k<parts.length && level===3n) {
        const term=O.unit(parts[k]),b=O.baseOf(term);
        if(principal(b,third)) {
            const v=O.add(b.argument,O.difference(b,O.log(term)));
            if(O.compare(v,argument)>0) {
                const low=readFactors(O.difference(argument,v),P.second);
                if(!low || O.coefficient(parts[k])!==1n)return;
                first=B.sum([first,low]);
            } else {
                const inner=readFactors(v,P.second);
                if(!inner)return;
                next=O.multiple(B.apply(P.second,inner),O.coefficient(parts[k]));
            }
            k++;
        }
    }
    const suffix=readFactors(O.join(parts.slice(k)),P.second);
    if(!suffix)return;
    for(let n=level-1n;n>1n;n--)first=B.apply(O.point(2,O.natural(n)),first);
    return B.sum([first,next,suffix]);
}

function readPrefix(head,read,scope) {
    if(!scope) {
        const bound=readUpper(head) ?? readBound(head,read);
        if(bound)return bound;
    }
    return readPlainPrefix(head,read,scope);
}

function readPlainPrefix(head,read,scope) {
    const out=[];
    let follow;
    for(const term of O.terms(head)) {
        const a=O.unit(term),link={};
        let branch=readHead(a,scope,link);
        if(!branch && !read)return;
        if(!branch) {
            const call=fromParameters(read(O.project(O.Omega,O.project(O.alpha,a))));
            if(!point(call,O.Omega) || !point(call.argument,O.alpha))return;
            branch=call.argument.argument;
            if(branch.kind!=='projected' || !higher(branch))return;
        }
        if(!out.length && scope!==nested && !higher(branch))return;
        if(follow && B.compare(branch,follow)<=0)out.push(follow);
        follow=undefined;
        out.push(O.multiple(branch,O.coefficient(term)));
        if(link.target) {
            follow=readHead(link.target,scope);
            if(!follow || !point(follow,beta))return;
        }
    }
    if(follow)out.push(follow);
    return B.sum(out);
}

function followingPoint(x,y,scope) {
    if(!point(x,beta) || !point(y,beta) || !point(leafOf(x),scope?.slot ?? P.self))return;
    const parts=exposed(y),next=betaBase(parts,scope);
    if(next)return {value:next.base,whole:next.i===parts.length};
}

function prefixValue(t,scope,final=true,render) {
    const parts=O.terms(t),out=[];
    let consumed=false;
    for(let i=0;i<parts.length;i++) {
        const part=parts[i],x=O.unit(part),n=O.coefficient(part)-BigInt(consumed);
        consumed=false;
        if(!n)continue;
        const open=final && i+1===parts.length;
        if(!scope && out.length && aboveSecond(x) && O.compare(out[0],thirdEdge)>=0) {
            const inside=prefixValue(x.argument,nested,open);
            if(!inside || n!==1n)return;
            if(O.compare(inside,O.add(...out,third))<0)out.push(collapse(third,inside));
            else {
                out.length=0;
                out.push(inside);
            }
            continue;
        }
        const link=!scope?.current && i+1<parts.length ? followingPoint(x,O.unit(parts[i+1]),scope) : undefined;
        let v=headValue(x,scope,open,link);
        if(!v && render && higher(x))v=alphaBody(render(root(x)));
        if(!v)return;
        if(!scope && n>1n && aboveSecond(x) && O.compare(v,thirdEdge)>=0) {
            out.push(v,O.multiple(collapse(third,v),n-1n));
        } else if(n>1n && (open || point(x,beta))) {
            const earlier=headValue(x,scope,false,scope?.current ? undefined : followingPoint(x,x,scope));
            if(!earlier)return;
            out.push(O.multiple(earlier,n-1n),v);
        } else out.push(O.multiple(v,n));
        consumed=link?.used && link.whole || false;
    }
    return O.add(...out);
}

function endsAt(t,s) {
    while(!O.isZero(t)) {
        const x=last(t);
        if(O.isZero(B.body(x)))return point(x,s);
        t=B.body(x);
    }
    return false;
}

// Inside ψ_{α₂} the open occurrence still denotes ψ_α of the
// enclosing prefix. A successor closes it to α. Repeated α calls
// substitute the preceding value at this position, not a coefficient.
function writeLayer(tail,head,scope) {
    if(O.isZero(tail))return O.times(P.D,O.omega);
    const parts=O.terms(tail);
    let k=parts.length;
    while(k && B.name(O.unit(parts[k-1])).level===1 && !B.anchor(B.name(O.unit(parts[k-1]))))k--;
    const body=O.join(parts.slice(0,k));
    if(!k)return;
    const argument=prefixValue(body,scope,k===parts.length);
    if(!argument || O.compare(argument,third)<0 || O.compare(argument,head)>=0)return;
    let shift=factorExponent(parts.slice(k),P.second,scope,true);
    if(!shift)return;
    if(parts[k]?.kind==='number' && endsAt(body,scope.next))shift=O.predecessor(shift);
    return O.times(collapse(P.second,argument),O.omegaPower(shift));
}

function readLayer(v,scope,read) {
    const base=O.baseOf(v);
    if(!principal(base,P.second))return;
    const argument=readPrefix(base.argument,read,scope);
    if(!argument)return;
    const closes=!scope.used && endsAt(argument,scope.next);
    const shift=O.difference(base,O.log(v));
    const extra=readFactors(shift,P.second,scope);
    if(!extra || O.terms(extra).some(t=>B.name(O.unit(t)).level!==1))return;
    const unit=closes && extra.kind==='number' ? O.one : O.zero;
    return B.sum([argument,unit,extra]);
}

// A completed return reopens the lower point and then the α family.
// Replacing that pair by the original α leaf recovers the upper term.
// A fresh lower point starts the next copy. Reusing the current point
// instead builds α inside the same ψ_{α₂}.
function writeReopened(term) {
    const path=B.spine(term);
    for(let i=2;i+1<path.length;i++) {
        const x=path[i],y=path[i+1];
        if(x.point.level!==1 || y.point.level!==2 ||
           !at(B.after(x.point,2),y.point))continue;
        const limit=B.enclose(path,B.sum([x.before,B.apply(y.point)]),0,i-1);
        const prefix=limit.argument.argument;
        if(B.comparePoints(B.name(last(prefix)),O.alpha)<=0)continue;
        const head=prefixValue(prefix);
        if(!head)continue;
        const source=B.outside(B.spine(limit),i);
        if(source<0 || !at(B.after(path[source].point,1),x.point))continue;
        let j=i;
        while(j+i+1<path.length && at(path[j+i].point,B.after(path[j+source].point,1)) &&
              path[j+i+1].point.level===2)j+=i;
        const copies=O.multiple(collapse(P.second,head),BigInt(j/i-1));
        const entry=O.add(head,copies),next=B.after(path[j+source].point,1);
        const slots=O.terms(B.enclose(path,O.zero,j+1));
        let value=O.zero;
        for(let k=slots.length-1;k>=0;k--) {
            const slot=O.unit(slots[k]);
            if(!point(slot,path[j+1].point))return;
            for(let n=O.coefficient(slots[k]);n>0n;n--) {
                const scope={current:path[j].point,next,entry:O.add(entry,value)};
                const layer=writeLayer(slot.argument,head,scope);
                if(!layer || !scope.used && !O.isZero(value))return;
                value=layer;
            }
        }
        return collapse(O.Omega,collapse(O.alpha,O.add(entry,value)));
    }
}

function readReopened(prefix,head,tail,read) {
    if(!tail.length || tail.length>2 || !endsAtAlpha(last(prefix)))return;
    const part=tail.at(-1),v=O.unit(part),base=O.baseOf(v);
    const start=O.same(v,O.times(P.D,O.omega)) && O.coefficient(part)===1n;
    if(!start && !(principal(base,P.second) && O.compare(base.argument,head)<0))return;
    let n=1n;
    if(tail.length===2) {
        const t=O.unit(tail[0]);
        if(!principal(t,P.second) || !O.same(t.argument,head))return;
        n+=O.coefficient(tail[0]);
    }
    const limit=root(prefix),width=B.spine(limit).length-1;
    const copy=iterate(limit,O.natural(n+1n),'alter');
    const path=B.spine(copy),i=Number(n)*width;
    if(!path[i+1] || path[i+1].point.level!==2)return;
    if(O.coefficient(part)!==1n)return;
    const layers=[];
    const entry=O.add(head,...tail.slice(0,-1));
    let value=v;
    do {
        const scope={current:path[i].point,next:path.at(-1).point,entry};
        const body=O.same(value,O.times(P.D,O.omega)) ? O.zero : readLayer(value,scope,read);
        if(!body)return;
        B.append(layers,B.apply(path[i+1].point,body));
        value=scope.follow;
    } while(value);
    return parameters(B.enclose(path,O.join(layers),0,i));
}

// The leading run at α₂ is an enumeration inside ψ_{α₂}. The next
// α calls are powers of that value. A leaf at α contributes one ω
// factor, including the very first leaf of a run.
function digitPower(digits,closes) {
    const e=scalar(powers(digits));
    return O.add(closes ? O.one : O.zero,closesDigit(digits) ? O.successor(e) : e);
}

function readDigits(e,closes,readPowers) {
    if(closes && O.isZero(e))return;
    const power=closes ? O.difference(O.one,e) : e;
    const digits=fromPowers(readPowers(power));
    if(!closesDigit(digits))return digits;
    if(O.isSuccessor(power))return fromPowers(readPowers(O.predecessor(power)));
}

const firstFixed=O.times(P.edge,P.second);
const firstInaccessible=O.power(P.edge,O.natural(2));
const fixed=x=>x.kind==='indexed' && x.name==='OFP';
const inaccessible=x=>x.kind==='indexed' && x.name==='I';

// The endpoint of the preceding power may be written as the next
// point or its self-projection. Only an isolated endpoint folds.
// A following ω instead belongs to the next enumeration.
function foldedPower(x) {
    if(!principal(x,P.second) && !inaccessible(x))return;
    const arg=secondArgument(x);
    if(!arg || arg.kind!=='power' || !O.same(O.baseOf(arg),P.edge))return;
    const {quotient,rest}=O.divide(O.log(arg),P.edge);
    if(!O.isZero(rest) || !O.isSuccessor(quotient) || O.isOne(quotient))return;
    return O.times(O.power(P.edge,O.predecessor(quotient)),P.second);
}

function writeInterval(xs) {
    let i=0,base,closes=false;
    const first=O.unit(xs[0]);
    if(point(first,P.self)) {
        if(O.coefficient(xs[0])!==1n)return;
        if(point(first.argument,nextSelf) || point(first.argument,P.second)) {
            if(xs.length!==1 || !O.isZero(first.argument.argument))return;
            return O.add(P.self,point(first.argument,nextSelf) ? P.D : O.times(P.D,O.omega));
        }
        if(!O.isZero(first.argument))return;
        base=P.second;
        i++;
    } else if(point(first,P.second)) {
        const parts=[];
        while(i<xs.length && point(O.unit(xs[i]),P.second)) {
            const t=O.unit(xs[i]);
            if(!O.isZero(t.argument) && B.comparePoints(B.name(O.unit(exposed(t)[0])),P.second)>0)return;
            const v=factorValue(t,P.second,undefined,i+1===xs.length);
            if(!v || O.compare(v,P.edge)<0)return;
            parts.push(O.multiple(v,O.coefficient(xs[i])));
            i++;
        }
        const argument=O.add(...parts);
        base=O.project(P.second,argument);
        closes=endsAtAlpha(O.unit(xs[i-1]));
        // An isolated fixed point folds at the outer ψ. Multiplication
        // inside this argument keeps the two enumerations separate.
        if(i===xs.length && !closes && fixed(base)) {
            const {quotient,rest}=O.divide(argument,firstInaccessible);
            if(O.same(rest,firstFixed))base=O.project(P.second,O.times(firstInaccessible,O.successor(quotient)));
        }
    } else return;
    let j=i;
    while(j<xs.length && point(O.unit(xs[j]),O.alpha))j++;
    if(j<xs.length && B.comparePoints(B.name(O.unit(xs[j])),O.alpha)>0)return;
    let shift=digitPower(O.join(xs.slice(i,j)),closes);
    if(O.same(base,P.second))shift=O.mapArithmetic(shift,t=>
        principal(t,P.second) && O.same(t.argument,P.second) ? P.second : t);
    const rest=scalar(parameters(O.join(xs.slice(j))));
    return O.add(O.times(base,O.omegaPower(shift)),rest);
}

function readInterval(body,readPowers,readRest) {
    const parts=O.terms(body),term=parts[0];
    if(!term || O.coefficient(term)!==1n)return;
    const base=O.baseOf(term),shift=O.difference(base,O.log(term));
    let prefix,closes=false;
    if(O.same(base,P.second))prefix=B.apply(P.self);
    else {
        if(O.compare(base,P.self)<0 || O.compare(base,P.second)>=0)return;
        let argument=secondArgument(base);
        if(!argument || O.compare(argument,P.edge)<0)return;
        if(parts.length===1 && O.isZero(shift) && principal(base,P.second))
            argument=foldedPower(base) ?? argument;
        if(inaccessible(base) && O.isZero(shift)) {
            const {quotient,rest}=O.divide(argument,firstInaccessible);
            if(O.isSuccessor(quotient) && O.isZero(rest))
                argument=O.add(O.times(firstInaccessible,O.predecessor(quotient)),firstFixed);
        }
        prefix=readFactors(argument,P.second);
        if(!prefix || O.terms(prefix).some(t=>!point(O.unit(t),P.second)))return;
        closes=endsAtAlpha(last(prefix));
        if(closes && O.isZero(shift) && O.same(base,P.self)) {
            const rest=O.join(parts.slice(1));
            const next=O.same(rest,O.times(P.D,O.omega)) ? P.second :
                O.isZero(rest) || O.same(rest,P.D) || O.same(rest,O.alpha) ? nextSelf : undefined;
            if(next)return parameters(root(B.apply(P.self,B.apply(next))));
        }
    }
    const digits=readDigits(shift,closes,readPowers);
    if(!digits)return;
    const rest=readRest(O.join(parts.slice(1)));
    const before=parameters(root(B.sum([prefix,digits])));
    return P.call(O.Omega,P.call(O.alpha,P.sum([before.argument.argument,rest])));
}

// A higher family changes the starting value of the next α projection.
// Its common prefix stays outside as well as inside the returned point.
export function writeReturn(term,render) {
    if(!point(term,O.Omega) || !point(term.argument,O.alpha))return;
    const product=writeProduct(term,render);
    if(product)return product;
    const xs=exposed(term.argument);
    if(!xs.length)return;
    if(!higher(xs[0])) {
        const value=writeInterval(xs);
        if(value)return collapse(O.Omega,collapse(O.alpha,value));
        return;
    }
    const reopened=writeReopened(term);
    if(reopened)return reopened;
    let i=0;
    while(i<xs.length && B.comparePoints(B.name(O.unit(xs[i])),O.alpha)>0)i++;
    const head=prefixValue(O.join(xs.slice(0,i)),undefined,i===xs.length,xs.length>1 ? render : undefined);
    if(!head)return;
    const closes=endsAtAlpha(O.unit(xs[i-1]));
    let j=i;
    while(j<xs.length && point(O.unit(xs[j]),O.alpha))j++;
    let value=O.zero;
    const n=i===j && xs[i] && repeated(xs[i],true);
    if(n && !O.isOmega(n) && i+1===xs.length) {
        const unit=collapse(P.second,head);
        value=O.multiple(closes ? O.times(unit,O.omega) : unit,BigInt(n.value)-1n);
        j++;
    } else if(i<j || closes) {
        const digits=O.join(xs.slice(i,j));
        const exponent=digitPower(digits,closes);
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
    if(O.compare(body,P.edge)<=0)return readInterval(body,readPowers,readRest);
    const a=O.terms(body);
    let i=0;
    while(i<a.length && O.compare(O.unit(a[i]),P.second)>=0)i++;
    if(!i)return;
    const head=O.join(a.slice(0,i));
    let prefix=readPrefix(head,read);
    if(!prefix)return;
    const t=a[i] && O.unit(a[i]),base=t && O.baseOf(t);
    const projected=base && principal(base,P.second) && O.baseOf(scopedProject(P.second,head));
    const start=projected && principal(projected,P.second) ? projected.argument : head;
    const returned=base && principal(base,P.second) && O.compare(base.argument,start)>=0;
    if(!returned) {
        const reopened=readReopened(prefix,head,a.slice(i),read);
        if(reopened)return reopened;
    }
    // The same boundary may be approached inside the preceding Ω
    // projection. Only a new α call contributes the closing successor.
    if(!returned && endsAtAlpha(last(prefix)) && readHead(O.unit(a[i-1]))) {
        const path=B.spine(prefix),leaf=path.at(-1);
        if(at(leaf.point,P.second)) {
            const start=B.enclose(path,B.sum([leaf.before,B.apply(P.self,B.apply(nextSelf))]),0,path.length-2);
            const value=prefixValue(start);
            if(value && O.same(head,value))prefix=start;
        }
    }
    const closes=endsAtAlpha(last(prefix));
    let digits=O.zero;
    if(returned) {
        const e=O.add(O.difference(start,base.argument),O.difference(base,O.log(t)));
        const power=closes ? O.difference(O.one,e) : e;
        if(O.isZero(power) && (!closes || O.coefficient(a[i])>1n)) {
            if(i+1!==a.length)return;
            const limit=root(B.sum([prefix,B.apply(O.alpha)]));
            return parameters(iterate(limit,O.natural(O.coefficient(a[i])+1n)));
        }
        if(O.coefficient(a[i])!==1n)return;
        digits=readDigits(e,closes,readPowers);
        if(!digits)return;
        i++;
    } else if(closes)return;
    const outer=readRest(O.join(a.slice(i)));
    const before=parameters(root(B.sum([prefix,digits])));
    return P.call(O.Omega,P.call(O.alpha,P.sum([before.argument.argument,outer])));
}
