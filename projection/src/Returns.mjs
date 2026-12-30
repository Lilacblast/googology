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
    let v=x,inPower=false;
    while(true) {
        if(closing && read && O.same(O.unit(v),O.alpha)) {
            replacement=O.add(O.multiple(O.alpha,O.coefficient(v)-1n),replacement);
            break;
        }
        // An additive return binds its own Ω. Inside a right factor the
        // outer closing step can still reach the open occurrence.
        if(closing && !inPower && principal(v,P.second))return;
        if(v.kind==='sum') {trail.push(v);v=v.terms.at(-1);}
        else if(closing && v.kind==='multiple') {trail.push(v);v=O.unit(v);}
        else if(v.kind==='power') {inPower=true;trail.push(v);v=v.exponent;}
        else if(v.kind==='projection') {trail.push(v);v=v.argument;}
        else if(v.kind==='point' && (v.level===1 || closing && v.level===2) || v.kind==='indexed') {
            if(read ? !closing && O.compare(v,O.Omega)>0 && O.compare(v,P.D)<0 : O.same(v,O.Omega))break;
            if(v.kind==='indexed' && !closing)return;
            trail.push(v);
            v=v.index;
        } else return;
    }
    const original=v;
    v=replacement;
    while(trail.length) {
        const a=trail.pop();
        if(a.kind==='point')v=O.point(a.level,v);
        else if(a.kind==='indexed')v=O.indexed(a.name,v);
        else if(a.kind==='multiple' && closing && !read)v=O.times(v,O.natural(O.coefficient(a)));
        else if(a.kind==='multiple')v=O.add(O.multiple(O.unit(a),O.coefficient(a)-1n),v);
        else if(a.kind==='power')v=O.omegaPower(v);
        else if(a.kind==='projection')v=closing ? scopedProject(a.subscript,v) : O.project(a.subscript,v);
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
    const outer=principal(x,O.Omega) && x.argument.kind==='power' && O.baseOf(x.argument);
    const shift=outer && principal(outer,O.alpha) && O.difference(outer,O.log(x.argument));
    const finite=shift?.kind==='number' ? shift : O.zero;
    const closed=replaceIndex(O.isZero(finite) ? x : collapse(O.Omega,outer),O.Omega,true,true);
    if(closed) {
        const u=fromParameters(read(closed.value));
        if(highArgument(u) && openEnd(u.argument) && !point(last(u.argument.argument),lower))
            return parameters(root(B.sum([u.argument.argument,O.successor(finite)])));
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
    if(xs.length<2)return;
    const end=O.unit(xs.at(-1)),copies=O.coefficient(xs.at(-1));
    if(copies>1n && (!point(end,O.alpha) || O.isZero(end.argument)))return;
    const n=repeated(end);
    if(!n && !point(end,O.alpha))return;
    const body=O.join(xs.slice(0,-1));
    if(!openEnd(body))return;
    return {stem:B.apply(O.Omega,body),index:n,follow:n ? undefined : B.apply(O.Omega,end),copies};
}

export function writeLifted(original,index,follow,copies=1n) {
    if(index)return replaceIndex(original,O.point(1,index),false)?.value;
    if(!principal(follow,O.Omega))return;
    if(!principal(original,O.Omega) || copies===1n && O.coefficient(original.argument)===1n)
        return replaceIndex(original,follow.argument,false)?.value;
    // A repeated left factor multiplies the complete product. Further
    // copies of the right factor survive as separate summands.
    const lead=O.unit(original.argument);
    const joined=replaceIndex(lead,follow.argument,false)?.value;
    if(!joined)return;
    const value=O.add(O.multiple(joined,O.coefficient(original.argument)),O.multiple(follow.argument,copies-1n));
    return collapse(O.Omega,value);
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

export function readLiftedFull(text,writtenOut,reading={}) {
    let slot,index;
    const v=P.readExplicit(text,x=>{
        if(x.kind!=='point' || x.level!==1 ||
           !(O.isOmega(x.index) || x.index.kind==='number' && !O.isOne(x.index)))return x;
        if(slot)return x;
        index=x.index;
        reading.replacement=x;
        return reading.slot=slot=P.call(lower,O.zero);
    },reading);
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
        if(O.isZero(finite) || !openEnd(B.apply(O.alpha,O.join(body))))return;
        const stem=render(root(O.join(body)));
        const closed=replaceIndex(stem,O.alpha,false,true)?.value;
        if(!closed || O.isOne(finite))return closed;
        if(principal(closed,O.Omega))
            return collapse(O.Omega,O.times(closed.argument,O.omegaPower(O.predecessor(finite))));
        return;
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
    const y=O.unit(x.argument),b=O.baseOf(y);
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
        if(exp.length===1 && n>=2n) {
            tail=O.multiple(B.apply(lower),n-1n);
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
    const copies=O.coefficient(x.argument);
    if(!tail || copies>1n && follow!==stem)return;
    const closed=O.project(O.Omega,stem);
    const cut=replaceIndex(closed,O.Omega,true);
    if(cut?.original.kind==='point' && O.isOmega(cut.original.index) &&
       liftedValue(read(cut.value),cut.original.index))return;
    const start=fromParameters(read(closed));
    if(!highArgument(start))return;
    const body=B.apply(O.alpha,B.sum([start.argument.argument,tail]));
    if(!follow)return parameters(B.apply(O.Omega,body));
    let next=follow===stem ? start : fromParameters(read(O.project(O.Omega,follow)));
    if(point(next,O.Omega) && point(next.argument,O.alpha) && openEnd(next.argument) && replaceIndex(follow,O.Omega,true,true))
        next=root(B.sum([next.argument.argument,O.one]));
    if(point(next,O.Omega) && point(next.argument,O.alpha) && B.compare(next.argument,body)<=0)
        return parameters(B.apply(O.Omega,B.sum([O.multiple(body,copies),next.argument])));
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
    let base=scope?.marker && at(s,scope.marker) ? O.boundary(origin,1) : weight(s,origin);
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
    let s=scope?.marker && O.same(base,O.boundary(origin,1)) ? scope.marker : source(base,origin);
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
const seriesSelf=B.after(seriesLow,1);
const seriesFixed=O.times(seriesEdge,beta);
const insideBeta=x=>point(x,beta) && !O.isZero(x.argument);
const startsHigherBeta=x=>insideBeta(x) && B.comparePoints(B.name(O.unit(exposed(x)[0])),beta)>0;
const leafOf=t=>{while(!O.isZero(B.body(t)))t=last(B.body(t));return t;};

const secondBeta=B.after(beta,3);
const gamma=B.after(beta,4),betaLimit=O.point(3,O.omega);

// The three possible successors of β_n start the β, Ω and α
// enumerations at the same new bound β_{n+1}.
function seriesWeight(s) {
    const owner=s.level===1 ? B.anchor(s) : s;
    const above=owner && B.anchor(owner);
    if(s.level===3 && s.index.kind==='number' && !O.isOne(s.index))return O.boundary(s,2);
    if(above?.level===3 && above.index.kind==='number')return stepWeight(s,above,B.after(above,3));
}

function seriesSource(b) {
    if(b.kind!=='point')return;
    const bound=b.level===3 ? b : B.anchor(b);
    if(bound?.level!==3)return;
    if(O.compare(bound,betaLimit)>=0) {
        const exponent=O.log(bound.index);
        if(exponent.kind!=='number' || O.isZero(exponent) || !O.same(O.unit(bound.index),O.omegaPower(exponent)))return;
        const body=O.multiple(B.apply(gamma),O.coefficient(exponent)-1n);
        if(b!==bound && !O.same(b,O.boundary(bound,b.level)))return;
        const count=O.coefficient(bound.index)-1n;
        const tail=count ? B.apply(secondBeta,O.multiple(B.apply(gamma,body),count)) :
            b===bound ? O.zero : B.apply(B.after(beta,b.level+1));
        if(count && b!==bound)return;
        return {owner:beta,s:gamma,prefix:B.sum([body,tail])};
    }
    if(bound.index.kind!=='number' || O.isOne(bound.index))return;
    const owner=O.point(3,O.predecessor(bound.index));
    const s=B.after(owner,b.level===3 ? 1 : b.level+1);
    if(O.same(b,seriesWeight(s)))return {owner,s};
}

function seriesHead(parts) {
    let owner=beta,copies=1n;
    while(parts.length===1) {
        const step=O.unit(parts[0]);
        if(!point(step,B.after(owner,3)) || O.isZero(step.argument))break;
        const next=exposed(step);
        if(B.comparePoints(B.name(O.unit(next[0])),step.subscript)<=0)break;
        if(copies===1n)copies=O.coefficient(parts[0]);
        owner=step.subscript;
        parts=next;
    }
    return {upper:parts,owner,copies};
}

const thirdEdge=O.boundary(third,1);
function upperEdge(b,shifted=false) {
    if(b.kind!=='point' || b.level!==1)return false;
    const host=B.anchor(b);
    return host?.level===2 && (host.index.kind==='number' || shifted && O.isSuccessor(host.index)) && O.compare(host,third)>=0 &&
        O.same(b,O.boundary(host,1));
}

// A bound must see the upper point before its argument is lowered.
// A successor below that point still contributes an ω factor.
export function scopedProject(s,a) {
    if(s.kind!=='point')return O.project(s,a);
    // At the end of an upper β product, lowering α_{β+1} to β
    // would erase the point from which the next series starts.
    if(O.same(s,O.alpha) && principal(a,beta)) {
        const end=O.unit(O.terms(a.argument).at(-1) ?? O.zero);
        if(end.kind==='power' && O.compare(O.baseOf(end),secondBeta)>=0 &&
           O.same(O.unit(O.terms(end.exponent).at(-1)),seriesEdge))return collapse(s,a);
    }
    if(O.same(s,O.alpha) && a.kind==='projection' && O.same(a.subscript,a.argument)) {
        const folded=foldedPower(a.subscript);
        if(folded)return O.project(s,O.project(P.second,folded));
    }
    if(s.level===4) {
        if(!(O.same(s,gamma) || O.same(s,nextGamma)) || O.compare(a,nextGamma)<0)return O.project(s,a);
    } else if(s.level===2) {
        if(!((O.same(s,O.alpha) || O.same(s,P.second)) && upperEdge(O.baseOf(O.unit(O.terms(a)[0] ?? O.zero)),true) ||
            (O.same(s,third) || movable(s) && O.isSuccessor(s.index)) && O.compare(a,s)>=0))return O.project(s,a);
    } else if(s.level!==3 || !(O.same(s,beta) || O.same(s,secondBeta)))return O.project(s,a);
    else if(O.compare(a,secondBeta)<0) {
        if(!O.same(s,beta) || a.kind!=='sum' || O.compare(a.terms[0],seriesFixed)<0)return O.project(s,a);
        const tail=O.baseOf(O.unit(a.terms[1]));
        if(!O.same(tail,beta) && !O.same(tail,seriesEdge) &&
           !(O.same(tail,seriesLow) && a.terms.length>2))return O.project(s,a);
    }
    const parts=O.terms(a);
    let i=parts.length;
    while(i && O.compare(parts[i-1],s)<0)i--;
    return O.times(collapse(s,O.join(parts.slice(0,i))),O.omegaPower(O.join(parts.slice(i))));
}

const movable=a=>a.kind==='point' && a.level===2 && O.compare(a,initial)>=0;
const relative=(a,offset)=>O.point(2,O.add(a.index,O.natural(offset)));
const nextIndex=a=>relative(a,1);

// Use the completed α enumeration as the origin of each new point.
// A repeated call advances the index. A child of that call opens a
// new level and changes the point at which the Ω index is read.
function indexWeight(s,origin,owner=P.second) {
    const host=s.level===2 ? s : B.anchor(s);
    if(host?.level!==2 || host.index.kind!=='number' || O.compare(host,owner)<0)return;
    const n=BigInt(host.index.value)-BigInt(owner.index.value);
    if(s.level===2)return O.boundary(relative(origin,n),1);
    if(at(s,B.after(host,1)))return relative(origin,n+1n);
}

function indexSum(parts,origin,final,link,owner) {
    const result=[];
    for(let i=0;i<parts.length;i++) {
        const x=O.unit(parts[i]),s=B.name(x),end=i+1===parts.length;
        if(B.comparePoints(s,owner)<=0) {
            const low=seriesExponent(parts.slice(i),origin,undefined,final,link,true);
            if(!low)return;
            result.push(low);
            break;
        }
        const weight=indexWeight(s,origin,owner);
        if(!weight)return;
        const children=exposed(x);
        const e=indexSum(children,origin,final && end,end ? link : undefined,owner);
        if(!e)return;
        const value=children.length && B.comparePoints(B.name(O.unit(children[0])),s)>0 ?
            e : O.times(weight,O.omegaPower(e));
        result.push(O.multiple(value,O.coefficient(parts[i])));
    }
    return O.add(...result);
}

const atIndex=(origin,owner=P.second)=>({owner,slot:B.after(owner,1),anchor:origin,upper:nextIndex(origin)});
function offsetPoint(origin,x) {
    return O.point(2,O.add(origin.index,x.index));
}

// Each descent in the α family advances the finite offset. A new
// β enumeration instead appends its whole index at the current point.
function nestedIndex(x,origin) {
    for(;;) {
        const owner=x.subscript,child=x.argument;
        if(O.isZero(child))return O.boundary(origin,1);
        if(point(child,B.after(owner,1)) && O.isZero(child.argument))return nextIndex(origin);
        const next=B.after(owner,2);
        if(point(child,next)) {
            origin=nextIndex(origin);
            x=child;
        } else if(point(child,beta)) {
            const parts=exposed(child),entry=seriesStart(parts);
            if(!entry || !movable(entry.base))return;
            origin=offsetPoint(origin,entry.base);
            if(entry.i===parts.length)return origin;
            if(entry.i+1!==parts.length || !point(parts[entry.i],next))return;
            x=parts[entry.i];
        } else return;
    }
}

function returnAt(previous,value,bound) {
    if(O.compare(value,O.add(...previous,bound))<0)return scopedProject(bound,value);
    previous.length=0;
    return value;
}

function innerIndex(x,owner,origin,previous,final,link) {
    if(!previous?.length || !x || !point(x,owner) || O.isZero(x.argument) ||
        B.comparePoints(B.name(O.unit(exposed(x)[0])),owner)<=0)return;
    const upper=nextIndex(origin);
    if(O.compare(firstIndex(previous[0]),upper)<=0)return;
    const value=raisedSum(exposed(x),origin,final,link,owner);
    if(value)return returnAt(previous,value,upper);
}

function raisedSum(parts,origin,final,link,owner=P.second) {
    const scope=atIndex(origin,owner),out=[];
    let consumed=false;
    for(let i=0;i<parts.length;i++) {
        const t=parts[i],x=O.unit(t),n=O.coefficient(t)-BigInt(consumed);
        consumed=false;
        if(!n)continue;
        if(!point(x,beta)) {
            const rest=i+1===parts.length && n===1n &&
                innerIndex(x,B.after(owner,2),scope.upper,out,final,link) ||
                indexSum(parts.slice(i),origin,final,link,owner);
            if(!rest)return;
            out.push(rest);
            break;
        }
        const end=i+1===parts.length;
        const slot=end ? link : point(leafOf(x),P.self) ? {value:origin} :
            followingPoint(x,O.unit(parts[i+1]),scope);
        const value=betaValue(x,scope,final && end,slot,n===1n ? out : undefined);
        if(!value)return;
        if(n>1n && (point(leafOf(x),scope.slot) || point(leafOf(x),P.self))) {
            const earlier=betaValue(x,scope,false,point(leafOf(x),P.self) ? {value:origin} : followingPoint(x,x,scope));
            if(!earlier)return;
            out.push(O.multiple(earlier,n-1n),value);
        } else out.push(O.multiple(value,n));
        consumed=slot?.used && slot.whole || false;
    }
    return O.add(...out);
}

function indexFactor(x,origin,final,link,level) {
    const parts=exposed(x),upper=nextIndex(origin);
    let k=0;
    while(k<parts.length && B.comparePoints(B.name(O.unit(parts[k])),P.second)>0)k++;
    const low=seriesExponent(parts.slice(k),origin,undefined,final,link,true);
    if(!low)return;
    if(!k)return O.times(O.boundary(origin,1),O.omegaPower(low));
    const high=raisedSum(parts.slice(0,k),origin,final && k===parts.length,k===parts.length ? link : undefined);
    if(!high)return;
    if(level?.inside)return O.add(high,low);
    const boundary=O.boundary(upper,1);
    if(O.compare(high,boundary)>=0 && O.compare(high,O.times(boundary,upper))<0)
        return O.times(O.project(upper,high),O.omegaPower(low));
    if(O.same(O.unit(high),upper)) {
        const bound=O.point(1,O.add(origin,O.natural(2)));
        return O.times(collapse(bound,O.multiple(bound,O.coefficient(high))),O.omegaPower(low));
    }
    if(!level)return scopedProject(upper,O.add(high,low));
    level.raised=upper;
    if(O.isZero(low))return high;
    return O.add(high,scopedProject(upper,O.add(high,low)));
}

// A terminal Ω_{α+2} is open one family above Ω₂. Inside the current
// product it takes the current leading value. At the right edge the
// next β summand supplies that value instead.
const nextGamma=B.after(gamma,4);
function stepWeight(s,from,to) {
    if(s.level>from.level+1 || !at(s,B.after(from,s.level)))return;
    return s.level===1 ? to : O.boundary(to,s.level-1);
}
function stepSource(x,from,to) {
    if(x.kind!=='point')return;
    const level=O.same(x,to) ? 1 : x.level+1;
    if(level>from.level+1)return;
    const s=B.after(from,level),weight=stepWeight(s,from,to);
    if(weight && O.same(x,weight))return s;
}

// Move two adjacent families together. The local Ω is the *first*
// successor of its owner, whose written subscript depends on the level.
// Rebuild it from that owner instead of changing the level of Ω.
function moveSeries(t,from,to) {
    if(t.kind==='number')return t;
    if(t.kind==='point') {
        if(t.level!==from.level && t.level!==from.level-1)return;
        // A finite translation moves the open interval above its owner.
        // A reference to the owner itself retains its outer binding.
        if(from.level===to.level) {
            if(t.level!==from.level || t.index.kind!=='number' || O.compare(t.index,from.index)<=0)return;
            return O.point(to.level,O.add(to.index,O.difference(from.index,t.index)));
        }
        const index=moveSeries(t.index,from,to);
        if(index)return O.point(t.level-from.level+to.level,index);
        return;
    }
    if(t.kind==='sum') {
        const terms=t.terms.map(u=>moveSeries(u,from,to));
        if(terms.every(Boolean))return O.join(terms);
        return;
    }
    if(t.kind==='multiple') {
        const unit=moveSeries(t.unit,from,to);
        if(unit)return O.multiple(unit,O.coefficient(t));
        return;
    }
    if(t.kind==='power') {
        const exponent=moveSeries(t.exponent,from,to);
        if(exponent)return O.omegaPower(exponent);
        return;
    }
    if(t.kind!=='projected' && t.kind!=='projection')return;
    const s=t.subscript;
    let target;
    if(t.kind==='projected' && s.level===1) {
        const anchor=B.anchor(s);
        if(!anchor)return;
        const host=O.isOne(s.index.terms[1]) ? B.anchor(anchor) : anchor;
        if(!host || !at(s,B.after(host,1)))return;
        const owner=at(host,from) ? to : moveSeries(host,from,to);
        if(owner)target=B.after(owner,1);
    } else if(t.kind==='projected' && at(s,from))target=to;
    else target=moveSeries(s,from,to);
    if(!target)return;
    const body=moveSeries(t.argument,from,to);
    if(body)return t.kind==='projected' ? B.apply(target,body) : collapse(target,body);
}

// A change of family preserves the distinction between the return to
// the next point and the return through the lower family. In particular
// they have different coefficients even when the copied argument agrees.
function higherArgument(parts,family=gamma) {
    const first=parts[0] && O.unit(parts[0]);
    if(!first?.subscript)return;
    const s=first.subscript,level=family.level;
    if(s.level>level) {
        if(parts.length!==1 || O.coefficient(parts[0])!==1n || !at(s,O.first(level+1)))return;
        const child=O.unit(first.argument);
        if(O.isZero(first.argument) || point(child,s) && O.isZero(child.argument))
            return O.point(level,O.omegaPower(O.natural(O.coefficient(first.argument)+1n)));
        const body=higherArgument(exposed(first),s);
        if(body)return collapse(s,body);
        return;
    }
    if(B.comparePoints(s,family)<0)return;
    const lower=moveSeries(O.join(parts),family,beta);
    if(lower) {
        const inner=O.terms(lower),result=betaBase(inner,undefined,true);
        if(result && result.i===inner.length) {
            const lifted=moveSeries(result.argument,beta,family);
            if(lifted)return lifted;
        }
    }
    // A single intermediate family can also be present between Ω and
    // the preceding point. It has no counterpart in the two-family run.
    const next=B.after(family,level);
    if(point(first,family)) {
        const child=first.argument;
        if(!child.subscript || !O.isZero(child.argument))return;
        const factor=stepWeight(child.subscript,O.first(level-1),family);
        if(!factor)return;
        if(child.subscript.level===1 ? parts.length!==2 || !O.isOne(parts[1]) : parts.length!==1)return;
        const exponent=O.add(O.multiple(factor,O.coefficient(parts[0])),
            child.subscript.level===level ? O.one : O.zero);
        return O.times(O.boundary(family,level-1),O.omegaPower(exponent));
    }
    const factor=stepWeight(s,family,next);
    if(!factor || parts.length!==1 || first.argument.kind!=='number')return;
    if(s.level===level && O.isZero(first.argument))
        return O.add(factor,O.times(collapse(next,factor),O.omega));
    return O.multiple(O.times(factor,O.omegaPower(first.argument)),O.coefficient(parts[0]));
}
function readSeriesPoint(x) {
    const family=O.first(x.level+1);
    const lower=moveSeries(x,family,beta);
    if(!lower)return;
    const inner=readBeta(lower,lower);
    if(inner && point(inner,beta))return moveSeries(inner,beta,family);
}

function readHigherArgument(a,family=gamma) {
    const parts=O.terms(a),first=parts[0];
    if(!first)return;
    const level=family.level;
    if(a.kind==='projection' && a.subscript.level===level+1 && O.isOne(a.subscript.index)) {
        const inner=readHigherArgument(a.argument,a.subscript);
        if(inner)return B.apply(a.subscript,inner);
        return;
    }
    if(a.kind==='point' && a.level===level && O.compare(a.index,O.omega)>=0) {
        const child=readSeriesPoint(a);
        if(child)return child;
    }
    const lower=moveSeries(a,family,beta);
    if(lower) {
        const value=collapse(beta,lower),result=readBeta(value,value);
        if(result && point(result,beta)) {
            const lifted=moveSeries(result.argument,beta,family);
            if(lifted)return lifted;
        }
    }
    const base=O.baseOf(O.unit(first)),next=B.after(family,level);
    if(O.same(base,O.boundary(family,level-1))) {
        if(parts.length!==1 || O.coefficient(first)!==1n)return;
        const power=O.terms(O.difference(base,O.log(first)));
        const s=power[0] && stepSource(O.unit(power[0]),O.first(level-1),family);
        if(!s || (s.level===level ? power.length!==2 || !O.isOne(power[1]) : power.length!==1))return;
        const more=O.multiple(B.apply(family,B.apply(s)),O.coefficient(power[0]));
        return s.level===1 ? B.sum([more,O.one]) : more;
    }
    const s=stepSource(base,family,next);
    if(!s)return;
    if(parts.length===2 && s.level===level && O.same(a,O.add(base,O.times(collapse(next,base),O.omega))))
        return B.apply(s);
    const shift=O.difference(base,O.log(first));
    if(parts.length===1 && shift.kind==='number')return O.multiple(B.apply(s,shift),O.coefficient(first));
}

// A completed higher enumeration starts a new β index. A second
// occurrence multiplies its weight by ω, while a return adds indices.
function limitSeries(x,closed=false) {
    const parts=exposed(x),first=parts[0] && O.unit(parts[0]);
    const repeat=first && point(first,gamma) && O.isZero(first.argument);
    const index=repeat ? O.omegaPower(O.natural(O.coefficient(parts[0])+1n)) : O.omega;
    const base=O.point(3,index),rest=repeat ? parts.slice(1) : parts;
    if(!rest.length)return base;
    if(!repeat) {
        const argument=higherArgument(parts);
        if(argument)return collapse(gamma,argument);
    }
    if(rest.length!==1)return;
    const child=O.unit(rest[0]),n=O.coefficient(rest[0]);
    if(point(child,B.after(beta,1)) && O.isZero(child.argument))
        return O.times(O.power(base,O.natural(n)),closed ? base : secondBeta);
    if(n!==1n)return;
    if(point(child,B.after(beta,2)) && O.isZero(child.argument))return O.boundary(base,1);
    if(point(child,secondBeta)) {
        if(O.isZero(child.argument))return O.boundary(base,2);
        const next=O.unit(child.argument);
        if(point(next,gamma)) {
            const value=limitSeries(next);
            if(value?.level===3)return O.point(3,O.add(index,O.multiple(value.index,O.coefficient(child.argument))));
        }
    }
}

function seriesExponent(parts,origin,scope,final,link,inPower=false) {
    const out=[];
    const inner=scope?.slot;
    const marker=inner ? scope.slot : P.self;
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
                } else value=inner ? scope.upper ?? third : P.second;
                out.push(value);
                continue;
            }
            if(point(O.unit(x.argument),B.after(marker,1)) && O.isZero(O.unit(x.argument).argument)) {
                const bound=O.boundary(origin,1);
                const count=O.coefficient(x.argument);
                value=origin===beta ? (inPower ? collapse(seriesLow,O.multiple(seriesLow,count)) : O.multiple(beta,count)) :
                    (inPower || i>0 || count>1n) && movable(origin) ? collapse(bound,O.multiple(bound,count)) : bound;
            } else {
                const e=seriesExponent(exposed(x),origin,scope,final && end,end ? link : undefined);
                if(e)value=O.times(origin,O.omegaPower(e));
            }
        } else if(origin===beta && point(x,gamma)) {
            const closed=n===1n && point(O.unit(x.argument),B.after(beta,1)) &&
                O.isZero(O.unit(x.argument).argument) && i+1<parts.length &&
                point(parts[i+1],gamma) && O.isZero(parts[i+1].argument);
            value=limitSeries(x,closed);
            if(closed)i++;
        } else if(origin===beta && B.comparePoints(B.name(x),beta)>=0) {
            const base=point(x,beta) ? seriesEdge : seriesWeight(x.subscript);
            if(!base)return;
            const e=seriesExponent(exposed(x),origin,scope,final && end,end ? link : {value:beta},true);
            if(e)value=startsHigherBeta(x) ? scopedProject(secondBeta,e) : O.times(base,O.omegaPower(e));
        } else if(origin===beta && point(x,P.second) && point(x.argument,nested.slot) && O.isZero(x.argument.argument)) {
            value=inPower ? collapse(seriesSelf,seriesSelf) : O.add(seriesLow,beta);
        } else if(!scope && point(x,P.second) && movable(origin)) {
            value=indexFactor(x,origin,final && end,end ? link : undefined) ?? raisedFactor(x,origin);
        } else if(inner && scope.anchor && aboveSecond(x)) {
            value=indexFactor(x,scope.anchor,final && end,end ? link : undefined);
        } else if(inner && scope.anchor && point(x,B.after(scope.owner,2))) {
            if(!O.isZero(x.argument) && B.comparePoints(B.name(O.unit(exposed(x)[0])),x.subscript)<=0) {
                const power=seriesExponent(exposed(x),origin,scope,final && end,end ? link : undefined,true);
                if(power)value=O.times(O.boundary(origin,1),O.omegaPower(power));
            } else value=nestedIndex(x,origin);
        } else if(inner && point(x,third) && O.isZero(x.argument)) {
            value=O.boundary(origin,1);
        } else if(inner && scope.anchor && point(x,P.self) && point(x.argument,nextSelf) && O.isZero(x.argument.argument)) {
            const bound=O.boundary(scope.anchor,1);
            value=collapse(bound,bound);
        } else if(inner && (scope.anchor || scope.head) && point(x,P.self) && end && link && O.isZero(x.argument)) {
            value=link.value;
            link.used=true;
        } else value=factorValue(x,inner ? scope.anchor ?? P.second : origin,scope,final && end);
        if(!value)return;
        if(final && end && n>1n && point(x,scope?.next ?? lower) && O.isZero(x.argument))
            out.push(O.multiple(O.alpha,n-1n),value);
        else out.push(O.multiple(value,n));
    }
    return O.add(...out);
}

const seriesOwner=scope=>scope?.head ? B.after(scope.owner,2) : P.second;
function seriesLayer(head,scope) {
    const owner=seriesOwner(scope);
    return {owner,slot:B.after(owner,1),upper:scopedProject(beta,O.add(head,seriesEdge)),head};
}
function startsSeries(x,scope) {
    return point(x,seriesOwner(scope)) && !O.isZero(x.argument) && point(O.unit(exposed(x)[0]),beta);
}

// The argument of ψ_β starts at α_{β+1}·ω. A run of β children
// contributes the exponent. A further β leaf closes that exponent.
function seriesDigits(parts,scope,final,link,upper) {
    const digits=[];
    let i=0,closes=false,consumed=false,extension;
    while(i<parts.length && point(O.unit(parts[i]),beta)) {
        const child=O.unit(parts[i]),end=i+1===parts.length;
        const body=exposed(child);
        if(end && O.coefficient(parts[i])===1n && body.length && startsSeries(body.at(-1),scope)) {
            const value=seriesExponent([...body.slice(0,-1),B.apply(beta)],beta,scope,false);
            if(!value)return;
            digits.push(O.omegaPower(value));
            extension=body.at(-1);
            closes=false;
            i++;
            break;
        }
        const slot=end ? link : {value:beta};
        const value=seriesExponent(body,beta,scope,final && end,slot,true);
        if(!value)return;
        const n=O.coefficient(parts[i]);
        const digit=upper && startsHigherBeta(child) ? x=>scopedProject(secondBeta,x) : O.omegaPower;
        if(end && n>1n && point(leafOf(child),scope?.slot ?? P.self)) {
            const earlier=seriesExponent(body,beta,scope,false,{value:beta},true);
            if(!earlier)return;
            digits.push(O.multiple(digit(earlier),n-1n),digit(value));
        } else digits.push(O.multiple(digit(value),n));
        if(insideBeta(child))closes=point(leafOf(child),beta);
        i++;
        if(slot?.used && !end && parts[i].kind==='number') {
            if(O.isOne(parts[i]))i++;
            else consumed=true;
        }
    }
    if(closes)digits.push(O.one);
    return {power:O.add(...digits),i,consumed,extension};
}

// Entering β through the last α factor moves the factor to its
// upper point. Read the new series relative to that α binding.
function openSeries(parts) {
    const path=B.spine(O.join(parts));
    for(let i=0;i+1<path.length;i++) {
        const {point:s,before}=path[i];
        if(s.level!==2 || !at(s,P.second) && !seriesWeight(s))continue;
        const next=B.after(s,3),child=path[i+1];
        const closed=i+2===path.length && O.isZero(child.before) && at(child.point,B.after(s,1));
        if(closed && at(s,P.second))return;
        if(!closed && !at(child.point,next))return;
        const body=B.sum([before,B.apply(next)]);
        const head=O.terms(B.enclose(path,body,0,i-1));
        if(closed)return {head};
        const argument=B.enclose(path,O.zero,i+1);
        const inner=at(s,P.second) ? argument : B.rebind(argument,{point:s,image:P.second});
        return {head,branch:B.apply(P.second,inner)};
    }
}

function restoreSeries(high,child) {
    const path=B.spine(high),last=path.at(-1);
    const q=last.point;
    if(q.level!==3 || q.index.kind!=='number')return;
    const s=O.isOne(q.index) ? P.second : B.after(O.point(3,O.predecessor(q.index)),2);
    const body=!child ? B.apply(B.after(s,1)) : at(s,P.second) ? child : B.rebind(child,{point:P.second,image:s});
    return B.enclose(path,B.sum([last.before,B.apply(s,body)]),0,path.length-2);
}

// Two occurrences below the same point add there. Re-entering that
// point gives a projected summand, including when its body has changed.
function finiteSeries(parts,owner,final) {
    const upper=B.after(owner,owner.level);
    const first=O.unit(parts[0]);
    if(point(first,upper)) {
        const out=[],bound=B.after(upper,upper.level);
        for(const part of parts) {
            const child=O.unit(part);
            if(!point(child,upper) || O.isZero(child.argument))return;
            const inner=finiteSeries(exposed(child),upper,final);
            if(!inner)return;
            let n=O.coefficient(part);
            if(!out.length) {
                out.push(inner);
                n--;
            }
            if(n)out.push(O.multiple(collapse(bound,inner),n));
        }
        return O.add(...out);
    }
    if(owner===beta || !point(first,B.after(owner,1)))return;
    const local=moveSeries(O.join(parts),owner,beta);
    if(!local)return;
    const body=O.terms(local),value=seriesStart(body,undefined,final);
    if(value && value.i===body.length && !value.consumed)return moveSeries(value.argument,beta,owner);
}

function seriesStart(parts,scope,final,link) {
    let k=0;
    while(k<parts.length && B.comparePoints(B.name(O.unit(parts[k])),beta)>0)k++;
    const digits=seriesDigits(parts.slice(k),scope,final,link,k>0);
    if(!digits)return;
    let argument,opened;
    if(!k) {
        argument=O.times(seriesEdge,O.omegaPower(O.add(O.one,digits.power)));
    } else {
        if(!scope && k===parts.length)opened=openSeries(parts);
        const {upper,owner,copies}=seriesHead(opened?.head ?? parts.slice(0,k));
        if(!scope && !opened && k===parts.length && point(O.unit(parts[0]),secondBeta)) {
            const raised=finiteSeries(parts,beta,final);
            if(raised)return {base:scopedProject(beta,raised),argument:raised,i:k};
        }
        const slot=k<parts.length ? {value:beta} : undefined;
        let head=seriesExponent(upper,beta,scope,final && k===parts.length,slot);
        if(slot?.used && parts[k].kind==='number')digits.consumed=true;
        if(!head)return;
        if(copies>1n)head=O.add(head,O.multiple(collapse(B.after(owner,3),head),copies-1n));
        const closes=!opened && B.name(leafOf(O.unit(upper.at(-1)))).level===beta.level;
        const power=O.add(closes ? O.one : O.zero,digits.power);
        argument=O.isZero(power) ? head : O.add(head,scopedProject(secondBeta,O.add(head,power)));
    }
    let i=k+digits.i,branch=opened?.branch ?? digits.extension;
    let count=1n;
    // Below a completed β argument the next α opens a new summand.
    if(O.compare(argument,seriesFixed)>=0 && i<parts.length &&
       startsSeries(O.unit(parts[i]),scope)) {
        branch=parts[i++];
    }
    if(branch) {
        const group=exposed(O.unit(branch)),inner=seriesLayer(argument,scope);
        const children=exposed(O.unit(group[0]));
        let slot=link;
        if(group.length>1) {
            if(group.length!==2 || !point(group[1],beta) || !point(leafOf(O.unit(group[0])),inner.slot))return;
            const following=exposed(group[1]),after=betaBase(following,inner,final,link);
            if(!after || after.i!==following.length)return;
            slot={value:scopedProject(beta,O.add(argument,after.argument))};
        }
        const continuation=betaBase(children,inner,final && i===parts.length,slot);
        if(group.length>1 && !slot.used)return;
        if(!continuation || continuation.i!==children.length)return;
        let tail=continuation.argument;
        if(k && startsHigherBeta(O.unit(group[0]))) {
            const terms=O.terms(tail);
            let j=terms.length;
            while(j && O.compare(terms[j-1],secondBeta)<0)j--;
            tail=O.add(collapse(secondBeta,O.join(terms.slice(0,j))),O.join(terms.slice(j)));
        }
        argument=O.add(argument,O.multiple(tail,O.coefficient(branch)));
        count=O.coefficient(group[0]);
    }
    return {base:O.multiple(scopedProject(beta,argument),count),argument,i,consumed:digits.consumed};
}

function betaBase(parts,scope,final,link) {
    const first=seriesStart(parts,scope,final,link);
    if(!first)return;
    let {base,argument,i}=first;
    if(scope!==nested && (principal(base,beta) || base.kind==='indexed' || scope?.head)) {
        const start=i;
        while(i<parts.length) {
            const part=O.unit(parts[i]);
            const marker=scope?.head ? scope.slot : P.self;
            if(!point(part,P.second) && !(point(part,marker) && point(O.unit(part.argument),B.after(marker,1))))break;
            i++;
        }
        if(start<i) {
            const tail=seriesExponent(parts.slice(start,i),beta,scope,final && i===parts.length);
            if(!tail)return;
            argument=O.add(argument,tail);
            base=scopedProject(beta,argument);
        }
    }
    if(scope?.anchor && movable(base))base=offsetPoint(scope.anchor,base);
    return {base,argument,i,consumed:first.consumed};
}

function betaValue(x,scope,final,link,previous) {
    const parts=exposed(x),first=betaBase(parts,scope,final,link);
    if(!first)return;
    const {base,i}=first;
    const term=parts[i];
    if(scope?.anchor && movable(base) && i+1===parts.length) {
        const high=innerIndex(term,B.after(scope.owner,2),base,previous,final,link);
        if(high)return high;
    }
    if(!scope && movable(base) && term && aboveSecond(O.unit(term))) {
        const last=i+1===parts.length,n=O.coefficient(term);
        const upper=nextIndex(base);
        const level={inside:previous?.length && O.compare(firstIndex(previous[0]),upper)>0};
        const high=indexFactor(O.unit(term),base,final && last,last ? link : undefined,level);
        if(high) {
            const low=seriesExponent(parts.slice(i+1),base,scope,final,link);
            if(!low)return;
            if(!level.raised && !level.inside)return O.times(base,O.omegaPower(O.add(O.multiple(high,n),low)));
            if(!level.inside && last && n===1n)return high;
            const copies=O.multiple(collapse(upper,high),n-1n);
            const value=O.add(high,copies,low);
            if(!level.inside)return O.add(high,scopedProject(upper,value));
            return returnAt(previous,value,upper);
        }
    }
    // At a limit index the next Ω opens a single projection. Its
    // repeated powers and the subsequent lower return share that scope.
    if(!scope && movable(base) && term && point(term,P.self) && !O.isZero(term.argument) &&
       point(O.unit(exposed(term)[0]),nextSelf)) {
        const bound=O.boundary(base,1);
        const high=factorExponent(exposed(term),base,{marker:nextSelf},true,nextSelf);
        if(high) {
            const low=seriesExponent(parts.slice(i+1),base,scope,final,link);
            if(low)return O.same(high,bound) && O.isZero(low) ? bound : collapse(bound,O.add(high,low));
        }
    }
    const power=seriesExponent(parts.slice(i),base,scope,final,link);
    if(power)return O.times(base,O.omegaPower(first.consumed ? O.predecessor(power) : power));
}

function headValue(x,scope,final=true,link,previous) {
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
    return betaValue(x,scope,final,link,previous);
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

function indexSource(b,origin,point=P.second) {
    if(b.kind!=='point')return;
    const host=b.level===2 ? b : B.anchor(b);
    if(!movable(host ?? O.zero) || O.compare(host,origin)<=0)return;
    const n=O.difference(origin.index,host.index);
    if(n.kind!=='number')return;
    const owner=O.point(2,O.add(O.predecessor(point.index),n));
    const s=B.after(owner,b.level===1 ? 2 : 1);
    const weight=indexWeight(s,origin,point);
    if(weight && O.same(weight,b))return s;
}

function readRaisedBeta(x,origin,link,pending,host=P.second) {
    if(x.kind==='projection' && O.same(x.argument,x.subscript) && x.subscript.level===1) {
        const bound=O.origin(x.subscript);
        if(!movable(bound))return;
        const start=readRaisedBeta(bound,origin,link,pending,host),slot=B.after(host,1);
        if(start)return B.apply(beta,B.sum([start.argument,B.apply(slot,B.apply(B.after(slot,1)))]));
        return;
    }
    const lead=O.baseOf(x),edge=lead.kind==='point' && lead.level===1;
    const base=edge ? B.anchor(lead) : lead;
    if(!base || !movable(base) || O.compare(base,origin)<=0 || edge && !O.same(lead,O.boundary(base,1)))return;
    const delta=O.difference(origin.index,base.index);
    if(O.compare(delta,O.omega)<0)return;
    const parts=O.terms(delta).slice();
    const local={};
    const power=O.log(x),rest=O.difference(lead,power);
    const extra=readSeriesExponent(rest,base,atIndex(origin,host),local);
    if(!extra)return;
    const startDepth=BigInt(host.index.value);
    let depth=parts.reduce((n,t)=>n+O.coefficient(t),startDepth-1n);
    if(depth>0xffffffffn)throw new RangeError('展开 α 下标所需的作用域数超过 JS 数组长度');
    const owner=n=>O.point(2,O.natural(n));
    let branch=edge && !O.same(rest,power) ? B.apply(owner(depth+1n)) : O.zero;
    if(O.isSuccessor(delta)) {
        if(!edge)branch=B.apply(B.after(owner(depth),1));
        for(let n=O.coefficient(parts.pop());n>0n;n--)branch=B.apply(owner(depth--),branch);
    }
    let entry;
    for(let i=parts.length-1;i>=0;i--) {
        const start=O.point(2,O.unit(parts[i])),prefix=readBeta(start,start,atIndex(origin,host),local);
        if(!prefix)return;
        for(let n=O.coefficient(parts[i]);n>0n;n--) {
            entry=B.apply(beta,B.sum([prefix.argument,branch,depth===startDepth ? extra : O.zero]));
            if(depth>startDepth)branch=B.apply(owner(depth--),entry);
        }
    }
    if(!local.target)return entry;
    if(O.same(local.target,origin)) {
        if(link)link.target=origin;
        return entry;
    }
    const next=readRaisedBeta(local.target,origin,undefined,undefined,host);
    if(next && pending) {
        pending.follow=next;
        return entry;
    }
    if(next)return B.sum([entry,next]);
}

function beforeIndex(x) {
    if(!movable(x))return;
    const parts=O.terms(x.index),last=parts.at(-1);
    return O.point(2,O.join([...parts.slice(0,-1),...O.terms(O.multiple(O.unit(last),O.coefficient(last)-1n))]));
}

function readInnerIndex(value,origin,host,link) {
    const terms=O.terms(value);
    if(terms.length<2)return;
    const first=firstIndex(O.unit(terms[0]));
    if(!movable(first) || O.compare(first,nextIndex(origin))<=0)return;
    const term=O.unit(terms.at(-1)),base=O.baseOf(term);
    const projected=base.kind==='projection' && movable(base.subscript) && O.isSuccessor(base.subscript.index);
    let prior=beforeIndex(projected ? base.subscript : base),cut;
    if(!projected && term.kind==='power' && movable(base) && O.compare(base,first)<0) {
        const shift=O.terms(O.difference(base,O.log(term)));
        const anchor=beforeIndex(shift.at(-1) ?? O.zero);
        if(anchor && O.compare(anchor,origin)>0 && O.compare(anchor,base)<0) {
            prior=anchor;
            cut=O.times(base,O.omegaPower(O.add(...shift.slice(0,-1),anchor)));
        }
    }
    if(!prior || O.compare(prior,origin)<=0 || O.compare(prior,first)>=0)return;
    const previous=O.join(cut ? [...terms.slice(0,-1),cut] : terms.slice(0,-1));
    const argument=projected ? O.add(base.argument,O.difference(base,O.log(term))) : value;
    const next=B.after(host,2);
    const opening=O.same(prior,nextIndex(origin)) ? undefined : readRaisedBeta(prior,origin,undefined,undefined,host);
    if(!opening && !O.same(prior,nextIndex(origin)))return;
    const prefix=readIndexSum(previous,origin,undefined,host);
    const body=readIndexSum(argument,prior,link,next);
    if(!prefix || !body)return;
    const branch=B.apply(next,body);
    return B.sum([prefix,opening ? B.apply(beta,B.sum([opening.argument,branch])) : branch]);
}

function readIndexSum(value,origin,link,host=P.second) {
    const inner=readInnerIndex(value,origin,host,link);
    if(inner)return inner;
    const parts=O.terms(value),out=[];
    let follow;
    for(let i=0;i<parts.length;i++) {
        const t=parts[i],x=O.unit(t),b=O.baseOf(x),s=indexSource(b,origin,host);
        if(!s && O.compare(b,nextIndex(origin))>=0) {
            const pending={};
            const entry=readRaisedBeta(x,origin,i+1===parts.length ? link : undefined,pending,host);
            if(!entry)return;
            if(follow && B.compare(entry,follow)<=0)out.push(follow);
            follow=pending.follow;
            out.push(O.multiple(entry,O.coefficient(t)));
            continue;
        }
        if(follow) {
            out.push(follow);
            follow=undefined;
        }
        if(!s) {
            const rest=readSeriesExponent(O.join(parts.slice(i)),origin,undefined,link);
            if(!rest)return;
            out.push(rest);
            break;
        }
        const power=O.difference(b,O.log(x));
        const body=readIndexSum(power,origin,i+1===parts.length ? link : undefined,host);
        if(!body)return;
        out.push(O.multiple(B.apply(s,body),O.coefficient(t)));
    }
    if(follow)out.push(follow);
    return B.sum(out);
}

function readIndexFactor(x,origin,link) {
    const base=O.baseOf(x);
    if(base.kind!=='point' || base.level!==1 || O.compare(base.index,origin)<=0 ||
       O.compare(base.index,nextIndex(origin))>=0)return;
    const exponent=O.difference(base,O.log(x));
    const parts=O.terms(O.difference(O.successor(origin),base.index)),out=[];
    for(const part of parts) {
        const digits=readSeriesExponent(O.log(O.unit(part)),origin,undefined,O.isZero(exponent) ? link : undefined);
        if(!digits)return;
        out.push(O.multiple(B.apply(third,digits),O.coefficient(part)));
    }
    const rest=readSeriesExponent(exponent,origin,undefined,link);
    if(rest)return B.apply(P.second,B.sum([...out,rest]));
}

function firstIndex(x) {
    let base=O.baseOf(x);
    while(base.kind==='point' && base.level===1)base=O.unit(O.terms(base.index)[0]);
    if(base.kind==='point' && base.level===2 &&
       (base.index.kind==='sum' || base.index.kind==='multiple'))base=O.point(2,O.unit(O.terms(base.index)[0]));
    return base;
}

function readSeriesExponent(t,origin,scope,link,inside=false,owner=beta) {
    const parts=O.terms(t),out=[];
    const local=scope?.slot;
    const marker=local ? scope.slot : P.self;
    for(let i=0;i<parts.length;i++) {
        const part=parts[i],x=O.unit(part),b=O.baseOf(x),n=O.coefficient(part);
        const end=i+1===parts.length;
        let u;
        const high=origin===beta && seriesSource(b);
        if(inside && O.same(x,beta)) {
            const preceding=out.at(-1);
            if(preceding && point(preceding,P.second) && O.isZero(preceding.argument) && n===1n)
                out[out.length-1]=B.apply(P.second,B.apply(nested.slot));
            else out.push(B.apply(marker,O.multiple(B.apply(B.after(marker,1)),n)));
            continue;
        }
        if(origin===beta && principal(x,gamma)) {
            const body=readHigherArgument(x.argument);
            if(!body)return;
            u=B.apply(gamma,body);
        } else if(origin===beta && !high && x.kind==='point' && x.level===beta.level &&
                  O.compare(x,betaLimit)>0) {
            u=readSeriesPoint(x);
            if(!u)return;
        } else if(origin===beta && principal(b,secondBeta) && O.compare(b.argument,secondBeta)>=0) {
            const value=O.add(b.argument,O.difference(b,O.log(x)));
            const child=readSeriesExponent(value,beta,scope,end ? link : undefined);
            if(!child)return;
            u=B.apply(beta,child);
        } else if(high) {
            if(high.s===gamma && O.same(b,betaLimit) && x.kind==='power' && n===1n) {
                const factors=O.terms(O.log(x)),closed=factors.length===1;
                if(O.same(O.unit(factors[0]),b) && (closed || factors.length===2 && O.same(factors[1],secondBeta))) {
                    const count=O.coefficient(factors[0])-BigInt(closed);
                    out.push(B.apply(gamma,O.multiple(B.apply(B.after(beta,1)),count)));
                    if(closed)out.push(B.apply(gamma));
                    continue;
                }
            }
            const shift=O.difference(b,O.log(x));
            const extra=readSeriesExponent(shift,origin,scope,end ? link : undefined,false,high.owner);
            if(!extra)return;
            u=O.multiple(B.apply(high.s,high.prefix ? B.sum([high.prefix,extra]) : extra),n);
            for(let j=BigInt(high.owner.index.value);j>BigInt(owner.index.value);j--)u=B.apply(O.point(3,O.natural(j)),u);
            out.push(u);
            continue;
        } else if(origin===beta && i===1 && out.length===1 && x.kind==='projection' &&
                  x.subscript.kind==='point' && x.subscript.level===3 && x.subscript.index.kind==='number' &&
                  O.compare(x.subscript,secondBeta)>0 && O.same(x.argument,parts[0])) {
            const previous=out.at(-1);
            if(!point(previous,O.point(3,O.predecessor(x.subscript.index))))return;
            out[out.length-1]=O.multiple(previous,n+1n);
            continue;
        } else if(O.same(b,origin) || origin===beta && O.same(b,seriesEdge)) {
            const s=O.same(b,origin) ? marker : beta;
            const shift=O.difference(b,O.log(x));
            const extra=readSeriesExponent(shift,origin,scope,end ? link : undefined);
            if(!extra)return;
            if(end && O.isZero(extra) && s===marker && link)link.target=origin;
            u=B.apply(s,extra);
        } else if(local && scope.upper && O.same(x,scope.upper)) {
            u=B.apply(marker);
        } else if(local && scope.head && end && link && principal(x,beta) && O.compare(x.argument,scope.head)>0) {
            link.continuation=O.difference(scope.head,x.argument);
            u=B.apply(marker);
        } else if(end && link && O.compare(x,initial)>=0 && O.compare(x,origin)<0 &&
                  (x.kind==='point' && x.level===2 || principal(x,beta) || x.kind==='indexed') && n===1n) {
            link.target=x;
            u=B.apply(local && (scope.head || scope.anchor && O.same(x,scope.anchor)) ? P.self : marker);
        } else if(local && scope.anchor && principal(x,scope.upper)) {
            u=readIndexedBranch(x.argument,scope.anchor,end ? link : undefined);
        } else if(!scope && movable(origin) && principal(x,nextIndex(origin))) {
            u=readIndexedBranch(x.argument,origin,end ? link : undefined);
        } else if(!scope && movable(origin) && principal(x,O.boundary(origin,1)) && O.same(O.unit(x.argument),x.subscript)) {
            u=B.apply(P.self,O.multiple(B.apply(nextSelf),O.coefficient(x.argument)));
        } else if(!scope && movable(origin) && b.kind==='point' && b.level===1 && O.compare(b,origin)>0) {
            u=readIndexFactor(x,origin,end ? link : undefined);
        } else if(local && scope.anchor && principal(x,O.boundary(scope.anchor,1)) && O.same(x.subscript,x.argument)) {
            u=B.apply(P.self,B.apply(nextSelf));
        } else if(local && O.same(b,O.boundary(origin,1))) {
            const exponent=readSeriesExponent(O.difference(b,O.log(x)),origin,scope,end ? link : undefined);
            if(!exponent)return;
            u=B.apply(scope.owner ? B.after(scope.owner,2) : third,exponent);
        } else if(origin===beta && principal(x,seriesSelf) && O.same(x.argument,seriesSelf)) {
            u=B.apply(P.second,B.apply(nested.slot));
        } else if(origin===beta && principal(x,seriesLow) && O.same(O.unit(x.argument),seriesLow)) {
            u=B.apply(marker,O.multiple(B.apply(B.after(marker,1)),O.coefficient(x.argument)));
        } else u=readFactor(x,local ? scope.anchor ?? P.second : origin,scope);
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

function readIndexedBranch(x,origin,link) {
    const lead=O.baseOf(O.unit(O.terms(x)[0])),s=indexSource(lead,origin);
    if(!s && O.compare(lead,nextIndex(origin))<0)return;
    let part=readIndexSum(x,origin,link);
    if(!part)return;
    const owner=s ? B.anchor(s) ?? O.point(2,O.predecessor(s.index)) : P.second;
    for(let n=BigInt(owner.index.value);n>1n;n--)part=B.apply(O.point(2,O.natural(n)),part);
    return part;
}

function readFiniteSeries(argument,start=1n) {
    const parts=O.terms(argument);
    const bound=O.baseOf(O.unit(parts[0] ?? O.zero));
    if(bound.kind!=='point' || bound.level!==beta.level || bound.index.kind!=='number')return;
    let level=BigInt(bound.index.value)-1n;
    if(level<=start)return;
    const owner=O.point(beta.level,O.natural(level));
    let i=1;
    while(i<parts.length && O.compare(parts[i],bound)>=0)i++;
    if(i<parts.length && O.unit(parts[i]).kind!=='projection')i=parts.length;
    const local=moveSeries(O.join(parts.slice(0,i)),owner,beta);
    if(!local)return;
    const value=collapse(beta,local),inner=readBetaAtStart(value,value);
    if(!inner || !point(inner,beta))return;
    const body=moveSeries(inner.argument,beta,owner);
    if(!body || !point(O.unit(O.terms(body)[0] ?? O.zero),B.after(owner,1)))return;
    let layer=O.terms(body).slice();
    const descend=outer=>{
        while(level>outer)layer=[B.apply(O.point(beta.level,O.natural(level--)),O.join(layer))];
    };
    for(;i<parts.length;i++) {
        const term=O.unit(parts[i]),s=term.subscript;
        if(term.kind!=='projection' || s.level!==beta.level || s.index.kind!=='number')return;
        const outer=BigInt(s.index.value)-2n;
        if(outer<start || outer>level)return;
        descend(outer);
        const extra=readFiniteSeries(term.argument,outer);
        if(!extra)return;
        B.append(layer,O.multiple(extra,O.coefficient(parts[i])));
    }
    descend(start);
    return O.join(layer);
}

function readBeta(x,base,scope,link) {
    if(!scope && principal(base,beta) && O.same(x,base)) {
        const shifted=readFiniteSeries(base.argument);
        if(shifted)return B.apply(beta,shifted);
    }
    return readBetaAtStart(x,base,scope,link);
}

function readBetaAtStart(x,base,scope,link) {
    const argument=seriesArgument(base);
    if(!argument)return;
    const terms=O.terms(argument),main=terms[0] && O.unit(terms[0]);
    if(!main)return;
    const out=[];
    let power=O.zero,k=0,finish=false,upperTail,reopen=false;
    const upper=O.compare(main,secondBeta)>=0;
    if(upper) {
        while(k<terms.length && O.compare(terms[k],secondBeta)>=0)k++;
        const head=O.join(terms.slice(0,k));
        const slot={};
        const high=readSeriesExponent(head,beta,scope,slot);
        finish=slot.target===beta && k===terms.length;
        if(!high)return;
        out.push(high);
        const closes=B.name(leafOf(last(high))).level===beta.level;
        const term=terms[k],returned=term && O.baseOf(O.unit(term));
        if(returned && principal(returned,secondBeta) && O.compare(returned.argument,head)<=0 && O.same(returned,O.unit(term))) {
            upperTail=returned.argument;
        } else if(returned && principal(returned,secondBeta) && O.compare(returned.argument,head)>=0) {
            if(O.coefficient(term)!==1n)return;
            power=O.add(O.difference(head,returned.argument),O.difference(returned,O.log(term)));
            k++;
        }
        if(closes) {
            if(O.isZero(power))reopen=true;
            else power=O.difference(O.one,power);
        }
    } else {
        if(!O.same(O.baseOf(main),seriesEdge))return;
        power=O.difference(O.one,O.difference(seriesEdge,O.log(main)));
        k++;
    }
    const digits=O.terms(power);
    let closes=false,follower;
    for(let i=0;i<digits.length;i++) {
        const t=digits[i],current={};
        if(closes && t.kind==='number') {
            out.push(O.multiple(B.apply(beta),O.coefficient(t)-1n));
            closes=false;
            continue;
        }
        const value=O.unit(t),inner=O.baseOf(value);
        const exponent=upper && principal(inner,secondBeta) ?
            O.add(inner.argument,O.difference(inner,O.log(value))) : O.log(value);
        const body=readSeriesExponent(exponent,beta,scope,current);
        if(!body)return;
        const digit=B.apply(beta,body);
        if(!O.isZero(body))closes=point(leafOf(digit),beta);
        out.push(O.multiple(digit,O.coefficient(t)));
        if(current.continuation && i+1===digits.length) {
            const next=collapse(beta,current.continuation);
            follower=readBeta(next,next,scope);
            if(!follower)return;
        }
        if(current.target && i+1===digits.length) {
            if(current.target===beta)finish=true;
            else if(link)link.target=current.target;
            else return;
        }
    }
    const repeated=upper ? 0n : O.coefficient(terms[0])-1n;
    const nextSeries=terms[k] && O.same(O.baseOf(O.unit(terms[k])),seriesEdge);
    if(O.compare(main,seriesFixed)>=0 && (upperTail || repeated || nextSeries)) {
        const rest=terms.slice(k);
        if(upperTail)rest[0]=upperTail;
        if(repeated)rest.unshift(main);
        const layer=seriesLayer(main,scope),next=collapse(beta,O.join(rest));
        const child=readBeta(next,next,layer,link);
        if(!child || repeated>1n && terms.length>k)return;
        const branch=O.multiple(B.apply(layer.owner,child),repeated || 1n);
        if(reopen) {
            const opened=restoreSeries(out.pop(),child);
            if(!opened)return;
            out.push(opened);
        } else if(closes) {
            const digit=out.pop();
            if(!digit || !point(O.unit(digit),beta))return;
            const path=B.spine(O.unit(digit)),tip=path.at(-1);
            if(path.length<2 || !at(tip.point,beta))return;
            const body=B.enclose(path,B.sum([tip.before,branch]),0,path.length-2);
            out.push(O.multiple(O.unit(digit),O.coefficient(digit)-1n),body);
        } else out.push(branch);
        finish=false;
    } else if(reopen) {
        if(terms.length!==k)return;
        const opened=restoreSeries(out.pop());
        if(!opened)return;
        out.push(opened);
    } else if(terms.length>k) {
        const inner=readSeriesExponent(O.join(terms.slice(k)),beta,scope,undefined,true);
        if(!inner)return;
        out.push(inner);
        finish=false;
    }
    if(!scope && movable(base)) {
        const part=readIndexedBranch(x,base,link);
        if(part)return B.apply(beta,B.sum([...out,part]));
    }
    const extra=readSeriesExponent(O.difference(base,O.log(x)),base,scope,link);
    if(!extra)return;
    if(finish && extra.kind==='number')out.push(O.one);
    const entry=B.apply(beta,B.sum([...out,extra]));
    return follower ? B.sum([entry,follower]) : entry;
}

function readHead(x,scope,link) {
    const base=O.baseOf(x);
    if(x.kind==='projection' && movable(x.subscript) && O.isSuccessor(x.subscript.index)) {
        const folded=O.project(x.subscript,x.argument);
        if(!O.same(folded,x))return readHead(folded,scope,link);
    }
    if(base.kind==='projection' && base.subscript.level===1 && !O.isZero(base.argument) &&
       O.same(O.baseOf(O.unit(O.terms(base.argument)[0])),base.subscript)) {
        const field=O.origin(base.subscript),origin=firstIndex(field);
        if(movable(field)) {
            const prefix=readBeta(field,origin,scope);
            if(!prefix || !point(prefix,beta))return;
            const path=B.spine(prefix),inner=path.findIndex(p=>at(p.point,P.second));
            const marker=scope || inner>0 ? nested.slot : P.self;
            const high=readFactors(base.argument,field,{marker:B.after(marker,1)});
            const low=readSeriesExponent(O.difference(base,O.log(x)),field,scope,link);
            if(!high || !low)return;
            const tail=B.apply(marker,high);
            if(inner<0)return B.apply(beta,B.sum([prefix.argument,tail,low]));
            if(path[inner+1] && at(path[inner+1].point,beta)) {
                const part=B.enclose(path,O.zero,inner+2);
                return B.enclose(path,B.sum([part,tail,low]),0,inner+1);
            }
        }
        if(x!==base || !O.same(O.unit(x.argument),x.subscript))return;
        if(!scope && movable(origin) && field.kind==='point' && field.level===1 && O.compare(field,origin)>0) {
            const prefix=readBeta(origin,origin),factor=readIndexFactor(field,origin);
            if(prefix && factor) {
                const slots=O.multiple(B.apply(nested.slot),O.coefficient(x.argument));
                return B.apply(beta,B.sum([prefix.argument,B.apply(P.second,B.sum([factor.argument,slots]))]));
            }
        }
    }
    if(O.compare(base,initial)<0) {
        if(scope===nested)return readFactor(x,P.second,scope);
        if(O.compare(base,P.edge)>0)return readHigherPoint(x,scope);
        const y=readFactor(x,P.second,scope);
        if(y && (point(y,P.self) || point(y,P.second)))return y;
        return;
    }
    return readBeta(x,firstIndex(base),scope,link);
}

const endsAtAlpha=x=>B.name(leafOf(x)).level===O.alpha.level;

function cutAtSecond(x) {
    if(movable(x) && O.compare(x.index,P.second)>=0 && O.compare(x.index,initial)<0)
        return O.point(2,P.second);
    if(x.kind!=='power')return;
    const terms=O.terms(O.log(x));
    for(let i=0;i<terms.length;i++) {
        const term=terms[i];
        if(O.compare(term,P.second)<0)break;
        const inner=O.compare(term,initial)<0 ? P.second : cutAtSecond(O.unit(term));
        if(inner)return O.omegaPower(O.add(...terms.slice(0,i),inner));
    }
}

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
            if(!seriesArgument(firstIndex(base)))continue;
            const cut=cutAtSecond(t);
            if(!cut)continue;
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

function readIndexPrefix(head,read) {
    const parts=O.terms(head),first=parts[0] && O.unit(parts[0]);
    if(!first || O.compare(first,initial)<0)return;
    const origin=firstIndex(first);
    if(!movable(origin))return;
    const bound=nextIndex(origin);
    if(O.compare(first,bound)<=0)return;
    let k=0;
    while(k<parts.length && O.compare(parts[k],bound)>=0)k++;
    const main=O.join(parts.slice(0,k));
    const link={};
    const prefix=readBeta(main,origin,undefined,link);
    if(!prefix)return;
    const out=[prefix];
    if(k<parts.length) {
        const term=O.unit(parts[k]),b=O.baseOf(term);
        if(principal(b,bound)) {
            const value=O.add(b.argument,O.difference(b,O.log(term)));
            if(O.compare(value,main)>0) {
                const rest=readSeriesExponent(O.difference(main,value),origin,undefined,link);
                if(!rest || O.coefficient(parts[k])!==1n)return;
                out[0]=B.apply(beta,B.sum([prefix.argument,rest]));
            } else {
                const repeated=readBeta(value,origin);
                if(!repeated)return;
                out.push(O.multiple(repeated,O.coefficient(parts[k])));
            }
            k++;
        }
    }
    if(link.target) {
        const follower=readHead(link.target);
        if(!follower)return;
        out.push(follower);
    }
    if(k<parts.length) {
        const tail=O.join(parts.slice(k));
        const extra=O.compare(parts[k],initial)>=0 ? readPlainPrefix(tail,read) : readFactors(tail,P.second);
        if(!extra)return;
        out.push(extra);
    }
    return B.sum(out);
}

function indexCut(x,first,repeated,following) {
    if(movable(x) && movable(x.index)) {
        const origin=firstIndex(x.index);
        if(O.compare(x.index,nextIndex(origin))>=0 || repeated || following && O.compare(following,nextIndex(origin))>=0)
            return {origin,cut:O.point(2,origin)};
    }
    if(x.kind!=='power' || !O.same(firstIndex(x),first))return;
    const shift=O.terms(O.log(x));
    for(let j=0;j<shift.length;j++) {
        const factor=O.unit(shift[j]);
        const inner=indexCut(factor,first,O.coefficient(shift[j])>1n,shift[j+1]);
        const field=factor.kind!=='projection' ? factor : movable(factor.subscript) ? factor.subscript :
            O.same(factor.argument,factor.subscript) ? O.origin(factor.subscript) : factor;
        const origin=inner?.origin ?? firstIndex(field);
        if(!movable(origin) || O.compare(origin,first)>=0)continue;
        if(O.same(shift[j],origin) && !repeated && (!following || O.compare(following,nextIndex(origin))<0))continue;
        return {origin,cut:O.omegaPower(O.add(...shift.slice(0,j),inner?.cut ?? origin))};
    }
}

// A smaller β enumeration after a larger one reopens its α point.
// Below the previous prefix plus this point the projection still binds
// the argument. At the boundary the old prefix is part of the argument.
function readIndexReturn(head,read) {
    const parts=O.terms(head);
    if(!parts.length)return;
    const first=firstIndex(O.unit(parts[0]));
    if(!movable(first) || O.compare(first,initial)<=0)return;
    for(let i=0;i<parts.length;i++) {
        const x=O.unit(parts[i]),base=O.baseOf(x);
        const projected=base.kind==='projection' && movable(base.subscript) && O.isSuccessor(base.subscript.index);
        const split=indexCut(x,first,O.coefficient(parts[i])>1n,parts[i+1]);
        const field=projected ? base.subscript : base.kind==='projection' && O.same(base.subscript,base.argument) ?
            O.origin(base.subscript) : base;
        const origin=split?.origin ?? firstIndex(field),cut=split?.cut;
        if(!movable(origin) || !seriesArgument(origin) || !i && !cut)continue;
        const upper=nextIndex(origin);
        if(O.compare(first,upper)<=0 || !projected && O.compare(x,upper)<0)continue;
        const previous=cut ? O.join([...parts.slice(0,i),cut]) : O.join(parts.slice(0,i));
        let k=i+1,inside;
        if(projected && O.same(base.subscript,upper)) {
            if(O.coefficient(parts[i])!==1n)return;
            inside=O.add(base.argument,O.difference(base,O.log(x)));
        } else {
            while(k<parts.length && O.compare(parts[k],upper)>=0)k++;
            inside=O.join(parts.slice(0,k));
        }
        const terms=O.terms(inside);
        let end=terms.length;
        while(end && O.compare(terms[end-1],upper)<0)end--;
        if(!end)return;
        const link={};
        const main=readIndexSum(O.join(terms.slice(0,end)),origin,link);
        const low=readSeriesExponent(O.join(terms.slice(end)),origin,undefined,link);
        const start=readBeta(origin,origin);
        if(!main || !low || !start)return;
        const branch=B.apply(beta,B.sum([start.argument,B.apply(P.second,main),low]));
        const prefix=readPlainPrefix(previous,read,undefined,branch);
        if(!prefix)return;
        const follow=link.target ? readHead(link.target) : O.zero;
        const suffix=readPlainPrefix(O.join(parts.slice(k)),read);
        if(!follow || !suffix)return;
        return B.sum([prefix,branch,follow,suffix]);
    }
}

function readPrefix(head,read,scope) {
    if(!scope) {
        const bound=readUpper(head) ?? readIndexReturn(head,read) ?? readIndexPrefix(head,read) ?? readBound(head,read);
        if(bound)return bound;
    }
    return readPlainPrefix(head,read,scope);
}

function readPlainPrefix(head,read,scope,following) {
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
        const n=O.coefficient(term);
        if(n>1n && principal(a,beta) && a.argument.kind==='sum' &&
           (O.same(O.baseOf(a.argument.terms[1]),seriesEdge) || principal(a.argument.terms[1],secondBeta) &&
            O.compare(a.argument.terms[1].argument,a.argument.terms[0])<=0)) {
            const path=B.spine(branch),at=path.findIndex(p=>O.same(p.point,P.second));
            if(at<0)return;
            const body=B.enclose(path,O.zero,at+1);
            if(!point(body,beta))return;
            out.push(B.enclose(path,O.multiple(body,n),0,at));
        } else out.push(O.multiple(branch,n));
        if(link.target) {
            follow=readHead(link.target,scope);
            if(!follow || !point(follow,beta))return;
        }
    }
    if(follow && (!following || B.compare(following,follow)<=0))out.push(follow);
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
        let v=headValue(x,scope,open,link,n===1n ? out : undefined);
        if(!v && render && higher(x))v=alphaBody(render(root(x)));
        if(!v)return;
        if(!scope && n>1n && point(x,beta) && movable(firstIndex(v)) &&
           O.compare(v,nextIndex(firstIndex(v)))>0) {
            out.push(v,O.multiple(collapse(nextIndex(firstIndex(v)),v),n-1n));
        } else if(!scope && n>1n && aboveSecond(x) && O.compare(v,thirdEdge)>=0) {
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
        const entry=O.add(head,copies);
        // A partial last copy may stop before its binding point.
        const next=path[j+source] ? B.after(path[j+source].point,1) :
            B.spine(iterate(limit,O.natural(j/i+1),'alter')).at(-1).point;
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

const selfOpening={prefix:B.apply(P.self),base:collapse(P.second,P.second)};

// A repeated prefix can end in an Ω that has yet to be bound. The
// completed base already uses α, but that last occurrence still uses Ω.
function intervalOpening(prefix,base) {
    const open=openEnd(B.apply(O.alpha,prefix)) ? replaceIndex(base,O.Omega,true,true)?.value : undefined;
    return {prefix,base,open};
}

// An α child repeating the entire opening argument starts another
// power of that same point. A shorter opening still belongs to the
// preceding enumeration. Keep the comparison on the bound terms.
function copiedPower(x,opening,final) {
    if(!point(x,O.alpha))return;
    const parts=exposed(x),{prefix,base}=opening;
    let i=0;
    while(i<parts.length && B.comparePoints(B.name(O.unit(parts[i])),O.alpha)>0)i++;
    if(!i || B.compare(O.join(parts.slice(0,i)),prefix))return;
    if(final && i===parts.length && opening.open)return opening.open;
    const exponent=[];
    for(;i<parts.length;i++) {
        const part=parts[i],child=O.unit(part);
        const open=final && i+1===parts.length;
        const value=copiedPower(child,opening,open) ?? factorValue(child,P.second,undefined,open);
        if(!value)return;
        exponent.push(O.multiple(value,O.coefficient(part)));
    }
    return O.times(base,O.omegaPower(O.add(...exponent)));
}

function readCopiedPower(x,opening) {
    const {base,prefix}=opening;
    if(opening.open && O.same(x,opening.open))return B.apply(O.alpha,prefix);
    if(!O.same(O.baseOf(x),base))return;
    const children=[prefix];
    for(const part of O.terms(O.difference(base,O.log(x)))) {
        const unit=O.unit(part);
        const child=readCopiedPower(unit,opening) ?? readFactor(unit,P.second);
        if(!child || B.comparePoints(B.name(child),O.alpha)>0)return;
        children.push(O.multiple(child,O.coefficient(part)));
    }
    return B.apply(O.alpha,B.sum(children));
}

// The leading run at α₂ is an enumeration inside ψ_{α₂}. The next
// α calls are powers of that value. A leaf at α contributes one ω
// factor, including the very first leaf of a run.
function digitPower(digits,closes,opening=selfOpening,final=true) {
    const e=O.add(...O.terms(digits).map((t,k,all)=>{
        const x=O.unit(t);
        // Repeating a point within one call multiplies its argument.
        // Re-entering the call adds a power of the self-projection.
        if(point(x,O.alpha) && O.coefficient(x.argument)>1n && point(O.unit(x.argument),P.self) && O.isZero(O.unit(x.argument).argument))
            return O.multiple(collapse(P.second,O.multiple(P.second,O.coefficient(x.argument))),O.coefficient(t));
        if(opening) {
            const value=copiedPower(x,opening,final && k+1===all.length);
            if(value)return O.multiple(value,O.coefficient(t));
        }
        if(point(x,O.alpha) && point(x.argument,beta)) {
            const value=betaValue(x.argument,undefined,true);
            if(value)return O.multiple(collapse(P.second,value),O.coefficient(t));
        }
        // A high first factor does not turn later D-powers into fresh
        // projections. Evaluate their forest in the original α interval.
        if(point(x,O.alpha) && !O.isZero(x.argument)) {
            const children=exposed(x);
            let i=0;
            while(i<children.length && B.comparePoints(B.name(O.unit(children[i])),O.alpha)>0)i++;
            // Leave a free Ω in its original scope. An outer index lift
            // can bind a whole power or a nested projection at this point.
            const open=final && k+1===all.length;
            if(!i && !(open && openEnd(x))) {
                const low=factorExponent(children,P.second,undefined,open,O.alpha);
                if(low)return O.multiple(O.omegaPower(low),O.coefficient(t));
            }
            if(i && i<children.length && point(O.unit(children[i]),O.alpha)) {
                const part=items=>scalar(powers(B.apply(O.alpha,O.join(items))));
                const low=part(children.slice(i));
                if(O.same(O.baseOf(low),P.D))
                    return O.multiple(O.times(part(children.slice(0,i)),low),O.coefficient(t));
            }
        }
        return scalar(powers(t));
    }));
    return O.add(closes ? O.one : O.zero,closesDigit(digits) ? O.successor(e) : e);
}

function readDigits(e,closes,readPowers,opening=selfOpening) {
    if(closes && O.isZero(e))return;
    const power=closes ? O.difference(O.one,e) : e;
    const decode=value=>B.sum(O.terms(value).map(t=>{
        const x=O.unit(t);
        if(principal(x,P.second) && O.coefficient(x.argument)>1n && O.same(O.unit(x.argument),P.second))
            return O.multiple(B.apply(O.alpha,O.multiple(selfOpening.prefix,O.coefficient(x.argument))),O.coefficient(t));
        if(opening) {
            const child=readCopiedPower(x,opening);
            if(child)return O.multiple(child,O.coefficient(t));
        }
        if(principal(x,P.second) && O.compare(x.argument,initial)>=0) {
            const head=readHead(x.argument);
            if(head && point(head,beta))return O.multiple(B.apply(O.alpha,head),O.coefficient(t));
        }
        if(x.kind==='power') {
            const factors=O.terms(x.exponent);
            let i=0;
            while(i<factors.length && O.compare(factors[i],P.self)>=0)i++;
            if(i && i<factors.length && O.same(O.baseOf(O.unit(factors[i])),P.D)) {
                const part=items=>fromPowers(readPowers(O.omegaPower(O.join(items))));
                const high=part(factors.slice(0,i)),low=part(factors.slice(i));
                if(point(high,O.alpha) && point(low,O.alpha))
                    return O.multiple(B.apply(O.alpha,B.sum([high.argument,low.argument])),O.coefficient(t));
            }
        }
        if(O.compare(x,selfOpening.base)<0) {
            const factors=readFactors(O.log(x),P.second);
            if(factors && O.terms(factors).every(f=>B.comparePoints(B.name(O.unit(f)),O.alpha)<=0))
                return O.multiple(B.apply(O.alpha,factors),O.coefficient(t));
        }
        return fromPowers(readPowers(t));
    }));
    const digits=decode(power);
    if(!closesDigit(digits))return digits;
    if(O.isSuccessor(power))return decode(O.predecessor(power));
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

// A repeated argument ending at a free Ω still has two different
// possible references. The outer one is supplied by the continuation.
// The newly bound one uses the same projection with D added inside it.
function openSelfCopy(digits,power) {
    const first=B.apply(O.alpha,B.sum([selfOpening.prefix,digits]));
    if(!openEnd(first))return;
    const bound=B.rebind(first,{point:O.Omega,image:lower});
    const path=B.spine(bound),end=path.at(-1);
    if(!at(end.point,B.after(lower,1)))return;
    const free=B.enclose(path,B.sum([end.before,B.apply(lower)]),0,path.length-2);
    const open=O.times(selfOpening.base,O.omegaPower(digitPower(digits,false)));
    const fill=tail=>replaceIndex(open,collapse(O.alpha,O.add(P.second,power,tail)),false)?.value;
    return {free,bound,open,fill};
}

// In a sum, the next copy is under the next Ω point. Undo that
// change of scope before reading its exponent. An open final factor
// needs its own closing step before the copy is a whole summand.
function selfSummands(slot) {
    let host=O.Omega;
    const values=[];
    while(slot) {
        host=B.after(host,1);
        if(!point(slot,host) || !point(slot.argument,O.alpha))return;
        const parts=exposed(slot.argument);
        if(!parts.length)return;
        const tail=parts.at(-1);
        slot=point(tail,B.after(host,1)) ? tail : undefined;
        const close=O.isOne(tail);
        const inner=B.apply(O.alpha,O.join(slot || close ? parts.slice(0,-1) : parts));
        const local=B.rebind(inner,{point:host,image:O.Omega}).argument;
        const [head,...digits]=O.terms(local);
        if(!head || !point(head,P.self) || !O.isZero(head.argument) ||
           digits.some(d=>!point(O.unit(d),O.alpha)))return;
        if(!slot && openEnd(B.apply(O.alpha,local))!==close)return;
        values.push(O.times(selfOpening.base,O.omegaPower(digitPower(O.join(digits),false,selfOpening,false))));
    }
    return O.add(...values);
}

function readSelfSum(parts,readPowers) {
    const copies=[];
    let host=O.Omega,close;
    for(const part of parts) {
        const shift=O.difference(selfOpening.base,O.log(O.unit(part)));
        const digits=readDigits(shift,false,readPowers);
        if(!digits)return;
        const body=B.sum([selfOpening.prefix,digits]);
        const item=B.apply(O.alpha,body);
        close=openEnd(item);
        if(close && !copies.length && parts.length===2 && O.coefficient(part)===1n) {
            const copy=openSelfCopy(digits,part);
            if(copy) {
                const extra=parts[1],next=copy.fill(P.D),follow=copy.fill(O.zero);
                const continued=follow && O.same(extra,follow);
                const inner=next && O.same(extra,next) ? copy.bound :
                    continued || O.same(extra,copy.open) ? copy.free : undefined;
                if(inner) {
                    const current=B.apply(O.alpha,B.sum([body,B.apply(lower,inner)]));
                    const tail=continued ? B.apply(O.alpha,B.sum([body,O.one])) : O.zero;
                    return parameters(B.apply(O.Omega,B.sum([current,tail])));
                }
            }
        }
        if(!close && parts.length===1) {
            const limit=root(B.sum([body,B.apply(O.alpha)]));
            return parameters(iterate(limit,O.natural(O.coefficient(part))));
        }
        for(let n=O.coefficient(part);n>0n;n--) {
            copies.push({host,body:B.rebind(item,{point:O.Omega,image:host}).argument});
            host=B.after(host,1);
        }
    }
    let {body,host:outer}=copies.pop();
    if(close)body=B.sum([body,O.one]);
    while(copies.length) {
        const parent=copies.pop();
        body=B.sum([parent.body,B.apply(outer,B.apply(O.alpha,body))]);
        outer=parent.host;
    }
    return parameters(root(body));
}

// Cross the D endpoint of the final exponent without closing the
// enclosing α digit a second time. The new summand is outside the
// product, even if it begins at the very same self-projection.
function replaceDigitEnd(digits,replace) {
    const path=B.spine(digits);
    let i=1;
    while(i<path.length && at(path[i].point,O.alpha))i++;
    if(i===path.length)i--;
    if(i<1 || !at(path[0].point,O.alpha))return;
    const next=replace(B.apply(path[i].point,B.enclose(path,O.zero,i+1)));
    if(next)return B.enclose(path,B.sum([path[i].before,next]),0,i-1);
}

function writeCrossing(digits) {
    let extra;
    const before=replaceDigitEnd(digits,slot=>{
        if(!point(slot,lower) || !point(slot.argument,O.alpha))return;
        extra=O.isZero(slot.argument.argument) ? O.times(P.D,O.omega) : selfSummands(slot);
        if(extra)return B.apply(O.alpha);
    });
    if(!before)return;
    const shift=O.predecessor(digitPower(before,false));
    return O.add(P.second,O.times(selfOpening.base,O.omegaPower(shift)),extra);
}

function readCrossing(shift,extra,readPowers) {
    const before=readDigits(O.successor(shift),false,readPowers);
    if(!before || !closesDigit(before))return;
    let child;
    if(O.same(extra,O.times(P.D,O.omega)))child=B.apply(O.alpha);
    else if(O.same(O.baseOf(extra),selfOpening.base)) {
        const power=O.difference(selfOpening.base,O.log(extra));
        const digits=readDigits(power,false,readPowers);
        if(!digits)return;
        child=B.apply(O.alpha,B.sum([selfOpening.prefix,digits]));
        const open=openEnd(child);
        child=B.rebind(child,{point:O.Omega,image:lower});
        if(open)child=B.apply(O.alpha,B.sum([child.argument,O.one]));
    }
    if(!child)return;
    const digits=replaceDigitEnd(before,x=>point(x,O.alpha) && O.isZero(x.argument) && B.apply(lower,child));
    if(digits)return parameters(root(B.sum([selfOpening.prefix,digits])));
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
    // α₂ stays outside. Only the copies inside the returning projection
    // contribute powers of ψ_{α₂}(α₂), even when the exponent also returns.
    const opening=O.same(base,P.second) ? selfOpening : intervalOpening(O.join(xs.slice(0,i)),base);
    const digits=O.join(xs.slice(i,j));
    if(opening===selfOpening && i<j && j===xs.length && !O.isZero(O.unit(xs[j-1]).argument)) {
        const crossing=writeCrossing(digits);
        if(crossing)return crossing;
    }
    const shift=digitPower(digits,closes,opening,j===xs.length);
    if(opening===selfOpening && j+1===xs.length && point(xs[j],lower)) {
        const first=O.times(opening.base,O.omegaPower(shift));
        const copy=openSelfCopy(digits,first);
        if(copy) {
            const inner=xs[j].argument;
            if(!B.compare(inner,copy.free))return O.add(base,first,copy.open);
            if(!B.compare(inner,copy.bound)) {
                const end=copy.fill(P.D);
                if(end)return O.add(base,first,end);
            }
        }
        const extra=selfSummands(xs[j]);
        if(extra)return O.add(base,first,extra);
    }
    const rest=scalar(parameters(O.join(xs.slice(j))));
    if(O.isZero(shift))return O.add(base,rest);
    const power=O.times(opening.base,O.omegaPower(shift));
    return opening===selfOpening ? O.add(base,power,rest) : O.add(power,rest);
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
    if(O.same(term,P.second) && parts.length===3 && O.same(O.baseOf(parts[1]),selfOpening.base)) {
        const power=O.difference(selfOpening.base,O.log(parts[1]));
        if(!O.isSuccessor(power) && O.compare(power,P.D)>=0) {
            const crossing=readCrossing(power,parts[2],readPowers);
            if(crossing)return crossing;
        }
    }
    if(O.same(term,P.second) && parts.length>1 && (parts.length>2 || O.coefficient(parts[1])>1n) &&
       parts.slice(1).every(t=>O.same(O.baseOf(O.unit(t)),selfOpening.base)))
        return readSelfSum(parts.slice(1),readPowers);
    const returned=O.same(term,P.second) && parts.length>1 && O.coefficient(parts[1])===1n &&
        O.same(O.baseOf(parts[1]),selfOpening.base);
    const digits=returned ?
        readDigits(O.difference(selfOpening.base,O.log(parts[1])),false,readPowers,selfOpening) :
        readDigits(shift,closes,readPowers,intervalOpening(prefix,base));
    if(!digits)return;
    const rest=readRest(O.join(parts.slice(returned ? 2 : 1)));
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
    if(i<j || closes) {
        const digits=O.join(xs.slice(i,j));
        const exponent=digitPower(digits,closes);
        const tail=O.terms(exponent).at(-1);
        const finite=tail?.kind==='number' ? tail : O.zero;
        const high=O.isZero(finite) ? exponent : O.join(O.terms(exponent).slice(0,-1));
        value=O.times(collapse(P.second,O.add(head,high)),O.omegaPower(finite));
    }
    const n=j+1===xs.length && repeated(xs[j],true);
    if(n && !O.isOmega(n)) {
        // The first copy is already present when the prefix ends in α.
        value=O.isZero(value) ? O.multiple(collapse(P.second,head),BigInt(n.value)-1n) :
            O.multiple(value,BigInt(n.value));
        j++;
    }
    const rest=scalar(parameters(O.join(xs.slice(j))));
    return collapse(O.Omega,collapse(O.alpha,O.add(head,value,rest)));
}

// Only the final occurrence is available for this fold. An earlier
// occurrence, or a factor with another multiplier on its right, keeps
// its own subscript.
function sameEndpoint(head,value) {
    if(O.same(head,value))return true;
    const left=[];
    let parts=O.terms(value);
    while(parts.at(-1)?.kind==='power') {
        left.push(O.join(parts.slice(0,-1)));
        parts=O.terms(parts.at(-1).exponent);
    }
    const last=parts.at(-1);
    if(!left.length || last?.kind!=='projection' || !O.same(last.subscript,last.argument))return false;
    const bound=last.subscript;
    if(bound.kind!=='point' || bound.level!==1 || !movable(B.anchor(bound) ?? O.zero))return false;
    let folded=O.add(O.join(parts.slice(0,-1)),bound);
    while(left.length)folded=O.add(left.pop(),O.omegaPower(folded));
    return O.same(head,folded);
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
        if(leaf.point.level===2 && leaf.point.index.kind==='number' && !O.isOne(leaf.point.index)) {
            const owner=O.point(2,O.predecessor(leaf.point.index));
            const marker=B.after(owner,1);
            const end=B.apply(marker,B.apply(B.after(marker,1)));
            const start=B.enclose(path,B.sum([leaf.before,end]),0,path.length-2);
            const value=prefixValue(start);
            if(value && sameEndpoint(head,value))prefix=start;
        }
    }
    const closes=endsAtAlpha(last(prefix));
    let digits=O.zero;
    if(returned) {
        const e=O.add(O.difference(start,base.argument),O.difference(base,O.log(t)));
        const empty=!closes && O.isZero(e);
        if(!empty)digits=readDigits(e,closes,readPowers);
        if(!digits)return;
        if(empty || O.coefficient(a[i])>1n) {
            if(i+1!==a.length)return;
            const limit=root(B.sum([prefix,digits,B.apply(O.alpha)]));
            return parameters(iterate(limit,O.natural(O.coefficient(a[i])+BigInt(empty))));
        }
        i++;
    } else if(closes)return;
    const outer=readRest(O.join(a.slice(i)));
    const before=parameters(root(B.sum([prefix,digits])));
    return P.call(O.Omega,P.call(O.alpha,P.sum([before.argument.argument,outer])));
}
