import * as O from './Ordinal.mjs';
import * as P from './Parameters.mjs';
import {parameters,fromParameters} from './Arguments.mjs';
import * as Formula from './Formula.mjs';
import {expandIndices} from './Lower.mjs';
import {secondArgument} from './Higher.mjs';
import {readLifted,readReturn,readLiftedFull,scopedProject} from './Returns.mjs';
import {atStart} from './Binding.mjs';

// The same mapper handles the part generated solely by finite addition
// and powers of ω, including arbitrarily large right coefficients.
export function arithmetic(x,build) {
    const todo=[{x}],done=new Map();
    while(todo.length) {
        const job=todo.at(-1),t=job.x;
        if(t.kind==='number'||done.has(t)) {
            todo.pop();
            if(t.kind==='number')done.set(t,t);
            continue;
        }
        if(!job.children){
            if(t.kind==='sum')job.children=t.terms;
            else if(t.kind==='multiple')job.children=[t.unit];
            else if(build && t.kind==='power')job.children=[t.exponent];
            else if(!build && t.kind==='projected' && atStart(t.subscript))
                job.children=[t.argument];
            else return;
            for(const child of job.children)todo.push({x:child});
        } else {
            todo.pop();
            const value=done.get(job.children[0]);
            if(t.kind==='sum')done.set(t,O.join(job.children.map(k=>done.get(k))));
            else if(t.kind==='multiple')done.set(t,O.multiple(value,O.coefficient(t)));
            else done.set(t,build ? build(O.Omega,value) : O.omegaPower(value));
        }
    }
    return done.get(x);
}

// Numbered points below the first self-projection are read as iterations
// of the Ω enumeration. A repeated, still open index belongs to its
// enclosing enumeration. Evaluate its powers before closing that scope.
function enumeration(value) {
    const stack=[],roots=[];
    function close() {
        const x=stack.pop(),parent=stack.at(-1);
        const b=P.sum(x.body);
        let v;
        if(!x.marker)v=P.call(x.s,b);
        else if(!parent.marker) {
            let i=P.sum(x.index);
            if(i.kind==='number')i=O.successor(i);
            else if(x.large)i=P.sum([i,O.one]);
            v=P.call(x.s,P.sum([P.factor(P.D,i),b]));
        } else if(!stack.at(-2)?.marker) {
            if(P.compare(b,P.D)>=0)parent.large=true;
            parent.index.push(O.multiple(P.power(b),x.n));
            return;
        } else v=P.factor(P.D,b);
        (parent?.body??roots).push(O.multiple(v,x.n));
    }
    for(const p of expandIndices(value)) {
        while(stack.length>p.depth)close();
        stack.push({s:p.point,n:p.copies??1n,marker:p.point.level===2,body:[],index:[]});
    }
    while(stack.length)close();
    return P.sum(roots);
}

const firstSelf=O.project(O.Omega,O.project(O.alpha,P.second));
const beforeSecond=O.project(P.self,P.self);
const alphaLimit=O.point(2,O.omega);
const next=O.boundary(O.first(3),2);
const third=O.point(2,O.natural(3));
const omegaAfterSecond=O.point(1,O.add(P.second,O.natural(2)));
const omegaAfterFirst=O.point(1,O.add(O.alpha,O.natural(3)));
const first=t=>O.unit(O.terms(t)[0]);
const rest=(x,b)=>O.difference(b,O.log(x));
const unsupported=()=>{throw new SyntaxError('需要写明此处的投影参数');};
function terms(x,read) {
    return P.sum(O.terms(x).map(t=>O.multiple(read(O.unit(t)),O.coefficient(t))));
}

function regular(x) {
    if(O.isOne(x))return O.one;
    const b=O.baseOf(x);
    if(O.isOmega(b))return P.call(O.Omega,terms(O.log(x),regular));
    if(b.kind==='point' && b.level===1 && b.index.kind==='number')
        return P.call(O.point(1,O.successor(b.index)),terms(rest(x,b),regular));
    if(O.same(x,P.self))return P.call(P.second,P.edge);
    if(b.kind==='point' && b.level===1 && O.compare(b,P.D)<0) {
        const v=enumeration(O.project(O.Omega,x));
        if(v.kind==='projection' && O.same(v.subscript,O.Omega))return v.argument;
        return unsupported();
    }
    if(b.kind!=='projection')return unsupported();
    const s=b.subscript,t=O.add(b.argument,rest(x,b));
    if(O.same(s,O.alpha))return atAlpha(t);
    if(O.same(s,P.self) || O.same(s,P.edge)) {
        if(O.compare(t,s)<0)return unsupported();
        if(O.same(s,P.edge) && O.compare(t,omegaAfterSecond)>=0) {
            // A rise after the intermediate Ω is read from α₂.
            const shifted=O.mapArithmetic(t,z=>O.same(z,P.second) ? O.alpha : z);
            return P.call(s,P.sum([s,indexTerm(shifted,P.self)]));
        }
        return P.call(s,P.sum([s,terms(O.difference(s,t),regular)]));
    }
    return P.call(s,terms(t,regular));
}

// Resolve the exponent of a return at the point where it is used.
// D is the initial value here. Ω_{α+2} is ψ_{α₂}(Ω_{α₂+1}).
function exponentTerm(x) {
    if(O.compare(x,P.D)<0)return regular(x);
    if(O.compare(x,beforeSecond)<0)
        return P.factor(P.D,terms(O.difference(P.D,O.log(x)),exponentTerm));
    if(O.same(x,P.second) || O.same(x,beforeSecond))return beforeSecond;
    if(O.compare(x,P.self)<0)return regular(x);
    const body=secondArgument(x);
    if(body && O.compare(body,O.point(2,O.omega))>=0 &&
       x.kind==='projection' && O.same(x.subscript,P.second))return atAlpha(body).argument;
    if(body && O.compare(body,P.edge)>=0)
        return P.call(P.second,series(body,P.edge));
    return unsupported();
}

function readExponent(x) {
    const called=!O.isZero(x) && O.compare(first(x),beforeSecond)>=0;
    return terms(x,t=>called && O.same(t,P.D) ?
        P.call(O.alpha,P.factor(P.D,O.one)) : exponentTerm(t));
}

function indexTerm(x,weight) {
    if(O.compare(x,weight)>=0) {
        const e=O.difference(weight,O.log(x));
        if(O.same(e,x)) {
            if(weight===P.self && O.same(x,O.point(1,O.add(O.alpha,O.omega))))
                return P.call(P.second,P.factor(P.edge,O.one));
            if(weight===P.self && O.same(x,omegaAfterFirst))return P.call(x,x);
            if(weight===P.edge && O.same(x,third))return P.call(omegaAfterSecond,omegaAfterSecond);
            if(weight===P.edge && O.same(x,omegaAfterSecond))return P.call(third,O.boundary(third,1));
            return unsupported();
        }
        return P.factor(weight,terms(e,t=>indexTerm(t,weight)));
    }
    if(weight===P.edge && O.compare(x,P.second)>=0)return regular(x);
    return exponentTerm(x);
}

// Ω_{α_n+2} in the second interval closes n−1 further α projections.
// Their opening points are successors, each in its own scope.
function risingIndex(b) {
    if(b.kind!=='point' || b.level!==1 || b.index.kind!=='sum')return;
    const [a,n]=b.index.terms;
    if(b.index.terms.length!==2 || a.kind!=='point' || a.level!==2 ||
       a.index.kind!=='number' || O.isOne(a.index) || !O.same(n,O.natural(2)))return;
    let t=O.zero;
    for(let k=BigInt(a.index.value)+1n;k>2n;k--) {
        const s=O.point(2,O.natural(k));
        t=P.call(s,P.sum([O.boundary(s,1),t]));
    }
    return t;
}

function raisedIndex(x,weight) {
    const b=O.baseOf(x);
    if(O.compare(b,weight)<=0)return;
    if(weight===P.edge) {
        const higher=risingIndex(b);
        if(higher && O.same(b,x))return higher;
    }
    // A factor after the new point belongs inside the new projection.
    if(weight===P.self && !O.same(b,x) && b.kind==='point' && b.level===1) {
        const lead=indexTerm(b,weight);
        if(lead.kind==='projection')
            return P.call(lead.subscript,P.sum([lead.argument,terms(rest(x,b),u=>
                O.same(u,P.D) ? P.call(O.alpha,P.factor(P.D,O.one)) : regular(u))]));
    }
}

function series(t,weight) {
    if(O.compare(t,weight)<0)return unsupported();
    return terms(t,x=>{
        if(O.compare(x,weight)>=0)
            return P.factor(weight,raisedIndex(x,weight) ??
                terms(O.difference(weight,O.log(x)),u=>indexTerm(u,weight)));
        if(weight===P.edge && O.compare(x,P.second)>=0)return regular(x);
        return P.power(readExponent(O.log(x)));
    });
}

function atAlpha(t) {
    const a=first(t),b=O.baseOf(a),tail=O.join(O.terms(t).slice(1));
    let main;
    if(O.same(b,alphaLimit)) {
        const r=rest(a,b);
        const body=O.same(r,O.successor(P.D)) ? P.call(O.alpha,P.factor(P.D,O.one)) : terms(r,regular);
        main=P.call(O.first(3),P.sum([P.factor(next,O.one),body]));
    } else if(O.same(b,third) || b.kind==='point' && b.level===1 && O.compare(b,P.edge)>0) {
        main=P.call(P.second,series(a,P.edge));
    } else if(O.same(b,P.second) || b.kind==='projection' && O.same(b.subscript,P.self)) {
        const suffix=O.same(b,P.second) ?
            O.mapArithmetic(rest(a,b),z=>O.same(z,P.second) ? beforeSecond : z) : rest(a,b);
        const u=O.add(O.same(b,P.second) ? P.self : b.argument,suffix);
        main=P.call(P.self,series(u,P.self));
    } else {
        const u=secondArgument(a);
        if(!u)return unsupported();
        if(O.compare(u,P.edge)<0) {
            const shifted=O.mapArithmetic(u,z=>O.same(z,P.second) ? P.self : z);
            main=P.call(P.self,series(shifted,P.self));
        } else main=P.call(P.second,series(u,P.edge));
    }
    return P.call(O.alpha,P.sum([O.multiple(main,O.coefficient(O.terms(t)[0])),terms(tail,regular)]));
}

function ordinary(x) {
    if(x.kind==='power') {
        const v=arithmetic(x,P.call);
        if(v)return v;
    }
    if(O.compare(x,firstSelf)<0)return enumeration(x);
    return diagonal(x) ?? regular(x);
}

// In a digit of a returned projection the next point opens an ordinary
// argument. Its lower children remain calls, not powers of the digit.
function returnExponent(t) {
    const base=O.baseOf(t);
    if(O.same(base,P.self) || O.same(base,beforeSecond)) {
        const s=O.same(base,P.self) ? P.second : P.self;
        const start=s===P.second ? P.edge : P.self;
        const children=terms(rest(t,base),x=>O.same(x,P.D) ?
            P.call(O.alpha,P.factor(P.D,O.one)) : returnExponent(x));
        return P.call(s,P.sum([start,children]));
    }
    return exponentTerm(t);
}

function withReturns(x) {
    if(x.kind==='power') {
        const b=O.baseOf(x);
        if(b.kind==='projection' && O.same(b.subscript,O.Omega) && O.compare(b,firstSelf)>=0) {
            const part=principal(b);
            if(part.kind==='projection' && O.same(part.subscript,O.Omega))
                return P.call(O.Omega,P.sum([part.argument,terms(rest(x,b),regular)]));
        }
    }
    if(x.kind==='projection' && O.same(x.subscript,O.Omega) &&
       (x.argument.kind==='sum' || x.argument.kind==='multiple')) {
        const a=terms(x.argument,t=>{
            if(O.compare(t,O.project(O.alpha,P.second))<0)return regular(t);
            const part=principal(O.project(O.Omega,t));
            if(part.kind==='projection' && O.same(part.subscript,O.Omega))return part.argument;
            return regular(t);
        });
        return P.call(O.Omega,a);
    }
    const opened=readReturn(x,ordinary,
        e=>terms(e,t=>{
            const exponent=O.log(t),called=O.compare(exponent,beforeSecond)>=0;
            return P.power(terms(exponent,u=>called && O.same(u,P.D) ?
                P.call(O.alpha,P.factor(P.D,O.one)) : returnExponent(u)));
        }),
        rest=>terms(rest,regular));
    return opened ?? ordinary(x);
}

function principal(x) {
    // A complete Ω enumeration already resolves its own indices. Taking
    // a point out of that enumeration would also move its local binders.
    if(O.compare(x,firstSelf)<0)return ordinary(x);
    try {
        const lifted=readLifted(x,withReturns);
        if(lifted)return lifted;
    } catch(e) {
        if(!(e instanceof SyntaxError || e instanceof RangeError || e instanceof TypeError))throw e;
    }
    try {return withReturns(x);}
    catch(e) {
        if(!(e instanceof SyntaxError || e instanceof RangeError || e instanceof TypeError))throw e;
        return ordinary(x);
    }
}

function diagonal(x) {
    let level=0,t=x;
    while(t.kind==='projection' && t.subscript.level===level+1 && O.isOne(t.subscript.index)) {
        level++;
        t=t.argument;
    }
    if(!level || t.kind!=='point' || t.level!==level || !O.isOmega(t.index))return;
    let body=O.zero;
    for(let k=level+1;k>=1;k--) {
        const s=O.first(k);
        if(k>2 || k===2 && O.isZero(body))body=P.sum([P.factor(O.boundary(s,k-1),O.one),body]);
        body=P.call(s,body);
    }
    return body;
}

// In the full syntax all scalar constants are written inside their
// projection. Naked Ω indices, I, M and powers need arithmetic expansion.
function writtenOut(x) {
    if(x===O.upper)return true;
    const todo=[{v:x,calls:true}];
    while(todo.length) {
        const {v:a,calls}=todo.pop();
        for(const t of O.terms(a)) {
            const u=O.unit(t);
            if(O.isOne(u))continue;
            if(u.kind!=='projection') {
                if(calls || !O.isOne(P.base(u)) && !P.regular(P.base(u)))return false;
                if(u.kind==='factor')todo.push({v:u.exponent});
                continue;
            }
            const s=u.subscript;
            if(!P.regular(s))return false;
            if(calls && O.same(s,O.alpha)) {
                const h=first(u.argument);
                if(!h || !(h.kind==='factor' && O.same(h.base,P.D) || h.kind==='projection'))return false;
                if(h.kind==='projection' && O.same(h.subscript,O.first(3))) {
                    const v=first(h.argument);
                    if(v?.kind!=='factor' || !O.same(v.base,O.boundary(h.subscript,2)) || !O.isOne(v.exponent))return false;
                }
                if(h.kind==='projection' && (O.same(h.subscript,P.second) || O.same(h.subscript,P.self))) {
                    const v=first(h.argument);
                    const b=O.same(h.subscript,P.second) ? P.edge : P.self;
                    if(!v || v.kind==='projection' || !O.same(P.base(v),b))return false;
                }
            }
            todo.push({v:u.argument,calls:calls && s.level===1 && s.index.kind==='number'});
        }
    }
    return true;
}

export function readFull(text,reading={}) {
    try {
        const v=readLiftedFull(text,writtenOut,reading);
        if(!v)return;
        const d=diagonal(v);
        if(d)return d;
        if(!writtenOut(v))return;
        // A short expression can use the same product with a different
        // scope. Accept a merged full form only if its bindings close.
        if(reading.merged) {
            // A finite Ω in a compact product can be an ordinary index.
            // Retain that reading when it already closes in this scope.
            if(reading.replacement?.index.kind==='number') {
                try {
                    const other=readShort(text),t=fromParameters(other);
                    if(!P.compare(parameters(t),other)) {
                        reading.term=t;
                        return other;
                    }
                } catch(e) {
                    if(!(e instanceof SyntaxError || e instanceof RangeError || e instanceof TypeError))throw e;
                }
            }
            const t=fromParameters(v);
            if(P.compare(parameters(t),v))return;
            reading.term=t;
        }
        return v;
    } catch(e) {
        if(!(e instanceof SyntaxError || e instanceof RangeError || e instanceof TypeError))throw e;
    }
}

export const parseBound=text=>Formula.parse(text,{project:scopedProject});

function readShort(text) {
    const x=parseBound(text);
    return x===O.upper ? x : terms(x,principal);
}

export function readValue(text,reading) {
    return readFull(text,reading) ?? readShort(text);
}
