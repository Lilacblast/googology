import * as O from './Ordinal.mjs';
import {apply,after,isTop,comparePoints,append,compare as compareCalls} from './Binding.mjs';
import {occurrences} from './Spelling.mjs';
import {D,second,edge,self,base,exponent,factor,call,power,compare,sum} from './Parameters.mjs';

// In the argument of α, collect a run at the same point before
// projecting. Its lower summands remain outside that projection.
const first=t=>O.unit(O.terms(t)[0]);
const same=(p,q)=>p===q || p.kind==='point' && q.kind==='point' && !comparePoints(p,q);
const nextSelf=after(self,1);
const open=(s,scope,raised)=>{
    if(!scope)return O.zero;
    if(raised || s.level<scope.level)return s;
    if(s.level===1)return O.zero;
    const b=O.boundary(s,s.level-1);
    return s.level===scope.level ? b : factor(b,O.one);
};

function group(role,head) {
    if(!head)return;
    if(role==='ordinary') {
        if(comparePoints(head,O.alpha)<=0)return D;
        if(same(head,self))return self;
        if(same(head,second))return edge;
    }
    if(role==='power' || role===D)return comparePoints(head,O.alpha)<=0 ? D : undefined;
    if(role===edge && comparePoints(head,second)<=0)return edge;
    if(role===self && comparePoints(head,self)<=0)return self;
}

function inGroup(layer,point,outer) {
    if(!layer || comparePoints(point,O.alpha)<0)return 'ordinary';
    if(same(point,O.alpha))return outer ? 'power' : D;
    if(same(point,self))return layer===edge ? 'between' : self;
    return edge;
}

// A return in the current interval contributes a successor. Opening
// a strictly higher point starts its own enumeration instead.
function raisedUnit(x) {
    if(x.kind==='projection')return same(x.subscript,edge);
    if(x.kind!=='factor' || compare(x.exponent,D)<0)return false;
    const h=first(x.exponent);
    return O.isOne(x.base) || h.kind!=='projection' || comparePoints(h.subscript,x.base)<=0;
}
function shifted(x) {
    return O.terms(x).some(t=>raisedUnit(O.unit(t)));
}
function lowIndex(t) {
    if(O.isZero(t))return O.one;
    if(t.kind==='number')return O.successor(t);
    return t;
}
function alphaArgument(layer,parts) {
    let i=0;
    while(i<parts.length && parts[i].inside)i++;
    let t=sum(parts.slice(0,i).map(x=>x.value));
    if(shifted(t))t=sum([t,O.one]);
    const head=layer===D ? factor(D,lowIndex(t)) : call(layer===edge ? second : self,t);
    return sum([head,...parts.slice(i).map(x=>x.value)]);
}

function component(x) {
    const {point,scope,role,kids}=x;
    const body=()=>sum(kids.map(y=>y.value));
    if(role==='power')return power(body());
    if(role==='between')return call(edge,sum([edge,body()]));
    if(role!=='ordinary')return factor(role,body());
    if(same(point,O.alpha))return call(point,x.layer ? alphaArgument(x.layer,kids) :
        kids.length ? body() : factor(D,O.one));
    const start=open(point,scope?.point,x.raised);
    return call(point,sum([start,body()]));
}

export const parameters=t=>evaluate(t,false);
export const powers=t=>evaluate(t,true);

function evaluate(t,asPowers) {
    if(isTop(t))return O.upper;
    const nodes=occurrences(t);
    for(const x of nodes) {
        const p=x.parent;
        const outer=p?.role==='ordinary';
        x.role=asPowers && !p ? 'power' : inGroup(p?.layer,x.point,outer);
        x.raised=p?.role===self && !p.layer && same(x.point,nextSelf);
        x.inside=x.role!=='ordinary';
        if(x.role!=='ordinary' || same(x.point,O.alpha))x.layer=group(x.role,x.kids[0]?.point);
    }
    const roots=[];
    for(let i=nodes.length-1;i>=0;i--) {
        const x=nodes[i];
        x.value=O.multiple(component(x),x.copies);
        if(!x.parent)roots.push(x.value);
    }
    return sum(roots.reverse());
}

function invalid() {throw new SyntaxError('投影参数与该层的起点或幂次不符');}
function stripStart(t,h) {
    if(O.isZero(h))return t;
    const parts=O.terms(t);
    if(!parts.length || compare(parts[0],h))invalid();
    return O.join(parts.slice(1));
}

function splitAlpha(t) {
    const parts=O.terms(t),h=parts[0];
    if(!h || O.coefficient(h)!==1n)return;
    let layer,body;
    if(h.kind==='factor' && same(h.base,D)) {
        layer=D;
        body=h.exponent.kind==='number' ? O.predecessor(h.exponent) : h.exponent;
    } else if(h.kind==='projection' && (same(h.subscript,self)||same(h.subscript,second))) {
        layer=same(h.subscript,second) ? edge : self;
        body=h.argument;
    } else return;
    if(shifted(body)) {
        if(!O.isSuccessor(body))invalid();
        const terms=O.terms(body);
        body=sum([...terms.slice(0,-1),O.predecessor(terms.at(-1))]);
    }
    return {layer,body,tail:O.join(parts.slice(1))};
}

function children(role,t) {
    if(O.isZero(t) || role==='ordinary' || role==='between')return;
    const head=first(t);
    if(role===edge && (same(base(head),edge) || head.kind==='projection' && same(head.subscript,edge)))return edge;
    if(role===self && same(base(head),self))return self;
    if(same(base(head),D))return D;
}

function member(x,layer,outer) {
    if(layer) {
        if(outer && (O.isOne(x) || x.kind==='factor' && O.isOne(x.base)))
            return {point:O.alpha,body:exponent(x),role:'power'};
        if(!outer && same(base(x),D))return {point:O.alpha,body:exponent(x),role:D};
        if(layer!==D && same(base(x),layer))
            return {point:layer===edge ? second : self,body:exponent(x),role:layer};
        if(layer===edge && x.kind==='projection' && same(x.subscript,edge))
            return {point:self,body:stripStart(x.argument,edge),role:'between'};
    }
    if(O.isOne(x))return {point:O.Omega,body:O.zero,role:'ordinary'};
    if(x.kind!=='projection')invalid();
    return {point:x.subscript,body:x.argument,role:'ordinary'};
}

// The inverse is needed only for editing and expansion. Comparing two
// values never calls it. The exponent of a coefficient is read once.
export const fromParameters=value=>decode(value,false);
export const fromPowers=value=>decode(value,true);

function decode(value,asPowers) {
    if(isTop(value))return O.upper;
    const roots=[],work=[];
    function push(t,parent,layer,outer) {
        const parts=O.terms(t);
        for(let i=parts.length-1;i>=0;i--) {
            const x=member(O.unit(parts[i]),layer,outer);
            work.push({...x,parent,n:O.coefficient(parts[i])});
        }
    }
    if(asPowers)push(value,{point:O.Omega,args:roots},D,true);
    else push(value);
    while(work.length) {
        const x=work.pop(),{point:s,role,parent}=x;
        if(x.args) {
            const parts=parent?.args??roots,u=apply(s,O.join(x.args));
            if(parts.length && compareCalls(O.unit(parts.at(-1)),u)<0)invalid();
            append(parts,O.multiple(u,x.n));
            continue;
        }
        let scope=parent;
        while(scope && comparePoints(scope.point,s)>=0)scope=scope.scope;
        const expected=scope ? after(scope.point,s.level) : O.Omega;
        if(comparePoints(expected,s))invalid();
        x.scope=scope;
        x.args=[];
        work.push(x);
        let body=x.body;
        if(role==='ordinary') {
            if(same(s,O.alpha)) {
                const g=splitAlpha(body);
                if(g) {
                    push(g.tail,x);
                    push(g.body,x,g.layer,true);
                    continue;
                }
            } else {
                const raised=parent?.role===self && same(s,nextSelf);
                body=stripStart(body,open(s,scope?.point,raised));
            }
        }
        push(body,x,children(role,body),false);
    }
    return O.join(roots);
}
