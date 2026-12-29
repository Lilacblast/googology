import * as O from './Ordinal.mjs';
import {parse,print} from './Formula.mjs';
import {after,name,body,atStart,apply,sum,compare,comparePoints,isTop} from './Binding.mjs';

// Expanded spelling. An opening in the next family starts at the ω-th
// point of the previous family. A return to a lower family starts with
// self-projection. In a higher leading argument this start is absorbed.
function enter(parent,point,args) {
    let scope=parent;
    while(scope && comparePoints(scope.point,point)>=0)scope=scope.scope;
    const expected=scope ? after(scope.point,point.level) : O.Omega;
    if(comparePoints(point,expected))return different();
    return {point,scope,first:args.length && O.unit(args[0])};
}

const second=after(O.alpha,2),secondBoundary=O.boundary(second,1);
const opensSecond=(s,scope)=>scope && O.same(s,second) && O.same(scope.point,O.alpha);

function startsScale(parent,local,x) {
    return parent && (opensSecond(local.point,local.scope) || parent.first===x && local.scope===parent);
}

function leading({point:s,scope},args) {
    if(opensSecond(s,scope))return secondBoundary;
    if(!scope || args.length && comparePoints(name(O.unit(args[0])),s)>0)return O.zero;
    if(s.level<scope.point.level)return s;
    if(s.level===1)return O.zero;
    const limit=O.boundary(s,s.level-1);
    return s.level>scope.point.level ? O.times(limit,O.omega) : limit;
}

export function literal(term) {
    if(isTop(term))return print(O.upper);
    const todo=[{term}],out=[];
    while(todo.length) {
        const job=todo.pop();
        if(typeof job==='string'){out.push(job);continue;}
        const {term:x,parent}=job;
        if(x.kind==='number')out.push(String(x.value));
        else if(x.kind==='multiple')todo.push('·'+x.value,{term:x.unit,parent});
        else if(x.kind==='sum') {
            for(let i=x.terms.length-1;i>=0;i--) {
                todo.push({term:x.terms[i],parent});
                if(i)todo.push('+');
            }
        } else {
            const s=name(x),a=body(x),args=O.terms(a),local=enter(parent,s,args),head=leading(local,args);
            out.push(atStart(s) ? 'ψ(' : 'ψ_{'+print(s)+'}(');
            todo.push(')');
            if(O.isZero(a))out.push(print(head));
            else if((head===s || head===secondBoundary) && startsScale(parent,local,x)) {
                out.push(print(head),'·ω');
                if(!O.isOne(a) || head===secondBoundary){
                    out.push('^{');
                    todo.push('}',{term:a,parent:local});
                }
            }
            else {
                if(!O.isZero(head))out.push(print(head),'+');
                todo.push({term:a,parent:local});
            }
        }
    }
    return out.join('');
}

function regular(s) {
    while(s) {
        if(s.kind!=='point')return false;
        const a=O.terms(s.index);
        if(a.length===1)return a[0].kind==='number';
        if(a.length!==2 || a[1].kind!=='number' || !(a[0].level>s.level))return false;
        s=a[0];
    }
    return false;
}
const closed=x=>x.kind==='number' || O.unit(x).kind==='projected';
function ordered(args) {
    for(let i=1;i<args.length;i++)
        if(compare(O.unit(args[i-1]),O.unit(args[i]))<0)return different();
    return sum(args);
}
const different=()=>{throw new SyntaxError('需要按通常的投影算术读入')};
function syntax(prefixes) {return {
    sum:xs=>O.join(xs.filter(x=>!O.isZero(x))),
    times:(x,y)=>{
        if(y.kind==='number' && closed(x))
            return O.multiple(O.unit(x),O.coefficient(x)*BigInt(y.value));
        if(x.kind==='point' && y.kind==='power')return {kind:'scale',base:x,exponent:y.exponent,explicit:y.explicit};
        return different();
    },
    power:(x,e)=>O.isOmega(x)?{kind:'power',exponent:e,explicit:true}:different(),
    project(s,t) {
        if(!regular(s))return different();
        if(O.isOne(s.index) && t.kind==='point' && t.level===s.level && O.isOmega(t.index)) {
            const point=after(s,s.level+1),end=apply(point);
            prefixes.set(end,{head:leading({point,scope:{point:s}},[])});
            return apply(s,end);
        }
        let args=O.terms(t),head=O.zero;
        if(t.kind==='scale' && (O.same(t.base,s) || t.explicit && O.same(s,second) && O.same(t.base,secondBoundary))) {
            head=t.base;
            args=O.terms(t.exponent);
        } else if(args.length && !closed(args[0])) {
            head=args[0];
            args=args.slice(1);
            if(head.kind==='scale'){
                if(!O.isOne(head.exponent))return different();
                head=O.times(head.base,O.omega);
            }
        }
        if(!args.every(closed))return different();
        const result=apply(s,ordered(args));
        if(O.isOne(result) && !O.isZero(head))return different();
        // Check every written start, even for terms that would coalesce
        // after removing their leading points.
        if(!O.isZero(head) || args.length>1)
            prefixes.set(result,{head,scaled:t.kind==='scale',args});
        return result;
    }
};}

export function parseLiteral(text) {
    const prefixes=new WeakMap(),t=parse(text,syntax(prefixes));
    if(isTop(t))return t;
    const todo=[{args:O.terms(t)}];
    while(todo.length) {
        const {args:siblings,parent}=todo.pop();
        for(const term of siblings){
            if(!closed(term))return different();
            const u=O.unit(term),written=prefixes.get(u),args=written?.args??O.terms(body(u));
            const local=enter(parent,name(u),args),expected=leading(local,args);
            if(!O.same(written?.head??O.zero,expected))return different();
            if((expected===local.point || expected===secondBoundary) && args.length && written.scaled!==startsScale(parent,local,u))
                return different();
            if(args.length)todo.push({args,parent:local});
        }
    }
    return ordered(O.terms(t));
}
