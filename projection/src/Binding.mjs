import {
    zero,one,Omega,upper,natural,first,terms,unit,coefficient,join,multiple,isOne,isZero
} from './Ordinal.mjs';

// A regular point has a positive finite index or an index X+n with X
// from a strictly higher family. Compare the outermost higher points first.
export function anchor(s) {
    return s.index.kind==='sum' ? s.index.terms[0] : undefined;
}
function offset(s) {
    return s.index.kind==='sum' ? s.index.terms[1] : s.index;
}

export function comparePoints(a,b) {
    if(a===b)return 0;
    const left=[],right=[];
    for(let x=a;x;x=anchor(x))left.push(x);
    for(let x=b;x;x=anchor(x))right.push(x);
    while(left.length && right.length) {
        const x=left.pop(),y=right.pop();
        if(x===y)continue;
        if(x.level!==y.level)return x.level<y.level ? -1 : 1;
        const u=offset(x).value,v=offset(y).value;
        if(u!==v)return BigInt(u)<BigInt(v) ? -1 : 1;
    }
    return Math.sign(left.length-right.length);
}

// Scopes increase strictly from the outside in. A previous search can
// skip the same interval if its outermost skipped point is still too high.
export function scopeBelow(node,point,compare=comparePoints,field='point') {
    if(!node || compare(node[field],point)<0)return node;
    let path;
    for(;;) {
        if(node.jump && compare(node.jump[field],point)>=0)node=node.jump;
        const next=node.scope;
        if(!next || compare(next[field],point)<0) {
            if(path)for(const step of path)step.jump=node;
            return next;
        }
        (path??=[]).push(node);
        node=next;
    }
}

const successors=new WeakMap();
function indexedPoint(level,head,n) {
    return {kind:'point',level,index:head ? join([head,n]) : n};
}

// At a projection point one can open any lower family, the next point
// of this family, or the next family. A rise reads the enclosing point.
export function after(s,level) {
    if (!Number.isSafeInteger(level) || level<1 || level>s.level+1)
        throw new RangeError('投影只能向上进入相邻的点族');
    let choices=successors.get(s);
    if (!choices) successors.set(s,choices=new Map());
    if (choices.has(level)) return choices.get(level);
    let x;
    if (level===s.level+1) x=anchor(s) ? after(anchor(s),level) : first(level);
    else if (level===s.level) x=indexedPoint(level,anchor(s),natural(BigInt(offset(s).value)+1n));
    else if (level===s.level-1) x=indexedPoint(level,s,natural(2));
    else x=indexedPoint(level,indexedPoint(s.level-1,s,one),one);
    choices.set(level,x);
    return x;
}

export const name=t=>isOne(t) ? Omega : t.subscript;
export const body=t=>isOne(t) ? zero : t.argument;
export const atStart=s=>s.kind==='point' && s.level===1 && isOne(s.index);
export function apply(s,a=zero) {
    return isZero(a) && atStart(s) ? one : {kind:'projected',subscript:s,argument:a};
}

export function diagonal(n) {
    if (!Number.isSafeInteger(n) || n<0) throw new RangeError('层数须为非负安全整数');
    let x=zero;
    for(let k=n+1;k>=1;k--) x=apply(first(k),x);
    return x;
}

export function isTop(x) {
    return x===upper || x.kind==='projection' && x.argument.kind==='omegaLayer';
}

export function compare(a,b) {
    if (a===b) return 0;
    if (isTop(a)) return isTop(b) ? 0 : 1;
    if (isTop(b)) return -1;
    const todo=[{a,b}];
    while(todo.length) {
        const job=todo.pop();
        if (typeof job==='number') return job;
        if (job.a===job.b) continue;
        const xs=terms(job.a),ys=terms(job.b);
        if (xs.length!==ys.length) todo.push(xs.length<ys.length ? -1 : 1);
        for(let i=Math.min(xs.length,ys.length)-1;i>=0;i--){
            const x=xs[i],y=ys[i];
            if(x===y)continue;
            const l=coefficient(x),r=coefficient(y);
            if(l!==r)todo.push(l<r ? -1 : 1);
            const u=unit(x),v=unit(y);
            if(u===v)continue;
            const order=comparePoints(name(u),name(v));
            if(order)todo.push(order);
            else todo.push({a:body(u),b:body(v)});
        }
    }
    return 0;
}

export function append(parts,term) {
    if (isZero(term))return;
    const last=parts.at(-1);
    if(last && !compare(unit(last),unit(term)))
        parts[parts.length-1]=multiple(unit(last),coefficient(last)+coefficient(term));
    else parts.push(term);
}

export function sum(xs) {
    const out=[];
    for(const v of xs)for(const t of terms(v))append(out,t);
    return join(out);
}

export function isLimit(x) {
    return !isZero(x) && (isTop(x) || terms(x).at(-1).kind!=='number');
}

function exceptLast(xs) {
    const t=xs.at(-1),n=coefficient(t);
    const prefix=xs.slice(0,-1);
    if (n>1n) prefix.push(multiple(unit(t),n-1n));
    return join(prefix);
}

export function spine(x) {
    const path=[];
    while(!isZero(x)) {
        const parts=terms(x),last=unit(parts.at(-1));
        path.push({before:exceptLast(parts),point:name(last)});
        x=body(last);
    }
    return path;
}

export function outside(path,i) {
    let j=i-1;
    while(j>=0 && comparePoints(path[j].point,path[i].point)>=0) j--;
    return j;
}

export function enclose(path,inner,from=0,to=path.length-1) {
    for(let i=to;i>=from;i--) {
        const t=path[i];
        inner=sum([t.before,apply(t.point,inner)]);
    }
    return inner;
}

function enter(scope,s) {
    while(scope && comparePoints(scope.point,s)>=0) scope=scope.outer;
    if(!scope)return;
    return {point:s,image:after(scope.image,s.level),outer:scope};
}

// Rebuild the summands to the left of a hole. An outer reference, or
// a new binding of the same point, stops the substitution on that branch.
export function rebind(x,scope) {
    if(isZero(x))return x;
    const jobs=[{scope,rest:terms(x),at:0,out:[]}];
    for(;;){
        const job=jobs.at(-1);
        if(job.at===job.rest.length) {
            const value=join(job.out);
            jobs.pop();
            if(!jobs.length)return value;
            append(jobs.at(-1).out,multiple(apply(job.scope.image,value),job.copies));
            continue;
        }
        const t=job.rest[job.at++],u=unit(t),local=enter(job.scope,name(u));
        if(!local) append(job.out,t);
        else if(isZero(body(u)))append(job.out,multiple(apply(local.image),coefficient(t)));
        else jobs.push({scope:local,rest:terms(body(u)),at:0,out:[],copies:coefficient(t)});
    }
}

function template(path,root,source,point) {
    const out=[{point,before:zero}];
    let scope={point:path[root].point,image:point};
    let next=source===root ? point : undefined;
    for(let i=root+1;i<path.length;i++) {
        const t=path[i],before=rebind(t.before,scope);
        if(i===path.length-1) out.push({before});
        else {
            scope=enter(scope,t.point);
            if(!scope)throw new Error('最右侧投影离开了应当重绑的作用域');
            if(i===source)next=scope.image;
            out.push({point:scope.image,before});
        }
    }
    return {out,next};
}

function plug(t,inner) {
    return enclose(t,sum([t.at(-1).before,inner]),0,t.length-2);
}

// The long variant retains the first application of the next iterate.
// The short variant inserts that single application once at the start.
export function fundamental(x,n,variant='normal') {
    if(!Number.isSafeInteger(n) || n<0)throw new RangeError('基本列下标须为非负安全整数');
    if(isTop(x))return diagonal(variant==='alter' ? n+1 : n);
    if(isZero(x))return x;
    const path=spine(x),i=path.length-1,end=path[i];
    if(!i)return end.before;
    let extra=variant==='alter';
    const short=variant==='short' && n>0;
    if(!n && !extra)return plug(path,zero);

    // Adding one in the argument means multiplying the value by ω.
    if(atStart(end.point)) {
        const parent=path[i-1];
        if(short && !isZero(end.before)) {
            extra=n===1;
            n--;
        }
        const copies=multiple(apply(parent.point,end.before),BigInt(n)+1n);
        const last=extra ? apply(parent.point) : zero;
        return enclose(path,sum([parent.before,copies,last]),0,i-2);
    }
    const source=outside(path,i);
    if(source<0)throw new RangeError('末项引用的投影点在作用域外');
    let root=source;
    if(end.point.level>1) {
        while(root>=0 && path[root].point.level>=end.point.level)root=outside(path,root);
        if(root<0)throw new RangeError('找不到相邻低一族的外层投影');
    }
    if(short && (i>root+1 || !isZero(end.before))) {
        extra=n===1;
        n--;
    }
    let value=zero;
    if(end.point.level===1) {
        if(extra)value=apply(path[root].point);
        const t=path.slice(source);
        t[0]={point:t[0].point,before:zero};
        for(let j=0;j<n;j++) value=plug(t,value);
    } else {
        const copies=[];
        let current=path[source].point;
        for(let j=0;j<n;j++){
            const t=template(path,root,source,after(current,path[root].point.level));
            copies.push(t.out);
            current=t.next;
        }
        if(extra)value=apply(after(current,path[root].point.level));
        while(copies.length)value=plug(copies.pop(),value);
    }
    return plug(path,value);
}
