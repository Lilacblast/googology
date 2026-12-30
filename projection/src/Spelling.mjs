import {Omega,terms,unit,coefficient,multiple,join,isZero} from './Ordinal.mjs';
import {apply,comparePoints,after,name,body,append} from './Binding.mjs';

// A run of calls can already have been written out before it was folded
// into a coefficient. Its source size affects printing only.
const sizes=new WeakMap();
export const sourceSize=t=>sizes.get(t) ?? 0;
export function withSourceSize(t,n) {
    if(!n || n<=sourceSize(t) || t.kind==='number')return t;
    sizes.set(t,n);
    if(t.kind==='multiple')withSourceSize(t.unit,n);
    if(t.kind==='sum') {
        // Each summand prints independently. Count potential iterations
        // once, without giving every summand the size of the entire sum.
        for(const part of t.terms) {
            const root=unit(part),todo=[root];
            let needed=0;
            while(todo.length && needed<=n) {
                for(const x of terms(body(todo.pop()))) {
                    const u=unit(x);
                    if(x.kind==='multiple' && name(u).level>1)needed+=Number(x.value);
                    if(!isZero(body(u)))todo.push(u);
                }
            }
            if(needed && needed<=n) {
                withSourceSize(root,needed);
                n-=needed;
            }
        }
    }
    return t;
}

// A lower-family occurrence can be read in the scope of the next
// higher point. A returned leaf may bind to the very next copy.
function exposedEnd(t,ends) {
    const path=[];
    while(!ends.has(t) && !isZero(body(t))) {
        path.push(t);
        t=unit(terms(body(t)).at(-1));
    }
    let point=ends.has(t) ? ends.get(t) : name(t);
    while(path.length) {
        t=path.pop();
        if(point && comparePoints(name(t),point)<0)point=undefined;
        ends.set(t,point);
    }
    return point;
}

function run(t,copies,parent,scope,prev,next,ends) {
    const s=name(t),marker=s.level>1,depth=parent.depth+1;
    const first=prev && !prev.marker && prev.scope &&
        (marker && scope===parent && prev.scope===parent ||
        !scope && isZero(body(t)) && parent.marker);
    const leaf=exposedEnd(t,ends);
    let origin=parent;
    if(leaf?.level===1)
        while(origin && comparePoints(origin.point,leaf)>=0)origin=origin.scope;
    else origin=undefined;
    // This run iterates a function. A coefficient here would join
    // equal summands and lose every intermediate return.
    if(marker && scope===parent && origin===parent)return copies;
    const inner=origin && depth>origin.depth+1;
    const last=origin && (inner ? !next || next.depth<=origin.depth+1 :
        depth===origin.depth+1 && (marker || next?.depth===depth && next.marker));
    const a=[];
    if(first) { a.push(1n); copies--; }
    if(last && copies>1n)a.push(copies-1n,1n);
    else a.push(copies);
    return a;
}

// Derive the scope of each occurrence from the visible subscript.
export function occurrences(term,lower=false,spellingLength) {
    let remaining;
    const nodes=[],stack=[{args:terms(term),at:0}],ends=new WeakMap();
    while(stack.length) {
        const state=stack.at(-1);
        if(state.at===state.args.length) {
            if(state.parent)state.parent.end=nodes.length;
            stack.pop();
            continue;
        }
        const t=state.args[state.at],u=unit(t),point=name(u);
        const parent=state.parent,depth=stack.length-1,marker=point.level>1;
        let scope=parent;
        while(scope && comparePoints(scope.point,point)>=0)scope=scope.scope;
        const sibling=state.args[state.at+1];
        let next=sibling ? {depth,marker:name(unit(sibling)).level>1} : state.next;
        let copies=coefficient(t);
        if(lower && parent && copies>1n) {
            if(!state.run) {
                state.run=run(u,copies,parent,scope,nodes.at(-1),next,ends);
                if(typeof state.run==='bigint' && spellingLength) {
                    // Every iterate needs a written symbol. If even the
                    // indices alone exceed the other spelling, keep that one.
                    remaining??=BigInt(spellingLength());
                    remaining-=copies;
                    if(remaining<0n)throw new RangeError('逐层投影式短于展开的迭代下标');
                }
            }
            if(typeof state.run==='bigint') {
                copies=1n;
                if(!--state.run)state.run=undefined;
            } else {
                copies=state.run.shift();
                if(!state.run.length)state.run=undefined;
            }
            if(state.run)next={depth,marker};
        }
        if(!state.run)state.at++;
        const x={point,parent,scope,copies,depth,marker,i:nodes.length,end:nodes.length+1,kids:[]};
        parent?.kids.push(x);
        nodes.push(x);
        if(!isZero(body(u))) stack.push({args:terms(body(u)),at:0,parent:x,next});
    }
    return nodes;
}

export function reassemble(calls) {
    const open=[],roots=[];
    function close() {
        const {point,args,copies}=open.pop();
        append(open.length ? open.at(-1).args : roots,multiple(apply(point,join(args)),copies));
    }
    for(const {point,depth,copies=1n} of calls) {
        if(depth>open.length)throw new SyntaxError('投影式缺少外层调用');
        while(open.length>depth)close();
        let scope=open.at(-1);
        while(scope && comparePoints(scope.point,point)>=0)scope=scope.scope;
        const expected=scope ? after(scope.point,point.level) : Omega;
        if(comparePoints(point,expected))throw new SyntaxError('下标无法在当前作用域生成');
        open.push({point,args:[],scope,copies});
    }
    while(open.length)close();
    return join(roots);
}
