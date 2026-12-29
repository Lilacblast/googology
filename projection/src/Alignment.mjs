import * as O from './Ordinal.mjs';
import {apply,after,atStart,sum} from './Binding.mjs';

// Replace a chain of projections with the consecutive regular points
// having the same successive origins. Multiplicities stay on their own
// side of a projection. In particular ψ_D(D·2) and ψ_D(D)·2 stay distinct.
function foldBelow(x) {
    const open=[];
    function find(t) {
        for(let i=open.length-1;i>=0;i--)if(O.same(open[i].original,t))return open[i].point;
    }
    function selected(s) {
        if(atStart(s))return O.Omega;
        const earlier=find(s);
        if(earlier)return earlier;
        if(s.kind!=='point' || !O.isSuccessor(s.index))return;
        const parent=find(O.origin(s));
        if(parent)return after(parent,1);
    }
    function atom(t,place) {
        if(O.isOne(t))return O.one;
        let core=O.baseOf(t),exponent=O.difference(O.log(core),O.log(t));
        if(O.isOmega(core))return apply(O.Omega,argument(O.log(t)));
        if(core.kind==='projection'){
            const target=selected(core.subscript);
            if(!target)throw new RangeError('藏层投影没有相同初值的开点');
            open.push({original:core.subscript,point:target});
            const a=argument(O.add(core.argument,exponent));
            open.pop();
            return apply(target,a);
        }
        if(core.kind!=='point')throw new RangeError('藏层式含未配对的点');
        let point=find(core);
        if(point)return apply(after(point,1),argument(exponent));
        if(!O.isSuccessor(core.index) || !place)throw new RangeError('点的后继不在当前投影层');
        point=find(O.origin(core));
        if(!point || !O.same(point,place))throw new RangeError('点的初值与当前作用域不合');
        const child=after(point,1);
        return apply(child,apply(after(child,1),argument(exponent)));
    }
    function argument(t) {
        return sum(O.terms(t).map(v=>
            O.multiple(atom(O.unit(v),open.at(-1)?.point),O.coefficient(v))));
    }
    return argument(x);
}

function relativeLimit(x) {
    if(x.kind!=='projection' || !atStart(x.subscript))return;
    const scopes=[];
    let t=x;
    while(t.kind==='projection' && t.subscript.kind==='point' &&
          O.isOne(t.subscript.index) && t.subscript.level===scopes.length+1) {
        scopes.push(t.subscript);
        t=t.argument;
    }
    const s=scopes.at(-1);
    if(scopes.length<2 || t.kind!=='point' || t.level!==s.level-1)return;
    const digits=O.terms(t.index);
    if(digits.length!==2 || !O.same(digits[0],s))return;
    const n=digits[1];
    if(!O.isOmega(n) && !(n.kind==='number' && BigInt(n.value)>1n))return;
    const second=after(s,s.level);
    let a=O.isOmega(n) ? apply(second,O.one) : O.multiple(apply(second),BigInt(n.value)-1n);
    while(scopes.length)a=apply(scopes.pop(),a);
    return a;
}

export function align(x) {
    if(x.kind!=='projection' || x.subscript.kind!=='point' || !atStart(x.subscript))return;
    const t=x.argument;
    if(t.kind!=='projection' || t.subscript.kind!=='point' ||
       t.subscript.level!==2 || !O.isOne(t.subscript.index))return;
    const limit=relativeLimit(x);
    if(limit)return limit;
    const head=O.baseOf(O.unit(O.terms(t.argument)[0]??O.zero));
    if(head.kind!=='projection' || !O.same(O.origin(head.subscript),t.subscript))return;
    return foldBelow(x);
}
