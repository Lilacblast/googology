// Recompute the comparison without priority bounds, subtree pruning,
// inherited maxima or expression identity shared with the import.
import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
const dir=new URL('../',import.meta.url);
const code=await readFile(new URL('src/Ordinal.mjs',dir),'utf8');
const inspect=code+'\nexport {normalRank,originKind};';
const {normalRank,originKind}=await import(
    'data:text/javascript;base64,'+Buffer.from(inspect).toString('base64'));
import {arithmeticCode} from './ArithmeticHost.mjs';
let notation;
new Function('register_notation',arithmeticCode)(n=>notation=n);
const {compare,display:{plain,from_display:parse}}=notation;
const sign=(x,y)=>x===y ? 0 : x<y ? -1 : 1;
function reference() {
    const cache=new Map();
    const parts=x=>x.body ? [x.upper] : [...x.args,x.lower];
    function order(a,b) {
        if (a===b) return 0;
        if (!a || !b) return a ? 1 : -1;
        let known=cache.get(a);
        if (known?.has(b)) return known.get(b);
        if (!known) cache.set(a,known=new Map());
        const result=parts(a).some(u=>order(u,b)>=0) ? 1 :
            parts(b).some(v=>order(v,a)>=0) ? -1 : heads(a,b);
        known.set(b,result);
        return result;
    }
    function heads(a,b) {
        if (a.body) return order(a.body,b.body) || sign(a.position ?? 0,b.position ?? 0) ||
            order(a.rest?.label,b.rest?.label) || sign(a.rest?.band,b.rest?.band) ||
            sign(a.rest?.above,b.rest?.above) || order(a.rest,b.rest) || order(a.upper,b.upper);
        let result=sign(a.tag,b.tag) || sign(a.args.length,b.args.length);
        for (let i=0;!result && i<a.args.length;i++) {
            result=order(a.args[i],b.args[i]);
            if (!result && a.tag===1 && i===0) result=sign(a.coefficient,b.coefficient);
        }
        return result || sign(!!b.before,!!a.before) || order(a.frame?.label,b.frame?.label) ||
            sign(a.frame?.band,b.frame?.band) || sign(a.frame?.above,b.frame?.above) ||
            order(a.frame,b.frame) || order(a.lower,b.lower);
    }
    return order;
}

let inspected=0,comparisons=0,steps=0;
const visited=new WeakSet();
function verify(root) {
    if (!root || visited.has(root)) return;
    visited.add(root);
    if (root.args) {
        for (const a of root.args) verify(a);
        verify(root.frame);
        verify(root.lower);
        return;
    }
    const order=reference();
    const max=(x,y)=>order(x,y)<0 ? y : x;
    const memo=new Map();
    // A frame contributes at the original threshold even when the path
    // reaches it after multiple projections of different kinds.
    function visit(x) {
        if (!x || memo.has(x)) return memo.get(x);
        let greatest;
        if (x.args) {
            for (const arg of x.args) greatest=max(greatest,visit(arg));
            greatest=max(greatest,visit(x.lower));
            greatest=max(greatest,visit(x.frame));
        } else if (!root.label) {
            greatest=x;
        } else if (x.label && (order(x.label,root.label) || sign(root.side,x.side) ||
            sign(x.band,root.band) || sign(x.above,root.above))>=0) {
            const sub=max(visit(x.body),visit(x.rest));
            const matches=x.side===root.side && x.band===root.band && x.above===root.above &&
                x.label.tag===root.label.tag &&
                originKind(x.label)===originKind(root.label);
            greatest=matches ? {body:x.body,position:x.position,rest:x.rest,upper:sub} : sub;
        }
        memo.set(x,greatest);
        return greatest;
    }
    const expected=max(visit(root.body),visit(root.rest));
    assert.equal(order(expected,root.upper),0,'maximum at the original threshold');
    if (root.limit) {
        const seen=new Set();
        let lower;
        function low(x) {
            if (seen.has(x)) return;
            seen.add(x);
            if (order(x,root.limit)<0) {
                lower=max(lower,x);
                return;
            }
            if (x.frame && x.frame.label) low(x.frame.body);
            for (const a of x.args) low(a);
        }
        low(root.body);
        assert.equal(order(lower,root.lower),0,'lower argument');
    }
    inspected++;
    verify(root.label);
    verify(root.rest);
    verify(root.body);
}

function decide(a,b) {
    const left=normalRank(a),right=normalRank(b);
    verify(left);
    verify(right);
    const expected=reference()(left,right);
    assert.equal(compare(a,b),expected,'recursive comparison disagrees on '+plain(a)+' vs '+plain(b));
    assert.equal(compare(b,a),-expected || 0);
    comparisons++;
    return expected;
}
const [root,zero]=notation.init();
const modes=['FS','FS_alter','FS_short'];
for (const k of [3,4,5,9,2**51,2**52,Number.MAX_SAFE_INTEGER]) {
    const lower=parse('('+(k-1)+'-P)'),upper=parse('('+k+'-P)');
    assert.equal(decide(lower,upper),-1);
    assert.equal(decide(upper,parse(plain(upper))),0);
}
// Build the rows corresponding to Code.Spine directly from the level.
// This also checks the projection bands and the argument of every frame,
// which comparison signs alone cannot determine.
const unary=(tag,x)=>({tag,args:[x]});
const one=unary(2,{tag:0,args:[]}),omega=unary(2,one);
const pointTag=k=>k<4 ? 4+k : 2*k;
const first=k=>unary(pointTag(k),one);
const band=k=>!k ? 3 : k<4 ? 4+k+0.8 : 2*k+1;
function expectedSpine(n,free) {
    if (!n) return one;
    const lower=free ? one : omega;
    let body=free ? first(n+1) : unary(pointTag(n),omega);
    for (let k=n-1;k>=0;k--) {
        body={tag:band(k),args:[k ? first(k) : one],lower,
            frame:{label:first(k+1),body,side:false,position:0,band:band(k),above:true}};
    }
    return body;
}
let spineRows=0;
function checkSpine(term,n,free) {
    const actual=normalRank(term),expected=expectedSpine(n,free);
    assert.equal(reference()(actual,expected),0,'spine rows at '+n+' free='+free);
    let cursor=actual;
    for (let k=0;k<n;k++) {
        const key=cursor.frame;
        assert.equal(key.side,false);
        assert.equal(key.above,true);
        assert.equal(key.band,cursor.tag);
        assert.equal(key.position,0);
        assert.equal(key.upper,undefined);
        assert.equal(key.rest,undefined);
        cursor=key.body;
        spineRows++;
    }
}
assert.equal(reference()(normalRank(root),unary(4,one)),0,'top row');
checkSpine(notation.FS(root,0),0,false);
for (let n=1;n<=45;n++) {
    let current=notation.FS(root,n);
    checkSpine(current,n,false);
    assert.equal(decide(notation.FS(root,n-1),current),-1);
    assert.equal(decide(current,root),-1);
    for (let k=1;k<=n;k++) {
        const rank=normalRank(current),frame=rank.frame;
        assert.equal(current.subscript.level,k);
        assert.equal(frame.label.tag,normalRank(current.subscript).tag);
        assert.equal(reference()(rank.lower,normalRank(parse('ω'))),0);
        current=current.argument;
    }
    assert.equal(current.level,n);
    assert.equal(plain(current.index),'ω');
}
// Arbitrary parseable formulas already contain longer and longer
// descending runs below the top but above all the diagonal entries.
let free=root;
for (let n=1;n<=45;n++) {
    let text='('+(n+1)+'-P)';
    for (let i=n;i>=1;i--) text='ψ_{('+i+'-P)}('+text+')';
    const item=parse(text);
    checkSpine(item,n,true);
    assert.equal(decide(item,free),-1);
    for (const k of [n-1,n,n+1]) assert.equal(decide(notation.FS(root,k),item),-1);
    free=item;
}
for (const txt of ['ψ(ψ_α(Ω_{α+2}))','ψ(ψ_α(Ω_{α+2}²))','ψ(ψ_α(Ω_{α+2}·2))',
    'ψ(ψ_α(Ω_{α+2}^{Ω_{α+2}}))','ψ(ψ_α(ψ_β(α_{β+2})))']) {
    const x=parse(txt);
    let prev=zero;
    for (let n=0;n<10;n++) {
        const y=notation.FS(x,n);
        assert.equal(decide(prev,y),-1);
        assert.equal(decide(y,x),-1);
        prev=y;
    }
}
let state=174989;
const roll=n=>Math.floor((state=(Math.imul(1664525,state)+1013904223)>>>0)/4294967296*n);
for (let t=0;t<180;t++) {
    let upper=root,bound=zero;
    const mode=modes[t%3];
    for (let depth=0;depth<13 && notation.is_limit(upper);depth++) {
        const want=depth===0 ? 1+roll(7) : roll(4);
        let previous=bound;
        for (let j=0;;j++) {
            const child=notation[mode](upper,j);
            steps++;
            if (compare(child,upper)>=0) throw Error(plain(upper)+'['+j+']');
            if (compare(child,bound)<=0) continue;
            if (j>=want) {
                assert.equal(decide(child,upper),-1);
                assert.equal(decide(previous,child),-1);
                bound=previous;
                upper=child;
                break;
            }
            previous=child;
        }
        if (plain(upper).length>175) break;
    }
}
console.log({inspected,comparisons,steps,spineRows});
