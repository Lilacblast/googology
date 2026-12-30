// Ordinal arithmetic. A non-finite monomial is ω^e or a projection
// point fixed by ω^x. Coefficients are on the right.
const number=value=>({kind:'number',value});
export const zero=number(0), one=number(1);
export function natural(n) {
    const value=BigInt(n);
    if (value<0n) throw new RangeError('自然数不能为负数');
    return value===0n ? zero : value===1n ? one :
        number(value<=BigInt(Number.MAX_SAFE_INTEGER) ? Number(value) : String(value));
}
export const isZero=x=>x.kind==='number' && x.value===0;
export const isOne=x=>x.kind==='number' && x.value===1;
export const omega={kind:'power',exponent:one};
export const isOmega=x=>x.kind==='power' && isOne(x.exponent);
export const terms=x=>x.kind==='sum' ? x.terms : isZero(x) ? [] : [x];
export const unit=x=>x.kind==='multiple' ? x.unit : x.kind==='number' ? one : x;
export const coefficient=x=>x.kind==='multiple' || x.kind==='number' ? BigInt(x.value) : 1n;
const leading=x=>x.kind==='sum' ? x.terms[0] : x;
const tail=x=>x.kind==='sum' ? x.terms.at(-1) : x;
export const principal=x=>['point','projection','indexed','omegaLayer'].includes(x.kind);
export const log=x=>{
    const t=unit(leading(x));
    return t.kind==='power' ? t.exponent : isOne(t) ? zero : t;
};
export const omegaPower=x=>isZero(x) ? one : isOne(x) ? omega :
    principal(x) ? x : {kind:'power',exponent:x};
export const same=(a,b)=>a===b || compare(a,b)===0;
const sign=(a,b)=>a===b ? 0 : a<b ? -1 : 1;

// A comparison value is an ordinary finite tree. The optional last
// coordinate of a projection records its argument and its dependencies.
const empty={tag:0,top:0,args:[]};
const ranks=new WeakMap();
const numberRank={tag:2,top:2,args:[empty]};
const stronger=(x,y,orders)=>!x ? y : !y || compareRanks(x,y,orders)>=0 ? x : y;
// Reserve a slot after each finite point family. Above the named families
// the slots are consecutive integers, even at the last safe input level.
function pointTag(level,between=false) {
    if (level<4) return 4+level+(between ? 0.8 : 0);
    const tag=2*level+Number(between);
    return Number.isSafeInteger(tag) ? tag : 2n*BigInt(level)+BigInt(between);
}
function rankNode(tag,args=[],frame,coefficient=0n) {
    const lower=frame?.lower, scope=frame?.label?.tag;
    let top=lower?.top>tag ? lower.top : tag;
    let first=scope===5 ? Infinity : scope ?? Infinity, last=scope ?? 0, hasOmega=scope===5;
    let support=frame?.label ? undefined : frame;
    for (const arg of args) {
        if (arg.top>top) top=arg.top;
        support=stronger(support,arg.support);
    }
    // Range of labels below this node. Ω also occurs in arbitrarily high
    // families, so track it separately to skip entire disjoint subtrees.
    for (const node of [lower,frame?.body,frame?.rest?.body,...args]) {
        if (!node) continue;
        if (node.hasOmega) hasOmega=true;
        if (node.first<first) first=node.first;
        if (node.last>last) last=node.last;
    }
    let peak;
    if (top>tag) {
        if (lower?.top===top) peak=lower.peak ?? lower;
        for (const arg of args) if (arg.top===top) {
            const base=arg.peak ?? arg;
            if (compareRanks(peak,base)<0) peak=base;
        }
    }
    return {tag,top,args,frame,coefficient,lower,support,first,last,hasOmega,peak};
}
function belowLimit(body,limit) {
    const seen=new Set(), stack=[body];
    let lower;
    while (stack.length) {
        const node=stack.pop();
        if (seen.has(node)) continue;
        seen.add(node);
        if (compareRanks(node,limit)<0) {
            if (compareRanks(lower,node)<0) lower=node;
            continue;
        }
        const key=node.frame;
        if (key && key!==minimalTicket) {
            if (compareRanks(key.limit,limit)>=0 && compareRanks(node.lower,limit)<0) {
                if (compareRanks(lower,node.lower)<0) lower=node.lower;
            } else stack.push(key.original ?? key.body);
        }
        for (const arg of node.args) stack.push(arg);
    }
    return lower;
}
// Use the constructor of the predecessor. In particular, the start of
// a family, its successors and a sum ending in that family are different.
function originKind(label) {
    const index=label.args.at(-1);
    if (index===numberRank) return 'zero';
    if (index?.tag!==1) return 'limit index';
    const [unit,tail]=index.args;
    if (unit===numberRank) return 'finite';
    if (tail?.tag===1 && tail.args[0]===numberRank) return 'successor';
    if (tail!==numberRank || index.coefficient>1n) return 'sum';
    return unit.tag+'/'+(unit.args.at(-1)===numberRank);
}
function scopeOrder(a,b) {
    if (a===b) return 0;
    if (!a || !b) return a ? 1 : -1;
    return compareRanks(a.label,b.label) || sign(!!b.side,!!a.side) ||
        sign(a.band,b.band) || sign(a.above,b.above);
}
// Nested frames compare the same immutable subtrees repeatedly. Only
// share these internal comparisons, with weak keys on both sides.
const frameOrders=new WeakMap();
// Keep the original threshold across higher projections. A folded
// argument is just below its main frame at the same threshold.
function makeFrame(body,label,band,above,rest,side=false) {
    const result={body,label,rest,side,band,above};
    const memo=new Map();
    let excluded=rest;
    const relevant=n=>n && (label.tag===5 ? n.hasOmega : n.first<=label.tag && label.tag<=n.last);
    function omit(k) {
        if (scopeOrder(excluded,k)<0) excluded=k;
    }
    const stack=[body];
    while (stack.length) {
        const node=stack.at(-1), key=node.frame ?? (node.body && node);
        if (memo.has(node) || (node.args && !relevant(node))) {
            stack.pop();
            continue;
        }
        const visible=key && key!==minimalTicket && scopeOrder(key,result)>=0;
        const sameRange=visible && side===key.side && band===key.band && above===key.above &&
            label.tag===key.label.tag && originKind(label)===originKind(key.label);
        // All previously omitted paths still stop before their first hidden key.
        const inherit=sameRange && scopeOrder(key.excluded,result)<0;
        // At the identical threshold, an inherited frame already includes
        // its maximal dependency. Walking that same lower chain at every
        // power would visit all pairs of layers in an iterated projection.
        const covered=inherit && key.label===label && key.upper &&
            key.upper===node.lower?.frame && !node.lower.args.some(relevant);
        const previous=stack.length;
        if (visible && !inherit) {
            if (relevant(key.body) && !memo.has(key.body)) stack.push(key.body);
            if (key.rest && !memo.has(key.rest)) stack.push(key.rest);
        }
        if (!covered && relevant(node.lower) && !memo.has(node.lower)) stack.push(node.lower);
        if (node.args) for (const arg of node.args) if (relevant(arg) && !memo.has(arg)) stack.push(arg);
        if (stack.length!==previous) continue;
        let max;
        if (visible) {
            if (inherit) {
                max=key;
                omit(key.excluded);
            } else {
                max=stronger(memo.get(key.body),memo.get(key.rest),frameOrders);
                if (sameRange) max={body:key.body,position:key.position,rest:key.rest,upper:max};
            }
        } else if (key && key!==minimalTicket) omit(key);
        if (node.args) for (const arg of node.args) max=stronger(max,memo.get(arg),frameOrders);
        memo.set(node,covered ? max : stronger(max,memo.get(node.lower),frameOrders));
        stack.pop();
    }
    result.upper=memo.get(body);
    result.excluded=excluded;
    return result;
}
function collapse(body,limit,rest,scope,band,start) {
    if (!limit) return {body,upper:body.support};
    const label=rawRank(scope);
    // A bare next point is folded. An argument reaching the next point
    // even after folding belongs to the following interval.
    const above=compareRanks(body,normalRank(advancePoint(scope)))>=0;
    const retained=rest && makeFrame(rest,label,band,above,undefined,true);
    // Only the comparison inside this interval is local. Lower dependencies
    // and the test for the next interval continue to use the original names.
    const local=above && start && compareRanks(body,normalRank(advancePoint(start)))<0;
    const step=makeFrame(local ? relativeArgument(body,BigInt(start.index.value)) : body,label,band,above,retained);
    if (local) step.original=body;
    step.lower=belowLimit(body,limit);
    step.limit=limit;
    return step;
}
// Both trees use lexicographic path order. A projection frame has
// one ordinary dependency, while its body is read at the next sort.
function knownOrder(a,b,compared) {
    if (a===b) return 0;
    if (!a || !b) return a ? 1 : -1;
    if (a.top!==b.top) return sign(a.top,b.top);
    if (a.peak===b) return 1;
    if (b.peak===a) return -1;
    if (!compared) return;
    const direct=compared.get(a)?.get(b);
    if (direct!==undefined) return direct;
    const reverse=compared.get(b)?.get(a);
    if (reverse!==undefined) return -reverse || 0;
}
function* orderOf(a,b,compared) {
    if (a.body) {
        const order=(yield [a.body,b.body]) || sign(a.position ?? 0,b.position ?? 0) ||
            (yield [a.rest?.label,b.rest?.label]) || sign(a.rest?.band,b.rest?.band) ||
            sign(a.rest?.above,b.rest?.above) || (yield [a.rest,b.rest]) || (yield [a.upper,b.upper]);
        if (order<0) return (yield [a.upper,b])>=0 ? 1 : -1;
        if (order>0) return (yield [b.upper,a])>=0 ? -1 : 1;
        return 0;
    }
    if (a.peak && !b.peak) return (yield [a.peak,b])>=0 ? 1 : -1;
    if (b.peak && !a.peak) return (yield [b.peak,a])>=0 ? -1 : 1;
    // Powers of ω and ordinary Ω indices are strictly increasing. Strip
    // shared layers together, retaining cuts and projection frames.
    while (a.tag===b.tag && (a.tag===2 || a.tag===pointTag(1) &&
        !a.frame && !b.frame && !a.before && !b.before)) {
        a=a.args[0]; b=b.args[0];
        const order=knownOrder(a,b,compared);
        if (order!==undefined) return order;
    }
    let order=sign(a.tag,b.tag) || sign(a.args.length,b.args.length);
    if (!order) for (let i=0;i<a.args.length;i++) {
        order=yield [a.args[i],b.args[i]];
        if (!order && i===0 && a.tag===1) order=sign(a.coefficient,b.coefficient);
        if (order) break;
    }
    if (!order) order=sign(!!b.before,!!a.before) || (yield [a.frame?.label,b.frame?.label]) ||
        sign(a.frame?.above,b.frame?.above) || (yield [a.frame,b.frame]) || (yield [a.lower,b.lower]);
    if (!order) return 0;
    const [small,large]=order<0 ? [a,b] : [b,a];
    if ((yield [small.lower,large])>=0) return -order;
    for (const arg of small.args) if ((yield [arg,large])>=0) return -order;
    return order;
}
function compareRanks(a,b,orders) {
    const known=knownOrder(a,b,orders);
    if (known!==undefined) return known;
    const compared=orders ?? new Map(), stack=[];
    let result;
    for (;;) {
        if (result===undefined) stack.push({a,b,steps:orderOf(a,b,compared)});
        const job=stack.at(-1);
        const {done,value}=job.steps.next(result);
        if (!done) {
            [a,b]=value;
            result=knownOrder(a,b,compared);
        } else {
            stack.pop();
            if (!stack.length) return value;
            let memo=compared.get(job.a);
            if (!memo) compared.set(job.a,memo=orders ? new WeakMap() : new Map());
            memo.set(job.b,value);
            result=value;
        }
    }
}
function sumRank(head,count,tail=empty) {
    return count===1n && tail===empty ? head : rankNode(1,[head,tail],undefined,count);
}
function normalRank(x) {
    const old=ranks.get(x);
    if (old) return old;
    let result;
    switch (x.kind) {
        case 'number': result=isZero(x) ? empty : sumRank(numberRank,coefficient(x)); break;
        case 'multiple': result=sumRank(normalRank(x.unit),coefficient(x)); break;
        case 'sum': {
            result=empty;
            for (let i=x.terms.length-1;i>=0;i--) {
                const t=x.terms[i];
                result=sumRank(normalRank(unit(t)),coefficient(t),result);
            }
            break;
        }
        case 'power':
        case 'point': {
            const layers=[];
            let current=x;
            while ((current.kind==='power' || current.kind==='point') && !ranks.has(current)) {
                layers.push(current);
                current=current.kind==='power' ? current.exponent : current.index;
            }
            result=normalRank(current);
            while (layers.length) {
                const layer=layers.pop();
                result=rankNode(layer.kind==='power' ? 2 : pointTag(layer.level),[result]);
                ranks.set(layer,result);
            }
            break;
        }
        case 'indexed':
            result=rankNode(4+family(x),[normalRank(x.index)]);
            break;
        case 'projection':
            result=projectionRank(x);
            break;
        case 'cut': {
            result={...normalRank(x.point),before:true};
            break;
        }
        case 'omegaLayer':
            result=rankNode(Infinity);
            break;
    }
    ranks.set(x,result);
    return result;
}
export function compare(a,b) {
    return a===b ? 0 : compareRanks(normalRank(a),normalRank(b));
}
const compareUnit=compare;

export function multiple(u,n) {
    if (n===0n) return zero;
    if (n===1n) return u;
    if (isOne(u)) return natural(n);
    return {kind:'multiple',unit:u,value:n<=BigInt(Number.MAX_SAFE_INTEGER) ? Number(n) : String(n)};
}
export const join=xs=>xs.length===0 ? zero : xs.length===1 ? xs[0] : {kind:'sum',terms:xs};
function append(xs,y) {
    if (isZero(y)) return;
    const u=unit(y);
    while (xs.length) {
        const x=xs.at(-1), c=compareUnit(unit(x),u);
        if (c>0) break;
        xs.pop();
        if (!c) {
            xs.push(multiple(u,coefficient(x)+coefficient(y)));
            return;
        }
    }
    xs.push(y);
}
export function add(...args) {
    const xs=[];
    for (const t of args) for (const y of terms(t)) append(xs,y);
    return join(xs);
}
// In a≤b the left difference is the unique d such that a+d=b.
export function difference(a,b) {
    if (isZero(a)) return b;
    const left=terms(a), right=terms(b);
    let i=0;
    while (i<left.length && i<right.length && same(left[i],right[i])) i++;
    if (i===left.length) return join(right.slice(i));
    if (i===right.length) throw new RangeError('左差的被减数较小');
    const x=left[i],y=right[i], c=compareUnit(unit(x),unit(y));
    if (c<0) return i ? join(right.slice(i)) : b;
    if (c>0 || coefficient(x)>coefficient(y)) throw new RangeError('左差的被减数较小');
    return join([multiple(unit(y),coefficient(y)-coefficient(x)),...right.slice(i+1)]);
}
export const times=memoizePair(product);
function product(x,y) {
    if (isZero(x) || isZero(y)) return zero;
    if (isOne(x)) return y;
    if (isOne(y)) return x;
    const out=[], first=leading(x);
    for (const term of terms(y)) {
        if (term.kind==='number') {
            out.push(multiple(unit(first),coefficient(first)*coefficient(term)));
            if (x.kind==='sum') out.push(...x.terms.slice(1));
        } else {
            out.push(multiple(omegaPower(add(log(first),log(term))),coefficient(term)));
        }
    }
    return join(out);
}
// Split a sum at the last multiple of a principal divisor, without
// converting the expression to any other ordinal notation.
export function divide(x,divisor) {
    const xs=terms(x), quotient=[];
    const d=log(divisor);
    let i=0;
    for (;i<xs.length && compareUnit(unit(xs[i]),divisor)>=0;i++) {
        const exponent=log(xs[i]);
        const reduced=difference(d,exponent);
        quotient.push(reduced===exponent ? xs[i] : multiple(omegaPower(reduced),coefficient(xs[i])));
    }
    return {quotient:join(quotient),rest:join(xs.slice(i))};
}
export const power=memoizePair(ordinalPower);
function ordinalPower(x,y) {
    if (isZero(y) || isOne(x)) return one;
    if (isZero(x) || isOne(y)) return x;
    if (isOmega(x)) return omegaPower(y);
    if (x.kind!=='number' && x.kind!=='multiple' && x.kind!=='sum')
        return omegaPower(times(log(x),y));
    const {quotient,rest}=divide(y,omega);
    let result=omegaPower(x.kind==='number' ? quotient : times(log(x),times(omega,quotient)));
    let base=x;
    for (let n=coefficient(rest);n>0n;n>>=1n) {
        if (n&1n) result=times(result,base);
        if (n>1n) base=times(base,base);
    }
    return result;
}

export const successor=x=>add(x,one);
export const isSuccessor=x=>!isZero(x) && tail(x).kind==='number';
export const isLimit=x=>!isZero(x) && !isSuccessor(x);
export function predecessor(x) {
    if (!isSuccessor(x)) throw new RangeError('此项没有直接前驱');
    const last=natural(coefficient(tail(x))-1n);
    return x.kind==='sum' ? add(join(x.terms.slice(0,-1)),last) : last;
}

// Finite families Ω, α, β, γ, … are ordered by their actual indices.
// At a higher fixed point the lower enumeration has that same value.
const firstPoints=new Map();
export function first(level) {
    if (!Number.isSafeInteger(level) || level<1) throw new RangeError('投影层数须为正整数');
    if (!firstPoints.has(level)) firstPoints.set(level,{kind:'point',level,index:one});
    return firstPoints.get(level);
}
export const Omega=first(1), alpha=first(2);
const raw=(subscript,argument)=>({kind:'projection',subscript,argument});
export const upper=raw(Omega,{kind:'omegaLayer'});

function family(x) {
    if (x.kind==='point') return x.level;
    switch (x.name) {
        case 'Π': return 1.1;
        case 'OFP': return 1.2;
        case 'I': return 1.4;
        case 'IFP': return 1.45;
        case 'M': return 1.5;
        case 'MFP': return 1.55;
        case 'αfp': return 2.2;
    }
    throw new TypeError('未定义的点族 '+x.name);
}
const hasFamily=x=>x.kind==='point' || x.kind==='indexed';
// The next point above the origin increases with the family. A strict
// upper bound in one family also bounds the result in every higher one.
function higherFixed(x,level) {
    if (hasFamily(x)) return family(x)>level;
    return x.kind==='projection' && normalRank(x).tag>pointTag(level);
}
export function point(level,index=one) {
    if (isZero(index)) return zero;
    if (isOne(index)) return first(level);
    if (higherFixed(index,level)) return index;
    return {kind:'point',level,index};
}
export const boundary=(s,level)=>point(level,successor(s));
export function indexed(name,index=one) {
    if (isZero(index)) return zero;
    if (name==='Π' && isOmega(index)) return project(alpha,point(2,natural(2)));
    const out={kind:'indexed',name,index};
    if (hasFamily(index) && family(index)>family(out)) return index;
    return out;
}
const selfAt=s=>raw(s,s);
function selfStart(x) {
    if (x.kind==='projection' && same(x.subscript,x.argument)) return origin(x.subscript);
}
const named=(x,name)=>x.kind==='indexed' && x.name===name;
const originCache=new WeakMap();
export function origin(s) {
    const known=originCache.get(s);
    if (known) return known;
    let result;
    if (s.kind==='point') {
        if (isOne(s.index)) result=s.level===1 ? one : first(s.level-1);
        else if (isSuccessor(s.index)) {
            const prev=point(s.level,predecessor(s.index));
            result=s.level===1 ? prev : boundary(prev,s.level-1);
        } else result=origin(first(s.level));
    } else if (s.kind==='indexed' && family(s)>1) {
        const level=Math.floor(family(s));
        const prev=isSuccessor(s.index) ? predecessor(s.index) : zero;
        result=higherFixed(prev,level) ? boundary(prev,level) : first(level);
    }
    else if (s.kind==='projection') result=origin(s.subscript);
    else throw new SyntaxError('ψ 的下标须为投影点');
    originCache.set(s,result);
    return result;
}

function coordinate(p,level) {
    return p.kind==='point' && p.level===level ? p.index :
        compare(p,first(level))<0 ? zero : p;
}
// A later point of the same family folds in its own projection.
function comparisonArgument({subscript:s,argument:t}) {
    if (t.kind==='point' && s.kind==='point' && t.level===s.level &&
        isSuccessor(t.index) && compare(t,s)>0) return selfAt(t);
    return t;
}
// Lift a folded endpoint through outer projections before comparing
// against a shorter expression. Only the innermost fold sets the cut.
const cuts=new WeakMap();
function innerCut(x) {
    if (cuts.has(x)) return cuts.get(x);
    let item=x;
    const enclosing=[];
    while (!cuts.has(item)) {
        const s=item.subscript, outer=baseOf(unit(leading(item.argument)));
        if (s.kind!=='point' || outer.kind!=='projection' ||
            outer.subscript.kind!=='point' || outer.subscript.level!==s.level+1 ||
            !same(origin(outer.subscript),s)) break;
        enclosing.push(item);
        item=outer;
    }
    let cut=cuts.get(item);
    if (cut===undefined) cuts.set(item,null);
    while (enclosing.length) {
        const parent=enclosing.pop();
        cut=cut ? raw(item.subscript,cut) : findCut(parent.subscript,item);
        cuts.set(parent,cut ?? null);
        item=parent;
    }
    return cut;
}
function findCut(s,outer) {
    const inner=outer.subscript, a=outer.argument;
    const head=baseOf(unit(leading(a)));
    // A tower cut from a self-projection still belongs to this interval
    // after its leading ψ has evaluated to a point. The fixed point of
    // that lower family belongs to the preceding interval.
    if (head.kind!=='projection' && !(head.kind==='point' && compare(a,times(head,inner))>0)) return;
    const edge=boundary(inner,s.level);
    if (compare(a,edge)>=0 || compare(a,selfAt(boundary(inner,1)))<0) return;
    const b=head.kind==='projection' && baseOf(unit(leading(head.argument)));
    const shift=b && same(head.subscript,edge) && b.kind==='point' && b.level===s.level && compare(b,edge)>0
        ? difference(inner,b.index) : one;
    const cut=point(s.level,add(s.index,one,shift));
    return comparisonArgument({subscript:s,argument:cut});
}
// Only arithmetic is transparent to a change of scope. Each ψ owns its argument.
export function mapArithmetic(t,replace) {
    if (t.kind==='multiple') {
        const u=mapArithmetic(t.unit,replace);
        return u===t.unit ? t : multiple(u,coefficient(t));
    }
    if (t.kind==='sum') {
        let xs;
        for (let i=0;i<t.terms.length;i++) {
            const x=t.terms[i], y=mapArithmetic(x,replace);
            if (!xs && x!==y) xs=t.terms.slice(0,i);
            if (xs) append(xs,y);
        }
        return xs ? join(xs) : t;
    }
    if (t.kind==='power') {
        let e=t, height=0;
        while (e.kind==='power') {
            e=e.exponent;
            height++;
        }
        let u=mapArithmetic(e,replace);
        if (u===e) return t;
        while (height--) u=omegaPower(u);
        return u;
    }
    return replace(t);
}
function changeBound(t,from,to) {
    return mapArithmetic(t,x=>same(x,from) ? to : x);
}
const minimalTicket={body:empty};

// Rebase finite α points for an Ω projection at α_i. The two ordered
// segments are the earlier points and the sequence starting at α_i.
// A nested rebased argument already has its own origin.
function relativeArgument(body,origin) {
    const shifted=new Map(),stack=[body];
    const read=node=>shifted.get(node) ?? node;
    function push(node) {
        if (node && !shifted.has(node) && (node.top>=pointTag(2) || node.last>=pointTag(1))) stack.push(node);
    }
    while (stack.length) {
        const node=stack.at(-1);
        if (shifted.has(node)) { stack.pop(); continue; }
        const k=node.frame, size=stack.length;
        for (const arg of node.args) push(arg);
        if (k && k!==minimalTicket) {
            push(k.label);
            push(k.lower);
            push(k.limit);
            if (!k.original) push(k.body);
            push(k.rest?.body);
        }
        if (stack.length>size) continue;
        stack.pop();
        const index=node.args[0];
        const args=node.args.map(read);
        if (node.tag===pointTag(2) && (index===numberRank ||
            index?.tag===1 && index.args[0]===numberRank && index.args[1]===empty)) {
            const n=index===numberRank ? 1n : index.coefficient;
            args[0]=n<origin ? sumRank(empty,n) : sumRank(numberRank,n-origin+1n);
        }
        let frame=k;
        if (k?.label) {
            const label=read(k.label),lower=read(k.lower),side=read(k.rest?.body);
            const inside=k.original ? k.body : read(k.body);
            if (label!==k.label || lower!==k.lower || inside!==k.body || side!==k.rest?.body) {
                const rest=k.rest && makeFrame(side,label,k.band,k.above,undefined,true);
                frame=makeFrame(inside,label,k.band,k.above,rest);
                frame.lower=lower;
                frame.position=k.position;
                frame.limit=read(k.limit);
                frame.original=k.original;
            }
        } else if (k && k!==minimalTicket && read(k.body)!==k.body) frame=collapse(read(k.body));
        let value=node;
        if (frame!==k || args.some((x,i)=>x!==node.args[i])) {
            value=rankNode(node.tag,args,frame,node.coefficient);
            if (node.before) value.before=true;
        }
        shifted.set(node,value);
    }
    return read(body);
}

function projectionRank(x) {
    const s=x.subscript;
    if (x.argument.kind==='omegaLayer') return rankNode(4,[numberRank]);
    const cut=innerCut(x);
    let t=cut ?? comparisonArgument(x);
    // ψ_s(r+s) iterates from ψ_s(r). Use the same folded r at the
    // limit as in the finite powers of that initial value.
    if (!cut && t.kind==='sum' && t.terms.length===2 && same(t.terms[1],s)) {
        const head=t.terms[0];
        const folded=comparisonArgument({subscript:s,argument:head});
        if (head!==folded) t=add(folded,s);
    }
    const start=origin(s);
    const profile={start,tag:3};
    if (s.kind==='point' && s.level>1)
        readFrom(s,start,t,profile);
    const {tag,start:current}=profile;
    const args=[normalRank(current)];
    if (profile.fixed || same(t,s)) return rankNode(tag,args,minimalTicket);
    const regular=isOne(current) ? Omega : current.kind==='point' && current.level===1 ?
        point(1,successor(current.index)) : boundary(current,1);
    let change=!same(regular,s);
    if (change) mapArithmetic(t,u=>{
        if (!same(s,u) && compare(u,regular)>=0) change=false;
        return u;
    });
    const limit=normalRank(change ? regular : s);
    let rest=cut ? normalRank(x.argument) : undefined;
    let position=0;
    let body=change ? changeBound(t,s,regular) : t;
    if (s.kind==='point') body=mapArithmetic(body,a=>{
        if (a.kind!=='projection' || a.subscript.kind!=='point') return a;
        const u=baseOf(unit(leading(a.argument)));
        if (u.kind!=='projection') return a;
        // An alternating pair is also seen from the common zero term
        // of its two projections, e.g. from D below Ω_{α+2} and α₂.
        let next;
        if (isSecondBoundary(s,a.subscript)) {
            next=advancePoint(s);
            if (!same(u.subscript,next)) return a;
        } else {
            if (s.level!==a.subscript.level || !same(origin(a.subscript),s) ||
                !alignedPoint(a.subscript,u.subscript)) return a;
            next=u.subscript;
            const prev=point(next.level,predecessor(next.index));
            if (!isSecondBoundary(prev,a.subscript)) return a;
        }
        rest=normalRank(t);
        const relative=compare(comparisonArgument(u),secondBoundary(next));
        if (relative===0 && u===a.argument) position=1;
        if (relative>0 || (relative===0 && u!==a.argument)) {
            position=2;
            return a.subscript;
        }
        return {kind:'cut',point:a.subscript};
    });
    // A completed enumeration moves the origin. Compare the remaining
    // projection in the ordinary Ω scope of that new origin, even if
    // the prefix still prevents direct substitution in the argument.
    const ordinary=tag===3 && (s.kind!=='point' || isOne(s.index) || !same(start,current));
    const scope=ordinary || change ? regular : s;
    const local=s.level===1 && start.level===2 && start.index.kind==='number' && !isOne(start.index);
    const step=collapse(normalRank(body),limit,rest,scope,tag,local ? start : undefined);
    step.position=position;
    return rankNode(tag,args,step);
}
const rawRanks=new WeakMap();
function rawRank(x) {
    if (rawRanks.has(x)) return rawRanks.get(x);
    let out;
    if (x.kind==='projection') {
        const s=x.subscript, start=origin(s);
        const regular=isOne(start) ? Omega : start.kind==='point' && start.level===1 ?
            point(1,successor(start.index)) : boundary(start,1);
        const t=comparisonArgument(x);
        const a=same(regular,s) ? t : changeBound(t,s,regular);
        out=rankNode(3,[rawRank(start)],same(s,t) ? minimalTicket : collapse(rawRank(a)));
    } else if (x.kind==='power') out=rankNode(2,[rawRank(x.exponent)]);
    else if (x.kind==='sum'||x.kind==='multiple') {
        out=empty;
        const list=terms(x);
        for (let i=list.length-1;i>=0;i--) out=sumRank(rawRank(unit(list[i])),coefficient(list[i]),out);
    } else if (x.kind==='point') out=rankNode(pointTag(x.level),[rawRank(x.index)]);
    else if (x.kind==='indexed') out=rankNode(4+family(x),[rawRank(x.index)]);
    else out=normalRank(x);
    rawRanks.set(x,out);
    return out;
}
// Read the terminal self-fold only in its enclosing projection.
// In particular ψ_α(α) and ψ_α(D) are different before applying ψ.
const firstInaccessible=t=>named(t,'I') && isOne(t.index);
function inherit(s,t) {
    if (s.kind!=='point') return t;
    const start=selfStart(t);
    if (start) {
        if (s.level===1 && compare(start,s)>=0) {
            if (start.kind==='point' && start.level===1) return point(1,successor(start.index));
            if (higherFixed(start,1)) return boundary(start,1);
        }
        if (s.level>1 && start.kind==='point' && start.level===s.level-1 && isSuccessor(start.index)) {
            const previous=predecessor(start.index);
            if (previous.kind==='point' && previous.level===s.level && compare(previous,s)>=0)
                return point(s.level,successor(previous.index));
        }
    }
    if (same(s,Omega) && firstInaccessible(unit(t))) return indexed('OFP',natural(coefficient(t)));
    if (same(s,Omega) && t.kind==='power' && isSuccessor(t.exponent) &&
        firstInaccessible(predecessor(t.exponent))) return indexed('OFP',omega);
    if (same(s,Omega) && named(t,'M') && isOne(t.index))
        return project(alpha,power(boundary(alpha,1),alpha));
    if (t.kind!=='projection' || t.subscript.kind!=='point') return t;
    const inner=t.subscript, a=t.argument;
    if (inner.level!==s.level+1 || !same(origin(inner),s)) return t;
    const folded=selfStart(a);
    if (folded && same(folded,inner))
        return point(s.level,add(s.index,natural(2)));
    const edge=boundary(inner,s.level);
    if (a.kind==='projection' && same(a.subscript,edge)) {
        const b=a.argument;
        if (b.kind==='point' && b.level===s.level && compare(b,edge)>0) {
            const shift=difference(inner,b.index);
            return point(s.level,add(s.index,one,shift));
        }
    }
    if (!isOne(inner.index)) return t;
    // In the additive case only the final copy of the boundary changes.
    // A surviving smaller summand before the self point is significant.
    if (same(unit(tail(a)),edge)) {
        const {quotient}=divide(a,edge);
        return project(inner,add(times(edge,predecessor(quotient)),inner));
    }
    const end=replaceFactor(a,edge,inner);
    if (end) return project(inner,end);
    if (a.kind==='power') {
        const {quotient,rest}=divide(log(a),edge);
        if (isZero(rest)) {
            const exponent=same(quotient,edge) ? inner : replaceFactor(quotient,edge,inner);
            if (exponent) return project(inner,power(edge,exponent));
        }
    }
    return t;
}
function replaceFactor(a,edge,inner) {
    if (a.kind!=='power') return;
    const {quotient,rest}=divide(log(a),edge);
    if (isZero(rest) && isSuccessor(quotient) && !isOne(quotient))
        return times(power(edge,predecessor(quotient)),inner);
}

function alignedPoint(s,x) {
    return x.kind==='point' && x.level===s.level+1 && isSuccessor(x.index) &&
        same(origin(x),origin(s));
}
// Ω_{α₂+1} is read through ψ_{α₂}. In a product keep the right
// multiplier and the remainder when both are below that projection point.
function lowerBoundary(s,t) {
    if (s.kind!=='point') return t;
    const p=baseOf(unit(leading(t)));
    if (p.kind!=='point' || p.level>s.level || !isSuccessor(p.index)) return t;
    const higher=predecessor(p.index);
    if (higher.kind!=='point' || !isSuccessor(higher.index)) return t;
    const aligned=p.level===s.level;
    if (aligned) {
        if (!alignedPoint(s,higher)) return t;
    } else if (higher.level!==s.level || compare(higher,s)<=0) return t;
    const {quotient,rest}=divide(t,p);
    if (compare(quotient,higher)>=0 || compare(rest,higher)>=0) return t;
    // A fold based at the current bound iterates from that bound. It
    // therefore reads as the very next point of the current family.
    const factor=aligned ? advancePoint(s) : project(higher,p);
    return add(times(factor,quotient),rest);
}
function enumerate(s,start,level,t,profile) {
    const edge=boundary(s,level);
    if (compare(t,edge)<0) return;
    const {quotient,rest}=divide(t,edge);
    if (compare(quotient,s)<0) {
        const result=point(level,add(coordinate(start,level),quotient));
        return readFrom(s,result,rest,profile);
    }
    if (profile) profile.tag=pointTag(level,true);
    if (level>2) {
        // The first fixed point is complete even when this family has
        // no separate name. Keep its ψ formula without exposing another
        // open occurrence of s to an enclosing projection.
        if (profile && same(quotient,s) && isZero(rest)) profile.fixed=true;
        return;
    }
    const fixed=level===1 ? 'OFP' : 'αfp';
    let name=fixed, step=times(edge,s);
    if (level===1 && compare(t,power(edge,natural(2)))>=0) {
        const tower=power(edge,edge);
        name=compare(t,tower)>=0 ? 'M' : 'I';
        step=name==='M' ? tower : power(edge,natural(2));
    }
    if (profile && level===1) profile.tag=name==='I' ? 5.48 : name==='OFP' ? 5.3 : 5.8;
    const part=divide(t,step);
    if (compare(part.quotient,s)>=0 || compare(part.rest,step)>=0) return;
    const base=named(start,name) ? start.index :
        start.kind==='point' && start.level===level && isSuccessor(start.index) ? predecessor(start.index) :
        higherFixed(start,level) ? start : zero;
    const result=indexed(name,add(base,part.quotient));
    return readFrom(s,result,part.rest,profile);
}
function readFrom(s,start,t,profile) {
    if (profile) { profile.start=start; profile.tag=3; }
    if (isZero(t)) return start;
    if (compare(t,s)<0) return times(start,omegaPower(t));
    if (s.kind==='point' && s.level>=2) {
        const top=s.level-1;
        if (compare(t,boundary(s,top))>=0) return enumerate(s,start,top,t,profile);
        if (top>1 && compare(t,boundary(s,1))>=0) {
            let lo=1, hi=top-1;
            while (lo<hi) {
                const mid=lo+Math.ceil((hi-lo)/2);
                if (compare(t,boundary(s,mid))>=0) lo=mid;
                else hi=mid-1;
            }
            return enumerate(s,start,lo,t,profile);
        }
    }
    // A prefix can move the initial value to a later Ω point. A final
    // occurrence of the bound then folds at the point above that value.
    if (same(t,s) && !same(start,origin(s))) {
        if (start.kind==='point' && start.level===1)
            return selfAt(point(1,successor(start.index)));
        if (higherFixed(start,1)) return selfAt(boundary(start,1));
    }
}

// A complete, uncut pair denotes the limit only under an enclosing
// projection. Keep raw comparisons of ψ_α(Ω_{α+2}) unchanged.
function readAlternating(s,t) {
    return mapArithmetic(t,x=>{
        // Align bare bound points with the same zero term, never nested ψ.
        if (alignedPoint(s,x)) return s;
        const inner=x.subscript;
        if (x.kind!=='projection' || inner.kind!=='point' || s.level>=inner.level) return x;
        const value=mapArithmetic(x.argument,a=>{
            if (a.kind==='projection' && isSecondBoundary(inner,a.subscript) &&
                a.argument.kind==='projection' && same(a.argument.subscript,advancePoint(inner)) &&
                isSecondBoundary(a.argument.subscript,a.argument.argument)) return a.subscript;
            return a;
        });
        return value===x.argument ? x : project(inner,value);
    });
}
function memoizePair(apply) {
    const values=new WeakMap();
    return (x,y)=>{
        let byRight=values.get(x);
        if (!byRight) values.set(x,byRight=new WeakMap());
        const known=byRight.get(y);
        if (known) return known;
        const result=apply(x,y);
        byRight.set(y,result);
        return result;
    };
}
export const project=memoizePair(projectValue);
function projectValue(s,t) {
    if (s.kind==='point') t=readAlternating(s,t);
    const start=origin(s);
    if (isZero(t)) return start;
    if (firstInaccessible(s)) {
        // Chapter 66 uses ψ_I for the Ω enumeration on this branch.
        if (compare(t,s)<0) return point(1,add(one,t));
        if (same(t,power(s,natural(2)))) return project(alpha,times(boundary(alpha,1),power(alpha,natural(2))));
        const {quotient,rest}=divide(t,s);
        if (compare(quotient,s)<0)
            return project(alpha,times(boundary(alpha,1),add(times(alpha,quotient),rest)));
    }
    if (same(s,Omega) && t.kind==='power' && isSuccessor(t.exponent)) {
        const folded=selfStart(predecessor(t.exponent));
        if (folded && same(folded,Omega)) return times(project(s,point(1,natural(2))),omega);
    }
    if (compare(t,s)<0) return times(start,omegaPower(t));
    const split=terms(t);
    let i=split.length;
    while (i && compare(split[i-1],s)<0) i--;
    if (i<split.length)
        return times(project(s,join(split.slice(0,i))),omegaPower(join(split.slice(i))));
    const argument=lowerBoundary(s,inherit(s,t));
    return readFrom(s,start,argument) ?? raw(s,argument);
}

const highest=new WeakMap();
export function baseOf(x) {
    const chain=[];
    while (x.kind==='power' && !highest.has(x)) {
        chain.push(x);
        const e=x.exponent;
        x=unit(e.kind==='sum' ? e.terms[0] : e);
    }
    const result=highest.get(x) ?? (isOne(x) ? omega : x);
    for (const t of chain) highest.set(t,result);
    return result;
}

// A rightmost free point survives composition until a projection binds it.
// The surrounding operations are kept intact by mapSequence.
const sequence=(at,alternate)=>({at,alternate});
const hole=(bound,plug=x=>x)=>({bound,plug});
function mapSequence(seq,f) {
    return seq.bound ? hole(seq.bound,x=>f(seq.plug(x))) :
        sequence(n=>f(seq.at(n)),seq.alternate && (n=>f(seq.alternate(n))));
}
function iterate(seed,step) {
    let last=seed, index=0;
    return sequence(n=>{
        if (n<index) {
            index=0;
            last=seed;
        }
        while (index<n) {
            last=step(last);
            index++;
        }
        return last;
    });
}
function diagonal(n) {
    if (!n) return one;
    let x=point(n,omega);
    for (let k=n;k>=1;k--) x=project(first(k),x);
    return x;
}
function pointSequence(x) {
    if (isOmega(x.index)) return sequence(n=>point(x.level,natural(n)));
    if (isLimit(x.index)) return mapSequence(decompose(x.index),i=>point(x.level,i));
    return hole(x);
}
function powerSequence(x,self) {
    const bases=[];
    while (!isOmega(x)) {
        const base=baseOf(x);
        let exponent=x.exponent;
        if (!isOmega(base)) {
            const {quotient,rest}=divide(exponent,base);
            if (!isZero(rest)) break;
            exponent=quotient;
        }
        if (exponent.kind!=='power' || (self && same(exponent,self))) break;
        bases.push(base);
        x=exponent;
    }
    const seq=powerTail(x,self);
    if (!bases.length) return seq;
    return mapSequence(seq,y=>{
        for (let i=bases.length-1;i>=0;i--) y=power(bases[i],y);
        return y;
    });
}
function powerTail(x,self) {
    if (isOmega(x)) return sequence(n=>natural(n+1));
    const base=baseOf(x);
    let exponent=x.exponent;
    if (!isOmega(base)) {
        const {quotient,rest}=divide(exponent,base);
        if (!isZero(rest)) {
            const left=power(base,quotient);
            return mapSequence(decompose(omegaPower(rest),self),y=>times(left,y));
        }
        exponent=quotient;
    }
    if (isLimit(exponent)) return mapSequence(decompose(exponent,self),i=>power(base,i));
    const prefix=power(base,predecessor(exponent));
    if (isOmega(base)) {
        const at=n=>times(prefix,natural(n+1));
        return sequence(at,n=>successor(at(n)));
    }
    return mapSequence(decompose(base,self),i=>times(prefix,i));
}
function indexedSequence(x) {
    const {name,index}=x;
    if (isLimit(index)) return mapSequence(decompose(index),i=>indexed(name,i));
    const prev=isSuccessor(index) ? predecessor(index) : zero;
    const level=name==='αfp' ? 2 : 1;
    // The lower endpoint is the previous member of this very family.
    // For example I_{OFP+1} has to cross I_{OFP}, not just OFP.
    let initial=first(level);
    if (!isZero(prev)) {
        const prior=indexed(name,prev);
        initial=prior===prev ? boundary(prev,level) : successor(prior);
    }
    if (name==='I') return iterate(initial,y=>indexed('OFP',y));
    if (name==='M' || name==='IFP') return iterate(initial,y=>indexed('I',y));
    if (name==='MFP') return iterate(initial,y=>indexed('M',y));
    return iterate(initial,y=>point(level,y));
}
function projectionSequence(x) {
    const outer=[];
    while (x.argument.kind==='projection' && x.subscript.kind==='point' && isSuccessor(x.subscript.index)) {
        outer.push(x);
        x=x.argument;
    }
    let seq=innerSequence(x);
    while (seq.bound && outer.length) {
        const parent=outer.pop();
        seq=bind(parent.subscript,parent.argument,seq);
    }
    if (!outer.length) return seq;
    return mapSequence(seq,y=>{
        for (let i=outer.length-1;i>=0;i--) y=project(outer[i].subscript,y);
        return y;
    });
}
function innerSequence(x) {
    const {subscript:s,argument:t}=x;
    if (t.kind==='omegaLayer') return sequence(diagonal);
    const inner=decompose(t,s.kind==='point' && isSuccessor(s.index) ? undefined : s);
    return bind(s,t,inner);
}
// The second lower-family point above s is supplied by the next
// projection in s's own family. Read one alternating pair at a time.
function secondBoundary(s) {
    return point(s.level-1,add(s,natural(2)));
}
function isSecondBoundary(s,t) {
    return s.kind==='point' && t.kind==='point' && t.level+1===s.level &&
        isSuccessor(s.index) && t.index.kind==='sum' && same(t.index,add(s,natural(2)));
}
function advancePoint(s,n=1) {
    return n ? point(s.level,add(s.index,natural(n))) : s;
}
// Stop at Ω_{α_k+1}, then rebuild the n surrounding pairs inside out.
function alternatingArgument(s,n) {
    let next=advancePoint(s,n);
    let value=boundary(next,s.level-1);
    for (let i=n;i>0;i--) {
        const current=advancePoint(s,i-1);
        value=project(secondBoundary(current),project(next,value));
        next=current;
    }
    return value;
}
function selfPowers(point) {
    const start=project(point,point);
    return iterate(start,y=>times(start,omegaPower(y)));
}
function bind(s,t,inner) {
    if (!inner.bound || compare(inner.bound,s)<0) return mapSequence(inner,y=>project(s,y));
    const {bound,plug}=inner;
    const apply=y=>project(s,plug(y));
    if (same(bound,s)) {
        const seed=same(t,power(s,natural(2))) ? one : same(t,power(s,s)) ? natural(2) : zero;
        const normal=iterate(apply(seed),apply);
        const alternate=iterate(apply(isZero(seed) ? one : omega),apply);
        return sequence(normal.at,alternate.at);
    }
    if (s.kind==='point' && bound.kind==='point' && bound.level<s.level &&
        !same(bound,boundary(s,bound.level))) {
        if (isSecondBoundary(s,bound))
            return sequence(n=>apply(alternatingArgument(s,n)));
        if (same(t,bound)) return mapSequence(selfPowers(bound),apply);
    }
    if (s.kind==='point' && bound.kind==='point' && bound.level===s.level && t.kind==='power') {
        // In Ω_{α₂+1}·α₂ the right factor also fixes the left
        // index. Varying only the right factor would fold the whole
        // column below the self-projection of Ω_{α₂+1}.
        const left=baseOf(t);
        if (left.kind==='point' && left.level<bound.level &&
            same(left,boundary(bound,left.level)) && same(t,times(left,bound))) {
            // Close the preceding enumeration at its fixed point, then
            // vary the left point with its index held in the multiplier.
            const powers=selfPowers(left);
            return sequence(n=>project(s,n ? times(powers.at(n-1),bound) : project(bound,t)));
        }
    }
    const inside=iterate(origin(bound),y=>{
        const value=plug(y);
        // Transfer the parameter when the two projections start at the same point.
        if (value.kind==='projection' && compare(value.subscript,bound)>0 &&
            same(origin(bound),origin(value.subscript)) && compare(value,bound)>=0)
            return project(bound,value.argument);
        return project(bound,value);
    });
    return mapSequence(inside,apply);
}
const sequences=new WeakMap();
function decompose(x,self) {
    if (self && same(x,self)) return hole(self);
    const known=!self && sequences.get(x);
    if (known) return known;
    let seq;
    if (isZero(x)) seq=sequence(()=>zero);
    else if (isSuccessor(x)) {
        const pred=predecessor(x);
        seq=sequence(()=>pred);
    } else switch (x.kind) {
        case 'sum': {
            const prefix=join(x.terms.slice(0,-1));
            seq=mapSequence(decompose(tail(x),self),y=>add(prefix,y));
            break;
        }
        case 'multiple': {
            const prefix=multiple(x.unit,coefficient(x)-1n);
            seq=mapSequence(decompose(x.unit,self),y=>add(prefix,y));
            break;
        }
        case 'power': seq=powerSequence(x,self); break;
        case 'point': seq=pointSequence(x); break;
        case 'indexed': seq=indexedSequence(x); break;
        case 'projection': seq=projectionSequence(x); break;
        default: throw new TypeError('此项缺少基本列 '+x.kind);
    }
    if (!self) sequences.set(x,seq);
    return seq;
}

export function fundamental(x,n,variant='normal') {
    if (!Number.isSafeInteger(n) || n<0) throw new RangeError('基本列下标须为非负安全整数');
    const seq=decompose(x);
    if (!seq.bound) {
        if (variant==='alter' && isLimit(x)) {
            if (seq.alternate) return seq.alternate(n);
            // In a composite context keep the initial cut. Skipping it at
            // every nested limit forces searches through the entire suffix.
            const shift=x.kind!=='projection' || x.argument.kind==='point' || x.argument.kind==='omegaLayer';
            return seq.at(shift ? n+1 : n);
        }
        if (variant==='short' && n>0 && seq.alternate) {
            const middle=seq.alternate(0);
            if (compare(seq.at(0),middle)<0 && compare(middle,seq.at(1))<0)
                return n===1 ? middle : seq.at(n-1);
        }
        return seq.at(n);
    }
    const {bound,plug}=seq;
    return plug(iterate(origin(bound),y=>project(bound,y)).at(n));
}
