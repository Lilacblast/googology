import * as O from './Ordinal.mjs';
import * as Binding from './Binding.mjs';
import * as Formula from './Formula.mjs';
import {literal,parseLiteral} from './Literal.mjs';
import {align} from './Alignment.mjs';
import {occurrences,sourceSize,withSourceSize} from './Spelling.mjs';
import {lowForward,lowInverse} from './Lower.mjs';
import {forward,inverse} from './Higher.mjs';
import {parameters,fromParameters} from './Arguments.mjs';
import {explicit,compare as compareValues} from './Parameters.mjs';
import {liftedContext,writeLifted,liftedLeaf,writeReturn} from './Returns.mjs';
import {readValue,arithmetic,parseBound} from './Reading.mjs';

const firstReturn=O.project(O.Omega,O.project(O.alpha,O.point(2,O.natural(2))));

export function isClosed(t) {
    if(Binding.isTop(t))return true;
    return O.terms(t).every(x=>x.kind==='number' || O.unit(x).kind==='projected');
}

// A last rise without a continuation contributes the ω-th point of
// the previous family. Fold a whole sequence of first points in one pass.
function firstFamilies(t) {
    let a=t,level=0;
    while(a.kind==='projected' && a.subscript.level===level+1 && O.isOne(a.subscript.index)) {
        level++;
        a=a.argument;
    }
    if(!O.isZero(a) || level<2)return;
    let argument=O.point(level-1,O.omega);
    while(--level)argument={kind:'projection',subscript:O.first(level),argument};
    return argument;
}

function higherBranch(t) {
    const first=O.unit(O.terms(t.argument)[0]);
    const inner=O.terms(Binding.body(first))[0];
    return Binding.name(first).level>1 && inner &&
        Binding.comparePoints(Binding.name(O.unit(inner)),Binding.name(first))>0;
}

function compactPrincipal(t,context) {
    const end=firstFamilies(t);
    if(end)return end;
    const high=higherBranch(t);
    const nodes=occurrences(t,!high,()=>context.inputLength?.() ?? Math.max(sourceSize(t),literal(t).length));
    return high ? forward(nodes,context) : lowForward(nodes);
}

const earlier=context=>context.expose || context.raised ? {} : context;

export function compact(t,context={}) {
    if(Binding.isTop(t))return O.upper;
    const direct=arithmetic(t);
    if(direct)return direct;
    const parts=O.terms(t),prefix=earlier(context);
    return O.join(parts.map((x,i)=>x.kind==='number' ? x :
        O.multiple(compactPrincipal(O.unit(x),i===parts.length-1 ? context : prefix),O.coefficient(x))));
}

export function expand(x,context={}) {
    if(Binding.isTop(x))return O.upper;
    const direct=arithmetic(x,Binding.apply);
    if(direct)return direct;
    const parts=[],items=O.terms(x),prefix=earlier(context);
    for(let i=0;i<items.length;i++) {
        const t=items[i];
        const u=O.unit(t);
        const simple=O.isOne(u) ? u : u.kind==='power' ? arithmetic(u,Binding.apply) : undefined;
        const local=i===items.length-1 ? context : prefix;
        const call=simple ?? (O.compare(u,firstReturn)<0 ? lowInverse(u) : inverse(u,local));
        if(call.kind!=='projected' && !O.isOne(call))throw new RangeError('未得到单个主投影项');
        Binding.append(parts,O.multiple(call,O.coefficient(t)));
    }
    return O.join(parts);
}

function readSpelling(x,context) {
    context.inputLength??=()=>Formula.print(x).length;
    const term=expand(x,context);
    if(!O.same(compact(term,context),x))throw new RangeError('化简式不能在原作用域中还原');
    return term;
}

function fromFormula(x,context={}) {
    if(isClosed(x))return x;
    if(O.compare(x,firstReturn)>0) {
        try {return readSpelling(x,context.relative ? context : {relative:true});}
        catch(e) {
            if(!(e instanceof SyntaxError || e instanceof RangeError))throw e;
        }
    }
    try {
        return readSpelling(x,context.relative ? {} : context);
    } catch(error) {
        if(!(error instanceof SyntaxError || error instanceof RangeError))throw error;
        try {
            const folded=align(x);
            if(folded)return folded;
        } catch(other) {
            if(!(other instanceof SyntaxError || other instanceof RangeError))throw other;
            error=other;
        }
        for(const reading of [{expose:true},{raised:true}]) {
            try {return readSpelling(x,reading);}
            catch(other) {
                if(!(other instanceof SyntaxError || other instanceof RangeError))throw other;
            }
        }
        throw error;
    }
}

function readNotation(input,context) {
    if(typeof input!=='string')return fromFormula(input,context);
    try {
        return parseLiteral(input);
    } catch(e) {
        if(!(e instanceof SyntaxError || e instanceof TypeError || e instanceof RangeError))throw e;
    }
    return fromFormula(Formula.parse(input),context);
}

function readInput(input,asValue) {
    let value;
    if(typeof input==='string')try {
        const reading={};
        value=readValue(input,reading);
        if(reading.term)return asValue ? value : reading.term;
        const t=fromParameters(value);
        if(!compareValues(parameters(t),value))return asValue ? value : t;
    } catch(e) {
        if(!(e instanceof SyntaxError || e instanceof RangeError || e instanceof TypeError))throw e;
    }
    // Unpack handwritten abbreviations in the same scope as the editor.
    // Preserve direct comparison for parameters outside the closed grammar.
    if(!asValue)return readNotation(input,{});
    try {return parameters(readNotation(input,{}));}
    catch(e) {
        if(value && (e instanceof SyntaxError || e instanceof RangeError || e instanceof TypeError))return value;
        throw e;
    }
}

export const readClosed=input=>withSourceSize(readInput(input,false),typeof input==='string' ? input.length : 0);
export const compareProjection=(a,b)=>compareValues(readInput(a,true),readInput(b,true));

export function parse(text) {
    try {return readClosed(text);}
    catch(e) {
        if(!(e instanceof SyntaxError || e instanceof TypeError || e instanceof RangeError))throw e;
        return Formula.parse(text);
    }
}

const spellings=new WeakMap();
function finalReadings(term) {
    if(Binding.isTop(term) || O.isZero(term))return [];
    const root=O.unit(O.terms(term).at(-1));
    if(root.kind!=='projected' || O.isZero(root.argument))return [];
    const first=O.unit(O.terms(root.argument)[0]);
    if(first.kind!=='projected' || !O.same(first.subscript,O.alpha) || O.isZero(first.argument))return [];
    const inner=O.unit(O.terms(first.argument)[0]);
    if(Binding.comparePoints(Binding.name(inner),O.alpha)<=0)return [];
    let t=root;
    while(t.kind==='projected' && !O.isZero(t.argument)) {
        const parts=O.terms(t.argument);
        t=O.unit(parts.at(-1));
    }
    if(t.subscript?.level!==2)return [];
    const readings=[];
    if(O.same(t.subscript,O.alpha))readings.push({expose:true});
    readings.push({raised:true});
    return readings;
}
function exposedSpelling(term,context,expected) {
    const value=compact(term,context);
    if(!context.changed)return;
    const candidate=Formula.printFactors(value);
    if(!compareValues(readValue(candidate),expected))return candidate;
}

const second=Binding.after(O.alpha,2);
function opensSecond(term) {
    const todo=[term];
    while(todo.length) {
        for(const part of O.terms(todo.pop())) {
            const x=O.unit(part);
            if(x.kind!=='projected' || O.isZero(x.argument))continue;
            if(O.same(x.subscript,O.alpha) && O.same(Binding.name(O.unit(O.terms(x.argument)[0])),second))
                return true;
            todo.push(x.argument);
        }
    }
    return false;
}

function checked(expected,build) {
    try {
        const text=build();
        if(text && !compareValues(readValue(text),expected))return text;
    } catch(e) {
        if(!(e instanceof SyntaxError || e instanceof TypeError || e instanceof RangeError))throw e;
    }
}

function candidateText(term,expected) {
    if(term.kind==='sum' || term.kind==='multiple') {
        const text=checked(expected,()=>O.terms(term).map(t=>
            t.kind==='multiple' ? print(t.unit)+'·'+t.value : print(t)).join('+'));
        if(text)return text;
    }
    const lift=liftedContext(term);
    if(lift) {
        const {stem,index,follow,copies}=lift;
        // A continuation can still refer to the enclosing Ω. Reading it
        // alone can force each rebound prefix to be reconstructed twice.
        if(follow && !higherBranch(term)) {
            const whole=checked(expected,()=>Formula.print(compact(term)));
            if(whole)return whole;
        }
        const lifted=checked(expected,()=>{
            const x=writeLifted(parseBound(print(stem)),index,follow && parseBound(print(follow)),copies);
            return x && Formula.print(x);
        }) ?? checked(expected,()=>{
            // A named point may hide the Ω in the stem. Low-level enumeration
            // already binds the final rise to that leaf in the complete term.
            if(index && !higherBranch(term))return Formula.print(compact(term));
        }) ?? checked(expected,()=>{
            if(!index)return;
            const value=parameters(stem),slot=liftedLeaf(value);
            return slot && explicit(value,slot,O.point(1,index));
        });
        if(lifted)return lifted;
    }
    if(term.kind==='projected' && Binding.atStart(term.subscript) &&
       (term.argument.kind==='sum' || term.argument.kind==='multiple')) {
        const joined=checked(expected,()=>{
            const first=O.unit(O.terms(term.argument)[0]);
            if(first.kind!=='projected' || !O.same(first.subscript,O.alpha) ||
               O.isZero(first.argument) || Binding.comparePoints(
                   Binding.name(O.unit(O.terms(first.argument)[0])),O.alpha)<=0)return;
            const xs=O.terms(term.argument);
            let k=xs.length;
            while(k && Binding.comparePoints(Binding.name(O.unit(xs[k-1])),O.alpha)<0)k--;
            const grouped=k>1 && k<xs.length ? [O.join(xs.slice(0,k)),...xs.slice(k)] : xs;
            const parts=grouped.map(t=>{
                const inner=parseBound(print(Binding.apply(O.Omega,O.unit(t))));
                const a=inner.kind==='projection' && O.same(inner.subscript,O.Omega) ?
                    inner.argument : O.log(inner);
                return O.multiple(a,O.coefficient(t));
            });
            return Formula.printFactors({kind:'projection',subscript:O.Omega,argument:O.join(parts)});
        });
        if(joined)return joined;
    }
    const opened=checked(expected,()=>{
        const x=writeReturn(term,u=>parseBound(print(u)));
        return x && Formula.printFactors(x);
    });
    if(opened)return opened;
    const readings=finalReadings(term);
    let text;
    if(opensSecond(term))try {
        const context={relative:true};
        const spelling=compact(term,context);
        const candidate=readings.length ? Formula.printFactors(spelling) : Formula.print(spelling);
        if(context.changed && !compareValues(readValue(candidate),expected))text=candidate;
    } catch(e) {
        if(!(e instanceof SyntaxError || e instanceof TypeError || e instanceof RangeError))throw e;
    }
    if(!text)for(const context of readings) {
        let candidate;
        try {candidate=exposedSpelling(term,context,expected);}
        catch(e) {
            if(!(e instanceof SyntaxError || e instanceof TypeError || e instanceof RangeError))throw e;
        }
        if(!candidate)continue;
        if(!context.returns) {text=candidate;break;}
        text??=candidate;
    }
    if(!text)try {
        const spelling=compact(term);
        if(spelling.kind==='projection' && spelling.argument.kind==='indexed' &&
           spelling.argument.name==='OFP') {
            const folded=checked(expected,()=>Formula.printFactors({
                ...spelling,argument:O.indexed('I',spelling.argument.index)
            }));
            if(folded)return folded;
        }
        const candidate=readings.length ? Formula.printFactors(spelling) : Formula.print(spelling);
        if(!compareValues(readValue(candidate),expected))text=candidate;
    } catch(e) {
        if(!(e instanceof SyntaxError || e instanceof TypeError || e instanceof RangeError))throw e;
    }
    return text;
}

export function print(term) {
    if(!isClosed(term))return Formula.print(term);
    if(spellings.has(term))return spellings.get(term);
    const value=parameters(term);
    let text=candidateText(term,value);
    if(!text) {
        text=explicit(value);
        if(compareValues(readValue(text),value))
            throw new Error('写全投影后参数发生改变，无法还原 '+text);
    }
    spellings.set(term,text);
    return text;
}

export function compare(a,b) {
    const x=isClosed(a),y=isClosed(b);
    if(x!==y)return x ? -1 : 1;
    return x ? Binding.compare(a,b) : O.compare(a,b);
}
export const isLimit=x=>isClosed(x) ? Binding.isLimit(x) : O.isLimit(x);
export function fundamental(x,n,variant='normal') {
    if(!isClosed(x))return O.fundamental(x,n,variant);
    const child=Binding.fundamental(x,n,variant);
    // A single coefficient in a fundamental sequence may stand for n+1
    // successive returns. Keep their indices just as in the expanded input.
    const copies=n<0xffffffff && Binding.isLimit(x) ? n+1 : 0;
    return withSourceSize(child,sourceSize(x)+copies);
}
