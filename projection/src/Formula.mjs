import {
    zero,one,omega,Omega,alpha,upper,point,indexed,natural,same,isOne,isZero,
    isOmega,add,times,power,project,successor,isSuccessor,principal,unit,divide,compare,omegaPower,baseOf,difference,terms,boundary
} from './Ordinal.mjs';
import {normalize} from './Typeset.mjs';

const families='Ωαβγδ';
const closer={'(':')','[':']','{':'}'};
const digit=c=>c>='0' && c<='9';
const levelName=level=>families[level-1] ?? '('+level+'-P)';
const pointNames=['αfp','OFP','IFP','MFP','I','M','Π'];

function closingPositions(s) {
    const stack=[], positions=new Int32Array(s.length);
    for (let i=0;i<s.length;i++) {
        if (closer[s[i]]) stack.push(i);
        else if (')]}'.includes(s[i])) {
            const start=stack.pop();
            if (start===undefined || closer[s[start]]!==s[i])
                throw new SyntaxError('括号不匹配（第 '+(i+1)+' 个字符）');
            positions[start]=i;
        }
    }
    if (stack.length) throw new SyntaxError('缺少 '+closer[s[stack.at(-1)]]);
    return positions;
}

export function parse(input,operations) {
    const collapse=operations?.project ?? project;
    const plus=operations?.plus ?? add, productOf=operations?.times ?? times;
    const raise=operations?.power ?? power;
    if (typeof input!=='string') throw new TypeError('需要投影式文本');
    if (/^\s*0\s+1111\s*$/.test(input) || input.trim()==='\\mathtt{0\\ 1111}') return upper;
    if (/\d\s+\d/.test(input)) throw new SyntaxError('数字之间缺少运算符');
    const s=normalize(input);
    if (s==='ψ(ω-P)' || s==='ψ((ω-P))' || /^ψ\(ψ_?(?:S|\{S\})\(σS·ω\)\)$/.test(s)) return upper;
    if (s==='∅') return zero;
    const closing=closingPositions(s);
    let i=0;
    const ready=operations && !/[,@]/.test(s) ? new Map() : undefined;
    function error(reason) {
        throw new SyntaxError(reason+'（第 '+(i+1)+' 个字符）');
    }
    function accept(a) {
        if (!s.startsWith(a,i)) return false;
        i+=a.length;
        return true;
    }
    function need(a) {
        if (!accept(a)) error('缺少 '+a);
    }
    function integer() {
        const from=i;
        while (digit(s[i])) i++;
        if (from===i) error('缺少自然数');
        return natural(s.slice(from,i));
    }
    function group() {
        if(ready?.has(i)) {
            const result=ready.get(i);
            i=closing[i]+1;
            return result;
        }
        const stop=closing[i], end=closer[s[i++]];
        const result=expression(stop);
        need(end);
        return result;
    }
    function sub(defaultIndex,head=false) {
        if (accept('_')) return closer[s[i]] ? group() : atom(true);
        if (digit(s[i])) return integer();
        if (s[i]==='[' || (!head && s[i]==='(')) return group();
        return defaultIndex;
    }
    function subscript() {
        let p=Omega;
        if (accept('_')) p=s[i]==='{' || s[i]==='[' ? group() : atom(true);
        else if (s[i]!=='(' || /^\(\d+-P\)/.test(s.slice(i))) p=atom(true);
        return compare(p,Omega)<0 ? point(1,successor(p)) : p;
    }
    function call() {
        const p=subscript();
        if (s[i]!=='(') error('ψ 缺少左括号');
        return collapse(p,group());
    }
    function named(name,head) {
        i+=name.length;
        if (s[i]==='(' && !head) {
            i++;
            const index=sum();
            if (name==='I' && (s[i]===',' || s[i]==='@')) {
                const place=accept('@') ? sum() : undefined;
                const middle=[];
                while (accept(',')) middle.push(sum());
                need(')');
                const last=middle.pop() ?? zero;
                return indexed(name,last,index,place || middle.length ? {place,middle} : undefined);
            }
            if (s[i]===',') error(name+' 只接受一个编号');
            need(')');
            return indexed(name,index);
        }
        return indexed(name,sub(one,head));
    }
    function atom(head=false) {
        if (i===s.length) error('缺少参数');
        if (accept('ψ')) return call();
        if (accept('ω')) return omega;
        if (accept('D')) return point(1,successor(point(2,sub(one,head))));
        const name=pointNames.find(key=>s.startsWith(key,i));
        if (name) return named(name,head);
        if (families.includes(s[i])) return point(families.indexOf(s[i++])+1,sub(one,head));
        if (s[i]==='(' && digit(s[i+1])) {
            const m=/^\((\d+)-P\)/.exec(s.slice(i));
            if (m) {
                i+=m[0].length;
                return point(Number(m[1]),sub(one,head));
            }
        }
        if (digit(s[i])) {
            const n=integer();
            if (accept('-P')) return point(Number(n.value),sub(one,head));
            return n;
        }
        if (closer[s[i]]) return group();
        error('无法读出投影式中的 '+s[i]);
    }
    function exponent() {
        let x=atom();
        if(!accept('^'))return x;
        const bases=[x];
        while(true) {
            x=atom();
            if(!accept('^'))break;
            bases.push(x);
        }
        while(bases.length)x=raise(bases.pop(),x);
        return x;
    }
    function product() {
        let x=exponent();
        while (accept('·') || (i<s.length && 'ψΩαβγδωDΠIOM'.includes(s[i]))) x=productOf(x,exponent());
        return x;
    }
    function sum() {
        const xs=[product()];
        while (accept('+')) xs.push(product());
        return xs.length===1 ? xs[0] : operations?.sum ? operations.sum(xs) : plus(...xs);
    }
    // Peel complete enclosing calls or powers in one pass. Long towers
    // and chains of different ψ subscripts never use one stack frame per layer.
    function expression(stop) {
        const shells=[];
        while (i<stop) {
            if ((s[i]==='ω' || s[i]==='Ω') && s.startsWith('^{',i+1) && closing[i+2]===stop-1) {
                shells.push({base:s[i]==='ω' ? omega : Omega});
                i+=3;
            } else if (s[i]==='ψ') {
                const open=s.startsWith('_{',i+1) ? closing[i+2]+1 : i+1;
                if (s[open]!=='(' || closing[open]!==stop-1) break;
                i++;
                const sub=subscript();
                need('(');
                shells.push({sub});
            } else break;
            stop--;
        }
        let result=sum();
        while (shells.length) {
            const {base,sub}=shells.pop();
            need(base ? '}' : ')');
            result=base ? raise(base,result) : collapse(sub,result);
        }
        return result;
    }
    // Process expanded calls inside out, including chains of nested sums.
    // Parentheses in (6-P) are harmless since 6-P is a point on its own.
    if(ready) {
        for(let start=s.length-1;start>=0;start--) {
            if(!closer[s[start]])continue;
            i=start+1;
            const value=sum();
            if(i!==closing[start])error('多出 '+s[i]);
            ready.set(start,value);
        }
        i=0;
    }
    const result=ready ? sum() : expression(s.length);
    if (i!==s.length) error('多出 '+s[i]);
    return result;
}

const D=point(1,successor(alpha));
function projectionParts(s,arg) {
    return same(s,Omega) ? ['ψ(',arg,')'] : ['ψ_{',s,'}(',arg,')'];
}
// Keep the fixed point and the inaccessible point distinct in a product.
// The outer caller can still fold a whole projection after reading it back.
function fixedPoint(index) {
    let s=alpha,k=index;
    if(compare(index,alpha)>=0) {
        let lead=index;
        while(lead) {
            lead=unit(terms(lead)[0]);
            if(!lead || lead.kind==='point' && lead.level===2)break;
            lead=lead.index ?? lead.exponent ?? lead.subscript;
        }
        if(lead && compare(index,lead)>0) {
            s=point(2,successor(lead.index));
            k=difference(lead,index);
        } else s=point(2,add(index,omega));
    }
    const out=['ψ_{',s,'}(',boundary(s,1),'·',s];
    if(!isOne(k)) {
        if(k.kind==='sum')out.push('·(',k,')');
        else out.push('·',k);
    }
    out.push(')');
    return out;
}
function parts(x,separate) {
    switch (x.kind) {
        case 'number': return [String(x.value)];
        case 'omegaLayer': return ['ω-P'];
        case 'sum': {
            const out=[x.terms[0]];
            for (let i=1;i<x.terms.length;i++) out.push('+',x.terms[i]);
            return out;
        }
        case 'multiple': return [x.unit,'·',String(x.value)];
        case 'projection': return projectionParts(x.subscript,x.argument);
        case 'point': {
            if (x.level===1 && same(x,D)) return ['D'];
            const name=levelName(x.level);
            return isOne(x.index) ? [name] : [name,'_{',x.index,'}'];
        }
        case 'indexed': {
            const {name}=x;
            if (name==='OFP') return fixedPoint(x.index);
            if (name==='I' && x.parameters) {
                const {place,middle}=x.parameters;
                const out=['I(',x.order];
                if (place) out.push('@','(',place,')');
                for (const t of middle) out.push(',',t);
                if (!place || middle.length || !isZero(x.index)) out.push(',',x.index);
                out.push(')');
                return out;
            }
            if (name==='I' && !isZero(x.order))
                return [name,'(',x.order,',',x.index,')'];
            if (isOne(x.index) && ['I','M','IFP','MFP','αfp'].includes(name)) return [name];
            return [name,'_{',x.index,'}'];
        }
        case 'power': {
            if (isOmega(x)) return ['ω'];
            const base=baseOf(x);
            if (isOmega(base)) return ['ω^{',x.exponent,'}'];
            const {quotient,rest}=divide(x.exponent,base);
            if (base.kind==='projection' && isOne(quotient) && compare(rest,base.subscript)<0) {
                const factor=separate && (isSuccessor(rest) || same(base.subscript,alpha) && principal(unit(rest)));
                if (!factor) return projectionParts(base.subscript,add(base.argument,rest));
            }
            const out=isOne(quotient) ? [base] : [base,'^{',quotient,'}'];
            if (!isZero(rest)) out.push('·',omegaPower(rest));
            return out;
        }
    }
    throw new TypeError('无法显示的投影项 '+x.kind);
}
const rendered=new WeakMap();
export function print(x) {
    if(!rendered.has(x))rendered.set(x,render(x,false));
    return rendered.get(x);
}
export const printFactors=x=>render(x,true);
function render(x,separate) {
    const buffer=[],stack=[x];
    while (stack.length) {
        const t=stack.pop();
        if (typeof t==='string') buffer.push(t);
        else {
            const list=parts(t,separate);
            for (let i=list.length-1;i>=0;i--) stack.push(list[i]);
        }
    }
    return buffer.join('');
}
