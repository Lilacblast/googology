import {decode, recognize} from './Scoped.mjs';

export const boundary=[[],[1,1,1,1]];

function columns(s) {
    if (typeof s!=='string') throw new TypeError('请输入 BMS 文本或二维数组');
    s=s.trim().replaceAll('（','(').replaceAll('）',')').replaceAll('，',',');
    if (!s || s==='∅' || s==='[]') return [];
    if (s.startsWith('[')) return JSON.parse(s);
    if (s==='Limit') throw new RangeError('BMS 的 Limit 超出 0 1111');
    const result=[];
    if (s.startsWith('(')) {
        const pattern=/\(\s*(\d+(?:\s*,\s*\d+)*)?\s*\)\s*/y;
        for (let i=0;i<s.length;) {
            pattern.lastIndex=i;
            const match=pattern.exec(s);
            if (!match) throw new SyntaxError('第 '+(result.length+1)+' 列须写成 (0) 或 (1,1,1) 这样的形式');
            result.push(match[1]?.split(',').map(Number) ?? []);
            i=pattern.lastIndex;
        }
    } else {
        for (const part of s.split(/\s+/)) {
            if (!/^(?:\d|\(\d+\))+$/.test(part))
                throw new SyntaxError('第 '+(result.length+1)+' 列 '+part+' 不符合 BMS 简写，多位数请加括号');
            result.push(Array.from(part.matchAll(/\((\d+)\)|(\d)/g),m=>Number(m[1] ?? m[2])));
        }
    }
    return result;
}

function normalize(a,i) {
    if (!Array.isArray(a) || !a.every(x=>Number.isSafeInteger(x) && x>=0))
        throw new TypeError('BMS 第 '+(i+1)+' 列必须由非负安全整数组成');
    let n=a.length;
    while (n && a[n-1]===0) n--;
    return a.slice(0,n);
}

export function parseMatrix(input) {
    const a=Array.isArray(input) ? input : columns(input);
    if (!Array.isArray(a)) throw new TypeError('BMS 需要矩阵列的数组');
    return Array.from(a,normalize);
}

function digit(n) {
    return n<10 ? String(n) : '('+n+')';
}
function compact(a) {
    return a.length ? a.map(digit).join('') : '0';
}
export function printMatrix(matrix,style='simple') {
    const a=matrix.map(normalize);
    if (style==='matrix') return a.map(x=>'('+(x.length ? x.join(',') : '0')+')').join('');
    if (style!=='simple') throw new TypeError('未知 BMS 格式 '+style);
    return a.length ? a.map(compact).join(' ') : '∅';
}

export function isBoundary(a) {
    return a.length===2 && !a[0].length && a[1].length===4 && a[1].every(x=>x===1);
}
export function readStandard(a) {
    const high=a.findIndex(x=>x.length>3);
    if (high>=0) throw new RangeError('第 '+(high+1)+' 列出现第四行或更高的非零数，超出 0 1111 前的标准项范围');
    let tree;
    try {
        tree=decode(a);
    } catch (error) {
        const col=Number(error.message.match(/(?:column|call) (\d+)/)?.[1]);
        if (!col) throw error;
        const row=error.message.includes('q=') ? 2 : error.message.includes('r=') ? 3 : 1;
        throw new SyntaxError('第 '+col+' 列 '+compact(a[col-1])+' 的第 '+row+' 行找不到对应父列',{cause:error});
    }
    const r=recognize(tree);
    if (!r.ok) throw new SyntaxError('第 '+r.column+' 列 '+compact(a[r.column-1])+' 不标准，'+
        (r.bound ? '此前缀允许的最大列是 '+compact(normalize(r.bound)) : '此前缀不能继续延长'));
    return tree;
}
