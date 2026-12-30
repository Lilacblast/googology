import {parseMatrix,printMatrix} from './Matrix.mjs';
import {fromTree,fromBMS,fromColumns,columnsOf} from './Isomorphism.mjs';
import {readClosed,print,fundamental} from '../src/Surface.mjs';
import {compare as compareTerms,isLimit} from '../src/Binding.mjs';
import {withSourceSize} from '../src/Spelling.mjs';

export {parseMatrix,printMatrix,fromTree as evaluate,fromBMS,readClosed,print,fundamental,isLimit};
export {compareProjection} from '../src/Surface.mjs';
export {version} from '../src/Version.mjs';

export function compare(a,b) {
    return compareTerms(typeof a==='string' ? readClosed(a) : a,typeof b==='string' ? readClosed(b) : b);
}

export function reconstruct(term) {
    return columnsOf(readClosed(term));
}

function mismatch(a,b) {
    const common=Math.min(a.length,b.length);
    let i=0;
    while(i<common && a[i].length===b[i].length && a[i].every((v,j)=>b[i][j]===v))i++;
    return i===a.length && i===b.length ? 0 : i+1;
}

function checkedMatrix(input) {
    const a=parseMatrix(input),term=fromColumns(a),text=print(term);
    const round=readClosed(text);
    if(compare(term,round)!==0)throw new Error('投影式显示后读回的值已改变，未通过校验');
    const index=mismatch(a,columnsOf(round));
    if(index)throw new Error('第 '+index+' 列未通过往返校验，候选投影式 '+text);
    return {a,term};
}

function checkedProjection(input) {
    if(typeof input!=='string' && typeof input?.kind!=='string')
        throw new TypeError('需要投影式文本或投影项');
    const term=readClosed(input),a=columnsOf(term);
    if(compare(fromColumns(a),term)!==0)throw new Error('候选矩阵 '+printMatrix(a)+' 回译后与输入不符');
    return {a,term:withSourceSize(term,a.length)};
}

export function toProjection(input){return print(checkedMatrix(input).term);}
export function toColumns(input){return checkedProjection(input).a;}
export function toBMS(input,style='simple'){return printMatrix(toColumns(input),style);}
export function translate(input,from){
    if(from!=='bms' && from!=='projection')throw new TypeError('输入方向应为 bms 或 projection');
    const {a,term}=from==='bms' ? checkedMatrix(input) : checkedProjection(input);
    return {bms:printMatrix(a),matrix:printMatrix(a,'matrix'),projection:print(term),columns:a.length};
}
