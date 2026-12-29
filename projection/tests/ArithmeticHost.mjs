// Historical comparison and sequence tests use the arithmetic on open terms.
// Keep it independent of the binding and sequence rules for closed terms.
import {build} from 'esbuild';
import {fileURLToPath} from 'node:url';

const source=`import {compare, upper, zero, isLimit, fundamental} from './Ordinal.mjs';
import {parse, print} from './Formula.mjs';
import {displaySpec} from './Typeset.mjs';

register_notation({
    id:'finite-projection-01111-direct',
    name:'有限阶投影（至 ψ(ω-P)）',
    simple_name:'投影 ψ',
    display:displaySpec(print,parse),
    init:()=>[upper,zero],
    compare,
    is_limit:isLimit,
    FS:fundamental,
    FS_short:(term,n)=>fundamental(term,n,'short'),
    FS_alter:(term,n)=>fundamental(term,n,'alter'),
    debug:{parse,display:print,project:print,full:print}
});`;
const result=await build({
    stdin:{contents:source,resolveDir:fileURLToPath(new URL('../src/',import.meta.url))},
    write:false,bundle:true,format:'iife',platform:'browser',target:'es2022',charset:'utf8'
});
export const arithmeticCode=result.outputFiles[0].text;
