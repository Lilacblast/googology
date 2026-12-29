import {upper,zero} from './Ordinal.mjs';
import {compare,compareProjection,isLimit,fundamental,parse,print} from './Surface.mjs';
import {displaySpec} from './Typeset.mjs';
import {version} from './Version.mjs';

register_notation({
    id:'finite-projection-01111-direct',
    name:'有限阶投影（至 ψ(ω-P)） v'+version,
    simple_name:'投影 ψ',
    display:displaySpec(print,parse),
    init:()=>[upper,zero],
    compare,
    is_limit:isLimit,
    FS:fundamental,
    FS_short:(term,n)=>fundamental(term,n,'short'),
    FS_alter:(term,n)=>fundamental(term,n,'alter'),
    debug:{version,parse,display:print,project:print,full:print,compareProjection}
});
