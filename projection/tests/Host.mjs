import {fileURLToPath} from 'node:url';
import {build} from 'esbuild';
import {hostFile} from './host-path.mjs';

const base=new URL('../',import.meta.url);
const here=s=>fileURLToPath(new URL(s,base));
const moduleSource=await build({
    stdin:{contents:[
        "export {reload_all} from '@/core/user_defined_notation.ts'",
        "export {get_root_items,get_notation} from '@/core/registry.ts'",
        "export {init_dataset,get_bound} from '@/core/tree.ts'",
        "export {expand_item,check_is_standard} from '@/core/expander.ts'"
    ].join('\n'),resolveDir:hostFile('.')},
    alias:{'@':hostFile('src')},
    tsconfig:hostFile('tsconfig.json'),
    write:false,bundle:true,format:'esm',platform:'node'
});
const host=await import('data:text/javascript;base64,'+Buffer.from(moduleSource.outputFiles[0].contents).toString('base64'));
const id='finite-projection-01111-direct';
const file_name='Projection.import.js';

export {host,here,id,file_name};
