import {build} from 'esbuild';
import {fileURLToPath} from 'node:url';
import {version} from './src/Version.mjs';

await build({
    absWorkingDir:fileURLToPath(new URL('.',import.meta.url)),
    entryPoints:['src/Projection.mjs'],
    bundle:true,
    format:'iife',
    platform:'browser',
    target:'es2022',
    charset:'utf8',
    banner:{js:'// 有限阶投影 v'+version+'，至 ψ(ω-P) | ne-rewritten 自定义记号，直接导入本文件。'},
    outfile:'Projection.import.js',
    logLevel:'info'
});
