import {build} from 'esbuild';
import {fileURLToPath} from 'node:url';
import {readFile,writeFile} from 'node:fs/promises';
import {version} from '../src/Version.mjs';

const path=name=>new URL(name,import.meta.url);
const options={
    absWorkingDir:fileURLToPath(path('.')),
    format:'iife',
    bundle:true,
    platform:'browser',
    target:'es2022',
    charset:'utf8',
    banner:{js:'// BMS 与投影互译 v'+version},
    write:false
};

const [worker,api,client,template]=await Promise.all([
    build({...options,entryPoints:['Worker.mjs']}),
    build({...options,entryPoints:['Translator.mjs'],globalName:'BMSProjection',
        footer:{js:"if(typeof module==='object'&&module.exports)module.exports=BMSProjection;"}}),
    readFile(path('Client.js'),'utf8'),
    readFile(path('Page.html'),'utf8')
]);
const escapeScript=s=>s.replace(/<\/script/gi,'<\\/script');
const page=template
    .replace('__VERSION__',version)
    .replace('/*WORKER_SOURCE*/""',()=>escapeScript(JSON.stringify(worker.outputFiles[0].text)))
    .replace('/*CLIENT_SOURCE*/',()=>escapeScript(client));
await Promise.all([
    writeFile(path('BMS_projection.html'),page),
    writeFile(path('BMS_projection.js'),api.outputFiles[0].contents)
]);
