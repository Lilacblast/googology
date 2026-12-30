import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import {runInNewContext} from 'node:vm';
import api from '../translator/BMS_projection.js';
import * as source from '../translator/Translator.mjs';

const read=name=>readFile(new URL(name,import.meta.url),'utf8');
let notation,reply;
runInNewContext(await read('../Projection.import.js'),{register_notation:n=>notation=n});
const page=await read('../translator/BMS_projection.html');
const worker=JSON.parse(page.match(/^const workerSource=(.*);\r?$/m)[1]);
const self={postMessage:value=>{reply=value;}};
runInNewContext(worker,{self});
assert.equal(notation.debug.version,source.version);
assert.equal(api.version,source.version);
const {from_display:parse,plain:print}=notation.display;
const examples=['∅','0','0 1','0 11','0 111','0 111 21 11 221 32',
    '0 111 211 31 111 211 31 11 221 321 42 221 321 41 32 431 531 62 431 531 62 221 321 41',
    '0 111 211 31 21 321 421 51 111 211 31 11 221 321 42 32 431 531 62 221 321 41 221 321 41',
    '0 111 211 31 21 321 421 51 111 211 31 111 211',
    '0 111 211 31 21 321 421 51 111 211 31 111 211 31',
    '0 111 211 31 21 321 421 51 111 211 31 2',
    '0 111 211 311 21 321 421 51 621 721','0 111 211 311 21 321 421 52',
    '0 111 211 311 21 321 421 52 32 431 531 62 53 63 73',
    '0 111 211 311 31 111 211 31 21 321 421 521 52',
    '0 111 211 311 31 111 211 311 21 321 421 521 52',
    '0 111 211 311 31 421 521 62 5','0 111 211 311 31 421 521 621',
    '0 111 211 311 31 421 521 621 52 631 731 83 7',
    '0 111 211 311 31 421 521 621 521','0 111 211 311 31 421 521 621 521 61 111',
    '0 111 211 311 31 421 521 621 521 621',
    '0 111 211 311 31 421 521 621 62 731 831 931',
    '0 111 211 311 311 31 111 211 311 311 21 321 421 521 521 52',
    '0 111 211 311 311 31 211 311 311 31 111 211 311 311 31 21 321 421 521 521 52 421 521 521 52',
    '0 111 211 311 311 31 421 521 621 621 52 631 731 831 73 841 941 (10)4 9',
    '0 111 211 311 411 31 421 521 61 2','0 111 211 311 411 31 421 521 62 5',
    '0 111 211 311 411 31 421 521 62 52 631 731 83','0 111 211 311 411 31 421 521 62 52 631 731 83 7',
    '0 111 211 311 411 31 421 521 621','0 111 211 311 411 31 421 521 621 72 831 931 (10)31',
    '0 111 211 311 411 31 421 521 621 721','0 111 22','0 111 22 111 2 311 42','0 111 22 21 11 221 33 32',
    '0 111 22 21 111','0 111 22 211 31 31 111',
    '0 111 22 211 32 31 21 321 43 421 53 51 111 22 211 32 31 2',
    '0 111 22 211 32 31 21 321 43 421 53 52','0 111 22 211 32 31 211 32 31 2',
    '0 111 22 211 32 311 41 311 41 2','0 111 22 211 32 311 42',
    '0 111 22 32','0 111 22 32 32',
    '0 111 221','0 111 221 21 111','0 111 221 211',
    '0 111 221 211 311','0 111 221 211 321','0 111 221 221 211 321 321',
    '0 111 221 3','0 111 221 321 211 321 421 311 421 521',
    '0 111 222','0 111 222 21 111','0 111 222 211','0 111 222 211 311',
    '0 111 222 211 32 311 42','0 111 222 211 32 32','0 111 222 211 321',
    '0 111 222 31 421 532','0 111 222 31 421 532 62','0 111 222 31 421 532 62 5',
    '0 111 222 31 421 532 62 731 842','0 111 222 311',
    '0 111 222 32 43 53 63 53 43 32',
    '0 111 222 322 322 211 321 311 411 311 211',
    '0 111 222 332 44 53',
    '0 111 222 332 44 54 44',
    '0 111 222 332 442 55 332 442 55',
    '0 111 222 332 442 55 442 55',
    '0 111 222 332 442 55 65 75 75 65 55 65 75 75',
    '0 111 222 332 442 55 65 75 75 65 55 65 75 75 65',
    '0 111 222 333 44 432 543 65',
    '0 111 222 333 44 433 54',
    '0 111 222 333 44 53',
    '0 111 222 333 444 554 66 654 76',
    '0 111 222 333 444 555 666 77 87 97 87',
    '0 111 222 333 444 555 666 777 877 977 977',
    '0 1111'];
let previous;
for(const matrix of examples) {
    const text=source.toProjection(matrix);
    assert.equal(api.toProjection(matrix),text);
    assert.equal(api.toBMS(text),matrix);
    assert.equal(print(parse(text)),text);
    self.onmessage({data:{from:'bms',input:matrix}});
    assert.equal(reply.projection,text);
    self.onmessage({data:{from:'projection',input:text}});
    assert.equal(reply.bms,matrix);
    if(previous)assert.equal(api.compareProjection(previous,text),-1,matrix);
    previous=text;
    for(const [mode,step] of [['normal','FS'],['short','FS_short'],['alter','FS_alter']]) {
        for(const n of [0,1,2,4]) {
            const next=api.fundamental(api.fromBMS(matrix),n,mode);
            assert.equal(print(notation[step](parse(text),n)),api.print(next));
            if(matrix!=='∅')assert.equal(api.compareProjection(api.print(next),text),-1);
        }
    }
}
console.log('Verified the importer, page worker and translator v'+source.version);
