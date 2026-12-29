import {spawn} from 'node:child_process';
import {fileURLToPath} from 'node:url';
import {pipeline} from 'node:stream/promises';
import assert from 'node:assert/strict';
import * as O from '../src/Ordinal.mjs';
import * as P from '../src/Parameters.mjs';
import {readValue} from '../src/Reading.mjs';
import {parameters} from '../src/Arguments.mjs';
import * as Q from '../translator/Translator.mjs';
import bundled from '../translator/BMS_projection.js';

// Serialize just the visible point and the kind of each monomial.
// Use the same start/stop alphabet as spell in SurfaceOrder.lean.
function key(p,projection) {
    const digits=[projection ? 0 : 1];
    while(!O.isOne(p)) {
        assert.equal(p.kind,'point');
        const parts=O.terms(p.index),last=parts.at(-1);
        assert.equal(last.kind,'number');
        for(let i=BigInt(last.value);i;i--)digits.push(p.level+2);
        if(parts.length===1)break;
        p=parts[0];
    }
    return digits.reverse().join(',');
}

function tokens(value) {
    const parts=[];
    function write(v) {
        for(const term of O.terms(v)) {
            const x=O.unit(term),psi=x.kind==='projection';
            const symbol=key(psi ? x.subscript : P.base(x),psi);
            for(let i=O.coefficient(term);i;i--) {
                parts.push(symbol);
                write(psi ? x.argument : P.exponent(x));
            }
        }
        parts.push('-');
    }
    write(value);
    return parts.join(' ');
}

export async function verifyPrinted(trees,lean) {
    let count=0,previous;
    function* lines() {
        for(const a of trees) {
            const text=bundled.toProjection(a);
            const v=readValue(text);
            const t=Q.fromBMS(a);
            assert.equal(Q.print(t),text);
            assert.equal(P.compare(v,parameters(t)),0,text);
            assert.equal(P.compare(readValue(P.explicit(v)),v),0,text);
            if(previous)assert.equal(P.compare(previous,v),-1,text);
            previous=v;
            count++;
            yield a.map(c=>c.join(',')).join(' ')+'\t'+tokens(v)+'\n';
        }
    }
    const entry=fileURLToPath(new URL('CheckOutput.lean',import.meta.url));
    const p=spawn(lean,['-DwarningAsError=true','--run',entry],{stdio:['pipe','inherit','inherit']});
    const status=new Promise((resolve,reject)=>{
        p.once('error',reject);
        p.once('close',(code,signal)=>code===0 ? resolve() :
            reject(new Error('Lean failed at input '+count+' (exit '+code+', signal '+signal+')')));
    });
    await Promise.all([pipeline(lines(),p.stdin),status]);
    return count;
}
