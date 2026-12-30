import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import {build} from 'esbuild';
import {hostFile} from '../tests/host-path.mjs';
import {createRequire} from 'node:module';
import {runInNewContext} from 'node:vm';
import {fileURLToPath} from 'node:url';
import * as Q from './Translator.mjs';
import {columnsOf} from './Isomorphism.mjs';
import * as B from './Scoped.mjs';
import * as O from '../src/Ordinal.mjs';
import {forward} from './Rules.mjs';
import {lowForward,lowInverse} from './Levels.mjs';
import {parse as oldParse,print as oldPrint} from '../src/Formula.mjs';
import {compare as oldCompare,fundamental as oldFS} from '../src/Ordinal.mjs';
import {literal,parseLiteral} from '../src/Literal.mjs';
import {parameters} from '../src/Arguments.mjs';
import {readValue} from '../src/Reading.mjs';
import * as P from '../src/Parameters.mjs';
import {version} from '../src/Version.mjs';
import {verifyPrinted} from '../proof/CheckOutput.mjs';

const here=s=>fileURLToPath(new URL(s,import.meta.url));
const script=await build({
    entryPoints:[hostFile('src/notations/BM-like/BM.ts')],
    alias:{'@':hostFile('src')},tsconfig:hostFile('tsconfig.json'),
    bundle:true,write:false,format:'esm',platform:'node'
});
const {BM4}=await import('data:text/javascript;base64,'+Buffer.from(script.outputFiles[0].contents).toString('base64'));

const modes=[['FS','normal'],['FS_short','short'],['FS_alter','alter']];
const child='0 111 22 331 43 33 441 54';
const parent='0 111 22 331 43 331';
const small=Q.fromBMS(child),big=Q.fromBMS(parent);
const oldSmall=oldValue(B.decode(Q.parseMatrix(child))),oldBig=oldValue(B.decode(Q.parseMatrix(parent)));
assert.equal(oldCompare(oldSmall.argument.argument.argument,oldBig.argument.argument.argument),-1);
assert.equal(oldCompare(oldSmall.argument.argument,oldBig.argument.argument),1);
assert.equal(oldCompare(oldSmall,oldBig),1);
assert.equal(Q.compare(small,big),-1);
assert.equal(Q.compareProjection(Q.print(small),Q.print(big)),-1);
assert.equal(Q.compare(small,Q.fundamental(big,1)),0);
assert.equal(Q.printMatrix(BM4.FS(Q.parseMatrix(parent),1)),child);
assert.equal(oldCompare(oldFS(oldParse('ψ(Ω)²'),0),oldParse('ψ(Ω)')),0);
assert.equal(Q.print(Q.fundamental(Q.fromBMS('0 11 1 21'),0)),'ψ(Ω+1)');

// One offset at the first difference, two interlaced sequences at
// the first parent where no finite shift aligns the ordinary tails.
const shifted=Q.parseMatrix('0 11 1 21'),interlaced=Q.parseMatrix('0 11 21 11 21');
const single=oldParse('ψ(Ω)²'),twice=oldParse('ψ(Ω²·2)');
for(let n=0;n<=12;n++) {
    const fromRows=a=>oldValue(B.decode(a));
    const b=BM4.FS(shifted,n),d=BM4.FS(interlaced,n);
    assert.equal(oldCompare(oldFS(single,n+1),fromRows(b)),0);
    assert.equal(Q.compare(Q.fundamental(Q.fromBMS(shifted),n),Q.fromBMS(b)),0);
    assert.equal(Q.compare(Q.fundamental(Q.fromBMS(interlaced),n),Q.fromBMS(d)),0);
    assert.equal(d.length,4*(n+1));
    const left=oldFS(twice,n),mid=fromRows(d),right=oldFS(twice,n+1);
    assert.equal(oldCompare(left,fromRows(d.slice(0,-1))),0);
    assert.equal(oldCompare(left,mid),-1);
    assert.equal(oldCompare(mid,right),-1);
    assert.deepEqual(Q.toColumns(oldPrint(left)),d.slice(0,-1));
    assert.deepEqual(Q.toColumns(oldPrint(right)).slice(0,d.length),d);
}

// Longer examples can come earlier in the order than the shortest pair.
const early='0 111 211 31 211 31 21 321 421 52';
const beforeM='0 111 211 311 31 211';
for(const [top,n,down] of [[early+' 4',0,early],[beforeM,1,'0 111 211 311 31 21 321 421 521 52']]){
    const a=Q.parseMatrix(top),z=Q.parseMatrix(down);
    assert.equal(Q.printMatrix(BM4.FS(a,n)),down);
    const smaller=oldValue(B.decode(z)),larger=oldValue(B.decode(a));
    assert.equal(Q.printMatrix(lowInverse(smaller)),down);
    assert.equal(Q.printMatrix(lowInverse(larger)),top);
    assert.equal(oldCompare(smaller,larger),1);
    const x=Q.fromBMS(a),y=Q.fromBMS(z);
    assert.equal(Q.compare(Q.fundamental(x,n),y),0);
    assert.equal(Q.compare(y,x),-1);
    assert.equal(Q.compare(x,big),-1);
    assert.equal(oldCompare(oldParse(Q.print(y)),oldParse(Q.print(x))),-1);
    assert.equal(Q.toBMS(oldPrint(smaller)),down);
    assert.equal(Q.toBMS(oldPrint(larger)),top);
}

const named=[
    ['∅','0'],['0','1'],['0 1','ω'],['0 1 1','ω²'],['0 11','ψ(Ω)'],
    ['0 11 1','ψ(Ω+1)'],['0 11 1 21','ψ(Ω)²'],['0 11 22','ψ(Ω₂)'],
    ['0 111','ψ(Ω_ω)'],['0 111 211','ψ(Ω_{ω²})'],['0 111 211','ψ(ψ_α(D·ω²))'],['0 111 211 31 2','ψ(I)'],
    ['0 111 211 311','ψ(I_ω)'],['0 111 211 311 31 2','ψ(M)'],
    ['0 111 22','ψ(ψ_α(α₂))'],['0 111 22 33','ψ(ψ_α(Ω_{α+2}+D))'],
    ['0 111 22 331','ψ(ψ_α(Ω_{α+2}+D·ω))'],['0 111 221','ψ(ψ_α(Ω_{α+2}·ω))'],
    ['0 111 221 2','ψ(ψ_α(Ω_{α+2}·ω+1))'],['0 111 221 2','ψ(ψ_α(Ω_{α+2}·ω)·ω)'],
    ['0 111 221 3','ψ(ψ_α(Ω_{α+ω}))'],['0 111 221 211','ψ(ψ_α(Ω_{α+2}·ω²))'],
    ['0 111 221','ψ(ψ_α(ψ_{α₂}(Ω_{α₂+1}+1)))'],
    ['0 111 221 211','ψ(ψ_α(ψ_{α₂}(Ω_{α₂+1}+2)))'],['0 111 221 3','ψ(ψ_α(ψ_{α₂}(Ω_{α₂+1}·ω)))'],
    ['0 111 222','ψ(ψ_α(α_ω))'],['0 111 222 333','ψ(ψ_α(ψ_β(β_ω)))'],
    ['0 111 211 31 211 31 2','ψ(ψ_I(I²))'],['0 111 211 31 211 31 2','ψ(ψ_α(D·α²))'],
    ['0 111 211 31 211 31 2','ψ(Ω_{I²})'],[beforeM,'ψ(ψ_α(D^α·ω))'],
    [early+' 4','ψ(ψ_α(D·α²+D·α))'],[early,'ψ(ψ_α(D·α²+D·ψ_α(D·α²+D)))'],
    ['0 111 211 31 31 111 211 31 31','ψ(ψ_α(D·α^{ψ_α(D·α^Ω)}))'],
    ['0 111 211 31 421 521 62','ψ(ψ_α(D·ψ_D(Ω_D)))'],
    ['0 111 21 11 221 31 31','ψ(Ω_ω·Ω²)'],
    ['0 111 22 3 111 22 211','ψ(ψ_α(ψ_{Ω_{α+2}}(Ω_{α+2}·ω))+ψ_α(ψ_{Ω_{α+2}}(Ω_{α+2}+1)))'],
    ['0 111 222 331 22 33 4','ψ(ψ_α(ψ_β(ψ_{α_{β+2}}(α_{β+2}))+ψ_{Ω_{α+2}}(Ω_{α+2}·ω)))'],
    ['0 1111','ψ(ω-P)'],[parent,Q.print(big)],[child,Q.print(small)]
];
const bundled=createRequire(import.meta.url)('./BMS_projection.js');
const page=await readFile(here('BMS_projection.html'),'utf8');
assert.ok(page.includes('<title>BMS 与投影互译 v'+version+'</title>'));
const workerSource=JSON.parse(page.match(/^const workerSource=(.*);\r?$/m)[1]);
let reply;
const self={postMessage(x){reply=x;}};
runInNewContext(workerSource,{self});
for(const m of ['0 1111','0 111 221 211','0 111 221 211 311','0 111 221 211 321','0 111 221 3']) {
    self.onmessage({data:{input:m,from:'bms'}});
    assert.equal(reply.projection,Q.toProjection(m));
    assert.ok(reply.html && reply.latex);
    self.onmessage({data:{input:reply.projection,from:'projection'}});
    assert.equal(reply.bms,m);
}
function checkPowers(text) {
    if(!text.includes('ω^{'))return;
    oldParse(text,{power:(b,e)=>{
        const x=O.power(b,e);
        if(O.isOmega(b) && !O.isZero(e))assert.ok(O.isOmega(O.baseOf(x)),text);
        return x;
    }});
}
function checkText(api,m) {
    const text=api.toProjection(m),v=parameters(Q.fromBMS(m)),full=P.explicit(v);
    checkPowers(text);
    checkPowers(full);
    assert.equal(api.toBMS(text),m);
    assert.equal(api.toBMS(full),m);
    assert.equal(P.compare(readValue(text),v),0,text);
    assert.equal(api.compareProjection(text,full),0,text);
    return text;
}
{
    const n=90071992547409931234567890n;
    const before='ψ(ψ_{α}(ψ_{Ω_{α+2}}(Ω_{α+2}·ω^{Ω_{α+2}·'+n+'}+1)))';
    const after='ψ(ψ_{α}(ψ_{Ω_{α+2}}(Ω_{α+2}^{'+(n+1n)+'}+1)))';
    assert.equal(P.explicit(P.readExplicit(before)),after);
    assert.equal(P.compare(P.readExplicit(before),P.readExplicit(after)),0);
}
for(const api of [Q,bundled]) {
    assert.equal(api.version,version);
    assert.ok(!('readLegacy' in api));
    // Opening an enumeration consumes just one copy of the leading point.
    {
        const matrix='0 111 211 31 21 321 421 51 111 211 31 2';
        const text='ψ(Ω_{ψ_{α}(D·α)·2})',value=api.fromBMS(matrix);
        assert.equal(checkText(api,matrix),text);
        assert.equal(api.toBMS('ψ(Ω_{ψ_{α}(D·α)+ψ_{α}(D·α)})'),matrix);
        assert.equal(api.toProjection('0 111 211 31 2'),'ψ(I)');
        assert.equal(checkText(api,'0 111 22 2 311 4 511'),'ψ(ψ_{α}(α_{2})·ψ(Ω_{ω}·ψ(Ω_{ω})))');
        for(const [m,s] of [
            ['0 111 211 31 21 321 421 51 111 211 31 2 1','ψ(Ω_{ψ_{α}(D·α)·2}+1)'],
            ['0 111 211 31 21 321 421 51 42 53','ψ(Ω_{ψ_{α}(D·α)·2+1})'],
            ['0 111 211 31 21 321 421 51 42 531 631 71 111 211 31 2','ψ(Ω_{ψ_{α}(D·α)·3})'],
            ['0 111 211 31 21 321 421 52 42 531 631 72 321 421 52 4','ψ(Ω_{ψ_{α}(D·α·2)·2})'],
            ['0 111 211 31 211 21 321 421 51 111 211 31 211','ψ(Ω_{ψ_{α}(D·α·ω)·2})'],
            ['0 111 211 31 211 31 21 321 421 51 111 211 31 211 31','ψ(Ω_{ψ_{α}(D·α^{2})+ψ_{α}(D·α·Ω)})'],
            ['0 111 211 31 211 31 21 321 421 51 111 211 31 211 31 2','ψ(Ω_{ψ_{α}(D·α^{2})·2})'],
            ['0 111 211 31 211 31 21 321 421 51 42 531 631 71 111 211 31 211 31 2','ψ(Ω_{ψ_{α}(D·α^{2})·3})'],
            ['0 111 211 31 211 31 211 31 21 321 421 51 42 53','ψ(Ω_{ψ_{α}(D·α^{3})·2+1})'],
            ['0 111 211 311 21 321 421 51 111 211 311','ψ(Ω_{I_{ω}·2})'],
            ['0 111 211 311 211 21 321 421 51 111 211 311 211','ψ(Ω_{I_{ω^{2}}·2})'],
            ['0 111 211 311 311 21 321 421 51 111 211 311 311','ψ(Ω_{M_{ω}·2})']
        ])assert.equal(checkText(api,m),s,m);
        for(const [method,variant] of modes) {
            let previous;
            for(const n of [0,1,2,8,121,122,123,133,256]) {
                const extra=variant==='alter' || variant==='short' && n===1;
                const depth=n+1+(variant==='alter' ? 1 : variant==='short' && n>1 ? -1 : 0);
                const tower='Ω_{'.repeat(depth)+(extra ? 'ω' : 'Ω')+'}'.repeat(depth);
                const got=api.print(api.fundamental(value,n,variant));
                assert.equal(got,'ψ(Ω_{ψ_{α}(D·α)+'+tower+'})');
                assert.equal(api.toBMS(got),api.printMatrix(BM4[method](api.parseMatrix(matrix),n)));
                assert.equal(oldCompare(oldParse(got),oldParse(text)),-1);
                if(previous)assert.equal(oldCompare(oldParse(previous),oldParse(got)),-1);
                previous=got;
            }
        }
        const deep='ψ(Ω_{ψ_{α}(D·α)·1024})',columns=api.toColumns(deep);
        assert.equal(columns.length,4100);
        assert.equal(api.toProjection(columns),deep);
        const outer=text+'·100000000000000000000';
        assert.equal(api.print(api.readClosed(outer)),outer);
    }
    // The limit in the second copy can reopen a smaller point through
    // the fixed first copy. Check the position of each returned summand.
    for(const [matrix,normal,extended] of [
        ['0 111 211 31 211 21 321 421 51 111 211 31 211',
            'ψ(Ω_{ψ_{α}(D·α·ω)+Ω_{Ω_{ψ_{α}(D·α)+1}}})',
            'ψ(Ω_{ψ_{α}(D·α·ω)+ψ_{α}(D·α·2)}+ψ_{α}(D·α·2)·Ω_{ψ_{α}(D·α)+1})'],
        ['0 111 211 311 211 21 321 421 51 111 211 311 211',
            'ψ(Ω_{I_{ω^{2}}+I_{ω·2}})',
            'ψ(Ω_{I_{ω^{2}}+I_{ω·2}}+I_{ω·2}·Ω_{I_{ω}+1})']
    ]) {
        const top=api.fromBMS(matrix),a=api.parseMatrix(matrix);
        for(const [fn,mode] of modes) {
            let previous;
            for(const n of [0,1,2,3,16,32]) {
                const text=api.print(api.fundamental(top,n,mode));
                const child=api.printMatrix(BM4[fn](a,n));
                assert.equal(api.toProjection(child),text);
                assert.equal(api.toBMS(text),child);
                if(n===1 && mode!=='short')assert.equal(text,mode==='normal' ? normal : extended);
                if(previous)assert.equal(oldCompare(oldParse(previous),oldParse(text)),-1);
                assert.equal(oldCompare(oldParse(text),oldParse(api.print(top))),-1);
                previous=text;
            }
        }
    }
    // A final return reopens the index. A separate summand first
    // restores the preceding argument at the next ordinary point.
    for(const [prefix,offset,copy] of [
        ['0 111 211 31','',' 221 321 4'],
        ['0 111 211 31 21 321 421 51','ψ_{α}(D·α)+',' 221 321 42 32 431 531 6']
    ]) {
        const tower=(n,end)=>'Ω_{'.repeat(n)+end+'}'.repeat(n);
        for(const n of [0,1,2,3,7]) {
            const start=prefix+' 111 211 31'.repeat(n);
            const top=start+' 111 211 31',down=start+' 111 211';
            const at=end=>'ψ(Ω_{'+offset+tower(n+1,end)+'})';
            const upper=checkText(api,top),lower=checkText(api,down);
            assert.equal(upper,at('Ω'),top);
            assert.equal(lower,at('ω^{2}'),down);
            assert.equal(api.toBMS(api.fundamental(api.fromBMS(top),0)),down);
            assert.equal(api.compareProjection(lower,upper),-1);
            assert.equal(oldCompare(oldParse(lower),oldParse(upper)),-1);
            const a=api.parseMatrix(down);
            for(const k of [0,1,2]) {
                const left=api.print(api.fundamental(api.fromBMS(down),k));
                const middle=checkText(api,api.printMatrix(BM4.FS_alter(a,k)));
                const right=api.print(api.fundamental(api.fromBMS(down),k+1));
                assert.equal(oldCompare(oldParse(left),oldParse(middle)),-1);
                assert.equal(oldCompare(oldParse(middle),oldParse(right)),-1);
            }
            for(const k of [1,2]) {
                for(const [matrix,text] of [[down,at('ω·'+(k+1))],
                    [start+' 111','ψ(Ω_{'+offset+tower(n,'Ω_{'+(k+1)+'}')+'})']]) {
                    const child=api.printMatrix(BM4.FS(api.parseMatrix(matrix),k));
                    assert.equal(checkText(api,child),text,child);
                    assert.equal(api.toBMS(text),child);
                }
            }
            const left='Ω_{'+offset+tower(n,'Ω')+'}';
            const restored=start+' 11'+copy+(n?'2'+' 221 321 42'.repeat(n-1)+' 221 321 41':'1');
            for(const [suffix,addend] of [[' 22','Ω_{2}'],[' 221','Ω_{ω}'],
                [' 221 321 41','Ω_{Ω}'],[' 221 321 41 221 321 41','Ω_{Ω}·2']]) {
                const matrix=restored+suffix;
                const text=oldPrint(oldParse('ψ('+left+'+'+addend+')'));
                assert.equal(api.toBMS(text),matrix,text);
                assert.equal(checkText(api,matrix),text,matrix);
                assert.equal(oldCompare(oldParse(text),oldParse(lower)),-1);
                assert.equal(api.compareProjection(text,lower),-1);
            }
        }
    }
    for(const [matrix,text] of [
        ['0 111 211 31 111 211 31 11 221 321 42 221 321 41 32 431 531 63 431 531 61','ψ(Ω_{Ω_{Ω·2}})'],
        ['0 111 211 31 111 211 31 11 221 321 42 221 321 41 32 431 531 62 431 531 62 221 321 41','ψ(Ω_{Ω_{Ω}}·2)'],
        ['0 111 211 31 111 211 31 111 211 31 11 221 321 42 221 321 42 221 321 41 32 431 531 63 431 531 62 53 641 741 83 641 741 83 431 531 62 221 321 41','ψ(Ω_{Ω_{Ω_{Ω}}}·2)'],
        ['0 111 211 31 21 321 421 51 111 211 31 11 221 321 42 32 431 531 62 221 321 41 32 431 531 63 53 641 741 82 641 741 82 221 321 41','ψ(Ω_{ψ_{α}(D·α)+Ω_{Ω}}·2)'],
        ['0 111 211 311 31 111 211 31 21 321 421 521','ψ(ψ_{α}(D^{ψ_{α}(D·α)})+ψ_{Ω_{ψ_{α}(D·α)+1}}(I_{ω}))']
    ]) {
        assert.equal(checkText(api,matrix),text,matrix);
        assert.equal(api.toBMS(text),matrix);
    }
    // Folding identical calls into a coefficient must not make adjacent
    // matrices switch notation at different heights.
    for(const n of [128,2048]) {
        const m='0 111 211 31 21 321 421 51'+' 111 211 31'.repeat(n);
        const stem='ψ(Ω_{ψ_{α}(D·α)+'+'Ω_{'.repeat(n),close='}'.repeat(n+1)+')';
        const upper=stem+'Ω'+close,lower=stem+'ω^{2}'+close;
        assert.equal(api.toProjection(m),upper);
        assert.equal(api.toProjection(m.slice(0,-3)),lower);
        assert.equal(api.toBMS(upper),m);
        assert.equal(api.print(api.readClosed(upper)),upper);
        assert.equal(api.print(api.fundamental(api.fromBMS(m),0)),lower);
        assert.equal(api.compareProjection(lower,upper),-1);
        assert.equal(oldCompare(oldParse(lower),oldParse(upper)),-1);
        for(const [tail,result] of [[m,upper+'·2'],[m.slice(0,-3),upper+'+'+lower],['0',upper+'+1']]) {
            const sum=m+' '+tail;
            assert.equal(api.toProjection(sum),result);
            assert.equal(api.print(api.readClosed(result)),result);
            assert.equal(api.toBMS(result),sum);
        }
    }
    // These returns repeat the entire prefix. Building the same suffix
    // twice per step would take exponentially many calls.
    const nestedIndexMatrix=api.parseMatrix('0 111 211 31 21 321 421 51 111 211 31 111 211');
    for(const [method,variant,text] of [
        ['FS','normal','ψ(Ω_{ψ_{α}(D·α)+Ω_{Ω_{ω·33}}})'],
        ['FS_short','short','ψ(Ω_{ψ_{α}(D·α)+Ω_{Ω_{ω·32}}})'],
        ['FS_alter','alter','ψ(Ω_{ψ_{α}(D·α)+Ω_{Ω_{ω·33}}}+Ω_{ω·33}·Ω_{ω·32+1})']
    ]) {
        const matrix=api.printMatrix(BM4[method](nestedIndexMatrix,32));
        assert.equal(api.print(api.fundamental(api.fromBMS(nestedIndexMatrix),32,variant)),text);
        assert.equal(api.toProjection(matrix),text);
        assert.equal(api.toBMS(text),matrix);
    }
    const compressed='ψ(ψ_{α}(D·ψ_{Ω_{2}}(0))·100000000000000000000)';
    assert.equal(api.print(api.readClosed(compressed)),compressed);
    assert.throws(()=>api.toColumns(compressed),/数组长度/);
    // Vary the opening, the returned family and the shape of the power
    // independently. Include the distinct placements of a finite coefficient.
    let prior;
    for(const [m,s] of [
        ['0 1 2 3 2 2 1 2 1 0 0','ω^{ω^{ω+2}+ω+1}+2'],
        ['0 11 21 31 41 41 31 21 31 41 41 31 21 11 21 21 11 21 21 1','ψ(Ω^{Ω^{Ω^{2}+1}·2+1}+Ω^{3}·2+1)'],
        ['0 111 211 31 211 31 211 31 2 2 1','ψ(ψ_{α}(D·α^{3}+1)+1)'],
        ['0 111 211 311 311 311 211 311 31 421 521 621 521 621 521 62 5','ψ(ψ_{α}(D^{D^{2}+ψ_{D}(ψ_{α_{2}}(Ω_{α_{2}+1}^{3}·α_{2}))}))'],
        ['0 111 211 311 41 521 621 721 721 621 721 621 721 621 621 2 2 2','ψ(ψ_{α}(D^{D^{ψ_{D}(ψ_{α_{2}}(Ω_{α_{2}+1}^{Ω_{α_{2}+1}+2}·ω^{3}))}}+3))'],
        ['0 111 211 311 411 511 411 311 211 311 211','ψ(ψ_{α}(D^{D^{D^{D+1}+1}+1}·ω^{2}))'],
        ['0 111 22 21 321 43 42 531 64','ψ(ψ_{α}(α_{2}+ψ_{α_{2}}(α_{2})·3))'],
        ['0 111 22 211 31 21 321 43 421 52 4','ψ(ψ_{α}(α_{2}+ψ_{α_{2}}(α_{2})·α·2))'],
        ['0 111 22 211 31 42','ψ(ψ_{α}(α_{2}+ψ_{α_{2}}(α_{2})·ψ_{D}(D)))'],
        ['0 111 22 211 31 421','ψ(ψ_{α}(α_{2}+ψ_{α_{2}}(α_{2})·D+D·ω))'],
        ['0 111 22 211 31 421 53','ψ(ψ_{α}(α_{2}+ψ_{α_{2}}(α_{2})·D+ψ_{α_{2}}(α_{2})))'],
        ['0 111 22 211 31 421 53 521 62 5','ψ(ψ_{α}(α_{2}+ψ_{α_{2}}(α_{2})·D+ψ_{α_{2}}(α_{2})·α))'],
        ['0 111 22 211 311 31 42','ψ(ψ_{α}(α_{2}+ψ_{α_{2}}(α_{2})·D^{ψ_{D}(D)}))'],
        ['0 111 22 211 32 21 321 43 421 53','ψ(ψ_{α}(α_{2}+ψ_{α_{2}}(α_{2})^{2}·2))'],
        ['0 111 22 211 32 31 2 2','ψ(ψ_{α}(α_{2}+ψ_{α_{2}}(α_{2})^{α})·ω)'],
        ['0 111 22 211 32 31 21 321 43','ψ(ψ_{α}(α_{2}+ψ_{α_{2}}(α_{2})^{α}+ψ_{α_{2}}(α_{2})))'],
        ['0 111 22 211 32 31 21 321 43 421 53 51 111 22 211 32 31 2','ψ(ψ_{α}(α_{2}+ψ_{α_{2}}(α_{2})^{α}+ψ_{α_{2}}(α_{2})^{ψ_{α}(α_{2}+ψ_{α_{2}}(α_{2})^{α})}))'],
        ['0 111 22 211 32 31 21 321 43 421 53 52','ψ(ψ_{α}(α_{2}+ψ_{α_{2}}(α_{2})^{α}+ψ_{α_{2}}(α_{2})^{ψ_{α}(α_{2}+ψ_{α_{2}}(α_{2})^{α}+D)}))'],
        ['0 111 22 211 32 31 21 321 43 421 53 52 4','ψ(ψ_{α}(α_{2}+ψ_{α_{2}}(α_{2})^{α}·2))'],
        ['0 111 22 211 32 31 211','ψ(ψ_{α}(α_{2}+ψ_{α_{2}}(α_{2})^{α}·ω))'],
        ['0 111 22 211 32 31 211 32 31 2','ψ(ψ_{α}(α_{2}+ψ_{α_{2}}(α_{2})^{α·2}))'],
        ['0 111 22 211 32 31 421','ψ(ψ_{α}(α_{2}+ψ_{α_{2}}(α_{2})^{D}+D·ω))'],
        ['0 111 22 211 32 311 4','ψ(ψ_{α}(α_{2}+ψ_{α_{2}}(α_{2})^{D^{ω}}))'],
        ['0 111 22 211 32 311 41 2','ψ(ψ_{α}(α_{2}+ψ_{α_{2}}(α_{2})^{D^{α}}))'],
        ['0 111 22 211 32 311 41 311 41 2','ψ(ψ_{α}(α_{2}+ψ_{α_{2}}(α_{2})^{D^{α·2}}))'],
        ['0 111 22 211 32 311 41 52','ψ(ψ_{α}(α_{2}+ψ_{α_{2}}(α_{2})^{D^{ψ_{D}(D)}}))'],
        ['0 111 22 211 32 311 411','ψ(ψ_{α}(α_{2}+ψ_{α_{2}}(α_{2})^{D^{D}}·ω))'],
        ['0 111 22 211 32 311 42','ψ(ψ_{α}(α_{2}+ψ_{α_{2}}(α_{2})^{ψ_{α_{2}}(α_{2})}))'],
        ['0 111 22 211 32 311 42 311','ψ(ψ_{α}(α_{2}+ψ_{α_{2}}(α_{2})^{ψ_{α_{2}}(α_{2})·D}·ω))'],
        ['0 111 22 211 32 311 42 311 42 211 32','ψ(ψ_{α}(α_{2}+ψ_{α_{2}}(α_{2})^{ψ_{α_{2}}(α_{2})^{2}+1}))'],
        ['0 111 221 211 32','ψ(ψ_{α}(Ω_{α+2}·ψ_{α_{2}}(α_{2})))'],
        ['0 111 221 211 321 311 421 411 521','ψ(ψ_{α}(Ω_{α+2}^{Ω_{α+2}^{Ω_{α+2}}}·ω))'],
        ['0 111 221 221 211 321','ψ(ψ_{α}(Ω_{α+3}·Ω_{α+2}·ω))'],
        ['0 111 221 221 211 321 321','ψ(ψ_{α}(Ω_{α+3}^{2}·ω))'],
        ['0 111 221 221 221 221 211 321 211 321 211 321 211 311 211 211 211','ψ(ψ_{α}(Ω_{α+5}·Ω_{α+2}^{3}·D·ω^{4}))'],
        ['0 111 221 321 211 321 421','ψ(ψ_{α}(I_{α+1}^{2}·ω))'],
        ['0 111 221 321 211 321 421 311 421 521','ψ(ψ_{α}(I_{α+1}^{I_{α+1}}·ω))'],
        ['0 111 221 321 321 211 321 421 421','ψ(ψ_{α}(ψ_{α_{2}}(Ω_{α_{2}+1}^{3})^{2}·ω))'],
        ['0 111 222 211 32 211 32','ψ(ψ_{α}(α_{ω}+ψ_{α_{2}}(α_{ω}+ψ_{α_{2}}(α_{2})·2)))'],
        ['0 111 222 211 32 311 42','ψ(ψ_{α}(α_{ω}+ψ_{α_{2}}(α_{ω}+ψ_{α_{2}}(α_{2})^{2})))'],
        ['0 111 222 211 32 32','ψ(ψ_{α}(α_{ω}+ψ_{α_{2}}(α_{ω}+ψ_{α_{2}}(α_{2}·2))))'],
        ['0 111 222 211 321 421 311 411 311 211','ψ(ψ_{α}(α_{ω}+ψ_{α_{2}}(α_{ω}+Ω_{α+2}^{Ω_{α+2}}·D^{D+1})·ω^{2}))'],
        ['0 111 222 32 43 53 63 53 43 32','ψ(ψ_{α}(ψ_{Ω_{α_{ω}+1}}(Ω_{α_{ω}+1}^{Ω_{α_{ω}+1}+1}+Ω_{α_{ω}+1}+α_{2})))'],
        ['0 111 222 322 322 211 321 311 411 311 211','ψ(ψ_{α}(α_{ω^{3}}+ψ_{α_{2}}(α_{ω^{3}}+Ω_{α+2}·D^{D+1})·ω^{2}))'],
        ['0 111 222 322 322 32 43 53 53 43 53 32','ψ(ψ_{α}(ψ_{Ω_{α_{ω^{3}}+1}}(Ω_{α_{ω^{3}}+1}^{3}+Ω_{α_{ω^{3}}+1}^{2}+α_{2})))'],
        ['0 111 222 33 322 43 422 53','ψ(ψ_{α}(ψ_{β}(β_{2}+ψ_{β_{2}}(β_{2})^{ψ_{β_{2}}(β_{2})})))'],
        ['0 111 222 332 44 53','ψ(ψ_{α}(ψ_{β}(β_{3}·β_{2})))'],
        ['0 111 222 332 44 54 332 44','ψ(ψ_{α}(ψ_{β}(β_{3}^{2}+ψ_{β_{3}}(β_{3}))))'],
        ['0 111 222 332 44 54 44','ψ(ψ_{α}(ψ_{β}(β_{3}^{2}+β_{3})))'],
        ['0 111 222 332 442 55 332 442 55','ψ(ψ_{α}(ψ_{β}(β_{4}+ψ_{β_{3}}(β_{4}))))'],
        ['0 111 222 332 442 55 442 55','ψ(ψ_{α}(ψ_{β}(β_{4}+ψ_{β_{4}}(β_{4}))))'],
        ['0 111 222 332 442 55 65 75 75 65 55 65 75 75','ψ(ψ_{α}(ψ_{β}(β_{4}^{β_{4}^{2}+1}+β_{4}^{β_{4}^{2}})))'],
        ['0 111 222 332 442 55 65 75 75 65 55 65 75 75 65','ψ(ψ_{α}(ψ_{β}(β_{4}^{β_{4}^{2}+1}·2)))'],
        ['0 111 222 333 433 533 433 533','ψ(ψ_{α}(ψ_{β}(ψ_{γ}(β_{γ+1}^{3}·ω))))'],
        ['0 111 222 333 433 533 533','ψ(ψ_{α}(ψ_{β}(ψ_{γ}(β_{γ+1}^{β_{γ+1}}·ω))))'],
        ['0 111 222 333 44 432 543 65','ψ(ψ_{α}(ψ_{β}(ψ_{γ}(γ_{2}+ψ_{γ_{2}}(γ_{2})))))'],
        ['0 111 222 333 44 433 54','ψ(ψ_{α}(ψ_{β}(ψ_{γ}(γ_{2}+ψ_{γ_{2}}(γ_{2})^{2}))))'],
        ['0 111 222 333 44 53','ψ(ψ_{α}(ψ_{β}(ψ_{γ}(γ_{2}·β_{2}))))'],
        ['0 111 222 333 44 54 64 533 64 74 84','ψ(ψ_{α}(ψ_{β}(ψ_{γ}(γ_{2}^{γ_{2}}·ψ_{γ_{2}}(γ_{2}^{γ_{2}})))))'],
        ['0 111 222 333 44 54 64 54','ψ(ψ_{α}(ψ_{β}(ψ_{γ}(γ_{2}^{γ_{2}+1}))))'],
        ['0 111 222 333 444 554 66 654 76','ψ(ψ_{α}(ψ_{β}(ψ_{γ}(ψ_{δ}(δ_{3}+ψ_{δ_{3}}(δ_{3})^{2})))))'],
        ['0 111 222 333 444 554 66 66','ψ(ψ_{α}(ψ_{β}(ψ_{γ}(ψ_{δ}(δ_{3}·2)))))'],
        ['0 111 222 333 444 555 666 77 87 97 87','ψ(ψ_{α}(ψ_{β}(ψ_{γ}(ψ_{δ}(ψ_{(6-P)}(ψ_{(7-P)}((7-P)_{2}^{(7-P)_{2}+1})))))))'],
        ['0 111 222 333 444 555 666 777 877 977 977','ψ(ψ_{α}(ψ_{β}(ψ_{γ}(ψ_{δ}(ψ_{(6-P)}(ψ_{(7-P)}(ψ_{(8-P)}((7-P)_{(8-P)+1}^{(7-P)_{(8-P)+1}}·ω))))))))']
    ]) {
        assert.equal(checkText(api,m),s,m);
        if(prior)assert.equal(api.compareProjection(prior,s),-1,m);
        prior=s;
        const start=api.readClosed(s),columns=api.parseMatrix(m);
        for(const [fn,mode] of modes)for(const n of [0,1,2,4]) {
            const next=api.print(api.fundamental(start,n,mode));
            assert.deepEqual(api.toColumns(next),BM4[fn](columns,n),m);
            assert.equal(api.compareProjection(next,s),-1,m);
        }
    }
    for(const [m,s] of [
        ['0 111 22 21 111 22 111 22','ψ(ψ_{α}(α_{2})^{2}+ψ_{α}(α_{2}))'],
        ['0 111 22 21 111 22 21 111 22','ψ(ψ_{α}(α_{2})^{2}·2)'],
        ['0 111 22 21 21 111 22','ψ(ψ_{α}(α_{2})^{3})'],
        ['0 111 221 321 31 2 2','ψ(ψ_{α}(I_{α·2})·ω)'],
        ['0 111 221 321 31 21 111 221 321 31 2','ψ(ψ_{α}(I_{α·2})^{2})'],
        ['0 111 221 321 31 211 321 421 41','ψ(ψ_{α}(I_{α·2}·I_{α+Ω}))'],
        ['0 111 221 321 31 211 321 421 41 2','ψ(ψ_{α}(I_{α·2}^{2}))'],
        ['0 111 221 321 31 211 321 421 41 311 421 521 51 2','ψ(ψ_{α}(I_{α·2}^{I_{α·2}}))'],
        ['0 111 221 321 321 211 31 2','ψ(ψ_{α}(ψ_{α_{2}}(Ω_{α_{2}+1}^{3})·α))'],
        ['0 111 221 321 421 31 2 2','ψ(ψ_{α}(M_{α·2})·ω)'],
        ['0 111 221 321 421 31 211 321 421 521 41 2','ψ(ψ_{α}(M_{α·2}^{2}))'],
        ['0 111 211 31 42 42 42 31 31 2','ψ(ψ_{α}(D·ψ_{D}(D·3)^{α^{2}}))'],
        ['0 111 21 31 41 51 41 31 31 21 1','ψ(Ω_{ω}^{Ω_{ω}^{Ω_{ω}^{Ω_{ω}+1}+2}}·Ω+1)'],
        ['0 111 22 211 32 311 42 211 32 311 311 211 32 31 2','ψ(ψ_{α}(α_{2}+ψ_{α_{2}}(α_{2})^{ψ_{α_{2}}(α_{2})+D^{2}+α}))'],
        ['0 111 22 211 32 311 41 52 211 32 311 4 211 32 211 32','ψ(ψ_{α}(α_{2}+ψ_{α_{2}}(α_{2})^{D^{ψ_{D}(D)}+D^{ω}+2}))'],
        ['0 111 221 221 221 211 321 321 321 311 421 421 421','ψ(ψ_{α}(Ω_{α+4}^{Ω_{α+4}}·ω))'],
        ['0 111 222 322 211 32 32 32 211 32 311 42','ψ(ψ_{α}(α_{ω^{2}}+ψ_{α_{2}}(α_{ω^{2}}+ψ_{α_{2}}(α_{2}·3)+ψ_{α_{2}}(α_{2})^{2})))'],
        ['0 111 222 332 44 54 64 64 54 44 54 54','ψ(ψ_{α}(ψ_{β}(β_{3}^{β_{3}^{2}+1}+β_{3}^{3})))'],
        ['0 111 222 333 444 55 65 75 65 55 65','ψ(ψ_{α}(ψ_{β}(ψ_{γ}(ψ_{δ}(δ_{2}^{δ_{2}+1}+δ_{2}^{2})))))'],
        ['0 111 222 333 443 55 65 75 65 443 55 65','ψ(ψ_{α}(ψ_{β}(ψ_{γ}(γ_{3}^{γ_{3}+1}+ψ_{γ_{3}}(γ_{3}^{2})))))'],
        ['0 111 222 33 322 43 422 53 322 43 422 53 322 43','ψ(ψ_{α}(ψ_{β}(β_{2}+ψ_{β_{2}}(β_{2})^{ψ_{β_{2}}(β_{2})·2+1})))'],
        ['0 111 222 32 43 53 63 63 53 43 53 43 32','ψ(ψ_{α}(ψ_{Ω_{α_{ω}+1}}(Ω_{α_{ω}+1}^{Ω_{α_{ω}+1}^{2}+1}+Ω_{α_{ω}+1}^{2}+Ω_{α_{ω}+1}+α_{2})))']
    ])assert.equal(checkText(api,m),s,m);
    for(const [m,s] of [
        ['0 111 222 321 432 53 64','ψ(ψ_{α}(ψ_{Ω_{α_{ω·2}+1}}(Ω_{α_{ω·2}+1})))'],
        ['0 111 222 322 321 432 53 64','ψ(ψ_{α}(ψ_{Ω_{α_{ω^{2}+ω}+1}}(Ω_{α_{ω^{2}+ω}+1})))']
    ])assert.equal(api.toBMS(s),m);
    for(const [m,s] of [
        ['0 111 22 211','ψ(ψ_{α}(α_{2}·ω))'],
        ['0 111 22 211 311','ψ(ψ_{α}(α_{2}·D·ω))'],
        ['0 111 22 211 32 311','ψ(ψ_{α}(α_{2}^{D}·ω))'],
        ['0 111 22 211 32 311 42','ψ(ψ_{α}(α_{2}^{α_{2}}))'],
        ['0 111 22 211 32 311 42','ψ(ψ_{α}(ψ_{Ω_{α+2}}(Ω_{α+2})^{ψ_{Ω_{α+2}}(Ω_{α+2})}))'],
        ['0 111 222 211 32 311 42','ψ(ψ_{α}(α_{ω}+ψ_{α_{2}}(α_{ω}+ψ_{α_{2}}(α_{2}+ψ_{α_{2}}(α_{2})))))'],
        ['0 111 222 33 322 43 422 53','ψ(ψ_{α}(ψ_{β}(β_{2}+ψ_{β_{2}}(β_{2}+ψ_{β_{2}}(β_{2}+ψ_{β_{2}}(β_{2}))))))']
    ]) {
        assert.equal(api.toBMS(s),m);
        assert.equal(api.compareProjection(s,api.toProjection(m)),0);
    }
    const limit=api.readClosed('ψ(ψ_{α}(α_{2}+ψ_{α_{2}}(α_{2})^{ψ_{α_{2}}(α_{2})}))');
    for(let n=0,tower='D';n<=10;n++,tower='D^{'+tower+'}') {
        const columns=[[],[1,1,1],[2,2],[2,1,1],[3,2],[3,1,1]];
        for(let i=0;i<n;i++)columns.push([i+4,1,1]);
        const s='ψ(ψ_{α}(α_{2}+ψ_{α_{2}}(α_{2})^{'+tower+'}·ω))';
        const value=api.fundamental(limit,n);
        assert.equal(api.print(value),s);
        assert.equal(api.toBMS(s),api.printMatrix(columns));
        assert.deepEqual(api.toColumns(value),BM4.FS(api.parseMatrix('0 111 22 211 32 311 42'),n));
    }
    for(const [prefix,head] of [['22','α_{2}'],['221','Ω_{α+2}·ω'],['222','α_{ω}']]) {
        const m='0 111 '+prefix+' 21 111';
        const spell=i=>'ψ(ψ_{α}('+head+'+Ω'+(i?'_{'+i+'}':'')+'))';
        const top=api.fromBMS(m);
        assert.equal(checkText(api,m),spell('ω'));
        for(const n of [0,1,2,3,11,38]) {
            const s=spell(n ? n+1 : '');
            const v=api.fundamental(top,n);
            assert.equal(api.print(v),s);
            assert.deepEqual(api.toColumns(s),BM4.FS(api.parseMatrix(m),n));
            assert.equal(api.compareProjection(s,spell('ω')),-1);
        }
    }
    assert.equal(api.toProjection('0 111 22 21 11 221 33 32'),'ψ(ψ_{α}(α_{2}+Ω_{2}))');
    assert.equal(api.toProjection('0 111 21 11 221 32'),'ψ(Ω_{ω}·Ω_{2})');
    const reopened='0 111 222 211';
    const spelling='ψ(ψ_{α}(α_{ω}+ψ_{α_{2}}(α_{ω})·ω))';
    assert.equal(checkText(api,reopened),spelling);
    assert.equal(api.toBMS('ψ(ψα(α(ω)+ψ_α_2(α(ω))*ω))'),reopened);
    assert.equal(api.toBMS('ψ(ψ_α(α_ω+ψ_{α₂}(α_ω+1)))'),reopened);
    assert.equal(api.compareProjection(spelling,checkText(api,'0 111 222 221 332 3')),-1);
    for(const n of [0,1,2,4,13]) {
        const fs=api.fundamental(api.fromBMS(reopened),n);
        const part=n ? '+ψ_{α_{2}}(α_{ω})'+(n===1 ? '' : '·'+n) : '';
        const s='ψ(ψ_{α}(α_{ω}'+part+'))';
        assert.equal(api.print(fs),s);
        assert.deepEqual(api.toColumns(s),BM4.FS(api.parseMatrix(reopened),n));
    }
    const betaSequence=['',' 21',' 21 111',' 211',' 211 211',' 211 311',
        ' 211 32',' 211 321',' 211 322',' 22',' 22 211',' 22 311',
        ' 22 32',' 22 33',' 221',' 221 211',' 221 22',' 221 221',
        ' 221 3',' 221 31',' 221 311',' 221 32',' 221 321',' 222',
        ' 3',' 31',' 31 111',' 311',' 311 211',' 311 311',
        ' 32',' 321',' 321 211',' 321 321',' 322',' 33',
        ' 331',' 332',' 333'];
    let lastOpen,lastClosed;
    for(const suffix of betaSequence) {
        const m='0 111 222'+suffix;
        const s=checkText(api,m),value=oldParse(s);
        if(lastClosed) {
            assert.equal(api.compareProjection(lastClosed,s),-1,m);
            assert.equal(oldCompare(lastOpen,value),-1,m);
        }
        lastOpen=value;
        lastClosed=s;
    }
    assert.equal(api.toBMS('ψ(ψ_α(α_ω·D+ψ_α_2(α_ω·D)·ω))'),'0 111 222 311');
    for(const [suffix,head] of [
        ['221','α_{ω}+Ω_{α_{2}+1}'],
        ['311','α_{ω}·D'],
        ['311 311','α_{ω}·D^{2}'],
        ['321','Ω_{α_{ω}+1}'],
        ['321 321','Ω_{α_{ω}+1}^{2}']
    ]) {
        const m='0 111 222 '+suffix;
        const core='ψ(ψ_{α}('+head+'+ψ_{α_{2}}('+head+')';
        assert.equal(api.toProjection(m),core+'·ω))');
        assert.equal(api.toBMS(core+'·ω))'),m);
        assert.equal(api.toProjection(m+' 0'),core+'·ω))+1');
    }
    // Check the return itself independently of how its inner limit is abbreviated.
    const inside='0 111 222 31 421 532';
    const blocked=inside+' 62';
    const beforeReturn=api.fromBMS('0 111 222 311');
    assert.equal(api.toBMS(api.fundamental(beforeReturn,1)),inside);
    assert.equal(api.toBMS(api.fundamental(beforeReturn,1,'alter')),blocked);
    const innerLimit=api.fromBMS(blocked);
    assert.equal(api.toBMS(api.fundamental(innerLimit,0)),inside);
    const atReturn=t=>'ψ(ψ_{α}(α_{ω}·D+ψ_{α_{2}}('+t+')))';
    const parameter='α_{ω}·D';
    const into=t=>'α_{ω}·ψ_{α}('+t+')';
    assert.equal(checkText(api,inside),atReturn('α_{ω}'));
    assert.equal(checkText(api,blocked),atReturn(into(parameter)));
    assert.equal(checkText(api,blocked+' 5'),atReturn('α_{ω}·α'));
    assert.equal(api.toBMS('ψ(ψ_α(α_ω·D+ψ_{α₂}(α_ω·ψ_α(α_ω·D))))'),blocked);
    assert.equal(api.toBMS('ψ(ψ_α(α_ω·D+ψ_{α₂}(α_ω·α)))'),blocked+' 5');
    let inner='α_{ω}',outer=parameter;
    for(let n=0;n<=6;n++) {
        const below=api.print(api.fundamental(innerLimit,n));
        const above=api.print(api.fundamental(api.fromBMS(blocked+' 5'),n));
        assert.equal(below,atReturn(inner));
        assert.equal(above,atReturn(into(outer)));
        assert.equal(api.compareProjection(below,atReturn(into(parameter))),-1);
        assert.equal(api.compareProjection(above,atReturn('α_{ω}·α')),-1);
        assert.deepEqual(api.toColumns(above),BM4.FS(api.parseMatrix(blocked+' 5'),n));
        assert.deepEqual(api.toColumns(below),BM4.FS(api.parseMatrix(blocked),n));
        outer=parameter+'+ψ_{α_{2}}('+into(outer)+')';
        inner=into(inner);
    }
    for(const [name,mode] of modes)for(const n of [0,1,2,3,8]) {
        for(const m of [inside,blocked,blocked+' 5','0 111 222 311','0 111 222 311 311']) {
            const current=api.fromBMS(m),next=api.fundamental(current,n,mode);
            const text=api.print(next);
            assert.equal(api.compareProjection(text,api.print(current)),-1,m);
            assert.deepEqual(api.toColumns(text),BM4[name](api.parseMatrix(m),n));
            assert.equal(P.compare(readValue(text),parameters(next)),0);
        }
    }
    const insideAlpha=t=>'ψ(ψ_{α}('+t+'))';
    const overBeta=t=>'ψ_{β}('+t+')';
    const upperReturn=t=>overBeta(t+'+ψ_{β_{2}}('+t+')·ω');
    const nextLevel=t=>t+'+ψ_{α_{2}}('+t+')·ω';
    for(const [suffix,body] of [
        ['32 222 32 222','α_{ω}^{2}·2'],
        ['322 32 222','α_{ω^{2}}·α_{ω}'],
        ['322 42 222','α_{α_{ω}}'],
        ['322 41 322 41 2','α_{α^{2}}'],
        ['322 42 221 332 432 53','α_{α_{3}}'],
        ['322 42 222 321 432 532 63 432','α_{α_{ω·2}}'],
        ['322 42 3',overBeta('α_{β+1}·β')],
        ['322 42 3 3',overBeta('α_{β+1}·β')+'·ω'],
        ['322 42 32 43',overBeta('α_{β+1}·β+β')],
        ['322 42 321 43',overBeta('α_{β+1}·β+Ω_{β+1}+β')],
        ['322 42 321 432',overBeta('α_{β+1}·β+α_{β+1}·ω')],
        ['322 42 321 432 432',overBeta('α_{β+1}·β+α_{β+1}·ω')+'·2'],
        ['322 42 321 432 532 62 222',overBeta('α_{β+1}·β+α_{β+1}·α_{ω}')],
        ['322 42 322 41 2',overBeta('α_{β+1}·β·α')],
        ['322 421 532',overBeta('α_{β+1}^{2}+α_{β+1}·ω')],
        ['322 421 532 632',overBeta('α_{β+1}^{2}+α_{β+1}·ω^{2}')],
        ['322 421 532 632 73 532',overBeta('α_{β+1}^{2}+α_{β+1}·'+overBeta('α_{β+1}^{2}+α_{β+1}·ω'))],
        ['322 421 532 632 731 842',overBeta('α_{β+1}^{2}·2+α_{β+1}·ω')],
        ['322 422 421 532',overBeta('α_{β+1}^{α_{β+1}}+α_{β+1}·ω')],
        ['322 422 322 42 322',overBeta('α_{β+1}^{2}·β·ω')],
        ['322 422 41 322 422 41 2',overBeta('α_{β+1}^{α·2}')],
        ['322 422 42 322 422 42',overBeta('α_{β+1}^{β+α_{2}}')],
        ['322 421',nextLevel(overBeta('α_{β+1}·Ω_{β+1}'))],
        ['322 422',overBeta('α_{β+1}^{2}·ω')],
        ['33',overBeta('β_{2}')],
        ['33 33',overBeta('β_{2}·2')],
        ['33 43 33 43',overBeta('β_{2}^{2}·2')],
        ['331 331',nextLevel(overBeta('Ω_{β_{2}+1}·2'))],
        ['332 43 332 43',overBeta('α_{β_{2}+1}·β_{2}·2')],
        ['33 32',overBeta('β_{2}')+'·α_{2}'],
        ['33 32 43',overBeta('β_{2}+β')],
        ['33 321',nextLevel(overBeta('β_{2}+Ω_{β+1}'))],
        ['33 321 432',overBeta('β_{2}+α_{β+1}·ω')],
        ['33 321 432 54',overBeta('β_{2}+ψ_{β_{2}}(β_{2})')],
        ['33 322',upperReturn('β_{2}')],
        ['33 322 43',overBeta('β_{2}+ψ_{β_{2}}(β_{2})^{2}')],
        ['33 42',overBeta('β_{2}·α_{2}')],
        ['33 42 3',overBeta('β_{2}·β')],
        ['33 42 3 3',overBeta('β_{2}·β')+'·ω'],
        ['33 42 53',overBeta('β_{2}·ψ_{Ω_{β+1}}(Ω_{β+1})')],
        ['33 421 53',overBeta('β_{2}·ψ_{Ω_{β+2}}(Ω_{β+2})')],
        ['33 421 532',overBeta('β_{2}·α_{β+1}+α_{β+1}·ω')],
        ['33 422 53',overBeta('β_{2}·ψ_{β_{2}}(β_{2})')],
        ['33 422 53 62 3',overBeta('β_{2}·ψ_{β_{2}}(β_{2}·β)')],
        ['331 442',overBeta('α_{β_{2}+1}+α_{β+1}·ω')],
        ['332 42 3',overBeta('α_{β_{2}+1}·β')],
        ['332 421 53',overBeta('α_{β_{2}+1}·ψ_{Ω_{β+2}}(Ω_{β+2})')],
        ['332 44 44',overBeta('β_{3}·2')],
        ['332 44 332 44',overBeta('β_{3}+ψ_{β_{3}}(β_{3})')],
        ['332 44 54',overBeta('β_{3}^{2}')],
        ['332 442 55 65',overBeta('β_{4}^{2}')],
        ['333 43 43 333',overBeta('β_{ω}^{3}')],
        ['333 431',nextLevel(overBeta('Ω_{β_{ω}+1}'))],
        ['333 432',upperReturn('α_{β_{ω}+1}')],
        ['333 432 543',overBeta('β_{ω·2}')],
        ['333 433 53 4',overBeta('ψ_{γ}(β_{γ+1}·γ)')],
        ['333 433 533',overBeta('ψ_{γ}(β_{γ+1}^{2}·ω)')],
        ['333 443',overBeta('ψ_{γ}(β_{γ_{2}+1}+ψ_{γ_{2}}(β_{γ_{2}+1})·ω)')],
        ['333 443 5',overBeta('ψ_{γ}(β_{γ_{2}+1}·ω)')],
        ['33 422',upperReturn('β_{2}·α_{β+1}')],
        ['331',nextLevel(overBeta('Ω_{β_{2}+1}'))],
        ['332',upperReturn('α_{β_{2}+1}')],
        ['332 4',overBeta('α_{β_{2}+1}·ω')],
        ['332 432',upperReturn('α_{β_{2}+1}^{2}')],
        ['332 44',overBeta('β_{3}')],
        ['332 442',upperReturn('α_{β_{3}+1}')]
    ]) {
        const m='0 111 222 '+suffix,s=checkText(api,m);
        assert.equal(s,insideAlpha(body),m);
        for(const [fn,mode] of modes)for(const i of [0,1,2,4]) {
            const next=api.fundamental(api.readClosed(s),i,mode);
            assert.deepEqual(api.toColumns(api.print(next)),BM4[fn](api.parseMatrix(m),i),m);
        }
    }
    for(let n=2;n<=8;n++) {
        for(const [path,base] of [['222','α_{ω}'],['222 33',overBeta('β_{2}')]]) {
            const m='0 111 '+path+' 32'.repeat(n-1)+' '+path;
            assert.equal(checkText(api,m),insideAlpha(base+'^{'+n+'}'));
        }
        const prefix='0 111 221'+' 321'.repeat(n-1);
        const endpoint='ψ_{α_{2}}(Ω_{α_{2}+1}^{'+n+'}·α_{2})';
        const next='ψ_{α_{2}}(Ω_{α_{2}+1}^{'+(n+1)+'})';
        const s=checkText(api,prefix+' 32');
        assert.equal(s,insideAlpha(endpoint));
        for(const alias of [next,'ψ_{'+next+'}('+next+')']) {
            assert.equal(api.toBMS(insideAlpha(alias)),prefix+' 32');
            assert.equal(api.compareProjection(s,insideAlpha(alias)),0);
        }
        const successor=checkText(api,prefix+' 321');
        assert.equal(successor,insideAlpha(next+'·ω'));
        assert.equal(api.compareProjection(s,successor),-1);
        assert.equal(api.toBMS(insideAlpha(endpoint+'·ω')),prefix+' 32 211');
    }
    const indexRoot='0 111 222 321';
    let descending=indexRoot;
    for(let n=1;n<=6;n++) {
        descending+=' '+(n+3)+(n+2)+'1';
        const repeated=indexRoot+' 431'.repeat(n);
        assert.equal(checkText(api,repeated),insideAlpha(nextLevel('Ω_{α_{ω}+'+(n+1)+'}')));
        if(n>1) {
            assert.equal(checkText(api,descending),insideAlpha(nextLevel('Ω_{α_{ω+'+n+'}+1}')));
            assert.equal(api.compare(api.fromBMS(repeated),api.fromBMS(descending)),-1);
        }
        const power='Ω_{α_{'+(n===1?'ω':'ω^{'+n+'}')+'}+1}';
        const source='0 111 222'+' 322'.repeat(n-1)+' 321';
        const self=power+'·ψ_{'+power+'}('+power+')';
        assert.equal(checkText(api,source+' 32 43'),insideAlpha(self));
        assert.equal(api.toBMS(insideAlpha(power+'^{2}')),source+' 32 43');
        assert.equal(checkText(api,source+' 321'),insideAlpha(nextLevel(power+'^{2}')));
        const atEnd=power+'^{ψ_{'+power+'}('+power+')}';
        assert.equal(checkText(api,source+' 42 53'),insideAlpha(atEnd));
        assert.equal(api.toBMS(insideAlpha(power+'^{'+power+'}')),source+' 42 53');
    }
    const withPrefix='0 111 222 322 222 321 32 43';
    assert.equal(api.toBMS(insideAlpha('α_{ω^{2}}+Ω_{α_{ω}+1}^{2}')),withPrefix);
    assert.equal(checkText(api,withPrefix),
        insideAlpha('α_{ω^{2}}+Ω_{α_{ω}+1}·ψ_{Ω_{α_{ω}+1}}(Ω_{α_{ω}+1})'));
    for(const [path,head] of [['222 211','α_{ω}'],['222 321','Ω_{α_{ω}+1}']]) {
        const parent='0 111 '+path+' 211';
        for(const n of [0,1,2,5]) {
            const m=api.printMatrix(BM4.FS(api.parseMatrix(parent),n));
            const suffix=n?'·'+(n+1):'';
            assert.equal(checkText(api,m),insideAlpha(nextLevel(head)+suffix));
            assert.equal(api.toBMS(insideAlpha(head+'+ψ_{α_{2}}('+head+'+1)'+suffix)),m);
        }
    }
    for(const [path,body] of [
        ['311 422 51','α_{ω}·ψ_{α_{2}}(α_{ω}·Ω)'],
        ['322 311 422 51','α_{ω^{2}}·ψ_{α_{2}}(α_{ω}·Ω)'],
        ['311 422 511 622 71','α_{ω}·ψ_{α_{2}}(α_{ω}·ψ_{α_{2}}(α_{ω}·Ω))']
    ]) {
        const m='0 111 222 '+path;
        assert.equal(checkText(api,m),insideAlpha(body));
        assert.equal(checkText(api,m+' 2'),insideAlpha(body.replace('Ω','α')));
        assert.equal(checkText(api,m+' 111'),insideAlpha(body.replace('Ω','Ω_{ω}')));
        assert.equal(api.toBMS(insideAlpha(body+'+1')),m+' 2');
        assert.equal(api.toBMS(api.fundamental(api.fromBMS(m+' 2'),0)),m);
    }
    const limitPrefix='0 111 222 33 ';
    const towerLimit=limitPrefix+'421 53';
    const explicit=insideAlpha(overBeta('β_{2}·ψ_{Ω_{β+2}}(Ω_{β+2})'));
    const endpoint=insideAlpha(overBeta('β_{2}·α_{β+1}'));
    assert.equal(api.toBMS(endpoint),towerLimit);
    assert.equal(api.compareProjection(explicit,endpoint),0);
    assert.equal(api.compareProjection(insideAlpha(overBeta('β_{2}·β')),endpoint),-1);
    assert.equal(api.toBMS(api.fundamental(api.fromBMS(limitPrefix+'42 3'),0)),limitPrefix+'42');
    let tower='Ω_{β+1}',sequence=limitPrefix+'421';
    for(let n=0;n<=4;n++) {
        const child=api.fundamental(api.readClosed(explicit),n);
        assert.equal(api.toBMS(child),sequence);
        assert.equal(api.print(child),insideAlpha(nextLevel(overBeta('β_{2}·'+tower))));
        assert.deepEqual(api.toColumns(child),BM4.FS(api.parseMatrix(towerLimit),n));
        sequence+=' '+(n+5)+'21';
        tower='Ω_{β+1}^{'+tower+'}';
    }
    const twoReturns='α_{ω^{2}}+Ω_{α_{ω}+1}';
    const both=twoReturns+'+ψ_{α_{3}}('+twoReturns+')';
    const returnedAtSecond='0 111 222 322 222 321 221 332 432 332 431';
    assert.equal(api.toBMS(insideAlpha(both+'+ψ_{α_{2}}('+both+'+1)')),returnedAtSecond);
    assert.equal(api.toBMS('ψ(ψ_{α}(Ω_{α_{ω}+1})·2)'),'0 111 222 32 43 111 222 32 43');
    const largeScale='Ω_{α_{2}+1}^{Ω_{α_{2}+1}}';
    const atThird='Ω_{α_{3}+1}';
    const boundAtSecond='α_{ω}·α_{2}';
    for(const [path,body] of [
        ['221 321 421 31 31','M_{α·Ω}'],
        ['221 321 421 31 31 2','M_{α^{2}}'],
        ['222 32 43 43','ψ_{Ω_{α_{ω}+1}}(Ω_{α_{ω}+1}·2)'],
        ['222 322 222 321 221 332 432 332 431',nextLevel(both)],
        ['222 32 42 221 332 43 53','α_{ω}^{α_{3}}'],
        ['222 322 211 322 422','α_{ω^{2}}+ψ_{α_{2}}(α_{ω^{2}}+ψ_{α_{2}}(α_{ω^{2}}))'],
        ['222 321 43 541','Ω_{α_{ω}+2}+D·ω'],
        ['222 321 43 541 652','Ω_{α_{ω}+2}+ψ_{α_{2}}(α_{ω})'],
        ['222 321 431 43','ψ_{Ω_{α_{ω}+3}}(Ω_{α_{ω}+3})'],
        ['222 321 431 5','Ω_{α_{ω}+ω}'],
        ['222 321 431 52','Ω_{α_{ω}+α_{2}}'],
        ['222 321 431 52 222','Ω_{α_{ω}·2}'],
        ['222 321 431 521',nextLevel('Ω_{Ω_{α_{ω}+1}}')],
        ['222 321 431 531 3','Ω_{α_{ω+1}+1}^{2}+ψ_{α_{ω+1}}(Ω_{α_{ω+1}+1}^{2})·ω'],
        ['222 321 432 222 321 432','α_{ω·2}+ψ_{α_{ω+1}}(α_{ω·2})'],
        ['222 321 432 432','α_{ω·2}·2'],
        ['222 321 432 53 432','α_{ω·2}^{2}'],
        ['222 321 432 531 64','α_{ω·2+1}'],
        ['222 321 432 531 641',nextLevel('Ω_{α_{ω·2+1}+1}')],
        ['222 321 432 531 641 75','α_{ω·2+2}'],
        ['222 321 432 531 642','α_{ω·3}'],
        ['222 321 432 531 642 741 852','α_{ω·4}'],
        ['222 322 222 321 432 532','α_{ω^{2}}+ψ_{α_{ω+1}}(α_{ω^{2}})'],
        ['222 322 222 321 432 532 43','α_{ω^{2}}+α_{ω+1}'],
        ['222 322 222 321 432 532 431 542 642','α_{ω^{2}}+ψ_{α_{ω+2}}(α_{ω^{2}})'],
        ['222 322 222 321 432 532 431 542 642 54','α_{ω^{2}}+α_{ω+2}'],
        ['222 322 222 321 432 532 432 531 642 742','α_{ω^{2}}+ψ_{α_{ω·2+1}}(α_{ω^{2}})'],
        ['222 322 222 321 432 532 432 531 642 742 642','α_{ω^{2}}+α_{ω·3}'],
        ['222 322 32 222 321 432 532 521 632 732','α_{ω^{2}}·ψ_{α_{ω+1}}(α_{ω^{2}})'],
        ['222 322 32 42 222 321 432 532 53 63 432','α_{ω^{2}}^{α_{ω·2}}'],
        ['221 321 421 32',largeScale+'·α_{2}'],
        ['221 321 421 32 211',nextLevel(largeScale+'·α_{2}')],
        ['221 321 421 321',nextLevel('Ω_{α_{2}+1}^{Ω_{α_{2}+1}+1}')],
        ['221 331 221 331',nextLevel(atThird+'+ψ_{α_{3}}('+atThird+')')],
        ['221 331 3',atThird+'+ψ_{α_{3}}('+atThird+'+1)'],
        ['221 331 331',nextLevel(atThird+'·2')],
        ['221 331 44 44','α_{4}·2'],
        ['222 221 33','α_{ω}+ψ_{α_{3}}(α_{3})'],
        ['222 221 332 33','α_{ω}+α_{3}'],
        ['222 32 221 332 41 2',boundAtSecond+'+ψ_{α_{3}}(α_{ω}·α)'],
        ['222 32 221 332 42',boundAtSecond+'+ψ_{α_{3}}('+boundAtSecond+')'],
        ['222 32 221 332 42 332',boundAtSecond+'+α_{ω}'],
        ['222 32 221 332 42 411',nextLevel(boundAtSecond+'·D')],
        ['222 32 221 332 42 42',boundAtSecond+'^{2}'],
        ['222 32 221 332 421',nextLevel('α_{ω}·Ω_{α_{2}+1}')],
        ['222 32 221 332 43','α_{ω}·α_{3}'],
        ['222 32 222 32 221 332 43 332','α_{ω}^{2}+'+boundAtSecond+'+ψ_{α_{3}}(α_{ω}^{2})']
    ]) {
        const m='0 111 '+path,s=checkText(api,m);
        assert.equal(s,insideAlpha(body),m);
        for(const [fn,mode] of modes)for(const i of [0,1,2,4]) {
            const next=api.fundamental(api.readClosed(s),i,mode);
            assert.deepEqual(api.toColumns(api.print(next)),BM4[fn](api.parseMatrix(m),i),m);
        }
    }
    assert.equal(api.toBMS('ψ(ψ_{α}(D^{D·(α+ψ_{α}(D^{D·α}+D))}))'),
        '0 111 211 311 311 31 211 311 311 31 111 211 311 311 31 21 321 421 521 521 52 421 521 521 52');
    // Distinguish return to the first α, return to the next α and a fresh
    // Ω enumeration starting above a completed projection.
    let previous;
    for(const [m,s] of [
        ['0 111 211 311 21 321 421 51 621 721','ψ(Ω_{ψ_{Ω_{I_{ω}+1}}(Ω_{I_{ω}+ω^{2}})})'],
        ['0 111 211 311 21 321 421 52','ψ(Ω_{Ω_{I_{ω}+1}})'],
        ['0 111 211 311 21 321 421 52 32 431 531 62 53','ψ(Ω_{Ω_{I_{ω}+1}}·Ω_{I_{ω}+2})'],
        ['0 111 211 311 21 321 421 52 32 431 531 62 53 63','ψ(Ω_{Ω_{I_{ω}+1}}^{Ω_{I_{ω}+2}})'],
        ['0 111 211 311 21 321 421 52 32 431 531 62 53 63 73','ψ(Ω_{Ω_{I_{ω}+1}}^{Ω_{Ω_{I_{ω}+1}}^{Ω_{I_{ω}+2}}})'],
        ['0 111 211 311 31 111 211 31 21 321 421 521 52','ψ(ψ_{α}(D^{Ω_{ψ_{α}(D·α)+1}}))'],
        ['0 111 211 311 31 111 211 311 21 321 421 521 51 621 721 821','ψ(ψ_{α}(D^{ψ_{Ω_{I_{ω}+1}}(I_{ω·2})}))'],
        ['0 111 211 311 31 111 211 311 21 321 421 521 52','ψ(ψ_{α}(D^{Ω_{I_{ω}+1}}))'],
        ['0 111 211 311 31 421 521','ψ(ψ_{α}(D^{ψ_{D}(Ω_{α+ω^{2}})}))'],
        ['0 111 211 311 31 421 521 62 5','ψ(ψ_{α}(D^{ψ_{D}(ψ_{α_{2}}(Ω_{α_{2}+1}·α_{2}))}))'],
        ['0 111 211 311 31 421 521 621','ψ(ψ_{α}(D^{ψ_{D}(ψ_{α_{2}}(Ω_{α_{2}+1}^{2}·ω))}))'],
        ['0 111 211 311 31 421 521 621 52 631 731 83 7','ψ(ψ_{α}(D^{ψ_{D}(ψ_{α_{2}}(Ω_{α_{2}+1}^{2}·ω+Ω_{α_{2}+1}·α_{2}))}))'],
        ['0 111 211 311 31 421 521 621 52 631 731 83 73 841 941 (10)4 9','ψ(ψ_{α}(D^{ψ_{D}(ψ_{α_{2}}(Ω_{α_{2}+1}^{2}·ω+Ω_{α_{2}+1}·α_{2}·2))}))'],
        ['0 111 211 311 31 421 521 621 521','ψ(ψ_{α}(D^{ψ_{D}(ψ_{α_{2}}(Ω_{α_{2}+1}^{2}·ω^{2}))}))'],
        ['0 111 211 311 31 421 521 621 521 62 5','ψ(ψ_{α}(D^{ψ_{D}(ψ_{α_{2}}(Ω_{α_{2}+1}^{2}·α_{2}))}))'],
        ['0 111 211 311 31 421 521 621 521 621','ψ(ψ_{α}(D^{ψ_{D}(ψ_{α_{2}}(Ω_{α_{2}+1}^{3}·ω))}))'],
        ['0 111 211 311 31 421 521 621 6','ψ(ψ_{α}(D^{ψ_{D}(ψ_{α_{2}}(Ω_{α_{2}+1}^{ω}))}))'],
        ['0 111 211 311 31 421 521 621 61 2','ψ(ψ_{α}(D^{ψ_{D}(ψ_{α_{2}}(Ω_{α_{2}+1}^{α}))}))'],
        ['0 111 211 311 31 421 521 621 62 5','ψ(ψ_{α}(D^{ψ_{D}(ψ_{α_{2}}(Ω_{α_{2}+1}^{α_{2}}))}))'],
        ['0 111 211 311 31 421 521 621 62 731 831 931','ψ(ψ_{α}(D^{ψ_{D}(ψ_{α_{2}}(Ω_{α_{2}+1}^{ψ_{Ω_{α_{2}+1}}(ψ_{α_{3}}(Ω_{α_{3}+1}^{2}·ω))}))}))'],
        ['0 111 211 311 311 31 111 211 311 311 21 321 421 521 521 52','ψ(ψ_{α}(D^{D·Ω_{M_{ω}+1}}))'],
        ['0 111 211 311 311 31 211 311 311 31 111 211 311 311 31 21 321 421 521 521 52 421 521 521 51 621 721 821 821 82 721 821 821','ψ(ψ_{α}(D^{D·α+D·ψ_{Ω_{ψ_{α}(D^{D·α})+1}}(ψ_{α}(D^{D·α+D}·ω))}))'],
        ['0 111 211 311 311 31 211 311 311 31 111 211 311 311 31 21 321 421 521 521 52 421 521 521 52','ψ(ψ_{α}(D^{D·α+D·ψ_{α}(D^{D·α}+D)}))'],
        ['0 111 211 311 311 31 421 521 621 621 52 631 731 831 73 841 941 (10)4 9','ψ(ψ_{α}(D^{D·ψ_{D}(ψ_{α_{2}}(Ω_{α_{2}+1}^{Ω_{α_{2}+1}}·ω+Ω_{α_{2}+1}^{2}·ω+Ω_{α_{2}+1}·α_{2}))}))'],
        ['0 111 211 311 411 31 421 521 61','ψ(ψ_{α}(D^{D^{D}·ψ_{D}(Ω_{α+Ω})}))'],
        ['0 111 211 311 411 31 421 521 61 2','ψ(ψ_{α}(D^{D^{D}·ψ_{D}(Ω_{α·2})}))'],
        ['0 111 211 311 411 31 421 521 61 2 2','ψ(ψ_{α}(D^{D^{D}·ψ_{D}(Ω_{α·2})}+1))'],
        ['0 111 211 311 411 31 421 521 61 3','ψ(ψ_{α}(D^{D^{D}·ψ_{D}(Ω_{α·2}+1)}))'],
        ['0 111 211 311 411 31 421 521 61 5','ψ(ψ_{α}(D^{D^{D}·ψ_{D}(Ω_{α·2}·ω)}))'],
        ['0 111 211 311 411 31 421 521 61 6','ψ(ψ_{α}(D^{D^{D}·ψ_{D}(Ω_{α^{ω}})}))'],
        ['0 111 211 311 411 31 421 521 61 72','ψ(ψ_{α}(D^{D^{D}·ψ_{D}(Ω_{ψ_{D}(D)})}))'],
        ['0 111 211 311 411 31 421 521 62','ψ(ψ_{α}(D^{D^{D}·ψ_{D}(Ω_{D})}))'],
        ['0 111 211 311 411 31 421 521 62 421 521 62','ψ(ψ_{α}(D^{D^{D}·ψ_{D}(Ω_{Ω_{D}})}))'],
        ['0 111 211 311 411 31 421 521 62 5','ψ(ψ_{α}(D^{D^{D}·ψ_{D}(ψ_{α_{2}}(Ω_{α_{2}+1}·α_{2}))}))'],
        ['0 111 211 311 411 31 421 521 62 52','ψ(ψ_{α}(D^{D^{D}·ψ_{D}(ψ_{α_{2}}(Ω_{α_{2}+1}·α_{2})·D)}))'],
        ['0 111 211 311 411 31 421 521 62 52 63','ψ(ψ_{α}(D^{D^{D}·ψ_{D}(Ω_{ψ_{α_{2}}(Ω_{α_{2}+1}·α_{2})+1})}))'],
        ['0 111 211 311 411 31 421 521 62 52 63 63','ψ(ψ_{α}(D^{D^{D}·ψ_{D}(Ω_{ψ_{α_{2}}(Ω_{α_{2}+1}·α_{2})+1}·2)}))'],
        ['0 111 211 311 411 31 421 521 62 52 631 731 82','ψ(ψ_{α}(D^{D^{D}·ψ_{D}(Ω_{ψ_{α_{2}}(Ω_{α_{2}+1}·α_{2})+D})}))'],
        ['0 111 211 311 411 31 421 521 62 52 631 731 83','ψ(ψ_{α}(D^{D^{D}·ψ_{D}(Ω_{Ω_{ψ_{α_{2}}(Ω_{α_{2}+1}·α_{2})+1}})}))'],
        ['0 111 211 311 411 31 421 521 62 52 631 731 83 7','ψ(ψ_{α}(D^{D^{D}·ψ_{D}(ψ_{α_{2}}(Ω_{α_{2}+1}·α_{2}·2))}))'],
        ['0 111 211 311 411 31 421 521 62 61 2','ψ(ψ_{α}(D^{D^{D}·ψ_{D}(ψ_{α_{2}}(Ω_{α_{2}+1}·α_{2}^{α}))}))'],
        ['0 111 211 311 411 31 421 521 62 62','ψ(ψ_{α}(D^{D^{D}·ψ_{D}(ψ_{α_{2}}(Ω_{α_{2}+1}·α_{2}^{D}))}))'],
        ['0 111 211 311 411 31 421 521 62 62 5','ψ(ψ_{α}(D^{D^{D}·ψ_{D}(ψ_{α_{2}}(Ω_{α_{2}+1}·α_{2}^{α_{2}}))}))'],
        ['0 111 211 311 411 31 421 521 62 73','ψ(ψ_{α}(D^{D^{D}·ψ_{D}(ψ_{α_{2}}(Ω_{α_{2}+1}·ψ_{Ω_{α_{2}+1}}(Ω_{α_{2}+1})))}))'],
        ['0 111 211 311 411 31 421 521 62 731 831 93 8','ψ(ψ_{α}(D^{D^{D}·ψ_{D}(ψ_{α_{2}}(Ω_{α_{2}+1}·ψ_{Ω_{α_{2}+1}}(ψ_{α_{3}}(Ω_{α_{3}+1}·α_{3}))))}))'],
        ['0 111 211 311 411 31 421 521 621','ψ(ψ_{α}(D^{D^{D}·ψ_{D}(ψ_{α_{2}}(Ω_{α_{2}+1}^{2}·ω))}))'],
        ['0 111 211 311 411 31 421 521 621 61 2','ψ(ψ_{α}(D^{D^{D}·ψ_{D}(ψ_{α_{2}}(Ω_{α_{2}+1}^{α}))}))'],
        ['0 111 211 311 411 31 421 521 621 62','ψ(ψ_{α}(D^{D^{D}·ψ_{D}(ψ_{α_{2}}(Ω_{α_{2}+1}^{D}))}))'],
        ['0 111 211 311 411 31 421 521 621 62 5','ψ(ψ_{α}(D^{D^{D}·ψ_{D}(ψ_{α_{2}}(Ω_{α_{2}+1}^{α_{2}}))}))'],
        ['0 111 211 311 411 31 421 521 621 71 2','ψ(ψ_{α}(D^{D^{D}·ψ_{D}(ψ_{α_{2}}(Ω_{α_{2}+1}^{Ω_{α_{2}+1}^{α}}))}))'],
        ['0 111 211 311 411 31 421 521 621 72','ψ(ψ_{α}(D^{D^{D}·ψ_{D}(ψ_{α_{2}}(Ω_{α_{2}+1}^{Ω_{α_{2}+1}^{D}}))}))'],
        ['0 111 211 311 411 31 421 521 621 72 5','ψ(ψ_{α}(D^{D^{D}·ψ_{D}(ψ_{α_{2}}(Ω_{α_{2}+1}^{Ω_{α_{2}+1}^{α_{2}}}))}))'],
        ['0 111 211 311 411 31 421 521 621 72 831 931 (10)31','ψ(ψ_{α}(D^{D^{D}·ψ_{D}(ψ_{α_{2}}(Ω_{α_{2}+1}^{Ω_{α_{2}+1}^{ψ_{Ω_{α_{2}+1}}(ψ_{α_{3}}(Ω_{α_{3}+1}^{2}·ω))}}))}))'],
        ['0 111 211 311 411 31 421 521 621 721','ψ(ψ_{α}(D^{D^{D}·ψ_{D}(ψ_{α_{2}}(Ω_{α_{2}+1}^{Ω_{α_{2}+1}^{Ω_{α_{2}+1}}}·ω))}))']
    ]) {
        assert.equal(checkText(api,m),s,m);
        if(previous) {
            assert.equal(api.compareProjection(previous,s),-1,m);
            assert.equal(oldCompare(oldParse(previous),oldParse(s)),-1,m);
        }
        for(const [fn,mode] of modes)for(const i of [0,1,2,4]) {
            const x=api.fundamental(api.readClosed(s),i,mode);
            assert.deepEqual(api.toColumns(api.print(x)),BM4[fn](api.parseMatrix(m),i),m);
        }
        previous=s;
    }
    // When an Ω argument starts another α enumeration, a projection
    // bound by that enumeration must not reverse the enclosing comparison.
    for(const [left,right] of [
        ['0 111 211 311 411 31 421 521 621 72 831 931 (10)31 931 (10)3 (11)41',
         '0 111 211 311 411 31 421 521 621 72 831 931 (10)31 931 (10)31'],
        ['0 111 211 311 411 31 421 521 621 72 831 931 (10)31 (10)3 (11)41 (12)41',
         '0 111 211 311 411 31 421 521 621 72 831 931 (10)31 (10)31'],
        ['0 111 211 311 411 31 421 521 621 72 831 931 (10)31 (10)31 (10)3 (11)41',
         '0 111 211 311 411 31 421 521 621 72 831 931 (10)31 (10)31 (10)31'],
        ['0 111 211 311 411 31 421 521 621 72 831 931 (10)31 (11) (10)3 (11)41',
         '0 111 211 311 411 31 421 521 621 72 831 931 (10)31 (11) (10)31'],
        ['0 111 211 311 411 31 421 521 621 72 831 931 (10)31 (11)1 (10)3 (11)41',
         '0 111 211 311 411 31 421 521 621 72 831 931 (10)31 (11)1 (10)31'],
        ['0 111 211 311 411 31 421 521 621 72 831 931 (10)31 (11)2 (10)3 (11)41',
         '0 111 211 311 411 31 421 521 621 72 831 931 (10)31 (11)2 (10)31'],
        ['0 111 211 311 411 31 421 521 621 72 831 931 (10)31 (11)3 (10)3 (11)41',
         '0 111 211 311 411 31 421 521 621 72 831 931 (10)31 (11)3 (10)31']
    ]) {
        const a=checkText(api,left),b=checkText(api,right);
        assert.equal(oldCompare(oldParse(a),oldParse(b)),-1,left);
        assert.equal(api.compareProjection(a,b),-1,left);
    }
    const expanding=api.parseMatrix('0 111 211 311 411 31 421 521 621');
    for(let level=2,h=6;level<=9;level++,h+=4) {
        const partial=[...expanding,[h,level]];
        const check=[expanding,partial];
        for(let j=1;j<=3;j++)check.push([...check.at(-1),[h+j,level+1,1]]);
        check.push([...expanding,[h,level,1]]);
        let last;
        for(const columns of check) {
            const m=api.printMatrix(columns),s=checkText(api,m);
            if(last) {
                assert.equal(oldCompare(oldParse(last),oldParse(s)),-1,m);
                assert.equal(api.compareProjection(last,s),-1,m);
            }
            last=s;
        }
        expanding.push([h+1,level],[h+2,level+1,1],[h+3,level+1,1],[h+4,level+1,1]);
    }
    // Folding the stem into a named point must not hide its final Ω.
    for(const [matrix,limit] of [
        ['0 111 211 311 211 31 111','ψ(I_{Ω_{ω}})'],
        ['0 111 211 311 311 211 31 111','ψ(M_{Ω_{ω}})'],
        ['0 111 211 311 31 421 521 621 521 61 111','ψ(ψ_{α}(D^{ψ_{D}(ψ_{α_{2}}(Ω_{α_{2}+1}^{2}·Ω_{ω}))}))'],
        ['0 111 211 311 411 31 421 521 621 521 61 111','ψ(ψ_{α}(D^{D^{D}·ψ_{D}(ψ_{α_{2}}(Ω_{α_{2}+1}^{2}·Ω_{ω}))}))'],
        ['0 111 211 311 311 31 421 521 621 521 61 111','ψ(ψ_{α}(D^{D·ψ_{D}(ψ_{α_{2}}(Ω_{α_{2}+1}^{2}·Ω_{ω}))}))'],
        ['0 111 211 311 311 211 31 421 521 621 521 61 111','ψ(ψ_{α}(D^{D}·ψ_{D}(ψ_{α_{2}}(Ω_{α_{2}+1}^{2}·Ω_{ω}))))'],
        ['0 111 211 311 41 521 621 721 621 71 111','ψ(ψ_{α}(D^{D^{ψ_{D}(ψ_{α_{2}}(Ω_{α_{2}+1}^{2}·Ω_{ω}))}}))']
    ]) {
        assert.equal(checkText(api,matrix),limit);
        const parent=api.readClosed(limit);
        for(const n of [0,1,2,3]) {
            const child=api.fundamental(parent,n);
            const expected=limit.replace('Ω_{ω}',n?'Ω_{'+(n+1)+'}':'Ω');
            assert.equal(api.print(child),expected,matrix);
            assert.deepEqual(api.toColumns(expected),BM4.FS(api.parseMatrix(matrix),n));
        }
    }
    // One complete pair raises the finite exponent. A lone first
    // column of the pair contributes one more ω in the right factor.
    for(const p of [2,3,5])for(const q of [1,2,4]) {
        const right=q===1?'ω':'ω^{'+q+'}';
        const outer='0 111'+' 211 311'.repeat(p-1)+' 211'.repeat(q-1);
        const inner='0 111 211 311 31 421'+' 521 621'.repeat(p-1)+' 521'.repeat(q-1);
        const body='Ω_{α_{2}+1}^{'+p+'}·'+right;
        const expected='ψ(ψ_{α}(D^{ψ_{D}(ψ_{α_{2}}('+body+'))}))';
        assert.equal(api.toBMS('ψ(ψ_{α}(D^{'+p+'}·'+right+'))'),outer);
        assert.equal(checkText(api,inner),expected,inner);
        if(p===2)assert.equal(api.toBMS('ψ(ψ_{α}(D^{ψ_{D}(I_{α+'+right+'})}))'),inner);
        if(q>1 || p>2) {
            for(const m of [outer,inner]) {
                const lower=m.slice(0,m.lastIndexOf(' '));
                assert.equal(api.toBMS(api.fundamental(api.fromBMS(m),0)),lower,m);
            }
        }
    }
    // Unfold these three limits independently of the inverse converter.
    for(const [m,start,repeat,seed,step] of [
        ['0 111 211 311 411 31 421 521 61 2','0 111 211 311 411 31 421 521 61',' 111 211 311 411 31 421 521 61',
            'Ω_{α+Ω}',x=>'Ω_{α+ψ_{α}(D^{D^{D}·ψ_{D}('+x+')})}'],
        ['0 111 211 311 411 31 421 521 62 5','0 111 211 311 411 31 421 521 62',' 421 521 62',
            'Ω_{D}',x=>'Ω_{'+x+'}'],
        ['0 111 211 311 411 31 421 521 62 52 631 731 83 7','0 111 211 311 411 31 421 521 62 52 631 731 83',' 631 731 83',
            'Ω_{Ω_{ψ_{α_{2}}(Ω_{α_{2}+1}·α_{2})+1}}',x=>'Ω_{'+x+'}']
    ]) {
        const term=api.fromBMS(m);
        let index=seed;
        for(let n=0;n<=3;n++) {
            const child=api.fundamental(term,n);
            const s='ψ(ψ_{α}(D^{D^{D}·ψ_{D}('+index+')}))';
            assert.equal(api.print(child),s,m);
            assert.equal(api.toBMS(s),start+repeat.repeat(n),m);
            assert.deepEqual(api.toColumns(s),BM4.FS(api.parseMatrix(m),n),m);
            index=step(index);
        }
    }
    assert.equal(checkText(api,'0 111 22 111 2 311 42'),'ψ(ψ_{α}(ψ_{Ω_{α+2}}(Ω_{α+2}))+ψ_{α}(D·ω+ψ(ψ_{α}(ψ_{Ω_{α+2}}(Ω_{α+2})))))');
    const chain=['',' 2',' 211',' 211 311',' 211 321',' 221',' 3',' 33',' 331']
        .map(t=>checkText(api,'0 111 221'+t));
    for(let i=1;i<chain.length;i++) {
        const a=chain[i-1],b=chain[i];
        assert.equal(api.compare(a,b),-1,a+' < '+b);
        assert.equal(api.compareProjection(a,b),-1,a+' < '+b);
        assert.equal(api.compareProjection(b,a),1);
    }
    assert.equal(api.compareProjection('ψ(ψ_α(Ω_{α+2}·D·ω))','ψ(ψ_α(Ω_{α+2}²·ω))'),-1);
    assert.equal(api.compareProjection('ψ(ψ_α(Ω_{α+2}·ω))','ψ(ψ_α(ψ_{α₂}(Ω_{α₂+1}+1)))'),0);
    assert.equal(api.compareProjection('ψ(ψ_α(Ω_{α+2}·ω))','ψ(ψ_α(Ω_{α+ω}))'),-1);
    assert.equal(api.compareProjection('ψ(ψ_α(Ω_{α+2}·2))','ψ(ψ_α(Ω_{α+3}))'),0);
    assert.equal(api.compareProjection('ψ(ψ_α(ψ_{α₂}(Ω_{α₂+1})·2))','ψ(ψ_α(Ω_{α+3}))'),0);
    for(const k of [1,2,3,8,23])for(const n of [1,2,3,5,13]) {
        const m='0 111'+' 221'.repeat(k)+' 211'.repeat(n-1);
        const arg='Ω_{α₂+1}·'+k+'+'+n;
        const val='Ω_{α+'+(k+1)+'}·ω^{'+n+'}';
        const inner='ψ_{α₂}(Ω_{α₂+1}·'+k+')·ω^{'+n+'}';
        for(const v of ['ψ_{α₂}('+arg+')',val,inner])
            assert.equal(api.toBMS('ψ(ψ_α('+v+'))'),m,v);
    }
    const diag=api.fromBMS('0 111 222'),indexLimit=api.fromBMS('0 111 221 3');
    for(let n=1;n<=16;n++) {
        const head='Ω_{α_{'+(n+1)+'}+1}';
        const body=n===1 ? 'Ω_{α+2}·ω' : head+'+ψ_{α_{2}}('+head+')·ω';
        assert.equal(api.print(api.fundamental(diag,n)),'ψ(ψ_{α}('+body+'))');
        assert.equal(api.print(api.fundamental(indexLimit,n)),'ψ(ψ_{α}(Ω_{α+'+(n+2)+'}·ω))');
    }
    for(const [tail,inner,point] of [
        ['211','D·ω','Ω_{ω}'],
        ['211 311','D·ω^{2}','Ω_{ω^{2}}'],
        ['211 311 411','D^{2}·ω','I_{ω}'],
        ['211 311 411 511','D^{D^{D}}·ω'],
        ['211 311 411 511 611','D^{D^{D^{D}}}·ω']
    ]) {
        const direct='0 111 221 '+tail;
        const spell=u=>'ψ(ψ_{α}(Ω_{α+2}'+(point && u!==inner || tail==='211' ? '·ω' : '')+'+'+u+'))';
        const written='ψ_{α}('+inner+')';
        const m=point ? ['0 111 221 21 111',...tail.split(' ').slice(0,-1)].join(' ') : direct;
        const innerPath=tail==='211' ? '0 111 221 21 321' : direct;
        assert.equal(api.toBMS(spell(inner)),innerPath);
        assert.equal(api.compareProjection(spell(inner),api.toProjection(innerPath)),0);
        if(point) {
            assert.equal(api.toProjection(m),spell(point));
            assert.equal(api.toBMS(spell(point)),m);
            assert.equal(api.compareProjection(spell(point),spell(inner)),-1);
        }
        assert.equal(api.toBMS(spell(written)),m);
        assert.equal(api.compareProjection(spell(written),api.toProjection(m)),0);
        const a=api.readClosed(spell(written)),b=api.fromBMS(m);
        assert.equal(api.compare(a,b),0);
        for(const [fn,mode] of modes)for(const i of [0,1,2]) {
            const step=api.fundamental(a,i,mode);
            assert.equal(api.compare(step,api.fundamental(b,i,mode)),0);
            assert.deepEqual(api.toColumns(step),BM4[fn](api.parseMatrix(m),i));
        }
    }
    const alternating='ψ_{Ω_{α_{2}+1}}(Ω_{α_{2}+1}+ψ_{α_{2}}(Ω_{α_{2}+1}·ω+ψ_{α_{3}}(Ω_{α_{3}+1}+ψ_{Ω_{α_{2}+2}}(Ω_{α_{2}+2}+ψ_{α_{3}}(Ω_{α_{3}+1}·ω+ψ_{α_{4}}(Ω_{α_{4}+1}))))))';
    for(const [path,body] of [
        ['22 3 41 52 5 4','ψ_{Ω_{α+2}}(Ω_{α+2}·ω^{ψ(ψ_{Ω_{2}}(ψ_{Ω_{3}}(0)+1)+1)})'],
        ['221 321 32 411 52 631 741','ψ_{α_{2}}(Ω_{α_{2}+1}·ω^{Ω_{α_{2}+1}+ψ_{Ω_{α_{2}+1}}(Ω_{α_{2}+1}+ψ_{α}(ψ_{Ω_{α+2}}(Ω_{α+2}·ω^{ψ_{α_{2}}(Ω_{α_{2}+1}·ω+ψ_{α_{3}}(Ω_{α_{3}+1}))})))}+1)'],
        ['221 32 431 541 64 751 861','ψ_{α_{2}}(Ω_{α_{2}+1}·ω^{'+alternating+'}+1)'],
        ['221 321 42 531 641 74 851 961','ψ_{α_{2}}(Ω_{α_{2}+1}·ω^{Ω_{α_{2}+1}·ω^{'+alternating+'}}+1)'],
        ['221 321 42 531 641 74 851 961 411 52','ψ_{α_{2}}(Ω_{α_{2}+1}·ω^{Ω_{α_{2}+1}·ω^{'+alternating+'+D·ω^{ψ_{Ω_{α+2}}(Ω_{α+2})}}}+1)'],
        ['22 32','ψ_{Ω_{α+2}}(Ω_{α+2}·ω^{Ω_{α+2}}+1)'],
        ['22 32 32','ψ_{Ω_{α+2}}(Ω_{α+2}·ω^{Ω_{α+2}·2}+1)'],
        ['22 33 211 311','ψ_{Ω_{α+2}}(Ω_{α+2}·ω^{ψ_{Ω_{α+3}}(Ω_{α+3})}+ω^{D}+1)'],
        ['22 211 31 31 111','ψ_{Ω_{α+2}}(Ω_{α+2}+ω^{Ω_{ω}·2})'],
        ['22 3 41 52 5','ψ_{Ω_{α+2}}(Ω_{α+2}·ω^{ψ(ψ_{Ω_{2}}(ψ_{Ω_{3}}(0)+1))})'],
        ['221 311 421 5','ψ_{α_{2}}(Ω_{α_{2}+1}·ω^{D·ω^{ψ_{α_{2}}(Ω_{α_{2}+1}+1)}}+1)']
    ]) {
        const m='0 111 '+path,prior=insideAlpha(body),now=checkText(api,m);
        assert.equal(api.toBMS(prior),m);
        assert.equal(api.compareProjection(prior,now),0);
        assert.equal(oldCompare(oldParse(prior),oldParse(now)),0,m);
    }
    checkText(api,'0 111 221 11 2 311 421');
    for(const [path,argument] of [
        ['22 211','α_{2}+ψ_{α_{2}}(α_{2})·ω'],
        ['22 211 311','α_{2}+ψ_{α_{2}}(α_{2})·D·ω'],
        ['22 311','ψ_{α_{2}}(α_{2}·D)·ω'],
        ['22 211 32 311','α_{2}+ψ_{α_{2}}(α_{2})^{D}·ω'],
        ['211 311 3','D^{ω}'],
        ['211 311 3 211','D^{ω}·ω'],
        ['22 32','ψ_{Ω_{α+2}}(Ω_{α+2}^{2}+1)'],
        ['22 32 32','ψ_{Ω_{α+2}}(Ω_{α+2}^{3}+1)'],
        ['22 311 22','ψ_{Ω_{α+2}}(Ω_{α+2}·D+Ω_{α+2}+1)'],
        ['22 211 31 31 111','ψ_{Ω_{α+2}}(Ω_{α+2}+Ω_{ω}^{2})'],
        ['22 211 31 41 111','ψ_{Ω_{α+2}}(Ω_{α+2}+ψ_{Ω_{2}}(Ω_{ω}))'],
        ['22 31 42 31 42','ψ_{Ω_{α+2}}(Ω_{α+2}·ψ_{Ω_{2}}(Ω_{2})^{2})'],
        ['22 31 42 42','ψ_{Ω_{α+2}}(Ω_{α+2}·ψ_{Ω_{2}}(Ω_{2}·2))'],
        ['22 33 211 311','ψ_{Ω_{α+2}}(Ω_{α+2}·ψ_{Ω_{α+3}}(Ω_{α+3})+D+1)'],
        ['221 33 33','ψ_{α_{2}}(Ω_{α_{2}+1}·ψ_{Ω_{α_{2}+2}}(Ω_{α_{2}+2})^{2})'],
        ['221 311 421 5','ψ_{α_{2}}(Ω_{α_{2}+1}·D^{ψ_{α_{2}}(Ω_{α_{2}+1})^{ω}}+1)'],
        ['221 32 3 22','ψ_{α_{2}}(Ω_{α_{2}+1}·ψ_{Ω_{α_{2}+1}}(Ω_{α_{2}+1}+1)+ψ_{Ω_{α_{2}+1}}(Ω_{α_{2}+1})+1)'],
        ['221 32 4 22','ψ_{α_{2}}(Ω_{α_{2}+1}·ψ_{Ω_{α_{2}+1}}(Ω_{α_{2}+1})^{ω}+ψ_{Ω_{α_{2}+1}}(Ω_{α_{2}+1})+1)'],
        ['221','Ω_{α+2}·ω'],
        ['221 32','I_{α+1}'],
        ['221 32 211','ψ_{α_{2}}(Ω_{α_{2}+1}·α_{2})·ω'],
        ['221 321 221 32','I_{α+2}'],
        ['221 33','α_{3}'],
        ['221 33 211','α_{3}+ψ_{α_{2}}(α_{3})·ω'],
        ['221 3','Ω_{α+ω}'],
        ['221 3 3','Ω_{α+ω^{2}}'],
        ['221 211','Ω_{α+2}·ω^{2}'],
        ['221 211 211','Ω_{α+2}·ω^{3}'],
        ['221 211 311','Ω_{α+2}·D·ω'],
        ['221 211 311 411 511','Ω_{α+2}·D^{D^{D^{D}}}·ω'],
        ['221 211 321','Ω_{α+2}^{2}·ω'],
        ['221 211 321 211 321','Ω_{α+2}^{3}·ω'],
        ['221 211 321 311','Ω_{α+2}^{D}·ω'],
        ['221 221','Ω_{α+3}·ω'],
        ['221 221 211','Ω_{α+3}·ω^{2}'],
        ['221 311','Ω_{D}·ω'],
        ['221 321','I_{α+1}·ω'],
        ['221 321 211','I_{α+1}·ω^{2}'],
        ['221 321 221 321','I_{α+2}·ω'],
        ['221 321 421','M_{α+1}·ω'],
        ['222 311 3','α_{ω}·D·ω'],
        ['222 211 321 311','α_{ω}+ψ_{α_{2}}(α_{ω}+Ω_{α+2}·D)·ω']
    ]) {
        const m='0 111 '+path,s='ψ(ψ_{α}('+argument+'))';
        assert.equal(checkText(api,m),s,m);
        assert.equal(api.toBMS(s),m);
    }
    for(const [path,argument] of [
        ['22 331 44 211 311','ψ_{α_{2}}(α_{4})·D·ω'],
        ['22 22 211 32 311','ψ_{α_{2}}(α_{2}·2)·ψ_{α_{2}}(α_{2})^{D}·ω'],
        ['221 331 211 311','ψ_{α_{2}}(Ω_{α_{2}+2})·D·ω'],
        ['221 211 32 43 511','Ω_{α+2}+ψ_{Ω_{α+2}}(Ω_{α+3}·D)·ω'],
        ['221 211 32 431 511','Ω_{α+2}+ψ_{Ω_{α+2}}(Ω_{α+ω}·D)·ω'],
        ['221 211 32 311 411','Ω_{α+2}+ψ_{α_{2}}(α_{2})·D·ω'],
        ['221 321 221 311 421 521','Ω_{I_{α+1}·2}·ω'],
        ['221 331 431','ψ_{α_{2}}(Ω_{α_{3}+1}^{2})·ω'],
        ['222 211 321 311','α_{ω}+ψ_{α}(Ω_{α+2}+D)·ω'],
        ['222 321 321','α_{ω}·Ω_{α+2}^{2}'],
        ['222 321 321','ψ_{α_{2}}(α_{ω}·Ω_{α+2}^{2})·ω'],
        ['222 322 421 322 421','ψ_{α_{2}}(ψ_{β}(α_{β+1}·Ω_{β+1}^{2}))·ω']
    ]) {
        const m='0 111 '+path,s='ψ(ψ_{α}('+argument+'))';
        checkText(api,m);
        assert.equal(api.toBMS(s),m);
    }
    for(const [start,head] of [['221','Ω_{α+2}'],['222','α_{ω}'],['222 322','α_{ω^{2}}']])
    for(const n of [1,2,3,8,20]) {
        const m='0 111 '+start+' 22'+' 32'.repeat(n)+' 311 421';
        const s='ψ(ψ_{α}('+head+'+ψ_{α_{2}}(α_{2}·'+(n+1)+')·ψ_{α}(Ω_{α+2})·ω))';
        checkText(api,m);
        assert.equal(api.toBMS(s),m);
        assert.equal(api.toBMS('ψ(ψ_α('+head+'+ψ_{Ω_{α+2}}(Ω_{α+2})^{'+(n+1)+'}·ψ_α(Ω_{α+2})))'),m);
    }
    for(const [suffix,exponent] of [['41','Ω'],['411 521','ψ_{α}(Ω_{α+2})'],['411 411','Ω_{ω}^{2}']]) {
        const m='0 111 221 22 32 '+suffix+' 311 421';
        const s='ψ(ψ_{α}(Ω_{α+2}+ψ_{α_{2}}(α_{2}·'+exponent+')·ψ_{α}(Ω_{α+2})·ω))';
        checkText(api,m);
        assert.equal(api.toBMS(s),m);
    }
    const nestedReturn='0 111 22 331 31 421 53 621';
    checkText(api,nestedReturn);
    const returnedText='ψ(ψ_{α}(ψ_{Ω_{α+2}}(Ω_{α+ω}+ψ_{Ω_{α+3}}(Ω_{α+ω}+ψ_{Ω_{2}}(ψ_{α}(ψ_{Ω_{α+2}}(Ω_{α+2}·Ω_{ω})))))))';
    assert.equal(api.toBMS(returnedText),nestedReturn);
    assert.equal(api.toBMS(returnedText.replace('Ω_{α+2}·Ω_{ω}','Ω_{α+2}·D')),nestedReturn);
    for(const m of ['0 111 221 3 22 331','0 111 221 211 311 211','0 111 222 311 411 311'])
        assert.equal(api.toBMS(api.toProjection(m)),m);
    assert.equal(api.toBMS('ψ(ψ_α(ψ_{Ω_{α+2}}(Ω_{α+2}·D)))'),'0 111 22 311');
    assert.equal(api.toBMS('ψ(ψ_α(ψ_{Ω_{α+2}}(Ω_{α+2}+α)))'),'0 111 22 211 311');
    assert.equal(api.toProjection('0 111 211'),'ψ(Ω_{ω^{2}})');
    assert.equal(api.toProjection('0 111 211 311'),'ψ(I_{ω})');
    const raisedSquare='0 111 222 311 211 322 411';
    assert.equal(checkText(api,raisedSquare),insideAlpha('α_{ω}·D+ψ_{α_{2}}(α_{ω}·D+ψ_{α_{2}}(α_{ω}·D))·ω'));
    assert.equal(api.toBMS('ψ(ψ_{α}(α_{ω}·Ω_{ω})^{2})'),raisedSquare);
    for(const [suffix,index] of [['33','3'],['331','ω']]) {
        const m='0 111 221 111 22 '+suffix+' 411';
        const text='ψ(ψ_{α}(Ω_{α+2}·ω)+ψ_{α}(ψ_{Ω_{α+2}}(Ω_{α+'+index+'}·Ω_{ω})))';
        const lifted='0 111 221 111 22 '+suffix+' 41 111';
        assert.equal(api.toProjection(lifted),text);
        assert.equal(api.toBMS(text),lifted);
        assert.equal(api.toBMS(text.replace('·Ω_{ω}','·D')),m);
        assert.equal(api.compareProjection(text,checkText(api,m)),-1);
    }
    for(const [s,text] of named) {
        const a=api.parseMatrix(s),x=api.fromBMS(s),m=api.printMatrix(a,'matrix');
        assert.equal(api.toBMS(text),s);
        assert.equal(api.toBMS(x,'matrix'),m);
        assert.deepEqual(api.toColumns(text),a);
        assert.deepEqual(api.reconstruct(x),a);
        assert.deepEqual(api.translate(m,'bms'),api.translate(text,'projection'));
        assert.equal(api.toProjection(JSON.stringify(a)),api.print(x));
        assert.equal(api.toBMS(api.toProjection(a)),s);
        assert.equal(api.isLimit(x),BM4.is_limit(a));
    }
    assert.throws(()=>api.toBMS('ψ_{(2,1)}(0)'));
    assert.throws(()=>api.toProjection('0 1111 1'),/第四行/);
    assert.throws(()=>api.toProjection('0 2'),/父列/);
    assert.throws(()=>api.toProjection('0 0 1'),/不标准/);
    assert.throws(()=>api.translate('ψ(Ω)','typo'),/方向/);
    assert.throws(()=>api.toColumns('ψ(Ω+100000000000000000000)'),/数组长度/);
    assert.throws(()=>api.toColumns('ψ(Ω)·3000000000'),/数组长度/);
    assert.throws(()=>api.toColumns('ω^{1000000}·100000'),/数组长度/);
    assert.equal(api.toBMS('ψ(0+0)'),'0');
    assert.equal(api.toProjection('0 111 211 31 211 31 2'),'ψ(ψ_{α}(D·α^{2}))');
    for(const [top,family] of [['ψ(OFP)','Ω'],['ψ(ψ_I(I²))','OFP']]){
        let index='Ω';
        for(let n=0;n<=12;n++){
            index=family+'_{'+index+'}';
            const term=api.fundamental(api.readClosed(top),n);
            assert.equal(api.print(term),oldPrint(oldParse('ψ('+index+')')));
            assert.doesNotMatch(api.print(term),/OFP/);
            assert.equal(api.compare(api.readClosed(api.print(term)),term),0);
        }
    }
    for (const [next, previous] of [['2','OFP'],['3','OFP_{2}'],['ω+1','OFP_{ω}'],['Ω+1','OFP_{Ω}']]) {
        const top=api.readClosed('ψ(OFP_{'+next+'})'),a=api.toColumns(top);
        let index='Ω_{'+previous+'+1}';
        for(let i=0;i<=12;i++) {
            index='Ω_{'+index+'}';
            const term=api.fundamental(top,i),text='ψ('+index+')';
            assert.equal(api.print(term),oldPrint(oldParse(text)));
            assert.doesNotMatch(api.print(term),/OFP/);
            assert.deepEqual(api.toColumns(text),BM4.FS(a,i));
        }
    }
    for(const start of ['ω·2','Ω','Ω_ω','Ω_{Ω}','Ω_{Ω+1}']) {
        let index=start+'+1';
        for(let i=0;i<=6;i++) {
            index='Ω_{'+index+'}';
            const s='ψ('+index+')';
            assert.equal(api.compare(api.fromBMS(api.toBMS(s)),api.readClosed(s)),0);
        }
    }
    const nested='ψ(M_{M_{Ω_{M_{ω·2}+1}}}+ψ_{Ω_{M_{ω·2}+2}}(M_{Ω_{M_{ω·2}+ω}}))';
    assert.equal(api.toProjection(api.toBMS(nested)),nested);
    assert.equal(api.toProjection(api.toBMS('ψ(Ω_Ω·3)')),'ψ(Ω_{Ω}·3)');
    const tall=api.fundamental(api.fromBMS('0 1111'),16);
    assert.equal(api.compare(tall,api.fromBMS(api.toBMS(tall))),0);
}

// Traverse all standard prefixes in the order of the three rows. Search
// the current ancestor chains, so almost all proposed children are legal.
function* all(length,tree=[]) {
    yield tree;
    const i=tree.length;
    if(i===length)return;
    for(let p=-1;p<i;) {
        const depth=p<0 ? 0 : tree[p].level[0]+1;
        const chain=[];
        for(let q=p;q>=0;q=tree[q].q)chain.push(q);
        chain.push(-1);
        for(const q of chain.reverse()) {
            const height=q<0 ? 0 : tree[q].level[1]+1;
            const path=[];
            for(let r=q;r>=0;r=tree[r].r)path.push(r);
            path.push(-1);
            for(const r of path.reverse()) {
                const family=r<0 ? 0 : tree[r].level[2]+1;
                const next=[...tree,{p,q,r,level:[depth,height,family]}];
                const traced=B.check(next),fast=B.recognize(next);
                assert.equal(fast.ok,traced.ok);
                if(traced.ok)yield* all(length,next);
                else {
                    assert.equal(fast.column,traced.column);
                    assert.deepEqual(fast.bound,traced.bound);
                }
            }
        }
        if(!i)break;
        let next=i-1;
        while(next>p && tree[next].p!==p)next=tree[next].p;
        if(next<=p)break;
        p=next;
    }
}

const b=s=>B.decode(Q.parseMatrix(s));
function* samples(n) {
    let seed=9793;
    const random=m=>{
        seed=Math.imul(seed,1664525)+1013904223|0;
        return Math.floor((seed>>>0)/4294967296*m);
    };
    const roots=['0 111 22','0 111 222','0 111 221','0 111 211 31 2','0 111 211 311',
        '0 111 211 311 311','0 111 211 311 411','0 111 222 333','0 111 211 311 411 511',
        '0 111 211 311 311 211 31 2','0 111 222 32','0 111 221 33','0 111 221 331'];
    for(let i=0;i<n;i++) {
        let t=b(roots[random(roots.length)]);
        for(let k=1+random(12);k && t.length;k--){
            const j=random(5);
            t=B.FS(t,t.length>50 || !B.isLimit(t) ? 0 : j);
        }
        yield t;
    }
}

function verify(trees,ordered,kind) {
    let count=0,steps=0,previous,previousBMS,previousValue;
    const time=Date.now();
    for(const t of trees) {
        const a=t===null ? Q.parseMatrix('0 1111') : Q.parseMatrix(B.encode(t));
        const x=t===null ? Q.fromBMS(a) : Q.evaluate(t);
        try {
            assert.equal(Q.printMatrix(columnsOf(x)),Q.printMatrix(a));
            if(ordered && previous) {
                assert.equal(Q.compare(previous,x),-1);
                assert.equal(Q.compare(x,previous),1);
                assert.ok(BM4.compare(previousBMS,a)<0);
            }
            previous=x;
            previousBMS=a;
            if(kind==='normal') {
                const v=parameters(x);
                if(ordered && previousValue)assert.equal(P.compare(previousValue,v),-1);
                previousValue=v;
                const decoded=B.decode(a);
                for(const i of [0,1,2]) {
                    const want=Q.evaluate(B.FS(decoded,i));
                    const got=Q.fundamental(x,i);
                    assert.equal(Q.compare(got,want),0);
                    steps++;
                }
            } else {
                assert.equal(Q.compare(parseLiteral(literal(x)),x),0);
                const s=Q.print(x);
                checkPowers(s);
                const v=readValue(s);
                assert.equal(P.compare(v,parameters(x)),0,s);
                if(ordered && previousValue)assert.equal(P.compare(previousValue,v),-1,s);
                previousValue=v;
                assert.doesNotMatch(s,/ψ_\{\(\d+,|[εϵζφϕΦΓ]|\.{3}|…/);
                assert.equal(Q.compare(Q.readClosed(s),x),0);
                assert.equal(Q.isLimit(x),BM4.is_limit(a));
                for(const [fn,variant] of modes) {
                    let last;
                    for(const i of [0,1,2,4]) {
                        const want=BM4[fn](a,i),got=Q.fundamental(x,i,variant);
                        assert.equal(Q.printMatrix(columnsOf(got)),Q.printMatrix(want),variant+'['+i+']');
                        if(a.length)assert.equal(Q.compare(got,x),-1);
                        if(last)assert.equal(Q.compare(last,got),Q.isLimit(x) ? -1 : 0);
                        last=got;
                        steps++;
                    }
                }
            }
        } catch(error) {
            console.error('BMS',Q.printMatrix(a),'projection',Q.print(x),'index',count);
            throw error;
        }
        count++;
    }
    console.log({kind,count,steps,ms:Date.now()-time});
    return count;
}

// Independent historical translation. Never imported by either runtime.
// At a root the first branch above ordinary indices has both parents on
// the immediately preceding marker. A following root starts a fresh scope.
function closedTerm(nodes,begin,end) {
    const high=end-begin>=3 && nodes[begin+1].level[2]===1 && nodes[begin+2].q===begin+1;
    const fn=high?forward:lowForward;
    if(!begin) return fn(end===nodes.length?nodes:nodes.slice(0,end));
    const local=[];
    for(let i=begin;i<end;i++){
        const {p,q,r,level}=nodes[i];
        local.push({p:p<0?-1:p-begin,q:q<0?-1:q-begin,r:r<0?-1:r-begin,level});
    }
    return fn(local);
}

function oldValue(tree) {
    if(!tree.length)return O.zero;
    const terms=[];
    for(let i=0;i<tree.length;){
        let end=i+1;
        while(end<tree.length && tree[end].p!==-1)end++;
        const value=closedTerm(tree,i,end);
        const last=terms.at(-1);
        if(last&&O.compare(O.unit(last),value)<0)
            throw new RangeError('从第 '+(i+1)+' 列开始的加项会吸收前一项，无法保留完整矩阵');
        if(last&&O.same(O.unit(last),value))terms[terms.length-1]=O.multiple(value,O.coefficient(last)+1n);
        else terms.push(value);
        i=end;
    }
    return O.join(terms);
}

function historical(limit,spellings) {
    let count=0,previous,shorter,inversions=0,ties=0,first,renamed=0,previousValue;
    const start=Date.now();
    for(const tree of all(limit)) {
        const term=oldValue(tree);
        if(previous) {
            const direction=oldCompare(previous.term,term);
            if(!direction)ties++;
            if(direction>0) {
                inversions++;
                const pair=[previous.tree,tree].map(t=>Q.printMatrix(B.encode(t)));
                first??=pair;
                const [a,b]=pair.map(m=>checkText(bundled,m));
                assert.equal(bundled.compareProjection(a,b),-1,pair.join(' < '));
            }
        }
        previous={tree,term};
        if(tree.length<8) {
            if(shorter)assert.equal(oldCompare(shorter,term),-1);
            shorter=term;
        }
        if(spellings) {
            const x=Q.evaluate(tree),s=oldPrint(term);
            const current=Q.print(x);
            if(current!==s)renamed++;
            assert.equal(Q.compare(Q.readClosed(current),x),0,current);
            const v=readValue(current);
            if(previousValue)assert.equal(P.compare(previousValue,v),-1,current);
            previousValue=v;
        }
        count++;
    }
    console.log({count,inversions,ties,first,spellings,renamed,ms:Date.now()-start});
    if(limit===8) {
        assert.equal(inversions,27);
        assert.deepEqual(first,[child,parent]);
    }
    return count;
}

const limit=Number(process.argv[2]??5);
if(!Number.isSafeInteger(limit) || limit<0)throw new Error('请输入非负整数作为枚举列数');
const mode=process.argv[3]??'full';
if(!['full','normal','legacy','spellings','printed'].includes(mode))
    throw new Error('请选择 full、normal、legacy、spellings 或 printed');
const count=mode==='printed' ?
    await verifyPrinted((function*(){for(const t of all(limit))yield B.encode(t);})(),process.argv[4]??'lean') :
    mode==='legacy' || mode==='spellings'
    ? historical(limit,mode==='spellings') : verify(all(limit),true,mode);
if(limit===7)assert.equal(count,172489);
if(limit===8)assert.equal(count,2441190);
if(mode==='full') {
    // The first diagonal whose auxiliary weight exceeds 2^53−1.
    const n=378077,l=BigInt(n);
    const end=B.diagonal(n-1).at(-1);
    assert.equal(end.weight,l*(l+1n)*(l+2n)/6n);
    assert.equal(bundled.toProjection(Array(n).fill([])),String(n));
    const columns=bundled.toColumns(String(n));
    assert.equal(columns.length,n);
    assert.ok(columns.every(c=>c.length===0));
    verify([null,...[parent,child,early,early+' 4',beforeM].map(b)],false,'edge');
    const data=await readFile(here('../tests/standard.bms'),'utf8');
    const samplesFromBMS=data.trim().split(/\r?\n/)
        .map(s=>B.decode(Array.from(s.matchAll(/(\d+),(\d+),(\d+)/g),m=>m.slice(1).map(Number))))
        .filter(t=>B.check(t).ok);
    verify(samplesFromBMS,false,'historical BMS only');
    verify(samples(4000),false,'descendants');
}
