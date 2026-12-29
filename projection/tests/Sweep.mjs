// Stress the import. Bounds here describe the sample, not the notation.
import {readFile} from 'node:fs/promises';
import assert from 'node:assert/strict';
const path=new URL('../Projection.import.js',import.meta.url);
let notation;
new Function('register_notation',await readFile(path,'utf8'))(n=>notation=n);
const {compare,is_limit,display:{plain}}=notation;
const [trials=9700,depth=38,width=6,seed=9783425,levels=10,chars=320]=process.argv.slice(2).map(Number);
let state=seed;
const random=n=>Math.floor((state=(Math.imul(state,1664525)+1013904223)>>>0)/4294967296*n);
for (const mode of ['FS','FS_alter','FS_short']) {
    let steps=0;
    const start=state;
    for (let t=0;t<trials;t++) {
        let [x,low]=notation.init();
        const path=[];
        for (let i=0;i<depth && is_limit(x);i++) {
            const aim=i===0 ? 1+random(levels) : i===1 ? random(8) : i<5 ? random(width) : random(3);
            let last,lower=low;
            for (let n=0;;n++) {
                if (n>=Math.max(15,aim+1))
                    assert.fail(mode+' ['+path+'] did not cross '+plain(low)+' under '+plain(x)+' in '+n+' steps');
                const y=notation[mode](x,n);
                steps++;
                if (compare(y,x)>=0 || (last && compare(last,y)>=0))
                    assert.fail(mode+' ['+path+']['+n+'] '+[last,y,x].map(z=>z&&plain(z)).join(' < '));
                last=y;
                if (compare(y,low)<=0) continue;
                if (n>=aim) {
                    low=lower;
                    x=y;
                    path.push(n);
                    break;
                }
                lower=y;
            }
            if (plain(x).length>chars) break;
        }
    }
    console.log({mode,start,trials,steps});
}

// A second sample deliberately follows the first visible item deeper
// into a branch. Keep one quarter of the paths in a single mode.
if (!process.argv[2] || process.argv[8]) {
    const count=Number(process.argv[8] ?? 12000);
    const modes=['FS','FS_alter','FS_short'];
    let steps=0,probes=0,deep=0;
    state=9735612;
    for (let t=0;t<count;t++) {
        let [x,low]=notation.init();
        const path=[];
        const fixed=random(4)===3,first=random(3);
        for (let d=0;d<64 && is_limit(x);d++) {
            const variant=fixed ? first : random(3);
            let skip=d===0 ? 1+random(t%20===0 ? 16 : 6) : d===1 ? 1+random(5) :
                d<8 ? random(3) : d<18 ? random(2) : Number(random(10)===0);
            let child,lower=low,index;
            function check(mode,n,last) {
                const y=notation[mode](x,n);
                if (compare(y,x)>=0 || (last && compare(last,y)>=0))
                    assert.fail(mode+' #'+t+' '+JSON.stringify(path)+' ['+n+'] '+
                        [last,y,x].map(z=>z&&plain(z)).join(' < '));
                return y;
            }
            let last;
            for (let n=0;;n++) {
                if (n>30) assert.fail('#'+t+' '+JSON.stringify(path)+' '+modes[variant]+
                    ' did not cross '+plain(low)+' under '+plain(x)+' in '+n+' steps');
                last=check(modes[variant],n,last);
                steps++;
                if (compare(last,low)<=0) continue;
                if (skip===0 || (d===0 && n>=skip)) {
                    child=last;
                    index=n;
                    break;
                }
                lower=last;
                if (d>0) skip--;
            }
            if (d%7===3) {
                for (const mode of modes) {
                    let prev;
                    for (let j=0;j<3;j++) {
                        prev=check(mode,j,prev);
                        probes++;
                    }
                }
            }
            path.push([variant,index]);
            x=child;
            low=lower;
            if (d===40) deep++;
            if (plain(x).length>480) break;
        }
    }
    console.log({mixedSample:count,steps,probes,deep});
}
