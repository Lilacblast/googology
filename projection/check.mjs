import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import {fileURLToPath} from 'node:url';
import {build} from 'esbuild';
import {hostFile,hostRequire as require} from './tests/host-path.mjs';

const here=s=>fileURLToPath(new URL(s,import.meta.url));
let katex;
try {katex=require('katex');} catch {katex=require('./node_modules/.ignored/katex');}
import {host,id,file_name} from './tests/Host.mjs';
import {arithmeticCode} from './tests/ArithmeticHost.mjs';
import {version} from './src/Version.mjs';

await verify(await readFile(here(file_name),'utf8'),true);
await verify(arithmeticCode,false);

async function verify(code,standard) {
    const load=enabled=>{
        const {script_warnings}=host.reload_all([{file_name,enabled,code}]);
        assert.deepEqual([...script_warnings],[]);
        assert.equal(host.get_root_items().filter(item=>item.id===id).length,Number(enabled));
        return host.get_notation(id);
    };
    assert.ok(load(true));
    assert.equal(load(false),undefined);
    assert.ok(load(true));
    const N=load(true);
    const {display:{plain:show,from_display:parse,html,latex},compare,FS}=N;
    const [root,zero]=N.init();
    const variants=['FS','FS_short','FS_alter'];
    const eq=(a,b,msg)=>assert.equal(compare(a,b),0,msg);

    assert.ok(!('display_equiv' in N) && !('draw_diagram' in N));
    const retired=/[εϵζηφϕΦΓ]|\\(?:varepsilon|epsilon|zeta|eta|varphi|phi|Phi|Gamma)\b/;
    assert.doesNotMatch(code,retired);
    assert.doesNotMatch(code,/Examples\.tsv|localStorage|indexedDB|Veblen/i);
    assert.doesNotMatch(code,/Scoped|__PROJECTION_TABLE__|Bashicu|BM4|\.ts["']|\.ts:|require\(|import\s*\(/);
    assert.deepEqual([show(root),show(zero)],['ψ(ω-P)','0']);
    assert.equal(root.kind,'projection');
    for (const s of ['ψ_{α}(α)','ψ_{D}(D)','ψ_{α_{2}}(α_{2})','ψ_{β}(β)','ψ_{α}(α^{2})']) {
        const t=parse(s);
        assert.equal(t.kind,'projection');
        assert.equal(show(t),s);
        assert.equal(t.subscript.kind,'point');
    }
    assert.equal(parse('ψ(ψ_α(α_ω))').argument.subscript.level,2);
    assert.ok(compare(root,zero)>0 && N.is_limit(root) && !N.is_limit(zero));

    let roundTrips=0,typeset=0,steps=0;
    function check(expr,render=false) {
        const text=show(expr);
        assert.doesNotMatch(text,/ψ_\{\(\d+,\d+\)|[JQLTHKS]|⟦|⟧|…|〔表|P\[|BMS|0[- ]?Y/);
        assert.doesNotMatch(text,retired);
        eq(parse(text),expr,text);
        if (render) {
            const tex=latex(expr);
            assert.doesNotMatch(tex,retired);
            assert.doesNotMatch(html(expr),retired);
            eq(parse(tex),expr,tex);
            katex.renderToString(tex,{throwOnError:true,strict:'error'});
            assert.doesNotMatch(html(expr),/<(?!\/?(?:sub|sup)>)/);
            typeset++;
        }
        roundTrips++;
    }
    function checkSequence(expr,variant,n) {
        let prev;
        const xs=[];
        for (let i=0;i<n;i++) {
            const x=N[variant](expr,i);
            if (compare(expr,zero)>0 && !(compare(x,expr)<0))
                assert.fail(variant+' '+show(expr)+'['+i+'] = '+show(x));
            if (prev && N.is_limit(expr) && !(compare(prev,x)<0))
                assert.fail(variant+' '+show(prev)+' < '+show(x));
            if (prev && !N.is_limit(expr)) eq(prev,x);
            xs.push(x);
            prev=x;
            steps++;
        }
        return xs;
    }
    function first(expr,n,variant='FS') {
        return checkSequence(parse(expr),variant,n).map(show);
    }
    check(root,true);
    assert.deepEqual(first('ψ_α(α)',3),['Ω','Ω^{2}','Ω^{Ω}']);
    assert.deepEqual(first('ψ_{α₂}(α₂)',3),['D','D^{2}','D^{D}']);
    assert.deepEqual(first('ψ_D(D)',3),['α','α^{2}','α^{α}']);
    assert.deepEqual(first('ψ_β(β)',3),['α','α^{2}','α^{α}']);
    const nested=[
        'ψ(Ω₃)','ψ(ψ_α(ψ_D(D)·2))','ψ(ψ_α(ψ_D(D·2)))','ψ(ψ_α(ψ_β(β·ω)))',
        'ψ(Ω₄)','ψ(ψ_α(ψ_D(Ω_{α+2})·2))','ψ(ψ_α(ψ_D(Ω_{α+2}·2)))','ψ(Ω₅)'
    ];
    for (let i=1;i<nested.length;i++)
        assert.ok(compare(parse(nested[i-1]),parse(nested[i]))<0,nested[i-1]+' < '+nested[i]);
    assert.equal(first('ψ(ψ_α(ψ_β(β·ω)))',1)[0],'ψ(Ω_{3})');
    check(zero,true);
    assert.deepEqual(first('ψ(ω-P)',4),['1','ψ(Ω_{ω})','ψ(ψ_{α}(α_{ω}))','ψ(ψ_{α}(ψ_{β}(β_{ω})))']);
    assert.deepEqual(first('ψ(Ω₂)',4),['ψ(Ω)','ψ(Ω^{2})','ψ(Ω^{Ω})','ψ(Ω^{Ω^{Ω}})']);
    if (standard) {
        assert.equal(N.debug.version,version);
        assert.equal(N.debug.compareProjection('ψ(ψ_α(Ω_{α+2}·D·ω))','ψ(ψ_α(Ω_{α+2}²·ω))'),-1);
        assert.equal(N.debug.compareProjection('ψ(ψ_α(Ω_{α+2}·2))','ψ(ψ_α(Ω_{α+3}))'),0);
        assert.deepEqual(first('ψ(ψα(α_ω))',3),['ψ(Ω_{ω})','ψ(ψ_{α}(Ω_{α+2}·ω))',
            'ψ(ψ_{α}(Ω_{α_{3}+1}+ψ_{α_{2}}(Ω_{α_{3}+1})·ω))']);
        assert.deepEqual(first('ψ(ψα(α₂))',3),['ψ(Ω_{ω})','ψ(Ω_{ω^{2}})','ψ(I_{ω})']);
        assert.deepEqual(first('ψ(Ω)²',3),['ψ(Ω+1)','ψ(Ω+ω)','ψ(Ω+ω^{ω})']);
        assert.deepEqual(first('ψ(Ω+1)',3,'FS_short'),['ψ(Ω)','ψ(Ω)+1','ψ(Ω)·2']);
        assert.deepEqual(first('ψ(Ω+1)',2,'FS_alter'),['ψ(Ω)+1','ψ(Ω)·2+1']);
        for (const name of ['ψ(Ω·2)','ψ(Ω·3)','ψ(Ω^Ω)']) check(FS(parse(name),10000));
        eq(parse('1+ψ(1)'),parse('ω'));
        eq(parse('ψ(1)·2·3'),parse('ω·6'));
        const large=123456789000000000000000123n;
        for (const base of ['Ω','Ω₂','Ω_ω','ψ_α(α₂)']) {
            const x=parse('ψ('+base+'+'+large+')');
            eq(FS(x,1),parse('ψ('+base+'+'+(large-1n)+')·2'));
            check(x,true);
        }
        check(parse('ψ(ψ_α(Ω_{α+2}·'+large+'))'),true);
        const returned=parse('ψ(ψ_α(Ω_{α+2}+ψ_α(D^{D^{D}}·ω)))');
        eq(returned,parse('ψ(ψ_α(Ω_{α+2}+D^{D^{D}}·ω))'));
        assert.equal(show(returned),'ψ(ψ_{α}(Ω_{α+2}·D^{D^{D^{D}}}·ω))');
        eq(parse('ψ(ψ_α(D·ω²))'),parse('ψ(Ω_{ω²})'));
        eq(parse('ψ(ψ_α(Ω_{α+2}·ω+1))'),parse('ψ(ψ_α(Ω_{α+2}·ω)·ω)'));
        const timesOmega=parse('ψ(ψ_α(Ω_{α+2}·ω))');
        const nextIndex=parse('ψ(ψ_α(Ω_{α+ω}))');
        const twice=parse('ψ(ψ_α(Ω_{α+2}·ω²))');
        eq(timesOmega,parse('ψ(ψ_α(ψ_{α₂}(Ω_{α₂+1}+1)))'));
        eq(twice,parse('ψ(ψ_α(ψ_{α₂}(Ω_{α₂+1}+2)))'));
        assert.ok(compare(timesOmega,twice)<0 && compare(twice,nextIndex)<0);
        eq(nextIndex,parse('ψ(ψ_α(ψ_{α₂}(Ω_{α₂+1}·ω)))'));
        assert.ok(compare(timesOmega,nextIndex)<0);
        assert.ok(compare(parse('ψ(ψ_α(Ω_{α+2}·D·ω))'),parse('ψ(ψ_α(Ω_{α+2}²·ω))'))<0);
        assert.deepEqual(first('ψ(ψ_α(Ω_{α+ω}))',3),
            ['ψ(ψ_{α}(Ω_{α+2}·ω))','ψ(ψ_{α}(Ω_{α+3}·ω))','ψ(ψ_{α}(Ω_{α+4}·ω))']);
        for(const expr of [returned,parse('ψ(ψ_α(α_ω+ψ_α(Ω_{α+2}+D)·ω))'),
            parse('ψ(ψ_α(ψ_{α₂}(α₄)·D·ω))'),parse('ψ(ψ_α(ψ_{α₂}(ψ_β(α_{β+1}·Ω_{β+1}²))·ω))')]) {
            assert.equal(expr.kind,'projected');
            check(expr,true);
            for(const v of variants)for(const x of checkSequence(expr,v,3))check(x,true);
        }
    } else {
        assert.deepEqual(first('ψ(ψα(α_ω))',4),['ψ(Ω)','ψ(Ω_{2})','ψ(ψ_{α}(α_{2}))','ψ(ψ_{α}(α_{3}))']);
        assert.deepEqual(first('ψ(ψα(α₂))',3),['ψ(Ω_{2})','ψ(ψ_{α}(D·α))','ψ(ψ_{α}(D^{α}))']);
    }
    eq(parse('ψα(Ω_{α₂+1}·ω)'),parse('ψα(Ω_{α+2}·ω)'));
    assert.ok(compare(parse('ψα(Ω_{α₂+1}²)'),parse('ψα(Ω_{α+3})'))>0);
    eq(parse('I_0'),zero);
    for (const [outer,next] of [
        ['α','α₂'], ['α','α₃'], ['α₂','α₃'], ['α','α₄'],
        ['β','β₂'], ['β','β₃'], ['γ','γ₂'], ['γ','γ₄']
    ]) {
        const parent=parse('ψ_{'+outer+'}('+next+')');
        let term='0';
        for (let n=0;n<9;n++) {
            term='ψ_{'+next+'}('+term+')';
            eq(FS(parent,n),parse('ψ_{'+outer+'}('+term+')'));
        }
    }
    eq(parse('ψ_α(Ω_{α₂+1}+ψ_{α₂}(Ω_{α₂+1}+ψ_{α₂}(Ω_{α₂+1})))'),parse('ψ_α(Ω_{α+2}²)'));
    assert.ok(compare(parse('ψ_α(Ω_{α+2}²)'),parse('ψ_α(ψ_{α₂}(Ω_{α₂+1}·2))'))<0);
    assert.deepEqual(first('ω²',3,'FS_short'),['ω','ω+1','ω·2']);
    assert.deepEqual(first('ω²',3,'FS_alter'),['ω+1','ω·2+1','ω·3+1']);
    assert.deepEqual(first('ψ(Ω₂+1)',3),['ψ(Ω_{2})','ψ(Ω_{2})·2','ψ(Ω_{2})·3']);
    for (let i=0;i<=64;i++) {
        const x=FS(root,i);
        eq(N.FS_short(root,i),x);
        eq(N.FS_alter(root,i),FS(root,i+1));
        check(x,true);
    }
    for (const start of ['ψ(Ω)','ψ(Ω₂)','ψ(ω-P)']) {
        const x=FS(parse(start),10000);
        assert.ok(show(x).length>=39997);
        const y=FS(x,1);
        assert.ok(compare(y,x)<0);
        check(x);
        check(y);
    }

    const groups=[
        ['ψ(ω-P)','0 1111','ψ(ψ_S(σS·ω))'],
        ['1','ψ(0)'], ['ω','ψ(1)','w'], ['ω²','ψ(2)'],
        ['ψ(Ω)','p(W)'], ['ψ(Ω²)','p(W^2)'], ['ψ(Ω^Ω)','p(W^W)'],
        ['Ω','ψ_α(0)','ψ_1(0)'], ['α','ψ_β(0)','ψ_D(0)'], ['β','ψ_γ(0)'],
        ['D','ψ_{α₂}(0)','Ω(α+1)','ψ_β(Ω_{β+1})'],
        ['α_{β+1}','ψ_{β₂}(0)'], ['D·ω','ψ_{α₂}(1)'],
        ['Ω·ω²','ψ_α(2)'], ['α·ω²','ψ_β(2)'],
        ['ψ_α(α)','ψ_1(Ω₂)'], ['ψ_α(α²)','ψ_{Ω₂}(Ω₂²)'],
        ['ψ_{α₂}(α₂)','ψ_{Ω_{α+2}}(Ω_{α+2})'],
        ['ψ_α(Ω_{α₂+1})','ψ_α(Ω_{α+2})'], ['ψ_{α₂}(Ω_{α₂+1})','Ω_{α+2}'],
        ['ψ_α(α₂)','ψ_α(ψ_{α₂}(α₂))'], ['ψ_α(D·Ω)','Ω_Ω'],
        ['ψ(Ω₂)','ψ(ψ_{Ω₂}(Ω₂))','p(pa(D))','p(pa(a))','ψ(ψ_α(Ω(α+1)))'],
        ['ψ(Ω₂)','ψ(ψ_α(ψ_β(0)))','ψ(ψ_α(ψ_{α₂}(0)))','p(pa(pb(pc(W_{c+1}))))'],
        ['ψ(ψ_α(ψ_β(ψ_{β₂}(0))))','p(pa(pb(a_{b+1})))'],
        ['ψ(ψ_α(ψ_{α_2}(Ω_{α_2+1}+1)))','ψ(ψ_α(Ω_{α+2}·ω))'],
        ['p(pa(D*w^2))','ψ(Ω_{ω²})'],
        ['ψ(Ω_3)','ψ(ψ_{Ω₃}(Ω₃))','p(pa(D*2))','p(pa(D+a))','p(W3)','ψ(ψ_α(ψ_D(D)))'],
        ['ψ(Ω₄)','ψ(ψ_α(ψ_D(ψ_{α₂}(α₂))))'],
        ['ψ(Ω₅)','ψ(ψα(ψ_D(ψ_{α₂}(ψ_{Ω_{α₂+1}}(Ω_{α₂+1})))))'],
        ['ψ(Ω₆)','ψ(ψα(ψ_D(ψ_{α₂}(ψ_{Ω_{α₂+1}}(ψ_{α₃}(α₃))))))'],
        ['ψ(Ω_2·ω)','p(pa(D+1))'], ['ψ(Ω_2+1)','p(pa(D)+1)','ψ(ψ_α(α+1))'],
        ['ψ(Ω_4·ω^2)','p(pa(D*3+2))'], ['ψ(Ω_ω·ω)','p(pa(Dw+1))'],
        ['p(pa(D_2*w))','p(pa(D₂*w))','ψ(ψ_α(Ω_{α_2+1}·ω))'],
        ['ψ(Ω_ω)','p(pa(D*w))','ψ(ψ_α(Ω[α+1]·ω))','ψ(ψ_α(ψ_D(Ω_{α+ω})))'],
        ['p(pa(a_w))','ψ(ψ_α(ψ_β(α_{β+1}·ω)))','\\psi(\\psi_\\alpha(\\alpha_\\omega))'],
        ['p(pa(pb(b_w)))','p(pa(pb(pc(b_{c+1}*w))))'],
        ['p(I)','p(OFP)','p(pa(D*a))','p(pa(D^2))','p(pa(Da))'],
        ['I','ψ_α(D²)'], ['OFP','ψ_α(D·α)','ψ_I(I)'], ['M','ψ_α(D^D)'],
        ['ψ_I(I²)','ψ_α(D·α²)'], ['ψ_I(ω)','Ω_ω'],
        ['ψ(I·2)','ψ(ψα(D·α·2))'],['ψ(I·ω)','ψ(ψα(D·α·ω))'],
        ['p(I_w)','p(pa(D^2*w))'], ['p(M_w)','p(pa(D^D*w))'],
        ['p(pa(AFP))','p(pa(pb(a_{b+1}*b)))'],
        ['α_{β+3}','ψ_{β₂}(α_{β₂+1}·2)'], ['α_{β+ω}','ψ_{β₂}(α_{β₂+1}·ω)'],
        ['Ω_{AFP+1}','ψ_β(α_{β+1}·β+Ω_{β+1})'],
        ['α_{AFP+1}','ψ_β(α_{β+1}·β+α_{β+1})']
    ];
    for (const group of groups) {
        const ref=parse(group[0]);
        check(ref,true);
        for (const text of group.slice(1)) eq(parse(text),ref,text);
    }
    for (const [a,b] of [
        ['ψ_α(α)','ψ_α(D)'],['OFP','I'],['p(pa(D)+1)','p(pa(D+1))'],
        ['ψ_α(ψ_D(D)·2)','ψ_α(ψ_D(D·2))'],['ψ_β(α_{β+1}·β²)','ψ_β(α_{β+1}²)']
    ]) assert.ok(compare(parse(a),parse(b))<0,a+' < '+b);
    for (const text of ['0 111','(0)(1,1,1,1)','1,5','ψ_{(2,1)}(0)','0 2','(0)(1,','ψ(Ω','ψ_H(H)','〔表402.1〕','402.1','T']) {
        assert.throws(()=>parse(text),undefined,text);
    }
    for (const text of ['ε_0','φ(0)','Φ(1)','Γ_0','\\varepsilon_{Ω+1}','\\varphi(0)'])
        assert.throws(()=>parse(text),SyntaxError,text);
    assert.throws(()=>FS(root,-1),RangeError);
    function right(left,op,end) {
        return parse('ψ(ψ_α(('+left+')'+op+end+'))');
    }
    for (const prefix of ['D','D²','D³','D^D','D^(D²)','D·ω','D+Ω','Ω_{α+2}','α₂']) {
        for (const op of ['+','·','^']) eq(right(prefix,op,'α'),right(prefix,op,'D'),prefix+op);
    }
    for (const [prefix,op] of [['D+α','+'],['D·α','·']])
        assert.notEqual(compare(right(prefix,op,'α'),right(prefix,op,'D')),0);
    // Construct the unabridged string from its deepest free point. This only
    // uses public notation. Reduction and sequence generation are independent.
    function alternatingText(level,lower,start,depth,end) {
        const at=i=>i===1 ? level : level+'_{'+i+'}';
        const edge=(i,j)=>lower+'_{'+at(i)+'+'+j+'}';
        let term=edge(start+depth,end);
        for (let i=start+depth-1;i>=start;i--)
            term='ψ_{'+edge(i,2)+'}(ψ_{'+at(i+1)+'}('+term+'))';
        return 'ψ_{'+at(start)+'}('+term+')';
    }
    const alternatingRoot=parse(standard ? 'ψ(ψ_α(Ω_{α+2}·ω))' : 'ψ(ψ_α(Ω_{α+2}))');
    if (standard) {
        const a=checkSequence(alternatingRoot,'FS',4);
        const b=checkSequence(alternatingRoot,'FS_short',5);
        const d=checkSequence(alternatingRoot,'FS_alter',4);
        eq(a[0],parse('ψ(Ω_ω)'));
        eq(a[1],parse('ψ(ψ_α(ψ_{Ω_{α+2}}(Ω_{α+ω})))'));
        eq(a[2],parse('ψ(ψ_α(ψ_{Ω_{α+2}}(Ω_{α₂+ω})))'));
        eq(b[0],a[0]);
        eq(b[1],parse('ψ(ψ_α(α₂))'));
        eq(b[1],d[0]);
        for(let i=1;i<4;i++)eq(b[i+1],a[i]);
        for(let i=0;i<4;i++)assert.ok(compare(a[i],d[i])<0 && compare(d[i],FS(alternatingRoot,i+1))<0);
    } else {
        for (const variant of variants) {
            assert.deepEqual(checkSequence(alternatingRoot,variant,4).map(show),[
                'ψ(Ω_{2})',
                'ψ(ψ_{α}(α_{2}))',
                'ψ(ψ_{α}(ψ_{Ω_{α+2}}(ψ_{α_{2}}(α_{3}))))',
                'ψ(ψ_{α}(ψ_{Ω_{α+2}}(ψ_{α_{2}}(ψ_{Ω_{α_{2}+2}}(ψ_{α_{3}}(α_{4}))))))'
            ]);
        }
        const family=rank=>'Ωαβγδ'[rank-1] ?? '('+rank+'-P)';
        function enclose(rank,argument) {
            const heads=['ψ('];
            for (let i=2;i<=rank;i++) heads.push('ψ_{'+family(i)+'}(');
            return parse(heads.join('')+argument+')'.repeat(rank));
        }
        // Keep the order when one term has already folded away two projections.
        const folded=[];
        for (let rank=3;rank<=18;rank++) {
            const limit=enclose(rank,family(rank)+'·ω');
            const previous=enclose(rank-2,family(rank-2)+'₃');
            eq(FS(limit,0),previous);
            for (const variant of variants) checkSequence(limit,variant,4);
            for (const x of [previous,FS(limit,1),limit]) {
                for (const y of folded) assert.ok(compare(y,x)<0 && compare(x,y)>0);
                folded.push(x);
            }
        }
        const deepFold=enclose(10000,'(10000-P)·ω');
        check(deepFold);
        assert.ok(compare(FS(deepFold,0),deepFold)<0);
        for (let rank=2;rank<=18;rank++) for (let start=1;start<=3;start++) {
            const text=(n,end)=>alternatingText(family(rank),family(rank-1),start,n,end);
            const closed=(n,end)=>enclose(rank-1,text(n,end));
            const target=closed(0,2);
            const barrier=parse(text(1,2));
            assert.ok(compare(barrier,parse(text(0,2)))<0);
            for (let n=0;n<=10;n++) {
                assert.ok(compare(parse(text(n,1)),barrier)<0);
                const expected=closed(n,1), full=closed(n,2);
                eq(full,target,show(full));
                assert.ok(compare(expected,target)<0);
                if (n) {
                    const previous=closed(n-1,1);
                    let current=expected;
                    for (let i=0;i<2*rank-3;i++) {
                        assert.ok(compare(current,previous)>0);
                        const child=FS(current,0);
                        assert.ok(compare(child,current)<0);
                        current=child;
                    }
                    eq(current,previous);
                }
                for (const variant of variants) {
                    eq(N[variant](target,n),expected,variant+' '+show(target)+'['+n+']');
                    eq(N[variant](full,n),expected);
                }
            }
        }
        eq(parse('ψ(ψ_α(ψ_{Ω_{α+2}}(α₂)))'),FS(alternatingRoot,1));
        assert.ok(compare(parse('ψ(ψ_α(ψ_{Ω_{α+2}}(ψ_{α₂}(Ω_{α₂+2}+1))))'),alternatingRoot)>0);
        for (const op of ['+','·','^']) {
            const parent=right('Ω_{α+2}',op,'Ω_{α+2}');
            eq(parent,right('Ω_{α+2}',op,'ψ_{Ω_{α+2}}(ψ_{α₂}(Ω_{α₂+2}))'));
            for (let n=0;n<6;n++) {
                const text=alternatingText('α','Ω',1,n,1);
                const argument=text.slice(text.indexOf('(')+1,-1);
                eq(FS(parent,n),right('Ω_{α+2}',op,argument));
            }
        }
    }
    // Both later Ω points build the same iterates in the common scope.
    for (const [current,next] of [['α','α₂'],['α₂','α₃'],['α₃','α₄']]) {
        const here='Ω_{'+current+'+2}', hidden='Ω_{'+next+'+1}', adjacent='Ω_{'+current+'+3}';
        const inside=arg=>parse('ψ_{'+here+'}('+arg+')');
        const parent=inside(hidden);
        eq(parent,inside(adjacent));
        eq(inside(hidden+'·ω'),inside(adjacent+'·ω'));
        assert.ok(compare(inside(hidden+'²'),inside(adjacent+'²'))>0);
        let left='0',right='0';
        for (let n=0;n<8;n++) {
            left='ψ_{'+hidden+'}('+left+')';
            right='ψ_{'+adjacent+'}('+right+')';
            eq(inside(left),inside(right));
            eq(inside(left),FS(parent,n));
        }
    }
    const deep=FS(alternatingRoot,10000);
    check(deep);
    if (standard) eq(FS(FS(deep,0),0),FS(alternatingRoot,9999));
    else eq(FS(deep,0),FS(alternatingRoot,9999));
    assert.ok(compare(deep,alternatingRoot)<0);
    const alternating=Array.from({length:8},(_,i)=>show(FS(alternatingRoot,i+2)));
    const names=[
        'ψ(ω-P)','1','ω','ω²','ω^ω','ψ(Ω)','ψ(Ω+1)','ψ(Ω·2)','ψ(Ω²)','ψ(Ω^Ω)',
        'ψ(Ω₂)','ψ(Ω₂+1)','ψ(Ω₂·ω)','ψ(Ω₃)','ψ(Ω_ω)','ψ(Ω_{ω²})','ψ(I)','ψ(I_ω)','ψ(M)',
        'ψ(ψα(Ω_{α+2}))','ψ(ψα(Ω_{α+2}·ω))','ψ(ψα(Ω_{α₂+1}²))','ψ(ψα(Ω_{α+ω}))',
        'ψ(ψα(α₂))','ψ(ψα(α₃))','ψ(ψα(α_ω))','ψ(ψα(ψβ(β_ω)))','ψ(ψα(ψβ(β₂)))','ψ(ψα(ψβ(ψγ(γ_ω))))'
    ];

    const searches=standard ? names.concat(alternating,nested) : names.concat(alternating);
    for (const variant of variants) {
        for (const s of searches)
            assert.ok(host.check_is_standard(parse(s),N,variant,10),variant+' '+s);
        const tree=host.init_dataset(N), node=tree.children[0];
        const click=parent=>{
            const lower=host.get_bound(parent);
            const child=host.expand_item(parent,N,variant,0,100);
            assert.ok(child && compare(child.expr,parent.expr)<0);
            if (lower) assert.ok(compare(child.expr,lower)>0);
            return child;
        };
        for (let i=0;i<7;i++) {
            const child=click(node);
            eq(child.expr,N[variant](root,i));
            if (i===2 || i===3) for (let j=0;j<4;j++) check(click(child).expr,true);
        }
        const branch=host.init_dataset(N).children[0];
        if (variant!=='FS_alter') click(branch);
        eq(click(branch).expr,parse('ψ(Ω_ω)'));
        const upper=click(branch);
        if (standard) {
            const target=click(upper);
            eq(target.expr,alternatingRoot);
            eq(host.get_bound(target),parse('ψ(Ω_ω)'));
            for (let i=0;i<6;i++) eq(click(target).expr,N[variant](alternatingRoot,i+(variant==='FS_alter'?0:1)));
        } else {
            eq(click(upper).expr,FS(alternatingRoot,1));
            const next=click(upper), target=click(next);
            eq(next.expr,parse('ψ(ψ_α(α₃))'));
            eq(target.expr,alternatingRoot);
            eq(host.get_bound(target),FS(alternatingRoot,1));
            for (let i=2;i<=9;i++) eq(click(target).expr,FS(alternatingRoot,i));
        }
        eq(N[variant](parse('ω+1'),3),parse('ω'));
        eq(N[variant](zero,0),zero);
    }

    // Generate the regression corpus from visible projection nodes only.
    const examples=new Map();
    function remember(x) {
        const s=show(x);
        if (examples.has(s)) eq(examples.get(s),x,s);
        else examples.set(s,x);
    }
    function visit(x,lower,variant,depth) {
        remember(x);
        if (!depth || !N.is_limit(x)) return;
        let prev, bound=lower;
        for (let i=0,added=0;added<4;i++) {
            assert.ok(i<=14,variant+' cannot pass '+show(lower)+' under '+show(x));
            const child=N[variant](x,i);
            assert.ok(compare(child,x)<0 && (!prev || compare(prev,child)<0),variant+' '+show(x)+'['+i+']');
            steps++;
            prev=child;
            if (compare(child,lower)<=0) continue;
            visit(child,bound,variant,depth-1);
            bound=child;
            added++;
        }
    }
    for (const variant of variants) visit(root,zero,variant,5);
    for (const text of names.concat(alternating,nested)) remember(parse(text));
    const entries=[zero,...examples.values()];
    console.log({standard,entries:entries.length,hostSearches:searches.length*variants.length});
    for (const x of entries) {
        check(x,true);
        for (const variant of variants) {
            const children=checkSequence(x,variant,5);
            for (const child of children) {
                check(child);
                checkSequence(child,variant,4);
            }
        }
    }
    const ordered=entries.slice().sort(compare);
    let pairs=0;
    for (let i=0;i<ordered.length;i++) for (let j=i+1;j<ordered.length;j++) {
        const a=ordered[i], b=ordered[j];
        const d=compare(a,b);
        assert.ok(d<=0 && d+compare(b,a)===0);
        if (!d) {
            eq(FS(a,1),FS(b,1));
            eq(FS(a,2),FS(b,2));
        }
        pairs++;
    }
    // Exercise the real workbook serializer without touching browser storage.
    const xlsx=await build({
        entryPoints:[hostFile('src/core/xlsx_io.ts')],
        bundle:true,external:['exceljs'],format:'cjs',platform:'node',write:false
    });
    const io={exports:{}};
    const workbookRequire=name=>{
        try {return require(name);} catch {return require('./node_modules/.ignored/'+name);}
    };
    new Function('module','exports','require',xlsx.outputFiles[0].text)(io,io.exports,workbookRequire);
    const records=entries.map((expr,i)=>({expr,analysis:['投影 '+i,'ω']}));
    const bytes=await io.exports.export_to_xlsx(records,show);
    const restored=await io.exports.import_from_xlsx(bytes,parse);
    assert.equal(restored.length,records.length);
    assert.ok(!restored.skipped);
    restored.forEach(({expr,analysis},i)=>{
        eq(expr,entries[i]);
        assert.deepEqual(analysis,records[i].analysis);
    });
    console.log({standard,roundTrips,typeset,steps,pairs,workbook:restored.length,variants});
}
