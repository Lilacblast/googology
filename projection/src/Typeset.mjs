// Keep the text portable between NE-R's editor, Excel, HTML and KaTeX.
const greek={
    ψ:'psi', Ω:'Omega', ω:'omega', α:'alpha', β:'beta', γ:'gamma', δ:'delta',
    Π:'Pi', σ:'sigma'
};
const commands=Object.fromEntries(Object.entries(greek).map(([c,name])=>[name,c]));
Object.assign(commands,{cdot:'·',times:'·',left:'',right:'',quad:'',qquad:'',mathrm:'',operatorname:''});

const superDigits='⁰¹²³⁴⁵⁶⁷⁸⁹', subDigits='₀₁₂₃₄₅₆₇₈₉';
const digits=(text,alphabet)=>Array.from(text,c=>alphabet.indexOf(c)).join('');
export const expandPowers=s=>s.replace(/[⁰¹²³⁴⁵⁶⁷⁸⁹]+/g,m=>'^{'+digits(m,superDigits)+'}');

const letters={p:'ψ',W:'Ω',w:'ω',a:'α',b:'β',c:'γ'};
export function normalize(input) {
    return expandPowers(input.trim().replaceAll('\\text{-P}','-P')
        .replace(/\\(?:,|!|;|:| )/g,'')
        .replace(/\\([A-Za-z]+)/g,(m,k)=>Object.hasOwn(commands,k)?commands[k]:m)
        .replace(/(?:Omega|omega|psi|alpha|beta|gamma|delta)/g,k=>commands[k])
        .replace(/[\s$]/g,'').replaceAll('Ω','Ω')
        .replace(/[∙⋅×*]/g,'·').replaceAll('−','-').replaceAll('（','(').replaceAll('）',')')
        .replace(/[₀₁₂₃₄₅₆₇₈₉]+/g,m=>'_{'+digits(m,subDigits)+'}')
        .replace(/\{(OFP|AFP|IFP|MFP|fp)\}/g,'$1')
        .replace(/αfp|afp|AFP|[pWwabc]/g,k=>letters[k]??'αfp'));
}

const escape=s=>s.replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;');
export function html(text) {
    const ends=[];
    return escape(expandPowers(text)).replace(/[_^]\{|\{|\}/g,x=>{
        if (x==='}') return ends.pop()??'}';
        if (x==='{') { ends.push('}'); return '{'; }
        const tag=x==='_{'?'sub':'sup';
        ends.push('</'+tag+'>');
        return '<'+tag+'>';
    });
}

export function latex(text) {
    return expandPowers(text).replace(/[ψΩωαβγδΠσ·]/g,c=>'\\'+(greek[c]??'cdot')+' ')
        .replaceAll('-P','\\text{-P}')
        .replace(/OFP|AFP|IFP|MFP|fp/g,k=>'\\mathrm{'+k+'}')
        .replaceAll('　','\\quad ');
}

export function displaySpec(show,parse) {
    return {plain:show,html:t=>html(show(t)),latex:t=>latex(show(t)),from_display:parse};
}
