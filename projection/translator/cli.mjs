import {translate,version} from './Translator.mjs';

const [from,...rest]=process.argv.slice(2);
if(from==='--version')console.log(version);
else if(!['bms','projection'].includes(from)||!rest.length){
    console.error('node cli.mjs bms "0 111 221"\nnode cli.mjs projection "ψ(ψ_α(Ω_{α+2}))"');
    process.exitCode=2;
}else{
    try{
        const result=translate(rest.join(' '),from);
        console.log(from==='bms'?result.projection:result.bms);
    }catch(error){
        console.error(error.message);
        process.exitCode=1;
    }
}
