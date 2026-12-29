import {translate} from './Translator.mjs';
import {html,latex} from '../src/Typeset.mjs';

self.onmessage=event=>{
    const {input,from}=event.data;
    try{
        const result=translate(input,from);
        if(from==='bms'){
            result.html=html(result.projection);
            result.latex=latex(result.projection);
        }
        self.postMessage(result);
    }catch(error){
        self.postMessage({error:error.message});
    }
};
