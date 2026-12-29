'use strict';
const el=id=>document.getElementById(id);
const input=el('input'),result=el('result'),statusLine=el('status');
const workerURL=URL.createObjectURL(new Blob([workerSource],{type:'text/javascript'}));
let from='bms',worker,busy=false,timer,data,restoreStatus;
const drafts={bms:input.value,projection:''};

function status(text,state=''){
    clearTimeout(restoreStatus);
    statusLine.className='status '+state;
    statusLine.textContent=text;
}
function show(text,kind){
    result.className='result '+kind;
    result.textContent=text;
}
function stop(){
    clearTimeout(timer);
    if(busy){
        worker.terminate();
        worker=null;
        busy=false;
    }
}
function complete(message){
    busy=false;
    if(message.error){
        show(message.error,'error');
        status('这次转换未通过校验','fail');
        return;
    }
    data=message;
    if(from==='bms'){
        show('','');
        result.innerHTML=data.html;
    }else show(data.bms,'matrix');
    el('copy').disabled=el('alt').disabled=false;
    status('已核对往返　'+data.columns+' 列','ok');
}
function translateNow(){
    stop();
    const source=input.value.trim();
    if(!source)return;
    try{
        if(!worker){
            worker=new Worker(workerURL);
            const thisWorker=worker;
            worker.onmessage=event=>{if(worker===thisWorker)complete(event.data);};
            worker.onerror=event=>{
                if(worker!==thisWorker)return;
                stop();
                complete({error:'转换线程运行失败。'+event.message});
            };
        }
        busy=true;
        status('正在转换…');
        worker.postMessage({from,input:source});
    }catch(error){
        stop();
        complete({error:'无法启动转换线程。'+error.message});
    }
}
function update(now=false){
    stop();
    drafts[from]=input.value;
    el('copy').disabled=el('alt').disabled=true;
    el('clear').disabled=!input.value.length;
    data=null;
    const empty=!input.value.trim();
    show(empty?'输入后在这里显示结果':'','hint');
    status('');
    if(empty)return;
    if(now)translateNow();
    else timer=setTimeout(translateNow,150);
}
input.addEventListener('input',event=>{if(!event.isComposing)update();});
input.addEventListener('compositionend',()=>update());
input.addEventListener('keydown',event=>{
    if((event.ctrlKey||event.metaKey)&&event.key==='Enter'){
        event.preventDefault();
        update(true);
    }
});
el('clear').onclick=()=>{
    input.value='';
    input.focus();
    update();
};

function addButton(container,text,onClick){
    const btn=document.createElement('button');
    btn.type='button';
    btn.textContent=text;
    btn.onclick=onClick;
    container.append(btn);
}
function labels(){
    const bms=from==='bms';
    el('from').textContent=bms?'BMS':'投影式';
    el('to').textContent=bms?'投影式':'BMS';
    el('alt').textContent=bms?'复制 LaTeX':'复制括号列';
    input.placeholder=bms?'0 111 221':'ψ(ψ_α(Ω_{α+2}))';
    el('keys').replaceChildren();
    if(!bms){
        const keys=['ψ()','ψ_α()','Ω','ω','α','β','·','_{}','^{}'];
        for(const key of keys)addButton(el('keys'),key,()=>{
            const text=input.value.slice(input.selectionStart,input.selectionEnd);
            const wraps=key.endsWith(')')||key.endsWith('}');
            const token=wraps?key.slice(0,-1)+text+key.slice(-1):key;
            input.setRangeText(token,input.selectionStart,input.selectionEnd,'end');
            if(wraps&&!text)input.setSelectionRange(input.selectionEnd-1,input.selectionEnd-1);
            input.focus();
            update();
        });
    }
    const examples=el('examples');
    examples.replaceChildren(examples.firstElementChild);
    const samples=bms?['0 11 22','0 111 21 32','0 111 211 31 2','0 111 221','0 111 222 333']:
        ['ψ(Ω_ω²)','ψ(Ω_{ω·2})','ψ(I_ω)','ψ(ψ_α(α₃))','ψ(ψ_α(ψ_β(β_ω)))'];
    for(const sample of samples)addButton(examples,sample,()=>{
        input.value=sample;
        update(true);
    });
}
el('swap').onclick=()=>{
    drafts[from]=input.value;
    from=from==='bms'?'projection':'bms';
    input.value=data?data[from]:drafts[from];
    labels();
    update(true);
    input.focus();
    input.select();
};
async function copyText(text){
    const saved=statusLine.textContent,original=data;
    try{
        try{await navigator.clipboard.writeText(text);}
        catch{
            const temp=document.createElement('textarea');
            temp.style.cssText='position:fixed;top:0;left:0;opacity:0';
            temp.readOnly=true;
            temp.value=text;
            document.body.append(temp);
            try{
                temp.select();
                if(!document.execCommand('copy'))throw new Error('浏览器未授予剪贴板权限');
            }finally{temp.remove();}
        }
        if(data!==original)return;
        status('已复制','ok');
        restoreStatus=setTimeout(()=>status(saved,'ok'),1600);
    }catch(error){
        if(data!==original)return;
        show(text,'matrix');
        const sel=getSelection();
        sel.selectAllChildren(result);
        status(error.message+'。已选中原文，请手动复制。','fail');
    }
}
el('copy').onclick=()=>copyText(from==='bms'?data.projection:data.bms);
el('alt').onclick=()=>copyText(from==='bms'?data.latex:data.matrix);
const source=el('source');
new ResizeObserver(()=>{
    source.parentElement.style.setProperty('--divider',source.offsetHeight+'px');
}).observe(source);
labels();
update(true);
