import {Omega,upper,isZero,join,terms,unit,coefficient} from '../src/Ordinal.mjs';
import {after,append,apply,atStart,body,comparePoints,isTop,name} from '../src/Binding.mjs';
import {boundary,parseMatrix,readStandard,isBoundary} from './Matrix.mjs';
import {withSourceSize} from '../src/Spelling.mjs';

export function fromTree(tree) {
    const points=[], open=[], out=[];
    function close() {
        const {point,arguments:args}=open.pop();
        append(open.length ? open.at(-1).arguments : out,apply(point,join(args)));
    }
    for(const node of tree) {
        while(open.length>node.level[0])close();
        const s=node.q<0 ? Omega : after(points[node.q],node.level[2]+1);
        points.push(s);
        open.push({point:s,arguments:[]});
    }
    while(open.length)close();
    return withSourceSize(join(out),points.length);
}

export function fromColumns(a) {
    return isBoundary(a) ? upper : fromTree(readStandard(a));
}

export function fromBMS(input) {
    return fromColumns(parseMatrix(input));
}

// Nested right coefficients multiply. Check the exact output size
// before materializing the first repeated block.
function checkLength(x) {
    const todo=[{x,copies:1n}];
    let length=0n;
    while(todo.length) {
        const job=todo.pop();
        for(const t of terms(job.x)) {
            const copies=job.copies*coefficient(t);
            length+=copies;
            if(length>0xffffffffn)throw new RangeError('还原后的列数超过 JavaScript 数组长度上限');
            const a=body(unit(t));
            if(!isZero(a))todo.push({x:a,copies});
        }
    }
}

export function columnsOf(x) {
    if(isTop(x)) return boundary.map(col=>col.slice());
    let measured=false;
    const result=[],jobs=[{args:terms(x),at:0,depth:0}];
    while(jobs.length) {
        const layer=jobs.at(-1);
        if(layer.at===layer.args.length) {
            jobs.pop();
            continue;
        }
        const part=layer.args[layer.at],call=unit(part),point=name(call);
        if(layer.remaining===undefined) {
            const count=coefficient(part);
            if(count>1n && !measured) {
                checkLength(x);
                measured=true;
            }
            layer.remaining=Number(count);
        }
        if(!--layer.remaining){
            layer.remaining=undefined;
            layer.at++;
        }
        let source=layer.outer;
        while(source && comparePoints(source.point,point)>=0)source=source.outer;
        const height=source ? source.height+1 : 0;
        if(source ? comparePoints(after(source.point,point.level),point)!==0 : !atStart(point))
            throw new SyntaxError('第 '+(result.length+1)+' 次投影的下标不在作用域内');
        const col=[layer.depth];
        if(height || point.level>1)col.push(height);
        if(point.level>1)col.push(point.level-1);
        if(col.length===1 && !layer.depth)col.pop();
        result.push(col);
        const args=terms(body(call));
        if(args.length)jobs.push({args,at:0,depth:layer.depth+1,outer:{point,height,outer:source}});
    }
    return result;
}
