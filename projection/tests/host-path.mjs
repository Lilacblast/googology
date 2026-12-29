import {createRequire} from 'node:module';
import {fileURLToPath} from 'node:url';
import {resolve} from 'node:path';

const root=process.env.NE_REWRITTEN ?? fileURLToPath(new URL('../../../ne-rewritten/',import.meta.url));
export const hostFile=name=>resolve(root,name);
export const hostRequire=createRequire(hostFile('package.json'));
