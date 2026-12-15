import {readFileSync} from 'node:fs';
import assert from 'node:assert/strict';
import vm from 'node:vm';

const page=readFileSync(new URL('../docs/atlas.html',import.meta.url),'utf8');
const script=page.split('<script>')[1].split('</script>')[0];
const {certificates,directCount}=vm.runInNewContext(
  script.slice(0,script.indexOf('const evidence ='))+';({certificates,directCount})');
for(const [id,c,e] of [['1/6/4',1,3],['4/8/2',0,1],['6/3/3',1,Infinity],
                       ['2/2/3',1,Infinity],['3/1/2',null,null]]){
  const result=certificates.get(id);
  assert.deepEqual([result?.c??null,result?.e??null],[c,e],id);
}
let direct=0;
for(const {a,b,k,c,e} of certificates.values()){
  if(directCount(a,b,k))direct++;
  if(a===1 && e>0)assert.ok(e>=2*c+1);
}
assert.ok(certificates.size>=256);
console.log({direct,total:certificates.size});
