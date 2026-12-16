// Run on the published artifact, using only the Node standard library.
import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
import {Script, runInNewContext} from "node:vm";

const html = readFileSync("_site/index.html", "utf8");
const {cells, links, sweep} = JSON.parse(html.split('id="registry">')[1].split("</script>")[0]);
const script = html.split("<script>")[1].split("</script>")[0];
new Script(script); // syntax-check all inline JavaScript

const rows = new Map(cells.map(row => [[row.a,row.b,row.k].join(), row]));
const boundCells = [];
assert.equal(rows.size, cells.length);
for(let a=1; a<=11; a++) for(let b=0; b<=10; b++) for(let k=2; k<=10; k++){
  const row = rows.get([a,b,k].join());
  assert.ok(row);
  const counts = row.counts;
  if(["verified","partial"].includes(counts?.status)) assert.ok(links[counts.source]);
  if(counts?.status==="partial"){
    assert.ok(counts.c==null || counts.e==null);
    assert.ok([counts.c,counts.e,counts.cMin,counts.eMin].some(x=>x!=null));
  }
  else if(counts) assert.ok(counts.c!=null && counts.e!=null);
  if(counts?.cMin!=null){
    // A bound only fills a missing Lean count and always cites its check.
    assert.equal(counts.status,"partial");
    assert.equal(counts.c,null);
    assert.ok(Number(counts.cMin)>=1);
    assert.ok(links[counts.boundSource]);
    assert.equal(counts.implied.cycle,true);
    boundCells.push([a,b,k,Number(counts.cMin)]);
  }
  if(counts?.status==="conjectured") assert.equal(counts.implied, null);
  for(const field of ["cycle","escape","periodic","odd"]){
    const answer = row[field];
    if(!answer) continue;
    assert.ok(links[answer.source]);
    const implied = counts?.implied?.[field];
    if(implied!=null) assert.equal(answer.yes, implied, [a,b,k,field].join());
  }
  if(a===k && b===0){
    assert.equal(counts.status, "verified");
    assert.equal(counts.source, "diagonal_behavior");
    assert.deepEqual([counts.c,counts.e], ["∞","0"]);
    assert.deepEqual([row.cycle.yes,row.escape.yes,row.periodic.yes,row.odd.yes],
                     [true,false,true,false]);
  }
}
for(const [id,c,e] of [["1,3,2","2","0"],["1,10,6","2","5"],["2,4,2","0","1"],
                        ["2,1,3","1","∞"],["1,0,8","∞","0"],["3,0,4","0","∞"]]){
  const pair = rows.get(id).counts;
  assert.deepEqual([pair.c,pair.e], [c,e]);
}
const finite = rows.get("2,4,2").counts;
assert.equal(finite.status,"verified");
assert.equal(finite.source,"two_four_exact_counts");
assert.deepEqual(finite.implied,{cycle:false,escape:true,periodic:false,odd:true});

// Test the actual browser helpers with missing coordinates on each side.
const {parseCount,countsLabel,matchesCount,pairLabel,targetState,matchesTarget}=runInNewContext(
  script.slice(script.indexOf("const parseCount="),script.indexOf("for(const cell of cells)")) +
  "\n({parseCount,countsLabel,matchesCount,pairLabel,targetState,matchesTarget})");
assert.equal(pairLabel({c:null,e:Infinity,cMin:2}),"≥2, ∞");
assert.equal(pairLabel({c:null,e:null,cMin:1}),"≥1, ?");
assert.equal(pairLabel({c:1,e:null,cMin:null,eMin:null}),"1, ?");
// A bound never satisfies an exact search.
assert.equal(matchesCount({c:null,e:null,cMin:1,status:"partial"},"1","",""),false);
assert.equal(parseCount(null),null);
assert.equal(parseCount("0"),0);
assert.equal(countsLabel(null),"?");
const partial={c:null,e:parseCount("∞"),status:"partial"};
assert.equal(matchesCount(partial,"","Infinity","partial"),true);
assert.equal(matchesCount(partial,"0","Infinity",""),false);
assert.equal(matchesCount(partial,"","","proven"),false);
assert.equal(matchesCount(partial,"","","verified"),false);
assert.equal(matchesCount({c:1,e:null,status:"partial"},"1","0",""),false);

// Search status is independent of the orbit count catalog. Check the actual
// browser predicates, including the overlap between the two Lean filters.
const matching=filter=>cells.filter(cell=>matchesTarget(cell,filter));
const idOf=({a,b,k})=>[a,b,k].join();
for(const [filter,n] of Object.entries({all:1089,open:75,candidate:34,scaled:41,
  power:56,bound:35,written:0,ruledOut:1014,match:0})){
  assert.equal(matching(filter).length,n,filter);
}
const powers=matching("power").filter(row=>row.oneOne.proof.source==="power_not_one_one_of_check");
const residues=matching("power").filter(row=>row.oneOne.proof.source==="residue_not_one_one_of_check");
assert.deepEqual(powers.map(idOf).sort(),[
  "9,7,2","11,7,2","9,5,4","9,7,4","9,7,8","4,5,9","4,7,9","4,10,9",
  "7,8,3","7,10,3","11,6,5","11,8,5","4,10,6","7,8,9","7,10,9"
].sort());
assert.deepEqual(powers.filter(row=>matchesTarget(row,"bound")).map(idOf).sort(),[
  "11,7,2","7,8,3","7,10,3","11,6,5","11,8,5","7,8,9"
].sort());
assert.equal(rows.get("9,1,8").oneOne.kind,"power");
assert.equal(rows.get("9,1,8").oneOne.proof.source,"residue_not_one_one_of_check");
assert.equal(rows.get("9,1,8").oneOne.proof.witness[0],7);
assert.match(links.residue_not_one_one_of_check,/\/CollatzParameterSpace\/ResidueExclusions\.lean#L\d+$/);
assert.equal(residues.length,41);
assert.equal(residues.filter(row=>matchesTarget(row,"bound")).length,14);
assert.equal(rows.get("9,5,4").counts,null); // A direct exclusion with no known count.
assert.equal(rows.get("11,7,2").counts.cMin,"3");
assert.equal(targetState(rows.get("3,1,2")),"candidate"); // A conjecture cannot exclude a cell.
assert.equal(targetState(rows.get("6,4,4")),"candidate");
assert.equal(rows.get("6,4,4").cycle.source,"six_four_four_cycle");
assert.equal(rows.get("6,4,4").odd.yes,false);
assert.equal(rows.get("6,4,4").escape,null);
assert.equal(rows.get("6,4,4").periodic,null);
for(const name of ["power_not_one_one_of_check","six_four_four_prefix","six_four_four_iff",
                  "forced_scale_iff","offset_scale_iff"]){
  assert.match(links[name],/\/CollatzParameterSpace\/OneOneSearch\.lean#L\d+$/);
}
// The page text uses these exported values. Recompute them without Lean or Python.
assert.deepEqual(cells.filter(row=>row.study).map(idOf),["6,4,4"]);
{
  const {a,b,k,study}=rows.get("6,4,4");
  const {cycleStart,limit,steps,tail,hitStep,hitValue,modulus,residues,run}=study;
  const [A,B,K]=[a,b,k].map(BigInt);
  const next=n=>n%K===0n ? n/K : A*n+B;
  let x=BigInt(tail);
  for(let i=0;i<hitStep;i++)x=next(x);
  assert.equal(x,BigInt(hitValue));
  let longest=0;
  for(let n=1;n<=limit;n++){
    let y=BigInt(n), t=0;
    while(y!==BigInt(cycleStart) && y!==BigInt(hitValue) && t<=steps){y=next(y);t++;}
    longest=Math.max(longest,t);
  }
  assert.equal(longest,steps); // The proved step bound is attained.
  assert.equal(modulus,48);
  assert.deepEqual(residues,[3,7,13,15,19,21,23,31,35,37,39,45,47]);
  assert.deepEqual(run.starts,[tail,limit+1]);
  assert.ok(run.disjoint && run.avoidCycle);
  assert.ok(links[study.coverageSource] && links[study.reductionSource]);
}
assert.deepEqual(sweep,{limit:100,triples:999900,excluded:93465});
// Computed values must not return to the template as typed text.
const template=readFileSync("docs/atlas.html","utf8");
for(const text of ["999,900","93,465","100,000","549","274","(6,4,4)"])assert.ok(!template.includes(text),text);

const gcd=(a,b)=>b===0?a:gcd(b,a%b);
function checkWitness({a,b,k},{yes,source,witness,labels}){
  const [d,r,x,z]=witness;
  if(source==="residue_not_one_one_of_check"){
    assert.equal(yes,false);
    assert.equal(labels.length,d);
    assert.ok([r,x,z].every(n=>n>0));
    assert.equal(new Set([r,x,z].map(n=>labels[n%d])).size,3);
    for(let j=0;j<d;j++){
      assert.equal(labels[j],labels[(a*j+b)%d]);
      assert.equal(labels[j],labels[k*j%d]);
    }
    return;
  }
  const id=[a,b,k].join();
  assert.equal(yes,false);
  assert.equal(source,"power_not_one_one_of_check");
  assert.ok(d>1 && r>0,id);
  assert.equal(b%d,0,id);
  assert.equal(a**r%d,1,id);
  assert.equal(k**r%d,1,id);
  assert.ok(x>0 && x**r%d>1,id);
}
for(const row of cells){
  const {a,b,k,counts,oneOne}=row;
  const id=idOf(row);
  const pair=counts?.status==="conjectured" ? null : counts;
  const excludedByCount=[pair?.c,pair?.e].some(x=>x!=null && x!=="1");
  assert.equal(oneOne.kind==="count",excludedByCount,id);
  if(excludedByCount)continue;
  assert.equal(matchesTarget(row,"bound"),Number(pair?.cMin)>1,id);
  if(oneOne.kind==="written"){
    // A written argument is the reason only when Lean excludes nothing.
    assert.ok(!(Number(pair?.cMin)>1),id);
    assert.ok(["injective return","three or more invariant classes"].includes(oneOne.reason),id);
    if(oneOne.reason==="three or more invariant classes"){
      const d=oneOne.divisor;
      assert.equal(b%d,0,id);
      assert.equal(gcd(d,a*k),1,id);
      assert.ok(new Set(Array.from({length:d},(_,i)=>gcd(i+1,d))).size>=3,id);
    }
    // No modular witness exists, so Lean's search missed nothing here.
    for(let d=2;d<=b;d++)if(b%d===0)for(let r=1;r<d;r++)if(a**r%d===1 && k**r%d===1)
      for(let x=2;x<d;x++)assert.ok(x**r%d<=1,id);
    continue;
  }
  if(oneOne.kind==="power"){
    checkWitness(row,oneOne.proof);
    continue;
  }
  if(oneOne.kind==="bound")continue;
  assert.equal(oneOne.kind,"open",id);
  // Independently strip only factors allowed by the two scaling theorems.
  let m=a, n=b;
  assert.ok(n>0,id);
  while(m%k===0 && n%k===0){m/=k;n/=k;}
  for(let d=2;d<=m;d++)if(m%d===0 && gcd(d,k)===1)while(n%d===0)n/=d;
  assert.deepEqual(oneOne.representative,[m,n,k],id);
  assert.equal(targetState(rows.get([m,n,k].join())),"candidate",id);
}

// Independently find cycles from small starts. Each bound must be attained.
function cyclesFound(a,b,k,starts=60,steps=400){
  const [A,B,K]=[a,b,k].map(BigInt), found=new Set();
  for(let n=1n;n<=BigInt(starts);n++){
    const seen=new Set();
    let x=n;
    for(let t=0;t<steps && x<=10n**12n;t++){
      if(seen.has(x)){
        let min=x, y=x;
        do{ y=y%K===0n?y/K:A*y+B; if(y<min)min=y; }while(y!==x);
        found.add(min);
        break;
      }
      seen.add(x);
      x=x%K===0n?x/K:A*x+B;
    }
  }
  return found.size;
}
assert.ok(boundCells.length>0);
for(const [a,b,k,min] of boundCells)assert.ok(cyclesFound(a,b,k)>=min,[a,b,k].join());
assert.equal(rows.get("7,3,2").counts.cMin,"1");
assert.equal(rows.get("5,1,2").counts.cMin,"3");
assert.equal(rows.get("3,1,2").counts.cMin,undefined);

const classical = rows.get("3,1,2");
assert.equal(classical.counts.status, "conjectured");
assert.equal(classical.cycle.yes, true);
assert.equal(classical.periodic, null);
assert.equal(rows.get("5,2,2").odd.yes, true);

// Independently follow each residue until zero or its first repeated state.
function trapped(a,b,k,r){
  const seen=new Set();
  while(r!==0 && !seen.has(r)){
    seen.add(r);
    r=(a*r+b)%k;
  }
  return r!==0;
}
const byModulus=[], descentCells=[];
for(let k=2;k<=10;k++){
  let certified=0;
  for(let a=2;a<=11;a++) for(let b=0;b<=10;b++){
    const {counts}=rows.get([a,b,k].join());
    const residues=Array.from({length:k-1},(_,i)=>trapped(a,b,k,i+1));
    if(!residues.some(Boolean))continue;
    certified++;
    assert.equal(counts.e,"∞");
    if(residues.every(Boolean)){
      assert.equal(counts.status,"verified");
      assert.equal(counts.c,"0");
      assert.equal(counts.source,"checked_all_escape");
    }else if(counts.status==="partial"){
      assert.equal(counts.c,null);
      assert.equal(counts.source,"checked_infinite_escape");
      assert.deepEqual(counts.implied,
        {cycle:counts.cMin!=null ? true : null,escape:true,periodic:false,odd:null});
    }else if(counts.source==="descent_cycles_infinite_escape"){
      descentCells.push([a,b,k,counts]);
    }else{
      assert.ok(["2,1,3","3,1,4"].includes([a,b,k].join()));
    }
  }
  byModulus.push(certified);
}
assert.deepEqual(byModulus,[55,77,85,88,93,99,90,83,99]);
// Descent certificates without trapped residues give finite pairs (c,0).
for(const row of cells){
  if(row.counts?.source!=="descent_exact_counts") continue;
  assert.equal(row.counts.e,"0");
  assert.ok(Array.from({length:row.k-1},(_,i)=>trapped(row.a,row.b,row.k,i+1)).every(t=>!t));
  descentCells.push([row.a,row.b,row.k,row.counts]);
}
// The search also closes (2,1,3) and (3,1,4), which keep their written proofs.
assert.equal(descentCells.length,148);
// Independently count the cycles reached from small starts. The Lean certificate
// proves the count; this only checks that the exporter reports the same number.
for(const [a,b,k,counts] of descentCells){
  const [A,B,K]=[a,b,k].map(BigInt), cycles=new Set();
  for(let n=1n;n<=300n;n++){
    const seen=new Map();
    let x=n;
    for(let t=0;t<2000;t++){
      if(x%K!==0n && trapped(a,b,k,Number(x%K))) break;
      if(seen.has(x)){
        let min=x, y=x;
        do{ y=y%K===0n?y/K:A*y+B; if(y<min)min=y; }while(y!==x);
        cycles.add(min);
        break;
      }
      seen.set(x,t);
      x=x%K===0n?x/K:A*x+B;
    }
  }
  assert.equal(String(cycles.size),counts.c,[a,b,k].join());
}
assert.deepEqual(rows.get("2,8,10").counts.c,"3");
// Exact descent certificates take precedence over the common-power calculation.
for(const [id,c] of [["2,4,4","2"],["2,8,8","3"],["3,9,6","2"]]){
  const pair=rows.get(id).counts;
  assert.deepEqual([pair.status,pair.source,pair.c,pair.e],
                   ["verified","descent_exact_counts",c,"0"]);
}
for(const [id,source] of [["2,1,3","two_one_three_counts"],["3,1,4","three_one_four_counts"]]){
  const {counts}=rows.get(id);
  assert.deepEqual([counts.status,counts.c,counts.e,counts.source],["verified","1","∞",source]);
}
for(const id of ["2,1,2","4,1,2","3,0,2","3,2,2","3,1,3"]){
  const {counts}=rows.get(id);
  assert.deepEqual([counts.status,counts.c,counts.e],["verified","0","∞"]);
}
for(let k=3;k<=10;k++)assert.equal(rows.get([3,1,k].join()).counts.e,"∞");
assert.equal(rows.get("3,1,5").counts.status,"partial");

// Distinguish a translation from an expansion with exactly the same branches.
const threeTails=rows.get("2,8,4").counts;
assert.deepEqual([threeTails.status,threeTails.source,threeTails.c,threeTails.e],
                 ["verified","two_eight_four_counts","0","3"]);
assert.equal(rows.get("6,8,4").counts.source,"checked_expanding_block");
assert.equal(rows.get("6,4,4").counts?.e ?? null,null);
const expanded=Array(9).fill(0);
for(const {k,counts} of cells){
  if(counts?.source!=="checked_expanding_block")continue;
  assert.deepEqual([counts.status,counts.c,counts.e],["partial",null,"∞"]);
  assert.equal(counts.implied.escape,true);
  assert.equal(counts.implied.periodic,false);
  expanded[k-2]++;
}
assert.deepEqual(expanded,[13,6,6,3,0,0,3,1,0]);
for(const [id,c,e] of [["4,8,4","0","1"],["4,0,8","∞","0"],["3,9,3","0","2"]]){
  const pair=rows.get(id).counts;
  assert.deepEqual([pair.status,pair.c,pair.e],["documented",c,e]);
}

// Exercise the same integer arithmetic that produces the SVG.
const trace = runInNewContext(script.slice(script.indexOf("function orbitTrace("),
  script.indexOf("const chart=")) + "\norbitTrace");
const orbit = trace(7n,128,classical);
assert.equal(orbit.repeat,14);
assert.deepEqual([...orbit.values.slice(-4)], [4n,2n,1n,4n]);
assert.equal(trace(9n,32,rows.get("1,0,2")).repeat,0);
const growth = trace(1n,1024,rows.get("11,0,2"));
assert.equal(growth.repeat,null);
assert.equal(growth.values.at(-1),11n**1024n);
console.log("Checked", rows.size, "atlas cells and browser orbit arithmetic.");
