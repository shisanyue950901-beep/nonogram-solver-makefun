import {mkdirSync,readdirSync,readFileSync,statSync,writeFileSync}from 'node:fs';
import {join}from 'node:path';
const UNKNOWN=0;
const BLACK=1;
const WHITE=2;
function parsePuzzle(text){
const rawLines=text.trim().split(/\r?\n/);
const header=rawLines[0].trim().split(/\s+/);
const width=Number(header[0]);
const height=Number(header[1]);
const parseClue=(s)=>{
const t=s.trim();
if (t==='0'||t==='')return new Int32Array(0);
const parts=t.split(/\s+/);
const out=new Int32Array(parts.length);
for (let i=0;i<parts.length;i++)out[i]=Number(parts[i]);
return out;
};
const rows=[];
for (let y=0;y<height;y++)rows.push(parseClue(rawLines[1+y]));
const cols=[];
for (let x=0;x<width;x++)cols.push(parseClue(rawLines[1+height+x]));
return {width,height,rows,cols};
}
function formatGrid(width,height,grid){
const lines=new Array(height);
for (let y=0;y<height;y++){
let row='';
const base=y*width;
for (let x=0;x<width;x++){
row+=grid[base+x]===BLACK?'#':'.';
}
lines[y]=row;
}
return lines.join('\n')+'\n';
}
function emptyTxt(width,height){
const row='.'.repeat(width);
const lines=new Array(height);
for (let y=0;y<height;y++)lines[y]=row;
return lines.join('\n')+'\n';
}
function verify(puzzle,grid){
const {width,height,rows,cols}=puzzle;
for (let y=0;y<height;y++){
const clue=rows[y];
let k=0;
let run=0;
const base=y*width;
for (let x=0;x<width;x++){
if (grid[base+x]===BLACK){
run++;
}else if (run>0){
if (k>=clue.length||clue[k]!==run)return false;
k++;
run=0;
}
}
if (run>0){
if (k>=clue.length||clue[k]!==run)return false;
k++;
}
if (k!==clue.length)return false;
}
for (let x=0;x<width;x++){
const clue=cols[x];
let k=0;
let run=0;
for (let y=0;y<height;y++){
if (grid[y*width+x]===BLACK){
run++;
}else if (run>0){
if (k>=clue.length||clue[k]!==run)return false;
k++;
run=0;
}
}
if (run>0){
if (k>=clue.length||clue[k]!==run)return false;
k++;
}
if (k!==clue.length)return false;
}
return true;
}
class NonogramSolver{
tTop=0;
stamp=1;
dPool=[];
steps=0;
bestK=-1;
constructor(puzzle,maxSteps){
this.puzzle=puzzle;
this.W=puzzle.width;
this.H=puzzle.height;
this.N=this.W*this.H;
this.nLines=this.H+this.W;
this.maxSteps=maxSteps;
this.bestG=new Uint8Array(this.N);
const maxLen=Math.max(this.W,this.H)+2;
const maxK=Math.ceil(maxLen/2)+2;
this.lBuf=new Uint8Array(maxLen);
this.prefW=new Int32Array(maxLen+1);
this.prefO=new Float64Array(maxLen+1);
this.invPO=new Float64Array(maxLen+1);
this.inLLR=new Float64Array(maxLen);
this.canW=new Uint8Array(maxLen);
this.diffB=new Int32Array(maxLen+1);
this.zB=new Float64Array(maxLen+1);
this.zW=new Float64Array(maxLen+1);
this.dpF=new Float64Array(maxK*maxLen);
this.dpB=new Float64Array(maxK*maxLen);
let qCap=256;
while (qCap<=this.nLines*2)qCap<<=1;
this.qMask=qCap-1;
this.queue=new Int32Array(qCap);
this.inQ=new Uint8Array(this.nLines);
this.bpD=new Uint8Array(this.nLines);
this.bpNext=new Uint8Array(this.nLines);
this.trail=new Int32Array(this.N*4+64);
this.lCfg=new Float64Array(this.nLines);
this.lOrd=new Int32Array(this.nLines);
for (let i=0;i<this.nLines;i++)this.lOrd[i]=i;
this.mRC=new Float64Array(this.N);
this.mCR=new Float64Array(this.N);
this.pLLR=new Float64Array(this.N);
this.act=new Float64Array(this.N);
this.act.fill(1);
this.confSc=new Float64Array(this.N);
this.sKey=new Float64Array(this.N);
this.seen=new Int32Array(this.N);
this.rUse=new Uint8Array(this.H);
this.cUse=new Uint8Array(this.W);
this.tIdx=new Int32Array(this.N);
this.tVal=new Uint8Array(this.N);
this.cmIdx=new Int32Array(this.N);
this.cmVal=new Uint8Array(this.N);
this.cRow=new Int32Array(this.N);
this.cCol=new Int32Array(this.N);
for (let y=0;y<this.H;y++){
for (let x=0;x<this.W;x++){
const idx=y*this.W+x;
this.cRow[idx]=y;
this.cCol[idx]=this.H+x;
}
}
this.lines=new Array(this.nLines);
for (let y=0;y<this.H;y++){
const clues=puzzle.rows[y];
const lo=new Int32Array(clues.length+1);
for (let j=0;j<clues.length;j++)lo[j+1]=lo[j]+clues[j]+1;
const cells=new Int32Array(this.W);
const orth=new Int32Array(this.W);
for (let x=0;x<this.W;x++){
cells[x]=y*this.W+x;
orth[x]=this.H+x;
}
this.lines[y]={isRow:true,len:this.W,clues,lo,totalW:lo[clues.length],cells,orth:orth};
}
for (let x=0;x<this.W;x++){
const clues=puzzle.cols[x];
const lo=new Int32Array(clues.length+1);
for (let j=0;j<clues.length;j++)lo[j+1]=lo[j]+clues[j]+1;
const cells=new Int32Array(this.H);
const orth=new Int32Array(this.H);
for (let y=0;y<this.H;y++){
cells[y]=y*this.W+x;
orth[y]=y;
}
this.lines[this.H+x]={isRow:false,len:this.H,clues,lo,totalW:lo[clues.length],cells,orth:orth};
}
}
getSlot(depth){
let slot=this.dPool[depth];
if (!slot){
slot={
grid:new Uint8Array(this.N),
configs:new Float64Array(this.nLines),
rToC:new Float64Array(this.N),
cToR:new Float64Array(this.N),
post:new Float64Array(this.N),
};
this.dPool[depth]=slot;
}
return slot;
}
recordBest(grid,known){
if (known>this.bestK){
this.bestK=known;
this.bestG.set(grid);
}
}
solveLine(lineId,grid,qTailRef){
this.steps++;
const meta=this.lines[lineId];
const L=meta.len;
const clues=meta.clues;
const K=clues.length;
const cells=meta.cells;
const orth=meta.orth;
const line=this.lBuf;
if (K===0){
for (let i=0;i<L;i++)if (grid[cells[i]]===BLACK)return 0;
for (let i=0;i<L;i++){
const cellIdx=cells[i];
if (grid[cellIdx]===UNKNOWN){
grid[cellIdx]=WHITE;
this.trail[this.tTop++]=cellIdx;
const ol=orth[i];
if (this.inQ[ol]===0){
this.inQ[ol]=1;
this.queue[qTailRef.tail]=ol;
qTailRef.tail=(qTailRef.tail+1)&this.qMask;
}
}
}
return 1;
}
const Lp=L+1;
const S=Lp-meta.totalW;
if (S<0)return 0;
const pw=this.prefW;
pw[0]=0;
for (let i=0;i<L;i++){
const v=grid[cells[i]];
line[i]=v;
pw[i+1]=pw[i]+(v===WHITE?1:0);
}
line[L]=WHITE;
pw[Lp]=pw[L]+1;
const stride=S+1;
const F=this.dpF;
const B=this.dpB;
const lo=meta.lo;
F[0]=1;
for (let s=1;s<=S;s++)F[s]=line[s-1]!==BLACK?F[s-1]:0;
for (let j=0;j<K;j++){
const cj=clues[j];
const loJ=lo[j];
const rowCur=j*stride;
const rowNext=rowCur+stride;
for (let s=0;s<=S;s++){
const p=loJ+s;
const endBlack=p+cj;
if (line[endBlack]===BLACK){
F[rowNext+s]=0;
}else {
let ways=s>0?F[rowNext+s-1]:0;
if (pw[endBlack]===pw[p])ways+=F[rowCur+s];
F[rowNext+s]=ways;
}
}
}
const totalWays=F[K*stride+S];
if (totalWays===0)return 0;
const cw=this.canW;
const db=this.diffB;
for (let i=0;i<L;i++){
cw[i]=0;
db[i]=0;
}
db[L]=0;
const rowK=K*stride;
const loK=lo[K];
B[rowK+S]=1;
for (let s=S-1;s>=0;s--){
const y=loK+s;
const bVal=line[y]!==BLACK?B[rowK+s+1]:0;
B[rowK+s]=bVal;
if (bVal>0&&F[rowK+s]>0)cw[y-1]=1;
}
for (let j=K-1;j>=0;j--){
const cj=clues[j];
const loJ=lo[j];
const rowCur=j*stride;
const rowNext=rowCur+stride;
for (let s=S;s>=0;s--){
const fVal=F[rowCur+s];
if (fVal===0){
B[rowCur+s]=0;
continue;
}
const p=loJ+s;
const endBlack=p+cj;
let bVal=s<S&&line[p]!==BLACK?B[rowCur+s+1]:0;
if (line[endBlack]!==BLACK&&pw[endBlack]===pw[p]){
const bNext=B[rowNext+s];
bVal+=bNext;
if (bNext>0){
db[p]++;
db[endBlack]--;
}
}
B[rowCur+s]=bVal;
if (p>0&&bVal>0)cw[p-1]=1;
}
}
let runB=0;
for (let i=0;i<L;i++){
runB+=db[i];
if (line[i]===UNKNOWN){
const bOk=runB>0;
const wOk=cw[i]!==0;
if (!bOk&&!wOk)return 0;
if (bOk!==wOk){
const cellIdx=cells[i];
grid[cellIdx]=bOk?BLACK:WHITE;
this.trail[this.tTop++]=cellIdx;
const ol=orth[i];
if (this.inQ[ol]===0){
this.inQ[ol]=1;
this.queue[qTailRef.tail]=ol;
qTailRef.tail=(qTailRef.tail+1)&this.qMask;
}
}
}
}
return totalWays;
}
bcjrLine(lineId,grid,damp,att,markNextDirty){
if (this.lCfg[lineId]===1)return 0;
const meta=this.lines[lineId];
const L=meta.len;
const clues=meta.clues;
const K=clues.length;
const cells=meta.cells;
const orth=meta.orth;
const srcMsg=meta.isRow?this.mCR:this.mRC;
const dstMsg=meta.isRow?this.mRC:this.mCR;
if (K===0){
for (let i=0;i<L;i++){
const idx=cells[i];
if (grid[idx]===BLACK)return -1;
dstMsg[idx]=-18;
this.pLLR[idx]=-36;
}
return 0;
}
const Lp=L+1;
const S=Lp-meta.totalW;
if (S<0)return -1;
const maxIn=Math.min(8.8,600/L);
const line=this.lBuf;
const pw=this.prefW;
const po=this.prefO;
const ipo=this.invPO;
const inL=this.inLLR;
pw[0]=0;
po[0]=1;
ipo[0]=1;
let logSum=0;
let hasUnk=false;
for (let i=0;i<L;i++){
const idx=cells[i];
const v=grid[idx];
line[i]=v;
pw[i+1]=pw[i]+(v===WHITE?1:0);
if (v===UNKNOWN){
hasUnk=true;
let u=srcMsg[idx]*att;
if (u>maxIn)u=maxIn;
else if (u<-maxIn)u=-maxIn;
inL[i]=u;
if (u===0){
po[i+1]=po[i];
ipo[i+1]=ipo[i];
}else {
logSum+=u;
const e=Math.exp(logSum);
po[i+1]=e;
ipo[i+1]=1/e;
}
}else {
inL[i]=0;
po[i+1]=po[i];
ipo[i+1]=ipo[i];
}
}
if (!hasUnk)return 0;
this.steps++;
line[L]=WHITE;
pw[Lp]=pw[L]+1;
po[Lp]=po[L];
ipo[Lp]=ipo[L];
const stride=S+1;
const F=this.dpF;
const B=this.dpB;
const lo=meta.lo;
F[0]=1;
for (let s=1;s<=S;s++)F[s]=line[s-1]!==BLACK?F[s-1]:0;
for (let j=0;j<K;j++){
const cj=clues[j];
const loJ=lo[j];
const rowCur=j*stride;
const rowNext=rowCur+stride;
for (let s=0;s<=S;s++){
const p=loJ+s;
const eb=p+cj;
if (line[eb]===BLACK){
F[rowNext+s]=0;
}else {
let ways=s>0?F[rowNext+s-1]:0;
if (pw[eb]===pw[p])ways+=F[rowCur+s]*(po[eb]*ipo[p]);
F[rowNext+s]=ways;
}
}
}
const tot=F[K*stride+S];
if (!(tot>0))return -1;
const zb=this.zB;
const zw=this.zW;
for (let i=0;i<=L;i++){
zb[i]=0;
zw[i]=0;
}
const rowK=K*stride;
const loK=lo[K];
B[rowK+S]=1;
for (let s=S-1;s>=0;s--){
const y=loK+s;
const bVal=line[y]!==BLACK?B[rowK+s+1]:0;
B[rowK+s]=bVal;
const fVal=F[rowK+s];
if (bVal>0&&fVal>0)zw[y-1]+=fVal*bVal;
}
for (let j=K-1;j>=0;j--){
const cj=clues[j];
const loJ=lo[j];
const rowCur=j*stride;
const rowNext=rowCur+stride;
for (let s=S;s>=0;s--){
const fVal=F[rowCur+s];
if (fVal===0){
B[rowCur+s]=0;
continue;
}
const p=loJ+s;
const eb=p+cj;
let bVal=s<S&&line[p]!==BLACK?B[rowCur+s+1]:0;
if (line[eb]!==BLACK&&pw[eb]===pw[p]){
const bn=B[rowNext+s]*(po[eb]*ipo[p]);
bVal+=bn;
if (bn>0){
const w=fVal*bn;
for (let t=p;t<eb;t++)zb[t]+=w;
}
}
B[rowCur+s]=bVal;
if (p>0&&bVal>0)zw[p-1]+=fVal*bVal;
}
}
let maxDiff=0;
const keep=1-damp;
for (let i=0;i<L;i++){
const idx=cells[i];
if (line[i]===BLACK){
dstMsg[idx]=18;
this.pLLR[idx]=36;
}else if (line[i]===WHITE){
dstMsg[idx]=-18;
this.pLLR[idx]=-36;
}else {
const b=zb[i];
const w=zw[i];
if (b<=0&&w<=0)return -1;
let ext;
if (w<=0)ext=18;
else if (b<=0)ext=-18;
else {
ext=Math.log(b/w)-inL[i];
if (ext>16)ext=16;
else if (ext<-16)ext=-16;
}
const prev=dstMsg[idx];
const updated=damp*ext+keep*prev;
const diff=Math.abs(updated-prev);
if (diff>maxDiff)maxDiff=diff;
if (markNextDirty&&diff>0.008){
this.bpNext[orth[i]]=1;
}
dstMsg[idx]=updated;
this.pLLR[idx]=(updated+srcMsg[idx])*att;
}
}
return maxDiff;
}
runBP(grid,sweeps,damp,att,resetMsgs){
if (resetMsgs){
for (let i=0;i<this.N;i++){
const v=grid[i];
const m=v===BLACK?18:v===WHITE?-18:0;
this.mRC[i]=m;
this.mCR[i]=m;
this.pLLR[i]=m*2;
}
this.bpD.fill(1);
}else {
this.bpD.fill(1);
}
for (let it=0;it<sweeps;it++){
if (this.steps>=this.maxSteps)break;
let maxDiff=0;
this.bpNext.fill(0);
for (let r=0;r<this.H;r++){
if (!this.bpD[r])continue;
const d=this.bcjrLine(r,grid,damp,att,true);
if (d<0)return false;
if (d>maxDiff)maxDiff=d;
}
for (let c=this.H;c<this.nLines;c++){
if (!this.bpD[c]&&!this.bpNext[c])continue;
const d=this.bcjrLine(c,grid,damp,att,true);
if (d<0)return false;
if (d>maxDiff)maxDiff=d;
}
for (let r=0;r<this.H;r++)this.bpD[r]=this.bpNext[r];
for (let c=this.H;c<this.nLines;c++)this.bpD[c]=0;
if (it>=2&&maxDiff<0.008)break;
}
return true;
}
clearQueue(head,tail){
let h=head;
while (h!==tail){
this.inQ[this.queue[h]]=0;
h=(h+1)&this.qMask;
}
}
undoTrail(grid,targetTop){
while (this.tTop>targetTop){
grid[this.trail[--this.tTop]]=UNKNOWN;
}
}
propQ(grid,qTail,updateConfigs){
let qHead=0;
const qTailRef={tail:qTail};
while (qHead!==qTailRef.tail){
const lineId=this.queue[qHead];
qHead=(qHead+1)&this.qMask;
this.inQ[lineId]=0;
const ways=this.solveLine(lineId,grid,qTailRef);
if (ways===0){
this.clearQueue(qHead,qTailRef.tail);
return false;
}
if (updateConfigs)this.lCfg[lineId]=ways;
}
return true;
}
propAll(grid){
for (let i=0;i<this.nLines;i++){
this.queue[i]=i;
this.inQ[i]=1;
}
return this.propQ(grid,this.nLines,true);
}
enqCell(cellIdx,qTail){
const r=this.cRow[cellIdx];
if (this.inQ[r]===0){
this.inQ[r]=1;
this.queue[qTail]=r;
qTail=(qTail+1)&this.qMask;
}
const c=this.cCol[cellIdx];
if (this.inQ[c]===0){
this.inQ[c]=1;
this.queue[qTail]=c;
qTail=(qTail+1)&this.qMask;
}
return qTail;
}
trySnap(grid){
const cand=this.tVal;
for (let i=0;i<this.N;i++){
const v=grid[i];
cand[i]=v!==UNKNOWN?v:this.pLLR[i]>=0?BLACK:WHITE;
}
if (verify(this.puzzle,cand)){
grid.set(cand.subarray(0,this.N));
this.recordBest(grid,this.N);
return true;
}
return false;
}
dualProbe(grid,idx,prefColor){
const oppColor=prefColor===BLACK?WHITE:BLACK;
const baseTop=this.tTop;
grid[idx]=oppColor;
this.trail[this.tTop++]=idx;
const okOpp=this.propQ(grid,this.enqCell(idx,0),false);
if (!okOpp){
this.undoTrail(grid,baseTop);
grid[idx]=prefColor;
this.trail[this.tTop++]=idx;
if (!this.propQ(grid,this.enqCell(idx,0),true)){
return {code:-1,delta:0,gainProd:0};
}
return {code:1,delta:this.tTop-baseTop,gainProd:0};
}
const gainOpp=this.tTop-baseTop;
const extraOpp=gainOpp-1;
for (let k=0;k<extraOpp;k++){
const u=this.trail[baseTop+1+k];
this.tIdx[k]=u;
this.tVal[k]=grid[u];
}
this.undoTrail(grid,baseTop);
grid[idx]=prefColor;
this.trail[this.tTop++]=idx;
const okPref=this.propQ(grid,this.enqCell(idx,0),false);
if (!okPref){
this.undoTrail(grid,baseTop);
grid[idx]=oppColor;
this.trail[this.tTop++]=idx;
let qFix=this.enqCell(idx,0);
for (let k=0;k<extraOpp;k++){
const u=this.tIdx[k];
if (grid[u]===UNKNOWN){
grid[u]=this.tVal[k];
this.trail[this.tTop++]=u;
qFix=this.enqCell(u,qFix);
}
}
if (!this.propQ(grid,qFix,true)){
return {code:-1,delta:0,gainProd:0};
}
return {code:2,delta:this.tTop-baseTop,gainProd:0};
}
const gainPref=this.tTop-baseTop;
let commonCount=0;
for (let k=0;k<extraOpp;k++){
const u=this.tIdx[k];
const v=this.tVal[k];
if (grid[u]===v){
this.cmIdx[commonCount]=u;
this.cmVal[commonCount]=v;
commonCount++;
}
}
this.undoTrail(grid,baseTop);
if (commonCount>0){
let qCommon=0;
for (let k=0;k<commonCount;k++){
const u=this.cmIdx[k];
if (grid[u]===UNKNOWN){
grid[u]=this.cmVal[k];
this.trail[this.tTop++]=u;
qCommon=this.enqCell(u,qCommon);
}
}
if (qCommon>0){
if (!this.propQ(grid,qCommon,true)){
return {code:-1,delta:0,gainProd:0};
}
return {code:1,delta:this.tTop-baseTop,gainProd:gainOpp*gainPref};
}
}
const prod=gainOpp*gainPref+0.25*(gainOpp+gainPref);
return {code:0,delta:0,gainProd:prod};
}
getCands(grid,unk,maxCands,useBeliefOrder,out){
out.length=0;
const sk=this.sKey;
if (maxCands*2<unk&&unk>280){
const lo=this.lOrd;
const lc=this.lCfg;
for (let i=1;i<this.nLines;i++){
const v=lo[i];
const wv=lc[v]>1?lc[v]:1e300;
let j=i-1;
while (j>=0){
const u=lo[j];
const wu=lc[u]>1?lc[u]:1e300;
if (wu<=wv)break;
lo[j+1]=u;
j--;
}
lo[j+1]=v;
}
const stamp=++this.stamp;
const targetPool=maxCands*2;
for (let li=0;li<this.nLines&&out.length<targetPool;li++){
const lid=lo[li];
if (lc[lid]<=1)continue;
const cells=this.lines[lid].cells;
for (let k=0;k<cells.length;k++){
const idx=cells[k];
if (grid[idx]===UNKNOWN&&this.seen[idx]!==stamp){
this.seen[idx]=stamp;
out.push(idx);
}
}
}
}else {
for (let i=0;i<this.N;i++){
if (grid[i]===UNKNOWN)out.push(i);
}
}
for (let k=0;k<out.length;k++){
const i=out[k];
const y=this.cRow[i];
const xCol=this.cCol[i];
const minW=Math.min(this.lCfg[y],this.lCfg[xCol]);
const tightBonus=minW<=64?(65-minW)*8:120/(4+minW*0.01);
if (useBeliefOrder){
sk[i]=tightBonus+Math.abs(this.pLLR[i])*4;
}else {
const x=i-y*this.W;
let adj=0;
if (x===0||grid[i-1]!==UNKNOWN)adj++;
if (x+1===this.W||grid[i+1]!==UNKNOWN)adj++;
if (y===0||grid[i-this.W]!==UNKNOWN)adj++;
if (y+1===this.H||grid[i+this.W]!==UNKNOWN)adj++;
sk[i]=this.act[i]+tightBonus+adj*4;
}
}
out.sort((a,b)=>{
const d=sk[b]-sk[a];
return d!==0?d:a-b;
});
}
probe(
grid,
knownIn,
maxCands,
maxPasses,
stepBudget,
useBeliefOrder
){
let known=knownIn;
const stepDeadline=Math.min(this.maxSteps,this.steps+stepBudget);
const candidates=[];
let bestPivot=-1;
let bestLookahead=-1;
for (let pass=0;pass<maxPasses;pass++){
if (this.steps>=stepDeadline)break;
this.recordBest(grid,known);
if (known===this.N){
return {status:verify(this.puzzle,grid)?'solved':'contradiction',known,bestPivot:-1};
}
this.getCands(grid,this.N-known,maxCands,useBeliefOrder,candidates);
const limit=Math.min(candidates.length,maxCands);
let fixedInPass=0;
bestPivot=-1;
bestLookahead=-1;
for (let ci=0;ci<limit;ci++){
if (this.steps>=stepDeadline)break;
const idx=candidates[ci];
if (grid[idx]!==UNKNOWN)continue;
this.tTop=0;
const pref=this.pLLR[idx]>=0?BLACK:WHITE;
const pr=this.dualProbe(grid,idx,pref);
if (pr.code===-1){
return {status:'contradiction',known,bestPivot:-1};
}
if (pr.delta>0){
this.act[idx]=this.act[idx]*0.8+20;
known+=pr.delta;
fixedInPass+=pr.delta;
this.recordBest(grid,known);
if (known===this.N){
return {status:verify(this.puzzle,grid)?'solved':'contradiction',known,bestPivot:-1};
}
continue;
}
this.act[idx]=this.act[idx]*0.7+pr.gainProd;
const y=this.cRow[idx];
const xCol=this.cCol[idx];
const minW=Math.min(this.lCfg[y],this.lCfg[xCol]);
const score=pr.gainProd+(minW<=64?12:2);
if (score>bestLookahead){
bestLookahead=score;
bestPivot=idx;
}
}
if (fixedInPass===0)break;
}
return {status:'ok',known,bestPivot};
}
endgameDFS(grid,knownIn,depth,deadline){
if (this.steps>=deadline||this.steps>=this.maxSteps)return false;
let known=knownIn;
this.recordBest(grid,known);
if (known===this.N)return verify(this.puzzle,grid);
const unk=this.N-known;
const rem=Math.min(deadline,this.maxSteps)-this.steps;
if (rem>300){
const pRes=this.probe(grid,known,Math.min(unk,140),2,Math.min(rem>>2,8000),true);
if (pRes.status==='contradiction')return false;
if (pRes.status==='solved')return true;
known=pRes.known;
}
if (!this.runBP(grid,4,0.56,0.92,false))return false;
if (this.trySnap(grid))return true;
let bestCell=-1;
let bestScore=-1e9;
for (let i=0;i<this.N;i++){
if (grid[i]!==UNKNOWN)continue;
const rw=this.lCfg[this.cRow[i]];
const cw=this.lCfg[this.cCol[i]];
const minW=Math.min(rw>1?rw:1e9,cw>1?cw:1e9);
const s=(minW<=64?(65-minW)*2.5:0)+Math.abs(this.pLLR[i]);
if (s>bestScore){
bestScore=s;
bestCell=i;
}
}
if (bestCell===-1)return verify(this.puzzle,grid);
const c1=this.pLLR[bestCell]>=0?BLACK:WHITE;
const c2=c1===BLACK?WHITE:BLACK;
const slot=this.getSlot(depth);
slot.grid.set(grid);
slot.configs.set(this.lCfg);
slot.rToC.set(this.mRC);
slot.cToR.set(this.mCR);
slot.post.set(this.pLLR);
this.tTop=0;
grid[bestCell]=c1;
this.trail[this.tTop++]=bestCell;
if (this.propQ(grid,this.enqCell(bestCell,0),true)){
const nk=known+this.tTop;
this.recordBest(grid,nk);
if (nk===this.N&&verify(this.puzzle,grid))return true;
if (this.endgameDFS(grid,nk,depth+1,deadline))return true;
}
if (this.steps>=deadline||this.steps>=this.maxSteps)return false;
grid.set(slot.grid);
this.lCfg.set(slot.configs);
this.mRC.set(slot.rToC);
this.mCR.set(slot.cToR);
this.pLLR.set(slot.post);
this.tTop=0;
grid[bestCell]=c2;
this.trail[this.tTop++]=bestCell;
if (this.propQ(grid,this.enqCell(bestCell,0),true)){
const nk=known+this.tTop;
this.recordBest(grid,nk);
if (nk===this.N&&verify(this.puzzle,grid))return true;
if (this.endgameDFS(grid,nk,depth+1,deadline))return true;
}
return false;
}
dfsBelief(
grid,
knownIn,
depth,
beliefAttempt,
damp,
att,
deadline
){
if (this.steps>=deadline||this.steps>=this.maxSteps)return false;
let known=knownIn;
this.recordBest(grid,known);
if (known===this.N)return verify(this.puzzle,grid);
const unk=this.N-known;
if (unk<=220){
const rem=Math.min(deadline,this.maxSteps)-this.steps;
if (rem>400){
const pRes=this.probe(grid,known,Math.min(unk,120),2,Math.min(rem>>2,5000),true);
if (pRes.status==='contradiction')return false;
if (pRes.status==='solved')return true;
known=pRes.known;
}
}
if (depth>0&&(depth<=10||(depth&3)===0||unk<=350)){
if (!this.runBP(grid,depth<=4?3:2,damp,att,false))return false;
if (this.trySnap(grid))return true;
}
if (this.steps>=deadline||this.steps>=this.maxSteps)return false;
let bestLine=-1;
let minWays=Infinity;
for (let l=0;l<this.nLines;l++){
const w=this.lCfg[l];
if (w>1&&w<minWays){
const cs=this.lines[l].cells;
for (let i=0;i<cs.length;i++){
if (grid[cs[i]]===UNKNOWN){
minWays=w;
bestLine=l;
break;
}
}
}
}
let cell=-1;
if (bestLine!==-1&&minWays<=48){
const meta=this.lines[bestLine];
let bestScore=-Infinity;
for (let i=0;i<meta.len;i++){
const idx=meta.cells[i];
if (grid[idx]!==UNKNOWN)continue;
const ow=Math.max(2,this.lCfg[meta.orth[i]]);
const s=Math.abs(this.pLLR[idx])+(ow<=64?10:1)+this.confSc[idx];
if (s>bestScore){
bestScore=s;
cell=idx;
}
}
}else {
let bestScore=-Infinity;
const diversify=beliefAttempt>0&&depth<10;
const freq=beliefAttempt*13+7;
for (let i=0;i<this.N;i++){
if (grid[i]===UNKNOWN){
let s=Math.abs(this.pLLR[i]);
if (diversify)s+=1.5*Math.sin((i+1)*freq)-this.confSc[i]*1.2;
if (s>bestScore){
bestScore=s;
cell=i;
}
}
}
}
if (cell===-1)return verify(this.puzzle,grid);
const firstVal=this.pLLR[cell]>=0?BLACK:WHITE;
const secondVal=firstVal===BLACK?WHITE:BLACK;
const slot=this.getSlot(depth);
slot.grid.set(grid);
slot.configs.set(this.lCfg);
slot.rToC.set(this.mRC);
slot.cToR.set(this.mCR);
slot.post.set(this.pLLR);
this.tTop=0;
grid[cell]=firstVal;
this.trail[this.tTop++]=cell;
if (this.propQ(grid,this.enqCell(cell,0),true)){
const nk=known+this.tTop;
this.recordBest(grid,nk);
if (nk===this.N&&verify(this.puzzle,grid))return true;
if (this.dfsBelief(grid,nk,depth+1,beliefAttempt,damp,att,deadline))return true;
if (depth<12)this.confSc[cell]+=1/(1+depth*0.5);
}else {
this.confSc[cell]+=2;
}
if (this.steps>=deadline||this.steps>=this.maxSteps)return false;
grid.set(slot.grid);
this.lCfg.set(slot.configs);
this.mRC.set(slot.rToC);
this.mCR.set(slot.cToR);
this.pLLR.set(slot.post);
this.tTop=0;
grid[cell]=secondVal;
this.trail[this.tTop++]=cell;
if (this.propQ(grid,this.enqCell(cell,0),true)){
const nk=known+this.tTop;
this.recordBest(grid,nk);
if (nk===this.N&&verify(this.puzzle,grid))return true;
if (this.dfsBelief(grid,nk,depth+1,beliefAttempt,damp,att,deadline))return true;
}else {
this.confSc[cell]+=2;
}
return false;
}
runBPGD(
grid,
knownIn,
damp,
att,
batchMax,
strictTight,
phase,
maxBacktracks,
deadline
){
let known=knownIn;
if (!this.runBP(grid,55,damp,att,true))return false;
if (this.trySnap(grid))return true;
const checkpoints=[];
let backtracksLeft=maxBacktracks;
let round=0;
const order=[];
const backtrack=()=>{
while (backtracksLeft>0&&checkpoints.length>0&&this.steps<deadline&&this.steps<this.maxSteps){
backtracksLeft--;
let pick=checkpoints.length-1;
let minC=checkpoints[pick].conf;
const from =Math.max(0,checkpoints.length-8);
for (let i=from ;i<checkpoints.length;i++){
if (checkpoints[i].conf<minC){
minC=checkpoints[i].conf;
pick=i;
}
}
const cp=checkpoints[pick];
checkpoints.length=pick;
grid.set(cp.grid);
this.lCfg.set(cp.configs);
this.mRC.set(cp.rToC);
this.mCR.set(cp.cToR);
this.pLLR.set(cp.post);
known=cp.known;
this.tTop=0;
grid[cp.cell]=cp.altVal;
this.trail[this.tTop++]=cp.cell;
if (this.propQ(grid,this.enqCell(cp.cell,0),true)){
known+=this.tTop;
this.recordBest(grid,known);
if (known===this.N&&verify(this.puzzle,grid))return true;
if (this.runBP(grid,8,damp,att,false)){
if (this.trySnap(grid)){
known=this.N;
return true;
}
return true;
}
}
}
return false;
};
while (this.steps<deadline&&this.steps<this.maxSteps){
if (known===this.N)return verify(this.puzzle,grid);
if (this.N-known<=260){
if (this.endgameDFS(grid,known,0,Math.min(deadline,this.steps+45_000)))return true;
if (!backtrack())return false;
if (known===this.N&&verify(this.puzzle,grid))return true;
continue;
}
order.length=0;
const p=this.pLLR;
const sk=this.sKey;
let targetBatch=1;
let topConf=0;
let tightLine=-1;
let minWays=1e300;
if (strictTight){
for (let l=0;l<this.nLines;l++){
const w=this.lCfg[l];
if (w>1&&w<minWays){
const cs=this.lines[l].cells;
for (let i=0;i<cs.length;i++){
if (grid[cs[i]]===UNKNOWN){
minWays=w;
tightLine=l;
break;
}
}
}
}
}
if (strictTight&&tightLine!==-1&&minWays<=48){
const meta=this.lines[tightLine];
for (let i=0;i<meta.len;i++){
const idx=meta.cells[i];
if (grid[idx]===UNKNOWN){
order.push(idx);
const ow=this.lCfg[meta.orth[i]];
sk[idx]=Math.abs(p[idx])+(ow>1&&ow<=64?8:0);
}
}
order.sort((a,b)=>{
const d=sk[b]-sk[a];
return d!==0?d:a-b;
});
topConf=order.length>0?Math.abs(p[order[0]]):0;
targetBatch=1;
}else {
for (let i=0;i<this.N;i++){
if (grid[i]===UNKNOWN)order.push(i);
}
if (order.length===0)return verify(this.puzzle,grid);
const perturb=phase>0&&round<8;
const freq=phase*29+13+round*7;
for (let k=0;k<order.length;k++){
const idx=order[k];
const rw=this.lCfg[this.cRow[idx]];
const cw=this.lCfg[this.cCol[idx]];
const mw=Math.min(rw>1?rw:1e9,cw>1?cw:1e9);
const tb=mw<=32?(36-mw)*0.6:0;
sk[idx]=Math.abs(p[idx])+tb+(perturb?1.15*Math.sin((idx+1)*freq):0);
}
order.sort((a,b)=>{
const d=sk[b]-sk[a];
return d!==0?d:a-b;
});
topConf=Math.abs(p[order[0]]);
targetBatch=topConf>6?batchMax:topConf>2.5?Math.max(1,batchMax>>1):1;
}
this.rUse.fill(0);
this.cUse.fill(0);
let picked=0;
let hitContra=false;
for (let k=0;k<order.length&&picked<targetBatch;k++){
if (this.steps>=deadline||this.steps>=this.maxSteps)break;
const idx=order[k];
if (grid[idx]!==UNKNOWN)continue;
const conf=Math.abs(p[idx]);
if (picked>0&&conf<2.0)break;
const r=this.cRow[idx];
const c=this.cCol[idx]-this.H;
if (this.rUse[r]||this.cUse[c])continue;
const pref=p[idx]>=0?BLACK:WHITE;
const opp=pref===BLACK?WHITE:BLACK;
this.tTop=0;
const pr=this.dualProbe(grid,idx,pref);
if (pr.code===-1){
hitContra=true;
break;
}
if (pr.code===2){
known+=pr.delta;
this.recordBest(grid,known);
if (known===this.N&&verify(this.puzzle,grid))return true;
picked++;
break;
}
if (pr.code===1){
known+=pr.delta;
this.recordBest(grid,known);
if (known===this.N&&verify(this.puzzle,grid))return true;
if (grid[idx]!==UNKNOWN){
this.rUse[r]=1;
this.cUse[c]=1;
picked++;
continue;
}
}
if ((picked===0||conf<8.0)&&checkpoints.length<28){
checkpoints.push({
grid:grid.slice(),
configs:this.lCfg.slice(),
rToC:this.mRC.slice(),
cToR:this.mCR.slice(),
post:this.pLLR.slice(),
known,
cell:idx,
altVal:opp,
conf,
});
}
this.rUse[r]=1;
this.cUse[c]=1;
this.tTop=0;
grid[idx]=pref;
this.trail[this.tTop++]=idx;
if (!this.propQ(grid,this.enqCell(idx,0),true)){
hitContra=true;
break;
}
known+=this.tTop;
this.recordBest(grid,known);
if (known===this.N&&verify(this.puzzle,grid))return true;
picked++;
}
if (hitContra){
if (!backtrack())return false;
if (known===this.N&&verify(this.puzzle,grid))return true;
continue;
}
const sweeps=topConf>7?3:topConf>3?5:7;
if (!this.runBP(grid,sweeps,damp,att,false)){
if (!backtrack())return false;
if (known===this.N&&verify(this.puzzle,grid))return true;
continue;
}
if (this.trySnap(grid))return true;
round++;
}
return known===this.N&&verify(this.puzzle,grid);
}
fbCell(grid){
let bestLine=-1;
let minWays=Infinity;
for (let l=0;l<this.nLines;l++){
const w=this.lCfg[l];
if (w>1&&w<minWays){
const cells=this.lines[l].cells;
for (let i=0;i<cells.length;i++){
if (grid[cells[i]]===UNKNOWN){
minWays=w;
bestLine=l;
break;
}
}
}
}
if (bestLine!==-1){
const meta=this.lines[bestLine];
let bestCell=-1;
let bestScore=-Infinity;
for (let i=0;i<meta.len;i++){
const idx=meta.cells[i];
if (grid[idx]!==UNKNOWN)continue;
const ow=Math.max(2,this.lCfg[meta.orth[i]]);
const s=this.act[idx]+(ow<=64?25:2);
if (s>bestScore){
bestScore=s;
bestCell=idx;
}
}
if (bestCell!==-1)return bestCell;
}
for (let i=0;i<this.N;i++){
if (grid[i]===UNKNOWN)return i;
}
return 0;
}
dfsLookahead(grid,knownIn,depth,stepDeadline){
if (this.steps>=stepDeadline||this.steps>=this.maxSteps)return false;
let known=knownIn;
this.recordBest(grid,known);
if (known===this.N)return verify(this.puzzle,grid);
const rem=Math.min(stepDeadline,this.maxSteps)-this.steps;
let cell=-1;
if (rem>500){
const maxCands=depth<=2?160:depth<=8?84:44;
const maxPasses=depth<=2?3:2;
const budget=Math.min(rem>>2,maxCands*18);
const res=this.probe(grid,known,maxCands,maxPasses,budget,false);
if (res.status==='contradiction')return false;
if (res.status==='solved')return true;
known=res.known;
cell=res.bestPivot;
}
if (this.steps>=stepDeadline||this.steps>=this.maxSteps)return false;
if (cell===-1||grid[cell]!==UNKNOWN){
cell=this.fbCell(grid);
}
const firstVal=this.pLLR[cell]>=0?BLACK:WHITE;
const secondVal=firstVal===BLACK?WHITE:BLACK;
const slot=this.getSlot(depth);
slot.grid.set(grid);
slot.configs.set(this.lCfg);
this.tTop=0;
grid[cell]=firstVal;
this.trail[this.tTop++]=cell;
if (this.propQ(grid,this.enqCell(cell,0),true)){
const nextKnown=known+this.tTop;
this.recordBest(grid,nextKnown);
if (nextKnown===this.N&&verify(this.puzzle,grid))return true;
if (this.dfsLookahead(grid,nextKnown,depth+1,stepDeadline))return true;
}else {
this.act[cell]=this.act[cell]*0.8+15;
}
if (this.steps>=stepDeadline||this.steps>=this.maxSteps)return false;
grid.set(slot.grid);
this.lCfg.set(slot.configs);
this.tTop=0;
grid[cell]=secondVal;
this.trail[this.tTop++]=cell;
if (this.propQ(grid,this.enqCell(cell,0),true)){
const nextKnown=known+this.tTop;
this.recordBest(grid,nextKnown);
if (nextKnown===this.N&&verify(this.puzzle,grid))return true;
if (this.dfsLookahead(grid,nextKnown,depth+1,stepDeadline))return true;
}else {
this.act[cell]=this.act[cell]*0.8+15;
}
return false;
}
solve(){
const baseGrid=new Uint8Array(this.N);
this.tTop=0;
if (!this.propAll(baseGrid)){
return this.bestG;
}
let rootKnown=this.tTop;
this.recordBest(baseGrid,rootKnown);
if (rootKnown===this.N&&verify(this.puzzle,baseGrid)){
return this.bestG;
}
const initSweeps=this.N<=1000?24:44;
if (!this.runBP(baseGrid,initSweeps,0.56,1.0,true)){
return this.bestG;
}
if (this.trySnap(baseGrid)){
return this.bestG;
}
const rootProbeBudget=Math.min(this.maxSteps>>3,Math.max(12_000,this.N*10));
const rootProbe=this.probe(baseGrid,rootKnown,this.N,5,rootProbeBudget,false);
if (rootProbe.status==='contradiction')return this.bestG;
if (rootProbe.status==='solved')return this.bestG;
rootKnown=rootProbe.known;
const topPivot=rootProbe.bestPivot;
const schedule=[
[0.55,1.00,14,false],
[0.52,0.86,12,false],
[0.58,0.94,12,true],
[0.48,0.72,10,true],
[0.50,0.82,10,false],
[0.54,1.00,12,true],
[0.46,0.64,8,false],
[0.50,0.86,10,true],
];
const rootSnapshot=baseGrid.slice();
const rootConfigs=this.lCfg.slice();
const workGrid=new Uint8Array(this.N);
if (this.steps<this.maxSteps){
workGrid.set(rootSnapshot);
this.lCfg.set(rootConfigs);
const openSlice=this.N<=2600?90_000:105_000;
const fastDeadline=Math.min(this.maxSteps,this.steps+openSlice);
if (this.runBP(workGrid,18,0.55,1.0,true)){
if (this.trySnap(workGrid))return this.bestG;
if (this.dfsBelief(workGrid,rootKnown,0,0,0.55,1.0,fastDeadline)){
return this.bestG;
}
}
}
let slice=this.N<=2500?90_000:135_000;
let attempt=0;
let bpgdIdx=0;
let dfsAttempt=1;
while (this.steps<this.maxSteps){
workGrid.set(rootSnapshot);
this.lCfg.set(rootConfigs);
const deadline=Math.min(this.maxSteps,this.steps+slice);
if (this.N<=2600&&attempt%3===1){
if (!this.runBP(workGrid,12,0.55,0.92,true))break;
if (this.dfsLookahead(workGrid,rootKnown,1,deadline)){
return this.bestG;
}
}else if (this.N<=2600&&attempt%3===2){
if (!this.runBP(workGrid,22,0.50,0.90,true))break;
if (this.trySnap(workGrid))return this.bestG;
if (this.dfsBelief(workGrid,rootKnown,0,dfsAttempt++,0.50,0.90,deadline)){
return this.bestG;
}
}else if (attempt>0&&attempt%5===4&&this.N>2600){
if ((dfsAttempt&1)===1){
if (!this.runBP(workGrid,14,0.55,0.90,true))break;
if (this.dfsLookahead(workGrid,rootKnown,1,deadline)){
return this.bestG;
}
}else {
if (!this.runBP(workGrid,24,0.48,0.90,true))break;
if (this.trySnap(workGrid))return this.bestG;
if (this.dfsBelief(workGrid,rootKnown,0,dfsAttempt,0.48,0.90,deadline)){
return this.bestG;
}
}
dfsAttempt++;
}else {
let startKnown=rootKnown;
if (bpgdIdx>=6&&topPivot!==-1&&workGrid[topPivot]===UNKNOWN&&bpgdIdx%3!==0){
const branchVal=bpgdIdx%3===1?BLACK:WHITE;
this.tTop=0;
workGrid[topPivot]=branchVal;
this.trail[this.tTop++]=topPivot;
if (!this.propQ(workGrid,this.enqCell(topPivot,0),true)){
bpgdIdx++;
attempt++;
continue;
}
startKnown+=this.tTop;
this.recordBest(workGrid,startKnown);
if (startKnown===this.N&&verify(this.puzzle,workGrid)){
return this.bestG;
}
}
const [damp,att,batch,strictTight]=schedule[bpgdIdx%schedule.length];
const phase=bpgdIdx===2?3:bpgdIdx;
if (this.runBPGD(workGrid,startKnown,damp,att,batch,strictTight,phase,8,deadline)){
return this.bestG;
}
bpgdIdx++;
}
attempt++;
slice=Math.min(260_000,Math.floor(slice*1.15));
}
return this.bestG;
}
}
function main(){
const inputDir=process.env.MAKEFUN_INPUT_DIR??'/input';
const outputDir=process.env.MAKEFUN_OUTPUT_DIR??'/output';
const entries=readdirSync(inputDir)
.sort()
.filter((id)=>{
try{
return statSync(join(inputDir,id)).isDirectory();
}catch{
return false;
}
});
const parsed=new Array(entries.length).fill(null);
const weights=new Array(entries.length).fill(0);
let totalWeight=0;
for (let i=0;i<entries.length;i++){
const id=entries[i];
const outDir=join(outputDir,id);
mkdirSync(outDir,{recursive:true});
try{
const text=readFileSync(join(inputDir,id,'puzzle.txt'),'utf8');
const p=parsePuzzle(text);
parsed[i]=p;
writeFileSync(join(outDir,'solution.txt'),emptyTxt(p.width,p.height));
const area=p.width*p.height;
const w=area*Math.sqrt(area);
weights[i]=w;
totalWeight+=w;
}catch{
try{
const firstLine=readFileSync(join(inputDir,id,'puzzle.txt'),'utf8').split(/\r?\n/)[0];
const [w,h]=firstLine.trim().split(/\s+/).map(Number);
if (w&&h)writeFileSync(join(outDir,'solution.txt'),emptyTxt(w,h));
}catch{
}
}
}
const TOTAL_STEP_BUDGET=4_400_000;
const HARD_GLOBAL_CAP=4_700_000;
let unusedCarry=0;
let totalUsedSteps=0;
for (let i=0;i<entries.length;i++){
const id=entries[i];
const p=parsed[i];
if (!p)continue;
const outFile=join(outputDir,id,'solution.txt');
try{
const share=totalWeight>0?Math.floor((TOTAL_STEP_BUDGET*weights[i])/totalWeight):440_000;
const minBudget=Math.max(150_000,p.width*p.height*230);
const maxCap=1_450_000;
const remGlobal=Math.max(40_000,HARD_GLOBAL_CAP-totalUsedSteps);
const instanceBudget=Math.min(maxCap,remGlobal,Math.max(minBudget,share+Math.floor(unusedCarry*0.70)));
const solver=new NonogramSolver(p,instanceBudget);
const resultGrid=solver.solve();
writeFileSync(outFile,formatGrid(p.width,p.height,resultGrid));
totalUsedSteps+=solver.steps;
if (solver.steps<share){
unusedCarry+=share-solver.steps;
}else {
unusedCarry=Math.max(0,unusedCarry-(solver.steps-share));
}
}catch{
try{
writeFileSync(outFile,emptyTxt(p.width,p.height));
}catch{
}
}
}
}
main();
