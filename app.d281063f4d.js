
const D=window.__SWD;
const Rm=6378137, OX=D.ox, OY=D.oy;
function ll(x,y){let X=(x+OX),Y=(y+OY);return [X/Rm*180/Math.PI,(2*Math.atan(Math.exp(Y/Rm))-Math.PI/2)*180/Math.PI];}
function edgeLL(g){let a=[];for(let k=0;k<g.length;k+=2)a.push(ll(g[k],g[k+1]));return a;}
function ringLL(g){let a=[];for(let k=0;k<g.length;k+=2)a.push(ll(g[k],g[k+1]));a.push(a[0]);return a;}
// routing graph
const NE=D.eu.length,NN=D.nx.length,LAM=0.2,EL=D.el,ES=D.es,EF=D.ef,EFO=D.efo,U=D.eu,V=D.ev,ESRCC=D.esrc,EFACC=D.efac,ESNN=D.esn;
const ESH=D.esh.map(function(s){var b=atob(s),a=new Uint8Array(b.length);for(var i=0;i<b.length;i++)a[i]=b.charCodeAt(i);return a;}),HR14=D.hours.indexOf(14);let HRI=HR14;  // 0917 hourly edge shade (base64 uint8 per hour, 08-18); HRI = index of the slider hour (14:00 = canonical shade_full)
let SCN={arc:true,lkw:true};  // facility scenario: unchecking Arcades / Covered linkways layer boxes removes that facility from routing (its centerline edges banned) and falls back covered edges' shade to esn (buildings+trees only)
function esh(ei){return HRI===HR14?ES[ei]:ESH[HRI][ei];}  // edge shade of the slider hour (14:00 = canonical shade_full)
function esf(ei){var s=esh(ei);return ((EFACC[ei]===3&&!SCN.arc)||(EFACC[ei]===4&&!SCN.lkw))?(HRI===HR14?ESNN[ei]:Math.min(s,Math.round(s*ESNN[ei]/Math.max(1,ES[ei])))):s;}  // facility removed: 14:00 no-facility shade; other hours scaled by the hour/14:00 shade ratio (no hourly no-facility raster)
function eban(ei){return ESRCC[ei]===1&&((EFACC[ei]===3&&!SCN.arc)||(EFACC[ei]===4&&!SCN.lkw));}
const FT={1:D.ft100,1.2:D.ft120,1.5:D.ft150,2:D.ft200};  // per-Detour-limit heat-avoiding flow (step4_4e tau-capped assignment)
function flowCur(){if(flowKind==='short')return EF;if(!D.flam)return EF;var k=String(PLAM).replace('.','p');if(D.flam[k])return D.flam[k];
 var ks=Object.keys(D.flam),best=null,bd=1e9;ks.forEach(function(s){var v=parseFloat(s.replace('p','.'));var dd=Math.abs(Math.log(v)-Math.log(PLAM));if(dd<bd){bd=dd;best=s;}});
 return best?D.flam[best]:EF;}  // paper build: fixed-lambda flow fields (step4_4f); nearest lambda level if exact one is absent
const deg=new Int32Array(NN);for(let i=0;i<NE;i++){deg[U[i]]++;deg[V[i]]++;}
const off=new Int32Array(NN+1);for(let i=0;i<NN;i++)off[i+1]=off[i]+deg[i];
const aN=new Int32Array(NE*2),aE=new Int32Array(NE*2),cu=off.slice();
for(let i=0;i<NE;i++){let a=U[i],b=V[i];aN[cu[a]]=b;aE[cu[a]++]=i;aN[cu[b]]=a;aE[cu[b]++]=i;}
const GC=300,grid=new Map();for(let i=0;i<NN;i++){let k=((D.nx[i]/GC)|0)+'_'+((D.ny[i]/GC)|0);(grid.get(k)||grid.set(k,[]).get(k)).push(i);}
function nearest(x,y){let best=-1,bd=1e18;for(let dx=-1;dx<=1;dx++)for(let dy=-1;dy<=1;dy++){let a=grid.get(((x/GC|0)+dx)+'_'+((y/GC|0)+dy));if(!a)continue;for(const i of a){let d=(D.nx[i]-x)**2+(D.ny[i]-y)**2;if(d<bd){bd=d;best=i;}}}return best;}
function haversine(a,b){var R=6371000,p=Math.PI/180,dLa=(b[1]-a[1])*p,dLo=(b[0]-a[0])*p,h=Math.sin(dLa/2)**2+Math.cos(a[1]*p)*Math.cos(b[1]*p)*Math.sin(dLo/2)**2;return 2*R*Math.asin(Math.sqrt(h));}
// any point -> perpendicular foot on nearest edge: access node (nearer junction), foot lng/lat, access metres (click->foot + foot->node)
function snapEdge(mx,my){var cx=(mx/GC)|0,cy=(my/GC)|0,seen=new Set(),best=-1,bd=1e18,bfx=0,bfy=0,bcum=0,bstart=-1,bel=0;
 for(var dx=-2;dx<=2;dx++)for(var dy=-2;dy<=2;dy++){var a=grid.get((cx+dx)+'_'+(cy+dy));if(!a)continue;
  for(const ni of a){for(var q=off[ni];q<off[ni+1];q++){var ei=aE[q];if(seen.has(ei))continue;seen.add(ei);
   var g=D.egeom[ei];var su=(g[0]-D.nx[U[ei]])**2+(g[1]-D.ny[U[ei]])**2,sv=(g[0]-D.nx[V[ei]])**2+(g[1]-D.ny[V[ei]])**2;var sN=su<=sv?U[ei]:V[ei];var cum=0;
   for(var k=0;k+3<g.length;k+=2){var axx=g[k],ayy=g[k+1],vx=g[k+2]-axx,vy=g[k+3]-ayy,L2=vx*vx+vy*vy;var t=L2>0?((mx-axx)*vx+(my-ayy)*vy)/L2:0;t=t<0?0:t>1?1:t;var px=axx+t*vx,py=ayy+t*vy,d=(mx-px)**2+(my-py)**2,sl=Math.sqrt(L2);if(d<bd){bd=d;best=ei;bfx=px;bfy=py;bcum=cum+t*sl;bstart=sN;bel=EL[ei];}cum+=sl;}
  }}}
 if(best<0)return null;
 var g=D.egeom[best],tot=0;for(var k=0;k+3<g.length;k+=2)tot+=Math.sqrt((g[k+2]-g[k])**2+(g[k+3]-g[k+1])**2);
 var duS=tot>0?(bcum/tot)*bel:0,duE=bel-duS,node,dn;if(duS<=duE){node=bstart;dn=duS;}else{node=(bstart===U[best]?V[best]:U[best]);dn=duE;}
 var fll=ll(bfx,bfy),pll=ll(mx,my);return {node:node,flng:fll[0],flat:fll[1],acc:haversine(pll,fll)+dn};}
function dij(s,t,mode,lam){const LM=(lam===undefined?LAM:lam);const dist=new Float64Array(NN).fill(1e18),pe=new Int32Array(NN).fill(-1),pn=new Int32Array(NN).fill(-1);dist[s]=0;const hd=[s],hk=[0];
 function up(i){while(i>0){let p=(i-1)>>1;if(hk[p]<=hk[i])break;[hk[p],hk[i]]=[hk[i],hk[p]];[hd[p],hd[i]]=[hd[i],hd[p]];i=p;}}
 function dn(i){let n=hd.length;for(;;){let l=2*i+1,r=l+1,m=i;if(l<n&&hk[l]<hk[m])m=l;if(r<n&&hk[r]<hk[m])m=r;if(m===i)break;[hk[m],hk[i]]=[hk[i],hk[m]];[hd[m],hd[i]]=[hd[i],hd[m]];i=m;}}
 while(hd.length){let d=hk[0],x=hd[0],L=hd.length-1;hd[0]=hd[L];hk[0]=hk[L];hd.pop();hk.pop();if(hd.length)dn(0);if(d>dist[x])continue;if(x===t)break;
  for(let p=off[x];p<off[x+1];p++){let y=aN[p],ei=aE[p];if(eban(ei))continue;let c=mode==='cool'?EL[ei]*((1-esf(ei)/100)+LM):EL[ei];let n2=d+c;if(n2<dist[y]){dist[y]=n2;pe[y]=ei;pn[y]=x;hd.push(y);hk.push(n2);up(hd.length-1);}}}
 if(dist[t]>=1e18)return null;let coords=[],eis=[],len=0,sh=0,x=t;
 while(pn[x]>=0){let ei=pe[x];eis.push(ei);len+=EL[ei];sh+=EL[ei]*esf(ei)/100;coords.push(edgeLL(D.egeom[ei]));x=pn[x];}
 eis.reverse(); return {coords:coords,len:len,shade:len>0?sh/len:0,eis:eis};}
function pathFlow(r){if(!r||!r.eis||!r.eis.length)return 0;let s=0,F=flowCur();for(let k=0;k<r.eis.length;k++)s+=F[r.eis[k]];return Math.round(s/r.eis.length);}  // avg edge flow along path under the current Detour limit = served pedestrian flow (ppl)
function facShade(r){if(!r||!r.eis||!r.eis.length)return{arc:0,lkw:0,arcM:0,lkwM:0,totM:0};let arcM=0,lkwM=0,totM=0;for(let k=0;k<r.eis.length;k++){let ei=r.eis[k],sm=EL[ei]*esf(ei)/100;totM+=sm;if(D.efac[ei]===3&&SCN.arc)arcM+=sm;else if(D.efac[ei]===4&&SCN.lkw)lkwM+=sm;}return{arcM:arcM,lkwM:lkwM,totM:totM,arc:totM>0?arcM/totM:0,lkw:totM>0?lkwM/totM:0};}  // arcade(3)/linkway(4) share of path total shade; same metric as the profile: per-edge shaded metres EL×ES/100, denominator=path total shaded metres (=shade×len)
function facLine(r){let f=facShade(r);return '<div class="mut" style="font-size:11px;margin-top:2px">Facility shade <b style="color:#d4322c" title="Arcade shade along route ~'+Math.round(f.arcM)+' m">Arcade '+Math.round(f.arc*100)+'%</b> · <b style="color:#2c7fb8" title="Covered linkway shade along route ~'+Math.round(f.lkwM)+' m">Linkway '+Math.round(f.lkw*100)+'%</b> <span style="opacity:.65">(total '+Math.round((f.arc+f.lkw)*100)+'%)</span></div>';}
let PLAM=0.2;     // paper lambda (slider): coolest = min omega = sum len*((1-shade)+PLAM)
let DETOUR=1.5;   // kept only for topology candidate filtering; NOT used by the map Coolest in this paper build. detour limit: cool path length <= shortest*DETOUR, pick the max shade-coverage path
let flowKind='cool';   // 0917 pedestrian-flow field: 'cool' = heat-avoiding routes (follows the detour limit / lambda), 'short' = shortest routes (flow_short, fixed)
function coolDetour(O,Dst,s){  // smaller lam = more shaded (more detour); within detour<=DETOUR take smallest lam = max shade coverage
 if(!s)return null;let c0=dij(O,Dst,'cool',0);            // lam=0 = pure most-shaded (longest detour)
 if(c0&&c0.len<=s.len*DETOUR+1)return c0;                 // pure-shaded already within detour limit -> use it (max coverage)
 let lo=0,hi=3.0,ch=dij(O,Dst,'cool',hi);                 // else binary-search smallest lam keeping detour <= limit
 while((!ch||ch.len>s.len*DETOUR+1)&&hi<3000){lo=hi;hi*=4;ch=dij(O,Dst,'cool',hi);}  // adaptive upper bound: grow lam until the cap is met (old fixed hi=3 could return an over-cap path at tight limits, e.g. 1x)
 if(!ch||ch.len>s.len*DETOUR+1)return s;                  // cap unreachable even at near-pure-length weighting -> Shortest itself
 let best=ch;
 for(let it=0;it<22;it++){let mid=(lo+hi)/2,c=dij(O,Dst,'cool',mid);
  if(c&&c.len<=s.len*DETOUR+1){hi=mid;best=c;}            // detour within limit -> lam can shrink (more shaded)
  else{lo=mid;}}                                          // detour over limit -> lam must grow (less detour)
 return best;}
const FACCOL={0:'#f4e7b0',1:'#8a8a8a',2:'#2e8b3d',3:'#d4322c',4:'#2c7fb8',5:'#5b4a6a'};
const FACNM={0:'Sun',1:'Building',2:'Tree',3:'Arcade',4:'Linkway',5:'Indoor'};
function profile(c,s){let P=document.getElementById('prof');
 if(!c||!c.eis||!c.eis.length){P.style.display='none';return;}
 let TOT=Math.max(c.len,(s&&s.len)||0)||1;  // shared x-axis = actual distance (Coolest, the longer one, as full scale)
 let W=567,H=126,pad=5,gx=W-2*pad,bnd=7,gp=2,ty=pad,gy0=ty+2*bnd+gp+8,gyH=H-gy0-13;window.PROF={TOT:TOT,pad:pad,gx:gx};
 function band(res,y){if(!res||!res.eis)return '';let cum=0,sv='';for(let k=0;k<res.eis.length;k++){let ei=res.eis[k],w=EL[ei]/TOT*gx,x=pad+cum/TOT*gx;let fc=D.efac[ei];if((fc===3&&!SCN.arc)||(fc===4&&!SCN.lkw))fc=1;sv+='<rect x="'+x.toFixed(1)+'" y="'+y+'" width="'+Math.max(0.4,w).toFixed(1)+'" height="'+bnd+'" fill="'+FACCOL[fc]+'" opacity="0.85"/>';cum+=EL[ei];}return sv;}
 function curve(res,col){if(!res||!res.eis)return '';let cum=0,d='';for(let k=0;k<res.eis.length;k++){let ei=res.eis[k],x0=pad+cum/TOT*gx,x1=pad+(cum+EL[ei])/TOT*gx,y=gy0+gyH-esf(ei)/100*gyH;d+=(k?'L':'M')+x0.toFixed(1)+' '+y.toFixed(1)+'L'+x1.toFixed(1)+' '+y.toFixed(1);cum+=EL[ei];}return '<path d="'+d+'" fill="none" stroke="'+col+'" stroke-width="1.6"/>';}
 let svg='<svg viewBox="0 0 '+W+' '+H+'" width="100%" height="'+H+'" preserveAspectRatio="none" style="display:block">';
 svg+=band(c,ty)+band(s,ty+bnd+gp);
 svg+='<line x1="'+pad+'" y1="'+(gy0+gyH)+'" x2="'+(W-pad)+'" y2="'+(gy0+gyH)+'" stroke="#ccc"/>'+curve(c,'#10406e')+curve(s,'#c0651a');
 if(s&&s.len<TOT){let xs=(pad+s.len/TOT*gx).toFixed(1);svg+='<line x1="'+xs+'" y1="'+ty+'" x2="'+xs+'" y2="'+(gy0+gyH)+'" stroke="#c0651a" stroke-width="0.7" stroke-dasharray="2 2" opacity="0.75"/><text x="'+xs+'" y="'+(ty-1)+'" font-size="6" fill="#c0651a" text-anchor="middle">Shortest end</text>';}
 svg+='<text x="1" y="'+(gy0+6)+'" font-size="7" fill="#777">100%</text><text x="1" y="'+(gy0+gyH)+'" font-size="7" fill="#777">0</text>';
 svg+='<text x="'+pad+'" y="'+(H-2)+'" font-size="7" fill="#777">0</text><text x="'+(W-pad)+'" y="'+(H-2)+'" font-size="7" fill="#777" text-anchor="end">'+Math.round(TOT)+' m</text>';
 svg+='<line id="pcurC" x1="-10" y1="'+ty+'" x2="-10" y2="'+(gy0+gyH)+'" stroke="#10406e" stroke-width="1.4" opacity="0.95"/><line id="pcurS" x1="-10" y1="'+ty+'" x2="-10" y2="'+(gy0+gyH)+'" stroke="#c0651a" stroke-width="1.4" opacity="0.95"/></svg>';
 let leg='';[2,4,3,1,5,0].forEach(f=>{leg+='<span style="display:inline-block;width:9px;height:9px;background:'+FACCOL[f]+';opacity:.85;margin:0 2px 0 6px;vertical-align:-1px"></span>'+FACNM[f];});
 document.getElementById('profBody').innerHTML='<div class="sec" style="margin:1px 0 2px"><b style="color:#10406e">━</b>Coolest '+Math.round(c.len)+'m <b style="color:#c0651a">━</b>Shortest '+Math.round(s.len)+'m · shade % (y) × distance in m (x)</div>'+svg+'<div style="font-size:9px;color:#555">top band = Coolest facilities, mid band = Shortest facilities &nbsp;'+leg+'</div>';
 P.style.display='block';}
// binned network
const SHC=['#b2182b','#d6604d','#f4a582','#fddbc7','#d1e5f0','#92c5de','#4393c3','#2166ac'];
const RHOC=['#fde725','#a5db36','#5ec962','#28ae80','#21918c','#2a788e','#414487','#440154'];  // edge weight omega bins (viridis reversed): yellow=low cost (short or shaded), dark purple=high cost (long and sunny); bin edges 1 3 8 16 34 71 146 m
const FLC=['#eee6d5','#f4cf86','#ec9f4e','#d97b2a','#b85a20','#7a3d18'];
const LWFULL=['interpolate',['linear'],['zoom'],11,0.6,14,1.4,17,3.2];
const LWHALF=['interpolate',['linear'],['zoom'],11,0.3,14,0.7,17,1.6];
function binFC(mode,srcset){let nb=(mode==='shade'||mode==='rho')?8:6,bins=Array.from({length:nb},(_,b)=>({type:'Feature',properties:{b:b},geometry:{type:'MultiLineString',coordinates:[]}}));
 let EFx=(mode==='flow'&&facMode==='orig')?EFO:(mode==='flow'?flowCur():EF);
 let fmax=1;for(let i=0;i<NE;i++)if(EFx[i]>fmax)fmax=EFx[i];let lf=Math.log(fmax+1);
 for(let i=0;i<NE;i++){if(srcset&&srcset.indexOf(ESRCC[i])<0)continue;let b;if(mode==='rho'){var wi=EL[i]*((1-esf(i)/100)+PLAM);b=Math.max(0,Math.min(7,Math.floor(Math.log(wi+1)/Math.log(300)*8)));}
  else b=mode==='shade'?Math.min(7,Math.floor(esf(i)/100*8)):Math.min(5,Math.floor(Math.log(EFx[i]+1)/lf*6));bins[b].geometry.coordinates.push(edgeLL(D.egeom[i]));}
 return {type:'FeatureCollection',features:bins};}
function facNetFC(){var co=[[],[],[],[],[]];for(let k=0;k<D.facnet.length;k++){co[D.facnet[k][1]].push(edgeLL(D.facnet[k][0]));}return {type:'FeatureCollection',features:co.map((c,g)=>({type:'Feature',properties:{g:g},geometry:{type:'MultiLineString',coordinates:c}}))};}
let facMode='all';
function ensureFac(){if(!map.getLayer('netfac')){map.addSource('netfac',{type:'geojson',data:facNetFC()});map.addLayer({id:'netfac',type:'line',source:'netfac',layout:{'line-cap':'round','line-join':'round'},paint:{'line-color':['match',['get','g'],0,'#d6336c',1,'#2b6cb0',2,'#9b59b6',3,'#12a5b0',4,'#e07b2a','#888'],'line-width':['interpolate',['linear'],['zoom'],11,1.8,14,3.4,17,5.5],'line-opacity':0.96}},'rs');}}
// 0916 OD flow layer: 14:00 station->building OD pairs of the Huff demand model (od_export_app.py; per-exit / per-line-code station weights).
// Colour = inferno_r truncated 0.12-0.96 on log10(persons) 0.1-3,000 and width growing with log10(persons), as the SI OD-volume map (sup Table1/9 0914 v3); 9 half-decade bins.
const ODC=['#fbb61a','#f8890c','#e9612b','#cc4248','#ab2f5e','#84206b','#5f136e','#360961','#10092d'],ODW=[0.10,0.10,0.154,0.262,0.37,0.477,0.585,0.693,0.801],ODG=['#f8cd37','#fca50a','#f57d15','#e55c30','#cb4149','#ab2f5e','#8a226a','#67166e','#450a69','#1f0c48','#050417'];
function odBin(v){return Math.max(0,Math.min(8,Math.floor((Math.log10(Math.max(v,1e-9))+1)/0.5)));}
function odFC(){let o=D.od,bins=Array.from({length:9},(_,b)=>({type:'Feature',properties:{b:b,w:ODW[b]},geometry:{type:'MultiLineString',coordinates:[]}}));
 for(let i=0;i<o.s.length;i++){let s=o.s[i];bins[odBin(o.v[i])].geometry.coordinates.push([ll(D.stx[s],D.sty[s]),ll(o.x[i],o.y[i])]);}
 return {type:'FeatureCollection',features:bins};}
function ensureOD(){if(map.getLayer('odf'))return;let RS=['sqrt',['/',['min',['get','r'],40000],40000]];
 map.addSource('odf',{type:'geojson',data:odFC()});
 map.addLayer({id:'odf',type:'line',source:'odf',layout:{'line-cap':'round','line-join':'round','line-sort-key':['get','b'],visibility:'none'},paint:{'line-color':['match',['get','b'],0,ODC[0],1,ODC[1],2,ODC[2],3,ODC[3],4,ODC[4],5,ODC[5],6,ODC[6],7,ODC[7],8,ODC[8],'#888'],'line-width':['interpolate',['linear'],['zoom'],11,['*',['get','w'],1.3],14,['*',['get','w'],3.2],17,['*',['get','w'],4.5]],'line-opacity':['interpolate',['linear'],['zoom'],14,0.75,17,0.55]}},'rs');
 map.addSource('odfBld',{type:'geojson',data:bldPtGeo()});
 map.addLayer({id:'odfBld',type:'circle',source:'odfBld',minzoom:13,layout:{visibility:'none'},paint:{'circle-radius':['interpolate',['linear'],['zoom'],13,1.0,17,3.0],'circle-color':'#B8B8B8','circle-opacity':0.95,'circle-stroke-width':['interpolate',['linear'],['zoom'],13,0.3,17,0.8],'circle-stroke-color':'#fff'}},'rs');
 map.addSource('odfSta',{type:'geojson',data:staGeo()});
 map.addLayer({id:'odfSta',type:'circle',source:'odfSta',layout:{visibility:'none'},paint:{'circle-radius':['interpolate',['linear'],['zoom'],11,['+',0.8,['*',2.6,RS]],14,['+',1.5,['*',5.5,RS]],17,['+',2.5,['*',9,RS]]],'circle-color':'#1A1A1A','circle-stroke-width':['interpolate',['linear'],['zoom'],11,0.4,14,0.8,17,1.2],'circle-stroke-color':'#fff','circle-opacity':0.95}},'rs');
 _odOn('mouseenter','odfSta',()=>map.getCanvas().style.cursor='pointer');_odOn('mouseleave','odfSta',()=>{map.getCanvas().style.cursor='';tip(0);});
 _odOn('mousemove','odfSta',e=>{let p=e.features[0].properties;tip((p.m==1?'MRT ':'Bus ')+p.c+' · weekday flow '+p.r);});}
// 0924 memory: every GeoJSON source lives in the single MapLibre worker. Heavy layers (OD lines, 3D extrusions) are removed when left
// (release-on-leave) and, right after such a release, heavy setData calls wait for the map to go idle (max 1.5 s) so old and new indexes never coexist.
const EMPTYFC={type:'FeatureCollection',features:[]};
let _dropPend=false,_hvQ=[],_hvTok=0,_netNext=null,_arcMv=false;const _odEv={};
function heavyLater(fn){_hvQ.push(fn);if(_hvQ.length>1)return;var tok=++_hvTok,done=false;var run=function(){if(done||tok!==_hvTok)return;done=true;_dropPend=false;var q=_hvQ;_hvQ=[];q.forEach(function(f){try{f();}catch(e){console.error(e);}});};setTimeout(function(){map.once('idle',run);setTimeout(run,1500);},0);}
function netData(fc){var s=map.getSource('net');if(!_dropPend){_netNext=null;s.setData(fc);return;}var first=!_netNext;_netNext=fc;s.setData(EMPTYFC);if(first)heavyLater(function(){if(_netNext){var _n=_netNext;_netNext=null;map.getSource('net').setData(_n);}});}
function dropOD(){var hit=false;['odfBld','odf','odfSta'].forEach(function(L){if(map.getLayer(L)){map.removeLayer(L);hit=true;}if(map.getSource(L))map.removeSource(L);});if(hit){_dropPend=true;heavyLater(function(){});}}
function drop3D(){var hit=false;[['b3d','b3d'],['a3dTop','a3d'],['a3dCol','a3dcol'],['l3d','l3d']].forEach(function(p){if(map.getLayer(p[0])){map.removeLayer(p[0]);hit=true;}if(map.getSource(p[1]))map.removeSource(p[1]);});l3dReady=false;if(hit){_dropPend=true;heavyLater(function(){});}}
function _odOn(t,l,f){if(_odEv[t])return;_odEv[t]=1;map.on(t,l,f);}
function odShow(on){if(!on){dropOD();return;}var go=function(){if(colorMode!=='od')return;ensureOD();['odfBld','odf','odfSta'].forEach(function(L){map.setLayoutProperty(L,'visibility','visible');});};if(_dropPend)heavyLater(go);else go();}
function redrawNet(){odShow(colorMode==='od');if(colorMode==='none'){map.setLayoutProperty('net','visibility','none');if(map.getLayer('netfac'))map.setLayoutProperty('netfac','visibility','none');updLeg();return;}
 map.setLayoutProperty('net','visibility','visible');var ss=facMode==='all'?null:[0];var hi=(facMode==='hi'||facMode==='hiM');var hiM=facMode==='hiM';
 if(colorMode==='flow'){netData(binFC('flow',ss));map.setPaintProperty('net','line-color',hi?'#b3bcc4':['match',['get','b'],0,FLC[0],1,FLC[1],2,FLC[2],3,FLC[3],4,FLC[4],5,FLC[5],'#888']);map.setPaintProperty('net','line-width',hi?LWHALF:LWFULL);}
 else if(colorMode==='od'){netData(binFC('shade',ss));map.setPaintProperty('net','line-color',hi?'#b3bcc4':'#d6d4cd');map.setPaintProperty('net','line-width',LWHALF);}
 else if(colorMode==='rho'){netData(binFC('rho',ss));map.setPaintProperty('net','line-color',hi?'#b3bcc4':['match',['get','b'],0,RHOC[0],1,RHOC[1],2,RHOC[2],3,RHOC[3],4,RHOC[4],5,RHOC[5],6,RHOC[6],7,RHOC[7],'#888']);map.setPaintProperty('net','line-width',hi?LWHALF:LWFULL);}
 else if(colorMode==='plain'){netData(binFC('shade',ss));map.setPaintProperty('net','line-color',hi?'#b3bcc4':'#8c8c8c');map.setPaintProperty('net','line-width',LWHALF);}
 else{netData(binFC('shade',ss));map.setPaintProperty('net','line-color',hi?'#b3bcc4':['match',['get','b'],0,SHC[0],1,SHC[1],2,SHC[2],3,SHC[3],4,SHC[4],5,SHC[5],6,SHC[6],7,SHC[7],'#888']);map.setPaintProperty('net','line-width',hi?LWHALF:LWFULL);}
 if(hi){ensureFac();map.setLayoutProperty('netfac','visibility','visible');map.setPaintProperty('netfac','line-color',hiM?'#d6336c':['match',['get','g'],0,'#d6336c',1,'#2b6cb0',2,'#9b59b6',3,'#12a5b0',4,'#e07b2a','#888']);}else if(map.getLayer('netfac'))map.setLayoutProperty('netfac','visibility','none');
 updLeg();
 if(facMode==='orig')tip('Switched to Original — facility micro-net hidden');else if(hiM)tip('Switched to Uniform — facilities all magenta');else if(facMode==='hi')tip('Switched to By-type — red=Arcade, blue=Linkway, teal=Covered bridge, orange=Inter-building corridor, purple=Bridge link');else tip('Switched to All network');}
function polyFC(rings){return {type:'FeatureCollection',features:rings.map(r=>({type:'Feature',properties:{},geometry:{type:'Polygon',coordinates:r.map(ringLL)}}))};}
// 3D bird-view: height FeatureCollections + tree octagon-prisms + view toggle/layers
function polyHFC(rings,H){return {type:'FeatureCollection',features:rings.map((r,i)=>({type:'Feature',properties:{h:(H&&H[i])||10},geometry:{type:'Polygon',coordinates:r.map(ringLL)}}))};}
function arcHFC(rings,BH){return {type:'FeatureCollection',features:rings.map((r,i)=>({type:'Feature',properties:{bh:(BH&&BH[i])||6},geometry:{type:'Polygon',coordinates:r.map(ringLL)}}))};}
let _arcBB=null;const ARCCOL_MAX=25000;
function viewBBm(pad){var b=map.getBounds();function mx(l){return l/180*Math.PI*Rm-OX;}function my(a){return Rm*Math.log(Math.tan(Math.PI/4+a/180*Math.PI/2))-OY;}return [mx(b.getWest())-pad,my(b.getSouth())-pad,mx(b.getEast())+pad,my(b.getNorth())+pad];}
/*1227 arcade columns on the street side only: a segment of an arcade outline is "inner" when most of the points 1-3 m outside it lie in a building footprint; short non-inner segments touching an inner one are the ends of the strip; columns go along what is left, at both ends of each run and evenly in between (about 4.5 m). No usable street side (free-standing, or wholly inside a footprint) -> all round as before*/
let _bldG=null,_bldGB=null,_bldGN=-1,_arcCP=new Map();
function bldPip(g,x,y){var c=false;for(var k=0,n=g.length,j=n-2;k+1<n;j=k,k+=2){var xi=g[k],yi=g[k+1],xj=g[j],yj=g[j+1];if((yi>y)!==(yj>y)&&x<(xj-xi)*(y-yi)/(yj-yi)+xi)c=!c;}return c;}
function bldAt(x,y){var B=D.bld;if(!B||!B.length){if(_bldGB!==B){_bldGB=B;_bldGN=-1;_bldG=null;_arcCP=new Map();}return false;}
 if(_bldGB!==B||_bldGN!==B.length){var G=new Map();for(var i=0;i<B.length;i++){var g=B[i][0];if(!g||g.length<6)continue;var x0=1e18,y0=1e18,x1=-1e18,y1=-1e18;for(var k=0;k+1<g.length;k+=2){if(g[k]<x0)x0=g[k];if(g[k]>x1)x1=g[k];if(g[k+1]<y0)y0=g[k+1];if(g[k+1]>y1)y1=g[k+1];}
   for(var cx=Math.floor(x0/64);cx<=Math.floor(x1/64);cx++)for(var cy=Math.floor(y0/64);cy<=Math.floor(y1/64);cy++){var key=cx*100003+cy,a=G.get(key);if(!a){a=[];G.set(key,a);}a.push(i);}}
  _bldG=G;_bldGB=B;_bldGN=B.length;_arcCP=new Map();}
 var c=_bldG.get(Math.floor(x/64)*100003+Math.floor(y/64));if(!c)return false;
 for(var q=0;q<c.length;q++){var r=B[c[q]];if(!bldPip(r[0],x,y))continue;var h=false;for(var m=1;m<r.length;m++)if(r[m]&&bldPip(r[m],x,y)){h=true;break;}if(!h)return true;}return false;}
function arcColPts(ai){bldAt(0,0);var got=_arcCP.get(ai);if(got)return got;var out=[],STEP=4.5,g0=D.arc&&D.arc[ai]&&D.arc[ai][0];_arcCP.set(ai,out);if(!g0||g0.length<6)return out;
 var X=[],Y=[],k,j;for(k=0;k+1<g0.length;k+=2){if(X.length&&Math.hypot(g0[k]-X[X.length-1],g0[k+1]-Y[Y.length-1])<0.05)continue;X.push(g0[k]);Y.push(g0[k+1]);}
 if(X.length>1&&Math.hypot(X[0]-X[X.length-1],Y[0]-Y[Y.length-1])<0.05){X.pop();Y.pop();}var n=X.length;if(n<3)return out;
 var ar=0;for(k=0;k<n;k++){j=(k+1)%n;ar+=X[k]*Y[j]-X[j]*Y[k];}var sg=ar>0?1:-1,L=new Float64Array(n),inn=new Uint8Array(n),keep=new Uint8Array(n),any=0,Lmax=0;
 for(k=0;k<n;k++){j=(k+1)%n;var dx=X[j]-X[k],dy=Y[j]-Y[k],l=Math.hypot(dx,dy),nx=dy/l*sg,ny=-dx/l*sg,hit=0;L[k]=l;
  for(var t=0.25;t<0.99;t+=0.25){var px=X[k]+dx*t,py=Y[k]+dy*t;for(var pd=1;pd<3.1;pd+=0.5)if(bldAt(px+nx*pd,py+ny*pd))hit++;}
  inn[k]=hit>=8?1:0;if(l>Lmax)Lmax=l;}
 for(k=0;k<n;k++){if(inn[k])continue;if(L[k]<6&&L[k]<0.6*Lmax&&(inn[(k+n-1)%n]||inn[(k+1)%n]))continue;keep[k]=1;any++;}
 if(!any){for(k=0;k<n;k++)keep[k]=1;any=n;}
 function put(segs,T,m,closed){for(var i=0,c=closed?m:m+1;i<c;i++){var d=i*T/m,a=0;for(var s=0;s<segs.length;s++){var q=segs[s],l=L[q];if(d<=a+l+1e-9||s===segs.length-1){var t=Math.min(1,Math.max(0,(d-a)/l)),r=(q+1)%n;out.push(X[q]+(X[r]-X[q])*t,Y[q]+(Y[r]-Y[q])*t);break;}a+=l;}}}
 if(any===n){var all=[],T=0;for(k=0;k<n;k++){all.push(k);T+=L[k];}put(all,T,Math.max(3,Math.round(T/STEP)),true);return out;}
 var s0=0;while(!(keep[s0]&&!keep[(s0+n-1)%n]))s0++;
 for(var c=0;c<n;){var q=(s0+c)%n;if(!keep[q]){c++;continue;}var segs=[],T=0;while(c<n&&keep[(s0+c)%n]){segs.push((s0+c)%n);T+=L[(s0+c)%n];c++;}if(T>=1.5)put(segs,T,Math.max(1,Math.round(T/STEP)),false);}
 return out;}
function arcColFC(bb){var f=[],R=0.15,STEP=4.5,N=8;if(!bb)return {type:'FeatureCollection',features:f};  // arcade colonnade: 0.3m-dia cylinder (octagon) every 4.5m along ring edges (0-3.6m); 0924: only arcades in the view box, nearest first, <= ARCCOL_MAX columns
 if(!_arcBB)_arcBB=(D.arc||[]).map(function(r){var e=r[0]||[],a=1e18,b=1e18,c=-1e18,d=-1e18;for(var j=0;j<e.length;j+=2){if(e[j]<a)a=e[j];if(e[j]>c)c=e[j];if(e[j+1]<b)b=e[j+1];if(e[j+1]>d)d=e[j+1];}return [a,b,c,d];});
 var cx=(bb[0]+bb[2])/2,cy=(bb[1]+bb[3])/2,idx=[];
 _arcBB.forEach(function(q,i){if(q[2]>=bb[0]&&q[0]<=bb[2]&&q[3]>=bb[1]&&q[1]<=bb[3])idx.push([i,Math.hypot((q[0]+q[2])/2-cx,(q[1]+q[3])/2-cy)]);});
 idx.sort(function(a,b){return a[1]-b[1];});
 for(var n=0;n<idx.length&&f.length<ARCCOL_MAX;n++){var pts=arcColPts(idx[n][0]);   // 1227: street side only (arcColPts)
   for(var j=0;j+1<pts.length;j+=2){var c=ll(pts[j],pts[j+1]),mLat=111320,mLng=111320*Math.cos(c[1]*Math.PI/180),ring=[];
       for(var k=0;k<=N;k++){var a=k/N*2*Math.PI;ring.push([c[0]+R*Math.cos(a)/mLng,c[1]+R*Math.sin(a)/mLat]);}
       f.push({type:'Feature',properties:{},geometry:{type:'Polygon',coordinates:[ring]}});}}
 return {type:'FeatureCollection',features:f};}
function arcColUpd(){var s=map.getSource('a3dcol');if(!s)return;s.setData((view3d&&arcCol&&map.getZoom()>=15)?arcColFC(viewBBm(60)):EMPTYFC);}
function treePolyFC(){var GH={0:5,1:9,2:14,3:18},GR={0:2.0,1:3.2,2:5.0,3:7.0},N=8,T=D.tree3d,f=[];if(!T||!T.x)return{type:'FeatureCollection',features:f};
 for(var i=0;i<T.x.length;i++){var c=ll(T.x[i],T.y[i]),h=T.h[i]||GH[T.g[i]],r=GR[T.g[i]]||3,mLat=111320,mLng=111320*Math.cos(c[1]*Math.PI/180),ring=[];
  for(var k=0;k<=N;k++){var a=k/N*2*Math.PI;ring.push([c[0]+r*Math.cos(a)/mLng,c[1]+r*Math.sin(a)/mLat]);}
  f.push({type:'Feature',properties:{h:h,b:h*0.5},geometry:{type:'Polygon',coordinates:[ring]}});}
 return {type:'FeatureCollection',features:f};}
let view3d=false,l3dReady=false,arcCol=false,sunShadow=false,tree3dVis=false,tree3jsAdded=false;
function ensure3DLayers(){if(l3dReady)return;l3dReady=true;
 map.addSource('b3d',{type:'geojson',data:polyHFC(D.bld,D.bldH)});
 map.addLayer({id:'b3d',type:'fill-extrusion',source:'b3d',minzoom:12,paint:{'fill-extrusion-color':['interpolate',['linear'],['get','h'],0,'#cbc9c2',20,'#adaba4',60,'#8f8d88'],'fill-extrusion-height':['get','h'],'fill-extrusion-base':0,'fill-extrusion-opacity':(typeof BOP!=='undefined'&&BOP?BOP.v:0.99)}},'net');
 map.addSource('a3d',{type:'geojson',data:arcHFC(D.arc,D.arcBH)});
 map.addLayer({id:'a3dTop',type:'fill-extrusion',source:'a3d',minzoom:12,paint:{'fill-extrusion-color':'#c0603a','fill-extrusion-base':3.6,'fill-extrusion-height':['max',['get','bh'],4.2],'fill-extrusion-opacity':0.92}},'net');
 map.addSource('a3dcol',{type:'geojson',data:EMPTYFC});if(!_arcMv){_arcMv=true;map.on('moveend',arcColUpd);}setTimeout(arcColUpd,0);
 map.addLayer({id:'a3dCol',type:'fill-extrusion',source:'a3dcol',minzoom:14,layout:{visibility:'none'},paint:{'fill-extrusion-color':'#9a5238','fill-extrusion-height':3.6,'fill-extrusion-base':0,'fill-extrusion-opacity':1}},'net');
 map.addSource('l3d',{type:'geojson',data:polyFC(D.lkw)});
 map.addLayer({id:'l3d',type:'fill-extrusion',source:'l3d',minzoom:12,paint:{'fill-extrusion-color':'#3b7fb0','fill-extrusion-base':3.0,'fill-extrusion-height':3.3,'fill-extrusion-opacity':0.8}},'net');}
function set3DVis(v){['b3d','a3dTop','l3d'].forEach(id=>{if(map.getLayer(id))map.setLayoutProperty(id,'visibility',v?'visible':'none');});if(map.getLayer('a3dCol'))map.setLayoutProperty('a3dCol','visibility',(v&&arcCol)?'visible':'none');}
function toggle3D(){if(view3d){ensure3DLayers();set3DVis(true);map.easeTo({pitch:55,duration:600});map.dragRotate.enable();map.touchZoomRotate.enableRotation();
  ['vbld','varc','vlkw'].forEach(id=>{if(map.getLayer(id))map.setLayoutProperty(id,'visibility','none');});
  /*1217: tree raster stays on in 3D*/
  if(document.getElementById('ly3DTree').checked){ensureTree3js();tree3dVis=true;map.triggerRepaint();}
  tip('3D aerial: drag to rotate, right-drag to pitch; translucent buildings + arcade elevated body + linkway cantilever (tick 3D trees to see real trees)');}
 else{drop3D();tree3dVis=false;map.triggerRepaint();map.easeTo({pitch:0,bearing:0,duration:600});map.dragRotate.disable();
  [['vbld','lyBld'],['varc','lyArc'],['vlkw','lyLkw']].forEach(a=>{if(map.getLayer(a[0]))map.setLayoutProperty(a[0],'visibility',document.getElementById(a[1]).checked?'visible':'none');});
  if(map.getLayer('itree'))map.setLayoutProperty('itree','visibility',document.getElementById('lyTree').checked?'visible':'none');
  tip('Back to 2D flat');}}
function llInv(lng,lat){return [lng*Math.PI/180*Rm-OX, Rm*Math.log(Math.tan(Math.PI/4+lat*Math.PI/360))-OY];}  // lnglat -> 3857-rel (inverse of ll)
// three.js scene (viewport-following): all-city trees + real sun shadow. On each moveend it rebuilds the in-view trees (<=TCAP) and building/arcade shadow-casters (<=CCAP), and sizes the shadow camera to the current view. Scene is re-centered on the view (mt = view-center mercator).
const _treeLayer={id:'tree3js',type:'custom',renderingMode:'3d',TCAP:40000,CCAP:3500,
 onAdd:function(map,gl){this.map=map;this.cam=new THREE.Camera();this.scene=new THREE.Scene();
  this.hemi=new THREE.HemisphereLight(0xffffff,0x9a9a88,0.95);this.scene.add(this.hemi);
  this.sun=new THREE.DirectionalLight(0xfff2d6,0.0);this.sun.castShadow=true;this.sun.shadow.mapSize.set(2048,2048);this.sun.shadow.bias=-0.0004;this.scene.add(this.sun);this.scene.add(this.sun.target);
  this.ground=new THREE.Mesh(new THREE.PlaneGeometry(1,1),new THREE.ShadowMaterial({opacity:0.34}));this.ground.rotation.x=-Math.PI/2;this.ground.position.y=0.02;this.ground.receiveShadow=true;this.ground.visible=false;this.scene.add(this.ground);
  var cGeo=new THREE.SphereGeometry(1,8,6),cMat=new THREE.MeshLambertMaterial({color:0x63ad4a}),tGeo=new THREE.CylinderGeometry(1,1.3,1,6),tMat=new THREE.MeshLambertMaterial({color:0x6e4d30});
  this.canopy=new THREE.InstancedMesh(cGeo,cMat,this.TCAP);this.trunk=new THREE.InstancedMesh(tGeo,tMat,this.TCAP);this.canopy.castShadow=this.trunk.castShadow=true;this.canopy.count=0;this.trunk.count=0;this.canopy.visible=false;this.trunk.visible=false;this.scene.add(this.trunk);this.scene.add(this.canopy);
  this.casters=new THREE.Group();this.scene.add(this.casters);this.castMat=new THREE.MeshBasicMaterial({colorWrite:false,depthWrite:false});
  this.mt={x:0,y:0,z:0,s:1};
  this.renderer=new THREE.WebGLRenderer({canvas:map.getCanvas(),context:gl,antialias:true});this.renderer.autoClear=false;this.renderer.shadowMap.enabled=true;this.renderer.shadowMap.type=THREE.PCFSoftShadowMap;this.renderer.shadowMap.autoUpdate=false;this.renderer.shadowMap.needsUpdate=true;
  this.rebuildView();},
 rebuildView:function(){if(!this.scene||this.map.getZoom()<13)return;var map=this.map,ctr=map.getCenter(),ref=maplibregl.MercatorCoordinate.fromLngLat(ctr,0),s=ref.meterInMercatorCoordinateUnits();this.mt={x:ref.x,y:ref.y,z:ref.z,s:s};
  var b=map.getBounds(),dw=(b.getEast()-b.getWest())*0.2,dh=(b.getNorth()-b.getSouth())*0.2,p0=llInv(b.getWest()-dw,b.getSouth()-dh),p1=llInv(b.getEast()+dw,b.getNorth()+dh),X0=Math.min(p0[0],p1[0]),X1=Math.max(p0[0],p1[0]),Y0=Math.min(p0[1],p1[1]),Y1=Math.max(p0[1],p1[1]),self=this;
  var GH={0:5,1:9,2:14,3:18},GR={0:1.7,1:2.8,2:4.5,3:6.5},dm=new THREE.Object3D(),T=D.tree3d||{x:[]},nn=0;
  for(var i=0;i<T.x.length&&nn<this.TCAP;i++){var tx=T.x[i],ty=T.y[i];if(tx<X0||tx>X1||ty<Y0||ty>Y1)continue;
    var c=ll(tx,ty),mc=maplibregl.MercatorCoordinate.fromLngLat({lng:c[0],lat:c[1]},0),east=(mc.x-ref.x)/s,south=(mc.y-ref.y)/s,h=T.h[i]||GH[T.g[i]]||8,cr=GR[T.g[i]]||3,tr=Math.max(0.12,cr*0.09),th=h*0.45;
    dm.position.set(east,th/2,south);dm.scale.set(tr,th,tr);dm.updateMatrix();this.trunk.setMatrixAt(nn,dm.matrix);
    dm.position.set(east,th+cr*0.6,south);dm.scale.set(cr,cr*1.05,cr);dm.updateMatrix();this.canopy.setMatrixAt(nn,dm.matrix);nn++;}
  this.canopy.count=nn;this.trunk.count=nn;this.canopy.instanceMatrix.needsUpdate=true;this.trunk.instanceMatrix.needsUpdate=true;
  while(this.casters.children.length){var ch=this.casters.children.pop();if(ch.geometry)ch.geometry.dispose();this.casters.remove(ch);}
  function addCaster(ext,base,top){if(!ext||ext.length<6||top<=base)return;var shp=new THREE.Shape();for(var k=0;k<ext.length;k+=2){var cc=ll(ext[k],ext[k+1]),m2=maplibregl.MercatorCoordinate.fromLngLat({lng:cc[0],lat:cc[1]},0),e=(m2.x-ref.x)/s,so=(m2.y-ref.y)/s;if(k===0)shp.moveTo(e,-so);else shp.lineTo(e,-so);}
    var g=new THREE.ExtrudeGeometry(shp,{depth:top-base,bevelEnabled:false});g.rotateX(-Math.PI/2);g.translate(0,base,0);var mm=new THREE.Mesh(g,self.castMat);mm.castShadow=true;self.casters.add(mm);}
  var cc=0;for(var bi=0;bi<D.bld.length&&cc<this.CCAP;bi++){var be=D.bld[bi][0];if(!be||be[0]<X0||be[0]>X1||be[1]<Y0||be[1]>Y1)continue;addCaster(be,0,D.bldH[bi]||10);cc++;}
  for(var ai=0;ai<D.arc.length&&cc<this.CCAP+1500;ai++){var ae=D.arc[ai][0];if(!ae||ae[0]<X0||ae[0]>X1||ae[1]<Y0||ae[1]>Y1)continue;addCaster(ae,3.6,Math.max(D.arcBH[ai]||6,4.2));cc++;}
  for(var li=0;li<D.lkw.length&&cc<this.CCAP+3000;li++){var le=D.lkw[li][0];if(!le||le[0]<X0||le[0]>X1||le[1]<Y0||le[1]>Y1)continue;addCaster(le,3.0,3.35);cc++;}
  var spanM=Math.max(200,(b.getEast()-b.getWest())*111320*Math.cos(ctr.lat*Math.PI/180));this.ground.scale.set(spanM*2,spanM*2,1);
  var scam=this.sun.shadow.camera,hw=spanM*0.8;scam.left=-hw;scam.right=hw;scam.top=hw;scam.bottom=-hw;scam.near=1;scam.far=Math.max(2000,spanM*4);scam.updateProjectionMatrix();
  this.setSun(D.hours[hidx()]);this.renderer.shadowMap.needsUpdate=true;},
 setSun:function(hour){if(!this.sun)return;var s=sunAltAz(hour),az=s.az,alt=Math.max(0.04,s.alt),dist=Math.max(500,this.ground?this.ground.scale.x:800);
  var ex=Math.sin(az)*Math.cos(alt),up=Math.max(0.08,Math.sin(alt)),so=-Math.cos(az)*Math.cos(alt);this.sun.position.set(ex*dist,up*dist,so*dist);this.sun.target.position.set(0,0,0);this.sun.target.updateMatrixWorld();if(this.renderer)this.renderer.shadowMap.needsUpdate=true;},
 applyShadow:function(){if(this.ground)this.ground.visible=sunShadow;if(this.sun)this.sun.intensity=sunShadow?1.05:0.0;if(this.renderer)this.renderer.shadowMap.needsUpdate=true;},
 applyTrees:function(){if(this.canopy)this.canopy.visible=tree3dVis;if(this.trunk)this.trunk.visible=tree3dVis;if(this.renderer)this.renderer.shadowMap.needsUpdate=true;},
 render:function(gl,matrix){if((!tree3dVis&&!sunShadow)||this.map.getZoom()<13)return;var mt=this.mt,rx=new THREE.Matrix4().makeRotationAxis(new THREE.Vector3(1,0,0),Math.PI/2);
  var l=new THREE.Matrix4().makeTranslation(mt.x,mt.y,mt.z).multiply(new THREE.Matrix4().makeScale(mt.s,-mt.s,mt.s)).multiply(rx);
  this.cam.projectionMatrix=new THREE.Matrix4().fromArray(matrix).multiply(l);this.renderer.resetState();this.renderer.render(this.scene,this.cam);}};
function ensureTree3js(){if(tree3jsAdded)return;tree3jsAdded=true;if(typeof THREE==='undefined'){tip('three.js not loaded (needs internet) — 3D trees unavailable');return;}if(!map.getLayer('tree3js'))map.addLayer(_treeLayer);map.on('moveend',function(){if((tree3dVis||sunShadow)&&map.getZoom()>=13){_treeLayer.rebuildView();map.triggerRepaint();}});}
document.getElementById('ly3DTree').onchange=function(){ensureTree3js();tree3dVis=this.checked;if(tree3dVis&&_treeLayer.rebuildView)_treeLayer.rebuildView();if(_treeLayer.applyTrees)_treeLayer.applyTrees();map.triggerRepaint();tip(tree3dVis?'3D real trees on: zoom to street level (zoom>=13, in 2D or 3D) to show in-view trees':'3D trees off');};
function imgCoords(ext){let a=ll(ext[0],ext[3]),b=ll(ext[2],ext[3]),c=ll(ext[2],ext[1]),d=ll(ext[0],ext[1]);return [a,b,c,d];}
const TSRC={onemap:['https://www.onemap.gov.sg/maps/tiles/Grey/{z}/{x}/{y}.png'],osm:'https://tiles.openfreemap.org/styles/positron',gray:['https://server.arcgisonline.com/ArcGIS/rest/services/Canvas/World_Light_Gray_Base/MapServer/tile/{z}/{y}/{x}'],grayref:['https://server.arcgisonline.com/ArcGIS/rest/services/Canvas/World_Light_Gray_Reference/MapServer/tile/{z}/{y}/{x}'],gsat:['https://mt0.google.com/vt/lyrs=s&x={x}&y={y}&z={z}','https://mt1.google.com/vt/lyrs=s&x={x}&y={y}&z={z}','https://mt2.google.com/vt/lyrs=s&x={x}&y={y}&z={z}','https://mt3.google.com/vt/lyrs=s&x={x}&y={y}&z={z}']};
let baseMap='onemap';
const ctr=ll((D.xmin+D.xmax)/2,(D.ymin+D.ymax)/2);
const map=new maplibregl.Map({container:'map',style:{version:8,glyphs:'https://tiles.openfreemap.org/fonts/{fontstack}/{range}.pbf',sprite:'https://tiles.openfreemap.org/sprites/ofm_f384/ofm',sources:{},layers:[{id:'bg',type:'background',paint:{'background-color':'#e9edf0'}}]},center:ctr,zoom:11,attributionControl:false,dragRotate:true,pitchWithRotate:true,maxPitch:70});
map.addControl(new maplibregl.AttributionControl({customAttribution:'© OpenStreetMap / OpenFreeMap © OpenMapTiles / Esri, HERE, Garmin / OneMap / Google · ShadeWalk.sg'}));
map.addControl(new maplibregl.ScaleControl({maxWidth:130,unit:'metric'}),'bottom-right');
map.addControl(new maplibregl.NavigationControl({showZoom:false,showCompass:true,visualizePitch:true}),'bottom-right');
// 1201 distance measuring tool (ruler button): click to add points, double-click to finish, Esc to clear, the button again to leave
const MEAST={on:'Measure: click on the map to add points, double-click to finish (the next click starts a new line); click the ruler again to leave, Esc to clear',off:'Measuring off',tot:'Total {d}',btn:'Measure distance'};
var MEAS={on:false,pts:[],done:false,mv:null};
function measFmt(m){return m<1000?(m<10?m.toFixed(1):String(Math.round(m)))+' m':(m/1000).toFixed(m<10000?2:1)+' km';}
function measDist(a,b){var r=Math.PI/180,f=(a[1]+b[1])/2*r,s=Math.sin(f),w=Math.sqrt(1-0.00669437999014*s*s),N=6378137/w,M=6378137*(1-0.00669437999014)/(w*w*w);return Math.hypot((b[0]-a[0])*r*N*Math.cos(f),(b[1]-a[1])*r*M);}   // WGS84 ellipsoid at the mean latitude (short segments)
function measTot(p){var c=0;for(var i=1;i<p.length;i++)c+=measDist(p[i-1],p[i]);return c;}
function measFC(){var f=[],p=MEAS.pts.slice(),n=p.length,c=0;if(!MEAS.done&&MEAS.mv&&n)p.push(MEAS.mv);if(p.length>1)f.push({type:'Feature',properties:{k:'l'},geometry:{type:'LineString',coordinates:p}});
 p.forEach(function(q,i){if(i)c+=measDist(p[i-1],q);f.push({type:'Feature',properties:{k:i>=n?'m':'v',t:i?measFmt(c):(n>1||p.length>1?'0':'')},geometry:{type:'Point',coordinates:q}});});return {type:'FeatureCollection',features:f};}
function measDraw(){var s=map.getSource('meas');if(s){s.setData(measFC());return;}map.addSource('meas',{type:'geojson',data:measFC()});
 map.addLayer({id:'measLC',type:'line',source:'meas',filter:['==',['get','k'],'l'],layout:{'line-cap':'round','line-join':'round'},paint:{'line-color':'#ffffff','line-width':5.5}});
 map.addLayer({id:'measL',type:'line',source:'meas',filter:['==',['get','k'],'l'],layout:{'line-join':'round'},paint:{'line-color':'#d6336c','line-width':2.6,'line-dasharray':[3,1.6]}});
 map.addLayer({id:'measP',type:'circle',source:'meas',filter:['!=',['get','k'],'l'],paint:{'circle-radius':['match',['get','k'],'m',3,4.5],'circle-color':'#ffffff','circle-stroke-color':'#d6336c','circle-stroke-width':2}});
 map.addLayer({id:'measT',type:'symbol',source:'meas',filter:['!=',['get','k'],'l'],layout:{'text-field':['get','t'],'text-font':['Noto Sans Bold'],'text-size':12,'text-offset':[0,-0.9],'text-anchor':'bottom','text-allow-overlap':true,'text-ignore-placement':true},paint:{'text-color':'#a61e4d','text-halo-color':'#ffffff','text-halo-width':2}});}
function measSet(on){MEAS.on=on;MEAS.pts=[];MEAS.done=false;MEAS.mv=null;var b=document.getElementById('measBtn');if(b){b.style.background=on?'#d6336c':'';b.style.color=on?'#ffffff':'';}
 if(on){map.doubleClickZoom.disable();map.getCanvas().style.cursor='crosshair';}else{map.doubleClickZoom.enable();map.getCanvas().style.cursor='';}measDraw();tip(on?MEAST.on:MEAST.off);}
function measClick(e){if(MEAS.done){MEAS.pts=[];MEAS.done=false;}MEAS.pts.push([e.lngLat.lng,e.lngLat.lat]);MEAS.mv=null;measDraw();}
map.addControl({onAdd:function(){var d=document.createElement('div');d.className='maplibregl-ctrl maplibregl-ctrl-group';d.innerHTML='<button id="measBtn" type="button" title="'+MEAST.btn+'" aria-label="'+MEAST.btn+'" style="font-size:17px;line-height:29px"><i class="ti ti-ruler-measure"></i></button>';
 d.firstChild.onclick=function(){measSet(!MEAS.on);};return d;},onRemove:function(){}},'bottom-right');/*1219 home button: back to the whole-island view*/const HOMET='Back to the whole island';function goHome(){var tc=document.getElementById('lyTree');if(tc&&tc.checked){tc.checked=false;tc.onchange();}var a=ll(D.xmin,D.ymin),b=ll(D.xmax,D.ymax),W=Math.min(a[0],b[0]),S=Math.min(a[1],b[1]),E=Math.max(a[0],b[0]),N=Math.max(a[1],b[1]),pad=24,brg=map.getBearing();if(baseMap==='onemap'){/*1220: keep the inset box drawn in the OneMap z10 / z11 tiles clear of the corner buttons and the scale bar*/pad={top:24,left:24,right:24,bottom:64};var c=null;try{c=map.cameraForBounds([[W,S],[E,N]],{padding:pad,bearing:brg});}catch(e){}if(c&&c.zoom>=9&&c.zoom<10){E=Math.max(E,104.107);S=Math.min(S,1.136);pad={top:24,left:24,right:64,bottom:64};}}map.fitBounds([[W,S],[E,N]],{padding:pad,bearing:brg,pitch:map.getPitch(),duration:900});}map.addControl({onAdd:function(){var d=document.createElement('div');d.className='maplibregl-ctrl maplibregl-ctrl-group';d.innerHTML='<button id="homeBtn" type="button" title="'+HOMET+'" aria-label="'+HOMET+'" style="font-size:17px;line-height:29px"><i class="ti ti-home"></i></button>';d.firstChild.onclick=goHome;return d;},onRemove:function(){}},'bottom-right');
/*1225 street view: a figure in the bottom-right button stack is dragged onto the map (on the network, or any spot that is not a building) and opens a first-person three.js view there. Scene units = local metres (x east, y up, z = -north) around STV.ox/oy*/
const STVT={btn:'Street view: drag the figure onto the map',title:'Street view',drag:'Press the figure and drag it onto the map: drop it on the network or on any spot without a building to open the street view',bld:'This is a building. Drop the figure on the network or on a spot without a building',out:'Drop the figure on the map, inside Singapore',no3:'three.js not loaded (needs internet); street view unavailable',help:'Drag to look around · click the ground to walk there · arrow keys / WASD to walk · scroll to zoom · drag the yellow dot on the map to move · the Daily time slider moves the sun and the shadows. Schematic 3D model, not photographs.',net:'nearest path shade σₑ {s}%',free:'off the network',blk:'building ahead',head:'facing',dir:['N','NE','E','SE','S','SW','W','NW'],pad:['Turn left','Forward','Back','Turn right'],big:'Larger / smaller',close:'Close',loc:'Find the figure on the map: click or double-click to centre the map on the figure and zoom in',full:'Full screen / exit',tr1:'Tree raster (1 m)',tr10:'Tree raster (10 m)',trT:'Drape the tree canopy height raster on the ground of the street view (colour = canopy height); click again to turn it off',mini:'Mini map: the yellow dot is you; click the network or open ground on it to walk straight there',save:'Save this position and a snapshot of the view (return to it or download the picture from Saved views, bottom right)',north:'North arrow: the red needle always points to true north; double-click to turn the view to north (you stay where you are)',gnd:'Ground',gndM:'same as map',gndP:'plain',gndT:'Basemap on the ground of the street view: "same as map" follows the Basemap chosen in the panel; or pick one basemap for the ground, or the plain ground'};
const STVICON='<svg viewBox="0 0 24 24" width="20" height="20" style="display:block;pointer-events:none"><circle cx="12" cy="4.9" r="2.95" fill="#F5B301" stroke="#3a3223" stroke-width="1.3"/><path d="M11.05 9.75C8.1 12.3 8.05 16 11.05 21.1Q12 22.4 12.95 21.1C15.95 16 15.9 12.3 12.95 9.75Q12 8.85 11.05 9.75Z" fill="#F5B301" stroke="#3a3223" stroke-width="1.3" stroke-linejoin="round"/></svg>';
var STV={on:false,x:0,y:0,th:0,ph:0,fov:74,keys:{},goal:null,raf:0,ox:0,oy:0,R:360,gm:'map',pend:null,big:false,bb:null,bbN:-1,sx:1e9,sy:1e9,t:0};
function stvTip(t){tip(t);clearTimeout(STV.tt);STV.tt=setTimeout(function(){var e=document.getElementById('tip');if(e&&e.textContent===t)tip(0);},4500);}
function stvM(lng,lat){return [lng/180*Math.PI*Rm-OX,Rm*Math.log(Math.tan(Math.PI/4+lat/180*Math.PI/2))-OY];}
// nearest network edge: foot point, distance and unit direction of the segment
function stvNear(mx,my){var cx=(mx/GC)|0,cy=(my/GC)|0,seen=new Set(),best=-1,bd=1e18,bx=0,by=0,ux=0,uy=1;
 for(var dx=-2;dx<=2;dx++)for(var dy=-2;dy<=2;dy++){var a=grid.get((cx+dx)+'_'+(cy+dy));if(!a)continue;
  for(var ai=0;ai<a.length;ai++){var ni=a[ai];for(var q=off[ni];q<off[ni+1];q++){var ei=aE[q];if(seen.has(ei))continue;seen.add(ei);var g=D.egeom[ei];
   for(var k=0;k+3<g.length;k+=2){var ax=g[k],ay=g[k+1],vx=g[k+2]-ax,vy=g[k+3]-ay,L2=vx*vx+vy*vy,t=L2>0?((mx-ax)*vx+(my-ay)*vy)/L2:0;t=t<0?0:t>1?1:t;var px=ax+t*vx,py=ay+t*vy,d=(mx-px)*(mx-px)+(my-py)*(my-py);
    if(d<bd){bd=d;best=ei;bx=px;by=py;if(L2>0){var L=Math.sqrt(L2);ux=vx/L;uy=vy/L;}}}}}}
 return best<0?null:{ei:best,d:Math.sqrt(bd),x:bx,y:by,ux:ux,uy:uy};}
// building footprints: bounding boxes once, then point-in-polygon (holes = courtyards are not building)
function stvBB(){var B=D.bld,n=B?B.length:0;if(STV.bb&&STV.bbN===n)return STV.bb;var bb=new Float32Array(n*4);
 for(var i=0;i<n;i++){var g=B[i][0],x0=1e18,y0=1e18,x1=-1e18,y1=-1e18;for(var k=0;g&&k+1<g.length;k+=2){if(g[k]<x0)x0=g[k];if(g[k]>x1)x1=g[k];if(g[k+1]<y0)y0=g[k+1];if(g[k+1]>y1)y1=g[k+1];}
  bb[4*i]=x0-0.5;bb[4*i+1]=y0-0.5;bb[4*i+2]=x1+0.5;bb[4*i+3]=y1+0.5;}
 STV.bb=bb;STV.bbN=n;return bb;}
function stvPip(g,x,y){var c=false;for(var k=0,n=g.length,j=n-2;k+1<n;j=k,k+=2){var xi=g[k],yi=g[k+1],xj=g[j],yj=g[j+1];if((yi>y)!==(yj>y)&&x<(xj-xi)*(y-yi)/(yj-yi)+xi)c=!c;}return c;}
function stvInBld(x,y){var B=D.bld;if(!B||!B.length)return false;var bb=stvBB();
 for(var i=0,n=B.length;i<n;i++){var o=4*i;if(x<bb[o]||y<bb[o+1]||x>bb[o+2]||y>bb[o+3])continue;var r=B[i];if(!r[0]||!stvPip(r[0],x,y))continue;var hole=false;for(var h=1;h<r.length;h++)if(stvPip(r[h],x,y)){hole=true;break;}if(!hole)return true;}
 return false;}
// where a drop lands: on the network when close to an edge (a foot point, also inside a footprint: arcades, indoor links), else the spot itself unless it is a building
function stvTarget(lng,lat,z){var m=stvM(lng,lat),x=m[0],y=m[1];if(!(x>=D.xmin&&x<=D.xmax&&y>=D.ymin&&y<=D.ymax))return {ok:false,why:'out',x:x,y:y};
 var r=stvNear(x,y),tol=Math.min(25,Math.max(4,12*40075016.686/(512*Math.pow(2,z===undefined?map.getZoom():z))));
 if(r&&r.d<=tol)return {ok:true,net:true,x:r.x,y:r.y,ux:r.ux,uy:r.uy};
 if(stvInBld(x,y))return {ok:false,why:'bld',x:x,y:y};
 return {ok:true,net:false,x:x,y:y};}
function stvStand(x,y){if(!stvInBld(x,y))return true;var r=stvNear(x,y);return !!r&&r.d<=2.5;}
// ---- scene
function stvInit(){if(STV.r)return;var cv=document.getElementById('stvCv');STV.r=new THREE.WebGLRenderer({canvas:cv,antialias:true});STV.r.shadowMap.enabled=true;STV.r.shadowMap.type=THREE.PCFSoftShadowMap;STV.r.shadowMap.autoUpdate=false;
 STV.scene=new THREE.Scene();STV.scene.background=new THREE.Color(0xc2d8ea);STV.scene.fog=new THREE.Fog(0xc2d8ea,140,275);
 STV.cam=new THREE.PerspectiveCamera(STV.fov,16/9,0.3,1600);
 STV.hemi=new THREE.HemisphereLight(0xffffff,0x9aa488,0.8);STV.scene.add(STV.hemi);
 STV.sun=new THREE.DirectionalLight(0xfff2d6,1.0);STV.sun.castShadow=true;STV.sun.shadow.mapSize.set(2048,2048);STV.sun.shadow.bias=-0.0004;
 var sc=STV.sun.shadow.camera;sc.near=1;sc.far=1500;sc.left=-230;sc.right=230;sc.top=230;sc.bottom=-230;sc.updateProjectionMatrix();
 STV.scene.add(STV.sun);STV.scene.add(STV.sun.target);
 STV.disc=new THREE.Mesh(new THREE.SphereGeometry(26,16,12),new THREE.MeshBasicMaterial({color:0xfff6c8,fog:false}));STV.scene.add(STV.disc);
 STV.world=new THREE.Group();STV.scene.add(STV.world);}
function stvClear(){var w=STV.world;if(!w)return;for(var i=w.children.length-1;i>=0;i--){var c=w.children[i];if(c.geometry)c.geometry.dispose();if(c.material){if(c.material.map)c.material.map.dispose();c.material.dispose();}if(c.isInstancedMesh&&c.dispose)c.dispose();w.remove(c);}STV.bm=null;STV.rm=null;STV.gmesh=null;STV.nm=null;}
// extruded polygon as plain triangles (walls + top, + underside when raised); rings = flat local-metre arrays, [0] outer
function stvTri(P,rings,base,top,ox,oy){var cs=[],k;
 for(var r=0;r<rings.length;r++){var g=rings[r];if(!g){if(r===0)return;continue;}var n=g.length>>1;if(n>1&&g[0]===g[2*n-2]&&g[1]===g[2*n-1])n--;if(n<3){if(r===0)return;continue;}
  var a=0,c=[];for(k=0;k<n;k++){var x0=g[2*k]-ox,y0=g[2*k+1]-oy,j=(k+1)%n;a+=x0*(g[2*j+1]-oy)-(g[2*j]-ox)*y0;c.push(new THREE.Vector2(x0,y0));}
  if((a<0)===(r===0))c.reverse();   // outer ring counter-clockwise, holes clockwise: wall faces point away from the solid
  cs.push(c);
  for(k=0;k<n;k++){var p=c[k],q=c[(k+1)%n];P.push(p.x,base,-p.y,q.x,base,-q.y,q.x,top,-q.y,p.x,base,-p.y,q.x,top,-q.y,p.x,top,-p.y);}}
 var all=[],F;for(k=0;k<cs.length;k++)all=all.concat(cs[k]);try{F=THREE.ShapeUtils.triangulateShape(cs[0],cs.slice(1));}catch(e){F=[];}
 for(k=0;k<F.length;k++){var A=all[F[k][0]],B=all[F[k][1]],C=all[F[k][2]];if(!A||!B||!C)continue;if((B.x-A.x)*(C.y-A.y)-(B.y-A.y)*(C.x-A.x)<0){var t=B;B=C;C=t;}
  P.push(A.x,top,-A.y,B.x,top,-B.y,C.x,top,-C.y);if(base>0)P.push(A.x,base,-A.y,C.x,base,-C.y,B.x,base,-B.y);}}
// flat ribbon along a polyline (faces up)
function stvRib(P,g,hw,y,ox,oy,R){for(var k=0;k+3<g.length;k+=2){var ax=g[k]-ox,ay=g[k+1]-oy,bx=g[k+2]-ox,by=g[k+3]-oy;if((Math.abs(ax)>R||Math.abs(ay)>R)&&(Math.abs(bx)>R||Math.abs(by)>R))continue;var dx=bx-ax,dy=by-ay,L=Math.hypot(dx,dy);if(L<0.01)continue;var px=-dy/L*hw,py=dx/L*hw;
  P.push(ax-px,y,-(ay-py),bx-px,y,-(by-py),bx+px,y,-(by+py),ax-px,y,-(ay-py),bx+px,y,-(by+py),ax+px,y,-(ay+py));}}
function stvMesh(P,color,opt){if(!P.length)return null;var g=new THREE.BufferGeometry();g.setAttribute('position',new THREE.Float32BufferAttribute(P,3));g.computeVertexNormals();var m=new THREE.Mesh(g,new THREE.MeshLambertMaterial(Object.assign({color:color},opt||{})));m.castShadow=true;m.receiveShadow=true;STV.world.add(m);return m;}
function stvBuild(){stvInit();stvClear();var ox=STV.ox=STV.x,oy=STV.oy=STV.y,R=STV.R,W=STV.world,i,k;
 function near(g){return !!g&&g.length>1&&Math.abs(g[0]-ox)<=R&&Math.abs(g[1]-oy)<=R;}
 var gnd=new THREE.Mesh(new THREE.PlaneGeometry(4*R,4*R),new THREE.MeshLambertMaterial({color:0xe9e5db}));gnd.rotation.x=-Math.PI/2;gnd.receiveShadow=true;W.add(gnd);
 var P=[],B=D.bld||[],H=D.bldH||[],bb=B.length?stvBB():null;
 for(i=0;i<B.length;i++){var o=4*i;if(bb[o]>ox+R||bb[o+2]<ox-R||bb[o+1]>oy+R||bb[o+3]<oy-R)continue;stvTri(P,B[i],0,H[i]||10,ox,oy);}
 STV.bm=stvMesh(P,0xcfccc4);
 P=[];var A=D.arc||[],AH=D.arcBH||[],cols=[];
 for(i=0;i<A.length;i++){var ag=A[i][0];if(!near(ag))continue;stvTri(P,A[i],3.6,Math.max(AH[i]||6,4.2),ox,oy);
  var cp=arcColPts(i);for(k=0;k+1<cp.length&&cols.length<12000;k+=2)cols.push(cp[k]-ox,cp[k+1]-oy);}   // 1227: columns on the street side only
 stvMesh(P,0xc0603a);
 P=[];var Lk=D.lkw||[];for(i=0;i<Lk.length;i++){if(near(Lk[i][0]))stvTri(P,Lk[i],3.0,3.4,ox,oy);}stvMesh(P,0x3b7fb0);
 var M=new THREE.Matrix4(),Q=new THREE.Quaternion(),V3=new THREE.Vector3(),S3=new THREE.Vector3();
 if(cols.length){var cm=new THREE.InstancedMesh(new THREE.CylinderGeometry(0.15,0.15,3.6,6),new THREE.MeshLambertMaterial({color:0x9a5238}),cols.length/2);S3.set(1,1,1);
  for(k=0;k<cols.length;k+=2){M.compose(V3.set(cols[k],1.8,-cols[k+1]),Q,S3);cm.setMatrixAt(k/2,M);}cm.castShadow=true;cm.frustumCulled=false;cm.instanceMatrix.needsUpdate=true;W.add(cm);}
 var T=D.tree3d,GH={0:5,1:9,2:14,3:18},GR={0:1.7,1:2.8,2:4.5,3:6.5},ti=[];
 if(T&&T.x)for(i=0;i<T.x.length&&ti.length<9000;i++){if(Math.abs(T.x[i]-ox)<=R&&Math.abs(T.y[i]-oy)<=R)ti.push(i);}
 if(ti.length){var tk=new THREE.InstancedMesh(new THREE.CylinderGeometry(0.85,1,1,6),new THREE.MeshLambertMaterial({color:0x6e4d30}),ti.length),cn=new THREE.InstancedMesh(new THREE.SphereGeometry(1,8,6),new THREE.MeshLambertMaterial({color:0x5aa54a}),ti.length);
  for(k=0;k<ti.length;k++){i=ti[k];var h=T.h[i]||GH[T.g[i]]||8,r=GR[T.g[i]]||3,th=h*0.45,e=T.x[i]-ox,n=T.y[i]-oy,tr=Math.max(0.15,r*0.11);
   M.compose(V3.set(e,th/2,-n),Q,S3.set(tr,th,tr));tk.setMatrixAt(k,M);M.compose(V3.set(e,th+r*0.6,-n),Q,S3.set(r,r*1.1,r));cn.setMatrixAt(k,M);}
  tk.castShadow=cn.castShadow=true;tk.frustumCulled=cn.frustumCulled=false;tk.instanceMatrix.needsUpdate=true;cn.instanceMatrix.needsUpdate=true;W.add(tk);W.add(cn);}
 // walkable network as pale ground ribbons; the current routes (if any) on top
 P=[];var seen=new Set(),c0=((ox-R)/GC)|0,c1=((ox+R)/GC)|0,r0=((oy-R)/GC)|0,r1=((oy+R)/GC)|0;
 for(var cx=c0-1;cx<=c1+1;cx++)for(var cy=r0-1;cy<=r1+1;cy++){var a=grid.get(cx+'_'+cy);if(!a)continue;for(var ai=0;ai<a.length;ai++){var ni=a[ai];for(var q=off[ni];q<off[ni+1];q++){var ei=aE[q];if(seen.has(ei))continue;seen.add(ei);stvRib(P,D.egeom[ei],0.9,0.03,ox,oy,R);}}}
 var nm=stvMesh(P,0xf8f5ee,{polygonOffset:true,polygonOffsetFactor:-2,polygonOffsetUnits:-2});if(nm)nm.castShadow=false;STV.nm=nm||null;
 if(typeof POV!=='undefined'&&POV&&O>=0&&Dst>=0)[[POV.RS,0xE0791E,0.05],[POV.RC,0x0F9E75,0.07]].forEach(function(a){var pts=null;try{pts=povFlat(a[0]);}catch(e){}if(!pts)return;var g=[];pts.forEach(function(L){var m=stvM(L[0],L[1]);g.push(m[0],m[1]);});var Z=[];stvRib(Z,g,0.55,a[2],ox,oy,R);if(!Z.length)return;
  var bg=new THREE.BufferGeometry();bg.setAttribute('position',new THREE.Float32BufferAttribute(Z,3));var mm=new THREE.Mesh(bg,new THREE.MeshBasicMaterial({color:a[1],transparent:true,opacity:0.85,depthWrite:false,polygonOffset:true,polygonOffsetFactor:-4,polygonOffsetUnits:-4}));mm.renderOrder=2;W.add(mm);});
 stvSun(true);stvRast();stvGround();}
function stvSun(force){var sv=povSunVec(D.hours[hidx()]),X=STV.x-STV.ox,Z=-(STV.y-STV.oy);
 if(force||Math.hypot(STV.x-STV.sx,STV.y-STV.sy)>8){STV.sx=STV.x;STV.sy=STV.y;STV.sun.position.set(X+sv.e*600,sv.u*600,Z-sv.n*600);STV.sun.target.position.set(X,0,Z);STV.sun.target.updateMatrixWorld();STV.r.shadowMap.needsUpdate=true;}
 STV.hemi.intensity=0.45+0.42*sv.u;STV.sun.intensity=0.35+0.8*sv.u;STV.disc.position.set(X+sv.e*1200,1.6+sv.u*1200,Z-sv.n*1200);}
function stvCam(){var a=STV.th*Math.PI/180,p=STV.ph*Math.PI/180,X=STV.x-STV.ox,Z=-(STV.y-STV.oy),c=STV.cam;if(c.fov!==STV.fov){c.fov=STV.fov;c.updateProjectionMatrix();}
 c.position.set(X,1.6,Z);c.lookAt(X+Math.sin(a)*Math.cos(p),1.6+Math.sin(p),Z-Math.cos(a)*Math.cos(p));c.updateMatrixWorld();
 var ne=document.getElementById('stvNi');if(ne&&STV.nth!==STV.th){STV.nth=STV.th;ne.style.transform='rotate('+(-STV.th).toFixed(1)+'deg)';}}
// north arrow in the view (user 2026-12-30): the red needle always points to true north; a double click turns the view to north (and level) at the present spot
function stvNorth(){if(!STV.on)return;STV.goal=null;var a=STV.th,d=((0-a)%360+540)%360-180,p=STV.ph,t0=performance.now(),tok=STV.ntok=(STV.ntok||0)+1;
 (function f(){if(!STV.on||tok!==STV.ntok)return;var k=Math.min(1,(performance.now()-t0)/380),e=k*(2-k);STV.th=k<1?((a+d*e)%360+360)%360:0;STV.ph=k<1?p*(1-e):0;stvMark();stvInfo();stvKick();if(k<1)requestAnimationFrame(f);})();}
function stvResize(){if(!STV.r)return;var cv=document.getElementById('stvCv'),w=cv.clientWidth,h=STV.full?cv.clientHeight:Math.round(w*9/16);if(!w||!h)return;STV.r.setPixelRatio(Math.min(window.devicePixelRatio||1,2));STV.r.setSize(w,h,false);STV.cam.aspect=w/h;STV.cam.updateProjectionMatrix();}
// ---- position marker on the map (dot + view wedge; the dot can be dragged to another spot)
function stvMark(){var p=ll(STV.x,STV.y);if(!STV.mk){var el=document.createElement('div');el.id='stvMk';el.style.cssText='width:64px;height:64px;pointer-events:none';
  el.innerHTML='<svg viewBox="-32 -32 64 64" width="64" height="64" style="display:block;overflow:visible"><path d="M0 0L-18 -25A31 31 0 0 1 18 -25Z" fill="rgba(245,179,1,.4)" stroke="rgba(150,105,0,.75)" stroke-width="1"/><circle r="8.5" fill="#3a3223"/><circle id="stvDot" r="7" fill="#F5B301" stroke="#fff" stroke-width="2" style="pointer-events:auto;cursor:grab"/></svg>';
  STV.mk=new maplibregl.Marker({element:el,draggable:true,rotationAlignment:'map',pitchAlignment:'map'}).setLngLat(p).addTo(map);
  STV.mk.on('dragend',function(){var q=STV.mk.getLngLat(),t=stvTarget(q.lng,q.lat);if(!t.ok){stvTip(t.why==='out'?STVT.out:STVT.bld);STV.mk.setLngLat(ll(STV.x,STV.y));return;}stvOpen(t,true);});}
 STV.mk.setLngLat(p);STV.mk.setRotation(STV.th);STV.mth=STV.th;if(STV.mini){STV.mmk.setLngLat(p);STV.mmk.setRotation(STV.th);STV.mini.jumpTo({center:p});}}
function stvFollow(){var now=performance.now();if(STV.ft&&now-STV.ft<500)return;var c=map.getContainer(),p=map.project(ll(STV.x,STV.y)),m=50;if(p.x<m||p.y<m||p.x>c.clientWidth-m||p.y>c.clientHeight-m){STV.ft=now;map.easeTo({center:ll(STV.x,STV.y),duration:450},{stvF:1});}}
function stvInfo(){var el=document.getElementById('stvInfo');if(!el)return;var r=stvNear(STV.x,STV.y),t=Math.round(((STV.th%360)+360)%360)%360,s='<b>'+D.hours[hidx()]+':00</b> · '+STVT.head+' '+STVT.dir[Math.round(t/45)%8]+' '+t+'°';
 s+=' · '+((r&&r.d<=15)?STVT.net.replace('{s}',Math.round(esf(r.ei))):STVT.free);if(STV.blk&&performance.now()-STV.blk<1500)s+=' · <span style="color:#d6336c">'+STVT.blk+'</span>';if(STV.say&&performance.now()-STV.say[1]<3500)s+=' · <span style="color:'+(STV.say[2]||'#d6336c')+'">'+STV.say[0]+'</span>';el.innerHTML=s;}
function stvSay(t,c){STV.say=[t,performance.now(),c];stvKick();}
// ---- walking + render loop (runs only while something moves)
function stvKick(){if(!STV.raf&&STV.on)STV.raf=requestAnimationFrame(stvLoop);}
function stvStep(nx,ny,slide){if(stvStand(nx,ny)){STV.x=nx;STV.y=ny;return true;}if(slide){if(stvStand(nx,STV.y)){STV.x=nx;return true;}if(stvStand(STV.x,ny)){STV.y=ny;return true;}}STV.blk=performance.now();return false;}
function stvLoop(ts){STV.raf=0;if(!STV.on||!STV.r)return;var dt=STV.t?Math.min(Math.max((ts-STV.t)/1000,0),0.1):0;STV.t=ts;var K=STV.keys,f=(K.f?1:0)-(K.b?1:0),s=(K.r?1:0)-(K.l?1:0),rot=(K.tr?1:0)-(K.tl?1:0),moved=false,busy=false;
 if(rot){STV.th=(STV.th+rot*75*dt+360)%360;busy=true;}
 if(f||s){STV.goal=null;busy=true;var a=STV.th*Math.PI/180,sp=5.5*dt;if(sp>0)moved=stvStep(STV.x+(Math.sin(a)*f+Math.cos(a)*s)*sp,STV.y+(Math.cos(a)*f-Math.sin(a)*s)*sp,true);}
 else if(STV.goal){var gx=STV.goal.x-STV.x,gy=STV.goal.y-STV.y,gl=Math.hypot(gx,gy),st=Math.min(16,Math.max(3,gl*1.8))*dt;busy=true;
  if(gl<0.05||gl<=st){moved=stvStep(STV.goal.x,STV.goal.y,false);STV.goal=null;}else if(st>0){moved=stvStep(STV.x+gx/gl*st,STV.y+gy/gl*st,false);if(!moved)STV.goal=null;}}
 if(moved){if(Math.hypot(STV.x-STV.ox,STV.y-STV.oy)>90)stvBuild();stvMark();stvFollow();}
 if(STV.mk&&STV.mth!==STV.th){STV.mk.setRotation(STV.th);STV.mth=STV.th;if(STV.mmk)STV.mmk.setRotation(STV.th);}
 stvSun(false);stvCam();STV.r.render(STV.scene,STV.cam);
 if(!busy||!STV.it||ts-STV.it>200){STV.it=ts;stvInfo();}
 if(busy||(STV.blk&&performance.now()-STV.blk<1600)||(STV.say&&performance.now()-STV.say[1]<3600))STV.raf=requestAnimationFrame(stvLoop);else STV.t=0;}
// click in the view: walk to that spot on the ground (stops in front of a building)
function stvClick(e){var cv=document.getElementById('stvCv'),r=cv.getBoundingClientRect(),v=new THREE.Vector2((e.clientX-r.left)/r.width*2-1,-((e.clientY-r.top)/r.height)*2+1),rc=new THREE.Raycaster();stvCam();rc.setFromCamera(v,STV.cam);
 var d=rc.ray.direction,hl=Math.hypot(d.x,d.z);if(hl<0.05)return;var dist=d.y<-0.01?Math.min(150,1.6/-d.y*hl):25;
 if(STV.bm){var h=rc.intersectObject(STV.bm,false);if(h.length&&h[0].distance*hl<dist)dist=Math.max(0,h[0].distance*hl-1.5);}
 if(dist<0.5)return;STV.goal={x:STV.x+d.x/hl*dist,y:STV.y-d.z/hl*dist};stvKick();}
function stvOpen(t,keep){if(typeof THREE==='undefined'){stvTip(STVT.no3);return;}if(!STV.full)document.getElementById('stv').style.display='block';STV.on=true;STV.x=t.x;STV.y=t.y;STV.goal=null;STV.keys={};
 if(!keep){STV.ph=0;var b=map.getBearing();if(t.net){var h=Math.atan2(t.ux,t.uy)*180/Math.PI,df=((h-b)%360+540)%360-180;STV.th=((Math.abs(df)>90?h+180:h)%360+360)%360;}else STV.th=(b%360+360)%360;}
 stvInit();stvResize();stvBuild();stvMark();stvInfo();STV.t=0;stvKick();tip(0);try{document.getElementById('stvCv').focus({preventScroll:true});}catch(e){}if(typeof vwDraw==='function')vwDraw();}
function stvClose(){if(STV.full)stvFull(false);STV.tim=null;STV.on=false;STV.keys={};STV.goal=null;document.getElementById('stv').style.display='none';if(STV.mk){STV.mk.remove();STV.mk=null;}stvClear();STV.gtok=(STV.gtok||0)+1;stvGndOff();if(typeof vwDraw==='function')vwDraw();}
// tree canopy raster draped on the ground of the scene: the 1 m tiles (deepest zoom) where the page has them (http), else the 10 m frame of the page
function stvRast1m(){var S=window.SWRT;return !!(S&&S.layers&&S.layers.tree&&typeof rtHas==='function'&&/^https?:$/.test(location.protocol));}
function stvRast(){var old=STV.rm,b=document.getElementById('stvTree');if(old){STV.world.remove(old);old.geometry.dispose();if(old.material.map)old.material.map.dispose();old.material.dispose();STV.rm=null;}
 if(b){b.textContent=stvRast1m()?STVT.tr1.replace('1 m',rtRes('tree')+' m'):STVT.tr10;b.style.background=STV.tr?'#2e7d32':'rgba(255,255,255,.82)';b.style.color=STV.tr?'#fff':'#333';b.setAttribute('aria-pressed',STV.tr?'true':'false');}
 var tok=STV.rtok=(STV.rtok||0)+1;if(!STV.tr||!STV.world||!STV.on)return;var R=STV.R,ox=STV.ox,oy=STV.oy,HM=20037508.342789244;
 function done(cv){if(tok!==STV.rtok||!STV.on||!STV.tr)return;var tx=new THREE.CanvasTexture(cv);tx.magFilter=THREE.NearestFilter;tx.minFilter=THREE.LinearFilter;tx.generateMipmaps=false;if(THREE.SRGBColorSpace)tx.colorSpace=THREE.SRGBColorSpace;
  var m=new THREE.Mesh(new THREE.PlaneGeometry(2*R,2*R),new THREE.MeshBasicMaterial({map:tx,transparent:true,opacity:0.9,depthWrite:false,polygonOffset:true,polygonOffsetFactor:-3,polygonOffsetUnits:-3}));m.rotation.x=-Math.PI/2;m.position.y=0.04;m.renderOrder=1;STV.world.add(m);STV.rm=m;STV.rsrc=cv.dataset.src;stvKick();}
 var cv=document.createElement('canvas'),g;
 if(stvRast1m()){var S=window.SWRT,z=rtMz('tree'),ts=2*HM/Math.pow(2,z),tp=S.tile||512,mpp=ts/tp;cv.width=cv.height=Math.ceil(2*R/mpp);cv.dataset.src='1m';g=cv.getContext('2d');g.imageSmoothingEnabled=false;
  var X0=ox+OX-R,Y1=oy+OY+R,x0=Math.floor((X0+HM)/ts),x1=Math.floor((X0+2*R+HM)/ts),y0=Math.floor((HM-Y1)/ts),y1=Math.floor((HM-(Y1-2*R))/ts),left=0,pre=(S.base&&S.base.tree)||'rtiles/',jobs=[];
  for(var x=x0;x<=x1;x++)for(var y=y0;y<=y1;y++)if(rtHas('tree',z,x,y))jobs.push([x,y]);
  left=jobs.length;if(!left){done(cv);return;}
  jobs.forEach(function(j){var im=new Image();im.crossOrigin='anonymous';im.onload=function(){g.drawImage(im,((j[0]*ts-HM)-X0)/mpp,(Y1-(HM-j[1]*ts))/mpp,tp,tp);if(--left===0)done(cv);};im.onerror=function(){if(--left===0)done(cv);};im.src=pre+'tree/'+z+'/'+j[0]+'/'+j[1]+'.png';});}
 else if(D.treeImg&&D.extT){var E=D.extT,im=STV.tim;cv.width=cv.height=Math.round(2*R/2);cv.dataset.src='10m';g=cv.getContext('2d');g.imageSmoothingEnabled=false;
  var draw=function(){var sx=im.naturalWidth/(E[2]-E[0]),sy=im.naturalHeight/(E[3]-E[1]);try{g.drawImage(im,(ox-R-E[0])*sx,(E[3]-(oy+R))*sy,2*R*sx,2*R*sy,0,0,cv.width,cv.height);}catch(e){}done(cv);};
  if(im&&im.complete&&im.naturalWidth)draw();else{im=STV.tim=new Image();im.onload=draw;im.src=D.treeImg;}}}
// ground of the scene = a basemap (user 2026-12-30: "match the ground of the street view to the map chosen under Basemap", "keep the present plain look too", "the basemap can also be chosen freely"):
// the list #stvGnd offers "same as the map" (follows Basemap of the panel, the default), each basemap of the page, and the plain ground. The chosen basemap (same tile sources and settings as setBase)
// is drawn top-down by a hidden map over exactly the square of the scene, copied into a canvas and draped as a texture that takes the shadows. The hidden map is removed as soon as its picture is complete.
function stvGndKey(){var k=STV.gm==='map'?baseMap:STV.gm;return (k&&k!=='none'&&TSRC[k])?k:'none';}
function stvGndStyle(k){if(typeof TSRC[k]==='string')return _ofmStyle||TSRC[k];var src={},ly=[{id:'bg',type:'background',paint:{'background-color':'#e9e5db'}}],a={type:'raster',tiles:TSRC[k],tileSize:256};if(k==='gray')a.maxzoom=16;if(k==='onemap')a.maxzoom=19;
 src['g_'+k]=a;ly.push({id:'g_'+k,type:'raster',source:'g_'+k,paint:{'raster-opacity':k==='gsat'?1.0:0.85}});if(k==='gray'){src.g_ref={type:'raster',tiles:TSRC.grayref,tileSize:256,maxzoom:16};ly.push({id:'g_ref',type:'raster',source:'g_ref',paint:{'raster-opacity':0.85}});}
 return {version:8,sources:src,layers:ly};}
function stvGndOff(){if(STV.gmap){try{STV.gmap.remove();}catch(e){}STV.gmap=null;}var h=document.getElementById('stvGndBox');if(h)h.remove();}
function stvGround(){var old=STV.gmesh,b=document.getElementById('stvGnd'),k=stvGndKey(),on=k!=='none';if(old){if(STV.world)STV.world.remove(old);old.geometry.dispose();if(old.material.map)old.material.map.dispose();old.material.dispose();STV.gmesh=null;}
 stvGndOff();STV.gdone=0;STV.gk=k;if(b){if(b.value!==STV.gm)b.value=STV.gm;b.style.background=on?'#3d5a80':'rgba(255,255,255,.82)';b.style.color=on?'#fff':'#333';}
 var tok=STV.gtok=(STV.gtok||0)+1,nm=STV.nm;if(nm&&nm.material){nm.material.transparent=on;nm.material.opacity=on?0.42:1;nm.material.depthWrite=!on;nm.material.needsUpdate=true;}
 if(!on||!STV.world||!STV.on)return;var R=STV.R,ox=STV.ox,oy=STV.oy;
 var N=Math.min(window.innerWidth,window.innerHeight)<700?1024:2048,HM=20037508.342789244,z=Math.log(N*HM/(R*512))/Math.LN2,box=document.createElement('div');   // N px across 2R metres
 box.id='stvGndBox';box.style.cssText='position:fixed;left:-'+(N+64)+'px;top:0;width:'+N+'px;height:'+N+'px;pointer-events:none;opacity:0';document.body.appendChild(box);
 var m;try{m=new maplibregl.Map({container:box,style:stvGndStyle(k),center:ll(ox,oy),zoom:z,interactive:false,attributionControl:false,preserveDrawingBuffer:true,pixelRatio:1,fadeDuration:0,maxZoom:24});}catch(e){box.remove();return;}
 STV.gmap=m;var cv=document.createElement('canvas');cv.width=cv.height=N;var g=cv.getContext('2d'),tx=null,last=0;
 function put(fin){if(tok!==STV.gtok||!STV.on)return;var now=performance.now();if(!fin&&now-last<600)return;last=now;try{g.drawImage(m.getCanvas(),0,0,N,N);}catch(e){return;}
  if(!tx){tx=new THREE.CanvasTexture(cv);if(THREE.SRGBColorSpace)tx.colorSpace=THREE.SRGBColorSpace;try{tx.anisotropy=STV.r.capabilities.getMaxAnisotropy();}catch(e){}
   var me=new THREE.Mesh(new THREE.PlaneGeometry(2*R,2*R),new THREE.MeshLambertMaterial({map:tx,polygonOffset:true,polygonOffsetFactor:-1,polygonOffsetUnits:-1}));me.rotation.x=-Math.PI/2;me.position.y=0.012;me.receiveShadow=true;STV.world.add(me);STV.gmesh=me;}
  else tx.needsUpdate=true;
  if(fin){STV.gdone=1;try{var q=m.getBounds();STV.gbnd=[q.getWest(),q.getSouth(),q.getEast(),q.getNorth()];}catch(e){}setTimeout(function(){if(tok===STV.gtok)stvGndOff();},0);}stvKick();}
 m.on('render',function(){if(m.isStyleLoaded())put(false);});m.once('idle',function(){put(true);});}
// full screen only: a small map in the bottom-left corner of the view (basemap of the main map, the routes, the figure). It follows the walker; a click on it moves the walker there (same rule as a drop)
function stvMiniOn(){var box=document.getElementById('stvMini');if(!box||STV.mini||!STV.full||!STV.on)return;box.style.display='block';
 var st=map.getStyle(),src={},ly=[{id:'bg',type:'background',paint:{'background-color':'#e9edf0'}}],sty={version:8,sources:src,layers:ly};if(st.glyphs)sty.glyphs=st.glyphs;if(st.sprite)sty.sprite=st.sprite;
 Object.keys(st.sources).forEach(function(k){if(k.indexOf('base_')===0)src[k]=st.sources[k];});st.layers.forEach(function(l){if(l.id.indexOf('base_')===0&&(!l.source||src[l.source]))ly.push(l);});
 [['rs','#E0791E'],['rc','#0F9E75']].forEach(function(a){var q=st.sources[a[0]];if(q&&q.type==='geojson'&&q.data&&typeof q.data==='object'){src['m_'+a[0]]={type:'geojson',data:q.data};ly.push({id:'m_'+a[0],type:'line',source:'m_'+a[0],layout:{'line-cap':'round','line-join':'round'},paint:{'line-color':a[1],'line-width':3}});}});
 var m;try{m=new maplibregl.Map({container:'stvMiniMap',style:sty,center:ll(STV.x,STV.y),zoom:STV.mz||17,attributionControl:false,dragRotate:false,pitchWithRotate:false,touchPitch:false,keyboard:false,maxZoom:19,minZoom:11});}catch(e){box.style.display='none';return;}
 STV.mini=m;try{m.touchZoomRotate.disableRotation();m.addControl(new maplibregl.AttributionControl({compact:true,customAttribution:'© OpenStreetMap / OpenFreeMap © OpenMapTiles / Esri, HERE, Garmin / OneMap / Google'}),'bottom-right');}catch(e){}
 var fold=function(){var ac=box.querySelector('.maplibregl-ctrl-attrib');if(ac){ac.classList.remove('maplibregl-compact-show');ac.removeAttribute('open');}};fold();m.once('load',fold);   // credits start folded (the i button opens them): unfolded they cover a third of the small map
 var el=document.createElement('div');el.id='stvMmk';el.style.cssText='width:56px;height:56px;pointer-events:none';
 el.innerHTML='<svg viewBox="-28 -28 56 56" width="56" height="56" style="display:block;overflow:visible"><path d="M0 0L-16 -22A27 27 0 0 1 16 -22Z" fill="rgba(245,179,1,.45)" stroke="rgba(150,105,0,.8)" stroke-width="1"/><circle r="7.5" fill="#3a3223"/><circle r="6" fill="#F5B301" stroke="#fff" stroke-width="2"/></svg>';
 STV.mmk=new maplibregl.Marker({element:el,rotationAlignment:'map',pitchAlignment:'map'}).setLngLat(ll(STV.x,STV.y)).setRotation(STV.th).addTo(m);
 m.on('click',function(e){var t=stvTarget(e.lngLat.lng,e.lngLat.lat,m.getZoom());if(!t.ok){stvSay(t.why==='out'?STVT.out:STVT.bld);return;}stvOpen(t,true);});
 m.on('zoomend',function(){STV.mz=m.getZoom();});}
function stvMiniOff(){var box=document.getElementById('stvMini');if(STV.mmk){STV.mmk.remove();STV.mmk=null;}if(STV.mini){try{STV.mini.remove();}catch(e){}STV.mini=null;}if(box)box.style.display='none';}
// full screen: the window fills the browser window (and the screen where the browser allows it); Esc or the button leaves
function stvFull(on){on=!!on;if(!!STV.full===on)return;var P=document.getElementById('stv'),cv=document.getElementById('stvCv'),wr=cv.parentNode,bg=document.getElementById('stvBig');STV.full=on;
 if(on){STV.css0=P.style.cssText;P.style.cssText='display:flex;flex-direction:column;position:fixed;left:0;top:0;width:100vw;height:100vh;background:#fff;padding:7px 10px 8px;z-index:10000;box-sizing:border-box;overflow:hidden';wr.style.flex='1';wr.style.minHeight='0';cv.style.height='100%';cv.style.aspectRatio='auto';bg.style.display='none';
  try{var q=P.requestFullscreen?P.requestFullscreen():(P.webkitRequestFullscreen?P.webkitRequestFullscreen():null);if(q&&q.catch)q.catch(function(){});}catch(e){}}
 else{P.style.cssText=STV.css0||'';P.style.display=STV.on?'block':'none';wr.style.flex='';wr.style.minHeight='';cv.style.height='';cv.style.aspectRatio='16/9';bg.style.display='';
  try{if(document.fullscreenElement||document.webkitFullscreenElement)(document.exitFullscreen||document.webkitExitFullscreen).call(document);}catch(e){}}
 if(!on)stvMiniOff();stvResize();stvKick();setTimeout(function(){stvResize();stvKick();if(STV.full)stvMiniOn();else stvMiniOff();},300);}
// header button: bring the figure back into view on the map (centred in the part of the map that the window does not cover, zoom >= 18) and flash a ring around it
function stvLocate(){if(!STV.on)return;if(STV.full)stvFull(false);var c=map.getContainer().getBoundingClientRect(),p=document.getElementById('stv').getBoundingClientRect(),tx=c.width/2,ty=c.height/2,L=p.left-c.left,T=p.top-c.top;
 if(tx>L-40&&ty>T-40){if(L>=T*1.2&&L>160)tx=L/2;else if(T>120)ty=T/2;else if(L>120)tx=L/2;}
 map.easeTo({center:ll(STV.x,STV.y),zoom:Math.max(map.getZoom(),18),offset:[tx-c.width/2,ty-c.height/2],duration:700});
 if(!document.getElementById('stvCss')){var st=document.createElement('style');st.id='stvCss';st.textContent='@keyframes stvPulse{0%{transform:scale(.25);opacity:.95}100%{transform:scale(1.5);opacity:0}}';document.head.appendChild(st);}
 var el=STV.mk&&STV.mk.getElement();if(!el)return;var o=document.getElementById('stvRing');if(o)o.remove();var r=document.createElement('div');r.id='stvRing';r.style.cssText='position:absolute;left:0;top:0;width:64px;height:64px;box-sizing:border-box;border:4px solid #d6336c;border-radius:50%;pointer-events:none;animation:stvPulse 1s ease-out 4';el.appendChild(r);clearTimeout(STV.rt);STV.rt=setTimeout(function(){r.remove();},4200);}
// ---- the window
(function(){var P=document.createElement('div');P.id='stv';var WS='min(480px,calc(100% - 66px))',WB='min(900px,calc(100% - 66px),calc((100vh - 200px)*16/9))';
 P.style.cssText='display:none;position:absolute;right:54px;bottom:64px;width:'+WS+';background:rgba(255,255,255,.97);border:1px solid #d8d6cc;border-radius:10px;padding:7px 10px 8px;box-shadow:0 2px 12px rgba(0,0,0,.14);z-index:6;overflow:hidden;box-sizing:border-box';
 P.innerHTML='<div id="stvHdr" style="display:flex;justify-content:space-between;align-items:center;margin-bottom:4px;cursor:move;touch-action:none"><b style="font-size:12px;display:flex;align-items:center;gap:4px">'+STVICON+'<span>'+STVT.title+'</span></b><span style="white-space:nowrap;display:flex;align-items:center"><span id="stvSave" title="'+STVT.save+'" style="cursor:pointer;color:#666;line-height:0;margin-right:10px"><svg viewBox="0 0 24 24" width="15" height="15" style="display:block;pointer-events:none" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M7 3.5h10a1 1 0 0 1 1 1v16l-6-3.7-6 3.7v-16a1 1 0 0 1 1-1z"/><path d="M12 7.3v5.4M9.3 10h5.4"/></svg></span><span id="stvLoc" title="'+STVT.loc+'" style="cursor:pointer;color:#666;line-height:0;margin-right:10px"><svg viewBox="0 0 24 24" width="15" height="15" style="display:block;pointer-events:none" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round"><circle cx="12" cy="12" r="6.5"/><circle cx="12" cy="12" r="1.6" fill="currentColor"/><path d="M12 1.8v3.7M12 18.5v3.7M1.8 12h3.7M18.5 12h3.7"/></svg></span><span id="stvBig" title="'+STVT.big+'" style="cursor:pointer;color:#999;font-size:14px;line-height:1;margin-right:10px">&#10530;</span><span id="stvFs" title="'+STVT.full+'" style="cursor:pointer;color:#666;line-height:0;margin-right:10px"><svg viewBox="0 0 24 24" width="14" height="14" style="display:block;pointer-events:none" fill="none" stroke="currentColor" stroke-width="2.2" stroke-linecap="round" stroke-linejoin="round"><path d="M4 9V4h5M15 4h5v5M20 15v5h-5M9 20H4v-5"/></svg></span><span id="stvX" title="'+STVT.close+'" style="cursor:pointer;color:#999;font-size:15px;line-height:1">&times;</span></span></div>'+
  '<div style="position:relative"><canvas id="stvCv" tabindex="0" style="width:100%;aspect-ratio:16/9;border-radius:6px;background:#c2d8ea;display:block;touch-action:none;cursor:grab;outline:none"></canvas><div style="position:absolute;left:8px;top:8px;display:flex;gap:6px"><button id="stvTree" type="button" title="'+STVT.trT+'" style="font-size:11px;line-height:1.2;padding:4px 9px;border-radius:13px;border:1px solid rgba(0,0,0,.25);background:rgba(255,255,255,.82);cursor:pointer;color:#333"></button><select id="stvGnd" title="'+STVT.gndT+'" style="font-size:11px;line-height:1.2;padding:4px 9px;border-radius:13px;border:1px solid rgba(0,0,0,.25);background:rgba(255,255,255,.82);cursor:pointer;color:#333;max-width:190px;outline:none"></select></div><div id="stvMini" title="'+STVT.mini+'" style="display:none;position:absolute;left:10px;bottom:10px;width:min(300px,34vw);height:min(210px,30vh);border:2px solid #fff;border-radius:8px;box-shadow:0 1px 8px rgba(0,0,0,.45);overflow:hidden;background:#e9edf0"><div id="stvMiniMap" style="position:absolute;left:0;top:0;width:100%;height:100%"></div></div><div id="stvN" title="'+STVT.north+'" style="position:absolute;right:8px;top:8px;width:46px;height:46px;border-radius:50%;background:rgba(255,255,255,.85);border:1px solid rgba(0,0,0,.25);box-shadow:0 1px 4px rgba(0,0,0,.25);cursor:pointer;user-select:none;-webkit-user-select:none;touch-action:manipulation"><svg id="stvNi" viewBox="-23 -23 46 46" width="46" height="46" style="display:block;pointer-events:none"><path d="M0 -19L6 0H-6Z" fill="#d6336c" stroke="#8a1c40" stroke-width=".8" stroke-linejoin="round"/><path d="M0 19L6 0H-6Z" fill="#fff" stroke="#777" stroke-width=".8" stroke-linejoin="round"/><circle r="2" fill="#3a3223"/><text x="0" y="-9.2" text-anchor="middle" font-size="7.5" font-weight="700" font-family="Arial,sans-serif" fill="#fff">N</text></svg></div><div id="stvPad" style="position:absolute;left:50%;bottom:7px;transform:translateX(-50%);display:flex;gap:5px"></div></div>'+
  '<div id="stvInfo" style="font-size:11px;color:#333;margin-top:4px;min-height:14px"></div><div id="stvHelp" style="font-size:10px;color:#888;margin-top:2px;line-height:1.35">'+STVT.help+'</div>';
 document.getElementById('map').appendChild(P);
 var cv=document.getElementById('stvCv'),pad=document.getElementById('stvPad'),dg=null;
 [['tl','&#9664;'],['f','&#9650;'],['b','&#9660;'],['tr','&#9654;']].forEach(function(a,i){var b=document.createElement('button');b.type='button';b.id='stvK'+a[0];b.title=STVT.pad[i];b.setAttribute('aria-label',STVT.pad[i]);b.innerHTML=a[1];
  b.style.cssText='width:30px;height:30px;border-radius:50%;border:1px solid rgba(0,0,0,.25);background:rgba(255,255,255,.78);font-size:11px;line-height:1;cursor:pointer;padding:0;color:#333;touch-action:none;user-select:none;-webkit-user-select:none';
  b.addEventListener('pointerdown',function(e){e.preventDefault();try{b.setPointerCapture(e.pointerId);}catch(x){}STV.keys[a[0]]=1;stvKick();});
  ['pointerup','pointercancel','lostpointercapture'].forEach(function(n){b.addEventListener(n,function(){delete STV.keys[a[0]];});});pad.appendChild(b);});
 cv.addEventListener('pointerdown',function(e){if(e.button)return;try{cv.focus({preventScroll:true});}catch(x){}dg={id:e.pointerId,x:e.clientX,y:e.clientY,t:performance.now(),mv:0};try{cv.setPointerCapture(e.pointerId);}catch(x){}cv.style.cursor='grabbing';e.preventDefault();});
 cv.addEventListener('pointermove',function(e){if(!dg||e.pointerId!==dg.id)return;var dx=e.clientX-dg.x,dy=e.clientY-dg.y;dg.x=e.clientX;dg.y=e.clientY;dg.mv+=Math.abs(dx)+Math.abs(dy);if(dg.mv<4)return;var k=STV.fov/(cv.clientHeight||1);STV.th=((STV.th-dx*k)%360+360)%360;STV.ph=Math.max(-55,Math.min(75,STV.ph+dy*k));stvKick();});
 function up(e,ok){if(!dg||e.pointerId!==dg.id)return;var d=dg;dg=null;cv.style.cursor='grab';try{cv.releasePointerCapture(d.id);}catch(x){}if(ok&&d.mv<4&&performance.now()-d.t<600)stvClick(e);}
 cv.addEventListener('pointerup',function(e){up(e,true);});cv.addEventListener('pointercancel',function(e){up(e,false);});
 cv.addEventListener('wheel',function(e){e.preventDefault();STV.fov=Math.max(30,Math.min(95,STV.fov+(e.deltaY>0?4:-4)));stvKick();},{passive:false});
 var KM={ArrowUp:'f',KeyW:'f',ArrowDown:'b',KeyS:'b',ArrowLeft:'tl',ArrowRight:'tr',KeyA:'l',KeyD:'r'};
 cv.addEventListener('keydown',function(e){if(e.code==='Escape'){if(STV.full)stvFull(false);else stvClose();return;}var k=KM[e.code];if(!k||e.ctrlKey||e.metaKey||e.altKey)return;e.preventDefault();STV.keys[k]=1;stvKick();});
 cv.addEventListener('keyup',function(e){var k=KM[e.code];if(k)delete STV.keys[k];});cv.addEventListener('blur',function(){STV.keys={};});
 document.getElementById('stvX').onclick=stvClose;document.getElementById('stvSave').onclick=function(){if(typeof vwSave==='function')vwSave('stv');};document.getElementById('stvLoc').onclick=stvLocate;document.getElementById('stvFs').onclick=function(){stvFull(!STV.full);};document.getElementById('stvTree').onclick=function(){STV.tr=!STV.tr;stvRast();stvKick();};stvRast();(function(n){var lt=0;n.addEventListener('dblclick',function(e){e.preventDefault();stvNorth();});n.addEventListener('pointerup',function(e){if(e.pointerType==='mouse')return;var t=performance.now();if(t-lt<420){lt=0;stvNorth();}else lt=t;});})(document.getElementById('stvN'));(function(g){var o=[['map',STVT.gndM]],bs=document.getElementById('bmSel');if(bs)for(var i=0;i<bs.options.length;i++){var v=bs.options[i].value;if(v!=='none'&&TSRC[v])o.push([v,bs.options[i].textContent]);}o.push(['none',STVT.gndP]);
  o.forEach(function(a){var e=document.createElement('option');e.value=a[0];e.textContent=STVT.gnd+': '+a[1];e.style.color='#333';e.style.background='#fff';g.appendChild(e);});g.value=STV.gm;g.onchange=function(){STV.gm=g.value;stvGround();stvKick();try{document.getElementById('stvCv').focus({preventScroll:true});}catch(e){}};})(document.getElementById('stvGnd'));stvGround();
 map.on('styledata',function(){if(!STV.on||STV.gm!=='map')return;clearTimeout(STV.gst);STV.gst=setTimeout(function(){if(STV.on&&STV.gm==='map'&&stvGndKey()!==STV.gk)stvGround();},300);});   // another Basemap chosen in the panel: a ground set to "same as the map" follows
 ['fullscreenchange','webkitfullscreenchange'].forEach(function(n){document.addEventListener(n,function(){if(STV.full&&!(document.fullscreenElement||document.webkitFullscreenElement)&&STV.fsIn)stvFull(false);STV.fsIn=!!(document.fullscreenElement||document.webkitFullscreenElement);if(STV.on){stvResize();stvKick();}});});
 document.getElementById('stvBig').onclick=function(){STV.big=!STV.big;P.style.width=STV.big?WB:WS;stvResize();stvKick();if(typeof vwPlace==='function')vwPlace();};
 window.addEventListener('resize',function(){if(STV.on){stvResize();stvKick();}});
 var hd=document.getElementById('stvHdr'),mvp=null;
 hd.addEventListener('pointerdown',function(e){if(e.button||STV.full||e.target.id==='stvX'||e.target.id==='stvBig'||e.target.id==='stvLoc'||e.target.id==='stvSave'||e.target.id==='stvFs')return;var r=P.getBoundingClientRect(),m=document.getElementById('map').getBoundingClientRect();mvp={id:e.pointerId,dx:e.clientX-r.left,dy:e.clientY-r.top,mx:m.left,my:m.top};try{hd.setPointerCapture(e.pointerId);}catch(x){}e.preventDefault();});
 hd.addEventListener('pointermove',function(e){if(!mvp||e.pointerId!==mvp.id)return;P.style.right='auto';P.style.bottom='auto';P.style.left=(e.clientX-mvp.dx-mvp.mx)+'px';P.style.top=Math.max(0,e.clientY-mvp.dy-mvp.my)+'px';});
 ['pointerup','pointercancel'].forEach(function(n){hd.addEventListener(n,function(e){if(mvp&&e.pointerId===mvp.id)mvp=null;});});
 // the drop is finished through a hidden control so that a split build can fetch the 3D data first and then run it
 var go=document.createElement('span');go.id='stvGo';go.style.display='none';document.body.appendChild(go);
 go.onclick=function(){var p=STV.pend;if(!p)return;
  if(p.exact){var hr=document.getElementById('hr'),hi=D.hours.indexOf(p.h);if(hr&&hi>=0&&+hr.value!==hi){hr.value=hi;hr.oninput();}STV.th=+p.th||0;STV.ph=+p.ph||0;STV.fov=Math.max(30,Math.min(95,+p.fov||74));STV.tr=!!p.tr;if(p.gm!==undefined&&p.gm!==null){var gq=(p.gm===0||p.gm===false)?'none':(p.gm===1||p.gm===true)?'map':String(p.gm);STV.gm=(gq==='map'||gq==='none'||TSRC[gq])?gq:'map';}stvOpen({ok:true,x:p.x,y:p.y},true);return;}   // a saved street view: exact spot, direction, hour, tree raster
  var t=stvTarget(p.lng,p.lat);if(!t.ok){stvTip(t.why==='out'?STVT.out:STVT.bld);return;}stvOpen(t);};
 updateSunLight=(function(f){return function(){var r=f.apply(this,arguments);try{if(STV.on&&STV.r){stvSun(true);stvKick();}}catch(e){}return r;};})(updateSunLight);
})();
// ---- the figure button: press, drag onto the map, release
function stvDragInit(btn){var st=null,ghost=null,hint=null;
 function feet(e){return [e.clientX,e.clientY-(e.pointerType==='touch'?34:0)];}
 function onMap(p){var el=document.elementFromPoint(p[0],p[1]);return !!el&&(el===map.getCanvas()||(!!el.closest&&!!el.closest('.maplibregl-canvas-container')));}
 function end(e,drop){if(!st)return;var s=st;st=null;try{btn.releasePointerCapture(s.id);}catch(x){}btn.style.opacity='';if(ghost){ghost.remove();ghost=null;}if(hint){hint.remove();hint=null;}
  if(!s.drag){if(drop)stvTip(STVT.drag);return;}if(!drop)return;
  var p=feet(e);if(!onMap(p)){stvTip(STVT.out);return;}
  var r=map.getContainer().getBoundingClientRect(),q=map.unproject([p[0]-r.left,p[1]-r.top]);STV.pend={lng:q.lng,lat:q.lat};document.getElementById('stvGo').onclick();}
 btn.addEventListener('pointerdown',function(e){if(e.button)return;e.preventDefault();st={id:e.pointerId,x:e.clientX,y:e.clientY,drag:false};try{btn.setPointerCapture(e.pointerId);}catch(x){}});
 btn.addEventListener('pointermove',function(e){if(!st||e.pointerId!==st.id)return;
  if(!st.drag){if(Math.hypot(e.clientX-st.x,e.clientY-st.y)<5)return;st.drag=true;btn.style.opacity='.35';
   ghost=document.createElement('div');ghost.id='stvGhost';ghost.style.cssText='position:fixed;z-index:9999;pointer-events:none;width:34px;height:34px;margin:-33px 0 0 -17px;filter:drop-shadow(0 2px 2px rgba(0,0,0,.35))';ghost.innerHTML=STVICON.replace('width="20" height="20"','width="34" height="34"');document.body.appendChild(ghost);
   hint=document.createElement('div');hint.id='stvHint';hint.style.cssText='position:fixed;z-index:9998;pointer-events:none;width:16px;height:16px;margin:-8px 0 0 -8px;border-radius:50%;box-sizing:border-box;display:none';document.body.appendChild(hint);}
  var p=feet(e);ghost.style.left=p[0]+'px';ghost.style.top=p[1]+'px';
  if(!onMap(p)){hint.style.display='none';return;}
  var r=map.getContainer().getBoundingClientRect(),q=map.unproject([p[0]-r.left,p[1]-r.top]),t=stvTarget(q.lng,q.lat),c=map.project(ll(t.x,t.y));
  hint.style.display='block';hint.dataset.ok=t.ok?(t.net?'net':'free'):t.why;hint.style.left=(r.left+c.x)+'px';hint.style.top=(r.top+c.y)+'px';hint.style.border='3px solid '+(t.ok?'#0F9E75':'#d6336c');hint.style.background=t.ok?(t.net?'#0F9E75':'rgba(15,158,117,.25)'):'rgba(214,51,108,.3)';});
 btn.addEventListener('pointerup',function(e){if(st&&e.pointerId===st.id)end(e,true);});
 btn.addEventListener('pointercancel',function(e){if(st&&e.pointerId===st.id)end(e,false);});}
map.addControl({onAdd:function(){var d=document.createElement('div');d.className='maplibregl-ctrl maplibregl-ctrl-group';d.innerHTML='<button id="stvBtn" type="button" title="'+STVT.btn+'" aria-label="'+STVT.btn+'" style="display:flex;align-items:center;justify-content:center;touch-action:none;cursor:grab">'+STVICON.replace('width="20" height="20"','width="25" height="25"')+'</button>';stvDragInit(d.firstChild);return d;},onRemove:function(){}},'bottom-right');
/*1227 saved views: the bottom-right bar gets previous / next view (history of the map camera) and saved views (the map view, or the street view position, direction and hour, each with a snapshot picture). Kept in this browser only: the list and small pictures in localStorage, the full-size pictures in IndexedDB*/
const VWT={prev:'Previous view',next:'Next view',save:'Save the current view (street view open: its position and a snapshot of the view; otherwise the map view)',list:'Saved views',addM:'+ Map view',addS:'+ Street view',addMT:'Save the current map view (position, zoom, rotation and tilt)',addST:'Save the street view: position, direction, hour and a snapshot of the view',none:'No saved views yet. Use the buttons above to save the current map view; with the street view open you can save its position and a snapshot.',note:'Kept in this browser only, never uploaded; clearing the browser data removes them.',map:'Map',stv:'Street view',ok:'Saved ({n} in total)',full:'{n} views saved, the limit; delete some first',err:'The browser does not allow storage; this view is kept only until the page is closed',go:'Go back to this view',dl:'Download the snapshot picture',ren:'Rename',del:'Delete',renQ:'Name of the view',delQ:'Delete this saved view?',nostv:'The street view is not open: drag the figure onto the map first',noimg:'This view has no snapshot picture',close:'Close'};
var VW={h:[],i:-1,hf:false,list:null,mem:{},db:null,max:60,key:'swViews1'};
// ---- previous / next view: every finished move of the map adds one entry; moves made by the two buttons add none; the map following the street-view walker counts as one entry
function vwCam(){var c=map.getCenter();return {c:[+c.lng.toFixed(6),+c.lat.toFixed(6)],z:+map.getZoom().toFixed(2),b:+map.getBearing().toFixed(1),p:+map.getPitch().toFixed(1)};}
function vwSame(a,b){return !!a&&!!b&&Math.abs(a.c[0]-b.c[0])<2e-6&&Math.abs(a.c[1]-b.c[1])<2e-6&&Math.abs(a.z-b.z)<0.011&&Math.abs(a.b-b.b)<0.2&&Math.abs(a.p-b.p)<0.2;}
function vwBtn(){var a=document.getElementById('vwPrev'),b=document.getElementById('vwNext');if(a){a.disabled=VW.i<=0;a.style.opacity=a.disabled?'.3':'';}if(b){b.disabled=VW.i>=VW.h.length-1;b.style.opacity=b.disabled?'.3':'';}}
function vwHist(e){if(e&&e.vwN)return;var v=vwCam(),cur=VW.h[VW.i],f=!!(e&&e.stvF);if(vwSame(cur,v))return;
 if(f&&VW.hf&&cur){VW.h[VW.i]=v;return;}
 VW.h.length=VW.i+1;VW.h.push(v);if(VW.h.length>80)VW.h.shift();VW.i=VW.h.length-1;VW.hf=f;vwBtn();}
function vwGo(d){var j=VW.i+d;if(j<0||j>=VW.h.length)return;VW.i=j;VW.hf=false;var v=VW.h[j];map.easeTo({center:v.c,zoom:v.z,bearing:v.b,pitch:v.p,duration:450},{vwN:1});vwBtn();}
// ---- saved views
function vwEsc(t){return String(t).replace(/[&<>"']/g,function(c){return {'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c];});}
function vwList(){if(VW.list)return VW.list;var a=[];try{a=JSON.parse(localStorage.getItem(VW.key)||'[]');}catch(e){}
 VW.list=(Array.isArray(a)?a:[]).filter(function(it){return it&&/^v[a-z0-9]{3,20}$/.test(it.id)&&Array.isArray(it.c)&&isFinite(it.c[0])&&isFinite(it.c[1])&&isFinite(it.z);});return VW.list;}
function vwStore(){try{localStorage.setItem(VW.key,JSON.stringify(VW.list));return true;}catch(e){return false;}}
function vwFind(id){var L=vwList();for(var i=0;i<L.length;i++)if(L[i].id===id)return L[i];return null;}
function vwDb(cb){if(VW.db)return cb(VW.db);try{var q=indexedDB.open('swViews',1);q.onupgradeneeded=function(){q.result.createObjectStore('img');};q.onsuccess=function(){VW.db=q.result;cb(VW.db);};q.onerror=function(){cb(null);};}catch(e){cb(null);}}
function vwPut(id,b){vwDb(function(db){if(!db)return;try{db.transaction('img','readwrite').objectStore('img').put(b,id);}catch(e){}});}
function vwGet(id,cb){vwDb(function(db){if(!db)return cb(null);try{var r=db.transaction('img').objectStore('img').get(id);r.onsuccess=function(){cb(r.result||null);};r.onerror=function(){cb(null);};}catch(e){cb(null);}});}
function vwDrop(id){delete VW.mem[id];vwDb(function(db){if(!db)return;try{db.transaction('img','readwrite').objectStore('img').delete(id);}catch(e){}});}
function vwMsg(t,good){stvTip(t);if(STV.on&&STV.full)stvSay(t,good?'#2e7d32':'');}
// the picture: a copy of the WebGL canvas taken right after it has been drawn (the drawing buffer is only valid then)
function vwCopy(src){var c=document.createElement('canvas');c.width=src.width;c.height=src.height;c.getContext('2d').drawImage(src,0,0);return c;}
function vwThumb(src){var w=240,h=135,c=document.createElement('canvas');c.width=w;c.height=h;var k=Math.max(w/src.width,h/src.height),dw=src.width*k,dh=src.height*k;c.getContext('2d').drawImage(src,(w-dw)/2,(h-dh)/2,dw,dh);return c.toDataURL('image/jpeg',0.72);}
function vwShot(kind,cb){if(kind==='stv'){var c=null;try{stvCam();STV.r.render(STV.scene,STV.cam);c=vwCopy(document.getElementById('stvCv'));}catch(e){}cb(c);return;}
 var done=false,f=function(){if(done)return;done=true;var c=null;try{c=vwCopy(map.getCanvas());}catch(e){}cb(c);};map.once('render',f);map.triggerRepaint();setTimeout(function(){if(!done){done=true;map.off('render',f);cb(null);}},1500);}
function vwSave(kind){kind=kind||(STV.on?'stv':'map');if(kind==='stv'&&!STV.on){stvTip(VWT.nostv);return;}var L=vwList();if(L.length>=VW.max){vwMsg(VWT.full.replace('{n}',L.length));return;}
 vwShot(kind,function(cv){var d=new Date(),cam=vwCam(),it={id:'v'+d.getTime().toString(36)+Math.floor(Math.random()*46656).toString(36),k:kind,t:d.getTime(),c:cam.c,z:cam.z,b:cam.b,p:cam.p};
  if(kind==='stv'){var q=ll(STV.x,STV.y),th=Math.round(((STV.th%360)+360)%360)%360;it.s=[+q[0].toFixed(7),+q[1].toFixed(7)];it.th=+STV.th.toFixed(1);it.ph=+STV.ph.toFixed(1);it.fov=STV.fov;it.h=D.hours[hidx()];it.tr=STV.tr?1:0;it.gm=STV.gm;it.n=VWT.stv+' · '+it.h+':00 · '+STVT.dir[Math.round(th/45)%8]+' '+th+'°';}
  else it.n=VWT.map+' · z'+cam.z.toFixed(1);
  if(cv){try{it.im=vwThumb(cv);}catch(e){}try{cv.toBlob(function(b){if(b){VW.mem[it.id]=b;vwPut(it.id,b);}},'image/png');}catch(e){}}
  L.unshift(it);var ok=vwStore();vwDraw();vwMsg(ok?VWT.ok.replace('{n}',L.length):VWT.err,ok);});}
// back to a saved view: the map camera; for a street view also the walker's spot, direction, hour and tree raster (through #stvGo, so that a split build fetches the 3D data first)
function vwOpen(id){var it=vwFind(id);if(!it)return;map.easeTo({center:it.c,zoom:it.z,bearing:+it.b||0,pitch:+it.p||0,duration:600});
 if(it.k==='stv'&&Array.isArray(it.s)&&isFinite(it.s[0])&&isFinite(it.s[1])){var m=stvM(+it.s[0],+it.s[1]);STV.pend={exact:1,x:m[0],y:m[1],th:it.th,ph:it.ph,fov:it.fov,h:it.h,tr:it.tr,gm:it.gm};document.getElementById('stvGo').onclick();}}
function vwStamp(t,file){var d=new Date(t),p=function(n){return (n<10?'0':'')+n;};return file?d.getFullYear()+p(d.getMonth()+1)+p(d.getDate())+'_'+p(d.getHours())+p(d.getMinutes())+p(d.getSeconds()):p(d.getMonth()+1)+'-'+p(d.getDate())+' '+p(d.getHours())+':'+p(d.getMinutes());}
function vwDl(id){var it=vwFind(id);if(!it)return;var name='ShadeWalk_'+(it.k==='stv'?'streetview':'map')+'_'+vwStamp(it.t,true);
 function out(href,ext,rev){var a=document.createElement('a');a.href=href;a.download=name+ext;a.id='vwA';document.body.appendChild(a);a.click();a.remove();VW.dl=name+ext;if(rev)setTimeout(function(){URL.revokeObjectURL(href);},5000);}
 function fin(b){if(b)out(URL.createObjectURL(b),'.png',1);else if(it.im&&/^data:image\/jpeg;base64,[A-Za-z0-9+\/=]+$/.test(it.im))out(it.im,'.jpg');else stvTip(VWT.noimg);}
 if(VW.mem[id])fin(VW.mem[id]);else vwGet(id,fin);}
function vwDraw(){var L=vwList(),n=document.getElementById('vwCnt'),el=document.getElementById('vwL'),as=document.getElementById('vwAddS');if(n){n.textContent=L.length;n.style.display=L.length?'block':'none';}if(as)as.style.opacity=STV.on?'':'.45';if(!el)return;if(document.getElementById('vwP').style.display==='none')return;
 var IC='cursor:pointer;color:#777;font-size:13px;line-height:1;padding:2px 5px;border-radius:4px',h='';
 L.forEach(function(it){var im=it.im&&/^data:image\/jpeg;base64,[A-Za-z0-9+\/=]+$/.test(it.im)?'<img src="'+it.im+'" alt="" style="width:88px;height:50px;object-fit:cover;border-radius:5px;flex:none;display:block;border:1px solid #ddd">':'<div style="width:88px;height:50px;border-radius:5px;flex:none;background:#eceae3;border:1px solid #ddd"></div>';
  h+='<div class="vwI" data-id="'+it.id+'" data-k="'+(it.k==='stv'?'stv':'map')+'" title="'+VWT.go+'" style="display:flex;gap:8px;align-items:center;padding:5px;border:1px solid #e3e1d8;border-radius:7px;margin-top:5px;cursor:pointer;background:#fff">'+im+'<div style="flex:1;min-width:0"><div class="vwN" style="font-size:11.5px;font-weight:600;color:#333;white-space:nowrap;overflow:hidden;text-overflow:ellipsis">'+vwEsc(it.n||'')+'</div><div style="font-size:10px;color:#888;margin-top:1px">'+vwStamp(it.t)+'</div><div style="margin-top:2px;margin-left:-5px"><span data-a="dl" title="'+VWT.dl+'" style="'+IC+'">&#10515;</span><span data-a="ren" title="'+VWT.ren+'" style="'+IC+'">&#9998;</span><span data-a="del" title="'+VWT.del+'" style="'+IC+'">&times;</span></div></div></div>';});
 el.innerHTML=h||'<div style="font-size:11px;color:#888;line-height:1.45;padding:8px 2px">'+VWT.none+'</div>';vwPlace();}
// the panel sits beside the bar; while the street-view window is in the way it moves above that window (or to its left when there is no room above)
function vwPlace(){var P=document.getElementById('vwP'),S=document.getElementById('stv');if(!P||P.style.display==='none')return;P.style.right='54px';P.style.bottom='64px';P.style.maxHeight='min(560px,calc(100% - 90px))';
 if(!S||S.style.display==='none'||STV.full)return;var m=document.getElementById('map').getBoundingClientRect(),r=S.getBoundingClientRect(),p=P.getBoundingClientRect();
 if(!(p.left<r.right&&p.right>r.left&&p.top<r.bottom&&p.bottom>r.top))return;var above=r.top-m.top-18;
 if(above>=210){P.style.bottom=Math.round(m.bottom-r.top+8)+'px';P.style.maxHeight=Math.round(Math.min(560,above))+'px';}else if(r.left-m.left>290)P.style.right=Math.round(m.right-r.left+8)+'px';}
function vwPanel(on){var P=document.getElementById('vwP');if(!P)return;if(on===undefined)on=P.style.display==='none';P.style.display=on?'flex':'none';if(on)vwDraw();}
(function(){var P=document.createElement('div');P.id='vwP';
 P.style.cssText='display:none;flex-direction:column;position:absolute;right:54px;bottom:64px;width:min(270px,calc(100% - 66px));max-height:min(560px,calc(100% - 90px));background:rgba(255,255,255,.98);border:1px solid #d8d6cc;border-radius:10px;padding:8px 10px 8px;box-shadow:0 2px 12px rgba(0,0,0,.18);z-index:7;box-sizing:border-box';
 var BS='flex:1;font-size:11.5px;line-height:1.2;padding:6px 4px;border-radius:6px;border:1px solid #cfcdc3;background:#f6f5f0;cursor:pointer;color:#333';
 P.innerHTML='<div style="display:flex;justify-content:space-between;align-items:center;margin-bottom:6px"><b style="font-size:12px">'+VWT.list+'</b><span id="vwX" title="'+VWT.close+'" style="cursor:pointer;color:#999;font-size:15px;line-height:1">&times;</span></div>'+
  '<div style="display:flex;gap:6px"><button id="vwAddM" type="button" title="'+VWT.addMT+'" style="'+BS+'">'+VWT.addM+'</button><button id="vwAddS" type="button" title="'+VWT.addST+'" style="'+BS+'">'+VWT.addS+'</button></div>'+
  '<div id="vwL" style="overflow-y:auto;flex:1;min-height:0;margin-top:2px"></div><div style="font-size:10px;color:#999;margin-top:6px;line-height:1.35">'+VWT.note+'</div>';
 document.getElementById('map').appendChild(P);
 document.getElementById('vwX').onclick=function(){vwPanel(false);};document.getElementById('vwAddM').onclick=function(){vwSave('map');};document.getElementById('vwAddS').onclick=function(){vwSave('stv');};
 document.getElementById('vwL').addEventListener('click',function(e){var c=e.target.closest?e.target.closest('.vwI'):null;if(!c)return;var id=c.dataset.id,a=e.target.dataset?e.target.dataset.a:'',it=vwFind(id);if(!it)return;
  if(a==='dl'){vwDl(id);return;}
  if(a==='ren'){var n=prompt(VWT.renQ,it.n||'');if(n!==null){n=n.replace(/\s+/g,' ').trim().slice(0,60);if(n){it.n=n;vwStore();vwDraw();}}return;}
  if(a==='del'){if(confirm(VWT.delQ)){VW.list=vwList().filter(function(x){return x.id!==id;});vwStore();vwDrop(id);vwDraw();}return;}
  vwOpen(id);});
 var SV='<svg viewBox="0 0 24 24" width="19" height="19" style="display:block;pointer-events:none" fill="none" stroke="#333" stroke-width="2" stroke-linecap="round" stroke-linejoin="round">',BT='display:flex;align-items:center;justify-content:center;position:relative';
 function ctl(html,wire){map.addControl({onAdd:function(){var d=document.createElement('div');d.className='maplibregl-ctrl maplibregl-ctrl-group';d.innerHTML=html;wire(d);return d;},onRemove:function(){}},'bottom-right');}
 ctl('<button id="vwPrev" type="button" title="'+VWT.prev+'" aria-label="'+VWT.prev+'" style="'+BT+'">'+SV+'<path d="M9 14l-4-4 4-4"/><path d="M5 10h10a4 4 0 0 1 0 8h-2"/></svg></button><button id="vwNext" type="button" title="'+VWT.next+'" aria-label="'+VWT.next+'" style="'+BT+'">'+SV+'<path d="M15 14l4-4-4-4"/><path d="M19 10H9a4 4 0 0 0 0 8h2"/></svg></button>',
  function(d){d.children[0].onclick=function(){vwGo(-1);};d.children[1].onclick=function(){vwGo(1);};});
 ctl('<button id="vwSaveB" type="button" title="'+VWT.save+'" aria-label="'+VWT.save+'" style="'+BT+'">'+SV+'<path d="M7 3.5h10a1 1 0 0 1 1 1v16l-6-3.7-6 3.7v-16a1 1 0 0 1 1-1z"/><path d="M12 7.3v5.4M9.3 10h5.4"/></svg></button><button id="vwListB" type="button" title="'+VWT.list+'" aria-label="'+VWT.list+'" style="'+BT+'">'+SV+'<path d="M10 7h8a1 1 0 0 1 1 1v13l-5-3-5 3V8a1 1 0 0 1 1-1z"/><path d="M5.5 16.5V4.5a1 1 0 0 1 1-1h8"/></svg><span id="vwCnt" style="display:none;position:absolute;right:1px;top:1px;min-width:11px;height:11px;line-height:11px;padding:0 2px;border-radius:6px;background:#2e8b46;color:#fff;font-size:8px;font-weight:700;text-align:center;box-sizing:border-box;pointer-events:none"></span></button>',
  function(d){d.children[0].onclick=function(){vwSave();};d.children[1].onclick=function(){vwPanel();};});
 map.on('moveend',vwHist);})();
vwHist();vwBtn();vwDraw();/*1227 saved views end*/
/*1230 google 3d: Google Photorealistic 3D Tiles as another look of the street view (user 2026-12-30: "do the Google 3D mode of the local page first", "at most 1,000 a month" = the free allowance).
 The user's own Google Maps Platform key is pasted into the page and kept in this browser only (localStorage); it is never written into a page file. Root requests are counted in this browser, the mode stops at G3.maxM a month.
 A second three.js (ES modules: three + 3d-tiles-renderer, fetched when the mode is first turned on) draws on a canvas laid over the street-view canvas; its camera is the walker of the street view, so look / walk /
 click-to-walk / wheel / north arrow work unchanged. One root request per page load at most (a session lasts about 3 hours; no automatic renewal). The Google logo and the data credits are shown in the view.
 2026-12-30 (user: "publish the version with Google 3D on the main site"): the mode is in the public build too; every visitor uses a key of their own, none is in the page.*/
const G3T={btn:'Google 3D',btnT:'Google photorealistic 3D model (needs your own Google Maps Platform key). Click again for the schematic model',set:'Key and usage',keyH:'Paste your Google Maps Platform key (Map Tiles API enabled). The key is kept in this browser only; it is not written into the page and not sent to this website.',how:'How to get a key',ok:'Save and turn on',forget:'Forget the key',close:'Close',use:'This month: {n} / {m} root requests (counted in this browser: 1 for the first time the mode is turned on after the page is opened)',cap:'The limit of {m} this month (the free allowance) is reached; the mode is off until next month',lib:'Loading the 3D tiles program…',load:'Loading Google photorealistic 3D…',nolib:'The 3D tiles program could not be loaded (needs internet)',bad:'Google refused the request: check the key, that the Map Tiles API is enabled, and that the key restrictions allow this page',exp:'Google tiles keep failing: the session may have expired (about 3 hours); reload the page and turn the mode on again (counts 1)',fail:'Could not start:',has:'key saved (not shown)',nokey:'Paste the key first'};
var G3={on:false,busy:false,tiles:null,mod:null,r:null,scene:null,out:null,cam:null,rc:null,T:null,raf:0,gy:null,cy:null,gt:0,gx:1e9,gz:1e9,pox:null,poy:null,at:0,err:'',root:false,maxM:1000,keyK:'swG3Key',useK:'swG3Use',
 local:location.protocol==='file:'||/^(localhost|127\.0\.0\.1|\[::1\])$/.test(location.hostname),V:{three:'0.170.0',tiles:'0.5.5',cdn:'https://esm.sh/',draco:'https://www.gstatic.com/draco/versioned/decoders/1.5.7/',logo:'https://www.gstatic.com/images/branding/googlelogo/2x/googlelogo_light_color_92x30dp.png'}};
function g3Usage(){var d=new Date(),m=d.getFullYear()+'-'+('0'+(d.getMonth()+1)).slice(-2),u=null;try{u=JSON.parse(localStorage.getItem(G3.useK)||'null');}catch(e){}if(!u||u.m!==m||!(u.n>=0))u={m:m,n:0};return u;}
function g3Count(){var u=g3Usage();u.n++;try{localStorage.setItem(G3.useK,JSON.stringify(u));}catch(e){}return u.n;}
function g3Key(){try{return (localStorage.getItem(G3.keyK)||'').trim();}catch(e){return '';}}
// WGS84: ECEF of the point on the ellipsoid, its east / north / up unit vectors, and the two scale factors of Web-Mercator metres there (east-west a/(N cos lat), north-south a/(M cos lat): they differ by 0.67 % near the equator)
function g3Frame(lat,lng){var a=6378137,e2=6.69437999014e-3,p=lat*Math.PI/180,l=lng*Math.PI/180,sp=Math.sin(p),cp=Math.cos(p),sl=Math.sin(l),cl=Math.cos(l),w=1-e2*sp*sp,N=a/Math.sqrt(w),M=a*(1-e2)/Math.pow(w,1.5);
 return {P:[N*cp*cl,N*cp*sl,N*(1-e2)*sp],E:[-sl,cl,0],N:[-sp*cl,-sp*sl,cp],U:[cp*cl,cp*sl,sp],kx:a/(N*cp),kz:a/(M*cp)};}
// scene coordinates of the street view (x east, y up, z = -north; local Web-Mercator metres around STV.ox / STV.oy) from ECEF: 4 x 4, row-major
function g3Mat(){var q=ll(STV.ox,STV.oy),f=g3Frame(q[1],q[0]),P=f.P,E=f.E,N=f.N,U=f.U;function d(v){return v[0]*P[0]+v[1]*P[1]+v[2]*P[2];}
 return [f.kx*E[0],f.kx*E[1],f.kx*E[2],-f.kx*d(E), U[0],U[1],U[2],-d(U), -f.kz*N[0],-f.kz*N[1],-f.kz*N[2],f.kz*d(N), 0,0,0,1];}
function g3Place(){var T=G3.T,t=G3.tiles;if(!t)return;var q=ll(STV.ox,STV.oy),f=g3Frame(q[1],q[0]),P=f.P,E=f.E,N=f.N,U=f.U,g=t.group;function d(v){return v[0]*P[0]+v[1]*P[1]+v[2]*P[2];}
 g.quaternion.setFromRotationMatrix(new T.Matrix4().set(E[0],E[1],E[2],0, U[0],U[1],U[2],0, -N[0],-N[1],-N[2],0, 0,0,0,1));g.position.set(-d(E),-d(U),d(N));g.scale.set(1,1,1);G3.out.scale.set(f.kx,1,f.kz);G3.out.updateMatrixWorld(true);G3.pox=STV.ox;G3.poy=STV.oy;}
function g3Load(){if(G3.mod)return G3.mod;var V=G3.V,B=V.cdn,q='?deps=three@'+V.three;
 G3.mod=Promise.all([import(B+'three@'+V.three),import(B+'three@'+V.three+'/examples/jsm/loaders/DRACOLoader.js'),import(B+'3d-tiles-renderer@'+V.tiles+q),import(B+'3d-tiles-renderer@'+V.tiles+'/plugins'+q),import(B+'3d-tiles-renderer@'+V.tiles+'/core/plugins'+q)]).then(function(a){
  var m={THREE:a[0],DRACOLoader:a[1].DRACOLoader,TilesRenderer:a[2].TilesRenderer,P:a[3],Auth:a[4].GoogleCloudAuthPlugin};if(!m.THREE.WebGLRenderer||!m.DRACOLoader||!m.TilesRenderer||!m.Auth||!m.P.GLTFExtensionsPlugin)throw new Error('modules');return m;});return G3.mod;}
function g3Kill(){var t=G3.tiles;if(t){try{if(G3.out)G3.out.remove(t.group);t.dispose();}catch(e){}}G3.tiles=null;G3.root=false;G3.gy=null;G3.cy=null;G3.pox=null;}
function g3Make(m,key){var T=G3.T=m.THREE,cv=document.getElementById('stvG3Cv');
 if(!G3.r){G3.r=new T.WebGLRenderer({canvas:cv,antialias:true});G3.r.setClearColor(0xc2d8ea,1);G3.scene=new T.Scene();G3.scene.add(new T.AmbientLight(0xffffff,Math.PI));G3.out=new T.Group();G3.scene.add(G3.out);
  G3.cam=new T.PerspectiveCamera(STV.fov,16/9,0.4,40000);G3.rc=new T.Raycaster();G3.rc.firstHitOnly=true;G3.dn=new T.Vector3(0,-1,0);G3.w=G3.h=0;}
 var t=new m.TilesRenderer();t.registerPlugin(new m.Auth({apiToken:key,autoRefreshToken:false}));if(m.P.TileCompressionPlugin)t.registerPlugin(new m.P.TileCompressionPlugin());
 t.registerPlugin(new m.P.GLTFExtensionsPlugin({dracoLoader:new m.DRACOLoader().setDecoderPath(G3.V.draco)}));
 t.addEventListener('load-root-tileset',function(){if(G3.tiles===t&&!G3.root){G3.root=true;G3.err='';g3Count();g3Panel(false);}});
 t.addEventListener('load-error',function(e){if(G3.tiles!==t)return;if(!G3.root){G3.err=G3T.bad;g3Kill();g3Set(false);g3Panel(true,G3T.bad);}else if(++G3.ne>=12)G3.err=G3T.exp;});t.addEventListener('load-model',function(){if(G3.tiles===t){G3.ne=0;if(G3.err===G3T.exp)G3.err='';}});
 G3.err='';G3.ne=0;G3.out.add(t.group);t.setCamera(G3.cam);G3.tiles=t;g3Place();}
// ground under the walker in the Google model: five rays from above (the spot and 2.5 m around it), the median hit - a single roof edge, lamp post or car next to the walker does not lift the eye
function g3Ground(ts){var T=G3.T,t=G3.tiles,X=STV.x-STV.ox,Z=-(STV.y-STV.oy),hs=[],o=[[0,0],[2.5,0],[-2.5,0],[0,2.5],[0,-2.5]];
 for(var i=0;i<o.length;i++){G3.rc.set(new T.Vector3(X+o[i][0],4000,Z+o[i][1]),G3.dn);var h=null;try{h=G3.rc.intersectObject(t.group,true);}catch(e){}if(h&&h.length)hs.push(h[0].point.y);}
 if(hs.length){hs.sort(function(a,b){return a-b;});G3.gy=hs[(hs.length-1)>>1];}G3.gx=X;G3.gz=Z;G3.gt=ts;}
function g3Attr(){var el=document.getElementById('stvG3At');if(!el)return;var a=[],s='';try{if(G3.tiles)G3.tiles.getAttributions(a);}catch(e){}a.forEach(function(q){if(q&&q.type==='string'&&q.value)s+=(s?' · ':'')+q.value;});
 var t=G3.err||(G3.root?s:G3T.load);if(el.textContent!==t)el.textContent=t;}
function g3Loop(ts){G3.raf=0;if(!G3.on||!STV.on||!G3.tiles)return;var cv=document.getElementById('stvG3Cv'),w=cv.clientWidth,h=cv.clientHeight,c=G3.cam;
 if(w&&h){var pr=Math.min(window.devicePixelRatio||1,2);if(G3.w!==w||G3.h!==h||G3.pr!==pr){G3.w=w;G3.h=h;G3.pr=pr;G3.r.setPixelRatio(pr);G3.r.setSize(w,h,false);c.aspect=w/h;c.updateProjectionMatrix();}
  if(G3.pox!==STV.ox||G3.poy!==STV.oy)g3Place();var X=STV.x-STV.ox,Z=-(STV.y-STV.oy);if(Math.hypot(X-G3.gx,Z-G3.gz)>0.4||ts-G3.gt>400)g3Ground(ts);
  var ty=(G3.gy==null?18:G3.gy)+1.6;G3.cy=(G3.cy==null||Math.abs(ty-G3.cy)>25)?ty:G3.cy+(ty-G3.cy)*0.2;if(c.fov!==STV.fov){c.fov=STV.fov;c.updateProjectionMatrix();}
  var a=STV.th*Math.PI/180,p=STV.ph*Math.PI/180;c.position.set(X,G3.cy,Z);c.lookAt(X+Math.sin(a)*Math.cos(p),G3.cy+Math.sin(p),Z-Math.cos(a)*Math.cos(p));c.updateMatrixWorld();
  try{G3.tiles.setResolutionFromRenderer(c,G3.r);G3.tiles.update();G3.r.render(G3.scene,c);}catch(e){G3.err=G3T.fail+' '+e;}
  if(ts-G3.at>1200){G3.at=ts;g3Attr();}}
 G3.raf=requestAnimationFrame(g3Loop);}
function g3Set(on){G3.on=!!on;var cv=document.getElementById('stvG3Cv'),a=document.getElementById('stvG3A'),b=document.getElementById('stvG3');if(!cv)return;cv.style.display=G3.on?'block':'none';a.style.display=G3.on?'flex':'none';
 b.style.background=G3.on?'#1a73e8':'rgba(255,255,255,.82)';b.style.color=G3.on?'#fff':'#333';b.setAttribute('aria-pressed',G3.on?'true':'false');if(G3.on){g3Attr();if(!G3.raf)G3.raf=requestAnimationFrame(g3Loop);}}
function g3Panel(show,msg){var p=document.getElementById('stvG3P');if(!p)return;var u=g3Usage();document.getElementById('stvG3U').textContent=G3T.use.replace('{n}',u.n).replace('{m}',G3.maxM);
 document.getElementById('stvG3K').placeholder=g3Key()?G3T.has:'AIza…';var m=document.getElementById('stvG3M');m.textContent=msg||'';m.style.display=msg?'block':'none';p.style.display=show?'block':'none';}
function g3Toggle(){if(G3.on){g3Set(false);return;}if(G3.busy)return;var key=g3Key();if(!key){g3Panel(true);return;}if(G3.tiles){g3Set(true);return;}
 if(g3Usage().n>=G3.maxM){g3Panel(true,G3T.cap.replace('{m}',G3.maxM));return;}
 G3.busy=true;g3Panel(true,G3T.lib);g3Load().then(function(m){G3.busy=false;try{g3Make(m,key);}catch(e){g3Kill();g3Panel(true,G3T.fail+' '+e);return;}g3Panel(false);g3Set(true);},function(e){G3.busy=false;G3.mod=null;g3Panel(true,G3T.nolib);});}
(function(){var tr=document.getElementById('stvTree'),cv=document.getElementById('stvCv');if(!tr||!cv)return;var bar=tr.parentNode,wr=cv.parentNode,BS=tr.style.cssText;
 var b=document.createElement('button');b.id='stvG3';b.type='button';b.title=G3T.btnT;b.textContent=G3T.btn;b.style.cssText=BS;b.setAttribute('aria-pressed','false');bar.appendChild(b);
 var s=document.createElement('button');s.id='stvG3S';s.type='button';s.title=G3T.set;s.textContent='\u22ef';s.style.cssText=BS+';padding:4px 7px';bar.appendChild(s);
 var c=document.createElement('canvas');c.id='stvG3Cv';c.style.cssText='display:none;position:absolute;left:0;top:0;width:100%;height:100%;border-radius:6px;pointer-events:none';wr.insertBefore(c,cv.nextSibling);
 var a=document.createElement('div');a.id='stvG3A';a.style.cssText='display:none;position:absolute;right:8px;bottom:6px;max-width:46%;align-items:center;gap:6px;justify-content:flex-end;pointer-events:none;font-size:9.5px;line-height:1.2;color:#fff;text-shadow:0 0 3px #000,0 0 2px #000;text-align:right';
 a.innerHTML='<span id="stvG3At"></span><img alt="Google" src="'+G3.V.logo+'" style="height:13px;flex:none;filter:drop-shadow(0 0 1.5px rgba(0,0,0,.8))">';wr.appendChild(a);
 var p=document.createElement('div');p.id='stvG3P';p.style.cssText='display:none;position:absolute;left:8px;top:38px;width:min(330px,calc(100% - 16px));box-sizing:border-box;background:rgba(255,255,255,.97);border:1px solid #c9c7bd;border-radius:8px;padding:8px 10px;font-size:11px;line-height:1.4;color:#333;box-shadow:0 2px 10px rgba(0,0,0,.25);z-index:3';
 var IB='font-size:11px;padding:3px 9px;border-radius:5px;border:1px solid #bbb;background:#fff;cursor:pointer;color:#333';
 p.innerHTML='<div>'+G3T.keyH+'</div><input id="stvG3K" type="password" autocomplete="off" spellcheck="false" style="width:100%;box-sizing:border-box;margin-top:5px;padding:4px 6px;font-size:11px;border:1px solid #bbb;border-radius:5px"><div style="margin-top:3px"><a href="https://developers.google.com/maps/documentation/tile/get-api-key" target="_blank" rel="noopener" style="color:#1a73e8">'+G3T.how+'</a></div><div style="display:flex;gap:6px;margin-top:6px;flex-wrap:wrap"><button id="stvG3Ok" type="button" style="'+IB+';background:#1a73e8;color:#fff;border-color:#1a73e8">'+G3T.ok+'</button><button id="stvG3Fg" type="button" style="'+IB+'">'+G3T.forget+'</button><button id="stvG3Cx" type="button" style="'+IB+'">'+G3T.close+'</button></div><div id="stvG3M" style="display:none;margin-top:6px;color:#b3261e"></div><div id="stvG3U" style="margin-top:6px;color:#666"></div>';wr.appendChild(p);
 ['pointerdown','keydown','keyup','wheel','dblclick'].forEach(function(n){p.addEventListener(n,function(e){e.stopPropagation();});});
 b.onclick=g3Toggle;s.onclick=function(){g3Panel(document.getElementById('stvG3P').style.display==='none');};document.getElementById('stvG3Cx').onclick=function(){g3Panel(false);};
 document.getElementById('stvG3Ok').onclick=function(){var k=document.getElementById('stvG3K'),v=(k.value||'').trim();k.value='';if(v){try{localStorage.setItem(G3.keyK,v);}catch(e){}g3Set(false);g3Kill();}if(!g3Key()){g3Panel(true,G3T.nokey);return;}g3Panel(false);if(!G3.on)g3Toggle();};
 document.getElementById('stvG3Fg').onclick=function(){try{localStorage.removeItem(G3.keyK);}catch(e){}g3Set(false);g3Kill();g3Panel(true);};
 stvOpen=(function(f){return function(){var r=f.apply(this,arguments);if(G3.on&&!G3.raf)G3.raf=requestAnimationFrame(g3Loop);return r;};})(stvOpen);
})();/*1230 google 3d end*/
/*1230 street view photo: Google Street View photographs as a third look of the street view (user 2026-12-30: "do the street-view photo mode, local page first").
 Map Tiles API, Street View Tiles, with the same key as the Google 3D mode (kept in the browser by that block; this block needs it and comes right after it).
 createSession (mapType streetview) -> metadata of the panorama nearest to the walker (by lat / lng, radius 50 m; not billed) -> image tiles z / x / y drawn into one picture on the inside of a sphere.
 Only the tiles in view are fetched (each tile is a billable event: 100,000 a month are free); they are counted in this browser, the mode stops at SVP.maxM a month.
 The camera turns with the street view (drag, north arrow, wheel); the photograph is the one nearest to the walker, taken from the carriageway, on its own date - sun and shadows do not follow the time slider.
 2026-12-30 evening (user: "publish it"): the mode is in the public build too; every visitor uses a key of their own.*/
const SVPT={btn:'Street View',btnT:'Google Street View photograph (the one nearest to where you stand; same key as Google 3D). Click again for the schematic model',none:'No Street View photograph within 50 m',load:'Fetching the Street View photograph…',at:'photo {d} · {m} m from your spot',rep:'Report a problem with this image',use:'Street View: {n} / {m} image tiles this month',cap:'Street View: the limit of {m} image tiles this month (inside the free allowance) is reached; the mode is off until next month',fail:'Street View request failed:'};
var SVP={on:false,ses:null,sesP:null,cur:null,nxt:null,fade:0,busy:false,r:null,scene:null,cam:null,geo:null,pend:0,raf:0,lx:1e9,ly:1e9,lt:0,vt:0,tok:0,msg:'',nreq:0,
 maxM:90000,useK:'swSvUse',TS:512,local:location.protocol==='file:'||/^(localhost|127\.0\.0\.1|\[::1\])$/.test(location.hostname),api:'https://tile.googleapis.com/v1/'};
['pano','z','W','H','cols','rows','done','tex'].forEach(function(k){Object.defineProperty(SVP,k,{get:function(){var L=SVP.cur;return k==='pano'?(L?L.m:null):k==='done'?(L?L.done:{}):(L?L[k]:(k==='tex'?null:0));}});});   // the panorama shown, for reading
function svpUsage(){var d=new Date(),m=d.getFullYear()+'-'+('0'+(d.getMonth()+1)).slice(-2),u=null;try{u=JSON.parse(localStorage.getItem(SVP.useK)||'null');}catch(e){}if(!u||u.m!==m||!(u.n>=0))u={m:m,n:0};return u;}
function svpCount(){var u=svpUsage();u.n++;try{localStorage.setItem(SVP.useK,JSON.stringify(u));}catch(e){}return u.n;}
function svpUrl(path,q){var u=SVP.api+path+'?key='+encodeURIComponent(g3Key());if(SVP.ses)u+='&session='+encodeURIComponent(SVP.ses);for(var k in q)u+='&'+k+'='+encodeURIComponent(q[k]);return u;}
function svpFail(st,txt){SVP.busy=false;if(st===400||st===401||st===403){svpSet(false);SVP.ses=null;SVP.sesP=null;g3Panel(true,G3T.bad);}else svpMsg(SVPT.fail+' '+txt);}
function svpMsg(t){SVP.msg=t||'';var e=document.getElementById('stvSvM');if(e){e.textContent=SVP.msg;e.style.display=SVP.msg?'block':'none';}}
function svpSession(){if(SVP.ses)return Promise.resolve(SVP.ses);if(SVP.sesP)return SVP.sesP;
 SVP.sesP=fetch(SVP.api+'createSession?key='+encodeURIComponent(g3Key()),{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({mapType:'streetview',language:'en-US',region:'SG'})}).then(function(r){
  if(!r.ok){var e=new Error('HTTP '+r.status);e.st=r.status;throw e;}return r.json();}).then(function(j){if(!j||!j.session)throw new Error('no session');SVP.ses=j.session;SVP.sesP=null;return SVP.ses;},function(e){SVP.sesP=null;throw e;});return SVP.sesP;}
// the panorama nearest to the walker (metadata by position is not billed); a new one is loaded only when its id differs
function svpLocate(){if(!SVP.on||SVP.busy)return;SVP.busy=true;var tk=SVP.tok,q=ll(STV.x,STV.y);SVP.lx=STV.x;SVP.ly=STV.y;SVP.lt=performance.now();if(!SVP.cur&&!SVP.nxt)svpMsg(SVPT.load);
 svpSession().then(function(){return fetch(svpUrl('streetview/metadata',{lat:q[1].toFixed(7),lng:q[0].toFixed(7),radius:50}));}).then(function(r){if(tk!==SVP.tok)return null;
  if(r.status===404){SVP.busy=false;svpMsg(SVPT.none);return null;}if(!r.ok){svpFail(r.status,'HTTP '+r.status);return null;}return r.json();}).then(function(m){if(!m||tk!==SVP.tok)return;SVP.busy=false;
  if(!m.panoId||!(m.imageWidth>0)||!(m.imageHeight>0)){svpMsg(SVPT.none);return;}svpMsg('');
  if(SVP.cur&&SVP.cur.m.panoId===m.panoId){if(!SVP.fade)svpDrop('nxt');}else if(!SVP.nxt||SVP.nxt.m.panoId!==m.panoId)svpNext(m);svpAttr();}).catch(function(e){if(tk!==SVP.tok)return;svpFail(e&&e.st,String(e&&e.message||e));});}
// picture of a panorama at zoom z: full size at the deepest zoom (512-pixel tiles), halved for each level above; the last column / row of tiles can be partly empty
function svpGrid(m,z){var ts=m.tileWidth||SVP.TS,mz=Math.max(0,Math.ceil(Math.log(m.imageWidth/ts)/Math.LN2-1e-9)),zz=Math.min(z,mz),k=Math.pow(2,mz-zz),W=Math.round(m.imageWidth/k),H=Math.round(m.imageHeight/k);
 return {z:zz,mz:mz,W:W,H:H,ts:ts,cols:Math.ceil(W/ts),rows:Math.ceil(H/ts)};}
function svpWantZ(){var c=document.getElementById('stvSvCv'),h=(c&&c.clientHeight||400)*Math.min(window.devicePixelRatio||1,2);return h*180/STV.fov>2360?4:3;}
// one panorama = one layer: its own picture and sphere. SVP.cur is the one shown, SVP.nxt the one being fetched; the old picture stays until the tiles in view of the new one are there, then the view moves forward into it (svpFade)
function svpLayer(m){var L={m:m,z:-1,done:{},prev:false,dead:false,dirty:false,dt:0,t0:performance.now()};
 L.mesh=new THREE.Mesh(SVP.geo,new THREE.MeshBasicMaterial({side:THREE.DoubleSide,color:0xffffff,transparent:true,opacity:1,depthTest:false,depthWrite:false}));L.mesh.rotation.y=-(m.heading||0)*Math.PI/180;
 svpZoom(L,svpWantZ(),true);var g0=svpGrid(m,0);
 svpTile(L,0,0,0,function(bmp){L.ctx.globalCompositeOperation='destination-over';L.ctx.drawImage(bmp,0,0,g0.W,g0.H,0,0,L.W,L.H);L.ctx.globalCompositeOperation='source-over';L.prev=true;L.dirty=true;},function(){L.prev=true;});   // whole panorama in one tile: a quick blurred first picture, drawn only where no sharper tile is yet
 return L;}
function svpZoom(L,z,fresh){var g=svpGrid(L.m,z);if(!fresh&&g.z===L.z)return;var c=document.createElement('canvas');c.width=g.W;c.height=g.H;var x=c.getContext('2d');if(!fresh&&L.cv)x.drawImage(L.cv,0,0,g.W,g.H);
 L.cv=c;L.ctx=x;L.z=g.z;L.W=g.W;L.H=g.H;L.cols=g.cols;L.rows=g.rows;L.ts=g.ts;L.done={};if(L.tex)L.tex.dispose();
 var T=new THREE.CanvasTexture(c);T.colorSpace=THREE.SRGBColorSpace;T.minFilter=THREE.LinearFilter;T.generateMipmaps=false;L.tex=T;L.mesh.material.map=T;L.mesh.material.needsUpdate=true;L.dirty=true;}
function svpDrop(k){var L=SVP[k];if(!L)return;L.dead=true;SVP.scene.remove(L.mesh);L.mesh.material.dispose();if(L.tex)L.tex.dispose();SVP[k]=null;}
function svpNext(m){if(SVP.fade)svpSwap();svpDrop('nxt');var L=svpLayer(m);L.mesh.material.opacity=0;L.mesh.renderOrder=2;SVP.scene.add(L.mesh);SVP.nxt=L;}
function svpSwap(){var L=SVP.nxt;if(!L)return;svpDrop('cur');SVP.cur=L;SVP.nxt=null;SVP.fade=0;L.mesh.position.set(0,0,0);L.mesh.material.opacity=1;L.mesh.renderOrder=1;svpAttr();}
// move forward into the next panorama: the old sphere slides back along the line between the two camera positions while the new one comes in from ahead and fades in (first picture: fades in over the schematic view)
function svpFade(ts){var N=SVP.nxt,C=SVP.cur;N.tex.needsUpdate=true;N.dirty=false;SVP.fade=ts;SVP.fk=0;SVP.fx=0;SVP.fz=0;SVP.fdur=C?560:380;SVP.nfade=(SVP.nfade||0)+1;
 if(C){var a=stvM(C.m.lng,C.m.lat),b=stvM(N.m.lng,N.m.lat),dx=b[0]-a[0],dy=b[1]-a[1],d=Math.hypot(dx,dy);if(d>0.5&&d<80){SVP.fx=dx/d;SVP.fz=-dy/d;SVP.fk=50*Math.min(0.32,d/45);}}}
function svpTile(L,z,x,y,cb,eb){if(svpUsage().n>=SVP.maxM){svpSet(false);g3Panel(true,SVPT.cap.replace('{m}',SVP.maxM));return;}svpCount();SVP.nreq++;SVP.pend++;
 fetch(svpUrl('streetview/tiles/'+z+'/'+x+'/'+y,{panoId:L.m.panoId})).then(function(r){if(!r.ok){var e=new Error('HTTP '+r.status);e.st=r.status;throw e;}return r.blob();}).then(function(b){return createImageBitmap(b);}).then(function(bmp){
  SVP.pend--;if(!L.dead)cb(bmp);if(bmp.close)bmp.close();},function(e){SVP.pend--;if(L.dead)return;if(eb)eb();if(e&&(e.st===400||e.st===401||e.st===403))svpFail(e.st,'');});}
// tiles of a layer that are in view (with a margin) and not there yet: returns how many, and asks for them nearest to the centre of the view first; at most 6 on their way at a time
function svpWant(L){var m=L.m,cv=document.getElementById('stvSvCv'),asp=(cv.clientWidth||16)/(cv.clientHeight||9),vf=STV.fov/2,hf=Math.atan(Math.tan(vf*Math.PI/180)*asp)*180/Math.PI,mg=12,
  yaw=STV.th-(m.heading||0),top=Math.min(90,STV.ph+vf+4),bot=Math.max(-90,STV.ph-vf-4),wide=(top>72||bot<-72)?180:Math.min(180,hf/Math.max(0.25,Math.cos(Math.max(Math.abs(top),Math.abs(bot))*Math.PI/180))+mg),Q=[],ts=L.ts,miss=0;
 for(var r=0;r<L.rows;r++){var e1=(0.5-r*ts/L.H)*180,e0=(0.5-Math.min(L.H,(r+1)*ts)/L.H)*180;if(e0>top||e1<bot)continue;
  for(var c=0;c<L.cols;c++){var k=c+','+r;if(L.done[k]===2)continue;var a0=(c*ts/L.W-0.5)*360,a1=(Math.min(L.W,(c+1)*ts)/L.W-0.5)*360,ac=(a0+a1)/2,d=((ac-yaw)%360+540)%360-180,hw=(a1-a0)/2;
   if(Math.abs(d)-hw>wide)continue;miss++;if(!L.done[k])Q.push([Math.abs(d)+Math.abs((e0+e1)/2-STV.ph),c,r]);}}
 Q.sort(function(a,b){return a[0]-b[0];});var z=L.z;
 for(var i=0;i<Q.length&&SVP.pend<6&&SVP.on;i++){(function(c,r){L.done[c+','+r]=1;svpTile(L,z,c,r,function(bmp){if(z!==L.z)return;L.ctx.clearRect(c*ts,r*ts,ts,ts);L.ctx.drawImage(bmp,c*ts,r*ts);L.done[c+','+r]=2;L.dirty=true;},function(){if(z===L.z)L.done[c+','+r]=2;});})(Q[i][1],Q[i][2]);}
 return miss;}
function svpAttr(){var L=SVP.cur||SVP.nxt,m=L&&L.m,a=document.getElementById('stvSvAt'),l=document.getElementById('stvSvRp'),i=document.getElementById('stvSvI');if(!a)return;if(!m){a.textContent='';l.style.display='none';i.textContent='';return;}
 a.textContent=m.copyright||'';if(m.reportProblemLink&&/^https:\/\//.test(m.reportProblemLink)){l.href=m.reportProblemLink;l.style.display='inline';}else l.style.display='none';
 var p=stvM(m.lng,m.lat);i.textContent=SVPT.at.replace('{d}',m.date||'-').replace('{m}',Math.round(Math.hypot(p[0]-STV.x,p[1]-STV.y)));}
function svpInit(){if(SVP.r)return;var cv=document.getElementById('stvSvCv');SVP.r=new THREE.WebGLRenderer({canvas:cv,antialias:true,alpha:true});SVP.r.setClearColor(0x000000,0);SVP.scene=new THREE.Scene();SVP.cam=new THREE.PerspectiveCamera(STV.fov,16/9,0.1,120);
 var N=96,M=48,P=new Float32Array((N+1)*(M+1)*3),U=new Float32Array((N+1)*(M+1)*2),I=[],n=0;
 for(var j=0;j<=M;j++)for(var i=0;i<=N;i++){var u=i/N,v=j/M,b=(u-0.5)*2*Math.PI,e=(0.5-v)*Math.PI;P[n*3]=Math.sin(b)*Math.cos(e)*50;P[n*3+1]=Math.sin(e)*50;P[n*3+2]=-Math.cos(b)*Math.cos(e)*50;U[n*2]=u;U[n*2+1]=1-v;n++;}   // image centre = bearing 0 before the mesh is turned to the heading of the panorama
 for(j=0;j<M;j++)for(i=0;i<N;i++){var a=j*(N+1)+i,b2=a+1,c=a+N+1,d=c+1;I.push(a,c,b2,b2,c,d);}
 var g=new THREE.BufferGeometry();g.setAttribute('position',new THREE.BufferAttribute(P,3));g.setAttribute('uv',new THREE.BufferAttribute(U,2));g.setIndex(I);SVP.geo=g;SVP.w=SVP.h=0;}
function svpLoop(ts){SVP.raf=0;if(!SVP.on||!STV.on)return;var cv=document.getElementById('stvSvCv'),w=cv.clientWidth,h=cv.clientHeight,c=SVP.cam;
 if(w&&h){var pr=Math.min(window.devicePixelRatio||1,2);if(SVP.w!==w||SVP.h!==h||SVP.pr!==pr){SVP.w=w;SVP.h=h;SVP.pr=pr;SVP.r.setPixelRatio(pr);SVP.r.setSize(w,h,false);c.aspect=w/h;c.updateProjectionMatrix();}
  if(c.fov!==STV.fov){c.fov=STV.fov;c.updateProjectionMatrix();}var a=STV.th*Math.PI/180,p=STV.ph*Math.PI/180;c.position.set(0,0,0);c.lookAt(Math.sin(a)*Math.cos(p),Math.sin(p),-Math.cos(a)*Math.cos(p));
  if(!SVP.busy&&((ts-SVP.lt>900&&Math.hypot(STV.x-SVP.lx,STV.y-SVP.ly)>7)||(!SVP.cur&&!SVP.nxt&&ts-SVP.lt>5000)))svpLocate();
  var N=SVP.nxt,C=SVP.cur;
  if(ts-SVP.vt>160){SVP.vt=ts;if(N&&!SVP.fade){var miss=svpWant(N);if((N.prev&&miss===0)||performance.now()-N.t0>3000)svpFade(ts);}
   if(C){if(!N&&svpWantZ()>C.z&&svpGrid(C.m,4).z>C.z)svpZoom(C,4,false);if(!N)svpWant(C);}}
  if(C&&C.dirty&&ts-C.dt>140){C.dirty=false;C.dt=ts;C.tex.needsUpdate=true;}if(N&&N.dirty&&!SVP.fade&&ts-N.dt>140){N.dirty=false;N.dt=ts;N.tex.needsUpdate=true;}
  if(SVP.fade&&N){var t=Math.min(1,Math.max(0,(ts-SVP.fade)/SVP.fdur)),e=t*t*(3-2*t),K=SVP.fk;N.mesh.material.opacity=e;N.mesh.position.set(SVP.fx*K*(1-e),0,SVP.fz*K*(1-e));if(C)C.mesh.position.set(-SVP.fx*K*e,0,-SVP.fz*K*e);if(t>=1)svpSwap();}
  if(SVP.cur||SVP.nxt)SVP.r.render(SVP.scene,c);}
 SVP.raf=requestAnimationFrame(svpLoop);}
function svpSet(on){SVP.on=!!on;var cv=document.getElementById('stvSvCv'),a=document.getElementById('stvSvA'),b=document.getElementById('stvSv');if(!cv)return;cv.style.display=SVP.on?'block':'none';a.style.display=SVP.on?'flex':'none';
 b.style.background=SVP.on?'#e37400':'rgba(255,255,255,.82)';b.style.color=SVP.on?'#fff':'#333';b.setAttribute('aria-pressed',SVP.on?'true':'false');if(!SVP.on){svpMsg('');SVP.tok++;SVP.busy=false;if(SVP.fade)svpSwap();return;}
 svpInit();if(G3.on)g3Set(false);svpLocate();if(!SVP.raf)SVP.raf=requestAnimationFrame(svpLoop);}
function svpToggle(){if(SVP.on){svpSet(false);return;}if(!g3Key()){g3Panel(true);return;}if(svpUsage().n>=SVP.maxM){g3Panel(true,SVPT.cap.replace('{m}',SVP.maxM));return;}if(typeof THREE==='undefined')return;g3Panel(false);svpSet(true);}
(function(){var g=document.getElementById('stvG3'),cv=document.getElementById('stvCv');if(!g||!cv)return;var wr=cv.parentNode;
 var b=document.createElement('button');b.id='stvSv';b.type='button';b.title=SVPT.btnT;b.textContent=SVPT.btn;b.style.cssText=g.style.cssText;b.style.background='rgba(255,255,255,.82)';b.style.color='#333';b.setAttribute('aria-pressed','false');g.parentNode.insertBefore(b,g.nextSibling);var bar=g.parentNode;bar.style.flexWrap='wrap';bar.style.rowGap='5px';bar.style.maxWidth='calc(100% - 70px)';   // five controls: wrap instead of running under the north arrow
 var c=document.createElement('canvas');c.id='stvSvCv';c.style.cssText='display:none;position:absolute;left:0;top:0;width:100%;height:100%;border-radius:6px;pointer-events:none';wr.insertBefore(c,cv.nextSibling);
 var a=document.createElement('div');a.id='stvSvA';a.style.cssText='display:none;position:absolute;right:8px;bottom:6px;max-width:31%;align-items:center;gap:2px 6px;justify-content:flex-end;flex-wrap:wrap;font-size:9.5px;line-height:1.2;color:#fff;text-shadow:0 0 3px #000,0 0 2px #000;text-align:right;pointer-events:none';
 a.innerHTML='<span id="stvSvI"></span><span id="stvSvAt"></span><a id="stvSvRp" target="_blank" rel="noopener" style="display:none;color:#fff;pointer-events:auto;text-decoration:underline">'+SVPT.rep+'</a><img alt="Google" src="'+G3.V.logo+'" style="height:13px;flex:none;filter:drop-shadow(0 0 1.5px rgba(0,0,0,.8))">';wr.appendChild(a);
 var m=document.createElement('div');m.id='stvSvM';m.style.cssText='display:none;position:absolute;left:50%;top:44px;transform:translateX(-50%);background:rgba(0,0,0,.62);color:#fff;font-size:11px;padding:4px 10px;border-radius:12px;pointer-events:none;white-space:nowrap';wr.appendChild(m);
 b.onclick=svpToggle;
 g3Set=(function(f){return function(on){if(on&&SVP.on)svpSet(false);return f(on);};})(g3Set);
 g3Panel=(function(f){return function(show,msg){f(show,msg);var u=document.getElementById('stvG3U'),s=svpUsage();if(u)u.textContent+=' · '+SVPT.use.replace('{n}',s.n).replace('{m}',SVP.maxM);};})(g3Panel);
 document.getElementById('stvG3Fg').addEventListener('click',function(){svpSet(false);SVP.ses=null;SVP.sesP=null;svpDrop('nxt');svpDrop('cur');});
 stvOpen=(function(f){return function(){var r=f.apply(this,arguments);if(SVP.on){SVP.lx=1e9;if(!SVP.raf)SVP.raf=requestAnimationFrame(svpLoop);}return r;};})(stvOpen);
})();/*1230 street view photo end*/
map.on('mousemove',function(e){if(!MEAS.on)return;map.getCanvas().style.cursor='crosshair';if(MEAS.done||!MEAS.pts.length)return;MEAS.mv=[e.lngLat.lng,e.lngLat.lat];measDraw();});
map.on('dblclick',function(e){if(!MEAS.on)return;e.preventDefault();var p=MEAS.pts,n=p.length;if(n>1){var a=map.project(p[n-1]),b=map.project(p[n-2]);if(Math.hypot(a.x-b.x,a.y-b.y)<6)p.pop();}
 MEAS.done=true;MEAS.mv=null;measDraw();if(p.length>1)tip(fmtTpl(MEAST.tot,{d:measFmt(measTot(p))}));});
document.addEventListener('keydown',function(e){if(MEAS.on&&e.key==='Escape'){MEAS.pts=[];MEAS.done=false;MEAS.mv=null;measDraw();}});
let O=-1,Dst=-1,OA=null,DA=null,colorMode='plain',routeMode='both';
let _ofmStyle=null,_ofmSeq=0;   // 2026-09-16: 'Positron' basemap = OpenFreeMap Positron vector style (no API key); its sources / layers are inserted under the app layers with the prefix base_ofm_
function baseBefore(){var _ls=map.getStyle().layers;for(var _i=0;_i<_ls.length;_i++){if(_ls[_i].id.indexOf('base_')!==0&&_ls[_i].type!=='background')return _ls[_i].id;}return undefined;}
function setBase(){_ofmSeq++;map.getStyle().layers.filter(function(l){return l.id.indexOf('base_')===0;}).forEach(function(l){map.removeLayer(l.id);});Object.keys(map.getStyle().sources).filter(function(k){return k.indexOf('base_')===0;}).forEach(function(k){map.removeSource(k);});
 if(baseMap==='none')return;
 if(typeof TSRC[baseMap]==='string'){var seq=_ofmSeq,bm=baseMap;var apply=function(st){if(seq!==_ofmSeq||baseMap!==bm)return;var bid=baseBefore();for(var k in st.sources)map.addSource('base_ofm_'+k,JSON.parse(JSON.stringify(st.sources[k])));st.layers.forEach(function(l){var L=JSON.parse(JSON.stringify(l));L.id='base_ofm_'+l.id;if(L.source)L.source='base_ofm_'+L.source;map.addLayer(L,bid);});};
  if(_ofmStyle)apply(_ofmStyle);else fetch(TSRC[baseMap]).then(function(r){return r.json();}).then(function(st){_ofmStyle=st;apply(st);}).catch(function(e){tip('Positron basemap failed to load: '+e);});return;}
 var _src={type:'raster',tiles:TSRC[baseMap],tileSize:256};if(baseMap==='gray')_src.maxzoom=16;if(baseMap==='onemap')_src.maxzoom=19;map.addSource('base_'+baseMap,_src);   // Simple = Esri World Light Gray Canvas (no API key; CARTO light_all now watermarks 'API KEY REQUIRED'); Esri tiles end at z16 and are overzoomed beyond
 var _bid=baseBefore();
 map.addLayer({id:'base_'+baseMap,type:'raster',source:'base_'+baseMap,paint:{'raster-opacity':baseMap==='gsat'?1.0:0.85}},_bid);
 if(baseMap==='gray'){map.addSource('base_grayref',{type:'raster',tiles:TSRC.grayref,tileSize:256,maxzoom:16});map.addLayer({id:'base_grayref',type:'raster',source:'base_grayref',paint:{'raster-opacity':0.85}},_bid);}}   // place-name / road labels of the Esri canvas (separate Reference service), still under the network layers
map.on('load',()=>{
 setBase();
 map.addSource('net',{type:'geojson',data:binFC('shade')});
 map.addLayer({id:'net',type:'line',source:'net',layout:{'line-cap':'round','line-join':'round'},
   paint:{'line-color':['match',['get','b'],0,SHC[0],1,SHC[1],2,SHC[2],3,SHC[3],4,SHC[4],5,SHC[5],6,SHC[6],7,SHC[7],'#888'],
          'line-width':LWFULL}});
 map.addSource('rc',{type:'geojson',data:{type:'FeatureCollection',features:[]}});
 map.addSource('rs',{type:'geojson',data:{type:'FeatureCollection',features:[]}});
 map.addLayer({id:'rs',type:'line',source:'rs',layout:{'line-cap':'round'},paint:{'line-color':'#E0791E','line-width':5}});
 map.addLayer({id:'rc',type:'line',source:'rc',layout:{'line-cap':'round'},paint:{'line-color':'#0F9E75','line-width':5}});
 map.addSource('acc',{type:'geojson',data:{type:'FeatureCollection',features:[]}});
 map.addLayer({id:'acc',type:'line',source:'acc',layout:{'line-cap':'round'},paint:{'line-color':'#3a3a3a','line-width':2,'line-dasharray':[1.4,1.4],'line-opacity':0.85}});
 map.addSource('od',{type:'geojson',data:{type:'FeatureCollection',features:[]}});
 map.addLayer({id:'od',type:'circle',source:'od',paint:{'circle-radius':9,'circle-color':['get','c'],'circle-stroke-width':2,'circle-stroke-color':'#fff'}});
 map.addLayer({id:'odlab',type:'symbol',source:'od',layout:{'text-field':['get','lab'],'text-size':13,'text-font':['Noto Sans Bold'],'text-allow-overlap':true,'text-ignore-placement':true},paint:{'text-color':'#fff'}});
 updLeg();
});
function lazyVec(id,rings,color,op){if(map.getLayer(id))return;map.addSource(id,{type:'geojson',data:polyFC(rings)});
 map.addLayer({id:id,type:'fill',source:id,paint:{'fill-color':color,'fill-opacity':op,'fill-outline-color':color}},'net');}
function facFC(rings,flows){return {type:'FeatureCollection',features:rings.map((r,i)=>({type:'Feature',properties:{f:flows[i]},geometry:{type:'Polygon',coordinates:r.map(ringLL)}}))};}
function lazyVecF(id,rings,flows,color,op){if(map.getLayer(id))return;map.addSource(id,{type:'geojson',data:facFC(rings,flows)});
 map.addLayer({id:id,type:'fill',source:id,paint:{'fill-color':color,'fill-opacity':op,'fill-outline-color':color}},'net');}
function lazyImg(id,url,ext,op){if(map.getLayer(id))return;map.addSource(id,{type:'image',url:url,coordinates:imgCoords(ext)});
 map.addLayer({id:id,type:'raster',source:id,paint:{'raster-opacity':op,'raster-resampling':'nearest'},layout:{visibility:'none'}},'net');if(typeof rtOrder==='function')rtOrder();}
function toggle(cb,id,mk){let on=document.getElementById(cb).checked;if(on&&!map.getLayer(id))mk();if(map.getLayer(id))map.setLayoutProperty(id,'visibility',on?'visible':'none');}
document.getElementById('lyBld').onchange=function(){toggle('lyBld','vbld',()=>lazyVec('vbld',D.bld,'#8a8a8a',(typeof BOP!=='undefined'&&BOP?BOP.v:0.99)));};
let scnBoot=true;  // suppress scenario tips during initial default-on
function scnApply(){redrawNet();if(O>=0&&Dst>=0)route();
 if(scnBoot)return;
 tip((SCN.arc&&SCN.lkw)?'Facility scenario: all facilities (arcades + linkways count in routing & shade)':('Facility scenario: removed '+(!SCN.arc&&!SCN.lkw?'arcades+linkways':(!SCN.arc?'arcades':'linkways'))+' — centerline edges banned; shade under them falls back to buildings+trees only (Coolest / cards / profile / topology all recompute)'));}
document.getElementById('lyArc').onchange=function(){toggle('lyArc','varc',()=>lazyVecF('varc',D.arc,D.arcF,'#d4322c',0.7));SCN.arc=this.checked;scnApply();};
document.getElementById('lyLkw').onchange=function(){toggle('lyLkw','vlkw',()=>lazyVecF('vlkw',D.lkw,D.lkwF,'#2c7fb8',0.55));SCN.lkw=this.checked;scnApply();};
document.getElementById('lyHdb').onchange=function(){toggle('lyHdb','vhdb',()=>lazyVec('vhdb',D.hdb,'#5b4a6a',0.5));};  // HDB stilt floor (void deck), display-only layer
map.on('load',function(){['lyArc','lyLkw'].forEach(function(id){var el2=document.getElementById(id);el2.checked=true;el2.onchange();});scnBoot=false;});  // default ON: facilities shown + counted; unchecking = removal scenario
['varc','vlkw'].forEach(L=>{let nm=L==='varc'?'Arcade':'Covered linkway';
 map.on('mousemove',L,e=>{let n=Math.round(e.features[0].properties.f*D.facR[hidx()]);tip(nm+' · serves ≈ '+n.toLocaleString()+' ppl ('+D.hours[hidx()]+':00)');map.getCanvas().style.cursor='help';});
 map.on('mouseleave',L,()=>{tip(0);map.getCanvas().style.cursor='';});});
// all rasters inlined as image sources (self-contained, no server): tree 10m PNG + shadow/category 40m hourly frames
document.getElementById('lyTree').onchange=function(){toggle('lyTree','itree',()=>lazyImg('itree',D.treeImg,D.extT,0.92));};
document.getElementById('lyShad').onchange=function(){toggle('lyShad','ish',()=>lazyImg('ish',D.shadH[hidx()],D.extS,1));};
document.getElementById('lyCat').onchange=function(){toggle('lyCat','icat',()=>lazyImg('icat',D.catH[hidx()],D.extC,1));catLegUpd();};
const CATPAL={1:'#5c6bc0',2:'#2e8b3d',3:'#5f9652',4:'#78aad2',5:'#6e8ca5',6:'#50a08c',7:'#5f7d73',8:'#d4322c',9:'#e1733c',10:'#965fa5',11:'#b95578',12:'#46464e'};
const CATNM2=['','Building','Tree','Bldg+tree','Linkway','Bldg+linkway','Tree+linkway','Bldg+tree+link','Arcade','Tree+arcade','Linkway+arcade','Tree+link+arc','Building base'];
function catLegUpd(){var cl=document.getElementById('catleg');if(!document.getElementById('lyCat')||!document.getElementById('lyCat').checked){if(cl)cl.style.display='none';return;}
 var h='<b style="font-weight:600">'+D.hours[hidx()]+':00 shade-source class</b><div style="display:grid;grid-template-columns:1fr 1fr;gap:0 10px;margin-top:3px">';
 for(var k=1;k<=12;k++)h+='<span style="white-space:nowrap"><span class="sw" style="background:'+CATPAL[k]+'"></span>'+CATNM2[k]+'</span>';
 cl.innerHTML=h+'</div><div style="font-size:9px;color:#888;margin-top:2px">Sunlit pixels transparent; combos = shaded by several sources</div>';cl.style.display='block';}
function hidx(){return +document.getElementById('hr').value;}
document.getElementById('hr').oninput=function(){let h=hidx();document.getElementById('hrLbl').textContent=D.hours[h]+':00';if(map.getSource('ish'))map.getSource('ish').updateImage({url:D.shadH[h]});if(map.getSource('icat'))map.getSource('icat').updateImage({url:D.catH[h]});updateSunLight();catLegUpd();HRI=h;if(colorMode==='shade'||colorMode==='rho')redrawNet();if(O>=0&&Dst>=0)route();if(typeof topoOpen==='function'&&topoOpen())topoBuild(true);};  // 0917: network shade, routing and route cards follow the slider hour
// 1217 1 m raster tiles (rtiles/ next to the page, make_raster_tiles_1m.py): tree / shade / class layers use them from map zoom 13 on;
// without the folder, as file://, and below zoom 13, the inlined 10 m images are shown as before
var RTZ=13,RTID={itree:['lyTree',0.86],ish:['lyShad',1],icat:['lyCat',1]},RTNONE=null;
function rtKey(id){var hh=('0'+D.hours[hidx()]).slice(-2);return id==='itree'?'tree':(id==='ish'?'shad_':'cat_')+hh;}
function rtMz(L){var S=window.SWRT;return (S&&S.maxz&&S.maxz[L])||(S&&S.maxzoom)||16;} function rtRes(L){var S=window.SWRT;return (S&&S.res&&S.res[L])||1;} function rtHas(L,z,x,y){var S=window.SWRT,r=S&&S.layers[L]&&S.layers[L][z]&&S.layers[L][z][x];if(!r)return false;for(var i=0;i<r.length;i+=2)if(y>=r[i]&&y<=r[i+1])return true;return false;}
function rtInit(){var c=document.createElement('canvas');c.width=c.height=1;RTNONE=c;
 maplibregl.addProtocol('swrt',function(params){return new Promise(function(res){var p=params.url.slice(7).split('/'),L=p[0],z=+p[1],x=+p[2],y=+p[3];
  if(!rtHas(L,z,x,y)){createImageBitmap(RTNONE).then(function(b){res({data:b});});return;}
  var none=function(){createImageBitmap(RTNONE).then(function(b){res({data:b});});};fetch(((window.SWRT.base&&window.SWRT.base[L.split('_')[0]])||'rtiles/')+L+'/'+z+'/'+x+'/'+y+'.png').then(function(r){return r.ok?r.arrayBuffer():null;}).then(function(b){if(b)res({data:b});else none();}).catch(none);});});
 Array.prototype.forEach.call(document.querySelectorAll('#panel .sec,#panel label,#panel span'),function(el){Array.prototype.forEach.call(el.childNodes,function(n){if(n.nodeType===3&&/\(10\s?m( res\.)?\)/.test(n.nodeValue))n.nodeValue=n.nodeValue.replace(/\(10\s?m/,'('+rtRes(el.querySelector&&el.querySelector('#lyTree')?'tree':'')+'m');});});}
function rtOrder(){if(typeof map==='undefined')return;var o=['tish','ish','ticat','icat','titree','itree'],L=map.getLayersOrder?map.getLayersOrder():map.style._order.slice(),cur=L.filter(function(x){return o.indexOf(x)>=0;}),want=o.filter(function(x){return cur.indexOf(x)>=0;});if(!cur.length)return;var top=L.lastIndexOf(cur[cur.length-1]),first=L.indexOf(cur[0]),d3=['b3d','a3dTop','a3dCol','l3d'].map(function(x){return L.indexOf(x);}).filter(function(i){return i>=0;}),lo=d3.length?Math.min.apply(null,d3):-1,under=lo>=0&&lo<top;if(!under&&top-first===cur.length-1&&cur.join()===want.join())return;var bf=under?L[lo]:L[top+1];want.forEach(function(x){if(bf)map.moveLayer(x,bf);else map.moveLayer(x);});} function rtAniso(){try{var c=map.painter&&map.painter.context,ext=c&&c.extTextureFilterAnisotropic,sc=map.style&&map.style.sourceCaches;if(!ext||!sc)return;var gl=c.gl,todo=[];['titree','tish','ticat'].forEach(function(t){var T=sc[t]&&sc[t]._tiles;if(!T)return;for(var k in T){var x=T[k]&&T[k].texture;if(x&&x.texture&&x.useMipmap)todo.push(x);}});if(!todo.length)return;var prev=gl.getParameter(gl.TEXTURE_BINDING_2D);todo.forEach(function(x){gl.bindTexture(gl.TEXTURE_2D,x.texture);gl.texParameterf(gl.TEXTURE_2D,ext.TEXTURE_MAX_ANISOTROPY_EXT,1);x.useMipmap=false;});gl.bindTexture(gl.TEXTURE_2D,prev);map.triggerRepaint();}catch(e){}} function rtSync(){var S=window.SWRT;if(!S||typeof map==='undefined')return;Object.keys(RTID).forEach(function(id){if(!map.getLayer(id))return;var k=rtKey(id),t='t'+id,ok=!!S.layers[k],on=document.getElementById(RTID[id][0]).checked,u=['swrt://'+k+'/{z}/{x}/{y}'];
  if(ok&&!map.getSource(t)){map.addSource(t,{type:'raster',tiles:u,tileSize:S.tile,minzoom:S.minzoom,maxzoom:rtMz(k)});map.getSource(t)._rtk=k;
   map.addLayer({id:t,type:'raster',source:t,minzoom:RTZ,paint:{'raster-opacity':RTID[id][1],'raster-resampling':'nearest','raster-fade-duration':0},layout:{visibility:'none'}},id);}
  if(map.getSource(t)&&ok&&map.getSource(t)._rtk!==k){map.getSource(t).setTiles(u);map.getSource(t)._rtk=k;}
  if(map.getLayer(t))map.setLayoutProperty(t,'visibility',on&&ok?'visible':'none');map.setLayerZoomRange(id,0,ok?RTZ:24);});rtOrder();if(!window._rtAn){window._rtAn=1;map.on('render',rtAniso);}}
// 1217 tree canopy height: legend while the tree layer is on; with the 1 m tiles (SWRT.treeH = palette, index x step = height) the
// height under the mouse is read back from the colour of the tile pixel
var RTT=/[\u4e00-\u9fff]/.test(document.getElementById('lyTree').parentNode.textContent)?{h:'\u6811\u51a0\u9ad8\u5ea6',at:'\u9f20\u6807\u5904:{h} m',none:'\u9f20\u6807\u5904:\u65e0\u6811\u51a0',zoom:'\u653e\u5927\u5730\u56fe\u540e\u53ef\u8bfb\u53d6\u9f20\u6807\u5904\u9ad8\u5ea6'}:{h:'Canopy height',at:'At the pointer: {h} m',none:'At the pointer: no canopy',zoom:'Zoom in to read the height at the pointer'},RTTH={c:{},q:[],m:null};
function rtTreeLeg(){var cb=document.getElementById('lyTree'),el=document.getElementById('treeleg'),w=document.getElementById('legwrap');if(!cb||!w)return;
 if(!el){el=document.createElement('div');el.id='treeleg';el.style.cssText='display:none;background:rgba(255,255,255,.94);border:1px solid #e2e0d7;border-radius:8px;padding:7px 9px;font-size:11px;line-height:1.5';w.appendChild(el);
  var P7=D.treePal,mx=D.treeMax,tk='<span>0</span><span>10</span><span>20</span><span>30</span><span>40 m</span>';if(P7){tk='<span>0</span>';for(var v=10;v<mx;v+=10)tk+='<span style="position:absolute;left:'+(v/mx*(P7.length-1)/P7.length*100)+'%;transform:translateX(-50%)">'+v+'</span>';tk+='<span>&gt;'+mx+' m</span>';}var st=[[0,'#b5e08a'],[8,'#86cc68'],[16,'#4fae4c'],[24,'#2a8a3c'],[32,'#13622b'],[40,'#063d19']];
  el.innerHTML='<b>'+RTT.h+'</b><div style="height:9px;width:170px;border-radius:2px;margin:3px 0 1px;background:linear-gradient(90deg,'+(P7?P7.map(function(c,i){return c+' '+i/P7.length*100+'% '+(i+1)/P7.length*100+'%';}):st.map(function(s){return s[1]+' '+(s[0]/40*100)+'%';})).join(',')+')"></div><div style="display:flex;justify-content:space-between;position:relative;width:170px;color:#666;font-size:10px">'+tk+'</div><div id="treeHv" style="color:#333;min-height:15px"></div>';}
 el.style.display=cb.checked?'block':'none';}
function rtTreeAt(e){var S=window.SWRT,out=document.getElementById('treeHv');if(!out)return;if(!S||!S.treeH||!map.getLayer('titree')){out.textContent='';return;}if(map.getZoom()<RTZ){out.textContent=RTT.zoom;return;}
 var z=Math.max(S.minzoom,Math.min(rtMz('tree'),Math.floor(map.getZoom()))),n=Math.pow(2,z),fx=(e.lngLat.lng+180)/360*n,la=e.lngLat.lat*Math.PI/180,fy=(1-Math.log(Math.tan(la)+1/Math.cos(la))/Math.PI)/2*n,x=Math.floor(fx),y=Math.floor(fy);
 if(!rtHas('tree',z,x,y)){out.textContent=RTT.none;return;}var k=z+'/'+x+'/'+y,T=RTTH.c[k];
 if(T===undefined){RTTH.c[k]=null;RTTH.q.push(k);if(RTTH.q.length>60)delete RTTH.c[RTTH.q.shift()];
  fetch(((S.base&&S.base.tree)||'rtiles/')+'tree/'+k+'.png').then(function(r){return r.blob();}).then(function(b){return createImageBitmap(b,{premultiplyAlpha:'none'});}).then(function(bm){var c=document.createElement('canvas');c.width=c.height=S.tile;var g=c.getContext('2d',{willReadFrequently:true});g.drawImage(bm,0,0);RTTH.c[k]=g.getImageData(0,0,S.tile,S.tile).data;RTTH.last&&rtTreeAt(RTTH.last);}).catch(function(){});return;}
 if(!T)return;var i=(Math.min(S.tile-1,Math.floor((fy-y)*S.tile))*S.tile+Math.min(S.tile-1,Math.floor((fx-x)*S.tile)))*4;if(T[i+3]<128){out.textContent=RTT.none;return;}
 if(!RTTH.m){RTTH.m={};S.treeH.pal.forEach(function(c,j){if(j)RTTH.m[c[0]+','+c[1]+','+c[2]]=j;});}
 var j=RTTH.m[T[i]+','+T[i+1]+','+T[i+2]];if(j===undefined){var bd=1e9;S.treeH.pal.forEach(function(c,q){if(!q)return;var d=Math.abs(c[0]-T[i])+Math.abs(c[1]-T[i+1])+Math.abs(c[2]-T[i+2]);if(d<bd){bd=d;j=q;}});}
 out.textContent=RTT.at.replace('{h}',S.treeH.bin?(S.treeH.max&&j===S.treeH.n?'>'+(j-1)*S.treeH.step:(j-1)*S.treeH.step+'\u2013'+j*S.treeH.step):(j*S.treeH.step).toFixed(1));}
(function(){['lyTree','lyShad','lyCat'].forEach(function(c){var el=document.getElementById(c),f=el&&el.onchange;if(f)el.onchange=function(){f.call(this);rtSync();rtTreeLeg();};});
 map.on('mousemove',function(e){var c=document.getElementById('lyTree');if(c&&c.checked){RTTH.last=e;rtTreeAt(e);}});
 var hr=document.getElementById('hr'),hf=hr&&hr.oninput;if(hf)hr.oninput=function(){hf.call(this);rtSync();};
 if(!/^https?:$/.test(location.protocol))return;   // file://: local tile images cannot be drawn by WebGL, the 10 m images stay
 var s=document.createElement('script');s.src='rtiles/index.js';s.onload=function(){if(window.SWRT&&window.SWRT.layers){rtInit();rtSync();}};s.onerror=function(){};document.head.appendChild(s);})();
// selectable O/D points: stations + building centroids (click sets origin/dest; cached FC)
let staFC=null,bldPtFC=null;
function staGeo(){if(!staFC){let f=[];for(let i=0;i<D.stx.length;i++)f.push({type:'Feature',properties:{c:D.stc[i],m:D.sts[i],r:D.srid[i]},geometry:{type:'Point',coordinates:ll(D.stx[i],D.sty[i])}});staFC={type:'FeatureCollection',features:f};}return staFC;}
function bldPtGeo(){if(!bldPtFC){let f=[];for(let i=0;i<D.bcx.length;i++)f.push({type:'Feature',properties:{},geometry:{type:'Point',coordinates:ll(D.bcx[i],D.bcy[i])}});bldPtFC={type:'FeatureCollection',features:f};}return bldPtFC;}
document.getElementById('lyStaPt').onchange=function(){toggle('lyStaPt','odSta',()=>{map.addSource('odSta',{type:'geojson',data:staGeo()});
 map.addLayer({id:'odSta',type:'circle',source:'odSta',layout:{visibility:'none'},paint:{'circle-radius':['interpolate',['linear'],['zoom'],11,['case',['==',['get','m'],1],3,1.2],14,['case',['==',['get','m'],1],6,2.6],17,['case',['==',['get','m'],1],9,5]],'circle-color':'#f39c12'  /* 0914: MRT and bus stations share one colour; size (radius) still distinguishes them */,'circle-stroke-width':1,'circle-stroke-color':'#fff','circle-opacity':0.92}},'rs');});};
document.getElementById('lyBldPt').onchange=function(){toggle('lyBldPt','odBld',()=>{map.addSource('odBld',{type:'geojson',data:bldPtGeo()});
 map.addLayer({id:'odBld',type:'circle',source:'odBld',minzoom:14,layout:{visibility:'none'},paint:{'circle-radius':['interpolate',['linear'],['zoom'],14,1.5,17,3.2],'circle-color':'#6a51a3','circle-opacity':0.8,'circle-stroke-width':0.5,'circle-stroke-color':'#fff'}},'rs');});};
['odSta','odBld'].forEach(L=>{map.on('mouseenter',L,()=>map.getCanvas().style.cursor='pointer');map.on('mouseleave',L,()=>{map.getCanvas().style.cursor='';});});
map.on('mousemove','odSta',e=>{let p=e.features[0].properties;tip((p.m==1?'MRT ':'Bus ')+p.c+' · weekday flow '+p.r);});
map.on('mouseleave','odSta',()=>tip(0));
function pick(g,ids){ids.forEach(i=>document.getElementById(i).classList.remove('on'));g.classList.add('on');}
document.getElementById('v3d').onclick=function(){view3d=true;pick(this,['v2d','v3d']);toggle3D();};
document.getElementById('v2d').onclick=function(){view3d=false;pick(this,['v2d','v3d']);toggle3D();};
// 1217 (a) Buildings / Arcades / Covered linkways boxes switch the 2D polygons in 2D flat and the 3D bodies in 3D aerial; each view keeps its
// own ticks (3D starts with all three on). (b) right-button drag turns and tilts the map freely; from 2D flat it switches to 3D aerial by itself.
function swStart(){try{if(/[?&]start=0(&|$)/.test(location.search)||window.SW_NOSTART||swStart.done)return false;if(O>=0||Dst>=0)return false;var hr=document.getElementById('hr'),i=D.hours.indexOf(16),o=document.getElementById('dmO'),d=document.getElementById('dmD');if(!o||!d||!(D.demoOD&&D.demoOD.hdb_transit&&D.demoOD.hdb_transit.length))return false;swStart.done=true;if(hr&&i>=0&&+hr.value!==i){hr.value=i;hr.oninput();}['lyTree','lyShad'].forEach(function(k){var c=document.getElementById(k);if(c&&!c.checked){c.checked=true;c.onchange();}});swStart.hide=true;if(!swStart.wrap){swStart.wrap=true;var pf=profile;profile=function(){var r=pf.apply(this,arguments);if(swStart.hide){swStart.hide=false;var p=document.getElementById('prof');if(p)p.style.display='none';if(typeof tip==='function')tip(0);}return r;};}o.value='hdb';d.value='transit';if(!dmGo()){swStart.hide=false;return false;}return true;}catch(e){swStart.hide=false;return false;}} if(typeof map!=='undefined')map.on('load',function(){setTimeout(swStart,0);}); var BOP={v:0.99};function bldOpApply(){var s=document.getElementById('bldOp'),t=document.getElementById('bldOpV');if(!s)return;var v=Math.round(BOP.v*100);s.value=v;if(t)t.textContent=v+'%';if(typeof map==='undefined')return;if(map.getLayer('vbld'))map.setPaintProperty('vbld','fill-opacity',BOP.v);if(map.getLayer('b3d'))map.setPaintProperty('b3d','fill-extrusion-opacity',BOP.v);}(function(){var s=document.getElementById('bldOp');if(!s)return;s.oninput=function(){BOP.v=Math.max(0,Math.min(1,this.value/100));bldOpApply();};})(); var FVK=['lyBld','lyArc','lyLkw'],FV3={lyBld:['b3d'],lyArc:['a3dTop','a3dCol'],lyLkw:['l3d']},FV2={lyBld:'vbld',lyArc:'varc',lyLkw:'vlkw'},FVS={in3:false,d2:{},d3:{lyBld:true,lyArc:true,lyLkw:true},noEase:false,pend:false};
function fvSync(){FVK.forEach(function(k){var on=document.getElementById(k).checked,l2=FV2[k];
  if(view3d){FV3[k].forEach(function(id){if(map.getLayer(id))map.setLayoutProperty(id,'visibility',(on&&(id!=='a3dCol'||arcCol))?'visible':'none');});if(map.getLayer(l2))map.setLayoutProperty(l2,'visibility','none');}
  else if(map.getLayer(l2))map.setLayoutProperty(l2,'visibility',on?'visible':'none');});}
(function(){var t0=toggle3D;
 toggle3D=function(){var to3=!!view3d;FVS.pend=false;if(to3!==FVS.in3){var cur={};FVK.forEach(function(k){cur[k]=document.getElementById(k).checked;});if(to3)FVS.d2=cur;else FVS.d3=cur;var nx=to3?FVS.d3:FVS.d2;FVK.forEach(function(k){document.getElementById(k).checked=!!nx[k];});FVS.in3=to3;}
  var ez=map.easeTo;if(FVS.noEase){FVS.noEase=false;map.easeTo=function(){return map;};}
  try{t0.apply(this,arguments);}finally{map.easeTo=ez;}
  map.dragRotate.enable();fvSync();if(typeof rtSync==='function')rtSync();};
 FVK.forEach(function(k){var el=document.getElementById(k),f=el&&el.onchange;if(f)el.onchange=function(){f.call(this);fvSync();};});
 var ac=document.getElementById('aCol'),af=ac&&ac.onclick;if(af)ac.onclick=function(){af.call(this);fvSync();};
 var auto=function(e){if(view3d||FVS.pend||!e||!e.originalEvent)return;FVS.pend=true;FVS.noEase=true;document.getElementById('v3d').onclick();};
 map.on('rotatestart',auto);map.on('pitchstart',auto);})();
document.getElementById('aCol').onclick=function(){arcCol=!arcCol;this.classList.toggle('on',arcCol);if(view3d){ensure3DLayers();map.setLayoutProperty('a3dCol','visibility',arcCol?'visible':'none');arcColUpd();}if(typeof POV!=='undefined'&&POV.C&&POV.C.path&&document.getElementById('pov').style.display!=='none')povBuild();tip(arcCol?'Arcade columns: ON (columns under arcades in both aerial and pedestrian views)':'Arcade columns: OFF (suspended body, open below)');};
// sun shadow: hourly SOLWEIG shade raster on ground + directional light on extrusions, follows hr slider
function sunAltAz(hour){var DOY=60,lat=1.35*Math.PI/180,lon=103.8,tz=8,hh=hour-0.5;  // NOAA solar position; SOLWEIG date 2026-03-01(DOY 60), Singapore 1.35N/103.8E UTC+8; hh=hour-0.5 = SOLWEIG half-step (band15=14:00 -> sun at 13:30)
 var g=2*Math.PI/365*(DOY-1+(hh-12)/24);
 var decl=0.006918-0.399912*Math.cos(g)+0.070257*Math.sin(g)-0.006758*Math.cos(2*g)+0.000907*Math.sin(2*g)-0.002697*Math.cos(3*g)+0.00148*Math.sin(3*g);
 var eot=229.18*(0.000075+0.001868*Math.cos(g)-0.032077*Math.sin(g)-0.014615*Math.cos(2*g)-0.040849*Math.sin(2*g));
 var tst=hh*60+eot+4*lon-60*tz,H=(tst/4-180)*Math.PI/180;
 var sa=Math.sin(lat)*Math.sin(decl)+Math.cos(lat)*Math.cos(decl)*Math.cos(H),alt=Math.asin(Math.max(-1,Math.min(1,sa)));
 var ca=(Math.sin(decl)-Math.sin(lat)*sa)/(Math.cos(lat)*Math.cos(alt)+1e-9),az=Math.acos(Math.max(-1,Math.min(1,ca)));if(H>0)az=2*Math.PI-az;
 return {alt:alt,az:az};}  // az clockwise from north
function sunPolarAz(hour){var s=sunAltAz(hour);return {az:s.az*180/Math.PI,polar:Math.max(4,90-s.alt*180/Math.PI)};}
function updateSunLight(){var s=sunPolarAz(D.hours[hidx()]);map.setLight({anchor:'map',position:[1.5,s.az,s.polar],color:'#fff4e0',intensity:sunShadow?0.5:0.3});if(tree3jsAdded&&_treeLayer.setSun)_treeLayer.setSun(D.hours[hidx()]);if(typeof POV!=='undefined'&&POV.C&&POV.C.scene&&document.getElementById('pov').style.display!=='none')povFrameBoth();}
document.getElementById('bSun').onclick=function(){if(!view3d){tip('Switch to 3D aerial first, then enable sun shadow');return;}sunShadow=!sunShadow;this.classList.toggle('on',sunShadow);
  ensureTree3js();if(sunShadow&&_treeLayer.rebuildView)_treeLayer.rebuildView();if(_treeLayer.setSun)_treeLayer.setSun(D.hours[hidx()]);if(_treeLayer.applyShadow)_treeLayer.applyShadow();updateSunLight();map.triggerRepaint();
  tip(sunShadow?'Sun shadow: three.js real casting (in-view buildings/arcades/trees, by hour); zoom to street level, drag the time slider to rotate shadows':'Sun shadow off');};
// north-reset now via the compass control (bottom-right, above the scale bar; click compass to reset north)
document.getElementById('cShade').onclick=function(){colorMode='shade';pick(this,['cShade','cFlow','cRho','cOD','cPlain','cNone']);cleanView();redrawNet();tip('Clean display auto-set: OneMap basemap · 2D · sun shadow off · Routes Hide (all adjustable)');};
document.getElementById('cFlow').onclick=function(){colorMode='flow';pick(this,['cShade','cFlow','cRho','cOD','cPlain','cNone']);cleanView();redrawNet();tip('Clean display auto-set: OneMap basemap · 2D · sun shadow off · Routes Hide (all adjustable)');};
document.getElementById('cOD').onclick=function(){colorMode='od';pick(this,['cShade','cFlow','cRho','cOD','cPlain','cNone']);cleanView();redrawNet();tip('OD flow: 14:00 station→building OD pairs (persons allocated by the Huff model; log colour scale: pale yellow = few, dark purple = many; width grows with persons), black dots = stops (size = ridership), line ends = building centroids (grey dots, shown at block zoom; several buildings on one network node share that node flow by weight) · Clean display auto-set: OneMap basemap · 2D · sun shadow off · Routes Hide (all adjustable)');};
document.getElementById('cPlain').onclick=function(){colorMode='plain';pick(this,['cShade','cFlow','cRho','cOD','cPlain','cNone']);redrawNet();};
document.getElementById('cRho').onclick=function(){colorMode='rho';pick(this,['cShade','cFlow','cRho','cOD','cPlain','cNone']);ensureNetVisible&&0;cleanView();redrawNet();tip('Edge weight ωₑ=ℓ×ρ (ρ=(1−σ)+λ, λ='+PLAM+'): dark purple = costly (long and sunny), yellow = cheap (short or shaded); Coolest = min ω=Σωₑ');};
document.getElementById('cNone').onclick=function(){colorMode='none';pick(this,['cShade','cFlow','cRho','cOD','cPlain','cNone']);redrawNet();};
document.getElementById('fkCool').onclick=function(){flowKind='cool';pick(this,['fkCool','fkShort']);if(colorMode==='flow')redrawNet();};   // 0917 shortest route mapping toggle
document.getElementById('fkShort').onclick=function(){flowKind='short';pick(this,['fkCool','fkShort']);if(colorMode==='flow')redrawNet();};
document.getElementById('fAll').onclick=function(){facMode='all';pick(this,['fAll','fOrig','fHi','fHiM']);ensureNetVisible();redrawNet();};
document.getElementById('fOrig').onclick=function(){facMode='orig';pick(this,['fAll','fOrig','fHi','fHiM']);ensureNetVisible();redrawNet();};
document.getElementById('fHi').onclick=function(){facMode='hi';pick(this,['fAll','fOrig','fHi','fHiM']);ensureNetVisible();cleanView();redrawNet();tip('Switched to By-type — red=Arcade, blue=Linkway, teal=Covered bridge, orange=Inter-building corridor, purple=Bridge link · Clean display auto-set: OneMap basemap · 2D · sun shadow off · Routes Hide (all adjustable)');};
document.getElementById('fHiM').onclick=function(){facMode='hiM';pick(this,['fAll','fOrig','fHi','fHiM']);ensureNetVisible();cleanView();redrawNet();tip('Switched to Uniform — facilities all magenta · Clean display auto-set: OneMap basemap · 2D · sun shadow off · Routes Hide (all adjustable)');};
function setRM(m,el){routeMode=m;pick(el,['rBoth','rCool','rShort','rHide']);map.setLayoutProperty('rc','visibility',(m==='both'||m==='cool')?'visible':'none');map.setLayoutProperty('rs','visibility',(m==='both'||m==='short')?'visible':'none');}
document.getElementById('rBoth').onclick=function(){setRM('both',this);};document.getElementById('rCool').onclick=function(){setRM('cool',this);};document.getElementById('rShort').onclick=function(){setRM('short',this);};document.getElementById('rHide').onclick=function(){setRM('hide',this);};
var PLS=[0.005,0.01,0.02,0.04,0.06,0.09,0.12,0.15,0.18,0.2,0.25,0.35,0.5,0.7,1.0,1.5,3.0];  // SI Table lambda sweep (17 finite levels; lambda=inf is the Shortest route)
function lamUpd(){var rt=PLAM/(1+PLAM);
 document.getElementById('detThV').textContent='λ='+PLAM+' · η='+(rt*100).toFixed(1)+'%';
 var eq=document.getElementById('lamEq'),rr=document.getElementById('lamRt');
 if(eq)eq.textContent=(1+1/PLAM).toFixed(1);if(rr)rr.textContent=(rt*100).toFixed(1)+'%';
 var ex=document.getElementById('lamEx');if(ex)ex.textContent=Math.round(100*rt);}
document.getElementById('detTh').oninput=function(){PLAM=PLS[+this.value];lamUpd();
 if(colorMode==='flow'||colorMode==='rho')redrawNet();if(O>=0&&Dst>=0)route();if(typeof topoOpen==='function'&&topoOpen())topoBuild(true);};lamUpd();
function setBM(m){baseMap=m;var s=document.getElementById('bmSel');if(s&&s.value!==m)s.value=m;setBase();}
function cleanView(){ // one-click clean display for network/facility layers: clean basemap + 2D + shadow off + routes hidden
 if(baseMap!=='onemap'&&baseMap!=='none')setBM('onemap');
 if(view3d){view3d=false;pick(document.getElementById('v2d'),['v2d','v3d']);toggle3D();}
 if(sunShadow){sunShadow=false;document.getElementById('bSun').classList.remove('on');if(_treeLayer.applyShadow)_treeLayer.applyShadow();updateSunLight();map.triggerRepaint();}
 setRM('hide',document.getElementById('rHide'));}
function ensureNetVisible(){if(colorMode==='none'){colorMode='plain';pick(document.getElementById('cPlain'),['cShade','cFlow','cRho','cOD','cPlain','cNone']);}}  // facility tabs need the net layer pipeline: Hide -> auto-switch to Plain
document.getElementById('bmSel').onchange=function(){setBM(this.value);};
// 1005 Subzone overlay: URA Master Plan 2019 subzone boundaries (indigo dashes on a white casing, above the network, below routes) + names (zoom >= 12); D.subz in page metres, layers built on first use
let subzOn=false;
function subzFC(){var S=D.subz,f=[];for(var i=0;i<S.n.length;i++)f.push({type:'Feature',properties:{n:S.n[i],p:S.p[i]},geometry:{type:'MultiPolygon',coordinates:S.g[i].map(function(q){return q.map(ringLL);})}});return {type:'FeatureCollection',features:f};}
function subzLabFC(){var S=D.subz,f=[];for(var i=0;i<S.n.length;i++)f.push({type:'Feature',properties:{n:S.n[i]},geometry:{type:'Point',coordinates:ll(S.lx[i],S.ly[i])}});return {type:'FeatureCollection',features:f};}
function subzShow(on){if(on&&!map.getLayer('subzLine')){map.addSource('subz',{type:'geojson',data:subzFC()});map.addLayer({id:'subzCase',type:'line',source:'subz',layout:{'line-join':'round'},paint:{'line-color':'#ffffff','line-opacity':0.8,'line-width':['interpolate',['linear'],['zoom'],11,2.4,14,3.4,17,5.0]}},'rs');map.addLayer({id:'subzLine',type:'line',source:'subz',layout:{'line-join':'round'},paint:{'line-color':'#43386b','line-opacity':0.9,'line-width':['interpolate',['linear'],['zoom'],11,1.0,14,1.5,17,2.3],'line-dasharray':[2.5,1.5]}},'rs');
  map.addSource('subzLab',{type:'geojson',data:subzLabFC()});map.addLayer({id:'subzLab',type:'symbol',source:'subzLab',minzoom:12,layout:{'text-field':['get','n'],'text-font':['Noto Sans Regular'],'text-size':['interpolate',['linear'],['zoom'],12,9,15,12,17,14],'text-letter-spacing':0.05,'text-max-width':8},paint:{'text-color':'#2f2f35','text-halo-color':'#ffffff','text-halo-width':1.4,'text-opacity':0.9}},'rs');}
 ['subzCase','subzLine','subzLab'].forEach(function(L){if(map.getLayer(L))map.setLayoutProperty(L,'visibility',on?'visible':'none');});}
document.getElementById('bmSubz').onclick=function(){subzOn=!subzOn;this.classList.toggle('on',subzOn);subzShow(subzOn);tip(subzOn?'Subzone: URA Master Plan 2019, '+D.subz.n.length+' subzone boundaries (dashed); names appear from zoom 12; overlays any basemap':'Subzone overlay off');};
function tip(t){let e=document.getElementById('tip');if(!t){e.style.display='none';return;}e.textContent=t;e.style.display='block';}
function odUpd(){let f=[],af=[];
 if(O>=0&&OA){f.push({type:'Feature',properties:{c:'#0F6E56',lab:'O'},geometry:{type:'Point',coordinates:[OA.clng,OA.clat]}});if(OA.acc>0.5)af.push({type:'Feature',properties:{},geometry:{type:'LineString',coordinates:[[OA.clng,OA.clat],[OA.flng,OA.flat]]}});}
 if(Dst>=0&&DA){f.push({type:'Feature',properties:{c:'#c0392b',lab:'D'},geometry:{type:'Point',coordinates:[DA.clng,DA.clat]}});if(DA.acc>0.5)af.push({type:'Feature',properties:{},geometry:{type:'LineString',coordinates:[[DA.clng,DA.clat],[DA.flng,DA.flat]]}});}
 map.getSource('od').setData({type:'FeatureCollection',features:f});if(map.getSource('acc'))map.getSource('acc').setData({type:'FeatureCollection',features:af});}
let hadRoute=false,FITRT=false;  // auto-hide network colouring once when the first OD route appears; FITRT = fit view to the full route extent after computing (set by demo/import flows)
function route(){if(O<0||Dst<0)return;tip('Computing…');
 setTimeout(()=>{let s=dij(O,Dst,'short'),c=dij(O,Dst,'cool',PLAM);tip(0);   // paper: fixed-lambda min omega (no detour cap)
  if(!c||!s){map.getSource('rc').setData({type:'FeatureCollection',features:[]});map.getSource('rs').setData({type:'FeatureCollection',features:[]});document.getElementById('results').innerHTML='<div class="card">These two points are not in the same connected area.</div>';profile(null,null);return;}
  let oA=(OA&&OA.acc>0.5)?[[OA.clng,OA.clat],[OA.flng,OA.flat],ll(D.nx[O],D.ny[O])]:null,dA=(DA&&DA.acc>0.5)?[ll(D.nx[Dst],D.ny[Dst]),[DA.flng,DA.flat],[DA.clng,DA.clat]]:null;
  let wa=r=>{let co=r.coords.slice();if(oA)co.unshift(oA);if(dA)co.push(dA);return co;};
  let wc=wa(c),ws=wa(s);
  map.getSource('rc').setData({type:'Feature',geometry:{type:'MultiLineString',coordinates:wc},properties:{}});
  map.getSource('rs').setData({type:'Feature',geometry:{type:'MultiLineString',coordinates:ws},properties:{}});
  if(FITRT){FITRT=false;let mn=[1e9,1e9],mx=[-1e9,-1e9];wc.concat(ws).forEach(function(seg){seg.forEach(function(p){if(p[0]<mn[0])mn[0]=p[0];if(p[1]<mn[1])mn[1]=p[1];if(p[0]>mx[0])mx[0]=p[0];if(p[1]>mx[1])mx[1]=p[1];});});if(mx[0]>mn[0])map.fitBounds([mn,mx],{padding:90,duration:650});}
  let acc=((OA&&OA.acc)||0)+((DA&&DA.acc)||0),cF=c.len+acc,sF=s.len+acc,mn=x=>Math.round(x/80),det=c.len/s.len;
  let accNote=acc>0.5?'<div class="card" style="background:#eef1f4"><span class="mut">Access walk '+Math.round(acc)+' m (grey dashed: perpendicular access from click to nearest path); totals below include access.</span></div>':'';
  document.getElementById('results').innerHTML=accNote+'<div class="card cool"><div style="display:flex;justify-content:space-between"><b style="color:#0F6E56">Coolest</b><span class="mut">'+mn(cF)+' min</span></div><div class="big" style="color:#0F6E56">'+Math.round(c.shade*100)+'% <span class="mut" style="font-size:12px">shaded</span></div><div class="mut">'+(cF/1000).toFixed(2)+' km · sun '+Math.round(c.len*(1-c.shade))+' m · '+pathFlow(c)+' ppl</div>'+facLine(c)+'</div>'+
   '<div class="card short"><div style="display:flex;justify-content:space-between"><b style="color:#985316">Shortest</b><span class="mut">'+mn(sF)+' min</span></div><div class="big" style="color:#985316">'+Math.round(s.shade*100)+'% <span class="mut" style="font-size:12px">shaded</span></div><div class="mut">'+(sF/1000).toFixed(2)+' km · sun '+Math.round(s.len*(1-s.shade))+' m · '+pathFlow(s)+' ppl</div>'+facLine(s)+'</div>'+
   '<div class="card" style="background:#f4f6f4"><span class="mut">Coolest route: +'+Math.round((c.shade-s.shade)*100)+' pts more shade, +'+Math.round((det-1)*100)+'% detour (extra '+Math.round(c.len-s.len)+' m).</span></div>';if(!hadRoute){hadRoute=true;if(colorMode!=='none'){colorMode='none';pick(document.getElementById('cNone'),['cShade','cFlow','cRho','cOD','cPlain','cNone']);redrawNet();tip('Network colouring auto-hidden to highlight the OD routes (re-enable in Network view)');}}profile(c,s);POV.RC=c;POV.RS=s;if(document.getElementById('pov').style.display!=='none')povBuild();if(topoOpen())topoBuild(true);
 },20);}
// 1014 edge inspector (toggle under Network view): while on, a map click picks the nearest network edge (<= 14 px), highlights it and shows
// length l_e, shade sigma_e at the Daily time hour (facility scenario applied), rho_e=(1-sigma_e)+lambda, omega_e=l_e*rho_e and the 14:00 flows; clicks do not set O/D
const INSPT={btnOn:'Inspect edge: click any street segment to see its length, shade σₑ, edge weight ωₑ and pedestrian flow; clicks do not set origin/destination while this is on',btnOff:'Inspect edge off: map clicks set origin/destination again',none:'No street segment here; click closer to a segment',edge:'Edge',src:['original footpath','facility centreline (linkway/arcade)','connector'],fac:['Sun','Building','Tree','Arcade','Linkway'],facLbl:'Main shade: ',len:'Length ℓₑ',sh:'Shade σₑ',rho:'Resistance ρₑ = (1 − σₑ) + λ',w:'Edge weight ωₑ = ℓₑ · ρₑ',flow:'Pedestrian flow',fs:'Shortest',fc:'Coolest',ppl:' ppl',scn:'Facility-removal scenario on: σₑ reflects the removal',note:'σₑ follows Daily time; flows are precomputed for 14:00',noteH:'σₑ and flows follow Daily time (station ridership, building weights and edge shade of that hour).',only14:'14:00 only',noteL:'Hourly coolest flows exist for λ = 0.2 only; other λ show the 14:00 value.',noteT:'The coolest (detour-capped) flow is precomputed for 14:00 only.'};
let INSPON=false,INSP=-1,INSPLL=null,INSPPOP=null;
function inspNear(mx,my){var cx=(mx/GC)|0,cy=(my/GC)|0,seen=new Set(),best=-1,bd=1e18;
 for(var dx=-2;dx<=2;dx++)for(var dy=-2;dy<=2;dy++){var a=grid.get((cx+dx)+'_'+(cy+dy));if(!a)continue;
  for(const ni of a){for(var q=off[ni];q<off[ni+1];q++){var ei=aE[q];if(seen.has(ei))continue;seen.add(ei);var g=D.egeom[ei];
   for(var k=0;k+3<g.length;k+=2){var ax=g[k],ay=g[k+1],vx=g[k+2]-ax,vy=g[k+3]-ay,L2=vx*vx+vy*vy,t=L2>0?((mx-ax)*vx+(my-ay)*vy)/L2:0;t=t<0?0:t>1?1:t;var px=ax+t*vx,py=ay+t*vy,d=(mx-px)*(mx-px)+(my-py)*(my-py);if(d<bd){bd=d;best=ei;}}}}}
 return best<0?null:{ei:best,d:Math.sqrt(bd)};}
function inspHL(i){var fc={type:'FeatureCollection',features:i<0?[]:[{type:'Feature',properties:{},geometry:{type:'LineString',coordinates:edgeLL(D.egeom[i])}}]};
 if(map.getSource('einsp')){map.getSource('einsp').setData(fc);return;}if(i<0)return;
 map.addSource('einsp',{type:'geojson',data:fc});
 map.addLayer({id:'einspC',type:'line',source:'einsp',layout:{'line-cap':'round','line-join':'round'},paint:{'line-color':'#ffffff','line-width':['interpolate',['linear'],['zoom'],12,6,17,13]}},'rs');
 map.addLayer({id:'einsp',type:'line',source:'einsp',layout:{'line-cap':'round','line-join':'round'},paint:{'line-color':'#0091d5','line-width':['interpolate',['linear'],['zoom'],12,3,17,7]}},'rs');}
// 1201 hourly flows for the Inspect-edge card: D.fh.s / D.fh.c = shortest / coolest (lambda 0.2) per Daily-time hour, base64 uint16; 14:00 frame empty (EF / flam used)
const FH=D.fh||null,FHC={};function fhArr(k,hi){var key=k+hi;if(FHC[key])return FHC[key];var s=FH&&FH[k]&&FH[k][hi];if(!s)return null;var b=atob(s),a=new Uint16Array(b.length>>1);for(var j=0;j<a.length;j++)a[j]=b.charCodeAt(2*j)|(b.charCodeAt(2*j+1)<<8);FHC[key]=a;return a;}
function coolFlowArr(){var k=flowKind;flowKind='cool';var a=flowCur();flowKind=k;return a;}
function inspCard(){if(INSP<0||!INSPLL)return;var T=INSPT,i=INSP,L=EL[i],s=esf(i)/100,lam=(typeof PLAM!=='undefined')?PLAM:LAM,rho=(1-s)+lam,w=L*rho,cf=coolFlowArr(),F=function(n){return Math.round(n||0).toLocaleString('en-US');};var fa=!!FH,pl=(typeof PLAM!=='undefined'),hs=(fa&&HRI!==HR14)?fhArr('s',HRI):null,hc=(fa&&HRI!==HR14&&pl&&PLAM===0.2)?fhArr('c',HRI):null,fsv=hs?hs[i]:EF[i],fcv=hc?hc[i]:cf[i],c14=fa&&HRI!==HR14&&!hc;
 var cl=(typeof PLAM!=='undefined')?'λ='+PLAM:'τ='+DETOUR+'×',row=function(a,b){return '<tr><td style="color:#666;padding:1px 12px 1px 0">'+a+'</td><td style="text-align:right;font-weight:600;white-space:nowrap">'+b+'</td></tr>';};
 var h='<div style="font-size:12px;line-height:1.45;min-width:240px"><div style="font-weight:600">'+T.edge+' #'+i+'</div><div style="color:#777;font-size:11px;margin-bottom:4px">'+(T.src[ESRCC[i]]||'-')+' · '+T.facLbl+(T.fac[EFACC[i]]||'-')+'</div><table style="border-collapse:collapse;width:100%">'
  +row(T.len,L+' m')+row(T.sh+' ('+D.hours[HRI]+':00)',Math.round(s*100)+'%')+row(T.rho+' (λ='+lam+')',rho.toFixed(3))+row(T.w,w.toFixed(1)+' m')
  +'<tr><td colspan="2" style="padding-top:5px;font-weight:600">'+T.flow+' ('+((fa&&hs)||HRI===HR14?D.hours[HRI]:14)+':00)</td></tr>'+row(T.fs,F(fsv)+T.ppl)+row(T.fc+' ('+cl+(c14?' · '+T.only14:'')+')',F(fcv)+T.ppl)+'</table>'
  +((typeof SCN!=='undefined'&&(!SCN.arc||!SCN.lkw))?'<div style="color:#b3261e;font-size:10.5px;margin-top:3px">'+T.scn+'</div>':'')
  +'<div style="color:#999;font-size:10.5px;margin-top:3px">'+(fa?T.noteH+(c14?' '+(pl?T.noteL:T.noteT):''):T.note)+'</div></div>';
 if(!INSPPOP){INSPPOP=new maplibregl.Popup({closeButton:true,closeOnClick:false,maxWidth:'340px'});INSPPOP.on('close',function(){INSP=-1;inspHL(-1);});}
 INSPPOP.setLngLat(INSPLL).setHTML(h);if(!INSPPOP.isOpen())INSPPOP.addTo(map);}
function inspAt(ll){var mx=ll.lng/180*Math.PI*Rm-OX,my=Rm*Math.log(Math.tan(Math.PI/4+ll.lat/180*Math.PI/2))-OY,r=inspNear(mx,my),tol=Math.max(3,14*40075016.686/(512*Math.pow(2,map.getZoom())));
 if(!r||r.d>tol){tip(INSPT.none);return;}INSP=r.ei;INSPLL=ll;inspHL(INSP);inspCard();tip(0);}
function inspClear(){if(INSPPOP&&INSPPOP.isOpen())INSPPOP.remove();INSP=-1;inspHL(-1);}
document.getElementById('eInsp').onclick=function(){INSPON=!INSPON;this.classList.toggle('on',INSPON);map.getCanvas().style.cursor=INSPON?'crosshair':'';if(!INSPON){inspClear();tip(INSPT.btnOff);}else tip(INSPT.btnOn);};
['hr','detTh'].forEach(function(id){var el=document.getElementById(id);if(el)el.addEventListener('input',function(){if(INSP>=0)setTimeout(inspCard,0);});});
['lyArc','lyLkw'].forEach(function(id){var el=document.getElementById(id);if(el)el.addEventListener('change',function(){if(INSP>=0)setTimeout(inspCard,0);});});
function fmtTpl(s,o){return s.replace(/\{(\w+)\}/g,function(_,k){return o[k];});}
function aboutFill(){}
(function(){var hdr=document.querySelector('#panel .h');if(!hdr)return;var cn=/^zh/i.test(document.documentElement.lang||''),host=(document.getElementById('topo')||map.getContainer()).parentNode,w=document.createElement('div'),drag=null,ttl=cn?'\u8bf4\u660e About':'About';
 w.id='aboutWin';w.style.cssText='display:none;position:absolute;left:40px;top:40px;width:460px;max-width:calc(100% - 24px);max-height:calc(100% - 60px);overflow:auto;background:rgba(255,255,255,.98);border:1px solid #d8d6cc;border-radius:10px;padding:0 12px 12px;box-shadow:0 2px 12px rgba(0,0,0,.16);z-index:9;font-size:11.5px;line-height:1.55;color:#555';
 w.innerHTML='<div class="abHdr" style="position:sticky;top:0;display:flex;justify-content:space-between;align-items:center;padding:7px 0 4px;background:rgba(255,255,255,.98);cursor:move;user-select:none"><b style="font-size:13px;color:#222">'+ttl+'</b><span class="abX" style="cursor:pointer;color:#999;font-size:18px;line-height:1">\u00d7</span></div><div class="abBody"></div>';
 host.appendChild(w);var body=w.lastChild,sec=function(t){var d=document.createElement('div');d.style.cssText='font-weight:600;color:#222;margin:9px 0 3px';d.textContent=t;body.appendChild(d);},mv=function(el){if(el){el.style.margin='0 0 5px';el.style.fontSize='11.5px';body.appendChild(el);}};
 var secs=Array.prototype.slice.call(document.querySelectorAll('#panel .sec')),sr=secs.filter(function(s){return /Shade reward/.test(s.textContent);})[0],note=sr&&sr.nextElementSibling;
 if(note&&!note.id&&!note.querySelector('input')&&/\u03b7/.test(note.textContent)){sec(sr.textContent);mv(note);}
 sec(cn?'\u6570\u636e\u4f7f\u7528':'Data use');var du=document.createElement('div');du.id='abUse';du.style.margin='0 0 5px';du.textContent=cn?'\u672c\u7ad9\u5c55\u793a\u7684\u6570\u636e\u4e0e\u5730\u56fe\u56fe\u5c42(\u542b\u6811\u6728\u6570\u636e)\u5c1a\u672a\u4f5c\u4e3a\u5f00\u653e\u6570\u636e\u53d1\u5e03\u3002\u5728\u4f5c\u8005\u6b63\u5f0f\u516c\u5f00\u53d1\u5e03\u4e4b\u524d,\u4e0d\u5f97\u81ea\u52a8\u6216\u6279\u91cf\u4e0b\u8f7d\u3001\u722c\u53d6\u3001\u518d\u5206\u53d1,\u4e5f\u4e0d\u5f97\u7528\u4e8e\u8bad\u7ec3 AI \u6a21\u578b\u3002':'The data and map layers shown on this site, including the tree data, have not been released as open data. Until the authors publish them officially, automated or bulk downloading, scraping, redistribution and use for training AI models are not permitted.';body.appendChild(du);
 var b=document.createElement('span');b.id='aboutBtn';b.title=ttl;b.textContent='\u24d8';b.style.cssText='margin-left:auto;cursor:pointer;color:#888;font-size:17px;font-weight:400;padding:0 2px';hdr.appendChild(b);
 b.onclick=function(){var on=w.style.display==='none';if(on)aboutFill();w.style.display=on?'block':'none';};w.querySelector('.abX').onclick=function(){w.style.display='none';};
 w.firstChild.addEventListener('mousedown',function(e){if(e.target.classList.contains('abX'))return;var r0=w.getBoundingClientRect(),hr=host.getBoundingClientRect();drag=[e.clientX-(r0.left-hr.left),e.clientY-(r0.top-hr.top)];e.preventDefault();});
 document.addEventListener('mousemove',function(e){if(!drag)return;var hr=host.getBoundingClientRect();w.style.left=Math.max(0,Math.min(hr.width-60,e.clientX-drag[0]))+'px';w.style.top=Math.max(0,Math.min(hr.height-30,e.clientY-drag[1]))+'px';});document.addEventListener('mouseup',function(){drag=null;});})();
map.on('click',e=>{if(MEAS.on){measClick(e);return;}if(INSPON){inspAt(e.lngLat);return;}let lng=e.lngLat.lng,lat=e.lngLat.lat,isPt=false;
 let ql=['odSta','odBld'].filter(l=>map.getLayer(l));
 if(ql.length){let qf=map.queryRenderedFeatures(e.point,{layers:ql});if(qf.length&&qf[0].geometry.type==='Point'){let c=qf[0].geometry.coordinates;lng=c[0];lat=c[1];isPt=true;}}
 let mx=lng/180*Math.PI*Rm-OX, my=Rm*Math.log(Math.tan(Math.PI/4+lat/180*Math.PI/2))-OY,snap;
 if(isPt){let n=nearest(mx,my);if(n<0)return;snap={node:n,clng:lng,clat:lat,flng:lng,flat:lat,acc:0};}
 else{let se=snapEdge(mx,my);if(se)snap={node:se.node,clng:lng,clat:lat,flng:se.flng,flat:se.flat,acc:se.acc};else{let n=nearest(mx,my);if(n<0)return;let nl=ll(D.nx[n],D.ny[n]);snap={node:n,clng:lng,clat:lat,flng:nl[0],flat:nl[1],acc:haversine([lng,lat],nl)};}}
 if(O<0||(O>=0&&Dst>=0)){O=snap.node;OA=snap;Dst=-1;DA=null;map.getSource('rc').setData({type:'FeatureCollection',features:[]});map.getSource('rs').setData({type:'FeatureCollection',features:[]});document.getElementById('results').innerHTML='';document.getElementById('oTxt').textContent='Origin set';document.getElementById('dTxt').textContent='Destination: tap again';}
 else{Dst=snap.node;DA=snap;document.getElementById('dTxt').textContent='Destination set';route();}odUpd();});
document.getElementById('bClear').onclick=()=>{O=-1;Dst=-1;OA=null;DA=null;hadRoute=false;map.getSource('rc').setData({type:'FeatureCollection',features:[]});map.getSource('rs').setData({type:'FeatureCollection',features:[]});odUpd();document.getElementById('results').innerHTML='';document.getElementById('oTxt').textContent='Origin: tap on map';document.getElementById('dTxt').textContent='Destination: tap again';document.getElementById('prof').style.display='none';document.getElementById('topo').style.display='none';document.getElementById('bTopo').classList.remove('on');if(map.getSource('rtopo'))map.getSource('rtopo').setData({type:'FeatureCollection',features:[]});povMarkClear();};
document.getElementById('profX').onclick=()=>document.getElementById('prof').style.display='none';
(function(){let P=document.getElementById('prof'),h=P.firstElementChild,dx=0,dy=0,drag=false;h.style.cursor='move';
 h.addEventListener('mousedown',e=>{if(e.target.id==='profX')return;drag=true;let r=P.getBoundingClientRect();dx=e.clientX-r.left;dy=e.clientY-r.top;P.style.bottom='auto';e.preventDefault();});
 document.addEventListener('mousemove',e=>{if(!drag)return;let pr=P.parentElement.getBoundingClientRect();P.style.left=Math.max(0,e.clientX-pr.left-dx)+'px';P.style.top=Math.max(0,e.clientY-pr.top-dy)+'px';});
 document.addEventListener('mouseup',()=>{drag=false;});})();
// === POV: two first-person three.js scenes (Coolest top + Shortest bottom) walked at the SAME speed via a shared POV.d in metres; Shortest finishes first and waits at its end. coords: x=east,y=up,z=-north ===
var POV={C:{},S:{},d:0,maxTotal:1,playing:false,RC:null,RS:null};
function povSunVec(hour){var s=sunAltAz(hour),a=Math.max(0.04,s.alt);return {e:Math.sin(s.az)*Math.cos(a),u:Math.sin(a),n:Math.cos(s.az)*Math.cos(a)};}
function povInitOne(k,cvId){var W=POV[k];if(W.r)return;var cv=document.getElementById(cvId);
 W.r=new THREE.WebGLRenderer({canvas:cv,antialias:true});W.r.setSize(440,168,false);W.r.shadowMap.enabled=true;W.r.shadowMap.type=THREE.PCFSoftShadowMap;
 W.scene=new THREE.Scene();W.scene.background=new THREE.Color(0xc2d8ea);W.scene.fog=new THREE.Fog(0xc2d8ea,150,470);
 W.cam=new THREE.PerspectiveCamera(74,440/168,0.4,1600);
 W.hemi=new THREE.HemisphereLight(0xffffff,0x9aa488,0.8);W.scene.add(W.hemi);
 W.sun=new THREE.DirectionalLight(0xfff2d6,1.0);W.sun.castShadow=true;W.sun.shadow.mapSize.set(1536,1536);W.sun.shadow.bias=-0.0004;
 var sc=W.sun.shadow.camera;sc.near=1;sc.far=1000;sc.left=-240;sc.right=240;sc.top=240;sc.bottom=-240;sc.updateProjectionMatrix();
 W.scene.add(W.sun);W.scene.add(W.sun.target);W.world=new THREE.Group();W.scene.add(W.world);}
function povClearOne(W){if(!W.world)return;for(var i=W.world.children.length-1;i>=0;i--){var c=W.world.children[i];if(c.geometry)c.geometry.dispose();W.world.remove(c);}}
function povFlat(rt){if(!rt||!rt.coords||!rt.coords.length)return null;  // flatten route edges O->D with per-chunk orientation (edge geometry direction is arbitrary)
 var chunks=rt.coords.slice().reverse(),oPos=(O>=0)?ll(D.nx[O],D.ny[O]):null,pts=[];
 chunks.forEach(function(seg){var s=seg.slice(),ref=pts.length?pts[pts.length-1]:oPos;
  if(ref){var d0=Math.hypot(s[0][0]-ref[0],s[0][1]-ref[1]),d1=Math.hypot(s[s.length-1][0]-ref[0],s[s.length-1][1]-ref[1]);if(d1<d0)s.reverse();}
  s.forEach(function(L){if(!pts.length||Math.abs(L[0]-pts[pts.length-1][0])>1e-7||Math.abs(L[1]-pts[pts.length-1][1])>1e-7)pts.push(L);});});
 return pts.length>1?pts:null;}
function povBuildOne(k,cvId,rt){povInitOne(k,cvId);var W=POV[k];povClearOne(W);
 var pts=povFlat(rt);
 if(!pts){W.path=null;return;}
 var o=pts[Math.floor(pts.length/2)],mLat=111320,mLng=111320*Math.cos(o[1]*Math.PI/180);W.o=o;
 W.path=pts.map(function(L){return [(L[0]-o[0])*mLng,(L[1]-o[1])*mLat];});
 W.cum=[0];for(var i=1;i<W.path.length;i++)W.cum.push(W.cum[i-1]+Math.hypot(W.path[i][0]-W.path[i-1][0],W.path[i][1]-W.path[i-1][1]));
 W.arc=W.cum[W.cum.length-1]||1;W.total=(rt.len&&rt.len>0)?rt.len:W.arc;W.d=0;W.playing=false;W.hdg=null;W.lastAd=undefined;W.hT=undefined;  // total = dij route length (matches profile x-axis); arc = simplified coords arc-length used for camera position
 var gnd=new THREE.Mesh(new THREE.PlaneGeometry(1800,1800),new THREE.MeshLambertMaterial({color:0xe9e5db}));gnd.rotation.x=-Math.PI/2;gnd.receiveShadow=true;W.world.add(gnd);
 var xs=W.path.map(function(p){return p[0];}),zs=W.path.map(function(p){return p[1];});
 var bx0=Math.min.apply(null,xs)-100,bx1=Math.max.apply(null,xs)+100,bz0=Math.min.apply(null,zs)-100,bz1=Math.max.apply(null,zs)+100;
 function E(c){return (c[0]-o[0])*mLng;} function Nf(c){return (c[1]-o[1])*mLat;}
 function inB(ext){if(!ext||ext.length<2)return false;var c=ll(ext[0],ext[1]),e=E(c),n=Nf(c);return e>=bx0&&e<=bx1&&n>=bz0&&n<=bz1;}
 function addPoly(ext,base,top,color){if(!ext||ext.length<6||top<=base)return;var shp=new THREE.Shape();for(var m=0;m<ext.length;m+=2){var c=ll(ext[m],ext[m+1]);if(m===0)shp.moveTo(E(c),Nf(c));else shp.lineTo(E(c),Nf(c));}
  var g=new THREE.ExtrudeGeometry(shp,{depth:top-base,bevelEnabled:false});g.rotateX(-Math.PI/2);g.translate(0,base,0);var mm=new THREE.Mesh(g,new THREE.MeshLambertMaterial({color:color}));mm.castShadow=true;mm.receiveShadow=true;W.world.add(mm);}
 function addArcCols(ai){var CR=0.15,pts=arcColPts(ai);for(var mc=0;mc+1<pts.length;mc+=2){var q1=ll(pts[mc],pts[mc+1]),col=new THREE.Mesh(new THREE.CylinderGeometry(CR,CR,3.6,6),new THREE.MeshLambertMaterial({color:0x9a5238}));col.position.set(E(q1),1.8,-Nf(q1));col.castShadow=true;W.world.add(col);}}   /*1227: street side only (arcColPts)*/
 var nb=0;for(var bi=0;bi<D.bld.length&&nb<600;bi++){if(inB(D.bld[bi][0])){addPoly(D.bld[bi][0],0,D.bldH[bi]||10,0xcfccc4);nb++;}}
 for(var ai=0;ai<D.arc.length;ai++){if(inB(D.arc[ai][0])){addPoly(D.arc[ai][0],3.6,Math.max(D.arcBH[ai]||6,4.2),0xc0603a);if(typeof arcCol!=='undefined'&&arcCol)addArcCols(ai);}}
 for(var li=0;li<D.lkw.length;li++){if(inB(D.lkw[li][0]))addPoly(D.lkw[li][0],3.0,3.4,0x3b7fb0);}
 var T=D.tree3d||{x:[]},GH={0:5,1:9,2:14,3:18},GR={0:1.7,1:2.8,2:4.5,3:6.5},tc=0;
 for(var ti=0;ti<T.x.length&&tc<800;ti++){var c2=ll(T.x[ti],T.y[ti]),e=E(c2),n=Nf(c2);if(e<bx0||e>bx1||n<bz0||n>bz1)continue;
  var h=T.h[ti]||GH[T.g[ti]]||8,r=GR[T.g[ti]]||3,th=h*0.45;
  var tk=new THREE.Mesh(new THREE.CylinderGeometry(Math.max(0.12,r*0.09),Math.max(0.15,r*0.11),th,6),new THREE.MeshLambertMaterial({color:0x6e4d30}));tk.position.set(e,th/2,-n);tk.castShadow=true;W.world.add(tk);
  var cn=new THREE.Mesh(new THREE.SphereGeometry(r,8,6),new THREE.MeshLambertMaterial({color:0x5aa54a}));cn.position.set(e,th+r*0.6,-n);cn.scale.y=1.1;cn.castShadow=true;W.world.add(cn);tc++;}
 function addRib(P,color,y,op){if(!P||P.length<2)return;var pos=[],lc=P.map(function(c){return [E(c),Nf(c)];});
  for(var ri=0;ri<lc.length;ri++){var a=lc[Math.max(0,ri-1)],b=lc[Math.min(lc.length-1,ri+1)],dx=b[0]-a[0],dz=b[1]-a[1],L2=Math.hypot(dx,dz)||1,px=-dz/L2*0.6,pz=dx/L2*0.6;
   pos.push(lc[ri][0]+px,y,-(lc[ri][1]+pz),lc[ri][0]-px,y,-(lc[ri][1]-pz));}
  var idx=[];for(var qi=0;qi<lc.length-1;qi++){var a2=2*qi;idx.push(a2,a2+1,a2+2,a2+1,a2+3,a2+2);}
  var g=new THREE.BufferGeometry();g.setAttribute('position',new THREE.Float32BufferAttribute(pos,3));g.setIndex(idx);
  var mm=new THREE.Mesh(g,new THREE.MeshBasicMaterial({color:color,transparent:true,opacity:op,depthWrite:false}));mm.renderOrder=2;W.world.add(mm);}
 addRib(pts,k==='C'?0x0F9E75:0xE0791E,0.07,0.95);
 var orr=(k==='C')?POV.RS:POV.RC,opts=povFlat(orr);if(opts)addRib(opts,k==='C'?0xE0791E:0x0F9E75,0.05,0.6);}  // both Routes (own solid + the other translucent for comparison); no street network is drawn in the POV scene
function povPt(W,a){var cum=W.cum,pth=W.path,n=cum.length;if(a<=0)return pth[0];if(a>=cum[n-1])return pth[n-1];var i=1;while(i<n&&cum[i]<a)i++;var s=cum[i]-cum[i-1],f=s>0?(a-cum[i-1])/s:0;var p0=pth[i-1],p1=pth[i];return [p0[0]+(p1[0]-p0[0])*f,p0[1]+(p1[1]-p0[1])*f];}
function povFrameOne(k){var W=POV[k];if(!W.scene||!W.path)return;var d=Math.min(W.d||0,W.total),ad=d/(W.total||1)*(W.arc||1);
 var P=povPt(W,ad),x=P[0],z=P[1],T=povPt(W,Math.min(ad+12,W.arc)),tx=T[0]-x,tz=T[1]-z,TL=Math.hypot(tx,tz);
 if(TL>0.05){tx/=TL;tz/=TL;}else if(W.hdg){tx=W.hdg[0];tz=W.hdg[1];}else{tx=1;tz=0;}
 var now=performance.now();
 if(!W.hdg||Math.abs(ad-(W.lastAd===undefined?ad:W.lastAd))>30){W.hdg=[tx,tz];}
 else{var dt=Math.min((now-(W.hT||now))/1000,0.1),aa=1-Math.exp(-dt*3.5),hx=W.hdg[0]+(tx-W.hdg[0])*aa,hz=W.hdg[1]+(tz-W.hdg[1])*aa,HL=Math.hypot(hx,hz)||1;W.hdg=[hx/HL,hz/HL];}
 W.hT=now;W.lastAd=ad;
 W.cam.position.set(x,1.6,-z);W.cam.lookAt(x+W.hdg[0]*14,1.45,-(z+W.hdg[1]*14));
 var sv=povSunVec(D.hours[hidx()]);W.sun.position.set(x+sv.e*300,sv.u*300+40,-z-sv.n*300);W.sun.target.position.set(x,0,-z);W.sun.target.updateMatrixWorld();
 W.hemi.intensity=0.45+0.42*sv.u;W.sun.intensity=0.35+0.8*sv.u;povMark(k,x,z);W.r.render(W.scene,W.cam);}
var POVMK={C:null,S:null,tick:false};  // live position markers: pulsing halo + white-cased heading dart per walker
function povMark(k,x,z){var W=POV[k];if(!W.o||!W.hdg)return;
 POVMK[k]={x:x,z:z,o:W.o.slice(),hdg:W.hdg.slice(),col:k==='C'?'#0F9E75':'#E0791E'};
 povMarkFlush();povMarkTickStart();}
function povMarkFeats(mk){var mLat=111320,mLng=111320*Math.cos(mk.o[1]*Math.PI/180),lng=mk.o[0]+mk.x/mLng,lat=mk.o[1]+mk.z/mLat,hx=mk.hdg[0],hz=mk.hdg[1];
 function pt(fw,sd){var ex=hx*fw-hz*sd,ny=hz*fw+hx*sd;return [lng+ex/mLng,lat+ny/mLat];}
 function dart(sc){return [pt(13*sc,0),pt(-6*sc,5.5*sc),pt(-2.5*sc,0),pt(-6*sc,-5.5*sc),pt(13*sc,0)];}
 var ph=(performance.now()%1300)/1300,R=8+11*ph,ring=[];
 for(var i2=0;i2<=16;i2++){var a2=i2/16*2*Math.PI;ring.push([lng+R*Math.cos(a2)/mLng,lat+R*Math.sin(a2)/mLat]);}
 return [
  {type:'Feature',properties:{c:mk.col,o:0.38*(1-ph)},geometry:{type:'Polygon',coordinates:[ring]}},
  {type:'Feature',properties:{c:'#ffffff',o:0.95},geometry:{type:'Polygon',coordinates:[dart(1.4)]}},
  {type:'Feature',properties:{c:mk.col,o:1.0},geometry:{type:'Polygon',coordinates:[dart(1.0)]}}];}
function povMarkFlush(){if(!map.getSource('povpos')){map.addSource('povpos',{type:'geojson',data:{type:'FeatureCollection',features:[]}});
  map.addLayer({id:'povpos',type:'fill',source:'povpos',paint:{'fill-color':['get','c'],'fill-opacity':['get','o']}});}
 var f=[];['C','S'].forEach(function(k){if(POVMK[k])f=f.concat(povMarkFeats(POVMK[k]));});
 map.getSource('povpos').setData({type:'FeatureCollection',features:f});}
function povMarkTickStart(){if(POVMK.tick)return;POVMK.tick=true;
 (function loop(){if(!POVMK.tick)return;
  if((!POVMK.C&&!POVMK.S)||document.getElementById('pov').style.display==='none'){POVMK.tick=false;return;}
  povMarkFlush();requestAnimationFrame(loop);})();}
function povMarkClear(){POVMK.C=null;POVMK.S=null;POVMK.tick=false;if(map.getSource('povpos'))map.getSource('povpos').setData({type:'FeatureCollection',features:[]});}
function profCursor(){var P=document.getElementById('prof');if(!P||P.style.display==='none'||!window.PROF)return;  // live cursors on the shade-over-distance profile (x = walked metres on the shared axis)
 [['C','pcurC'],['S','pcurS']].forEach(function(a){var W=POV[a[0]],el=document.getElementById(a[1]);if(!el)return;
  if(!W||!W.path||W.d===undefined){el.setAttribute('x1',-10);el.setAttribute('x2',-10);return;}
  var x=PROF.pad+Math.min(W.d,W.total)/PROF.TOT*PROF.gx;el.setAttribute('x1',x.toFixed(1));el.setAttribute('x2',x.toFixed(1));});}
function profCursorClear(){['pcurC','pcurS'].forEach(function(id){var el=document.getElementById(id);if(el){el.setAttribute('x1',-10);el.setAttribute('x2',-10);}});}
function povTxt(k){var W=POV[k];var tx=document.getElementById('povTxt'+k);if(tx)tx.textContent=Math.round(Math.min(W.d||0,W.total||0))+'/'+Math.round(W.total||0)+'m';var sk=document.getElementById('povSeek'+k);if(sk&&W.total)sk.value=(W.d||0)/W.total*1000;profCursor();}
function povFrameBoth(){povFrameOne('C');povFrameOne('S');povTxt('C');povTxt('S');}
function povBuild(){if(!POV.RC||!POV.RS||typeof THREE==='undefined')return;povBuildOne('C','povCvC',POV.RC);povBuildOne('S','povCvS',POV.RS);povFrameBoth();povSyncLabel();}
function povSyncLabel(){var b=document.getElementById('povBoth');if(b)b.textContent=(POV.C.playing||POV.S.playing)?'⏸ Pause all':'⏯ Sync play';}
function povAnimOne(k,ts){var W=POV[k];if(!W.playing)return;var now=(ts!==undefined)?ts:performance.now();var dt=(W.tPrev!==undefined)?Math.min((now-W.tPrev)/1000,0.1):0.0167;W.tPrev=now;W.d=(W.d||0)+1.4*POVSPD*dt;if(W.d>=W.total){W.d=W.total;W.playing=false;document.getElementById('povPlay'+k).textContent='▶';povSyncLabel();}povFrameOne(k);povTxt(k);if(W.playing)requestAnimationFrame(function(t2){povAnimOne(k,t2);});}
function povPlayOne(k){var W=POV[k];if(!W.path)return;W.playing=!W.playing;document.getElementById('povPlay'+k).textContent=W.playing?'⏸':'▶';if(W.playing){if(W.d>=W.total)W.d=0;W.tPrev=undefined;povAnimOne(k);}povSyncLabel();}
document.getElementById('bPov').onclick=function(){if(typeof THREE==='undefined'){tip('three.js not loaded (needs internet) — pedestrian view unavailable');return;}if(O<0||Dst<0||!POV.RC){tip('Set an origin and destination first (or use a demo) to compute a route, then open the pedestrian view');return;}document.getElementById('pov').style.display='block';povBuild();tip('Pedestrian view: top = Coolest, bottom = Shortest; ▶ play each solo, or Sync-play together (same speed, shorter finishes first); drag the time slider to move the sun');};
document.getElementById('povX').onclick=function(){document.getElementById('pov').style.display='none';POV.C.playing=false;POV.S.playing=false;povMarkClear();profCursorClear();};
document.getElementById('povPlayC').onclick=function(){povPlayOne('C');};
document.getElementById('povPlayS').onclick=function(){povPlayOne('S');};
document.getElementById('povBoth').onclick=function(){var pl=!(POV.C.playing||POV.S.playing);['C','S'].forEach(function(k){var W=POV[k];if(!W.path)return;W.playing=pl;document.getElementById('povPlay'+k).textContent=pl?'⏸':'▶';if(pl){if(W.d>=W.total)W.d=0;W.tPrev=undefined;povAnimOne(k);}});povSyncLabel();};
document.getElementById('povSeekC').oninput=function(){POV.C.playing=false;document.getElementById('povPlayC').textContent='▶';POV.C.d=+this.value/1000*(POV.C.total||1);povFrameOne('C');povTxt('C');povSyncLabel();};
document.getElementById('povSeekS').oninput=function(){POV.S.playing=false;document.getElementById('povPlayS').textContent='▶';POV.S.d=+this.value/1000*(POV.S.total||1);povFrameOne('S');povTxt('S');povSyncLabel();};
let POVSPD=4;  // playback speed in walking-speed multiples (walk = 1.4 m/s); time-based so it is refresh-rate independent
[['povSp4',4],['povSp9',9],['povSp18',18],['povSp36',36]].forEach(function(a){document.getElementById(a[0]).onclick=function(){POVSPD=a[1];['povSp4','povSp9','povSp18','povSp36'].forEach(function(id){document.getElementById(id).classList.remove('on');});this.classList.add('on');};});
(function(){var P=document.getElementById('pov'),h=P.firstElementChild,dx=0,dy=0,drag=false;
 h.addEventListener('mousedown',function(e){if(e.target.id==='povX')return;drag=true;var r=P.getBoundingClientRect();dx=e.clientX-r.left;dy=e.clientY-r.top;P.style.bottom='auto';e.preventDefault();});
 document.addEventListener('mousemove',function(e){if(!drag)return;var pr=P.parentElement.getBoundingClientRect();P.style.left=Math.max(0,e.clientX-pr.left-dx)+'px';P.style.top=Math.max(0,e.clientY-pr.top-dy)+'px';});
 document.addEventListener('mouseup',function(){drag=false;});})();
// === Topology graphs: feasible OD paths under the detour cap (lambda sweep + iterative penalty diversification). Graph1 = path-level (nodes O/D, edges = paths, W1=0.2crowd+0.3(1-shade)+0.3detour+0.2sunrun), Graph2 = street-level (nodes = OD+junctions, W2=0.4crowd+0.6(1-shade)). Wider stroke = lower resistance. All metrics use esf() so the Arcades/Linkways scenario propagates. ===
const TOPOW={};  // paper routing (Fig4): street resistance rho=(1-shade)+lambda, path weight omega=sum len*rho; coolest=min omega. shade coverage + detour cap only.
function topoOpen(){return document.getElementById('topo').style.display!=='none';}
function dijPen(s,t,pen,f,cool){ // penalized dijkstra for diversification (cool=false: length cost; cool=true: shade cost at LAM); respects eban
 const dist=new Float64Array(NN).fill(1e18),pe=new Int32Array(NN).fill(-1),pn=new Int32Array(NN).fill(-1);dist[s]=0;const hd=[s],hk=[0];
 function up(i){while(i>0){let p=(i-1)>>1;if(hk[p]<=hk[i])break;[hk[p],hk[i]]=[hk[i],hk[p]];[hd[p],hd[i]]=[hd[i],hd[p]];i=p;}}
 function dn(i){let n=hd.length;for(;;){let l=2*i+1,r=l+1,m=i;if(l<n&&hk[l]<hk[m])m=l;if(r<n&&hk[r]<hk[m])m=r;if(m===i)break;[hk[m],hk[i]]=[hk[i],hk[m]];[hd[m],hd[i]]=[hd[i],hd[m]];i=m;}}
 while(hd.length){let d=hk[0],x=hd[0],L=hd.length-1;hd[0]=hd[L];hk[0]=hk[L];hd.pop();hk.pop();if(hd.length)dn(0);if(d>dist[x])continue;if(x===t)break;
  for(let p=off[x];p<off[x+1];p++){let y=aN[p],ei=aE[p];if(eban(ei))continue;let c=(cool?EL[ei]*((1-esf(ei)/100)+LAM):EL[ei])*(pen.has(ei)?f:1);let n2=d+c;if(n2<dist[y]){dist[y]=n2;pe[y]=ei;pn[y]=x;hd.push(y);hk.push(n2);up(hd.length-1);}}}
 if(dist[t]>=1e18)return null;let coords=[],eis=[],len=0,x=t;
 while(pn[x]>=0){let ei=pe[x];eis.push(ei);len+=EL[ei];coords.push(edgeLL(D.egeom[ei]));x=pn[x];}
 eis.reverse();return {coords:coords,len:len,eis:eis};}
function topoGen(){ // candidate feasible paths within detour cap DETOUR
 let s=dij(O,Dst,'short');if(!s)return null;let cap=DETOUR*s.len+1,cands=[];
 function sim(a,b){let A=new Set(a.eis),i2=0;for(let k=0;k<b.eis.length;k++)if(A.has(b.eis[k]))i2++;return i2/(a.eis.length+b.eis.length-i2);}
 function add(r){if(!r||!r.eis||!r.eis.length||r.len>cap)return;for(let q=0;q<cands.length;q++)if(sim(cands[q],r)>0.9)return;cands.push(r);}
 add(s);
 let r0=dij(O,Dst,'cool',0),spec=(r0&&s.len>0)?(r0.len/s.len):1;  // pure most-shaded (lam=0) = feasible-spectrum upper bound: caps above it stop binding
 add(r0);add(coolDetour(O,Dst,s));                                 // include the app's displayed Coolest (adaptive lam finds equal-length substitutes the fixed sweep misses)
 [0.03,0.08,0.15,0.35,0.7,1.4].forEach(function(l){add(dij(O,Dst,'cool',l));});
 for(let rd=0;rd<3&&cands.length<8;rd++){let pen=new Set();cands.forEach(function(r){r.eis.forEach(function(e2){pen.add(e2);});});add(dijPen(O,Dst,pen,1.7,false));add(dijPen(O,Dst,pen,1.7,true));}
 return {s:s,cands:cands.slice(0,8),spec:spec};}
function topoMet(g){ // paper routing (Fig4): path weight omega = sum len*((1-shade)+lambda); coolest = min omega. shade+detour only (no crowding/continuity).
 let ms=g.cands.map(function(r){let shm=0,om=0;
  for(let k=0;k<r.eis.length;k++){let ei=r.eis[k],sv=esf(ei);shm+=EL[ei]*sv/100;om+=EL[ei]*((1-sv/100)+PLAM);}
  return {r:r,len:r.len,shade:shm/(r.len||1),det:r.len/(g.s.len||1),W1:om};});
 ms.sort(function(a,b){return a.W1-b.W1;});return ms;}
function topoStreets(g){ // contract the union of path edges into street segments between junctions
 let ed=new Set();g.cands.forEach(function(r){r.eis.forEach(function(e2){ed.add(e2);});});
 let dg=new Map(),ad2=new Map();
 ed.forEach(function(ei){[U[ei],V[ei]].forEach(function(n){dg.set(n,(dg.get(n)||0)+1);if(!ad2.has(n))ad2.set(n,[]);ad2.get(n).push(ei);});});
 let J=new Set([O,Dst]);dg.forEach(function(d2,n){if(d2!==2)J.add(n);});
 let used=new Set(),st2=[];
 J.forEach(function(j){(ad2.get(j)||[]).forEach(function(e0){if(used.has(e0))return;
  let node=j,ei=e0,chain=[],nds=[j];
  for(;;){used.add(ei);chain.push(ei);let nx=(U[ei]===node)?V[ei]:U[ei];nds.push(nx);if(J.has(nx))break;
   let cn=(ad2.get(nx)||[]).filter(function(e2){return !used.has(e2);});if(!cn.length)break;node=nx;ei=cn[0];}
  let len=0,shm=0;chain.forEach(function(e2){len+=EL[e2];shm+=EL[e2]*esf(e2)/100;});
  st2.push({nds:nds,len:len,shade:shm/(len||1)});});});
 st2.forEach(function(s2){s2.W2=(1-s2.shade)+PLAM;});   // paper Fig4: rho = (1-shade)+lambda
 return {streets:st2,J:J};}
function shCol(sh){let a=[198,152,74],b=[15,110,86],c=a.map(function(v,i){return Math.round(v+(b[i]-v)*Math.max(0,Math.min(1,sh)));});return 'rgb('+c.join(',')+')';}
let TOPO={ms:null,stJ:null,sel:-1,base:null};
function g1svg(ms,sel){let Wd=486,Hg=Math.max(150,46+ms.length*24),ox=42,dx2=Wd-42,cy=Hg/2;
 let mn=1e9,mx=-1e9;ms.forEach(function(m){if(m.W1<mn)mn=m.W1;if(m.W1>mx)mx=m.W1;});let sp=(mx-mn)||1;
 let sv='<svg viewBox="0 0 '+Wd+' '+Hg+'" width="100%" style="display:block">';
 ms.forEach(function(m,i){let off2=(i-(ms.length-1)/2)*((Hg-52)/Math.max(ms.length-1,1))*2;
  let wpx=(1.2+6.5*(1-(m.W1-mn)/sp)).toFixed(1),col=shCol(m.shade),op=(sel<0||sel===i)?0.92:0.25;
  sv+='<path d="M '+ox+' '+cy+' Q '+(Wd/2)+' '+(cy+off2)+' '+dx2+' '+cy+'" fill="none" stroke="'+col+'" stroke-width="'+wpx+'" opacity="'+op+'" style="cursor:pointer" onclick="topoSel('+i+')"><title>P'+(i+1)+' · '+Math.round(m.len)+'m · shade '+Math.round(m.shade*100)+'% · detour '+m.det.toFixed(2)+'x · ω='+Math.round(m.W1)+'</title></path>';
  sv+='<text x="'+(Wd/2)+'" y="'+(cy+off2/2-3)+'" font-size="8" text-anchor="middle" fill="#444" style="pointer-events:none">P'+(i+1)+' ω'+Math.round(m.W1)+'</text>';});
 sv+='<circle cx="'+ox+'" cy="'+cy+'" r="8" fill="#0F6E56"/><text x="'+ox+'" y="'+(cy+3.5)+'" font-size="10" fill="#fff" text-anchor="middle" font-weight="600">O</text>';
 sv+='<circle cx="'+dx2+'" cy="'+cy+'" r="8" fill="#c0392b"/><text x="'+dx2+'" y="'+(cy+3.5)+'" font-size="10" fill="#fff" text-anchor="middle" font-weight="600">D</text></svg>';
 return sv;}
function g2svg(stJ){let st2=stJ.streets,J=stJ.J;if(!st2.length)return '';
 let xs=[],ys=[];st2.forEach(function(s2){s2.nds.forEach(function(n){xs.push(D.nx[n]);ys.push(D.ny[n]);});});
 let x0=Math.min.apply(null,xs),x1=Math.max.apply(null,xs),y0=Math.min.apply(null,ys),y1=Math.max.apply(null,ys);
 let Wd=486,pad2=16,sc=Math.min((Wd-2*pad2)/Math.max(x1-x0,1),300/Math.max(y1-y0,1));
 let Hg=Math.max(120,Math.ceil((y1-y0)*sc)+2*pad2);
 function px(x){return pad2+(x-x0)*sc;} function py(y){return Hg-pad2-(y-y0)*sc;}
 let mn=1e9,mx=-1e9;st2.forEach(function(s2){if(s2.W2<mn)mn=s2.W2;if(s2.W2>mx)mx=s2.W2;});let sp=(mx-mn)||1;
 let sv='<svg viewBox="0 0 '+Wd+' '+Hg+'" width="100%" style="display:block">';
 st2.forEach(function(s2){let d='';s2.nds.forEach(function(n,i){d+=(i?'L':'M')+px(D.nx[n]).toFixed(1)+' '+py(D.ny[n]).toFixed(1);});
  let wpx=(1+5.5*(1-(s2.W2-mn)/sp)).toFixed(1);
  sv+='<path d="'+d+'" fill="none" stroke="'+shCol(s2.shade)+'" stroke-width="'+wpx+'" stroke-linecap="round" opacity="0.9"><title>Street '+Math.round(s2.len)+'m · shade '+Math.round(s2.shade*100)+'% · ρ='+s2.W2.toFixed(2)+'</title></path>';});
 J.forEach(function(n){if(n===O||n===Dst)return;sv+='<circle cx="'+px(D.nx[n]).toFixed(1)+'" cy="'+py(D.ny[n]).toFixed(1)+'" r="2.2" fill="#555" opacity="0.85"/>';});
 [[O,'#0F6E56','O'],[Dst,'#c0392b','D']].forEach(function(a2){sv+='<circle cx="'+px(D.nx[a2[0]]).toFixed(1)+'" cy="'+py(D.ny[a2[0]]).toFixed(1)+'" r="7" fill="'+a2[1]+'"/><text x="'+px(D.nx[a2[0]]).toFixed(1)+'" y="'+(py(D.ny[a2[0]])+3.2).toFixed(1)+'" font-size="9" fill="#fff" text-anchor="middle" font-weight="600">'+a2[2]+'</text>';});
 sv+='</svg>';return sv;}
function topoSummary(ms){return {W:ms[0].W1,shade:ms[0].shade,len:ms[0].len,K:ms.length};}
window.topoSel=function(i){TOPO.sel=(TOPO.sel===i)?-1:i;topoRender();
 if(!map.getSource('rtopo')){map.addSource('rtopo',{type:'geojson',data:{type:'FeatureCollection',features:[]}});map.addLayer({id:'rtopo',type:'line',source:'rtopo',layout:{'line-cap':'round'},paint:{'line-color':'#8e44ad','line-width':4.5,'line-dasharray':[1.6,1.1],'line-opacity':0.95}});}
 let m=(TOPO.sel>=0&&TOPO.ms)?TOPO.ms[TOPO.sel]:null;
 map.getSource('rtopo').setData(m?{type:'Feature',geometry:{type:'MultiLineString',coordinates:m.r.coords},properties:{}}:{type:'FeatureCollection',features:[]});};
function topoRender(){let ms=TOPO.ms;if(!ms||!ms.length)return;let el=document.getElementById('topoBody');
 let scn=(SCN.arc&&SCN.lkw)?'All facilities':((!SCN.arc&&!SCN.lkw)?'Removed arcades+linkways':(!SCN.arc?'Removed arcades':'Removed linkways'));
 let h='<div class="sec" style="margin:2px 0 4px">Scenario: <b>'+scn+'</b> · detour cap '+DETOUR+'× · <span title="Detour ratio of the pure most-shaded path (lam=0) = upper bound of the feasible spectrum; raising the Detour limit beyond it no longer changes the graph">spectrum cap '+(TOPO.spec||1).toFixed(2)+'×</span> · feasible paths '+ms.length+' (tick / untick the Arcades & Covered linkways layers to compare)</div>';
 if(TOPO.base&&!(SCN.arc&&SCN.lkw)){let b=TOPO.base,c=topoSummary(ms);
  h+='<div class="card" style="background:#f7f4ef;font-size:11px;padding:6px 8px">vs all-facility baseline: best-path weight ω '+Math.round(b.W)+' → <b>'+Math.round(c.W)+'</b> ('+(c.W>b.W?'+':'')+Math.round(c.W-b.W)+') · shade '+Math.round(b.shade*100)+'% → <b>'+Math.round(c.shade*100)+'%</b> · feasible paths '+b.K+' → '+c.K+' routes</div>';}
 h+='<div class="sec" style="margin:4px 0 1px">Graph 1 · Path level: nodes = O/D, edges = feasible paths (non-crossing; wider = lower weight = better; path weight ω = Σℓ×((1−shade)+λ), λ=0.2, coolest = min ω)</div>'+g1svg(ms,TOPO.sel);
 h+='<div class="sec" style="margin:6px 0 1px">Graph 2 · Street level: nodes = O/D + road intersections, edges = streets (wider = lower resistance; street resistance ρ = (1−shade)+λ, λ=0.2)</div>'+g2svg(TOPO.stJ);
 h+='<div style="font-size:10px;color:#555;margin-top:3px">';
 ms.forEach(function(m,i){h+='<div style="padding:1px 2px;cursor:pointer;'+(TOPO.sel===i?'background:#eee9df;border-radius:4px;':'')+'" onclick="topoSel('+i+')"><b style="color:'+shCol(m.shade)+'">P'+(i+1)+'</b> '+Math.round(m.len)+'m · shade'+Math.round(m.shade*100)+'% · detour'+m.det.toFixed(2)+'× · <b>ω='+Math.round(m.W1)+'</b>'+(m.det<=1.0001?' <span style="color:#985316">(shortest)</span>':'')+'</div>';});
 h+='</div><div style="font-size:9px;color:#888;margin-top:3px">Candidates = λ sweep + iterative penalty diversification (≤8 representative feasible paths); resistance follows the paper (Fig4): street resistance ρ = (1−shade)+λ (λ='+PLAM+', set by the slider), path weight ω = Σℓ×ρ, coolest = min ω; shade coverage + detour cap only, no crowding/continuity; click an arc or row to highlight on the map (purple dashed).</div>';
 el.innerHTML=h;}
function topoBuild(quiet){if(O<0||Dst<0)return;
 if(!quiet)tip('Computing topology…');
 setTimeout(function(){let g=topoGen();if(!g){tip('The two points are not in the same connected area');return;}
  TOPO.ms=topoMet(g);TOPO.stJ=topoStreets(g);TOPO.sel=-1;TOPO.spec=g.spec;
  if(SCN.arc&&SCN.lkw){TOPO.base=topoSummary(TOPO.ms);}
  else{let sv={arc:SCN.arc,lkw:SCN.lkw};SCN.arc=true;SCN.lkw=true;let gb=topoGen();TOPO.base=gb?topoSummary(topoMet(gb)):null;SCN.arc=sv.arc;SCN.lkw=sv.lkw;}
  topoRender();if(!quiet)tip(0);},20);}
document.getElementById('bTopo').onclick=function(){let T2=document.getElementById('topo');
 if(T2.style.display!=='none'){T2.style.display='none';this.classList.remove('on');TOPO.sel=-1;if(map.getSource('rtopo'))map.getSource('rtopo').setData({type:'FeatureCollection',features:[]});return;}
 if(O<0||Dst<0){tip('Set origin & destination first (or use a demo) to compute a route, then open the topology graph');return;}
 T2.style.display='block';this.classList.add('on');topoBuild();};
document.getElementById('topoX').onclick=function(){document.getElementById('topo').style.display='none';document.getElementById('bTopo').classList.remove('on');TOPO.sel=-1;if(map.getSource('rtopo'))map.getSource('rtopo').setData({type:'FeatureCollection',features:[]});};
(function(){var P=document.getElementById('topo'),h=document.getElementById('topoHdr'),dx=0,dy=0,drag=false;
 h.addEventListener('mousedown',function(e){if(e.target.id==='topoX')return;drag=true;var r=P.getBoundingClientRect();dx=e.clientX-r.left;dy=e.clientY-r.top;e.preventDefault();});
 document.addEventListener('mousemove',function(e){if(!drag)return;var pr=P.parentElement.getBoundingClientRect();P.style.right='auto';P.style.left=Math.max(0,e.clientX-pr.left-dx)+'px';P.style.top=Math.max(0,e.clientY-pr.top-dy)+'px';});
 document.addEventListener('mouseup',function(){drag=false;});})();
function demoPair(){var dist,hd,hk;
 function up(i){while(i>0){var p=(i-1)>>1;if(hk[p]<=hk[i])break;var t=hk[p];hk[p]=hk[i];hk[i]=t;t=hd[p];hd[p]=hd[i];hd[i]=t;i=p;}}
 function dn(i){var n=hd.length;for(;;){var l=2*i+1,r=l+1,m=i;if(l<n&&hk[l]<hk[m])m=l;if(r<n&&hk[r]<hk[m])m=r;if(m===i)break;var t=hk[m];hk[m]=hk[i];hk[i]=t;t=hd[m];hd[m]=hd[i];hd[i]=t;i=m;}}
 for(var att=0;att<25;att++){var s=(Math.random()*NN)|0;dist=new Float64Array(NN).fill(1e18);dist[s]=0;hd=[s];hk=[0];var cand=[];
  while(hd.length){var d=hk[0],x=hd[0],L=hd.length-1;hd[0]=hd[L];hk[0]=hk[L];hd.pop();hk.pop();if(hd.length)dn(0);if(d>dist[x])continue;if(d>1000)break;if(d>=500)cand.push(x);for(var p=off[x];p<off[x+1];p++){var y=aN[p],ei=aE[p],n2=d+EL[ei];if(n2<dist[y]){dist[y]=n2;hd.push(y);hk.push(n2);up(hd.length-1);}}}
  if(cand.length)return [s,cand[(Math.random()*cand.length)|0]];}
 return null;}
document.getElementById('bDemo').onclick=()=>{var pr=demoPair();if(!pr){tip('No 500m–1km example found — click again');return;}O=pr[0];Dst=pr[1];let a=ll(D.nx[O],D.ny[O]),b=ll(D.nx[Dst],D.ny[Dst]);OA={node:O,clng:a[0],clat:a[1],flng:a[0],flat:a[1],acc:0};DA={node:Dst,clng:b[0],clat:b[1],flng:b[0],flat:b[1],acc:0};document.getElementById('oTxt').textContent='Origin: demo';document.getElementById('dTxt').textContent='Destination: demo';odUpd();FITRT=true;route();};
document.getElementById('bSwap').onclick=()=>{if(O<0||Dst<0)return;let t=O;O=Dst;Dst=t;let ta=OA;OA=DA;DA=ta;odUpd();document.getElementById('oTxt').textContent='Origin set';document.getElementById('dTxt').textContent='Destination set';route();};
let demoI={};
function snapPt(lng,lat){let mx=lng/180*Math.PI*Rm-OX,my=Rm*Math.log(Math.tan(Math.PI/4+lat/180*Math.PI/2))-OY;let se=snapEdge(mx,my);if(se)return {node:se.node,clng:lng,clat:lat,flng:se.flng,flat:se.flat,acc:se.acc};let n=nearest(mx,my);if(n<0)return null;let nl=ll(D.nx[n],D.ny[n]);return {node:n,clng:lng,clat:lat,flng:nl[0],flat:nl[1],acc:haversine([lng,lat],nl)};}
function setDemo(scene,nm){let arr=(D.demoOD||{})[scene];if(!arr||!arr.length){tip('No demo for this scenario');return;}let i=(demoI[scene]||0)%arr.length;demoI[scene]=i+1;let p=arr[i];let oa=snapPt(p[0],p[1]),da=snapPt(p[2],p[3]);if(!oa||!da)return;O=oa.node;OA=oa;Dst=da.node;DA=da;document.getElementById('oTxt').textContent='Origin: '+nm.split('→')[0]+' ('+(i+1)+'/'+arr.length+')';document.getElementById('dTxt').textContent='Dest: '+nm.split('→')[1];odUpd();FITRT=true;route();}
const DMN={hdb:'HDB',office:'Office',transit:'Transit',dining:'Dining',store:'Store'};  // 0923 demo dropdowns: origin type x destination type (25 combos x 5 pairs from _demo_scenarios_od25.json: <= 1 mile, Shortest and Coolest share <= 60% of the length)
function dmGo(){let o=document.getElementById('dmO').value,d=document.getElementById('dmD').value;if(!o||!d)return false;setDemo(o+'_'+d,DMN[o]+'→'+DMN[d]);return true;}
document.getElementById('dmO').onchange=dmGo;document.getElementById('dmD').onchange=dmGo;
document.getElementById('dmNext').onclick=()=>{if(!dmGo())tip('Choose an origin type and a destination type first');};
document.getElementById('bClear').addEventListener('click',()=>{document.getElementById('dmO').value='';document.getElementById('dmD').value='';});
function svList(){try{return JSON.parse(localStorage.getItem('svDemo')||'[]')}catch(e){return [];}}
let importedOD=[];
function poolList(){return svList().concat(((D.demoOD||{}).my_saved)||[]).concat(importedOD);}
function svUpd(){var n=document.getElementById('svN');if(n)n.textContent=poolList().length;}
document.getElementById('dmSave').onclick=()=>{if(O<0||Dst<0||!OA||!DA){tip('Click an origin & destination (or pick a demo) first');return;}var a=svList();a.push([+OA.clng.toFixed(6),+OA.clat.toFixed(6),+DA.clng.toFixed(6),+DA.clat.toFixed(6)]);localStorage.setItem('svDemo',JSON.stringify(a));svUpd();tip('Saved #'+a.length+' saved — replay via My saved, or Export to send me');};
let myI=0;
document.getElementById('dmMine').onclick=()=>{var arr=poolList();if(!arr.length){tip('Cycle pool empty — Save current or Import json first');return;}var i=myI%arr.length;myI=i+1;var p=arr[i];var oa=snapPt(p[0],p[1]),da=snapPt(p[2],p[3]);if(!oa||!da){tip('This point is not near the network');return;}O=oa.node;OA=oa;Dst=da.node;DA=da;document.getElementById('oTxt').textContent='Origin: cycle ('+(i+1)+'/'+arr.length+')';document.getElementById('dTxt').textContent='Dest: cycle';odUpd();FITRT=true;route();};
document.getElementById('dmExport').onclick=()=>{var a=svList();if(!a.length){tip('Saved list empty — nothing to export');return;}var blob=new Blob([JSON.stringify(a,null,1)],{type:'application/json'});var u=URL.createObjectURL(blob);var el=document.createElement('a');el.href=u;el.download='demo_saved.json';document.body.appendChild(el);el.click();el.remove();URL.revokeObjectURL(u);tip('Exported '+a.length+' → demo_saved.json (send it to me to merge)');};
document.getElementById('dmClear').onclick=()=>{var a=svList();if(!a.length){tip('Browser saved list is already empty');return;}if(confirm('Clear '+a.length+' saved? (built-in & imported unaffected)')){localStorage.removeItem('svDemo');myI=0;svUpd();tip('Browser saved list cleared');}};
document.getElementById('dmImport').onclick=()=>document.getElementById('dmFile').click();
document.getElementById('dmFile').onchange=(e)=>{var f=e.target.files[0];if(!f)return;var r=new FileReader();r.onload=()=>{try{var d=JSON.parse(r.result);var arr=Array.isArray(d)?d:((d&&typeof d==='object')?Object.keys(d).reduce(function(x,k){return x.concat(Array.isArray(d[k])?d[k]:[]);},[]):null);if(!arr){tip('Import failed: need OD array or scenario object json');return;}arr=arr.filter(function(p){return Array.isArray(p)&&p.length>=4&&typeof p[0]==='number'&&typeof p[3]==='number';});if(!arr.length){tip('Import failed: no valid OD');return;}importedOD=arr;myI=svList().length+((((D.demoOD||{}).my_saved)||[]).length);svUpd();tip('Imported '+arr.length+' (temporary, not saved)');document.getElementById('dmMine').click();}catch(ex){tip('JSON parse failed');}e.target.value='';};r.readAsText(f);};
svUpd();
function updLeg(){let l=document.getElementById('leg');var fb=document.getElementById('fkBox');if(fb)fb.style.display=(colorMode==='flow')?'inline-flex':'none';
 if(colorMode==='rho'){let _bar='';for(let b=0;b<8;b++)_bar+='<span style="width:15px;height:10px;display:inline-block;background:'+RHOC[b]+'"></span>';
  l.innerHTML='<b style="font-weight:500">Edge weight ωₑ=ℓ×ρ (λ='+PLAM+')</b><div style="display:flex;margin-top:3px">'+_bar+'</div>'
   +'<div style="display:flex;justify-content:space-between;width:120px;font-size:9px;color:#555;margin-top:1px"><span>0</span><span>1</span><span>3</span><span>8</span><span>16</span><span>34</span><span>71</span><span>146</span><span></span></div><div style="font-size:9px;color:#777;margin-top:2px">ωₑ = ℓ×ρ (m): yellow = low, dark purple = high</div>'
   +'<div style="font-size:9px;color:#777;margin-top:2px">Coolest = min ω=Σωₑ</div>';
  l.innerHTML+='<br><span class="sw" style="background:#0F9E75"></span>Coolest &nbsp;<span class="sw" style="background:#E0791E"></span>Shortest';return;}
 if(colorMode==='shade'){let _e=[0,13,25,38,50,63,75,88,100],_bar='',_tk='';for(let b=0;b<8;b++)_bar+='<span style="width:15px;height:10px;display:inline-block;background:'+SHC[b]+'"></span>';for(let _i=0;_i<_e.length;_i++)_tk+='<span>'+_e[_i]+(_i===_e.length-1?'%':'')+'</span>';l.innerHTML='<b style="font-weight:500">'+D.hours[HRI]+':00 path shade (blue=shaded, red=sun)</b><div style="display:flex;margin-top:3px">'+_bar+'</div><div style="display:flex;justify-content:space-between;width:120px;font-size:9px;color:#555;margin-top:1px">'+_tk+'</div>';}else if(colorMode==='flow')l.innerHTML='<b style="font-weight:500">'+(facMode==='orig'?'Pedestrian flow (original network)':flowKind==='short'?'Pedestrian flow (shortest routes, independent of τ / λ)':'Pedestrian flow')+'</b><br><span class="sw" style="background:#7a3d18"></span>high &nbsp;<span class="sw" style="background:#f4cf86"></span>low';else if(colorMode==='od'){let o=D.od,F=n=>Number(n).toLocaleString('en-US'),_tk='';[[0.1,'0.1'],[1,'1'],[10,'10'],[100,'100'],[1000,'1,000']].forEach(p=>{let t=(Math.log10(p[0])+1)/(Math.log10(3000)+1);_tk+='<span style="position:absolute;left:'+(t*100).toFixed(1)+'%;transform:translateX('+(t<0.01?'0':'-50%')+')">'+p[1]+'</span>';});
 let _w='';[[1,'1'],[30,'30'],[1000,'1,000']].forEach(p=>{let t=Math.log10(p[0])/Math.log10(3000);_w+='<span class="sw" style="width:22px;height:'+(0.4+3.2*t).toFixed(1)+'px;background:'+ODC[odBin(p[0])]+'"></span>'+p[1]+' &nbsp;';});
 l.innerHTML='<b style="font-weight:500">14:00 station→building OD flow (Huff-allocated persons)</b><div style="width:160px;height:10px;margin-top:3px;background:linear-gradient(90deg,'+ODG.join(',')+')"></div><div style="position:relative;width:160px;height:11px;font-size:9px;color:#555;margin-top:1px">'+_tk+'</div><div style="font-size:9px;color:#555;margin-top:2px">persons per pair (log colour scale) · line width: '+_w+'</div><div style="font-size:10px;margin-top:3px"><span class="sw2" style="background:#1A1A1A;border-radius:50%;width:9px;height:9px;border:1px solid #fff;box-shadow:0 0 0 1px #999"></span> MRT exit / bus stop (size = ridership) &nbsp;<span class="sw2" style="background:#B8B8B8;border-radius:50%;width:7px;height:7px;border:none"></span> Building centroids</div>';}
 else if(colorMode==='plain')l.innerHTML='<b style="font-weight:500">Network (plain)</b><br><span class="sw" style="background:#8c8c8c"></span>network line';else l.innerHTML='<b style="font-weight:500">Network hidden</b>';l.innerHTML+='<br><span class="sw" style="background:#0F9E75"></span>Coolest &nbsp;<span class="sw" style="background:#E0791E"></span>Shortest';if(colorMode!=='none'){if(facMode==='hi')l.innerHTML+='<br><span class="sw" style="background:#d6336c"></span>Arcade &nbsp;<span class="sw" style="background:#2b6cb0"></span>Linkway &nbsp;<span class="sw" style="background:#12a5b0"></span>Covered bridge &nbsp;<span class="sw" style="background:#e07b2a"></span>Inter-building corridor &nbsp;<span class="sw" style="background:#9b59b6"></span>Bridge link';else if(facMode==='hiM')l.innerHTML+='<br><span class="sw" style="background:#d6336c"></span>Artificial shading infrastructure';}}
;(function(){function foldPanel(id){var p=document.getElementById(id);if(!p)return;var btn=document.getElementById(id+'F');if(!btn)return;var folded=p.getAttribute('data-fold')==='1';var kids=Array.from(p.children);kids.forEach(function(c,i){if(i>0)c.style.display=folded?'':'none';});p.setAttribute('data-fold',folded?'0':'1');btn.textContent=folded?'▾':'▸';}['prof','pov','topo'].forEach(function(id){var b=document.getElementById(id+'F');if(b)b.onclick=function(e){e.stopPropagation();foldPanel(id);};});})();

;window.__swAppReady&&window.__swAppReady();
