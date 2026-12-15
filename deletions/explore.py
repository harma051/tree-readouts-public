"""Build the self-contained witness explorer from the exact integer checks."""
from check import witness, profiles, char
from pathlib import Path
import json

def data():
    graphs = [witness(i) for i in (False, True)]
    a, b = graphs
    assert profiles(a) == profiles(b) and char(a) == char(b)
    walks = []
    for graph in graphs:
        row = [1]*len(graph)
        for _ in range(5):
            row = [sum(row[w] for w in neighbors) for neighbors in graph]
        walks.append(row)
    return dict(graphs=graphs, profiles=profiles(a), full=char(a), walks=walks)

html = """<!doctype html>
<html lang="en"><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>The 21-vertex pair</title>
<style>
body{max-width:1100px;margin:4vh auto;padding:0 18px;font:16px/1.5 system-ui;color:#173044;background:#f7f7f2}
h1,h2{font-family:Georgia,serif;line-height:1.12;margin:.4em 0}h1{font-size:clamp(30px,4vw,48px)}
aside{letter-spacing:.14em;font-size:12px;font-weight:bold;color:#03675e}
main{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:18px}
section{background:white;border:1px solid #cbd6d2;border-radius:10px;padding:12px}
svg{width:100%;display:block}line{stroke:#50697d;stroke-width:3.2}line.link{stroke:#bf4b1a;stroke-width:5}
circle{fill:white;stroke:#365064;stroke-width:2}text{font:600 15px system-ui;text-anchor:middle;dominant-baseline:central;fill:#173044}
g{cursor:pointer}g.on circle{fill:#00675c;stroke:#00675c}g.on text{fill:white}
g.near circle{fill:#aeede5}g:hover circle,g:focus circle{stroke:#be4c1b;stroke-width:4}
select{font-size:16px;padding:4px 9px}h2{font-size:22px}.formula{font-family:Georgia,serif;font-size:19px;overflow-wrap:anywhere}footer{margin:20px 0;font-size:14px}
@media(max-width:690px){main{grid-template-columns:1fr}body{margin:12px auto}}
</style>
<aside>SPECTRAL GRAPH THEORY &nbsp; / &nbsp; ORDER 21</aside>
<h1>Two trees, the same deletion spectra</h1>
<p>Choose a vertex in either tree. Its match has the same number and degrees of neighbors and the same characteristic polynomial after deletion. The two orange edges are the only change. The small branches move with their labels.</p>
<p><label>Selected vertex <select id="choice"></select></label> &nbsp; <span id="degree"></span></p>
<main><section><h2>Tree G</h2><svg viewBox="0 0 500 333" id="g0"></svg><div id="d0"></div></section>
<section><h2>Tree H</h2><svg viewBox="0 0 500 333" id="g1"></svg><div id="d1"></div></section></main>
<section style="margin-top:16px"><b id="title"></b><div id="poly" class="formula"></div>
<p>Both original trees</p><div class="formula" id="full"></div></section>
<p><strong>Why they are different.</strong> Tree G has a vertex with 36 length-five walks starting there. Tree H has none. No relabeling can fix that discrepancy. The 47-vertex example in the research note also hides every starting-walk count.</p>
<footer>Teal marks the selected vertex. Pale green marks its neighbors. Computed by exact polynomial arithmetic in check.py. No network access needed.</footer>
<script>
const D=DATA;
const el=id=>document.getElementById(id);
function polynomial(a){
 let t='';
 for(let i=a.length-1;i>=0;i--)if(a[i]){
 const v=Math.abs(a[i]);t+=(a[i]<0?' − ':t?' + ':'')+((v==1&&i)?'':v)+(i?'z':'')+(i>1?'<sup>'+i+'</sup>':'');
 }return t;
}
for(let v=0;v<21;v++)el('choice').add(new Option(v,v));
el('full').innerHTML=polynomial(D.full);
function draw(s){
 const svg=el('g'+s),g=D.graphs[s],ns='http://www.w3.org/2000/svg';
 const pos=[[212,232],[133,232],[95,265],[60,289],[24,312],[288,232],[366,232],[422,277],[288,299]];
 function branch(c,kind){
 if(kind===0)pos.push([c,171],[c-39,125],[c-72,81],[c-98,35],[c+39,125],[c+72,81],[c+98,35]);
 else pos.push([c,171],[c-42,120],[c+39,120],[c+2,62],[c+83,62]);
 }
 branch(s?366:133,0);branch(s?133:366,1);
 function make(tag,atts,parent=svg){let node=document.createElementNS(ns,tag);for(let key in atts)node.setAttribute(key,atts[key]);parent.append(node);return node;}
 g.forEach((row,i)=>row.forEach(j=>{if(i<j)make('line',{x1:pos[i][0],y1:pos[i][1],x2:pos[j][0],y2:pos[j][1],class:i<9&&j>=9?'link':''})}));
 pos.forEach(([x,y],i)=>{
 let node=make('g',{transform:'translate('+x+' '+y+')',role:'button',tabindex:0,'aria-label':'Select vertex '+i});
 make('circle',{r:17},node); make('text',{y:-1},node).textContent=i;
 node.onclick=()=>select(i);
 node.onkeydown=e=>{if(e.key==='Enter'||e.key===' '){e.preventDefault();select(i)}};
 });
}
function select(i){
 el('choice').value=i;
 let [p,d]=D.profiles[i];
 el('degree').textContent='Neighbor degrees  ['+d.join(', ')+'] in both trees';
 el('title').textContent='Both trees after deleting vertex '+i;
 el('poly').innerHTML=polynomial(p);
 for(let s=0;s<2;s++){
 const row=D.graphs[s][i];
 el('g'+s).querySelectorAll('g').forEach((node,j)=>node.setAttribute('class',j===i?'on':row.includes(j)?'near':''));
 el('d'+s).textContent='Neighbors  ['+row.join(', ')+']  ·  '+D.walks[s][i]+' walks of length 5';
 }
}
draw(0);draw(1);select(D.walks[0].indexOf(36));
el('choice').onchange=e=>select(+e.target.value);
</script></html>"""
if __name__=="__main__":
    Path(__file__).with_name("example.html").write_text(
        html.replace("DATA",json.dumps(data())),encoding="utf-8")
