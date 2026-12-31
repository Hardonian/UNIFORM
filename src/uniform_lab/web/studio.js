// Drawing uses pixels. Exact policy values arrive as rational strings from the server.
(() => {
  const $ = id => document.getElementById(id);
  const color = 'var(--cyan-primary)';
  const num = s => {const [n,d=1] = String(s).split('/'); return Number(n)/Number(d)};
  function svg(parent,tag,attrs,content='') {
    const el=document.createElementNS('http://www.w3.org/2000/svg',tag);
    for(const [k,v] of Object.entries(attrs)) el.setAttribute(k,v);
    el.textContent=content; parent.append(el); return el;
  }
  const label=(el,x,y,text)=>svg(el,'text',{x,y,fill:'currentColor','text-anchor':'middle'},text);
  const line=(el,x1,y1,x2,y2,style={})=>svg(el,'line',{x1,y1,x2,y2,stroke:color,'stroke-width':2,...style});
  const post=(name,data)=>fetch('/api/studio/'+name,{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify(data)});
  const grids=[
    [['2','0','1/4'],['1','1','0'],['0','2','1'],['-1','1','1/2']],
    [['-1','3','1/2'],['0','1','1'],['2','1','0'],['3','0','1/4']]
  ];
  const actions=[0,0], graph=$('policy-graph');
  let positions,drag=null,points=[],revision=0;
  const policy=()=>actions.map((a,s)=>grids[s][a]);
  function drawGraph(){
    graph.replaceChildren();
    const [[x,y],[u,v]]=positions;
    const theta=Math.atan2(v-y,u-x);
    const c=Math.cos(theta),s=Math.sin(theta);
    for(const i of [0,1]){
      const side=i?-1:1;
      const [a,b]=positions[i], [h,k]=positions[1-i];
      const xx=h-side*(30*c+7*s), yy=k-side*(30*s-7*c);
      line(graph,a-side*7*s,b+side*7*c,xx,yy);
      for(const sign of [-1,1])line(graph,xx,yy,xx-side*10*c+sign*5*s,yy-side*10*s-sign*5*c);
      label(graph,(a+h)/2,(b+k)/2+side*23,(i?'B → A   ':'A → B   ')+policy()[i][2]);
    }
    positions.forEach(([x,y],i)=>{
      const node=svg(graph,'circle',{cx:x,cy:y,r:27,fill:'var(--bg-surface-elevated)',stroke:color,'stroke-width':2});
      label(graph,x,y+5,i?'B':'A').setAttribute('pointer-events','none');
      node.onpointerdown=e=>{drag=i;graph.setPointerCapture(e.pointerId)};
    });
  }
  graph.onpointermove=e=>{
    if(drag===null)return;
    const p=new DOMPoint(e.clientX,e.clientY).matrixTransform(graph.getScreenCTM().inverse());
    positions[drag]=[Math.min(drag?388:130,Math.max(drag?290:32,p.x)),Math.min(116,Math.max(34,p.y))];drawGraph();
  };
  graph.onlostpointercapture=()=>{drag=null};
  $('layout-reset').onclick=()=>{positions=[[68,75],[352,75]];drawGraph()};
  $('layout-reset').click();
  function changed(){
    revision++;points=[];drawGraph();$('curve-plot').replaceChildren();
    $('plot-value').textContent='';$('job-progress').value=0;
    $('job-output').textContent='Policy changed · evaluate to refresh';
  }
  function edit(){
    const state=$('state-edit').selectedIndex, body=$('policy-table').tBodies[0];
    body.replaceChildren();
    for(let i=0;i<2;i++){
      const row=body.insertRow(), name=i?'Down':'Up';
      const th=document.createElement('th');th.textContent=name;row.append(th);
      for(let j=0;j<2;j++){
        const a=2*i+j,cell=row.insertCell(),prefix=name+(j?' right ':' left ');
        const radio=document.createElement('input');radio.type='radio';radio.name='action';
        radio.checked=a===actions[state];radio.setAttribute('aria-label',prefix+'policy');
        radio.onchange=()=>{actions[state]=a;changed()};cell.append(radio);
        grids[state][a].forEach((v,k)=>{
          const input=document.createElement('input');input.type='text';input.value=v;input.maxLength=64;
          input.setAttribute('aria-label',prefix+['P1','P2','switch'][k]);
          input.oninput=()=>{grids[state][a][k]=input.value;changed()};cell.append(input);
        });
      }
    }
  }
  $('state-edit').onchange=edit;edit();
  function chart(el,series,selected,height,base){
    el.replaceChildren();
    const lo=Math.min(...series,base),hi=Math.max(...series,base);
    const x=i=>68+327*i/(series.length-1),y=v=>height-35-(height-60)*(v-lo)/(hi-lo||1);
    for(const v of new Set([lo,hi])){
      line(el,66,y(v),400,y(v),{stroke:'currentColor',opacity:.25});
      label(el,31,y(v)+4,v.toFixed(2));
    }
    label(el,70,height-8,'0');label(el,396,height-8,'1');
    line(el,68,y(base),395,y(base),{stroke:'currentColor','stroke-dasharray':'4 5'});
    svg(el,'polyline',{points:series.map((v,i)=>x(i)+','+y(v)).join(' '),fill:'none',stroke:color,'stroke-width':3});
    svg(el,'circle',{cx:x(selected),cy:y(series[selected]),r:6,fill:'currentColor'});
  }
  function plot(){
    if(points.length!==41)return;
    const p=$('plot-player').selectedIndex,s=$('plot-state').selectedIndex,i=+$('plot-step').value;
    const values=points.map(d=>d.values[p][s]);
    chart($('curve-plot'),values.map(num),i,260,num(values[0]));
    $('plot-value').textContent='λ = '+points[i].lambda+'   ·   vλ = '+values[i]+'   ·   v₀ = '+values[0];
  }
  for(const id of ['plot-state','plot-player','plot-step'])$(id).oninput=plot;
  $('solve-curve').onclick=async()=>{
    changed();const job=revision;
    const output=$('job-output');output.textContent='Solving…';
    try{
      const response=await post('curve',{policy:policy()});
      if(!response.ok)throw Error((await response.json()).error);
      const reader=response.body.pipeThrough(new TextDecoderStream()).getReader();
      let buffer='';
      while(true){
        const {value,done}=await reader.read();
        if(job!==revision){await reader.cancel();return}
        if(done)break;
        buffer+=value;
        const chunks=buffer.split('\n\n');buffer=chunks.pop();
        for(const event of chunks){
          points.push(JSON.parse(event.slice(6)));
          $('job-progress').value=points.length;
          output.textContent=points.length+' / 41 exact points';
        }
      }
      if(points.length!==41)throw Error('Incomplete stream');
      plot();
    }catch(err){if(job===revision)output.textContent=err.message}
  };
  let data,requestId=0;
  function geometry(){
    if(!data)return;
    const el=$('geometry-plot'),out=$('geometry-text');el.replaceChildren();
    const three=$('geometry-mode').selectedIndex===1;
    $('geometry-angle').disabled=!three;
    if(!three){
      let leaves=0;
      function draw(t){
        if(t.children){t.children.forEach(draw);return}
        leaves++;
        const [[a,b],[c,d]]=t.box.map(r=>r.map(num));
        svg(el,'rect',{x:100+218*a,y:229-218*d,width:218*(b-a),height:218*(d-c),
          fill:t.status==='UNSAT'?color:'currentColor','fill-opacity':.32,stroke:'currentColor'});
      }
      draw(data.tree);
      line(el,100,11,318,229);
      out.textContent='x + y = 1, xy = '+data.level+'/20 · '+leaves+' leaves · '+data.tree.status+' · blue = excluded';
    }else{
      const t=+$('geometry-angle').value*Math.PI/180;
      const pos=data.section.map(row=>{
        const [x,y,z]=row.map(num);
        return [210+190*(x*Math.cos(t)-y*Math.sin(t)),140+75*(x*Math.sin(t)+y*Math.cos(t))-185*z];
      });
      pos.forEach(([x,y],i)=>{for(const [u,v] of pos.slice(0,i))line(el,x,y,u,v)});
      pos.forEach(([x,y],i)=>{svg(el,'circle',{cx:x,cy:y,r:5,fill:color});label(el,x,y-9,i+1)});
      out.textContent='APS · x₁ = 0, quit = (−1, '+data.level+'/10, 0, 0) · '+data.section.map((v,i)=>(i+1)+': ('+v.join(', ')+')').join('  ');
    }
  }
  $('geometry-k').oninput=async()=>{
    const id=++requestId,level=+$('geometry-k').value;
    try{
      const res=await post('geometry',{level});const next=await res.json();
      if(!res.ok)throw Error(next.error);
      if(id===requestId){data={...next,level};geometry()}
    }catch(err){$('geometry-text').textContent=err.message}
  };
  $('geometry-mode').onchange=$('geometry-angle').oninput=geometry;
  $('nav-btn-studio').addEventListener('click',()=>{if(!data)$('geometry-k').oninput()});
  // Exact numerator and denominator pairs on the grid t = i/20.
  const examples=[
    ['Fearon','Peace ceiling 3/10 + 7λ/10 versus war payoff 7/10. The gap changes sign at λ = 4/7.',i=>[60+7*i,200],.7],
    ['Schelling','Escalation risk q. Deterrence margin q − 1/9, with an upper credibility bound of 1/4.',i=>[9*i-20,180],0],
    ['Blotto','Mix (2,1,0) with (0,2,1) against (1,0,2). Each front won scores +1 and each loss −1.',i=>[2*i-20,20],0],
    ['Rubinstein','Outside option w = 1/3. First mover gets 1 − max(δ/(1+δ), w).',i=>i<=10?[2,3]:[20,20+i],2/3],
    ['NATO Alliance','Reputation R minus intervention cost 1/2. A nonnegative margin makes intervention credible.',i=>[i-10,20],0],
    ['Tariff War','Cooperative value with false alarm rate 1/10. Grim trigger deters through λ = 3/5.',i=>[20+49*i,20+9*i],1],
    ['Solan–Vieille','Players 1 and 2 quit independently with probability q. Others continue. Player 1 gets 1, 4 or 1 conditional on exit.',i=>[100-4*i,40-i],1],
    ['Minmax gap','Against independent opponents each choosing true with probability t, best response earns 1 − min(t², (1−t)²). Compare private 1/2 with public minimum 3/4.',i=>[400-Math.min(i,20-i)**2,400],.5]
  ];
  const select=$('gallery-choice');
  examples.forEach(([name])=>select.add(new Option(name)));
  function gallery(){
    const [,desc,f,base]=examples[select.selectedIndex],i=+$('gallery-param').value,[n,d]=f(i);
    const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),g=gcd(n,d);
    $('gallery-caption').textContent=desc;
    chart($('gallery-plot'),Array.from({length:21},(_,k)=>{const [a,b]=f(k);return a/b}),i,200,base);
    $('gallery-answer').textContent='Parameter '+i+'/20   ·   result '+n/g+'/'+d/g;
  }
  select.onchange=$('gallery-param').oninput=gallery;gallery();
})();
