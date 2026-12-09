import json, pathlib
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
p=pathlib.Path(__file__).parent; r=json.loads((p/'results.synthetic.json').read_text()); out=p/'tabulae'; out.mkdir(exist_ok=True)
def save(fig,n):
    for ext in ('svg','png'): fig.savefig(out/(n+'.'+ext),dpi=300,bbox_inches='tight')
    plt.close(fig)
fig,ax=plt.subplots(figsize=(8,4)); a=r['allan_example']; ax.loglog([v['tau_s'] for v in a],[v['adev'] for v in a],marker='o',ms=3); ax.set(xlabel='Tiempo de promedio τ (s)',ylabel='Desviación de Allan (fraccional)',title='TEMPUS · Ruido sintético (sin calibración física)'); ax.grid(True,which='both',alpha=.3); save(fig,'V_allan')
fig,ax=plt.subplots(figsize=(8,4)); h=r['link_example']; ax.bar(range(1,16),h['phase_rad']); ax.set(xticks=range(1,16),xlabel='Ciclo fundamental',ylabel='Fase (rad)',title='RELATIO · Defecto sintético de una cuerda'); save(fig,'VI_holonomy')
