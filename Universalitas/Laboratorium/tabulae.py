"""Original technical plates from explicit QCAL mathematical models."""
import pathlib, itertools, numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
out=pathlib.Path(__file__).parent/'tabulae'; out.mkdir(exist_ok=True)
def save(fig,name):
 for ext in ('svg','png'): fig.savefig(out/f'{name}.{ext}',dpi=300,bbox_inches='tight')
 plt.close(fig)
pairs=list(itertools.combinations(range(6),2)); D=np.zeros((6,15),int)
for k,(i,j) in enumerate(pairs): D[i,k]=1; D[j,k]=-1
B=np.column_stack((D.T,np.eye(15,dtype=int))); G=B@B.T
assert np.array_equal(D@D.T,6*np.eye(6)-np.ones((6,6)))
assert np.array_equal((G-np.eye(15))@(G-7*np.eye(15)),np.zeros((15,15)))
fig,ax=plt.subplots(figsize=(11,6)); im=ax.imshow(B,cmap='RdBu',vmin=-1,vmax=1,aspect='auto'); ax.set(yticks=range(15),yticklabels=[f'0–{i+1}–{j+1}–0' for i,j in pairs],xticks=range(21),xticklabels=[f'0–{i+1}' for i in range(6)]+[f'{i+1}–{j+1}' for i,j in pairs],title='TABULA I · Incidencia orientada B (15 × 21)',xlabel='Aristas orientadas',ylabel='Ciclos fundamentales'); ax.tick_params(axis='x',labelrotation=90); fig.colorbar(im,ax=ax,ticks=[-1,0,1]); save(fig,'I_incidentia')
fig,ax=plt.subplots(figsize=(9,5)); eps=np.logspace(-12,-2,300); ax.loglog(eps,14*np.sqrt(eps),label='Pesos: δ ≤ 2√ε'); ax.loglog(eps,14*eps,label='Hipótesis w = cos θ'); ax.axvline(1e-6,ls='--',label='Referencia QCAL'); ax.set(xlabel='Defecto ε = 1 − Ψ',ylabel='Cota de norma operatorial',title='TABULA II · Sensibilidad de la matriz de Gram'); ax.grid(True,which='both',alpha=.2); ax.legend(); save(fig,'II_firmitas')
fig,ax=plt.subplots(figsize=(9,5)); n=np.logspace(0,4,300); ax.loglog(n,.02/np.sqrt(n),label='Ruido independiente'); ax.loglog(n,np.hypot(.02/np.sqrt(n),.005),label='Con incertidumbre común'); ax.axhline(.005,ls='--',label='Componente común'); ax.set(xlabel='Ensayos',ylabel='Incertidumbre estándar (Hz)',title='TABULA III · Presupuesto de incertidumbre (ejemplo)'); ax.grid(True,which='both',alpha=.2); ax.legend(); save(fig,'III_incertitudo')
fig,ax=plt.subplots(figsize=(8,6)); p=np.column_stack((np.sin(np.arange(7)*2*np.pi/7),np.cos(np.arange(7)*2*np.pi/7))); names=['Socculus','Resonantia','Lux','Torsio','Silentium','Memoria','Veritas'];
for i,j in itertools.combinations(range(7),2): ax.plot(p[[i,j],0],p[[i,j],1],alpha=.2)
ax.scatter(*p.T,s=140); 
for i,name in enumerate(names): ax.text(*(p[i]*1.18),name,ha='center',va='center')
ax.text(0,0,'M₇',ha='center',fontsize=20,bbox=dict(facecolor='white',edgecolor='gray')); ax.set(xlim=(-1.5,1.5),ylim=(-1.4,1.4),aspect='equal',title='TABULA IV · Arquitectura funcional (no constructiva)'); ax.axis('off'); save(fig,'IV_laboratorium')
