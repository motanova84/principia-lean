import json, numpy as np
from metrology import B, EDGES, holonomy, allan, budget
rng=np.random.default_rng(1417)
checks={}
G=B@B.T
checks['gram_polynomial']=bool(np.array_equal((G-np.eye(15,dtype=int))@(G-7*np.eye(15,dtype=int)),np.zeros((15,15),int)))
a=rng.normal(size=7); e=np.array([a[j]-a[i] for i,j in EDGES]); h=holonomy(e)
checks['node_phase_closure']=max(abs(np.array(h['phase_rad'])))<1e-12
p=np.zeros(21); p[EDGES.index((1,2))]=.2; h=holonomy(p)
checks['independent_link_defect']=abs(h['phase_rad'][0]-.2)<1e-12 and sum(abs(np.array(h['phase_rad']))>1e-12)==1
checks['allan_constant']=all(x['adev']<1e-12 for x in allan(np.ones(32)*.001,1))
checks['allan_alternating']=abs(allan([1,-1]*8,1,[1])[0]['adev']-np.sqrt(2))<1e-12
checks['uncertainty']=abs(budget(100,0,[.1,.001,0,0])['standard_uncertainty_hz']-np.sqrt(.02))<1e-12
try: budget(100,0,[1,1,1,1],np.ones((4,4))*2-np.eye(4))
except ValueError: checks['reject_non_psd']=True
else: checks['reject_non_psd']=False
checks={k:bool(v) for k,v in checks.items()}
assert all(checks.values()),checks
print(json.dumps({'origin':'SYNTHETIC','checks':checks,'passed':sum(checks.values()),'link_example':h,'allan_example':allan(rng.normal(0,1e-6,4096),1),'budget_example':budget(141.7001,0,[.001,1e-6,.001,.0001])},indent=2))
