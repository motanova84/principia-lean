"""Synthetic-only fixtures. Never submit the temporary mock records as physical observations."""
import tempfile, json, pathlib, hashlib, subprocess, sys, urllib.request, urllib.error, re, time
import numpy as np
import campaign
from metrology import calibrated_links
checks={}
ref=np.column_stack((np.ones(21),np.zeros(21))); a=np.zeros(21); a[6]=.2; z=np.column_stack((np.cos(a),np.sin(a))); r=np.column_stack((np.cos(a),-np.sin(a)))
checks['inverse_link_pass']=calibrated_links(z,ref,r,ref,.001)['status']=='CONDITIONAL_LINK_RECONSTRUCTION'
checks['noninverse_link_rejected']=calibrated_links(z,ref,z,ref,.001)['status']=='MODEL_INCOMPATIBLE'
p=json.loads(pathlib.Path('campaign.example.json').read_text()); p.update(fs=1024,samples=10240,controls=3,tolerance_hz=.1); campaign.validate(p)
lock={'protocol':p,'canonical_sha256':campaign.digest(p)}; rng=np.random.default_rng(42); t=np.arange(p['samples'])/p['fs']
with tempfile.TemporaryDirectory() as tmp:
    def make(i,cond):
        folder=pathlib.Path(tmp)/str(i); folder.mkdir(); x=rng.normal(0,.01,(len(t),1));
        if i==0: x[:,0]+=.2*np.sin(2*np.pi*p['target_hz']*t)
        np.save(folder/'samples.npy',x,allow_pickle=False)
        (folder/'report.json').write_text(json.dumps({'origin':'PHYSICAL_UNVERIFIED','condition_declared':cond,'overflow':False,'fs_nominal_hz':p['fs'],'driver_samplerate_hz':p['fs'],'clipped_samples_by_channel':[0]}))
        (folder/'SHA256SUMS').write_text(''.join(campaign.sha(folder/n)+'  '+n+'\n' for n in ('samples.npy','report.json')))
        return folder
    test=make(0,'passive'); controls=[make(i,'control') for i in range(1,4)]; out=campaign.evaluate(lock,test,controls)
    checks['raw_rank_and_small_N']=out['p_rank']==.25 and not out['threshold_pass'] and out['status']=='UNVERIFIED_DIAGNOSTIC'
    try: campaign.evaluate(lock,test,[controls[0]]*3)
    except ValueError: checks['duplicate_raw_rejected']=True
    else: checks['duplicate_raw_rejected']=False
    (controls[0]/'report.json').write_text('{}')
    try: campaign.evaluate(lock,test,controls)
    except ValueError: checks['tamper_rejected']=True
    else: checks['tamper_rejected']=False
assert all(checks.values()),checks
print(json.dumps({'origin':'SYNTHETIC_MOCK_FIXTURES','checks':checks,'passed':sum(checks.values()),'rank_example':out['p_rank'],'adjusted_example':out['p_adjusted']},indent=2))
