"""Local-only acquisition console. Run python console.py then open printed URL."""
from http.server import HTTPServer, BaseHTTPRequestHandler
from pathlib import Path
import json, secrets, subprocess, sys, re, datetime, hashlib
from urllib.parse import urlsplit
from metrology import holonomy, allan, budget, calibrated_links
ROOT=Path(__file__).resolve().parent
TOKEN=secrets.token_urlsafe(32)
PORT=8765
HOST=f'127.0.0.1:{PORT}'
class Handler(BaseHTTPRequestHandler):
    def reply(self,status,data,mime='application/json'):
        if not isinstance(data,bytes): data=json.dumps(data,allow_nan=False).encode()
        self.send_response(status); self.send_header('Content-Type',mime); self.send_header('Content-Length',str(len(data))); self.send_header('Cache-Control','no-store'); self.send_header('X-Content-Type-Options','nosniff'); self.end_headers(); self.wfile.write(data)
    def do_GET(self):
        if self.headers.get('Host')!=HOST: return self.reply(403,{'error':'host'})
        p=urlsplit(self.path).path
        if p=='/': return self.reply(200,(ROOT/'console.html').read_text().replace('__TOKEN__',TOKEN).encode(),'text/html; charset=utf-8')
        if p=='/legacy': return self.reply(200,(ROOT/'Laboratorium_QCAL.html').read_bytes(),'text/html; charset=utf-8')
        if p=='/devices':
            try:
                import sounddevice as sd
                return self.reply(200,{'devices':[{'id':i,'name':d['name'],'inputs':d['max_input_channels'],'default_fs':d['default_samplerate']} for i,d in enumerate(sd.query_devices()) if d['max_input_channels']>0]})
            except Exception as e: return self.reply(503,{'error':str(e)})
        return self.reply(404,{'error':'not found'})
    def do_POST(self):
        if self.headers.get('Host')!=HOST or self.headers.get('Origin')!='http://'+HOST or self.headers.get('X-QCAL-Token')!=TOKEN: return self.reply(403,{'error':'local session required'})
        try:
            length=int(self.headers.get('Content-Length','0'))
            if not 0<length<=2_000_000: raise ValueError('request size')
            d=json.loads(self.rfile.read(length)); p=urlsplit(self.path).path
            if p=='/holonomy': r=holonomy(d['phases'])
            elif p=='/links': r=calibrated_links(d['forward'],d['reference'],d['reverse'],d['reverse_reference'],float(d['reciprocity_tol_rad']))
            elif p=='/allan': r=allan(d['y'],float(d['dt']))
            elif p=='/budget': r=budget(float(d['f']),float(d['c']),d['terms'],d.get('cov'),float(d.get('k',2)))
            elif p=='/record':
                device=int(d['device']); ch=int(d['channels']); fs=int(d['fs']); sec=float(d['seconds']); cond=d['condition']; name=d['name']
                if not re.fullmatch(r'[A-Za-z0-9_-]{1,64}',name) or device<0 or not 1<=ch<=7 or not 1000<=fs<=192000 or not 1<=sec<=600 or sec*fs*ch>20_000_000 or cond not in ('passive','control','injection'): raise ValueError('configuration invalid; 20M sample limit')
                out=ROOT/'runs'/name; out.parent.mkdir(exist_ok=True)
                if out.exists(): raise ValueError('run already exists')
                cmd=[sys.executable,str(ROOT/'acquire.py'),'record','--device',str(device),'--channels',str(ch),'--fs',str(fs),'--seconds',str(sec),'--condition',cond,'--out',str(out)]
                proc=subprocess.run(cmd,cwd=ROOT,capture_output=True,text=True,timeout=sec+180)
                if proc.returncode: raise RuntimeError(proc.stderr[-3000:])
                r={'path':str(out),'report':json.loads((out/'report.json').read_text())}
            else: return self.reply(404,{'error':'not found'})
            if p!='/record':
                folder=ROOT/'runs'; folder.mkdir(exist_ok=True); name=p[1:]+'-'+secrets.token_hex(8)+'.json'; record={'created_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'input':d,'result':r,'origin':'UNVERIFIED_INPUT'}
                with (folder/name).open('x') as f: json.dump(record,f,indent=2,allow_nan=False)
                raw=(folder/name).read_bytes(); digest=hashlib.sha256(raw).hexdigest()
                with (folder/(name+'.sha256')).open('x') as f: f.write(digest+'  '+name+'\n')
                r={'path':str(folder/name),'sha256':digest,'record':record}
            self.reply(200,r)
        except Exception as e: self.reply(400,{'error':str(e)})
if __name__=='__main__':
    print('http://'+HOST,flush=True); HTTPServer(('127.0.0.1',PORT),Handler).serve_forever()
