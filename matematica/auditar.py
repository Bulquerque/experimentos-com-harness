#!/usr/bin/env python3
"""Recompila todos os casos a partir de fontes; nunca confunde compilação com escopo."""
from __future__ import annotations
from pathlib import Path
import argparse,hashlib,json,os,re,shutil,subprocess,tempfile,time
D=Path(__file__).resolve().parent
EXPECTED_VERSION="4.12.0"
STANDARD={"propext","Classical.choice","Quot.sound"}
def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def main():
 p=argparse.ArgumentParser()
 p.add_argument('--lean',default=os.getenv('LEAN_BIN','lean'))
 p.add_argument('--mathlib-path',default=os.getenv('LEAN_MATHLIB_PATH',''),help='Caminhos absolutos das bibliotecas da Mathlib v4.12.0, separados por dois-pontos')
 p.add_argument('--out',type=Path,default=D/'recibos')
 p.add_argument('cases',nargs='*')
 args=p.parse_args()
 lean=shutil.which(args.lean)
 if not lean: raise SystemExit('Lean não localizado. Use --lean CAMINHO ou LEAN_BIN.')
 lean=str(Path(lean).resolve())
 ver=subprocess.check_output([lean,'--version'],text=True).strip()
 if 'version '+EXPECTED_VERSION+',' not in ver: raise SystemExit('Use Lean 4.12.0. Encontrado: '+ver)
 items=json.loads((D/'escopo.json').read_text())
 expected={m['caso'] for m in items}
 if not set(args.cases)<=expected:
  raise SystemExit('caso desconhecido: '+(', '.join(set(args.cases)-expected)))
 args.out.mkdir(exist_ok=True,parents=True)
 records={}
 for meta in items:
  name=meta['caso']
  if args.cases and name not in args.cases: continue
  origin=D/'casos'/name
  log=[]; started=time.monotonic()
  with tempfile.TemporaryDirectory(prefix='lean-audit-clean-') as t:
   w=Path(t)
   for f in origin.iterdir():
    if f.suffix in ('.lean','.py'):
     shutil.copyfile(f,w/f.name)
   env=os.environ.copy()
   if meta.get('mathlib',False):
    paths=[x for x in args.mathlib_path.split(os.pathsep) if x]
    if not paths or any(not Path(x).is_absolute() for x in paths):
     raise RuntimeError('Rose exige --mathlib-path com caminhos absolutos; veja dependencias/Mathlib.md')
    env['LEAN_PATH']=str(w)+os.pathsep+os.pathsep.join(paths)
   else:
    env['LEAN_PATH']=str(w)
   env['OPENBLAS_NUM_THREADS']='1'
   env['OMP_NUM_THREADS']='1'
   if name=='02_supertokens':
    ref=sha(w/'Triangle.lean')
    subprocess.run(['python3','generate_triangle.py'],cwd=w,env=env,check=True,timeout=60)
    assert sha(w/'Triangle.lean')==ref,'triângulo regenerado divergiu'
   def run(cmd):
    r=subprocess.run(cmd,cwd=w,env=env,check=False,timeout=180,capture_output=True,text=True)
    out=(r.stdout+r.stderr).replace(str(w),'[pasta limpa]')
    log.append(' '.join([Path(cmd[0]).name]+cmd[1:])+'\n'+out)
    if r.returncode:
     (args.out/(name+'.log')).write_text('\n'.join(log))
     raise RuntimeError(f"{name}: falha de compilação ({r.returncode})")
    return out
   for mod in meta['modulos']:
    run([lean,'-j','1','-t','0','-o',f'{mod}.olean',f'{mod}.lean'])
   # Consultas independentes sobre as declarações finais.
   q='import '+meta['modulo_alvo']+'\nset_option pp.universes true\n'
   q+='\n'.join('#check '+d+'\n#print axioms '+d for d in meta['declaracoes'])
   (w/'AuditScopeFresh.lean').write_text(q+'\n')
   out=run([lean,'-j','1','-t','0','AuditScopeFresh.lean'])
   closure={}
   for d in meta['declaracoes']:
    rx=re.search(r"'"+re.escape(d)+r"' depends on axioms: \[([^\]]*)\]",out)
    if rx:
     ax=[s.strip() for s in rx.group(1).split(',') if s.strip()]
    elif "'"+d+"' does not depend on any axioms" in out:
     ax=[]
    else: raise RuntimeError('Não há lista verificável de axiomas para '+d)
    if set(ax)-STANDARD: raise RuntimeError(f'{d}: premissas fora do padrão: {ax}')
    closure[d]=ax
   assert not re.search('sorryAx|ofReduceBool|ofReduceNat',out)
  (args.out/(name+'.log')).write_text(ver+'\n'+'\n'.join(log))
  records[name]=dict(estado='exit0',estado_de_escopo=meta['status'],lean=ver,
     axiomas=closure,tempo_s=round(time.monotonic()-started,3),
     assinatura={f.name:sha(f) for f in sorted(origin.glob('*.lean'))})
  print(name+' exit0 | '+meta['status'],flush=True)
 (args.out/'Auditoria.json').write_text(json.dumps(records,ensure_ascii=False,indent=2)+'\n')
if __name__=='__main__': main()
