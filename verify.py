"""Build and replay the family theorems in isolation with Lean and Std."""
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import subprocess as sp
import os
import shutil
import json

ROOT=Path(__file__).resolve().parent
FILES='Path Low Cuts Ruler Gates Logic Linear Compile Deadline Outcome Family Height Universal Sum Tail Readback Target Pairing Blocks Together Difference Full'.split()
TOOLCHAIN='leanprover/lean4:v4.35.0'

def verify():
    checks = json.loads((ROOT/'comparator.json').read_text())['theorem_names']
    if not __debug__:
        raise RuntimeError('run without -O')
    with TemporaryDirectory(prefix='family-') as folder:
        env=dict(os.environ,LEAN_PATH=folder,LEAN_NUM_THREADS='3')
        env.pop('LEAN_SRC_PATH',None)
        def run(exe,*args):
            cmd=['elan','run',TOOLCHAIN,exe,*args]
            v=sp.run(cmd,cwd=folder,env=env,capture_output=True,encoding='utf-8')
            text=(v.stdout+v.stderr).strip()
            if text:
                print(text,flush=True)
            v.check_returncode()
            if 'Audit.lean' in args:
                for t in checks:
                    assert ("'"+t+"' depends on axioms: [") in text
            assert not any(x in text for x in ['sorryAx','Lean.ofReduceBool','Lean.trustCompiler','warning:'])
        run('lean','--version')
        modules=FILES+['Solution','Audit']
        for name in modules:
            f=(ROOT/'lean' if name in FILES else ROOT)/(name+'.lean')
            print(name,sha256(f.read_bytes()).hexdigest(),flush=True)
            shutil.copyfile(f,Path(folder)/f.name)
            run('lean','-R','.', '-o',name+'.olean',f.name)
        for name in modules:
            run('leanchecker','--verbose',name)
        print('PASS',len(modules),'fresh compiles and kernel replays')

if __name__=='__main__':
    verify()
