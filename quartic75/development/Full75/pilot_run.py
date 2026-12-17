"""Run a bounded single-module Lean kernel check and report its time."""
import ctypes, sys, subprocess, os, time
from pathlib import Path
if os.name=="nt":
    kernel=ctypes.windll.kernel32
    kernel.SetErrorMode(kernel.GetErrorMode()|3)
name=sys.argv[1]
src=Path(name+'.lean')
stage=Path(name+'.test.olean')
assert src.is_file() and not stage.exists(), name
t=time.monotonic()
r=subprocess.run(['lean','-j1','-DwarningAsError=true','-M'+sys.argv[2],'-s65536', '-o',stage,src],stderr=subprocess.STDOUT,stdout=subprocess.PIPE)
sys.stdout.buffer.write(r.stdout[:1800])
print(name,'seconds',int(time.monotonic()-t),'exit',r.returncode)
r.check_returncode()
stage.replace(name+'.olean')
