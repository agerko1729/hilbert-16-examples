"""Check the unedited journal package. No external dependencies."""
import sys
import hashlib
from pathlib import Path

root=Path(__file__).resolve().parent
checked=set()
for line in (root/'SHA256SUMS.txt').read_text('utf-8').splitlines():
    expected,name=line.split('  ',1)
    p=(root/name).resolve()
    if root not in p.parents or name in checked:
        sys.exit('Invalid entry: '+name)
    with p.open('rb') as f:
        h=hashlib.sha256()
        for b in iter(lambda:f.read(1<<20),b''):
            h.update(b)
    if h.hexdigest()!=expected:
        sys.exit('Does not match: '+name)
    checked.add(name)
if not checked:
    sys.exit('Empty manifest')
print(len(checked),'files matched. This verifies package integrity only.')
