from pathlib import Path
import sys
import subprocess
sys.path.insert(0,str(Path(__file__).resolve().parent))
from package import S, A, TMP, TemporaryDirectory,zipfile,sha,check_names
if __name__=='__main__':
    a=S/'verification.zip'
    h=sha(a.read_bytes())
    with TemporaryDirectory(prefix='count-',dir=TMP) as folder:
        with zipfile.ZipFile(a) as z:
            check_names(z.namelist())
            z.extractall(folder)
        log=A/'verification-run.txt'
        cmd=[sys.executable,'-I','-B','-X','utf8','check_all.py','--parallel']
        with log.open('wb') as f:
            f.write((h+'  verification.zip\n'+
              'Fresh extraction. Ran python -I -B check_all.py --parallel in companion/anc.\n\n').encode())
            f.flush()
            p=subprocess.run(cmd,cwd=Path(folder)/'companion/anc',stdout=f,stderr=subprocess.STDOUT)
        text=log.read_text(encoding='utf-8')
        if p.returncode: print(text[-2000:])
        p.check_returncode()
        assert text.rstrip().endswith('14 full commands passed')
        assert text.count('32 numerical inputs match the manifest')==2
        assert '75 hyperbolic brackets' in text
        assert sha(a.read_bytes())==h
    print('All 14 commands passed from the combined archive.')
