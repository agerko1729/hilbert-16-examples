"""Read candidate.json.gz and combine both univariate polynomials exactly."""
import argparse
import gzip
import json


def read(path):
    with gzip.open(path, 'rt') as f:
        return json.load(f)


def polynomials(data):
    """Return T.score and k.V in ascending w powers, units 2^-bits."""
    vec = data['models']
    F = [rows for key,rows in vec.items() if key.startswith('F')]
    score = [2*sum(sum(rows[i][1::2]) for rows in F if len(rows)>i)
             for i in range(max(map(len,F)))]
    V = [sum(v) for v in vec['V']]
    return score,V


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('input',default='candidate.json.gz',nargs='?')
    a=p.parse_args()
    d=read(a.input)
    score,V=polynomials(d)
    print(json.dumps(dict(bits=d["bits"],score=score,V=V)))


if __name__=='__main__':
    main()
