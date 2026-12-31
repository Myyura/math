"""Check weighted sphere triangulations in seeds.jsonl; no external packages."""
from collections import Counter
from pathlib import Path
import json
import sys

def check(row):
    h,faces,removed,added=row
    n=len(h)
    assert 8<=n and 3<=min(h) and max(h)<=n-1 and sum(h)==6*n-12
    assert all(type(i) is int for i in h)
    # Each directed edge occurs once.  The link at each vertex is one cycle.
    link=[{} for _ in h]
    V=set(range(n))
    for a,b,c in faces:
        assert all(type(v) is int and v in V for v in (a,b,c))
        assert len({a,b,c})==3
        for i,j,k in ((a,b,c),(b,c,a),(c,a,b)):
            assert j not in link[i]
            link[i][j]=k
    for i,r in enumerate(link):
        assert len(r)>=3 and set(r)==set(r.values())
        node=next(iter(r))
        seen=set()
        while node not in seen:
            seen.add(node)
            assert i in link[node]
            node=r[node]
        assert seen==set(r)
    # Connected, with Euler characteristic 2.
    seen={0}
    for _ in range(n):
        seen.update({j for i in seen for j in link[i]})
    assert seen==V
    weights={(i,j):1 for i in V for j in link[i] if i<j}
    assert n-len(weights)+len(faces)==2
    for delta,edges in ((-1,removed),(1,added)):
        for i,j in edges:
            assert type(i) is type(j) is int
            weights[i,j]+=delta
            assert weights[i,j]>=0
    cost=sum(max(0,w-1) for w in weights.values())
    assert cost<=(n-4)//2-1
    degree=[0]*n
    for (i,j),w in weights.items():
        degree[i]+=w
        degree[j]+=w
    assert sorted(degree,reverse=True)==h
    return tuple(h)

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    targets=[check(json.loads(row)) for row in Path(__file__).with_name("seeds.jsonl").read_text().splitlines()]
    marks=[tuple(map(int,line.split())) for line in sys.stdin]
    assert len(targets)==len(set(targets))==27 and Counter(targets)==Counter(marks)
    print("Verified all 27 sphere certificates",sorted(Counter(map(len,targets)).items()))
