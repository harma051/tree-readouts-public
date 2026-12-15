"""Verify the order-21 pair and all collision classes, using exact integer arithmetic."""
from collections import defaultdict
from itertools import combinations
from pathlib import Path

def graph(n, edges):
    g=[[] for _ in range(n)]
    for a,b in edges:
        g[a].append(b)
        g[b].append(a)
    return g

def witness(swap):
    core=[(1,0),(1,2),(0,5),(2,3),(3,4),(5,6),(5,8),(6,7)]
    left=[(9,10),(10,11),(11,12),(9,13),(13,14),(14,15)]
    right=[(16,17),(16,18),(18,19),(18,20)]
    attach=[(1,16),(6,9)] if swap else [(1,9),(6,16)]
    return graph(21,core+left+right+attach)

def parse(n,bits):
    s=bin(bits)[2:]
    assert len(s)==2*n
    stack=[]
    edges=[]
    size=0
    for b in s:
        if b=='1':
            if stack:
                edges.append((stack[-1],size))
            stack.append(size)
            size+=1
        else:
            stack.pop()
    assert not stack and size==n and len(edges)==n-1
    return graph(n,edges)

def rooted(g,v,parent=-1):
    return tuple(sorted(rooted(g,w,v) for w in g[v] if w!=parent))

def canon(g):
    return min(rooted(g,v) for v in range(len(g)))

def product(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return c

def char(g,deleted=-1):
    # Coefficients of det(zI-A), lowest power first. Tree matchings give
    # det = z*product(D_child) - sum(E_child * product(other D)).
    def rec(v,p):
        d,e=[0,1],[1]
        for u in g[v]:
            if u==p: continue
            a,b=rec(u,v)
            t=product(e,b)
            d=product(d,a)
            for i,x in enumerate(t):
                d[i]-=x
            e=product(e,a)
        return d,e
    return tuple(rec(0,-1)[0] if deleted<0 else rec(deleted,-1)[1])

def degree_list(g,v):
    return tuple(sorted(len(g[w]) for w in g[v]))

def profiles(g):
    return [(char(g,v),degree_list(g,v)) for v in range(len(g))]

def starts(g):
    a=[1]*len(g)
    for _ in range(2*len(g)):
        yield sorted(a)
        a=[sum(a[w] for w in row) for row in g]

def main():
    a,b=witness(False),witness(True)
    assert canon(a)!=canon(b)
    assert char(a)==char(b) and profiles(a)==profiles(b)
    assert max(map(len,a))==max(map(len,b))==3
    print("21-vertex witness verified with identity correspondence")
    print("Coefficients (descending)",char(a)[::-1])
    print("First different starting-count multiset at length",
          next(k for k,(x,y) in enumerate(zip(starts(a),starts(b))) if x!=y))
    groups=defaultdict(set)
    for line in Path(__file__).with_name("candidates.txt").read_text().splitlines():
        n,h,u,v=map(int,line.split())
        groups[n,h].update([u,v])
    found=[]
    for (n,h),codes in sorted(groups.items()):
        for i,j in combinations(sorted(codes),2):
            g,f=parse(n,i),parse(n,j)
            assert canon(g)!=canon(f)
            x,y=profiles(g),profiles(f)
            deck=char(g)==char(f) and sorted(p[0] for p in x)==sorted(p[0] for p in y)
            joint=deck and sorted(x)==sorted(y)
            print(n,h,"spectra",deck,"joint",joint)
            if joint:
                assert max(map(len,g))==(3 if {canon(g),canon(f)}=={canon(a),canon(b)} else 4)
                print("maximum degree",max(map(len,g)))
                found.append({canon(g),canon(f)})
    assert len(found)==2 and {canon(a),canon(b)} in found
    print("Exactly two joint pairs in the census")

if __name__=="__main__":
    if not __debug__: raise SystemExit("Run with assertions enabled")
    main()
