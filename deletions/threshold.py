"""Independent finite checks for the marked-vertex / deletion threshold theorem.
Python 3.10+, standard library only. Use --edges q to export the two trees.
"""
from functools import cache
from itertools import combinations, product
import sys

BASE = [(0,1),(1,2),(2,3),(0,4),(4,5),(4,6),(6,7),(7,8),(8,9),(8,10)]
M = [
 [0,0,0,0,0,0,0,7,0,0,0],
 [0,2,-1,2,-2,-3,4,0,3,1,1],
 [0,-1,4,-1,1,-2,-2,0,2,3,3],
 [0,2,-1,2,-2,4,-3,0,3,1,1],
 [0,-2,1,-2,2,3,3,0,4,-1,-1],
 [0,-3,-2,4,3,1,1,0,-1,2,2],
 [0,4,-2,-3,3,1,1,0,-1,2,2],
 [7,0,0,0,0,0,0,0,0,0,0],
 [0,3,2,3,4,-1,-1,0,1,-2,-2],
 [0,1,3,1,-1,2,2,0,-2,4,-3],
 [0,1,3,1,-1,2,2,0,-2,-3,4],
]

def seed():
    A=[[0]*11 for _ in range(11)]
    for i,j in BASE:
        A[i][j]=A[j][i]=1
    assert all(sum(row)==7 for row in M)
    assert M[0][7]==7
    for i,j in product(range(11),repeat=2):
        assert M[i][j]==M[j][i]
        assert sum(M[i][k]*M[k][j] for k in range(11))==49*(i==j)
        assert sum(M[i][k]*A[k][j]-A[i][k]*M[k][j] for k in range(11))==0

def tree(q,side):
    # Each recursive call allocates fresh nodes. The output is undirected.
    g=[]
    def node():
        g.append([])
        return len(g)-1
    def edge(i,j):
        g[i].append(j)
        g[j].append(i)
    def join(i,j):
        v=node()
        edge(v,i)
        edge(v,j)
        return v
    def make(r,y):
        if r==1:
            u=[node() for _ in range(11)]
            for a,b in BASE:
                edge(u[a],u[b])
            return u[7 if y else 0]
        a=r//2
        b=r-a
        return join(join(make(a,0),make(b,y)),join(make(a,1),make(b,1-y)))
    root=make(q,side)
    return g,root

# Direct determinants in F_5, computed via forest expansion.
def det(g,cut):
    seen=set(cut)
    def visit(v):
        seen.add(v)
        d,e=2,1
        for w in g[v]:
            if w not in seen:
                a,b=visit(w)
                d,e=(d*a-e*b)%5,e*a%5
        return d,e
    value=1
    for v in range(len(g)):
        if v not in seen:
            value=value*visit(v)[0]%5
    return value

def direct(g,r,k):
    out=[0,0,0]
    for s in combinations(range(len(g)),k):
        d=det(g,s)
        e=0 if r in s else det(g,s+(r,))
        out=[(x+y)%5 for x,y in zip(out,(d*d,d*e,e*e))]
    return tuple(out)

def B(x,y):
    a,b,c=x
    d,e,f=y
    return ((4*a*d-4*(b*d+a*e)+c*d+a*f+2*b*e)%5,
            (2*a*d-b*d-a*e)%5,a*d%5)

def minus(x,y):
    return tuple((a-b)%5 for a,b in zip(x,y))

def add(x,y):
    return tuple((a+b)%5 for a,b in zip(x,y))

V,H,K,L=(4,3,1),(0,3,0),(2,0,2),(1,3,4)

def cross(x,y):
    return minus(B(B(V,V),B(x,y)),B(B(V,x),B(V,y)))

def finite():
    seed()
    assert B(V,V)==V
    assert all(direct(*tree(1,i),0)==V for i in (0,1))
    assert [direct(*tree(1,i),1) for i in (0,1)]==[(1,3,2),(1,0,2)]
    assert cross(H,H)==K and cross(H,K)==L
    assert cross(K,K)==K and cross(K,L)==add(L,L)
    assert cross(L,L)==(3,0,3)
    print("Seed and five modular identities verified.")

# Full coefficient recurrence on the concrete trees. No leading-term shortcuts.
def moments(g,r,limit):
    z=(0,0,0)
    def traverse(v,p):
        sons=[traverse(w,v) for w in g[v] if w!=p]
        assert len(sons)<=2
        x,y=sons+[[(1,0,0)]]*(2-len(sons))
        out=[z]*min(limit+1,len(x)+len(y))
        for i,u in enumerate(x):
            for j,w in enumerate(y):
                if i+j>limit: break
                out[i+j]=add(out[i+j],B(u,w))
                if i+j<limit:
                    out[i+j+1]=add(out[i+j+1],(u[0]*w[0],0,0))
        return out
    return traverse(r,-1)

@cache
def predict(q):
    return H if q==1 else cross(predict(q//2),predict(q-q//2))

def test():
    finite()
    for q in range(2,17):
        m=1<<(q.bit_length()-1)
        n=12*m*(3*q-2*m)-1
        values=[]
        for side in (0,1):
            g,r=tree(q,side)
            assert len(g)==n and max(map(len,g))==3
            v=moments(g,r,q)
            if q==2:
                assert v==[direct(g,r,j) for j in range(3)]
            values.append(v)
        x,y=values
        assert x[:q]==y[:q]
        diff=minus(x[q],y[q])
        assert diff==predict(q) and diff[0]!=0
        print("q=%2d n=%4d  first difference in sum of squares mod 5 = %d"%(q,n,diff[0]))

if __name__=="__main__":
    if not __debug__: raise SystemExit("Keep assertions enabled")
    if len(sys.argv)==3 and sys.argv[1]=="--edges":
        q=int(sys.argv[2])
        if q<1: raise SystemExit("q must be positive")
        for y in (0,1):
            graph,root=tree(q,y)
            print("XY"[y],q,"root",root)
            for v,row in enumerate(graph):
                for u in row:
                    if u<v: print(u,v)
    else:
        test()
