using System;
using System.Collections.Generic;
using System.IO;

// Exhaust all unlabeled trees by centroid. On purpose the filter ignores degrees.
// A repeated fingerprint sends ALL members to the exact Python test.
public sealed class Census {
    const int Max = 21;
    const long Prime = 2147483647, Z = 17081989;
    struct Branch {
        public ulong bits;
        public int n;
        public Branch(ulong b,int size){ bits=b; n=size; }
    }
    readonly List<Branch> pool = new List<Branch>();
    // Root first. One open bit per vertex and one close bit at exit.
    void Forest(int left, int first, int limit, ulong bits, Action<ulong> emit) {
        if(left==0){emit(bits<<1); return;}
        for(int j=first; j<pool.Count; j++){
            Branch b=pool[j];
            if(b.n>limit || b.n>left) break;
            Forest(left-b.n,j,limit,(bits<<(2*b.n))|b.bits,emit);
        }
    }
    void Free(int n, Action<ulong> emit){
        Forest(n-1,0,(n-1)/2,1,emit);
        if(n%2!=0) return;
        // Two equal halves, identify the second root as an extra child.
        for(int i=0;i<pool.Count;i++) if(pool[i].n==n/2)
            for(int j=i;j<pool.Count && pool[j].n==n/2;j++)
                emit(((pool[i].bits>>1)<<(n+1))|(pool[j].bits<<1));
    }
    // Pair (a,b) is the product of branch determinants and the sum
    // replacing one determinant by its root-deleted determinant.
    struct Pair {
        public long a,b;
        public Pair(long x,long y){ a=x; b=y; }
        public Pair Times(Pair q){
            return new Pair(a*q.a%Prime,(a*q.b+b*q.a)%Prime);
        }
        public Pair Root(){return new Pair((Z*a+Prime-b)%Prime,a);}
    }
    readonly Pair[] down=new Pair[Max], pre=new Pair[Max], post=new Pair[Max];
    readonly int[] parent=new int[Max];
    static ulong Mix(ulong x){
        unchecked{
            x=(x^(x>>30))*0xbf58476d1ce4e5b9UL;
            x=(x^(x>>27))*0x94d049bb133111ebUL;
            return x^(x>>31);
        }
    }
    ulong Filter(ulong bits, int n){
        Pair id=new Pair(1,0);
        int v=-1,k=0;
        for(int j=2*n-1;j>=0;j--){
            if(((bits>>j)&1)==0){v=parent[v]; continue;}
            parent[k]=v; v=k++; down[v]=id;
        }
        for(int i=n-1;i>0;i--){
            int p=parent[i]; post[i]=down[p];
            down[p]=down[p].Times(down[i].Root());
        }
        ulong hash=Mix((ulong)down[0].Root().a);
        pre[0]=id;
        for(int i=0;i<n;i++){
            if(i>0){
                int p=parent[i];
                pre[i]=pre[p].Times(post[i]).Root();
                pre[p]=pre[p].Times(down[i].Root());
            }
            long deleted=down[i].a*pre[i].a%Prime;
            hash=unchecked(hash+Mix((ulong)deleted));
        }
        return hash;
    }
    public void Run(string output){
        using(var file=new StreamWriter(output,false)){
            // Every rooted tree is one root over a multiset of smaller trees.
            for(int s=1;s<=Max/2;s++){
                var batch=new List<Branch>();
                Forest(s-1,0,s-1,1,b=>batch.Add(new Branch(b,s)));
                pool.AddRange(batch);
            }
            int[] counts={0,1,1,1,2,3,6,11,23,47,106,235,551,1301,3159,7741,19320,48629,123867,317955,823065,2144505};
            for(int n=1;n<=Max;n++){
                var seen=new Dictionary<ulong,ulong>(counts[n]);
                int total=0;
                Free(n, b=>{
                    total++;
                    ulong key=Filter(b,n), prior;
                    if(seen.TryGetValue(key,out prior))
                        file.WriteLine(n+" "+key+" "+prior+" "+b);
                    else seen.Add(key,b);
                });
                if(total!=counts[n])throw new Exception("Count mismatch at order "+n);
                Console.WriteLine(n+" trees="+total+" repeats="+(total-seen.Count));
            }
        }
    }
}
