/* klein_exc.c -- exhaustive search, for even n and all e <= E, of the residue sets
   S_e = { m mod e : e in E_m^n(K) } of exceptional denominators of the Klein
   hypersurface Y_m^n (Pastrana--Villaflor, arXiv:2611.29763, Prop 2.2 / Sec 3-4).
   With N = n+2 and u = 1-m (mod e), e is an exceptional denominator iff
     (a) sum_{j<N} u^j == 0 (mod e)                       [e | d]
     (b) u^j != 0 mod e for all j  (forced by (a): u is a unit)
     (c) for every unit t mod e:  sum_j <t u^j mod e> == (N/2) e   [alpha_0 in B_e^n]
     (d) e does not divide u^h + 1 for every h | N/2       [not linear, Prop 2.2]
   Engine: CRT over prime powers q || e of the root sets R(q) of (a), then (d),
   then a quick multi-t screen of (c), then the exhaustive t-check of (c).
   Output: one line per e with nonempty S_e:  e  |S_e|  s1 s2 ...
   Usage: klein_exc n E            */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef int64_t i64; typedef uint64_t u64;
static int N, HALF; static i64 E;
static int *spf;
static i64 pw_mod(i64 b,i64 k,i64 m){ i64 r=1%m; b%=m; if(b<0)b+=m; while(k){ if(k&1) r=(i64)((__int128)r*b%m); b=(i64)((__int128)b*b%m); k>>=1;} return r; }
static i64 gcdl(i64 a,i64 b){ while(b){ i64 t=a%b;a=b;b=t;} return a<0?-a:a; }
static i64 inv_mod(i64 a,i64 m){ i64 g=m,x=0,x1=1,a1=a%m; if(a1<0)a1+=m; i64 b=a1; i64 r0=m,r1=b,s0=0,s1=1; while(r1){ i64 q=r0/r1,t; t=r0-q*r1;r0=r1;r1=t; t=s0-q*s1;s0=s1;s1=t;} (void)g;(void)x;(void)x1; s0%=m; if(s0<0)s0+=m; return s0; }
static int sum_zero(i64 u,i64 q){ i64 s=0,p=1; for(int j=0;j<N;j++){ s+=p; if(s>=q) s-=q; p=(i64)((__int128)p*u%q);} return s==0; }
/* root lists for prime powers */
typedef struct { i64 q; int cnt; i64 *r; } RL;
static RL *rl; static i64 *rl_index_q; static int nrl=0, caprl=0;
static int hdivs[64], nh=0;
static i64 find_rl(i64 q){ /* binary search over sorted q */ int lo=0,hi=nrl-1; while(lo<=hi){int mid=(lo+hi)/2; if(rl[mid].q==q) return mid; if(rl[mid].q<q) lo=mid+1; else hi=mid-1;} return -1; }
static int cmp_rl(const void*a,const void*b){ i64 x=((RL*)a)->q,y=((RL*)b)->q; return x<y?-1:x>y; }
static void add_rl(i64 q,int cnt,i64*r){ if(nrl==caprl){caprl=caprl?2*caprl:1024; rl=realloc(rl,caprl*sizeof(RL));} rl[nrl].q=q; rl[nrl].cnt=cnt; rl[nrl].r=r; nrl++; }
static void build_roots(void){
  for(i64 p=2;p<=E;p++){ if(spf[p]!=p) continue;
    if(p<=N+1 || p<=60){ /* brute force all powers */
      for(i64 q=p;q<=E;q*=p){ i64 *r=NULL; int c=0,cap=0; for(i64 u=1;u<q;u++){ if(u%p==0) continue; if(sum_zero(u,q)){ if(c==cap){cap=cap?2*cap:16; r=realloc(r,cap*sizeof(i64));} r[c++]=u; } } add_rl(q,c,r); if(q>E/p) break; }
    } else { /* p does not divide N (p>N): roots = mu_N(p^a) minus 1, Hensel-lifted */
      i64 g=gcdl(N,p-1); /* find generator */
      i64 pm1=p-1, fac[64]; int nf=0; i64 t=pm1; for(i64 f=2;f*f<=t;f++) if(t%f==0){fac[nf++]=f; while(t%f==0)t/=f;} if(t>1)fac[nf++]=t;
      i64 gen=2; for(;;gen++){ int ok=1; for(int i=0;i<nf;i++) if(pw_mod(gen,pm1/fac[i],p)==1){ok=0;break;} if(ok)break; }
      i64 z=pw_mod(gen,pm1/g,p); i64 base[64]; int nb=0; i64 x=z; for(int k=1;k<g;k++){ base[nb++]=x; x=(i64)((__int128)x*z%p);} 
      for(i64 q=p;q<=E;q*=p){ i64 *r=malloc((nb?nb:1)*sizeof(i64));
        for(int k=0;k<nb;k++){ i64 y=base[k]; /* Newton lift y <- y - (y^N-1)/(N y^{N-1}) mod q */
          for(int it=0;it<8;it++){ i64 f=pw_mod(y,N,q)-1; if(f<0)f+=q; if(f==0)break; i64 d=(i64)((__int128)(N%q)*pw_mod(y,N-1,q)%q); i64 di=inv_mod(d,q); y=(y-(i64)((__int128)f*di%q))%q; if(y<0)y+=q; }
          r[k]=y; }
        add_rl(q,nb,r); if(q>E/p) break; }
    }
  }
  qsort(rl,nrl,sizeof(RL),cmp_rl);
}
static i64 cur_e; static int nq; static i64 qs[32], coef[32]; static int ridx[32];
static i64 tlist[128]; static int nt;
static i64 *outS; static int nout, capout;
static i64 n_cand=0, n_nonD=0, n_quick=0, n_full=0;
static int full_test(i64 u,i64 e){ i64 pw[64]; pw[0]=1; for(int j=1;j<N;j++) pw[j]=(i64)((__int128)pw[j-1]*u%e);
  i64 target=(i64)HALF*e; for(i64 t=1;t<e;t++){ if(gcdl(t,e)!=1) continue; i64 s=0; for(int j=0;j<N;j++) s+=(i64)((__int128)t*pw[j]%e); if(s!=target) return 0; } return 1; }
static void test_u(i64 u){ i64 e=cur_e; n_cand++;
  for(int k=0;k<nh;k++){ if((pw_mod(u,hdivs[k],e)+1)%e==0) return; }
  n_nonD++;
  i64 pw[64]; pw[0]=1; for(int j=1;j<N;j++) pw[j]=(i64)((__int128)pw[j-1]*u%e);
  i64 target=(i64)HALF*e;
  for(int k=0;k<nt;k++){ i64 t=tlist[k]; i64 s=0; for(int j=0;j<N;j++) s+=(i64)((__int128)t*pw[j]%e); if(s!=target) return; }
  n_quick++;
  if(!full_test(u,e)) return; n_full++;
  if(nout==capout){capout=capout?2*capout:64; outS=realloc(outS,capout*sizeof(i64));}
  i64 m=(1-u)%e; if(m<0)m+=e; outS[nout++]=m; }
static void dfs(int i,i64 acc){ if(i==nq){ test_u(acc); return; } RL*R=&rl[ridx[i]]; for(int k=0;k<R->cnt;k++){ i64 v=(acc+(i64)((__int128)R->r[k]*coef[i]%cur_e))%cur_e; dfs(i+1,v);} }
static int cmpi(const void*a,const void*b){ i64 x=*(i64*)a,y=*(i64*)b; return x<y?-1:x>y; }
int main(int argc,char**argv){ int n=atoi(argv[1]); E=atoll(argv[2]); N=n+2; HALF=N/2;
  for(int h=1;h<=HALF;h++) if(HALF%h==0) hdivs[nh++]=h;
  spf=calloc(E+1,sizeof(int)); for(i64 i=2;i<=E;i++) if(!spf[i]) for(i64 j=i;j<=E;j+=i) if(!spf[j]) spf[j]=i;
  build_roots(); fprintf(stderr,"roots built: %d prime powers\n",nrl);
  i64 total_den=0, total_res=0;
  for(i64 e=3;e<=E;e++){ i64 x=e; nq=0; int ok=1; while(x>1){ i64 p=spf[x], q=1; while(x%p==0){x/=p;q*=p;} qs[nq]=q; i64 id=find_rl(q); if(id<0||rl[id].cnt==0){ok=0;break;} ridx[nq]=id; nq++; } if(!ok) continue;
    cur_e=e; for(int i=0;i<nq;i++){ i64 M=e/qs[i]; coef[i]=(i64)((__int128)M*inv_mod(M%qs[i],qs[i])%e); }
    nt=0; for(i64 t=2;t<e && nt<48;t++) if(gcdl(t,e)==1) tlist[nt++]=t; /* screening units */
    nout=0; dfs(0,0);
    if(nout){ qsort(outS,nout,sizeof(i64),cmpi); printf("%lld %d",(long long)e,nout); for(int k=0;k<nout;k++) printf(" %lld",(long long)outS[k]); printf("\n"); fflush(stdout); total_den++; total_res+=nout; }
  }
  fprintf(stderr,"n=%d E=%lld cand=%lld nonD=%lld quick=%lld full=%lld denominators=%lld residues=%lld\n",n,(long long)E,(long long)n_cand,(long long)n_nonD,(long long)n_quick,(long long)n_full,(long long)total_den,(long long)total_res);
  return 0; }
