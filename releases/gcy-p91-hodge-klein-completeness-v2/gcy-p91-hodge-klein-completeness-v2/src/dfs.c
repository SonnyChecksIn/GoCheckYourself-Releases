/* dfs.c -- exhaustive DFS of Lemma C (PROOF-n4.md Sec. 4) over B-type prime powers, reading blocks written by
   `bound.py N --emit file`.  Keeps a set iff EVERY subset S containing the newest element satisfies
       sum_{j in S} 1/|Gamma_j| + sum_{anchors p} 1/lcm_{j in S} ord_{Gamma_j}(p) >= 1 - 1e-9
   (conservative: floating error and capped lcm can only keep MORE sets, never prune a true one).
   Prints "N e u" for every surviving set (A-part x B-part), u assembled by CRT (exact, 128-bit).      */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef __int128 i128; typedef long long ll;
#define MAXB 4096
#define MAXA 16
#define MAXP 16
static int N, nA, npr, nB; static ll Aq[MAXA], Au[MAXA];
static ll Bq[MAXB], Bl[MAXB], Bu[MAXB], Bg[MAXB]; static double Bo[MAXB][MAXP];
static int ch[64], nch=0; static long long nodes=0, outn=0;
static ll gcdl(ll a, ll b){ while(b){ ll t=a%b; a=b; b=t;} return a; }
static double lcmd(double a, double b){ if(a>1e17||b>1e17) return 1e18; ll x=(ll)a,y=(ll)b; ll g=gcdl(x,y); double r=(double)(x/g)*(double)y; return r>1e18?1e18:r; }
static ll inv(ll a, ll m){ ll t=0,nt=1,r=m,nr=((a%m)+m)%m; while(nr){ ll q=r/nr,tmp; tmp=t-q*nt; t=nt; nt=tmp; tmp=r-q*nr; r=nr; nr=tmp;} if(t<0)t+=m; return t; }
static void print_i128(i128 v){ if(v==0){ putchar('0'); return; } char buf[64]; int idx=0; if(v<0){ putchar('-'); v=-v; }
  while(v>0){ buf[idx++]=(char)('0'+(int)(v%10)); v/=10; } while(idx--) putchar(buf[idx]); }
static void emit(void){ i128 x=0,m=1; ll qs[80],rs[80]; int k=0;
  for(int i=0;i<nA;i++){qs[k]=Aq[i]; rs[k++]=Au[i];} for(int i=0;i<nch;i++){qs[k]=Bq[ch[i]]; rs[k++]=Bu[ch[i]];}
  i128 lim=((i128)1)<<120;
  for(int i=0;i<k;i++){ ll q=qs[i]; if(m>lim/q){ fprintf(stderr,"overflow\n"); exit(2); }
    ll xm=(ll)(x%q); ll mm=(ll)(m%q); ll t=(ll)((i128)(((rs[i]-xm)%q+q)%q)*inv(mm,q)%q); x+= m*t; m*=q; }
  if(m<3) return; printf("%d ",N); print_i128(m); putchar(' '); print_i128(x%m); putchar('\n'); outn++; }
static int ok_with(int nw){ int k=nch; for(uint64_t mask=0; mask<(1ULL<<k); mask++){ double s=1.0/Bg[nw]; double L[MAXP]; for(int p=0;p<npr;p++) L[p]=Bo[nw][p];
    for(int i=0;i<k;i++) if(mask>>i&1){ int j=ch[i]; s+=1.0/Bg[j]; for(int p=0;p<npr;p++) L[p]=lcmd(L[p],Bo[j][p]); }
    for(int p=0;p<npr;p++) s+=1.0/L[p]; if(s<1.0-1e-9) return 0; } return 1; }
static void dfs(int start){ nodes++; emit();
  for(int i=start;i<nB;i++){ int dup=0; for(int c=0;c<nch;c++) if(Bl[ch[c]]==Bl[i]) {dup=1;break;} if(dup) continue;
    if(ok_with(i)){ ch[nch++]=i; dfs(i+1); nch--; } } }
int main(void){ char tag[16];
  while(scanf("%15s",tag)==1){ if(strcmp(tag,"BLOCK")) { fprintf(stderr,"parse\n"); return 1; }
    scanf("%d %d",&N,&nA); if(nA>MAXA){fprintf(stderr,"MAXA\n");return 1;} for(int i=0;i<nA;i++) scanf("%lld %lld",&Aq[i],&Au[i]); scanf("%d %d",&npr,&nB);
    if(npr>MAXP||nB>MAXB){fprintf(stderr,"MAXP/MAXB\n");return 1;}
    for(int i=0;i<nB;i++){ scanf("%lld %lld %lld %lld",&Bq[i],&Bl[i],&Bu[i],&Bg[i]); for(int p=0;p<npr;p++) scanf("%lf",&Bo[i][p]); }
    nch=0; dfs(0); }
  fprintf(stderr,"dfs nodes %lld, emitted %lld\n",nodes,outn); return 0; }
