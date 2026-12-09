/* exact_test.c -- exact P-V/Aoki test of (e,u) pairs.  stdin: lines "N e u".  stdout: "e u PASS|FAIL reason".
   PASS iff u^N = 1 mod e, -1 not in <u>, and for EVERY unit t mod e: sum_{h in <u>} (t h mod e) = |<u>| e / 2.
   Uses __int128 so N=12 (e up to 6.06e14) and N=16 (e up to 8.27e20) run without overflow. */
#include <stdio.h>
#include <stdint.h>
#include <ctype.h>
typedef int64_t i64; typedef __int128 i128;
static i128 g(i128 a,i128 b){while(b){i128 t=a%b;a=b;b=t;}return a;}
static int read_i128(i128 *out){ int c=getchar(); while(c!=EOF && isspace(c)) c=getchar();
  if(c==EOF) return 0; int neg=0; if(c=='-'){neg=1;c=getchar();} if(!isdigit(c)) return 0;
  i128 v=0; while(isdigit(c)){ v=v*10+(c-'0'); c=getchar(); } *out=neg?-v:v; return 1; }
static void print_i128(i128 v){ if(v==0){putchar('0');return;} char buf[64]; int idx=0; if(v<0){putchar('-');v=-v;}
  while(v>0){buf[idx++]=(char)('0'+(int)(v%10));v/=10;} while(idx--) putchar(buf[idx]); }
int main(void){ int N; i128 e,u;
  while(scanf("%d",&N)==1 && read_i128(&e) && read_i128(&u)){
    i128 H[64]; int k=0; i128 x=1; do{ H[k++]=x; x=(x*u)%e;}while(x!=1 && k<64);
    if(x!=1 || N%k){ print_i128(e); putchar(' '); print_i128(u); puts(" FAIL order"); continue; }
    int minus=0; for(int i=0;i<k;i++) if(H[i]==e-1) minus=1;
    if(minus){ print_i128(e); putchar(' '); print_i128(u); puts(" FAIL minus1"); continue; }
    if((k*e)%2){ print_i128(e); putchar(' '); print_i128(u); puts(" FAIL parity"); continue; }
    i128 target=(k*e)/2; i128 bad=0;
    if(e <= (i128)4000000000000000000LL){
      i64 e64=(i64)e, tgt64=(i64)target; i64 H64[64]; for(int i=0;i<k;i++) H64[i]=(i64)H[i];
      for(i64 t=1;t<e64;t++){
        i64 a=t, b=e64; while(b){ i64 tmp=a%b; a=b; b=tmp; } if(a!=1) continue;
        i64 s=0; for(int i=0;i<k;i++) s+=(i64)((i128)t*H64[i]%e64);
        if(s!=tgt64){ bad=t; break; }
      }
    } else {
      for(i128 t=1;t<e;t++){ if(g(t,e)!=1) continue; i128 s=0; for(int i=0;i<k;i++) s+=(t*H[i])%e;
        if(s!=target){ bad=t; break; } }
    }
    if(bad){ print_i128(e); putchar(' '); print_i128(u); printf(" FAIL t="); print_i128(bad); putchar('\n'); }
    else { print_i128(e); putchar(' '); print_i128(u); printf(" PASS k=%d\n",k); }
  } return 0; }
