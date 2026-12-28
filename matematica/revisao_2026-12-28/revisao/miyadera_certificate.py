"""Independent transcription of the finite integer certificate in Lean Certificate.lean.
Exact list coefficients, no numerical approximation, no external dependencies.
This reproduces the finite base check; the universal reduction is in Sign.lean."""
from functools import lru_cache
import csv
def add(a,b):
 return tuple((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b))))
def scale(a,c): return tuple(c*x for x in a)
def aff(a,c): return add(scale(a,c),(0,)+a)
NEXT=((1,3),(2,3),(None,3),(1,4),(1,None))
def profile(l,r,b):
 @lru_cache(None)
 def f(left,marked,right,s,d):
  if not left and marked and not right:
   return (0,)*(abs(d)//2)+(1,) if abs(d)%2==b else ()
  if left: nxt=(left-1,False,right);sub=False
  elif not marked:nxt=(0,True,right);sub=True
  else:nxt=(0,True,right-1);sub=False
  a,c=NEXT[s]
  p=f(*nxt,a,d-1) if a is not None else ()
  q=f(*nxt,c,d+1) if c is not None else ()
  return add(p,scale(q,-1) if sub else q)
 return f(l,False,r,0,1)
def rat(b,j,cs):
 if not cs:return (), (1,)
 n,d=rat(b,j+1,cs[1:]);e=aff(d,b+j+1)
 return add(scale(e,cs[0]),aff(n,-j)),e
rows=[]
for l in range(9):
 for r in range(9):
  if l+r<8 and l<5 and r<5:continue
  sign=-1 if l==2 or r==2 else 1;b=(l+r)%2
  cs=scale(profile(l,r,b),sign)
  n,d=rat(b,0,cs)
  assert n and n[0]>0 and min(n)>=0 and min(d)>=0 and d[0]>0,(l,r,n,d)
  rows.append((l,r,b,sign,repr(cs),repr(n),repr(d)))
with open('miyadera_base_coefficients.csv','w') as f:
 w=csv.writer(f);w.writerow(['l','r','parity','sign','profile','numerator','denominator']);w.writerows(rows)
print(len(rows),'eligible pairs; all signed numerator coefficient vectors nonnegative with positive constant.')
