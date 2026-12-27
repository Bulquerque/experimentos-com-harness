"""Emit explicit walks only. Lean verifies every legal move and universal coverage."""
from itertools import product
from collections import deque
from pathlib import Path
vs=[t for t in product(range(3),repeat=4) if max(t.count(x) for x in t)<=2]
ids={t:i for i,t in enumerate(vs)}; edge={}; adj=[]
for i,t in enumerate(vs):
 row=[]
 for k in range(4):
  for v in range(3):
   u=t[:k]+(v,)+t[k+1:]
   if u in ids and u!=t:
    j=ids[u];edge[i,j]=(k,v);row.append(j)
 adj.append(row)
f=['import MainResult','set_option autoImplicit false','namespace Supertokens.Triangle']
for i,t in enumerate(vs):f.append(f'private abbrev s{i} : State := ⟨'+','.join(map(str,t))+'⟩')
f+=['private theorem vertexCases {P : State → Prop} {x : State} (gx : Good 1 x)']
for i in range(len(vs)):f.append(f'    (h{i} : P s{i})')
f+=['    : P x := by','  have enum (z : Int) (b : InBounds 1 z) : z=0 ∨ z=1 ∨ z=2 := by unfold InBounds at b; omega','  cases x with | mk a b c d =>','    have a0 : a=0 ∨ a=1 ∨ a=2 := enum a gx.1','    have b0 : b=0 ∨ b=1 ∨ b=2 := enum b gx.2.1','    have c0 : c=0 ∨ c=1 ∨ c=2 := enum c gx.2.2.1','    have d0 : d=0 ∨ d=1 ∨ d=2 := enum d gx.2.2.2.1','    rcases a0 with rfl|rfl|rfl <;> rcases b0 with rfl|rfl|rfl <;> rcases c0 with rfl|rfl|rfl <;> rcases d0 with rfl|rfl|rfl','    all_goals first | assumption | exact absurd gx (by decide)']
for (i,j),(k,v) in edge.items():f.append(f'private theorem e{i}_{j} : Step 1 s{i} s{j} := Step.move _ .{"ABCD"[k]} {v} (by decide) (by decide) (by decide)')
f.append('set_option maxHeartbeats 1800000')
for i in range(len(vs)):
 queue=deque([i]); paths={i:[]}
 while queue:
  j=queue.popleft()
  for a in adj[j]:
   if a not in paths:
    paths[a]=paths[j]+[(j,a)];queue.append(a)
 assert len(paths)==len(vs) and max(map(len,paths.values()))<=5
 f+= [f'private theorem row{i} (y : State) (gy : Good 1 y) : Within 1 s{i} y := by',f'  apply vertexCases (P := fun z => Within 1 s{i} z) gy']
 for j in range(len(vs)):
  path=paths[j];w='(Walk.nil _)'
  for a,b in reversed(path):w=f'(Walk.cons e{a}_{b} {w})'
  f.append(f'  · exact ⟨{len(path)},{w},by decide⟩')
f+=['theorem upper (x y : State) (gx : Good 1 x) (gy : Good 1 y) : Within 1 x y := by','  apply vertexCases (P := fun z => Within 1 z y) gx']
for i in range(len(vs)):f.append(f'  · exact row{i} y gy')
f+=['#print axioms upper','end Supertokens.Triangle']
Path('Triangle.lean').write_text('\n'.join(f)+'\n')

