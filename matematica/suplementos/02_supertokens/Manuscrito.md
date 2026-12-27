# Four labelled tokens on an odd cycle of capacity two

AI-assisted research note. 26 December 2026. Not peer reviewed.

### Abstract

Four labelled tokens walk on an odd cycle with at most two tokens at any site. We prove that the maximum shortest-path distance between legal placements on an n-cycle is exactly 2n−1. This settles the case k=4, s=2 of Conjecture 4.5 in [1]. Congestion costs at most one move beyond the worst sum of the four individual distances.

![Figure 1: worked example](Figura1.svg)

## 1. The question

Let n=2m+1 with m≥1. The cycle sites are numbered modulo n. A state x is the ordered list of the sites occupied by tokens A, B, C, D, with no site appearing more than twice. A move changes one coordinate to a neighboring site, respecting that capacity. The diameter is the least d for which every legal state can reach every other in at most d moves.

## Theorem

diameter = 4m+1 = 2n−1.

For example, the worst of all trips on an eleven-site cycle lasts 21 moves. The quantifier is over every odd cycle, not over the values in a table. The other choices of token number and capacity in [1] remain outside this theorem.

## 2. A pair that needs the extra move

For m≥2 take x=(0,0,1,1) and y=(m,m,m+2,m+2). Every token starts at distance m from its target. The unique first step reducing any of these four distances enters the other full site. Thus after the first legal move the sum of the four distances is still at least 4m. Every subsequent move can decrease it by at most one. Hence this pair needs at least 4m+1 moves.

In fact the bound is attained: send one token from 0 to m the long way, via 2m, in m+1 moves. Send both tokens from 1 to m+2 via 0 in m moves each, then send the remaining token from 0 to m via 1 in m moves. No intermediate occupancy exceeds two.

## 3. Make room, then recover the cost

Write L(x,y) for the sum of the four circular distances. Call a placement light if at most one site is full, and loose if all four tokens occupy distinct sites. From a light placement to a loose target the shortest route has length L: if there is a double, at least one token in it is misplaced because the targets are distinct. Otherwise choose any misplaced token. In either case the other three tokens occupy distinct sites. One step toward the selected target is legal, lowers L by one and leaves a light placement. Iterate. This serial routing idea also appears in [2].

Two facts about odd cycles control the preparations. Each site has exactly two farthest sites, at distance m; they are adjacent. Distinct sites have different farthest pairs. For distinct origins p,q and distinct prepared targets u,a, one of the assignments (p→u, q→a) and (p→a, q→u) therefore costs at most 2m−1: if both cost 2m, both origins have the same pair of antipodes. For p=q a saving is still possible whenever at least one prepared target is not an antipode.

This choice never exchanges labels in the final state. If two tokens must finish at u, choose which token to displace temporarily to neighbor a when preparing the target; undoing that preparation restores the required labelled state.

A preparation of a moves at the source and b at the target is enough if the source becomes light, the target loose, and a+L+b≤4m+1. We may reverse the whole route. The next cases exhaust the full-site patterns for n≥5.

## 4. Light at one endpoint

Orient the route so its source is light. A loose target needs no preparation. At a target with one double and a vacant neighbor, moving one token into that vacancy costs one. If both neighbors of the double are occupied, each is a singleton. Move one singleton outward to an empty site, then split the double into the vacated site. For a fixed labelled token in the double we can leave it at the center or at either neighbor. At most two of those three sites are antipodes of its source, so we can save one step centrally. Total: at most 2+(4m−1).

At a target with two doubles, open each into a separate empty neighbor. Adjacent centers have different outside neighbors when n≥5. For nonadjacent centers, either neighbor of the first works and at least one choice remains at the second. Because the source is light, some final pair starts at distinct sites. The assignment argument saves one move for that pair. Again the total is at most 4m+1.

## 5. Two doubles at both endpoints

Open one source double in one move and both target doubles in two. We need to save two central moves. If each final pair draws one token from each source pile, move any token to an unoccupied neighbor. Both final pairs still have distinct origins; independently save one move per pair.

Otherwise the pairs are aligned: each initial double is destined for a different double. Reverse the route if necessary so that either the source centers are adjacent or the target centers are nonadjacent. In the first case the two source centers share one antipode. The two disjoint prepared pairs of target sites cannot both be the respective farthest pairs, which would overlap. Keep intact a source pile whose target pair admits a saving and open the other pile. Its two origins are now distinct, giving the second saving.

In the second case choose one intact source pile. Its target center and the two neighbors give three options, not all antipodal to the source. Use such a center or neighbor in the prepared target pair; at the second center there is still a distinct empty neighbor. Open the other source pile. One saving now comes from the non-antipodal choice and one from the pair of distinct origins. Either way the cost is at most 1+(4m−2)+2=4m+1.

Finally C₃ is complete and has diameter 5 by [1, Thm. 4.2]. The certificate alternatively checks paths for all 54 legal states (2,916 ordered pairs) and a pair needing 5 moves. Combined with Sections 2–5 this proves both bounds. □

## 6. What was already known

[[1] Y. Cai, C. Dalfó, B. Fernández and M. À. Fiol (2026), On generalized k-token graphs with distinguishable tokens and a maximum capacity of s tokens per vertex, §4.4, Proposition 4.4 and Conjecture 4.5.](https://arxiv.org/html/2611.06275v1#S4.SS4)

[[2] AFTD, Supertoken Graph Serial Shortest Walk (prior routing lemma).](https://rainwangphy.github.io/aftd-platform/d/supertoken_graph_serial_shortest_walk/)

[[3] AFTD, First congestion band (2s ≤ k ≤ 3s−3).](https://rainwangphy.github.io/aftd-platform/blog/2026-12-01-op-1169/)

[[4] AFTD, Capacity-two antipodal upper bound.](https://rainwangphy.github.io/aftd-platform/d/supertoken_cycle_capacity_two_antipodal_upper_bound/)

[1] already gives the lower bound, the triangle case and numerical examples. The band in [3] is empty at s=2; [4] restricts the endpoint pairs. The new upper bound above applies to all endpoint pairs at k=4, s=2. No claim is made for the full conjecture or for other parameters.

## What Lean checks

`Serial.lean:95   /   MainResult.lean:125–138`

The geodesic under the light/loose hypotheses and the all-pairs result for cycles of length at least five. Triangle.lean checks generated paths, not a trusted numerical oracle.

`Theorem.lean:31–100   /   Diameter.lean:4–7`

The interface uses literal occupancy counts and one-step adjacency. Supertokens.diameter_bound_iff identifies the least uniform bound; it uses an explicit graph model, not Mathlib’s diameter constant.

Lean 4.12.0 (dc2533473114), without Mathlib. A clean build was run from the packaged sources. Dependencies of the final claim: propext, Classical.choice and Quot.sound. No custom proof axiom or unproved placeholder is needed.

### Reproduce

The certificate ZIP attached to this PDF (also supplied separately) contains Lean source, CHECK.md and a fresh build log. Open the PDF attachments panel or extract the full distribution. Toolchain:

[Lean 4.12.0 · official distribution](https://github.com/leanprover/lean4/releases/tag/v4.12.0)

## Em português

O círculo tem um gargalo: a rota mais curta de cada ficha pode começar justamente na casa que já está lotada. O exemplo mostra que isso custa ao menos um passo extra. O argumento geral prova a outra metade, a mais difícil: um passo extra sempre basta, para qualquer tamanho ímpar do círculo.

This note and its code were developed with AI assistance. A kernel certificate checks a formal statement; it does not establish priority or replace expert review of the model. The cited articles are sources, not public deposits of this manuscript.
