# Forcing arbitrary cliques in the degree-preserving Builder–Chooser game

AI-assisted research note. 26 December 2026. Not peer reviewed.

### Abstract

Can a clique be inevitable even when an opponent chooses which of two edge sets to keep at every turn? In London’s game the answer is yes for every clique size. A matching across the two halves of a multipartite graph lets either choice preserve all required edges inside its own half. Repeating the move builds a new part. This proves Conjectures 7.2 and 7.5 of London [1].

![Figure 1: worked example](Figura1.svg)

## 1. The board and the two targets

Start with a finite simple graph. Builder removes the edges of a matching M, adds one fresh vertex w, and joins w to every endpoint of M. Builder partitions all remaining and newly added edges into two sets. Chooser keeps either set; isolated vertices remain. Builder wins when the chosen graph contains the target as a subgraph, not necessarily as an induced subgraph.

A clique is a set of pairwise adjacent vertices. We use external support for a clique: a matching pairs every clique vertex with a vertex outside it. Two supported cliques are compatible if the cliques are vertex-disjoint and their supports together form a matching.

## Theorem

For every integer k ≥ 3, some finite triangle-free seed forces a k-clique in finite time. Moreover, some triangle-free seed forces two vertex-disjoint k-cliques, with each of their vertices matched to a distinct vertex outside both cliques.

## 2. A matching that lets either half survive

Write Kᵣ[m] for a complete r-partite graph with m vertices per part. A board may contain surplus edges. Suppose r ≥ 2 old parts each have 2m vertices, plus t accumulated vertices each adjacent to all old parts. No edge is required between accumulated vertices. Split each old part p into left and right halves indexed by i = 1,…,m.

Match the left vertex (p,i) to the right vertex (p+1 mod r,i).

Each selected edge exists because the parts differ. Rotation is a bijection, so every old vertex has exactly one partner. Deleting this matching destroys no edge wholly within a half; no accumulated vertex was matched. The new apex is adjacent to every old vertex. Builder puts all edges incident to any old right-half vertex into one set and puts every other edge in the other set.

If Chooser takes the first set, the old right half keeps every required edge to the t accumulated vertices and to the new apex. The other choice does the same for the left half. Both outcomes retain t+1 new-part vertices. They can share these vertices because no edge within the new part is required. Thus this is a legal partition of edges, not two overlapping subgraphs assumed to survive.

## 3. Iteration and compatible supports

Begin with Kᵣ[n·2ⁿ] and no accumulated vertices. After i rounds the old parts have n·2ⁿ⁻ⁱ vertices and the new part has i. After n rounds this is Kᵣ₊₁[n]. Induct on r: to obtain r+1 parts of size n, first force r parts of size n·2ⁿ, then apply the construction. The base r=2 is the triangle-free seed Kₘ,ₘ itself. Each recursion ends at a finite seed and a finite number of rounds.

Take n=1 at the final step to obtain the clique. For compatible supports, take four vertices in each final part, numbered 0 through 3. Columns 0 and 1 form disjoint cliques. In each part p match its column-0 and column-1 vertices to columns 2 and 3 respectively of part p+1 modulo k. Rotation and distinct columns ensure a single matching with all partners outside the cliques. □

## For five vertices

Start with the two parts of size 2,048. Eight rounds yield three parts of size 8; two rounds give four parts of size 2; one more gives a 5-clique. Eleven is an upper bound, not the optimal time. No minimum seed size or result for tree seeds is asserted here.

## 4. Sources and scope

[[1] A. London (2026), A Degree-Preserving Builder–Chooser Game, §§2, 7–8.](https://arxiv.org/html/2605.26695v1#S7)

[[2] S. Pettie, G. Tardos and B. Walczak (2026), On a Clique Game and the Erdős–Hajnal Problem on High-Chromatic High-Girth Subgraphs. SODA, pp. 2903–2927.](https://doi.org/10.1137/1.9781611978971.108)

The growth rule in [2] connects the new vertex to all old ones. London instead requires chosen old edges to form a matching and be removed. The two games are not interchangeable. Our two theorems concern [1]; a sharp general forcing-time formula is not part of this certificate.

## What Lean checks

`Game.lean:17–46   /   Split.lean:18`

Matching, deletion and growth; complementary edge sets; the strategy must win both choices. The split lemma embeds each required half without assuming inducedness.

`Phase.lean:65–109   /   Main.lean:18–44, 65–101`

The repeated split adds a whole part. The final declarations are London.conjecture_7_2, London.conjecture_7_5 and London.milestone_five.

Lean 4.12.0 (dc2533473114), without Mathlib. A clean build was run from the packaged sources. Dependencies of the final claim: propext and Quot.sound. No custom proof axiom or unproved placeholder is needed.

### Reproduce

The certificate ZIP attached to this PDF (also supplied separately) contains Lean source, CHECK.md and a fresh build log. Open the PDF attachments panel or extract the full distribution. Toolchain:

[Lean 4.12.0 · official distribution](https://github.com/leanprover/lean4/releases/tag/v4.12.0)

## Em português

Imagine dividir cada grupo antigo em dois. Quem escolhe pode apagar um dos lados, mas no outro ficam todas as ligações necessárias e um novo vértice. Repita a jogada: os antigos grupos encolhem, enquanto surge um grupo novo inteiro. No fim, escolher um vértice de cada grupo dá uma clique.

This note and its code were developed with AI assistance. A kernel certificate checks a formal statement; it does not establish priority or replace expert review of the model. The cited articles are sources, not public deposits of this manuscript.
