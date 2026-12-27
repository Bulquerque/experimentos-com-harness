# An eight-vertex obstruction to a local-girth packing colouring

AI-assisted research note. 26 December 2026. Not peer reviewed.

### Abstract

We give a negative answer to the first question of Problem 1 of El Zein and Mortada [1]. The Wagner graph has eight vertices, is cubic and has a square through every vertex. Its diameter is two and its independence number is three, ruling out a (1,2,2,2,2)-packing colouring. A short argument shows that eight is the least possible order. The formal certificate covers the negative answer, not minimality.

![Figure 1: worked example](Figura1.svg)

## 1. From an octagon to a counterexample

A graph is subcubic if every vertex has degree at most three. The local condition in [1] requires every degree-three vertex to lie on a triangle or a four-cycle. Vertices of the same type-1 colour may not be adjacent. In each of four distinct type-2 colours, vertices must be at distance at least three from each other.

Draw an octagon, label its vertices cyclically 0,…,7, and add an edge between each pair of opposite vertices. This is the Wagner graph, not an eight-spoke wheel. The crossings of its four chords add no vertices.

## Theorem

There exists a simple connected cubic graph in which every vertex lies on a four-cycle but which admits no (1,2,2,2,2)-packing colouring. The eight-vertex graph in the figure is such an example.

## 2. Why the five classes cover at most seven vertices

Use indices modulo 8. The neighbors of i are i−1, i+1 and i+4, three distinct vertices. The cycle i, i+1, i+5, i+4, i is a square. Every vertex is therefore covered by a four-cycle, exactly as required by the question.

The diameter is two. From 0, offsets 1, 7 and 4 take one edge; offsets 2 and 6 take two cycle edges; offsets 3 and 5 take the opposite chord followed by one cycle edge. Rotate the labels to start at any other vertex. A colour that requires distance at least three therefore occurs at most once.

An independent four-set on the original eight-cycle would have to alternate all the way around: four selected vertices need four intervening unselected vertices. Both alternating choices contain opposite vertices, hence a chord of the Wagner graph. No such four-set survives. The set {0,2,5} is independent, so the independence number is exactly three.

The type-1 colour covers at most three vertices. The four type-2 colours cover at most one each. At most 3+4=7 vertices can receive colours, fewer than the required eight. This disproves the universal assertion in the first question of Problem 1. □

## 3. Why eight is minimal

In a connected subcubic graph with at most five vertices, assign different colours. For six vertices there are two nonadjacent vertices; give these the type-1 colour and assign a different type-2 colour to each remaining vertex. For seven vertices, some vertex v has degree at most two, since the sum of seven degrees cannot be 21. It has at least four nonneighbors other than itself. They cannot all be pairwise adjacent: a four-clique already uses all degrees at its vertices and would be a separate component. Two nonadjacent nonneighbors together with v form an independent triple, leaving four singletons. Components can reuse colours. Thus no smaller graph is an obstruction, even without the local-girth condition. □

A supplementary enumeration up to isomorphism finds 194 connected subcubic graphs of order eight, 111 eligible graphs, and two obstructions. The other is K₃,₃ with one vertex expanded into a triangle. The enumeration is reproducible in Python; it is not part of the Lean theorem.

## 4. Source, precedent and novelty

[[1] A. El Zein and M. Mortada (2026), A step toward an S-packing coloring conjecture for subcubic graphs, Australas. J. Combin. 95(3), 459–467. First part of Problem 1, p. 465.](https://ajc.maths.uq.edu.au/pdf/95/ajc_v95_p459.pdf#page=7)

[[2] N. Gastineau and O. Togni (2016), S-packing colorings of cubic graphs, Discrete Math. 339, 2461–2470. See the eight-vertex counts in Table 1, arXiv:1403.7495v2.](https://arxiv.org/pdf/1403.7495v2#page=6)

The earlier census [2] already counts two cubic obstructions at order eight. Consequently the noncolourability is not presented as a newly discovered graph invariant. The point of this note is the explicit connection with the later question, its short minimal witness and a checkable certificate. It neither refutes the numbered Conjecture 1 in [1] nor answers the second question in Problem 1.

## What Lean checks

`Wagner.lean:22–49`

The adjacency relation, simplicity, degree three, square through each vertex and two-step bound are expressed in the literal eight-vertex graph.

`Wagner.lean:77–124`

Independence bound, class counts and the impossibility theorem. Wagner.negative_answer negates the precise universal claim. A separate Python check finds zero valid assignments among 5⁸=390,625.

Lean 4.12.0 (dc2533473114), without Mathlib. A clean build was run from the packaged sources. Dependencies of the final claim: propext and Quot.sound. No custom proof axiom or unproved placeholder is needed.

### Reproduce

The certificate ZIP attached to this PDF (also supplied separately) contains Lean source, CHECK.md and a fresh build log. Open the PDF attachments panel or extract the full distribution. Toolchain:

[Lean 4.12.0 · official distribution](https://github.com/leanprover/lean4/releases/tag/v4.12.0)

## Em português

Uma cor pode aparecer três vezes. Cada uma das outras quatro pode aparecer só uma vez, porque qualquer par de vértices está a no máximo dois passos. Sete vagas para oito vértices: eis o contraexemplo. O enunciado atingido é uma pergunta do artigo, não um teorema estabelecido.

This note and its code were developed with AI assistance. A kernel certificate checks a formal statement; it does not establish priority or replace expert review of the model. The cited articles are sources, not public deposits of this manuscript.
