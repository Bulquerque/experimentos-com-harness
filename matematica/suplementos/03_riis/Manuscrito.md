# A length-eleven pentagon of independent coin-pattern races

AI-assisted research note. 26 December 2026. Not peer reviewed.

### Abstract

An individual word can beat another in a race while belonging to no global ranking. We exhibit five distinct waiting-time profiles that beat one another around a cycle at bias 95,359/250,000. The longest word has eleven bits. This attains the lower bound reported by Riis [1] when unequal target lengths are allowed. A finite certificate of integer inequalities verifies all five strict comparisons.

![Figure 1: worked example](Figura1.svg)

## 1. How to read a race

For each comparison, two players toss independent streams of independent coins with the same probability p of a one. One waits for word u and the other for v. Let Tᵤ and Tᵥ be the first times those words have appeared in their respective streams. A simultaneous first occurrence counts as half a win for either player.

W(u,v) = Pr(Tᵤ < Tᵥ) + ½ Pr(Tᵤ = Tᵥ).     An arrow means W(u,v) > ½.

This is not the game in which two patterns compete on a single stream. The number 11 describes the longest target; a race can last much longer. A border is a prefix also occurring as a suffix. A profile records the lengths and counts of ones of all nonempty borders, including the whole word.

## Theorem

At p=95,359/250,000, the five words in the figure have five distinct profiles and satisfy A→B→C→D→E→A. Thus the least possible maximum length is at most 11; it is exactly 11 using the independently reported exclusion through length 10 in [1, §2].

## 2. Proof of the five strict comparisons

A, B, C have lengths 11, 7, 9; D and E both have length 10, but only D has a border of length one. Thus all profiles differ. For each pair, assign +1 to an earlier first arrival of the first word, 0 to a tie and −1 to a loss. At horizon t assign −1 also to an unfinished race; write Fₜ for this pessimistic expected score. A positive Fₜ implies W>½ since no continuation can be worse. Each nonempty word occurs eventually with probability one, as is seen by testing disjoint blocks of its length.

A transient state records, for each player, the longest current suffix that is a proper prefix of that player’s word. Append the next bit: if the whole target is a suffix the player has arrived; otherwise retain the new longest matching prefix. All other suffix candidates are suffixes of the longest one, so this update agrees with literal first occurrence in the history. The two-player chain has 77, 63, 90, 100 and 110 transient states for the five arrows.

Let P be the one-round expectation operator. Its four weights have numerator a², ab, ba, b² and denominator (a+b)², where a=154,641 and b=95,359. Put S=10¹². For each of the five chains the supplied integer table H satisfies H(x)≤S and (PH)(x)≥H(x)+1 for every transient x, using boundary values +S, 0 and −S at win, tie and loss. The inequalities are checked by integer multiplication at every state. The five initial H-values, in arrow order, are shown below.

3,156,402     8,454,657     3,506,430     20,461,788     13,415,794

To see why these finite tables suffice, keep the same terminal boundary values and set J₀(x)=−S at transient states and Jₜ₊₁(x)=floor((PJₜ)(x)). Positive weights and rounding down give Jₜ≤SFₜ by induction. For 0≤t≤2S one also has Jₜ≥H+t−2S. At t=0 this follows from H≤S. The inductive bound holds likewise at absorbing successors because t−2S≤0. Averaging and using the unit slack above gives PJₜ≥H+1+t−2S; its integer right side survives rounding down. At t=2S this yields S·F(2S)≥H. All five starting entries are positive, proving the directed cycle. □

The horizon is a proof device, not a simulation length. The tables and every state transition are in the certificate; checking them does not require sampling, statistical inference or accepting a numerical tolerance.

## 3. What the conclusion does not say

The minimum length for five different profiles when every word must have the same length is 28 [1]. Our mixed lengths concern another question. A directed five-cycle also specifies only five comparisons, not all ten needed for a regular tournament of order five. The latter is not claimed here.

[[1] S. Riis (2026), Which coins admit cyclic races?, arXiv:2612.33153v1, §2.](https://arxiv.org/html/2612.33153v1#S2)

[[2] Riis, technical companion, programs and certificates for the source paper (Zenodo); these are not the new five-word certificate.](https://doi.org/10.5281/zenodo.25448693)

[[3] Original project repository accompanying Riis’s paper.](https://github.com/SR123/which-coins-admit-cyclic-races)

## What Lean checks

`History.lean:7–39   /   Score.lean:36–89`

Equivalence between full chronological histories and the suffix model; the integer-potential argument yielding a positive finite-horizon score.

`Main.lean:61–113   /   Win0.lean through Win4.lean`

Coin.riis_five_at_most_eleven certifies distinct profiles, lengths and five strict wins. It does not formalize the published impossibility result for lengths at most ten.

Lean 4.12.0 (dc2533473114), without Mathlib. A clean build was run from the packaged sources. Dependencies of the final claim: propext, Classical.choice and Quot.sound. No custom proof axiom or unproved placeholder is needed.

An independent exact elimination of the 440 state equations gives the smallest positive margin W−½ between 1.57853585 and 1.57853590 parts per million. This cross-check is not an assumption of the Lean proof.

### Reproduce

The certificate ZIP attached to this PDF (also supplied separately) contains Lean source, CHECK.md and a fresh build log. Open the PDF attachments panel or extract the full distribution. Toolchain:

[Lean 4.12.0 · official distribution](https://github.com/leanprover/lean4/releases/tag/v4.12.0)

## Em português

É como pedra, papel e tesoura, mas com cinco sequências de cara e coroa. Cada uma tem uma pequena vantagem contra a próxima; a última ganha da primeira. O exemplo mostra que 11 bits na sequência mais longa bastam. O fato de 10 não bastarem vem do trabalho anterior de Riis.

This note and its code were developed with AI assistance. A kernel certificate checks a formal statement; it does not establish priority or replace expert review of the model. The cited articles are sources, not public deposits of this manuscript.
