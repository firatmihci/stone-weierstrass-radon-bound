# Lean 4 development for Theorem 8.3 (conditional)

Lean 4.37.0 (`lean-toolchain`), Mathlib commit `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`, pinned in `lake-manifest.json`. Do not run `lake update`: it would move Mathlib to a newer commit.

The files are in `SwLean/R151/`: Base (634 lines), Columns (84), Elementary (258), Framework (277), Inputs (484), Inputs2 (687), Returns (112) and Sparse (58). Together they have 2,594 lines and 59 theorems, with no `sorry`, no `admit` and no axiom declarations.

## The final theorem

`Kaplansky.R151.theorem83R` (Inputs2.lean, line 674) concludes `B = ⊤` for every closed `StarSubalgebra ℂ A` of a unital C\*-algebra `A` that separates the pure states and has density bounded by an infinite cardinal `k` with `k < m`, where `m` satisfies `RadonLower m`. It takes sixteen hypotheses:

Red, Purity, Compact22, Columns25, Polar29, BuildLaw, IdentifyR, Universal, Stabilize, InvariantR, SemifiniteR, IIIoneR, ExhaustR, Amplify, Glue, Fixing.

As described in the section "Lean development" of the paper, they fall into four groups:

- five results of the earlier preprint [M]: Lemma 2.2, Lemmas 2.5-2.6, Lemma 3.3, Lemma 4.3, and Proposition 4.9 together with the cluster step of 8.1;
- three standard facts: the universal representation, the compactness of the space of extensions in 2.2, and the weight bound for the state space S(A) together with the identification of completely positive minorants with scalar ones in 2.3;
- three steps of the paper: the polar completion in 2.9, the stabilization of 4.1-4.2 and the compressions of 8.2;
- five statements that carry the new analysis: 2.4-2.5, 2.7-2.13 (a single Radon law under which every defect event is null), Section 5, Section 6 together with the type classification of 8.1, and Section 7.

The comments and docstrings next to the definitions name the corresponding places in the paper. Every hypothesis except the universal representation and the compressions of 8.2 is assumed only for separating inclusions of bounded density.

## What Lean proves

Lean checks how the hypotheses combine: the reductions of 1.1 and 1.4, the assembly of 2.1 and of 8.3, the split by stage type in 8.1 and the use of 2.1 at stabilized pairs. It proves outright: the closing estimate of 2.5; the four composition rules of 2.6, the nonemptiness and continuity of the column and unitary actions given the output of 2.4-2.5, and the common-return argument built on them; estimate (6) of 2.9; the compactness of S(A) and the closedness of the sets of states that have a positive minorant with centred defect at least a given threshold; the push-forward and covering steps of 2.13, carried out on S(A) instead of the space of extensions; the non-purity of χ in 2.14; the support projection of 1.4; and the type I case, derived from the compressions of 8.2.

## What Lean does not prove

- Lean verifies none of the sixteen hypotheses.
- The hypotheses for 2.4-2.5 (`Columns25`) and for 2.7-2.13 (`BuildLaw`) are implied by Lemma 2.1 itself: if 2.1 holds, their premises are never met. For Section 2 the development therefore checks how Lemma 2.1 is assembled; it is not evidence that 2.1 holds.
- The match between the Lean encodings and the notions of the paper was checked by AI auditors by reading, not in Lean. These encodings are the bidual as a bicommutant in an amply multiple representation, the representation of the corner, its commutant and the countable group of 2.4, accessibility, genuine and good stages, escape, stabilized transfer, invariant extensions, and type III₁ as approximate transitivity.

The development shows that the argument is correctly assembled from these parts. It is not a formal verification of Theorem 8.3.

## Building

```sh
lake exe cache get
lake build
lake env lean Check.lean
```

The last command prints the axioms used by `theorem83R` (`propext`, `Classical.choice`, `Quot.sound`) and its full statement. The build needs several GB of memory.

The Lean code was written by OpenAI's GPT-6.3 Astra; Anthropic's Claude built it, made a few small corrections and audited it for vacuous hypotheses.
