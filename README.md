# The noncommutative Stone-Weierstrass question: a lower bound in ZFC

**Fırat Mıhcı** · Mihci AI Studios LLC
**AI contributions** · OpenAI GPT-6.3 Astra (development of the proofs, referee sessions, Lean code) · Anthropic Claude (audits, Lean builds, manuscript)

[Paper (PDF)](Mihci-Stone-Weierstrass-Radon-Bound.pdf) · [LaTeX source](main.tex) · [Lean 4 development (conditional)](lean/) · [Earlier paper [M]](https://github.com/firatmihci/stone-weierstrass-density)

Kaplansky asked in 1951 whether a C\*-subalgebra B of a unital C\*-algebra A, with 1 in B, that separates the pure states of A must be all of A. M. Kennedy's preprint [hexagon:2612.06411](https://hexagonmath.org/abs/2612.06411) (23 December 2026, unrefereed) answers the general question in the negative, with an example of density continuum. T. Zhang's preprint [hexagon:2611.01252](https://hexagonmath.org/abs/2611.01252) (unrefereed) claims a positive answer in the separable case, in a more general form. This paper is about the sizes in between. It does not claim to answer the general question.

## Result

Let m_Rad be the least infinite cardinal κ such that some compact Hausdorff space of weight at most κ that carries a Radon probability measure is covered by at most κ closed null sets. Then ℵ1 ≤ m_Rad ≤ 2^ℵ0.

**Theorem 8.3 (ZFC).** If B separates the pure states of A and the density of B is less than m_Rad, then B = A. There is no restriction on A. Equivalently, the least density sw of B in a proper separating inclusion satisfies sw ≥ m_Rad.

The earlier preprint [M] ([SSRN 7862819](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7862819)) obtained this conclusion for nuclear B, and for general B only conditionally on an unrefereed theorem of Marrakchi and under an additional set-theoretic hypothesis. The proof given here uses neither. Its main new step is an exclusion lemma, proved by a random construction that produces a single Radon probability law on a compact space of completely positive maps.

The theorem is a lower bound for the least density of a counterexample. It says nothing about subalgebras of density at least m_Rad, and it does not determine sw in ZFC. Under CH, m_Rad = ℵ1 and the theorem is the separable case.

To our knowledge, Theorem 8.3 has not appeared before in this generality (separable case: Zhang; special cases: [M]). The literature search was made on 25 December 2026 by an AI system with web search. It covered arXiv titles and abstracts, Hexagon, the web, problem lists and GitHub. It did not cover MathSciNet, zbMATH, Google Scholar, citation indices, the full texts of arXiv papers or MathOverflow directly.

## Status

This is a preprint. It has not been refereed and **no human expert has checked it**. The argument was written up by GPT-6.3 Astra. Two further GPT-6.3 Astra referee sessions, which had not seen the write-up, checked it and found no mathematical gap. An earlier review round found a gap in one of the facts supplied to the model; it was repaired, and a further session confirmed the repair. Anthropic's Claude audited the text and recomputed a number of the displayed identities. An AI referee session is not an independent verification. The proof uses results of the earlier preprint [M], which has not been refereed. Corrections are very welcome; please open an issue.

## Lean 4 development

[lean/](lean/) proves a **conditional** form of Theorem 8.3: it derives B = A from sixteen explicitly stated hypotheses and verifies none of them. It has 2,594 lines and 59 theorems, no `sorry` and no axiom declarations. The final theorem `Kaplansky.R151.theorem83R` depends only on `propext`, `Classical.choice` and `Quot.sound`. It is not a formal verification of Theorem 8.3. [lean/README.md](lean/README.md) lists what is assumed and what is proved.

```sh
cd lean
lake exe cache get
lake build
lake env lean Check.lean
```

## Contributions

Fırat Mıhcı selected the problem, set the direction of the work and its mathematical architecture, and directed the verification: he required every claimed proof to be checked by new, hostile AI referee sessions that had not seen it, asked for the repeated reviews that found and repaired a gap in one of the supplied facts, and asked for the formalization in Lean 4. The author takes responsibility for the text. The arguments and computations were produced by AI systems: OpenAI's GPT-6.3 Astra developed them and wrote the Lean code, further GPT-6.3 Astra sessions refereed them, and Anthropic's Claude audited them, built and checked the Lean code and wrote the manuscript.

Text and PDF: CC BY 4.0.
