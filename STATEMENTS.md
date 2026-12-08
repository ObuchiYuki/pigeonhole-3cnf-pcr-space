# Statements and check levels

Check levels are written "same-family k / cross-family m". They count independent checks of the written proofs by AI models, as recorded in the author's checking notes:
- same-family: checkers built on the same model family as the derivers (Claude by Anthropic);
- cross-family: a checker built on a different model family (Gemini by Google).

No statement has been peer-reviewed or read by a human expert. There is no Lean formalization; every statement is proved on paper only. `verify.py` checks small instances and constants (see [README.md](README.md#verifier)).

Setting for every statement: PCR with twin variables over an arbitrary field $\mathbb F$; monomial space counts distinct monomials; $\mathrm{EPHP}^m_n$ is the extended version of $\mathrm{PHP}^m_n$ of [FLNRT15, Definition 4.2] (no functionality axioms).

## Main statements

| # | Statement | Paper check | Machine check |
|---|---|---|---|
| Theorem 1 | $\mathrm{MSp}(\pi) \ge \gamma_\Delta n$ for every PCR refutation $\pi$ of $\mathrm{EPHP}^m_n$, $n \ge n_0$, $n < m \le \Delta n$; also for the forms of [FLMNV25, footnote 6] and [BN21, (7.1b)] | restriction, space and number of pigeons: same 1 / cross 1; the lower bound for the graph pigeonhole principle (Section 3): same 1 / cross 1; the written proof as a whole: same 1 / cross 1 (referee-type checks of the write-up) | constants and small instances only |
| Proposition 2 | restriction lemma for extended versions; semantic refutation of space $\le s$, syntactic of space $\le s + 5$ | same 1 / cross 1 (the constant 5: same 1 / cross 1) | random instances of the clause images; the five monomials |

## Supporting statements

| # | Statement | Paper check | Machine check |
|---|---|---|---|
| Lemma 2.1 | clause and axiom images under $\rho_G$ (degrees 2 and 3) | same 2 or more / cross 1 | all hole choices, $4 \le n \le 14$ |
| Lemma 2.2 | $\rho_G$ maps PCR refutations to $I_G$-semantic refutations without increasing $\mathrm{MSp}$ | same 1 / cross 1 (the cross-family check also mapped a refutation of $\mathrm{EPHP}^5_4$ with 14850 steps by machine over $\mathbb Q$ and $\mathbb F_2$) | random configurations |
| Remark 2.3 | no substitution works for four kept holes | same 1 / cross 1 | exhaustive for $n = 4$ |
| Remark 2.4 | the other two forms of the conversion | same 1 / cross 1 (the case of [BN21, (7.1b)] with a pigeon of degree 2 was added after a same-family check and confirmed by the cross-family check) | all three forms, $4 \le n \le 14$ |
| Remark 2.5 | Lemma 2.2 for semantic refutations of $\mathrm{EPHP}^m_n$ | same 1 | no |
| Proposition 3.1 | existence of the graphs (degrees, expansion) | same 1 / cross 1 | degree properties on random bijections; exact probability bounds for small parameters; order of magnitude of $\gamma'$ |
| Proposition 3.2 | Cover wins for bounded right degree | same 1 / cross 1 | arithmetic with $\alpha = 199/100$ |
| Theorem 3.4 | lower bound for the graph pigeonhole principle | same 1 / cross 1 | the families $A_v$ on small graphs; arithmetic |
| Lemma 4.1 | fewer pigeons | same 1 / cross 1 | clause inclusion for small $m$, $n$ |
| Remark 5.1 | upper bound $O(n)$ for all $m > n$ | same 1 / cross 1 (the cross-family check compared the citation with the source) | no |

## External results used

| # | Source | Use |
|---|---|---|
| Theorem A | [BG15, Theorem 3.5], in the form [Bon17, Theorem 4.2] | black box; its proof was also read by one checker of each family |
| Theorem B | [BBG+17, Lemma 1.2], in the form [Bon17, Theorem 6.1] | black box; its proof was also read by one checker of each family |
| (L1)–(L4) | [Bon17, Lemmas 6.9–6.12] | cited by statement; the application of their hypotheses is checked as part of Proposition 3.2 |
| Lemma 3.3 | [Bon17, Lemma 7.1] | cited by statement; its hypotheses are verified in the proof of Theorem 3.4 |

## Changes after the last checks

The write-up had two referee-type checks (same-family 1, cross-family 1); both found no error in the proof of Theorem 1, and the cross-family check also found none in the proof of Proposition 2. The points they raised were incorporated. The following small changes, made after the cross-family check of the write-up as it recommended, have not been checked again: the positive-integer quantifiers on $r$ and $D$ in Proposition 3.2, on $r$ in Theorem 3.4 and on $\mu$ in Lemma 3.3; the floor form $\lfloor r/4 \rfloor$ in Theorem A and the corresponding last line of the proof of Theorem 3.4; and $D = 3K$ in the remark after Theorem 3.4 and in the proof of Theorem 1. None of them changes the statement of Theorem 1.
