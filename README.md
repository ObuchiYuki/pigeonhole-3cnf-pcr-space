# A Linear Lower Bound on the PCR Monomial Space of the 3-CNF Pigeonhole Principle via Restriction to Graph Pigeonhole Principles

**For every field $\mathbb F$ and every constant $\Delta > 1$ there is $\gamma_\Delta > 0$ such that, for all large $n$ and all $m$ with $n < m \le \Delta n$, every polynomial calculus resolution (PCR) refutation of the standard 3-CNF version $\mathrm{EPHP}^m_n$ of the pigeonhole principle (the extended version of [FLNRT15, Definition 4.2]) over $\mathbb F$ has a configuration with at least $\gamma_\Delta n$ distinct monomials. This is a short consequence of known theorems via a restriction; we make no claim of priority. The proofs are on paper only.**

[![verify](https://github.com/ObuchiYuki/pigeonhole-3cnf-pcr-space/actions/workflows/verify.yml/badge.svg)](https://github.com/ObuchiYuki/pigeonhole-3cnf-pcr-space/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24971990.svg)](https://doi.org/10.5281/zenodo.24971990)

**Author:** Yuki Obuchi  
**First published:** 2026-12-08  
**DOI:** [10.5281/zenodo.24971990](https://doi.org/10.5281/zenodo.24971990) (all versions)  
**Status:** research note (not peer-reviewed). There is no Lean formalization; the proofs are on paper only. Developed with AI assistance and checked by AI models of two families; no human expert has reviewed the proofs.

## Setting

- **The formula.** $\mathrm{PHP}^m_n$ has variables $p_{i,j}$ ($i \in [m]$ pigeons, $j \in [n]$ holes), pigeon axioms $p_{i,1} \lor \dots \lor p_{i,n}$ and hole axioms $\lnot p_{i_1,j} \lor \lnot p_{i_2,j}$; there are no functionality axioms. $\mathrm{EPHP}^m_n$ ($n \ge 4$) replaces each pigeon axiom by the chain $y_{i,0} \land (\lnot y_{i,0} \lor p_{i,1} \lor y_{i,1}) \land \dots \land (\lnot y_{i,n-1} \lor p_{i,n} \lor y_{i,n}) \land \lnot y_{i,n}$ with new extension variables [FLNRT15, Definition 4.2 and (4.1)]. The results also hold for the two other written forms of this conversion, [FLMNV25, footnote 6] and [BN21, (7.1b)].
- **The proof system.** PCR over an arbitrary field, with twin variables $\bar x$, Boolean axioms $x^2 - x$ and $x + \bar x - 1$, axiom download, linear combination, multiplication by a variable, and erasure. No restriction on length, degree or reuse of axioms.
- **The measure.** The monomial space of a configuration is the number of distinct monomials occurring in it ([Bon17, (4.9)], the measure of [ABRW02]); the monomial space of a refutation is the maximum over its configurations. A lower bound for this measure is also a lower bound for monomial space counted with repetitions (the measure of [FLNRT15]) and, up to an additive constant 1, for total space.

## Results

| | Statement | How it is checked |
| :--- | :--- | :--- |
| **Theorem 1** | For every field $\mathbb F$ and real $\Delta > 1$ there are $\gamma_\Delta > 0$ and $n_0$ such that for all $n \ge n_0$ and $n < m \le \Delta n$, every PCR refutation of $\mathrm{EPHP}^m_n$ over $\mathbb F$ has monomial space (distinct monomials) at least $\gamma_\Delta n$. The same for the forms of [FLMNV25, footnote 6] and [BN21, (7.1b)]. $m = n + 1$ is included. | paper only; same-family and cross-family AI checks |
| **Proposition 2** | Restriction lemma: for a CNF $F$, its extended version $\tilde F$, and a partial assignment $\rho$ that leaves every clause of width $\ge 4$ satisfied or with at most 3 live literals, the extension variables can be replaced by constants and single literals so that a PCR refutation of $\tilde F$ of monomial space $s$ yields a semantic refutation of $F\vert_\rho$ of monomial space $\le s$ and a syntactic one of monomial space $\le s + 5$. | paper only; clause images checked by `verify.py` on random instances |
| Theorem 3.4 | For bipartite expanders with left degree $\le 3$ and right degrees between 2 and a constant $D$, the graph pigeonhole principle needs monomial space $\ge \lfloor \mu/4 \rfloor$ with $\mu = r(2 - \alpha)/(72D)$, in the semantic sense. | paper only, from two published theorems ([BG15, Theorem 3.5] and [BBG+17, Lemma 1.2]) and lemmas of [Bon17] cited by statement |
| Remark 5.1 | Upper bound $O(n)$ for all $m > n$ (from [FLNRT15, Section 4]); hence $\Theta(n)$ for $n < m \le \Delta n$. | paper only |

The constant $\gamma_\Delta$ is extremely small (for $K = 2$ the expansion constant $\gamma'$ of the union bound is below $10^{-200}$), and $\gamma_\Delta \to 0$ as $\Delta \to \infty$. [PROOF.md](PROOF.md) has the proofs; [STATEMENTS.md](STATEMENTS.md) lists every statement with its check level.

## The idea

1. **Restriction and substitution (Lemmas 2.1, 2.2).** Keep two or three holes for each pigeon, according to a bipartite graph $G$ of left degree 2 or 3. Then each extension variable $y_{i,j}$ can be replaced by a constant or a single literal: true before the first kept hole $a$, the literal $\lnot p_{i,a}$ between $a$ and $b$, the literal $p_{i,c}$ between $b$ and $c$, false afterwards. Every clause of $\mathrm{EPHP}^m_n$ becomes true, a clause containing a variable and its negation, a hole axiom of $G$-PHP, or (once per pigeon) the pigeon axiom of $G$-PHP. Because twins go to complementary literals, the Boolean axioms are preserved, and the map sends PCR refutations to semantic refutations of $G$-PHP without increasing the number of distinct monomials. With four kept holes no such substitution exists (Remark 2.3), which is why left degree 3 is needed.
2. **Graph pigeonhole principle (Section 3).** For bipartite expanders with left degree at most 3 and right degrees between $K \ge 2$ and $3K$, the method of Bonacina and Galesi [BG15] with the Hall-type lemma for VW-matchings of Bennett, Bonacina, Galesi, Huynh, Molloy and Wollan [BBG+17], along the lines of [Bon17, Chapters 6 and 7], gives linear monomial space. The bounded right degree is chosen so that the argument can be written in a short self-contained form; such graphs exist by a union bound over random half-edge bijections (Proposition 3.1).
3. **Number of pigeons (Lemma 4.1).** A refutation of $\mathrm{EPHP}^{m'}_n$ is a refutation of $\mathrm{EPHP}^m_n$ for $m' \le m$, so it suffices to treat $m = Kn$ with $K = \max(2, \lceil \Delta \rceil)$.

## Where this sits

- **Questions in the literature.** The PCR space of the 3-CNF version of the pigeonhole principle is stated as open in [FLNRT15, Section 1.2.4] ("remains open") and in Section 8, item 1 there; as [Nor15, Open Problem 3] and [BN21, Open Problem 7.9]; and [LMNV25, Section 4] writes that the only known lower bounds for this formula incur a square root loss compared with the wide formula. The passages are quoted in Section 1.3 of [PROOF.md](PROOF.md). Theorem 1 gives a linear lower bound in the range $n < m \le \Delta n$.
- **Known bounds.** For the wide formula the PCR monomial space is $\Omega(n)$ [ABRW02]. For the 3-CNF version, PC (without twin variables) space is $\Theta(n)$ for $m = n + 1$ [FLNRT15, Theorem 1.2]; for PCR the bound we found in the literature is of order $\sqrt n$, from the width-to-space relation of [GKT25]. Linear PCR monomial space bounds for 3-CNF formulas are known for random 3-CNFs [BBG+17] and are stated for graph pigeonhole principles over random left-3-regular graphs in [Bon17, Theorem 7.4].
- **Status of the statement.** The statement is a consequence of known theorems: a restriction with a literal substitution (Proposition 2, elementary), and the published lower-bound method for graph pigeonhole principles applied to a suitable class of graphs. In our search (web keyword searches, citing-paper lists of [FLNRT15] in two bibliographic indexes, and recent publication lists) we did not find this statement, or a linear PCR space lower bound for these formulas, in the literature. The search did not cover Google Scholar citation lists, the 2026 ECCC listing, or the full text of the journal version of [BG15]. This does not establish priority, and we make no claim of priority.
- **Relation to [FLMNV25].** [FLMNV25, Section 9] write that they believe the tools of [BG15] cannot give non-constant space lower bounds for this formula, while it is natural to suspect that it is hard for PCR space. This note does not construct a family in the sense of [BG15] on the variables of $\mathrm{EPHP}^m_n$ itself and does not contradict any theorem of [FLMNV25]; the family lives on the variables of the graph pigeonhole principle after the restriction (Remark 5.5).

## Scope and limits

- Nothing is claimed for $m/n \to \infty$: $\gamma_\Delta$ decays with $\Delta$, and restrictions cannot lower the ratio of pigeons to holes (Remark 5.2).
- Nothing is claimed for the functional pigeonhole principle, for ordering principles, or for Tseitin formulas. The lower bounds known to us for the PCR space of those formulas in their 3-CNF or bounded-degree versions are not changed by this note (Remarks 5.3, 5.4).
- The constant $\gamma_\Delta$ is extremely small and $n_0$ is very large; they are not optimized.
- The lemmas of [Bon17] used in Section 3 (Lemmas 6.9 to 6.12 and Lemma 7.1) are cited by statement, not reproved. Theorems A and B are published theorems used as black boxes.
- Proposition 2 by itself gives no bound; it is useful only when the restricted formula is known to be hard (Remark 5.8).

## Verifier

[verify.py](verify.py) uses only the Python standard library (3.10+) and exact integer and rational arithmetic (floating point only for the order of magnitude of $\gamma'$ and the union-bound inequality of Proposition 3.1). It checks:
- the three 3-CNF encodings (clause counts, widths, the substitutions relating them, and the inclusion of Lemma 4.1) for small $n$, $m$;
- Lemma 2.1 and Remark 2.4: the images of all clauses and Boolean axioms under the substitution, for every choice of 2 or 3 holes, $4 \le n \le 14$ (24 with `--deep`), all three forms and both substitutions for degree 2; and the hole axioms of complete small $\mathrm{EPHP}^m_n$;
- Lemma 2.2 (no increase in the number of distinct monomials) on random configurations; Remark 2.3 for $n = 4$ by exhaustive search; Proposition 2 on random clauses and restrictions; the five monomials of the derivations in the proof of Proposition 2;
- the families $A_v$ of Theorem 3.4 on small graphs, the degree properties and exact probability bounds of Proposition 3.1 for small parameters, and the arithmetic of Proposition 3.2, Theorem 3.4 and the proof of Theorem 1 with $\alpha = 199/100$;
- unsatisfiability of small graph pigeonhole principles by brute force.

It checks small instances and constants, not the theorems; in particular it does not compute proof space.

```sh
python3 verify.py          # a few seconds
python3 verify.py --deep   # larger n and more random instances
```

## How it was checked

- The derivation, the write-up and the verifier were developed with AI assistance (Claude by Anthropic).
- Each step of the proof was checked by AI models of two different families: adversarial checks by the same family, and a cross-family check by Gemini (Google). The write-up had one referee-type check by each family; some small wording changes made after the cross-family check of the write-up have not been checked again (listed in [STATEMENTS.md](STATEMENTS.md)).
- There is no Lean formalization; the proofs are on paper only.
- No human expert has reviewed the proofs, and the note is not peer-reviewed.

## References

- [ABRW02] M. Alekhnovich, E. Ben-Sasson, A. A. Razborov, A. Wigderson. Space complexity in propositional calculus. SIAM J. Comput. 31(4) (2002) 1184–1211. doi:10.1137/S0097539700366735.
- [BBG+17] P. Bennett, I. Bonacina, N. Galesi, T. Huynh, M. Molloy, P. Wollan. Space proof complexity for random 3-CNFs. Information and Computation 255 (2017) 165–176. doi:10.1016/j.ic.2017.06.003. (Earlier version: arXiv:1503.01613.)
- [BG15] I. Bonacina, N. Galesi. A framework for space complexity in algebraic proof systems. J. ACM 62(3), Article 23 (2015). doi:10.1145/2699438.
- [BN21] S. Buss, J. Nordström. Proof complexity and SAT solving. Chapter 7 in: Handbook of Satisfiability, 2nd edition, IOS Press, 2021, 233–350. doi:10.3233/FAIA200990.
- [Bon17] I. Bonacina. Space in Weak Propositional Proof Systems. Springer, 2017. doi:10.1007/978-3-319-73453-8.
- [FLMNV25] Y. Filmus, M. Lauria, M. Mikša, J. Nordström, M. Vinyals. Towards an understanding of polynomial calculus: new separations and lower bounds. Theory of Computing 21, Article 4 (2025). doi:10.4086/toc.2025.v021a004.
- [FLNRT15] Y. Filmus, M. Lauria, J. Nordström, N. Ron-Zewi, N. Thapen. Space complexity in polynomial calculus. SIAM J. Comput. 44(4) (2015) 1119–1153. doi:10.1137/120895950.
- [GKT25] N. Galesi, L. A. Kołodziejczyk, N. Thapen. Polynomial calculus space and resolution width. Theory of Computing 21, Article 6 (2025). doi:10.4086/toc.2025.v021a006.
- [LMNV25] M. Lauria, M. Mikša, J. Nordström, M. Vinyals. A simplified proof for the monomial space complexity of random 4-CNF formulas in polynomial calculus. Manuscript dated 2025-12-29; to appear in Theory of Computing.
- [Nor15] J. Nordström. On the interplay between proof complexity and SAT solving. ACM SIGLOG News 2(3) (2015) 19–44.

## How to cite

Use GitHub's "Cite this repository" button, or see [CITATION.cff](CITATION.cff).

> Yuki Obuchi. *A Linear Lower Bound on the PCR Monomial Space of the 3-CNF Pigeonhole Principle via Restriction to Graph Pigeonhole Principles.* Research note, 2026. Zenodo. https://doi.org/10.5281/zenodo.24971990. https://github.com/ObuchiYuki/pigeonhole-3cnf-pcr-space

## Acknowledgments

The argument, the proofs, the write-up and the verifier were drafted and checked with the help of AI assistants: Claude by Anthropic (drafting, proof search, checks) and Gemini by Google (independent cross-family checks).

## License

Code (`verify.py`): [MIT](LICENSE). Text (README, PROOF.md, STATEMENTS.md, `paper/`): [CC BY 4.0](LICENSE-docs).
