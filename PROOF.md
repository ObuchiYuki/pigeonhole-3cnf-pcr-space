# A linear lower bound on the PCR monomial space of the 3-CNF pigeonhole principle via restriction to graph pigeonhole principles

This note records a short consequence of known theorems, obtained by a restriction. The derivations were developed with AI assistance and checked by AI models of two different families (see [STATEMENTS.md](STATEMENTS.md)); they have not been peer-reviewed or read by a human expert. There is no Lean formalization; the proofs are on paper only. Citations are listed at the end of this file.

## 1. Introduction

### 1.1 Formulas

We follow [FLNRT15, Section 4].

**Definition 1.1** ([FLNRT15, Definition 4.1]). The pigeonhole principle formula $\mathrm{PHP}^m_n$ is the formula over variables $\{p_{i,j} : i \in [m], j \in [n]\}$, where $[m]$ is the set of pigeons and $[n]$ the set of holes, consisting of the clauses

- $p_{i,1} \lor p_{i,2} \lor \dots \lor p_{i,n}$ for all $i \in [m]$ (pigeon axioms),
- $\lnot p_{i_1,j} \lor \lnot p_{i_2,j}$ for all $i_1 \ne i_2 \in [m]$ and all $j \in [n]$ (hole axioms).

There are no functionality axioms $\lnot p_{i,j_1} \lor \lnot p_{i,j_2}$; the formula with these axioms added is the functional pigeonhole principle $\mathrm{FPHP}^m_n$ ([FLNRT15, Definition 7.2]) and is not treated here.

**Definition 1.2** ([FLNRT15, Definition 4.2]). The extended version of a clause $C = a_1 \lor a_2 \lor \dots \lor a_w$, $w > 3$, is the set of clauses

$$\{y_0\} \cup \{\lnot y_{j-1} \lor a_j \lor y_j : 1 \le j \le w\} \cup \{\lnot y_w\}$$

with $w + 2$ clauses, where $y_0, \dots, y_w$ are new variables (extension variables). A clause with at most three literals is its own extended version. The extended version of a CNF formula is the union of the extended versions of its clauses, with distinct extension variables for distinct clauses.

For $n \ge 4$ we write $\mathrm{EPHP}^m_n$ for the extended version of $\mathrm{PHP}^m_n$. The extension variables of the pigeon axiom of pigeon $i$ are $y_{i,0}, \dots, y_{i,n}$, and this axiom is replaced by ([FLNRT15, (4.1)])

$$y_{i,0} \land (\lnot y_{i,0} \lor p_{i,1} \lor y_{i,1}) \land (\lnot y_{i,1} \lor p_{i,2} \lor y_{i,2}) \land \dots \land (\lnot y_{i,n-1} \lor p_{i,n} \lor y_{i,n}) \land \lnot y_{i,n}.$$

The hole axioms have width 2 and are unchanged.

Two other ways of writing the conversion occur in the literature. In [FLMNV25, footnote 6] the clause $a_1 \lor \dots \lor a_k$ is replaced by $(a_1 \lor y_1) \land (\lnot y_1 \lor a_2 \lor y_2) \land \dots \land (\lnot y_{k-1} \lor a_k)$; this is the form above with $y_0 = 1$ and $y_k = 0$ substituted. In [BN21, (7.1b)] it is replaced by $(a_1 \lor a_2 \lor y_2) \land (\lnot y_{j-1} \lor a_j \lor y_j)_{3 \le j \le w-2} \land (\lnot y_{w-2} \lor a_{w-1} \lor a_w)$; this is the previous form with, in addition, $y_1 = \lnot a_1$ and $y_{w-1} = a_w$ substituted, up to two tautological clauses. The statements of this note hold for all three forms (Remark 2.4).

### 1.2 Proof system and space

Polynomial calculus resolution (PCR) over a field $\mathbb{F}$ works in the ring $\mathbb{F}[V \cup \bar V]$, where every variable $x \in V$ has a twin variable $\bar x$. We use the convention of [Bon17, Section 4.1]: the value 1 stands for true, and a clause with positive literals $x \in P_+$ and negative literals $\lnot z$ for $z \in P_-$ is encoded by the single monomial $\prod_{x \in P_+} \bar x \cdot \prod_{z \in P_-} z$. The Boolean axioms are $x^2 - x$, $\bar x^2 - \bar x$ and $x + \bar x - 1$ for all $x \in V$ (whether $\bar x^2 - \bar x$ is included makes no difference below). A PCR refutation of a CNF formula is a sequence of configurations (finite sets of polynomials) $M_0 = \emptyset, M_1, \dots, M_\ell$ with $1 \in M_\ell$, in which each $M_t$ arises from $M_{t-1}$ by downloading the encoding of a clause of the formula or a Boolean axiom, by adding a linear combination of polynomials of $M_{t-1}$ or the product of a polynomial of $M_{t-1}$ with a variable, or by erasing polynomials.

The monomial space $\mathrm{MSp}(M)$ of a configuration is the number of distinct monomials occurring in the polynomials of $M$, and $\mathrm{MSp}(\pi) = \max_t \mathrm{MSp}(M_t)$ ([Bon17, (4.9)]; this is the measure of [ABRW02]). In [FLNRT15] the value 0 stands for true and monomials are counted with repetitions ([FLNRT15, Definitions 2.8 to 2.10 and footnote 4]). Exchanging $x$ and $\bar x$ for all variables translates one convention into the other, and counting with repetitions can only give a larger number, so a lower bound for the number of distinct monomials is also a lower bound for the measure of [FLNRT15] and, up to an additive constant 1, for total space (the total number of occurrences of variables, [Bon17, (4.12)]; the constant monomial has no variable). The lower bounds below are proved for the semantic refutations of the next definition, in which all consequences of the Boolean axioms are free; in particular they do not depend on which Boolean axioms are taken as primitive.

**Definition 1.3** ([Bon17, Definition 4.2]). Let $P$ be an unsatisfiable set of polynomials and $I$ an ideal in $\mathbb{F}[V]$ (here $V$ denotes the full set of variables, twins included). An $I$-semantic polynomial calculus refutation of $P$ is a sequence of sets of polynomials $\pi = (M_0, \dots, M_\ell)$ with $M_0 = \emptyset$, $1 \in M_\ell$ and, for all $t \le \ell$, $M_t \subseteq \langle M_{t-1} \rangle + I + \langle p \rangle$ for some $p \in P$. Here $\langle S \rangle$ is the ideal generated by $S$.

**Definition 1.4** ([Bon17, Section 7.3]). Let $G$ be a bipartite graph with parts $L(G)$ (pigeons) and $U(G)$ (holes), $|L(G)| > |U(G)|$. The graph pigeonhole principle $G$-$\mathrm{PHP}$ has variables $x_{uv}$ for the edges $\{u, v\}$ of $G$, hole axioms $\lnot x_{uv} \lor \lnot x_{u'v}$ for distinct edges at the same hole $v$, and pigeon axioms $\bigvee_{v \in N(u)} x_{uv}$ for $u \in L(G)$. Its polynomial encoding $P_{G\text{-PHP}}$ consists of the hole monomials $x_{uv} x_{u'v}$, the pigeon monomials $m_u = \prod_{v \in N(u)} \bar x_{uv}$, and the Boolean axioms $x_{uv}^2 - x_{uv}$ and $x_{uv} + \bar x_{uv} - 1$ (as in [Bon17, (7.11)]). We write $I_G$ for the ideal generated by the hole monomials and the Boolean axioms. $\mathrm{PHP}^m_n$ is $G$-$\mathrm{PHP}$ for the complete bipartite graph.

Note that $\bar x^2 - \bar x$ and $x \bar x$ belong to the ideal generated by the Boolean axioms over every field: $x \bar x = x (x + \bar x - 1) - (x^2 - x)$ and $\bar x^2 - \bar x = \bar x (x + \bar x - 1) - x \bar x$.

### 1.3 What the literature says

For the wide formula $\mathrm{PHP}^m_n$, $m > n$, the PCR monomial space is $\Omega(n)$ [ABRW02] (quoted as [FLNRT15, Theorem 4.3]). For the 3-CNF version, [FLNRT15, Theorem 1.2] shows that the space in polynomial calculus without twin variables (PC) is $\Theta(n)$ for $m = n + 1$, and explains ([FLNRT15, Section 1.2.2]) why the proof for PCR of [ABRW02] does not transfer. The PCR question has been stated as open, or the known lower bounds have been described as of square-root type, in the following places.

- [FLNRT15, Section 1.2.4]: "we still do not know any lower bounds for 3-CNF formulas. In particular, the PCR space complexity of the '3-CNF version' [$\mathrm{EPHP}^m_n$ in our notation] of the pigeonhole principle formulas remains open." And [FLNRT15, Section 8, item 1]: "Show lower bounds on PCR space for Tseitin formulas over expanders and for FPHP formulas (or even extended versions of the PHP formulas, which might be a strictly easier problem in view of the results in section 7)."
- [Nor15, Open Problem 3]: "Prove that PHP formulas require large monomial space in polynomial calculus even when converted to 3-CNF."
- [BN21, Section 7.5.5 and Open Problem 7.9]: "These formulas have wide axioms, however, and if one applies the 3-CNF conversion from (7.1a) to (7.1b) the lower bound proof breaks down." "Open Problem 7.9. Prove that pigeonhole principle formulas require large monomial space in polynomial calculus even when converted to 3-CNF."
- [LMNV25, Section 4]: "... the only known lower bounds on polynomial calculus space for the canonical 3-CNF version of these formulas are those that follow from the resolution width lower bounds together with the results by Galesi, Kołodziejczyk, and Thapen [18], which incurs a square root loss comparing to the results known for the original formulas."

The result referred to in the last quotation is [GKT25]: for $k$-CNF formulas, PCR monomial space is at least of the order of the square root of resolution width ([GKT25, Abstract and Theorem 6.4]).

Linear monomial space lower bounds for 3-CNF formulas in PCR are known for random 3-CNF formulas [BBG+17], and for the graph pigeonhole principle over random bipartite graphs of left degree 3 this is stated as [Bon17, Theorem 7.4]. The present note combines the method behind these results with a restriction of $\mathrm{EPHP}^m_n$.

### 1.4 Statements

**Theorem 1.** Let $\mathbb{F}$ be a field and $\Delta > 1$ a real constant. There are a constant $\gamma_\Delta > 0$ and an integer $n_0$ such that for all $n \ge n_0$ and all integers $m$ with $n < m \le \Delta n$, every PCR refutation $\pi$ of $\mathrm{EPHP}^m_n$ over $\mathbb{F}$ satisfies $\mathrm{MSp}(\pi) \ge \gamma_\Delta n$, where $\mathrm{MSp}$ counts distinct monomials. The same holds if $\mathrm{EPHP}^m_n$ is replaced by the 3-CNF version of $\mathrm{PHP}^m_n$ in the form of [FLMNV25, footnote 6] or of [BN21, (7.1b)].

Consequently the same bound holds for monomial space counted with repetitions and, up to an additive constant 1, for total space. The case $m = n + 1$ is included. Together with the known linear upper bound (Remark 5.1) the PCR monomial space of $\mathrm{EPHP}^m_n$ is $\Theta(n)$ in this range of $m$.

The elementary part of the proof is the following general statement.

**Proposition 2** (restriction lemma for extended versions). Let $F$ be a CNF formula without repeated literals in a clause, and $\tilde F$ its extended version (Definition 1.2). Let $\rho$ be a partial assignment of constants to the variables of $F$ such that every clause of $F$ of width at least 4 either is satisfied by $\rho$ or has at most 3 literals not falsified by $\rho$. Then there is a substitution $\tau$ of the extension variables by constants and by single literals of $F$ such that every PCR refutation of $\tilde F$ with monomial space $s$ yields a refutation of the restricted formula $F|_\rho$ with monomial space at most $s$ in the semantic sense of Definition 1.3, with $I$ the ideal generated by the Boolean axioms, and a (syntactic) PCR refutation of $F|_\rho$ with monomial space at most $s + 5$.

Theorem 1 follows from the special case of Proposition 2 for $\mathrm{PHP}^m_n$ (Lemmas 2.1 and 2.2 below, which keep the hole axioms in the ideal) and from a lower bound for $G$-$\mathrm{PHP}$ over suitable graphs (Theorem 3.4).

## 2. The restriction

### 2.1 The substitution for the pigeonhole principle

Let $G$ be a bipartite graph with pigeons $[m]$ and holes $[n]$, $n \ge 4$, in which every pigeon has degree 2 or 3. We identify the variable $x_{ij}$ of $G$-$\mathrm{PHP}$ with $p_{i,j}$. For a pigeon $i$ of degree 3 let $a < b < c$ be its holes; for a pigeon of degree 2 let $a < b$ be its holes (we suppress the index $i$). Define a homomorphism of $\mathbb{F}$-algebras $\rho_G : \mathbb{F}[V \cup \bar V] \to \mathbb{F}[X \cup \bar X]$, where $V$ is the set of variables of $\mathrm{EPHP}^m_n$ and $X$ the set of edge variables of $G$, by its values on pairs (variable, twin):

- $(p_{i,j}, \bar p_{i,j}) \mapsto (p_{i,j}, \bar p_{i,j})$ if $\{i, j\}$ is an edge of $G$, and $\mapsto (0, 1)$ otherwise;
- for a pigeon of degree 3: $(y_{i,j}, \bar y_{i,j}) \mapsto (1, 0)$ for $0 \le j < a$; $\mapsto (\bar p_{i,a}, p_{i,a})$ for $a \le j < b$; $\mapsto (p_{i,c}, \bar p_{i,c})$ for $b \le j < c$; $\mapsto (0, 1)$ for $c \le j \le n$;
- for a pigeon of degree 2: $(y_{i,j}, \bar y_{i,j}) \mapsto (1, 0)$ for $0 \le j < a$; $\mapsto (\bar p_{i,a}, p_{i,a})$ for $a \le j < b$; $\mapsto (0, 1)$ for $b \le j \le n$.

In words: before the hole $a$ the extension variable is true, between $a$ and $b$ it is the literal $\lnot p_{i,a}$, between $b$ and $c$ it is the literal $p_{i,c}$, and from $c$ on it is false.

**Lemma 2.1.** Under $\rho_G$, the encoding of every clause of $\mathrm{EPHP}^m_n$ and every Boolean axiom is mapped to $0$, to a multiple of some $x \bar x$ with $x \in X$, to a Boolean axiom of $G$-$\mathrm{PHP}$ (or to $\bar x^2 - \bar x$, which lies in the ideal they generate), to a hole monomial of $G$-$\mathrm{PHP}$, or to a pigeon monomial of $G$-$\mathrm{PHP}$. Every pigeon monomial $m_i$ of $G$-$\mathrm{PHP}$ is the image of exactly one clause, the chain clause of pigeon $i$ with index $j = b$.

*Proof.* Boolean axioms. Every pair $(v, \bar v)$ is mapped to $(1, 0)$, $(0, 1)$, $(x, \bar x)$ or $(\bar x, x)$ with $x \in X$. Hence the images of $v + \bar v - 1$ and $v^2 - v$ are $0$, a Boolean axiom of $G$-$\mathrm{PHP}$, or $\bar x^2 - \bar x$, which lies in the ideal of the Boolean axioms. Likewise $\bar v^2 - \bar v$ is mapped to $0$, to $\bar x^2 - \bar x$ or to $x^2 - x$.

Hole axioms. The monomial $p_{i_1,j} p_{i_2,j}$ is mapped to itself if both $\{i_1, j\}$ and $\{i_2, j\}$ are edges, which is then a hole monomial of $G$-$\mathrm{PHP}$, and to $0$ otherwise.

Unit clauses. The clause $y_{i,0}$ is encoded by $\bar y_{i,0}$, and $\rho_G(\bar y_{i,0}) = 0$ because $0 < a$. The clause $\lnot y_{i,n}$ is encoded by $y_{i,n}$, and $\rho_G(y_{i,n}) = 0$ because $n \ge c$ (respectively $n \ge b$).

Chain clauses, degree 3. The clause $\lnot y_{i,j-1} \lor p_{i,j} \lor y_{i,j}$ is encoded by $y_{i,j-1} \bar p_{i,j} \bar y_{i,j}$. Its image is:

- $1 \le j < a$: $1 \cdot 1 \cdot 0 = 0$;
- $j = a$: $1 \cdot \bar p_{i,a} \cdot p_{i,a}$;
- $a < j < b$: $\bar p_{i,a} \cdot 1 \cdot p_{i,a}$;
- $j = b$: $\bar p_{i,a} \bar p_{i,b} \bar p_{i,c}$, the pigeon monomial of $i$ in $G$-$\mathrm{PHP}$;
- $b < j < c$: $p_{i,c} \cdot 1 \cdot \bar p_{i,c}$;
- $j = c$: $p_{i,c} \cdot \bar p_{i,c} \cdot 1$;
- $c < j \le n$: $0 \cdot 1 \cdot 1 = 0$.

The boundary cases $a = 1$, $c = n$, $b = a + 1$, $c = b + 1$ are covered by the same list (some of the ranges are then empty).

Chain clauses, degree 2. The image of $y_{i,j-1} \bar p_{i,j} \bar y_{i,j}$ is $0$ for $j < a$; $\bar p_{i,a} p_{i,a}$ for $j = a$ and for $a < j < b$; $\bar p_{i,a} \bar p_{i,b}$, the pigeon monomial of $i$, for $j = b$; and $0$ for $j > b$. $\square$

In terms of clauses: every clause of $\mathrm{EPHP}^m_n$ becomes true, or a clause containing a variable and its negation, or a hole axiom of $G$-$\mathrm{PHP}$, or (once for each pigeon) the pigeon axiom of $G$-$\mathrm{PHP}$.

**Lemma 2.2.** Let $\pi = (M_0, \dots, M_\ell)$ be a PCR refutation of $\mathrm{EPHP}^m_n$ over a field $\mathbb{F}$, and $G$ as above. Then $\rho_G(\pi) = (\rho_G(M_0), \dots, \rho_G(M_\ell))$ is an $I_G$-semantic polynomial calculus refutation of $P_{G\text{-PHP}}$ (Definitions 1.3 and 1.4), and $\mathrm{MSp}(\rho_G(M_t)) \le \mathrm{MSp}(M_t)$ for all $t$. In particular $\mathrm{MSp}(\pi) \ge \mathrm{MSp}(\rho_G(\pi))$.

*Proof.* Since $\rho_G$ maps every variable to a variable or to a constant, it maps every monomial to a single monomial (possibly with a square, such as $\bar p^2$, or containing $p \bar p$; these are single monomials of the polynomial ring) or to $0$. Therefore the set of monomials occurring in $\rho_G(M_t)$ is contained in the image of the set of monomials occurring in $M_t$, and $\mathrm{MSp}$ does not increase.

$\rho_G(M_0) = \emptyset$ and $1 = \rho_G(1) \in \rho_G(M_\ell)$. For the steps: if $M_t$ arises by an axiom download, the image of the downloaded polynomial is $0$, an element of $I_G$ (this includes the multiples of $x \bar x$, by the identity after Definition 1.4), or a pigeon monomial $m_i \in P_{G\text{-PHP}}$, by Lemma 2.1. If $M_t$ arises by an inference, the new polynomial is a linear combination of polynomials of $M_{t-1}$ or a product $v q$ with $q \in M_{t-1}$, and its image is a linear combination of images or $\rho_G(v) \rho_G(q)$, hence lies in $\langle \rho_G(M_{t-1}) \rangle$. An erasure gives a subset. In all cases $\rho_G(M_t) \subseteq \langle \rho_G(M_{t-1}) \rangle + I_G + \langle p \rangle$ for some $p \in P_{G\text{-PHP}}$. The ideal $I_G$ is proper (all its generators vanish at the point where every $x$ is 0 and every $\bar x$ is 1). $\square$

**Remark 2.3** (what the substitution is not). The substitution does not interpret $y_{i,j}$ as the disjunction $p_{i,j+1} \lor \dots \lor p_{i,n}$. With that interpretation the twin $\bar y_{i,j}$ would stand for $p_{i,1} \lor \dots \lor p_{i,j}$, and both could be true simultaneously, which is the difficulty described in [FLNRT15, Section 1.2.2]. Here the restriction to at most three holes comes before the substitution; after it, $y_{i,j}$ is a constant or a single literal and $\bar y_{i,j}$ is its complement, so $y + \bar y - 1$ is preserved. The values of $\rho_G(y_{i,j})$ need not agree with the intended meaning of $y_{i,j}$; it suffices that every clause becomes true, or trivially true, or a clause of $G$-$\mathrm{PHP}$. For a pigeon that keeps four holes no substitution of the extension variables by constants and single literals has this effect (for substitutions by constants and literals of the variables of pigeon $i$: every clause image has at most three literals, so the pigeon axiom of width 4 cannot occur, and if all images were true or tautological the chain would be satisfied when all $p_{i,j}$ are false, which is impossible; this was also confirmed by exhaustive search for $n = 4$); this is why left degree 3 is needed, and the lower bounds for $G$-$\mathrm{PHP}$ of left degree at least 4 from [BG15] do not suffice for this argument.

**Remark 2.4** (the other two forms of the conversion). The form of [FLMNV25, footnote 6] is obtained from $\mathrm{EPHP}^m_n$ by substituting $y_{i,0} = 1$ and $y_{i,n} = 0$, and $\rho_G$ has these values, so Lemmas 2.1 and 2.2 hold for it with the same $\rho_G$ restricted to the remaining variables. The form of [BN21, (7.1b)] is obtained from the form of [FLMNV25, footnote 6] by substituting, in addition, $y_{i,1} = \lnot p_{i,1}$ and $y_{i,n-1} = p_{i,n}$, up to two tautological clauses (Section 1.1). For pigeons of degree 3, $\rho_G(y_{i,1}) = \rho_G(\lnot p_{i,1})$ and $\rho_G(y_{i,n-1}) = \rho_G(p_{i,n})$ hold as well, and the same conclusion follows. For pigeons of degree 2 (with the substitution of Lemma 2.1) the identity $\rho_G(y_{i,1}) = \rho_G(\lnot p_{i,1})$ holds as well, and so does $\rho_G(y_{i,n-1}) = \rho_G(p_{i,n})$ unless $b = n$. If $b = n$, the clauses of (7.1b) other than the last one are mapped as in Lemma 2.1, and the last clause $\lnot y_{i,n-2} \lor p_{i,n-1} \lor p_{i,n}$ is mapped to $p_{i,a} \lor p_{i,n}$ (if $a \le n - 2$, since then $\rho_G(y_{i,n-2}) = \lnot p_{i,a}$ and $p_{i,n-1} \mapsto 0$) or to $p_{i,n-1} \lor p_{i,n}$ (if $a = n - 1$, since then $\rho_G(y_{i,n-2}) = 1$), which is the pigeon axiom of $i$ in both cases. Alternatively, for pigeons of degree 2 one may map $y_{i,j}$ to $p_{i,b}$ (instead of $\lnot p_{i,a}$) for $a \le j < b$; then the pigeon monomial arises at $j = a$ and the other chain clauses are mapped to $0$ or to $p_{i,b} \bar p_{i,b}$. For all three forms, for degree 3 and for both substitutions for degree 2, the images of all clauses were also checked by machine for $4 \le n \le 14$ and all choices of the holes (`verify.py`).

**Remark 2.5.** Lemma 2.2 holds, with the same proof, for refutations of $\mathrm{EPHP}^m_n$ that are semantic in the sense of Definition 1.3 with respect to the ideal generated by the hole monomials and the Boolean axioms of $\mathrm{EPHP}^m_n$, since $\rho_G$ maps this ideal into $I_G$.

### 2.2 The general form

*Proof of Proposition 2.* Let $C = a_1 \lor \dots \lor a_w$ be a clause of $F$ with $w \ge 4$ and $y_0, \dots, y_w$ its extension variables. Define $\tau$ on these variables as follows (twins are mapped to the complementary constant or literal).

- If $\rho$ satisfies $C$, let $k$ be the least position with $\rho(a_k)$ true: $y_j \mapsto 1$ for $j < k$ and $y_j \mapsto 0$ for $j \ge k$.
- If $\rho$ falsifies all literals of $C$: $y_j \mapsto 1$ for all $j$. (The clause $\lnot y_w$ then becomes the empty clause, which belongs to $F|_\rho$.)
- If exactly one literal $a_{k_1}$ is not falsified: $y_j \mapsto 1$ for $j < k_1$ and $y_j \mapsto 0$ for $j \ge k_1$.
- If exactly two literals $a_{k_1}, a_{k_2}$, $k_1 < k_2$, are not falsified: $y_j \mapsto 1$ for $j < k_1$, $y_j \mapsto \lnot a_{k_1}$ for $k_1 \le j < k_2$, $y_j \mapsto 0$ for $j \ge k_2$ (alternatively $y_j \mapsto a_{k_2}$ for $k_1 \le j < k_2$).
- If exactly three literals $a_{k_1}, a_{k_2}, a_{k_3}$, $k_1 < k_2 < k_3$, are not falsified: $y_j \mapsto 1$ for $j < k_1$, $y_j \mapsto \lnot a_{k_1}$ for $k_1 \le j < k_2$, $y_j \mapsto a_{k_3}$ for $k_2 \le j < k_3$, $y_j \mapsto 0$ for $j \ge k_3$.

The same case distinction as in the proof of Lemma 2.1 shows that under $\tau \circ \rho$ every clause of the extended version of $C$ becomes true, or contains a variable and its negation, or equals the restricted clause $C|_\rho$, the last case occurring exactly once if $\rho$ does not satisfy $C$. Clauses of width at most 3 are restricted by $\rho$ as usual. As in Lemma 2.2, $\tau \circ \rho$ maps a PCR refutation of $\tilde F$ to a refutation of $F|_\rho$ that is semantic with respect to the ideal of the Boolean axioms, without increasing $\mathrm{MSp}$. To obtain a syntactic PCR refutation, each downloaded axiom whose image is a multiple of $x \bar x$ is replaced by the derivation $x \bar x = x (x + \bar x - 1) - (x^2 - x)$ from the Boolean axioms, followed by multiplications if needed, and each downloaded axiom whose image is $\bar x^2 - \bar x$ (if this is not itself taken as an axiom) by the derivation $\bar x^2 - \bar x = \bar x (x + \bar x - 1) - x \bar x$. Each of these derivations uses at most five additional monomials at a time: at the moment when $x + \bar x - 1$ and its product with $x$ (respectively $\bar x$) are both in memory, the monomials $x$, $\bar x$, $1$, $x^2$, $x \bar x$ (respectively $x$, $\bar x$, $1$, $x \bar x$, $\bar x^2$) are present. $\square$

**Remark 2.6.** Proposition 2 gives: the PCR monomial space of $\tilde F$ is at least the maximum, over all restrictions $\rho$ as in the proposition, of the (semantic) PCR monomial space of $F|_\rho$. The same substitution acts on resolution refutations, so the corresponding inequality holds for measures of resolution that do not increase under substitutions of variables by literals and constants (such as width and clause space).

## 3. Graph pigeonhole principles over expanders with bounded right degree

In this section we give the lower bound for $G$-$\mathrm{PHP}$ that is needed. The method is that of [BG15, BBG+17] as presented in [Bon17, Chapters 4, 6 and 7]; references of the form "Lemma 6.x" are to [Bon17]. We use two results as black boxes (Theorems A and B) and go through the remaining steps for the class of graphs we need.

### 3.1 The graphs

A bipartite graph $G$ with parts $L(G)$ and $U(G)$ is an $(r, c)$-bipartite expander if $|N_G(A)| \ge c |A|$ for all $A \subseteq L(G)$ with $|A| \le r$ ([Bon17, Definition 6.2]).

**Proposition 3.1.** Let $K \ge 2$ be an integer and $1.9 < \alpha < 2$. There is a constant $\gamma' = \gamma'(K, \alpha) > 0$ such that for all sufficiently large $n$ there is a bipartite graph $G$ with $|L(G)| = Kn$ and $|U(G)| = n$ such that

- (a) every vertex of $L(G)$ has degree 2 or 3;
- (b) every vertex of $U(G)$ has degree at least $K$ and at most $3K$;
- (c) $G$ is a $(\gamma' n, \alpha)$-bipartite expander.

*Proof.* Give 3 half-edges to each of the $Kn$ left vertices and $3K$ half-edges to each of the $n$ right vertices, choose a bijection between the $3Kn$ left and the $3Kn$ right half-edges uniformly at random, and let $G$ be the simple graph obtained by identifying parallel edges.

Degrees. Every left vertex has degree at most 3 and every right vertex has degree at most $3K$, for every bijection. A right vertex has $3K$ half-edges and each left vertex is attached to at most 3 of them, so its degree is at least $K$. A left vertex has degree 1 only if its three half-edges are matched to the same right vertex; the expected number of such left vertices is $Kn \cdot n \cdot (3K)(3K-1)(3K-2) / ((3Kn)(3Kn-1)(3Kn-2)) = O(K/n)$, so with probability $1 - O(1/n)$ every left vertex has degree 2 or 3.

Expansion. Identifying parallel edges does not change neighbourhoods, so we may count half-edges. Fix $s \ge 1$, a set $A$ of $s$ left vertices, and a set $T$ of $t = \lfloor \alpha s \rfloor$ right vertices. The probability that all $3s$ half-edges of $A$ are matched to the $3Kt$ half-edges of $T$ is $(3Kt)(3Kt-1)\cdots(3Kt-3s+1) / ((3Kn)(3Kn-1)\cdots(3Kn-3s+1)) \le (t/n)^{3s}$. If $|N(A)| < \alpha s$ then $N(A)$ is contained in some such $T$. Using $\binom{Kn}{s} \le (eKn/s)^s$, $\binom{n}{t} \le (en/(\alpha s))^{\alpha s}$ and $(t/n)^{3s} \le (\alpha s/n)^{3s}$, the probability that some $A$ with $|A| = s$ has $|N(A)| < \alpha s$ is at most

$$\binom{Kn}{s} \binom{n}{t} (t/n)^{3s} \le \bigl[C_K (s/n)^{2-\alpha}\bigr]^s, \qquad C_K = K e^{1+\alpha} \alpha^{3-\alpha}.$$

Put $\gamma' = (2C_K)^{-1/(2-\alpha)}$. For $s \le \gamma' n$ the bracket is at most $1/2$. The sum over $1 \le s \le \sqrt n$ is at most $\sum_s (C_K n^{-(2-\alpha)/2})^s = O(n^{-(2-\alpha)/2})$, and the sum over $\sqrt n < s \le \gamma' n$ is at most $2^{-\sqrt n + 1}$. Hence (c) holds with probability $1 - o(1)$. For large $n$ a graph with (a), (b), (c) exists. $\square$

The constant $\gamma'$ produced by this union bound is extremely small (for $K = 2$ it is below $10^{-40}$ for $\alpha = 1.95$, and below $10^{-200}$ for the value $\alpha = 1.99$ fixed below) and should not be read as an estimate of the true expansion radius.

### 3.2 VW-matchings and the cover game

We recall the notions of [Bon17, Sections 6.1 and 6.3] (from [BBG+17]). Let $G_\bullet$ be a single vertex, placed in the upper part; $G_V$ the path with three vertices whose middle vertex is in the lower part; $G_W$ the path with five vertices whose second and fourth vertices are in the lower part. A VW-matching in a bipartite graph $G$ is a subgraph each of whose connected components is isomorphic to $G_\bullet$, $G_V$ or $G_W$ by an isomorphism respecting the two parts. A component has at most 3 vertices in $U(G)$.

The cover game $\mathrm{CovGame}_{VW}(G, \mu)$ ([Bon17, Definition 6.3]) is played by Choose and Cover, who maintain a VW-matching $F_t$ in $G$, starting from the empty one. At each step Choose either removes a connected component of $F_t$, or, if $F_t$ has strictly fewer than $\mu$ components, picks a vertex of $G$ and challenges Cover to find a VW-matching $F_{t+1}$ that covers this vertex and such that every component of $F_t$ is a component of $F_{t+1}$. Cover wins if she can respond to every challenge.

**Theorem A** ([BG15, Theorem 3.5], in the form [Bon17, Theorem 4.2]). Let $V$ be a set of variables, $\mathbb{F}$ a field, $r \ge 1$ an integer, $P$ an unsatisfiable set of polynomials and $I$ a proper ideal in $\mathbb{F}[V]$. Suppose that there exists a non-empty $(r, I)$-BG family for $P$. Then for every $I$-semantic polynomial calculus refutation $\pi$ of $P$, $\mathrm{MSp}(\pi) \ge \lfloor r/4 \rfloor$.

For the definition of $(r, I)$-BG families we refer to [Bon17, Definition 4.5]; we only use them through Theorem A and Lemma 3.3 below.

**Theorem B** ([BBG+17, Lemma 1.2], in the form [Bon17, Theorem 6.1]). Let $G$ be a bipartite graph such that (1) every $v \in L(G)$ has degree at most 3 and no two vertices of degree 3 in $L(G)$ have the same set of neighbours, (2) $|N(L(G))| \ge c |L(G)|$ with $c > 1.8$, and (3) each proper subset of $L(G)$ can be covered by a VW-matching. Then $L(G)$ can be covered by a VW-matching.

Versions of [BBG+17] state (2) with the constant $2 - \varepsilon$, with $\varepsilon < 1/5$ or, in an earlier version, $\varepsilon < 1/23$; the proof of the form with $c > 1.8$ given in [Bon17] is attributed there to S. F. de Rezende. We apply Theorem B with $c = 2\alpha - 2$. If $\alpha = 1.99$ this is $1.98$, which is covered by every one of these versions; for the sake of definiteness we fix $\alpha = 1.99$ from now on, although any $\alpha \in (1.9, 2)$ can be used with the form stated above.

For the rest of this subsection fix a bipartite graph $G$ with left degree at most 3 which is an $(r, \alpha)$-bipartite expander, $r \ge 2$ an integer, and write $L = L(G)$, $U = U(G)$. For $A \subseteq L$, $B \subseteq U$ let $G_{A,B}$ be the subgraph induced by $(L \setminus A) \cup (U \setminus B)$. The pair $(A, B)$ has the VW-matching property if every $C \subseteq L \setminus A$ with $|C| \le r$ is covered by a VW-matching in $G_{A,B}$ ([Bon17, Definition 6.5]). The following four statements are Lemmas 6.9, 6.10, 6.11 and 6.12 of [Bon17]; their proofs there use Theorem B (through Lemma 6.8, with the constant $2\alpha - 2$), the expansion of $G$, and left degree at most 3. (In the proof of [Bon17, Lemma 6.8], Theorem B is applied to the subgraph induced by $C \cup N_{G_{A,B}}(C)$; a VW-matching covering a proper subset $C' \subset C$ in $G_{A,B}$ can be turned into one inside this subgraph by replacing each $W$-component that contains a vertex outside $C$ by the $V$-component of its vertex in $C'$.) No two left vertices of degree 3 have the same neighbourhood, because a set of two left vertices has at least $2\alpha > 3$ neighbours.

- (L1) The pair $(\emptyset, \emptyset)$ has the VW-matching property.
- (L2) If $(A, B)$ has the VW-matching property and $|B| \le r(2 - \alpha)$, then for every VW-matching $F$ contained in the subgraph induced by $A \cup B$, the pair $(A \setminus L(F), B \setminus U(F))$ has the VW-matching property.
- (L3) If $(A, B)$ has the VW-matching property, $d$ is the maximum degree of a vertex in $U \setminus B$, and $r(2 - \alpha) \ge 12d(|B| + 3)$, then for each $v \in L \setminus A$ there is a VW-matching $F$ in $G_{A,B}$ covering $v$, consisting of one connected component (so $|U(F)| \le 3$), such that $(A \cup L(F), B \cup U(F))$ has the VW-matching property.
- (L4) Under the same assumptions with $r(2 - \alpha) \ge 12d(|B| + 3d)$, for each $v \in U \setminus B$ there is a VW-matching $F$ in $G_{A,B}$ covering $v$ such that $(A \cup L(F), B \cup U(F))$ has the VW-matching property. ($F$ is obtained by applying (L3) to the at most $d$ neighbours of $v$ outside $A$, and adding $v$ as a component $G_\bullet$ if it is not yet covered; so $F$ has at most $d + 1$ components and $|U(F)| \le 3d + 1$.)

**Proposition 3.2** (Cover wins; [Bon17, Theorem 6.3] in the case of bounded right degree). Let $r$ and $D$ be positive integers. Let $G$ be a bipartite graph with left degree at most 3 which is an $(r, \alpha)$-bipartite expander and in which every vertex of $U(G)$ has degree at most $D$, and suppose $r(2 - \alpha) \ge 72D^2$ (so that $r \ge 2$, as required for (L1) to (L4)). Then Cover wins $\mathrm{CovGame}_{VW}(G, \mu)$ for $\mu = r(2 - \alpha)/(72D)$ (the game is defined for real $\mu$ in the same way; for integer $\mu$ it is [Bon17, Definition 6.3]).

This is [Bon17, Theorem 6.3] with $D$ at least the maximum right degree (so that the set $S_D$ of right vertices of degree larger than $D$ is empty; if $D$ equals the maximum right degree, hypothesis (6.10) there reads $r(2 - \alpha) \ge 72D^2$; if $D$ exceeds the maximum degree $D'$, apply [Bon17, Theorem 6.3] with $D'$ and note that winning for $\mu' \ge \mu$ implies winning for $\mu$). In this case the strategy of Cover starts from the empty VW-matching, and the proof is short; we include it.

*Proof.* Let $\mathcal{L}$ be the set of VW-matchings $F$ in $G$ such that $(L(F), U(F))$ has the VW-matching property and $|U(F)| \le r(2 - \alpha)/2$. Cover maintains $F_t \in \mathcal{L}$. The empty VW-matching is in $\mathcal{L}$ by (L1). If Choose removes a component, the result is in $\mathcal{L}$ by (L2), applied with $A = L(F_t)$, $B = U(F_t)$. Suppose Choose challenges with a vertex $v$, where $F_t$ has fewer than $\mu$ components, so that $|U(F_t)| \le 3\mu$. If $v$ is covered by $F_t$, Cover replies with $F_{t+1} = F_t$. Otherwise

$$12D(|U(F_t)| + 3D) \le 36D\mu + 36D^2 \le r(2 - \alpha)/2 + r(2 - \alpha)/2 = r(2 - \alpha),$$

so (L3) (if $v \in L$) or (L4) (if $v \in U$) applies with $A = L(F_t)$, $B = U(F_t)$ and $d \le D$, and gives a VW-matching $F$ in $G_{A,B}$ covering $v$; Cover replies with $F_{t+1} = F_t \cup F$. Then $(L(F_{t+1}), U(F_{t+1}))$ has the VW-matching property, every component of $F_t$ is a component of $F_{t+1}$, and $|U(F_{t+1})| \le 3\mu + 3D + 1 \le r(2 - \alpha)/24 + 4D^2 \le r(2 - \alpha)/2$. Hence $F_{t+1} \in \mathcal{L}$. $\square$

### 3.3 From the cover game to monomial space

For a set of monomials $M = \{m_j\}_{j \in J}$ and a collection $\mathcal{A} = \{A_1, \dots, A_s\}$ of families of Boolean assignments, the $\mathcal{A}$-adjacency graph of $M$ has lower part $J$, upper part $\mathcal{A}$, and an edge $(j, A_k)$ whenever $\mathrm{var}(m_j) \cap \mathrm{dom}(A_k) \ne \emptyset$ ([Bon17, Definition 7.1]). A family $A$ of Boolean assignments with a common domain is flippable if for every $\alpha \in A$ and every variable $x$ of the domain there is $\alpha' \in A$ with $\alpha'(x) = 0$ ([Bon17, Definition 4.4]; twin variables count as separate variables). It is $I$-consistent if $p|_\alpha \in I$ for all $p \in I$ and $\alpha \in A$ ([Bon17, Definition 4.3]).

**Lemma 3.3** ([Bon17, Lemma 7.1]). Let $\mathbb{F}$ be a field, $Y$ a set of variables, $\mu \ge 1$ an integer, $M = \{m_j\}_{j \in J}$ a set of monomials and $I$ a proper ideal in $\mathbb{F}[Y]$. Suppose $\mathcal{A}$ is a collection of flippable families of Boolean assignments in the variables $Y$ that are $I$-consistent and pairwise domain-disjoint. If Cover wins $\mathrm{CovGame}_{\mathcal{C}}(G^{\mathcal{A}}_M, \mu)$ for a collection $\mathcal{C}$ of trees with no leaves in the lower part, then for every set of polynomials $P$ generating $I$ there exists a (non-empty) $(\mu, I)$-BG family for $M \cup P$.

The graphs $G_\bullet$, $G_V$, $G_W$ are trees whose leaves are in the upper part. (That $\mu$ is an integer is part of [Bon17, Definitions 4.5 and 6.3]; we state it in the lemma.)

**Theorem 3.4.** Let $\mathbb{F}$ be a field. Let $G$ be a bipartite graph with $|L(G)| > |U(G)|$, left degree at most 3, all right degrees at least 2 and at most an integer $D$, which is an $(r, \alpha)$-bipartite expander for a positive integer $r$ with $r(2 - \alpha) \ge 72D^2$ (and $\alpha = 1.99$). Then every $I_G$-semantic polynomial calculus refutation $\pi$ of $P_{G\text{-PHP}}$ over $\mathbb{F}[X \cup \bar X]$ satisfies $\mathrm{MSp}(\pi) \ge \lfloor \mu/4 \rfloor$, where $\mu = r(2 - \alpha)/(72D)$.

In particular, for the graphs of Proposition 3.1 with $r = \lfloor \gamma' n \rfloor$ and $D = 3K$, and $n$ large, $\mathrm{MSp}(\pi) \ge \lfloor r(2 - \alpha)/(864K) \rfloor = \Omega(n)$.

*Proof.* Let $M = \{m_u : u \in L(G)\}$ be the set of pigeon monomials and $P$ the set of hole monomials and Boolean axioms, so that $P_{G\text{-PHP}} = M \cup P$ and $P$ generates $I_G$. For a hole $v$ let $A_v = \{\alpha_{uv} : \{u, v\} \in E(G)\}$, where $\alpha_{uv}$ has domain $\{x_{u'v}, \bar x_{u'v} : \{u', v\} \in E(G)\}$ and puts pigeon $u$ into $v$: $\alpha_{uv}(x_{u'v}) = 1 - \alpha_{uv}(\bar x_{u'v}) = 1$ if $u' = u$ and $= 0$ otherwise. This is the collection used in the proof of [Bon17, Theorem 7.4]. We verify the hypotheses of Lemma 3.3 for $\mathcal{A} = \{A_v : v \in U(G)\}$.

- Flippable. Let $\alpha_{uv} \in A_v$. A twin variable $\bar x_{u'v}$ of the domain is set to 0 by $\alpha_{u'v} \in A_v$. A variable $x_{u'v}$ is set to 0 by any $\alpha_{u''v}$ with $u'' \ne u'$, and such an element of $A_v$ exists because $v$ has degree at least 2. This is the place where the lower bound on the right degrees is used.
- $I_G$-consistent. Under $\alpha_{uv}$, a hole monomial $x_{u'v} x_{u''v}$ with $u' \ne u''$ becomes 0, hole monomials at other holes are unchanged, and Boolean axioms become 0 or are unchanged. Since restriction by an assignment is a ring homomorphism, $I_G$ is mapped into $I_G$.
- Domain-disjoint. The domains of $A_v$ and $A_{v'}$ are disjoint for $v \ne v'$.
- Adjacency graph. $\mathrm{var}(m_u) \cap \mathrm{dom}(A_v) \ne \emptyset$ if and only if $\{u, v\} \in E(G)$, so the $\mathcal{A}$-adjacency graph of $M$ is isomorphic to $G$.

By Proposition 3.2, Cover wins $\mathrm{CovGame}_{VW}(G, \mu)$, hence also $\mathrm{CovGame}_{VW}(G, \lfloor \mu \rfloor)$. Here $\mu \ge D \ge 2$ because $r(2 - \alpha) \ge 72D^2$ and the right degrees are at least 2, so $\lfloor \mu \rfloor \ge 2 \ge 1$. By Lemma 3.3 there is a non-empty $(\lfloor \mu \rfloor, I_G)$-BG family for $P_{G\text{-PHP}}$. The set $P_{G\text{-PHP}}$ is unsatisfiable because $|L(G)| > |U(G)|$, and $I_G$ is proper. By Theorem A, $\mathrm{MSp}(\pi) \ge \lfloor \lfloor \mu \rfloor/4 \rfloor = \lfloor \mu/4 \rfloor$. $\square$

## 4. The number of pigeons, and the proof of Theorem 1

**Lemma 4.1.** If $n < m' \le m$ then every PCR refutation of $\mathrm{EPHP}^{m'}_n$ is a PCR refutation of $\mathrm{EPHP}^m_n$. The same holds for the other two forms of the conversion.

*Proof.* The clauses of $\mathrm{EPHP}^{m'}_n$ (the chains of the pigeons in $[m']$ and the hole axioms between pigeons in $[m']$) are clauses of $\mathrm{EPHP}^m_n$, and the Boolean axioms of the former are Boolean axioms of the latter. $\square$

*Proof of Theorem 1.* Let $K = \max(2, \lceil \Delta \rceil)$ and let $\gamma' = \gamma'(K, 1.99)$ be as in Proposition 3.1. Let $n$ be large enough that a graph $G$ as in Proposition 3.1 exists, with $|L(G)| = Kn$, $|U(G)| = n$, and that $\lfloor \gamma' n \rfloor (2 - \alpha) \ge 72 (3K)^2$. Let $n < m \le \Delta n$ and let $\pi$ be a PCR refutation of $\mathrm{EPHP}^m_n$ over $\mathbb{F}$. Since $m \le Kn$, $\pi$ is a PCR refutation of $\mathrm{EPHP}^{Kn}_n$ by Lemma 4.1. Every pigeon of $G$ has degree 2 or 3, so $\rho_G$ is defined, and by Lemma 2.2 $\rho_G(\pi)$ is an $I_G$-semantic refutation of $P_{G\text{-PHP}}$ with $\mathrm{MSp}(\rho_G(\pi)) \le \mathrm{MSp}(\pi)$. The graph $G$ satisfies the assumptions of Theorem 3.4 with $r = \lfloor \gamma' n \rfloor$ and $D = 3K$ (right degrees are at least $K \ge 2$ and at most $3K$). Hence

$$\mathrm{MSp}(\pi) \ge \mathrm{MSp}(\rho_G(\pi)) \ge \bigl\lfloor \lfloor \gamma' n \rfloor (2 - \alpha)/(864K) \bigr\rfloor \ge \gamma_\Delta n$$

for all large $n$, for instance with $\gamma_\Delta = \gamma' (2 - \alpha)/(1728K)$. For the other two forms of the conversion use Remark 2.4 in place of Lemma 2.1. $\square$

## 5. Remarks

**Remark 5.1** (upper bound). By [FLNRT15, Section 4] (Lemma 4.7, together with the inequality $\mathrm{Sp}_{PC}(\tilde F \vdash \bot) \le \mathrm{Sp}_{PC}(F \vdash \bot) + O(1)$ recalled before it), $\mathrm{EPHP}^m_n$ has a PC refutation of monomial space $n + O(1)$ for every $m > n$ (in the measure with repetitions and the convention that 0 stands for true). After exchanging $x$ and $\bar x$ and replacing each downloaded clause by the derivation of its PC translation from its PCR encoding and the complementarity axioms, which uses $O(1)$ additional monomials since all clauses have width at most 3, this gives a PCR refutation of monomial space $O(n)$. So the PCR monomial space of $\mathrm{EPHP}^m_n$ is $O(n)$ for all $m > n$, and $\Theta(n)$ for $n < m \le \Delta n$ by Theorem 1. In terms of $n$, the bound of Theorem 1 has the same order as the bound for the wide formula [ABRW02]; its content is that the conversion to 3-CNF does not lower the PCR monomial space of $\mathrm{PHP}^m_n$ by more than a constant factor when $m = O(n)$. This relates to the question of [FLNRT15, Sections 1.2.4 and 7] whether the conversion can decrease space.

**Remark 5.2** (range of $m$). The argument does not give a linear bound when $m/n \to \infty$. A pigeon can be removed by a restriction only by placing it into a hole, which removes that hole as well, so restrictions do not decrease the ratio of pigeons to holes; all remaining pigeons have to be placed in the graph. With $m = \Delta n$ the right degrees are of order $\Delta$ and the expansion radius obtained from the union bound decreases like a power of $1/\Delta$, so $\gamma_\Delta \to 0$ as $\Delta \to \infty$.

**Remark 5.3** (functional pigeonhole principle). Applying the same substitution to the extended version of $\mathrm{FPHP}^m_n$ gives the functional pigeonhole principle over a graph of left degree at most 3, with the functionality monomials $p_{i,a} p_{i,b}$ and so on. The families $A_v$ of Theorem 3.4 are not consistent with these axioms (the product of $A_v$ and $A_{v'}$ contains assignments that put one pigeon into two holes), and the argument gives nothing. The PCR space lower bound for $\mathrm{FPHP}(G)$ we are aware of is of order $\sqrt n$ [GKT25, Corollary 7.7]; this note does not change it.

**Remark 5.4** (ordering principles, Tseitin formulas). For ordering principle formulas the analogous restriction of the wide clauses leads at most to a graph ordering principle of degree 3, for which no linear PCR space lower bound is known to us; no new bound follows. Nothing is said here about Tseitin formulas over 3-regular expanders.

**Remark 5.5** (relation to remarks in the literature). [FLMNV25, Section 9] show that the tools of [BG15] cannot give non-constant PCR space lower bounds for the functional pigeonhole principle, and write: "Although we have not been able to prove this, we believe that similar impossibility results should hold also for ordering principle formulas and for the canonical 3-CNF version of the pigeonhole principle. Since all of these formulas require large degree in PCR and large space in resolution, it is natural to suspect that they should be hard for PCR space as well." The present note does not construct a family in the sense of [BG15] or [FLMNV25, Definition 2.6] on the variables of $\mathrm{EPHP}^m_n$ itself, and does not contradict any theorem of [FLMNV25]; the family lives on the variables of $G$-$\mathrm{PHP}$, after the restriction and the substitution. The bound of Theorem 1 agrees with the expectation expressed in the second quoted sentence.

**Remark 5.6** (random left-regular graphs; bounded right degree). [Bon17, Theorem 7.4] states the bound $\mathrm{MSp}(\pi) = \Omega(n)$ for $G$-$\mathrm{PHP}$ over random bipartite graphs with $\Delta n$ pigeons of degree exactly $d \ge 3$ and $n$ holes, and remarks that the same holds for any graph satisfying the hypotheses of [Bon17, Theorem 6.2 and Theorem 6.3]. We work instead with graphs whose right degrees lie between 2 and a constant. This has two effects on the write-up: every family $A_v$ is flippable as it stands, and [Bon17, Theorem 6.3] is used only in the case where $S_D$ is empty, where its proof reduces to the few lines given for Proposition 3.2. The statement of [BBG+17, Theorem 4.3], on which [Bon17, Theorem 6.3] is based, assumes left degree exactly 3; the version in [Bon17] assumes left degree at most 3, which is what we use. Alternatively one can add one edge to each of the (with high probability, few) pigeons of degree 2 in the graph of Proposition 3.1, going to distinct holes; this keeps the expansion, raises the maximum right degree to at most $3K + 1$, and makes all left degrees equal to 3.

**Remark 5.7** (constants). The constant $\gamma_\Delta$ obtained here is extremely small, because of the crude union bound in Proposition 3.1 and the factors lost in Proposition 3.2; correspondingly, $n_0$ is very large. We have made no attempt to improve it.

**Remark 5.8** (use and limits of the restriction lemma). Proposition 2 reduces a lower bound for the extended version $\tilde F$ to a lower bound for some restriction of $F$ in which every wide clause has at most three remaining literals; it does not by itself give any bound, and it is useful only when such a restricted formula is known to be hard. For the pigeonhole principle the restricted formulas are graph pigeonhole principles of left degree at most 3 (Section 3); for the functional pigeonhole principle and for ordering principles the corresponding lower bounds for the restricted formulas are not known (Remarks 5.3 and 5.4). The lemma does not extend to restrictions that leave four literals in a clause (Remark 2.3).

## 6. Questions

1. Does a lower bound $\Omega(n)$ (or any bound above $\sqrt n$) hold for the PCR monomial space of $\mathrm{EPHP}^m_n$ when $m/n \to \infty$, for example $m = n^2$?
2. Is the PCR monomial space of the functional pigeonhole principle over a bipartite expander of left degree 3 linear? By Proposition 2 such a bound (for semantic refutations) would transfer to the 3-CNF version of the functional pigeonhole principle; by [FLNRT15, Theorem 1.5] the wide and the 3-CNF versions of $\mathrm{FPHP}$ have the same PCR space up to constant factors.
3. Is the PCR monomial space of graph ordering principles of degree 3 linear? By Proposition 2 such a bound (for semantic refutations) would transfer to the 3-CNF versions of ordering principles.
4. ([FLNRT15, Section 7]) Is there a CNF formula whose extended version has asymptotically smaller PCR space? By Proposition 2 and Remark 2.6, for such a formula every restriction that leaves at most three literals in each wide clause must have small space.
5. ([Bon17, Question 7.2]) Is $(\gamma n, c)$-expansion of the clause-variable adjacency graph for some constant $c > 1$ sufficient for linear monomial space?
6. Can the constant $\gamma_\Delta$ be made explicit and of reasonable size, for instance through an explicit family of bipartite expanders with the properties of Proposition 3.1?

## 7. Verification and formalization status

None of the statements of this note has been formalized; there is no Lean formalization, and the proofs are on paper only. The clause images of Lemma 2.1 and Remark 2.4, the non-increase of the number of monomials, and the properties of the families $A_v$ were checked by machine for small parameters (clause images: all three forms of the conversion, $4 \le n \le 14$). The script `verify.py` in this repository repeats these checks, checks Remark 2.3 for $n = 4$ and Proposition 2 on random instances, recounts the five monomials of the derivations in the proof of Proposition 2, and checks the arithmetic of Sections 3 and 4. It checks small instances and constants, not the theorems.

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
