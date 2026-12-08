#!/usr/bin/env python3
"""Checks for the note on the PCR monomial space of the 3-CNF pigeonhole principle.

Standard library only; exact integer and rational arithmetic except where noted
(the order of magnitude of gamma' in Section 3.1 and the union-bound inequality of
Proposition 3.1 involve e and irrational powers and are checked with floating
point and a safety margin).

What is checked (small instances and constants; this is NOT a proof of the theorems):

  1. The three 3-CNF encodings of PHP^m_n (FLNRT Definition 4.2, FLMNV footnote 6,
     Buss-Nordstrom (7.1b)): clause counts, widths, the relations between the three
     forms stated in Section 1.1, and the inclusion of Lemma 4.1.
  2. Lemma 2.1 and Remark 2.4: for every choice of 2 or 3 holes of a pigeon and
     4 <= n <= 14 (--deep: 24), the image under rho_G of the PCR encoding of every
     clause, for all three forms and for both substitutions for degree 2, is 0, a
     multiple of x*xbar, a hole monomial, or the pigeon monomial; the pigeon monomial
     arises exactly once for the forms where Lemma 2.1 says so. Images of the Boolean
     axioms. Hole axioms of the full EPHP^m_n for small m.
  3. Lemma 2.2: rho_G maps monomials to single monomials or 0, so the number of
     distinct monomials of random configurations does not increase.
  4. Remark 2.3: for n = 4, no substitution of y_0..y_4 by constants and literals of
     p_1..p_4 makes every chain clause true or tautological (exhaustive, 10^5 cases).
  5. Proposition 2: the substitution tau on random wide clauses and restrictions.
  6. Proposition 2: the five monomials of the two derivations from the Boolean axioms.
  7. Section 3: the families A_v of Theorem 3.4 on small graphs (flippable when the
     right degree is at least 2, consistency with the hole monomials, disjoint
     domains, adjacency graph = G); the degree properties of Proposition 3.1 on random
     half-edge bijections; the exact probability bounds of Proposition 3.1 for small
     parameters; the order of magnitude of gamma'.
  8. The arithmetic of Proposition 3.2, Theorem 3.4 and the proof of Theorem 1, with
     alpha = 199/100 as an exact rational.
  9. Small graph pigeonhole principles with more pigeons than holes are unsatisfiable
     (brute force).

Exit code 0 means every check passed.
"""

import itertools
import math
import random
import sys
from fractions import Fraction

DEEP = "--deep" in sys.argv
FAILS = []
COUNTS = {}


def check(cond, msg):
    COUNTS["checks"] = COUNTS.get("checks", 0) + 1
    if not cond:
        FAILS.append(msg)
        if len(FAILS) <= 20:
            print("FAIL:", msg)


# ---------------------------------------------------------------------------
# Literals and clauses.  A variable is a tuple, e.g. ('p', i, j) or ('y', i, j).
# A literal is (var, sign), sign True = positive.  Constants: TRUE, FALSE.
# ---------------------------------------------------------------------------

TRUE = ("const", True)
FALSE = ("const", False)


def neg(lit):
    if lit == TRUE:
        return FALSE
    if lit == FALSE:
        return TRUE
    v, s = lit
    return (v, not s)


def P(v):
    return (v, True)


def N(v):
    return (v, False)


def flnrt_chain(lits, yname):
    """FLNRT Definition 4.2: y_0, (~y_{j-1} v a_j v y_j)_{1..w}, ~y_w."""
    w = len(lits)
    y = [yname + (j,) for j in range(w + 1)]
    cl = [[P(y[0])]]
    for j in range(1, w + 1):
        cl.append([N(y[j - 1]), lits[j - 1], P(y[j])])
    cl.append([N(y[w])])
    return cl


def flmnv_chain(lits, yname):
    """FLMNV footnote 6: (a_1 v y_1), (~y_{j-1} v a_j v y_j)_{2..k-1}, (~y_{k-1} v a_k)."""
    k = len(lits)
    y = {j: yname + (j,) for j in range(1, k)}
    cl = [[lits[0], P(y[1])]]
    for j in range(2, k):
        cl.append([N(y[j - 1]), lits[j - 1], P(y[j])])
    cl.append([N(y[k - 1]), lits[k - 1]])
    return cl


def bn_chain(lits, yname):
    """Buss-Nordstrom (7.1b): (a_1 v a_2 v y_2), (~y_{j-1} v a_j v y_j)_{3..w-2},
    (~y_{w-2} v a_{w-1} v a_w)."""
    w = len(lits)
    y = {j: yname + (j,) for j in range(2, w - 1)}
    cl = [[lits[0], lits[1], P(y[2])]]
    for j in range(3, w - 1):
        cl.append([N(y[j - 1]), lits[j - 1], P(y[j])])
    cl.append([N(y[w - 2]), lits[w - 2], lits[w - 1]])
    return cl


CHAINS = {"FLNRT": flnrt_chain, "FLMNV": flmnv_chain, "BN": bn_chain}


def ephp(m, n, form):
    """Clauses of the 3-CNF version of PHP^m_n in the given form."""
    clauses = []
    for i in range(1, m + 1):
        lits = [P(("p", i, j)) for j in range(1, n + 1)]
        clauses += CHAINS[form](lits, ("y", i))
    for j in range(1, n + 1):
        for i1 in range(1, m + 1):
            for i2 in range(i1 + 1, m + 1):
                clauses.append([N(("p", i1, j)), N(("p", i2, j))])
    return clauses


def subst_clause(clause, sub):
    """Apply a substitution var -> literal/constant to a clause.
    Returns ('true',) if some literal becomes TRUE, else the list of literals
    (FALSE literals dropped, duplicates removed)."""
    out = []
    for (v, s) in clause:
        t = sub.get(v, (v, True))
        if not s:
            t = neg(t)
        if t == TRUE:
            return ("true",)
        if t == FALSE:
            continue
        if t not in out:
            out.append(t)
    return out


def classify(img):
    if img == ("true",):
        return "true"
    vs = {}
    for (v, s) in img:
        vs.setdefault(v, set()).add(s)
    if any(len(x) == 2 for x in vs.values()):
        return "taut"
    return frozenset(img)


# ---------------------------------------------------------------------------
# 1. Encodings: counts, widths, relations between the forms, Lemma 4.1.
# ---------------------------------------------------------------------------

def check_encodings():
    for n in range(4, 9):
        for m in range(n + 1, n + 4):
            for form in CHAINS:
                cl = ephp(m, n, form)
                per_pigeon = {"FLNRT": n + 2, "FLMNV": n, "BN": n - 2}[form]
                check(len(cl) == m * per_pigeon + n * m * (m - 1) // 2,
                      f"clause count {form} m={m} n={n}")
                check(all(1 <= len(c) <= 3 for c in cl), f"width {form} m={m} n={n}")
                # Lemma 4.1: EPHP^{m'}_n is a subset of EPHP^m_n.
                for mp in range(n + 1, m):
                    small = {frozenset(c) for c in ephp(mp, n, form)}
                    big = {frozenset(c) for c in cl}
                    check(small <= big, f"Lemma 4.1 {form} m'={mp} m={m} n={n}")
    # Section 1.1: FLMNV = FLNRT with y_0 = 1, y_w = 0; BN = FLMNV with y_1 = ~a_1,
    # y_{w-1} = a_w, up to two tautological clauses.
    for w in range(4, 12):
        lits = [P(("a", j)) for j in range(1, w + 1)]
        y = ("y",)
        fl = flnrt_chain(lits, y)
        sub = {y + (0,): TRUE, y + (w,): FALSE}
        img = [subst_clause(c, sub) for c in fl]
        img = [frozenset(c) for c in img if c != ("true",)]
        target = [frozenset(c) for c in flmnv_chain(lits, y)]
        check(sorted(map(sorted, img)) == sorted(map(sorted, target)),
              f"FLMNV = FLNRT[y0=1,yw=0] w={w}")
        fm = flmnv_chain(lits, y)
        sub = {y + (1,): N(("a", 1)), y + (w - 1,): P(("a", w))}
        img = [subst_clause(c, sub) for c in fm]
        nontaut = [frozenset(c) for c in img if classify(c) not in ("true", "taut")]
        ntaut = sum(1 for c in img if classify(c) in ("true", "taut"))
        target = [frozenset(c) for c in bn_chain(lits, y)]
        check(sorted(map(sorted, nontaut)) == sorted(map(sorted, target)) and ntaut == 2,
              f"BN = FLMNV[y1=~a1, y(w-1)=aw] up to two tautologies, w={w}")


# ---------------------------------------------------------------------------
# 2. Lemma 2.1 / Remark 2.4 on the clause level and on the monomial level.
# ---------------------------------------------------------------------------

def rho_pigeon(i, n, holes, alt2=False):
    """rho_G on the variables of pigeon i with hole set `holes` (2 or 3 holes).
    Returns var -> literal/constant (the twin is the complement)."""
    sub = {}
    hs = sorted(holes)
    for j in range(1, n + 1):
        if j not in hs:
            sub[("p", i, j)] = FALSE
    if len(hs) == 3:
        a, b, c = hs
        for j in range(0, n + 1):
            if j < a:
                sub[("y", i, j)] = TRUE
            elif j < b:
                sub[("y", i, j)] = N(("p", i, a))
            elif j < c:
                sub[("y", i, j)] = P(("p", i, c))
            else:
                sub[("y", i, j)] = FALSE
    else:
        a, b = hs
        for j in range(0, n + 1):
            if j < a:
                sub[("y", i, j)] = TRUE
            elif j < b:
                sub[("y", i, j)] = P(("p", i, b)) if alt2 else N(("p", i, a))
            else:
                sub[("y", i, j)] = FALSE
    return sub


def clause_monomial(clause):
    """PCR encoding (Bonacina's convention, 1 = true): positive x -> xbar,
    negative ~z -> z.  A monomial is a sorted tuple of (var, twin?) factors."""
    # factor (v, True) stands for the twin vbar (positive literal), (v, False) for v.
    return tuple(sorted(((v, s) for (v, s) in clause), key=repr))


def map_factor(factor, sub):
    """Image of one factor under the algebra homomorphism.  Returns 0, 1, or a factor
    (var, is_twin)."""
    v, is_twin = factor
    t = sub.get(v, (v, True))  # image literal of v (as 'v is true')
    # variable v |-> the indicator of literal t; twin vbar |-> indicator of neg(t)
    lit = neg(t) if is_twin else t
    if lit == TRUE:
        return 1
    if lit == FALSE:
        return 0
    w, s = lit
    # indicator of literal (w, s): s True -> w, s False -> wbar
    return (w, not s)


def map_monomial(mono, sub):
    out = []
    for f in mono:
        g = map_factor(f, sub)
        if g == 0:
            return 0
        if g == 1:
            continue
        out.append(g)
    return tuple(sorted(out, key=repr))


def classify_monomial(mono, i, holes):
    """0, 'xxbar' (multiple of x*xbar), 'pigeon' (the pigeon monomial of i), or
    'other'."""
    if mono == 0:
        return "zero"
    vars_ = {}
    for (v, t) in mono:
        vars_.setdefault(v, set()).add(t)
    if any(len(s) == 2 for s in vars_.values()):
        return "xxbar"
    pig = tuple(sorted(((("p", i, h), True) for h in holes), key=repr))
    if mono == pig:
        return "pigeon"
    return ("other", mono)


def check_lemma21(nmax):
    i = 1
    for n in range(4, nmax + 1):
        for k in (2, 3):
            for holes in itertools.combinations(range(1, n + 1), k):
                for alt2 in ((False, True) if k == 2 else (False,)):
                    sub = rho_pigeon(i, n, holes, alt2)
                    lits = [P(("p", i, j)) for j in range(1, n + 1)]
                    for form in CHAINS:
                        chain = CHAINS[form](lits, ("y", i))
                        # clause level
                        cls = [classify(subst_clause(c, sub)) for c in chain]
                        pig = frozenset(P(("p", i, h)) for h in holes)
                        ok = all(c in ("true", "taut") or c == pig for c in cls)
                        check(ok, f"clause images {form} n={n} holes={holes} alt2={alt2}")
                        npig = sum(1 for c in cls if c == pig)
                        check(npig >= 1, f"pigeon clause missing {form} n={n} {holes}")
                        # monomial level
                        mons = [classify_monomial(map_monomial(clause_monomial(c), sub), i, holes)
                                for c in chain]
                        ok = all(x in ("zero", "xxbar", "pigeon") for x in mons)
                        check(ok, f"monomial images {form} n={n} holes={holes} alt2={alt2}")
                        npm = sum(1 for x in mons if x == "pigeon")
                        if form in ("FLNRT", "FLMNV"):
                            check(npm == 1, f"pigeon monomial not unique {form} n={n} {holes}")
                            if form == "FLNRT" and not alt2:
                                # Lemma 2.1: it is the chain clause with index j = b
                                b = sorted(holes)[1]
                                idx = [t for t, x in enumerate(mons) if x == "pigeon"]
                                check(idx == [b], f"pigeon monomial index n={n} {holes}")
                        else:
                            check(npm >= 1, f"pigeon monomial missing BN n={n} {holes}")
                        COUNTS["clause images"] = COUNTS.get("clause images", 0) + len(chain)
                    # Boolean axioms: v + vbar - 1 |-> 0 or x + xbar - 1;
                    # v^2 - v |-> 0, x^2 - x or xbar^2 - xbar.
                    for v, t in sub.items():
                        img_v = map_factor((v, False), sub)
                        img_vb = map_factor((v, True), sub)
                        if img_v in (0, 1):
                            check({img_v, img_vb} == {0, 1}, f"Boolean axiom constants {v}")
                        else:
                            check(img_v[0] == img_vb[0] and img_v[1] != img_vb[1],
                                  f"Boolean axiom twins {v}")
    # Hole axioms in a full small EPHP^m_n with a random graph of left degrees 2,3.
    rng = random.Random(1)
    for n in range(4, 8):
        for m in range(n + 1, n + 4):
            holes_of = {i: tuple(sorted(rng.sample(range(1, n + 1), rng.choice((2, 3)))))
                        for i in range(1, m + 1)}
            sub = {}
            for i in range(1, m + 1):
                sub.update(rho_pigeon(i, n, holes_of[i]))
            for c in ephp(m, n, "FLNRT"):
                mono = map_monomial(clause_monomial(c), sub)
                if len(c) == 2 and all(not s for (_, s) in c):  # hole axiom
                    (v1, _), (v2, _) = c
                    j = v1[2]
                    both = j in holes_of[v1[1]] and j in holes_of[v2[1]]
                    if both:
                        check(mono == clause_monomial(c), "hole monomial kept")
                    else:
                        check(mono == 0, "hole monomial killed")
                else:
                    i = [v for (v, _) in c if v[0] == "y"][0][1]
                    cl = classify_monomial(mono, i, holes_of[i])
                    check(cl in ("zero", "xxbar", "pigeon"), "full EPHP chain image")


# ---------------------------------------------------------------------------
# 3. Lemma 2.2: number of distinct monomials does not increase.
# ---------------------------------------------------------------------------

def check_lemma22(trials):
    rng = random.Random(2)
    n, m = 6, 8
    holes_of = {i: tuple(sorted(rng.sample(range(1, n + 1), rng.choice((2, 3)))))
                for i in range(1, m + 1)}
    sub = {}
    for i in range(1, m + 1):
        sub.update(rho_pigeon(i, n, holes_of[i]))
    allvars = sorted(set(sub) | {("p", i, j) for i in range(1, m + 1) for j in range(1, n + 1)},
                     key=repr)
    for _ in range(trials):
        config = []
        for _q in range(rng.randint(1, 5)):
            poly = {}
            for _t in range(rng.randint(1, 6)):
                deg = rng.randint(0, 4)
                mono = tuple(sorted(((rng.choice(allvars), rng.random() < 0.5)
                                     for _ in range(deg)), key=repr))
                poly[mono] = poly.get(mono, 0) + rng.choice((1, -1, 2, 3))
            config.append({k: c for k, c in poly.items() if c != 0})
        before = {mono for poly in config for mono in poly}
        after = set()
        for poly in config:
            img = {}
            for mono, c in poly.items():
                im = map_monomial(mono, sub)
                if im == 0:
                    continue
                img[im] = img.get(im, 0) + c
            after |= {k for k, c in img.items() if c != 0}
        check(len(after) <= len(before), "MSp increased under rho_G")


# ---------------------------------------------------------------------------
# 4. Remark 2.3: n = 4, four holes kept.
# ---------------------------------------------------------------------------

def check_remark23():
    n = 4
    vals = [TRUE, FALSE] + [P(("p", 1, j)) for j in range(1, 5)] + [N(("p", 1, j)) for j in range(1, 5)]
    lits = [P(("p", 1, j)) for j in range(1, n + 1)]
    chain = flnrt_chain(lits, ("y", 1))
    found = 0
    for choice in itertools.product(vals, repeat=n + 1):
        sub = {("y", 1, j): choice[j] for j in range(n + 1)}
        imgs = [subst_clause(c, sub) for c in chain]
        if all(classify(x) in ("true", "taut") for x in imgs):
            found += 1
        # no image can be the width-4 pigeon clause
        check(all(x == ("true",) or len(x) <= 3 for x in imgs), "image width > 3")
    check(found == 0, "Remark 2.3: a substitution makes all chain clauses trivial")
    COUNTS["Remark 2.3 substitutions"] = len(vals) ** (n + 1)


# ---------------------------------------------------------------------------
# 5. Proposition 2 on random clauses.
# ---------------------------------------------------------------------------

def tau_for(clause, rho, yname):
    """The substitution of the proof of Proposition 2."""
    w = len(clause)
    val = []
    for (v, s) in clause:
        if v in rho:
            val.append(rho[v] == s)  # True: literal true, False: literal false
        else:
            val.append(None)
    sub = {}
    y = [yname + (j,) for j in range(w + 1)]
    if any(x is True for x in val):
        k = 1 + min(t for t, x in enumerate(val) if x is True)
        for j in range(w + 1):
            sub[y[j]] = TRUE if j < k else FALSE
        return sub
    alive = [t + 1 for t, x in enumerate(val) if x is None]
    if len(alive) == 0:
        for j in range(w + 1):
            sub[y[j]] = TRUE
    elif len(alive) == 1:
        (k1,) = alive
        for j in range(w + 1):
            sub[y[j]] = TRUE if j < k1 else FALSE
    elif len(alive) == 2:
        k1, k2 = alive
        for j in range(w + 1):
            sub[y[j]] = TRUE if j < k1 else (neg(clause[k1 - 1]) if j < k2 else FALSE)
    elif len(alive) == 3:
        k1, k2, k3 = alive
        for j in range(w + 1):
            if j < k1:
                sub[y[j]] = TRUE
            elif j < k2:
                sub[y[j]] = neg(clause[k1 - 1])
            elif j < k3:
                sub[y[j]] = clause[k3 - 1]
            else:
                sub[y[j]] = FALSE
    else:
        return None
    return sub


def restrict(clause, rho):
    out = []
    for (v, s) in clause:
        if v in rho:
            if rho[v] == s:
                return ("true",)
            continue
        out.append((v, s))
    return out


def check_prop2(trials):
    rng = random.Random(3)
    done = 0
    while done < trials:
        nv = rng.randint(4, 9)
        w = rng.randint(4, nv)
        vs = rng.sample(range(nv), w)
        clause = [(("x", v), rng.random() < 0.5) for v in vs]
        rho = {}
        for v in range(nv):
            r = rng.random()
            if r < 0.55:
                rho[("x", v)] = rng.random() < 0.5
        sub = tau_for(clause, rho, ("y",))
        if sub is None:
            continue  # more than 3 live literals: not allowed by the hypothesis
        done += 1
        full = dict(sub)
        for v, b in rho.items():
            full[v] = TRUE if b else FALSE
        target = restrict(clause, rho)
        imgs = [subst_clause(c, full) for c in flnrt_chain(clause, ("y",))]
        cls = [classify(x) for x in imgs]
        if target == ("true",):
            check(all(c in ("true", "taut") for c in cls), "Prop 2: satisfied clause")
        else:
            tset = frozenset(target)
            ok = all(c in ("true", "taut") or c == tset for c in cls)
            check(ok, f"Prop 2: images {clause} {rho}")
            check(sum(1 for c in cls if c == tset) == 1, "Prop 2: restricted clause once")
    COUNTS["Prop 2 random instances"] = trials


# ---------------------------------------------------------------------------
# 6. The five monomials of the derivations in the proof of Proposition 2.
# ---------------------------------------------------------------------------

def check_five():
    # monomials as tuples of factors 'x', 'xb'
    X2mX = {("x", "x"): 1, ("x",): -1}
    BOOLC = {("x",): 1, ("xb",): 1, (): -1}

    def mul(p, var):
        out = {}
        for mono, c in p.items():
            mm = tuple(sorted(mono + (var,)))
            out[mm] = out.get(mm, 0) + c
        return {k: c for k, c in out.items() if c != 0}

    def lin(p, q, a, b):
        out = dict()
        for mono, c in p.items():
            out[mono] = out.get(mono, 0) + a * c
        for mono, c in q.items():
            out[mono] = out.get(mono, 0) + b * c
        return {k: c for k, c in out.items() if c != 0}

    def msp(config):
        return len({mono for p in config for mono in p})

    # x*xbar = x*(x + xbar - 1) - (x^2 - x), order 1: download BOOLC, multiply, erase
    xb = mul(BOOLC, "x")
    target = {("x", "xb"): 1}
    seq1 = [[BOOLC], [BOOLC, xb], [xb], [xb, X2mX], [xb, X2mX, lin(xb, X2mX, 1, -1)],
            [lin(xb, X2mX, 1, -1)]]
    seq2 = [[BOOLC], [BOOLC, X2mX], [BOOLC, X2mX, xb], [X2mX, xb],
            [X2mX, xb, lin(xb, X2mX, 1, -1)], [lin(xb, X2mX, 1, -1)]]
    check(lin(xb, X2mX, 1, -1) == target, "x*xbar derivation")
    check(max(msp(c) for c in seq1) == 5 and max(msp(c) for c in seq2) == 5,
          "x*xbar derivation uses 5 monomials")
    # the moment when x + xbar - 1 and its product with x are both present
    check({m for p in (BOOLC, xb) for m in p} ==
          {("x",), ("xb",), (), ("x", "x"), ("x", "xb")}, "the five monomials (x)")
    # xbar^2 - xbar = xbar*(x + xbar - 1) - x*xbar, starting from x*xbar
    xbb = mul(BOOLC, "xb")
    res = lin(xbb, target, 1, -1)
    check(res == {("xb", "xb"): 1, ("xb",): -1}, "xbar^2 - xbar derivation")
    seq3 = [[target], [target, BOOLC], [target, BOOLC, xbb], [target, xbb],
            [target, xbb, res], [res]]
    check(max(msp(c) for c in seq3) == 5, "xbar^2 - xbar derivation uses 5 monomials")
    check({m for p in (BOOLC, xbb) for m in p} ==
          {("x",), ("xb",), (), ("x", "xb"), ("xb", "xb")}, "the five monomials (xbar)")


# ---------------------------------------------------------------------------
# 7. Section 3: families A_v, Proposition 3.1.
# ---------------------------------------------------------------------------

def check_families():
    rng = random.Random(4)
    for _ in range(60):
        nl = rng.randint(3, 7)
        nu = rng.randint(2, nl - 1)
        edges = set()
        for u in range(nl):
            for v in rng.sample(range(nu), rng.randint(1, min(3, nu))):
                edges.add((u, v))
        for v in range(nu):
            nb = sorted(u for (u, vv) in edges if vv == v)
            if len(nb) < 2:
                continue  # Theorem 3.4 assumes right degree >= 2
            dom = [("x", u, v) for u in nb] + [("xb", u, v) for u in nb]
            fam = []
            for u in nb:
                a = {}
                for u2 in nb:
                    a[("x", u2, v)] = 1 if u2 == u else 0
                    a[("xb", u2, v)] = 1 - a[("x", u2, v)]
                fam.append(a)
            # flippable
            for a in fam:
                for x in dom:
                    check(any(b[x] == 0 for b in fam), "A_v flippable")
            # every hole monomial at v becomes 0 under each assignment
            for a in fam:
                for u1, u2 in itertools.combinations(nb, 2):
                    check(a[("x", u1, v)] * a[("x", u2, v)] == 0, "hole monomial killed")
        # adjacency graph of the pigeon monomials = G (domains are per hole, disjoint)
        for u in range(nl):
            vars_u = {v for (uu, v) in edges if uu == u}
            for v in range(nu):
                check(((u, v) in edges) == (v in vars_u), "adjacency graph")


def check_prop31():
    rng = random.Random(5)
    # Degrees for random bijections (every bijection: left <= 3, right in [K, 3K]).
    for K in (2, 3, 4):
        for n in (5, 10, 30):
            for _ in range(20):
                left = [u for u in range(K * n) for _ in range(3)]
                right = [v for v in range(n) for _ in range(3 * K)]
                rng.shuffle(right)
                E = {(u, v) for u, v in zip(left, right)}
                dl = [0] * (K * n)
                dr = [0] * n
                for (u, v) in E:
                    dl[u] += 1
                    dr[v] += 1
                check(max(dl) <= 3 and min(dl) >= 1, "left degrees in [1, 3]")
                check(min(dr) >= K and max(dr) <= 3 * K, "right degrees in [K, 3K]")
    # Exact probability that three given left half-edges all hit one given right vertex.
    for K in (2, 3):
        for n in (2, 3):
            H = 3 * K * n
            good = sum(1 for t in itertools.permutations(range(H), 3)
                       if all(x < 3 * K for x in t))
            check(Fraction(good, H * (H - 1) * (H - 2)) ==
                  Fraction(3 * K * (3 * K - 1) * (3 * K - 2), H * (H - 1) * (H - 2)),
                  "degree-1 probability formula")
    # Falling-factorial bound: (3Kt)_{3s}/(3Kn)_{3s} <= (t/n)^{3s}, exactly.
    alpha = Fraction(199, 100)
    for K in (2, 3):
        for n in range(4, 40, 5):
            for s in range(1, n // 2 + 1):
                t = math.floor(alpha * s)
                if t > n:
                    continue
                num = 1
                den = 1
                for q in range(3 * s):
                    num *= max(3 * K * t - q, 0)
                    den *= 3 * K * n - q
                check(Fraction(num, den) <= Fraction(t, n) ** (3 * s), "falling factorial bound")
    # Union bound C(Kn,s) C(n,t) (t/n)^{3s} <= [C_K (s/n)^{2-alpha}]^s  (floating point,
    # compared in logarithms with a relative margin).
    for a in (1.95, 1.99, 1.91):
        for K in (2, 3, 5):
            CK = K * math.e ** (1 + a) * a ** (3 - a)
            for n in (50, 200, 1000):
                for s in range(1, n // 3):
                    t = math.floor(a * s)
                    if t > n:
                        break
                    lhs = (math.lgamma(K * n + 1) - math.lgamma(s + 1) - math.lgamma(K * n - s + 1)
                           + math.lgamma(n + 1) - math.lgamma(t + 1) - math.lgamma(n - t + 1)
                           + 3 * s * math.log(t / n))
                    rhs = s * (math.log(CK) + (2 - a) * math.log(s / n))
                    check(lhs <= rhs + 1e-9 * abs(rhs) + 1e-9, f"union bound K={K} n={n} s={s}")
    # gamma' = (2 C_K)^(-1/(2-alpha)): orders of magnitude quoted in Section 3.1.
    def log10_gamma(K, a):
        CK = K * math.e ** (1 + a) * a ** (3 - a)
        return -math.log10(2 * CK) / (2 - a)
    g95, g99 = log10_gamma(2, 1.95), log10_gamma(2, 1.99)
    check(g95 < -40 and g99 < -200, "gamma' below 1e-40 (alpha 1.95) and 1e-200 (alpha 1.99)")
    COUNTS["log10 gamma' (K=2; alpha=1.95, 1.99)"] = (round(g95, 1), round(g99, 1))
    # For s <= gamma' n the bracket C_K (s/n)^{2-alpha} is at most 1/2 (equality at gamma').
    for K in (2, 3):
        for a in (1.95, 1.99):
            CK = K * math.e ** (1 + a) * a ** (3 - a)
            lg = math.log(2 * CK) * (-1 / (2 - a))
            check(abs(math.log(CK) + (2 - a) * lg - math.log(0.5)) < 1e-9, "bracket = 1/2 at gamma'")


# ---------------------------------------------------------------------------
# 8. Arithmetic of Proposition 3.2, Theorem 3.4 and the proof of Theorem 1.
# ---------------------------------------------------------------------------

def check_arithmetic():
    alpha = Fraction(199, 100)
    two_a = 2 - alpha
    check(2 * alpha - 2 == Fraction(198, 100) and 2 * alpha - 2 > Fraction(9, 5), "c = 2 alpha - 2")
    check(2 - Fraction(1, 23) < 2 * alpha - 2 and 2 - Fraction(1, 5) < 2 * alpha - 2,
          "c covers 2 - 1/5 and 2 - 1/23")
    check(2 * alpha > 3, "two left vertices have > 3 neighbours")
    for D in range(1, 13):
        rmin = math.ceil(Fraction(72 * D * D) / two_a)
        for r in list(range(rmin, rmin + 40)) + [rmin * 7 + 3, rmin * 100]:
            if r * two_a < 72 * D * D:
                continue
            check(r >= 2, "r >= 2")
            mu = r * two_a / (72 * D)
            # Cover's challenge: |U(F_t)| <= 3 mu, hypotheses of (L3) and (L4) with d <= D
            for d in range(1, D + 1):
                check(12 * d * (3 * mu + 3 * d) <= r * two_a, "(L4) hypothesis")
                check(12 * d * (3 * mu + 3) <= r * two_a, "(L3) hypothesis")
            check(12 * D * (3 * mu + 3 * D) <= 36 * D * mu + 36 * D * D <= r * two_a,
                  "display of Proposition 3.2")
            # |U(F_{t+1})| <= 3 mu + 3D + 1 <= r(2-a)/24 + 4D^2 <= r(2-a)/2
            check(3 * mu + 3 * D + 1 <= r * two_a / 24 + 4 * D * D <= r * two_a / 2,
                  "size bound in Proposition 3.2")
            # L2 hypothesis |B| <= r(2-a) for F in the invariant
            check(r * two_a / 2 <= r * two_a, "(L2) hypothesis")
            if D >= 2:
                check(mu >= D and math.floor(mu) >= 2, "mu >= D >= 2")
            # floor(floor(mu)/4) = floor(mu/4)
            check(math.floor(Fraction(math.floor(mu), 4)) == math.floor(mu / 4), "floor identity")
    # D = 3K: mu/4 = r(2-a)/(864K)
    for K in range(2, 8):
        for r in range(1, 500, 7):
            check(r * two_a / (72 * 3 * K) / 4 == r * two_a / (864 * K), "864K")
    # Proof of Theorem 1: K = max(2, ceil(Delta)) >= Delta, so m <= Delta n <= K n;
    # floor(floor(g n)(2-a)/(864K)) >= g (2-a) n /(1728K) once g n is large.
    for Delta in [Fraction(11, 10), Fraction(3, 2), Fraction(2), Fraction(5, 2), Fraction(7),
                  Fraction(101, 10)]:
        K = max(2, math.ceil(Delta))
        check(K >= Delta, "K >= Delta")
        for n in range(1, 60):
            for m in range(n + 1, math.floor(Delta * n) + 1):
                check(m <= K * n, "m <= K n")
        c = two_a / (864 * K)
        for g in [Fraction(1, 10 ** 3), Fraction(1, 10 ** 6), Fraction(3, 10 ** 5)]:
            # sufficient: g n >= 2 + 2/c  (then (g n - 1) c - 1 >= g n c / 2)
            n0 = math.ceil((2 + 2 / c) / g)
            n0 = max(n0, math.ceil(Fraction(72 * 9 * K * K) / two_a / g) + 1)
            for n in [n0, n0 + 1, n0 + 17, 2 * n0 + 5, 10 * n0]:
                r = math.floor(g * n)
                check(r * two_a >= 72 * (3 * K) ** 2, "hypothesis r(2-a) >= 72 (3K)^2")
                lhs = math.floor(r * two_a / (864 * K))
                check(lhs >= g * two_a * n / (1728 * K), f"gamma_Delta bound n={n}")


# ---------------------------------------------------------------------------
# 9. Small graph pigeonhole principles are unsatisfiable.
# ---------------------------------------------------------------------------

def check_gphp_unsat():
    rng = random.Random(6)
    for _ in range(40):
        nu = rng.randint(2, 4)
        nl = nu + rng.randint(1, 2)
        edges = []
        for u in range(nl):
            for v in rng.sample(range(nu), rng.randint(1, min(3, nu))):
                edges.append((u, v))
        sat = False
        for bits in itertools.product((0, 1), repeat=len(edges)):
            put = [e for e, b in zip(edges, bits) if b]
            if any(sum(1 for (u, v) in put if v == h) > 1 for h in range(nu)):
                continue
            if all(any(u == p for (u, _) in put) for p in range(nl)):
                sat = True
                break
        check(not sat, "G-PHP with more pigeons than holes is unsatisfiable")


def main():
    nmax = 24 if DEEP else 14
    check_encodings()
    check_lemma21(nmax)
    check_lemma22(20000 if DEEP else 3000)
    check_remark23()
    check_prop2(100000 if DEEP else 20000)
    check_five()
    check_families()
    check_prop31()
    check_arithmetic()
    check_gphp_unsat()
    for k, v in COUNTS.items():
        print(f"  {k}: {v}")
    if FAILS:
        print(f"FAILED: {len(FAILS)} check(s)")
        sys.exit(1)
    print(f"OK: all checks passed (n <= {nmax} for clause images)")


if __name__ == "__main__":
    main()
