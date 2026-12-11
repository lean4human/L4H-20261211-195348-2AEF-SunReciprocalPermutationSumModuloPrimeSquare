# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Sun’s conjecture on a reciprocal permutation sum modulo a prime square

## Original statement

    For every prime $p>3$ and every integer $a$ with $p\nmid a$, let $S_p$ be the group of all permutations of $\{1,\ldots,p\}$. Prove or disprove the congruence.
    
    $$
    \sum_{\substack{\tau\in S_p\\ \forall j\in\{1,\ldots,p\},\ p\nmid (aj+\tau(j))}}\ \prod_{j=1}^{p}\frac{1}{aj+\tau(j)}\equiv 0\pmod{p^2}.
    $$
    
    Each denominator is invertible modulo $p^2$, so the congruence is read by reducing each rational factor using the inverse of its denominator modulo $p^2$.

## Source or original work

    Zhi-Wei Sun, Arithmetic properties of some permanents, arXiv preprint version seven, June 2022, Section Four, page twenty-five, Conjecture Four dot Two, part two.

## Definitions and assumptions

    The integer $p$ is prime and satisfies $p>3$. The parameter $a$ is an integer with $p\nmid a$.
