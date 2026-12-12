# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    OEIS A397436 conjecture two on supercongruences for scaled indices

## Original statement

    For each nonnegative integer $m$, define
    
    $$
    a(m)=\sum_{k=0}^{m}\binom{-m}{k}\binom{-3m}{k}.
    $$
    
    The conjecture asserts that for every prime $p\ge 5$ and all integers $n\ge 2$ and $r\ge 1$,
    
    $$
    a(np^r)\equiv a(np^{r-1})\pmod{p^{3r}}.
    $$

## Source or original work

    The On-Line Encyclopedia of Integer Sequences, entry A397436, revision 44 of October 28, 2026, conjecture two in the comments. The entry is credited to Peter Bala.

## Definitions and assumptions

    The binomial coefficients use the generalized definition for an integer upper argument $x$ and a nonnegative integer lower argument $k$.
    
    $$
    \binom{x}{0}=1,\qquad
    \binom{x}{k}=\frac{x(x-1)\cdots(x-k+1)}{k!}\quad(k\ge 1).
    $$
    
    The starting index $n$ may be divisible by $p$.
