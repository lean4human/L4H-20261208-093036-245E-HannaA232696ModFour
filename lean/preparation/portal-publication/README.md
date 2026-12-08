# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hanna’s modulo 4 conjecture for OEIS A232696

## Original statement

    Let $A(x)\in\mathbb{Q}[[x]]$ be the unique formal power series satisfying
    
    $$A'(x)=A\!\left(\frac{x}{A'(x)}\right),\qquad A(0)=1.$$
    
    The terms of OEIS A232696 are the signed integer exponential coefficients
    
    $$a(n)=n!\,[x^n]A(x).$$
    
    Hanna conjectured that
    
    $$4\mid a(n)\qquad\text{for every }n\ge 10.$$

## Source or original work

    Paul D. Hanna, OEIS A232696 (2013). COMMENTS, second congruence under CONJECTURES, “a(n) == 0 (mod 2^2) for n>=10.” The NAME gives the defining equation.

## Definitions and assumptions

    The derivative is formal. Taking constant terms in the equation gives $A'(0)=A(0)=1$, so $A'(x)$ is invertible in $\mathbb{Q}[[x]]$ and $x/A'(x)$ has zero constant term. The substitution is therefore well defined. The index $n$ is a nonnegative integer and $[x^n]$ extracts the ordinary coefficient. Since $a(n)$ is a signed integer, the divisibility is in $\mathbb{Z}$.
