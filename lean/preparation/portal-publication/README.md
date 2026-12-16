# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Erdős’s asymptotic enumeration problem for labelled Latin squares

## Original statement

    Erdős asked for an asymptotic formula for the number of Latin squares. Let $L(n)$ count the labelled Latin squares of order $n$. Prove that the explicit answer given by Mineev and Devin has relative error tending to zero.
    
    $$\lim_{n\to\infty}\frac{L(n)}{e^{5/6-n/2}\,\dfrac{(n!)^{3n}}{(n^2)!}}=1.$$

## Source or original work

    Paul Erdős, On the combinatorial problems which I would most like to see solved, Combinatorica 1 (1981), 25–42. Author archive, PDF page 11, paragraph beginning “Kaplansky and I proved”.

## Definitions and assumptions

    Let $n$ range over the positive integers. A Latin square of order $n$ is an $n\times n$ array in which every row and column contains each of the symbols $1,\ldots,n$ exactly once. Row, column and symbol labels are fixed. Arrays that differ in any entry are counted separately.
