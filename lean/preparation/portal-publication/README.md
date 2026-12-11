# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Optimality of the two-row bad science matrix

## Original statement

    For a real matrix $A$ with two rows and $n$ columns, define
    
    $$\beta(A)=2^{-n}\sum_{x\in\{-1,1\}^n}\max_{i\in\{1,2\}}\left|(Ax)_i\right|.$$
    
    For each integer $n\geq 2$, consider the following matrix.
    
    $$B_n=\frac{1}{\sqrt{2}}\begin{bmatrix}H_2&0_{2\times(n-2)}\end{bmatrix},\qquad H_2=\begin{bmatrix}1&1\\1&-1\end{bmatrix}.$$
    
    Show that $B_n$ has unit Euclidean rows and that every real matrix $A$ of the same shape with unit Euclidean rows satisfies
    
    $$\beta(A)\leq \beta(B_n).$$
    
    The displayed matrix has objective value $\sqrt{2}$.

## Source or original work

    Alex Albors, Hisham Bhatti, Lukshya Ganjoo, Raymond Guo, Dmitriy Kunisky, Rohan Mukherjee, Alicia Stepin, Tony Zeng, On the Structure of Bad Science Matrices, arXiv preprint, version 2, 20 January 2025. Conjecture 1 appears in the Wide Matrices section on page 7. The introduction defines the objective on page 1.

## Definitions and assumptions

    The column count $n$ is any integer at least two. The entries of $A$ are real and $\sum_{j=1}^n A_{ij}^2=1$ for each $i\in\{1,2\}$. The average counts each of the $2^n$ sign vectors once.
