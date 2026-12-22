# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Subdividing an edge of a weighted tree preserves span lengths

## Original statement

    Let $T$ be a finite tree with positive edge lengths. Replace an edge $uv$ of length $\ell$ by a path $u=x_0,x_1,\dots,x_k,x_{k+1}=v$ through $k\ge 1$ new vertices whose edges have positive lengths $c_0,\dots,c_k$ with $c_0+\dots+c_k=\ell$. Then for every set $A$ of leaves of $T$, the span length $w(A)$ in the new tree equals $w_T(A)$.

## Source or original work

    Fangyuan Lin, What random subtree lengths reveal about trees, arXiv version 1, Section 1.1.

## Definitions and assumptions

    The span length $w_T(A)$ is the total length of the smallest subtree containing $A$, equivalently the total length of the edges $e$ such that $A$ meets both components of $T-e$. The other edges keep their lengths.
