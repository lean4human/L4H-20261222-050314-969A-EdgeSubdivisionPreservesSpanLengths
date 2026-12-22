# Subdividing an edge of a weighted tree preserves span lengths

## Original statement

Let $T$ be a finite tree with positive edge lengths. Replace an edge $uv$ of length $\ell$ by a path $u=x_0,x_1,\dots,x_k,x_{k+1}=v$ through $k\ge 1$ new vertices whose edges have positive lengths $c_0,\dots,c_k$ with $c_0+\dots+c_k=\ell$. Then for every set $A$ of leaves of $T$, the span length $w(A)$ in the new tree equals $w_T(A)$.

## Source or original work

Fangyuan Lin, What random subtree lengths reveal about trees, arXiv version 1, Section 1.1.

## Definitions and assumptions

The span length $w_T(A)$ is the total length of the smallest subtree containing $A$, equivalently the total length of the edges $e$ such that $A$ meets both components of $T-e$. The other edges keep their lengths.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Section 1 opening and Section 1.1, the problem setting and Question 1.2

https://arxiv.org/pdf/2612.02091v1

Paper 6b29e964c2d5ca259e1da989 / 6 / s1-1

SHA-256: 03e4d8690a055c46b01784e97ad68a369a3f4f210f72d162da3ef2418eaf8396

Page 3, Section 1.1, sentence after Figure 1 on subdividing an edge

Subdividing an edge into shorter edges does not change any span length.
