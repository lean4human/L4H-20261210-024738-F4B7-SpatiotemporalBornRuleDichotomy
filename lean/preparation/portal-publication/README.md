# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    When does the Lüders–von Neumann distribution admit a spatiotemporal Born rule?

## Original statement

    For each such pair $(\rho,\mathcal E)$, does there exist a single matrix $W\in M_{de}(\mathbb C)$ such that for every orthogonal projection $P\in M_d(\mathbb C)$ and every orthogonal projection $Q\in M_e(\mathbb C)$,
    
    $$
    \operatorname{Tr}\bigl[W(P\otimes Q)\bigr]
    =\operatorname{Tr}\bigl[\mathcal E(P\rho P)\,Q\bigr],
    $$
    
    if and only if at least one of the following holds?
    
    - The input state is maximally mixed, $\rho=I_d/d$.
    - The channel is discard-and-prepare. There is a single $\sigma\in M_e(\mathbb C)$ with $\sigma\succeq 0$ and $\operatorname{Tr}\sigma=1$ such that $\mathcal E(X)=\operatorname{Tr}(X)\,\sigma$ for every $X\in M_d(\mathbb C)$.

## Source or original work

    James Fullwood, Zhihao Ma and Zhen Wu, The spatiotemporal Born rule is quasiprobabilistic, arXiv:2507.16919v2 (2026). §VI, p. 9, left column, final paragraph. The representation is defined in Eq. (15), p. 8.

## Definitions and assumptions

    Let $d,e\ge 1$ be arbitrary finite dimensions. Let $\rho\in M_d(\mathbb C)$ satisfy $\rho\succeq 0$ and $\operatorname{Tr}\rho=1$, and let $\mathcal E:M_d(\mathbb C)\to M_e(\mathbb C)$ be a complex linear, completely positive, trace-preserving map. Complete positivity means that $\mathcal E\otimes \operatorname{id}_{M_n(\mathbb C)}$ preserves positive semidefiniteness for every $n\in\mathbb N$. Trace preservation holds on all input matrices. An orthogonal projection is a self-adjoint idempotent.
