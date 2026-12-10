# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Critical points and values of the KdV momentum map in the complex region

## Original statement

    Determine all critical points of $\Phi$ on $U$, that is, all $q\in U$ with $\operatorname{rank}_{\mathbb R}d\Phi_q<2$, and find all their critical values. For each real pair $(H,F)$, can membership in this set of critical values be characterized by the multiple nonreal roots of the separation polynomial
    $$
    P_{H,F}(\lambda)=\lambda H-F-c(\lambda)?
    $$

## Source or original work

    Alexey V. Bolsinov, Andrey Yu. Konyaev, Vladimir S. Matveev. Research problems on relations of Integrable Systems, Liouville Foliations, and Nijenhuis Geometry. arXiv:2611.39065v1 (2026), Section 4.2, Problem 11, p. 30.

## Definitions and assumptions

    Take $N=2$ and $m(\lambda)=1$ in the Korteweg–de Vries (KdV) system of Section 4.2. Let $c\in\mathbb R[\lambda]$ be a monic quintic with five distinct real roots. Work in the real cotangent coordinates $q=(w,z,p_1,p_2)\in T^*\mathbb R^2$, where $p_1,p_2$ are conjugate to $w,z$, respectively. Set
    $$
    M=\begin{pmatrix}-w&1\\-z&0\end{pmatrix},\qquad c(M)=g_1(w,z)M+g_2(w,z)\operatorname{Id}.
    $$
    Equivalently, $g_1(w,z)\lambda+g_2(w,z)$ is the remainder of $c(\lambda)$ modulo $\lambda^2+w\lambda+z$. The momentum map $\Phi=(h,f)$ is given by
    $$
    \begin{aligned}
    h(q)&=\tfrac12(2p_1p_2+wp_2^2)+g_1(w,z),\\
    f(q)&=\tfrac12(-p_1^2-2wp_1p_2+(z-w^2)p_2^2)-g_2(w,z).
    \end{aligned}
    $$
    Restrict $\Phi$ to the open set $U=\{q:w^2-4z<0\}$, where the two eigenvalues of $M$ are nonreal and conjugate.
