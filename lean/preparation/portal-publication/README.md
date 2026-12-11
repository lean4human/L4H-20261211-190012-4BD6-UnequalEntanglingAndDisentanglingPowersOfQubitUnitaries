# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Can a multiqubit unitary have unequal entangling and disentangling powers?

## Original statement

    Does there exist an integer $N\ge 3$ and a unitary operator $U$ on $(\mathbb C^2)^{\otimes N}$ such that
    $$E_N(U)\ne D_N(U)?$$

## Source or original work

    Mrinmoy Samanta, Sudipta Mondal and Aditi Sen (De), 2025 preprint. The question appears on page two at the end of Section Two, subsection A. The powers are defined in Equations One and Two, and the measure in Appendix A, subsection One. Section Three, subsection One reports numerical evidence from explicit non-diagonal circuits.

## Definitions and assumptions

    Let $\mathcal S_N$ be the set of normalized fully separable pure states, namely products of $N$ single-qubit pure states. Let $\mathcal B_N$ be the set of normalized pure states that factor across at least one bipartition into two nonempty sets of qubits. For a normalized pure state $\psi$, define the generalized geometric measure by
    $$G(\psi)=1-\max_{\phi\in\mathcal B_N}|\langle\phi,\psi\rangle|^2.$$
    The entangling and disentangling powers both optimize over all fully separable input states.
    $$E_N(U)=\max_{\psi\in\mathcal S_N}G(U\psi),\qquad D_N(U)=E_N(U^\dagger)=\max_{\psi\in\mathcal S_N}G(U^\dagger\psi).$$
