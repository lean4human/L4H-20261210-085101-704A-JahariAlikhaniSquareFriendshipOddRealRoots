# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Real domination roots of square friendship graphs with an odd petal count (Jahari–Alikhani, Conjecture 1)

## Original statement

    Prove or refute the assertion that for every positive odd integer $n$ and every $x\in\mathbb{R}$ with $x\ne 0$, the domination polynomial of $F_{4,n}$ satisfies $D(F_{4,n},x)\ne 0$.

## Source or original work

    Somayeh Jahari and Saeid Alikhani, Domination polynomial of generalized friendship and generalized book graphs, arXiv:1501.05856v1 (2015). §2, Conjecture 1, printed and PDF p. 6. The definitions are in §1, pp. 1–2, and §2, pp. 2–3.

## Definitions and assumptions

    The finite simple graph $F_{4,n}$ consists of $n$ copies of the four-cycle $C_4$ that share one vertex and are otherwise disjoint. A vertex subset $S$ dominates this graph if each vertex either belongs to $S$ or has a neighbor in $S$. The ordinary domination polynomial counts each dominating subset once.
    
    $$
    D(F_{4,n},x)=\sum_{S\text{ dominates }F_{4,n}} x^{|S|}.
    $$
