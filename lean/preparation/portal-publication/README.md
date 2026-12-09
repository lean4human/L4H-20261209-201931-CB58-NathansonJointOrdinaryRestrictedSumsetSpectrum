# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Nathanson’s Problem 18b on the joint spectrum of ordinary and restricted sumset sizes

## Original statement

    For positive integers $h$ and $k$, compute the set of all pairs $(|hA|,|\widehat{hA}|)$ realized by $k$-element sets $A\subseteq\mathbb Z$. Show that this set $\mathcal J_{h,k}$ is given by the following finite enumeration.
    
    $$
    \mathcal J_{h,k}
    =\{(|hB|,|\widehat{hB}|)\mid B\subseteq [0,M(h,k)]\cap\mathbb Z,\ |B|=k\},
    \qquad M(h,k)=(k-1)!\,h^{k-1}.
    $$

## Source or original work

    Melvyn B. Nathanson, Problems in Additive Number Theory, VI: Sizes of Sumsets of Finite Sets, arXiv:2411.02365v5 (2025), DOI 10.48550/arXiv.2411.02365.

## Definitions and assumptions

    The ordinary sumset $hA$ consists of sums of exactly $h$ elements of $A$, with repetitions allowed. The restricted sumset $\widehat{hA}$ consists of sums of exactly $h$ distinct elements of $A$. Both coordinates count distinct sum values for the same $A$ at the same $h$. If $h>k$, the second coordinate is $0$. In the final sentence of Problem 18, the opening reference to integer sets gives $G=\mathbb Z$, and the second entry is read as the cardinality $|\widehat{hA}|$.
