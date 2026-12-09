# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Luo et al.’s one-half activity bound for Glauber simulated annealing (Eq. 39)

## Original statement

    For a Glauber simulated annealing run from the Gibbs distribution, define its discrete activity at step $k$ by Eq. (33).
    $$
    A^D(k)=\sum_{j\in V}\sum_{\substack{i\in V\\i\ne j}}P_{ij}(k+1)\,p_j(k).
    $$
    Does every run under the assumptions below satisfy $A^D(k)\le \tfrac12$ at every integer $0\le k\le\kappa$, including $k=0$?

## Source or original work

    Luo, Zhen, Liu, Ebler and Dahlsten proposed Eq. (39) in §IV.B of arXiv:2311.10424v1 (2023). The surrounding argument uses equal-sized neighbourhoods. Figure 1 reports numerical evidence from a seven-spin Sherrington–Kirkpatrick model.

## Definitions and assumptions

    Let $V$ be a nonempty finite set of states with real energies $E_i$. The neighbourhoods $N(j)$ define an undirected simple graph in which each state has exactly $d\ge 1$ neighbours. Let $\kappa\ge 0$ be an integer. The inverse temperatures satisfy $0<\beta(0)<\cdots<\beta(\kappa+1)$. The final inverse temperature in this list supplies the transition probabilities used to evaluate $A^D(\kappa)$.
    
    The Gibbs distribution is
    $$
    \gamma_i(t)=\frac{\exp(-\beta(t)E_i)}{\sum_{\ell\in V}\exp(-\beta(t)E_\ell)}.
    $$
    
    Use the Glauber transition probabilities
    $$
    P_{ij}(t)=\frac{\gamma_i(t)}{d\bigl(\gamma_i(t)+\gamma_j(t)\bigr)}
    \quad \text{if }i\in N(j).
    $$
    Set $P_{ij}(t)=0$ for distinct non-neighbours and $P_{jj}(t)=1-\sum_{\ell\ne j}P_{\ell j}(t)$. For $0\le t\le\kappa$, $p(t)$ is a probability vector with $p(0)=\gamma(0)$. For $0\le t<\kappa$, evolve it by $p_i(t+1)=\sum_{j\in V}P_{ij}(t+1)p_j(t)$.
