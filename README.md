# Maximal reciprocal sums and Poisson averages of Turán densities in Erdős problem 538

**Adam Henriksson**

Base formalization by [Christopher Hamilton](https://github.com/hamiltoneyeinc/erdos538-lean/tree/b2d7fe02521c39dc0fd34e1c9990607acd16785f). Finite field construction formalized by [William J. Blair](https://github.com/williamjblair/lean-proofs/blob/4f915a323443bfb1709a6805a013812016dca88a/starfleet/erdos-538/Research/AsymptoticPalette.lean).

[Preprint and Lean sources · v2](https://zenodo.org/records/25267794) · [Formal statement](Challenge.lean) · [Proof](Solution.lean) · [Verification](VERIFICATION.md)

## Erdős problem 538

Let $r\ge2$ be an integer. Call a set $A\subseteq\{1,\ldots,N\}$ admissible if each positive integer $m$ has at most $r$ representations $m=pa$ with $p$ prime and $a\in A$. Write

$$
M_r(N)=\max_{A\text{ admissible}}\sum_{a\in A}\frac1a,
\qquad L=\log\log N.
$$

The restriction includes $m>N$. For instance, when $r=2$ the full interval up to $15$ is excluded by $30=2\cdot15=3\cdot10=5\cdot6$.

[Erdős (1973), p. 124, (4.5)](https://www.renyi.hu/~p_erdos/1973-21.pdf#page=8) obtained the upper bound $M_r(N)\ll r\log N/L$ and asked whether it could be improved. For fixed $r\ge 2$, [Colin Snyder](https://www.erdosproblems.com/forum/thread/538/proof-claims) gave a construction of this order. [William J. Blair](https://github.com/williamjblair/lean-proofs/blob/4f915a323443bfb1709a6805a013812016dca88a/starfleet/erdos-538/Research/FinalMatchingOrder.lean) formalized the matching bounds in Lean.

[Problem 538](https://www.erdosproblems.com/538) asks for the best possible upper bound. The [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/d9f6ffa8dd7fc2b8b597dd1f7a824d27b12b88af/FormalConjectures/ErdosProblems/538.lean) asks for an asymptotic equivalent of the maximum.

## The asymptotic formula

Let $d_{r,j}(m)$ be the largest proportion of the $j$-subsets of an $m$-element set that can be chosen so that each $(j+1)$-subset contains at most $r$ chosen sets. Put

$$
c_{r,0}=1,\qquad c_{r,j}=d_{r,j}(j^3)\quad(j\ge1),\qquad
F_r(z)=\sum_{j\ge0}c_{r,j}\frac{z^j}{j!}.
$$

**Theorem 1.** Uniformly for integers $r\ge2$ as $N\to\infty$,

$$
M_r(N)=F_r(L)\bigl(1+O(\eta(L))\bigr),
\qquad \eta(t)=\frac{1+\log\log t}{\sqrt t}.
$$

The same estimate holds with the sum stopped at $\lfloor 2L\rfloor$. In particular the equivalent can be obtained from finitely many extremal problems for each $N$. For instance, $c_{2,2}=4/7$ follows by maximizing the number of edges in a triangle-free graph on eight vertices. The next coefficient, $c_{2,3}$, involves choosing triples from a set of $27$ vertices.

For a Poisson random variable $X$ of mean $L$, the identity $e^L=\log N$ gives

$$
F_r(L)=\log N\,\mathbb E[c_{r,X}].
$$

## Restricting the primes

Let $M_{r,\mathcal P}(N)$ denote the same maximum when only representations with $p\in\mathcal P$ count. Set

$$
\lambda=\sum_{\substack{p\le N\\ p\in\mathcal P}}\frac1p,
\qquad H_N=\sum_{n=1}^N\frac1n.
$$

**Theorem 2.** As $\lambda\to\infty$, uniformly in the set of primes $\mathcal P$ and in $r\ge2$,

$$
\frac{M_{r,\mathcal P}(N)}{H_N}
=e^{-\lambda} F_r(\lambda)\bigl(1+O(\eta(\lambda))\bigr).
$$

If $r/\log\lambda\to\infty$, then

$$
M_{r,\mathcal P}(N)\sim H_N\min\left(1,\frac r\lambda\right).
$$

## The leading constant

For fixed $r\ge2$, write $\tau_j=\inf_{m\ge j}d_{r,j}(m)$ and $Q_N=L M_r(N)/\log N$.

**Theorem 5.** The sequences $Q_N$, $j\tau_j$ and $j c_{r,j}$ have the same lower limit and the same upper limit. In particular, for $C>0$,

$$
M_r(N)\sim C\frac{\log N}{\log\log N}
\quad\Longleftrightarrow\quad
j c_{r,j}\longrightarrow C.
$$

If $j c_{r,j}$ converges, its limit is positive. Whether it converges for fixed $r$ remains open.

## Proof

Give $n\le N$ probability $1/(nH_N)$. The probability of $n\in A$ is then the reciprocal sum of $A$ divided by $H_N$. Record a prime power $p^k$ in the factorization of $n$ by the pairs $(p,1),\ldots,(p,k)$. Dividing by $p$ deletes the last pair. Thus different representations of a single integer correspond to different deletions from one set.

For the lower bound, randomly permute an extremal family at each size and retain integers whose sets of pairs are selected. For the upper bound, fix the part of the integer outside a suitable range of primes. The squarefree products of the remaining primes give a weighted family subject to the same restriction on deletions. The choice of range controls the error caused by the cutoff at $N$.

Both bounds lead to Poisson averages. To recover the lower and upper limits from the average, use the monotonicity of $\tau_j$ and take Poisson means on either side of $j$. Concentration bounds then compare the average with the individual densities.

## Formal statements

[Challenge.lean](Challenge.lean) imports only Mathlib. It defines the coefficients and the answer before stating the eight results. [Solution.lean](Solution.lean) proves them in the namespace `Erdos538.Results`. The numbers refer to [preprint v2](https://doi.org/10.5281/zenodo.25267794).

| Declaration | Assertion |
| --- | --- |
| `asymptotic` | The equivalent for each fixed $r\ge2$ in the Formal Conjectures formulation. |
| `uniform_estimate` | Equation (2) with one constant and threshold for all $r\ge2$, and $\eta(t)\to0$. |
| `finite_estimate` | The same relative estimate through $\lfloor 2L\rfloor$. |
| `restricted_primes` | Equation (3) for arbitrary sets of allowed primes. |
| `growing_multiplicity` | Equation (4) with a uniform threshold on $r/\log\lambda$ for each error tolerance. |
| `extremal_limits` | Both equalities of lower and upper limits in (11). |
| `constant_iff` | The criterion for each prescribed positive $C$. |
| `existence_iff` | Existence of a positive leading constant if and only if $j c_{r,j}$ converges. |

All eight results are unconditional. They use only propositional extensionality, classical choice and the quotient axiom. The two density estimates of [Pikhurko, Yang and Zhu](https://arxiv.org/abs/2610.11757v2) used for the lower bound in (12) enter a separate implication as hypotheses. The formal proof of Corollary 6 starts from the character estimate (A). The numerical enumerations are separate checks. None of these inputs enters the eight statements.

## Earlier versions and related work

The [first version](https://doi.org/10.5281/zenodo.24963655) was deposited on 8 December 2026. [Christopher Hamilton](https://github.com/hamiltoneyeinc/erdos538-lean/tree/b2d7fe02521c39dc0fd34e1c9990607acd16785f) independently formalized the main equivalent of [v1.1](https://github.com/adkn-ox/erdos-number-theory-preprints/blob/47a81628bd5b3e09309c3fa13199d28c908edf21/erdos-538/Erdos-538-reciprocal-mass.pdf), including the density comparisons, the harmonic argument and the first strict loss. The v2 development extends this proof and uses [Blair’s formalization](https://github.com/williamjblair/lean-proofs/blob/4f915a323443bfb1709a6805a013812016dca88a/starfleet/erdos-538/Research/AsymptoticPalette.lean) of Snyder’s finite field construction. It gives the sharper error term, the restricted-prime estimates and the criterion for a leading constant.

[Raditya Muhyidin Wijaya](https://github.com/deetilya/erdos-538-prime-representations/blob/481d6f46d86199b1c59c30f66bfdf91c319df8a7/README.md) gives a separate expression using a single ground set for all subset sizes. Its equivalence to the series above is proved in `Erdos538.Revision.answers_equivalent`. [A collision sum approach](https://github.com/asieke/open-math-agents/blob/585e5906e5da6a6addfb48f9a2d2bee4526c82ba/proofs/Erdos538.erdos_538.lean) by `@asieke` gives another proposed equivalent and credits `@grigiq` for the idea and coefficient $r-1$ in a direct upper bound.

A [subsequent argument](https://github.com/1337isnot1337/solved-conjectures/blob/8665717c8f4ea2c19a1f4ca0f8054e251ef8dad4/results/turan-growing-facets/PROOF.md) in the collection by GPT Astra and Cinna Davis gives the growing-multiplicity equivalent under the weaker assumption $r\to\infty$. The Lean statement here retains the hypothesis of Theorem 2.

## Formalization and review

The research, programs and draft were developed with AI assistance, principally GPT-6.3 Astra for the proof. OpenAI Codex assisted with the v2 extensions, the port to Lean 4.35.0, the submission files and local verification. The present version has not been peer reviewed.

Original material is available under [CC BY 4.0](LICENSE). The base formalization and the finite construction retain their MIT notices. The Formal Conjectures definitions and statement retain the Apache 2.0 licence.

[Sources and licence notices](THIRD_PARTY.md) · [Verification](VERIFICATION.md) · [Registry metadata](formalization.yaml)
