# Tensor stability and Hadamard matrices

When does a local optimum of a matrix energy reveal a Hadamard matrix? This project studies how tensor products distinguish truly flat matrices from misleading local optima.

A Hadamard matrix is a square matrix with entries $`+1`$ or $`-1`$ with orthogonal rows: $`HH^{\mathsf T}=nI_n`$. Its normalized version has entries of magnitude $`1/\sqrt n`$. Write $`F_p(U)=\sum_{i,j}|u_{ij}|^p`$.

## Main results

### 1. Tensor-stable extrema characterize Hadamard matrices

For an orthogonal matrix $`U`$ of order $`n\ge2`$ and fixed $`p>2`$, every positive tensor power $`U^{\otimes k}`$ is a local minimum of $`F_p`$ if and only if $`U`$ is a normalized Hadamard matrix. For $`1<p<2`$, the same equivalence holds with local maxima. The complex-unitary version covers all $`p>0`$, $`p\ne2`$, including the maximum case $`p=1`$.

### 2. Almost flat orthogonal matrices in every sufficiently large dimension

There are constants $`D>0`$ and $`N`$ such that every $`n\ge N`$ admits a real orthogonal matrix $`Q`$ with 

$$
\max_{i,j}|Q_{ij}|\le\frac{1}{\sqrt n-\exp(D\log n/\log\log n)},
$$

 with a positive denominator. Thus every dimension admits matrices approaching the ideal entry magnitude $`1/\sqrt n`$ at the stated rate.

### 3. Infinitely many misleading local minima

Let $`A=2J_5/5-I_5`$, where $`J_5`$ is the all-ones matrix, and let $`B`$ be a normalized Hadamard matrix. Then $`A\otimes B`$ is a strict local minimum of the quartic energy $`F_4`$, with value $`29/25`$ rather than the ideal value $`1`$. This gives nonglobal local minima at every order $`20\cdot2^a`$, $`a\ge0`$.

Read the [paper](paper/main.pdf) for proofs and citations, or [further results](RESULTS.md) for the rest of the mathematical development. The [technical guide](TECHNICAL.md) covers building the Lean proofs, dependencies, formalization coverage, and submission checks.

Joshua Mark · [ORCID](https://orcid.org/0009-0003-5905-2382)
