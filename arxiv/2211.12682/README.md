# Asymptotic estimate on the distance energy of lattices (`arXiv:2211.12682v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zhipeng Lu and Xianchang Meng, *"Asymptotic estimate on the distance energy of lattices"*, `arXiv:2211.12682v1` (*Contributions to Discrete Mathematics*, Vol. 20 No. 2 (2025), 422–437, DOI: https://doi.org/10.55016/ojs/cdm.v20i2.76744).

## Formalization Notes

The notes below record statement boundary conditions, clarifications, and refutations encountered while formalizing Zhipeng Lu and Xianchang Meng, *Asymptotic estimate on the distance energy of lattices*, `arXiv:2211.12682v1` (2022-11-23). Each item below is accompanied by a verified counterexample and the corresponding formalized statements in `Papers/arxiv_2211_12682/`.

---

### 1. Section 3, Lemma 3.2: Prime Dependence of Local Euler-Factor Coefficients

#### Compiled source statement (`arXiv:2211.12682v1`)

Lemma 3.2 (citing B. M. Wilson, *Proc. London Math. Soc.* **21** (1922), 235–255, eq. (7.20)) writes, for any positive integer $k$ and $\mathrm{Re}(s) > 1$,

$$\sum_{n=1}^{\infty} \frac{r(n)^k}{n^s} = 4^k (1 - 2^{-s})^{2^{k-1}-1} \bigl(\zeta(s)\eta(s)\bigr)^{2^{k-1}} \phi(s),$$

with $\phi(s) = \prod_p \bigl(1 + \sum_{\nu=2}^{\infty} a_\nu p^{-\nu s}\bigr)$ written using prime-independent coefficients $a_\nu$.

#### Note

Because the local Euler factor of $\sum_{n=1}^{\infty} (r(n)/4)^k n^{-s}$ depends on the splitting behavior of $p$ in $\mathbb{Z}[i]$ ($p = 2$, $p \equiv 1 \pmod 4$, and $p \equiv 3 \pmod 4$), the local coefficients $a_{p,\nu}$ in the Euler product of $\phi(s)$ depend on the prime $p$. Already at $k = 2$, comparing Dirichlet coefficients at $n = 4 = 2^2$ forces the $p = 2$ quadratic coefficient to vanish ($g_2(4) = 0$), whereas comparing at $n = 9 = 3^2$ forces the $p = 3$ quadratic coefficient to equal $-1$ ($g_2(9) = -1$), so no prime-independent sequence $(a_\nu)_{\nu \ge 2}$ satisfies the identity on $\mathrm{Re}(s) > 1$.

#### Counterexample and amended statements (`Papers/arxiv_2211_12682/DirichletFactorization.lean`)

- **Counterexample**: `Papers.arxiv_2211_12682.not_exists_prime_independent_wilson_coeffs` proves under standard Lean axioms that at $k = 2$ there does not exist any prime-independent sequence `a : ℕ → ℂ` whose Euler product converges on $\mathrm{Re}(s) > 1/2$ and satisfies the factorization identity on $\mathrm{Re}(s) > 1$.
- **Formalized statement**: `Papers.arxiv_2211_12682.wilson_twoSqReprCount_pow_lseries` proves under standard Lean axioms, for every integer $k \ge 1$, the exact factorization with multiplicative cofactor `wilsonCofactor k` ($a_{p,\nu} = g_k(p^\nu)$), establishing $g_k(p) = 0$ for all primes $p$, $g_k(2^\nu) = 0$ for all $\nu \ge 1$, absolute convergence of both the Dirichlet series and Euler product of $\phi_k(s)$ on $\mathrm{Re}(s) > 1/2$, and $\phi_k(1) > 0$.

---

### 2. Section 4, Conjecture 4.4: Higher-Dimensional Distance Energy Bound for $m \ge 4$ vs. $m = 3$

#### Compiled source statement (`arXiv:2211.12682v1`)

Conjecture 4.4 states: *"$E_2(P) \lesssim |P|^{2 + \frac{2m-2}{m}}$ for any finite set $P \subset \mathbb{R}^m$."*

#### Note

For every dimension $m \ge 4$, Lenz's construction of two orthogonal circles in $\mathbb{R}^2 \times \mathbb{R}^2 \times \{0\}^{m-4} \subset \mathbb{R}^m$ yields $N$-point sets $P \subset \mathbb{R}^m$ with $\Theta(N^2)$ pairs at distance $\sqrt{2}$, and hence $E_2(P) = \Omega(|P|^4)$. Because $2 + \frac{2m-2}{m} = 4 - \frac{2}{m} < 4$, the conjectured upper bound fails for all $m \ge 4$. The surviving spatial case $m = 3$ ($E_2(P) \lesssim |P|^{10/3}$) remains open and suffices via Cauchy–Schwarz to imply Erdős's spatial distinct-distances conjecture.

#### Counterexample and formalized statements (`Papers/arxiv_2211_12682/HigherDimGrids.lean`)

- **Counterexample ($m \ge 4$)**: `Papers.arxiv_2211_12682.not_erdosDistanceEnergyBound_four_le` proves under standard Lean axioms that `¬ EuclideanGeometry.ErdosDistanceEnergyBound m` for every $m \ge 4$.
- **Surviving spatial case ($m = 3$)**: The $m = 3$ specialization is isolated as `EuclideanGeometry.ErdosSpatialDistanceEnergyConjecture`, with conditional reductions proved in `Papers.arxiv_2211_12682.erdosSpatialDistinctDistancesBound_of_spatialEnergyConjecture` and `Papers.arxiv_2211_12682.higherSquareGrid_three_extremal_of_spatialEnergyConjecture`.

---

### 3. Section 5, Corollary 5.2: Pointwise vs. Pairwise Distance Energy on Non-Arithmetic Lattices

#### Compiled source statement (`arXiv:2211.12682v1`)

Corollary 5.2 states: *"Any distance in a non-arithmetic lattice is at most repeated 4 times. Hence the number of distinct distances in a non-arithmetic lattices of $N$ points is $\gtrsim N$ and its distance energy is $O(N^2)$."*

#### Note

By Kühnlein's criterion (Lemma 5.1), every norm shell $\{v \in L : \|v\|^2 = t\}$ of a non-arithmetic planar lattice $L \subset \mathbb{R}^2$ has cardinality at most $4$. Consequently, for the Section 5 pointwise distance energy $E_{L,2}(N) = \sum_{n \le N} r_L(n)^2$, one has $E_{L,2}(N) = O_L(N)$ (and hence $O_L(N^2)$), and every finite $N$-point subset $P \subset L$ determines at least $(N - 1)/4$ distinct distances. However, for the pairwise distance energy $E_2(P) = \sum_{r \in \mathrm{dist}(P)} m_P(r)^2$ of an $N$-point patch $P \subset L$, translation invariance repeats each difference vector $\Theta(N)$ times on an $m \times m$ grid patch ($N = m^2$), yielding $E_2(P) \asymp N^3 \neq O(N^2)$ while $E_2(P) \le 4 N^3$ holds for all finite $P \subset L$.

#### Counterexample and amended statements (`Papers/arxiv_2211_12682/ArithmeticLattices.lean`)

- **Counterexample**: `Papers.arxiv_2211_12682.exists_covolume_one_not_isArithmetic_pairwise_energy_not_isBigO_sq` constructs under standard Lean axioms the covolume-$1$ non-arithmetic planar lattice $L_0 = \mathbb{Z}(2^{-1/8}, 0) \oplus \mathbb{Z}(2^{-1/8}, 2^{1/8})$ and $m \times m$ patches $P_m \subset L_0$ ($|P_m| = m^2$) satisfying $E_2(P_m) \ge \frac{9}{16}|P_m|^3$, so $E_2(P_m) \neq O(|P_m|^2)$.
- **Amended statements**: `Papers.arxiv_2211_12682.representationNumber_le_four_of_not_isArithmetic`, `Papers.arxiv_2211_12682.distinctDistances_ge_of_not_isArithmetic`, `Papers.arxiv_2211_12682.pointwiseDistanceEnergy_two_isBigO_of_not_isArithmetic` ($E_{L,2}(N) = O_L(N)$), and `Papers.arxiv_2211_12682.pairwise_distanceEnergy_le_of_not_isArithmetic` ($E_2(P) \le 4|P|^3$) establish all shell, distinct-distance, pointwise-energy, and pairwise-energy bounds under standard Lean axioms.

---

### 4. Section 5, Theorem 5.4: Benchmark Exclusions $D \neq -3, -1$ and Moment Exponent $k = 2$

#### Compiled source statement (`arXiv:2211.12682v1`)

Theorem 5.4 states: *"Let $D$ be any square free negative integer and $N$ large. Then $E_{D,2}(N) < E_{-3,2}(N)$ for $D \equiv 1 \bmod 4$, and $E_{D,2}(N) < E_{-1,2}(N)$ otherwise. In all, the pointwise distance energy $E_{L,k}(N)$ attains the maximum only when $L$ is the hexagonal lattice in $\mathbb{R}^2$."*

#### Note

1. Both $D = -3$ (satisfying $D \equiv 1 \pmod 4$) and $D = -1$ (satisfying $D \not\equiv 1 \pmod 4$) are squarefree negative integers, for which $E_{-3,2}(N) < E_{-3,2}(N)$ and $E_{-1,2}(N) < E_{-1,2}(N)$ are irreflexive; the two strict comparisons hold for $D \neq -3$ and $D \neq -1$, respectively.
2. The concluding clause writes $E_{L,k}(N)$ in place of the second moment $E_{L,2}(N)$ analyzed in the $E_{D,2}(N)$ asymptotic estimates immediately preceding Theorem 5.4. At $k = 0$ ($E_{L,0}(N)$, counting distinct squared norms $\le N$ in $L$), Remark 5.3 already notes that the hexagonal lattice $\Sigma$ attains the *minimum* rather than the maximum; in particular, any covolume-$1$ non-arithmetic planar lattice $L_0$ satisfies $E_{\Sigma,0}(N) < E_{L_0,0}(N)$ for all sufficiently large $N$.

#### Counterexample and amended statements (`Papers/arxiv_2211_12682/GeneralLattices.lean`)

- **Counterexample ($k = 0$)**: `Papers.arxiv_2211_12682.exists_covolume_one_lattice_pointwiseDistanceEnergy_zero_gt_hexagonal` constructs under standard Lean axioms a covolume-$1$ discrete planar lattice $L_0 \subset \mathbb{R}^2$ such that `pointwiseDistanceEnergy hexagonalLattice 0 N < pointwiseDistanceEnergy L₀ 0 N` for all sufficiently large $N$.
- **Amended statements ($k = 2$)**: `Papers.arxiv_2211_12682.imagQuadPointwiseEnergy_lt_neg_three` ($D < 0$, $D \equiv 1 \pmod 4$, $D \neq -3$), `Papers.arxiv_2211_12682.imagQuadPointwiseEnergy_lt_neg_one` ($D < 0$, $D \not\equiv 1 \pmod 4$, $D \neq -1$), and `Papers.arxiv_2211_12682.pointwiseDistanceEnergy_two_lt_hexagonalLattice` prove that for every covolume-$1$ planar lattice $L \subset \mathbb{R}^2$ not linearly isometric to `hexagonalLattice`, $E_{L,2}(N) < E_{\Sigma,2}(N)$ for all sufficiently large $N$.

---

### 5. Section 5, Conjecture 5.5: Epstein Zeta Higher Moments on the Gaussian Form

#### Compiled source statement (`arXiv:2211.12682v1`)

Motivated by J. W. S. Cassels (*Proc. Glasgow Math. Assoc.* **4** (1959), 73–80) at $k = 1$, Conjecture 5.5 states $Z_{Q,k}(s) \ge Z_{Q_{-3},k}(s)$ for all $k \ge 1$ and $s > 1$, where $Z_{Q,k}(s) = \sum_{n=1}^{\infty} r_Q(n)^k n^{-s}$ and $Q_{-3}(x,y) = x^2 + xy + y^2$.

#### Discrepancy and counterexample (`Papers/arxiv_2211_12682/GeneralLattices.lean`)

1. At $k = 1$, Cassels's minimization theorem compares Epstein zeta functions normalized to fixed covolume (multiplying $Z_Q(s)$ by $(|\mathrm{disc}(Q)| / 4)^{s/2}$). Without that factor, the Gaussian norm form $Q_{-1}(x,y) = x^2 + y^2$ ($\mathrm{disc}(Q_{-1}) = -4$) has $r_{Q_{-1}}(1) = 4 < 6 = r_{Q_{-3}}(1)$, so at $(k, s) = (1, 4)$ one has $Z_{Q_{-1},1}(4) < 6 \le Z_{Q_{-3},1}(4)$. Moreover, even after multiplying by $(|\mathrm{disc}(Q)| / 4)^{s/2}$, minimization does not extend to $k = 2$: by Theorem 5.4, $E_{-3,2}(N) \sim 3\sqrt{3}\,N\log N > 4 N\log N \sim E_{-1,2}(N)$, so $(3/4)^{s/2} Z_{Q_{-3},2}(s) > Z_{Q_{-1},2}(s)$ as $s \to 1^+$.
2. **Formalized statement and counterexample**: `Papers.arxiv_2211_12682.EpsteinHigherMomentMinBound` records the Conjecture 5.5 inequality inside `Papers/arxiv_2211_12682/GeneralLattices.lean`, and `Papers.arxiv_2211_12682.not_epsteinHigherMomentMinBound_gaussian` proves under standard Lean axioms that `¬ EpsteinHigherMomentMinBound (imagQuadNormForm (-1))`.

## Source & Attribution

- **Title**: *Asymptotic estimate on the distance energy of lattices*
- **Author(s)**: Zhipeng Lu, Xianchang Meng
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2211.12682 (`arXiv:2211.12682v1`); DOI: https://doi.org/10.55016/ojs/cdm.v20i2.76744; Contributions to Discrete Mathematics, Vol. 20 No. 2 (2025), 422-437
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, proposition, theorem, corollary, and conjecture in `arXiv:2211.12682v1` is formalized inside `namespace Papers.arxiv_2211_12682`:

- **Sections 1–3 (`DirichletFactorization.lean`, `PerronFormula.lean`, `MeanValueAsymptotics.lean`, `SquareGridMoments.lean`)**: Lemma 2.1, the conditional higher-moment reduction to Erdős's planar distinct-distances conjecture (Section 2, eq. (2.1)), the planar square-grid sandwich (Section 3), Wilson's $k = 2$ mean-square asymptotic $\sum_{n \le x} r(n)^2 = 4x\log x + O(x)$, Lemma 3.2 (Dirichlet-series factorization of $\sum_{n=1}^\infty r(n)^k n^{-s}$), Lemma 3.3 (Karatsuba's truncated Perron formula), Proposition 3.1 ($\sum_{n \le x} r(n)^k \sim x P_{2^{k-1}-1}(\log x)$), Theorem 3.4 ($E_k([\sqrt{N}]^2) = \Theta_k(N^{k+1}(\log N)^{2^{k-1}-1})$), and the refutation of the planar higher-moment bound for all $k \ge 2$ (`not_erdosHigherMomentPlanarBound`).
- **Section 4 (`HigherDimGrids.lean`)**: Lemma 4.1 (Müller's mean-square asymptotic), Corollary 4.2 ($E_2([\lfloor N^{1/m}\rfloor]^m) = \Theta(N^{2 + (2m-2)/m})$ for $m \ge 3$), Corollary 4.3 (optimality of $|P|^4 / E_2(P)$ for $m \ge 3$), exact finite sum-of-$m$-squares sandwiches for $E_2([\lfloor N^{1/m}\rfloor]^m)$, tight distinct-distance counts $|\mathrm{dist}([\lfloor N^{1/m}\rfloor]^m)| = \Theta(N^{2/m})$ for all $m \ge 3$ via the Gauss–Legendre three-square theorem ($m = 3$) and Lagrange's four-square theorem ($m \ge 4$), the conditional Cauchy–Schwarz reduction from `EuclideanGeometry.ErdosDistanceEnergyBound` (and Conjecture 4.4 at $m = 3$, `EuclideanGeometry.ErdosSpatialDistanceEnergyConjecture`) to `EuclideanGeometry.ErdosDistinctDistancesBound`, and Lenz's orthogonal-circles refutation of Conjecture 4.4 in dimensions $m \ge 4$ (`not_erdosDistanceEnergyBound_four_le`).
- **Section 5 (`ArithmeticLattices.lean`, `GeneralLattices.lean`)**: Pointwise lattice distance energy $E_{L,k}(N)$, upper-triangular covolume-$1$ lattices and the hexagonal lattice $\Sigma$, Lemma 5.1 (Kühnlein's equidistant-triple criterion), Corollary 5.2 (shell multiplicity $\le 4$, linear distinct distances, pointwise $O_L(N)$ and pairwise $4|P|^3$ bounds), $O(N)$ asymptotics $E_{-3,2}(N) = 3\sqrt{3}\,N\log N + O(N)$ and $E_{-1,2}(N) = 4N\log N + O(N)$, strict bounds on Müller's covolume-normalized constant across all negative discriminants, general-discriminant second-moment maximization in Theorem 5.4, absolute convergence and punctured lattice sum identity for Epstein zeta functions $Z_Q(s)$ and higher moments $Z_{Q,k}(s)$, and the Conjecture 5.5 predicate `EpsteinHigherMomentMinBound` together with its refutation on $Q_{-1}$ (`not_epsteinHigherMomentMinBound_gaussian`).
- **Open conjectures as `Prop` predicates**: Erdős's planar distinct-distances conjecture (`EuclideanGeometry.ErdosPlanarDistinctDistancesConjecture`) and the spatial $m = 3$ case of Conjecture 4.4 (`EuclideanGeometry.ErdosSpatialDistanceEnergyConjecture`, specializing `EuclideanGeometry.ErdosDistanceEnergyBound 3` in `PaperLib.Geometry.Euclidean.DistanceSet.Energy`) are formalized as `Prop` predicates and passed explicitly where conditional consequences are stated, while the refuted cases ($m \ge 4$ via Lenz's construction and Conjecture 5.5 via `not_epsteinHigherMomentMinBound_gaussian`) are formally disproved.
- **Axioms and external dependencies**: All results in Sections 1–3 and Section 5, the binary ($m = 2$) case of Lemma 4.1, the $m \ge 3$ distinct-distance bounds, and all refutations are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The higher-dimensional ($m \ge 3$) mean-square asymptotics in `HigherDimGrids.lean` (Lemma 4.1 and Corollaries 4.2–4.3) build on the single external `PaperLib` megatheorem `ModularForm.muller_gramReprCount_sq_sum_higher` (also recorded in `formalization.yaml`).

## Module Map

| Source section / item | Lean module (`Papers/arxiv_2211_12682/`) | Summary of formalized content |
|:--- |:--- |:--- |
| Section 3 (Lemma 3.2, $k = 2$ mean-square asymptotic) | [`DirichletFactorization.lean`](Papers/arxiv_2211_12682/DirichletFactorization.lean) | Representation count $r(n)$ (`twoSqReprCount`), Wilson's $k = 2$ estimate $4x\log x + O(x)$, Dirichlet series $\eta(s)$, multiplicative cofactor `wilsonCofactor k`, exact Euler-product factorization `wilson_twoSqReprCount_pow_lseries`, and prime-dependence proof `not_exists_prime_independent_wilson_coeffs`. |
| Section 3 (Lemma 3.3) | [`PerronFormula.lean`](Papers/arxiv_2211_12682/PerronFormula.lean) | Karatsuba's truncated Perron formula at half-integers $x = N + 1/2$ (`karatsuba_perron_formula`) and instantiation on $a_n = r(n)^k$ (`exists_karatsuba_perron_bound_twoSqReprCount_pow`). |
| Section 3 (Proposition 3.1) | [`MeanValueAsymptotics.lean`](Papers/arxiv_2211_12682/MeanValueAsymptotics.lean) | Mean-value asymptotic $\sum_{n \le x} r(n)^k \sim x P_{2^{k-1}-1}(\log x)$ with $\deg P = 2^{k-1}-1$ and positive leading coefficient (`exists_poly_sum_twoSqReprCount_pow_isEquivalent`). |
| Sections 1–3 (Lemma 2.1, eq. (2.1), Theorem 3.4) | [`SquareGridMoments.lean`](Papers/arxiv_2211_12682/SquareGridMoments.lean) | Planar square grid $[\sqrt{N}]^2$, Hölder distinct-distances bound, conditional planar Erdős reduction, lattice sandwich, $E_k([\sqrt{N}]^2) = \Theta_k(N^{k+1}(\log N)^{2^{k-1}-1})$, and refutation of `ErdosHigherMomentPlanarBound k` for all $k \ge 2$. |
| Section 4 (Lemma 4.1, Corollary 4.2, Corollary 4.3, Conjecture 4.4) | [`HigherDimGrids.lean`](Papers/arxiv_2211_12682/HigherDimGrids.lean) | Higher square grids $[\lfloor N^{1/m}\rfloor]^m \subset \mathbb{R}^m$, finite sandwiches, Müller's mean-square asymptotics, $E_2(P) = \Theta(N^{2+(2m-2)/m})$, $|\mathrm{dist}(P)| = \Theta(N^{2/m})$ via Legendre and Lagrange, optimality of $|P|^4 / E_2(P)$, conditional Erdős reductions, spatial extremality, and Lenz's $m \ge 4$ counterexample. |
| Section 5 (Lemma 5.1, Corollary 5.2) | [`ArithmeticLattices.lean`](Papers/arxiv_2211_12682/ArithmeticLattices.lean) | Pointwise distance energy $E_{L,k}(N)$, upper-triangular covolume-$1$ lattices and hexagonal lattice $\Sigma$, arithmetic planar lattices, Kühnlein's criterion, and non-arithmetic shell, distinct-distance, pointwise-energy, and pairwise-energy bounds. |
| Section 5 (Theorem 5.4, Conjecture 5.5) | [`GeneralLattices.lean`](Papers/arxiv_2211_12682/GeneralLattices.lean) | Imaginary quadratic norm forms $Q_D$ and covolume-$1$ scaling $S_D$, $D = -3$ and $D = -1$ $O(N)$ asymptotics, hexagonal maximization of $E_{L,2}(N)$ across all covolume-$1$ planar lattices, $k = 0$ counterexample, Epstein higher-moment convergence, and refutation of Conjecture 5.5 on $Q_{-1}$. |
| Formalization notes | `## Formalization Notes` | Formalization notes and verified counterexamples for Lemma 3.2, Conjecture 4.4, Corollary 5.2, Theorem 5.4, and Conjecture 5.5 in `arXiv:2211.12682v1`. |
