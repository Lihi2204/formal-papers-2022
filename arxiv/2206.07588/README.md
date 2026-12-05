# Characteristic Kernels on Hilbert Spaces, Banach Spaces, and on Sets of Measures

Formalization in Lean 4 of Johanna Ziegel, David Ginsbourger, and Lutz Dümbgen, *Characteristic kernels on Hilbert spaces, Banach spaces, and on sets of measures*, [`arXiv:2206.07588v1`](https://arxiv.org/abs/2206.07588) (2022).

## Summary & Scope

This formalization covers all definitions, intermediate lemmas, theorems, propositions, corollaries, and examples in Sections 2–5 of `arXiv:2206.07588v1` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 (`Papers.arxiv_2206_07588.Basic`)**: Spaces of finite signed measures $\mathcal{M}(X)$, zero-total-mass signed measures $\mathcal{M}_0(X)$, and finite signed Radon measures $\mathcal{M}^*(X)$; kernel mean embeddings $\Phi_k(\mu)$, kernel scores $S_k(P, x)$, maximum mean discrepancy (MMD) $\gamma_k(P, Q)$, integrally strictly positive definite kernels (**Definition 2.1**), characteristic kernels, convex mixtures of kernels (**Lemma 2.1**), and Laplace kernel profile classes $\Phi_\infty$ and $\Phi_\infty^+$.
- **Section 3 (`Papers.arxiv_2206_07588.Hilbert`)**: Uniqueness of moment-generating functions on separable Hilbert spaces (**Lemma 3.3**), integral strict positive definiteness of Gaussian kernels with respect to $\mathcal{M}(H)$ (**Theorem 3.1**), and integral strict positive definiteness of radial kernels $\varphi(\|x - y\|^2)$ for $\varphi \in \Phi_\infty^+$ (**Corollary 3.2**).
- **Section 4.1 (`Papers.arxiv_2206_07588.Banach`, `Papers.arxiv_2206_07588.NegativeType`, `Papers.arxiv_2206_07588.RadonFubini`)**: Uniqueness of dual characteristic functionals for finite inner-regular Borel measures on Banach spaces (Bogachev Proposition A.3.18), full support of non-degenerate centered Radon Gaussian measures on $B'$, integral strict positive definiteness of covariance kernels $\varphi(\langle A(x - y), x - y \rangle)$ with respect to $\mathcal{M}^*(B)$ (**Theorem 4.1**), and characteristicness of radial Laplace kernels $\varphi(\rho(x, y))$ on nonempty separable metric spaces of strong negative type (**Theorem 4.2**).
- **Section 4.2 (`Papers.arxiv_2206_07588.Lp`, `Papers.arxiv_2206_07588.LpLaplace`)**: Integral-transformed kernels $k_2(f, g) = \varphi(\iint k_1(x, y)(f(x) - g(x))(f(y) - g(y))\,d\lambda(y)\,d\lambda(x))$ on separable $L^p(\lambda)$ for $1 < p < \infty$ (**Corollary 4.3**), conditional negative definiteness of $\|f - g\|_{L^p}^p$, negative type of $L^p(\lambda)$ for $1 \le p \le 2$, strong negative type of $L^p(\lambda)$ for $1 < p \le 2$, and characteristicness of radial Laplace kernels $\varphi(\|f - g\|_{L^p})$ on separable $L^p(\lambda)$ (**Corollary 4.4**).
- **Section 5 (`Papers.arxiv_2206_07588.Measures`, `Papers.arxiv_2206_07588.WeakConvergenceKME`, `Papers.arxiv_2206_07588.WeakEmbeddingLCH`)**: Weak continuity of kernel mean embeddings (Simon-Gabriel & Schölkopf 2018, Lemma 10), topological embedding of Radon probability measures on locally compact Hausdorff spaces via $C_0$-kernels (Simon-Gabriel et al. 2020, Theorem 7), integral strict positive definiteness of kernels induced by injective measurable maps from Polish spaces into separable Hilbert spaces (**Proposition 5.2**), deep kernels on $\mathcal{M}_1(X)$ and $\mathcal{M}_+(X)$ (**Theorem 5.1**), Fourier-feature $L^2(\lambda)$ kernels on $\mathcal{M}_1(\mathbb{R}^d)$ (**Proposition 5.3**), Monge-Wasserstein kernels on $\mathcal{M}_1(K)$ (**Example 5.1**), translation-invariant kernels via characteristic functions (**Example 5.2**), and radial kernels on sets of measures (**Example 5.3**).

### Formulation Notes

1. **Theorem 4.2 (`strongNegativeTypeKernel_isCharacteristic`)**: The formalization assumes `[Nonempty X]` (to select an anchor point $z_0 \in X$ for the associated distance kernel) and `[TopologicalSpace.SeparableSpace X]` (for Bochner measurability of the Kolmogorov feature map), along with `[OpensMeasurableSpace X]`.
2. **Corollary 4.4 (`lpRadialLaplaceKernel_isCharacteristic`)**: Both negative type (`lp_isNegativeTypeMetric`, $1 \le p \le 2$) and strong negative type (`lp_isStrongNegativeTypeMetric`, $1 < p \le 2$, via Schoenberg's isometric embedding of $(L^p(\lambda), \|\cdot\|_{L^p}^{p/2})$ into a Hilbert space and Gaussian kernel strict positive definiteness) are proved unconditionally, yielding `lpRadialLaplaceKernel_isCharacteristic` for every separable $L^p(\lambda)$ with $1 < p \le 2$.
3. **Theorem 5.1 (`deepMeasureKernel_isIntegrallyStrictlyPosDef_prob`, `deepMeasureKernel_isIntegrallyStrictlyPosDef_finite`)**: As documented in `## Formalization Notes`, on non-compact locally compact Hausdorff spaces $X$, metrization of weak convergence of Radon probability measures by $\Phi_{k_1}$ (Simon-Gabriel et al. 2020, Theorem 7) requires $k_1(y, \cdot) \in C_0(X)$ for every $y \in X$. We formalize the topological embedding (`kernelMeanEmbedding_prob_isEmbedding_lch`) on general locally compact Hausdorff spaces under `∀ y, Tendsto (fun x ↦ k₁ y x) (cocompact X) (𝓝 0)`, prove Part 1 (`deepMeasureKernel_isIntegrallyStrictlyPosDef_prob`) on second-countable locally compact Hausdorff Borel spaces (`[SecondCountableTopology X]`) under this $C_0(X)$ condition, derive the Polish-space corollary (`deepMeasureKernel_isIntegrallyStrictlyPosDef_prob_of_polish`) without $C_0(X)$, and formalize Part 2 (`deepMeasureKernel_isIntegrallyStrictlyPosDef_finite`) for Polish spaces.
4. **Example 5.2 (`translationInvariantKernel_isIntegrallyStrictlyPosDef`)**: As documented in `## Formalization Notes`, the set $\mathcal{F}_d = \{\hat{\mu} : \mu \in \mathcal{M}_1(\mathbb{R}^d)\}$ is not closed in $L^2(\lambda)$ for arbitrary full-support probability measures $\lambda$ (such as purely atomic measures with dense support). We prove both the conditional result under `IsClosed (CharacteristicFunctionSet d lam)` (`translationInvariantKernel_isIntegrallyStrictlyPosDef_of_isClosed`) and the unconditional amended result (`translationInvariantKernel_isIntegrallyStrictlyPosDef`) for probability measures on $\mathcal{F}_d$ equipped with the topology of compact convergence.

## Module & Declaration Map

| Paper Reference | Module | Key Declarations |
| --- | --- | --- |
| Section 2, Definition 2.1 | `Papers.arxiv_2206_07588.Basic` | `posPart`, `negPart`, `totalVarMeasure`, `signedIntegral`, `signedDoubleIntegral`, `isZeroTotalMass`, `IsRadonSignedMeasure`, `signedKernelMeanEmbedding`, `kernelScore`, `expectedKernelScore`, `mmd`, `IsIntegrallyStrictlyPosDef`, `IsCharacteristicKernel` |
| Section 2, Lemma 2.1 | `Papers.arxiv_2206_07588.Basic` | `signedDoubleIntegral_integralKernel`, `isIntegrallyStrictlyPosDef_integralKernel`, `isCharacteristicKernel_integralKernel`, `IsLaplaceKernelProfile`, `IsStrictLaplaceKernelProfile` |
| Section 3, Lemma 3.3 | `Papers.arxiv_2206_07588.Hilbert` | `eq_of_mgf_hilbert_eq` |
| Section 3, Theorem 3.1 | `Papers.arxiv_2206_07588.Hilbert` | `gaussianKernelScaled`, `gaussianKernel`, `gaussianKernel_isIntegrallyStrictlyPosDef` |
| Section 3, Corollary 3.2 | `Papers.arxiv_2206_07588.Hilbert` | `radialKernel_posSemidef`, `radialKernel_isIntegrallyStrictlyPosDef` |
| Section 4.1, Theorem 4.1 | `Papers.arxiv_2206_07588.Banach`, `RadonFubini` | `ext_of_charFunDual_of_innerRegular`, `IsNondegCenteredRadonGaussian`, `IsNondegCenteredRadonGaussian.fullSupport`, `banachGaussianKernel`, `banachCovarianceKernel`, `banachCovarianceKernel_isIntegrallyStrictlyPosDef` |
| Section 4.1, Theorem 4.2 | `Papers.arxiv_2206_07588.NegativeType` | `IsNegativeTypeMetric`, `distanceKernel`, `IsStrongNegativeTypeMetric`, `strongNegativeTypeKernel_posSemidef`, `strongNegativeTypeKernel_isCharacteristic` |
| Section 4.2, Corollary 4.3 | `Papers.arxiv_2206_07588.Lp` | `lpIntegralKernel`, `lpIntegralKernel_isIntegrallyStrictlyPosDef` |
| Section 4.2, Corollary 4.4 | `Papers.arxiv_2206_07588.Lp`, `LpLaplace` | `lp_rpow_isConditionallyNegDef`, `lp_isNegativeTypeMetric`, `lp_isStrongNegativeTypeMetric`, `lpRadialLaplaceKernel_posSemidef`, `lpRadialLaplaceKernel_isCharacteristic` |
| Section 5, Theorem 5.1 | `Papers.arxiv_2206_07588.Measures`, `WeakConvergenceKME`, `WeakEmbeddingLCH` | `continuous_kernelMeanEmbedding_prob`, `continuous_kernelMeanEmbedding_finite`, `c0_span_dense_of_ispd`, `kernelMeanEmbedding_prob_isEmbedding_lch`, `deepMeasureKernel`, `deepMeasureKernel_isIntegrallyStrictlyPosDef_prob`, `deepMeasureKernel_isIntegrallyStrictlyPosDef_prob_of_polish`, `deepMeasureKernel_isIntegrallyStrictlyPosDef_finite` |
| Section 5, Proposition 5.2 | `Papers.arxiv_2206_07588.Measures` | `polishHilbertMapKernel_isIntegrallyStrictlyPosDef` |
| Section 5, Proposition 5.3 | `Papers.arxiv_2206_07588.Measures` | `fourierL2Embed`, `fourierL2Kernel`, `fourierL2Kernel_isIntegrallyStrictlyPosDef` |
| Section 5, Examples 5.1–5.3 | `Papers.arxiv_2206_07588.Measures` | `mongeWassersteinKernel_isIntegrallyStrictlyPosDef`, `CharacteristicFunctionSet`, `translationInvariantKernel_isIntegrallyStrictlyPosDef_of_isClosed`, `translationInvariantKernel_isIntegrallyStrictlyPosDef`, `LaplaceKernelProfileSet`, `radialKernelProfileSet_isIntegrallyStrictlyPosDef_of_isClosed`, `radialKernelProfileSet_isIntegrallyStrictlyPosDef`, `radialKernelSpace_isIntegrallyStrictlyPosDef` |

## Formalization Notes

### 1. Non-Closedness of $\mathcal{F}_d$ in $L^2(\lambda)$ for Purely Atomic Full-Support $\lambda$ (Section 5, Example 5.2)

- **Source Location**: Section 5, Example 5.2, `CharKernelsNonStandard.tex`, line 540 (`arXiv:2206.07588v1`).
- **Source Statement**: For an arbitrary probability measure $\lambda$ on $\mathbb{R}^d$ with full support ($\operatorname{supp}(\lambda) = \mathbb{R}^d$), Example 5.2 states that the set $\mathcal{F}_d = \{\hat{\mu} : \mu \in \mathcal{M}_1(\mathbb{R}^d)\}$ of characteristic functions of probability measures on $\mathbb{R}^d$ is a closed subset of $L^2(\lambda)$, and that convergence in $L^2(\lambda)$, compact convergence, and pointwise convergence coincide on $\mathcal{F}_d$.
- **Note**: While $\mathcal{F}_d$ is closed in $L^2(\lambda)$ whenever $\lambda$ has a strictly positive density with respect to Lebesgue measure (since $L^2(\lambda)$-convergence then forces local $L^1$-convergence, yielding an a.e. limit that agrees with a continuous positive-definite function by Bochner's theorem), $\mathcal{F}_d$ need not be closed in $L^2(\lambda)$ when $\lambda$ is a purely atomic probability measure with full support.
  - Take $d = 1$ and $\lambda = \sum_{k=0}^\infty 2^{-(k+1)} \delta_{q_k} \in \mathcal{M}_1(\mathbb{R})$, where $q_0 = 2\pi$, $q_1 = 1$, and $\{q_k\}_{k \ge 2}$ enumerates $\mathbb{Q}$. Because $\mathbb{Q}$ is dense in $\mathbb{R}$, $\operatorname{supp}(\lambda) = \mathbb{R}$.
  - Since $\pi$ is irrational, by Kronecker's theorem there is a sequence of integers $M_n \in \mathbb{Z}$ with $M_n \to \infty$ such that $e^{i M_n} \to -1$, whereas $e^{i (2\pi) M_n} = 1$ for all $n$.
  - Setting $\mu_n = \delta_{M_n} \in \mathcal{M}_1(\mathbb{R})$, we have $|\widehat{\mu_n}(s)| = |e^{i M_n s}| = 1$ everywhere. Passing to a diagonal subsequence so that $(e^{i M_n q_k})_{n \ge 0}$ converges for every $k \ge 0$, dominated convergence in $L^2(\lambda)$ yields an $L^2(\lambda)$-limit $g \in L^2(\lambda)$ with $g(2\pi) = 1$ and $g(1) = -1$.
  - However, no probability measure $\mu \in \mathcal{M}_1(\mathbb{R})$ satisfies $\hat{\mu}(2\pi) = 1$ and $\hat{\mu}(1) = -1$:
    - $\operatorname{Re} \hat{\mu}(2\pi) = \int_{\mathbb{R}} \cos(2\pi x)\,d\mu(x) = 1$ with $\cos(2\pi x) \le 1$ forces $\cos(2\pi x) = 1$ for $\mu$-a.e. $x \in \mathbb{R}$, hence $x \in \mathbb{Z}$ for $\mu$-a.e. $x$.
    - $\operatorname{Re} \hat{\mu}(1) = \int_{\mathbb{R}} \cos(x)\,d\mu(x) = -1$ with $\cos(x) \ge -1$ forces $\cos(x) = -1$ for $\mu$-a.e. $x \in \mathbb{R}$, hence $x \in (2\mathbb{Z} + 1)\pi$ for $\mu$-a.e. $x$.
    - Because $\mathbb{Z} \cap (2\mathbb{Z} + 1)\pi = \emptyset$ (as $\pi \notin \mathbb{Q}$), this forces $\mu(\mathbb{R}) = 0$, contradicting $\mu \in \mathcal{M}_1(\mathbb{R})$.

#### Lean Verification of the Obstruction

On any genuine `μ : ProbabilityMeasure ℝ`, the values `charFun (μ : Measure ℝ) (2 * Real.pi) = 1` and `charFun (μ : Measure ℝ) 1 = -1` are mutually inconsistent:

```lean
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.NumberTheory.Real.Irrational

open MeasureTheory

theorem no_probMeasure_charFun_two_pi_one_and_one_neg_one
    (μ : ProbabilityMeasure ℝ)
    (h2pi : charFun (μ : Measure ℝ) (2 * Real.pi) = 1)
    (h1 : charFun (μ : Measure ℝ) 1 = -1) : False := by
  have hint_cos (t : ℝ) : Integrable (fun x : ℝ ↦ Real.cos (t * x)) (μ : Measure ℝ) :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hre (t : ℝ) : (charFun (μ : Measure ℝ) t).re =
      ∫ x : ℝ, Real.cos (t * x) ∂(μ : Measure ℝ) := by
    rw [charFun_apply_real, integral_re]
    · refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      have hcast : ((x : ℂ) * (t : ℂ) * Complex.I) = ((t * x : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hcast, Complex.exp_ofReal_mul_I_re]
    · refine Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop) (ae_of_all _ fun x ↦ ?_)
      have hcast : ((x : ℂ) * (t : ℂ) * Complex.I) = ((t * x : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hcast, Complex.norm_exp_ofReal_mul_I]
  have hcos2pi : ∫ x : ℝ, (1 - Real.cos (2 * Real.pi * x)) ∂(μ : Measure ℝ) = 0 := by
    rw [integral_sub (integrable_const 1) (hint_cos (2 * Real.pi)), integral_const,
      probReal_univ, one_smul, ← hre (2 * Real.pi), h2pi]
    simp
  have hcos1 : ∫ x : ℝ, (1 + Real.cos (1 * x)) ∂(μ : Measure ℝ) = 0 := by
    rw [integral_add (integrable_const 1) (hint_cos 1), integral_const,
      probReal_univ, one_smul, ← hre 1, h1]
    simp
  have hae2pi : ∀ᵐ x ∂(μ : Measure ℝ), Real.cos (2 * Real.pi * x) = 1 := by
    have h := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun x ↦ sub_nonneg.mpr (Real.cos_le_one _))
      ((integrable_const 1).sub (hint_cos (2 * Real.pi)))).mp hcos2pi
    filter_upwards [h] with x hx
    linarith
  have hae1 : ∀ᵐ x ∂(μ : Measure ℝ), Real.cos x = -1 := by
    have h := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun x ↦ by linarith [Real.neg_one_le_cos (1 * x)])
      ((integrable_const 1).add (hint_cos 1))).mp hcos1
    filter_upwards [h] with x hx
    simp only [Pi.add_apply, Pi.zero_apply, one_mul] at hx
    linarith
  have hempty : ∀ᵐ _ ∂(μ : Measure ℝ), False := by
    filter_upwards [hae2pi, hae1] with x hx2pi hx1
    obtain ⟨k, hk⟩ := Real.cos_eq_one_iff.mp hx2pi
    have hcos_neg : Real.cos (x - Real.pi) = 1 := by
      rw [Real.cos_sub_pi, hx1, neg_neg]
    obtain ⟨m, hm⟩ := Real.cos_eq_one_iff.mp hcos_neg
    have hpi_rat : Real.pi * ((2 * (k : ℝ)) - (2 * (m : ℝ) + 1)) = (x : ℝ) - x := by
      linarith
    have hne : (2 * (k : ℝ)) - (2 * (m : ℝ) + 1) ≠ 0 := by
      exact_mod_cast (by omega : 2 * (k : ℤ) - (2 * m + 1) ≠ 0)
    have hpi0 : Real.pi = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hne
    exact Real.pi_ne_zero hpi0
  have huniv0 : (μ : Measure ℝ) Set.univ = 0 := by
    rw [← Measure.ae_iff] at hempty
    simpa using hempty
  exact absurd huniv0 (by simp)
```

#### Sharp Amended Statement

In [`Measures.lean`](Papers/arxiv_2206_07588/Measures.lean), we formalize both:
1. `translationInvariantKernel_isIntegrallyStrictlyPosDef_of_isClosed`: when `IsClosed (CharacteristicFunctionSet d lam)` holds (e.g., when $\lambda$ has a strictly positive Lebesgue density), the restricted $L^2(\lambda)$ radial kernel is integrally strictly positive definite with respect to $\mathcal{M}(\mathcal{F}_d)$ under the $L^2(\lambda)$ topology.
2. `translationInvariantKernel_isIntegrallyStrictlyPosDef`: unconditionally for every full-support probability measure $\lambda$ on $\mathbb{R}^d$, the kernel $k(\hat{\mu}, \hat{\nu}) = \varphi(\|\hat{\mu} - \hat{\nu}\|_{L^2(\lambda)}^2)$ is integrally strictly positive definite with respect to $\mathcal{M}(\mathcal{F}_d)$ when $\mathcal{F}_d$ is equipped with the topology of compact convergence (equivalently pointwise convergence, on which $\mathcal{F}_d$ is closed by Bochner's / Lévy's continuity theorem).

### 2. Vanishing-at-Infinity Hypothesis on Non-Compact Locally Compact Hausdorff Spaces (Section 5, Theorem 5.1 Part 1)

- **Source Location**: Section 5, Theorem 5.1, `CharKernelsNonStandard.tex`, lines 444–469 (`arXiv:2206.07588v1`).
- **Source Statement**: For a locally compact Hausdorff space $(X, \tau)$ and a bounded continuous kernel $k_1$ on $X$ that is integrally strictly positive definite with respect to $\mathcal{M}(X)$ with separable RKHS $H_{k_1}$, Theorem 5.1 Part 1 states that $k_2(\mu, \nu) = \varphi(\|\Phi_{k_1}(\mu) - \Phi_{k_1}(\nu)\|_{H_{k_1}}^2)$ is integrally strictly positive definite with respect to $\mathcal{M}(\mathcal{M}_1(X))$ equipped with the weak topology, invoking Simon-Gabriel et al. (2020, Theorem 7) at line 467 to conclude that $\|\cdot\|_{H_{k_1}}$ metrizes weak convergence on $\mathcal{M}_1(X)$.
- **Note**: In Simon-Gabriel et al. (2020, Theorem 7), metrization of weak convergence of Radon probability measures on a non-compact locally compact Hausdorff space $X$ by $\Phi_{k_1}$ requires the $C_0$-kernel condition $k_1(y, \cdot) \in C_0(X)$ for every $y \in X$ (whereas on compact $X$, $C_0(X) = C(X)$ holds automatically). Without $k_1(y, \cdot) \in C_0(X)$ on non-compact $X$, $\Phi_{k_1}$ need not be a topological embedding:
  - Take $X = \mathbb{N}$ with the discrete topology (a non-compact locally compact Hausdorff space) and $k_1(x, y) = \langle \psi(x), \psi(y) \rangle_{\ell^2(\mathbb{N})}$, where $\psi(0) = e_0$ and $\psi(n) = e_0 + 2^{-n} e_n$ for $n \ge 1$.
  - Here $k_1$ is continuous, bounded ($|k_1(x, y)| \le 2$), and integrally strictly positive definite with respect to $\mathcal{M}(\mathbb{N})$ (if $\mu \in \mathcal{M}(\mathbb{N})$ satisfies $\iint k_1\,d\mu\,d\mu = 0$, then $\sum_{n \ge 0} \mu(\{n\})\psi(n) = 0$ in $\ell^2(\mathbb{N})$, forcing $2^{-n}\mu(\{n\}) = 0$ for every $n \ge 1$ and hence $\mu(\{0\}) = 0$), with separable RKHS $\ell^2(\mathbb{N})$.
  - However, $k_1(0, n) = 1 \not\to 0$ as $n \to \infty$, so $k_1(0, \cdot) \notin C_0(\mathbb{N})$, and $\Phi_{k_1}(\delta_n) = \psi(n) \to e_0 = \Phi_{k_1}(\delta_0)$ in $\ell^2(\mathbb{N})$ as $n \to \infty$, whereas $\delta_n \not\to \delta_0$ weakly in $\mathcal{M}_1(\mathbb{N})$ (tested against the bounded continuous function $\mathbf{1}_{\{0\}}$). Thus $\Phi_{k_1}$ is not a topological embedding on $\mathcal{M}_1(\mathbb{N})$.

#### Sharp Amended Statement

In [`WeakEmbeddingLCH.lean`](Papers/arxiv_2206_07588/WeakEmbeddingLCH.lean) and [`Measures.lean`](Papers/arxiv_2206_07588/Measures.lean):
1. `kernelMeanEmbedding_prob_isEmbedding_lch` proves that $\Phi_{k_1}$ is a topological embedding on the space of Radon probability measures for every locally compact Hausdorff space $X$ under the $C_0$-kernel hypothesis `∀ y : X, Tendsto (fun x ↦ k₁ y x) (cocompact X) (𝓝 0)` (which holds automatically when $X$ is compact), and `deepMeasureKernel_isIntegrallyStrictlyPosDef_prob` proves that $k_2$ is integrally strictly positive definite with respect to $\mathcal{M}(\mathcal{M}_1(X))$ for every second-countable locally compact Hausdorff Borel space $X$ (`[SecondCountableTopology X]`) under the same $C_0$-kernel hypothesis.
2. `deepMeasureKernel_isIntegrallyStrictlyPosDef_prob_of_polish` derives the Polish-space case of Theorem 5.1 Part 1 without requiring $k_1(y, \cdot) \in C_0(X)$.

## Source & Attribution

- **Title**: *Characteristic kernels on Hilbert spaces, Banach spaces, and on sets of measures*
- **Author(s)**: Johanna Ziegel, David Ginsbourger, Lutz Dümbgen
- **Copyright**: Copyright © 2022 Johanna Ziegel, David Ginsbourger, Lutz Dümbgen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.07588 (`arXiv:2206.07588v1`); arXiv stat.ML (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
