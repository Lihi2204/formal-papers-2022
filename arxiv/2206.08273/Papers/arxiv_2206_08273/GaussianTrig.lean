module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangxi Li, Ruilin Ye, Xuanqiang Zhao, and
   Xin Wang, "Concentration of Data Encoding in Parameterized Quantum Circuits",
   arXiv:2206.08273 (v1), https://arxiv.org/abs/2206.08273, Advances in Neural Information
   Processing Systems (NeurIPS), 2022, 35: 19456-19469. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Integration
public import Papers.arxiv_2206_08273.Defs

/-!
# Gaussian Trigonometric Expectations and Matrix Independence Factorization

This module formalizes under standard Lean axioms the Gaussian trigonometric expectation
identities, stability of real Gaussian laws under finite sums of mutually independent random
variables, matrix Bochner integrability and entrywise integration, and factorization of finite
products and unitary state evolutions under independence, supporting both the $R_y$-only warm-up
and general multi-layer data encoding circuits in *Concentration of Data Encoding in Parameterized
Quantum Circuits* (`arXiv:2206.08273v1`, Section 2.1, Section 2.2, Appendix A, and Appendix B).

## Main declarations

- `integrable_cos_gaussianReal`, `integrable_sin_gaussianReal`, `integral_cos_gaussianReal`,
  `integral_sin_gaussianReal`, `HasLaw.integrable_cos_gaussianReal_nnreal`,
  `HasLaw.integrable_sin_gaussianReal_nnreal`, `HasLaw.integral_cos_gaussianReal_nnreal`,
  `HasLaw.integral_sin_gaussianReal_nnreal`, `HasLaw.integral_cos_gaussianReal`,
  `HasLaw.integral_sin_gaussianReal`: integrability and closed-form expectations
  $\mathbb{E}[\cos X] = \mathrm{e}^{-\sigma^2 / 2} \cos \mu$ and
  $\mathbb{E}[\sin X] = \mathrm{e}^{-\sigma^2 / 2} \sin \mu$ for $X \sim \mathcal{N}(\mu,
  \sigma^2)$.
- `hasLaw_add_gaussianReal_of_indepFun`, `hasLaw_sum_gaussianReal_of_iIndepFun`: Gaussian
  stability under pairwise and finite mutually independent sums.
- `aemeasurable_matrix_iff`, `integrable_matrix_iff`, `matrix_integral_apply`,
  `integrable_matrix_apply_of_norm_bound`, `integrable_matrix_of_norm_bound`,
  `norm_apply_le_one_of_conjTranspose_mul_self`: entrywise a.e.-measurability, Bochner
  integrability, integral extraction, and unitary entry bounds.
- `integral_finset_prod_of_iIndepFun_fun`, `integral_finset_prod_of_iIndepFun_real`,
  `indepFun_finset_comp`, `indepFun_comp_of_disjoint`,
  `integral_evolveState_of_indepFun_integrable`, `integral_evolveState_of_indepFun`,
  `integral_evolveState_of_indepFun_unitary`: factorization of finite products and independent
  unitary conjugation $\mathbb{E}[U \rho U^\dagger] = \mathbb{E}[U \mathbb{E}[\rho] U^\dagger]$.

## Source correspondence

- Section 2.1, lines 241–247 & Appendix A, Lemma S1 (Eq. (S6)):
  `integral_cos_gaussianReal`, `integral_sin_gaussianReal`, `HasLaw.integral_cos_gaussianReal`,
  `HasLaw.integral_sin_gaussianReal`.
- Appendix A, lines 576–613 & Eqs. (S2)–(S5), (S7)–(S10):
  `hasLaw_sum_gaussianReal_of_iIndepFun`, `matrix_integral_apply`,
  `integral_finset_prod_of_iIndepFun_fun`.
- Appendix B, lines 702, 708 & layerwise expectation factorization:
  `indepFun_comp_of_disjoint`, `integral_evolveState_of_indepFun`.
-/

public section

namespace Papers.arxiv_2206_08273

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal Matrix.Norms.L2Operator

/-! ### Gaussian Trigonometric Expectations and Sum Stability -/

/-- The cosine function is Bochner integrable with respect to any real Gaussian distribution. -/
theorem integrable_cos_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    Integrable Real.cos (gaussianReal μ v) :=
  Integrable.of_bound Real.continuous_cos.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by simpa using Real.abs_cos_le_one x)

/-- The sine function is Bochner integrable with respect to any real Gaussian distribution. -/
theorem integrable_sin_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    Integrable Real.sin (gaussianReal μ v) :=
  Integrable.of_bound Real.continuous_sin.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by simpa using Real.abs_sin_le_one x)

private lemma integrable_cexp_I_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ Complex.exp ((x : ℂ) * Complex.I)) (gaussianReal μ v) :=
  Integrable.of_bound (by fun_prop) 1
    (Filter.Eventually.of_forall fun x ↦ by rw [Complex.norm_exp_ofReal_mul_I])

private lemma charFun_gaussianReal_one (μ : ℝ) (v : ℝ≥0) :
    ∫ x : ℝ, Complex.exp ((x : ℂ) * Complex.I) ∂(gaussianReal μ v) =
      (Real.exp (-(v : ℝ) / 2) * Real.cos μ : ℝ) +
        (Real.exp (-(v : ℝ) / 2) * Real.sin μ : ℝ) * Complex.I := by
  have hcf := ProbabilityTheory.charFun_gaussianReal (μ := μ) (v := v) 1
  rw [MeasureTheory.charFun_apply_real] at hcf
  simp only [Complex.ofReal_one, one_mul, one_pow, mul_one] at hcf
  have hexp :
      (μ : ℂ) * Complex.I - (v : ℂ) / 2 =
        ((-(v : ℝ) / 2 : ℝ) : ℂ) + (μ : ℂ) * Complex.I := by push_cast; ring
  rw [hcf, hexp, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  push_cast; ring

/-- For a real Gaussian distribution $\mathcal{N}(\mu, v)$,
$\mathbb{E}[\cos(x)] = \mathrm{e}^{-v / 2} \cos(\mu)$. -/
theorem integral_cos_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    ∫ x, Real.cos x ∂(gaussianReal μ v) = Real.exp (-(v : ℝ) / 2) * Real.cos μ := by
  have hre := congrArg Complex.re (charFun_gaussianReal_one μ v)
  have h1 : (∫ x : ℝ, Complex.exp ((x : ℂ) * Complex.I) ∂(gaussianReal μ v)).re =
      ∫ x : ℝ, Real.cos x ∂(gaussianReal μ v) := by
    rw [← RCLike.re_eq_complex_re, ← integral_re (integrable_cexp_I_gaussianReal μ v)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [h1] at hre
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] at hre
  exact hre

/-- For a real Gaussian distribution $\mathcal{N}(\mu, v)$,
$\mathbb{E}[\sin(x)] = \mathrm{e}^{-v / 2} \sin(\mu)$. -/
theorem integral_sin_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    ∫ x, Real.sin x ∂(gaussianReal μ v) = Real.exp (-(v : ℝ) / 2) * Real.sin μ := by
  have him := congrArg Complex.im (charFun_gaussianReal_one μ v)
  have h1 : (∫ x : ℝ, Complex.exp ((x : ℂ) * Complex.I) ∂(gaussianReal μ v)).im =
      ∫ x : ℝ, Real.sin x ∂(gaussianReal μ v) := by
    rw [← RCLike.im_eq_complex_im, ← integral_im (integrable_cexp_I_gaussianReal μ v)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [h1] at him
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_one,
    Complex.ofReal_re, Complex.I_re, mul_zero, add_zero, zero_add] at him
  exact him

/-- If `X` has Gaussian law $\mathcal{N}(\mu, v)$, then $\cos(X)$ is integrable. -/
theorem HasLaw.integrable_cos_gaussianReal_nnreal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal μ v) P) :
    Integrable (fun ω ↦ Real.cos (X ω)) P :=
  hX.integrable_fun_comp (integrable_cos_gaussianReal μ v)

/-- If `X` has Gaussian law $\mathcal{N}(\mu, v)$, then $\sin(X)$ is integrable. -/
theorem HasLaw.integrable_sin_gaussianReal_nnreal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal μ v) P) :
    Integrable (fun ω ↦ Real.sin (X ω)) P :=
  hX.integrable_fun_comp (integrable_sin_gaussianReal μ v)

/-- If `X` has Gaussian law $\mathcal{N}(\mu, v)$, then
$\mathbb{E}[\cos(X)] = \mathrm{e}^{-v / 2} \cos(\mu)$. -/
theorem HasLaw.integral_cos_gaussianReal_nnreal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal μ v) P) :
    ∫ ω, Real.cos (X ω) ∂P = Real.exp (-(v : ℝ) / 2) * Real.cos μ := by
  change P[Real.cos ∘ X] = _
  rw [hX.integral_comp Real.continuous_cos.aestronglyMeasurable, integral_cos_gaussianReal]

/-- If `X` has Gaussian law $\mathcal{N}(\mu, v)$, then
$\mathbb{E}[\sin(X)] = \mathrm{e}^{-v / 2} \sin(\mu)$. -/
theorem HasLaw.integral_sin_gaussianReal_nnreal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal μ v) P) :
    ∫ ω, Real.sin (X ω) ∂P = Real.exp (-(v : ℝ) / 2) * Real.sin μ := by
  change P[Real.sin ∘ X] = _
  rw [hX.integral_comp Real.continuous_sin.aestronglyMeasurable, integral_sin_gaussianReal]

/-- If `X` has Gaussian law $\mathcal{N}(\mu, \sigma^2)$, then
$\mathbb{E}[\cos(X)] = \mathrm{e}^{-\sigma^2 / 2} \cos(\mu)$. -/
theorem HasLaw.integral_cos_gaussianReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℝ} {μ σ : ℝ}
    (hX : HasLaw X (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    ∫ ω, Real.cos (X ω) ∂P = Real.exp (-σ ^ 2 / 2) * Real.cos μ :=
  HasLaw.integral_cos_gaussianReal_nnreal hX

/-- If `X` has Gaussian law $\mathcal{N}(\mu, \sigma^2)$, then
$\mathbb{E}[\sin(X)] = \mathrm{e}^{-\sigma^2 / 2} \sin(\mu)$. -/
theorem HasLaw.integral_sin_gaussianReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℝ} {μ σ : ℝ}
    (hX : HasLaw X (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    ∫ ω, Real.sin (X ω) ∂P = Real.exp (-σ ^ 2 / 2) * Real.sin μ :=
  HasLaw.integral_sin_gaussianReal_nnreal hX

/-- The sum of two independent Gaussian random variables with laws $\mathcal{N}(\mu_1, v_1)$ and
$\mathcal{N}(\mu_2, v_2)$ has Gaussian law $\mathcal{N}(\mu_1 + \mu_2, v_1 + v_2)$. -/
theorem hasLaw_add_gaussianReal_of_indepFun {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {μ₁ μ₂ : ℝ} {v₁ v₂ : ℝ≥0} {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal μ₁ v₁) P) (hY : HasLaw Y (gaussianReal μ₂ v₂) P) :
    HasLaw (fun ω ↦ X ω + Y ω) (gaussianReal (μ₁ + μ₂) (v₁ + v₂)) P where
  aemeasurable := hX.aemeasurable.add hY.aemeasurable
  map_eq := gaussianReal_add_gaussianReal_of_indepFun hXY hX hY

/-- For a mutually independent family $X_i \sim \mathcal{N}(\mu_i, v_i)$, any finite sum
$\sum_{i \in s} X_i$ has Gaussian law $\mathcal{N}(\sum_{i \in s} \mu_i, \sum_{i \in s} v_i)$. -/
theorem hasLaw_sum_gaussianReal_of_iIndepFun {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : ι → Ω → ℝ} {μ : ι → ℝ} {v : ι → ℝ≥0}
    (hX_indep : iIndepFun X P) (hX_law : ∀ i, HasLaw (X i) (gaussianReal (μ i) (v i)) P)
    (s : Finset ι) :
    HasLaw (fun ω ↦ ∑ i ∈ s, X i ω) (gaussianReal (∑ i ∈ s, μ i) (∑ i ∈ s, v i)) P := by
  have : IsProbabilityMeasure P := hX_indep.isProbabilityMeasure
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, gaussianReal_zero_var]
    exact hasLaw_dirac_of_ae_eq Filter.EventuallyEq.rfl
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hindep : IndepFun (X a) (fun ω ↦ ∑ i ∈ s, X i ω) P := by
      have h1 :=
        (hX_indep.indepFun_finsetSum_of_notMem₀ (fun i ↦ (hX_law i).aemeasurable) ha).symm
      exact h1.congr Filter.EventuallyEq.rfl
        (Filter.Eventually.of_forall fun ω ↦ Finset.sum_apply ω s X)
    exact hasLaw_add_gaussianReal_of_indepFun hindep (hX_law a) ih

/-! ### Matrix Bochner Integrability and Entrywise Integration -/

/-- A matrix-valued random map is a.e.-measurable if and only if each of its entries is
a.e.-measurable. -/
theorem aemeasurable_matrix_iff {Ω ι₁ ι₂ E : Type*} [Countable ι₁] [Countable ι₂]
    [MeasurableSpace E] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {M : Ω → Matrix ι₁ ι₂ E} :
    AEMeasurable M P ↔ ∀ i j, AEMeasurable (fun ω ↦ M ω i j) P where
  mp hM i j := (Matrix.measurable_apply (i := i) (j := j)).comp_aemeasurable hM
  mpr hM := (Matrix.ofMeasurableEquiv ι₁ ι₂ E).measurable.comp_aemeasurable
    (AEMeasurable.of_eval fun i ↦ AEMeasurable.of_eval fun j ↦ hM i j)

private def matrixEntryCLM {ι₁ ι₂ : Type*} (i : ι₁) (j : ι₂) : Matrix ι₁ ι₂ ℂ →L[ℝ] ℂ where
  toFun M := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_id.matrix_elem i j

/-- A complex matrix-valued random map is Bochner integrable if and only if each of its entries is
Bochner integrable. -/
theorem integrable_matrix_iff {Ω ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {M : Ω → Matrix ι₁ ι₂ ℂ} :
    Integrable M P ↔ ∀ i j, Integrable (fun ω ↦ M ω i j) P := by
  classical
  constructor
  · intro hM i j
    exact (matrixEntryCLM i j).integrable_comp hM
  · intro hM
    have heq :
        M = fun ω ↦ ∑ i : ι₁, ∑ j : ι₂, M ω i j • Matrix.single i j (1 : ℂ) := by
      ext ω a b
      simp [Matrix.sum_apply, Matrix.single, ite_and]
    rw [heq]
    refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
    refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
    exact (hM i j).smul_const (Matrix.single i j (1 : ℂ))

/-- Entrywise extraction of a matrix-valued Bochner integral: if every entry `ω ↦ M ω i j` is
Bochner integrable, then `(∫ ω, M ω ∂P) i j = ∫ ω, M ω i j ∂P`. -/
theorem matrix_integral_apply {Ω ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {M : Ω → Matrix ι₁ ι₂ ℂ}
    (hM : ∀ i j, Integrable (fun ω ↦ M ω i j) P) (i : ι₁) (j : ι₂) :
    (∫ ω, M ω ∂P) i j = ∫ ω, M ω i j ∂P :=
  ((matrixEntryCLM i j).integral_comp_comm (integrable_matrix_iff.mpr hM)).symm

/-- On a finite measure space, any entrywise a.e.-measurable matrix family with uniformly
norm-bounded entries is entrywise Bochner integrable. -/
theorem integrable_matrix_apply_of_norm_bound {Ω ι₁ ι₂ E : Type*}
    [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {M : Ω → Matrix ι₁ ι₂ E}
    (hM : ∀ i j, AEMeasurable (fun ω ↦ M ω i j) P) {C : ℝ}
    (hbound : ∀ ω i j, ‖M ω i j‖ ≤ C) (i : ι₁) (j : ι₂) :
    Integrable (fun ω ↦ M ω i j) P :=
  Integrable.of_bound (hM i j).aestronglyMeasurable (max C 0)
    (Filter.Eventually.of_forall fun ω ↦ (hbound ω i j).trans (le_max_left C 0))

/-- On a finite measure space, any a.e.-measurable complex matrix-valued family with uniformly
norm-bounded entries is Bochner integrable. -/
theorem integrable_matrix_of_norm_bound {Ω ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₂] {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {M : Ω → Matrix ι₁ ι₂ ℂ} (hM : AEMeasurable M P) {C : ℝ}
    (hbound : ∀ ω i j, ‖M ω i j‖ ≤ C) :
    Integrable M P :=
  integrable_matrix_iff.mpr fun i j ↦
    integrable_matrix_apply_of_norm_bound (aemeasurable_matrix_iff.mp hM) hbound i j

/-- Every entry of an isometric or unitary matrix satisfies `‖U i j‖ ≤ 1`. -/
theorem norm_apply_le_one_of_conjTranspose_mul_self {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [RCLike 𝕜] {U : Matrix ι ι 𝕜} (hU : Uᴴ * U = 1) (i j : ι) : ‖U i j‖ ≤ 1 := by
  have hjj : RCLike.re ((Uᴴ * U) j j) = 1 := by simp [hU]
  have hsum : ∑ k : ι, ‖U k j‖ ^ 2 = 1 := by
    simpa [Matrix.mul_apply, RCLike.conj_mul, ← sq] using hjj
  have hsq : ‖U i j‖ ^ 2 ≤ 1 := hsum ▸
    Finset.single_le_sum (f := fun k ↦ ‖U k j‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  nlinarith [norm_nonneg (U i j)]

/-! ### Independent Product and Unitary Evolution Factorization -/

private lemma integral_finset_prod_of_iIndepFun_rclike {ι κ Ω 𝕜 : Type*} [Finite κ]
    [RCLike 𝕜] {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι × κ → Ω → ℝ}
    (hX_indep : iIndepFun X P) (hmX : ∀ p : ι × κ, AEMeasurable (X p) P)
    (g : ι → (κ → ℝ) → 𝕜) (hg : ∀ j : ι, Measurable (g j)) (s : Finset ι) :
    ∫ ω, ∏ j ∈ s, g j (fun d ↦ X (j, d) ω) ∂P =
      ∏ j ∈ s, ∫ ω, g j (fun d ↦ X (j, d) ω) ∂P := by
  have : IsProbabilityMeasure P := hX_indep.isProbabilityMeasure
  have : Fintype κ := Fintype.ofFinite κ
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j₀ s hj₀ ih =>
    simp_rw [Finset.prod_insert hj₀]
    let S : Finset (ι × κ) := {j₀} ×ˢ Finset.univ
    let T : Finset (ι × κ) := s ×ˢ Finset.univ
    have hST : Disjoint S T :=
      Finset.disjoint_product.mpr (Or.inl (Finset.disjoint_singleton_left.mpr hj₀))
    have hind : IndepFun (fun ω (p : S) ↦ X p.1 ω) (fun ω (p : T) ↦ X p.1 ω) P :=
      hX_indep.indepFun_finset₀ S T hST hmX
    let φ : (S → ℝ) → 𝕜 := fun u ↦
      g j₀ (fun d ↦ u ⟨(j₀, d),
        Finset.mk_mem_product (Finset.mem_singleton_self j₀) (Finset.mem_univ d)⟩)
    let ψ : (T → ℝ) → 𝕜 := fun v ↦
      ∏ j ∈ s.attach, g j.1 (fun d ↦ v ⟨(j.1, d),
        Finset.mk_mem_product j.2 (Finset.mem_univ d)⟩)
    have hφ_meas : Measurable φ :=
      (hg j₀).comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
    have hψ_meas : Measurable ψ :=
      Finset.measurable_prod s.attach fun j _ ↦
        (hg j.1).comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
    have hmS : AEMeasurable (fun ω (p : S) ↦ X p.1 ω) P :=
      AEMeasurable.of_eval fun p ↦ hmX p.1
    have hmT : AEMeasurable (fun ω (p : T) ↦ X p.1 ω) P :=
      AEMeasurable.of_eval fun p ↦ hmX p.1
    have hmul :=
      hind.integral_fun_comp_mul_comp hmS hmT
        hφ_meas.aestronglyMeasurable hψ_meas.aestronglyMeasurable
    have hψ_eq : ∀ ω, ψ (fun p : T ↦ X p.1 ω) = ∏ j ∈ s, g j (fun d ↦ X (j, d) ω) := by
      intro ω
      simpa [ψ] using Finset.prod_attach s (fun j ↦ g j (fun d ↦ X (j, d) ω))
    simp_rw [φ, hψ_eq] at hmul
    rw [hmul, ih]

/-- For a mutually independent family of real random variables `X : ι × κ → Ω → ℝ` and
continuous `ℂ`-valued factor functions `g : ι → (κ → ℝ) → ℂ`, the expectation of a finite product
over `s : Finset ι` factors as the product of the expectations. -/
theorem integral_finset_prod_of_iIndepFun_fun {ι κ Ω : Type*} [Finite κ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι × κ → Ω → ℝ}
    (hX_indep : iIndepFun X P) (hmX : ∀ p : ι × κ, AEMeasurable (X p) P)
    (g : ι → (κ → ℝ) → ℂ) (hg : ∀ j : ι, Continuous (g j)) (s : Finset ι) :
    ∫ ω, ∏ j ∈ s, g j (fun d ↦ X (j, d) ω) ∂P =
      ∏ j ∈ s, ∫ ω, g j (fun d ↦ X (j, d) ω) ∂P := by
  have : Fintype κ := Fintype.ofFinite κ
  exact integral_finset_prod_of_iIndepFun_rclike hX_indep hmX g (fun j ↦ (hg j).measurable) s

/-- For a mutually independent family of real random variables `X : ι × κ → Ω → ℝ` and
continuous `ℝ`-valued factor functions `g : ι → (κ → ℝ) → ℝ`, the expectation of a finite product
over `s : Finset ι` factors as the product of the expectations. -/
theorem integral_finset_prod_of_iIndepFun_real {ι κ Ω : Type*} [Finite κ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι × κ → Ω → ℝ}
    (hX_indep : iIndepFun X P) (hmX : ∀ p : ι × κ, AEMeasurable (X p) P)
    (g : ι → (κ → ℝ) → ℝ) (hg : ∀ j : ι, Continuous (g j)) (s : Finset ι) :
    ∫ ω, ∏ j ∈ s, g j (fun d ↦ X (j, d) ω) ∂P =
      ∏ j ∈ s, ∫ ω, g j (fun d ↦ X (j, d) ω) ∂P := by
  have : Fintype κ := Fintype.ofFinite κ
  exact integral_finset_prod_of_iIndepFun_rclike hX_indep hmX g (fun j ↦ (hg j).measurable) s

/-- Measurable functions depending on disjoint finite index sets `S, T : Finset α` of a mutually
independent family `X : α → Ω → β` are independent random variables. -/
theorem indepFun_finset_comp {α Ω β γ δ : Type*}
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : α → Ω → β}
    (hX : iIndepFun X P) (hmX : ∀ a, AEMeasurable (X a) P)
    {S T : Finset α} (hST : Disjoint S T)
    {f : (S → β) → γ} {g : (T → β) → δ} (hf : Measurable f) (hg : Measurable g) :
    IndepFun (fun ω ↦ f (fun a : S ↦ X a.1 ω)) (fun ω ↦ g (fun b : T ↦ X b.1 ω)) P :=
  (hX.indepFun_finset₀ S T hST hmX).comp hf hg

/-- Measurable functions depending on two index maps `e₁ : κ₁ → α` and `e₂ : κ₂ → α` with
disjoint ranges into a mutually independent family `X : α → Ω → β` are independent. -/
theorem indepFun_comp_of_disjoint {α κ₁ κ₂ Ω β γ δ : Type*}
    [Finite κ₁] [Finite κ₂]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : α → Ω → β}
    (hX : iIndepFun X P) (hmX : ∀ a, AEMeasurable (X a) P)
    {e₁ : κ₁ → α} {e₂ : κ₂ → α} (hdisj : ∀ a b, e₁ a ≠ e₂ b)
    {f : (κ₁ → β) → γ} {g : (κ₂ → β) → δ} (hf : Measurable f) (hg : Measurable g) :
    IndepFun (fun ω ↦ f (fun a ↦ X (e₁ a) ω)) (fun ω ↦ g (fun b ↦ X (e₂ b) ω)) P := by
  have : Fintype κ₁ := Fintype.ofFinite κ₁
  have : Fintype κ₂ := Fintype.ofFinite κ₂
  classical
  let S : Finset α := Finset.univ.image e₁
  let T : Finset α := Finset.univ.image e₂
  have hST : Disjoint S T := by
    refine Finset.disjoint_left.mpr fun x hxS hxT ↦ ?_
    rcases Finset.mem_image.mp hxS with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hxT with ⟨b, _, hab⟩
    exact hdisj a b hab.symm
  let f' : (S → β) → γ := fun u ↦
    f (fun a ↦ u ⟨e₁ a, Finset.mem_image_of_mem e₁ (Finset.mem_univ a)⟩)
  let g' : (T → β) → δ := fun v ↦
    g (fun b ↦ v ⟨e₂ b, Finset.mem_image_of_mem e₂ (Finset.mem_univ b)⟩)
  have hf' : Measurable f' := hf.comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
  have hg' : Measurable g' := hg.comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
  simpa [f', g'] using indepFun_finset_comp hX hmX hST hf' hg'

private lemma evolveState_apply_eq_sum {ι : Type*} [Fintype ι] (U ρ : Matrix ι ι ℂ) (i j : ι) :
    evolveState U ρ i j = ∑ b : ι, ∑ a : ι, (U i a * star (U j b)) * ρ a b := by
  simp only [evolveState_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

/-- When `U` and `ρ` are independent random square matrices such that `ρ` and all quadratic
entries `U i a * star (U j b)` are Bochner integrable, expectation commutes with the inner state
in `evolveState`. -/
theorem integral_evolveState_of_indepFun_integrable {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {U ρ : Ω → Matrix ι ι ℂ}
    (hIndep : IndepFun U ρ P) (hU_meas : AEMeasurable U P) (hρ_int : Integrable ρ P)
    (hU_sq : ∀ i j a b, Integrable (fun ω ↦ U ω i a * star (U ω j b)) P) :
    ∫ ω, evolveState (U ω) (ρ ω) ∂P = ∫ ω, evolveState (U ω) (∫ ω', ρ ω' ∂P) ∂P := by
  have hρ_meas : AEMeasurable ρ P := hρ_int.aestronglyMeasurable.aemeasurable
  have hρ_entry : ∀ a b, Integrable (fun ω ↦ ρ ω a b) P := integrable_matrix_iff.mp hρ_int
  let f (i j a b : ι) : Matrix ι ι ℂ → ℂ := fun M ↦ M i a * star (M j b)
  let g (a b : ι) : Matrix ι ι ℂ → ℂ := fun M ↦ M a b
  have hf_meas : ∀ i j a b, Measurable (f i j a b) := fun i j a b ↦
    (Matrix.measurable_apply).mul (continuous_star.measurable.comp Matrix.measurable_apply)
  have hg_meas : ∀ a b, Measurable (g a b) := fun _ _ ↦ Matrix.measurable_apply
  have hterm_lhs :
      ∀ i j a b, Integrable (fun ω ↦ (U ω i a * star (U ω j b)) * ρ ω a b) P := fun i j a b ↦
    (hIndep.comp (hf_meas i j a b) (hg_meas a b)).integrable_mul (hU_sq i j a b) (hρ_entry a b)
  have hint_lhs : ∀ i j, Integrable (fun ω ↦ evolveState (U ω) (ρ ω) i j) P := fun i j ↦ by
    simp_rw [evolveState_apply_eq_sum]
    exact integrable_finsetSum Finset.univ fun b _ ↦
      integrable_finsetSum Finset.univ fun a _ ↦ hterm_lhs i j a b
  have hint_rhs : ∀ i j, Integrable (fun ω ↦ evolveState (U ω) (∫ ω', ρ ω' ∂P) i j) P :=
    fun i j ↦ by
      simp_rw [evolveState_apply_eq_sum]
      exact integrable_finsetSum Finset.univ fun b _ ↦
        integrable_finsetSum Finset.univ fun a _ ↦ (hU_sq i j a b).mul_const _
  ext i j
  rw [matrix_integral_apply hint_lhs i j, matrix_integral_apply hint_rhs i j]
  simp_rw [evolveState_apply_eq_sum]
  rw [integral_finsetSum Finset.univ fun b _ ↦
      integrable_finsetSum Finset.univ fun a _ ↦ hterm_lhs i j a b,
    integral_finsetSum Finset.univ fun b _ ↦
      integrable_finsetSum Finset.univ fun a _ ↦ (hU_sq i j a b).mul_const _]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun a _ ↦ hterm_lhs i j a b,
    integral_finsetSum Finset.univ fun a _ ↦ (hU_sq i j a b).mul_const _]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hmul := hIndep.integral_fun_comp_mul_comp hU_meas hρ_meas
    (hf_meas i j a b).aestronglyMeasurable (hg_meas a b).aestronglyMeasurable
  change ∫ ω, f i j a b (U ω) * g a b (ρ ω) ∂P =
    ∫ ω, f i j a b (U ω) * (∫ ω', ρ ω' ∂P) a b ∂P
  rw [hmul, integral_mul_const, matrix_integral_apply hρ_entry a b]

/-- On a finite measure space, if `U` and `ρ` are independent a.e.-measurable random square
matrices with uniformly norm-bounded entries, then expectation factors across `evolveState`:
`∫ ω, evolveState (U ω) (ρ ω) ∂P = ∫ ω, evolveState (U ω) (∫ ω', ρ ω' ∂P) ∂P`. -/
theorem integral_evolveState_of_indepFun {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {U ρ : Ω → Matrix ι ι ℂ} (hIndep : IndepFun U ρ P)
    (hU_meas : AEMeasurable U P) (hρ_meas : AEMeasurable ρ P)
    (hU_bound : ∃ C : ℝ, ∀ ω i j, ‖U ω i j‖ ≤ C)
    (hρ_bound : ∃ C' : ℝ, ∀ ω i j, ‖ρ ω i j‖ ≤ C') :
    ∫ ω, evolveState (U ω) (ρ ω) ∂P = ∫ ω, evolveState (U ω) (∫ ω', ρ ω' ∂P) ∂P := by
  rcases hU_bound with ⟨C, hC⟩
  rcases hρ_bound with ⟨C', hC'⟩
  refine integral_evolveState_of_indepFun_integrable hIndep hU_meas
    (integrable_matrix_of_norm_bound hρ_meas hC') fun i j a b ↦ ?_
  have hU_ia := (Matrix.measurable_apply (i := i) (j := a)).comp_aemeasurable hU_meas
  have hU_jb := (Matrix.measurable_apply (i := j) (j := b)).comp_aemeasurable hU_meas
  refine Integrable.of_bound
    (hU_ia.mul (continuous_star.measurable.comp_aemeasurable hU_jb)).aestronglyMeasurable
    (max C 0 * max C 0) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [norm_mul, norm_star]
  exact mul_le_mul ((hC ω i a).trans (le_max_left C 0))
    ((hC ω j b).trans (le_max_left C 0)) (norm_nonneg _) (le_max_right C 0)

/-- On a finite measure space, if `U` is a random unitary matrix (`(U ω)ᴴ * U ω = 1`) independent
of an a.e.-measurable norm-bounded random matrix `ρ`, then
`∫ ω, evolveState (U ω) (ρ ω) ∂P = ∫ ω, evolveState (U ω) (∫ ω', ρ ω' ∂P) ∂P`. -/
theorem integral_evolveState_of_indepFun_unitary {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {U ρ : Ω → Matrix ι ι ℂ} (hIndep : IndepFun U ρ P)
    (hU_meas : AEMeasurable U P) (hρ_meas : AEMeasurable ρ P)
    (hU_unitary : ∀ ω, (U ω)ᴴ * U ω = 1)
    (hρ_bound : ∃ C' : ℝ, ∀ ω i j, ‖ρ ω i j‖ ≤ C') :
    ∫ ω, evolveState (U ω) (ρ ω) ∂P = ∫ ω, evolveState (U ω) (∫ ω', ρ ω' ∂P) ∂P :=
  integral_evolveState_of_indepFun hIndep hU_meas hρ_meas
    ⟨1, fun ω i j ↦ norm_apply_le_one_of_conjTranspose_mul_self (hU_unitary ω) i j⟩ hρ_bound

end Papers.arxiv_2206_08273
