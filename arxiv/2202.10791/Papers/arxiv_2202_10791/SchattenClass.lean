module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aparajita Dasgupta, Anirudha Poria,
   "Localization Operators On Discrete Modulation Spaces", arXiv:2202.10791,
   https://arxiv.org/abs/2202.10791, DOI: https://doi.org/10.1007/s43037-023-00286-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10791.LocalizationOpInterp

import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Schatten-$p$ Membership and Bounds for Localization Operators

Formalizes Section 4.2 of `arXiv:2202.10791v2` (`main.tex:422-464`):
* positivity and self-adjointness for real nonnegative symbols (`locOp_isSelfAdjoint_of_real`,
  `locOp_isPositive_of_nonneg`);
* Proposition 4.7 (`pro3`, `main.tex:426-456`): trace-class membership and bound
  `prop4_6_locOp_traceClass` (together with the sharp constant-$1$ bound
  `locOp_gauge_traceClass_toReal_le`);
* `locOp_gauge_schatten_le` and `locOp_schatten_Mp`: sharp Schatten-$p$ bound for
  $1 \le p < \infty$, $\varsigma \in M^p(\mathbb{Z}^n \times \mathbb{T}^n)$, and
  $g_1, g_2 \in M^1(\mathbb{Z}^n)$;
* Theorem 4.8 (`main.tex:458-464`): Schatten-$p$ membership and $2^{2/p}$ norm bound for
  $\varsigma \in M^1(\mathbb{Z}^n \times \mathbb{T}^n)$ and $g \in M^1(\mathbb{Z}^n)$ across all
  $1 \le p \le \infty$ (`thm4_8_locOp_schatten_finite`, `thm4_8_locOp_schatten_top`, and
  `thm4_8_locOp_schatten`).
-/

public section

noncomputable section

open Complex MeasureTheory Filter
open scoped ComplexConjugate ENNReal NNReal InnerProductSpace Topology lp

namespace Papers.arxiv_2202_10791

open InnerProductSpace (rankOne rankOne_apply adjoint_rankOne)
open TauCeti (OperatorGauge)
open TauCeti.OperatorIdealFamily (schatten traceClass gauge_traceClass schatten_one
  operatorGauge_apply comp_left_mem_finiteSubmodule gauge_comp_left_le gauge_comp_right_le)
open ContinuousLinearMap (adjoint operatorTrace_comp_comm operatorTrace_finset_sum
  operatorTrace_rankOne operatorTrace_smul operatorTrace_sub operatorTrace_zero
  hasSummableDiagonalTrace_of_mem_traceClass)

/-! ### 1. Single-Mode Vectors and Finite-Rank Operator Helpers -/

/-- Single Kronecker mode $\delta_k \in M^p(\mathbb{Z}^n)$ supported at $k \in \mathbb{Z}^n$. -/
def modSpaceSingle (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : Lat n) : ModSpace n p :=
  (ModSpace.toEllP n p).symm (lp.single p k (1 : ℂ))

theorem modSpaceSingle_def (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : Lat n) :
    modSpaceSingle n p k = (ModSpace.toEllP n p).symm (lp.single p k (1 : ℂ)) := by
  rw [modSpaceSingle]

theorem modSpaceSingle_toEllP (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (k j : Lat n) :
    ModSpace.toEllP n p (modSpaceSingle n p k) j = if j = k then 1 else 0 := by
  rw [modSpaceSingle_def, LinearIsometryEquiv.apply_symm_apply, lp.single_apply, Pi.single_apply]

theorem norm_modSpaceSingle (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : Lat n) :
    ‖modSpaceSingle n p k‖ = 1 := by
  rw [modSpaceSingle_def, (ModSpace.toEllP n p).symm.norm_map,
    lp.norm_single (zero_lt_one.trans_le Fact.out), norm_one]

/-- Single phase-space Fourier–lattice mode in $M^p(\mathbb{Z}^n \times \mathbb{T}^n)$ supported
at $q \in \mathbb{Z}^n \times \mathbb{Z}^n$. -/
def modPhaseSingle (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (q : Lat n × Lat n) : ModPhase n p :=
  (ModPhase.toEllP n p).symm (lp.single p q (1 : ℂ))

theorem modPhaseSingle_def (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (q : Lat n × Lat n) :
    modPhaseSingle n p q = (ModPhase.toEllP n p).symm (lp.single p q (1 : ℂ)) := by
  rw [modPhaseSingle]

theorem modPhaseSingle_toEllP (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (q r : Lat n × Lat n) :
    ModPhase.toEllP n p (modPhaseSingle n p q) r = if r = q then 1 else 0 := by
  rw [modPhaseSingle_def, ModPhase.toEllP_symm_apply, lp.single_apply, Pi.single_apply]

theorem norm_modPhaseSingle (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (q : Lat n × Lat n) :
    ‖modPhaseSingle n p q‖ = 1 := by
  rw [modPhaseSingle_def, (ModPhase.toEllP n p).symm.norm_map,
    lp.norm_single (zero_lt_one.trans_le Fact.out), norm_one]

@[simp]
theorem modPhaseSingle_toPhaseFun {n : ℕ} (m₀ r₀ m : Lat n) (w : Torus n) :
    ModPhase.toPhaseFun (modPhaseSingle n 1 (m₀, r₀)) (m, w) =
      if m = m₀ then UnitAddTorus.mFourier (-r₀) w else 0 := by
  rw [ModPhase.toPhaseFun_def]; rcases eq_or_ne m m₀ with rfl | hm
  · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), tsum_eq_single r₀ fun r hr ↦ by
      rw [modPhaseSingle_toEllP, ite_eq_right_of_eq_false _ _
        (eq_false fun h ↦ hr (Prod.mk.inj h).2), zero_mul],
      modPhaseSingle_toEllP, ite_eq_left_of_eq_true _ _ (eq_true rfl), one_mul]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hm)]
    exact (tsum_congr fun r ↦ by rw [modPhaseSingle_toEllP, ite_eq_right_of_eq_false _ _
      (eq_false fun h ↦ hm (Prod.mk.inj h).1), zero_mul]).trans tsum_zero

private lemma norm_starProjection_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : Submodule ℂ E) [U.HasOrthogonalProjection] : ‖U.starProjection‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦
    (U.norm_starProjection_apply_le v).trans_eq (one_mul _).symm

private lemma enorm_starProjection_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (U : Submodule ℂ E) [U.HasOrthogonalProjection] : ‖U.starProjection‖ₑ ≤ 1 := by
  simpa [← ofReal_norm] using ENNReal.ofReal_le_ofReal (norm_starProjection_le U)

private lemma opNorm_starProjection_comp_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (U V : Submodule ℂ E) [U.HasOrthogonalProjection]
    [V.HasOrthogonalProjection] (T : E →L[ℂ] E) :
    ‖U.starProjection ∘L T ∘L V.starProjection‖ ≤ ‖T‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul (norm_starProjection_le U)
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul_of_nonneg_left
      (norm_starProjection_le V) (norm_nonneg T)).trans_eq (mul_one _)))
    (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

private lemma norm_sum_smul_orthonormal_sq {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {e : ι → E} (he : Orthonormal ℂ e) (s : Finset ι) (a : ι → ℂ) :
    ‖∑ i ∈ s, a i • e i‖ ^ 2 = ∑ i ∈ s, ‖a i‖ ^ 2 := by
  have hin : ⟪∑ i ∈ s, a i • e i, ∑ j ∈ s, a j • e j⟫_ℂ = ((∑ i ∈ s, ‖a i‖ ^ 2 : ℝ) : ℂ) := by
    rw [sum_inner, Complex.ofReal_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [inner_smul_left, inner_sum, Finset.sum_eq_single i (fun j _ hji ↦ by
      rw [inner_smul_right, he.2 hji.symm, mul_zero]) fun hi' ↦ absurd hi hi', inner_smul_right,
      inner_self_eq_norm_sq_to_K, he.1 i, RCLike.ofReal_one, one_pow, mul_one, mul_comm,
      Complex.mul_conj', Complex.ofReal_pow]
  have hre := congrArg Complex.re hin
  rwa [Complex.ofReal_re, ← RCLike.re_to_complex, inner_self_eq_norm_sq] at hre

private lemma norm_sum_rankOne_le_of_orthonormal {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {e f : ι → E} (he : Orthonormal ℂ e) (hf : Orthonormal ℂ f)
    {c : ι → ℂ} (hc : ∀ i, ‖c i‖ ≤ 1) : ‖∑ i : ι, c i • rankOne ℂ (e i) (f i)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, FunLike.coe_sum, Finset.sum_apply]; simp_rw [smul_apply, rankOne_apply, smul_smul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg x)).mp ?_
  rw [norm_sum_smul_orthonormal_sq he Finset.univ]; let w : E := ∑ i : ι, ⟪f i, x⟫_ℂ • f i
  have hw_sq : ‖w‖ ^ 2 = ∑ i : ι, ‖⟪f i, x⟫_ℂ‖ ^ 2 := norm_sum_smul_orthonormal_sq hf Finset.univ _
  have hwx : ⟪w, x⟫_ℂ = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    simp only [w, sum_inner, inner_smul_left, hw_sq, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]
  have hwx_le : ‖w‖ ≤ ‖x‖ := by
    rcases eq_or_lt_of_le (norm_nonneg w) with h0 | hpos
    · exact h0 ▸ norm_nonneg x
    · refine le_of_mul_le_mul_left ?_ hpos
      rw [← sq, show ‖w‖ ^ 2 = ‖⟪w, x⟫_ℂ‖ by
        rw [hwx, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]]
      exact norm_inner_le_norm w x
  calc ∑ i : ι, ‖c i * ⟪f i, x⟫_ℂ‖ ^ 2 = ∑ i : ι, ‖c i‖ ^ 2 * ‖⟪f i, x⟫_ℂ‖ ^ 2 := by
        simp_rw [norm_mul, mul_pow]
    _ ≤ ∑ i : ι, 1 * ‖⟪f i, x⟫_ℂ‖ ^ 2 := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_left₀ (norm_nonneg _) (hc i) 2)
          (sq_nonneg _)
    _ ≤ ‖x‖ ^ 2 := by simpa [← hw_sq] using pow_le_pow_left₀ (norm_nonneg w) hwx_le 2

/-! ### 2. Positivity and Proposition 4.7 (`pro3`, `main.tex:426-456`) -/

/-- A localization operator $\mathfrak{L}^{g,g}_\varsigma$ with real-valued symbol
$\varsigma \in M^1(\mathbb{Z}^n \times \mathbb{T}^n)$ is self-adjoint (`main.tex:420`). -/
theorem locOp_isSelfAdjoint_of_real {n : ℕ} {ς : ModPhase n 1}
    (hreal : ∀ z : Lat n × Torus n, (ModPhase.toPhaseFun ς z).im = 0) (g : ModSpace n 1) :
    IsSelfAdjoint (locOp ς g g) := by
  refine locOp_isSelfAdjoint ?_ g; apply (ModPhase.toEllP n 1).injective; ext ⟨m, r⟩
  rw [← (ModPhase.conj ς).integral_toPhaseFun_mul_mFourier (m, r),
    ← ς.integral_toPhaseFun_mul_mFourier (m, r)]
  exact integral_congr_ae (Eventually.of_forall fun w ↦ by
    dsimp only; rw [ModPhase.conj_toPhaseFun, Complex.conj_eq_iff_im.mpr (hreal (m, w))])

/-- For a nonnegative real symbol $\varsigma \in M^1(\mathbb{Z}^n \times \mathbb{T}^n)$,
$\langle f, \mathfrak{L}^{g,g}_\varsigma f \rangle$ is real and nonnegative
(`main.tex:431`). -/
theorem locOp_inner_re_nonneg_of_nonneg {n : ℕ} {ς : ModPhase n 1}
    (hre : ∀ z : Lat n × Torus n, 0 ≤ (ModPhase.toPhaseFun ς z).re)
    (him : ∀ z : Lat n × Torus n, (ModPhase.toPhaseFun ς z).im = 0)
    (g : ModSpace n 1) (f : ell2 n) :
    0 ≤ (⟪f, locOp ς g g f⟫_ℂ).re ∧ (⟪f, locOp ς g g f⟫_ℂ).im = 0 := by
  let F : Lat n × Torus n → ℂ := fun z ↦ ModPhase.toPhaseFun ς z *
    stftFun (⇑(m1ToEll2 n g)) (⇑f) z * conj (stftFun (⇑(m1ToEll2 n g)) (⇑f) z)
  have hst_m := (stftFun_memLp2 (m1ToEll2 n g) f).aestronglyMeasurable
  have hF_int : Integrable F (phaseMeas n) := Integrable.mono'
    (ς.toPhaseFun_integrable.norm.mul_const (‖m1ToEll2 n g‖ * ‖f‖ * (‖m1ToEll2 n g‖ * ‖f‖)))
    ((ς.toPhaseFun_aestronglyMeasurable.mul hst_m).mul
      (continuous_star.comp_aestronglyMeasurable hst_m)) (Eventually.of_forall fun ⟨m, w⟩ ↦ by
      have hst : ‖stftFun (⇑(m1ToEll2 n g)) (⇑f) (m, w)‖ ≤ ‖m1ToEll2 n g‖ * ‖f‖ := by
        rw [stftFun_ell2_eq_inner]; exact (norm_inner_le_norm _ _).trans_eq (by simp)
      dsimp only [F]; rw [norm_mul, norm_mul, Complex.norm_conj, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hst hst (norm_nonneg _) (by positivity))
        (norm_nonneg _))
  have hinner : ⟪f, locOp ς g g f⟫_ℂ = ∫ z, F z ∂phaseMeas n := by
    rw [locOp_inner_M1, integral_phaseMeas hF_int]
  have hF_eq : ∀ z, F z = (((ModPhase.toPhaseFun ς z).re *
      ‖stftFun (⇑(m1ToEll2 n g)) (⇑f) z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    dsimp only [F]; have hςz : ModPhase.toPhaseFun ς z = ((ModPhase.toPhaseFun ς z).re : ℂ) :=
      Complex.ext rfl (him z)
    conv_lhs => rw [mul_assoc, hςz, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  rw [hinner]; refine ⟨?_, ?_⟩
  · change 0 ≤ RCLike.re (∫ z, F z ∂phaseMeas n); rw [← integral_re hF_int]
    exact integral_nonneg fun z ↦ by
      change 0 ≤ (F z).re; rw [hF_eq z, Complex.ofReal_re]; exact mul_nonneg (hre z) (sq_nonneg _)
  · change RCLike.im (∫ z, F z ∂phaseMeas n) = 0; rw [← integral_im hF_int]
    rw [show (fun z ↦ RCLike.im (F z)) = fun _ ↦ (0 : ℝ) from funext fun z ↦ by
      change (F z).im = 0; rw [hF_eq z, Complex.ofReal_im], integral_zero]

/-- A localization operator $\mathfrak{L}^{g,g}_\varsigma$ with nonnegative real symbol
$\varsigma \in M^1(\mathbb{Z}^n \times \mathbb{T}^n)$ is self-adjoint. -/
theorem locOp_isSelfAdjoint_of_nonneg {n : ℕ} {ς : ModPhase n 1}
    (_hre : ∀ z : Lat n × Torus n, 0 ≤ (ModPhase.toPhaseFun ς z).re)
    (him : ∀ z : Lat n × Torus n, (ModPhase.toPhaseFun ς z).im = 0) (g : ModSpace n 1) :
    IsSelfAdjoint (locOp ς g g) := locOp_isSelfAdjoint_of_real him g

/-- A localization operator $\mathfrak{L}^{g,g}_\varsigma$ with nonnegative real symbol
$\varsigma \in M^1(\mathbb{Z}^n \times \mathbb{T}^n)$ is positive on $\ell^2(\mathbb{Z}^n)$. -/
theorem locOp_isPositive_of_nonneg {n : ℕ} {ς : ModPhase n 1}
    (hre : ∀ z : Lat n × Torus n, 0 ≤ (ModPhase.toPhaseFun ς z).re)
    (him : ∀ z : Lat n × Torus n, (ModPhase.toPhaseFun ς z).im = 0) (g : ModSpace n 1) :
    (locOp ς g g).IsPositive := by
  rw [ContinuousLinearMap.isPositive_def']; refine ⟨locOp_isSelfAdjoint_of_nonneg hre him g, ?_⟩
  intro f; change 0 ≤ (⟪locOp ς g g f, f⟫_ℂ).re
  rw [← inner_conj_symm (locOp ς g g f) f, Complex.conj_re]
  exact (locOp_inner_re_nonneg_of_nonneg hre him g f).1

/-- Sharp trace-class Schatten-$1$ bound with constant $1$:
$\Vert \mathfrak{L}^{g_1, g_2}_\varsigma \Vert_{S_1} \le
\Vert \varsigma \Vert_{M^1} \Vert g_1 \Vert_{M^1} \Vert g_2 \Vert_{M^1}$. -/
theorem locOp_gauge_traceClass_toReal_le {n : ℕ} (ς : ModPhase n 1) (g₁ g₂ : ModSpace n 1) :
    ((TauCeti.OperatorIdealFamily.schatten ℂ 1 le_rfl).gauge (locOp ς g₁ g₂)).toReal ≤
      ‖ς‖ * ‖g₁‖ * ‖g₂‖ :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top (locOp_gauge_traceClass_le ς g₁ g₂)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- **Proposition 4.7** (`pro3`, `main.tex:426-456`): for $\varsigma \in
M^1(\mathbb{Z}^n \times \mathbb{T}^n)$ and $g \in M^1(\mathbb{Z}^n)$,
$\mathfrak{L}^{g,g}_\varsigma \in S_1$ and $\Vert \mathfrak{L}^{g,g}_\varsigma \Vert_{S_1}
\le 4 \Vert \varsigma \Vert_{M^1} \Vert g \Vert_{M^1}^2$. -/
theorem prop4_6_locOp_traceClass {n : ℕ} (ς : ModPhase n 1) (g : ModSpace n 1) :
    TauCeti.IsSchatten 1 le_rfl (locOp ς g g) ∧
      ((TauCeti.OperatorIdealFamily.schatten ℂ 1 le_rfl).gauge (locOp ς g g)).toReal ≤
        4 * ‖ς‖ * ‖g‖ ^ 2 :=
  ⟨locOp_mem_traceClass ς g g, ((locOp_gauge_traceClass_toReal_le ς g g).trans_eq
    (by ring : ‖ς‖ * ‖g‖ * ‖g‖ = ‖ς‖ * ‖g‖ ^ 2)).trans
    ((le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 4)).trans_eq (by ring))⟩

/-! ### 3. Schatten-$p$ Interpolation and Theorem 4.8 (`main.tex:458-464`) -/

private lemma hcTwoTwo : (2 : ℝ≥0∞).HolderConjugate 2 :=
  ENNReal.HolderConjugate.of_toReal (by simp [Real.holderConjugate_iff]; norm_num)

private lemma finiteDimensional_range_proj_comp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (U V : Submodule ℂ E)
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] (hU : FiniteDimensional ℂ U)
    (T : E →L[ℂ] E) : Module.Finite ℂ (LinearMap.range
      ((U.starProjection ∘L T ∘L V.starProjection : E →L[ℂ] E) : E →ₗ[ℂ] E)) :=
  have := hU; Submodule.finiteDimensional_of_le (show LinearMap.range
      ((U.starProjection ∘L T ∘L V.starProjection : E →L[ℂ] E) : E →ₗ[ℂ] E) ≤ U from fun _ ⟨_, h⟩ ↦
    h ▸ Submodule.starProjection_eq_self_iff.mp (congrArg (fun S : E →L[ℂ] E ↦ S _)
      (isStarProjection_starProjection (U := U)).isIdempotentElem.eq))

private lemma finite_of_hasSum_rankOne {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : E →L[ℂ] E} (hA_fin : Module.Finite ℂ (LinearMap.range (A : E →ₗ[ℂ] E)))
    {ι : Type*} {e f : ι → E} {σ : ι → ℝ} (he : Orthonormal ℂ e) (hf : Orthonormal ℂ f)
    (hσ : ∀ i, 0 < σ i) (hsum : HasSum (fun i ↦ (σ i : ℂ) • rankOne ℂ (f i) (e i)) A) :
    Finite ι := by
  classical
  let f' : ι → LinearMap.range (A : E →ₗ[ℂ] E) := fun i ↦ ⟨f i, ⟨((σ i)⁻¹ : ℂ) • e i, by
    have hAe : A (e i) = (σ i : ℂ) • f i := (hsum.mapL (ContinuousLinearMap.apply ℂ E (e i))).unique
      ((hasSum_ite_eq i ((σ i : ℂ) • f i)).congr_fun fun j ↦ by
        rcases eq_or_ne j i with rfl | hji
        · rw [ContinuousLinearMap.apply_apply, smul_apply, rankOne_apply,
            inner_self_eq_norm_sq_to_K, he.1 j]; simp
        · rw [ContinuousLinearMap.apply_apply, smul_apply, rankOne_apply, he.2 hji, zero_smul,
            smul_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hji])
    change A (((σ i)⁻¹ : ℂ) • e i) = f i; rw [map_smul, hAe, smul_smul,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hσ i).ne'), one_smul]⟩⟩
  exact (LinearIndependent.of_comp (v := f')
    (LinearMap.range (A : E →ₗ[ℂ] E)).subtype hf.linearIndependent).finite

private def projStftConj {n : ℕ} (g₁ g₂ : ModSpace n 1) (U V : Submodule ℂ (ell2 n))
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] (u v : ell2 n)
    (k : Lat n × Lat n) : ℂ :=
  have : (2 : ℝ≥0∞).HolderConjugate 2 := hcTwoTwo
  conj (ModPhase.toEllP n 1 (stftProdModPhase g₂ g₁
    ((ModSpace.toEllP n 2).symm (U.starProjection v))
    ((ModSpace.toEllP n 2).symm (V.starProjection u))) k)

private lemma trace_rankOne_sum_comp_locOp {n : ℕ} {ι : Type*} [Fintype ι]
    (s₀ : Finset (Lat n × Lat n)) (α : ι → ℂ) (e f : ι → ell2 n) (U V : Submodule ℂ (ell2 n))
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] (η : ModPhase n 1)
    (hs₀ : ∀ k ∉ s₀, ModPhase.toEllP n 1 η k = 0) (g₁ g₂ : ModSpace n 1) :
    ((∑ i : ι, α i • rankOne ℂ (e i) (f i)).comp
        (U.starProjection ∘L locOp η g₁ g₂ ∘L V.starProjection)).operatorTrace =
      ∑ i : ι, ∑ k ∈ s₀, α i * ModPhase.toEllP n 1 η k * projStftConj g₁ g₂ U V (e i) (f i) k := by
  have : Fact (1 ≤ ENNReal.conjExponent (1 : ℝ≥0∞)) := fact_one_le_conjExponent
  have : (2 : ℝ≥0∞).HolderConjugate 2 := hcTwoTwo
  let B := U.starProjection ∘L locOp η g₁ g₂ ∘L V.starProjection
  rw [show (∑ i : ι, α i • rankOne ℂ (e i) (f i)).comp B =
      ∑ i : ι, (α i • rankOne ℂ (e i) (f i)).comp B from by ext x; simp,
    operatorTrace_finset_sum (fun i _ ↦ hasSummableDiagonalTrace_of_mem_traceClass (by
      rw [ContinuousLinearMap.smul_comp]; exact Submodule.smul_mem _ _
        (ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top
          (by simp [ContinuousLinearMap.nuclearENorm_rankOne, ENNReal.mul_lt_top]) _)) _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.smul_comp, operatorTrace_smul, (operatorTrace_comp_comm
      (by simp [ContinuousLinearMap.nuclearENorm_rankOne, ENNReal.mul_lt_top]) B).symm,
    show B.comp (rankOne ℂ (e i) (f i)) = rankOne ℂ (B (e i)) (f i) from by
      ext x; simp [ContinuousLinearMap.comp_apply, rankOne_apply], operatorTrace_rankOne]
  have hinner : ⟪f i, B (e i)⟫_ℂ =
      ∑ k ∈ s₀, ModPhase.toEllP n 1 η k * projStftConj g₁ g₂ U V (e i) (f i) k := by
    dsimp only [B]; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_left U.starProjection,
      (isStarProjection_starProjection (U := U)).isSelfAdjoint.adjoint_eq, locOp_inner_pairing,
      ModPhase.pairing_def, tsum_eq_sum (s := s₀) fun k hk ↦ by rw [hs₀ k hk, zero_mul]]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [ModPhase.mono_toEllP]; rfl
  rw [hinner, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring

private def hadamardSum {n : ℕ} {ι : Type*} [Fintype ι] (s₀ : Finset (Lat n × Lat n))
    (q : ℝ) (σ : ι → ℝ) (p R : ℝ) (a : Lat n × Lat n → ℂ) (c : ι → Lat n × Lat n → ℂ)
    (z : ℂ) : ℂ :=
  ∑ i : ι, ∑ k ∈ s₀, Complex.exp ((q : ℂ) * z * (Real.log (σ i) : ℂ)) *
    ((a k / (‖a k‖ : ℂ)) * Complex.exp ((p : ℂ) * (1 - z) * (Real.log (‖a k‖ / R) : ℂ))) * c i k

private lemma hadamard_sum_interp {n : ℕ} {ι : Type*} [Fintype ι]
    (s₀ : Finset (Lat n × Lat n)) (q : ℝ) (σ : ι → ℝ) (p R : ℝ) (a : Lat n × Lat n → ℂ)
    (c : ι → Lat n × Lat n → ℂ) (z₀ : ℂ)
    (hz₀ : z₀ ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1) {B : ℝ} (hB : 0 ≤ B)
    (h0 : ∀ z ∈ Complex.re ⁻¹' ({0} : Set ℝ), ‖hadamardSum s₀ q σ p R a c z‖ ≤ B)
    (h1 : ∀ z ∈ Complex.re ⁻¹' ({1} : Set ℝ), ‖hadamardSum s₀ q σ p R a c z‖ ≤ B) :
    ‖hadamardSum s₀ q σ p R a c z₀‖ ≤ B := by
  let Φ := hadamardSum s₀ q σ p R a c
  have hΦ_diff : Differentiable ℂ Φ :=
    Differentiable.fun_sum fun _ _ ↦ Differentiable.fun_sum fun _ _ ↦ by fun_prop
  let g : ι → Lat n × Lat n → ℝ → ℝ := fun i k t ↦
    ‖Complex.exp ((q : ℂ) * (t : ℂ) * (Real.log (σ i) : ℂ))‖ * ‖(a k / (‖a k‖ : ℂ)) *
      Complex.exp ((p : ℂ) * (1 - (t : ℂ)) * (Real.log (‖a k‖ / R) : ℂ))‖ * ‖c i k‖
  have hg_cont : Continuous fun t : ℝ ↦ ∑ i : ι, ∑ k ∈ s₀, g i k t :=
    continuous_finsetSum Finset.univ fun i _ ↦
      continuous_finsetSum s₀ fun k _ ↦ by dsimp only [g]; fun_prop
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (K := Set.Icc (0 : ℝ) 1) hg_cont.continuousOn
  have hΦ_bdd : BddAbove ((norm ∘ Φ) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨M, ?_⟩; rintro _ ⟨z, hz, rfl⟩
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ ?_).trans
        (hM ⟨z.re, ⟨hz.1, hz.2⟩, rfl⟩)))
    dsimp only [g]; simp only [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, mul_zero,
      sub_zero, zero_mul, sub_self, le_rfl]
  have hrhs_eq : B ^ (1 - z₀.re) * B ^ z₀.re = B := by
    rcases eq_or_lt_of_le hB with rfl | hpos
    · rcases eq_or_ne z₀.re 0 with hz0 | hz0 <;> simp [hz0, Real.zero_rpow]
    · rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
  exact (Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁'
    Φ hz₀ hΦ_diff.diffContOnCl hΦ_bdd h0 h1).trans_eq hrhs_eq

private lemma hadamard_locOp_re0_bound {n : ℕ} (g₁ g₂ : ModSpace n 1)
    (U V : Submodule ℂ (ell2 n)) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (η' : ModPhase n 1) (hη' : ‖η'‖ ≤ 1) (A' : ell2 n →L[ℂ] ell2 n) (hA' : ‖A'‖ ≤ 1) :
    ‖(A'.comp (U.starProjection ∘L locOp η' g₁ g₂ ∘L V.starProjection)).operatorTrace‖ ≤
      ‖g₁‖ * ‖g₂‖ := by
  let B' := U.starProjection ∘L locOp η' g₁ g₂ ∘L V.starProjection
  have hloc : (schatten ℂ 1 le_rfl).gauge (locOp η' g₁ g₂) ≤ ENNReal.ofReal (‖g₁‖ * ‖g₂‖) :=
    (locOp_gauge_traceClass_le η' g₁ g₂).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hη') (norm_nonneg _)))
  have hB_gauge : (schatten ℂ 1 le_rfl).gauge B' ≤ ENNReal.ofReal (‖g₁‖ * ‖g₂‖) :=
    (gauge_comp_left_le _ _ _).trans ((mul_le_of_le_one_left (by positivity)
      (enorm_starProjection_le U)).trans ((gauge_comp_right_le _ _ _).trans
        ((mul_le_of_le_one_right (by positivity) (enorm_starProjection_le V)).trans hloc)))
  have htr := TauCeti.norm_operatorTrace_adjoint_comp_le_opNorm_mul (adjoint A')
    (OperatorGauge.mem_finiteSubmodule.mpr (by
      rw [operatorGauge_apply]; exact hB_gauge.trans_lt ENNReal.ofReal_lt_top))
  rw [ContinuousLinearMap.adjoint_adjoint, LinearIsometryEquiv.norm_map] at htr
  exact htr.trans ((mul_le_of_le_one_left ENNReal.toReal_nonneg hA').trans
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hB_gauge).trans_eq
      (ENNReal.toReal_ofReal (by positivity))))

private lemma hadamard_locOp_re1_bound {n : ℕ} (g₁ g₂ : ModSpace n 1)
    (U V : Submodule ℂ (ell2 n)) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (η' : ModPhase n 1) (hη' : ‖(ModPhase.mono le_top η' : ModPhase n ∞)‖ ≤ 1)
    (A' : ell2 n →L[ℂ] ell2 n) (hA' : (schatten ℂ 1 le_rfl).gauge A' ≤ 1) :
    ‖(A'.comp (U.starProjection ∘L locOp η' g₁ g₂ ∘L V.starProjection)).operatorTrace‖ ≤
      ‖g₁‖ * ‖g₂‖ := by
  let B' := U.starProjection ∘L locOp η' g₁ g₂ ∘L V.starProjection
  have hB_op : ‖B'‖ ≤ ‖g₁‖ * ‖g₂‖ := (opNorm_starProjection_comp_le U V _).trans (by
    rw [← locOp_mono (p := 1) (q := ∞) le_top η' g₁ g₂]
    exact (prop4_3_locOp_MInf (ModPhase.mono le_top η') g₁ g₂).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hη') (norm_nonneg _)))
  have hA_lt := hA'.trans_lt ENNReal.one_lt_top
  have hA_nuc : A'.nuclearENorm < ∞ := by rwa [← gauge_traceClass, ← schatten_one]
  have htr := TauCeti.norm_operatorTrace_adjoint_comp_le_opNorm_mul (adjoint B')
    (OperatorGauge.mem_finiteSubmodule.mpr (by rwa [operatorGauge_apply]))
  rw [ContinuousLinearMap.adjoint_adjoint, LinearIsometryEquiv.norm_map] at htr
  rw [← operatorTrace_comp_comm hA_nuc B']
  exact htr.trans ((mul_le_of_le_one_right (norm_nonneg _)
    ((ENNReal.toReal_mono ENNReal.one_ne_top hA').trans_eq ENNReal.toReal_one)).trans hB_op)

private def hadamardCoeff {n : ℕ} (s₀ : Finset (Lat n × Lat n)) (a : Lat n × Lat n → ℂ)
    (p R : ℝ) (z : ℂ) (k : Lat n × Lat n) : ℂ :=
  if k ∈ s₀ then
    (a k / (‖a k‖ : ℂ)) * Complex.exp ((p : ℂ) * (1 - z) * (Real.log (‖a k‖ / R) : ℂ))
  else 0

private def hadamardSym {n : ℕ} (s₀ : Finset (Lat n × Lat n)) (a : Lat n × Lat n → ℂ)
    (p R : ℝ) (z : ℂ) : ModPhase n 1 :=
  (ModPhase.toEllP n 1).symm ⟨hadamardCoeff s₀ a p R z, by
    have hmem : Memℓp (hadamardCoeff s₀ a p R z) 1 := by
      rw [memℓp_gen_iff one_pos]; exact summable_of_ne_finset_zero (s := s₀) fun k hk ↦ by
        simp [hadamardCoeff, ite_eq_right_of_eq_false _ _ (eq_false hk)]
    exact hmem⟩

private lemma hadamardSym_toEllP {n : ℕ} (s₀ : Finset (Lat n × Lat n)) (a : Lat n × Lat n → ℂ)
    (p R : ℝ) (z : ℂ) (k : Lat n × Lat n) :
    ModPhase.toEllP n 1 (hadamardSym s₀ a p R z) k = hadamardCoeff s₀ a p R z k := by
  rw [hadamardSym, ModPhase.toEllP_symm_apply]

private lemma hadamardCoeff_norm_of_mem {n : ℕ} {s₀ : Finset (Lat n × Lat n)}
    {a : Lat n × Lat n → ℂ} {p R : ℝ} (hR : 0 < R) (ha : ∀ k ∈ s₀, a k ≠ 0) (z : ℂ)
    {k : Lat n × Lat n} (hk : k ∈ s₀) :
    ‖hadamardCoeff s₀ a p R z k‖ = (‖a k‖ / R) ^ (p * (1 - z.re)) := by
  have hak := ha k hk
  rw [hadamardCoeff, ite_eq_left_of_eq_true _ _ (eq_true hk), norm_mul, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_norm, div_self (norm_ne_zero_iff.mpr hak), one_mul, Complex.norm_exp,
    show ((p : ℂ) * (1 - z) * (Real.log (‖a k‖ / R) : ℂ)).re =
      Real.log (‖a k‖ / R) * (p * (1 - z.re)) by simp [Complex.mul_re]; ring,
    ← Real.rpow_def_of_pos (div_pos (norm_pos_iff.mpr hak) hR)]

private lemma hadamardSym_norm_re0 {n : ℕ} {s₀ : Finset (Lat n × Lat n)}
    {a : Lat n × Lat n → ℂ} {p R : ℝ} (hR : 0 < R) (ha : ∀ k ∈ s₀, a k ≠ 0)
    (hpow : R ^ p = ∑ k ∈ s₀, ‖a k‖ ^ p) {z : ℂ} (hz : z.re = 0) :
    ‖hadamardSym s₀ a p R z‖ ≤ 1 := by
  rw [← (ModPhase.toEllP n 1).norm_map, lp.norm_eq_tsum_rpow one_pos]
  simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]
  rw [tsum_eq_sum (s := s₀) fun k hk ↦ by
    rw [hadamardSym_toEllP, hadamardCoeff, ite_eq_right_of_eq_false _ _ (eq_false hk), norm_zero],
    show (∑ k ∈ s₀, ‖ModPhase.toEllP n 1 (hadamardSym s₀ a p R z) k‖) =
        (∑ k ∈ s₀, ‖a k‖ ^ p) / R ^ p from by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k hk ↦ by
        rw [hadamardSym_toEllP, hadamardCoeff_norm_of_mem hR ha z hk, hz, sub_zero, mul_one,
          Real.div_rpow (norm_nonneg _) hR.le],
    ← hpow, div_self (Real.rpow_pos_of_pos hR _).ne']

private lemma hadamardSym_norm_re1 {n : ℕ} {s₀ : Finset (Lat n × Lat n)}
    {a : Lat n × Lat n → ℂ} {p R : ℝ} (hR : 0 < R) (ha : ∀ k ∈ s₀, a k ≠ 0)
    {z : ℂ} (hz : z.re = 1) :
    ‖(ModPhase.mono le_top (hadamardSym s₀ a p R z) : ModPhase n ∞)‖ ≤ 1 := by
  rw [← (ModPhase.toEllP n ∞).norm_map, lp.norm_eq_ciSup]; refine ciSup_le fun k ↦ ?_
  rw [ModPhase.mono_toEllP, hadamardSym_toEllP]; by_cases hk : k ∈ s₀
  · rw [hadamardCoeff_norm_of_mem hR ha z hk, hz, sub_self, mul_zero, Real.rpow_zero]
  · rw [hadamardCoeff, ite_eq_right_of_eq_false _ _ (eq_false hk), norm_zero]; norm_num

private lemma hadamardSym_z0 {n : ℕ} {s₀ : Finset (Lat n × Lat n)} (η : ModPhase n 1)
    {p R : ℝ} (hR : 0 < R) (ha : ∀ k ∈ s₀, ModPhase.toEllP n 1 η k ≠ 0)
    (ha0 : ∀ k ∉ s₀, ModPhase.toEllP n 1 η k = 0) {z₀ : ℂ} (hpz : (p : ℂ) * (1 - z₀) = 1) :
    hadamardSym s₀ (ModPhase.toEllP n 1 η) p R z₀ = (R⁻¹ : ℂ) • η := by
  apply (ModPhase.toEllP n 1).injective; ext k
  rw [hadamardSym_toEllP, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hk : k ∈ s₀
  · have hak := ha k hk
    rw [hadamardCoeff, ite_eq_left_of_eq_true _ _ (eq_true hk), hpz, one_mul, ← Complex.ofReal_exp,
      Real.exp_log (div_pos (norm_pos_iff.mpr hak) hR)]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hak),
      Complex.ofReal_ne_zero.mpr hR.ne']
    exact div_self (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hak))
  · rw [hadamardCoeff, ite_eq_right_of_eq_false _ _ (eq_false hk), ha0 k hk, mul_zero]

private def hadamardOp {n : ℕ} {ι : Type*} [Fintype ι] (q : ℝ) (σ : ι → ℝ)
    (e f : ι → ell2 n) (z : ℂ) : ell2 n →L[ℂ] ell2 n :=
  ∑ i : ι, Complex.exp ((q : ℂ) * z * (Real.log (σ i) : ℂ)) • rankOne ℂ (e i) (f i)

private lemma hadamardOp_gauge_re1 {n : ℕ} {ι : Type*} [Fintype ι] {q : ℝ} {σ : ι → ℝ}
    {e f : ι → ell2 n} (he : Orthonormal ℂ e) (hf : Orthonormal ℂ f) (hσ : ∀ i, 0 < σ i)
    (hsum : ∑ i : ι, σ i ^ q ≤ 1) {z : ℂ} (hz : z.re = 1) :
    (schatten ℂ 1 le_rfl).gauge (hadamardOp q σ e f z) ≤ 1 := by
  rw [hadamardOp, TauCeti.gauge_schatten_sum_rankOne 1 le_rfl hf he, div_one, ENNReal.rpow_one,
    show (∑ i : ι, ‖Complex.exp ((q : ℂ) * z * (Real.log (σ i) : ℂ))‖ₑ ^ (1 : ℝ)) =
        ENNReal.ofReal (∑ i : ι, σ i ^ q) from by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Real.rpow_nonneg (hσ i).le q]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [ENNReal.rpow_one, ← ofReal_norm, Complex.norm_exp,
          show ((q : ℂ) * z * (Real.log (σ i) : ℂ)).re = Real.log (σ i) * q by
            simp [Complex.mul_re, hz]; ring, ← Real.rpow_def_of_pos (hσ i)], ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal hsum

private lemma sum_singular_rpow_le_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {ι : Type*} [Fintype ι] {q : ℝ} (hq : 1 ≤ q) {e f : ι → E}
    (he : Orthonormal ℂ e) (hf : Orthonormal ℂ f) {σ : ι → ℝ} (hσ : ∀ i, 0 < σ i)
    {A : E →L[ℂ] E} (hA : A = ∑ i : ι, (σ i : ℂ) • rankOne ℂ (f i) (e i))
    (hA_gauge : ((schatten ℂ q hq).gauge A).toReal ≤ 1) : ∑ i : ι, σ i ^ q ≤ 1 := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hnn : 0 ≤ ∑ i : ι, σ i ^ q := Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hσ i).le q
  have hgauge_eq : ((schatten ℂ q hq).gauge A).toReal = (∑ i : ι, σ i ^ q) ^ (1 / q) := by
    rw [hA, TauCeti.gauge_schatten_sum_rankOne q hq he hf,
      show (∑ i : ι, ‖(σ i : ℂ)‖ₑ ^ q) = ENNReal.ofReal (∑ i : ι, σ i ^ q) from by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Real.rpow_nonneg (hσ i).le q]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hσ i).le,
            ENNReal.ofReal_rpow_of_nonneg (hσ i).le hq_pos.le],
      ENNReal.ofReal_rpow_of_nonneg hnn (by positivity),
      ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _)]
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) (hgauge_eq ▸ hA_gauge) hq_pos.le
  rwa [← Real.rpow_mul hnn, one_div_mul_cancel hq_pos.ne', Real.rpow_one, Real.one_rpow] at hpow

private lemma locOp_hadamard_schatten_le_finrank {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {q : ℝ} (hpq : p.toReal.HolderConjugate q) (s : Finset (Lat n × Lat n)) (η : ModPhase n 1)
    (hs : ∀ k ∉ s, ModPhase.toEllP n 1 η k = 0) (g₁ g₂ : ModSpace n 1)
    (U V : Submodule ℂ (ell2 n)) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    {A : ell2 n →L[ℂ] ell2 n} (hA_fin : Module.Finite ℂ (LinearMap.range (A : ell2 n →ₗ[ℂ] ell2 n)))
    (hA_gauge : ((schatten ℂ q hpq.symm.lt.le).gauge A).toReal ≤ 1) :
    ‖((adjoint A).comp (U.starProjection ∘L locOp (ModPhase.mono (Fact.out : (1 : ℝ≥0∞) ≤ p) η)
        g₁ g₂ ∘L V.starProjection)).operatorTrace‖ ≤
      ‖(ModPhase.mono (Fact.out : (1 : ℝ≥0∞) ≤ p) η : ModPhase n p)‖ * ‖g₁‖ * ‖g₂‖ := by
  classical
  rcases eq_or_ne A 0 with rfl | _
  · rw [map_zero, ContinuousLinearMap.zero_comp, operatorTrace_zero, norm_zero]; positivity
  rcases eq_or_ne (ModPhase.mono (Fact.out : (1 : ℝ≥0∞) ≤ p) η : ModPhase n p) 0 with h0 | hς_ne
  · rw [h0, locOp_zero_symbol, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero,
      ContinuousLinearMap.comp_zero, operatorTrace_zero, norm_zero]; positivity
  have hAc := LinearMap.HasFiniteRange.isCompactOperator (Module.Finite.iff_fg.mp hA_fin)
  obtain ⟨ι, e, f, σ, _, he, hf, hσ_pos, _, hsum, _⟩ :=
    IsCompactOperator.exists_orthonormal_hasSum_rankOne hAc
  have hfin_ι : Finite ι := finite_of_hasSum_rankOne hA_fin he hf hσ_pos hsum
  cases nonempty_fintype ι
  have hA_eq : A = ∑ i : ι, (σ i : ℂ) • rankOne ℂ (f i) (e i) := hsum.unique (hasSum_fintype _)
  have hσ_sum_le := sum_singular_rpow_le_one hpq.symm.lt.le he hf hσ_pos hA_eq hA_gauge
  let s₀ := s.filter fun k ↦ ModPhase.toEllP n 1 η k ≠ 0
  have ha0 : ∀ k ∉ s₀, ModPhase.toEllP n 1 η k = 0 := fun k hk ↦ by
    by_contra hne; exact hk (Finset.mem_filter.mpr ⟨by_contra fun hns ↦ hne (hs k hns), hne⟩)
  have has₀ : ∀ k ∈ s₀, ModPhase.toEllP n 1 η k ≠ 0 := fun k hk ↦ (Finset.mem_filter.mp hk).2
  have hpr_pos : 0 < p.toReal := zero_lt_one.trans hpq.lt
  let R := ‖(ModPhase.mono (Fact.out : (1 : ℝ≥0∞) ≤ p) η : ModPhase n p)‖
  have hR_pos : 0 < R := norm_pos_iff.mpr hς_ne
  have hς_norm_pow : R ^ p.toReal = ∑ k ∈ s₀, ‖ModPhase.toEllP n 1 η k‖ ^ p.toReal := by
    dsimp only [R]; rw [← (ModPhase.toEllP n p).norm_map, lp.norm_eq_tsum_rpow hpr_pos, one_div,
      Real.rpow_inv_rpow (tsum_nonneg fun _ ↦ by positivity) hpr_pos.ne', tsum_eq_sum]
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [ModPhase.mono_toEllP]
    · intro k hk; simp only [ModPhase.mono_toEllP, ha0 k hk, norm_zero, Real.zero_rpow hpr_pos.ne']
  have hqr : 1 < q := hpq.symm.lt; have hqr_pos : 0 < q := zero_lt_one.trans hqr
  let a := ModPhase.toEllP n 1 η; let c := fun i k ↦ projStftConj g₁ g₂ U V (e i) (f i) k
  have htr_eq : ∀ z : ℂ, ((hadamardOp q σ e f z).comp (U.starProjection ∘L
      locOp (hadamardSym s₀ a p.toReal R z) g₁ g₂ ∘L V.starProjection)).operatorTrace =
      hadamardSum s₀ q σ p.toReal R a c z := fun z ↦ by
    rw [hadamardOp, trace_rankOne_sum_comp_locOp s₀ _ e f U V _ (fun k hk ↦ by
      rw [hadamardSym_toEllP, hadamardCoeff, ite_eq_right_of_eq_false _ _ (eq_false hk)]),
      hadamardSum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k hk ↦ by
      rw [hadamardSym_toEllP, hadamardCoeff, ite_eq_left_of_eq_true _ _ (eq_true hk)]
  have h0 : ∀ z ∈ Complex.re ⁻¹' ({0} : Set ℝ),
      ‖hadamardSum s₀ q σ p.toReal R a c z‖ ≤ ‖g₁‖ * ‖g₂‖ := fun z (hz : z.re = 0) ↦
    (htr_eq z).symm ▸ hadamard_locOp_re0_bound g₁ g₂ U V _
      (hadamardSym_norm_re0 hR_pos has₀ hς_norm_pow hz) _ (norm_sum_rankOne_le_of_orthonormal he hf
        fun i ↦ by rw [Complex.norm_exp, show ((q : ℂ) * z * (Real.log (σ i) : ℂ)).re = 0 by
          simp [Complex.mul_re, hz], Real.exp_zero])
  have h1 : ∀ z ∈ Complex.re ⁻¹' ({1} : Set ℝ),
      ‖hadamardSum s₀ q σ p.toReal R a c z‖ ≤ ‖g₁‖ * ‖g₂‖ := fun z (hz : z.re = 1) ↦
    (htr_eq z).symm ▸ hadamard_locOp_re1_bound g₁ g₂ U V _
      (hadamardSym_norm_re1 hR_pos has₀ hz) _ (hadamardOp_gauge_re1 he hf hσ_pos hσ_sum_le hz)
  let z₀ : ℂ := ((1 / q : ℝ) : ℂ)
  have hhad := hadamard_sum_interp s₀ q σ p.toReal R a c z₀
    ⟨by simp [z₀, hqr_pos.le], by simp [z₀, inv_le_one_of_one_le₀ hqr.le]⟩ (by positivity) h0 h1
  have hqz₀ : (q : ℂ) * z₀ = 1 := by dsimp only [z₀]; push_cast; field_simp [hqr_pos.ne']
  have hpz₀ : (p.toReal : ℂ) * (1 - z₀) = 1 := by
    have hr : p.toReal * (1 - 1 / q) = 1 := by
      have hinv := hpq.inv_add_inv_eq_one; simp only [one_div] at hinv ⊢
      rw [show 1 - q⁻¹ = p.toReal⁻¹ by linarith, mul_inv_cancel₀ hpr_pos.ne']
    simpa [z₀] using congrArg (fun x : ℝ ↦ (x : ℂ)) hr
  have hadOp_z₀ : hadamardOp q σ e f z₀ = adjoint A := by
    rw [hadamardOp, hA_eq, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smulₛₗ, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal, adjoint_rankOne,
      hqz₀, one_mul, ← Complex.ofReal_exp, Real.exp_log (hσ_pos i)]
  have hz₀_eq : hadamardSum s₀ q σ p.toReal R a c z₀ =
      (R⁻¹ : ℂ) * ((adjoint A).comp (U.starProjection ∘L
        locOp (ModPhase.mono (Fact.out : (1 : ℝ≥0∞) ≤ p) η) g₁ g₂ ∘L
          V.starProjection)).operatorTrace := by
    rw [← htr_eq z₀, hadOp_z₀, hadamardSym_z0 η hR_pos has₀ ha0 hpz₀, locOp_smul_symbol,
      locOp_mono (Fact.out : (1 : ℝ≥0∞) ≤ p) η g₁ g₂, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_smul, operatorTrace_smul]
  rw [hz₀_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
    inv_mul_le_iff₀ hR_pos] at hhad
  exact hhad.trans_eq (by ring)

/-- Sharp Schatten-$p$ gauge bound for all $1 \le p < \infty$, symbols
$\varsigma \in M^p(\mathbb{Z}^n \times \mathbb{T}^n)$, and windows
$g_1, g_2 \in M^1(\mathbb{Z}^n)$:
$\Vert \mathfrak{L}^{g_1, g_2}_\varsigma \Vert_{S_p} \le
\Vert \varsigma \Vert_{M^p} \Vert g_1 \Vert_{M^1} \Vert g_2 \Vert_{M^1}$. -/
theorem locOp_gauge_schatten_le {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (ς : ModPhase n p) (g₁ g₂ : ModSpace n 1) :
    let hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)
    (TauCeti.OperatorIdealFamily.schatten ℂ p.toReal hp1).gauge (locOp ς g₁ g₂) ≤
      ENNReal.ofReal (‖ς‖ * ‖g₁‖ * ‖g₂‖) := by
  intro hp1; rcases eq_or_lt_of_le (Fact.out : 1 ≤ p) with rfl | hp1_lt
  · simpa only [ENNReal.toReal_one] using locOp_gauge_traceClass_le ς g₁ g₂
  have hpr : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp1_lt
  let q := p.toReal / (p.toReal - 1)
  have hpq : p.toReal.HolderConjugate q := by
    rw [Real.holderConjugate_iff]; refine ⟨hpr, ?_⟩; dsimp only [q]
    field_simp [(sub_pos.mpr hpr).ne', (zero_lt_one.trans hpr).ne']; ring
  refine TauCeti.OperatorIdealFamily.gauge_schatten_le_of_forall_finiteDimensional_starProjection
    hp1 (locOp ς g₁ g₂) fun U hU V hV ↦ ?_
  have := hU; have := hV; let B := U.starProjection ∘L locOp ς g₁ g₂ ∘L V.starProjection
  have hB_fin := finiteDimensional_range_proj_comp U V hU (locOp ς g₁ g₂)
  have hB_lt : (schatten ℂ p.toReal hp1).gauge B < ∞ := by
    simpa [operatorGauge_apply] using OperatorGauge.mem_finiteSubmodule.mp
      (TauCeti.mem_schatten_of_finiteRank p.toReal hp1 hB_fin)
  rw [← ENNReal.ofReal_toReal hB_lt.ne]; refine ENNReal.ofReal_le_ofReal ?_
  obtain ⟨A, hA_fin, hA_gauge, hAB_tr⟩ := TauCeti.exists_finiteRank_norming_schatten hpq hB_fin
  rw [show ((schatten ℂ p.toReal hp1).gauge B).toReal = ‖((adjoint A).comp B).operatorTrace‖ by
    rw [hAB_tr, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]]
  let cA := ((schatten ℂ 1 le_rfl).gauge A).toReal; have hcA_nn : 0 ≤ cA := ENNReal.toReal_nonneg
  have htc : ∀ T : ell2 n →L[ℂ] ell2 n, U.starProjection ∘L T ∘L V.starProjection ∈
      ((traceClass ℂ).operatorGauge (ell2 n) (ell2 n)).finiteSubmodule := fun T ↦ by
    rw [← schatten_one]
    exact TauCeti.mem_schatten_of_finiteRank 1 le_rfl (finiteDimensional_range_proj_comp U V hU T)
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hden_pos : 0 < (cA + 1) * (‖g₁‖ * ‖g₂‖) + 1 := by positivity
  let ε := δ / ((cA + 1) * (‖g₁‖ * ‖g₂‖) + 1)
  obtain ⟨s, η, hs, hlt⟩ := ModPhase.exists_finset_approx hp_top ς (by positivity : 0 < ε)
  let ς' : ModPhase n p := ModPhase.mono Fact.out η
  let Bη := U.starProjection ∘L locOp ς' g₁ g₂ ∘L V.starProjection
  have hdiff_norm : ‖B - Bη‖ ≤ ε * ‖g₁‖ * ‖g₂‖ := by
    rw [show B - Bη = U.starProjection ∘L locOp (ς - ς') g₁ g₂ ∘L V.starProjection from by
      ext x; simp [B, Bη, locOp_sub_symbol]]
    exact (opNorm_starProjection_comp_le U V _).trans ((locOp_norm_le _ _ _).trans (by gcongr))
  have hAB_sub : ((adjoint A).comp B).operatorTrace - ((adjoint A).comp Bη).operatorTrace =
      ((adjoint A).comp (B - Bη)).operatorTrace := by
    rw [ContinuousLinearMap.comp_sub]; exact (operatorTrace_sub
      (hasSummableDiagonalTrace_of_mem_traceClass (comp_left_mem_finiteSubmodule _ (htc _)) _)
      (hasSummableDiagonalTrace_of_mem_traceClass (comp_left_mem_finiteSubmodule _ (htc _)) _)).symm
  have hA_adj_lt : (schatten ℂ 1 le_rfl).gauge (adjoint A) < ∞ := by
    rw [TauCeti.gauge_schatten_adjoint]; simpa [operatorGauge_apply] using
      OperatorGauge.mem_finiteSubmodule.mp (TauCeti.mem_schatten_of_finiteRank 1 le_rfl hA_fin)
  have hA_adj_nuc : (adjoint A).nuclearENorm < ∞ := by rwa [← gauge_traceClass, ← schatten_one]
  have hdiff_tr : ‖((adjoint A).comp (B - Bη)).operatorTrace‖ ≤ cA * (ε * ‖g₁‖ * ‖g₂‖) := by
    rw [← operatorTrace_comp_comm hA_adj_nuc (B - Bη)]
    have htr := TauCeti.norm_operatorTrace_adjoint_comp_le_opNorm_mul (adjoint (B - Bη))
      (OperatorGauge.mem_finiteSubmodule.mpr (by rwa [operatorGauge_apply]))
    rw [ContinuousLinearMap.adjoint_adjoint, LinearIsometryEquiv.norm_map,
      TauCeti.gauge_schatten_adjoint] at htr
    exact htr.trans ((mul_comm ‖B - Bη‖ cA).trans_le (mul_le_mul_of_nonneg_left hdiff_norm hcA_nn))
  have hBη_tr := locOp_hadamard_schatten_le_finrank hpq s η hs g₁ g₂ U V hA_fin hA_gauge
  have hnorm_ς' : ‖ς'‖ ≤ ‖ς‖ + ε :=
    (show ‖ς'‖ ≤ ‖ς‖ + ‖ς - ς'‖ by simpa using norm_sub_le ς (ς - ς')).trans (by gcongr)
  calc ‖((adjoint A).comp B).operatorTrace‖
      = ‖(((adjoint A).comp B).operatorTrace - ((adjoint A).comp Bη).operatorTrace) +
          ((adjoint A).comp Bη).operatorTrace‖ := by ring_nf
    _ ≤ ‖((adjoint A).comp (B - Bη)).operatorTrace‖ +
          ‖((adjoint A).comp Bη).operatorTrace‖ := by rw [hAB_sub]; exact norm_add_le _ _
    _ ≤ cA * (ε * ‖g₁‖ * ‖g₂‖) + (‖ς‖ + ε) * ‖g₁‖ * ‖g₂‖ :=
        add_le_add hdiff_tr (hBη_tr.trans (by gcongr))
    _ ≤ ‖ς‖ * ‖g₁‖ * ‖g₂‖ + ε * ((cA + 1) * (‖g₁‖ * ‖g₂‖) + 1) := by
        nlinarith [show 0 ≤ ε by positivity, mul_nonneg (norm_nonneg g₁) (norm_nonneg g₂)]
    _ = ‖ς‖ * ‖g₁‖ * ‖g₂‖ + δ := by dsimp only [ε]; field_simp [hden_pos.ne']

/-- Sharp Schatten-$p$ membership and norm bound for all $1 \le p < \infty$,
$\varsigma \in M^p(\mathbb{Z}^n \times \mathbb{T}^n)$, and $g_1, g_2 \in M^1(\mathbb{Z}^n)$:
$\mathfrak{L}^{g_1, g_2}_\varsigma \in S_p$ and $\Vert \mathfrak{L}^{g_1, g_2}_\varsigma \Vert_{S_p}
\le \Vert \varsigma \Vert_{M^p} \Vert g_1 \Vert_{M^1} \Vert g_2 \Vert_{M^1}$. -/
theorem locOp_schatten_Mp {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (ς : ModPhase n p) (g₁ g₂ : ModSpace n 1) :
    let hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)
    TauCeti.IsSchatten p.toReal hp1 (locOp ς g₁ g₂) ∧
      ((TauCeti.OperatorIdealFamily.schatten ℂ p.toReal hp1).gauge (locOp ς g₁ g₂)).toReal ≤
        ‖ς‖ * ‖g₁‖ * ‖g₂‖ := by
  intro hp1; have hle := locOp_gauge_schatten_le hp_top ς g₁ g₂
  refine ⟨OperatorGauge.mem_finiteSubmodule.mpr (by
    rw [operatorGauge_apply]; exact hle.trans_lt ENNReal.ofReal_lt_top),
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (by positivity))⟩

/-- **Theorem 4.8** (`main.tex:458-464`, finite $1 \le p < \infty$): for
$\varsigma \in M^1(\mathbb{Z}^n \times \mathbb{T}^n)$ and $g \in M^1(\mathbb{Z}^n)$,
$\mathfrak{L}^{g,g}_\varsigma \in S_p$ and $\Vert \mathfrak{L}^{g,g}_\varsigma \Vert_{S_p} \le
2^{2/p} \Vert \varsigma \Vert_{M^1} \Vert g \Vert_{M^1}^2$. -/
theorem thm4_8_locOp_schatten_finite {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (ς : ModPhase n 1) (g : ModSpace n 1) :
    let hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)
    TauCeti.IsSchatten p.toReal hp1 (locOp ς g g) ∧
      ((TauCeti.OperatorIdealFamily.schatten ℂ p.toReal hp1).gauge (locOp ς g g)).toReal ≤
        (2 : ℝ) ^ (2 / p.toReal) * ‖ς‖ * ‖g‖ ^ 2 := by
  intro hp1
  obtain ⟨hmem, hbound⟩ := locOp_schatten_Mp hp_top (ModPhase.mono Fact.out ς) g g
  rw [locOp_mono (Fact.out : (1 : ℝ≥0∞) ≤ p) ς g g] at hmem hbound
  refine ⟨hmem, ?_⟩
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (2 / p.toReal) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hmono : ‖ModPhase.mono (Fact.out : (1 : ℝ≥0∞) ≤ p) ς‖ ≤ ‖ς‖ :=
    ModPhase.norm_mono_le Fact.out ς
  calc ((TauCeti.OperatorIdealFamily.schatten ℂ p.toReal hp1).gauge (locOp ς g g)).toReal
      ≤ ‖ModPhase.mono (Fact.out : (1 : ℝ≥0∞) ≤ p) ς‖ * ‖g‖ * ‖g‖ := hbound
    _ ≤ ‖ς‖ * ‖g‖ * ‖g‖ := by gcongr
    _ = 1 * (‖ς‖ * ‖g‖ ^ 2) := by ring
    _ ≤ (2 : ℝ) ^ (2 / p.toReal) * (‖ς‖ * ‖g‖ ^ 2) := by gcongr
    _ = (2 : ℝ) ^ (2 / p.toReal) * ‖ς‖ * ‖g‖ ^ 2 := by ring

/-- **Theorem 4.8** (`main.tex:458-464`, endpoint $p = \infty$): for
$\varsigma \in M^1(\mathbb{Z}^n \times \mathbb{T}^n)$ and $g \in M^1(\mathbb{Z}^n)$,
$\mathfrak{L}^{g,g}_\varsigma$ is compact ($S_\infty$) with
$\Vert \mathfrak{L}^{g,g}_\varsigma \Vert_{\mathcal{B}(\ell^2)} \le
\Vert \varsigma \Vert_{M^1} \Vert g \Vert_{M^1}^2$. -/
theorem thm4_8_locOp_schatten_top {n : ℕ} (ς : ModPhase n 1) (g : ModSpace n 1) :
    IsCompactOperator (locOp ς g g) ∧ ‖locOp ς g g‖ ≤ ‖ς‖ * ‖g‖ ^ 2 :=
  ⟨thm4_5_isCompactOperator (by simp : (1 : ℝ≥0∞) ≠ ∞) ς g g,
    (prop4_2_locOp_M1 ς g g).trans_eq (by ring)⟩

/-- **Theorem 4.8** (`main.tex:458-464`, unified over $1 \le p \le \infty$): for
$\varsigma \in M^1(\mathbb{Z}^n \times \mathbb{T}^n)$ and $g \in M^1(\mathbb{Z}^n)$,
$\mathfrak{L}^{g,g}_\varsigma \in S_p$ with $\Vert \mathfrak{L}^{g,g}_\varsigma \Vert_{S_p} \le
2^{2/p} \Vert \varsigma \Vert_{M^1} \Vert g \Vert_{M^1}^2$ for every $1 \le p < \infty$, and
$\mathfrak{L}^{g,g}_\varsigma$ is compact with operator norm $\le
\Vert \varsigma \Vert_{M^1} \Vert g \Vert_{M^1}^2$ at $p = \infty$. -/
theorem thm4_8_locOp_schatten {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ς : ModPhase n 1) (g : ModSpace n 1) :
    (p = ∞ → IsCompactOperator (locOp ς g g) ∧ ‖locOp ς g g‖ ≤ ‖ς‖ * ‖g‖ ^ 2) ∧
      (∀ (hp_top : p ≠ ∞),
        let hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)
        TauCeti.IsSchatten p.toReal hp1 (locOp ς g g) ∧
          ((TauCeti.OperatorIdealFamily.schatten ℂ p.toReal hp1).gauge (locOp ς g g)).toReal ≤
            (2 : ℝ) ^ (2 / p.toReal) * ‖ς‖ * ‖g‖ ^ 2) :=
  ⟨fun _ ↦ thm4_8_locOp_schatten_top ς g, fun hp_top ↦ thm4_8_locOp_schatten_finite hp_top ς g⟩

end Papers.arxiv_2202_10791

end
