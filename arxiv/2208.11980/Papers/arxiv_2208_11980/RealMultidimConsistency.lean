module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucia Falconi, Augusto Ferrante, Mattia
   Zorzi, "Mean-square consistency of the $f$-truncated $\text{M}^2$-periodogram",
   arXiv:2208.11980, https://arxiv.org/abs/2208.11980. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11980.RealFiniteEnergy

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration

/-!
# Real Multidimensional Mean-Square Consistency and $L^2(\mathbb{T}^d)$ Extension

Formalizes Section 3 (`\label{sec:multidim}`, lines 499--667) of Lucia Falconi, Augusto
Ferrante, and Mattia Zorzi, *Mean-square consistency of the $f$-truncated
$\mathrm{M}^2$-periodogram* (`arXiv:2208.11980`):

- Sample autocovariance expectations (`lines 525, 631`):
  `Papers.«arxiv-2208.11980».integral_realUnbiasedSampleCov` and
  `Papers.«arxiv-2208.11980».integral_realBiasedSampleCov`.
- Fourth-moment real Isserlis--Wick variance bounds (`\eqref{eq:rhat_square}`,
  `\eqref{eq:cov_error}`, `\eqref{eq:cov_error_bias}`, lines 527--573, 632--642):
  `Papers.«arxiv-2208.11980».integral_norm_sq_realUnbiasedSampleCov_le`,
  `Papers.«arxiv-2208.11980».integral_norm_sq_sub_realUnbiasedSampleCov_real_le`,
  `Papers.«arxiv-2208.11980».integral_norm_sq_sub_realUnbiasedSampleCov_le`, and
  `Papers.«arxiv-2208.11980».integral_norm_sq_sub_realBiasedSampleCov_le`.
- Uniform mean-square consistency over $\mathbb{T}^d$ (Theorems 2 & 3, `\label{th:cons_unbias}`,
  `\label{th:cons_bias}`, lines 499--505, 620--622):
  `Papers.«arxiv-2208.11980».th_cons_unbias` and `Papers.«arxiv-2208.11980».th_cons_bias`.
- Finite-energy $L^2(\mathbb{T}^d)$ spectral consistency (Remark 4, `\eqref{eq:l2sys}`,
  lines 595--612): `Papers.«arxiv-2208.11980».parseval_torusCube_finset`,
  `Papers.«arxiv-2208.11980».parseval_torusCube_matrix`,
  `Papers.«arxiv-2208.11980».IsFiniteEnergy.tendsto_cofinite_realCovLag`,
  `Papers.«arxiv-2208.11980».tendsto_realSpectrumL2_box`,
  `Papers.«arxiv-2208.11980».remark3_l2_consistency_of_lag_bound`, and
  `Papers.«arxiv-2208.11980».remark3_l2_consistency`.

## Source correspondence

- `consistency.tex` (`arXiv:2208.11980`):
  - Theorem 2 (`\label{th:cons_unbias}`, lines 499--505) and proof (`lines 507--593`):
    `integral_realUnbiasedSampleCov`, `integral_norm_sq_realUnbiasedSampleCov_le`,
    `integral_norm_sq_sub_realUnbiasedSampleCov_real_le`,
    `integral_norm_sq_sub_realUnbiasedSampleCov_le`, `th_cons_unbias`.
  - Remark 4 (`\eqref{eq:l2sys}`, lines 595--612): `parseval_torusCube_finset`,
    `parseval_torusCube_matrix`, `IsFiniteEnergy.tendsto_cofinite_realCovLag`,
    `tendsto_realSpectrumL2_box`, `remark3_l2_consistency_of_lag_bound`, `remark3_l2_consistency`
    (the Lean identifiers retain the `remark3_` prefix while corresponding to compiled Remark 4).
  - Theorem 3 (`\label{th:cons_bias}`, lines 620--622) and proof (`lines 624--667`):
    `integral_realBiasedSampleCov`, `integral_norm_sq_sub_realBiasedSampleCov_le`,
    `th_cons_bias`.
-/

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate ENNReal Matrix Matrix.Norms.Frobenius NNReal Topology

namespace Papers.arxiv_2208_11980

public section

/-! ### 2. Sample Autocovariance Expectations, Wick Variance Bounds, and Theorems 2 & 3 -/

section SampleCovBounds
variable {d m p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
private lemma memLp_mul_two {f g : Ω → ℝ} (hf : MemLp f 4 P) (hg : MemLp g 4 P) :
    MemLp (fun ω ↦ f ω * g ω) 2 P := by
  have : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  exact hf.fun_mul hg

private lemma integrable_mul_four {f₁ f₂ f₃ f₄ : Ω → ℝ}
    (h₁ : MemLp f₁ 4 P) (h₂ : MemLp f₂ 4 P) (h₃ : MemLp f₃ 4 P) (h₄ : MemLp f₄ 4 P) :
    Integrable (fun ω ↦ f₁ ω * f₂ ω * f₃ ω * f₄ ω) P := by
  have : ENNReal.HolderTriple 2 2 1 := .of_toReal (by norm_num [Real.holderTriple_iff])
  have hall : MemLp (fun ω ↦ f₁ ω * f₂ ω * f₃ ω * f₄ ω) 1 P :=
    ((memLp_mul_two h₁ h₂).fun_mul (r := 1) (memLp_mul_two h₃ h₄)).ae_eq
      (ae_of_all P fun _ ↦ by ring)
  exact hall.integrable le_rfl

private lemma exists_lambdaBox_superset {d : ℕ} (s : Finset (Fin d → ℤ)) :
    ∃ K : ℕ, s ⊆ lambdaBox d K := by
  refine ⟨s.sup fun σ : Fin d → ℤ ↦ Finset.univ.sup fun j : Fin d ↦ (σ j).natAbs,
    fun σ hσ ↦ ?_⟩
  rw [mem_lambdaBox_iff_natAbs]; intro j
  exact (Finset.le_sup (f := fun i : Fin d ↦ (σ i).natAbs) (Finset.mem_univ j)).trans
    (Finset.le_sup (f := fun τ : Fin d → ℤ ↦ Finset.univ.sup fun i : Fin d ↦ (τ i).natAbs) hσ)

private noncomputable def matrixEntryCLMReal {m : ℕ} (q z : Fin m) :
    Matrix (Fin m) (Fin m) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A q z, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun A ↦ by
      change |A q z| ≤ 1 * ‖A‖
      rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm A q z

omit [IsProbabilityMeasure P] in
private lemma integral_matrix_entry_of_entries_real
    (A : Ω → Matrix (Fin m) (Fin m) ℝ) (hA : ∀ q z, Integrable (fun ω ↦ A ω q z) P)
    (q z : Fin m) :
    (∫ ω, A ω ∂P) q z = ∫ ω, A ω q z ∂P := by
  have hint : @Integrable (Matrix (Fin m) (Fin m) ℝ)
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace
      SeminormedAddGroup.toESeminormedAddMonoid.toContinuousENorm Ω _ A P := by
    have hdecomp : A = fun ω ↦
        ∑ r : Fin m, ∑ c : Fin m, A ω r c • Matrix.single r c (1 : ℝ) := by
      ext ω r c; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
    rw [hdecomp]
    exact integrable_finsetSum Finset.univ fun r _ ↦ integrable_finsetSum Finset.univ fun c _ ↦
      (hA r c).smul_const (Matrix.single r c (1 : ℝ))
  exact ((matrixEntryCLMReal q z).integral_comp_comm hint).symm

private lemma frobenius_norm_sq_real {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    ‖A‖ ^ 2 = ∑ q : Fin m, ∑ z : Fin m, (A q z) ^ 2 := by
  rw [frobenius_norm_sq_eq_trace_mul_transpose]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, sq]

private lemma frobenius_norm_le_sum_abs_real {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    ‖A‖ ≤ ∑ q : Fin m, ∑ z : Fin m, |A q z| := by
  refine (sq_le_sq₀ (norm_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp ?_
  rw [frobenius_norm_sq_real]
  have h1 (q : Fin m) : ∑ z : Fin m, (A q z) ^ 2 ≤ (∑ z : Fin m, |A q z|) ^ 2 := by
    simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      (f := fun z ↦ |A q z|) fun _ _ ↦ abs_nonneg _
  calc ∑ q : Fin m, ∑ z : Fin m, (A q z) ^ 2
      ≤ ∑ q : Fin m, (∑ z : Fin m, |A q z|) ^ 2 := Finset.sum_le_sum fun q _ ↦ h1 q
    _ ≤ (∑ q : Fin m, ∑ z : Fin m, |A q z|) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

omit [IsProbabilityMeasure P] in
private lemma memLp_norm_matrix_real_of_entries
    (A : Ω → Matrix (Fin m) (Fin m) ℝ) (hA : ∀ q z, MemLp (fun ω ↦ A ω q z) 2 P) :
    MemLp (fun ω ↦ ‖A ω‖) 2 P := by
  have hnorm_eq : (fun ω ↦ ‖A ω‖) =
      fun ω ↦ Real.sqrt (∑ q : Fin m, ∑ z : Fin m, (A ω q z) ^ 2) :=
    funext fun ω ↦ by rw [← frobenius_norm_sq_real, Real.sqrt_sq (norm_nonneg _)]
  have hmeas : AEStronglyMeasurable (fun ω ↦ ‖A ω‖) P := by
    rw [hnorm_eq]
    exact Real.continuous_sqrt.comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun q _ ↦
        Finset.aestronglyMeasurable_fun_sum Finset.univ fun z _ ↦
          (hA q z).aestronglyMeasurable.pow 2)
  have hsum : MemLp (fun ω ↦ ∑ q : Fin m, ∑ z : Fin m, |A ω q z|) 2 P :=
    memLp_finsetSum Finset.univ fun q _ ↦ memLp_finsetSum Finset.univ fun z _ ↦ (hA q z).norm
  refine hsum.mono' hmeas (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]; exact frobenius_norm_le_sum_abs_real (A ω)

omit [IsProbabilityMeasure P] in
private lemma memLp_realUnbiasedSampleCov_entry_of_memLp4
    {y : (Fin d → ℤ) → Ω → Fin m → ℝ} (hy : ∀ t q, MemLp (fun ω ↦ y t ω q) 4 P)
    (N : ℕ) (k : Fin d → ℤ) (q z : Fin m) :
    MemLp (fun ω ↦ realUnbiasedSampleCov y N k ω q z) 2 P := by
  simp_rw [realUnbiasedSampleCov_apply]
  exact (memLp_finsetSum (xiSet d N k) fun t _ ↦ memLp_mul_two (hy (t + k) q) (hy t z)).const_mul _

/-- Fourth-moment real Isserlis--Wick second-moment bound for the unbiased sample autocovariance
matrix of `realLinearFieldL2 P M e` under finite energy `M ∈ ℓ²` and `R_k ∈ ℓ²`. -/
theorem integral_norm_sq_realUnbiasedSampleCov_realLinearFieldL2_le
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ} (hM : IsFiniteEnergy M)
    (hR2 : Summable fun u : Fin d → ℤ ↦ ‖realCovLag M u‖ ^ 2)
    {e : (Fin d → ℤ) → Ω → Fin p → ℝ} (he : IsStdGaussianWhiteNoiseField P e) :
    ∃ C ≥ 0, ∀ N k, 0 < lagCount d N k →
      ∫ ω, ‖realUnbiasedSampleCov (realLinearFieldL2 P M e) N k ω‖ ^ 2 ∂P ≤
        ‖realCovLag M k‖ ^ 2 + C / (lagCount d N k : ℝ) := by
  refine ⟨2 * (m : ℝ) ^ 2 * ∑' u : Fin d → ℤ, ‖realCovLag M u‖ ^ 2,
    by positivity, fun N k hk ↦ ?_⟩
  have hNk_pos : (0 : ℝ) < (lagCount d N k : ℝ) := Nat.cast_pos.mpr hk
  have hNk_ne : (lagCount d N k : ℝ) ≠ 0 := hNk_pos.ne'
  let y := realLinearFieldL2 P M e
  have hy4 := realLinearFieldL2_memLp_four (P := P) he M
  have hint_entry (q z : Fin m) : Integrable (fun ω ↦ (realUnbiasedSampleCov y N k ω q z) ^ 2) P :=
    (memLp_realUnbiasedSampleCov_entry_of_memLp4 hy4 N k q z).integrable_sq
  have hint_quad (t₁ t₂ : Fin d → ℤ) (q z : Fin m) :
      Integrable (fun ω ↦ y (t₁ + k) ω q * y t₁ ω z * y (t₂ + k) ω q * y t₂ ω z) P :=
    integrable_mul_four (hy4 (t₁ + k) q) (hy4 t₁ z) (hy4 (t₂ + k) q) (hy4 t₂ z)
  have h_entry (q z : Fin m) :
      ∫ ω, (realUnbiasedSampleCov y N k ω q z) ^ 2 ∂P ≤
        (realCovLag M k q z) ^ 2 +
          (2 * ∑' u : Fin d → ℤ, ‖realCovLag M u‖ ^ 2) / (lagCount d N k : ℝ) := by
    have hpt (ω : Ω) : (realUnbiasedSampleCov y N k ω q z) ^ 2 =
        ((lagCount d N k : ℝ)⁻¹ * (lagCount d N k : ℝ)⁻¹) *
          ∑ t₁ ∈ xiSet d N k, ∑ t₂ ∈ xiSet d N k,
            y (t₁ + k) ω q * y t₁ ω z * y (t₂ + k) ω q * y t₂ ω z := by
      simp only [realUnbiasedSampleCov_apply, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hpt]
    rw [integral_const_mul, integral_finsetSum (xiSet d N k) fun t₁ _ ↦
      integrable_finsetSum (xiSet d N k) fun t₂ _ ↦ hint_quad t₁ t₂ q z]
    have hsum_quad :
        (∑ t₁ ∈ xiSet d N k, ∑ t₂ ∈ xiSet d N k,
          ∫ ω, realLinearFieldL2 P M e (t₁ + k) ω q * realLinearFieldL2 P M e t₁ ω z *
            realLinearFieldL2 P M e (t₂ + k) ω q * realLinearFieldL2 P M e t₂ ω z ∂P) =
        ∑ t₁ ∈ xiSet d N k, ∑ t₂ ∈ xiSet d N k,
          (realCovLag M k q z * realCovLag M k q z +
            realCovLag M (t₂ - t₁) q q * realCovLag M (t₂ - t₁) z z +
            realCovLag M (t₂ - t₁ - k) z q * realCovLag M (t₂ - t₁ + k) q z) :=
      Finset.sum_congr rfl fun t₁ _ ↦ Finset.sum_congr rfl fun t₂ _ ↦
        integral_quad_realLinearFieldL2 hM he t₁ t₂ k q z
    simp_rw [integral_finsetSum (xiSet d N k) fun t₂ _ ↦ hint_quad _ t₂ q z]
    dsimp only [y]
    rw [hsum_quad]
    simp only [Finset.sum_add_distrib]
    have hs1 : (∑ _t₁ ∈ xiSet d N k, ∑ _t₂ ∈ xiSet d N k,
        realCovLag M k q z * realCovLag M k q z) =
        ((lagCount d N k : ℝ) * (lagCount d N k : ℝ)) * (realCovLag M k q z) ^ 2 := by
      simp only [Finset.sum_const, ← lagCount_def, nsmul_eq_mul, sq, mul_assoc]
    have hs2_t (t₁ : Fin d → ℤ) :
        (∑ t₂ ∈ xiSet d N k, realCovLag M (t₂ - t₁) q q * realCovLag M (t₂ - t₁) z z) ≤
          ∑' u : Fin d → ℤ, ‖realCovLag M u‖ ^ 2 := by
      have hterm (t₂ : Fin d → ℤ) :
          realCovLag M (t₂ - t₁) q q * realCovLag M (t₂ - t₁) z z ≤
            ‖realCovLag M (t₂ - t₁)‖ ^ 2 := by
        have h1 := Matrix.norm_apply_le_frobenius_norm (realCovLag M (t₂ - t₁)) q q
        have h2 := Matrix.norm_apply_le_frobenius_norm (realCovLag M (t₂ - t₁)) z z
        calc realCovLag M (t₂ - t₁) q q * realCovLag M (t₂ - t₁) z z
            ≤ |realCovLag M (t₂ - t₁) q q| * |realCovLag M (t₂ - t₁) z z| :=
              (le_abs_self _).trans_eq (abs_mul _ _)
          _ ≤ ‖realCovLag M (t₂ - t₁)‖ * ‖realCovLag M (t₂ - t₁)‖ :=
              mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
          _ = ‖realCovLag M (t₂ - t₁)‖ ^ 2 := (sq _).symm
      refine (Finset.sum_le_sum fun t₂ _ ↦ hterm t₂).trans ?_
      have hbij : ∑ t₂ ∈ xiSet d N k, ‖realCovLag M (t₂ - t₁)‖ ^ 2 =
          ∑ u ∈ (xiSet d N k).image (fun t₂ ↦ t₂ - t₁), ‖realCovLag M u‖ ^ 2 :=
        (Finset.sum_image (s := xiSet d N k) (f := fun u ↦ ‖realCovLag M u‖ ^ 2)
          (g := fun t₂ ↦ t₂ - t₁) fun _ _ _ _ h ↦ sub_left_inj.mp h).symm
      rw [hbij]; exact hR2.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
    have hs3_t (t₁ : Fin d → ℤ) :
        (∑ t₂ ∈ xiSet d N k,
          realCovLag M (t₂ - t₁ - k) z q * realCovLag M (t₂ - t₁ + k) q z) ≤
          ∑' u : Fin d → ℤ, ‖realCovLag M u‖ ^ 2 := by
      have hterm (t₂ : Fin d → ℤ) :
          realCovLag M (t₂ - t₁ - k) z q * realCovLag M (t₂ - t₁ + k) q z ≤
            (‖realCovLag M (t₂ - t₁ - k)‖ ^ 2 + ‖realCovLag M (t₂ - t₁ + k)‖ ^ 2) / 2 := by
        have h1 := Matrix.norm_apply_le_frobenius_norm (realCovLag M (t₂ - t₁ - k)) z q
        have h2 := Matrix.norm_apply_le_frobenius_norm (realCovLag M (t₂ - t₁ + k)) q z
        have hab : realCovLag M (t₂ - t₁ - k) z q * realCovLag M (t₂ - t₁ + k) q z ≤
            ‖realCovLag M (t₂ - t₁ - k)‖ * ‖realCovLag M (t₂ - t₁ + k)‖ :=
          ((le_abs_self _).trans_eq (abs_mul _ _)).trans
            (mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _))
        nlinarith [sq_nonneg (‖realCovLag M (t₂ - t₁ - k)‖ - ‖realCovLag M (t₂ - t₁ + k)‖)]
      refine (Finset.sum_le_sum fun t₂ _ ↦ hterm t₂).trans ?_
      rw [← Finset.sum_div, Finset.sum_add_distrib]
      have hb1 : ∑ t₂ ∈ xiSet d N k, ‖realCovLag M (t₂ - t₁ - k)‖ ^ 2 ≤
          ∑' u : Fin d → ℤ, ‖realCovLag M u‖ ^ 2 := by
        have hbij : ∑ t₂ ∈ xiSet d N k, ‖realCovLag M (t₂ - t₁ - k)‖ ^ 2 =
            ∑ u ∈ (xiSet d N k).image (fun t₂ ↦ t₂ - t₁ - k), ‖realCovLag M u‖ ^ 2 :=
          (Finset.sum_image (s := xiSet d N k) (f := fun u ↦ ‖realCovLag M u‖ ^ 2)
            (g := fun t₂ ↦ t₂ - t₁ - k)
            fun _ _ _ _ h ↦ sub_left_inj.mp (sub_left_inj.mp h)).symm
        rw [hbij]; exact hR2.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
      have hb2 : ∑ t₂ ∈ xiSet d N k, ‖realCovLag M (t₂ - t₁ + k)‖ ^ 2 ≤
          ∑' u : Fin d → ℤ, ‖realCovLag M u‖ ^ 2 := by
        have hbij : ∑ t₂ ∈ xiSet d N k, ‖realCovLag M (t₂ - t₁ + k)‖ ^ 2 =
            ∑ u ∈ (xiSet d N k).image (fun t₂ ↦ t₂ - t₁ + k), ‖realCovLag M u‖ ^ 2 :=
          (Finset.sum_image (s := xiSet d N k) (f := fun u ↦ ‖realCovLag M u‖ ^ 2)
            (g := fun t₂ ↦ t₂ - t₁ + k)
            fun _ _ _ _ h ↦ sub_left_inj.mp ((add_left_inj k).mp h)).symm
        rw [hbij]; exact hR2.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
      linarith
    rw [hs1]
    have hsum2 : (∑ t₁ ∈ xiSet d N k, ∑ t₂ ∈ xiSet d N k,
        realCovLag M (t₂ - t₁) q q * realCovLag M (t₂ - t₁) z z) ≤
        (lagCount d N k : ℝ) * ∑' u : Fin d → ℤ, ‖realCovLag M u‖ ^ 2 :=
      (Finset.sum_le_sum fun t₁ _ ↦ hs2_t t₁).trans_eq
        (by simp only [Finset.sum_const, ← lagCount_def, nsmul_eq_mul])
    have hsum3 : (∑ t₁ ∈ xiSet d N k, ∑ t₂ ∈ xiSet d N k,
        realCovLag M (t₂ - t₁ - k) z q * realCovLag M (t₂ - t₁ + k) q z) ≤
        (lagCount d N k : ℝ) * ∑' u : Fin d → ℤ, ‖realCovLag M u‖ ^ 2 :=
      (Finset.sum_le_sum fun t₁ _ ↦ hs3_t t₁).trans_eq
        (by simp only [Finset.sum_const, ← lagCount_def, nsmul_eq_mul])
    calc ((lagCount d N k : ℝ)⁻¹ * (lagCount d N k : ℝ)⁻¹) *
          (((lagCount d N k : ℝ) * (lagCount d N k : ℝ)) * (realCovLag M k q z) ^ 2 +
            (∑ t₁ ∈ xiSet d N k, ∑ t₂ ∈ xiSet d N k,
              realCovLag M (t₂ - t₁) q q * realCovLag M (t₂ - t₁) z z) +
            (∑ t₁ ∈ xiSet d N k, ∑ t₂ ∈ xiSet d N k,
              realCovLag M (t₂ - t₁ - k) z q * realCovLag M (t₂ - t₁ + k) q z))
        ≤ ((lagCount d N k : ℝ)⁻¹ * (lagCount d N k : ℝ)⁻¹) *
            (((lagCount d N k : ℝ) * (lagCount d N k : ℝ)) * (realCovLag M k q z) ^ 2 +
              (lagCount d N k : ℝ) * (∑' u : Fin d → ℤ, ‖realCovLag M u‖ ^ 2) +
              (lagCount d N k : ℝ) * (∑' u : Fin d → ℤ, ‖realCovLag M u‖ ^ 2)) := by
          gcongr
      _ = (realCovLag M k q z) ^ 2 +
            (2 * ∑' u : Fin d → ℤ, ‖realCovLag M u‖ ^ 2) / (lagCount d N k : ℝ) := by
          field_simp [hNk_ne]; ring
  conv_lhs => simp only [frobenius_norm_sq_real]
  rw [integral_finsetSum Finset.univ fun q _ ↦ integrable_finsetSum Finset.univ fun z _ ↦
    hint_entry q z]
  simp_rw [integral_finsetSum Finset.univ fun z _ ↦ hint_entry _ z]
  rw [frobenius_norm_sq_real (realCovLag M k)]
  calc ∑ q : Fin m, ∑ z : Fin m, ∫ ω, (realUnbiasedSampleCov y N k ω q z) ^ 2 ∂P
      ≤ ∑ q : Fin m, ∑ z : Fin m, ((realCovLag M k q z) ^ 2 +
          (2 * ∑' u : Fin d → ℤ, ‖realCovLag M u‖ ^ 2) / (lagCount d N k : ℝ)) :=
        Finset.sum_le_sum fun q _ ↦ Finset.sum_le_sum fun z _ ↦ h_entry q z
    _ = (∑ q : Fin m, ∑ z : Fin m, (realCovLag M k q z) ^ 2) +
          (2 * (m : ℝ) ^ 2 * ∑' u : Fin d → ℤ, ‖realCovLag M u‖ ^ 2) / (lagCount d N k : ℝ) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]; ring

/-- Unbiased lag variance bound for `realLinearFieldL2 P M e` under `IsFiniteEnergy M` and
`R_k ∈ ℓ²(ℤ^d)` (`\eqref{eq:cov_error}` in Remark 4). -/
theorem integral_norm_sq_sub_realUnbiasedSampleCov_realLinearFieldL2_le
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ} (hM : IsFiniteEnergy M)
    (hR2 : Summable fun u : Fin d → ℤ ↦ ‖realCovLag M u‖ ^ 2)
    {e : (Fin d → ℤ) → Ω → Fin p → ℝ} (he : IsStdGaussianWhiteNoiseField P e) :
    ∃ C ≥ 0, ∀ N k, 0 < lagCount d N k →
      ∫ ω, ‖realCovLag M k - realUnbiasedSampleCov (realLinearFieldL2 P M e) N k ω‖ ^ 2 ∂P ≤
        C / (lagCount d N k : ℝ) := by
  rcases integral_norm_sq_realUnbiasedSampleCov_realLinearFieldL2_le hM hR2 he with ⟨C, hC0, hC⟩
  refine ⟨C, hC0, fun N k hk ↦ ?_⟩
  let R := realCovLag M k
  let Rhat := realUnbiasedSampleCov (realLinearFieldL2 P M e) N k
  have hy4 := realLinearFieldL2_memLp_four (P := P) he M
  have hint_e (q z : Fin m) : Integrable (fun ω ↦ Rhat ω q z) P :=
    (memLp_realUnbiasedSampleCov_entry_of_memLp4 hy4 N k q z).integrable (by norm_num)
  have hint_sq (q z : Fin m) : Integrable (fun ω ↦ (Rhat ω q z) ^ 2) P :=
    (memLp_realUnbiasedSampleCov_entry_of_memLp4 hy4 N k q z).integrable_sq
  have hmean_e (q z : Fin m) : ∫ ω, Rhat ω q z ∂P = R q z := by
    simp_rw [Rhat, realUnbiasedSampleCov_apply]
    rw [integral_const_mul, integral_finsetSum (xiSet d N k) fun t _ ↦
      (memLp_mul_two (hy4 (t + k) q) (hy4 t z)).integrable (by norm_num)]
    have hterm (t : Fin d → ℤ) :
        ∫ ω, realLinearFieldL2 P M e (t + k) ω q * realLinearFieldL2 P M e t ω z ∂P = R q z := by
      simpa only [realProcessCov_apply, R] using
        congrFun (congrFun (realProcessCov_realLinearFieldL2 (P := P) hM he t k) q) z
    simp_rw [hterm]; rw [Finset.sum_const, ← lagCount_def, nsmul_eq_mul]
    field_simp [Nat.cast_ne_zero.mpr hk.ne']
  have hpt (ω : Ω) : ‖R - Rhat ω‖ ^ 2 =
      ‖R‖ ^ 2 - 2 * (∑ q : Fin m, ∑ z : Fin m, R q z * Rhat ω q z) + ‖Rhat ω‖ ^ 2 := by
    rw [frobenius_norm_sq_real (R - Rhat ω), frobenius_norm_sq_real R,
      frobenius_norm_sq_real (Rhat ω)]
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
    simp only [Matrix.sub_apply]; ring
  have hint_cross : Integrable (fun ω ↦ 2 * ∑ q : Fin m, ∑ z : Fin m, R q z * Rhat ω q z) P :=
    (integrable_finsetSum Finset.univ fun q _ ↦ integrable_finsetSum Finset.univ fun z _ ↦
      (hint_e q z).const_mul (R q z)).const_mul 2
  have hint_norm : Integrable (fun ω ↦ ‖Rhat ω‖ ^ 2) P := by
    simp_rw [frobenius_norm_sq_real (Rhat _)]
    exact integrable_finsetSum Finset.univ fun q _ ↦ integrable_finsetSum Finset.univ fun z _ ↦
      hint_sq q z
  have hcross_eq : ∫ ω, 2 * ∑ q : Fin m, ∑ z : Fin m, R q z * Rhat ω q z ∂P = 2 * ‖R‖ ^ 2 := by
    rw [integral_const_mul, integral_finsetSum Finset.univ fun q _ ↦
      integrable_finsetSum Finset.univ fun z _ ↦ (hint_e q z).const_mul (R q z)]
    simp_rw [integral_finsetSum Finset.univ fun z _ ↦ (hint_e _ z).const_mul (R _ z),
      integral_const_mul, hmean_e, ← sq]
    rw [frobenius_norm_sq_real R]
  rw [show (fun ω ↦ ‖R - Rhat ω‖ ^ 2) = fun ω ↦
      ‖R‖ ^ 2 - 2 * (∑ q : Fin m, ∑ z : Fin m, R q z * Rhat ω q z) + ‖Rhat ω‖ ^ 2 from funext hpt]
  rw [integral_add
      (f := fun ω ↦ ‖R‖ ^ 2 - 2 * ∑ q : Fin m, ∑ z : Fin m, R q z * Rhat ω q z)
      (g := fun ω ↦ ‖Rhat ω‖ ^ 2) ((integrable_const (‖R‖ ^ 2)).sub hint_cross) hint_norm,
    integral_sub
      (f := fun _ : Ω ↦ ‖R‖ ^ 2)
      (g := fun ω ↦ 2 * ∑ q : Fin m, ∑ z : Fin m, R q z * Rhat ω q z)
      (integrable_const (‖R‖ ^ 2)) hint_cross,
    integral_const, probReal_univ, one_smul, hcross_eq]
  linarith [hC N k hk]

private lemma realUnbiasedSampleCov_ae_eq_L2
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ} (hM : IsBIBOStable M)
    {e : (Fin d → ℤ) → Ω → Fin p → ℝ} (he : IsStdGaussianWhiteNoiseField P e)
    (N : ℕ) (k : Fin d → ℤ) :
    realUnbiasedSampleCov (realLinearField M e) N k =ᵐ[P]
      realUnbiasedSampleCov (realLinearFieldL2 P M e) N k := by
  have hall : ∀ᵐ ω ∂P, ∀ t q, realLinearField M e t ω q = realLinearFieldL2 P M e t ω q :=
    ae_all_iff.mpr fun t ↦ ae_all_iff.mpr fun q ↦
      ae_eq_realLinearField_realLinearFieldL2 hM he t q
  filter_upwards [hall] with ω hω
  ext q z; simp only [realUnbiasedSampleCov_apply, hω]

/-- Unbiasedness of `realUnbiasedSampleCov` for a real linear field (`line 525`). -/
theorem integral_realUnbiasedSampleCov
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ} (hM : IsBIBOStable M)
    {e : (Fin d → ℤ) → Ω → Fin p → ℝ} (he : IsStdGaussianWhiteNoiseField P e)
    {N : ℕ} {k : Fin d → ℤ} (hk : 0 < lagCount d N k) :
    ∫ ω, realUnbiasedSampleCov (realLinearField M e) N k ω ∂P = realCovLag M k := by
  have hy4 : ∀ t q, MemLp (fun ω ↦ realLinearField M e t ω q) 4 P :=
    fun t q ↦ realLinearField_memLp_four hM (by norm_num) he.isRealWhiteNoiseL4 t q
  ext q z
  rw [integral_matrix_entry_of_entries_real _ fun r c ↦
    (memLp_realUnbiasedSampleCov_entry_of_memLp4 hy4 N k r c).integrable (by norm_num)]
  simp_rw [realUnbiasedSampleCov_apply]
  rw [integral_const_mul, integral_finsetSum (xiSet d N k) fun t _ ↦
    (memLp_mul_two (hy4 (t + k) q) (hy4 t z)).integrable (by norm_num)]
  have hterm (t : Fin d → ℤ) :
      ∫ ω, realLinearField M e (t + k) ω q * realLinearField M e t ω z ∂P = realCovLag M k q z := by
    simpa only [realProcessCov_apply] using
      congrFun (congrFun (realProcessCov_realLinearField hM (by norm_num)
        he.isRealWhiteNoiseL4 t k) q) z
  simp_rw [hterm]; rw [Finset.sum_const, ← lagCount_def, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr hk.ne']

/-- Exact finite-sample expectation of `realBiasedSampleCov` (`line 631`):
`𝔼[Rhat^{biased}_{N,k}] = (lagCount d N k / N ^ d) • R_k`. -/
theorem integral_realBiasedSampleCov
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ} (hM : IsBIBOStable M)
    {e : (Fin d → ℤ) → Ω → Fin p → ℝ} (he : IsStdGaussianWhiteNoiseField P e)
    {N : ℕ} (_hN : 0 < N) (k : Fin d → ℤ) :
    ∫ ω, realBiasedSampleCov (realLinearField M e) N k ω ∂P =
      ((lagCount d N k : ℝ) / (N : ℝ) ^ d) • realCovLag M k := by
  by_cases hk : 0 < lagCount d N k
  · simp_rw [realBiasedSampleCov_eq_smul_unbiased (realLinearField M e) hk]
    rw [integral_smul, integral_realUnbiasedSampleCov hM he hk]
  · have hk0 : lagCount d N k = 0 := Nat.eq_zero_of_not_pos hk
    have hxi : xiSet d N k = ∅ := Finset.card_eq_zero.mp (by rw [← lagCount_def, hk0])
    simp [realBiasedSampleCov_def, hxi, hk0]

/-- Fourth-moment real Isserlis--Wick second-moment bound for the real unbiased sample
autocovariance matrix (`\eqref{eq:rhat_square}`):
`𝔼‖Rhat_{N,k}‖² ≤ ‖R_k‖² + C / lagCount d N k`. -/
theorem integral_norm_sq_realUnbiasedSampleCov_le
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ} (hM : IsBIBOStable M)
    {e : (Fin d → ℤ) → Ω → Fin p → ℝ} (he : IsStdGaussianWhiteNoiseField P e) :
    ∃ C ≥ 0, ∀ N k, 0 < lagCount d N k →
      ∫ ω, ‖realUnbiasedSampleCov (realLinearField M e) N k ω‖ ^ 2 ∂P ≤
        ‖realCovLag M k‖ ^ 2 + C / (lagCount d N k : ℝ) := by
  rcases integral_norm_sq_realUnbiasedSampleCov_realLinearFieldL2_le
    hM.isFiniteEnergy hM.summable_realCovLag_sq he with ⟨C, hC0, hC⟩
  refine ⟨C, hC0, fun N k hk ↦ ?_⟩
  have hae : (fun ω ↦ ‖realUnbiasedSampleCov (realLinearField M e) N k ω‖ ^ 2) =ᵐ[P]
      fun ω ↦ ‖realUnbiasedSampleCov (realLinearFieldL2 P M e) N k ω‖ ^ 2 :=
    (realUnbiasedSampleCov_ae_eq_L2 hM he N k).mono fun ω hω ↦ by dsimp only; rw [hω]
  rw [integral_congr_ae hae]; exact hC N k hk

/-- Mean-square error bound for the real unbiased sample autocovariance matrix
(`\eqref{eq:cov_error}`, real matrix norm). -/
theorem integral_norm_sq_sub_realUnbiasedSampleCov_real_le
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ} (hM : IsBIBOStable M)
    {e : (Fin d → ℤ) → Ω → Fin p → ℝ} (he : IsStdGaussianWhiteNoiseField P e) :
    ∃ C ≥ 0, ∀ N k, 0 < lagCount d N k →
      ∫ ω, ‖realCovLag M k - realUnbiasedSampleCov (realLinearField M e) N k ω‖ ^ 2 ∂P ≤
        C / (lagCount d N k : ℝ) := by
  rcases integral_norm_sq_sub_realUnbiasedSampleCov_realLinearFieldL2_le
    hM.isFiniteEnergy hM.summable_realCovLag_sq he with ⟨C, hC0, hC⟩
  refine ⟨C, hC0, fun N k hk ↦ ?_⟩
  have hae :
      (fun ω ↦ ‖realCovLag M k - realUnbiasedSampleCov (realLinearField M e) N k ω‖ ^ 2) =ᵐ[P]
      fun ω ↦ ‖realCovLag M k - realUnbiasedSampleCov (realLinearFieldL2 P M e) N k ω‖ ^ 2 :=
    (realUnbiasedSampleCov_ae_eq_L2 hM he N k).mono fun ω hω ↦ by dsimp only; rw [hω]
  rw [integral_congr_ae hae]; exact hC N k hk

/-- Mean-square error bound for the complex-embedded real unbiased sample autocovariance matrix
(`\eqref{eq:cov_error}`). -/
theorem integral_norm_sq_sub_realUnbiasedSampleCov_le
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ} (hM : IsBIBOStable M)
    {e : (Fin d → ℤ) → Ω → Fin p → ℝ} (he : IsStdGaussianWhiteNoiseField P e) :
    ∃ C ≥ 0, ∀ N k, 0 < lagCount d N k →
      ∫ ω, ‖(realCovLag M k).map Complex.ofReal -
        (realUnbiasedSampleCov (realLinearField M e) N k ω).map Complex.ofReal‖ ^ 2 ∂P ≤
        C / (lagCount d N k : ℝ) := by
  rcases integral_norm_sq_sub_realUnbiasedSampleCov_real_le hM he with ⟨C, hC0, hC⟩
  refine ⟨C, hC0, fun N k hk ↦ ?_⟩
  have hnorm (ω : Ω) : ‖(realCovLag M k).map Complex.ofReal -
      (realUnbiasedSampleCov (realLinearField M e) N k ω).map Complex.ofReal‖ =
      ‖realCovLag M k - realUnbiasedSampleCov (realLinearField M e) N k ω‖ := by
    rw [← Matrix.map_sub Complex.ofReal Complex.ofReal_sub, frobenius_norm_map_ofReal]
  simp_rw [hnorm]; exact hC N k hk

/-- Mean-square error bound for the complex-embedded real biased sample autocovariance matrix
(`\eqref{eq:cov_error_bias}`). -/
theorem integral_norm_sq_sub_realBiasedSampleCov_le
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ} (hM : IsBIBOStable M)
    {e : (Fin d → ℤ) → Ω → Fin p → ℝ} (he : IsStdGaussianWhiteNoiseField P e) :
    ∃ C ≥ 0, ∀ N k {n : ℕ}, 0 < N → k ∈ lambdaBox d n → n ≤ N →
      ∫ ω, ‖(realCovLag M k).map Complex.ofReal -
        (realBiasedSampleCov (realLinearField M e) N k ω).map Complex.ofReal‖ ^ 2 ∂P ≤
        (1 - (lagCount d N k : ℝ) / (N : ℝ) ^ d) ^ 2 *
          ‖(realCovLag M k).map Complex.ofReal‖ ^ 2 + C / (N : ℝ) ^ d := by
  rcases integral_norm_sq_sub_realUnbiasedSampleCov_real_le hM he with ⟨C, hC0, hC⟩
  refine ⟨C, hC0, fun N k {n} _hN _ _ ↦ ?_⟩
  have hnorm_mat (A B : Matrix (Fin m) (Fin m) ℝ) :
      ‖A.map Complex.ofReal - B.map Complex.ofReal‖ = ‖A - B‖ := by
    rw [← Matrix.map_sub Complex.ofReal Complex.ofReal_sub, frobenius_norm_map_ofReal]
  simp_rw [hnorm_mat, frobenius_norm_map_ofReal]
  let R := realCovLag M k
  by_cases hk : 0 < lagCount d N k
  · let α : ℝ := (lagCount d N k : ℝ) / (N : ℝ) ^ d
    have hα0 : 0 ≤ α := by positivity
    have hα1 : α ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast lagCount_le_pow d N k) (by positivity)
    let RhatU := realUnbiasedSampleCov (realLinearField M e) N k
    have hsplit (ω : Ω) : R - realBiasedSampleCov (realLinearField M e) N k ω =
        (1 - α) • R + α • (R - RhatU ω) := by
      rw [realBiasedSampleCov_eq_smul_unbiased (realLinearField M e) hk]
      dsimp [α, RhatU]; rw [sub_smul, one_smul, smul_sub]; abel
    have hpt (ω : Ω) : ‖R - realBiasedSampleCov (realLinearField M e) N k ω‖ ^ 2 =
        (1 - α) ^ 2 * ‖R‖ ^ 2 +
        2 * ((1 - α) * α * ∑ q : Fin m, ∑ z : Fin m, R q z * (R q z - RhatU ω q z)) +
        α ^ 2 * ‖R - RhatU ω‖ ^ 2 := by
      rw [hsplit ω, frobenius_norm_sq_real ((1 - α) • R + α • (R - RhatU ω)),
        frobenius_norm_sq_real R, frobenius_norm_sq_real (R - RhatU ω)]
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
    have hy4 := fun t q ↦ realLinearField_memLp_four hM (by norm_num) he.isRealWhiteNoiseL4 t q
    have hint_U (q z : Fin m) : Integrable (fun ω ↦ RhatU ω q z) P :=
      (memLp_realUnbiasedSampleCov_entry_of_memLp4 hy4 N k q z).integrable (by norm_num)
    have hmean_U (q z : Fin m) : ∫ ω, RhatU ω q z ∂P = R q z := by
      rw [← integral_matrix_entry_of_entries_real RhatU hint_U]
      exact congrFun (congrFun (integral_realUnbiasedSampleCov hM he hk) q) z
    have hint_term (q z : Fin m) : Integrable (fun ω ↦ R q z * (R q z - RhatU ω q z)) P :=
      ((integrable_const (R q z)).sub (hint_U q z)).const_mul (R q z)
    have hint_cross : Integrable
        (fun ω ↦ 2 * ((1 - α) * α * ∑ q : Fin m, ∑ z : Fin m, R q z * (R q z - RhatU ω q z))) P :=
      ((integrable_finsetSum Finset.univ fun q _ ↦ integrable_finsetSum Finset.univ fun z _ ↦
        hint_term q z).const_mul _).const_mul 2
    have hcross : ∫ ω,
        2 * ((1 - α) * α * ∑ q : Fin m, ∑ z : Fin m, R q z * (R q z - RhatU ω q z)) ∂P = 0 := by
      rw [integral_const_mul, integral_const_mul, integral_finsetSum Finset.univ fun q _ ↦
        integrable_finsetSum Finset.univ fun z _ ↦ hint_term q z]
      have hz (q : Fin m) : ∫ ω, (∑ z : Fin m, R q z * (R q z - RhatU ω q z)) ∂P = 0 := by
        rw [integral_finsetSum Finset.univ fun z _ ↦ hint_term q z]
        refine Finset.sum_eq_zero fun z _ ↦ ?_
        rw [integral_const_mul, integral_sub (integrable_const _) (hint_U q z),
          integral_const, probReal_univ, one_smul, hmean_U q z, sub_self, mul_zero]
      simp [hz]
    have hint_norm : Integrable (fun ω ↦ α ^ 2 * ‖R - RhatU ω‖ ^ 2) P := by
      simp_rw [frobenius_norm_sq_real (R - RhatU _)]
      exact (integrable_finsetSum Finset.univ fun q _ ↦ integrable_finsetSum Finset.univ fun z _ ↦
        ((memLp_const (R q z)).sub
          (memLp_realUnbiasedSampleCov_entry_of_memLp4 hy4 N k q z)).integrable_sq).const_mul _
    rw [show (fun ω ↦ ‖R - realBiasedSampleCov (realLinearField M e) N k ω‖ ^ 2) = fun ω ↦
        (1 - α) ^ 2 * ‖R‖ ^ 2 +
        2 * ((1 - α) * α * ∑ q : Fin m, ∑ z : Fin m, R q z * (R q z - RhatU ω q z)) +
        α ^ 2 * ‖R - RhatU ω‖ ^ 2 from funext hpt]
    rw [integral_add
        (f := fun ω ↦ (1 - α) ^ 2 * ‖R‖ ^ 2 +
          2 * ((1 - α) * α * ∑ q : Fin m, ∑ z : Fin m, R q z * (R q z - RhatU ω q z)))
        (g := fun ω ↦ α ^ 2 * ‖R - RhatU ω‖ ^ 2)
        ((integrable_const ((1 - α) ^ 2 * ‖R‖ ^ 2)).add hint_cross) hint_norm,
      integral_add
        (f := fun _ : Ω ↦ (1 - α) ^ 2 * ‖R‖ ^ 2)
        (g := fun ω ↦ 2 * ((1 - α) * α * ∑ q : Fin m, ∑ z : Fin m, R q z * (R q z - RhatU ω q z)))
        (integrable_const ((1 - α) ^ 2 * ‖R‖ ^ 2)) hint_cross,
      integral_const, probReal_univ, one_smul, hcross, add_zero, integral_const_mul]
    have hvar : α ^ 2 * ∫ ω, ‖R - RhatU ω‖ ^ 2 ∂P ≤ C / (N : ℝ) ^ d := by
      have h1 : α ^ 2 * ∫ ω, ‖R - RhatU ω‖ ^ 2 ∂P ≤ α ^ 2 * (C / (lagCount d N k : ℝ)) :=
        mul_le_mul_of_nonneg_left (hC N k hk) (sq_nonneg α)
      have h2 : α ^ 2 * (C / (lagCount d N k : ℝ)) ≤ α * (C / (lagCount d N k : ℝ)) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      have h3 : α * (C / (lagCount d N k : ℝ)) = C / (N : ℝ) ^ d := by
        dsimp [α]; field_simp [Nat.cast_ne_zero.mpr hk.ne']
      exact h1.trans (h2.trans_eq h3)
    linarith
  · have hk0 : lagCount d N k = 0 := Nat.eq_zero_of_not_pos hk
    have hxi : xiSet d N k = ∅ := Finset.card_eq_zero.mp (by rw [← lagCount_def, hk0])
    have hzero (ω : Ω) : realBiasedSampleCov (realLinearField M e) N k ω = 0 := by
      simp [realBiasedSampleCov_def, hxi]
    have hpt0 (ω : Ω) : ‖R - realBiasedSampleCov (realLinearField M e) N k ω‖ ^ 2 = ‖R‖ ^ 2 := by
      rw [hzero ω, sub_zero]
    rw [show (fun ω ↦ ‖R - realBiasedSampleCov (realLinearField M e) N k ω‖ ^ 2) =
        fun _ ↦ ‖R‖ ^ 2 from funext hpt0]
    rw [integral_const, probReal_univ, one_smul, hk0, Nat.cast_zero, zero_div, sub_zero, one_pow,
      one_mul]
    exact le_add_of_nonneg_right (by positivity)

lemma memLp_norm_sub_realSampleCov
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ} (hM : IsBIBOStable M)
    {e : (Fin d → ℤ) → Ω → Fin p → ℝ} (he : IsStdGaussianWhiteNoiseField P e)
    (N : ℕ) (k : Fin d → ℤ) (c : ℝ) :
    MemLp (fun ω ↦ ‖(realCovLag M k).map Complex.ofReal -
      (c • ∑ t ∈ xiSet d N k,
        Matrix.of fun q z ↦ realLinearField M e (t + k) ω q *
          realLinearField M e t ω z).map Complex.ofReal‖) 2 P := by
  have hnorm (ω : Ω) : ‖(realCovLag M k).map Complex.ofReal -
      (c • ∑ t ∈ xiSet d N k,
        Matrix.of fun q z ↦ realLinearField M e (t + k) ω q *
          realLinearField M e t ω z).map Complex.ofReal‖ =
      ‖realCovLag M k - c • ∑ t ∈ xiSet d N k,
        Matrix.of fun q z ↦ realLinearField M e (t + k) ω q *
          realLinearField M e t ω z‖ := by
    rw [← Matrix.map_sub Complex.ofReal Complex.ofReal_sub, frobenius_norm_map_ofReal]
  simp_rw [hnorm]
  have hy4 := fun t q ↦ realLinearField_memLp_four hM (by norm_num) he.isRealWhiteNoiseL4 t q
  exact memLp_norm_matrix_real_of_entries _ fun q z ↦
    (memLp_const (realCovLag M k q z)).sub (by
      simp_rw [Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
      exact (memLp_finsetSum (xiSet d N k) fun t _ ↦
        memLp_mul_two (hy4 (t + k) q) (hy4 t z)).const_mul _)

/-- Theorem 2 (`\label{th:cons_unbias}`, lines 499--505 of `arXiv:2208.11980`): for a
`d`-dimensional (`0 < d`) real linear random field driven by standard real Gaussian white noise
with BIBO-stable impulse response `M` and an admissible truncation sequence `f`, the unbiased
$f$-truncated $\mathrm{M}^2$-periodogram converges in mean square to `realSpectrum M θ` uniformly
over `θ ∈ torusCube d`. -/
theorem th_cons_unbias (hd : 0 < d)
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ} (hM : IsBIBOStable M)
    {e : (Fin d → ℤ) → Ω → Fin p → ℝ} (he : IsStdGaussianWhiteNoiseField P e)
    {f : ℕ → ℕ} (hf : IsAdmissibleTruncation f) :
    TendstoUniformlyOn
      (fun N θ ↦ ∫ ω, ‖realSpectrum M θ -
        realUnbiasedPeriodogram (realLinearField M e) (f N) N θ ω‖ ^ 2 ∂P)
      0 atTop (torusCube d) := by
  have hR : Summable fun k : Fin d → ℤ ↦ ‖(realCovLag M k).map Complex.ofReal‖ := by
    simpa only [frobenius_norm_map_ofReal] using hM.summable_realCovLag
  simp_rw [realSpectrum_def, realUnbiasedPeriodogram_def]
  exact tendsto_unbiased_mse_of_lag_bound hd hf hR
    (fun N k _ ↦ by simpa [realUnbiasedSampleCov_def] using
      memLp_norm_sub_realSampleCov hM he N k ((lagCount d N k : ℝ)⁻¹))
    (let ⟨C, hC0, hC⟩ := integral_norm_sq_sub_realUnbiasedSampleCov_le hM he
     ⟨C, hC0, fun N k hk hlt ↦ hC N k (lagCount_pos hk hlt)⟩)

/-- Theorem 3 (`\label{th:cons_bias}`, lines 620--622 of `arXiv:2208.11980`): for a
`d`-dimensional (`0 < d`) real linear random field driven by standard real Gaussian white noise
with BIBO-stable impulse response `M` and an admissible truncation sequence `f`, the biased
$f$-truncated $\mathrm{M}^2$-periodogram converges in mean square to `realSpectrum M θ` uniformly
over `θ ∈ torusCube d`. -/
theorem th_cons_bias (hd : 0 < d)
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ} (hM : IsBIBOStable M)
    {e : (Fin d → ℤ) → Ω → Fin p → ℝ} (he : IsStdGaussianWhiteNoiseField P e)
    {f : ℕ → ℕ} (hf : IsAdmissibleTruncation f) :
    TendstoUniformlyOn
      (fun N θ ↦ ∫ ω, ‖realSpectrum M θ -
        realBiasedPeriodogram (realLinearField M e) (f N) N θ ω‖ ^ 2 ∂P)
      0 atTop (torusCube d) := by
  have hR : Summable fun k : Fin d → ℤ ↦ ‖(realCovLag M k).map Complex.ofReal‖ := by
    simpa only [frobenius_norm_map_ofReal] using hM.summable_realCovLag
  simp_rw [realSpectrum_def, realBiasedPeriodogram_def]
  exact tendsto_biased_mse_of_lag_bound hd hf hR
    (fun N k _ ↦ by simpa [realBiasedSampleCov_def] using
      memLp_norm_sub_realSampleCov hM he N k (((N : ℝ) ^ d)⁻¹))
    (let ⟨C, hC0, hC⟩ := integral_norm_sq_sub_realBiasedSampleCov_le hM he
     ⟨C, hC0, fun N k hN hk hn ↦ hC N k hN hk hn⟩)

end SampleCovBounds

/-! ### 3. Parseval on $\mathbb{T}^d$, $c_0$ Decay, and Remark 4 $L^2(\mathbb{T}^d)$ Consistency -/

section ParsevalAndL2
variable {d m p : ℕ}

private noncomputable def fourierChar {d : ℕ} (k : Fin d → ℤ) (θ : Fin d → ℝ) : ℂ :=
  Complex.exp (-Complex.I * ((∑ j : Fin d, (k j : ℝ) * θ j : ℝ) : ℂ))

private lemma fourierChar_apply {d : ℕ} (k : Fin d → ℤ) (θ : Fin d → ℝ) :
    fourierChar k θ = Complex.exp (-Complex.I * ((∑ j : Fin d, (k j : ℝ) * θ j : ℝ) : ℂ)) := rfl

private lemma continuous_fourierChar {d : ℕ} (k : Fin d → ℤ) : Continuous (fourierChar k) := by
  unfold fourierChar; fun_prop

private lemma continuous_trigPoly {d : ℕ} (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    Continuous fun θ : Fin d → ℝ ↦ ∑ k ∈ s, fourierChar k θ * c k := by
  have : ∀ k ∈ s, Continuous fun θ : Fin d → ℝ ↦ fourierChar k θ * c k :=
    fun k _ ↦ (continuous_fourierChar k).mul continuous_const
  fun_prop

private lemma norm_fourierChar {d : ℕ} (k : Fin d → ℤ) (θ : Fin d → ℝ) : ‖fourierChar k θ‖ = 1 := by
  rw [fourierChar_apply, show -Complex.I * ((∑ j : Fin d, (k j : ℝ) * θ j : ℝ) : ℂ) =
    ((-(∑ j : Fin d, (k j : ℝ) * θ j) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma frobenius_norm_sq_complex {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    ‖A‖ ^ 2 = ∑ q : Fin m, ∑ z : Fin m, ‖A q z‖ ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Complex.normSq_eq_norm_sq]

private lemma integral_cexp_I_mul_int_Ico (n : ℤ) :
    ∫ x in Set.Ico (0 : ℝ) (2 * Real.pi), Complex.exp (Complex.I * ((n : ℂ) * (x : ℂ))) =
      if n = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  rw [integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [hn, ↓reduceIte]
    have hc : Complex.I * (n : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn)
    have hmul : (fun x : ℝ ↦ Complex.exp (Complex.I * ((n : ℂ) * (x : ℂ)))) =
        fun x : ℝ ↦ Complex.exp ((Complex.I * (n : ℂ)) * (x : ℂ)) := by ext x; ring_nf
    rw [hmul, integral_exp_mul_complex hc]
    have h2pi : Complex.exp ((Complex.I * (n : ℂ)) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show (Complex.I * (n : ℂ)) * ((2 * Real.pi : ℝ) : ℂ) =
          (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    push_cast at h2pi; simp [h2pi]

private lemma integral_cexp_I_mul_torusCube (k : Fin d → ℤ) :
    ∫ θ in torusCube d, Complex.exp (Complex.I * ((∑ j : Fin d, (k j : ℝ) * θ j : ℝ) : ℂ)) =
      if k = 0 then ((2 * Real.pi : ℂ) ^ d) else 0 := by
  rw [torusCube_def]
  have hprod (θ : Fin d → ℝ) :
      Complex.exp (Complex.I * ((∑ j : Fin d, (k j : ℝ) * θ j : ℝ) : ℂ)) =
        ∏ j : Fin d, Complex.exp (Complex.I * ((k j : ℂ) * (θ j : ℂ))) := by
    rw [← Complex.exp_sum]; congr 1; push_cast; rw [Finset.mul_sum]
  simp_rw [hprod]
  have : IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩
  rw [MeasureTheory.volume_pi, MeasureTheory.Measure.restrict_pi_pi, integral_fintype_prod_eq_prod
    (fun (j : Fin d) (x : ℝ) ↦ Complex.exp (Complex.I * ((k j : ℂ) * (x : ℂ))))]
  simp_rw [integral_cexp_I_mul_int_Ico]
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ↓reduceIte]
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hk
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [show k j₀ ≠ 0 from hj₀])

private lemma integral_fourierChar_mul_conj (k₁ k₂ : Fin d → ℤ) :
    ∫ θ in torusCube d, fourierChar k₁ θ * conj (fourierChar k₂ θ) =
      if k₁ = k₂ then ((2 * Real.pi : ℂ) ^ d) else 0 := by
  have hrew (θ : Fin d → ℝ) : fourierChar k₁ θ * conj (fourierChar k₂ θ) =
      Complex.exp (Complex.I * ((∑ j : Fin d, ((k₂ j - k₁ j : ℤ) : ℝ) * θ j : ℝ) : ℂ)) := by
    rw [fourierChar_apply, fourierChar_apply, ← Complex.exp_conj, ← Complex.exp_add]; congr 1
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Int.cast_sub, sub_mul,
      Finset.sum_sub_distrib, Complex.ofReal_sub]; ring
  simp_rw [hrew, integral_cexp_I_mul_torusCube]
  by_cases h12 : k₁ = k₂
  · subst h12; simp [Pi.zero_def]
  · have hne : (fun j : Fin d ↦ k₂ j - k₁ j) ≠ 0 := fun h ↦
      h12 (funext fun j ↦ (sub_eq_zero.mp (congrFun h j)).symm)
    simp [h12, hne]

private lemma continuous_integrableOn_torusCube {E : Type*} [NormedAddCommGroup E]
    {g : (Fin d → ℝ) → E} (hg : Continuous g) :
    IntegrableOn g (torusCube d) (MeasureTheory.volume : Measure (Fin d → ℝ)) :=
  (hg.continuousOn.integrableOn_compact
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set
    (Set.pi_mono fun _ _ ↦ Set.Ico_subset_Icc_self)

private lemma isFiniteMeasure_torusCube (d : ℕ) :
    IsFiniteMeasure ((MeasureTheory.volume : Measure (Fin d → ℝ)).restrict (torusCube d)) :=
  ⟨by
    rw [Measure.restrict_apply_univ, torusCube_def, MeasureTheory.volume_pi_pi]
    exact ENNReal.prod_lt_top fun _ _ ↦ by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩

/-- Parseval identity for finite trigonometric polynomials on `torusCube d`. -/
theorem parseval_torusCube_finset (s : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℂ) :
    ∫ θ in torusCube d,
      ‖∑ k ∈ s, Complex.exp (-Complex.I * ((∑ j : Fin d, (k j : ℝ) * θ j : ℝ) : ℂ)) * a k‖ ^ 2 =
      (2 * Real.pi) ^ d * ∑ k ∈ s, ‖a k‖ ^ 2 := by
  change ∫ θ in torusCube d, ‖∑ k ∈ s, fourierChar k θ * a k‖ ^ 2 = _
  let S (θ : Fin d → ℝ) : ℂ := ∑ k ∈ s, fourierChar k θ * a k
  have hint : IntegrableOn (fun θ ↦ ‖S θ‖ ^ 2) (torusCube d) :=
    continuous_integrableOn_torusCube ((continuous_trigPoly s a).norm.pow 2)
  have hcom := Complex.ofRealCLM.integral_comp_comm hint
  simp only [Complex.ofRealCLM_apply] at hcom
  have hpt (θ : Fin d → ℝ) : ((‖S θ‖ ^ 2 : ℝ) : ℂ) =
      ∑ k₁ ∈ s, ∑ k₂ ∈ s, (a k₁ * conj (a k₂)) * (fourierChar k₁ θ * conj (fourierChar k₂ θ)) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    dsimp [S]; rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
    simp only [map_mul]; ring
  have hint_pair (k₁ k₂ : Fin d → ℤ) : IntegrableOn
      (fun θ ↦ (a k₁ * conj (a k₂)) * (fourierChar k₁ θ * conj (fourierChar k₂ θ))) (torusCube d) :=
    continuous_integrableOn_torusCube (continuous_const.mul
      ((continuous_fourierChar k₁).mul (continuous_star.comp (continuous_fourierChar k₂))))
  have hval : ((∫ θ in torusCube d, ‖S θ‖ ^ 2 : ℝ) : ℂ) =
      ((2 * Real.pi) ^ d * ∑ k ∈ s, ‖a k‖ ^ 2 : ℝ) := by
    rw [← hcom]; simp_rw [hpt]
    rw [integral_finsetSum s fun k₁ _ ↦ integrable_finsetSum s fun k₂ _ ↦ hint_pair k₁ k₂]
    simp_rw [integral_finsetSum s fun k₂ _ ↦ hint_pair _ k₂, integral_const_mul,
      integral_fourierChar_mul_conj]
    have hdiag (k₁ : Fin d → ℤ) :
        (∑ k₂ ∈ s, (a k₁ * conj (a k₂)) * if k₁ = k₂ then ((2 * Real.pi : ℂ) ^ d) else 0) =
          if k₁ ∈ s then ((2 * Real.pi : ℂ) ^ d) * ((‖a k₁‖ ^ 2 : ℝ) : ℂ) else 0 := by
      have h1 (k₂ : Fin d → ℤ) :
          ((a k₁ * conj (a k₂)) * if k₁ = k₂ then ((2 * Real.pi : ℂ) ^ d) else 0) =
          if k₁ = k₂ then ((2 * Real.pi : ℂ) ^ d) * (a k₁ * conj (a k₁)) else 0 := by
        by_cases h12 : k₁ = k₂ <;> simp [h12, mul_comm]
      simp_rw [h1]; rw [← Finset.sum_filter, Finset.filter_eq]
      by_cases hm : k₁ ∈ s <;> simp [hm, Complex.mul_conj', ← Complex.ofReal_pow]
    simp_rw [hdiag]; rw [Finset.sum_ite_mem, Finset.inter_self, ← Finset.mul_sum]; push_cast; rfl
  exact Complex.ofReal_injective hval

/-- Matrix Frobenius-norm Parseval identity on `torusCube d`. -/
theorem parseval_torusCube_matrix (s : Finset (Fin d → ℤ))
    (A : (Fin d → ℤ) → Matrix (Fin m) (Fin m) ℂ) :
    ∫ θ in torusCube d,
      ‖∑ k ∈ s, Complex.exp (-Complex.I * ((∑ j : Fin d, (k j : ℝ) * θ j : ℝ) : ℂ)) • A k‖ ^ 2 =
      (2 * Real.pi) ^ d * ∑ k ∈ s, ‖A k‖ ^ 2 := by
  change ∫ θ in torusCube d, ‖∑ k ∈ s, fourierChar k θ • A k‖ ^ 2 = _
  simp_rw [frobenius_norm_sq_complex, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hint_entry (q z : Fin m) : IntegrableOn
      (fun θ ↦ ‖∑ k ∈ s, fourierChar k θ * A k q z‖ ^ 2) (torusCube d) :=
    continuous_integrableOn_torusCube ((continuous_trigPoly s fun k ↦ A k q z).norm.pow 2)
  rw [integral_finsetSum Finset.univ fun q _ ↦ integrable_finsetSum Finset.univ fun z _ ↦
    hint_entry q z]
  simp_rw [integral_finsetSum Finset.univ fun z _ ↦ hint_entry _ z]
  have h1 (q z : Fin m) :
      (∫ θ in torusCube d, ‖∑ k ∈ s, fourierChar k θ * A k q z‖ ^ 2) =
        (2 * Real.pi) ^ d * ∑ k ∈ s, ‖A k q z‖ ^ 2 := by
    simpa only [fourierChar_apply] using parseval_torusCube_finset s (fun k ↦ A k q z)
  simp_rw [h1, ← Finset.mul_sum]
  congr 1
  calc ∑ q : Fin m, ∑ z : Fin m, ∑ k ∈ s, ‖A k q z‖ ^ 2
      = ∑ q : Fin m, ∑ k ∈ s, ∑ z : Fin m, ‖A k q z‖ ^ 2 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k ∈ s, ∑ q : Fin m, ∑ z : Fin m, ‖A k q z‖ ^ 2 :=
        Finset.sum_comm

/-- For any finite-energy filter `M ∈ ℓ²(ℤ^d)`, the autocovariance matrices `realCovLag M k`
vanish at infinity (`R_k ∈ c_0(ℤ^d)`). -/
theorem IsFiniteEnergy.tendsto_cofinite_realCovLag
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ} (hM : IsFiniteEnergy M) :
    Tendsto (fun k : Fin d → ℤ ↦ ‖realCovLag M k‖) cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  by_cases hm0 : m = 0
  · subst hm0; filter_upwards with k
    have h0 : ‖realCovLag M k‖ = 0 := by rw [Matrix.frobenius_norm_def]; simp
    simpa [h0] using hε
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
  let E : ℝ := ∑' σ : Fin d → ℤ, ‖M σ‖ ^ 2
  have hE : 0 ≤ E := tsum_nonneg fun _ : Fin d → ℤ ↦ sq_nonneg _
  let δ : ℝ := (ε / (4 * (m : ℝ))) ^ 2 / (E + 1)
  have hδ : 0 < δ := by positivity
  have hhas : Tendsto (fun s : Finset (Fin d → ℤ) ↦ ∑ σ ∈ s, ‖M σ‖ ^ 2) atTop (𝓝 E) := hM.hasSum
  rw [Metric.tendsto_nhds] at hhas
  obtain ⟨s, hs⟩ := eventually_atTop.mp (hhas (δ / 2) (half_pos hδ))
  obtain ⟨K, hs_sub⟩ := exists_lambdaBox_superset s
  let U : Set (Fin d → ℤ) := (lambdaBox d K : Set (Fin d → ℤ))ᶜ
  have htail : (∑' σ : U, ‖M σ‖ ^ 2) < δ := by
    have hsplit := hM.sum_add_tsum_compl (s := lambdaBox d K)
    have hlt := hs (lambdaBox d K) hs_sub
    rw [Real.dist_eq] at hlt
    have hdiff : E - ∑ σ ∈ lambdaBox d K, ‖M σ‖ ^ 2 < δ / 2 :=
      (le_abs_self _).trans_lt (abs_sub_comm (∑ σ ∈ lambdaBox d K, ‖M σ‖ ^ 2) _ ▸ hlt)
    linarith
  let η : ℝ := ε / (4 * (m : ℝ) * ((lambdaBox d K).card : ℝ) * (Real.sqrt E + 1))
  have hcard_pos : (0 : ℝ) < ((lambdaBox d K).card : ℝ) := by rw [card_lambdaBox]; positivity
  have hη : 0 < η := by positivity
  have hcof : ∀ᶠ τ : Fin d → ℤ in cofinite, ‖M τ‖ < η := by
    have hsq := hM.tendsto_cofinite_zero.eventually (gt_mem_nhds (sq_pos_of_pos hη))
    filter_upwards [hsq] with τ hτ
    nlinarith [norm_nonneg (M τ)]
  have hs₀ : Set.Finite {τ : Fin d → ℤ | ¬‖M τ‖ < η} := eventually_cofinite.mp hcof
  let Fbad : Finset (Fin d → ℤ) := hs₀.toFinset.biUnion fun τ ↦ (lambdaBox d K).image fun σ ↦ τ - σ
  rw [eventually_cofinite]
  refine Fbad.finite_toSet.subset fun k hk ↦ ?_
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, not_lt] at hk
  rw [abs_of_nonneg (norm_nonneg _)] at hk
  by_contra hk_not
  have hsmall (σ : Fin d → ℤ) (hσ : σ ∈ lambdaBox d K) : ‖M (σ + k)‖ < η := by
    by_contra hge; apply hk_not
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨σ + k, hs₀.mem_toFinset.mpr hge, Finset.mem_image.mpr ⟨σ, hσ, add_sub_cancel_left σ k⟩⟩
  have hentry (q z : Fin m) : |(realCovLag M k) q z| < ε / (2 * (m : ℝ)) := by
    have hsum_pos : Summable fun σ : Fin d → ℤ ↦ ‖M (σ + k)‖ * ‖M σ‖ :=
      ((((hM.comp_injective (add_left_injective k)).add hM).div_const 2)).of_nonneg_of_le
        (fun _ ↦ by positivity) fun σ ↦ by
          dsimp only [Function.comp_def]; nlinarith [sq_nonneg (‖M (σ + k)‖ - ‖M σ‖)]
    have hsplit := hsum_pos.sum_add_tsum_compl (s := lambdaBox d K)
    have hbox_le : ∑ σ ∈ lambdaBox d K, ‖M (σ + k)‖ * ‖M σ‖ < ε / (4 * (m : ℝ)) := by
      have hM_le (σ : Fin d → ℤ) : ‖M σ‖ ≤ Real.sqrt E :=
        Real.le_sqrt_of_sq_le (hM.le_tsum σ fun _ _ ↦ sq_nonneg _)
      calc ∑ σ ∈ lambdaBox d K, ‖M (σ + k)‖ * ‖M σ‖
          ≤ ∑ _σ ∈ lambdaBox d K, η * Real.sqrt E :=
            Finset.sum_le_sum fun σ hσ ↦
              mul_le_mul (hsmall σ hσ).le (hM_le σ) (norm_nonneg _) hη.le
        _ = ((lambdaBox d K).card : ℝ) * η * Real.sqrt E := by
            simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        _ < ε / (4 * (m : ℝ)) := by
            have hlt1 : ((lambdaBox d K).card : ℝ) * η * Real.sqrt E <
                ((lambdaBox d K).card : ℝ) * η * (Real.sqrt E + 1) := by
              gcongr; linarith
            have heq1 : ((lambdaBox d K).card : ℝ) * η * (Real.sqrt E + 1) = ε / (4 * (m : ℝ)) := by
              dsimp [η]; field_simp [hm_pos.ne', hcard_pos.ne']
            linarith
    have hcompl_le : (∑' σ : U, ‖M (σ + k)‖ * ‖M σ‖) ≤ Real.sqrt (E * δ) := by
      refine Real.tsum_le_of_sum_le (fun _ ↦ by positivity) fun F ↦ ?_
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq F
        (fun σ : U ↦ ‖M (σ.1 + k)‖) (fun σ : U ↦ ‖M σ.1‖)
      have h1 : ∑ σ ∈ F, ‖M (σ.1 + k)‖ ^ 2 ≤ E := by
        have hbij : ∑ σ ∈ F, ‖M (σ.1 + k)‖ ^ 2 =
            ∑ τ ∈ F.image (fun σ : U ↦ σ.1 + k), ‖M τ‖ ^ 2 :=
          Finset.sum_bij (fun σ _ ↦ σ.1 + k) (fun _ hσ ↦ Finset.mem_image_of_mem _ hσ)
            (fun _ _ _ _ h ↦ Subtype.ext (add_right_cancel h))
            (fun τ hτ ↦ let ⟨σ, hσ, heq⟩ := Finset.mem_image.mp hτ; ⟨σ, hσ, heq⟩)
            (fun _ _ ↦ rfl)
        rw [hbij]; exact hM.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
      have h2 : ∑ σ ∈ F, ‖M σ.1‖ ^ 2 ≤ δ :=
        ((hM.subtype _).sum_le_tsum F fun _ _ ↦ sq_nonneg _).trans htail.le
      exact Real.le_sqrt_of_sq_le (hcs.trans (mul_le_mul h1 h2
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hE))
    have hsqrt_lt : Real.sqrt (E * δ) < ε / (4 * (m : ℝ)) := by
      rw [Real.sqrt_lt' (by positivity)]; dsimp [δ]
      have h1 : E * ((ε / (4 * (m : ℝ))) ^ 2 / (E + 1)) <
          (E + 1) * ((ε / (4 * (m : ℝ))) ^ 2 / (E + 1)) :=
        mul_lt_mul_of_pos_right (by linarith) (by positivity)
      rwa [mul_div_cancel₀ _ (by positivity)] at h1
    have habs : |(realCovLag M k) q z| ≤ ∑' σ : Fin d → ℤ, ‖M (σ + k)‖ * ‖M σ‖ := by
      rw [realCovLag_apply, ← Real.norm_eq_abs]
      refine (norm_tsum_le_tsum_norm (hM.summable_realCovLag_term k q z).norm).trans
        ((hM.summable_realCovLag_term k q z).norm.tsum_le_tsum (fun σ ↦ ?_) hsum_pos)
      exact (Matrix.norm_apply_le_frobenius_norm _ q z).trans
        ((frobenius_norm_mul_le _ _).trans_eq (by rw [frobenius_norm_transpose]))
    have hhalf : ε / (4 * (m : ℝ)) + ε / (4 * (m : ℝ)) = ε / (2 * (m : ℝ)) := by ring
    change (∑ σ ∈ lambdaBox d K, ‖M (σ + k)‖ * ‖M σ‖) +
      (∑' σ : U, ‖M (σ + k)‖ * ‖M σ‖) = _ at hsplit
    linarith
  have hmat := frobenius_norm_matrix_le_card_mul_entry_bound (realCovLag M k) (by positivity)
    fun q z ↦ (hentry q z).le
  have hm_eq : (m : ℝ) * (ε / (2 * (m : ℝ))) = ε / 2 := by field_simp [hm_pos.ne']
  linarith

private lemma memLp_fourierBoxCovEntry {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ}
    (n : ℕ) (q z : Fin m) :
    MemLp (fun θ : Fin d → ℝ ↦ ∑ k ∈ lambdaBox d n, fourierChar k θ * (realCovLag M k q z : ℂ))
      2 ((MeasureTheory.volume : Measure (Fin d → ℝ)).restrict (torusCube d)) := by
  have hcont := continuous_trigPoly (lambdaBox d n) fun k ↦ (realCovLag M k q z : ℂ)
  exact (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr
    (continuous_integrableOn_torusCube (hcont.norm.pow 2))

private lemma realSpectrumL2_eq_coeFn {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ}
    (q z : Fin m) :
    (fun θ : Fin d → ℝ ↦ realSpectrumL2 M θ q z) =
      ((limUnder atTop fun n : ℕ ↦
        (memLp_fourierBoxCovEntry (M := M) n q z).toLp
          (fun θ' ↦ ∑ k ∈ lambdaBox d n, fourierChar k θ' * (realCovLag M k q z : ℂ)) :
        Lp ℂ 2 ((MeasureTheory.volume : Measure (Fin d → ℝ)).restrict (torusCube d))) :
        (Fin d → ℝ) → ℂ) := by
  ext θ
  have hm : ∀ n : ℕ,
      MemLp (fun θ' : Fin d → ℝ ↦ ∑ k ∈ lambdaBox d n,
        Complex.exp (-Complex.I * ((∑ j : Fin d, (k j : ℝ) * θ' j : ℝ) : ℂ)) *
          (realCovLag M k q z : ℂ)) 2
        ((MeasureTheory.volume : Measure (Fin d → ℝ)).restrict (torusCube d)) :=
    fun n ↦ memLp_fourierBoxCovEntry (M := M) n q z
  simp only [fourierChar_apply]
  rw [realSpectrumL2_apply]
  split_ifs
  rfl

private lemma eLpNorm_two_toReal_eq {μ : Measure (Fin d → ℝ)} [IsFiniteMeasure μ]
    {g : (Fin d → ℝ) → ℂ} (hg : MemLp g 2 μ) :
    (eLpNorm g 2 μ).toReal = (∫ θ, ‖g θ‖ ^ 2 ∂μ) ^ ((1 : ℝ) / 2) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hg.aestronglyMeasurable]
  have heq := ofReal_integral_eq_lintegral_ofReal (μ := μ) (f := fun θ ↦ ‖g θ‖ ^ 2)
    hg.integrable_norm_pow' (ae_of_all μ fun _ ↦ sq_nonneg _)
  have hlint : ∫⁻ θ, ‖g θ‖ₑ ^ (2 : ℝ) ∂μ = ∫⁻ θ, ENNReal.ofReal (‖g θ‖ ^ 2) ∂μ := by
    congr 1 with θ; rw [ENNReal.rpow_two, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  simp only [ENNReal.toReal_ofNat]
  rw [hlint, ← heq, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]

/-- Under `R_k ∈ ℓ²(ℤ^d)`, the rectangular Fourier partial sums converge in $L^2(\mathbb{T}^d)$
to `realSpectrumL2 M`. -/
theorem tendsto_realSpectrumL2_box
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ}
    (hR2 : Summable fun k : Fin d → ℤ ↦ ‖realCovLag M k‖ ^ 2) :
    Tendsto (fun n ↦ ∫ θ in torusCube d,
      ‖realSpectrumL2 M θ -
        ∑ k ∈ lambdaBox d n,
          Complex.exp (-Complex.I * ((∑ j : Fin d, (k j : ℝ) * θ j : ℝ) : ℂ)) •
            (realCovLag M k).map Complex.ofReal‖ ^ 2) atTop (𝓝 0) := by
  change Tendsto (fun n ↦ ∫ θ in torusCube d,
    ‖realSpectrumL2 M θ -
      ∑ k ∈ lambdaBox d n, fourierChar k θ • (realCovLag M k).map Complex.ofReal‖ ^ 2)
    atTop (𝓝 0)
  let μT : Measure (Fin d → ℝ) :=
    (MeasureTheory.volume : Measure (Fin d → ℝ)).restrict (torusCube d)
  have : IsFiniteMeasure μT := isFiniteMeasure_torusCube d
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hentry_sum (q z : Fin m) :
      Summable fun k : Fin d → ℤ ↦ ‖(realCovLag M k q z : ℂ)‖ ^ 2 := by
    refine hR2.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ ?_
    simpa only [Complex.norm_real] using
      pow_le_pow_left₀ (norm_nonneg _) (Matrix.norm_apply_le_frobenius_norm (realCovLag M k) q z) 2
  have hae_diff (n : ℕ) (q z : Fin m) :
      ((limUnder atTop (fun k : ℕ ↦
        (memLp_fourierBoxCovEntry (M := M) k q z).toLp
          (fun θ' ↦ ∑ r ∈ lambdaBox d k, fourierChar r θ' * (realCovLag M r q z : ℂ))) -
        (memLp_fourierBoxCovEntry (M := M) n q z).toLp
          (fun θ' ↦ ∑ r ∈ lambdaBox d n, fourierChar r θ' * (realCovLag M r q z : ℂ)) :
        Lp ℂ 2 μT) : (Fin d → ℝ) → ℂ) =ᵐ[μT]
      fun θ ↦ realSpectrumL2 M θ q z -
        ∑ k ∈ lambdaBox d n, fourierChar k θ * (realCovLag M k q z : ℂ) := by
    have h1 := realSpectrumL2_eq_coeFn (M := M) q z
    have h2 : (fun θ ↦ realSpectrumL2 M θ q z -
        ∑ k ∈ lambdaBox d n, fourierChar k θ * (realCovLag M k q z : ℂ)) =
        (fun θ ↦ realSpectrumL2 M θ q z) -
        fun θ ↦ ∑ k ∈ lambdaBox d n, fourierChar k θ * (realCovLag M k q z : ℂ) := rfl
    rw [h2, h1]; exact (Lp.coeFn_sub _ _).trans (Filter.EventuallyEq.rfl.sub (MemLp.coeFn_toLp _))
  have hentry_lim (q z : Fin m) :
      Tendsto (fun n ↦ ∫ θ in torusCube d,
        ‖realSpectrumL2 M θ q z -
          ∑ k ∈ lambdaBox d n, fourierChar k θ * (realCovLag M k q z : ℂ)‖ ^ 2)
        atTop (𝓝 0) := by
    let seq : ℕ → Lp ℂ 2 μT := fun n ↦
      (memLp_fourierBoxCovEntry (M := M) n q z).toLp
        (fun θ' ↦ ∑ k ∈ lambdaBox d n, fourierChar k θ' * (realCovLag M k q z : ℂ))
    have hcauchy : CauchySeq seq := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      let δ : ℝ := (ε / 2) ^ 2 / ((2 * Real.pi) ^ d + 1)
      have hδ : 0 < δ := by positivity
      have hhas : Tendsto (fun s : Finset (Fin d → ℤ) ↦ ∑ k ∈ s, ‖(realCovLag M k q z : ℂ)‖ ^ 2)
          atTop (𝓝 (∑' k : Fin d → ℤ, ‖(realCovLag M k q z : ℂ)‖ ^ 2)) :=
        (hentry_sum q z).hasSum
      rw [Metric.tendsto_nhds] at hhas
      obtain ⟨s, hs⟩ := eventually_atTop.mp (hhas (δ / 2) (half_pos hδ))
      obtain ⟨N₀, hs_sub⟩ := exists_lambdaBox_superset s
      have hbound_le : ∀ n₁ n₂ : ℕ, N₀ ≤ n₁ → n₁ ≤ n₂ → dist (seq n₂) (seq n₁) < ε := by
        intro n₁ n₂ hn₁ h12
        have hdiff_ae : ((seq n₂ - seq n₁ : Lp ℂ 2 μT) : (Fin d → ℝ) → ℂ) =ᵐ[μT]
            fun θ ↦ ∑ k ∈ lambdaBox d n₂ \ lambdaBox d n₁,
              fourierChar k θ * (realCovLag M k q z : ℂ) := by
          refine ((Lp.coeFn_sub (seq n₂) (seq n₁)).trans
            ((MemLp.coeFn_toLp _).sub (MemLp.coeFn_toLp _))).trans (ae_of_all _ fun θ ↦ ?_)
          exact (Finset.sum_sdiff_eq_sub (lambdaBox_mono h12)).symm
        have hm_diff : MemLp (fun θ : Fin d → ℝ ↦
            ∑ k ∈ lambdaBox d n₂ \ lambdaBox d n₁,
              fourierChar k θ * (realCovLag M k q z : ℂ)) 2 μT := by
          have hcont := continuous_trigPoly (lambdaBox d n₂ \ lambdaBox d n₁) fun k ↦
            (realCovLag M k q z : ℂ)
          exact (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr
            (continuous_integrableOn_torusCube (hcont.norm.pow 2))
        rw [dist_eq_norm, Lp.norm_def, eLpNorm_congr_ae hdiff_ae, eLpNorm_two_toReal_eq hm_diff]
        have hpars : (∫ θ in torusCube d,
            ‖∑ k ∈ lambdaBox d n₂ \ lambdaBox d n₁,
              fourierChar k θ * (realCovLag M k q z : ℂ)‖ ^ 2) =
            (2 * Real.pi) ^ d *
              ∑ k ∈ lambdaBox d n₂ \ lambdaBox d n₁, ‖(realCovLag M k q z : ℂ)‖ ^ 2 := by
          simpa only [fourierChar_apply] using parseval_torusCube_finset
            (lambdaBox d n₂ \ lambdaBox d n₁) (fun k ↦ (realCovLag M k q z : ℂ))
        rw [hpars]
        have hsum_sdiff :
            ∑ k ∈ lambdaBox d n₂ \ lambdaBox d n₁, ‖(realCovLag M k q z : ℂ)‖ ^ 2 < δ := by
          rw [Finset.sum_sdiff_eq_sub (lambdaBox_mono h12)]
          have hle1 : ∑ k ∈ lambdaBox d n₂, ‖(realCovLag M k q z : ℂ)‖ ^ 2 ≤
              ∑' k, ‖(realCovLag M k q z : ℂ)‖ ^ 2 :=
            (hentry_sum q z).sum_le_tsum _ fun _ _ ↦ sq_nonneg _
          have hlt2 := hs (lambdaBox d n₁) (hs_sub.trans (lambdaBox_mono hn₁))
          rw [Real.dist_eq] at hlt2
          have hdiff2 : (∑' k, ‖(realCovLag M k q z : ℂ)‖ ^ 2) -
              ∑ k ∈ lambdaBox d n₁, ‖(realCovLag M k q z : ℂ)‖ ^ 2 < δ / 2 :=
            (le_abs_self _).trans_lt
              (abs_sub_comm (∑ k ∈ lambdaBox d n₁, ‖(realCovLag M k q z : ℂ)‖ ^ 2) _ ▸ hlt2)
          linarith
        have h1 : (2 * Real.pi) ^ d *
            ∑ k ∈ lambdaBox d n₂ \ lambdaBox d n₁, ‖(realCovLag M k q z : ℂ)‖ ^ 2 ≤
            (2 * Real.pi) ^ d * δ :=
          mul_le_mul_of_nonneg_left hsum_sdiff.le (by positivity)
        have h2 : (2 * Real.pi) ^ d * δ < ε ^ 2 := by
          dsimp [δ]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith [sq_pos_of_pos hε, pow_pos (by positivity : (0 : ℝ) < 2 * Real.pi) d]
        calc _ ≤ ((2 * Real.pi) ^ d * δ) ^ ((1 : ℝ) / 2) :=
              Real.rpow_le_rpow (by positivity) h1 (by norm_num)
          _ < (ε ^ 2) ^ ((1 : ℝ) / 2) := Real.rpow_lt_rpow (by positivity) h2 (by norm_num)
          _ = ε := by rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le]; norm_num
      refine ⟨N₀, fun n₂ hn₂ n₁ hn₁ ↦ ?_⟩
      rcases le_total n₁ n₂ with h12 | h21
      · exact hbound_le n₁ n₂ hn₁ h12
      · rw [dist_comm]; exact hbound_le n₂ n₁ hn₂ h21
    have hlim := tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hcauchy)
    have hnorm_lim : Tendsto (fun n ↦ ‖limUnder atTop seq - seq n‖ ^ 2) atTop (𝓝 0) := by
      simpa [sub_self] using (((tendsto_const_nhds (x := limUnder atTop seq)).sub hlim).norm).pow 2
    refine hnorm_lim.congr fun n ↦ ?_
    have hm_n := (Lp.memLp (limUnder atTop seq - seq n)).ae_eq (hae_diff n q z)
    rw [Lp.norm_def, eLpNorm_congr_ae (hae_diff n q z), eLpNorm_two_toReal_eq hm_n,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
    norm_num; rfl
  have hsq_mat (n : ℕ) (θ : Fin d → ℝ) :
      ‖realSpectrumL2 M θ -
        ∑ k ∈ lambdaBox d n, fourierChar k θ • (realCovLag M k).map Complex.ofReal‖ ^ 2 =
        ∑ q : Fin m, ∑ z : Fin m,
          ‖realSpectrumL2 M θ q z -
            ∑ k ∈ lambdaBox d n, fourierChar k θ * (realCovLag M k q z : ℂ)‖ ^ 2 := by
    rw [frobenius_norm_sq_complex]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
    simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  have hint_e (n : ℕ) (q z : Fin m) : IntegrableOn
      (fun θ ↦ ‖realSpectrumL2 M θ q z -
        ∑ k ∈ lambdaBox d n, fourierChar k θ * (realCovLag M k q z : ℂ)‖ ^ 2) (torusCube d) :=
    ((Lp.memLp _).ae_eq (hae_diff n q z)).integrable_norm_pow'
  simp_rw [hsq_mat]
  have hrew_int (n : ℕ) :
      (∫ θ in torusCube d, ∑ q : Fin m, ∑ z : Fin m,
        ‖realSpectrumL2 M θ q z -
          ∑ k ∈ lambdaBox d n, fourierChar k θ * (realCovLag M k q z : ℂ)‖ ^ 2) =
      ∑ q : Fin m, ∑ z : Fin m, ∫ θ in torusCube d,
        ‖realSpectrumL2 M θ q z -
          ∑ k ∈ lambdaBox d n, fourierChar k θ * (realCovLag M k q z : ℂ)‖ ^ 2 := by
    rw [integral_finsetSum Finset.univ fun q _ ↦ integrable_finsetSum Finset.univ fun z _ ↦
      hint_e n q z]
    exact Finset.sum_congr rfl fun q _ ↦ integral_finsetSum Finset.univ fun z _ ↦ hint_e n q z
  simp_rw [hrew_int]
  simpa using tendsto_finsetSum Finset.univ fun q _ ↦
    tendsto_finsetSum Finset.univ fun z _ ↦ hentry_lim q z

private lemma aestronglyMeasurable_matrix_of_entries {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (A : α → Matrix (Fin m) (Fin m) ℂ)
    (hA : ∀ q z, AEStronglyMeasurable (fun x ↦ A x q z) μ) :
    AEStronglyMeasurable A μ := by
  have hd : A = ∑ q : Fin m, ∑ z : Fin m, fun x ↦ A x q z • Matrix.single q z (1 : ℂ) := by
    ext x q z
    simp [Finset.sum_apply, Matrix.sum_apply, Matrix.single_apply, ite_and, eq_comm]
  rw [hd]
  exact Finset.aestronglyMeasurable_sum Finset.univ fun q _ ↦
    Finset.aestronglyMeasurable_sum Finset.univ fun z _ ↦ (hA q z).smul_const _

/-- Remark 4 (`\eqref{eq:l2sys}`, lines 595--612 of `arXiv:2208.11980`) for any $L^2(P)$-stationary
realization `y` satisfying the unbiased lag variance bound: the integrated $L^2(\mathbb{T}^d)$
mean-square error of `realUnbiasedPeriodogram y (f N) N` against `realSpectrumL2 M` converges to
`0` as `N → ∞`. -/
theorem remark3_l2_consistency_of_lag_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : 0 < d)
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ}
    (hR2 : Summable fun k : Fin d → ℤ ↦ ‖realCovLag M k‖ ^ 2)
    {f : ℕ → ℕ} (hf : IsAdmissibleTruncation f)
    {y : (Fin d → ℤ) → Ω → Fin m → ℝ}
    (hy4 : ∀ t q, MemLp (fun ω ↦ y t ω q) 4 P)
    (hy_bound : ∃ C ≥ 0, ∀ N k, 0 < lagCount d N k →
      ∫ ω, ‖realCovLag M k - realUnbiasedSampleCov y N k ω‖ ^ 2 ∂P ≤ C / (lagCount d N k : ℝ)) :
    Tendsto (fun N ↦ ∫ θ in torusCube d,
      ∫ ω, ‖realSpectrumL2 M θ - realUnbiasedPeriodogram y (f N) N θ ω‖ ^ 2 ∂P) atTop (𝓝 0) := by
  rcases hy_bound with ⟨C, hC0, hC⟩
  let μT : Measure (Fin d → ℝ) :=
    (MeasureTheory.volume : Measure (Fin d → ℝ)).restrict (torusCube d)
  have : IsFiniteMeasure μT := isFiniteMeasure_torusCube d
  let S2 (N : ℕ) (θ : Fin d → ℝ) : Matrix (Fin m) (Fin m) ℂ :=
    realSpectrumL2 M θ -
      ∑ k ∈ lambdaBox d (f N), fourierChar k θ • (realCovLag M k).map Complex.ofReal
  let S1 (N : ℕ) (θ : Fin d → ℝ) (ω : Ω) : Matrix (Fin m) (Fin m) ℂ :=
    ∑ k ∈ lambdaBox d (f N), fourierChar k θ •
      ((realCovLag M k).map Complex.ofReal - (realUnbiasedSampleCov y N k ω).map Complex.ofReal)
  have hS1_lp (N : ℕ) (k : Fin d → ℤ) :
      MemLp (fun ω ↦ ‖(realCovLag M k).map Complex.ofReal -
        (realUnbiasedSampleCov y N k ω).map Complex.ofReal‖) 2 P := by
    have hnorm (ω : Ω) : ‖(realCovLag M k).map Complex.ofReal -
        (realUnbiasedSampleCov y N k ω).map Complex.ofReal‖ =
        ‖realCovLag M k - realUnbiasedSampleCov y N k ω‖ := by
      rw [← Matrix.map_sub Complex.ofReal Complex.ofReal_sub, frobenius_norm_map_ofReal]
    simp_rw [hnorm]
    exact memLp_norm_matrix_real_of_entries _ fun q z ↦
      (memLp_const (realCovLag M k q z)).sub
        (memLp_realUnbiasedSampleCov_entry_of_memLp4 hy4 N k q z)
  have hpt_le (N : ℕ) (θ : Fin d → ℝ) (ω : Ω) : ‖S1 N θ ω‖ ≤ ∑ k ∈ lambdaBox d (f N),
      ‖(realCovLag M k).map Complex.ofReal -
        (realUnbiasedSampleCov y N k ω).map Complex.ofReal‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_smul, norm_fourierChar, one_mul]
  have hint_env (N : ℕ) : Integrable (fun ω ↦ (∑ k ∈ lambdaBox d (f N),
      ‖(realCovLag M k).map Complex.ofReal -
        (realUnbiasedSampleCov y N k ω).map Complex.ofReal‖) ^ 2) P :=
    (memLp_finsetSum (lambdaBox d (f N)) fun k _ ↦ hS1_lp N k).integrable_sq
  have hS1_mem_qz (N : ℕ) (θ : Fin d → ℝ) (q z : Fin m) :
      MemLp (fun ω ↦ S1 N θ ω q z) 2 P := by
    dsimp [S1]; simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine memLp_finsetSum (lambdaBox d (f N)) fun k _ ↦ ?_
    have he_k : MemLp (fun ω ↦ ((realCovLag M k q z : ℂ) -
        (realUnbiasedSampleCov y N k ω q z : ℂ))) 2 P :=
      (memLp_const _).sub
        (Complex.ofRealCLM.comp_memLp' (memLp_realUnbiasedSampleCov_entry_of_memLp4 hy4 N k q z))
    simpa [Algebra.smul_def] using he_k.const_mul (fourierChar k θ)
  have hS1_int_ω (N : ℕ) (θ : Fin d → ℝ) : Integrable (fun ω ↦ ‖S1 N θ ω‖ ^ 2) P := by
    simp_rw [frobenius_norm_sq_complex]
    exact integrable_finsetSum Finset.univ fun q _ ↦ integrable_finsetSum Finset.univ fun z _ ↦
      (hS1_mem_qz N θ q z).integrable_norm_pow'
  have hS1_bound : ∀ᶠ N in atTop, ∀ θ : Fin d → ℝ,
      ∫ ω, ‖S1 N θ ω‖ ^ 2 ∂P ≤
        C * (((2 * (f N : ℝ) + 1) ^ (2 * d)) / ((N : ℝ) - (f N : ℝ)) ^ d) := by
    filter_upwards [hf.eventually_lt] with N hlt θ
    have hsub_pos : (0 : ℝ) < (N : ℝ) - (f N : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hlt)
    have hsq_sum (ω : Ω) : (∑ k ∈ lambdaBox d (f N),
        ‖(realCovLag M k).map Complex.ofReal -
          (realUnbiasedSampleCov y N k ω).map Complex.ofReal‖) ^ 2 =
        ∑ k ∈ lambdaBox d (f N), ∑ j ∈ lambdaBox d (f N),
          ‖(realCovLag M k).map Complex.ofReal -
            (realUnbiasedSampleCov y N k ω).map Complex.ofReal‖ *
          ‖(realCovLag M j).map Complex.ofReal -
            (realUnbiasedSampleCov y N j ω).map Complex.ofReal‖ := by
      rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    have hcs : ∫ ω, (∑ k ∈ lambdaBox d (f N),
        ‖(realCovLag M k).map Complex.ofReal -
          (realUnbiasedSampleCov y N k ω).map Complex.ofReal‖) ^ 2 ∂P ≤
        (∑ k ∈ lambdaBox d (f N), Real.sqrt (∫ ω,
          ‖(realCovLag M k).map Complex.ofReal -
            (realUnbiasedSampleCov y N k ω).map Complex.ofReal‖ ^ 2 ∂P)) ^ 2 := by
      simp_rw [hsq_sum, sq, Finset.sum_mul, Finset.mul_sum]
      refine (integral_finsetSum (lambdaBox d (f N)) fun k _ ↦
        integrable_finsetSum (lambdaBox d (f N)) fun j _ ↦
          (hS1_lp N k).integrable_mul (hS1_lp N j)).trans_le ?_
      refine Finset.sum_le_sum fun k _ ↦ ?_
      refine (integral_finsetSum (lambdaBox d (f N)) fun j _ ↦
        (hS1_lp N k).integrable_mul (hS1_lp N j)).trans_le ?_
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hconj : Real.HolderConjugate 2 2 := by rw [Real.holderConjugate_iff]; norm_num
      have hof2 : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
      have h := integral_mul_norm_le_Lp_mul_Lq hconj
        (hof2.symm ▸ hS1_lp N k) (hof2.symm ▸ hS1_lp N j)
      simp_rw [Real.norm_of_nonneg (norm_nonneg _), Real.rpow_two, ← Real.sqrt_eq_rpow] at h
      convert h using 2 <;> simp [sq]
    have hterm : ∀ k ∈ lambdaBox d (f N),
        Real.sqrt (∫ ω, ‖(realCovLag M k).map Complex.ofReal -
          (realUnbiasedSampleCov y N k ω).map Complex.ofReal‖ ^ 2 ∂P) ≤
          Real.sqrt (C / ((N : ℝ) - (f N : ℝ)) ^ d) := fun k hk ↦ by
      have hnorm_eq : (fun ω ↦ ‖(realCovLag M k).map Complex.ofReal -
          (realUnbiasedSampleCov y N k ω).map Complex.ofReal‖ ^ 2) =
          fun ω ↦ ‖realCovLag M k - realUnbiasedSampleCov y N k ω‖ ^ 2 := by
        ext ω; rw [← Matrix.map_sub Complex.ofReal Complex.ofReal_sub, frobenius_norm_map_ofReal]
      rw [hnorm_eq]
      refine Real.sqrt_le_sqrt ((hC N k (lagCount_pos hk hlt)).trans ?_)
      have hcast : ((N - f N : ℕ) : ℝ) ^ d ≤ (lagCount d N k : ℝ) := by
        exact_mod_cast pow_sub_le_lagCount (N := N) hk
      rw [Nat.cast_sub hlt.le] at hcast
      exact div_le_div_of_nonneg_left hC0 (pow_pos hsub_pos d) hcast
    have hsum_sq : (∑ k ∈ lambdaBox d (f N), Real.sqrt (∫ ω,
        ‖(realCovLag M k).map Complex.ofReal -
          (realUnbiasedSampleCov y N k ω).map Complex.ofReal‖ ^ 2 ∂P)) ^ 2 ≤
        C * (((2 * (f N : ℝ) + 1) ^ (2 * d)) / ((N : ℝ) - (f N : ℝ)) ^ d) := by
      have hle1 : ∑ k ∈ lambdaBox d (f N), Real.sqrt (∫ ω,
          ‖(realCovLag M k).map Complex.ofReal -
            (realUnbiasedSampleCov y N k ω).map Complex.ofReal‖ ^ 2 ∂P) ≤
          ((2 * (f N : ℝ) + 1) ^ d) * Real.sqrt (C / ((N : ℝ) - (f N : ℝ)) ^ d) :=
        (Finset.sum_le_sum hterm).trans_eq (by simp [card_lambdaBox])
      calc _ ≤ (((2 * (f N : ℝ) + 1) ^ d) * Real.sqrt (C / ((N : ℝ) - (f N : ℝ)) ^ d)) ^ 2 :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) hle1 2
        _ = ((2 * (f N : ℝ) + 1) ^ (2 * d)) * (C / ((N : ℝ) - (f N : ℝ)) ^ d) := by
            rw [mul_pow, ← pow_mul, mul_comm d 2, Real.sq_sqrt (by positivity)]
        _ = _ := by ring
    exact (integral_mono (hS1_int_ω N θ) (hint_env N) fun ω ↦
      pow_le_pow_left₀ (norm_nonneg _) (hpt_le N θ ω) 2).trans (hcs.trans hsum_sq)
  have hS2_mem_qz (N : ℕ) (q z : Fin m) : MemLp (fun θ ↦ S2 N θ q z) 2 μT := by
    let seq : ℕ → Lp ℂ 2 μT := fun n ↦
      (memLp_fourierBoxCovEntry (M := M) n q z).toLp
        (fun θ' ↦ ∑ k ∈ lambdaBox d n, fourierChar k θ' * (realCovLag M k q z : ℂ))
    have hae : ((limUnder atTop seq - seq (f N) : Lp ℂ 2 μT) : (Fin d → ℝ) → ℂ) =ᵐ[μT]
        fun θ ↦ S2 N θ q z := by
      have h1 := realSpectrumL2_eq_coeFn (M := M) q z
      have h2 : (fun θ ↦ S2 N θ q z) = (fun θ ↦ realSpectrumL2 M θ q z) -
          fun θ ↦ ∑ k ∈ lambdaBox d (f N), fourierChar k θ * (realCovLag M k q z : ℂ) := by
        ext θ; simp only [Pi.sub_apply, S2, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
          Matrix.map_apply, smul_eq_mul]
      rw [h2, h1]; exact (Lp.coeFn_sub _ _).trans (Filter.EventuallyEq.rfl.sub (MemLp.coeFn_toLp _))
    exact (Lp.memLp (limUnder atTop seq - seq (f N))).ae_eq hae
  have hS2_int (N : ℕ) : IntegrableOn (fun θ ↦ ‖S2 N θ‖ ^ 2) (torusCube d) := by
    simp_rw [frobenius_norm_sq_complex]
    exact integrable_finsetSum Finset.univ fun q _ ↦ integrable_finsetSum Finset.univ fun z _ ↦
      (hS2_mem_qz N q z).integrable_norm_pow'
  have hS1_cont_θ (N : ℕ) : Continuous fun θ : Fin d → ℝ ↦ ∫ ω, ‖S1 N θ ω‖ ^ 2 ∂P := by
    refine continuous_of_dominated (fun θ ↦ (hS1_int_ω N θ).aestronglyMeasurable)
      (fun θ ↦ ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hpt_le N θ ω) 2)
      (hint_env N) (ae_of_all _ fun ω ↦ ?_)
    have hc : Continuous fun θ : Fin d → ℝ ↦ S1 N θ ω := by
      have hterm : ∀ k ∈ lambdaBox d (f N), Continuous fun θ : Fin d → ℝ ↦
          fourierChar k θ • ((realCovLag M k).map Complex.ofReal -
            (realUnbiasedSampleCov y N k ω).map Complex.ofReal) :=
        fun k _ ↦ (continuous_fourierChar k).smul continuous_const
      dsimp [S1]; fun_prop
    exact hc.norm.pow 2
  have hS1_int_θ (N : ℕ) : IntegrableOn (fun θ ↦ ∫ ω, ‖S1 N θ ω‖ ^ 2 ∂P) (torusCube d) :=
    continuous_integrableOn_torusCube (hS1_cont_θ N)
  have hvol : (MeasureTheory.volume : Measure (Fin d → ℝ)).real (torusCube d) =
      (2 * Real.pi) ^ d := by
    rw [measureReal_def, torusCube_def, volume_pi_pi]
    simp [Real.volume_Ico, Real.pi_pos.le]
  have hS2_lim : Tendsto (fun N ↦ ∫ θ in torusCube d, ‖S2 N θ‖ ^ 2) atTop (𝓝 0) :=
    (tendsto_realSpectrumL2_box hR2).comp (tendsto_natCast_atTop_iff.mp hf.tendsto_atTop)
  have hS1_lim : Tendsto (fun N ↦ (2 * Real.pi) ^ d *
      (C * (((2 * (f N : ℝ) + 1) ^ (2 * d)) / ((N : ℝ) - (f N : ℝ)) ^ d))) atTop (𝓝 0) := by
    simpa using ((hf.tendsto_card_lambdaBox_sq_div_sub_pow hd).const_mul C).const_mul
      ((2 * Real.pi) ^ d)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (hS2_lim.const_mul 2).add (hS1_lim.const_mul 2))
    (Filter.Eventually.of_forall fun N ↦
      setIntegral_nonneg (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico) fun _ _ ↦
        integral_nonneg fun _ ↦ sq_nonneg _) ?_
  filter_upwards [hS1_bound] with N hN_S1
  have hsplit (θ : Fin d → ℝ) (ω : Ω) :
      realSpectrumL2 M θ - realUnbiasedPeriodogram y (f N) N θ ω = S2 N θ + S1 N θ ω := by
    ext q z
    simp only [S2, S1, realUnbiasedPeriodogram_def, ← fourierChar_apply, Matrix.sub_apply,
      Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, add_right_inj,
      ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hpt_θ (θ : Fin d → ℝ) :
      ∫ ω, ‖realSpectrumL2 M θ - realUnbiasedPeriodogram y (f N) N θ ω‖ ^ 2 ∂P ≤
        2 * ‖S2 N θ‖ ^ 2 + 2 * ∫ ω, ‖S1 N θ ω‖ ^ 2 ∂P := by
    simp_rw [hsplit θ]
    have hsq_le (ω : Ω) : ‖S2 N θ + S1 N θ ω‖ ^ 2 ≤ 2 * ‖S2 N θ‖ ^ 2 + 2 * ‖S1 N θ ω‖ ^ 2 := by
      have htri : ‖S2 N θ + S1 N θ ω‖ ≤ ‖S2 N θ‖ + ‖S1 N θ ω‖ := norm_add_le _ _
      have ha : 0 ≤ ‖S2 N θ‖ := norm_nonneg _
      have hb : 0 ≤ ‖S1 N θ ω‖ := norm_nonneg _
      have h1 : ‖S2 N θ + S1 N θ ω‖ ^ 2 ≤ (‖S2 N θ‖ + ‖S1 N θ ω‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖S2 N θ‖ - ‖S1 N θ ω‖)]
    have hmeas_S1 : AEStronglyMeasurable (S1 N θ) P :=
      aestronglyMeasurable_matrix_of_entries (S1 N θ) fun q z ↦
        (hS1_mem_qz N θ q z).aestronglyMeasurable
    have hint_lhs : Integrable (fun ω ↦ ‖S2 N θ + S1 N θ ω‖ ^ 2) P :=
      ((integrable_const (2 * ‖S2 N θ‖ ^ 2)).add ((hS1_int_ω N θ).const_mul 2)).mono'
        ((aestronglyMeasurable_const.add hmeas_S1).norm.pow 2)
        (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsq_le ω)
    calc ∫ ω, ‖S2 N θ + S1 N θ ω‖ ^ 2 ∂P
        ≤ ∫ ω, (2 * ‖S2 N θ‖ ^ 2 + 2 * ‖S1 N θ ω‖ ^ 2) ∂P :=
          integral_mono hint_lhs ((integrable_const _).add ((hS1_int_ω N θ).const_mul 2)) hsq_le
      _ = 2 * ‖S2 N θ‖ ^ 2 + 2 * ∫ ω, ‖S1 N θ ω‖ ^ 2 ∂P := by
          rw [integral_add (integrable_const _) ((hS1_int_ω N θ).const_mul 2),
            integral_const, probReal_univ, one_smul, integral_const_mul]
  have hint_total : IntegrableOn
      (fun θ ↦ ∫ ω, ‖realSpectrumL2 M θ - realUnbiasedPeriodogram y (f N) N θ ω‖ ^ 2 ∂P)
      (torusCube d) := by
    have hS2_meas : AEStronglyMeasurable (S2 N) μT :=
      aestronglyMeasurable_matrix_of_entries (S2 N) fun q z ↦
        (hS2_mem_qz N q z).aestronglyMeasurable
    have hS1_prod : AEStronglyMeasurable (fun p : (Fin d → ℝ) × Ω ↦ S1 N p.1 p.2) (μT.prod P) := by
      have hrew_S1 : (fun p : (Fin d → ℝ) × Ω ↦ S1 N p.1 p.2) =
          ∑ k ∈ lambdaBox d (f N), fun p : (Fin d → ℝ) × Ω ↦
            fourierChar k p.1 • ((realCovLag M k).map Complex.ofReal -
              (realUnbiasedSampleCov y N k p.2).map Complex.ofReal) := by
        ext p; simp [S1, Finset.sum_apply]
      rw [hrew_S1]
      refine Finset.aestronglyMeasurable_sum (lambdaBox d (f N)) fun k _ ↦ ?_
      have h1 : AEStronglyMeasurable (fun p : (Fin d → ℝ) × Ω ↦ fourierChar k p.1) (μT.prod P) :=
        (continuous_fourierChar k).aestronglyMeasurable.comp_fst
      have h2 : AEStronglyMeasurable (fun p : (Fin d → ℝ) × Ω ↦
          (realCovLag M k).map Complex.ofReal -
            (realUnbiasedSampleCov y N k p.2).map Complex.ofReal) (μT.prod P) :=
        aestronglyMeasurable_matrix_of_entries _ fun q z ↦
          (((memLp_const _).sub (Complex.ofRealCLM.comp_memLp'
            (memLp_realUnbiasedSampleCov_entry_of_memLp4 hy4 N k q z))).aestronglyMeasurable
          ).comp_snd
      exact h1.smul h2
    have hprod_meas : AEStronglyMeasurable
        (fun p : (Fin d → ℝ) × Ω ↦ ‖S2 N p.1 + S1 N p.1 p.2‖ ^ 2) (μT.prod P) :=
      ((hS2_meas.comp_fst).add hS1_prod).norm.pow 2
    have hint_meas : AEStronglyMeasurable
        (fun θ ↦ ∫ ω, ‖realSpectrumL2 M θ - realUnbiasedPeriodogram y (f N) N θ ω‖ ^ 2 ∂P) μT := by
      simp_rw [hsplit]
      exact hprod_meas.integral_prod_right'
    refine (((hS2_int N).const_mul 2).add ((hS1_int_θ N).const_mul 2)).mono' hint_meas
      (ae_of_all _ fun θ ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]; exact hpt_θ θ
  have hrhs_int : IntegrableOn (fun θ ↦ 2 * ‖S2 N θ‖ ^ 2 + 2 * ∫ ω, ‖S1 N θ ω‖ ^ 2 ∂P)
      (torusCube d) := ((hS2_int N).const_mul 2).add ((hS1_int_θ N).const_mul 2)
  calc ∫ θ in torusCube d,
        ∫ ω, ‖realSpectrumL2 M θ - realUnbiasedPeriodogram y (f N) N θ ω‖ ^ 2 ∂P
      ≤ ∫ θ in torusCube d, (2 * ‖S2 N θ‖ ^ 2 + 2 * ∫ ω, ‖S1 N θ ω‖ ^ 2 ∂P) :=
        setIntegral_mono_on hint_total hrhs_int
          (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico) fun θ _ ↦ hpt_θ θ
    _ = 2 * (∫ θ in torusCube d, ‖S2 N θ‖ ^ 2) +
          2 * ∫ θ in torusCube d, ∫ ω, ‖S1 N θ ω‖ ^ 2 ∂P := by
        rw [integral_add ((hS2_int N).const_mul 2) ((hS1_int_θ N).const_mul 2),
          integral_const_mul, integral_const_mul]
    _ ≤ 2 * (∫ θ in torusCube d, ‖S2 N θ‖ ^ 2) +
          2 * ((2 * Real.pi) ^ d *
            (C * (((2 * (f N : ℝ) + 1) ^ (2 * d)) / ((N : ℝ) - (f N : ℝ)) ^ d))) := by
        have hconst_le : (∫ θ in torusCube d, ∫ ω, ‖S1 N θ ω‖ ^ 2 ∂P) ≤
            (2 * Real.pi) ^ d *
              (C * (((2 * (f N : ℝ) + 1) ^ (2 * d)) / ((N : ℝ) - (f N : ℝ)) ^ d)) := by
          have h := setIntegral_mono_on (hS1_int_θ N) (integrableOn_const (by
              rw [torusCube_def, volume_pi_pi]
              exact ENNReal.prod_ne_top fun _ _ ↦ by
                rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
            (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico) fun θ _ ↦ hN_S1 θ
          rwa [setIntegral_const, hvol, smul_eq_mul] at h
        linarith

/-- Remark 4 (`\eqref{eq:l2sys}`, lines 595--612 of `arXiv:2208.11980`) for the canonical
finite-energy limit field `realLinearFieldL2 P M e`: when `M ∈ ℓ²(ℤ^d)` and `R_k ∈ ℓ²(ℤ^d)`,
the $f$-truncated unbiased periodogram converges in $L^2(\mathbb{T}^d)$ mean square to
`realSpectrumL2 M`. -/
theorem remark3_l2_consistency {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hd : 0 < d)
    {M : (Fin d → ℤ) → Matrix (Fin m) (Fin p) ℝ} (hM : IsFiniteEnergy M)
    (hR2 : Summable fun k : Fin d → ℤ ↦ ‖realCovLag M k‖ ^ 2)
    {e : (Fin d → ℤ) → Ω → Fin p → ℝ} (he : IsStdGaussianWhiteNoiseField P e)
    {f : ℕ → ℕ} (hf : IsAdmissibleTruncation f) :
    Tendsto (fun N ↦ ∫ θ in torusCube d,
      ∫ ω, ‖realSpectrumL2 M θ -
        realUnbiasedPeriodogram (realLinearFieldL2 P M e) (f N) N θ ω‖ ^ 2 ∂P)
      atTop (𝓝 0) :=
  remark3_l2_consistency_of_lag_bound hd hR2 hf (realLinearFieldL2_memLp_four he M)
    (integral_norm_sq_sub_realUnbiasedSampleCov_realLinearFieldL2_le hM hR2 he)

end ParsevalAndL2

end

end Papers.arxiv_2208_11980
