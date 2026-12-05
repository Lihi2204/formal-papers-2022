module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seth Pettie, Dingyu Wang, "Simpler and
   Better Cardinality Estimators for HyperLogLog and PCSA", arXiv:2208.10578,
   https://arxiv.org/abs/2208.10578. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

/-!
# Scale-Invariance and `τ`-GRA Estimators (`arXiv:2208.10578`)

This module formalizes Section 2 (Definition 1) and Section 3 (Definition 3 and Theorem 1) of
Seth Pettie and Dingyu Wang, *Simpler and Better Cardinality Estimators for HyperLogLog and PCSA*
(`arXiv:2208.10578`).

## Main definitions

- `Papers.arxiv_2208_10578.IsScaleInvariant`: Definition 1 (`def:scale-invariance`,
  `main.tex:536-541`).
- `Papers.arxiv_2208_10578.IsTauScaleInvariant`: Definition 3 (`def:tau-scale-invariance`,
  `main.tex:677-679`).
- `Papers.arxiv_2208_10578.tGRAEstimatorStar` and `Papers.arxiv_2208_10578.tGRAEstimator`:
  unnormalized and bias-normalized `τ`-GRA estimators (`main.tex:684, 710`).

## Main results

- `IsScaleInvariant.integral_eq`, `IsScaleInvariant.variance_eq`,
  `IsScaleInvariant.normalized_unbiased`: moment consequences of scale-invariance
  (`main.tex:542-545`).
- `thm_tscale`: Theorem 1 (`thm:tscale`, `main.tex:681-687`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2208_10578

/-! ### Definitions 1 and 3: Scale-invariance and `τ`-scale-invariance -/

/-- Definition 1 (`def:scale-invariance`, `main.tex:536-541`): a family of estimators `E lam`
is scale-invariant if for every `lam > 0`, `E lam / lam` has the same distribution as `E 1`. -/
@[expose] def IsScaleInvariant {Ω : Type*} [MeasurableSpace Ω]
    (P : ℝ → Measure Ω) (E : ℝ → Ω → ℝ) : Prop :=
  ∀ lam : ℝ, 0 < lam → IdentDistrib (fun ω ↦ E lam ω / lam) (E 1) (P lam) (P 1)

/-- Definition 3 (`def:tau-scale-invariance`, `main.tex:677-679`): a family of `τ`-generalized
remaining areas `A lam` is `τ`-scale-invariant if for every `lam > 0`, `A lam` has the same
distribution as `lam ^ (-τ) * A 1`. -/
@[expose] def IsTauScaleInvariant {Ω : Type*} [MeasurableSpace Ω]
    (τ : ℝ) (P : ℝ → Measure Ω) (A : ℝ → Ω → ℝ) : Prop :=
  ∀ lam : ℝ, 0 < lam → IdentDistrib (A lam) (fun ω ↦ lam ^ (-τ) * A 1 ω) (P lam) (P 1)

/-- Unnormalized `τ`-GRA estimator `λ̂*_{τ;m} = ((1/m) ∑_{i=1}^m A^{(i)})^{-τ⁻¹}`
(`thm:tscale`, `main.tex:684`). -/
@[expose] noncomputable def tGRAEstimatorStar {Ω : Type*} (m : ℕ) (τ : ℝ)
    (X : Fin m → Ω → ℝ) (ω : Ω) : ℝ :=
  ((m : ℝ)⁻¹ * ∑ i : Fin m, X i ω) ^ (-τ⁻¹)

/-- Bias-normalized `τ`-GRA estimator `λ̂_{τ;m} = c^{τ⁻¹} * λ̂*_{τ;m}`
(`thm:asymp`, `main.tex:710`). -/
@[expose] noncomputable def tGRAEstimator {Ω : Type*} (m : ℕ) (τ c : ℝ)
    (X : Fin m → Ω → ℝ) (ω : Ω) : ℝ :=
  c ^ τ⁻¹ * tGRAEstimatorStar m τ X ω

/-- Pointwise congruence for `tGRAEstimatorStar`. -/
theorem tGRAEstimatorStar_congr {Ω : Type*} {m : ℕ} {τ : ℝ} {X Y : Fin m → Ω → ℝ} {ω : Ω}
    (h : ∀ i : Fin m, X i ω = Y i ω) :
    tGRAEstimatorStar m τ X ω = tGRAEstimatorStar m τ Y ω := by
  unfold tGRAEstimatorStar
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ h i

/-- Nonnegativity of `tGRAEstimatorStar` on nonnegative subsketch entries. -/
theorem tGRAEstimatorStar_nonneg {Ω : Type*} {m : ℕ} {τ : ℝ} {X : Fin m → Ω → ℝ} {ω : Ω}
    (hX : ∀ i : Fin m, 0 ≤ X i ω) :
    0 ≤ tGRAEstimatorStar m τ X ω := by
  unfold tGRAEstimatorStar
  exact Real.rpow_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
    (Finset.sum_nonneg fun i _ ↦ hX i)) _

/-- Evaluating `tGRAEstimatorStar` when all `m > 0` subsketches take the same value `c`. -/
theorem tGRAEstimatorStar_const {Ω : Type*} {m : ℕ} (hm : 0 < m) (τ c : ℝ)
    {X : Fin m → Ω → ℝ} {ω : Ω} (hX : ∀ i : Fin m, X i ω = c) :
    tGRAEstimatorStar m τ X ω = c ^ (-τ⁻¹) := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  unfold tGRAEstimatorStar
  rw [Finset.sum_congr rfl fun i _ ↦ hX i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, inv_mul_cancel_left₀ hmR]

/-- Homogeneity of `tGRAEstimatorStar` under positive scaling of all subsketch entries. -/
theorem tGRAEstimatorStar_const_mul {Ω : Type*} {m : ℕ} {τ s : ℝ} (hs : 0 ≤ s)
    {X : Fin m → Ω → ℝ} {ω : Ω} (hX : ∀ i : Fin m, 0 ≤ X i ω) :
    tGRAEstimatorStar m τ (fun i ω' ↦ s * X i ω') ω = s ^ (-τ⁻¹) * tGRAEstimatorStar m τ X ω := by
  have hsum_nn : 0 ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, X i ω :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)) (Finset.sum_nonneg fun i _ ↦ hX i)
  unfold tGRAEstimatorStar
  rw [← Finset.mul_sum, mul_left_comm (m : ℝ)⁻¹ s, Real.mul_rpow hs hsum_nn]

/-- Scaling relation between `tGRAEstimator` and `tGRAEstimatorStar`. -/
theorem tGRAEstimator_eq_rpow_mul_star {Ω : Type*} (m : ℕ) (τ c : ℝ)
    (X : Fin m → Ω → ℝ) (ω : Ω) :
    tGRAEstimator m τ c X ω = c ^ τ⁻¹ * tGRAEstimatorStar m τ X ω :=
  rfl

/-- Expectation of the bias-normalized estimator `tGRAEstimator` equals `c ^ τ⁻¹` times the
expectation of `tGRAEstimatorStar`. -/
theorem integral_tGRAEstimator {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (m : ℕ) (τ c : ℝ) (X : Fin m → Ω → ℝ) :
    ∫ ω, tGRAEstimator m τ c X ω ∂μ = c ^ τ⁻¹ * ∫ ω, tGRAEstimatorStar m τ X ω ∂μ := by
  unfold tGRAEstimator
  exact integral_const_mul _ _

/-! ### Basic consequences of Definition 1 (`main.tex:542-545`) -/

/-- Scale-invariance implies linear scaling of expectation: `𝔼[E_λ] = λ * 𝔼[E_1]`
(`main.tex:544`). -/
theorem IsScaleInvariant.integral_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : ℝ → Measure Ω} {E : ℝ → Ω → ℝ}
    (hE : IsScaleInvariant P E) {lam : ℝ} (hlam : 0 < lam) :
    ∫ ω, E lam ω ∂(P lam) = lam * ∫ ω, E 1 ω ∂(P 1) := by
  have h := (hE lam hlam).integral_eq
  rw [integral_div] at h
  have := congrArg (lam * ·) h
  simpa [mul_div_cancel₀ _ hlam.ne'] using this

/-- Dividing a scale-invariant estimator by `𝔼[E_1]` (when nonzero) yields a scale-invariant
unbiased estimator of `λ` (`main.tex:544-545`). -/
theorem IsScaleInvariant.normalized_unbiased {Ω : Type*} [MeasurableSpace Ω]
    {P : ℝ → Measure Ω} {E : ℝ → Ω → ℝ}
    (hE : IsScaleInvariant P E) (hμ : ∫ ω, E 1 ω ∂(P 1) ≠ 0) :
    IsScaleInvariant P (fun lam ω ↦ E lam ω / ∫ ω', E 1 ω' ∂(P 1)) ∧
      ∀ lam : ℝ, 0 < lam →
        ∫ ω, (E lam ω / ∫ ω', E 1 ω' ∂(P 1)) ∂(P lam) = lam := by
  set μ : ℝ := ∫ ω', E 1 ω' ∂(P 1)
  constructor
  · intro lam hlam
    have hcomp := (hE lam hlam).comp (measurable_id.div_const μ)
    have hleft : (fun ω ↦ E lam ω / μ / lam) = (fun x ↦ x / μ) ∘ fun ω ↦ E lam ω / lam := by
      ext ω; simp only [Function.comp_apply]; ring
    rw [hleft]
    exact hcomp
  · intro lam hlam
    rw [integral_div, hE.integral_eq hlam]
    exact mul_div_cancel_right₀ lam hμ

/-- Scale-invariance implies quadratic scaling of variance: `Var(E_λ) = λ² Var(E_1)`
(`main.tex:545`). -/
theorem IsScaleInvariant.variance_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : ℝ → Measure Ω} {E : ℝ → Ω → ℝ}
    (hE : IsScaleInvariant P E) {lam : ℝ} (hlam : 0 < lam) :
    variance (E lam) (P lam) = lam ^ 2 * variance (E 1) (P 1) := by
  have h := (hE lam hlam).variance_eq
  have hdiv : variance (fun ω ↦ E lam ω / lam) (P lam) =
      lam⁻¹ ^ 2 * variance (E lam) (P lam) := by
    have : (fun ω ↦ E lam ω / lam) = fun ω ↦ lam⁻¹ * E lam ω := by
      ext ω; rw [div_eq_inv_mul]
    rw [this, variance_const_mul]
  rw [hdiv] at h
  have hlam2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam.ne'
  calc
    variance (E lam) (P lam) = lam ^ 2 * (lam⁻¹ ^ 2 * variance (E lam) (P lam)) := by
      field_simp [hlam.ne']
    _ = lam ^ 2 * variance (E 1) (P 1) := by rw [h]

/-! ### Theorem 1 (`thm:tscale`, `main.tex:681-687`) -/

/-- Theorem 1 (`thm:tscale`, `main.tex:681-687`): if `A` is `τ`-scale-invariant and nonnegative
almost surely, then for any `m : ℕ`, `τ > 0`, and `m` i.i.d. copies `X lam` of `A lam`, the
estimator `λ̂*_{τ;m}` is scale-invariant. -/
theorem thm_tscale {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : ℝ → Measure Ω} {Q : ℝ → Measure Ω'}
    [∀ lam, IsProbabilityMeasure (Q lam)]
    {m : ℕ} {τ : ℝ} {A : ℝ → Ω → ℝ} {X : ℝ → Fin m → Ω' → ℝ}
    (hτ : 0 < τ)
    (hτ_inv : IsTauScaleInvariant τ P A)
    (hA_nn : ∀ᵐ ω ∂(P 1), 0 ≤ A 1 ω)
    (hX_indep : ∀ lam : ℝ, 0 < lam → iIndepFun (X lam) (Q lam))
    (hX_id : ∀ lam : ℝ, 0 < lam → ∀ i : Fin m, IdentDistrib (X lam i) (A lam) (Q lam) (P lam)) :
    IsScaleInvariant Q (fun lam ↦ tGRAEstimatorStar m τ (X lam)) := by
  intro lam hlam
  have hX_ae_lam : ∀ i : Fin m, AEMeasurable (X lam i) (Q lam) := fun i ↦
    (hX_id lam hlam i).aemeasurable_fst
  have hX_ae_1 : ∀ i : Fin m, AEMeasurable (X 1 i) (Q 1) := fun i ↦
    (hX_id 1 one_pos i).aemeasurable_fst
  have hX_scale_id : ∀ i : Fin m,
      IdentDistrib (X lam i) (fun ω ↦ lam ^ (-τ) * X 1 i ω) (Q lam) (Q 1) := fun i ↦
    (hX_id lam hlam i).trans
      ((hτ_inv lam hlam).trans ((hX_id 1 one_pos i).symm.comp (measurable_const.mul measurable_id)))
  have hX_scale_indep : iIndepFun (fun i ω ↦ lam ^ (-τ) * X 1 i ω) (Q 1) :=
    (hX_indep 1 one_pos).comp (fun _ x ↦ lam ^ (-τ) * x)
      (fun _ ↦ measurable_const.mul measurable_id)
  have hjoint : IdentDistrib (fun ω (i : Fin m) ↦ X lam i ω)
      (fun ω (i : Fin m) ↦ lam ^ (-τ) * X 1 i ω) (Q lam) (Q 1) := by
    have hX_ae_scale : ∀ i : Fin m, AEMeasurable (fun ω ↦ lam ^ (-τ) * X 1 i ω) (Q 1) := fun i ↦
      (measurable_const_mul (lam ^ (-τ))).comp_aemeasurable (hX_ae_1 i)
    have h1 := (iIndepFun_iff_map_fun_eq_pi_map hX_ae_lam).mp (hX_indep lam hlam)
    have h2 := (iIndepFun_iff_map_fun_eq_pi_map hX_ae_scale).mp hX_scale_indep
    refine ⟨AEMeasurable.of_eval hX_ae_lam, AEMeasurable.of_eval hX_ae_scale, ?_⟩
    rw [h1, h2]
    congr 1; funext i
    exact (hX_scale_id i).map_eq
  let g : (Fin m → ℝ) → ℝ := fun v ↦ (((m : ℝ)⁻¹ * ∑ i : Fin m, v i) ^ (-τ⁻¹)) / lam
  have hg_meas : Measurable g := by
    have hsum : Measurable fun v : Fin m → ℝ ↦ ∑ i : Fin m, v i :=
      Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
    exact ((measurable_const.mul hsum).pow_const (-τ⁻¹)).div_const lam
  have hcomp := hjoint.comp hg_meas
  have hX1_nn : ∀ᵐ ω ∂(Q 1), ∀ i : Fin m, 0 ≤ X 1 i ω := by
    rw [ae_all_iff]
    intro i
    have hid := hX_id 1 one_pos i
    have hzero : P 1 {ω | ¬ 0 ≤ A 1 ω} = 0 := by rwa [← ae_iff]
    have hmeas_set : MeasurableSet {x : ℝ | ¬ 0 ≤ x} := by
      have : {x : ℝ | ¬ 0 ≤ x} = Iio (0 : ℝ) := by ext x; simp [not_le]
      rw [this]; exact measurableSet_Iio
    have hpre : Q 1 {ω | ¬ 0 ≤ X 1 i ω} = 0 := by
      have h1 : Q 1 ((X 1 i) ⁻¹' {x : ℝ | ¬ 0 ≤ x}) = P 1 ((A 1) ⁻¹' {x : ℝ | ¬ 0 ≤ x}) :=
        hid.measure_mem_eq hmeas_set
      simpa [Set.preimage] using h1.trans hzero
    rwa [ae_iff]
  refine hcomp.trans (IdentDistrib.of_ae_eq hcomp.aemeasurable_snd ?_)
  filter_upwards [hX1_nn] with ω hω
  simp only [Function.comp_apply, g, tGRAEstimatorStar]
  have hsum_nn : 0 ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, X 1 i ω :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)) (Finset.sum_nonneg fun i _ ↦ hω i)
  have hfactor : (m : ℝ)⁻¹ * ∑ i : Fin m, lam ^ (-τ) * X 1 i ω =
      lam ^ (-τ) * ((m : ℝ)⁻¹ * ∑ i : Fin m, X 1 i ω) := by
    rw [← Finset.mul_sum]; ring
  rw [hfactor, Real.mul_rpow (Real.rpow_pos_of_pos hlam _).le hsum_nn,
    ← Real.rpow_mul hlam.le]
  have hexp : -τ * -τ⁻¹ = 1 := by field_simp [hτ.ne']
  rw [hexp, Real.rpow_one, mul_div_cancel_left₀ _ hlam.ne']

end Papers.arxiv_2208_10578
