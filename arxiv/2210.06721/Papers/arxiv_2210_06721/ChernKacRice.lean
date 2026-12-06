module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Daniel Abreu, "Local maxima of white
   noise spectrograms and Gaussian Entire Functions", arXiv:2210.06721v1,
   https://arxiv.org/abs/2210.06721, DOI: https://doi.org/10.1007/s00041-022-09979-7. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_06721.ChernHessian
public import Papers.arxiv_2210_06721.GaussianJetLaws
public import Papers.arxiv_2210_06721.PlanarKacRice

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Almost-Sure Chern Regularity, Proposition 1, and Weighted Planar Kac–Rice Engine

This module formalizes the almost-sure Bulinskaya regularity, Proposition 1, weighted Chern
Kac–Rice identity, and planar radial Gaussian integration primitives from Luis Daniel Abreu,
*Local maxima of white noise spectrograms and Gaussian Entire Functions* (`arXiv:2210.06721v1`),
under standard Lean axioms only:

1. **Almost-sure Bulinskaya regularity and Proposition 1**: simplicity of zeros of `gef a` and
   `deriv (gef a)`, nondegeneracy and local finiteness of Chern critical points
   `chernRaise (gef a) z = 0`, and the a.s. classification of local minima, local maxima, and
   saddle points of `weightedModSq (gef a)`.
2. **Weighted Kac–Rice formula for `chernRaise (gef a)`**: exact expectation identity
   `lintegral_tsum_chernCrit_eq` over `Fin 2 → ℂ` for measurable test functions `Φ`.
3. **Planar radial Gaussian integration primitives**: `lintegral_complex_radial`,
   `lintegral_fin2_complex_radial`, `lintegral_Ioi_exp_neg_mul`,
   `lintegral_Ioi_mul_exp_neg_mul`, and `lintegral_Ioi_Ioi_sub_exp`.

## Source correspondence

* Section 3 & Section 4.1 (`21136FIN.tex:433-440, 719-776`): `ae_regular_zeros_gef`,
  `ae_simple_zeros_gef`, `ae_nondegenerate_chernCrit_gef`, `ae_finite_chernCrit_of_isCompact`,
  `ae_proposition1_gef`.
* Section 4.2 (`21136FIN.tex:783-1075`): `lintegral_tsum_chernCrit_eq`,
  `lintegral_complex_radial`, `lintegral_fin2_complex_radial`, `lintegral_Ioi_Ioi_sub_exp`.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open TauCeti TauCeti.Probability
open scoped ComplexConjugate ComplexOrder ENNReal NNReal BigOperators Matrix

namespace Papers.arxiv_2210_06721

/-! ### 1. Shared Counting, Splitting, and Measure Helpers -/

private def truncH (H : (ℕ → ℂ) → ℂ → ℂ) (υ : ℕ → ℂ) (z : ℂ) : ℂ :=
  @ite _ (IsTemperedSeq υ) (Classical.propDecidable _) (H υ z) 0

private lemma truncH_of_pos {H : (ℕ → ℂ) → ℂ → ℂ} {υ : ℕ → ℂ} (hυ : IsTemperedSeq υ) :
    truncH H υ = H υ := funext fun _ ↦ by
  classical
  exact ite_eq_left_iff.mpr fun h ↦ absurd hυ h

private lemma truncH_of_neg {H : (ℕ → ℂ) → ℂ → ℂ} {υ : ℕ → ℂ} (hυ : ¬ IsTemperedSeq υ) :
    truncH H υ = fun _ ↦ 0 := funext fun _ ↦ by
  classical
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hυ

private lemma measurable_truncH {H : (ℕ → ℂ) → ℂ → ℂ}
    (hH_meas : ∀ z, Measurable (fun υ ↦ H υ z)) (z : ℂ) :
    Measurable (fun υ ↦ truncH H υ z) := by
  classical
  exact Measurable.ite measurableSet_isTemperedSeq (hH_meas z) measurable_const

private lemma contDiffOn_truncH {H : (ℕ → ℂ) → ℂ → ℂ} {U : Set ℂ}
    (hH_sm : ∀ υ, IsTemperedSeq υ → ContDiffOn ℝ 1 (H υ) U) (υ : ℕ → ℂ) :
    ContDiffOn ℝ 1 (truncH H υ) U := by
  by_cases hυ : IsTemperedSeq υ
  · rw [truncH_of_pos hυ]; exact hH_sm υ hυ
  · rw [truncH_of_neg hυ]; exact contDiffOn_const

private lemma contDiffOn_one_of_top {f : ℂ → ℂ} {U : Set ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiffOn ℝ 1 f U :=
  (hf.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))).contDiffOn

private lemma det_fderiv_of_differentiableAt_complex {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) :
    (fderiv ℝ f z).det = ‖deriv f z‖ ^ 2 := by
  rw [← complexJacobian_eq_det_fderiv, Complex.complexJacobian_apply,
    Complex.planarWirtingerDeriv_of_differentiableAt hf,
    Complex.planarWirtingerDerivBar_of_differentiableAt hf, norm_zero, zero_pow two_ne_zero,
    sub_zero]

private lemma det_fderiv_zero_fun (z : ℂ) : (fderiv ℝ (fun _ : ℂ ↦ (0 : ℂ)) z).det = 0 := by
  rw [det_fderiv_of_differentiableAt_complex (differentiableAt_const (0 : ℂ))]; simp

/-- Summing `1 : ℝ≥0∞` over a subtype `↑A` recovers `A.encard`. -/
theorem tsum_one_coe_eq_encard (A : Set ℂ) : (∑' _ : ↑A, (1 : ℝ≥0∞)) = A.encard := by
  classical
  by_cases hfin : A.Finite
  · have : Fintype ↑A := hfin.fintype
    have hnat : ∀ n : ℕ, ((n : ℕ∞).toENNReal) = (n : ℝ≥0∞) := fun n ↦ by
      induction n with
      | zero => simp
      | succ k ih => simp [ih]
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Set.encard_eq_coe_toFinset_card A, Set.toFinset_card A, hnat]
  · have : Infinite ↑A := Set.infinite_coe_iff.mpr hfin
    rw [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero, Set.Infinite.encard_eq hfin,
      ENat.toENNReal_top]

/-- Summing the indicator of `B` over `↑A` recovers `(A ∩ B).encard`. -/
theorem tsum_indicator_one_coe_eq_encard (A B : Set ℂ) :
    (∑' z : ↑A, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) z.1) = (A ∩ B).encard := by
  classical
  rw [← tsum_one_coe_eq_encard (A ∩ B),
    tsum_subtype A (fun z ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) z),
    tsum_subtype (A ∩ B) (fun _ ↦ (1 : ℝ≥0∞))]
  refine tsum_congr fun z ↦ ?_
  by_cases hA : z ∈ A <;> by_cases hB : z ∈ B <;> simp [Set.indicator, hA, hB]

private lemma tsum_union_disjoint_coe {A B : Set ℂ} (hdisj : Disjoint A B) (f : ℂ → ℝ≥0∞) :
    (∑' z : ↑(A ∪ B), f z.1) = (∑' z : ↑A, f z.1) + (∑' z : ↑B, f z.1) := by
  classical
  rw [tsum_subtype (A ∪ B) f, tsum_subtype A f, tsum_subtype B f, ← tsum_add]
  refine tsum_congr fun z ↦ ?_
  by_cases hA : z ∈ A
  · simp [Set.indicator, hA, Set.disjoint_left.mp hdisj hA]
  · by_cases hB : z ∈ B <;> simp [Set.indicator, hA, hB]

private lemma tsum_insertCoord_split' {j : ℕ} {a : ℕ → ℂ} {φ : ℕ → ℂ}
    (hsum : Summable (fun k : ℕ ↦ a k * φ k)) :
    ∑' k : ℕ, a k * φ k = a j * φ j + ∑' k : ℕ, insertCoord j 0 (dropCoord j a) k * φ k := by
  have hzero : Summable (fun k : ℕ ↦ if k = j then a j * φ j else 0) :=
    (hasSum_ite_eq j (a j * φ j)).summable
  have hterm : ∀ k : ℕ, a k * φ k =
      (if k = j then a j * φ j else 0) + insertCoord j 0 (dropCoord j a) k * φ k := fun k ↦ by
    simp only [insertCoord_apply, dropCoord_apply]
    by_cases hkj : k = j
    · subst hkj; simp
    · by_cases hlt : k < j
      · simp [hkj, hlt]
      · have h1 : ¬(k - 1 < j) := by omega
        have h2 : k - 1 + 1 = k := by omega
        simp [hkj, hlt, h1, h2]
  have hrem : Summable (fun k : ℕ ↦ insertCoord j 0 (dropCoord j a) k * φ k) :=
    (hsum.sub hzero).congr fun k ↦ by rw [hterm k]; ring
  rw [show (fun k ↦ a k * φ k) = _ from funext hterm, hzero.tsum_add hrem, tsum_ite_eq]

private lemma measurable_tsum_complex' {α : Type*} [MeasurableSpace α] {u : ℕ → α → ℂ}
    (hu : ∀ k : ℕ, Measurable (u k)) :
    Measurable (fun x : α ↦ ∑' k : ℕ, u k x) := by
  classical
  let S : Set α := {x : α | Summable (fun k : ℕ ↦ u k x)}
  have hS : MeasurableSet S := by
    have heq : S =
        ⋃ M : ℕ, ⋂ N : ℕ, {x : α | ∑ k ∈ Finset.range N, ‖u k x‖ ≤ (M : ℝ)} := by
      ext x; simp only [S, mem_ofPred_eq, mem_iUnion, mem_iInter]; rw [← summable_norm_iff]
      exact ⟨fun hx ↦ let ⟨M, hM⟩ := exists_nat_ge (∑' k : ℕ, ‖u k x‖)
        ⟨M, fun N ↦ (hx.sum_le_tsum (Finset.range N) (fun _ _ ↦ norm_nonneg _)).trans hM⟩,
        fun ⟨_, hM⟩ ↦ summable_of_sum_range_le (fun _ ↦ norm_nonneg _) hM⟩
    rw [heq]
    exact MeasurableSet.iUnion fun M ↦ MeasurableSet.iInter fun N ↦
      (Finset.measurable_sum _ fun k _ ↦ continuous_norm.measurable.comp (hu k))
        isClosed_Iic.measurableSet
  let s : ℕ → α → ℂ := fun N x ↦ if x ∈ S then ∑ k ∈ Finset.range N, u k x else 0
  have hs_meas : ∀ N : ℕ, Measurable (s N) := fun N ↦
    Measurable.ite hS (Finset.measurable_sum _ fun k _ ↦ hu k) measurable_const
  refine measurable_of_tendsto_metrizable hs_meas (tendsto_pi_nhds.mpr fun x ↦ ?_)
  by_cases hx : x ∈ S
  · simpa only [s, hx, ite_true] using hx.hasSum.tendsto_sum_nat
  · have hfx : (fun N ↦ s N x) = fun _ ↦ 0 :=
      funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hx
    rw [hfx, tsum_eq_zero_of_not_summable hx]; exact tendsto_const_nhds

private lemma hasLaw_comp_equiv_properComplexGaussian {Ω ι κ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {Z : Ω → κ → ℂ} {C : Matrix κ κ ℂ}
    (hZ : HasLaw Z (properComplexGaussianMeasure 0 C) P) (hC : C.PosSemidef) (e : ι ≃ κ) :
    HasLaw (fun ω i ↦ Z ω (e i)) (properComplexGaussianMeasure 0 (C.submatrix e e)) P := by
  let L : Matrix ι κ ℂ := Matrix.of fun i j ↦ if e i = j then 1 else 0
  have haff := hZ.affine_properComplexGaussianMeasure hC L 0
  have hfun : (fun ω ↦ L *ᵥ Z ω + 0) = fun ω i ↦ Z ω (e i) := by
    funext ω i; simp [L, Matrix.mulVec, dotProduct]
  have hcov : L * C * Lᴴ = C.submatrix e e := by
    ext i j; simp [L, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply]
  rwa [hfun, hcov, Matrix.mulVec_zero, add_zero] at haff

private def equivUnitFin2 : Unit ⊕ Fin 2 ≃ Fin 3 where
  toFun
    | Sum.inl () => 0
    | Sum.inr i => i.succ
  invFun i := if h : i = 0 then Sum.inl () else Sum.inr (i.pred h)
  left_inv x := by
    rcases x with ⟨⟩ | i
    · rfl
    · fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private lemma ofReal_exp_neg_half_sq_ne_zero (z : ℂ) :
    ((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'

/-! ### 2. Almost-Sure Bulinskaya Regularity and Proposition 1 -/

/-- Almost surely under `whiteNoiseMeasure`, every zero of `gef a` is simple
(`deriv (gef a) z ≠ 0`), the zero set is countable, and its intersection with every compact set
is finite. -/
theorem ae_regular_zeros_gef :
    ∀ᵐ a ∂whiteNoiseMeasure,
      (∀ z : ℂ, gef a z = 0 → deriv (gef a) z ≠ 0) ∧
      {z : ℂ | gef a z = 0}.Countable ∧
      (∀ K : Set ℂ, IsCompact K → (K ∩ {z : ℂ | gef a z = 0}).Finite) := by
  have hreg := ae_regular_zeros_of_shift (P := whiteNoiseMeasure)
    (X := fun a : ℕ → ℂ ↦ a 0) (T := dropCoord 0)
    (measurable_pi_apply 0).aemeasurable (measurable_dropCoord 0).aemeasurable
    (indepFun_eval_dropCoord 0)
    ((hasLaw_eval_whiteNoiseMeasure 0).map_eq ▸ stdComplexGaussianMeasure_ac_volume)
    (U := Set.univ) isOpen_univ (ψ := fun _ ↦ (1 : ℂ)) contDiffOn_const
    (fun _ _ ↦ one_ne_zero) (measurable_truncH measurable_gefSplitH0)
    (contDiffOn_truncH fun _ hυ ↦ contDiffOn_one_of_top (contDiff_gefSplitH0 hυ))
  filter_upwards [ae_isTemperedSeq_whiteNoiseMeasure, hreg] with a ha ⟨hdet, hcnt, hfin⟩
  have heq : shiftField (fun _ ↦ (1 : ℂ)) (fun b : ℕ → ℂ ↦ b 0) (truncH gefSplitH0)
      (dropCoord 0) a = gef a := funext fun z ↦ by
    rw [shiftField_apply, one_mul, truncH_of_pos (isTemperedSeq_dropCoord (j := 0) ha)]
    exact (gef_split_zero ha z).symm
  refine ⟨fun z hz ↦ ?_, ?_, fun K hK ↦ ?_⟩
  · have hdet_z : (fderiv ℝ (gef a) z).det ≠ 0 := by
      have h1 := (hdet z trivial (by rw [heq]; exact hz)).2; rwa [heq] at h1
    rw [det_fderiv_of_differentiableAt_complex (differentiable_gef ha z)] at hdet_z
    exact norm_ne_zero_iff.mp (fun h0 ↦ hdet_z (by simp [h0]))
  · rw [heq, univ_inter] at hcnt; exact hcnt
  · rw [heq] at hfin; exact hfin K hK (subset_univ K)

/-- Almost surely under `whiteNoiseMeasure`, every zero of `gef a` is simple. -/
theorem ae_simple_zeros_gef :
    ∀ᵐ a ∂whiteNoiseMeasure, ∀ z : ℂ, gef a z = 0 → deriv (gef a) z ≠ 0 :=
  ae_regular_zeros_gef.mono fun _ h ↦ h.1

/-- Almost surely under `whiteNoiseMeasure`, every Chern critical point `chernRaise (gef a) z = 0`
is nondegenerate (`chernHessianDet (gef a) z ≠ 0`), countable globally, and finite on every
compact subset of `ℂ`. -/
theorem ae_regular_chernCrit_gef :
    ∀ᵐ a ∂whiteNoiseMeasure,
      (∀ z : ℂ, chernRaise (gef a) z = 0 → chernHessianDet (gef a) z ≠ 0) ∧
      {z : ℂ | chernRaise (gef a) z = 0}.Countable ∧
      (∀ K : Set ℂ, IsCompact K → (K ∩ {z : ℂ | chernRaise (gef a) z = 0}).Finite) := by
  let U₁ : Set ℂ := Metric.ball (0 : ℂ) (3 / 4)
  let U₀ : Set ℂ := {w : ℂ | (1 : ℝ) / 2 < ‖w‖}
  let ψ₁ : ℂ → ℂ := fun z ↦ 1 - ((‖z‖ ^ 2 : ℝ) : ℂ)
  let ψ₀ : ℂ → ℂ := fun z ↦ -conj z
  have hψ₁_sm : ContDiffOn ℝ 1 ψ₁ U₁ := contDiffOn_one_of_top (by
    rw [show ψ₁ = fun z ↦ 1 - z * conj z from funext fun z ↦ by
      simp [ψ₁, Complex.mul_conj', Complex.ofReal_pow]]
    exact contDiff_const.sub (contDiff_id.mul Complex.conjCLE.contDiff))
  have hψ₀_sm : ContDiffOn ℝ 1 ψ₀ U₀ := contDiffOn_one_of_top Complex.conjCLE.contDiff.neg
  have hψ₀_ne : ∀ z ∈ U₀, ψ₀ z ≠ 0 := fun z hz ↦ by
    have hz0 : z ≠ 0 := fun h ↦ by
      change (1 : ℝ) / 2 < ‖z‖ at hz; rw [h, norm_zero] at hz; norm_num at hz
    exact neg_ne_zero.mpr (by simpa using hz0)
  have hreg1 := ae_regular_zeros_of_shift (P := whiteNoiseMeasure)
    (X := fun a : ℕ → ℂ ↦ a 1) (T := dropCoord 1)
    (measurable_pi_apply 1).aemeasurable (measurable_dropCoord 1).aemeasurable
    (indepFun_eval_dropCoord 1)
    ((hasLaw_eval_whiteNoiseMeasure 1).map_eq ▸ stdComplexGaussianMeasure_ac_volume)
    Metric.isOpen_ball (ψ := ψ₁) hψ₁_sm (fun z hz ↦ one_sub_norm_sq_ne_zero_of_mem_ball hz)
    (measurable_truncH measurable_chernSplitH1)
    (contDiffOn_truncH fun _ hυ ↦ contDiffOn_chernSplitH1 hυ)
  have hreg0 := ae_regular_zeros_of_shift (P := whiteNoiseMeasure)
    (X := fun a : ℕ → ℂ ↦ a 0) (T := dropCoord 0)
    (measurable_pi_apply 0).aemeasurable (measurable_dropCoord 0).aemeasurable
    (indepFun_eval_dropCoord 0)
    ((hasLaw_eval_whiteNoiseMeasure 0).map_eq ▸ stdComplexGaussianMeasure_ac_volume)
    (isOpen_lt continuous_const continuous_norm) (ψ := ψ₀) hψ₀_sm hψ₀_ne
    (measurable_truncH measurable_chernSplitH0)
    (contDiffOn_truncH fun _ hυ ↦ contDiffOn_chernSplitH0 hυ)
  filter_upwards [ae_isTemperedSeq_whiteNoiseMeasure, hreg1, hreg0] with a ha h1 h0
  have heq1 : ∀ w ∈ U₁, shiftField ψ₁ (fun b : ℕ → ℂ ↦ b 1) (truncH chernSplitH1)
      (dropCoord 1) a w = chernRaise (gef a) w := fun w hw ↦ by
    rw [shiftField_apply, truncH_of_pos (isTemperedSeq_dropCoord (j := 1) ha)]
    exact (chernRaise_gef_split_one ha hw).symm
  have heq0 : ∀ w ∈ U₀, shiftField ψ₀ (fun b : ℕ → ℂ ↦ b 0) (truncH chernSplitH0)
      (dropCoord 0) a w = chernRaise (gef a) w := fun w hw ↦ by
    rw [shiftField_apply, truncH_of_pos (isTemperedSeq_dropCoord (j := 0) ha)]
    exact (chernRaise_gef_split_zero ha hw).symm
  have hsub1 : ∀ A ⊆ U₁, A ∩ {z : ℂ | chernRaise (gef a) z = 0} =
      A ∩ (shiftField ψ₁ (fun b : ℕ → ℂ ↦ b 1) (truncH chernSplitH1)
        (dropCoord 1) a) ⁻¹' {0} := fun A hAU ↦ by
    ext z; simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
    exact and_congr_right fun hz ↦ by rw [heq1 z (hAU hz)]
  have hsub0 : ∀ A ⊆ U₀, A ∩ {z : ℂ | chernRaise (gef a) z = 0} =
      A ∩ (shiftField ψ₀ (fun b : ℕ → ℂ ↦ b 0) (truncH chernSplitH0)
        (dropCoord 0) a) ⁻¹' {0} := fun A hAU ↦ by
    ext z; simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
    exact and_congr_right fun hz ↦ by rw [heq0 z (hAU hz)]
  refine ⟨fun z hz ↦ ?_, ?_, fun K hK ↦ ?_⟩
  · by_cases hz1 : z ∈ U₁
    · have hev : shiftField ψ₁ (fun b : ℕ → ℂ ↦ b 1) (truncH chernSplitH1) (dropCoord 1) a =ᶠ[𝓝 z]
          chernRaise (gef a) :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz1) heq1
      have hdet := (h1.1 z hz1 (by rw [hev.eq_of_nhds]; exact hz)).2
      rw [hev.fderiv_eq, ← complexJacobian_eq_det_fderiv,
        complexJacobian_chernRaise_at_crit hz] at hdet
      exact neg_ne_zero.mp hdet
    · have hz0 : z ∈ U₀ := by
        change (1 : ℝ) / 2 < ‖z‖
        linarith [not_lt.mp (by simpa [U₁, Metric.mem_ball] using hz1)]
      have hev : shiftField ψ₀ (fun b : ℕ → ℂ ↦ b 0) (truncH chernSplitH0) (dropCoord 0) a =ᶠ[𝓝 z]
          chernRaise (gef a) :=
        Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hz0) heq0
      have hdet := (h0.1 z hz0 (by rw [hev.eq_of_nhds]; exact hz)).2
      rw [hev.fderiv_eq, ← complexJacobian_eq_det_fderiv,
        complexJacobian_chernRaise_at_crit hz] at hdet
      exact neg_ne_zero.mp hdet
  · have huniv : {z : ℂ | chernRaise (gef a) z = 0} =
        (U₁ ∩ {z : ℂ | chernRaise (gef a) z = 0}) ∪
          (U₀ ∩ {z : ℂ | chernRaise (gef a) z = 0}) := by
      ext z; simp only [mem_ofPred_eq, mem_union, mem_inter_iff]
      by_cases hz1 : z ∈ U₁
      · exact ⟨fun hz ↦ Or.inl ⟨hz1, hz⟩, fun h ↦ h.elim And.right And.right⟩
      · have hz0 : z ∈ U₀ := by
          change (1 : ℝ) / 2 < ‖z‖
          linarith [not_lt.mp (by simpa [U₁, Metric.mem_ball] using hz1)]
        exact ⟨fun hz ↦ Or.inr ⟨hz0, hz⟩, fun h ↦ h.elim And.right And.right⟩
    rw [huniv, hsub1 U₁ Subset.rfl, hsub0 U₀ Subset.rfl]
    exact h1.2.1.union h0.2.1
  · let K₁ : Set ℂ := K ∩ Metric.closedBall (0 : ℂ) (5 / 8)
    let K₀ : Set ℂ := K \ Metric.ball (0 : ℂ) (5 / 8)
    have hK₁_comp : IsCompact K₁ := hK.inter_right Metric.isClosed_closedBall
    have hK₁_sub : K₁ ⊆ U₁ := fun z hz ↦ by
      rw [Metric.mem_ball]; exact (Metric.mem_closedBall.mp hz.2).trans_lt (by norm_num)
    have hK₀_comp : IsCompact K₀ := hK.diff Metric.isOpen_ball
    have hK₀_sub : K₀ ⊆ U₀ := fun z hz ↦ by
      change (1 : ℝ) / 2 < ‖z‖
      linarith [not_lt.mp (by simpa [Metric.mem_ball] using hz.2)]
    have hK_cov : K ∩ {z : ℂ | chernRaise (gef a) z = 0} ⊆
        (K₁ ∩ {z : ℂ | chernRaise (gef a) z = 0}) ∪
          (K₀ ∩ {z : ℂ | chernRaise (gef a) z = 0}) := fun z ⟨hzK, hzc⟩ ↦ by
      by_cases hz58 : z ∈ Metric.ball (0 : ℂ) (5 / 8)
      · exact Or.inl ⟨⟨hzK, Metric.ball_subset_closedBall hz58⟩, hzc⟩
      · exact Or.inr ⟨⟨hzK, hz58⟩, hzc⟩
    refine Set.Finite.subset (Set.Finite.union ?_ ?_) hK_cov
    · rw [hsub1 K₁ hK₁_sub]; exact h1.2.2 K₁ hK₁_comp hK₁_sub
    · rw [hsub0 K₀ hK₀_sub]; exact h0.2.2 K₀ hK₀_comp hK₀_sub

/-- Almost surely under `whiteNoiseMeasure`, every Chern critical point `chernRaise (gef a) z = 0`
is nondegenerate (`chernHessianDet (gef a) z ≠ 0`). -/
theorem ae_nondegenerate_chernCrit_gef :
    ∀ᵐ a ∂whiteNoiseMeasure, ∀ z : ℂ, chernRaise (gef a) z = 0 → chernHessianDet (gef a) z ≠ 0 :=
  ae_regular_chernCrit_gef.mono fun _ h ↦ h.1

/-- Almost surely under `whiteNoiseMeasure`, `chernRaise (gef a)` has finitely many zeros in every
compact set `K : Set ℂ`. -/
theorem ae_finite_chernCrit_of_isCompact {K : Set ℂ} (hK : IsCompact K) :
    ∀ᵐ a ∂whiteNoiseMeasure, (K ∩ {z : ℂ | chernRaise (gef a) z = 0}).Finite :=
  ae_regular_chernCrit_gef.mono fun _ h ↦ h.2.2 K hK

/-- Almost surely under `whiteNoiseMeasure`, `chernRaise (gef a)` has finitely many zeros in every
bounded set `S : Set ℂ`. -/
theorem ae_finite_chernCrit_of_isBounded {S : Set ℂ} (hS : Bornology.IsBounded S) :
    ∀ᵐ a ∂whiteNoiseMeasure, (S ∩ {z : ℂ | chernRaise (gef a) z = 0}).Finite :=
  (ae_finite_chernCrit_of_isCompact hS.isCompact_closure).mono fun _ ha ↦
    ha.subset (inter_subset_inter_left _ subset_closure)

/-- Almost surely under `whiteNoiseMeasure`, every holomorphic critical point `deriv (gef a) z = 0`
is simple (`deriv (deriv (gef a)) z ≠ 0`). -/
theorem ae_simple_holCrit_gef :
    ∀ᵐ a ∂whiteNoiseMeasure, ∀ z : ℂ, deriv (gef a) z = 0 → deriv (deriv (gef a)) z ≠ 0 := by
  have hreg := ae_regular_zeros_of_shift (P := whiteNoiseMeasure)
    (X := fun a : ℕ → ℂ ↦ a 1) (T := dropCoord 1)
    (measurable_pi_apply 1).aemeasurable (measurable_dropCoord 1).aemeasurable
    (indepFun_eval_dropCoord 1)
    ((hasLaw_eval_whiteNoiseMeasure 1).map_eq ▸ stdComplexGaussianMeasure_ac_volume)
    (U := Set.univ) isOpen_univ (ψ := fun _ ↦ (1 : ℂ)) contDiffOn_const
    (fun _ _ ↦ one_ne_zero) (measurable_truncH measurable_holDerivSplitH1)
    (contDiffOn_truncH fun _ hυ ↦ contDiffOn_one_of_top (contDiff_holDerivSplitH1 hυ))
  filter_upwards [ae_isTemperedSeq_whiteNoiseMeasure, hreg] with a ha h1 z hz
  have heq : shiftField (fun _ ↦ (1 : ℂ)) (fun b : ℕ → ℂ ↦ b 1) (truncH holDerivSplitH1)
      (dropCoord 1) a = deriv (gef a) := funext fun w ↦ by
    rw [shiftField_apply, one_mul, truncH_of_pos (isTemperedSeq_dropCoord (j := 1) ha)]
    exact (deriv_gef_split_one ha w).symm
  have hdet : (fderiv ℝ (deriv (gef a)) z).det ≠ 0 := by
    have hd := (h1.1 z trivial (by rw [heq]; exact hz)).2; rwa [heq] at hd
  rw [det_fderiv_of_differentiableAt_complex ((differentiable_gef ha).deriv z)] at hdet
  exact norm_ne_zero_iff.mp (fun h0 ↦ hdet (by simp [h0]))

/-- Almost-sure Proposition 1 for the planar GEF `gef a`: classifies all local minima, non-minimal
critical points, local maxima, and saddle points of `weightedModSq (gef a)`. -/
theorem ae_proposition1_gef :
    ∀ᵐ a ∂whiteNoiseMeasure, ∀ z : ℂ,
      (IsLocalMin (weightedModSq (gef a)) z ↔ gef a z = 0) ∧
      (IsLocalMin (weightedModSq (gef a)) z → chernRaise (gef a) z ≠ 0) ∧
      ((fderiv ℝ (weightedModSq (gef a)) z = 0 ∧ ¬ IsLocalMin (weightedModSq (gef a)) z) ↔
        chernRaise (gef a) z = 0) ∧
      (IsLocalMax (weightedModSq (gef a)) z ↔
        (chernRaise (gef a) z = 0 ∧ 0 < chernHessianDet (gef a) z)) ∧
      (IsSaddlePoint (weightedModSq (gef a)) z ↔
        (chernRaise (gef a) z = 0 ∧ chernHessianDet (gef a) z < 0)) := by
  filter_upwards [ae_isTemperedSeq_whiteNoiseMeasure, ae_simple_zeros_gef,
    ae_nondegenerate_chernCrit_gef] with a ha hsimp hnondeg z
  have hF := differentiable_gef ha
  refine ⟨isLocalMin_weightedModSq_iff_eq_zero hF z,
    chernRaise_ne_zero_of_isLocalMin_weightedModSq hF hsimp,
    fderiv_weightedModSq_eq_zero_and_not_isLocalMin_iff hF hsimp z, ?_, ?_⟩
  · refine ⟨fun hmax ↦ ?_,
        fun ⟨hc, hpos⟩ ↦ isLocalMax_weightedModSq_of_chernHessianDet_pos hF hc hpos⟩
    have hz_ne : gef a z ≠ 0 := fun hz0 ↦ by
      have hev : gef a =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
        filter_upwards [hmax] with w hw
        have h0 : weightedModSq (gef a) z = 0 := by
          rw [weightedModSq_apply, hz0, norm_zero, zero_pow two_ne_zero, zero_mul]
        have hnn : 0 ≤ weightedModSq (gef a) w := by rw [weightedModSq_apply]; positivity
        have hweq : weightedModSq (gef a) w = 0 := le_antisymm (h0 ▸ hw) hnn
        rw [weightedModSq_apply, mul_eq_zero, sq_eq_zero_iff, norm_eq_zero] at hweq
        exact hweq.resolve_right (Real.exp_ne_zero _)
      exact hsimp z hz0 (by rw [hev.deriv_eq]; simp)
    have hc : chernRaise (gef a) z = 0 :=
      (fderiv_weightedModSq_eq_zero_iff hF hz_ne).mp hmax.fderiv_eq_zero
    refine ⟨hc, (lt_or_gt_of_ne (hnondeg z hc)).resolve_left fun hneg ↦ ?_⟩
    exact (isSaddlePoint_iff.mp
      (isSaddlePoint_weightedModSq_of_chernHessianDet_neg hF hz_ne hc hneg)).2.1 hmax
  · refine ⟨fun hsadd ↦ ?_, fun ⟨hc, hneg⟩ ↦ ?_⟩
    · rw [isSaddlePoint_iff] at hsadd
      have hc : chernRaise (gef a) z = 0 :=
        (fderiv_weightedModSq_eq_zero_and_not_isLocalMin_iff hF hsimp z).mp ⟨hsadd.1, hsadd.2.2⟩
      refine ⟨hc, (lt_or_gt_of_ne (hnondeg z hc)).resolve_right fun hpos ↦ ?_⟩
      exact hsadd.2.1 (isLocalMax_weightedModSq_of_chernHessianDet_pos hF hc hpos)
    · have hz_ne : gef a z ≠ 0 := (isLocalMin_weightedModSq_iff_eq_zero hF z).not.mp
        ((fderiv_weightedModSq_eq_zero_and_not_isLocalMin_iff hF hsimp z).mpr hc).2
      exact isSaddlePoint_weightedModSq_of_chernHessianDet_neg hF hz_ne hc hneg

/-! ### 3. Reusable Weighted Kac–Rice Formula for `chernRaise (gef a)` -/

private def chern2Series (a : ℕ → ℂ) (z : ℂ) : ℂ := ∑' k : ℕ, a k * fockCoef2 z k

private lemma chern2Series_eq_of_isTemperedSeq {a : ℕ → ℂ} (ha : IsTemperedSeq a) (z : ℂ) :
    chern2Series a z = chernRaise (chernRaise (gef a)) z := by
  rw [chernRaise_chernRaise_of_differentiable (differentiable_gef ha) z,
    deriv_deriv_gef ha z, deriv_gef ha z, gef_apply, chern2Series]
  have h2 := summable_gef_deriv2_term ha z
  have h1 := (summable_gef_deriv_term ha z).mul_left (2 * conj z)
  have h0 := (summable_gef_term ha z).mul_left (conj z ^ 2)
  rw [← tsum_mul_left, ← tsum_mul_left, ← h2.tsum_sub h1, ← (h2.sub h1).tsum_add h0]
  exact tsum_congr fun k ↦ by simp only [fockCoef2_apply]; ring

private lemma measurable_chern2Series_prod :
    Measurable (fun p : (ℕ → ℂ) × ℂ ↦ chern2Series p.1 p.2) := by
  simp_rw [chern2Series, fockCoef2_apply]
  exact measurable_tsum_complex' fun k ↦
    ((measurable_pi_apply k).comp measurable_fst).mul
      ((((measurable_const.mul (measurable_snd.pow_const (k - 2))).sub
        ((measurable_const.mul (Complex.continuous_conj.measurable.comp measurable_snd)).mul
          (measurable_const.mul (measurable_snd.pow_const (k - 1))))).add
        (((Complex.continuous_conj.measurable.comp measurable_snd).pow_const 2).mul
          (measurable_snd.pow_const k))).div measurable_const)

private def chernY (j : ℕ) (z x : ℂ) (υ : ℕ → ℂ) : Fin 2 → ℂ :=
  @ite _ (IsTemperedSeq υ) (Classical.propDecidable _)
    ![((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ) *
        (x * fockCoef2 z j + chern2Series (insertCoord j 0 υ) z),
      ((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ) *
        (-(x * fockCoef0 z j + gef (insertCoord j 0 υ) z))]
    0

private lemma chernY_of_neg {j : ℕ} {z x : ℂ} {υ : ℕ → ℂ} (hυ : ¬ IsTemperedSeq υ) :
    chernY j z x υ = 0 := by
  classical
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hυ

private lemma chernY_eq_weighted {j : ℕ} {a : ℕ → ℂ} (ha : IsTemperedSeq a) (z : ℂ) :
    chernY j z (a j) (dropCoord j a) =
      ![((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ) * chernRaise (chernRaise (gef a)) z,
        ((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ) * (-gef a z)] := by
  classical
  rw [chernY, ite_eq_left_iff.mpr fun h ↦ absurd (isTemperedSeq_dropCoord (j := j) ha) h]
  ext i; fin_cases i
  · simp only [Fin.mk_zero, Matrix.cons_val_zero]; congr 1
    rw [← chern2Series_eq_of_isTemperedSeq ha z, chern2Series, chern2Series]
    exact (tsum_insertCoord_split' (j := j)
      (summable_whiteNoisePairing_of_isTemperedSeq ha (rapidDecay_fockCoef2 z))).symm
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]; congr 2
    have hgef : ∀ b : ℕ → ℂ, gef b z = ∑' k : ℕ, b k * fockCoef0 z k := fun b ↦ by
      rw [gef_apply]; exact tsum_congr fun k ↦ by simp [fockCoef0_apply]; ring
    rw [hgef a, hgef (insertCoord j 0 (dropCoord j a))]
    exact (tsum_insertCoord_split' (j := j)
      (summable_whiteNoisePairing_of_isTemperedSeq ha (rapidDecay_fockCoef0 z))).symm

private lemma measurable_chernY_eval (j : ℕ) (z x : ℂ) :
    Measurable (fun υ : ℕ → ℂ ↦ chernY j z x υ) := by
  classical
  have hm : Measurable (fun υ : ℕ → ℂ ↦
      ![((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ) *
          (x * fockCoef2 z j + chern2Series (insertCoord j 0 υ) z),
        ((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ) *
          (-(x * fockCoef0 z j + gef (insertCoord j 0 υ) z))]) :=
    Measurable.of_eval fun i ↦ by
      fin_cases i
      · exact measurable_const.mul (measurable_const.add
          ((measurable_chern2Series_prod.comp (measurable_id.prodMk measurable_const)).comp
            (measurable_insertCoord j 0)))
      · exact measurable_const.mul (measurable_const.add
          ((measurable_gef z).comp (measurable_insertCoord j 0))).neg
  exact Measurable.ite measurableSet_isTemperedSeq hm measurable_const

private lemma continuous_chernY_x (j : ℕ) (z : ℂ) (υ : ℕ → ℂ) :
    Continuous (fun x : ℂ ↦ chernY j z x υ) := by
  classical
  by_cases hυ : IsTemperedSeq υ
  · rw [show (fun x ↦ chernY j z x υ) = _ from
      funext fun x ↦ ite_eq_left_iff.mpr fun h ↦ absurd hυ h]
    exact continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop
  · rw [show (fun x ↦ chernY j z x υ) = fun _ ↦ 0 from funext fun _ ↦ chernY_of_neg hυ]
    exact continuous_const

private lemma measurable_chernY_comp {j : ℕ} {H : (ℕ → ℂ) → ℂ → ℂ}
    (hH_prod : Measurable (fun q : (ℕ → ℂ) × ℂ ↦ H q.1 q.2)) :
    Measurable (fun q : (ℕ → ℂ) × ℂ ↦ chernY j q.2 (H q.1 q.2) q.1) := by
  classical
  have hw : Measurable (fun q : (ℕ → ℂ) × ℂ ↦ ((Real.exp (-(‖q.2‖ ^ 2 / 2)) : ℝ) : ℂ)) := by
    fun_prop
  have hf2 : Measurable (fun q : (ℕ → ℂ) × ℂ ↦ fockCoef2 q.2 j) := by
    simp_rw [fockCoef2_apply]; fun_prop
  have hf0 : Measurable (fun q : (ℕ → ℂ) × ℂ ↦ fockCoef0 q.2 j) := by
    simp_rw [fockCoef0_apply]; fun_prop
  have hins : Measurable (fun q : (ℕ → ℂ) × ℂ ↦ (insertCoord j 0 q.1, q.2)) :=
    ((measurable_insertCoord j 0).comp measurable_fst).prodMk measurable_snd
  have hm : Measurable (fun q : (ℕ → ℂ) × ℂ ↦
      ![((Real.exp (-(‖q.2‖ ^ 2 / 2)) : ℝ) : ℂ) *
          (H q.1 q.2 * fockCoef2 q.2 j + chern2Series (insertCoord j 0 q.1) q.2),
        ((Real.exp (-(‖q.2‖ ^ 2 / 2)) : ℝ) : ℂ) *
          (-(H q.1 q.2 * fockCoef0 q.2 j + gef (insertCoord j 0 q.1) q.2))]) :=
    Measurable.of_eval fun i ↦ by
      fin_cases i
      · exact hw.mul ((hH_prod.mul hf2).add (measurable_chern2Series_prod.comp hins))
      · exact hw.mul ((hH_prod.mul hf0).add (measurable_gef_prod.comp hins)).neg
  exact Measurable.ite (measurableSet_isTemperedSeq.preimage measurable_fst) hm measurable_const

private def diag121Sum : Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) ℂ :=
  Matrix.diagonal (Sum.elim (fun _ : Unit ↦ (1 : ℂ)) ![(2 : ℂ), 1])

private lemma posDef_diag121Sum : diag121Sum.PosDef := by
  refine Matrix.PosDef.diagonal fun k ↦ ?_
  rcases k with ⟨⟩ | i
  · norm_num [Complex.pos_iff]
  · fin_cases i <;> norm_num [Complex.pos_iff]

private lemma diag121Sum_eq_submatrix :
    (Matrix.diagonal ![(1 : ℂ), 2, 1]).submatrix equivUnitFin2 equivUnitFin2 = diag121Sum := by
  ext i j
  rcases i with ⟨⟩ | i <;> rcases j with ⟨⟩ | j
  · simp [diag121Sum, equivUnitFin2]
  · fin_cases j <;> simp [diag121Sum, equivUnitFin2]
  · fin_cases i <;> simp [diag121Sum, equivUnitFin2]
  · fin_cases i <;> fin_cases j <;> simp [diag121Sum, equivUnitFin2]

private lemma properComplexGaussianPDF_diag121Sum (y : Fin 2 → ℂ) :
    properComplexGaussianPDF 0 diag121Sum (Sum.elim (fun _ : Unit ↦ (0 : ℂ)) y) =
      ENNReal.ofReal ((2 * Real.pi ^ 3)⁻¹ * Real.exp (-(‖y 0‖ ^ 2 / 2 + ‖y 1‖ ^ 2))) := by
  rw [properComplexGaussianPDF_eq_ofReal]; dsimp only
  rw [properComplexGaussianPDFReal_of_posDef 0 _ posDef_diag121Sum]; congr 1
  have hinv : diag121Sum⁻¹ =
      Matrix.diagonal (Sum.elim (fun _ : Unit ↦ (1 : ℂ)) ![(2 : ℂ)⁻¹, 1]) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    rcases i with ⟨⟩ | i <;> rcases j with ⟨⟩ | j
    · simp [diag121Sum]
    · fin_cases j <;> simp [diag121Sum]
    · fin_cases i <;> simp [diag121Sum]
    · fin_cases i <;> fin_cases j <;> simp [diag121Sum]
  have hdet : diag121Sum.det = 2 := by
    rw [diag121Sum, Matrix.det_diagonal]; simp [Fintype.prod_sum_type, Fin.prod_univ_two]
  have hquad : (star (Sum.elim (fun _ : Unit ↦ (0 : ℂ)) y) ⬝ᵥ
      diag121Sum⁻¹ *ᵥ Sum.elim (fun _ : Unit ↦ (0 : ℂ)) y).re = ‖y 0‖ ^ 2 / 2 + ‖y 1‖ ^ 2 := by
    rw [hinv]
    simp only [dotProduct, Matrix.mulVec_diagonal, Fintype.sum_sum_type, Finset.univ_unique,
      Finset.sum_singleton, Sum.elim_inl, Sum.elim_inr, Pi.star_apply, RCLike.star_def,
      map_zero, zero_mul, zero_add, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_mul, Complex.add_re]
    have h0 : (conj (y 0) * ((2 : ℂ)⁻¹ * y 0)).re = ‖y 0‖ ^ 2 / 2 := by
      rw [mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow,
        show (2 : ℂ)⁻¹ * ((‖y 0‖ ^ 2 : ℝ) : ℂ) = ((‖y 0‖ ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re]
    have h1 : (conj (y 1) * y 1).re = ‖y 1‖ ^ 2 := by
      rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [h0, h1]
  have hcard : Fintype.card (Unit ⊕ Fin 2) = 3 := by decide
  rw [sub_zero, hdet, hquad, hcard]; norm_num [div_eq_inv_mul, mul_comm]

private lemma lintegral_tsum_chernCrit_piece {U S : Set ℂ} {j : ℕ} {ψ : ℂ → ℂ}
    {H : (ℕ → ℂ) → ℂ → ℂ} (hU : IsOpen U) (hS : MeasurableSet S) (hSU : S ⊆ U)
    (hψ_sm : ContDiffOn ℝ 1 ψ U) (hψ_ne : ∀ z ∈ U, ψ z ≠ 0)
    (hH_prod : Measurable (fun q : (ℕ → ℂ) × ℂ ↦ H q.1 q.2))
    (hH_sm : ∀ υ, IsTemperedSeq υ → ContDiffOn ℝ 1 (H υ) U)
    (hsplit : ∀ {a : ℕ → ℂ}, IsTemperedSeq a → ∀ {z : ℂ}, z ∈ U →
      chernRaise (gef a) z = ψ z * (a j - H (dropCoord j a) z))
    {Φ : ℂ → (Fin 2 → ℂ) → ℝ≥0∞} (hΦ : Measurable (Function.uncurry Φ)) :
    AEMeasurable (fun a : ℕ → ℂ ↦
      ∑' z : ↑(S ∩ {z : ℂ | chernRaise (gef a) z = 0}),
        Φ z ![((Real.exp (-(‖(z : ℂ)‖ ^ 2 / 2)) : ℝ) : ℂ) * chernRaise (chernRaise (gef a)) z,
              ((Real.exp (-(‖(z : ℂ)‖ ^ 2 / 2)) : ℝ) : ℂ) * (-gef a z)]) whiteNoiseMeasure ∧
    ∫⁻ a : ℕ → ℂ, (∑' z : ↑(S ∩ {z : ℂ | chernRaise (gef a) z = 0}),
        Φ z ![((Real.exp (-(‖(z : ℂ)‖ ^ 2 / 2)) : ℝ) : ℂ) * chernRaise (chernRaise (gef a)) z,
              ((Real.exp (-(‖(z : ℂ)‖ ^ 2 / 2)) : ℝ) : ℂ) * (-gef a z)]) ∂whiteNoiseMeasure =
      ∫⁻ z in S, ∫⁻ y : Fin 2 → ℂ,
        ENNReal.ofReal ((2 * Real.pi ^ 3)⁻¹ * Real.exp (-(‖y 0‖ ^ 2 / 2 + ‖y 1‖ ^ 2))) *
          (ENNReal.ofReal |‖y 0‖ ^ 2 - ‖y 1‖ ^ 2| * Φ z y) ∂volume ∂volume := by
  classical
  let w : ℂ → ℂ := fun z ↦ ((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ)
  let ψ' : ℂ → ℂ := fun z ↦ w z * ψ z
  let Ht : (ℕ → ℂ) → ℂ → ℂ := truncH H
  have hH_meas : ∀ z, Measurable (fun υ ↦ Ht υ z) :=
    measurable_truncH fun z ↦ hH_prod.comp (measurable_id.prodMk measurable_const)
  have hHt_prod : Measurable (fun q : (ℕ → ℂ) × ℂ ↦ Ht q.1 q.2) :=
    Measurable.ite (measurableSet_isTemperedSeq.preimage measurable_fst) hH_prod measurable_const
  have hψ'_ne : ∀ z ∈ S, ψ' z ≠ 0 := fun z hz ↦
    mul_ne_zero (ofReal_exp_neg_half_sq_ne_zero z) (hψ_ne z (hSU hz))
  have hΦ_joint : Measurable (fun q : (ℕ → ℂ) × ℂ ↦
      U.indicator (fun z ↦ Φ z (chernY j z (Ht q.1 z) q.1)) q.2) := by
    have hcomp : Measurable (fun q : (ℕ → ℂ) × ℂ ↦ Φ q.2 (chernY j q.2 (Ht q.1 q.2) q.1)) :=
      hΦ.comp (measurable_snd.prodMk (measurable_chernY_comp hHt_prod))
    rw [show (fun q : (ℕ → ℂ) × ℂ ↦ U.indicator (fun z ↦ Φ z (chernY j z (Ht q.1 z) q.1)) q.2) =
        ((Set.univ : Set (ℕ → ℂ)) ×ˢ U).indicator (fun q ↦ Φ q.2 (chernY j q.2 (Ht q.1 q.2) q.1))
        from funext fun ⟨υ, z⟩ ↦ by by_cases hz : z ∈ U <;> simp [Set.indicator, hz]]
    exact hcomp.indicator (MeasurableSet.univ.prod hU.measurableSet)
  have hae_eq : ∀ᵐ a ∂whiteNoiseMeasure,
      (∑' z : ↑(S ∩ (shiftField ψ' (fun b : ℕ → ℂ ↦ b j) Ht (dropCoord j) a) ⁻¹' {0}),
        Φ z (chernY j z (a j) (dropCoord j a))) =
      ∑' z : ↑(S ∩ {z : ℂ | chernRaise (gef a) z = 0}),
        Φ z ![w z * chernRaise (chernRaise (gef a)) z, w z * (-gef a z)] := by
    filter_upwards [ae_isTemperedSeq_whiteNoiseMeasure] with a ha
    have hset : S ∩ (shiftField ψ' (fun b : ℕ → ℂ ↦ b j) Ht (dropCoord j) a) ⁻¹' {0} =
        S ∩ {z : ℂ | chernRaise (gef a) z = 0} := by
      ext z
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq,
        shiftField_apply, ψ']
      refine and_congr_right fun hz ↦ ?_
      dsimp only [Ht]
      rw [truncH_of_pos (isTemperedSeq_dropCoord (j := j) ha), mul_assoc, ← hsplit ha (hSU hz),
        mul_eq_zero, or_iff_right (ofReal_exp_neg_half_sq_ne_zero z)]
    rw [hset]; exact tsum_congr fun z ↦ by rw [chernY_eq_weighted ha z.1]
  have hX_law := hasLaw_eval_whiteNoiseMeasure j
  have h_aem_shift : AEMeasurable (fun a : ℕ → ℂ ↦
      ∑' z : ↑(S ∩ (shiftField ψ' (fun b : ℕ → ℂ ↦ b j) Ht (dropCoord j) a) ⁻¹' {0}),
        Φ z (chernY j z (a j) (dropCoord j a))) whiteNoiseMeasure := by
    have h1 := aemeasurable_tsum_zeros_of_shift (P := whiteNoiseMeasure)
      (X := fun a : ℕ → ℂ ↦ a j) (T := dropCoord j)
      (measurable_pi_apply j).aemeasurable (measurable_dropCoord j).aemeasurable
      (indepFun_eval_dropCoord j) (hX_law.map_eq ▸ stdComplexGaussianMeasure_ac_volume)
      hU hS hSU hψ'_ne hH_meas (contDiffOn_truncH hH_sm)
      (g := fun υ z ↦ U.indicator (fun ζ ↦ Φ ζ (chernY j ζ (Ht υ ζ) υ)) z) hΦ_joint
    refine h1.congr (Filter.Eventually.of_forall fun a ↦ tsum_congr fun z ↦ ?_)
    have hz0 : ψ' z.1 * (a j - Ht (dropCoord j a) z.1) = 0 := by
      simpa [shiftField_apply] using z.2.2
    rw [mul_eq_zero, or_iff_right (hψ'_ne z.1 z.2.1), sub_eq_zero] at hz0
    simp [Set.indicator_of_mem (hSU z.2.1), hz0]
  refine ⟨h_aem_shift.congr hae_eq, ?_⟩
  rw [← lintegral_congr_ae hae_eq]
  have hjoint : ∀ z ∈ S, HasLaw
      (fun a : ℕ → ℂ ↦ Sum.elim (fun _ : Unit ↦
          shiftField ψ' (fun b : ℕ → ℂ ↦ b j) Ht (dropCoord j) a z)
        (chernY j z (a j) (dropCoord j a)))
      (properComplexGaussianMeasure 0 diag121Sum) whiteNoiseMeasure := fun z hz ↦ by
    have hre := hasLaw_comp_equiv_properComplexGaussian (hasLaw_weightedChernJet z)
      posDef_diagonal_121.posSemidef equivUnitFin2
    rw [diag121Sum_eq_submatrix] at hre
    refine hre.congr (ae_isTemperedSeq_whiteNoiseMeasure.mono fun a ha ↦ ?_)
    ext k; rcases k with ⟨⟩ | i
    · simp only [Sum.elim_inl, shiftField_apply, ψ', equivUnitFin2, Equiv.coe_fn_mk,
        weightedChernJet_apply, Matrix.cons_val_zero, w, Ht]
      rw [truncH_of_pos (isTemperedSeq_dropCoord (j := j) ha), mul_assoc, ← hsplit ha (hSU hz)]
    · fin_cases i <;> simp [chernY_eq_weighted ha z, equivUnitFin2, weightedChernJet_apply]
  have hdet_meas : Measurable (fun y : Fin 2 → ℂ ↦ ‖y 0‖ ^ 2 - ‖y 1‖ ^ 2) :=
    ((continuous_norm.measurable.comp (measurable_pi_apply 0)).pow_const 2).sub
      ((continuous_norm.measurable.comp (measurable_pi_apply 1)).pow_const 2)
  have hdet : ∀ z ∈ S, ∀ υ : ℕ → ℂ,
      ‖ψ' z‖ ^ 2 * |(fderiv ℝ (Ht υ) z).det| =
        |‖chernY j z (Ht υ z) υ 0‖ ^ 2 - ‖chernY j z (Ht υ z) υ 1‖ ^ 2| := fun z hz υ ↦ by
    by_cases hυ : IsTemperedSeq υ
    · let a : ℕ → ℂ := insertCoord j (H υ z) υ
      have ha : IsTemperedSeq a := isTemperedSeq_insertCoord hυ
      have ha_j : a j = H υ z := by simp [a, insertCoord_apply]
      have ha_drop : dropCoord j a = υ := dropCoord_insertCoord j (H υ z) υ
      have hHt_eq : Ht υ = H υ := truncH_of_pos hυ
      have hch0 : chernRaise (gef a) z = 0 := by
        rw [hsplit ha (hSU hz), ha_j, ha_drop, sub_self, mul_zero]
      have hev : shiftField ψ (fun _ : Unit ↦ H υ z) H (fun _ : Unit ↦ υ) () =ᶠ[𝓝 z]
          chernRaise (gef a) := by
        filter_upwards [hU.mem_nhds (hSU hz)] with ζ hζ
        rw [shiftField_apply, hsplit ha hζ, ha_j, ha_drop]
      have hψd : DifferentiableAt ℝ ψ z :=
        (hψ_sm.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hSU hz))
      have hHd : DifferentiableAt ℝ (H υ) z :=
        ((hH_sm υ hυ).differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hSU hz))
      have hdet_ch : ‖ψ z‖ ^ 2 * (fderiv ℝ (H υ) z).det =
          ‖chernRaise (chernRaise (gef a)) z‖ ^ 2 - ‖gef a z‖ ^ 2 := by
        rw [← det_fderiv_shiftField_of_eq (X := fun _ : Unit ↦ H υ z) (T := fun _ : Unit ↦ υ)
            hψd hHd rfl, hev.fderiv_eq, ← complexJacobian_eq_det_fderiv,
          complexJacobian_chernRaise_of_differentiable_at_crit (differentiable_gef ha) hch0]
      have hY_eq : chernY j z (Ht υ z) υ =
          ![w z * chernRaise (chernRaise (gef a)) z, w z * (-gef a z)] := by
        rw [hHt_eq, ← ha_j, ← ha_drop, chernY_eq_weighted ha z]
      rw [hY_eq, hHt_eq]
      simp only [ψ', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        norm_mul, mul_pow, norm_neg]
      rw [mul_assoc, ← abs_of_nonneg (sq_nonneg ‖ψ z‖), ← abs_mul, hdet_ch, ← mul_sub, abs_mul,
        abs_of_nonneg (sq_nonneg ‖w z‖)]
    · dsimp only [Ht]; rw [truncH_of_neg hυ, chernY_of_neg hυ, det_fderiv_zero_fun]; simp
  rw [lintegral_tsum_zeros_gaussian_kacRice (P := whiteNoiseMeasure)
    (X := fun a : ℕ → ℂ ↦ a j) (T := dropCoord j)
    (measurable_pi_apply j).aemeasurable (measurable_dropCoord j).aemeasurable
    (indepFun_eval_dropCoord j) hX_law hU hS hSU hψ'_ne hH_meas (contDiffOn_truncH hH_sm)
    (fun z _ υ ↦ continuous_chernY_x j z υ) (fun z _ x ↦ measurable_chernY_eval j z x)
    (Λ := fun _ ↦ diag121Sum) (fun _ _ ↦ posDef_diag121Sum) hjoint hdet_meas hdet
    (Φ_fn := Φ) (fun z _ ↦ hΦ.comp (measurable_const.prodMk measurable_id)) hΦ_joint]
  refine setLIntegral_congr_fun hS fun z _ ↦ lintegral_congr fun y ↦ ?_
  rw [properComplexGaussianPDF_diag121Sum]

/-- Reusable weighted Kac–Rice expectation identity for the Chern critical point process
`chernRaise (gef a) z = 0` over any measurable set `S : Set ℂ` and measurable test function
`Φ : ℂ → (Fin 2 → ℂ) → ℝ≥0∞` of the normalized 2-jet
`e^{-‖z‖²/2} ((∇'_z)² F(z), -F(z))`. -/
theorem lintegral_tsum_chernCrit_eq {S : Set ℂ} (hS : MeasurableSet S)
    {Φ : ℂ → (Fin 2 → ℂ) → ℝ≥0∞} (hΦ : Measurable (Function.uncurry Φ)) :
    ∫⁻ a : ℕ → ℂ, (∑' z : ↑(S ∩ {z : ℂ | chernRaise (gef a) z = 0}),
        Φ z ![((Real.exp (-(‖(z : ℂ)‖ ^ 2 / 2)) : ℝ) : ℂ) * chernRaise (chernRaise (gef a)) z,
              ((Real.exp (-(‖(z : ℂ)‖ ^ 2 / 2)) : ℝ) : ℂ) * (-gef a z)]) ∂whiteNoiseMeasure =
      ∫⁻ z in S, ∫⁻ y : Fin 2 → ℂ,
        ENNReal.ofReal ((2 * Real.pi ^ 3)⁻¹ * Real.exp (-(‖y 0‖ ^ 2 / 2 + ‖y 1‖ ^ 2))) *
          (ENNReal.ofReal |‖y 0‖ ^ 2 - ‖y 1‖ ^ 2| * Φ z y) ∂volume ∂volume := by
  let U₁ : Set ℂ := Metric.ball (0 : ℂ) (3 / 4)
  let U₀ : Set ℂ := {w : ℂ | (1 : ℝ) / 2 < ‖w‖}
  let S₁ : Set ℂ := S ∩ U₁
  let S₀ : Set ℂ := S \ U₁
  have hS₁ : MeasurableSet S₁ := hS.inter Metric.isOpen_ball.measurableSet
  have hS₀ : MeasurableSet S₀ := hS.diff Metric.isOpen_ball.measurableSet
  have hS₀U₀ : S₀ ⊆ U₀ := fun z hz ↦ by
    change (1 : ℝ) / 2 < ‖z‖
    linarith [not_lt.mp (by simpa [U₁, Metric.mem_ball] using hz.2)]
  have hψ₁_sm : ContDiffOn ℝ 1 (fun z : ℂ ↦ 1 - ((‖z‖ ^ 2 : ℝ) : ℂ)) U₁ :=
    contDiffOn_one_of_top (by
      rw [show (fun z : ℂ ↦ 1 - ((‖z‖ ^ 2 : ℝ) : ℂ)) = fun z ↦ 1 - z * conj z from
        funext fun z ↦ by rw [Complex.mul_conj', Complex.ofReal_pow]]
      exact contDiff_const.sub (contDiff_id.mul Complex.conjCLE.contDiff))
  have hψ₀_ne : ∀ z ∈ U₀, -conj z ≠ 0 := fun z hz ↦ by
    have hz0 : z ≠ 0 := fun h ↦ by
      change (1 : ℝ) / 2 < ‖z‖ at hz; rw [h, norm_zero] at hz; norm_num at hz
    exact neg_ne_zero.mpr (by simpa using hz0)
  have hH1_prod : Measurable (fun q : (ℕ → ℂ) × ℂ ↦ chernSplitH1 q.1 q.2) := by
    simp_rw [chernSplitH1_apply]
    exact (measurable_chernCritFun_prod.comp
      (((measurable_insertCoord 1 0).comp measurable_fst).prodMk measurable_snd)).neg.div
      (by fun_prop)
  have hH0_prod : Measurable (fun q : (ℕ → ℂ) × ℂ ↦ chernSplitH0 q.1 q.2) := by
    simp_rw [chernSplitH0_apply]
    exact (measurable_chernCritFun_prod.comp
      (((measurable_insertCoord 0 0).comp measurable_fst).prodMk measurable_snd)).neg.div
      (by fun_prop)
  obtain ⟨haem1, heq1⟩ := lintegral_tsum_chernCrit_piece Metric.isOpen_ball hS₁ inter_subset_right
    hψ₁_sm (fun z hz ↦ one_sub_norm_sq_ne_zero_of_mem_ball hz) hH1_prod
    (fun _ hυ ↦ contDiffOn_chernSplitH1 hυ) (fun {_} ha {_} hz ↦ chernRaise_gef_split_one ha hz) hΦ
  obtain ⟨_, heq0⟩ := lintegral_tsum_chernCrit_piece (isOpen_lt continuous_const continuous_norm)
    hS₀ hS₀U₀ (contDiffOn_one_of_top Complex.conjCLE.contDiff.neg) hψ₀_ne hH0_prod
    (fun _ hυ ↦ contDiffOn_chernSplitH0 hυ) (fun {_} ha {_} hz ↦ chernRaise_gef_split_zero ha hz) hΦ
  have hSunion : S = S₁ ∪ S₀ := (Set.inter_union_sdiff S U₁).symm
  have hSdisj : Disjoint S₁ S₀ := disjoint_sdiff_self_right.mono_left inter_subset_right
  have hsplit_lhs :
      (fun a : ℕ → ℂ ↦ ∑' z : ↑(S ∩ {z : ℂ | chernRaise (gef a) z = 0}),
        Φ z ![((Real.exp (-(‖(z : ℂ)‖ ^ 2 / 2)) : ℝ) : ℂ) * chernRaise (chernRaise (gef a)) z,
              ((Real.exp (-(‖(z : ℂ)‖ ^ 2 / 2)) : ℝ) : ℂ) * (-gef a z)]) =
      fun a ↦
        (∑' z : ↑(S₁ ∩ {z : ℂ | chernRaise (gef a) z = 0}),
          Φ z ![((Real.exp (-(‖(z : ℂ)‖ ^ 2 / 2)) : ℝ) : ℂ) * chernRaise (chernRaise (gef a)) z,
                ((Real.exp (-(‖(z : ℂ)‖ ^ 2 / 2)) : ℝ) : ℂ) * (-gef a z)]) +
        (∑' z : ↑(S₀ ∩ {z : ℂ | chernRaise (gef a) z = 0}),
          Φ z ![((Real.exp (-(‖(z : ℂ)‖ ^ 2 / 2)) : ℝ) : ℂ) * chernRaise (chernRaise (gef a)) z,
                ((Real.exp (-(‖(z : ℂ)‖ ^ 2 / 2)) : ℝ) : ℂ) * (-gef a z)]) := funext fun a ↦ by
    rw [hSunion, Set.union_inter_distrib_right]
    exact tsum_union_disjoint_coe (hSdisj.mono inter_subset_left inter_subset_left)
      (fun z ↦ Φ z ![((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ) * chernRaise (chernRaise (gef a)) z,
        ((Real.exp (-(‖z‖ ^ 2 / 2)) : ℝ) : ℂ) * (-gef a z)])
  rw [hsplit_lhs, lintegral_add_left' haem1, heq1, heq0, hSunion, lintegral_union hS₀ hSdisj]

/-! ### 4. Planar Radial Gaussian Integral Helpers -/

/-- Planar radial Lebesgue integration identity: for any measurable `f : ℝ → ℝ≥0∞`,
`∫⁻ z : ℂ, f (‖z‖ ^ 2) ∂volume = π * ∫⁻ r in (0, ∞), f r ∂volume`. -/
theorem lintegral_complex_radial {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z : ℂ, f (‖z‖ ^ 2) ∂volume =
      ENNReal.ofReal Real.pi * ∫⁻ r in Set.Ioi (0 : ℝ), f r ∂volume := by
  let g : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (Real.pi * Real.exp r) * f r
  have hg : Measurable g :=
    ((measurable_const.mul Real.continuous_exp.measurable).ennreal_ofReal).mul hf
  have hρ : Measurable (fun x : ℂ ↦ ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖x‖ ^ 2))) := by
    fun_prop
  have hgc : Measurable (fun z : ℂ ↦ g (‖z‖ ^ 2)) :=
    hg.comp (continuous_norm.measurable.pow_const 2)
  have h1 : ∫⁻ r : ℝ, g r ∂(expMeasure 1) = ∫⁻ z : ℂ, f (‖z‖ ^ 2) ∂volume := by
    rw [← map_norm_sq_stdComplexGaussianMeasure,
      lintegral_map hg (continuous_norm.measurable.pow_const 2),
      stdComplexGaussianMeasure_eq_withDensity,
      lintegral_withDensity_eq_lintegral_mul _ hρ hgc]
    refine lintegral_congr fun z ↦ ?_
    dsimp only [g]
    rw [Pi.mul_apply, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have hcancel : Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2) * (Real.pi * Real.exp (‖z‖ ^ 2)) = 1 := by
      rw [show Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2) * (Real.pi * Real.exp (‖z‖ ^ 2)) =
          (Real.pi⁻¹ * Real.pi) * (Real.exp (-‖z‖ ^ 2) * Real.exp (‖z‖ ^ 2)) by ring,
        inv_mul_cancel₀ Real.pi_ne_zero, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [hcancel, ENNReal.ofReal_one, one_mul]
  have h2 : ∫⁻ r : ℝ, g r ∂(expMeasure 1) =
      ENNReal.ofReal Real.pi * ∫⁻ r in Set.Ioi (0 : ℝ), f r ∂volume := by
    have hexp_m : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal 1).ennreal_ofReal
    rw [expMeasure_eq_withDensity_restrict_Ioi 1,
      lintegral_withDensity_eq_lintegral_mul _ hexp_m hg, ← lintegral_const_mul _ hf]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    dsimp only [g]
    rw [Pi.mul_apply, exponentialPDF_of_nonneg (Set.mem_Ioi.mp hr).le, one_mul, one_mul,
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show Real.exp (-r) * (Real.pi * Real.exp r) = Real.pi * (Real.exp (-r) * Real.exp r) by
      ring, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  exact h1.symm.trans h2

/-- Product planar radial Lebesgue integration identity over `Fin 2 → ℂ`. -/
theorem lintegral_fin2_complex_radial {f : ℝ → ℝ → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) :
    ∫⁻ y : Fin 2 → ℂ, f (‖y 0‖ ^ 2) (‖y 1‖ ^ 2) ∂volume =
      ENNReal.ofReal (Real.pi ^ 2) *
        ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ s in Set.Ioi (0 : ℝ), f r s ∂volume ∂volume := by
  let e := MeasurableEquiv.finTwoArrow (α := ℂ)
  have hcomp := (volume_preserving_finTwoArrow ℂ).lintegral_comp_emb e.measurableEmbedding
    (fun p : ℂ × ℂ ↦ f (‖p.1‖ ^ 2) (‖p.2‖ ^ 2))
  have hprod_m : Measurable (fun p : ℂ × ℂ ↦ f (‖p.1‖ ^ 2) (‖p.2‖ ^ 2)) :=
    hf.comp (((continuous_norm.measurable.pow_const 2).comp measurable_fst).prodMk
      ((continuous_norm.measurable.pow_const 2).comp measurable_snd))
  have h1 : ∫⁻ y : Fin 2 → ℂ, f (‖y 0‖ ^ 2) (‖y 1‖ ^ 2) ∂volume =
      ∫⁻ z₁ : ℂ, ∫⁻ z₂ : ℂ, f (‖z₁‖ ^ 2) (‖z₂‖ ^ 2) ∂volume ∂volume := by
    rw [← lintegral_prod _ hprod_m.aemeasurable, ← Measure.volume_eq_prod, ← hcomp]; rfl
  rw [h1]
  have hinner : ∀ z₁ : ℂ, ∫⁻ z₂ : ℂ, f (‖z₁‖ ^ 2) (‖z₂‖ ^ 2) ∂volume =
      ENNReal.ofReal Real.pi * ∫⁻ s in Set.Ioi (0 : ℝ), f (‖z₁‖ ^ 2) s ∂volume := fun z₁ ↦
    lintegral_complex_radial (hf.comp (measurable_const.prodMk measurable_id))
  simp_rw [hinner]
  have hmeas_out : Measurable (fun r : ℝ ↦ ∫⁻ s in Set.Ioi (0 : ℝ), f r s ∂volume) :=
    hf.lintegral_prod_right'
  rw [lintegral_const_mul (ENNReal.ofReal Real.pi)
      (f := fun z₁ : ℂ ↦ ∫⁻ s in Set.Ioi (0 : ℝ), f (‖z₁‖ ^ 2) s ∂volume)
      (hmeas_out.comp (continuous_norm.measurable.pow_const 2)),
    lintegral_complex_radial hmeas_out, ← mul_assoc, ← ENNReal.ofReal_mul Real.pi_nonneg, ← sq]

/-- Exponential `lintegral` on `(0, ∞)`: `∫⁻ r in (0, ∞), exp(-(a * r)) = a⁻¹` for `0 < a`. -/
theorem lintegral_Ioi_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(a * r))) ∂volume = ENNReal.ofReal a⁻¹ := by
  have : IsProbabilityMeasure (expMeasure a) := isProbabilityMeasure_expMeasure ha
  have h1 : (expMeasure a) Set.univ = 1 := measure_univ
  rw [expMeasure_eq_withDensity_restrict_Ioi a, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at h1
  have h2 : ∫⁻ r in Set.Ioi (0 : ℝ), exponentialPDF a r ∂volume =
      ENNReal.ofReal a * ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(a * r))) ∂volume := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [exponentialPDF_of_nonneg (Set.mem_Ioi.mp hr).le, ENNReal.ofReal_mul ha.le]
  rw [h2] at h1
  have ha0 : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  calc ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(a * r))) ∂volume
      = (ENNReal.ofReal a)⁻¹ *
          (ENNReal.ofReal a *
            ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(a * r))) ∂volume) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel ha0 ENNReal.ofReal_ne_top, one_mul]
    _ = ENNReal.ofReal a⁻¹ := by rw [h1, mul_one, ENNReal.ofReal_inv_of_pos ha]

/-- First-moment exponential `lintegral` on `(0, ∞)`:
`∫⁻ r in (0, ∞), r * exp(-(a * r)) = (a ^ 2)⁻¹` for `0 < a`. -/
theorem lintegral_Ioi_mul_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r * Real.exp (-(a * r))) ∂volume =
      ENNReal.ofReal ((a ^ 2)⁻¹) := by
  have hint := (integrable_expMeasure_iff_integrableOn_Ioi ha (fun x : ℝ ↦ x)).mp
    ((integrable_pow_expMeasure ha 1).congr (Filter.Eventually.of_forall fun x ↦ pow_one x))
  have hval : ∫ x in Set.Ioi (0 : ℝ), (a * Real.exp (-(a * x))) • x ∂volume = a⁻¹ := by
    rw [← integral_expMeasure_eq_integral_Ioi ha (fun x : ℝ ↦ x), integral_id_expMeasure ha]
  have hofReal := ofReal_integral_eq_lintegral_ofReal hint (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (mul_nonneg ha.le (Real.exp_pos _).le) (Set.mem_Ioi.mp hr).le)
  rw [hval] at hofReal
  have hfactor : ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal ((a * Real.exp (-(a * r))) • r) ∂volume =
      ENNReal.ofReal a *
        ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r * Real.exp (-(a * r))) ∂volume := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    rw [smul_eq_mul, ← ENNReal.ofReal_mul ha.le]; congr 1; ring
  rw [hfactor] at hofReal
  have ha0 : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  calc ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r * Real.exp (-(a * r))) ∂volume
      = (ENNReal.ofReal a)⁻¹ *
          (ENNReal.ofReal a *
            ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r * Real.exp (-(a * r))) ∂volume) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel ha0 ENNReal.ofReal_ne_top, one_mul]
    _ = ENNReal.ofReal a⁻¹ * ENNReal.ofReal a⁻¹ := by
        rw [← hofReal, ENNReal.ofReal_inv_of_pos ha]
    _ = ENNReal.ofReal ((a ^ 2)⁻¹) := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le), ← mul_inv, ← sq]

/-- Exact 2D radial difference integral on `(0, ∞)²` over `r < s`:
`∫⁻ r in Ioi 0, ∫⁻ s in Ioi 0, exp(-(a r + b s)) * |r - s| * 1_{r < s} = (b² (a + b))⁻¹`. -/
theorem lintegral_Ioi_Ioi_sub_exp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ s in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-(a * r + b * s))) *
          (ENNReal.ofReal |r - s| * Set.indicator {p : ℝ × ℝ | p.1 < p.2} 1 (r, s))
        ∂volume ∂volume =
      ENNReal.ofReal ((b ^ 2 * (a + b))⁻¹) := by
  have hshift : ∀ r : ℝ, 0 < r →
      ∫⁻ s in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-(a * r + b * s))) *
          (ENNReal.ofReal |r - s| * Set.indicator {p : ℝ × ℝ | p.1 < p.2} 1 (r, s)) ∂volume =
      ENNReal.ofReal (Real.exp (-((a + b) * r)) * (b ^ 2)⁻¹) := fun r hr ↦ by
    have hsplit : ∫⁻ s in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-(a * r + b * s))) *
            (ENNReal.ofReal |r - s| * Set.indicator {p : ℝ × ℝ | p.1 < p.2} 1 (r, s)) ∂volume =
        ∫⁻ s in Set.Ioi r, ENNReal.ofReal (Real.exp (-(a * r))) *
          ENNReal.ofReal ((s - r) * Real.exp (-(b * s))) ∂volume := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun s ↦ ?_
      by_cases hs : r < s
      · have hs0 : 0 < s := hr.trans hs
        rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hs0), Set.indicator_of_mem (Set.mem_Ioi.mpr hs),
          Set.indicator_of_mem (show (r, s) ∈ {p : ℝ × ℝ | p.1 < p.2} from hs),
          Pi.one_apply, mul_one, abs_of_neg (sub_neg.mpr hs), neg_sub,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        congr 1; rw [neg_add, Real.exp_add]; ring
      · by_cases hs0 : 0 < s
        · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hs0),
            Set.indicator_of_notMem (show s ∉ Set.Ioi r from hs),
            Set.indicator_of_notMem (show (r, s) ∉ {p : ℝ × ℝ | p.1 < p.2} from hs),
            mul_zero, mul_zero]
        · rw [Set.indicator_of_notMem (show s ∉ Set.Ioi (0 : ℝ) from hs0),
            Set.indicator_of_notMem (show s ∉ Set.Ioi r from hs)]
    rw [hsplit, lintegral_const_mul _ (by fun_prop)]
    have hpre : (fun u : ℝ ↦ r + u) ⁻¹' Set.Ioi r = Set.Ioi (0 : ℝ) := by ext u; simp
    have htr := (measurePreserving_add_left (volume : Measure ℝ) r).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addLeft r)
      (fun s : ℝ ↦ ENNReal.ofReal ((s - r) * Real.exp (-(b * s)))) (Set.Ioi r)
    rw [hpre] at htr; rw [← htr]
    have hpull : ∫⁻ u in Set.Ioi (0 : ℝ),
          ENNReal.ofReal ((r + u - r) * Real.exp (-(b * (r + u)))) ∂volume =
        ENNReal.ofReal (Real.exp (-(b * r))) *
          ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (u * Real.exp (-(b * u))) ∂volume := by
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, add_sub_cancel_left]
      congr 1; rw [mul_add, neg_add, Real.exp_add]; ring
    rw [hpull, lintegral_Ioi_mul_exp_neg_mul hb, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
      ← Real.exp_add, show -(a * r) + -(b * r) = -((a + b) * r) by ring]
  rw [setLIntegral_congr_fun measurableSet_Ioi hshift]
  have hpull2 : ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-((a + b) * r)) * (b ^ 2)⁻¹)
        ∂volume =
      ENNReal.ofReal ((b ^ 2)⁻¹) *
        ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-((a + b) * r))) ∂volume := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
  rw [hpull2, lintegral_Ioi_exp_neg_mul (add_pos ha hb), ← ENNReal.ofReal_mul (by positivity),
    ← mul_inv]

end Papers.arxiv_2210_06721
