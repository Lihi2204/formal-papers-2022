module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Yen-Chi Lee, Min-Hsiu Hsieh, "On the Capacity of Zero-Drift First Arrival Position Channels in
   Diffusive Molecular Communication", arXiv:2201.11383 (v1), https://arxiv.org/abs/2201.11383,
   DOI: https://doi.org/10.1109/ICC51166.2024.10622901. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Papers.arxiv_2201_11383.FAPChannel
public import Papers.arxiv_2201_11383.OnePower

import Papers.arxiv_2201_11383.CauchyMaxEntropy
import Papers.arxiv_2201_11383.CauchyMoments
import Papers.arxiv_2201_11383.MultivariateCauchy
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InternalEnergy.Basic
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Distributions.MultivariateT.Basic
import TauCeti.Probability.Distributions.MultivariateT.PDF

/-!
# Additive Channel Mutual Information Bridges and Feasible Logarithmic Dispersion Sets

Formalization of the mutual information decomposition `I(X; Y) = h(Y) - h(N)`, Kemperman–Golden
divergence bridges for the zero-drift 2D and 3D First Arrival Position (FAP) channels, and the
feasible logarithmic dispersion sets `𝒟_k`, `𝒟(A)`, `𝒟_{k,bi}`, and `𝒟_bi(A)` together with their
`1`-power characterization `P₁(μ) = k`, from Yen-Chi Lee and Min-Hsiu Hsieh, *On the Capacity of
Zero-Drift First Arrival Position Channels in Diffusive Molecular Communication*
(`arXiv:2201.11383v1`, <https://arxiv.org/abs/2201.11383>).

## Main declarations

* `Papers.arxiv_2201_11383.channelMutualInfo_additiveCauchy1D_add_klDiv`,
  `Papers.arxiv_2201_11383.channelMutualInfo_additiveCauchy1D_eq_diffEntropy_sub`,
  `Papers.arxiv_2201_11383.mutualInfo_eq_diffEntropy_sub_1d`,
  `Papers.arxiv_2201_11383.channelMutualInfo_additiveCauchy2D_add_klDiv`,
  `Papers.arxiv_2201_11383.channelMutualInfo_additiveCauchy2D_eq_relDiffEntropy_sub`,
  `Papers.arxiv_2201_11383.mutualInfo_eq_relDiffEntropy_sub_2d`: Kemperman–Golden capacity
  bridges and differential-entropy decompositions `I(X; Y) = h(Y) - h(N)` for the zero-drift
  2D and 3D FAP channels.
* `Papers.arxiv_2201_11383.feasibleSet1D`, `Papers.arxiv_2201_11383.feasibleSet1D_def`,
  `Papers.arxiv_2201_11383.mem_feasibleSet1D_iff`,
  `Papers.arxiv_2201_11383.integrable_of_mem_feasibleSet1D`,
  `Papers.arxiv_2201_11383.cauchyMeasure_mem_feasibleSet1D`,
  `Papers.arxiv_2201_11383.feasibleSet1D_eq_empty_of_nonpos`,
  `Papers.arxiv_2201_11383.feasibleUnion1D`, `Papers.arxiv_2201_11383.feasibleUnion1D_def`,
  `Papers.arxiv_2201_11383.mem_feasibleUnion1D_iff`,
  `Papers.arxiv_2201_11383.cauchyMeasure_mem_feasibleUnion1D`,
  `Papers.arxiv_2201_11383.additiveCauchyKernel1D_comp_cauchyMeasure_sub`,
  `Papers.arxiv_2201_11383.additiveCauchyKernel1D_comp_cauchyMeasure_mem_feasibleUnion1D`:
  feasible logarithmic dispersion sets `𝒟_k` and `𝒟(A)` on `ℝ` and Cauchy output attainment.
* `Papers.arxiv_2201_11383.feasibleSet2D`, `Papers.arxiv_2201_11383.feasibleSet2D_def`,
  `Papers.arxiv_2201_11383.mem_feasibleSet2D_iff`,
  `Papers.arxiv_2201_11383.integrable_of_mem_feasibleSet2D`,
  `Papers.arxiv_2201_11383.bivariateIsoCauchy_mem_feasibleSet2D`,
  `Papers.arxiv_2201_11383.feasibleSet2D_eq_empty_of_nonpos`,
  `Papers.arxiv_2201_11383.onePower_eq_of_mem_feasibleSet2D`,
  `Papers.arxiv_2201_11383.feasibleUnion2D`, `Papers.arxiv_2201_11383.feasibleUnion2D_def`,
  `Papers.arxiv_2201_11383.mem_feasibleUnion2D_iff`,
  `Papers.arxiv_2201_11383.bivariateIsoCauchy_mem_feasibleUnion2D`,
  `Papers.arxiv_2201_11383.additiveCauchyKernel2D_comp_bivariateIsoCauchy_sub`,
  `Papers.arxiv_2201_11383.additiveCauchyKernel2D_comp_bivariateIsoCauchy_mem_feasibleUnion2D`:
  feasible logarithmic dispersion sets `𝒟_{k,bi}` and `𝒟_bi(A)` on `ℝ²`, `1`-power
  identification `onePower μ = k`, and isotropic bivariate Cauchy output attainment.

## Source correspondence

`arXiv:2201.11383v1`:

* Section II (`recap-A.tex`, mutual information `I(X; Y) = h(Y) - h(N)`):
  `channelMutualInfo_additiveCauchy1D_eq_diffEntropy_sub`, `mutualInfo_eq_diffEntropy_sub_1d`,
  `channelMutualInfo_additiveCauchy2D_eq_relDiffEntropy_sub`, and
  `mutualInfo_eq_relDiffEntropy_sub_2d`.
* Section III (`model-v1.tex`, Eq. `(4)` for `1`-power `P₁`): `onePower_eq_of_mem_feasibleSet2D`.
* Section IV-B (`section-MR-B.tex`, , ,
  Eqs. `(12)`–`(13)`) and Appendix B (`Appendix-B.tex`, –,
  Eqs. `(42)`–`(45)`): `feasibleSet1D`, `feasibleUnion1D`,
  `channelMutualInfo_additiveCauchy1D_add_klDiv`, and
  `additiveCauchyKernel1D_comp_cauchyMeasure_mem_feasibleUnion1D`.
* Section IV-C (`section-MR-C.tex`, , ,
  –, Eqs. `(17)`–`(19)` and `(24)`–`(27)`): `feasibleSet2D`,
  `feasibleUnion2D`, `channelMutualInfo_additiveCauchy2D_add_klDiv`, and
  `additiveCauchyKernel2D_comp_bivariateIsoCauchy_mem_feasibleUnion2D`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_11383

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder Topology

/-! ### Private Auxiliary Lemmas -/

private lemma ennreal_eq_of_add_right {a b c : ℝ≥0∞} (hc : c ≠ ∞) (h : a + c = b + c) : a = b :=
  le_antisymm ((ENNReal.add_le_add_iff_right hc).mp h.le)
    ((ENNReal.add_le_add_iff_right hc).mp h.ge)

private lemma ereal_add_one_sub_coe_one (x : EReal) : x + 1 - ((1 : ℝ) : EReal) = x := by
  change x + ((1 : ℝ) : EReal) - ((1 : ℝ) : EReal) = x
  exact EReal.add_sub_cancel_right

private lemma one_add_nat_mul_le_pow {u : ℝ} (hu : 0 ≤ u) :
    ∀ n : ℕ, 1 + (n : ℝ) * u ≤ (1 + u) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := one_add_nat_mul_le_pow hu n
    have h1 : 0 ≤ (1 + u) ^ n := by positivity
    have h2 : 0 ≤ (n : ℝ) * u ^ 2 := by positivity
    calc
      1 + ((n + 1 : ℕ) : ℝ) * u ≤ (1 + (n : ℝ) * u) * (1 + u) := by push_cast; nlinarith
      _ ≤ (1 + u) ^ n * (1 + u) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = (1 + u) ^ (n + 1) := (pow_succ _ _).symm

private lemma log_one_add_le_const_add_nat_mul_log {u v C M : ℝ} {m : ℕ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hC : 1 ≤ C) (hM : M ≤ m) (huv : 1 + v ≤ C + M * u) :
    ‖Real.log (1 + v)‖ ≤ Real.log C + (m : ℝ) * Real.log (1 + u) := by
  have hC_pos : 0 < C := by positivity
  rw [Real.norm_of_nonneg (Real.log_nonneg (le_add_of_nonneg_right hv))]
  have hbound : 1 + v ≤ C * (1 + u) ^ m := by
    calc
      1 + v ≤ C + (m : ℝ) * u :=
        huv.trans (add_le_add_right (mul_le_mul_of_nonneg_right hM hu) C)
      _ ≤ C * (1 + (m : ℝ) * u) := by
        nlinarith [mul_nonneg (by positivity : 0 ≤ (m : ℝ)) hu]
      _ ≤ C * (1 + u) ^ m := mul_le_mul_of_nonneg_left (one_add_nat_mul_le_pow hu m) hC_pos.le
  calc
    Real.log (1 + v) ≤ Real.log (C * (1 + u) ^ m) := Real.log_le_log (by positivity) hbound
    _ = Real.log C + (m : ℝ) * Real.log (1 + u) := by
      rw [Real.log_mul hC_pos.ne' (by positivity), Real.log_pow]

private lemma integrable_log_one_add_div_change_scale_1D {μ : Measure ℝ} {k lam : ℝ}
    (hk : 0 < k) (hlam : 0 < lam)
    (hint : Integrable (fun y : ℝ ↦ Real.log (1 + (y / k) ^ 2)) μ) :
    Integrable (fun y : ℝ ↦ Real.log (1 + (y / lam) ^ 2)) μ := by
  let m : ℕ := Nat.ceil ((k / lam) ^ 2) + 1
  have hm : (k / lam) ^ 2 ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  refine ((integrable_zero ℝ ℝ μ).add (hint.const_mul (m : ℝ))).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only [Pi.add_apply, Pi.zero_apply]
  have hsq : (y / lam) ^ 2 = (k / lam) ^ 2 * (y / k) ^ 2 := by field_simp [hlam.ne', hk.ne']
  have hbound := log_one_add_le_const_add_nat_mul_log
    (sq_nonneg (y / k)) (sq_nonneg (y / lam)) le_rfl hm (congrArg (1 + ·) hsq).le
  simpa [Real.log_one] using hbound

private lemma integrable_log_one_add_norm_change_scale_2D
    {μ : Measure (EuclideanSpace ℝ (Fin 2))} {k lam : ℝ} (hk : 0 < k) (hlam : 0 < lam)
    (hint : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log (1 + ‖k⁻¹ • y‖ ^ 2)) μ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log (1 + ‖lam⁻¹ • y‖ ^ 2)) μ := by
  let m : ℕ := Nat.ceil ((k / lam) ^ 2) + 1
  have hm : (k / lam) ^ 2 ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  refine ((integrable_zero (EuclideanSpace ℝ (Fin 2)) ℝ μ).add (hint.const_mul (m : ℝ))).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only [Pi.add_apply, Pi.zero_apply]
  have hsq : ‖lam⁻¹ • y‖ ^ 2 = (k / lam) ^ 2 * ‖k⁻¹ • y‖ ^ 2 := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_inv, abs_inv, abs_of_pos hlam, abs_of_pos hk]
    field_simp [hlam.ne', hk.ne']
  have hbound := log_one_add_le_const_add_nat_mul_log
    (sq_nonneg ‖k⁻¹ • y‖) (sq_nonneg ‖lam⁻¹ • y‖) le_rfl hm (congrArg (1 + ·) hsq).le
  simpa [Real.log_one] using hbound

private lemma integrable_log_one_add_div_sq_cauchyMeasure (x : ℝ) {lam k : ℝ}
    (hlam : 0 < lam) (hk : 0 < k) :
    Integrable (fun y : ℝ ↦ Real.log (1 + (y / k) ^ 2))
      (cauchyMeasure x (NNReal.mk lam hlam.le)) := by
  let lam' : ℝ≥0 := NNReal.mk lam hlam.le
  have haff : (cauchyMeasure 0 lam').map (fun t : ℝ ↦ t + x) = cauchyMeasure x lam' := by
    simpa only [zero_add] using TauCeti.Probability.cauchyMeasure_map_add_const 0 x lam'
  rw [← haff, integrable_map_measure (Measurable.aestronglyMeasurable (by fun_prop))
    (measurable_add_const x).aemeasurable]
  let m : ℕ := Nat.ceil (2 * (lam / k) ^ 2) + 1
  have hm : 2 * (lam / k) ^ 2 ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  let C : ℝ := 1 + 2 * (x / k) ^ 2
  refine ((integrable_const (Real.log C)).add
    ((integrable_log_one_add_sq_cauchyMeasure hlam).const_mul (m : ℝ))).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only [Function.comp_apply]
  refine log_one_add_le_const_add_nat_mul_log (sq_nonneg _) (sq_nonneg _)
    (le_add_of_nonneg_right (by positivity)) hm ?_
  have htri : ((t + x) / k) ^ 2 ≤ 2 * (t / k) ^ 2 + 2 * (x / k) ^ 2 := by
    rw [add_div t x k]; nlinarith [sq_nonneg (t / k - x / k)]
  have hscale : 2 * (t / k) ^ 2 = (2 * (lam / k) ^ 2) * (t / lam) ^ 2 := by
    field_simp [hlam.ne', hk.ne']
  dsimp only [C]; linarith

private lemma integrable_log_one_add_norm_sq_bivariateIsoCauchy_center
    (x : EuclideanSpace ℝ (Fin 2)) {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k) :
    Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log (1 + ‖k⁻¹ • y‖ ^ 2))
      (TauCeti.Probability.multivariateTMeasure x
        (lam ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1) := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := lam ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hS : S.PosSemidef := Matrix.PosSemidef.one.smul (sq_nonneg lam)
  have _ := TauCeti.Probability.isProbabilityMeasure_multivariateTMeasure
    (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one hS
  have haff : (TauCeti.Probability.multivariateTMeasure 0 S 1).map
      (fun t : EuclideanSpace ℝ (Fin 2) ↦ t + x) =
      TauCeti.Probability.multivariateTMeasure x S 1 := by
    simpa only [Matrix.toLpLin_one, LinearMap.id_apply, zero_add, Matrix.one_mul,
      Matrix.transpose_one, Matrix.mul_one] using
      TauCeti.Probability.map_affine_multivariateTMeasure 0 hS 1
        (1 : Matrix (Fin 2) (Fin 2) ℝ) x
  rw [← haff, integrable_map_measure (Measurable.aestronglyMeasurable (by fun_prop))
    (measurable_add_const x).aemeasurable]
  let m : ℕ := Nat.ceil (2 * (lam / k) ^ 2) + 1
  have hm : 2 * (lam / k) ^ 2 ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  let C : ℝ := 1 + 2 * (k⁻¹ * ‖x‖) ^ 2
  refine ((integrable_const (Real.log C)).add
    ((integrable_log_one_add_norm_sq_bivariateIsoCauchy hlam).const_mul (m : ℝ))).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only [Function.comp_apply]
  refine log_one_add_le_const_add_nat_mul_log (sq_nonneg _) (sq_nonneg _)
    (le_add_of_nonneg_right (by positivity)) hm ?_
  have hnorm_le : ‖k⁻¹ • (t + x)‖ ≤ (lam / k) * ‖lam⁻¹ • t‖ + k⁻¹ * ‖x‖ := by
    have h1 : ‖k⁻¹ • (t + x)‖ = k⁻¹ * ‖t + x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hk]
    have h2 : ‖lam⁻¹ • t‖ = lam⁻¹ * ‖t‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hlam]
    have h3 : (lam / k) * (lam⁻¹ * ‖t‖) = k⁻¹ * ‖t‖ := by field_simp [hlam.ne', hk.ne']
    rw [h1, h2, h3, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le t x) (inv_nonneg.mpr hk.le)
  have hsq : ‖k⁻¹ • (t + x)‖ ^ 2 ≤
      2 * (lam / k) ^ 2 * ‖lam⁻¹ • t‖ ^ 2 + 2 * (k⁻¹ * ‖x‖) ^ 2 := by
    have hsq1 : ‖k⁻¹ • (t + x)‖ ^ 2 ≤ ((lam / k) * ‖lam⁻¹ • t‖ + k⁻¹ * ‖x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    nlinarith [sq_nonneg ((lam / k) * ‖lam⁻¹ • t‖ - k⁻¹ * ‖x‖)]
  dsimp only [C]; linarith

private lemma tilted_volume_1d {k : ℝ} (hk : 0 < k) :
    let f : ℝ → ℝ := fun y ↦ -Real.log (1 + (y / k) ^ 2)
    Integrable (fun y : ℝ ↦ Real.exp (f y)) volume ∧
      (∫ y : ℝ, Real.exp (f y)) = Real.pi * k ∧
      (volume : Measure ℝ).tilted f = cauchyMeasure 0 (NNReal.mk k hk.le) := by
  intro f
  let k' : ℝ≥0 := NNReal.mk k hk.le
  have hk_ne : k' ≠ 0 := fun h ↦ hk.ne' (congrArg NNReal.toReal h)
  have hexp_eq : ∀ y : ℝ, Real.exp (f y) = (Real.pi * k) * cauchyPDFReal 0 k' y := by
    intro y
    rw [univariateCauchyPDF_eq' 0 hk y, sub_zero]
    dsimp only [f]
    rw [Real.exp_neg, Real.exp_log (by positivity)]
    field_simp [Real.pi_ne_zero, hk.ne']
  have hint_exp : Integrable (fun y : ℝ ↦ Real.exp (f y)) volume :=
    ((integrable_cauchyPDFReal (γ := k') 0).const_mul (Real.pi * k)).congr
      (Filter.Eventually.of_forall fun y ↦ (hexp_eq y).symm)
  have hint_val : (∫ y : ℝ, Real.exp (f y)) = Real.pi * k := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hexp_eq), integral_const_mul,
      integral_cauchyPDFReal_eq_one 0 hk_ne, mul_one]
  refine ⟨hint_exp, hint_val, ?_⟩
  rw [Measure.tilted, hint_val, cauchyMeasure_of_scale_ne_zero 0 hk_ne]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [hexp_eq y, cauchyPDF_def 0 k' y, mul_div_cancel_left₀ _ (mul_pos Real.pi_pos hk).ne']

private lemma tilted_volume_2d {k : ℝ} (hk : 0 < k) :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ -(3 / 2 : ℝ) * Real.log (1 + ‖k⁻¹ • y‖ ^ 2)
    Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (f y)) volume ∧
      (∫ y : EuclideanSpace ℝ (Fin 2), Real.exp (f y)) = 2 * Real.pi * k ^ 2 ∧
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).tilted f =
        TauCeti.Probability.multivariateTMeasure 0
          (k ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 := by
  intro f
  let S : Matrix (Fin 2) (Fin 2) ℝ := k ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hS : S.PosDef := Matrix.PosDef.one.smul (sq_pos_of_pos hk)
  have hexp_eq : ∀ y : EuclideanSpace ℝ (Fin 2),
      Real.exp (f y) =
        (2 * Real.pi * k ^ 2) * TauCeti.Probability.multivariateTPDFReal 0 S 1 y := by
    intro y
    rw [bivariateIsoCauchyPDF_zero_eq hk y]
    dsimp only [f]
    have hpow : (1 + ‖k⁻¹ • y‖ ^ 2) ^ (-(3 / 2 : ℝ)) =
        ((1 + ‖k⁻¹ • y‖ ^ 2) ^ ((3 : ℝ) / 2))⁻¹ := by
      rw [show -(3 / 2 : ℝ) = -((3 : ℝ) / 2) by ring, Real.rpow_neg (by positivity)]
    have hnorm : 1 + ‖k⁻¹ • y‖ ^ 2 = (y 0 ^ 2 + y 1 ^ 2 + k ^ 2) / k ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hk, mul_pow, inv_pow,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      field_simp [hk.ne']; ring
    have hk3 : (k ^ 2) ^ ((3 : ℝ) / 2) = k ^ 3 := by
      rw [← Real.rpow_natCast k 2, ← Real.rpow_mul hk.le]; norm_num
    have hrpow : (y 0 ^ 2 + y 1 ^ 2 + k ^ 2) ^ ((3 : ℝ) / 2) =
        k ^ 3 * (1 + ‖k⁻¹ • y‖ ^ 2) ^ ((3 : ℝ) / 2) := by
      rw [hnorm, Real.div_rpow (by positivity) (by positivity), hk3]
      field_simp [pow_ne_zero 3 hk.ne']
    rw [mul_comm (-(3 / 2 : ℝ)), ← Real.rpow_def_of_pos (by positivity), hpow, hrpow]
    field_simp [Real.pi_ne_zero, hk.ne']
  have hint_pdf : Integrable (TauCeti.Probability.multivariateTPDFReal 0 S 1) volume :=
    Integrable.of_integral_ne_zero (by
      rw [TauCeti.Probability.integral_multivariateTPDFReal_eq_one 0 zero_lt_one hS]
      exact one_ne_zero)
  have hint_exp : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (f y)) volume :=
    (hint_pdf.const_mul (2 * Real.pi * k ^ 2)).congr
      (Filter.Eventually.of_forall fun y ↦ (hexp_eq y).symm)
  have hint_val : (∫ y : EuclideanSpace ℝ (Fin 2), Real.exp (f y)) = 2 * Real.pi * k ^ 2 := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hexp_eq), integral_const_mul,
      TauCeti.Probability.integral_multivariateTPDFReal_eq_one 0 zero_lt_one hS, mul_one]
  refine ⟨hint_exp, hint_val, ?_⟩
  rw [Measure.tilted, hint_val,
    TauCeti.Probability.multivariateTMeasure_eq_withDensity 0 zero_lt_one hS]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [hexp_eq y, TauCeti.Probability.multivariateTPDF_eq_ofReal,
    mul_div_cancel_left₀ _ (by positivity)]

private lemma boltzmannEntropy_map_measurableEmbedding {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {m μ : Measure X} [SigmaFinite m] [SigmaFinite μ] {f : X → Y}
    (hf : MeasurableEmbedding f) :
    TauCeti.boltzmannEntropy (m.map f) (μ.map f) = TauCeti.boltzmannEntropy m μ := by
  have _ := hf.sigmaFinite_map (μ := m)
  have _ := hf.sigmaFinite_map (μ := μ)
  by_cases hac : μ ≪ m
  · rw [TauCeti.boltzmannEntropy_of_absolutelyContinuous (hf.absolutelyContinuous_map hac),
      TauCeti.boltzmannEntropy_of_absolutelyContinuous hac,
      TauCeti.potentialEnergy_map (by fun_prop) hf.measurable.aemeasurable]
    exact TauCeti.potentialEnergy_congr_ae ((hf.rnDeriv_map μ m).mono fun x hx ↦ by simp [hx])
  · have hac' : ¬ μ.map f ≪ m.map f := fun h ↦ hac fun s hs ↦ by
      have hμs := h (by rw [hf.map_apply, hf.injective.preimage_image]; exact hs)
      rwa [hf.map_apply, hf.injective.preimage_image] at hμs
    rw [TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hac',
      TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hac]

private lemma relDiffEntropy_bivariateIsoCauchy_center (x : EuclideanSpace ℝ (Fin 2))
    {lam : ℝ} (hlam : 0 < lam) :
    InformationTheory.relDiffEntropy volume
      (TauCeti.Probability.multivariateTMeasure x
        (lam ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1) =
      (Real.log (2 * Real.pi * Real.exp 3 * lam ^ 2) : EReal) := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := lam ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hS : S.PosSemidef := Matrix.PosSemidef.one.smul (sq_nonneg lam)
  have _ := TauCeti.Probability.isProbabilityMeasure_multivariateTMeasure
    (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one hS
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ EuclideanSpace ℝ (Fin 2) := MeasurableEquiv.addRight x
  have haff : (TauCeti.Probability.multivariateTMeasure 0 S 1).map e =
      TauCeti.Probability.multivariateTMeasure x S 1 := by
    have haff' := TauCeti.Probability.map_affine_multivariateTMeasure 0 hS 1
      (1 : Matrix (Fin 2) (Fin 2) ℝ) x
    simp only [Matrix.toLpLin_one, LinearMap.id_apply, zero_add, Matrix.one_mul,
      Matrix.transpose_one, Matrix.mul_one] at haff'
    exact haff'
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 2))).map e = volume :=
    map_add_right_eq_self volume x
  rw [← haff, InformationTheory.relDiffEntropy_def, ← hvol,
    boltzmannEntropy_map_measurableEmbedding e.measurableEmbedding,
    ← InformationTheory.relDiffEntropy_def, relDiffEntropy_bivariateIsoCauchy hlam]

private lemma lintegral_klDiv_additive_bridge {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    (μ : Measure α) [IsProbabilityMeasure μ] (κ : ProbabilityTheory.Kernel α β)
    [ProbabilityTheory.IsMarkovKernel κ] (ν : Measure β) [IsProbabilityMeasure ν]
    (g : β → ℝ) (hg_meas : Measurable g) (hg0 : ∀ y, 0 ≤ g y)
    (hg_int_out : Integrable g (κ ∘ₘ μ)) (hg_int_ker : ∀ x, Integrable g (κ x))
    (c b : ℝ) (hc : 0 < c)
    (hkl_eq : ∀ x,
      (InformationTheory.klDiv (κ x) ν : EReal) = ((c * ∫ y, g y ∂(κ x) + b : ℝ) : EReal)) :
    ∫⁻ x, InformationTheory.klDiv (κ x) ν ∂μ = ENNReal.ofReal (c * (∫ y, g y ∂(κ ∘ₘ μ)) + b) := by
  have hne : ∀ x, InformationTheory.klDiv (κ x) ν ≠ ∞ := fun x htop ↦ by
    have hx := hkl_eq x
    rw [htop, EReal.coe_ennreal_top] at hx
    exact EReal.coe_ne_top _ hx.symm
  have hpt : ∀ x, InformationTheory.klDiv (κ x) ν = ENNReal.ofReal (c * (∫ y, g y ∂(κ x)) + b) := by
    intro x
    have hx := hkl_eq x
    rw [← EReal.coe_ennreal_toReal (hne x), EReal.coe_eq_coe_iff] at hx
    rw [← ENNReal.ofReal_toReal (hne x), hx]
  let b_pos : ℝ := max b 0
  let b_neg : ℝ := max (-b) 0
  have hb_pos : 0 ≤ b_pos := le_max_right _ _
  have hb_neg : 0 ≤ b_neg := le_max_right _ _
  have hb_split : b = b_pos - b_neg := (max_zero_sub_max_neg_zero_eq_self b).symm
  have hadd_pt : ∀ x,
      InformationTheory.klDiv (κ x) ν + ENNReal.ofReal b_neg =
        ENNReal.ofReal c * (∫⁻ y, ENNReal.ofReal (g y) ∂(κ x)) + ENNReal.ofReal b_pos := by
    intro x
    have hx_nonneg : 0 ≤ c * (∫ y, g y ∂(κ x)) + b := by
      have hx := hkl_eq x
      rw [← EReal.coe_ennreal_toReal (hne x), EReal.coe_eq_coe_iff] at hx
      linarith [ENNReal.toReal_nonneg (a := InformationTheory.klDiv (κ x) ν)]
    have hg_nonneg : 0 ≤ c * ∫ y, g y ∂(κ x) := mul_nonneg hc.le (integral_nonneg hg0)
    have hlin_x : ENNReal.ofReal (∫ y, g y ∂(κ x)) = ∫⁻ y, ENNReal.ofReal (g y) ∂(κ x) :=
      ofReal_integral_eq_lintegral_ofReal (hg_int_ker x) (Filter.Eventually.of_forall hg0)
    rw [hpt x, ← ENNReal.ofReal_add hx_nonneg hb_neg,
      show c * (∫ y, g y ∂(κ x)) + b + b_neg = c * (∫ y, g y ∂(κ x)) + b_pos by linarith,
      ENNReal.ofReal_add hg_nonneg hb_pos, ENNReal.ofReal_mul hc.le, hlin_x]
  have hkl_meas : Measurable (fun x ↦ InformationTheory.klDiv (κ x) ν) := by
    simpa only [ProbabilityTheory.Kernel.const_apply] using
      ProbabilityTheory.Kernel.measurable_klDiv κ (ProbabilityTheory.Kernel.const α ν)
  have hlin_meas : Measurable (fun x ↦ ∫⁻ y, ENNReal.ofReal (g y) ∂(κ x)) :=
    (ENNReal.measurable_ofReal.comp hg_meas).lintegral_kernel
  have hint_eq :
      (∫⁻ x, InformationTheory.klDiv (κ x) ν ∂μ) + ENNReal.ofReal b_neg =
        ENNReal.ofReal c * (∫⁻ x, ∫⁻ y, ENNReal.ofReal (g y) ∂(κ x) ∂μ) + ENNReal.ofReal b_pos := by
    have h1 := lintegral_add_right (μ := μ) (fun x ↦ InformationTheory.klDiv (κ x) ν)
      (g := fun _ ↦ ENNReal.ofReal b_neg) measurable_const
    have h2 := lintegral_add_right (μ := μ)
      (fun x ↦ ENNReal.ofReal c * (∫⁻ y, ENNReal.ofReal (g y) ∂(κ x)))
      (g := fun _ ↦ ENNReal.ofReal b_pos) measurable_const
    have hcongr := lintegral_congr (μ := μ) hadd_pt
    rw [h1, h2, lintegral_const_mul _ hlin_meas] at hcongr
    simpa only [lintegral_const, measure_univ, mul_one] using hcongr
  have hbind : (∫⁻ x, ∫⁻ y, ENNReal.ofReal (g y) ∂(κ x) ∂μ) =
      ENNReal.ofReal (∫ y, g y ∂(κ ∘ₘ μ)) := by
    rw [← Measure.lintegral_bind κ.aemeasurable
        (by fun_prop : Measurable (fun y ↦ ENNReal.ofReal (g y))).aemeasurable,
      ← ofReal_integral_eq_lintegral_ofReal hg_int_out (Filter.Eventually.of_forall hg0)]
  rw [hbind, ← ENNReal.ofReal_mul hc.le] at hint_eq
  have hIg_nonneg : 0 ≤ c * ∫ y, g y ∂(κ ∘ₘ μ) := mul_nonneg hc.le (integral_nonneg hg0)
  have hsum_nonneg : 0 ≤ c * (∫ y, g y ∂(κ ∘ₘ μ)) + b := by
    have hle : ENNReal.ofReal b_neg ≤ ENNReal.ofReal (c * (∫ y, g y ∂(κ ∘ₘ μ)) + b_pos) := by
      rw [ENNReal.ofReal_add hIg_nonneg hb_pos, ← hint_eq]; exact le_add_self
    linarith [(ENNReal.ofReal_le_ofReal_iff (add_nonneg hIg_nonneg hb_pos)).mp hle]
  rw [← ENNReal.ofReal_add hIg_nonneg hb_pos,
    show c * (∫ y, g y ∂(κ ∘ₘ μ)) + b_pos = (c * (∫ y, g y ∂(κ ∘ₘ μ)) + b) + b_neg by linarith,
    ENNReal.ofReal_add hsum_nonneg hb_neg] at hint_eq
  exact ennreal_eq_of_add_right ENNReal.ofReal_ne_top hint_eq

private lemma channelMutualInfo_eq_relDiffEntropy_sub_of_tilted
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {m : Measure β} [NeZero m]
    (μ : Measure α) [IsProbabilityMeasure μ]
    (κ : ProbabilityTheory.Kernel α β) [ProbabilityTheory.IsMarkovKernel κ]
    (ν : Measure β) [IsProbabilityMeasure ν]
    (f : β → ℝ) (hexp_int : Integrable (fun y : β ↦ Real.exp (f y)) m)
    (hf_int : Integrable f (κ ∘ₘ μ))
    {H_N : ℝ} (hH_N : InformationTheory.relDiffEntropy m ν = (H_N : EReal))
    (htilt : m.tilted f = ν)
    (hsum : InformationTheory.channelMutualInfo μ κ + InformationTheory.klDiv (κ ∘ₘ μ) ν =
      ENNReal.ofReal (-(∫ y : β, f y ∂(κ ∘ₘ μ)) + Real.log (∫ y : β, Real.exp (f y) ∂m) - H_N)) :
    (InformationTheory.channelMutualInfo μ κ : EReal) =
      InformationTheory.relDiffEntropy m (κ ∘ₘ μ) - InformationTheory.relDiffEntropy m ν := by
  let μ_out := κ ∘ₘ μ
  let L : ℝ := -(∫ y : β, f y ∂μ_out) + Real.log (∫ y : β, Real.exp (f y) ∂m) - H_N
  have hsum' : InformationTheory.channelMutualInfo μ κ + InformationTheory.klDiv μ_out ν =
      ENNReal.ofReal L := hsum
  have hL_nonneg : 0 ≤ L := by
    by_contra hneg
    push Not at hneg
    have hsum0 : InformationTheory.channelMutualInfo μ κ + InformationTheory.klDiv μ_out ν = 0 := by
      rw [hsum', ENNReal.ofReal_of_nonpos hneg.le]
    have hμ_eq : μ_out = ν := InformationTheory.klDiv_eq_zero_iff.mp (add_eq_zero.mp hsum0).2
    have hkl_ν := TauCeti.klDiv_tilted_eq_boltzmannEntropy (m := m) (μ := ν) hexp_int
      (by rwa [← hμ_eq])
    have hboltz_ν : TauCeti.boltzmannEntropy m ν = ((-H_N : ℝ) : EReal) := by
      rw [InformationTheory.relDiffEntropy_def] at hH_N
      exact neg_inj.mp (by simpa using hH_N)
    rw [htilt, InformationTheory.klDiv_self, EReal.coe_ennreal_zero, hboltz_ν, probReal_univ,
      one_mul, ereal_add_one_sub_coe_one, ← hμ_eq] at hkl_ν
    have hL_zero : (0 : EReal) = (L : EReal) := by
      rw [hkl_ν, ← EReal.coe_sub, ← EReal.coe_add]
      dsimp only [L]
      congr 1
      ring
    exact hneg.ne ((EReal.coe_eq_coe_iff (x := 0) (y := L)).mp hL_zero).symm
  have hfin_sum :
      InformationTheory.channelMutualInfo μ κ + InformationTheory.klDiv μ_out ν ≠ ∞ := by
    rw [hsum']; exact ENNReal.ofReal_ne_top
  have hfin_kl : InformationTheory.klDiv μ_out ν ≠ ∞ := (ENNReal.add_ne_top.mp hfin_sum).2
  have hkl_out := TauCeti.klDiv_tilted_eq_boltzmannEntropy (m := m) (μ := μ_out) hexp_int hf_int
  rw [htilt, probReal_univ, one_mul, ereal_add_one_sub_coe_one] at hkl_out
  have hboltz_ne_top : TauCeti.boltzmannEntropy m μ_out ≠ ⊤ := by
    intro htop
    rw [htop, EReal.top_sub_coe, EReal.top_add_coe, ← EReal.coe_ennreal_toReal hfin_kl] at hkl_out
    exact EReal.coe_ne_top _ hkl_out
  have hboltz_ne_bot : TauCeti.boltzmannEntropy m μ_out ≠ ⊥ :=
    TauCeti.boltzmannEntropy_ne_bot_of_integrable_exp hexp_int hf_int
  set r : ℝ := (TauCeti.boltzmannEntropy m μ_out).toReal
  have hr_eq : TauCeti.boltzmannEntropy m μ_out = (r : EReal) :=
    (EReal.coe_toReal hboltz_ne_top hboltz_ne_bot).symm
  have hdiff_out : InformationTheory.relDiffEntropy m μ_out = ((-r : ℝ) : EReal) := by
    rw [InformationTheory.relDiffEntropy_def, hr_eq, EReal.coe_neg]
  rw [hr_eq, ← EReal.coe_ennreal_toReal hfin_kl] at hkl_out
  have hkl_real : (InformationTheory.klDiv μ_out ν).toReal =
      r - (∫ y : β, f y ∂μ_out) + Real.log (∫ y : β, Real.exp (f y) ∂m) := by
    have hkl_out' : (((InformationTheory.klDiv μ_out ν).toReal : ℝ) : EReal) =
        ((r - (∫ y : β, f y ∂μ_out) + Real.log (∫ y : β, Real.exp (f y) ∂m) : ℝ) : EReal) := by
      rw [hkl_out]; simp only [EReal.coe_sub, EReal.coe_add]
    exact EReal.coe_eq_coe_iff.mp hkl_out'
  have hsum_cast := congrArg (fun z : ℝ≥0∞ ↦ (z : EReal)) hsum'
  rw [EReal.coe_ennreal_add, EReal.coe_ennreal_ofReal, max_eq_left hL_nonneg,
    ← EReal.coe_ennreal_toReal (ENNReal.add_ne_top.mp hfin_sum).1,
    ← EReal.coe_ennreal_toReal hfin_kl, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hsum_cast
  rw [hH_N, hdiff_out, ← EReal.coe_sub,
    ← EReal.coe_ennreal_toReal (ENNReal.add_ne_top.mp hfin_sum).1, EReal.coe_eq_coe_iff]
  dsimp only [L] at hsum_cast
  linarith

private lemma mutualInfoRV_add_eq_channelMutualInfo {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [AddCommGroup E] [MeasurableAdd₂ E] {P : Measure Ω} {X N : Ω → E}
    {ν : Measure E} [IsProbabilityMeasure ν] (κ : ProbabilityTheory.Kernel E E)
    [ProbabilityTheory.IsMarkovKernel κ] (hXN : ProbabilityTheory.IndepFun X N P)
    (hX : AEMeasurable X P) (hN : ProbabilityTheory.HasLaw N ν P)
    (hκ : ∀ x : E, ν.map (fun y : E ↦ x + y) = κ x) :
    InformationTheory.mutualInfoRV X (X + N) P =
      InformationTheory.channelMutualInfo (P.map X) κ := by
  have _ := hN.isProbabilityMeasure
  have _ : IsProbabilityMeasure (P.map X) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hX MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  let Φ : E × E → E × E := fun p ↦ (p.1, p.1 + p.2)
  have hΦ : Measurable Φ := measurable_fst.prodMk (measurable_fst.add measurable_snd)
  have hjoint : P.map (fun ω : Ω ↦ (X ω, N ω)) = (P.map X).prod ν := by
    rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hX hN.aemeasurable).mp hXN,
      hN.map_eq]
  have hcomp : P.map (fun ω : Ω ↦ (X ω, X ω + N ω)) = ((P.map X).prod ν).map Φ := by
    rw [← hjoint, AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable (hX.prodMk hN.aemeasurable)]
    rfl
  have hprod : P.map (fun ω : Ω ↦ (X ω, X ω + N ω)) = (P.map X) ⊗ₘ κ := by
    rw [hcomp]
    ext s hs
    rw [Measure.map_apply hΦ hs, Measure.prod_apply (hΦ hs), Measure.compProd_apply hs]
    refine lintegral_congr fun x ↦ ?_
    rw [← hκ x, Measure.map_apply (measurable_const_add x) (measurable_prodMk_left hs)]
    rfl
  rw [InformationTheory.mutualInfoRV_def]
  change InformationTheory.mutualInfo (P.map fun ω : Ω ↦ (X ω, X ω + N ω)) = _
  rw [hprod, ← InformationTheory.channelMutualInfo_def]

/-! ### Part 1: Additive Channel Mutual Information and Kemperman–Golden Capacity Bridges -/

private lemma channelMutualInfo_additiveCauchy1D_add_klDiv_of_integrable {lam k : ℝ}
    (hlam : 0 < lam) (hk : 0 < k) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun y : ℝ ↦ Real.log (1 + (y / k) ^ 2))
      (additiveCauchyKernel1D lam ∘ₘ μ)) :
    InformationTheory.channelMutualInfo μ (additiveCauchyKernel1D lam) +
      InformationTheory.klDiv (additiveCauchyKernel1D lam ∘ₘ μ)
        (cauchyMeasure 0 (NNReal.mk k hk.le)) =
      ENNReal.ofReal ((∫ y : ℝ, Real.log (1 + (y / k) ^ 2) ∂(additiveCauchyKernel1D lam ∘ₘ μ)) +
        (Real.log (Real.pi * k) - Real.log (4 * Real.pi * lam))) := by
  let κ := additiveCauchyKernel1D lam
  let ν := cauchyMeasure 0 (NNReal.mk k hk.le)
  have _ := isMarkovKernel_additiveCauchyKernel1D hlam
  obtain ⟨hexp_int, hexp_val, htilt⟩ := tilted_volume_1d hk
  rw [InformationTheory.channelMutualInfo_add_klDiv_comp μ κ ν,
    ← one_mul (∫ y : ℝ, Real.log (1 + (y / k) ^ 2) ∂(κ ∘ₘ μ))]
  refine lintegral_klDiv_additive_bridge μ κ ν (fun y : ℝ ↦ Real.log (1 + (y / k) ^ 2))
    (by fun_prop) (fun y ↦ Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _)))
    hint (fun x ↦ ?_) 1 (Real.log (Real.pi * k) - Real.log (4 * Real.pi * lam)) zero_lt_one ?_
  · rw [additiveCauchyKernel1D_apply hlam x]
    exact integrable_log_one_add_div_sq_cauchyMeasure x hlam hk
  · intro x
    have _ : IsProbabilityMeasure (κ x) := ProbabilityTheory.IsMarkovKernel.isProbabilityMeasure x
    have hkx : κ x = cauchyMeasure x (NNReal.mk lam hlam.le) := additiveCauchyKernel1D_apply hlam x
    have hboltz : TauCeti.boltzmannEntropy volume (κ x) =
        -((Real.log (4 * Real.pi * lam) : ℝ) : EReal) := by
      have hent := diffEntropy_cauchyMeasure x hlam
      rw [← hkx, InformationTheory.diffEntropy_def, InformationTheory.relDiffEntropy_def] at hent
      exact neg_inj.mp (by simpa using hent)
    have hf_int : Integrable (fun y : ℝ ↦ -Real.log (1 + (y / k) ^ 2)) (κ x) := by
      rw [hkx]; exact (integrable_log_one_add_div_sq_cauchyMeasure x hlam hk).neg
    have hkl := TauCeti.klDiv_tilted_eq_boltzmannEntropy (m := volume) (μ := κ x) hexp_int hf_int
    rw [htilt, hexp_val, hboltz, probReal_univ, one_mul, integral_neg,
      ereal_add_one_sub_coe_one] at hkl
    rw [hkl, ← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    ring

/-- Kemperman–Golden capacity bridge for the zero-drift 2D FAP channel: if `0 < λ ≤ k` and the
channel output `additiveCauchyKernel1D lam ∘ₘ μ` satisfies `𝔼[log (1 + (Y / k)²)] = 2 log 2`,
then `I(μ, κ_λ) + D(κ_λ ∘ₘ μ ‖ Cauchy(0, k)) = log (k / λ)`. -/
theorem channelMutualInfo_additiveCauchy1D_add_klDiv {lam k : ℝ} (hlam : 0 < lam)
    (hk : lam ≤ k) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h_mom : ∫ y : ℝ, Real.log (1 + (y / k) ^ 2) ∂(additiveCauchyKernel1D lam ∘ₘ μ) =
      2 * Real.log 2) :
    InformationTheory.channelMutualInfo μ (additiveCauchyKernel1D lam) +
      InformationTheory.klDiv (additiveCauchyKernel1D lam ∘ₘ μ)
        (cauchyMeasure 0 (NNReal.mk k (hlam.trans_le hk).le)) =
      ENNReal.ofReal (Real.log (k / lam)) := by
  have hk_pos : 0 < k := hlam.trans_le hk
  have hint : Integrable (fun y : ℝ ↦ Real.log (1 + (y / k) ^ 2))
      (additiveCauchyKernel1D lam ∘ₘ μ) :=
    Integrable.of_integral_ne_zero (by rw [h_mom]; positivity)
  rw [channelMutualInfo_additiveCauchy1D_add_klDiv_of_integrable hlam hk_pos μ hint, h_mom]
  congr 1
  have hlog : Real.log (4 * Real.pi * lam) = 2 * Real.log 2 + Real.log (Real.pi * lam) := by
    rw [show (4 : ℝ) * Real.pi * lam = (Real.pi * lam) * 2 ^ 2 by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    ring
  rw [hlog, Real.log_div hk_pos.ne' hlam.ne',
    Real.log_mul Real.pi_ne_zero hk_pos.ne', Real.log_mul Real.pi_ne_zero hlam.ne']
  ring

/-- Differential-entropy decomposition for the zero-drift 2D FAP channel: whenever
`y ↦ log (1 + (y / k)²)` (`k > 0`) is integrable under the output
`μ_out = additiveCauchyKernel1D lam ∘ₘ μ`, the mutual information equals `h(μ_out) - h(N)`. -/
theorem channelMutualInfo_additiveCauchy1D_eq_diffEntropy_sub {lam k : ℝ} (hlam : 0 < lam)
    (hk : 0 < k) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hint : Integrable (fun y : ℝ ↦ Real.log (1 + (y / k) ^ 2))
      (additiveCauchyKernel1D lam ∘ₘ μ)) :
    (InformationTheory.channelMutualInfo μ (additiveCauchyKernel1D lam) : EReal) =
      InformationTheory.diffEntropy (additiveCauchyKernel1D lam ∘ₘ μ) -
        InformationTheory.diffEntropy (cauchyMeasure 0 (NNReal.mk lam hlam.le)) := by
  have hint_lam := integrable_log_one_add_div_change_scale_1D hk hlam hint
  have _ := isMarkovKernel_additiveCauchyKernel1D hlam
  obtain ⟨hexp_int, hexp_val, htilt⟩ := tilted_volume_1d hlam
  rw [InformationTheory.diffEntropy_def, InformationTheory.diffEntropy_def]
  refine channelMutualInfo_eq_relDiffEntropy_sub_of_tilted μ (additiveCauchyKernel1D lam)
    (cauchyMeasure 0 (NNReal.mk lam hlam.le))
    (fun y : ℝ ↦ -Real.log (1 + (y / lam) ^ 2)) hexp_int hint_lam.neg
    (diffEntropy_cauchyMeasure 0 hlam) htilt ?_
  rw [channelMutualInfo_additiveCauchy1D_add_klDiv_of_integrable hlam hlam μ hint_lam]
  congr 1
  rw [integral_neg, hexp_val]
  have hlog : Real.log (4 * Real.pi * lam) = Real.log 4 + Real.log (Real.pi * lam) := by
    rw [show (4 : ℝ) * Real.pi * lam = 4 * (Real.pi * lam) by ring,
      Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (mul_pos Real.pi_pos hlam).ne']
  linarith

/-- Random-variable form of `channelMutualInfo_additiveCauchy1D_eq_diffEntropy_sub`: for
independent `X` and `N ~ Cauchy(0, λ)` with `Y = X + N`, `I(X; Y) = h(Y) - h(N)`. -/
theorem mutualInfo_eq_diffEntropy_sub_1d {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X N : Ω → ℝ} {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k)
    (hXN : ProbabilityTheory.IndepFun X N P) (hX : AEMeasurable X P)
    (hN : ProbabilityTheory.HasLaw N (cauchyMeasure 0 (NNReal.mk lam hlam.le)) P)
    (hint : Integrable (fun ω : Ω ↦ Real.log (1 + ((X ω + N ω) / k) ^ 2)) P) :
    (InformationTheory.mutualInfoRV X (X + N) P : EReal) =
      InformationTheory.diffEntropy (P.map (X + N)) -
        InformationTheory.diffEntropy (cauchyMeasure 0 (NNReal.mk lam hlam.le)) := by
  have _ := hN.isProbabilityMeasure
  have _ := isMarkovKernel_additiveCauchyKernel1D hlam
  have hlaw_sum := hasLaw_add_eq_comp_additiveCauchyKernel1D hlam hXN ⟨hX, rfl⟩ hN
  have hint_out : Integrable (fun y : ℝ ↦ Real.log (1 + (y / k) ^ 2))
      (additiveCauchyKernel1D lam ∘ₘ (P.map X)) := by
    rwa [← hlaw_sum.map_eq,
      integrable_map_measure (Measurable.aestronglyMeasurable (by fun_prop)) hlaw_sum.aemeasurable]
  rw [mutualInfoRV_add_eq_channelMutualInfo (additiveCauchyKernel1D lam) hXN hX hN fun x ↦ by
    rw [additiveCauchyKernel1D_apply hlam x]
    have haff := TauCeti.Probability.cauchyMeasure_map_add_const 0 x (NNReal.mk lam hlam.le)
    rw [zero_add] at haff
    convert haff using 2
    ext y
    exact add_comm x y]
  rw [hlaw_sum.map_eq]
  exact channelMutualInfo_additiveCauchy1D_eq_diffEntropy_sub hlam hk (P.map X) hint_out

private lemma channelMutualInfo_additiveCauchy2D_add_klDiv_of_integrable {lam k : ℝ}
    (hlam : 0 < lam) (hk : 0 < k) (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    [IsProbabilityMeasure μ]
    (hint : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log (1 + ‖k⁻¹ • y‖ ^ 2))
      (additiveCauchyKernel2D lam ∘ₘ μ)) :
    InformationTheory.channelMutualInfo μ (additiveCauchyKernel2D lam) +
      InformationTheory.klDiv (additiveCauchyKernel2D lam ∘ₘ μ)
        (TauCeti.Probability.multivariateTMeasure 0
          (k ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1) =
      ENNReal.ofReal ((3 / 2 : ℝ) *
        (∫ y : EuclideanSpace ℝ (Fin 2), Real.log (1 + ‖k⁻¹ • y‖ ^ 2)
          ∂(additiveCauchyKernel2D lam ∘ₘ μ)) +
        (Real.log (2 * Real.pi * k ^ 2) - Real.log (2 * Real.pi * Real.exp 3 * lam ^ 2))) := by
  let κ := additiveCauchyKernel2D lam
  let ν := TauCeti.Probability.multivariateTMeasure 0
    (k ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1
  have _ := isMarkovKernel_additiveCauchyKernel2D hlam
  have _ := TauCeti.Probability.isProbabilityMeasure_multivariateTMeasure
    (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one (Matrix.PosSemidef.one.smul (sq_nonneg k))
  obtain ⟨hexp_int, hexp_val, htilt⟩ := tilted_volume_2d hk
  rw [InformationTheory.channelMutualInfo_add_klDiv_comp μ κ ν]
  refine lintegral_klDiv_additive_bridge μ κ ν
    (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log (1 + ‖k⁻¹ • y‖ ^ 2))
    (by fun_prop) (fun y ↦ Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _)))
    hint (fun x ↦ ?_) (3 / 2 : ℝ)
    (Real.log (2 * Real.pi * k ^ 2) - Real.log (2 * Real.pi * Real.exp 3 * lam ^ 2))
    (by norm_num) ?_
  · rw [additiveCauchyKernel2D_apply hlam x]
    exact integrable_log_one_add_norm_sq_bivariateIsoCauchy_center x hlam hk
  · intro x
    have _ : IsProbabilityMeasure (κ x) := ProbabilityTheory.IsMarkovKernel.isProbabilityMeasure x
    have hkx : κ x = TauCeti.Probability.multivariateTMeasure x
        (lam ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 := additiveCauchyKernel2D_apply hlam x
    have hboltz : TauCeti.boltzmannEntropy volume (κ x) =
        -((Real.log (2 * Real.pi * Real.exp 3 * lam ^ 2) : ℝ) : EReal) := by
      have hent := relDiffEntropy_bivariateIsoCauchy_center x hlam
      rw [← hkx, InformationTheory.relDiffEntropy_def] at hent
      exact neg_inj.mp (by simpa using hent)
    have hf_int : Integrable
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(3 / 2 : ℝ) * Real.log (1 + ‖k⁻¹ • y‖ ^ 2))
        (κ x) := by
      rw [hkx]
      exact (integrable_log_one_add_norm_sq_bivariateIsoCauchy_center x hlam hk).const_mul _
    have hkl := TauCeti.klDiv_tilted_eq_boltzmannEntropy (m := volume) (μ := κ x) hexp_int hf_int
    have hf_val : (∫ y : EuclideanSpace ℝ (Fin 2),
        -(3 / 2 : ℝ) * Real.log (1 + ‖k⁻¹ • y‖ ^ 2) ∂(κ x)) =
        -(3 / 2 : ℝ) * (∫ y : EuclideanSpace ℝ (Fin 2), Real.log (1 + ‖k⁻¹ • y‖ ^ 2) ∂(κ x)) :=
      integral_const_mul _ _
    rw [htilt, hexp_val, hboltz, probReal_univ, one_mul, hf_val,
      ereal_add_one_sub_coe_one] at hkl
    rw [hkl, ← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    ring

/-- Kemperman–Golden capacity bridge for the zero-drift 3D FAP channel: if `0 < λ ≤ k` and the
channel output `additiveCauchyKernel2D lam ∘ₘ μ` satisfies `𝔼[log (1 + ‖k⁻¹ • Y‖²)] = 2`, then
`I(μ, κ_λ) + D(κ_λ ∘ₘ μ ‖ Cauchy₂(0, k² I₂)) = 2 log (k / λ)`. -/
theorem channelMutualInfo_additiveCauchy2D_add_klDiv {lam k : ℝ} (hlam : 0 < lam)
    (hk : lam ≤ k) (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ]
    (h_mom : ∫ y : EuclideanSpace ℝ (Fin 2),
      Real.log (1 + ‖k⁻¹ • y‖ ^ 2) ∂(additiveCauchyKernel2D lam ∘ₘ μ) = 2) :
    InformationTheory.channelMutualInfo μ (additiveCauchyKernel2D lam) +
      InformationTheory.klDiv (additiveCauchyKernel2D lam ∘ₘ μ)
        (TauCeti.Probability.multivariateTMeasure 0
          (k ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1) =
      ENNReal.ofReal (2 * Real.log (k / lam)) := by
  have hk_pos : 0 < k := hlam.trans_le hk
  have hint : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log (1 + ‖k⁻¹ • y‖ ^ 2))
      (additiveCauchyKernel2D lam ∘ₘ μ) :=
    Integrable.of_integral_ne_zero (by rw [h_mom]; positivity)
  rw [channelMutualInfo_additiveCauchy2D_add_klDiv_of_integrable hlam hk_pos μ hint, h_mom]
  congr 1
  have hlog : Real.log (2 * Real.pi * Real.exp 3 * lam ^ 2) =
      3 + Real.log (2 * Real.pi * lam ^ 2) := by
    rw [show 2 * Real.pi * Real.exp 3 * lam ^ 2 = (2 * Real.pi * lam ^ 2) * Real.exp 3 by ring,
      Real.log_mul (by positivity) (Real.exp_pos 3).ne', Real.log_exp]
    ring
  rw [hlog, Real.log_div hk_pos.ne' hlam.ne',
    Real.log_mul (by positivity) (pow_pos hk_pos 2).ne',
    Real.log_mul (by positivity) (pow_pos hlam 2).ne', Real.log_pow, Real.log_pow]
  ring

/-- Differential-entropy decomposition for the zero-drift 3D FAP channel: whenever
`y ↦ log (1 + ‖k⁻¹ • y‖²)` (`k > 0`) is integrable under the output
`μ_out = additiveCauchyKernel2D lam ∘ₘ μ`, the mutual information equals `h(μ_out) - h(N)`. -/
theorem channelMutualInfo_additiveCauchy2D_eq_relDiffEntropy_sub {lam k : ℝ} (hlam : 0 < lam)
    (hk : 0 < k) (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ]
    (hint : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log (1 + ‖k⁻¹ • y‖ ^ 2))
      (additiveCauchyKernel2D lam ∘ₘ μ)) :
    (InformationTheory.channelMutualInfo μ (additiveCauchyKernel2D lam) : EReal) =
      InformationTheory.relDiffEntropy volume (additiveCauchyKernel2D lam ∘ₘ μ) -
        InformationTheory.relDiffEntropy volume
          (TauCeti.Probability.multivariateTMeasure 0
            (lam ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1) := by
  have hint_lam := integrable_log_one_add_norm_change_scale_2D hk hlam hint
  have _ := isMarkovKernel_additiveCauchyKernel2D hlam
  have _ := TauCeti.Probability.isProbabilityMeasure_multivariateTMeasure
    (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one (Matrix.PosSemidef.one.smul (sq_nonneg lam))
  obtain ⟨hexp_int, hexp_val, htilt⟩ := tilted_volume_2d hlam
  refine channelMutualInfo_eq_relDiffEntropy_sub_of_tilted μ (additiveCauchyKernel2D lam)
    (TauCeti.Probability.multivariateTMeasure 0 (lam ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1)
    (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(3 / 2 : ℝ) * Real.log (1 + ‖lam⁻¹ • y‖ ^ 2))
    hexp_int (hint_lam.const_mul _) (relDiffEntropy_bivariateIsoCauchy hlam) htilt ?_
  rw [channelMutualInfo_additiveCauchy2D_add_klDiv_of_integrable hlam hlam μ hint_lam]
  congr 1
  rw [integral_const_mul, hexp_val]
  have hlog : Real.log (2 * Real.pi * Real.exp 3 * lam ^ 2) =
      3 + Real.log (2 * Real.pi * lam ^ 2) := by
    rw [show 2 * Real.pi * Real.exp 3 * lam ^ 2 = (2 * Real.pi * lam ^ 2) * Real.exp 3 by ring,
      Real.log_mul (by positivity) (Real.exp_pos 3).ne', Real.log_exp]
    ring
  linarith

/-- Random-variable form of `channelMutualInfo_additiveCauchy2D_eq_relDiffEntropy_sub`: for
independent `X` and `N ~ Cauchy₂(0, λ² I₂)` with `Y = X + N`, `I(X; Y) = h(Y) - h(N)`. -/
theorem mutualInfo_eq_relDiffEntropy_sub_2d {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X N : Ω → EuclideanSpace ℝ (Fin 2)} {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k)
    (hXN : ProbabilityTheory.IndepFun X N P) (hX : AEMeasurable X P)
    (hN : ProbabilityTheory.HasLaw N
      (TauCeti.Probability.multivariateTMeasure 0
        (lam ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1) P)
    (hint : Integrable (fun ω : Ω ↦ Real.log (1 + ‖k⁻¹ • (X ω + N ω)‖ ^ 2)) P) :
    (InformationTheory.mutualInfoRV X (X + N) P : EReal) =
      InformationTheory.relDiffEntropy volume (P.map (X + N)) -
        InformationTheory.relDiffEntropy volume
          (TauCeti.Probability.multivariateTMeasure 0
            (lam ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1) := by
  have _ := TauCeti.Probability.isProbabilityMeasure_multivariateTMeasure
    (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one (Matrix.PosSemidef.one.smul (sq_nonneg lam))
  have _ := hN.isProbabilityMeasure
  have _ : IsProbabilityMeasure (P.map X) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hX MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have _ := isMarkovKernel_additiveCauchyKernel2D hlam
  have hlaw_sum := hasLaw_add_eq_comp_additiveCauchyKernel2D hlam hXN ⟨hX, rfl⟩ hN
  have hint_out : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log (1 + ‖k⁻¹ • y‖ ^ 2))
      (additiveCauchyKernel2D lam ∘ₘ (P.map X)) := by
    rwa [← hlaw_sum.map_eq,
      integrable_map_measure (Measurable.aestronglyMeasurable (by fun_prop)) hlaw_sum.aemeasurable]
  rw [mutualInfoRV_add_eq_channelMutualInfo (additiveCauchyKernel2D lam) hXN hX hN fun x ↦ by
    rw [additiveCauchyKernel2D_apply hlam x]
    have haff := TauCeti.Probability.map_affine_multivariateTMeasure 0
      (Matrix.PosSemidef.one.smul (sq_nonneg lam)) 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) x
    simp only [Matrix.toLpLin_one, LinearMap.id_apply, zero_add, Matrix.one_mul,
      Matrix.transpose_one, Matrix.mul_one] at haff
    simpa only [add_comm] using haff]
  rw [hlaw_sum.map_eq]
  exact channelMutualInfo_additiveCauchy2D_eq_relDiffEntropy_sub hlam hk (P.map X) hint_out

/-! ### Part 2: Feasible Output Dispersion Sets and 1-Power Connection -/

/-- Feasible logarithmic dispersion set `𝒟_k` of probability distributions on `ℝ` satisfying
`𝔼_μ[log (1 + (Y / k)²)] = 2 log 2` for `k > 0`. -/
def feasibleSet1D (k : ℝ) : Set (Measure ℝ) :=
  {μ | 0 < k ∧ IsProbabilityMeasure μ ∧ ∫ y : ℝ, Real.log (1 + (y / k) ^ 2) ∂μ = 2 * Real.log 2}

/-- Definitional unfolding of `feasibleSet1D`. -/
theorem feasibleSet1D_def (k : ℝ) :
    feasibleSet1D k =
      {μ | 0 < k ∧ IsProbabilityMeasure μ ∧
        ∫ y : ℝ, Real.log (1 + (y / k) ^ 2) ∂μ = 2 * Real.log 2} := by
  unfold feasibleSet1D
  rfl

/-- Membership characterization for `feasibleSet1D`. -/
theorem mem_feasibleSet1D_iff {k : ℝ} {μ : Measure ℝ} :
    μ ∈ feasibleSet1D k ↔
      0 < k ∧ IsProbabilityMeasure μ ∧ ∫ y : ℝ, Real.log (1 + (y / k) ^ 2) ∂μ = 2 * Real.log 2 := by
  rw [feasibleSet1D_def]
  rfl

/-- Every distribution in `feasibleSet1D k` has `μ`-integrable `y ↦ log (1 + (y / k)²)`. -/
theorem integrable_of_mem_feasibleSet1D {k : ℝ} {μ : Measure ℝ} (hμ : μ ∈ feasibleSet1D k) :
    Integrable (fun y : ℝ ↦ Real.log (1 + (y / k) ^ 2)) μ :=
  Integrable.of_integral_ne_zero (by rw [(mem_feasibleSet1D_iff.mp hμ).2.2]; positivity)

/-- The symmetric Cauchy distribution `Cauchy(0, k)` (`k > 0`) belongs to `feasibleSet1D k`. -/
theorem cauchyMeasure_mem_feasibleSet1D {k : ℝ} (hk : 0 < k) :
    cauchyMeasure 0 (NNReal.mk k hk.le) ∈ feasibleSet1D k :=
  mem_feasibleSet1D_iff.mpr ⟨hk, inferInstance, integral_log_one_add_sq_cauchyMeasure hk⟩

/-- For nonpositive `k ≤ 0`, `feasibleSet1D k` is empty. -/
theorem feasibleSet1D_eq_empty_of_nonpos {k : ℝ} (hk : k ≤ 0) : feasibleSet1D k = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hμ ↦ not_lt.mpr hk (mem_feasibleSet1D_iff.mp hμ).1

/-- Feasible logarithmic dispersion union `𝒟(A) = ⋃_{k ∈ [λ, A]} 𝒟_k` for the zero-drift
2D FAP channel. -/
def feasibleUnion1D (lam A : ℝ) : Set (Measure ℝ) := ⋃ k ∈ Set.Icc lam A, feasibleSet1D k

/-- Definitional unfolding of `feasibleUnion1D`. -/
theorem feasibleUnion1D_def (lam A : ℝ) :
    feasibleUnion1D lam A = ⋃ k ∈ Set.Icc lam A, feasibleSet1D k := by
  unfold feasibleUnion1D
  rfl

/-- Membership characterization for `feasibleUnion1D`. -/
theorem mem_feasibleUnion1D_iff {lam A : ℝ} {μ : Measure ℝ} :
    μ ∈ feasibleUnion1D lam A ↔ ∃ k ∈ Set.Icc lam A, μ ∈ feasibleSet1D k := by
  simp [feasibleUnion1D_def]

/-- For `0 < λ ≤ A`, `Cauchy(0, A)` belongs to `feasibleUnion1D lam A`. -/
theorem cauchyMeasure_mem_feasibleUnion1D {lam A : ℝ} (hlam : 0 < lam) (hA : lam ≤ A) :
    cauchyMeasure 0 (NNReal.mk A (hlam.trans_le hA).le) ∈ feasibleUnion1D lam A :=
  mem_feasibleUnion1D_iff.mpr ⟨A, ⟨hA, le_rfl⟩, cauchyMeasure_mem_feasibleSet1D (hlam.trans_le hA)⟩

/-- Output distribution of `additiveCauchyKernel1D lam` on input `Cauchy(0, A - λ)`. -/
theorem additiveCauchyKernel1D_comp_cauchyMeasure_sub {lam A : ℝ} (hlam : 0 < lam)
    (hA : lam ≤ A) :
    additiveCauchyKernel1D lam ∘ₘ cauchyMeasure 0 (NNReal.mk (A - lam) (sub_nonneg.mpr hA)) =
      cauchyMeasure 0 (NNReal.mk A (hlam.trans_le hA).le) := by
  rw [additiveCauchyKernel1D_comp_eq_conv hlam,
    TauCeti.Probability.cauchyMeasure_conv_cauchyMeasure, zero_add]
  congr 1; ext; simp [sub_add_cancel]

/-- For `0 < λ ≤ A`, transmitting `Cauchy(0, A - λ)` through `additiveCauchyKernel1D lam`
produces an output distribution in `feasibleUnion1D lam A`. -/
theorem additiveCauchyKernel1D_comp_cauchyMeasure_mem_feasibleUnion1D {lam A : ℝ}
    (hlam : 0 < lam) (hA : lam ≤ A) :
    additiveCauchyKernel1D lam ∘ₘ cauchyMeasure 0 (NNReal.mk (A - lam) (sub_nonneg.mpr hA)) ∈
      feasibleUnion1D lam A := by
  rw [additiveCauchyKernel1D_comp_cauchyMeasure_sub hlam hA]
  exact cauchyMeasure_mem_feasibleUnion1D hlam hA

/-- Feasible logarithmic dispersion set `𝒟_{k,bi}` of probability distributions on `ℝ²`
satisfying `𝔼_μ[log (1 + ‖k⁻¹ • Y‖²)] = 2` for `k > 0`. -/
def feasibleSet2D (k : ℝ) : Set (Measure (EuclideanSpace ℝ (Fin 2))) :=
  {μ | 0 < k ∧ IsProbabilityMeasure μ ∧
    ∫ y : EuclideanSpace ℝ (Fin 2), Real.log (1 + ‖k⁻¹ • y‖ ^ 2) ∂μ = 2}

/-- Definitional unfolding of `feasibleSet2D`. -/
theorem feasibleSet2D_def (k : ℝ) :
    feasibleSet2D k =
      {μ | 0 < k ∧ IsProbabilityMeasure μ ∧
        ∫ y : EuclideanSpace ℝ (Fin 2), Real.log (1 + ‖k⁻¹ • y‖ ^ 2) ∂μ = 2} := by
  unfold feasibleSet2D
  rfl

/-- Membership characterization for `feasibleSet2D`. -/
theorem mem_feasibleSet2D_iff {k : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin 2))} :
    μ ∈ feasibleSet2D k ↔
      0 < k ∧ IsProbabilityMeasure μ ∧
        ∫ y : EuclideanSpace ℝ (Fin 2), Real.log (1 + ‖k⁻¹ • y‖ ^ 2) ∂μ = 2 := by
  rw [feasibleSet2D_def]
  rfl

/-- Every distribution in `feasibleSet2D k` has `μ`-integrable `y ↦ log (1 + ‖k⁻¹ • y‖²)`. -/
theorem integrable_of_mem_feasibleSet2D {k : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    (hμ : μ ∈ feasibleSet2D k) :
    Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log (1 + ‖k⁻¹ • y‖ ^ 2)) μ :=
  Integrable.of_integral_ne_zero (by rw [(mem_feasibleSet2D_iff.mp hμ).2.2]; positivity)

/-- The isotropic bivariate Cauchy distribution `Cauchy₂(0, k² I₂)` (`k > 0`) belongs to
`feasibleSet2D k`. -/
theorem bivariateIsoCauchy_mem_feasibleSet2D {k : ℝ} (hk : 0 < k) :
    TauCeti.Probability.multivariateTMeasure 0
      (k ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 ∈ feasibleSet2D k :=
  mem_feasibleSet2D_iff.mpr
    ⟨hk, TauCeti.Probability.isProbabilityMeasure_multivariateTMeasure 0 zero_lt_one
      (Matrix.PosSemidef.one.smul (sq_nonneg k)),
      integral_log_one_add_norm_sq_bivariateIsoCauchy hk⟩

/-- For nonpositive `k ≤ 0`, `feasibleSet2D k` is empty. -/
theorem feasibleSet2D_eq_empty_of_nonpos {k : ℝ} (hk : k ≤ 0) : feasibleSet2D k = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hμ ↦ not_lt.mpr hk (mem_feasibleSet2D_iff.mp hμ).1

/-- `1`-power identification on `feasibleSet2D k`: every distribution `μ ∈ feasibleSet2D k`
has `1`-power dispersion measure `onePower μ = k`. -/
theorem onePower_eq_of_mem_feasibleSet2D {k : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin 2))} (hμ : μ ∈ feasibleSet2D k) :
    onePower μ = k := by
  obtain ⟨hk, hprob, h_mom⟩ := mem_feasibleSet2D_iff.mp hμ
  have hw2 : (2 : ℝ) = w2 ((1 + ((2 : ℕ) : ℝ)) / 2) (((2 : ℕ) : ℝ) / 2) := by
    push_cast; exact w2_dim_two.symm
  exact onePower_eq_of_integral_log_eq (p := 2) (by norm_num) hk (h_mom.trans hw2)

/-- Feasible logarithmic dispersion union `𝒟_bi(A) = ⋃_{k ∈ [λ, A]} 𝒟_{k,bi}` for the
zero-drift 3D FAP channel. -/
def feasibleUnion2D (lam A : ℝ) : Set (Measure (EuclideanSpace ℝ (Fin 2))) :=
  ⋃ k ∈ Set.Icc lam A, feasibleSet2D k

/-- Definitional unfolding of `feasibleUnion2D`. -/
theorem feasibleUnion2D_def (lam A : ℝ) :
    feasibleUnion2D lam A = ⋃ k ∈ Set.Icc lam A, feasibleSet2D k := by
  unfold feasibleUnion2D
  rfl

/-- Membership characterization for `feasibleUnion2D`. -/
theorem mem_feasibleUnion2D_iff {lam A : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin 2))} :
    μ ∈ feasibleUnion2D lam A ↔ ∃ k ∈ Set.Icc lam A, μ ∈ feasibleSet2D k := by
  simp [feasibleUnion2D_def]

/-- For `0 < λ ≤ A`, `Cauchy₂(0, A² I₂)` belongs to `feasibleUnion2D lam A`. -/
theorem bivariateIsoCauchy_mem_feasibleUnion2D {lam A : ℝ} (hlam : 0 < lam) (hA : lam ≤ A) :
    TauCeti.Probability.multivariateTMeasure 0
      (A ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 ∈ feasibleUnion2D lam A :=
  mem_feasibleUnion2D_iff.mpr
    ⟨A, ⟨hA, le_rfl⟩, bivariateIsoCauchy_mem_feasibleSet2D (hlam.trans_le hA)⟩

/-- Output distribution of `additiveCauchyKernel2D lam` on input `Cauchy₂(0, (A - λ)² I₂)`. -/
theorem additiveCauchyKernel2D_comp_bivariateIsoCauchy_sub {lam A : ℝ} (hlam : 0 < lam)
    (hA : lam ≤ A) :
    additiveCauchyKernel2D lam ∘ₘ
      TauCeti.Probability.multivariateTMeasure 0
        ((A - lam) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 =
      TauCeti.Probability.multivariateTMeasure 0
        (A ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 := by
  have _ := TauCeti.Probability.isProbabilityMeasure_multivariateTMeasure
    (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one (Matrix.PosSemidef.one.smul (sq_nonneg (A - lam)))
  rw [additiveCauchyKernel2D_comp_eq_conv hlam,
    conv_bivariateIsoCauchy 0 0 (sub_nonneg.mpr hA) hlam.le, zero_add, sub_add_cancel]

/-- For `0 < λ ≤ A`, transmitting `Cauchy₂(0, (A - λ)² I₂)` through `additiveCauchyKernel2D lam`
produces an output distribution in `feasibleUnion2D lam A`. -/
theorem additiveCauchyKernel2D_comp_bivariateIsoCauchy_mem_feasibleUnion2D {lam A : ℝ}
    (hlam : 0 < lam) (hA : lam ≤ A) :
    additiveCauchyKernel2D lam ∘ₘ
      TauCeti.Probability.multivariateTMeasure 0
        ((A - lam) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 ∈ feasibleUnion2D lam A := by
  rw [additiveCauchyKernel2D_comp_bivariateIsoCauchy_sub hlam hA]
  exact bivariateIsoCauchy_mem_feasibleUnion2D hlam hA

end Papers.arxiv_2201_11383
