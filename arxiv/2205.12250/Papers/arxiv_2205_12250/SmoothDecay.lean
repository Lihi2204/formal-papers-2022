module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilin Abrahamsen, Lin Lin, "Efficient
   anti-symmetrization of a neural network layer by taming the sign problem", arXiv:2205.12250
   (v1), https://arxiv.org/abs/2205.12250. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_12250.FourierOverlap
public import Papers.arxiv_2205_12250.RankOneDet
public import Papers.arxiv_2205_12250.WeightConcentration

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Gaussian Overlap Factorization and Low-Pass Exponential Decay

Formalizes the Gaussian overlap kernel matrix-determinant factorization (`\eqref{D_e_det}`), the
diagonal low-frequency decay estimate (`\eqref{Dttlowbound}`), and the exponential low-pass
single-neuron decay bound (`lem:lpbound`) in Lean with standard axioms.

## Main declarations

* `overlapLine_gaussEnv_eq`: matrix-determinant factorization of `overlapLine (gaussEnv d)`.
* `overlapLine_gaussEnv_diag_le`: diagonal decay bound for `|θ| ≤ (2 √d ‖w‖_∞)⁻¹`.
* `sqrt_rhoNormSq_antisym_lowPass_gaussEnv_le`, `rhoNormSq_antisym_lowPass_gaussEnv_le`,
  `exists_lowPass_exp_decay_typical`: exponential low-pass single-neuron decay bounds.

## Source correspondence

Sections 6.2 (`lem:lpbound`), 7 (`\eqref{D_e_det}`), and Appendix B (`\eqref{Dttlowbound}`) of
`arXiv:2205.12250v2`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_12250

open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace Matrix Topology NNReal ENNReal BigOperators

/-! ### Gaussian Overlap Factorization and Low-Pass Decay (`lem:lpbound`) -/
section LowPassDecay

/-- Matrix-determinant factorization of the Gaussian line overlap kernel (`\eqref{GaussianD}`,
`\eqref{D_e_det}`):
`D_{𝒩}^{(w)}(θ, θ') = exp(-((θ^2 + θ'^2)/2) ‖w‖^2) det((exp(θ θ' w_i · w_j))_{ij})`. -/
theorem overlapLine_gaussEnv_eq {n d : ℕ} (w : Config n d) (θ θ' : ℝ) :
    overlapLine (gaussEnv d) w θ θ' =
      Complex.exp (-((((θ ^ 2 + θ' ^ 2) / 2 * configNormSq w : ℝ) : ℂ))) *
        ((expInnerMatrix (θ • w) (θ' • w)).det : ℂ) := by
  let u : Fin n → ℂ := fun i ↦ Complex.exp (-((θ ^ 2 * ‖w i‖ ^ 2 / 2 : ℝ) : ℂ))
  let v : Fin n → ℂ := fun j ↦ Complex.exp (-((θ' ^ 2 * ‖w j‖ ^ 2 / 2 : ℝ) : ℂ))
  have hmat :
      overlapMatrix (gaussEnv d) (θ • w) (θ' • w) =
        Matrix.diagonal u * (expInnerMatrix (θ • w) (θ' • w)).map Complex.ofReal *
          Matrix.diagonal v := by
    ext i j
    rw [overlapMatrix_apply, singleFourier_gaussEnv, Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [Matrix.map_apply, expInnerMatrix_apply]
    have hnorm :
        ‖(θ • w) i - (θ' • w) j‖ ^ 2 =
          θ ^ 2 * ‖w i‖ ^ 2 + θ' ^ 2 * ‖w j‖ ^ 2 - 2 * ⟪(θ • w) i, (θ' • w) j⟫_ℝ := by
      rw [Pi.smul_apply, Pi.smul_apply, norm_sub_sq_real, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
      ring
    have hexp_split :
        -((‖(θ • w) i - (θ' • w) j‖ : ℂ) ^ 2) / 2 =
          -((θ ^ 2 * ‖w i‖ ^ 2 / 2 : ℝ) : ℂ) +
            ((⟪(θ • w) i, (θ' • w) j⟫_ℝ : ℝ) : ℂ) +
            -((θ' ^ 2 * ‖w j‖ ^ 2 / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, hnorm]
      push_cast
      ring
    rw [hexp_split, Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp]
  rw [overlapLine_def, overlapKernel_def, hmat, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_diagonal, Matrix.det_diagonal]
  have hdet_map :
      ((expInnerMatrix (θ • w) (θ' • w)).map Complex.ofReal).det =
        ((expInnerMatrix (θ • w) (θ' • w)).det : ℂ) :=
    (RingHom.map_det Complex.ofRealHom (expInnerMatrix (θ • w) (θ' • w))).symm
  rw [hdet_map]
  have hu_prod : (∏ i : Fin n, u i) =
      Complex.exp (-(((θ ^ 2 / 2 * configNormSq w : ℝ) : ℂ))) := by
    simp only [u, ← Complex.exp_sum]
    congr 1
    simp only [configNormSq_def, Finset.mul_sum, Complex.ofReal_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring
  have hv_prod : (∏ j : Fin n, v j) =
      Complex.exp (-(((θ' ^ 2 / 2 * configNormSq w : ℝ) : ℂ))) := by
    simp only [v, ← Complex.exp_sum]
    congr 1
    simp only [configNormSq_def, Finset.mul_sum, Complex.ofReal_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    ring
  rw [hu_prod, hv_prod]
  have hcomb :
      Complex.exp (-(((θ ^ 2 / 2 * configNormSq w : ℝ) : ℂ))) *
          ((expInnerMatrix (θ • w) (θ' • w)).det : ℂ) *
          Complex.exp (-(((θ' ^ 2 / 2 * configNormSq w : ℝ) : ℂ))) =
        (Complex.exp (-(((θ ^ 2 / 2 * configNormSq w : ℝ) : ℂ))) *
          Complex.exp (-(((θ' ^ 2 / 2 * configNormSq w : ℝ) : ℂ)))) *
          ((expInnerMatrix (θ • w) (θ' • w)).det : ℂ) := by
    ring
  rw [hcomb, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private lemma norm_overlapLine_gaussEnv_diag_le_half {n d p : ℕ} (hd : 0 < d)
    (w : Config n d) (hw : 0 < configSupNorm w)
    (hchoose : Nat.choose (p + d - 1) d ≤ n / 2)
    (hfact : 4 * n ^ 2 ≤ Nat.factorial p) {θ : ℝ}
    (hθ : |θ| ≤ (2 * Real.sqrt (d : ℝ) * configSupNorm w)⁻¹) :
    ‖overlapLine (gaussEnv d) w θ θ‖ ≤
      ((1 / 2 : ℝ) * (|θ| / (2 * Real.sqrt (d : ℝ) * configSupNorm w)⁻¹)) ^ (p * n) := by
  set t : ℝ := (2 * Real.sqrt (d : ℝ) * configSupNorm w)⁻¹
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsqd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have ht_pos : 0 < t := by positivity
  have hsup_eq : configSupNorm (θ • w) = |θ| * configSupNorm w := configSupNorm_smul θ w
  have hμ_eq : (d : ℝ) * configSupNorm (θ • w) * configSupNorm (θ • w) =
      (|θ| * Real.sqrt (d : ℝ) * configSupNorm w) ^ 2 := by
    rw [hsup_eq, mul_pow, mul_pow, Real.sq_sqrt hd_pos.le]
    ring
  have hsqrt_μ : Real.sqrt ((d : ℝ) * configSupNorm (θ • w) * configSupNorm (θ • w)) =
      |θ| * Real.sqrt (d : ℝ) * configSupNorm w := by
    rw [hμ_eq]
    exact Real.sqrt_sq (by positivity)
  have hhalf_eq : |θ| * Real.sqrt (d : ℝ) * configSupNorm w = (1 / 2 : ℝ) * (|θ| / t) := by
    have hden : 2 * Real.sqrt (d : ℝ) * configSupNorm w ≠ 0 := by positivity
    simp only [t, div_inv_eq_mul]
    ring
  have hν_le : 2 * Real.sqrt ((d : ℝ) * configSupNorm (θ • w) * configSupNorm (θ • w)) ≤ 1 := by
    rw [hsqrt_μ, hhalf_eq]
    have hdiv : |θ| / t ≤ 1 := (div_le_one ht_pos).mpr hθ
    linarith
  have hdet := abs_det_expInnerMatrix_le (θ • w) (θ • w) hν_le hchoose hfact
  have hexp_le_one :
      ‖Complex.exp (-((((θ ^ 2 + θ ^ 2) / 2 * configNormSq w : ℝ) : ℂ)))‖ ≤ 1 := by
    rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal]
    exact Real.exp_le_one_iff.mpr (by
      have := configNormSq_nonneg w
      nlinarith [sq_nonneg θ])
  rw [overlapLine_gaussEnv_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    ‖Complex.exp (-((((θ ^ 2 + θ ^ 2) / 2 * configNormSq w : ℝ) : ℂ)))‖ *
        |(expInnerMatrix (θ • w) (θ • w)).det|
      ≤ 1 * |(expInnerMatrix (θ • w) (θ • w)).det| :=
          mul_le_mul_of_nonneg_right hexp_le_one (abs_nonneg _)
    _ = |(expInnerMatrix (θ • w) (θ • w)).det| := one_mul _
    _ ≤ (2 * Real.sqrt ((d : ℝ) * configSupNorm (θ • w) * configSupNorm (θ • w)) / 2) ^
          (p * n) := hdet
    _ = ((1 / 2 : ℝ) * (|θ| / t)) ^ (p * n) := by
          rw [mul_div_cancel_left₀ _ two_ne_zero, hsqrt_μ, hhalf_eq]

/-- Diagonal bound on the Gaussian overlap kernel for `|θ| ≤ (2 √d ‖w‖_∞)⁻¹`
(`\eqref{Dttlowbound}`). -/
theorem overlapLine_gaussEnv_diag_le {n d p : ℕ} (hd : 0 < d) (w : Config n d)
    (hw : 0 < configSupNorm w) (hchoose : Nat.choose (p + d - 1) d ≤ n / 2)
    (hfact : 4 * n ^ 2 ≤ Nat.factorial p) {θ : ℝ}
    (hθ : |θ| ≤ (2 * Real.sqrt (d : ℝ) * configSupNorm w)⁻¹) :
    ‖overlapLine (gaussEnv d) w θ θ‖ ≤
      (|θ| / (2 * Real.sqrt (d : ℝ) * configSupNorm w)⁻¹) ^ (p * n) := by
  have h := norm_overlapLine_gaussEnv_diag_le_half hd w hw hchoose hfact hθ
  refine h.trans (pow_le_pow_left₀ (by positivity) ?_ _)
  have ht_pos : 0 < (2 * Real.sqrt (d : ℝ) * configSupNorm w)⁻¹ := by positivity
  have hdiv : 0 ≤ |θ| / (2 * Real.sqrt (d : ℝ) * configSupNorm w)⁻¹ := by positivity
  linarith

private lemma sqrt_re_overlapLine_gaussEnv_diag_le {n d p : ℕ} (hd : 0 < d)
    (w : Config n d) (hw : 0 < configSupNorm w)
    (hchoose : Nat.choose (p + d - 1) d ≤ n / 2)
    (hfact : 4 * n ^ 2 ≤ Nat.factorial p) {θ : ℝ}
    (hθ : |θ| ≤ (2 * Real.sqrt (d : ℝ) * configSupNorm w)⁻¹) :
    Real.sqrt (overlapLine (gaussEnv d) w θ θ).re ≤
      Real.sqrt (((1 / 2 : ℝ) * (|θ| / (2 * Real.sqrt (d : ℝ) * configSupNorm w)⁻¹)) ^
        (p * n)) := by
  refine Real.sqrt_le_sqrt ?_
  calc (overlapLine (gaussEnv d) w θ θ).re
      ≤ ‖overlapLine (gaussEnv d) w θ θ‖ := Complex.re_le_norm _
    _ ≤ ((1 / 2 : ℝ) * (|θ| / (2 * Real.sqrt (d : ℝ) * configSupNorm w)⁻¹)) ^ (p * n) :=
        norm_overlapLine_gaussEnv_diag_le_half hd w hw hchoose hfact hθ

private lemma lowPass_eq_sub_add_highPassOn {τ τhat : ℝ → ℂ} {ε t : ℝ} (hεt : ε ≤ t) (y : ℝ)
    (hgt_ε : IntegrableOn τhat {θ : ℝ | ε < |θ|}) :
    lowPass τ τhat t y =
      (τ y - highPass τhat ε y) + highPassOn τhat {θ : ℝ | ε < |θ| ∧ |θ| ≤ t} y := by
  have hsplit : {θ : ℝ | ε < |θ|} =
      {θ : ℝ | ε < |θ| ∧ |θ| ≤ t} ∪ {θ : ℝ | t < |θ|} := by
    ext θ
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro h
      rcases le_or_gt |θ| t with hle | hgt
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr hgt
    · rintro (⟨h, _⟩ | h)
      · exact h
      · exact lt_of_le_of_lt hεt h
  have hdisj : Disjoint {θ : ℝ | ε < |θ| ∧ |θ| ≤ t} {θ : ℝ | t < |θ|} :=
    Set.disjoint_left.mpr fun θ h1 h2 ↦ not_lt.mpr h1.2 h2
  have hm1 : MeasurableSet {θ : ℝ | ε < |θ| ∧ |θ| ≤ t} :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have hm2 : MeasurableSet {θ : ℝ | t < |θ|} :=
    measurableSet_lt measurable_const measurable_norm
  let F : ℝ → ℂ := fun θ ↦ τhat θ * Complex.exp (Complex.I * (θ : ℂ) * (y : ℂ))
  have hF_meas : AEStronglyMeasurable F (volume.restrict {θ : ℝ | ε < |θ|}) :=
    (hgt_ε.aestronglyMeasurable.mul (by fun_prop))
  have hF_int : IntegrableOn F {θ : ℝ | ε < |θ|} := by
    refine hgt_ε.norm.mono' hF_meas (ae_of_all _ fun θ ↦ ?_)
    have harg : Complex.I * (θ : ℂ) * (y : ℂ) = ((θ * y : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hint1 : IntegrableOn F {θ : ℝ | ε < |θ| ∧ |θ| ≤ t} :=
    hF_int.mono_set (hsplit ▸ Set.subset_union_left)
  have hint2 : IntegrableOn F {θ : ℝ | t < |θ|} :=
    hF_int.mono_set (hsplit ▸ Set.subset_union_right)
  have hUnion : (∫ θ in {θ : ℝ | ε < |θ|}, F θ) =
      (∫ θ in {θ : ℝ | ε < |θ| ∧ |θ| ≤ t}, F θ) + ∫ θ in {θ : ℝ | t < |θ|}, F θ := by
    rw [hsplit, setIntegral_union hdisj hm2 hint1 hint2]
  rw [lowPass_def, highPass_def, highPass_def, highPassOn_def]
  change τ y - ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * (∫ θ in {θ : ℝ | t < |θ|}, F θ) =
    (τ y - ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * (∫ θ in {θ : ℝ | ε < |θ|}, F θ)) +
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * (∫ θ in {θ : ℝ | ε < |θ| ∧ |θ| ≤ t}, F θ)
  rw [hUnion]
  ring

private lemma integrableOn_abs_le_of_hasPolyOriginBound {τhat : ℝ → ℂ} (hτhat : Measurable τhat)
    (hgt : ∀ ε > 0, IntegrableOn τhat {θ : ℝ | ε < |θ|})
    {t : ℝ} (ht : 0 < t) {k : ℕ} (hk : ∃ r : ℕ, ∃ C₀ : ℝ, 0 < C₀ ∧
      (∀ θ : ℝ, θ ≠ 0 → |θ| ≤ 1 → ‖τhat θ‖ ≤ C₀ * |θ| ^ (-(r : ℤ))) ∧ 2 * r ≤ k) :
    IntegrableOn (fun θ : ℝ ↦ ‖τhat θ‖ * Real.sqrt (((1 / 2 : ℝ) * (|θ| / t)) ^ k))
      {θ : ℝ | |θ| ≤ t} := by
  rcases hk with ⟨r, C₀, hC₀, horig_bd, hrk⟩
  have hmeas_g : Measurable (fun θ : ℝ ↦ ‖τhat θ‖ * Real.sqrt (((1 / 2 : ℝ) * (|θ| / t)) ^ k)) :=
    hτhat.norm.mul (Continuous.measurable (by fun_prop))
  have houter : IntegrableOn (fun θ : ℝ ↦ ‖τhat θ‖ * Real.sqrt (((1 / 2 : ℝ) * (|θ| / t)) ^ k))
      {θ : ℝ | min t 1 < |θ| ∧ |θ| ≤ t} := by
    have hpos_min : 0 < min t 1 := lt_min ht zero_lt_one
    have hnorm_gt : IntegrableOn (fun θ : ℝ ↦ ‖τhat θ‖) {θ : ℝ | min t 1 < |θ|} :=
      (hgt (min t 1) hpos_min).norm
    refine (hnorm_gt.mono_set (show {θ : ℝ | min t 1 < |θ| ∧ |θ| ≤ t} ⊆
        {θ : ℝ | min t 1 < |θ|} from fun _ hθ ↦ hθ.1)).mono'
      hmeas_g.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem ((measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const))] with θ hθ
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))]
    have hdiv_le1 : |θ| / t ≤ 1 := (div_le_one ht).mpr hθ.2
    have hbase_le1 : (1 / 2 : ℝ) * (|θ| / t) ≤ 1 := by
      have : 0 ≤ |θ| / t := by positivity
      linarith
    have hsq_le1 : Real.sqrt (((1 / 2 : ℝ) * (|θ| / t)) ^ k) ≤ 1 := by
      rw [Real.sqrt_le_one]
      exact pow_le_one₀ (by positivity) hbase_le1
    exact mul_le_of_le_one_right (norm_nonneg _) hsq_le1
  have hIcc' : IntegrableOn (fun θ : ℝ ↦ ‖τhat θ‖ * Real.sqrt (((1 / 2 : ℝ) * (|θ| / t)) ^ k))
      {θ : ℝ | |θ| ≤ min t 1} := by
    have hlt_top : volume {θ : ℝ | |θ| ≤ min t 1} < ⊤ :=
      lt_of_le_of_lt (measure_mono (fun θ hθ ↦ abs_le.mp hθ)) measure_Icc_lt_top
    refine ((integrableOn_const (C := (1 : ℝ)) (hs := hlt_top.ne)).const_mul
      (C₀ * t⁻¹ ^ r)).mono' hmeas_g.aestronglyMeasurable ?_
    have hne : ∀ᵐ θ ∂volume, θ ≠ (0 : ℝ) := by
      rw [ae_iff]
      refine measure_mono_null (t := ({0} : Set ℝ)) (fun θ hθ ↦ by simpa using hθ) (by simp)
    have hmem := ae_restrict_mem (μ := volume) (s := {θ : ℝ | |θ| ≤ min t 1})
      (measurableSet_le measurable_norm measurable_const)
    filter_upwards [ae_restrict_of_ae hne, hmem] with θ hθ0 hθ_le
    have hθ1 : |θ| ≤ 1 := le_trans hθ_le (min_le_right _ _)
    have hθt : |θ| ≤ t := le_trans hθ_le (min_le_left _ _)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))]
    have h1 : ‖τhat θ‖ ≤ C₀ * |θ| ^ (-(r : ℤ)) := horig_bd θ hθ0 hθ1
    have h2 : Real.sqrt (((1 / 2 : ℝ) * (|θ| / t)) ^ k) ≤ (|θ| / t) ^ r := by
      have hdiv_le : (1 / 2 : ℝ) * (|θ| / t) ≤ |θ| / t := by
        have : 0 ≤ |θ| / t := by positivity
        linarith
      have hdiv_le1 : |θ| / t ≤ 1 := (div_le_one ht).mpr hθt
      have hpow_le : ((1 / 2 : ℝ) * (|θ| / t)) ^ k ≤ (|θ| / t) ^ (2 * r) := by
        calc ((1 / 2 : ℝ) * (|θ| / t)) ^ k
            ≤ (|θ| / t) ^ k := pow_le_pow_left₀ (by positivity) hdiv_le k
          _ ≤ (|θ| / t) ^ (2 * r) := pow_le_pow_of_le_one (by positivity) hdiv_le1 hrk
      refine (Real.sqrt_le_sqrt hpow_le).trans_eq ?_
      rw [mul_comm 2 r, pow_mul, Real.sqrt_sq (by positivity)]
    have hprod : C₀ * |θ| ^ (-(r : ℤ)) * (|θ| / t) ^ r = C₀ * t⁻¹ ^ r := by
      have hθabs : |θ| ≠ 0 := abs_ne_zero.mpr hθ0
      rw [zpow_neg, zpow_natCast, div_pow, inv_pow]
      field_simp [hθabs, ht.ne']
    have hmul_le := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
    rw [hprod] at hmul_le
    exact hmul_le.trans_eq (by ring)
  have hunion : {θ : ℝ | |θ| ≤ t} =
      {θ : ℝ | |θ| ≤ min t 1} ∪ {θ : ℝ | min t 1 < |θ| ∧ |θ| ≤ t} := by
    ext θ
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro h
      rcases le_or_gt |θ| (min t 1) with hle | hgt'
      · exact Or.inl hle
      · exact Or.inr ⟨hgt', h⟩
    · rintro (h | h)
      · exact le_trans h (min_le_left _ _)
      · exact h.2
  rw [hunion]
  exact hIcc'.union houter

/-- Triangle-inequality low-pass bound (`lem:lpbound`):
`√(‖𝒜(τ_{w,b}^{LP(t)})‖_{𝒩}^2) ≤ (2π)^(-1/2) ∫_{|θ| ≤ t} ‖τ̂(θ)‖ √(Re(D_𝒩^{(w)}(θ, θ))) dθ`.
-/
theorem sqrt_rhoNormSq_antisym_lowPass_gaussEnv_le {n d deg : ℕ}
    {τ τhat : ℝ → ℂ} (hfi : HasFourierInversionDeg τ τhat deg) (hdeg : deg + 2 ≤ n)
    {t : ℝ} (ht_pos : 0 < t) (hgt : ∀ ε > 0, IntegrableOn τhat {θ : ℝ | ε < |θ|})
    (w : Config n d) (b : ℝ)
    (hint : IntegrableOn (fun θ : ℝ ↦ ‖τhat θ‖ * Real.sqrt (overlapLine (gaussEnv d) w θ θ).re)
      {θ : ℝ | |θ| ≤ t}) :
    Real.sqrt (rhoNormSq (gaussEnv d) (antisym (singleNeuron (lowPass τ τhat t) w b))) ≤
      (Real.sqrt (2 * Real.pi))⁻¹ *
        ∫ θ in {θ : ℝ | |θ| ≤ t}, ‖τhat θ‖ * Real.sqrt (overlapLine (gaussEnv d) w θ θ).re := by
  have hfi_mem := (hasFourierInversion_iff_exists_deg _ _).mpr ⟨deg, hfi⟩
  have hmem_τ := memLp_two_antisym (gaussEnv d)
    (memLp_singleNeuron_of_hasFourierInversion_gaussEnv hfi_mem w b)
  have hsqrt_le : ∀ᶠ ε in 𝓝[>] 0,
      Real.sqrt (rhoNormSq (gaussEnv d) (antisym (singleNeuron (lowPass τ τhat t) w b))) ≤
        Real.sqrt (rhoNormSq (gaussEnv d) (fun x ↦
          antisym (singleNeuron τ w b) x - antisym (singleNeuron (highPass τhat ε) w b) x)) +
          (Real.sqrt (2 * Real.pi))⁻¹ *
            ∫ θ in {θ : ℝ | |θ| ≤ t}, ‖τhat θ‖ * Real.sqrt (overlapLine (gaussEnv d) w θ θ).re := by
    filter_upwards [Ioo_mem_nhdsGT ht_pos] with ε hε
    have hS : MeasurableSet {θ : ℝ | ε < |θ| ∧ |θ| ≤ t} :=
      (measurableSet_lt measurable_const measurable_norm).inter
        (measurableSet_le measurable_norm measurable_const)
    have hInt_S : IntegrableOn τhat {θ : ℝ | ε < |θ| ∧ |θ| ≤ t} :=
      (hgt ε hε.1).mono_set (fun θ hθ ↦ hθ.1)
    have hmem_err : MemLp (fun x ↦
        antisym (singleNeuron τ w b) x - antisym (singleNeuron (highPass τhat ε) w b) x)
        2 (prodMeasure (gaussEnv d)) :=
      hmem_τ.sub (memLp_two_antisym (gaussEnv d)
        (memLp_singleNeuron_highPassOn (gaussEnv d) (hgt ε hε.1) w b))
    have hmem_hpS : MemLp (antisym (singleNeuron (highPassOn τhat {θ : ℝ | ε < |θ| ∧ |θ| ≤ t}) w b))
        2 (prodMeasure (gaussEnv d)) :=
      memLp_two_antisym (gaussEnv d)
        (memLp_singleNeuron_highPassOn (gaussEnv d) hInt_S w b)
    have hsplit_fn : antisym (singleNeuron (lowPass τ τhat t) w b) =
        fun x ↦ (antisym (singleNeuron τ w b) x -
            antisym (singleNeuron (highPass τhat ε) w b) x) +
          antisym (singleNeuron (highPassOn τhat {θ : ℝ | ε < |θ| ∧ |θ| ≤ t}) w b) x := by
      ext x
      have hfn : singleNeuron (lowPass τ τhat t) w b =
          (singleNeuron τ w b - singleNeuron (highPass τhat ε) w b) +
            singleNeuron (highPassOn τhat {θ : ℝ | ε < |θ| ∧ |θ| ≤ t}) w b := by
        ext y
        simp only [Pi.add_apply, Pi.sub_apply, singleNeuron_apply]
        exact lowPass_eq_sub_add_highPassOn hε.2.le _ (hgt ε hε.1)
      rw [hfn, antisym_add, antisym_sub]
      rfl
    have htri := sqrt_rhoNormSq_add_le (gaussEnv d) hmem_err hmem_hpS
    rw [← hsplit_fn] at htri
    have hhpS := sqrt_rhoNormSq_antisym_highPassOn_le (gaussEnv d) hS hInt_S w b
    have hmono : (∫ θ in {θ : ℝ | ε < |θ| ∧ |θ| ≤ t},
          ‖τhat θ‖ * Real.sqrt (overlapLine (gaussEnv d) w θ θ).re) ≤
        ∫ θ in {θ : ℝ | |θ| ≤ t}, ‖τhat θ‖ * Real.sqrt (overlapLine (gaussEnv d) w θ θ).re :=
      setIntegral_mono_set hint
        (ae_of_all _ fun _ ↦ mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
        (Eventually.of_forall fun θ hθ ↦ hθ.2)
    have hscaled : (Real.sqrt (2 * Real.pi))⁻¹ *
          (∫ θ in {θ : ℝ | ε < |θ| ∧ |θ| ≤ t},
            ‖τhat θ‖ * Real.sqrt (overlapLine (gaussEnv d) w θ θ).re) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ *
          ∫ θ in {θ : ℝ | |θ| ≤ t}, ‖τhat θ‖ * Real.sqrt (overlapLine (gaussEnv d) w θ θ).re :=
      mul_le_mul_of_nonneg_left hmono (by positivity)
    linarith
  have htend_rhs :
      Tendsto (fun ε ↦ Real.sqrt (rhoNormSq (gaussEnv d) (fun x ↦
          antisym (singleNeuron τ w b) x - antisym (singleNeuron (highPass τhat ε) w b) x)) +
          (Real.sqrt (2 * Real.pi))⁻¹ *
            ∫ θ in {θ : ℝ | |θ| ≤ t}, ‖τhat θ‖ * Real.sqrt (overlapLine (gaussEnv d) w θ θ).re)
        (𝓝[>] 0)
        (𝓝 (0 + (Real.sqrt (2 * Real.pi))⁻¹ *
          ∫ θ in {θ : ℝ | |θ| ≤ t}, ‖τhat θ‖ * Real.sqrt (overlapLine (gaussEnv d) w θ θ).re)) := by
    refine Tendsto.add ?_ tendsto_const_nhds
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp
        (tendsto_rhoNormSq_antisym_singleNeuron_sub_highPass_gaussEnv hfi hdeg w b)
  rw [zero_add] at htend_rhs
  exact ge_of_tendsto htend_rhs hsqrt_le

private lemma rhoNormSq_antisym_lowPass_gaussEnv_of_p_le {n d deg p : ℕ}
    (hd : 0 < d) {τ τhat : ℝ → ℂ} (hfi : HasFourierInversionDeg τ τhat deg)
    (hdeg : deg + 2 ≤ n) (_horig : HasPolyOriginBound τhat)
    (w : Config n d) (hw : 0 < configSupNorm w) (b : ℝ)
    (hchoose : Nat.choose (p + d - 1) d ≤ n / 2)
    (hfact : 4 * n ^ 2 ≤ Nat.factorial p)
    (hr_le : ∃ r : ℕ, ∃ C₀ : ℝ, 0 < C₀ ∧
      (∀ θ : ℝ, θ ≠ 0 → |θ| ≤ 1 → ‖τhat θ‖ ≤ C₀ * |θ| ^ (-(r : ℤ))) ∧ 2 * r ≤ p * n) :
    rhoNormSq (gaussEnv d)
        (antisym (singleNeuron (lowPass τ τhat (2 * Real.sqrt (d : ℝ) * configSupNorm w)⁻¹) w b)) ≤
      ((Real.sqrt (2 * Real.pi))⁻¹ * (1 / 2 : ℝ) ^ ((p * n : ℕ) / 2 : ℝ) *
        ∫ θ in {θ : ℝ | |θ| ≤ (2 * Real.sqrt (d : ℝ) * configSupNorm w)⁻¹},
          ‖τhat θ‖ *
            ((|θ| / (2 * Real.sqrt (d : ℝ) * configSupNorm w)⁻¹) ^
              ((p * n : ℕ) / 2 : ℝ))) ^ 2 := by
  set t : ℝ := (2 * Real.sqrt (d : ℝ) * configSupNorm w)⁻¹
  have ht_pos : 0 < t := by positivity
  rcases (hasFourierInversionDeg_def τ τhat deg).mp hfi with ⟨_, hτhat, hgt, _⟩
  have hint_dom := integrableOn_abs_le_of_hasPolyOriginBound hτhat hgt ht_pos hr_le
  have hint_kern : IntegrableOn
      (fun θ : ℝ ↦ ‖τhat θ‖ * Real.sqrt (overlapLine (gaussEnv d) w θ θ).re)
      {θ : ℝ | |θ| ≤ t} := by
    have hmeas_k : Measurable
        (fun θ : ℝ ↦ ‖τhat θ‖ * Real.sqrt (overlapLine (gaussEnv d) w θ θ).re) :=
      hτhat.norm.mul (Continuous.measurable
        ((Complex.continuous_re.comp ((continuous_overlapKernel_smul (gaussEnv d) w w).comp
          (continuous_id.prodMk continuous_id))).sqrt))
    refine hint_dom.mono' hmeas_k.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_le measurable_norm measurable_const)] with θ hθ
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_left
      (sqrt_re_overlapLine_gaussEnv_diag_le hd w hw hchoose hfact hθ) (norm_nonneg _)
  have hsqrt := sqrt_rhoNormSq_antisym_lowPass_gaussEnv_le hfi hdeg ht_pos hgt w b hint_kern
  have h_eq :
      (fun θ : ℝ ↦ ‖τhat θ‖ * Real.sqrt (((1 / 2 : ℝ) * (|θ| / t)) ^ (p * n))) =
        fun θ : ℝ ↦ (1 / 2 : ℝ) ^ ((p * n : ℕ) / 2 : ℝ) *
          (‖τhat θ‖ * ((|θ| / t) ^ ((p * n : ℕ) / 2 : ℝ))) := by
    ext θ
    have h_nn : 0 ≤ (1 / 2 : ℝ) * (|θ| / t) := by positivity
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((1 / 2 : ℝ) * (|θ| / t)) (p * n),
      ← Real.rpow_mul h_nn, Real.mul_rpow (by positivity) (by positivity)]
    have hexp : ((p * n : ℕ) : ℝ) * (1 / 2 : ℝ) = ((p * n : ℕ) : ℝ) / 2 := by ring
    rw [hexp]
    ring
  have hint_le :
      (∫ θ in {θ : ℝ | |θ| ≤ t}, ‖τhat θ‖ * Real.sqrt (overlapLine (gaussEnv d) w θ θ).re) ≤
        (1 / 2 : ℝ) ^ ((p * n : ℕ) / 2 : ℝ) *
          ∫ θ in {θ : ℝ | |θ| ≤ t}, ‖τhat θ‖ * ((|θ| / t) ^ ((p * n : ℕ) / 2 : ℝ)) := by
    calc (∫ θ in {θ : ℝ | |θ| ≤ t}, ‖τhat θ‖ * Real.sqrt (overlapLine (gaussEnv d) w θ θ).re)
        ≤ ∫ θ in {θ : ℝ | |θ| ≤ t}, ‖τhat θ‖ * Real.sqrt (((1 / 2 : ℝ) * (|θ| / t)) ^ (p * n)) := by
          refine setIntegral_mono_on hint_kern hint_dom
            (measurableSet_le measurable_norm measurable_const) fun θ hθ ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (sqrt_re_overlapLine_gaussEnv_diag_le hd w hw hchoose hfact hθ) (norm_nonneg _)
      _ = (1 / 2 : ℝ) ^ ((p * n : ℕ) / 2 : ℝ) *
            ∫ θ in {θ : ℝ | |θ| ≤ t}, ‖τhat θ‖ * ((|θ| / t) ^ ((p * n : ℕ) / 2 : ℝ)) := by
          rw [h_eq, integral_const_mul]
  have hsqrt_le_rhs :
      Real.sqrt (rhoNormSq (gaussEnv d) (antisym (singleNeuron (lowPass τ τhat t) w b))) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * (1 / 2 : ℝ) ^ ((p * n : ℕ) / 2 : ℝ) *
          ∫ θ in {θ : ℝ | |θ| ≤ t}, ‖τhat θ‖ * ((|θ| / t) ^ ((p * n : ℕ) / 2 : ℝ)) := by
    calc Real.sqrt (rhoNormSq (gaussEnv d) (antisym (singleNeuron (lowPass τ τhat t) w b)))
        ≤ (Real.sqrt (2 * Real.pi))⁻¹ *
            ∫ θ in {θ : ℝ | |θ| ≤ t}, ‖τhat θ‖ * Real.sqrt (overlapLine (gaussEnv d) w θ θ).re :=
          hsqrt
      _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ *
            ((1 / 2 : ℝ) ^ ((p * n : ℕ) / 2 : ℝ) *
              ∫ θ in {θ : ℝ | |θ| ≤ t}, ‖τhat θ‖ * ((|θ| / t) ^ ((p * n : ℕ) / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = _ := by ring
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le_rhs 2
  rwa [Real.sq_sqrt (rhoNormSq_nonneg (gaussEnv d) _)] at hsq

/-- Explicit squared low-pass bound (`lem:lpbound`) at threshold
`t = (2 √d ‖w‖_∞)⁻¹`: under `HasPolyOriginBound τhat` and `2 r ≤ p n`,
`rhoNormSq (gaussEnv d) (antisym (singleNeuron (lowPass τ τhat t) w b)) ≤ C_lp (1/2)^{p n}`. -/
theorem rhoNormSq_antisym_lowPass_gaussEnv_le {n d deg p : ℕ}
    (hd : 0 < d) {τ τhat : ℝ → ℂ} (hfi : HasFourierInversionDeg τ τhat deg)
    (hdeg : deg + 2 ≤ n) (horig : HasPolyOriginBound τhat)
    (w : Config n d) (hw : 0 < configSupNorm w) (b : ℝ)
    (hchoose : Nat.choose (p + d - 1) d ≤ n / 2)
    (hfact : 4 * n ^ 2 ≤ Nat.factorial p)
    (hr_le : ∃ r : ℕ, ∃ C₀ : ℝ, 0 < C₀ ∧
      (∀ θ : ℝ, θ ≠ 0 → |θ| ≤ 1 → ‖τhat θ‖ ≤ C₀ * |θ| ^ (-(r : ℤ))) ∧ 2 * r ≤ p * n) :
    ∃ C_lp > 0,
      rhoNormSq (gaussEnv d)
          (antisym (singleNeuron (lowPass τ τhat (2 * Real.sqrt (d : ℝ) * configSupNorm w)⁻¹)
            w b)) ≤
        C_lp * ((1 / 2 : ℝ) ^ (p * n : ℝ)) := by
  set t : ℝ := (2 * Real.sqrt (d : ℝ) * configSupNorm w)⁻¹
  rcases hr_le with ⟨r, C₀, hC₀, horig_bd, hrk⟩
  have hbound := rhoNormSq_antisym_lowPass_gaussEnv_of_p_le hd hfi hdeg horig w hw b
    hchoose hfact ⟨r, C₀, hC₀, horig_bd, hrk⟩
  let I : ℝ := ∫ θ in {θ : ℝ | |θ| ≤ t}, ‖τhat θ‖ * ((|θ| / t) ^ ((p * n : ℕ) / 2 : ℝ))
  let C_lp : ℝ := max 1 (((Real.sqrt (2 * Real.pi))⁻¹ * I) ^ 2)
  refine ⟨C_lp, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  have hsq_half : ((1 / 2 : ℝ) ^ ((p * n : ℕ) / 2 : ℝ)) ^ 2 =
      (1 / 2 : ℝ) ^ ((p * n : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ ((p * n : ℕ) / 2 : ℝ)) 2,
      ← Real.rpow_mul (by positivity)]
    have hexp : ((p * n : ℕ) : ℝ) / 2 * (2 : ℕ) = ((p * n : ℕ) : ℝ) := by push_cast; ring
    rw [hexp]
  have hsq_half' : ((1 / 2 : ℝ) ^ ((p * n : ℕ) / 2 : ℝ)) ^ 2 = (1 / 2 : ℝ) ^ (p * n : ℝ) := by
    simpa [Nat.cast_mul] using hsq_half
  calc rhoNormSq (gaussEnv d) (antisym (singleNeuron (lowPass τ τhat t) w b))
      ≤ ((Real.sqrt (2 * Real.pi))⁻¹ * (1 / 2 : ℝ) ^ ((p * n : ℕ) / 2 : ℝ) * I) ^ 2 := hbound
    _ = (((Real.sqrt (2 * Real.pi))⁻¹ * I) ^ 2) * ((1 / 2 : ℝ) ^ ((p * n : ℕ) / 2 : ℝ)) ^ 2 := by
          ring
    _ = (((Real.sqrt (2 * Real.pi))⁻¹ * I) ^ 2) * (1 / 2 : ℝ) ^ (p * n : ℝ) := by
          rw [hsq_half']
    _ ≤ C_lp * (1 / 2 : ℝ) ^ (p * n : ℝ) := by
          gcongr
          exact le_max_right _ _

/-- Super-exponential low-pass decay for typical single neuron weights (`lem:lpbound`):
for `t_w = (2 √d ‖w‖_∞)⁻¹`, if `w` satisfies `IsTypicalSingleWeight C ctilde w`, then
`t_w = Ω(√(n / log n))` and
`rhoNormSq (gaussEnv d) (antisym (singleNeuron (lowPass τ τhat t_w) w b)) ≤ C' * 2^{-c n^{1 + 1/d}}`
uniformly over all typical `w` and all biases `b : ℝ`. -/
theorem exists_lowPass_exp_decay_typical {d deg : ℕ} (hd : 0 < d)
    {τ τhat : ℝ → ℂ} (hfi : HasFourierInversionDeg τ τhat deg)
    (horig : HasPolyOriginBound τhat) {C ctilde : ℝ} (hC : 0 < C) (hct : 0 < ctilde) :
    ∃ c > (0 : ℝ), ∃ c_t > (0 : ℝ), ∃ C_lp > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ (w : Config n d) (b : ℝ), IsTypicalSingleWeight C ctilde w →
        c_t * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) ≤
            (2 * Real.sqrt (d : ℝ) * configSupNorm w)⁻¹ ∧
          rhoNormSq (gaussEnv d)
              (antisym (singleNeuron (lowPass τ τhat (2 * Real.sqrt (d : ℝ) * configSupNorm w)⁻¹)
                w b)) ≤
            C_lp * (2 : ℝ) ^ (-(c * (n : ℝ) ^ (1 + 1 / (d : ℝ)))) := by
  rcases horig with ⟨r, C₀, hC₀, horig_bd⟩
  rcases (hasFourierInversionDeg_def τ τhat deg).mp hfi with ⟨_, hτhat, hgt, _⟩
  obtain ⟨c_p, hc_p, hp_ev⟩ := exists_poly_choose_and_factorial_bound hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let I_tail : ℝ := ∫ θ in {θ : ℝ | (1 : ℝ) < |θ|}, ‖τhat θ‖
  let I_tot : ℝ := 2 * C₀ + I_tail
  let C_lp : ℝ := max 1 (((Real.sqrt (2 * Real.pi))⁻¹ * I_tot) ^ 2)
  let c_t : ℝ := (2 * Real.sqrt 2 * C * Real.sqrt (d : ℝ))⁻¹
  have hc_t : 0 < c_t := by positivity
  have hlog_ev : ∀ᶠ n : ℕ in atTop, Real.log (n * d : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    filter_upwards [eventually_ge_atTop d, eventually_ge_atTop 2] with n hnd _
    have hn_pos : (0 : ℝ) < n := by positivity
    have hd_le_n : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnd
    rw [Real.log_mul hn_pos.ne' hd_pos.ne', two_mul]
    exact add_le_add_right (Real.log_le_log hd_pos hd_le_n) _
  have ht_ge1_ev : ∀ᶠ n : ℕ in atTop,
      1 ≤ c_t * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) := by
    have htend_lb : Tendsto (fun n : ℕ ↦ c_t * ((n : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2))
        atTop atTop :=
      (((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / 4)).comp
        tendsto_natCast_atTop_atTop).atTop_div_const
          (by positivity : (0 : ℝ) < Real.sqrt 2)).const_mul_atTop hc_t
    filter_upwards [htend_lb.eventually_ge_atTop 1, eventually_gt_atTop 1] with n hn_lb hn1
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast hn1
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
    have hlog_le : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      have hsq := Real.log_sqrt hn_pos.le
      have hsub := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn_pos)
      linarith
    have hdiv_ge : Real.sqrt (n : ℝ) / 2 ≤ (n : ℝ) / Real.log (n : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hlog_pos]
      calc Real.sqrt (n : ℝ) * Real.log (n : ℝ)
          ≤ Real.sqrt (n : ℝ) * (2 * Real.sqrt (n : ℝ)) := by gcongr
        _ = (n : ℝ) * 2 := by
            rw [mul_left_comm, Real.mul_self_sqrt hn_pos.le]
            ring
    have hsqrt_ge : (n : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2 ≤
        Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) := by
      calc (n : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2
          = Real.sqrt (Real.sqrt (n : ℝ) / 2) := by
              rw [Real.sqrt_div (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
                Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]
              norm_num
        _ ≤ Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) := Real.sqrt_le_sqrt hdiv_ge
    exact hn_lb.trans (mul_le_mul_of_nonneg_left hsqrt_ge hc_t.le)
  have hpn_ev : ∀ᶠ n : ℕ in atTop, (2 * r : ℝ) ≤ c_p * (n : ℝ) ^ (1 + 1 / (d : ℝ)) := by
    have htend : Tendsto (fun n : ℕ ↦ c_p * (n : ℝ) ^ (1 + 1 / (d : ℝ))) atTop atTop :=
      ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 + 1 / (d : ℝ))).comp
        tendsto_natCast_atTop_atTop).const_mul_atTop hc_p
    exact htend.eventually_ge_atTop (2 * r : ℝ)
  refine ⟨c_p, hc_p, c_t, hc_t, C_lp, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  filter_upwards [hp_ev, hlog_ev, ht_ge1_ev, hpn_ev, eventually_ge_atTop (deg + 2),
    eventually_ge_atTop 2] with n hp_n hlog_n ht_ge1 hpn_n hdeg _
  obtain ⟨p, hchoose, hfact, hp_lb⟩ := hp_n
  intro w b hw_typ
  have hn_pos : (0 : ℝ) < n := by positivity
  have hw_sup_pos : 0 < configSupNorm w := by
    by_contra hle
    have h0 : configSupNorm w = 0 := le_antisymm (not_lt.mp hle) (configSupNorm_nonneg w)
    have hnorm0 : configNormSq w ≤ 0 := by
      simpa [h0] using configNormSq_le_mul_configSupNorm_sq w
    linarith [hw_typ.1]
  set t : ℝ := (2 * Real.sqrt (d : ℝ) * configSupNorm w)⁻¹
  have ht_pos : 0 < t := by positivity
  have hw_sup_le : configSupNorm w ≤ C * Real.sqrt (2 * Real.log (n : ℝ) / (n * d : ℝ)) := by
    refine hw_typ.2.2.trans ?_
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hC.le
    exact div_le_div_of_nonneg_right hlog_n (by positivity)
  have ht_lb : c_t * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) ≤ t := by
    have hdenom_le :
        2 * Real.sqrt (d : ℝ) * configSupNorm w ≤
          (c_t * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)))⁻¹ := by
      have hsq_eq :
          Real.sqrt (d : ℝ) * Real.sqrt (2 * Real.log (n : ℝ) / (n * d : ℝ)) =
            Real.sqrt 2 * (Real.sqrt ((n : ℝ) / Real.log (n : ℝ)))⁻¹ := by
        rw [← Real.sqrt_mul hd_pos.le, ← Real.sqrt_inv, ← Real.sqrt_mul (by norm_num)]
        congr 1
        rw [inv_div]
        field_simp [hd_pos.ne']
      calc 2 * Real.sqrt (d : ℝ) * configSupNorm w
          ≤ 2 * Real.sqrt (d : ℝ) * (C * Real.sqrt (2 * Real.log (n : ℝ) / (n * d : ℝ))) := by
              gcongr
        _ = 2 * C * (Real.sqrt (d : ℝ) * Real.sqrt (2 * Real.log (n : ℝ) / (n * d : ℝ))) := by
              ring
        _ = (2 * Real.sqrt 2 * C) * (Real.sqrt ((n : ℝ) / Real.log (n : ℝ)))⁻¹ := by
              rw [hsq_eq]
              ring
        _ ≤ (c_t * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)))⁻¹ := by
              rw [mul_inv, show c_t⁻¹ = 2 * Real.sqrt 2 * C * Real.sqrt (d : ℝ) by
                simp only [c_t, inv_inv]]
              have h1 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
                rw [← Real.sqrt_one]
                exact Real.sqrt_le_sqrt (by exact_mod_cast hd)
              have hnonneg : 0 ≤ (2 * Real.sqrt 2 * C) *
                  (Real.sqrt ((n : ℝ) / Real.log (n : ℝ)))⁻¹ := by positivity
              calc (2 * Real.sqrt 2 * C) * (Real.sqrt ((n : ℝ) / Real.log (n : ℝ)))⁻¹
                  ≤ ((2 * Real.sqrt 2 * C) * (Real.sqrt ((n : ℝ) / Real.log (n : ℝ)))⁻¹) *
                      Real.sqrt (d : ℝ) := le_mul_of_one_le_right hnonneg h1
                _ = 2 * Real.sqrt 2 * C * Real.sqrt (d : ℝ) *
                      (Real.sqrt ((n : ℝ) / Real.log (n : ℝ)))⁻¹ := by ring
    exact (le_inv_comm₀ (by positivity) (by positivity)).mpr hdenom_le
  have ht_ge1 : 1 ≤ t := ht_ge1.trans ht_lb
  have h2r_le : 2 * r ≤ p * n := by
    have hr_real : ((2 * r : ℕ) : ℝ) ≤ (p * n : ℕ) := by
      have h1 : c_p * (n : ℝ) ^ (1 + 1 / (d : ℝ)) ≤ (p : ℝ) * (n : ℝ) := by
        have hrpow : (n : ℝ) ^ (1 + 1 / (d : ℝ)) = (n : ℝ) ^ (1 / (d : ℝ)) * (n : ℝ) := by
          rw [Real.rpow_add hn_pos, Real.rpow_one, mul_comm]
        rw [hrpow, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hp_lb (Nat.cast_nonneg n)
      have h2 : ((2 * r : ℕ) : ℝ) ≤ c_p * (n : ℝ) ^ (1 + 1 / (d : ℝ)) := by
        simpa [Nat.cast_mul] using hpn_n
      exact h2.trans (by simpa [Nat.cast_mul] using h1)
    exact_mod_cast hr_real
  have hbound := rhoNormSq_antisym_lowPass_gaussEnv_of_p_le hd hfi hdeg
    ⟨r, C₀, hC₀, horig_bd⟩ w hw_sup_pos b hchoose hfact ⟨r, C₀, hC₀, horig_bd, h2r_le⟩
  let I : ℝ := ∫ θ in {θ : ℝ | |θ| ≤ t}, ‖τhat θ‖ * ((|θ| / t) ^ ((p * n : ℕ) / 2 : ℝ))
  have hint_I : IntegrableOn (fun θ : ℝ ↦ ‖τhat θ‖ * ((|θ| / t) ^ ((p * n : ℕ) / 2 : ℝ)))
      {θ : ℝ | |θ| ≤ t} := by
    have hint_dom := integrableOn_abs_le_of_hasPolyOriginBound hτhat hgt ht_pos
      ⟨r, C₀, hC₀, horig_bd, h2r_le⟩
    have h_eq :
        (fun θ : ℝ ↦ ‖τhat θ‖ * Real.sqrt (((1 / 2 : ℝ) * (|θ| / t)) ^ (p * n))) =
          fun θ : ℝ ↦ (1 / 2 : ℝ) ^ ((p * n : ℕ) / 2 : ℝ) *
            (‖τhat θ‖ * ((|θ| / t) ^ ((p * n : ℕ) / 2 : ℝ))) := by
      ext θ
      have h_nn : 0 ≤ (1 / 2 : ℝ) * (|θ| / t) := by positivity
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((1 / 2 : ℝ) * (|θ| / t)) (p * n),
        ← Real.rpow_mul h_nn, Real.mul_rpow (by positivity) (by positivity)]
      have hexp : ((p * n : ℕ) : ℝ) * (1 / 2 : ℝ) = ((p * n : ℕ) : ℝ) / 2 := by ring
      rw [hexp]
      ring
    have hint_dom' : IntegrableOn (fun θ : ℝ ↦ (1 / 2 : ℝ) ^ ((p * n : ℕ) / 2 : ℝ) *
        (‖τhat θ‖ * ((|θ| / t) ^ ((p * n : ℕ) / 2 : ℝ)))) {θ : ℝ | |θ| ≤ t} :=
      hint_dom.congr_fun (fun θ _ ↦ congrFun h_eq θ)
        (measurableSet_le measurable_norm measurable_const)
    have hc : (1 / 2 : ℝ) ^ ((p * n : ℕ) / 2 : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) _).ne'
    exact (hint_dom'.const_mul ((1 / 2 : ℝ) ^ ((p * n : ℕ) / 2 : ℝ))⁻¹).congr
      (ae_of_all _ fun θ ↦ by dsimp only; rw [inv_mul_cancel_left₀ hc])
  have hI_le : I ≤ I_tot := by
    have hsplit : {θ : ℝ | |θ| ≤ t} =
        {θ : ℝ | |θ| ≤ (1 : ℝ)} ∪ {θ : ℝ | (1 : ℝ) < |θ| ∧ |θ| ≤ t} := by
      ext θ
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · intro h
        rcases le_or_gt |θ| 1 with hle | hgt'
        · exact Or.inl hle
        · exact Or.inr ⟨hgt', h⟩
      · rintro (h | h)
        · exact h.trans ht_ge1
        · exact h.2
    have hdisj : Disjoint {θ : ℝ | |θ| ≤ (1 : ℝ)} {θ : ℝ | (1 : ℝ) < |θ| ∧ |θ| ≤ t} :=
      Set.disjoint_left.mpr fun θ h1 h2 ↦ not_lt.mpr h1 h2.1
    have hm2 : MeasurableSet {θ : ℝ | (1 : ℝ) < |θ| ∧ |θ| ≤ t} :=
      (measurableSet_lt measurable_const measurable_norm).inter
        (measurableSet_le measurable_norm measurable_const)
    have hint1 : IntegrableOn (fun θ : ℝ ↦ ‖τhat θ‖ * ((|θ| / t) ^ ((p * n : ℕ) / 2 : ℝ)))
        {θ : ℝ | |θ| ≤ (1 : ℝ)} :=
      hint_I.mono_set (hsplit ▸ Set.subset_union_left)
    have hint2 : IntegrableOn (fun θ : ℝ ↦ ‖τhat θ‖ * ((|θ| / t) ^ ((p * n : ℕ) / 2 : ℝ)))
        {θ : ℝ | (1 : ℝ) < |θ| ∧ |θ| ≤ t} :=
      hint_I.mono_set (hsplit ▸ Set.subset_union_right)
    have hpart1 : (∫ θ in {θ : ℝ | |θ| ≤ (1 : ℝ)},
        ‖τhat θ‖ * ((|θ| / t) ^ ((p * n : ℕ) / 2 : ℝ))) ≤ 2 * C₀ := by
      have hs1_eq : {θ : ℝ | |θ| ≤ (1 : ℝ)} = Set.Icc (-1) 1 := by
        ext θ; simp [abs_le]
      have hint_const : IntegrableOn (fun _ : ℝ ↦ C₀) (Set.Icc (-1) 1) :=
        integrableOn_const (C := C₀) (hs := measure_Icc_lt_top.ne)
      have hne : ∀ᵐ θ ∂volume, θ ≠ (0 : ℝ) := by
        rw [ae_iff]
        exact measure_mono_null (t := ({0} : Set ℝ)) (fun θ hθ ↦ by simpa using hθ) (by simp)
      have hpt : ∀ᵐ θ ∂(volume.restrict (Set.Icc (-1) 1)),
          ‖τhat θ‖ * ((|θ| / t) ^ ((p * n : ℕ) / 2 : ℝ)) ≤ C₀ := by
        filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Icc] with θ hθ0 hθ_mem
        have hθ1 : |θ| ≤ 1 := abs_le.mpr hθ_mem
        have hpow_le : (|θ| / t) ^ ((p * n : ℕ) / 2 : ℝ) ≤ |θ| ^ (r : ℝ) := by
          have hdiv_le1 : |θ| / t ≤ |θ| := div_le_self (abs_nonneg θ) ht_ge1
          have h1 : (|θ| / t) ^ ((p * n : ℕ) / 2 : ℝ) ≤ |θ| ^ ((p * n : ℕ) / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hdiv_le1 (by positivity)
          have h2 : |θ| ^ ((p * n : ℕ) / 2 : ℝ) ≤ |θ| ^ (r : ℝ) := by
            refine Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hθ0) hθ1 ?_
            have hr_real : (2 * r : ℝ) ≤ ((p * n : ℕ) : ℝ) := by exact_mod_cast h2r_le
            linarith
          exact h1.trans h2
        have h1 : ‖τhat θ‖ ≤ C₀ * |θ| ^ (-(r : ℤ)) := horig_bd θ hθ0 hθ1
        calc ‖τhat θ‖ * ((|θ| / t) ^ ((p * n : ℕ) / 2 : ℝ))
            ≤ (C₀ * |θ| ^ (-(r : ℤ))) * |θ| ^ (r : ℝ) :=
              mul_le_mul h1 hpow_le (by positivity) (by positivity)
          _ = C₀ := by
              rw [zpow_neg, zpow_natCast, Real.rpow_natCast, mul_assoc,
                inv_mul_cancel₀ (pow_ne_zero _ (abs_ne_zero.mpr hθ0)), mul_one]
      calc (∫ θ in {θ : ℝ | |θ| ≤ (1 : ℝ)}, ‖τhat θ‖ * ((|θ| / t) ^ ((p * n : ℕ) / 2 : ℝ)))
          = ∫ θ in Set.Icc (-1) 1, ‖τhat θ‖ * ((|θ| / t) ^ ((p * n : ℕ) / 2 : ℝ)) := by
              rw [hs1_eq]
        _ ≤ ∫ _θ in Set.Icc (-1) 1, C₀ :=
              setIntegral_mono_ae_restrict (hs1_eq ▸ hint1) hint_const hpt
        _ = 2 * C₀ := by
              rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
                ENNReal.toReal_ofReal (by norm_num)]
              ring
    have hpart2 : (∫ θ in {θ : ℝ | (1 : ℝ) < |θ| ∧ |θ| ≤ t},
        ‖τhat θ‖ * ((|θ| / t) ^ ((p * n : ℕ) / 2 : ℝ))) ≤ I_tail := by
      have hnorm_gt : IntegrableOn (fun θ : ℝ ↦ ‖τhat θ‖) {θ : ℝ | (1 : ℝ) < |θ|} :=
        (hgt 1 zero_lt_one).norm
      have hsub : {θ : ℝ | (1 : ℝ) < |θ| ∧ |θ| ≤ t} ⊆ {θ : ℝ | (1 : ℝ) < |θ|} :=
        fun _ h ↦ h.1
      have hpt : (∫ θ in {θ : ℝ | (1 : ℝ) < |θ| ∧ |θ| ≤ t},
          ‖τhat θ‖ * ((|θ| / t) ^ ((p * n : ℕ) / 2 : ℝ))) ≤
          ∫ θ in {θ : ℝ | (1 : ℝ) < |θ| ∧ |θ| ≤ t}, ‖τhat θ‖ := by
        refine setIntegral_mono_on hint2 (hnorm_gt.mono_set hsub) hm2 fun θ hθ ↦ ?_
        refine mul_le_of_le_one_right (norm_nonneg _) ?_
        exact Real.rpow_le_one (by positivity) ((div_le_one ht_pos).mpr hθ.2) (by positivity)
      refine hpt.trans ?_
      exact setIntegral_mono_set hnorm_gt (ae_of_all _ fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun _ h ↦ h.1)
    calc I = (∫ θ in {θ : ℝ | |θ| ≤ (1 : ℝ)},
            ‖τhat θ‖ * ((|θ| / t) ^ ((p * n : ℕ) / 2 : ℝ))) +
          ∫ θ in {θ : ℝ | (1 : ℝ) < |θ| ∧ |θ| ≤ t},
            ‖τhat θ‖ * ((|θ| / t) ^ ((p * n : ℕ) / 2 : ℝ)) := by
          dsimp only [I]
          rw [hsplit, setIntegral_union hdisj hm2 hint1 hint2]
      _ ≤ 2 * C₀ + I_tail := add_le_add hpart1 hpart2
      _ = I_tot := rfl
  have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (by positivity)
  have hC_lp : (((Real.sqrt (2 * Real.pi))⁻¹ * I) ^ 2) ≤ C_lp := by
    refine le_trans ?_ (le_max_right _ _)
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hI_le (by positivity)) 2
  have hsq_half : ((1 / 2 : ℝ) ^ ((p * n : ℕ) / 2 : ℝ)) ^ 2 =
      (2 : ℝ) ^ (-((p * n : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ ((p * n : ℕ) / 2 : ℝ)) 2,
      ← Real.rpow_mul (by positivity)]
    have hexp : ((p * n : ℕ) : ℝ) / 2 * (2 : ℕ) = ((p * n : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
  have hexp_le : c_p * (n : ℝ) ^ (1 + 1 / (d : ℝ)) ≤ ((p * n : ℕ) : ℝ) := by
    have hrpow : (n : ℝ) ^ (1 + 1 / (d : ℝ)) = (n : ℝ) ^ (1 / (d : ℝ)) * (n : ℝ) := by
      rw [Real.rpow_add hn_pos, Real.rpow_one, mul_comm]
    rw [hrpow, ← mul_assoc, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hp_lb (Nat.cast_nonneg n)
  refine ⟨ht_lb, ?_⟩
  calc rhoNormSq (gaussEnv d) (antisym (singleNeuron (lowPass τ τhat t) w b))
      ≤ ((Real.sqrt (2 * Real.pi))⁻¹ * (1 / 2 : ℝ) ^ ((p * n : ℕ) / 2 : ℝ) * I) ^ 2 := hbound
    _ = (((Real.sqrt (2 * Real.pi))⁻¹ * I) ^ 2) * ((1 / 2 : ℝ) ^ ((p * n : ℕ) / 2 : ℝ)) ^ 2 := by
          ring
    _ = (((Real.sqrt (2 * Real.pi))⁻¹ * I) ^ 2) * (2 : ℝ) ^ (-((p * n : ℕ) : ℝ)) := by
          rw [hsq_half]
    _ ≤ C_lp * (2 : ℝ) ^ (-((p * n : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hC_lp (by positivity)
    _ ≤ C_lp * (2 : ℝ) ^ (-(c_p * (n : ℝ) ^ (1 + 1 / (d : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hexp_le))
            (by positivity)

end LowPassDecay

end Papers.arxiv_2205_12250

end
