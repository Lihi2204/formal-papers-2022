module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomohiro Nishiyama, "On Relations Between
   Tight Bounds for Symmetric $f$-Divergences and Binary Divergences", arXiv:2210.09571 (v2),
   https://arxiv.org/abs/2210.09571. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09571.MarkovFluxes

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Thermodynamic-Kinetic Uncertainty Relation via Binary KL Divergence (Section 4.2)

Completes Section 4.2 (`Application for nonequilibrium physics`, eqs. 353–385) of
Tomohiro Nishiyama, *On Relations Between Tight Bounds for Symmetric $f$-Divergences and Binary
Divergences* (`arXiv:2210.09571v2`) in full countable-state generality (`{S : Type*} [Countable S]`
with `Q : ProbabilityTheory.QMatrix S` and nonnegative summable `p₀`):

* `totalEntropyProdENN_eq_dynamicalActivityENN_mul_klDiv`,
  `totalEntropyProd_eq_dynamicalActivity_mul_toReal_klDiv`,
  `pseudoEntropyProdENN_eq_two_mul_dynamicalActivityENN_mul_triangularDisc`,
  `pseudoEntropyProd_eq_two_mul_dynamicalActivity_mul_toReal_triangularDisc`: divergence
  identities `Σ_τ = 𝒜_τ D(P ‖ P†)` and `Σ_τ^{ps} = 2 𝒜_τ Δ(P, P†)` (Eqs. (42)–(43))
  without assuming local detailed balance or strictly positive `p₀`.
* `klGen`, `binaryFDivReal_klGen`, `deriv_binaryFDivReal_klGen_div_eq`,
  `monotoneOn_deriv_binaryFDivReal_klGen_div`: closed-form binary KL divergence
  `g(t) = t ln((1 + t) / (1 - t))` and monotonicity of `g'(t) / t` on `(0, 1)` (eq. 383).
* `ennreal_unified_thermo_kinetic_ineq`, `unified_thermo_kinetic_ineq`: the unified
  thermodynamic-kinetic inequality `Σ_τ ≥ 𝒜_τ g(√(Σ_τ^{ps} / (2 𝒜_τ)))` (eq. 385) for
  arbitrary countable-state CTMCs with nonnegative summable `p₀` and `0 < 𝒜_τ`.
* `totalEntropyProdENN_ne_top_of_ldb`, `totalEntropyProd_eq_integral_sum_lt`,
  `unified_thermo_kinetic_ineq_of_ldb`: finite-state local detailed balance finiteness theorem,
  ordered finite-sum formula (eq. 359), and real-valued inequality allowing `p₀ i = 0`.
* `exists_nonvacuous_thermo_kinetic_witness`, `exists_boundary_zero_init_thermo_kinetic_witness`,
  `exists_countable_infinite_thermo_kinetic_witness`: finite, boundary-zero `p₀`, and countably
  infinite (`ℕ`) non-vacuity witnesses.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2210_09571

/-! ### 1. Divergence identities (Eqs. (42)–(43)) -/

section DivergenceIdentities

private lemma fDivShifted_fDivDual_mul_log_zero (a : ℝ) :
    fDivShifted (fDivDual (fun t : ℝ ↦ t * Real.log t)) (-a) 0 = ⊤ := by
  rw [fDivShifted_of_nonpos _ _ le_rfl, iSup_eq_top]
  intro b hb
  set K : ℝ := b.toReal + 1 + |a| + 1
  have hK_pos : 0 < K := by dsimp [K]; positivity
  set s : ℝ := Real.exp (-K)
  have hs_mem : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
  have heval : fDivDual (fun t : ℝ ↦ t * Real.log t) s = K := by
    have hdiv : s⁻¹ = Real.exp K := by dsimp [s]; rw [Real.exp_neg, inv_inv]
    rw [fDivDual_def, hdiv, Real.log_exp]
    dsimp [s]
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have ha_bd : -a * (s - 1) ≤ |a| := by
    have hs1 : |s - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hs_mem.1], by linarith [hs_mem.2]⟩
    calc -a * (s - 1) ≤ |(-a) * (s - 1)| := le_abs_self _
      _ = |a| * |s - 1| := by rw [abs_mul, abs_neg]
      _ ≤ |a| * 1 := mul_le_mul_of_nonneg_left hs1 (abs_nonneg _)
      _ = |a| := mul_one _
  have hlt : b.toReal + 1 ≤ fDivDual (fun t : ℝ ↦ t * Real.log t) s - (-a) * (s - 1) := by
    rw [heval]; dsimp [K]; linarith
  refine ⟨⟨s, hs_mem⟩, ?_⟩
  calc b = ENNReal.ofReal b.toReal := (ENNReal.ofReal_toReal hb.ne).symm
    _ < ENNReal.ofReal (b.toReal + 1) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    _ ≤ ENNReal.ofReal (fDivDual (fun t : ℝ ↦ t * Real.log t) s - (-a) * (s - 1)) :=
        ENNReal.ofReal_le_ofReal hlt

private lemma perspectiveFDivIntegrand_mul_log_add_symm (a : ℝ)
    (ha : ∀ u > 0, a * (u - 1) ≤ u * Real.log u) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    perspectiveFDivIntegrand (fun t : ℝ ↦ t * Real.log t) a p q +
        perspectiveFDivIntegrand (fun t : ℝ ↦ t * Real.log t) a q p =
      entropyProdIntegrand p q := by
  rcases hp.eq_or_lt with rfl | hp_pos <;> rcases hq.eq_or_lt with rfl | hq_pos
  · simp [entropyProdIntegrand_def]
  · rw [perspectiveFDivIntegrand_of_pos_right _ _ _ hq_pos,
      perspectiveFDivIntegrand_of_nonpos_right_of_pos_left _ _ hq_pos le_rfl,
      fDivShifted_fDivDual_mul_log_zero, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hq_pos).ne',
      add_top]
    simp [entropyProdIntegrand_def, hq_pos.ne', hq_pos]
  · rw [perspectiveFDivIntegrand_of_nonpos_right_of_pos_left _ _ hp_pos le_rfl,
      perspectiveFDivIntegrand_of_pos_right _ _ _ hp_pos,
      fDivShifted_fDivDual_mul_log_zero, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hp_pos).ne',
      top_add]
    simp [entropyProdIntegrand_def, hp_pos.ne', hp_pos]
  · rw [perspectiveFDivIntegrand_of_pos_of_pos _ _ hp_pos hq_pos,
      perspectiveFDivIntegrand_of_pos_of_pos _ _ hq_pos hp_pos]
    have hnn1 : 0 ≤ q * ((p / q) * Real.log (p / q)) - a * (p - q) := by
      have h := mul_le_mul_of_nonneg_left (ha (p / q) (div_pos hp_pos hq_pos)) hq_pos.le
      have hlhs : q * (a * (p / q - 1)) = a * (p - q) := by field_simp [hq_pos.ne']
      linarith
    have hnn2 : 0 ≤ p * ((q / p) * Real.log (q / p)) - a * (q - p) := by
      have h := mul_le_mul_of_nonneg_left (ha (q / p) (div_pos hq_pos hp_pos)) hp_pos.le
      have hlhs : p * (a * (q / p - 1)) = a * (q - p) := by field_simp [hp_pos.ne']
      linarith
    rw [← ENNReal.ofReal_add hnn1 hnn2]
    simp only [entropyProdIntegrand_def, hp_pos.ne', hq_pos.ne', and_self, ↓reduceIte,
      hp_pos, hq_pos]
    congr 1
    have h1 : q * ((p / q) * Real.log (p / q)) = p * Real.log (p / q) := by
      field_simp [hq_pos.ne']
    have h2 : p * ((q / p) * Real.log (q / p)) = q * Real.log (q / p) := by
      field_simp [hp_pos.ne']
    rw [h1, h2, show q / p = (p / q)⁻¹ from (inv_div p q).symm, Real.log_inv]
    ring

/-- **`ENNReal` entropy production–KL divergence identity (Eq. (42))**:
`totalEntropyProdENN Q p₀ τ = dynamicalActivityENN Q p₀ τ * klDiv P P†` for any countable-state
`QMatrix S`, nonnegative summable `p₀`, and `0 < dynamicalActivity Q p₀ τ` (without assuming
local detailed balance or finite `Σ_τ`). -/
theorem totalEntropyProdENN_eq_dynamicalActivityENN_mul_klDiv {S : Type*} [Countable S]
    (Q : QMatrix S) {p₀ : S → ℝ} (hp₀ : ∀ i, 0 ≤ p₀ i) (hp₀_sum : Summable p₀)
    {τ : ℝ} (hA : 0 < dynamicalActivity Q p₀ τ) :
    totalEntropyProdENN Q p₀ τ =
      dynamicalActivityENN Q p₀ τ *
        klDiv (forwardJumpMeasure Q p₀ τ) (reverseJumpMeasure Q p₀ τ) := by
  classical
  have := isProbabilityMeasure_forwardJumpMeasure Q hp₀ hp₀_sum hA
  have := isProbabilityMeasure_reverseJumpMeasure Q hp₀ hp₀_sum hA
  have hA_ne_top : dynamicalActivityENN Q p₀ τ ≠ ⊤ :=
    (ENNReal.toReal_pos_iff.mp (by simpa [dynamicalActivity_def] using hA)).2.ne
  have hA_eq : ENNReal.ofReal (dynamicalActivity Q p₀ τ) = dynamicalActivityENN Q p₀ τ := by
    rw [dynamicalActivity_def, ENNReal.ofReal_toReal hA_ne_top]
  set μ₀ := jumpTimeBaseMeasure S τ
  set wf : JumpTimeSpace S τ → ℝ := fun x ↦
    probFlux Q p₀ x.1.2 x.1.1.1 x.1.1.2 / dynamicalActivity Q p₀ τ
  set wr : JumpTimeSpace S τ → ℝ := fun x ↦
    probFlux Q p₀ x.1.2 x.1.1.2 x.1.1.1 / dynamicalActivity Q p₀ τ
  have hwf_meas : Measurable wf :=
    measurable_jumpTimeCoord τ (fun n m t ↦ probFlux Q p₀ t n m / dynamicalActivity Q p₀ τ)
      fun n m ↦ (continuous_probFlux Q hp₀ hp₀_sum n m).div_const _
  have hwr_meas : Measurable wr :=
    measurable_jumpTimeCoord τ (fun n m t ↦ probFlux Q p₀ t m n / dynamicalActivity Q p₀ τ)
      fun n m ↦ (continuous_probFlux Q hp₀ hp₀_sum m n).div_const _
  have hrn_f :
      (fun x ↦ ((forwardJumpMeasure Q p₀ τ).rnDeriv μ₀ x).toReal) =ᵐ[μ₀] wf := by
    rw [forwardJumpMeasure_def]
    filter_upwards [μ₀.rnDeriv_withDensity hwf_meas.ennreal_ofReal] with x hx
    rw [hx]
    exact ENNReal.toReal_ofReal (div_nonneg (probFlux_nonneg Q hp₀ x.1.2 x.2.1) hA.le)
  have hrn_r :
      (fun x ↦ ((reverseJumpMeasure Q p₀ τ).rnDeriv μ₀ x).toReal) =ᵐ[μ₀] wr := by
    rw [reverseJumpMeasure_def]
    filter_upwards [μ₀.rnDeriv_withDensity hwr_meas.ennreal_ofReal] with x hx
    rw [hx]
    exact ENNReal.toReal_ofReal (div_nonneg (probFlux_nonneg Q hp₀ x.1.2 x.2.1.symm) hA.le)
  have hcvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ t * Real.log t) :=
    convexOn_mul_log.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi (0 : ℝ))
  set a := fDivSubgrad (fun t : ℝ ↦ t * Real.log t)
  have ha : ∀ u > 0, a * (u - 1) ≤ u * Real.log u := fun u hu ↦
    fDivSubgrad_spec hcvx (by simp) hu
  have hac_f : forwardJumpMeasure Q p₀ τ ≪ μ₀ := by
    rw [forwardJumpMeasure_def]; exact withDensity_absolutelyContinuous _ _
  have hac_r : reverseJumpMeasure Q p₀ τ ≪ μ₀ := by
    rw [reverseJumpMeasure_def]; exact withDensity_absolutelyContinuous _ _
  have hkl1 : klDiv (forwardJumpMeasure Q p₀ τ) (reverseJumpMeasure Q p₀ τ) =
      ∫⁻ x, perspectiveFDivIntegrand (fun t : ℝ ↦ t * Real.log t) a (wf x) (wr x) ∂μ₀ := by
    rw [← perspectiveFDiv_mul_log_eq_klDiv, perspectiveFDiv_eq_lintegral_of_ac hcvx hac_f hac_r]
    refine lintegral_congr_ae ?_
    filter_upwards [hrn_f, hrn_r] with x hxf hxr
    rw [hxf, hxr]
  have hkl2 : klDiv (reverseJumpMeasure Q p₀ τ) (forwardJumpMeasure Q p₀ τ) =
      ∫⁻ x, perspectiveFDivIntegrand (fun t : ℝ ↦ t * Real.log t) a (wr x) (wf x) ∂μ₀ := by
    rw [← perspectiveFDiv_mul_log_eq_klDiv, perspectiveFDiv_eq_lintegral_of_ac hcvx hac_r hac_f]
    refine lintegral_congr_ae ?_
    filter_upwards [hrn_f, hrn_r] with x hxf hxr
    rw [hxf, hxr]
  have htwo_kl : 2 * klDiv (forwardJumpMeasure Q p₀ τ) (reverseJumpMeasure Q p₀ τ) =
      ∫⁻ x, entropyProdIntegrand (wf x) (wr x) ∂μ₀ := by
    conv_lhs => rw [two_mul]
    conv_lhs => rhs; rw [klDiv_forwardJumpMeasure_reverseJumpMeasure_symm Q hp₀ hp₀_sum hA]
    rw [hkl1, hkl2,
      ← lintegral_add_left (measurable_perspectiveFDivIntegrand hcvx a hwf_meas hwr_meas)]
    refine lintegral_congr fun x ↦ ?_
    exact perspectiveFDivIntegrand_mul_log_add_symm a ha
      (div_nonneg (probFlux_nonneg Q hp₀ x.1.2 x.2.1) hA.le)
      (div_nonneg (probFlux_nonneg Q hp₀ x.1.2 x.2.1.symm) hA.le)
  have hprod_ent_meas :
      let _ : MeasurableSpace S := ⊤
      Measurable (fun y : (S × S) × ℝ ↦
        entropyProdIntegrand (probFlux Q p₀ y.2 y.1.1 y.1.2 / dynamicalActivity Q p₀ τ)
          (probFlux Q p₀ y.2 y.1.2 y.1.1 / dynamicalActivity Q p₀ τ)) := by
    let _ : MeasurableSpace S := ⊤
    exact measurable_entropyProdIntegrand
      (measurable_prod_of_continuous (fun n m t ↦ probFlux Q p₀ t n m / dynamicalActivity Q p₀ τ)
        fun n m ↦ (continuous_probFlux Q hp₀ hp₀_sum n m).div_const _)
      (measurable_prod_of_continuous (fun n m t ↦ probFlux Q p₀ t m n / dynamicalActivity Q p₀ τ)
        fun n m ↦ (continuous_probFlux Q hp₀ hp₀_sum m n).div_const _)
  rw [lintegral_jumpTimeBaseMeasure τ (fun n m t ↦
      entropyProdIntegrand (probFlux Q p₀ t n m / dynamicalActivity Q p₀ τ)
        (probFlux Q p₀ t m n / dynamicalActivity Q p₀ τ)) hprod_ent_meas] at htwo_kl
  have hscale (t : ℝ) :
      (∑' p : S × S, if p.1 ≠ p.2 then
        entropyProdIntegrand (probFlux Q p₀ t p.1 p.2 / dynamicalActivity Q p₀ τ)
          (probFlux Q p₀ t p.2 p.1 / dynamicalActivity Q p₀ τ) else 0) =
      (ENNReal.ofReal (dynamicalActivity Q p₀ τ))⁻¹ *
        ∑' p : S × S, if p.1 ≠ p.2 then
          entropyProdIntegrand (probFlux Q p₀ t p.1 p.2) (probFlux Q p₀ t p.2 p.1) else 0 := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    split_ifs with hp
    · exact entropyProdIntegrand_div hA
    · simp
  simp_rw [hscale] at htwo_kl
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hA).ne'),
    hA_eq] at htwo_kl
  have hmul_A := congrArg (dynamicalActivityENN Q p₀ τ * ·) htwo_kl
  conv_rhs at hmul_A =>
    rw [← mul_assoc, ENNReal.mul_inv_cancel (by rw [← hA_eq]; exact (ENNReal.ofReal_pos.mpr hA).ne')
      hA_ne_top, one_mul]
  have hdiv2 := congrArg ((1 / 2 : ℝ≥0∞) * ·) hmul_A
  rw [← totalEntropyProdENN_def] at hdiv2
  rw [← hdiv2]
  calc (1 / 2 : ℝ≥0∞) * (dynamicalActivityENN Q p₀ τ *
        (2 * klDiv (forwardJumpMeasure Q p₀ τ) (reverseJumpMeasure Q p₀ τ)))
      = ((1 / 2 : ℝ≥0∞) * 2) * (dynamicalActivityENN Q p₀ τ *
          klDiv (forwardJumpMeasure Q p₀ τ) (reverseJumpMeasure Q p₀ τ)) := by ring
    _ = dynamicalActivityENN Q p₀ τ *
          klDiv (forwardJumpMeasure Q p₀ τ) (reverseJumpMeasure Q p₀ τ) := by
        rw [one_div, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- **Entropy production–KL divergence identity (Eq. (42))**:
`Σ_τ = 𝒜_τ D(P ‖ P†)`. -/
theorem totalEntropyProd_eq_dynamicalActivity_mul_toReal_klDiv {S : Type*} [Countable S]
    (Q : QMatrix S) {p₀ : S → ℝ} (hp₀ : ∀ i, 0 ≤ p₀ i) (hp₀_sum : Summable p₀)
    {τ : ℝ} (hA : 0 < dynamicalActivity Q p₀ τ) :
    totalEntropyProd Q p₀ τ =
      dynamicalActivity Q p₀ τ *
        (klDiv (forwardJumpMeasure Q p₀ τ) (reverseJumpMeasure Q p₀ τ)).toReal := by
  rw [totalEntropyProd_def, totalEntropyProdENN_eq_dynamicalActivityENN_mul_klDiv Q hp₀ hp₀_sum hA,
    ENNReal.toReal_mul, dynamicalActivity_def]

/-- **`ENNReal` pseudo-entropy production–triangular discrimination identity (Eq. (43))**:
`pseudoEntropyProdENN Q p₀ τ = 2 * dynamicalActivityENN Q p₀ τ * Δ(P, P†)`. -/
theorem pseudoEntropyProdENN_eq_two_mul_dynamicalActivityENN_mul_triangularDisc {S : Type*}
    [Countable S] (Q : QMatrix S) {p₀ : S → ℝ} (hp₀ : ∀ i, 0 ≤ p₀ i) (hp₀_sum : Summable p₀)
    {τ : ℝ} (hA : 0 < dynamicalActivity Q p₀ τ) :
    pseudoEntropyProdENN Q p₀ τ =
      2 * dynamicalActivityENN Q p₀ τ *
        triangularDisc (forwardJumpMeasure Q p₀ τ) (reverseJumpMeasure Q p₀ τ) := by
  classical
  have := isProbabilityMeasure_forwardJumpMeasure Q hp₀ hp₀_sum hA
  have := isProbabilityMeasure_reverseJumpMeasure Q hp₀ hp₀_sum hA
  have hA_ne_top : dynamicalActivityENN Q p₀ τ ≠ ⊤ :=
    (ENNReal.toReal_pos_iff.mp (by simpa [dynamicalActivity_def] using hA)).2.ne
  have hA_eq : ENNReal.ofReal (dynamicalActivity Q p₀ τ) = dynamicalActivityENN Q p₀ τ := by
    rw [dynamicalActivity_def, ENNReal.ofReal_toReal hA_ne_top]
  set μ₀ := jumpTimeBaseMeasure S τ
  set wf : JumpTimeSpace S τ → ℝ := fun x ↦
    probFlux Q p₀ x.1.2 x.1.1.1 x.1.1.2 / dynamicalActivity Q p₀ τ
  set wr : JumpTimeSpace S τ → ℝ := fun x ↦
    probFlux Q p₀ x.1.2 x.1.1.2 x.1.1.1 / dynamicalActivity Q p₀ τ
  have hwf_meas : Measurable wf :=
    measurable_jumpTimeCoord τ (fun n m t ↦ probFlux Q p₀ t n m / dynamicalActivity Q p₀ τ)
      fun n m ↦ (continuous_probFlux Q hp₀ hp₀_sum n m).div_const _
  have hwr_meas : Measurable wr :=
    measurable_jumpTimeCoord τ (fun n m t ↦ probFlux Q p₀ t m n / dynamicalActivity Q p₀ τ)
      fun n m ↦ (continuous_probFlux Q hp₀ hp₀_sum m n).div_const _
  have hrn_f :
      (fun x ↦ ((forwardJumpMeasure Q p₀ τ).rnDeriv μ₀ x).toReal) =ᵐ[μ₀] wf := by
    rw [forwardJumpMeasure_def]
    filter_upwards [μ₀.rnDeriv_withDensity hwf_meas.ennreal_ofReal] with x hx
    rw [hx]
    exact ENNReal.toReal_ofReal (div_nonneg (probFlux_nonneg Q hp₀ x.1.2 x.2.1) hA.le)
  have hrn_r :
      (fun x ↦ ((reverseJumpMeasure Q p₀ τ).rnDeriv μ₀ x).toReal) =ᵐ[μ₀] wr := by
    rw [reverseJumpMeasure_def]
    filter_upwards [μ₀.rnDeriv_withDensity hwr_meas.ennreal_ofReal] with x hx
    rw [hx]
    exact ENNReal.toReal_ofReal (div_nonneg (probFlux_nonneg Q hp₀ x.1.2 x.2.1.symm) hA.le)
  have hac_f : forwardJumpMeasure Q p₀ τ ≪ μ₀ := by
    rw [forwardJumpMeasure_def]; exact withDensity_absolutelyContinuous _ _
  have hac_r : reverseJumpMeasure Q p₀ τ ≪ μ₀ := by
    rw [reverseJumpMeasure_def]; exact withDensity_absolutelyContinuous _ _
  have htd : triangularDisc (forwardJumpMeasure Q p₀ τ) (reverseJumpMeasure Q p₀ τ) =
      ∫⁻ x, ENNReal.ofReal ((wf x - wr x) ^ 2 / (2 * (wf x + wr x))) ∂μ₀ := by
    rw [triangularDisc_eq_lintegral (by rw [measure_univ, measure_univ]) hac_f hac_r]
    refine lintegral_congr_ae ?_
    filter_upwards [hrn_f, hrn_r] with x hxf hxr
    rw [hxf, hxr]
  have hprod_td_meas :
      let _ : MeasurableSpace S := ⊤
      Measurable (fun y : (S × S) × ℝ ↦ ENNReal.ofReal
        ((probFlux Q p₀ y.2 y.1.1 y.1.2 / dynamicalActivity Q p₀ τ -
            probFlux Q p₀ y.2 y.1.2 y.1.1 / dynamicalActivity Q p₀ τ) ^ 2 /
          (2 * (probFlux Q p₀ y.2 y.1.1 y.1.2 / dynamicalActivity Q p₀ τ +
            probFlux Q p₀ y.2 y.1.2 y.1.1 / dynamicalActivity Q p₀ τ)))) := by
    let _ : MeasurableSpace S := ⊤
    have hf1 := measurable_prod_of_continuous
      (fun n m t ↦ probFlux Q p₀ t n m / dynamicalActivity Q p₀ τ)
      fun n m ↦ (continuous_probFlux Q hp₀ hp₀_sum n m).div_const _
    have hf2 := measurable_prod_of_continuous
      (fun n m t ↦ probFlux Q p₀ t m n / dynamicalActivity Q p₀ τ)
      fun n m ↦ (continuous_probFlux Q hp₀ hp₀_sum m n).div_const _
    exact (((hf1.sub hf2).pow_const 2).div (measurable_const.mul (hf1.add hf2))).ennreal_ofReal
  rw [lintegral_jumpTimeBaseMeasure τ (fun n m t ↦ ENNReal.ofReal
      ((probFlux Q p₀ t n m / dynamicalActivity Q p₀ τ -
          probFlux Q p₀ t m n / dynamicalActivity Q p₀ τ) ^ 2 /
        (2 * (probFlux Q p₀ t n m / dynamicalActivity Q p₀ τ +
          probFlux Q p₀ t m n / dynamicalActivity Q p₀ τ)))) hprod_td_meas] at htd
  have hscale (t : ℝ) :
      (∑' p : S × S, if p.1 ≠ p.2 then ENNReal.ofReal
        ((probFlux Q p₀ t p.1 p.2 / dynamicalActivity Q p₀ τ -
            probFlux Q p₀ t p.2 p.1 / dynamicalActivity Q p₀ τ) ^ 2 /
          (2 * (probFlux Q p₀ t p.1 p.2 / dynamicalActivity Q p₀ τ +
            probFlux Q p₀ t p.2 p.1 / dynamicalActivity Q p₀ τ))) else 0) =
      (2 * ENNReal.ofReal (dynamicalActivity Q p₀ τ))⁻¹ *
        ∑' p : S × S, if p.1 ≠ p.2 then
          ENNReal.ofReal ((probFlux Q p₀ t p.1 p.2 - probFlux Q p₀ t p.2 p.1) ^ 2 /
            jumpFreq Q p₀ t p.1 p.2) else 0 := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    split_ifs with hp
    · have hpos_2A : 0 < 2 * dynamicalActivity Q p₀ τ := mul_pos zero_lt_two hA
      have hinv : (2 * ENNReal.ofReal (dynamicalActivity Q p₀ τ))⁻¹ =
          ENNReal.ofReal ((2 * dynamicalActivity Q p₀ τ)⁻¹) := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_inv_of_pos hpos_2A]
      rw [hinv, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos_2A.le)]
      congr 1
      rw [jumpFreq_def]
      by_cases hsum0 : probFlux Q p₀ t p.1 p.2 + probFlux Q p₀ t p.2 p.1 = 0
      · have hden : 2 * (probFlux Q p₀ t p.1 p.2 / dynamicalActivity Q p₀ τ +
            probFlux Q p₀ t p.2 p.1 / dynamicalActivity Q p₀ τ) = 0 := by
          rw [← add_div, hsum0, zero_div, mul_zero]
        simp [hsum0, hden]
      · have hden : 2 * (probFlux Q p₀ t p.1 p.2 / dynamicalActivity Q p₀ τ +
            probFlux Q p₀ t p.2 p.1 / dynamicalActivity Q p₀ τ) ≠ 0 := by
          rw [← add_div]; exact mul_ne_zero two_ne_zero (div_ne_zero hsum0 hA.ne')
        field_simp [hA.ne', hsum0, hden]
    · simp
  simp_rw [hscale] at htd
  rw [lintegral_const_mul' _ _
      (ENNReal.inv_ne_top.mpr (mul_ne_zero two_ne_zero (ENNReal.ofReal_pos.mpr hA).ne')),
    ← pseudoEntropyProdENN_def, hA_eq] at htd
  have hmul := congrArg ((2 * dynamicalActivityENN Q p₀ τ) * ·) htd
  rw [← mul_assoc,
    ENNReal.mul_inv_cancel
      (by rw [← hA_eq]; exact mul_ne_zero two_ne_zero (ENNReal.ofReal_pos.mpr hA).ne')
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hA_ne_top),
    one_mul] at hmul
  exact hmul.symm

/-- **Pseudo-entropy production–triangular discrimination identity (Eq. (43))**:
`Σ_τ^{ps} = 2 𝒜_τ Δ(P, P†)`. -/
theorem pseudoEntropyProd_eq_two_mul_dynamicalActivity_mul_toReal_triangularDisc {S : Type*}
    [Countable S] (Q : QMatrix S) {p₀ : S → ℝ} (hp₀ : ∀ i, 0 ≤ p₀ i) (hp₀_sum : Summable p₀)
    {τ : ℝ} (hA : 0 < dynamicalActivity Q p₀ τ) :
    pseudoEntropyProd Q p₀ τ =
      2 * dynamicalActivity Q p₀ τ *
        (triangularDisc (forwardJumpMeasure Q p₀ τ) (reverseJumpMeasure Q p₀ τ)).toReal := by
  rw [pseudoEntropyProd_def,
    pseudoEntropyProdENN_eq_two_mul_dynamicalActivityENN_mul_triangularDisc Q hp₀ hp₀_sum hA,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat, dynamicalActivity_def]

end DivergenceIdentities

/-! ### 2. Binary KL divergence and unified thermodynamic-kinetic inequality -/

section UnifiedInequality

/-- Standard Kullback–Leibler generator `f(t) := t ln t` (eq. 383). -/
noncomputable def klGen (t : ℝ) : ℝ := t * Real.log t

/-- Definitional unfolding of `klGen`. -/
theorem klGen_def (t : ℝ) : klGen t = t * Real.log t := by rfl

/-- Normalization `klGen 1 = 0`. -/
@[simp]
theorem klGen_one : klGen 1 = 0 := by simp [klGen_def]

/-- Strict convexity of `klGen` on `(0, ∞)`. -/
theorem strictConvexOn_klGen : StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) klGen :=
  Real.strictConvexOn_mul_log.subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi (0 : ℝ))

/-- Differentiability of `klGen` on `(0, ∞)`. -/
theorem differentiableOn_klGen : DifferentiableOn ℝ klGen (Set.Ioi (0 : ℝ)) := fun _ hx ↦
  (differentiableAt_id.mul (Real.differentiableAt_log hx.ne')).differentiableWithinAt

private lemma hasDerivAt_klGen {x : ℝ} (hx : 0 < x) : HasDerivAt klGen (Real.log x + 1) x :=
  ((hasDerivAt_id x).mul (Real.hasDerivAt_log hx.ne')).congr_deriv
    (by simp [mul_inv_cancel₀ hx.ne'])

/-- Second differentiability: `deriv klGen` is differentiable on `(0, ∞)`. -/
theorem differentiableOn_deriv_klGen : DifferentiableOn ℝ (deriv klGen) (Set.Ioi (0 : ℝ)) :=
  (DifferentiableOn.congr (fun _ hx ↦
    ((Real.differentiableAt_log hx.ne').add (differentiableAt_const _)).differentiableWithinAt)
    fun _ hx ↦ (hasDerivAt_klGen hx).deriv)

private lemma binaryFDivReal_klGen_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    binaryFDivReal klGen t = t * Real.log ((1 + t) / (1 - t)) := by
  rw [binaryFDivReal_def, klGen_def, klGen_def]
  have h1mt : 0 < 1 - t := by linarith [ht.2]
  have h1pt : 0 < 1 + t := by linarith [ht.1]
  rw [show (1 - t) / (1 + t) = ((1 + t) / (1 - t))⁻¹ from (inv_div _ _).symm, Real.log_inv]
  field_simp [h1mt.ne', h1pt.ne']; ring

/-- **Closed-form binary KL divergence (eq. 383)**:
`g(t) = binaryFDivReal klGen t = t ln((1 + t) / (1 - t))` for `t ∈ [0, 1)`. -/
theorem binaryFDivReal_klGen {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    binaryFDivReal klGen t = t * Real.log ((1 + t) / (1 - t)) :=
  binaryFDivReal_klGen_of_mem_Ioo ⟨by linarith, ht1⟩

private lemma hasDerivAt_one_sub_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * t) t :=
  ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).pow 2)).congr_deriv (by simp)

private lemma hasDerivAt_log_one_add_div_one_sub {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ Real.log ((1 + s) / (1 - s))) (2 / (1 - t ^ 2)) t := by
  have h1mt : 0 < 1 - t := by linarith [ht.2]
  have h1pt : 0 < 1 + t := by linarith [ht.1]
  have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith
  have hratio : HasDerivAt (fun s : ℝ ↦ (1 + s) / (1 - s)) (2 / (1 - t) ^ 2) t := by
    refine (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).div
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)) h1mt.ne').congr_deriv ?_
    simp only [Pi.add_apply, Pi.sub_apply, id_eq]; field_simp [h1mt.ne']; ring
  refine ((Real.hasDerivAt_log (div_pos h1pt h1mt).ne').comp t hratio).congr_deriv ?_
  field_simp [h1mt.ne', h1pt.ne', h1mt2]; ring

private lemma hasDerivAt_binaryFDivReal_klGen {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (binaryFDivReal klGen)
      (Real.log ((1 + t) / (1 - t)) + 2 * t / (1 - t ^ 2)) t := by
  have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
  have hcongr : binaryFDivReal klGen =ᶠ[𝓝 t] fun s : ℝ ↦ s * Real.log ((1 + s) / (1 - s)) :=
    eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun _ hs ↦ binaryFDivReal_klGen_of_mem_Ioo hs
  refine (((hasDerivAt_id t).mul (hasDerivAt_log_one_add_div_one_sub ht)).congr_of_eventuallyEq
    hcongr).congr_deriv ?_
  simp only [id_eq, one_mul]; field_simp [h1mt2]

/-- Closed-form ratio `g'(t) / t = (1 / t) ln((1 + t) / (1 - t)) + 2 / (1 - t^2)` for
`t ∈ (0, 1)` (eq. 383). -/
theorem deriv_binaryFDivReal_klGen_div_eq {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (binaryFDivReal klGen) t / t =
      Real.log ((1 + t) / (1 - t)) / t + 2 / (1 - t ^ 2) := by
  rw [(hasDerivAt_binaryFDivReal_klGen ⟨by linarith [ht.1], ht.2⟩).deriv]
  field_simp [ht.1.ne']

/-- **Monotonicity condition for binary KL divergence (eq. 383)**:
`t ↦ g'(t) / t` is monotone non-decreasing on `(0, 1)`. -/
theorem monotoneOn_deriv_binaryFDivReal_klGen_div :
    MonotoneOn (fun t ↦ deriv (binaryFDivReal klGen) t / t) (Set.Ioo (0 : ℝ) 1) := by
  set h : ℝ → ℝ := fun t ↦ Real.log ((1 + t) / (1 - t)) / t + 2 / (1 - t ^ 2)
  set ψ : ℝ → ℝ := fun t ↦
    2 * t / (1 - t ^ 2) + 4 * t ^ 3 / (1 - t ^ 2) ^ 2 - Real.log ((1 + t) / (1 - t))
  have hψ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt ψ (16 * t ^ 2 / (1 - t ^ 2) ^ 3) t := by
    intro t ht
    have ht_sym : t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    have ht1 : HasDerivAt (fun s : ℝ ↦ 2 * s / (1 - s ^ 2))
        (2 * (1 + t ^ 2) / (1 - t ^ 2) ^ 2) t := by
      refine (((hasDerivAt_const t (2 : ℝ)).mul (hasDerivAt_id t)).div
        (hasDerivAt_one_sub_sq t) h1mt2).congr_deriv ?_
      simp only [Pi.mul_apply, id_eq]; field_simp [h1mt2]; ring
    have ht2 : HasDerivAt (fun s : ℝ ↦ 4 * s ^ 3 / (1 - s ^ 2) ^ 2)
        ((12 * t ^ 2 + 4 * t ^ 4) / (1 - t ^ 2) ^ 3) t := by
      refine (((hasDerivAt_const t (4 : ℝ)).mul ((hasDerivAt_id t).pow 3)).div
        ((hasDerivAt_one_sub_sq t).pow 2) (pow_ne_zero 2 h1mt2)).congr_deriv ?_
      simp only [Pi.mul_apply, Pi.pow_apply, id_eq]; field_simp [h1mt2]; ring
    refine ((ht1.add ht2).sub (hasDerivAt_log_one_add_div_one_sub ht_sym)).congr_deriv ?_
    field_simp [h1mt2]; ring
  have hψ_cont : ContinuousOn ψ (Set.Ico (0 : ℝ) 1) := by
    intro t ht
    have h1mt : 0 < 1 - t := by linarith [ht.2]
    have h1pt : 0 < 1 + t := by linarith [ht.1]
    have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith
    exact (((continuousAt_const.mul continuousAt_id).div
        (continuousAt_const.sub (continuousAt_id.pow 2)) h1mt2).add
      ((continuousAt_const.mul (continuousAt_id.pow 3)).div
        ((continuousAt_const.sub (continuousAt_id.pow 2)).pow 2) (pow_ne_zero 2 h1mt2)) |>.sub
      ((Real.continuousAt_log (div_pos h1pt h1mt).ne').comp
        (f := fun s : ℝ ↦ (1 + s) / (1 - s))
        ((continuousAt_const.add continuousAt_id).div
          (continuousAt_const.sub continuousAt_id) h1mt.ne'))).continuousWithinAt
  have hψ_mono : StrictMonoOn ψ (Set.Ico (0 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) hψ_cont fun t ht ↦ ?_
    rw [interior_Ico] at ht; rw [(hψ_deriv t ht).deriv]
    exact div_pos (mul_pos (by norm_num) (sq_pos_of_pos ht.1))
      (pow_pos (by nlinarith [ht.1, ht.2]) 3)
  have hh_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt h (ψ t / t ^ 2) t := by
    intro t ht
    have ht_sym : t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    have hterm1 : HasDerivAt (fun s : ℝ ↦ Real.log ((1 + s) / (1 - s)) / s)
        ((2 / (1 - t ^ 2) * t - Real.log ((1 + t) / (1 - t))) / t ^ 2) t :=
      ((hasDerivAt_log_one_add_div_one_sub ht_sym).div (hasDerivAt_id t) ht.1.ne').congr_deriv
        (by simp only [id_eq, mul_one])
    have hterm2 : HasDerivAt (fun s : ℝ ↦ 2 / (1 - s ^ 2)) (4 * t / (1 - t ^ 2) ^ 2) t := by
      refine ((hasDerivAt_const t (2 : ℝ)).div (hasDerivAt_one_sub_sq t) h1mt2).congr_deriv ?_
      field_simp [h1mt2]; ring
    refine (hterm1.add hterm2).congr_deriv ?_
    dsimp [ψ]; field_simp [ht.1.ne', h1mt2]; ring
  have hh_mono : MonotoneOn h (Set.Ioo (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
      (fun t ht ↦ (hh_deriv t ht).continuousAt.continuousWithinAt)
      (fun _ ht ↦
        (hh_deriv _ (by simpa [interior_Ioo] using ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    rw [interior_Ioo] at ht; rw [(hh_deriv t ht).deriv]
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    have hψ_pos : 0 < ψ t := hψ0 ▸ hψ_mono ⟨le_rfl, zero_lt_one⟩ ⟨ht.1.le, ht.2⟩ ht.1
    exact div_nonneg hψ_pos.le (sq_nonneg t)
  exact hh_mono.congr fun _ ht ↦ (deriv_binaryFDivReal_klGen_div_eq ht).symm

private lemma binaryFDiv_klGen_sqrt_pseudo_le_klDiv {S : Type*} [Countable S] (Q : QMatrix S)
    {p₀ : S → ℝ} (hp₀ : ∀ i, 0 ≤ p₀ i) (hp₀_sum : Summable p₀)
    {τ : ℝ} (hA : 0 < dynamicalActivity Q p₀ τ) :
    binaryFDiv klGen
        (Real.sqrt (pseudoEntropyProd Q p₀ τ / (2 * dynamicalActivity Q p₀ τ))) ≤
      klDiv (forwardJumpMeasure Q p₀ τ) (reverseJumpMeasure Q p₀ τ) := by
  have := isProbabilityMeasure_forwardJumpMeasure Q hp₀ hp₀_sum hA
  have := isProbabilityMeasure_reverseJumpMeasure Q hp₀ hp₀_sum hA
  have hth1 := symmFDiv_ge_binaryFDiv_sqrt_triangularDisc strictConvexOn_klGen klGen_one
    differentiableOn_klGen differentiableOn_deriv_klGen monotoneOn_deriv_binaryFDivReal_klGen_div
    (forwardJumpMeasure Q p₀ τ) (reverseJumpMeasure Q p₀ τ)
  rw [symmFDiv_def, show klGen = fun t : ℝ ↦ t * Real.log t from funext klGen_def,
    perspectiveFDiv_mul_log_eq_klDiv, perspectiveFDiv_mul_log_eq_klDiv,
    ← klDiv_forwardJumpMeasure_reverseJumpMeasure_symm Q hp₀ hp₀_sum hA,
    ENNReal.add_div, ENNReal.add_halves] at hth1
  have harg : (triangularDisc (forwardJumpMeasure Q p₀ τ) (reverseJumpMeasure Q p₀ τ)).toReal =
      pseudoEntropyProd Q p₀ τ / (2 * dynamicalActivity Q p₀ τ) := by
    rw [pseudoEntropyProd_eq_two_mul_dynamicalActivity_mul_toReal_triangularDisc Q hp₀ hp₀_sum hA]
    field_simp [hA.ne']
  rwa [harg] at hth1

private lemma binaryFDiv_klGen_one_eq_top : binaryFDiv klGen 1 = ⊤ := by
  rw [binaryFDiv_def, show klGen = fun t : ℝ ↦ t * Real.log t from funext klGen_def,
    perspectiveFDiv_mul_log_eq_klDiv]
  refine klDiv_of_not_ac fun hac ↦ ?_
  have hr : binaryMeasureRight 1 ({false} : Set Bool) = 0 := by
    rw [binaryMeasureRight_def,
      bernoulliMeasure_apply_of_notMem_of_mem _ (MeasurableSet.singleton false) (by decide) rfl,
      ENNReal.coe_eq_zero]
    ext; simp [unitInterval.coe_symm_eq]
  have hl := hac hr
  have hl1 : binaryMeasureLeft 1 ({false} : Set Bool) = 1 := by
    rw [binaryMeasureLeft_def,
      bernoulliMeasure_apply_of_notMem_of_mem _ (MeasurableSet.singleton false) (by decide) rfl,
      ENNReal.coe_eq_one]
    ext; simp [unitInterval.coe_symm_eq]
  rw [hl1] at hl; exact one_ne_zero hl

/-- **Unified Thermodynamic-Kinetic Inequality (`ENNReal` form, eq. 385)**:
`𝒜_τ * binaryFDiv klGen (√(Σ_τ^{ps} / (2 𝒜_τ))) ≤ totalEntropyProdENN Q p₀ τ`, holding for
every countable-state `QMatrix S` and nonnegative summable `p₀` with `0 < dynamicalActivity Q p₀ τ`
(without local detailed balance, strict positivity of `p₀`, `[Fintype S]`, or `[LinearOrder S]`). -/
theorem ennreal_unified_thermo_kinetic_ineq {S : Type*} [Countable S] (Q : QMatrix S)
    {p₀ : S → ℝ} (hp₀ : ∀ i, 0 ≤ p₀ i) (hp₀_sum : Summable p₀)
    {τ : ℝ} (hA : 0 < dynamicalActivity Q p₀ τ) :
    dynamicalActivityENN Q p₀ τ *
        binaryFDiv klGen (Real.sqrt (pseudoEntropyProd Q p₀ τ / (2 * dynamicalActivity Q p₀ τ))) ≤
      totalEntropyProdENN Q p₀ τ := by
  rw [totalEntropyProdENN_eq_dynamicalActivityENN_mul_klDiv Q hp₀ hp₀_sum hA]
  exact mul_le_mul_right (binaryFDiv_klGen_sqrt_pseudo_le_klDiv Q hp₀ hp₀_sum hA) _

/-- **Unified Thermodynamic-Kinetic Inequality (eq. 385)**:
`𝒜_τ g(√(Σ_τ^{ps} / (2 𝒜_τ))) ≤ Σ_τ`, where `g(t) = t ln((1 + t) / (1 - t))` is the binary
Kullback–Leibler divergence, holding for any countable-state `QMatrix S`, nonnegative summable
`p₀` with `0 < 𝒜_τ` and finite entropy production `totalEntropyProdENN Q p₀ τ ≠ ⊤`. -/
theorem unified_thermo_kinetic_ineq {S : Type*} [Countable S] (Q : QMatrix S)
    {p₀ : S → ℝ} (hp₀ : ∀ i, 0 ≤ p₀ i) (hp₀_sum : Summable p₀)
    {τ : ℝ} (hA : 0 < dynamicalActivity Q p₀ τ) (hEnt : totalEntropyProdENN Q p₀ τ ≠ ⊤) :
    dynamicalActivity Q p₀ τ *
        binaryFDivReal klGen
          (Real.sqrt (pseudoEntropyProd Q p₀ τ / (2 * dynamicalActivity Q p₀ τ))) ≤
      totalEntropyProd Q p₀ τ := by
  have := isProbabilityMeasure_forwardJumpMeasure Q hp₀ hp₀_sum hA
  have := isProbabilityMeasure_reverseJumpMeasure Q hp₀ hp₀_sum hA
  have hkl_ne_top : klDiv (forwardJumpMeasure Q p₀ τ) (reverseJumpMeasure Q p₀ τ) ≠ ⊤ := by
    intro htop
    have heq := totalEntropyProdENN_eq_dynamicalActivityENN_mul_klDiv Q hp₀ hp₀_sum hA
    rw [htop, ENNReal.mul_top
      (ENNReal.toReal_pos_iff.mp (by simpa [dynamicalActivity_def] using hA)).1.ne'] at heq
    exact hEnt heq
  have hlt1 : Real.sqrt (pseudoEntropyProd Q p₀ τ / (2 * dynamicalActivity Q p₀ τ)) < 1 := by
    have hle : Real.sqrt (pseudoEntropyProd Q p₀ τ / (2 * dynamicalActivity Q p₀ τ)) ≤ 1 := by
      rw [pseudoEntropyProd_eq_two_mul_dynamicalActivity_mul_toReal_triangularDisc Q hp₀ hp₀_sum hA,
        show 2 * dynamicalActivity Q p₀ τ *
          (triangularDisc (forwardJumpMeasure Q p₀ τ) (reverseJumpMeasure Q p₀ τ)).toReal /
          (2 * dynamicalActivity Q p₀ τ) =
          (triangularDisc (forwardJumpMeasure Q p₀ τ) (reverseJumpMeasure Q p₀ τ)).toReal by
          field_simp [hA.ne'], Real.sqrt_le_one]
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top
        (triangularDisc_le_one (forwardJumpMeasure Q p₀ τ) (reverseJumpMeasure Q p₀ τ))
    refine lt_of_le_of_ne hle fun hr1 ↦ ?_
    have hth1 := binaryFDiv_klGen_sqrt_pseudo_le_klDiv Q hp₀ hp₀_sum hA
    rw [hr1, binaryFDiv_klGen_one_eq_top, top_le_iff] at hth1
    exact hkl_ne_top hth1
  have hth1 := binaryFDiv_klGen_sqrt_pseudo_le_klDiv Q hp₀ hp₀_sum hA
  rw [binaryFDiv_eq_ofReal_binaryFDivReal strictConvexOn_klGen.convexOn klGen_one
    (Real.sqrt_nonneg _) hlt1] at hth1
  rw [totalEntropyProd_eq_dynamicalActivity_mul_toReal_klDiv Q hp₀ hp₀_sum hA]
  exact mul_le_mul_of_nonneg_left ((ENNReal.ofReal_le_iff_le_toReal hkl_ne_top).mp hth1) hA.le

end UnifiedInequality

/-! ### 3. Finite-state LDB finiteness criterion, eq. (359), and witnesses -/

section LDBAndWitnesses

private lemma transProbStep_eq_zero_of_not_reachable {S : Type*}
    (Q : QMatrix S) {x y : S}
    (hnr : ¬ Relation.ReflTransGen (fun u v ↦ u ≠ v ∧ 0 < Q u v) x y) (n : ℕ) (t : ℝ≥0) :
    Q.transProbStep n t x y = 0 := by
  induction n generalizing x t with
  | zero =>
    have hne : x ≠ y := fun h ↦ hnr (h ▸ Relation.ReflTransGen.refl)
    exact Q.transProbStep_zero_of_ne t hne
  | succ n ih =>
    classical
    have hne : x ≠ y := fun h ↦ hnr (h ▸ Relation.ReflTransGen.refl)
    rw [Q.transProbStep_succ]
    simp only [eq_false hne, ↓reduceIte, zero_add]
    refine setLIntegral_eq_zero measurableSet_Ioo fun u _ ↦ ?_
    have hzero_z (z : S) : (@ite _ (z = x) (Classical.propDecidable _) (0 : ℝ≥0∞)
        (ENNReal.ofReal (Q x z) * Q.transProbStep n (t - u.toNNReal) z y)) = 0 := by
      by_cases hzx : z = x
      · simp [hzx]
      · simp only [eq_false hzx, ↓reduceIte]
        rcases (Q.nonneg_of_ne (Ne.symm hzx)).eq_or_lt with hQ0 | hQ_pos
        · simp [← hQ0]
        · have hnr_z : ¬ Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < Q a b) z y := fun hz ↦
            hnr (Relation.ReflTransGen.head ⟨Ne.symm hzx, hQ_pos⟩ hz)
          rw [ih hnr_z, mul_zero]
    rw [tsum_congr hzero_z, tsum_zero, mul_zero]; rfl

private lemma transProb_eq_zero_of_not_reachable {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (Q : QMatrix S) {x y : S}
    (hnr : ¬ Relation.ReflTransGen (fun u v ↦ u ≠ v ∧ 0 < Q u v) x y) (t : ℝ≥0) :
    Q.transProb t x y = 0 := by
  rw [Q.transProb_def, Q.transProbENN_eq_iSup_transProbStep]
  simp [transProbStep_eq_zero_of_not_reachable Q hnr]

private lemma transProb_ge_pow_of_reachable {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (Q : QMatrix S) {τ : ℝ} (_hτ : 0 < τ) {x y : S}
    (hr : Relation.ReflTransGen (fun u v ↦ u ≠ v ∧ 0 < Q u v) x y) :
    ∃ (k : ℕ) (c : ℝ), 0 < c ∧
      ∀ t : ℝ, t ∈ Set.Ioc (0 : ℝ) τ → c * t ^ k ≤ Q.transProb t.toNNReal x y := by
  classical
  have hentry : ∃ (k : ℕ) (c : ℝ), 0 < c ∧ ∀ t : ℝ, t ∈ Set.Ioc (0 : ℝ) τ →
      ENNReal.ofReal (c * t ^ k) ≤ Q.transProbENN t.toNNReal x y := by
    induction hr using Relation.ReflTransGen.head_induction_on with
    | refl =>
      refine ⟨0, Real.exp (-Q.totalRate y * τ), Real.exp_pos _, fun t ht ↦ ?_⟩
      simp only [pow_zero, mul_one]
      refine (ENNReal.ofReal_le_ofReal ?_).trans (Q.transProbENN_diag_ge_exp t.toNNReal y)
      rw [Real.exp_le_exp, Real.coe_toNNReal t ht.1.le]
      exact mul_le_mul_of_nonpos_left ht.2 (neg_nonpos.mpr (Q.totalRate_nonneg y))
    | @head a b hab _ ih =>
      obtain ⟨k, c, hc_pos, hih⟩ := ih
      set c' : ℝ := Real.exp (-Q.totalRate a * τ) * Q a b * c / (k + 1 : ℕ)
      have hc'_pos : 0 < c' := div_pos
        (mul_pos (mul_pos (Real.exp_pos _) hab.2) hc_pos) (Nat.cast_pos.mpr (Nat.succ_pos k))
      refine ⟨k + 1, c', hc'_pos, fun t ht ↦ ?_⟩
      have hbw := Q.transProbENN_backward_integral t.toNNReal a y
      refine le_trans ?_ (hbw ▸ le_add_self)
      have hterm (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) t) :
          ENNReal.ofReal (Real.exp (-Q.totalRate a * τ) * Q a b * c * (t - u) ^ k) ≤
            ENNReal.ofReal (Real.exp (-Q.totalRate a * u)) *
              ∑' z : S, @ite _ (z = a) (Classical.propDecidable _) 0
                (ENNReal.ofReal (Q a z) * Q.transProbENN (t.toNNReal - u.toNNReal) z y) := by
        have hba : b ≠ a := hab.1.symm
        have hexp : Real.exp (-Q.totalRate a * τ) ≤ Real.exp (-Q.totalRate a * u) := by
          rw [Real.exp_le_exp]
          exact mul_le_mul_of_nonpos_left (hu.2.le.trans ht.2)
            (neg_nonpos.mpr (Q.totalRate_nonneg a))
        have htu_mem : t - u ∈ Set.Ioc (0 : ℝ) τ := ⟨sub_pos.mpr hu.2, by linarith [hu.1, ht.2]⟩
        have htu_nn : (t.toNNReal - u.toNNReal : ℝ≥0) = (t - u).toNNReal := by
          ext; simp [ht.1.le, hu.1.le, hu.2.le]
        have hih_u := htu_nn ▸ hih (t - u) htu_mem
        calc ENNReal.ofReal (Real.exp (-Q.totalRate a * τ) * Q a b * c * (t - u) ^ k)
            = ENNReal.ofReal (Real.exp (-Q.totalRate a * τ)) *
                (ENNReal.ofReal (Q a b) * ENNReal.ofReal (c * (t - u) ^ k)) := by
              rw [← ENNReal.ofReal_mul hab.2.le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]; ring_nf
          _ ≤ ENNReal.ofReal (Real.exp (-Q.totalRate a * u)) *
                (ENNReal.ofReal (Q a b) * Q.transProbENN (t.toNNReal - u.toNNReal) b y) := by
              refine mul_le_mul' (ENNReal.ofReal_le_ofReal hexp) (mul_le_mul_right hih_u _)
          _ = ENNReal.ofReal (Real.exp (-Q.totalRate a * u)) *
                @ite _ (b = a) (Classical.propDecidable _) 0
                  (ENNReal.ofReal (Q a b) * Q.transProbENN (t.toNNReal - u.toNNReal) b y) := by
              simp [hba]
          _ ≤ ENNReal.ofReal (Real.exp (-Q.totalRate a * u)) *
                ∑' z : S, @ite _ (z = a) (Classical.propDecidable _) 0
                  (ENNReal.ofReal (Q a z) * Q.transProbENN (t.toNNReal - u.toNNReal) z y) :=
              mul_le_mul_right (le_tsum (fun z : S ↦ @ite _ (z = a) (Classical.propDecidable _) 0
                (ENNReal.ofReal (Q a z) * Q.transProbENN (t.toNNReal - u.toNNReal) z y)) b) _
      have hint_pow : ∫⁻ u in Set.Ioo (0 : ℝ) t,
          ENNReal.ofReal (Real.exp (-Q.totalRate a * τ) * Q a b * c * (t - u) ^ k) =
          ENNReal.ofReal (c' * t ^ (k + 1)) := by
        have hcont : Continuous (fun u : ℝ ↦
            Real.exp (-Q.totalRate a * τ) * Q a b * c * (t - u) ^ k) := by fun_prop
        have hnn : ∀ u ∈ Set.Ioo (0 : ℝ) t,
            0 ≤ Real.exp (-Q.totalRate a * τ) * Q a b * c * (t - u) ^ k := fun u hu ↦
          mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hab.2.le) hc_pos.le)
            (pow_nonneg (sub_nonneg.mpr hu.2.le) k)
        rw [← ofReal_integral_eq_lintegral_ofReal (hcont.continuousOn.integrableOn_Icc.mono_set
            Set.Ioo_subset_Icc_self) (ae_restrict_of_forall_mem measurableSet_Ioo hnn),
          MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
          ← intervalIntegral.integral_of_le ht.1.le,
          intervalIntegral.integral_const_mul]
        congr 1
        have hcomp := intervalIntegral.integral_comp_sub_left (fun v : ℝ ↦ v ^ k) t
          (a := (0 : ℝ)) (b := t)
        simp only [sub_zero, sub_self] at hcomp
        rw [hcomp, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]
        dsimp [c']; push_cast; ring
      rw [Real.coe_toNNReal t ht.1.le]
      calc ENNReal.ofReal (c' * t ^ (k + 1))
          = ∫⁻ u in Set.Ioo (0 : ℝ) t,
              ENNReal.ofReal (Real.exp (-Q.totalRate a * τ) * Q a b * c * (t - u) ^ k) :=
            hint_pow.symm
        _ ≤ ∫⁻ u in Set.Ioo (0 : ℝ) t,
              ENNReal.ofReal (Real.exp (-Q.totalRate a * u)) *
                ∑' z : S, @ite _ (z = a) (Classical.propDecidable _) 0
                  (ENNReal.ofReal (Q a z) * Q.transProbENN (t.toNNReal - u.toNNReal) z y) :=
            setLIntegral_mono' measurableSet_Ioo hterm
  obtain ⟨k, c, hc_pos, h⟩ := hentry
  refine ⟨k, c, hc_pos, fun t ht ↦ ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (Q.transProb_nonneg t.toNNReal x y), Q.ofReal_transProb]
  exact h t ht

private lemma pair_entropyProd_integrable_of_ldb {S : Type*} [Finite S] (Q : QMatrix S)
    {p₀ : S → ℝ} (hp₀ : ∀ i, 0 ≤ p₀ i) (hldb : ∀ m n, m ≠ n → (0 < Q m n ↔ 0 < Q n m))
    {τ : ℝ} (hτ : 0 < τ) (p : S × S) (hne : p.1 ≠ p.2) :
    (∀ t ∈ Set.Ioc (0 : ℝ) τ,
      entropyProdIntegrand (probFlux Q p₀ t p.1 p.2) (probFlux Q p₀ t p.2 p.1) =
        ENNReal.ofReal ((probFlux Q p₀ t p.1 p.2 - probFlux Q p₀ t p.2 p.1) *
          Real.log (probFlux Q p₀ t p.1 p.2 / probFlux Q p₀ t p.2 p.1))) ∧
    IntegrableOn (fun t : ℝ ↦ (probFlux Q p₀ t p.1 p.2 - probFlux Q p₀ t p.2 p.1) *
      Real.log (probFlux Q p₀ t p.1 p.2 / probFlux Q p₀ t p.2 p.1)) (Set.Ioc 0 τ) ∧
    (∀ t ∈ Set.Ioc (0 : ℝ) τ, 0 ≤ (probFlux Q p₀ t p.1 p.2 - probFlux Q p₀ t p.2 p.1) *
      Real.log (probFlux Q p₀ t p.1 p.2 / probFlux Q p₀ t p.2 p.1)) := by
  let _ : MeasurableSpace S := ⊤
  have : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
  have : Fintype S := Fintype.ofFinite S
  by_cases hQ0 : Q p.2 p.1 = 0
  · have hQ0' : Q p.1 p.2 = 0 := by
      by_contra h1
      have hpos := (hldb p.2 p.1 hne.symm).mpr (lt_of_le_of_ne (Q.nonneg_of_ne hne) (Ne.symm h1))
      exact hpos.ne' hQ0
    have hzero (t : ℝ) :
        probFlux Q p₀ t p.1 p.2 = 0 ∧ probFlux Q p₀ t p.2 p.1 = 0 := by
      simp [probFlux_def, hQ0, hQ0']
    refine ⟨fun t _ ↦ by simp [(hzero t).1, (hzero t).2, entropyProdIntegrand_def],
      (integrableOn_zero.congr_fun (fun t _ ↦ by simp [(hzero t).1, (hzero t).2])
        measurableSet_Ioc),
      fun t _ ↦ by simp [(hzero t).1, (hzero t).2]⟩
  · have hQ1_pos : 0 < Q p.2 p.1 := lt_of_le_of_ne (Q.nonneg_of_ne hne.symm) (Ne.symm hQ0)
    have hQ2_pos : 0 < Q p.1 p.2 := (hldb p.2 p.1 hne.symm).mp hQ1_pos
    by_cases hreach : ∃ i : S, 0 < p₀ i ∧
        Relation.ReflTransGen (fun u v ↦ u ≠ v ∧ 0 < Q u v) i p.2
    · obtain ⟨i, hi_pos, hri_2⟩ := hreach
      have hri_1 : Relation.ReflTransGen (fun u v ↦ u ≠ v ∧ 0 < Q u v) i p.1 :=
        Relation.ReflTransGen.tail hri_2 ⟨hne.symm, hQ1_pos⟩
      obtain ⟨k₂, c₂, hc₂_pos, hbd₂⟩ := transProb_ge_pow_of_reachable Q hτ hri_2
      obtain ⟨k₁, c₁, hc₁_pos, hbd₁⟩ := transProb_ge_pow_of_reachable Q hτ hri_1
      set C₂ : ℝ := p₀ i * c₂ * Q p.2 p.1
      set C₁ : ℝ := p₀ i * c₁ * Q p.1 p.2
      have hC₂_pos : 0 < C₂ := by dsimp [C₂]; positivity
      have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
      set Mtop : ℝ := (∑ j : S, p₀ j + 1) * (max (Q p.2 p.1) (Q p.1 p.2) + 1)
      have ha_low (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) τ) :
          C₂ * t ^ k₂ ≤ probFlux Q p₀ t p.1 p.2 := by
        rw [probFlux_def, ctmcStateProb_def, tsum_fintype]
        calc C₂ * t ^ k₂ = (p₀ i * (c₂ * t ^ k₂)) * Q p.2 p.1 := by dsimp [C₂]; ring
          _ ≤ (p₀ i * Q.transProb t.toNNReal i p.2) * Q p.2 p.1 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hbd₂ t ht) (hp₀ i)) hQ1_pos.le
          _ ≤ (∑ j : S, p₀ j * Q.transProb t.toNNReal j p.2) * Q p.2 p.1 :=
              mul_le_mul_of_nonneg_right (Finset.single_le_sum
                (fun j _ ↦ mul_nonneg (hp₀ j) (Q.transProb_nonneg _ j p.2)) (Finset.mem_univ i))
                hQ1_pos.le
      have hb_low (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) τ) :
          C₁ * t ^ k₁ ≤ probFlux Q p₀ t p.2 p.1 := by
        rw [probFlux_def, ctmcStateProb_def, tsum_fintype]
        calc C₁ * t ^ k₁ = (p₀ i * (c₁ * t ^ k₁)) * Q p.1 p.2 := by dsimp [C₁]; ring
          _ ≤ (p₀ i * Q.transProb t.toNNReal i p.1) * Q p.1 p.2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hbd₁ t ht) (hp₀ i)) hQ2_pos.le
          _ ≤ (∑ j : S, p₀ j * Q.transProb t.toNNReal j p.1) * Q p.1 p.2 :=
              mul_le_mul_of_nonneg_right (Finset.single_le_sum
                (fun j _ ↦ mul_nonneg (hp₀ j) (Q.transProb_nonneg _ j p.1)) (Finset.mem_univ i))
                hQ2_pos.le
      have hsum_nn : 0 ≤ ∑ j : S, p₀ j := Finset.sum_nonneg fun j _ ↦ hp₀ j
      have ha_up (t : ℝ) : probFlux Q p₀ t p.1 p.2 ≤ Mtop := by
        rw [probFlux_def, ctmcStateProb_def, tsum_fintype]
        have hp_le : ∑ j : S, p₀ j * Q.transProb t.toNNReal j p.2 ≤ ∑ j : S, p₀ j + 1 := by
          calc ∑ j : S, p₀ j * Q.transProb t.toNNReal j p.2
              ≤ ∑ j : S, p₀ j := Finset.sum_le_sum fun j _ ↦
                  mul_le_of_le_one_right (hp₀ j) (Q.transProb_le_one _ j p.2)
            _ ≤ ∑ j : S, p₀ j + 1 := le_add_of_nonneg_right zero_le_one
        exact mul_le_mul hp_le (by linarith [le_max_left (Q p.2 p.1) (Q p.1 p.2)])
          hQ1_pos.le (by linarith [hsum_nn])
      have hb_up (t : ℝ) : probFlux Q p₀ t p.2 p.1 ≤ Mtop := by
        rw [probFlux_def, ctmcStateProb_def, tsum_fintype]
        have hp_le : ∑ j : S, p₀ j * Q.transProb t.toNNReal j p.1 ≤ ∑ j : S, p₀ j + 1 := by
          calc ∑ j : S, p₀ j * Q.transProb t.toNNReal j p.1
              ≤ ∑ j : S, p₀ j := Finset.sum_le_sum fun j _ ↦
                  mul_le_of_le_one_right (hp₀ j) (Q.transProb_le_one _ j p.1)
            _ ≤ ∑ j : S, p₀ j + 1 := le_add_of_nonneg_right zero_le_one
        exact mul_le_mul hp_le (by linarith [le_max_right (Q p.2 p.1) (Q p.1 p.2)])
          hQ2_pos.le (by linarith [hsum_nn])
      have hlog_bd : ∀ {x C M : ℝ} {k : ℕ} {t : ℝ},
          0 < C → 0 < t → C * t ^ k ≤ x → x ≤ M →
          |Real.log x| ≤ max (|Real.log (C * t ^ k)|) (|Real.log M|) := by
        intro x C M k t hC ht hx_low hx_up
        have hCx_pos : 0 < C * t ^ k := mul_pos hC (pow_pos ht k)
        rw [abs_le]
        constructor
        · calc -max (|Real.log (C * t ^ k)|) (|Real.log M|)
              ≤ -|Real.log (C * t ^ k)| := neg_le_neg (le_max_left _ _)
            _ ≤ Real.log (C * t ^ k) := neg_abs_le _
            _ ≤ Real.log x := Real.log_le_log hCx_pos hx_low
        · calc Real.log x ≤ Real.log M := Real.log_le_log (hCx_pos.trans_le hx_low) hx_up
            _ ≤ |Real.log M| := le_abs_self _
            _ ≤ max (|Real.log (C * t ^ k)|) (|Real.log M|) := le_max_right _ _
      set A : ℝ := 2 * Mtop * (|Real.log C₂| + |Real.log C₁| + 2 * |Real.log Mtop|)
      set B : ℝ := 2 * Mtop * ((k₂ : ℝ) + (k₁ : ℝ))
      have ha_pos (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) τ) : 0 < probFlux Q p₀ t p.1 p.2 :=
        lt_of_lt_of_le (mul_pos hC₂_pos (pow_pos ht.1 k₂)) (ha_low t ht)
      have hb_pos (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) τ) : 0 < probFlux Q p₀ t p.2 p.1 :=
        lt_of_lt_of_le (mul_pos hC₁_pos (pow_pos ht.1 k₁)) (hb_low t ht)
      have hpt_bd (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) τ) :
          ‖(probFlux Q p₀ t p.1 p.2 - probFlux Q p₀ t p.2 p.1) *
            Real.log (probFlux Q p₀ t p.1 p.2 / probFlux Q p₀ t p.2 p.1)‖ ≤
            A + B * |Real.log t| := by
        have hla := hlog_bd hC₂_pos ht.1 (ha_low t ht) (ha_up t)
        have hlb := hlog_bd hC₁_pos ht.1 (hb_low t ht) (hb_up t)
        have hpow1 : |Real.log (C₂ * t ^ k₂)| ≤ |Real.log C₂| + (k₂ : ℝ) * |Real.log t| := by
          rw [Real.log_mul hC₂_pos.ne' (pow_ne_zero k₂ ht.1.ne'), Real.log_pow]
          exact (abs_add_le _ _).trans
            (by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k₂ : (0 : ℝ) ≤ (k₂ : ℝ))])
        have hpow2 : |Real.log (C₁ * t ^ k₁)| ≤ |Real.log C₁| + (k₁ : ℝ) * |Real.log t| := by
          rw [Real.log_mul hC₁_pos.ne' (pow_ne_zero k₁ ht.1.ne'), Real.log_pow]
          exact (abs_add_le _ _).trans
            (by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k₁ : (0 : ℝ) ≤ (k₁ : ℝ))])
        have hdiff_bd : |probFlux Q p₀ t p.1 p.2 - probFlux Q p₀ t p.2 p.1| ≤ 2 * Mtop := by
          calc |probFlux Q p₀ t p.1 p.2 - probFlux Q p₀ t p.2 p.1|
              ≤ |probFlux Q p₀ t p.1 p.2| + |probFlux Q p₀ t p.2 p.1| := abs_sub _ _
            _ ≤ Mtop + Mtop := add_le_add
                  (by rw [abs_of_nonneg (ha_pos t ht).le]; exact ha_up t)
                  (by rw [abs_of_nonneg (hb_pos t ht).le]; exact hb_up t)
            _ = 2 * Mtop := by ring
        have hlog_sub : |Real.log (probFlux Q p₀ t p.1 p.2 / probFlux Q p₀ t p.2 p.1)| ≤
            (|Real.log C₂| + |Real.log C₁| + 2 * |Real.log Mtop|) +
              ((k₂ : ℝ) + (k₁ : ℝ)) * |Real.log t| := by
          rw [Real.log_div (ha_pos t ht).ne' (hb_pos t ht).ne']
          calc |Real.log (probFlux Q p₀ t p.1 p.2) - Real.log (probFlux Q p₀ t p.2 p.1)|
              ≤ |Real.log (probFlux Q p₀ t p.1 p.2)| +
                  |Real.log (probFlux Q p₀ t p.2 p.1)| := abs_sub _ _
            _ ≤ (|Real.log C₂| + (k₂ : ℝ) * |Real.log t| + |Real.log Mtop|) +
                  (|Real.log C₁| + (k₁ : ℝ) * |Real.log t| + |Real.log Mtop|) := by
                exact add_le_add
                  (hla.trans (max_le (by linarith [hpow1, abs_nonneg (Real.log Mtop)])
                    (by linarith [abs_nonneg (Real.log C₂),
                      mul_nonneg (Nat.cast_nonneg k₂) (abs_nonneg (Real.log t))])))
                  (hlb.trans (max_le (by linarith [hpow2, abs_nonneg (Real.log Mtop)])
                    (by linarith [abs_nonneg (Real.log C₁),
                      mul_nonneg (Nat.cast_nonneg k₁) (abs_nonneg (Real.log t))])))
            _ = _ := by ring
        rw [Real.norm_eq_abs, abs_mul]
        calc |probFlux Q p₀ t p.1 p.2 - probFlux Q p₀ t p.2 p.1| *
              |Real.log (probFlux Q p₀ t p.1 p.2 / probFlux Q p₀ t p.2 p.1)|
            ≤ (2 * Mtop) * ((|Real.log C₂| + |Real.log C₁| + 2 * |Real.log Mtop|) +
                ((k₂ : ℝ) + (k₁ : ℝ)) * |Real.log t|) :=
              mul_le_mul hdiff_bd hlog_sub (abs_nonneg _) (by
                have hMtop_pos : 0 ≤ Mtop := by
                  dsimp [Mtop]; exact mul_nonneg (by linarith [hsum_nn])
                    (by linarith [le_max_left (Q p.2 p.1) (Q p.1 p.2), hQ1_pos])
                positivity)
          _ = A + B * |Real.log t| := by dsimp [A, B]; ring
      have hint_dom : IntegrableOn (fun t : ℝ ↦ A + B * |Real.log t|) (Set.Ioc 0 τ) := by
        have h1 : IntegrableOn (fun _ : ℝ ↦ A) (Set.Ioc 0 τ) :=
          integrableOn_const measure_Ioc_lt_top.ne
        have h2 : IntegrableOn (fun t : ℝ ↦ B * |Real.log t|) (Set.Ioc 0 τ) :=
          (intervalIntegral.intervalIntegrable_log' (a := 0) (b := τ)).1.abs.const_mul B
        exact h1.add h2
      have hmeas : AEStronglyMeasurable (fun t : ℝ ↦
          (probFlux Q p₀ t p.1 p.2 - probFlux Q p₀ t p.2 p.1) *
            Real.log (probFlux Q p₀ t p.1 p.2 / probFlux Q p₀ t p.2 p.1))
          (volume.restrict (Set.Ioc 0 τ)) :=
        (((continuous_probFlux Q hp₀ Summable.of_finite p.1 p.2).sub
          (continuous_probFlux Q hp₀ Summable.of_finite p.2 p.1)).measurable.mul
          (Real.measurable_log.comp
            ((continuous_probFlux Q hp₀ Summable.of_finite p.1 p.2).measurable.div
              (continuous_probFlux Q hp₀ Summable.of_finite
                p.2 p.1).measurable))).aestronglyMeasurable
      refine ⟨fun t ht ↦ by
        simp [entropyProdIntegrand_def, (ha_pos t ht).ne', (hb_pos t ht).ne',
          ha_pos t ht, hb_pos t ht],
        hint_dom.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioc hpt_bd),
        fun t ht ↦ ?_⟩
      rcases le_total (probFlux Q p₀ t p.1 p.2) (probFlux Q p₀ t p.2 p.1) with hle | hge
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
          (Real.log_nonpos (div_pos (ha_pos t ht) (hb_pos t ht)).le
            ((div_le_one (hb_pos t ht)).mpr hle))
      · exact mul_nonneg (sub_nonneg.mpr hge)
          (Real.log_nonneg ((one_le_div (hb_pos t ht)).mpr hge))
    · push Not at hreach
      have hzero1 (t : ℝ) : ctmcStateProb Q p₀ t p.2 = 0 := by
        rw [ctmcStateProb_def, tsum_fintype]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rcases (hp₀ i).eq_or_lt with h0 | hi_pos
        · simp [← h0]
        · simp [transProb_eq_zero_of_not_reachable Q (hreach i hi_pos)]
      have hzero2 (t : ℝ) : ctmcStateProb Q p₀ t p.1 = 0 := by
        rw [ctmcStateProb_def, tsum_fintype]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rcases (hp₀ i).eq_or_lt with h0 | hi_pos
        · simp [← h0]
        · have hnr : ¬ Relation.ReflTransGen (fun u v ↦ u ≠ v ∧ 0 < Q u v) i p.1 := fun hr ↦
            hreach i hi_pos (Relation.ReflTransGen.tail hr ⟨hne, hQ2_pos⟩)
          simp [transProb_eq_zero_of_not_reachable Q hnr]
      have hzero (t : ℝ) :
          probFlux Q p₀ t p.1 p.2 = 0 ∧ probFlux Q p₀ t p.2 p.1 = 0 := by
        simp [probFlux_def, hzero1 t, hzero2 t]
      refine ⟨fun t _ ↦ by simp [(hzero t).1, (hzero t).2, entropyProdIntegrand_def],
        (integrableOn_zero.congr_fun (fun t _ ↦ by simp [(hzero t).1, (hzero t).2])
          measurableSet_Ioc),
        fun t _ ↦ by simp [(hzero t).1, (hzero t).2]⟩

/-- **Local detailed balance finiteness criterion**: on any `[Finite S]`, for ANY nonnegative
initial distribution `p₀` (allowing zeros `p₀ i = 0`) satisfying the microreversibility / local
detailed balance graph symmetry `hldb : ∀ m n, m ≠ n → (0 < Q m n ↔ 0 < Q n m)`, the total
entropy production `totalEntropyProdENN Q p₀ τ` is finite (`≠ ⊤`). -/
theorem totalEntropyProdENN_ne_top_of_ldb {S : Type*} [Finite S] (Q : QMatrix S)
    {p₀ : S → ℝ} (hp₀ : ∀ i, 0 ≤ p₀ i) (hldb : ∀ m n, m ≠ n → (0 < Q m n ↔ 0 < Q n m))
    (τ : ℝ) :
    totalEntropyProdENN Q p₀ τ ≠ ⊤ := by
  classical
  let _ : MeasurableSpace S := ⊤
  have : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
  have : Fintype S := Fintype.ofFinite S
  rcases le_or_gt τ 0 with hτ_le | hτ_pos
  · have hvol : volume (Set.Icc (0 : ℝ) τ) = 0 := by
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hτ_le)
    have hzero : totalEntropyProdENN Q p₀ τ = 0 := by
      rw [totalEntropyProdENN_def, Measure.restrict_eq_zero.mpr hvol, lintegral_zero_measure,
        mul_zero]
    simp [hzero]
  · have hpair_lt (p : S × S) :
        ∫⁻ t in Set.Icc (0 : ℝ) τ,
          (if p.1 ≠ p.2 then entropyProdIntegrand (probFlux Q p₀ t p.1 p.2)
            (probFlux Q p₀ t p.2 p.1) else 0) < ⊤ := by
      by_cases hne : p.1 ≠ p.2
      · obtain ⟨heq, hint, hnn⟩ := pair_entropyProd_integrable_of_ldb Q hp₀ hldb hτ_pos p hne
        simp only [ne_eq, hne, not_false_eq_true, ↓reduceIte]
        rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
          setLIntegral_congr_fun measurableSet_Ioc heq,
          ← ofReal_integral_eq_lintegral_ofReal hint
            (ae_restrict_of_forall_mem measurableSet_Ioc hnn)]
        exact ENNReal.ofReal_lt_top
      · simp [eq_false hne]
    have hlt : totalEntropyProdENN Q p₀ τ < ⊤ := by
      rw [totalEntropyProdENN_def]
      have htsum_eq (t : ℝ) : (∑' p : S × S, if p.1 ≠ p.2 then
            entropyProdIntegrand (probFlux Q p₀ t p.1 p.2) (probFlux Q p₀ t p.2 p.1) else 0) =
          ∑ p : S × S, if p.1 ≠ p.2 then
            entropyProdIntegrand (probFlux Q p₀ t p.1 p.2) (probFlux Q p₀ t p.2 p.1) else 0 :=
        tsum_fintype _
      simp_rw [htsum_eq]
      have hmeas_term (p : S × S) : Measurable (fun t : ℝ ↦ if p.1 ≠ p.2 then
          entropyProdIntegrand (probFlux Q p₀ t p.1 p.2) (probFlux Q p₀ t p.2 p.1) else 0) := by
        by_cases hp : p.1 ≠ p.2
        · simp only [eq_true hp, ↓reduceIte]
          exact measurable_entropyProdIntegrand
            (continuous_probFlux Q hp₀ Summable.of_finite p.1 p.2).measurable
            (continuous_probFlux Q hp₀ Summable.of_finite p.2 p.1).measurable
        · simp [eq_false hp]
      have hsum_le : ∀ (s : Finset (S × S)),
          (∫⁻ t in Set.Icc (0 : ℝ) τ, ∑ p ∈ s,
            if p.1 ≠ p.2 then entropyProdIntegrand (probFlux Q p₀ t p.1 p.2)
              (probFlux Q p₀ t p.2 p.1) else 0) ≤
          ∑ p ∈ s, ∫⁻ t in Set.Icc (0 : ℝ) τ,
            (if p.1 ≠ p.2 then entropyProdIntegrand (probFlux Q p₀ t p.1 p.2)
              (probFlux Q p₀ t p.2 p.1) else 0) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s has ih =>
          simp only [Finset.sum_insert has]
          rw [lintegral_add_left (hmeas_term a)]
          exact add_le_add_right ih _
      exact ENNReal.mul_lt_top (by simp)
        ((hsum_le Finset.univ).trans_lt (ENNReal.sum_lt_top.mpr fun p _ ↦ hpair_lt p))
    exact hlt.ne

/-- Ordered-sum equivalence for `totalEntropyProd` (eq. 359): on any `[Fintype S'] [LinearOrder S']`
satisfying `hp₀ : ∀ i, 0 ≤ p₀ i` and local detailed balance `hldb`, for `0 ≤ τ`,
`totalEntropyProd Q p₀ τ = ∫_0^τ dt ∑_{n < m} (K_{nm}(t) - K_{mn}(t)) ln(K_{nm}(t) / K_{mn}(t))`. -/
theorem totalEntropyProd_eq_integral_sum_lt {S' : Type*} [Fintype S'] [LinearOrder S']
    (Q : QMatrix S') {p₀ : S' → ℝ} (hp₀ : ∀ i, 0 ≤ p₀ i)
    (hldb : ∀ m n, m ≠ n → (0 < Q m n ↔ 0 < Q n m)) {τ : ℝ} (hτ : 0 ≤ τ) :
    totalEntropyProd Q p₀ τ =
      ∫ t in (0 : ℝ)..τ, ∑ p ∈ Finset.univ.filter (fun p : S' × S' ↦ p.1 < p.2),
        (probFlux Q p₀ t p.1 p.2 - probFlux Q p₀ t p.2 p.1) *
          Real.log (probFlux Q p₀ t p.1 p.2 / probFlux Q p₀ t p.2 p.1) := by
  classical
  rcases hτ.eq_or_lt with rfl | hτ_pos
  · have hvol : volume (Set.Icc (0 : ℝ) 0) = 0 := by simp
    rw [totalEntropyProd_def, totalEntropyProdENN_def, Measure.restrict_eq_zero.mpr hvol,
      lintegral_zero_measure, mul_zero]
    simp
  · let g : ℝ → ℝ := fun t ↦ ∑ p ∈ Finset.univ.filter (fun p : S' × S' ↦ p.1 ≠ p.2),
      (probFlux Q p₀ t p.1 p.2 - probFlux Q p₀ t p.2 p.1) *
        Real.log (probFlux Q p₀ t p.1 p.2 / probFlux Q p₀ t p.2 p.1)
    have hmem (p : S' × S') (hp : p ∈ Finset.univ.filter (fun p : S' × S' ↦ p.1 ≠ p.2)) :=
      pair_entropyProd_integrable_of_ldb Q hp₀ hldb hτ_pos p (Finset.mem_filter.mp hp).2
    have hg_int : IntegrableOn g (Set.Ioc 0 τ) := by
      have haux : ∀ (s : Finset (S' × S')),
          (∀ p ∈ s, IntegrableOn (fun t : ℝ ↦ (probFlux Q p₀ t p.1 p.2 -
            probFlux Q p₀ t p.2 p.1) * Real.log (probFlux Q p₀ t p.1 p.2 /
            probFlux Q p₀ t p.2 p.1)) (Set.Ioc 0 τ)) →
          IntegrableOn (fun t : ℝ ↦ ∑ p ∈ s, (probFlux Q p₀ t p.1 p.2 -
            probFlux Q p₀ t p.2 p.1) * Real.log (probFlux Q p₀ t p.1 p.2 /
            probFlux Q p₀ t p.2 p.1)) (Set.Ioc 0 τ) := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s has ih =>
          simp only [Finset.sum_insert has]
          exact (hs a (Finset.mem_insert_self a s)).add
            (ih fun p hp ↦ hs p (Finset.mem_insert_of_mem hp))
      exact haux _ fun p hp ↦ (hmem p hp).2.1
    have hg_nn : ∀ t ∈ Set.Ioc (0 : ℝ) τ, 0 ≤ g t := fun t ht ↦
      Finset.sum_nonneg fun p hp ↦ (hmem p hp).2.2 t ht
    have htsum_ae : ∀ t ∈ Set.Ioc (0 : ℝ) τ,
        (∑' p : S' × S', if p.1 ≠ p.2 then
          entropyProdIntegrand (probFlux Q p₀ t p.1 p.2) (probFlux Q p₀ t p.2 p.1) else 0) =
        ENNReal.ofReal (g t) := by
      intro t ht
      rw [tsum_fintype, ← Finset.sum_filter,
        Finset.sum_congr rfl fun p hp ↦ (hmem p hp).1 t ht,
        ← ENNReal.ofReal_sum_of_nonneg fun p hp ↦ (hmem p hp).2.2 t ht]
    rw [totalEntropyProd_def, totalEntropyProdENN_def,
      Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
      setLIntegral_congr_fun (g := fun t ↦ ENNReal.ofReal (g t)) measurableSet_Ioc
        fun t ht ↦ by convert htsum_ae t ht,
      ← ofReal_integral_eq_lintegral_ofReal hg_int
        (ae_restrict_of_forall_mem measurableSet_Ioc hg_nn),
      ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal
        (integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioc hg_nn)),
      ← intervalIntegral.integral_of_le hτ_pos.le]
    have heq_lt : ∀ t, g t = 2 * ∑ p ∈ Finset.univ.filter (fun p : S' × S' ↦ p.1 < p.2),
        (probFlux Q p₀ t p.1 p.2 - probFlux Q p₀ t p.2 p.1) *
          Real.log (probFlux Q p₀ t p.1 p.2 / probFlux Q p₀ t p.2 p.1) := by
      intro t
      dsimp [g]
      rw [sum_offDiag_eq_sum_lt_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [Prod.fst_swap, Prod.snd_swap]
      have hcomm : (probFlux Q p₀ t p.2 p.1 - probFlux Q p₀ t p.1 p.2) *
          Real.log (probFlux Q p₀ t p.2 p.1 / probFlux Q p₀ t p.1 p.2) =
          (probFlux Q p₀ t p.1 p.2 - probFlux Q p₀ t p.2 p.1) *
            Real.log (probFlux Q p₀ t p.1 p.2 / probFlux Q p₀ t p.2 p.1) := by
        rw [show probFlux Q p₀ t p.2 p.1 / probFlux Q p₀ t p.1 p.2 =
          (probFlux Q p₀ t p.1 p.2 / probFlux Q p₀ t p.2 p.1)⁻¹ from (inv_div _ _).symm,
          Real.log_inv]
        ring
      linarith
    simp_rw [heq_lt, intervalIntegral.integral_const_mul]
    ring

/-- **Finite-state LDB Unified Thermodynamic-Kinetic Inequality (eq. 385)**:
for any finite state space `S` (without `[LinearOrder S]`), any nonnegative `p₀` (allowing
`p₀ i = 0`), and microreversibility `hldb : ∀ m n, m ≠ n → (0 < Q m n ↔ 0 < Q n m)`,
`𝒜_τ g(√(Σ_τ^{ps} / (2 𝒜_τ))) ≤ Σ_τ`. -/
theorem unified_thermo_kinetic_ineq_of_ldb {S : Type*} [Finite S] (Q : QMatrix S)
    {p₀ : S → ℝ} (hp₀ : ∀ i, 0 ≤ p₀ i) (hldb : ∀ m n, m ≠ n → (0 < Q m n ↔ 0 < Q n m))
    {τ : ℝ} (hA : 0 < dynamicalActivity Q p₀ τ) :
    dynamicalActivity Q p₀ τ *
        binaryFDivReal klGen
          (Real.sqrt (pseudoEntropyProd Q p₀ τ / (2 * dynamicalActivity Q p₀ τ))) ≤
      totalEntropyProd Q p₀ τ :=
  unified_thermo_kinetic_ineq Q hp₀ Summable.of_finite hA
    (totalEntropyProdENN_ne_top_of_ldb Q hp₀ hldb τ)

/-- Concrete asymmetric 2-state Markov generator `Q = !![-1, 1; 2, -2]`. -/
def thermoWitnessGenerator : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 1; 2, -2]

/-- Uniform initial distribution `p₀ = (1 / 2, 1 / 2)` on `Fin 2`. -/
noncomputable def thermoWitnessInitProb : Fin 2 → ℝ := fun _ ↦ 1 / 2

private lemma thermoWitnessGenerator_isMarkovGenerator :
    thermoWitnessGenerator.IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [thermoWitnessGenerator] at hij ⊢
  · fin_cases i <;> simp [thermoWitnessGenerator, Fin.sum_univ_two]

private lemma pseudoEntropyProd_thermoWitness_pos :
    0 < pseudoEntropyProd (QMatrix.ofMarkovGenerator thermoWitnessGenerator
      thermoWitnessGenerator_isMarkovGenerator) thermoWitnessInitProb 1 := by
  let _ : MeasurableSpace (Fin 2) := ⊤
  have : DiscreteMeasurableSpace (Fin 2) := ⟨fun _ ↦ trivial⟩
  have hQ := thermoWitnessGenerator_isMarkovGenerator
  set QM := QMatrix.ofMarkovGenerator thermoWitnessGenerator hQ
  have hp₀ : ∀ i : Fin 2, 0 ≤ thermoWitnessInitProb i := fun _ ↦ by simp [thermoWitnessInitProb]
  rw [pseudoEntropyProd_eq_integral_sum_lt QM hp₀ zero_le_one]
  refine mul_pos zero_lt_two ?_
  have hfilt : Finset.univ.filter (fun p : Fin 2 × Fin 2 ↦ p.1 < p.2) = {(0, 1)} := by decide
  simp only [hfilt, Finset.sum_singleton]
  set φ : ℝ → ℝ := fun t ↦
    (probFlux QM thermoWitnessInitProb t 0 1 - probFlux QM thermoWitnessInitProb t 1 0) ^ 2 /
      jumpFreq QM thermoWitnessInitProb t 0 1
  have hden_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < jumpFreq QM thermoWitnessInitProb t 0 1 := by
    intro t ht
    have hp_pos (i : Fin 2) : 0 < ctmcStateProb QM thermoWitnessInitProb t i := by
      rw [ctmcStateProb_def, tsum_fintype]
      have hterm := mul_pos (by simp [thermoWitnessInitProb] : (0 : ℝ) < thermoWitnessInitProb i)
        ((Real.exp_pos (-QM.totalRate i * t.toNNReal)).trans_le
          (QM.transProb_diag_ge_exp t.toNNReal i))
      exact hterm.trans_le (Finset.single_le_sum
        (fun j _ ↦ mul_nonneg (hp₀ j) (QM.transProb_nonneg _ j i)) (Finset.mem_univ i))
    rw [jumpFreq_def, probFlux_def, probFlux_def]
    have hq1 : 0 < QM 1 0 := by simp [QM, thermoWitnessGenerator]
    have hq2 : 0 < QM 0 1 := by simp [QM, thermoWitnessGenerator]
    linarith [mul_pos (hp_pos 1) hq1, mul_pos (hp_pos 0) hq2]
  have hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) 1) :=
    ((((continuous_probFlux QM hp₀ Summable.of_finite 0 1).sub
      (continuous_probFlux QM hp₀ Summable.of_finite 1 0)).pow 2).continuousOn).div
      (continuous_jumpFreq QM hp₀ Summable.of_finite 0 1).continuousOn
      fun t ht ↦ (hden_pos t ht).ne'
  have hφ0 : 0 < φ 0 := by
    dsimp [φ]; rw [jumpFreq_def, probFlux_def, probFlux_def, ctmcStateProb_zero, ctmcStateProb_zero]
    norm_num [QM, thermoWitnessGenerator, thermoWitnessInitProb]
  exact intervalIntegral.integral_pos zero_lt_one hφ_cont
    (fun t ht ↦ div_nonneg (sq_nonneg _) (hden_pos t ⟨ht.1.le, ht.2⟩).le)
    ⟨0, ⟨le_rfl, zero_le_one⟩, hφ0⟩

/-- **Non-vacuity witness (`Fin 2`)**: the 2-state Markov jump process with
`Q = !![-1, 1; 2, -2]`, `p₀ = (1/2, 1/2)`, and `τ = 1` satisfies all hypotheses with strictly
positive dynamical activity, pseudo-entropy production, and total entropy production. -/
theorem exists_nonvacuous_thermo_kinetic_witness :
    ∃ (Q : QMatrix (Fin 2)) (p₀ : Fin 2 → ℝ),
      (∀ i, 0 ≤ p₀ i) ∧ ∑ i, p₀ i = 1 ∧ totalEntropyProdENN Q p₀ 1 ≠ ⊤ ∧
      0 < dynamicalActivity Q p₀ 1 ∧ 0 < pseudoEntropyProd Q p₀ 1 ∧
      0 < totalEntropyProd Q p₀ 1 := by
  have hQ := thermoWitnessGenerator_isMarkovGenerator
  set QM := QMatrix.ofMarkovGenerator thermoWitnessGenerator hQ
  have hp₀ : ∀ i : Fin 2, 0 ≤ thermoWitnessInitProb i := fun _ ↦ by simp [thermoWitnessInitProb]
  have hldb : ∀ m n : Fin 2, m ≠ n → (0 < QM m n ↔ 0 < QM n m) := fun m n hne ↦ by
    fin_cases m <;> fin_cases n <;> simp [QM, thermoWitnessGenerator] at hne ⊢
  have hA_fin := dynamicalActivityENN_ne_top_of_finite QM hp₀ 1
  have hA := dynamicalActivity_pos_of_pos_flux QM hp₀ Summable.of_finite hA_fin zero_lt_one
    ⟨0, 1, by decide, by simp [thermoWitnessInitProb], by simp [QM, thermoWitnessGenerator]⟩
  have h_ps := pseudoEntropyProd_thermoWitness_pos
  have hEnt_fin := totalEntropyProdENN_ne_top_of_ldb QM hp₀ hldb 1
  refine ⟨QM, thermoWitnessInitProb, hp₀, by simp [thermoWitnessInitProb], hEnt_fin, hA, h_ps, ?_⟩
  have hlt1 : Real.sqrt (pseudoEntropyProd QM thermoWitnessInitProb 1 /
      (2 * dynamicalActivity QM thermoWitnessInitProb 1)) < 1 := by
    rw [pseudoEntropyProd_eq_two_mul_dynamicalActivity_mul_toReal_triangularDisc
      QM hp₀ Summable.of_finite hA,
      show 2 * dynamicalActivity QM thermoWitnessInitProb 1 *
        (triangularDisc (forwardJumpMeasure QM thermoWitnessInitProb 1)
          (reverseJumpMeasure QM thermoWitnessInitProb 1)).toReal /
        (2 * dynamicalActivity QM thermoWitnessInitProb 1) =
        (triangularDisc (forwardJumpMeasure QM thermoWitnessInitProb 1)
          (reverseJumpMeasure QM thermoWitnessInitProb 1)).toReal by field_simp [hA.ne']]
    have := isProbabilityMeasure_forwardJumpMeasure QM hp₀ Summable.of_finite hA
    have := isProbabilityMeasure_reverseJumpMeasure QM hp₀ Summable.of_finite hA
    have htd_lt : (triangularDisc (forwardJumpMeasure QM thermoWitnessInitProb 1)
        (reverseJumpMeasure QM thermoWitnessInitProb 1)).toReal < 1 := by
      by_contra hge
      have htd_eq1 : (triangularDisc (forwardJumpMeasure QM thermoWitnessInitProb 1)
          (reverseJumpMeasure QM thermoWitnessInitProb 1)).toReal = 1 :=
        le_antisymm ((ENNReal.toReal_mono ENNReal.one_ne_top
          (triangularDisc_le_one _ _)).trans_eq ENNReal.toReal_one) (not_lt.mp hge)
      have heq1 : Real.sqrt (pseudoEntropyProd QM thermoWitnessInitProb 1 /
          (2 * dynamicalActivity QM thermoWitnessInitProb 1)) = 1 := by
        rw [pseudoEntropyProd_eq_two_mul_dynamicalActivity_mul_toReal_triangularDisc
          QM hp₀ Summable.of_finite hA,
          show 2 * dynamicalActivity QM thermoWitnessInitProb 1 *
            (triangularDisc (forwardJumpMeasure QM thermoWitnessInitProb 1)
              (reverseJumpMeasure QM thermoWitnessInitProb 1)).toReal /
            (2 * dynamicalActivity QM thermoWitnessInitProb 1) =
            (triangularDisc (forwardJumpMeasure QM thermoWitnessInitProb 1)
              (reverseJumpMeasure QM thermoWitnessInitProb 1)).toReal by field_simp [hA.ne'],
          htd_eq1, Real.sqrt_one]
      have hineq := ennreal_unified_thermo_kinetic_ineq QM hp₀ Summable.of_finite hA
      rw [heq1, binaryFDiv_klGen_one_eq_top, ENNReal.mul_top
        (ENNReal.toReal_pos_iff.mp (by simpa [dynamicalActivity_def] using hA)).1.ne',
        top_le_iff] at hineq
      exact hEnt_fin hineq
    exact (Real.sqrt_lt_sqrt ENNReal.toReal_nonneg htd_lt).trans_eq Real.sqrt_one
  have hr_pos : 0 < Real.sqrt (pseudoEntropyProd QM thermoWitnessInitProb 1 /
      (2 * dynamicalActivity QM thermoWitnessInitProb 1)) :=
    Real.sqrt_pos.mpr (div_pos h_ps (mul_pos zero_lt_two hA))
  have hg_pos : 0 < binaryFDivReal klGen (Real.sqrt
      (pseudoEntropyProd QM thermoWitnessInitProb 1 /
        (2 * dynamicalActivity QM thermoWitnessInitProb 1))) := by
    rw [← binaryFDivReal_zero klGen_one]
    exact (strictMonoOn_binaryFDivReal strictConvexOn_klGen differentiableOn_klGen)
      ⟨le_rfl, zero_lt_one⟩ ⟨hr_pos.le, hlt1⟩ hr_pos
  exact lt_of_lt_of_le (mul_pos hA hg_pos)
    (unified_thermo_kinetic_ineq QM hp₀ Summable.of_finite hA hEnt_fin)

/-- **Boundary-zero initial distribution witness**: on `Fin 2` with `Q = !![-1, 1; 2, -2]` and
degenerate initial distribution `p₀ = ![1, 0]` (`p₀ 1 = 0`), `totalEntropyProdENN Q p₀ 1 ≠ ⊤`,
`0 < dynamicalActivity Q p₀ 1`, and `unified_thermo_kinetic_ineq` holds. -/
theorem exists_boundary_zero_init_thermo_kinetic_witness :
    ∃ (Q : QMatrix (Fin 2)) (p₀ : Fin 2 → ℝ),
      (∀ i, 0 ≤ p₀ i) ∧ (∃ i, p₀ i = 0) ∧ ∑ i, p₀ i = 1 ∧
      totalEntropyProdENN Q p₀ 1 ≠ ⊤ ∧ 0 < dynamicalActivity Q p₀ 1 ∧
      dynamicalActivity Q p₀ 1 *
        binaryFDivReal klGen
          (Real.sqrt (pseudoEntropyProd Q p₀ 1 / (2 * dynamicalActivity Q p₀ 1))) ≤
        totalEntropyProd Q p₀ 1 := by
  have hQ := thermoWitnessGenerator_isMarkovGenerator
  set QM := QMatrix.ofMarkovGenerator thermoWitnessGenerator hQ
  let p₀ : Fin 2 → ℝ := ![1, 0]
  have hp₀ : ∀ i : Fin 2, 0 ≤ p₀ i := fun i ↦ by fin_cases i <;> simp [p₀]
  have hldb : ∀ m n : Fin 2, m ≠ n → (0 < QM m n ↔ 0 < QM n m) := fun m n hne ↦ by
    fin_cases m <;> fin_cases n <;> simp [QM, thermoWitnessGenerator] at hne ⊢
  have hA := dynamicalActivity_pos_of_pos_flux QM hp₀ Summable.of_finite
    (dynamicalActivityENN_ne_top_of_finite QM hp₀ 1) zero_lt_one
    ⟨0, 1, by decide, by simp [p₀], by simp [QM, thermoWitnessGenerator]⟩
  have hEnt_fin := totalEntropyProdENN_ne_top_of_ldb QM hp₀ hldb 1
  exact ⟨QM, p₀, hp₀, ⟨1, by simp [p₀]⟩, by simp [p₀, Fin.sum_univ_two], hEnt_fin, hA,
    unified_thermo_kinetic_ineq QM hp₀ Summable.of_finite hA hEnt_fin⟩

/-- **Countably infinite state-space witness (`ℕ`)**: the unit-rate pure-birth process on `ℕ`
(`ProbabilityTheory.pureBirthQMatrix (fun _ ↦ 1) _`) started from `δ₀` satisfies
`0 < dynamicalActivity Q p₀ 1`, `dynamicalActivityENN Q p₀ 1 ≠ ⊤`, and
`ennreal_unified_thermo_kinetic_ineq` without finiteness, ordering, strict positivity of `p₀`, or
microreversibility. -/
theorem exists_countable_infinite_thermo_kinetic_witness :
    ∃ (Q : QMatrix ℕ) (p₀ : ℕ → ℝ),
      (∀ i, 0 ≤ p₀ i) ∧ Summable p₀ ∧ ∑' i, p₀ i = 1 ∧
      0 < dynamicalActivity Q p₀ 1 ∧
      dynamicalActivityENN Q p₀ 1 *
        binaryFDiv klGen (Real.sqrt (pseudoEntropyProd Q p₀ 1 / (2 * dynamicalActivity Q p₀ 1))) ≤
        totalEntropyProdENN Q p₀ 1 := by
  let Q : QMatrix ℕ := pureBirthQMatrix (fun _ ↦ 1) (fun _ ↦ zero_le_one)
  let p₀ : ℕ → ℝ := fun n ↦ if n = 0 then 1 else 0
  have hp₀ : ∀ n, 0 ≤ p₀ n := fun n ↦ by dsimp [p₀]; split_ifs <;> norm_num
  have hp₀_sum : Summable p₀ := (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).summable
  have hA_fin : dynamicalActivityENN Q p₀ 1 ≠ ⊤ :=
    dynamicalActivityENN_ne_top_of_bounded Q hp₀ hp₀_sum (M := 1)
      (fun m ↦ by simp [Q, QMatrix.totalRate_apply]) 1
  have hA : 0 < dynamicalActivity Q p₀ 1 :=
    dynamicalActivity_pos_of_pos_flux Q hp₀ hp₀_sum hA_fin zero_lt_one
      ⟨0, 1, by omega, by simp [p₀], by simp [Q]⟩
  exact ⟨Q, p₀, hp₀, hp₀_sum, by simp [p₀], hA,
    ennreal_unified_thermo_kinetic_ineq Q hp₀ hp₀_sum hA⟩

end LDBAndWitnesses

end Papers.arxiv_2210_09571
