module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kohler, Adam Krzyżak, "Analysis of
   the Rate of Convergence of an Over-Parametrized Deep Neural Network Estimate Learned by
   Gradient Descent", arXiv:2210.01443, https://arxiv.org/abs/2210.01443, DOI:
   https://doi.org/10.1109/tit.2025.3541181. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01443.ConcentrationTools
public import Papers.arxiv_2210_01443.EstimatorMeasurability

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Shared Convergence Helpers for Over-Parametrized Parallel and Interaction DNNs

Asymptotic growth bounds, compact-support hypercube containment, normalized offset-risk
rescaling identities, and Step 1–2 truncation error bounds under standard Lean axioms for
Kohler and Krzyżak (`arXiv:2210.01443`, `main.tex`).

## Main declarations

* `eventually_log_pow_le_rpow`, `eventually_rpow_mul_exp_neg_sq_log_le_inv`,
  `eventually_rpow_mul_exp_neg_rpow_le_inv`,
  `exists_boxBound_of_isBounded_support`, `ae_fst_mem_support_pi`
* `offsetPopExcessRisk_div_eq`, `offsetEmpExcessRisk_div_eq`,
  `integral_truncBeta_sub_error_le_div_n`, `step1_pop_trunc_error_le`,
  `step2_emp_trunc_error_le`

## Source correspondence

* `main.tex` (`arXiv:2210.01443`), `\label{se4sub2}`
  (lines 1268–1530) and `\label{se3sub3}` (lines 794–919).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2210_01443

open Filter MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped BigOperators ENNReal NNReal

/-! ### 1. Asymptotic Growth and Compact-Support Containment Helpers -/

section AsymptoticsAndSupport

/-- For any `k : ℕ` and `0 < δ`, `(Real.log n) ^ k ≤ (n : ℝ) ^ δ` for all sufficiently large
`n : ℕ`. -/
theorem eventually_log_pow_le_rpow (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Real.log n ^ k ≤ (n : ℝ) ^ δ := by
  by_cases hk : k = 0
  · subst hk
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [pow_zero]
    exact Real.one_le_rpow (Nat.one_le_cast.mpr hn) hδ.le
  · have hδk : 0 < δ / (k : ℝ) := div_pos hδ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk))
    have h_o := (isLittleO_log_rpow_atTop hδk).bound zero_lt_one
    have hnat : ∀ᶠ n : ℕ in atTop, ‖Real.log n‖ ≤ 1 * ‖(n : ℝ) ^ (δ / (k : ℝ))‖ :=
      (tendsto_natCast_atTop_atTop : Tendsto ((↑) : ℕ → ℝ) atTop atTop).eventually h_o
    filter_upwards [hnat, eventually_ge_atTop 2] with n hn_le hn2
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hlog0 : 0 ≤ Real.log n := Real.log_nonneg hn1
    have h1 : Real.log n ≤ (n : ℝ) ^ (δ / (k : ℝ)) := by
      have hnrpow : 0 ≤ (n : ℝ) ^ (δ / (k : ℝ)) := by positivity
      simpa [Real.norm_eq_abs, abs_of_nonneg hlog0, abs_of_nonneg hnrpow] using hn_le
    calc Real.log n ^ k
        ≤ ((n : ℝ) ^ (δ / (k : ℝ))) ^ k := pow_le_pow_left₀ hlog0 h1 k
      _ = (n : ℝ) ^ δ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 1
          have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
          field_simp [hk_ne]

/-- For any `a, b : ℝ` with `0 < b`, `(n : ℝ) ^ a * exp (-b * (Real.log n) ^ 2) ≤ 1 / (n : ℝ)`
for all sufficiently large `n : ℕ`. -/
theorem eventually_rpow_mul_exp_neg_sq_log_le_inv (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ a * Real.exp (-b * Real.log n ^ 2) ≤ 1 / (n : ℝ) := by
  have hlim : Tendsto ((↑) : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : ∀ᶠ n : ℕ in atTop, (max a 0 + 1) / b ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp hlim).eventually_ge_atTop _
  filter_upwards [hlog, eventually_ge_atTop 2] with n hn_log hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
  have hbn : max a 0 + 1 ≤ b * Real.log n := (div_le_iff₀' hb).mp hn_log
  have hsq : (a + 1) * Real.log n ≤ b * Real.log n ^ 2 := by
    have ha : a + 1 ≤ max a 0 + 1 := by linarith [le_max_left a 0]
    nlinarith [mul_le_mul_of_nonneg_right (ha.trans hbn) hlog_nn]
  have hexp : Real.exp (-b * Real.log n ^ 2) ≤ (n : ℝ) ^ (-(a + 1)) := by
    rw [show -b * Real.log n ^ 2 = -(b * Real.log n ^ 2) by ring]
    refine (Real.exp_le_exp.mpr (neg_le_neg hsq)).trans_eq ?_
    rw [Real.rpow_def_of_pos hn_pos, mul_comm, mul_neg]
  calc (n : ℝ) ^ a * Real.exp (-b * Real.log n ^ 2)
      ≤ (n : ℝ) ^ a * (n : ℝ) ^ (-(a + 1)) :=
        mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hn_pos.le _)
    _ = (n : ℝ) ^ (a + -(a + 1)) := (Real.rpow_add hn_pos _ _).symm
    _ = (n : ℝ) ^ (-1 : ℝ) := by congr 1; ring
    _ = 1 / (n : ℝ) := by rw [Real.rpow_neg_one, one_div]

/-- For any `a, b, c : ℝ` with `0 < b` and `0 < c`,
`(n : ℝ) ^ a * exp (-b * (n : ℝ) ^ c) ≤ 1 / (n : ℝ)` for all sufficiently large `n : ℕ`. -/
theorem eventually_rpow_mul_exp_neg_rpow_le_inv (a : ℝ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ a * Real.exp (-b * (n : ℝ) ^ c) ≤ 1 / (n : ℝ) := by
  let m : ℕ := Nat.ceil ((max a 0 + 1) / c)
  have hm_ge : (max a 0 + 1) / c ≤ (m : ℝ) := Nat.le_ceil _
  have hmc : a + 1 ≤ (m : ℝ) * c := by
    have h1 : max a 0 + 1 ≤ (m : ℝ) * c := (div_le_iff₀ hc).mp hm_ge
    linarith [le_max_left a 0]
  have h_o := (Real.isLittleO_pow_exp_atTop (n := m)).bound (by positivity : (0 : ℝ) < b ^ m)
  have ht : ∀ᶠ n : ℕ in atTop,
      ‖(b * (n : ℝ) ^ c) ^ m‖ ≤ b ^ m * ‖Real.exp (b * (n : ℝ) ^ c)‖ :=
    ((tendsto_rpow_atTop hc).comp
      (tendsto_natCast_atTop_atTop : Tendsto ((↑) : ℕ → ℝ) atTop atTop)
      |>.const_mul_atTop hb).eventually h_o
  filter_upwards [ht, eventually_ge_atTop 2] with n hn_bd hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hbm_pos : 0 < b ^ m := pow_pos hb m
  have hle_exp : ((n : ℝ) ^ c) ^ m ≤ Real.exp (b * (n : ℝ) ^ c) := by
    have hnorm : b ^ m * ((n : ℝ) ^ c) ^ m ≤ b ^ m * Real.exp (b * (n : ℝ) ^ c) := by
      simpa [mul_pow, Real.norm_eq_abs, abs_of_nonneg hb.le,
        abs_of_nonneg (Real.rpow_nonneg hn_pos.le _),
        abs_of_nonneg (Real.exp_pos _).le] using hn_bd
    exact le_of_mul_le_mul_left hnorm hbm_pos
  have ha1_le : (n : ℝ) ^ (a + 1) ≤ Real.exp (b * (n : ℝ) ^ c) := by
    have h1 : (n : ℝ) ^ (a + 1) ≤ (n : ℝ) ^ ((m : ℝ) * c) :=
      Real.rpow_le_rpow_of_exponent_le hn1 hmc
    have h2 : (n : ℝ) ^ ((m : ℝ) * c) = ((n : ℝ) ^ c) ^ m := by
      rw [mul_comm, Real.rpow_mul hn_pos.le, Real.rpow_natCast]
    exact h1.trans (h2 ▸ hle_exp)
  have hexp_inv : Real.exp (-b * (n : ℝ) ^ c) ≤ (n : ℝ) ^ (-(a + 1)) := by
    rw [show -b * (n : ℝ) ^ c = -(b * (n : ℝ) ^ c) by ring, Real.exp_neg,
      Real.rpow_neg hn_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos _) ha1_le
  calc (n : ℝ) ^ a * Real.exp (-b * (n : ℝ) ^ c)
      ≤ (n : ℝ) ^ a * (n : ℝ) ^ (-(a + 1)) :=
        mul_le_mul_of_nonneg_left hexp_inv (Real.rpow_nonneg hn_pos.le _)
    _ = (n : ℝ) ^ (-1 : ℝ) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
    _ = 1 / (n : ℝ) := by rw [Real.rpow_neg_one, one_div]

/-- A bounded support `μ.support` in `EuclideanSpace ℝ (Fin d)` is contained in a symmetric
hypercube `[-α_X, α_X]^d` with `1 ≤ α_X`. -/
theorem exists_boxBound_of_isBounded_support {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hsupp : Bornology.IsBounded μ.support) :
    ∃ α_X ≥ (1 : ℝ), ∀ x ∈ μ.support, ∀ j : Fin d, |x j| ≤ α_X := by
  obtain ⟨R, hR⟩ := hsupp.subset_ball (0 : EuclideanSpace ℝ (Fin d))
  refine ⟨max 1 R, le_max_left 1 R, fun x hx j ↦ ?_⟩
  have hx_norm : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hR hx
  exact (PiLp.norm_apply_le x j).trans (by
    simpa [Real.norm_eq_abs] using hx_norm.le.trans (le_max_right 1 R))

/-- Under the i.i.d. product measure `P^n`, every sample input `(z i).1` belongs to
`(P.map Prod.fst).support` almost surely. -/
theorem ae_fst_mem_support_pi {d n : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure P] :
    ∀ᵐ z ∂(Measure.pi fun _ : Fin n ↦ P),
      ∀ i : Fin n, (z i).1 ∈ (P.map (Prod.fst : EuclideanSpace ℝ (Fin d) × ℝ → _)).support := by
  have hsupp_P : ∀ᵐ w ∂P, w.1 ∈ (P.map Prod.fst).support :=
    ae_of_ae_map measurable_fst.aemeasurable Measure.support_mem_ae
  rw [eventually_all]
  intro i
  exact (measurePreserving_eval (fun _ : Fin n ↦ P) i).quasiMeasurePreserving.ae hsupp_P

end AsymptoticsAndSupport

/-! ### 2. Normalized Offset-Risk Rescaling and Step 1–2 Truncation Error Bounds -/

section TruncationAndRescaling

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (g : ι → α → ℝ) (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, g i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hga := hg a (Finset.mem_insert_self a s)
    have hgs := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact hga.add hgs

/-- Rescaling identity between `∫ (g x - truncRegFn P β x)^2 ∂P_X` and normalized
`offsetPopExcessRisk` on `XBox d α_X`. -/
theorem offsetPopExcessRisk_div_eq {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure P]
    {α_X β : ℝ} (hα : 0 ≤ α_X) (hβ : 0 < β)
    (hsupp : ∀ᵐ z ∂P, ∀ j : Fin d, |z.1 j| ≤ α_X)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_meas : Measurable g) (hg_bdd : ∀ x, |g x| ≤ β) :
    let gmap : EuclideanSpace ℝ (Fin d) × ℝ → XBox d α_X × ℝ :=
      fun z ↦ (toXBox hα z.1, truncBeta β z.2 / β)
    let P_div := P.map gmap
    let m_div : XBox d α_X → ℝ := fun u ↦ truncRegFn P β u.1 / β
    β ^ 2 * offsetPopExcessRisk P_div m_div (fun u ↦ g u.1 / β) =
      ∫ x : EuclideanSpace ℝ (Fin d), (g x - truncRegFn P β x) ^ 2 ∂(P.map Prod.fst) := by
  intro gmap P_div m_div
  have hm_map : Measurable gmap :=
    (measurable_toXBox hα).comp measurable_fst |>.prodMk
      (((measurable_truncBeta β).comp measurable_snd).div_const β)
  have hPdiv_prob : IsProbabilityMeasure P_div :=
    (Measure.isProbabilityMeasure_map_iff hm_map.aemeasurable).mpr inferInstance
  have hm_div_meas : Measurable m_div :=
    ((measurable_truncRegFn P β).comp measurable_subtype_coe).div_const β
  have hm_div_bdd : ∀ u : XBox d α_X, |m_div u| ≤ 1 := fun u ↦ by
    dsimp [m_div]; rw [abs_div, abs_of_pos hβ]
    exact (div_le_one hβ).mpr (abs_truncRegFn_le P hβ.le u.1)
  have hg_div_meas : Measurable (fun u : XBox d α_X ↦ g u.1 / β) :=
    (hg_meas.comp measurable_subtype_coe).div_const β
  have hg_div_bdd : ∀ u : XBox d α_X, |g u.1 / β| ≤ 1 := fun u ↦ by
    rw [abs_div, abs_of_pos hβ]; exact (div_le_one hβ).mpr (hg_bdd u.1)
  have hY_div : ∀ᵐ w ∂P_div, |w.2| ≤ 1 := by
    refine (ae_map_iff hm_map.aemeasurable
      (isClosed_le (continuous_abs.comp continuous_snd) continuous_const).measurableSet).mpr
      (ae_of_all P fun z ↦ ?_)
    change |truncBeta β z.2 / β| ≤ 1
    rw [abs_div, abs_of_pos hβ]; exact (div_le_one hβ).mpr (abs_truncBeta_le hβ.le z.2)
  have horth_div : ∀ h : XBox d α_X → ℝ, Measurable h → (∃ C : ℝ, ∀ u, |h u| ≤ C) →
      ∫ w : XBox d α_X × ℝ, (w.2 - m_div w.1) * h w.1 ∂P_div = 0 := by
    intro h hh ⟨C, hC⟩
    have hm_int : StronglyMeasurable (fun w : XBox d α_X × ℝ ↦ (w.2 - m_div w.1) * h w.1) :=
      ((measurable_snd.sub (hm_div_meas.comp measurable_fst)).mul
        (hh.comp measurable_fst)).stronglyMeasurable
    rw [integral_map hm_map.aemeasurable hm_int.aestronglyMeasurable]
    let h' : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ h (toXBox hα x) / β
    have hh'_meas : Measurable h' := (hh.comp (measurable_toXBox hα)).div_const β
    have hh'_bdd : ∃ C' : ℝ, ∀ x, |h' x| ≤ C' := ⟨C / β, fun x ↦ by
      rw [abs_div, abs_of_pos hβ]; exact div_le_div_of_nonneg_right (hC _) hβ.le⟩
    have hae : (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
          (truncBeta β z.2 / β - m_div (toXBox hα z.1)) * h (toXBox hα z.1)) =ᵐ[P]
        fun z ↦ (truncBeta β z.2 - truncRegFn P β z.1) * h' z.1 := by
      filter_upwards [hsupp] with z hz
      dsimp [m_div, h']
      rw [coe_toXBox_of_mem hα hz]
      ring
    rw [integral_congr_ae hae]
    exact integral_truncBeta_sub_truncRegFn_mul_eq_zero P hβ.le h' hh'_meas hh'_bdd
  rw [offsetPopExcessRisk_eq_integral_sq P_div hY_div hm_div_meas hm_div_bdd horth_div hg_div_meas
    hg_div_bdd]
  have hint_sq :
      StronglyMeasurable (fun w : XBox d α_X × ℝ ↦ (g w.1.1 / β - m_div w.1) ^ 2) :=
    (((hg_div_meas.comp measurable_fst).sub
      (hm_div_meas.comp measurable_fst)).pow_const 2).stronglyMeasurable
  rw [integral_map hm_map.aemeasurable hint_sq.aestronglyMeasurable]
  have hae_P : (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
        (g (toXBox hα z.1).1 / β - m_div (toXBox hα z.1)) ^ 2) =ᵐ[P]
      fun z ↦ β ^ (-2 : ℝ) * (g z.1 - truncRegFn P β z.1) ^ 2 := by
    filter_upwards [hsupp] with z hz
    dsimp [m_div]
    rw [coe_toXBox_of_mem hα hz,
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hβ.le, Real.rpow_natCast]
    field_simp [hβ.ne']
  rw [integral_congr_ae hae_P, integral_const_mul, ← mul_assoc,
    show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hβ.le, Real.rpow_natCast,
    mul_inv_cancel₀ (pow_ne_zero 2 hβ.ne'), one_mul]
  have hf_meas :
      StronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ (g x - truncRegFn P β x) ^ 2) :=
    ((hg_meas.sub (measurable_truncRegFn P β)).pow_const 2).stronglyMeasurable
  exact (integral_map (measurable_fst (β := ℝ)).aemeasurable hf_meas.aestronglyMeasurable).symm

/-- Rescaling identity between sample-space `offsetEmpExcessRisk` on `(z_i.1, T_β z_i.2)` and
normalized `offsetEmpExcessRisk` on `XBox d α_X`. -/
theorem offsetEmpExcessRisk_div_eq {d n : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) {α_X β : ℝ} (hα : 0 ≤ α_X) (hβ : 0 < β)
    (z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) (hz : ∀ i : Fin n, ∀ j : Fin d, |(z i).1 j| ≤ α_X)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    let z_div : Fin n → XBox d α_X × ℝ := fun i ↦ (toXBox hα (z i).1, truncBeta β (z i).2 / β)
    let m_div : XBox d α_X → ℝ := fun u ↦ truncRegFn P β u.1 / β
    β ^ 2 * offsetEmpExcessRisk z_div m_div (fun u ↦ g u.1 / β) =
      offsetEmpExcessRisk (fun i ↦ ((z i).1, truncBeta β (z i).2)) (truncRegFn P β) g := by
  intro z_div m_div
  rw [offsetEmpExcessRisk_eq_inv_mul_sum, offsetEmpExcessRisk_eq_inv_mul_sum]
  simp_rw [offsetExcessLoss_apply, z_div, m_div]
  rw [mul_left_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coe_toXBox_of_mem hα (hz i)]
  field_simp [hβ.ne']

/-- Exponential-square decay of `4 * β_n * ∫ |m(X) - m_{β_n}(X)| dP ≤ 1 / n` for
`β_n = c4 * log n`. -/
theorem integral_truncBeta_sub_error_le_div_n {α : Type*} [MeasurableSpace α]
    (P : Measure (α × ℝ)) [IsProbabilityMeasure P] {c4 c5 : ℝ} (hc4 : 0 < c4) (hc5 : 0 < c5)
    (hexp : Integrable (fun z : α × ℝ ↦ Real.exp (c5 * z.2 ^ 2)) P)
    {m : α → ℝ} (hm_meas : Measurable m) (hm_bdd : ∃ M_m : ℝ, ∀ x, |m x| ≤ M_m)
    (hcond : (fun z : α × ℝ ↦ m z.1) =ᵐ[P]
      P[Prod.snd | MeasurableSpace.comap Prod.fst inferInstance]) :
    ∀ᶠ n : ℕ in atTop,
      4 * (c4 * Real.log n) * ∫ z : α × ℝ, |m z.1 - truncRegFn P (c4 * Real.log n) z.1| ∂P ≤
        1 / (n : ℝ) := by
  let Mexp : ℝ := ∫ z : α × ℝ, Real.exp (c5 * z.2 ^ 2) ∂P
  have hMexp_nn : 0 ≤ Mexp := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  let C_pre : ℝ := 4 * c4 * (2 + 4 / c5) * Mexp
  have hC_nn : 0 ≤ C_pre := by positivity
  let b : ℝ := c5 * c4 ^ 2 / 2
  have hb : 0 < b := by positivity
  have h_asymp : ∀ᶠ n : ℕ in atTop,
      C_pre * Real.log n * Real.exp (-b * Real.log n ^ 2) ≤ 1 / (n : ℝ) := by
    have hlog := eventually_log_pow_le_rpow 1 zero_lt_one
    have hpow2 := eventually_rpow_mul_exp_neg_sq_log_le_inv 2 hb
    have hC_n : ∀ᶠ n : ℕ in atTop, C_pre ≤ (n : ℝ) :=
      (tendsto_natCast_atTop_atTop : Tendsto ((↑) : ℕ → ℝ) atTop atTop).eventually_ge_atTop C_pre
    filter_upwards [hlog, hC_n, hpow2, eventually_ge_atTop 2] with n hn_log hnC hbd hn2
    have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
    have hn_le1 : C_pre * Real.log n ≤ (n : ℝ) ^ (2 : ℝ) := by
      have h1 : Real.log n ≤ (n : ℝ) := by simpa using hn_log
      calc C_pre * Real.log n ≤ (n : ℝ) * (n : ℝ) :=
            mul_le_mul hnC h1 hlog_nn (by positivity)
        _ = (n : ℝ) ^ (2 : ℕ) := (sq (n : ℝ)).symm
        _ = (n : ℝ) ^ (2 : ℝ) := by norm_cast
    calc C_pre * Real.log n * Real.exp (-b * Real.log n ^ 2)
        ≤ (n : ℝ) ^ (2 : ℝ) * Real.exp (-b * Real.log n ^ 2) :=
          mul_le_mul_of_nonneg_right hn_le1 (Real.exp_pos _).le
      _ ≤ 1 / (n : ℝ) := hbd
  filter_upwards [h_asymp, eventually_ge_atTop 2] with n hbd hn2
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
  have hβ_nn : 0 ≤ c4 * Real.log n := mul_nonneg hc4.le hlog_nn
  have h1 := integral_abs_sub_truncRegFn_le P hc5 hβ_nn hexp hm_meas hm_bdd hcond
  have h2 := integral_abs_truncBeta_sub_le_of_exp_sq P hc5 hβ_nn hexp
  have hmul := mul_le_mul_of_nonneg_left (h1.trans h2) (by linarith : 0 ≤ 4 * (c4 * Real.log n))
  refine hmul.trans (le_trans (le_of_eq ?_) hbd)
  dsimp [C_pre, Mexp, b]
  rw [show -c5 * (c4 * Real.log n) ^ 2 / 2 = -(c5 * c4 ^ 2 / 2) * Real.log n ^ 2 by ring]
  ring

/-- Deterministic Step 1 bound: for any measurable `g` with `|g| ≤ β`,
`|∫ (g - m)^2 dP_X - β^2 * offsetPopExcessRisk P_div m_div (g / β)| ≤
4 * β * ∫ |m - m_β| dP`. -/
theorem step1_pop_trunc_error_le {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure P]
    {α_X β : ℝ} (hα : 0 ≤ α_X) (hβ : 0 < β)
    (hsupp : ∀ᵐ z ∂P, ∀ j : Fin d, |z.1 j| ≤ α_X)
    {m g : EuclideanSpace ℝ (Fin d) → ℝ} (hm_meas : Measurable m) (hm_bdd : ∀ x, |m x| ≤ β)
    (hg_meas : Measurable g) (hg_bdd : ∀ x, |g x| ≤ β) :
    let gmap : EuclideanSpace ℝ (Fin d) × ℝ → XBox d α_X × ℝ :=
      fun z ↦ (toXBox hα z.1, truncBeta β z.2 / β)
    |∫ x : EuclideanSpace ℝ (Fin d), (g x - m x) ^ 2 ∂(P.map Prod.fst) -
        β ^ 2 * offsetPopExcessRisk (P.map gmap) (fun u ↦ truncRegFn P β u.1 / β)
          (fun u ↦ g u.1 / β)| ≤
      4 * β * ∫ z : EuclideanSpace ℝ (Fin d) × ℝ, |m z.1 - truncRegFn P β z.1| ∂P := by
  intro gmap
  rw [offsetPopExcessRisk_div_eq P hα hβ hsupp hg_meas hg_bdd]
  exact abs_l2_error_sub_trunc_le P hβ.le hm_meas hm_bdd hg_meas hg_bdd

/-- Expectation Step 2 bound on any event `A ⊆ {z | ∀ i, |(z i).2| ≤ β}` for any sample-dependent
predictor `g z`:
`E[1_A * |2 * R̂_{z_trunc, m_β}(g z) - 2 * R̂_{z, m}(g z)|] ≤ 8 * β * ∫ |m - m_β| dP`. -/
theorem step2_emp_trunc_error_le {α : Type*} [MeasurableSpace α]
    (P : Measure (α × ℝ)) [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ : 0 ≤ β)
    {m : α → ℝ} (hm_meas : Measurable m) (hm_bdd : ∀ x, |m x| ≤ β)
    {A : Set (Fin n → α × ℝ)} (hA : ∀ z ∈ A, ∀ i : Fin n, |(z i).2| ≤ β)
    (g : (Fin n → α × ℝ) → α → ℝ)
    (hg_int : Integrable (fun z ↦ A.indicator (fun z ↦
      |2 * offsetEmpExcessRisk (fun i ↦ ((z i).1, truncBeta β (z i).2))
          (truncRegFn P β) (g z) -
        2 * offsetEmpExcessRisk z m (g z)|) z) (Measure.pi fun _ : Fin n ↦ P)) :
    ∫ z : Fin n → α × ℝ, A.indicator (fun z ↦
        |2 * offsetEmpExcessRisk (fun i ↦ ((z i).1, truncBeta β (z i).2))
            (truncRegFn P β) (g z) -
          2 * offsetEmpExcessRisk z m (g z)|) z ∂(Measure.pi fun _ : Fin n ↦ P) ≤
      8 * β * ∫ z : α × ℝ, |m z.1 - truncRegFn P β z.1| ∂P := by
  let μn := Measure.pi fun _ : Fin n ↦ P
  let F : (Fin n → α × ℝ) → ℝ := fun z ↦
    8 * β * ((n : ℝ)⁻¹ * ∑ i : Fin n, |m (z i).1 - truncRegFn P β (z i).1|)
  have hF_term (i : Fin n) :
      Integrable (fun z : Fin n → α × ℝ ↦ |m (z i).1 - truncRegFn P β (z i).1|) μn := by
    have hf : Integrable (fun w : α × ℝ ↦ |m w.1 - truncRegFn P β w.1|) P :=
      Integrable.of_bound (continuous_abs.measurable.comp
        ((hm_meas.sub (measurable_truncRegFn P β)).comp measurable_fst)).aestronglyMeasurable
        (2 * β) (ae_of_all P fun w ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          exact ((abs_sub _ _).trans
            (add_le_add (hm_bdd w.1) (abs_truncRegFn_le P hβ w.1))).trans_eq (two_mul β).symm)
    exact (measurePreserving_eval (fun _ : Fin n ↦ P) i).integrable_comp_of_integrable hf
  have hF_int : Integrable F μn :=
    ((integrable_finset_sum_real μn Finset.univ _ fun i _ ↦ hF_term i).const_mul
      (n : ℝ)⁻¹).const_mul (8 * β)
  have hpt : ∀ z : Fin n → α × ℝ, A.indicator (fun z ↦
      |2 * offsetEmpExcessRisk (fun i ↦ ((z i).1, truncBeta β (z i).2))
          (truncRegFn P β) (g z) -
        2 * offsetEmpExcessRisk z m (g z)|) z ≤ F z := fun z ↦ by
    by_cases hzA : z ∈ A
    · rw [Set.indicator_of_mem hzA, ← mul_sub, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      have hn0 : n ≠ 0 := by omega
      have hdiff := abs_emp_trunc_diff_le P hβ z (hA z hzA) hm_bdd (g z)
      simp only [hn0, ↓reduceIte] at hdiff
      dsimp [F]; linarith
    · rw [Set.indicator_of_notMem hzA]
      dsimp [F]
      exact mul_nonneg (mul_nonneg (by norm_num) hβ)
        (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  calc ∫ z, A.indicator _ z ∂μn
      ≤ ∫ z, F z ∂μn := integral_mono hg_int hF_int hpt
    _ = 8 * β * ∫ z, (n : ℝ)⁻¹ * ∑ i : Fin n, |m (z i).1 - truncRegFn P β (z i).1| ∂μn := by
        dsimp [F]; rw [integral_const_mul]
    _ = 8 * β * ∫ z : α × ℝ, |m z.1 - truncRegFn P β z.1| ∂P := by
        rw [integral_emp_abs_sub_truncRegFn P hβ hm_meas hm_bdd hn]

end TruncationAndRescaling

end Papers.arxiv_2210_01443

end
