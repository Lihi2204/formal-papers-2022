module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomohiro Nishiyama, "On Relations Between
   Tight Bounds for Symmetric $f$-Divergences and Binary Divergences", arXiv:2210.09571 (v1),
   https://arxiv.org/abs/2210.09571. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09571.MainTheorems

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Inequalities for the Triangular Discrimination (Section 4.1)

Formalizes Section 4.1 (`Inequalities for the triangular discrimination`, lines 301–347) of
Tomohiro Nishiyama, *On Relations Between Tight Bounds for Symmetric $f$-Divergences and Binary
Divergences* (`arXiv:2210.09571v1`):

* **Squared Hellinger distance & Bhattacharyya coefficient (`\label{ex_1}`, eqs. 305–314)**:
  - `hellingerGen`, `strictConvexOn_hellingerGen`, `binaryFDivReal_hellingerGen`,
    `binaryFDiv_hellingerGen`, `monotoneOn_deriv_binaryFDivReal_hellingerGen_div`: properties of
    the Hellinger generator `f(t) = (1 / 2) * (√t - 1)^2` and binary Hellinger distance
    `g(t) = 1 - √(1 - t^2)`.
  - `ehellingerSq_ge_one_sub_sqrt_triangularDisc`, `div_one_add_sqrt_one_sub_eq`,
    `half_hellingerSq_ge_one_sub_sqrt_triangularDisc`: sharp lower bound
    `H^2(P, Q) ≥ 1 - √(1 - Δ(P, Q)) = Δ(P, Q) / (1 + √(1 - Δ(P, Q)))` (eq. 308).
  - `half_le_one_sub_sqrt_one_sub`, `half_triangularDisc_le_ehellingerSq`: tightness
    comparison with Le Cam's bound `H^2(P, Q) ≥ (1 / 2) Δ(P, Q)` (eq. 310).
  - `triangularDisc_add_hellingerAffinity_sq_le_one`: Bhattacharyya coefficient inequality
    `Δ(P, Q) + Z(P, Q)^2 ≤ 1` (eq. 312).
* **Jensen–Shannon divergence in arbitrary base `b > 1` (`\label{ex_2}`, eqs. 317–323)**:
  - `jsGenBase`, `binaryEntropyBase`, `strictConvexOn_jsGenBase`, `symmFDiv_jsGenBase`,
    `binaryFDivReal_jsGenBase`, `binaryFDiv_jsGenBase`,
    `monotoneOn_deriv_binaryFDivReal_jsGenBase_div`: properties of the base-`b` Jensen–Shannon
    generator and binary divergence `g(t) = log_b 2 - H_b((1 - t) / 2)`.
  - `jensenShannonDivBase_ge_binaryFDiv_sqrt_triangularDisc`,
    `jensenShannonDivBase_toReal_ge_sub_binaryEntropyBase`: sharp lower bound
    `JS_b(P, Q) ≥ g(√Δ(P, Q)) = log_b 2 - H_b((1 - √Δ(P, Q)) / 2)` (eq. 320).
  - `topsoe_bound_le_binaryFDiv_jsGenBase_sqrt`, `topsoe_bound_le_jensenShannonDivBase`:
    tightness comparison with Topsøe's bound `JS_b(P, Q) ≥ (log_b e / 2) Δ(P, Q)` (eq. 322).
* **Moment-constrained triangular discrimination bound & attainment (eqs. 327–346)**:
  - `triangularDisc_ge_momentParamS_sq`, `sInf_triangularDisc_momentConstraintSet_ge`:
    lower bound `Δ(P, Q) ≥ s^2` on `𝒫[m_P, σ_P; m_Q, σ_Q]` (eq. 327).
  - `triangularDisc_twoPoint_eq_momentParamS_sq`: Sedrakyan equality derivation showing any
    two-point measure pair in `𝒫[m_P, σ_P; m_Q, σ_Q]` supported on `{x₁ + mid, x₂ + mid}` with
    `x₁ ≠ x₂`, `x₁ ≠ 0`, `x₂ ≠ 0` attains `Δ(P, Q) = s^2` (eqs. 333–345).
  - `exists_twoPoint_triangularDisc_eq_momentParamS_sq`,
    `sInf_triangularDisc_momentConstraintSet_eq`,
    `not_exists_triangularDisc_eq_momentParamS_sq_of_eq_mean_ne_var`: explicit Nishiyama (2020)
    two-point construction for `m_P ≠ m_Q`, exact infimum `min Δ(P, Q) = s^2` when
    `m_P ≠ m_Q ∨ σ_P = σ_Q`, and non-attainment when `m_P = m_Q` with `σ_P^2 ≠ σ_Q^2`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2210_09571

/-! ### Part 1: Squared Hellinger distance and Bhattacharyya coefficient -/

section HellingerApplication

/-- Generator `f(t) := (1 / 2) * (√t - 1)^2` for the squared Hellinger distance
(Section 2, eq. 111 and Section 4.1, eq. 305). -/
noncomputable def hellingerGen (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Real.sqrt t - 1) ^ 2

/-- Definitional unfolding of `hellingerGen`. -/
theorem hellingerGen_def (t : ℝ) :
    hellingerGen t = (1 / 2 : ℝ) * (Real.sqrt t - 1) ^ 2 := by rfl

/-- `hellingerGen 1 = 0`. -/
@[simp]
theorem hellingerGen_one : hellingerGen 1 = 0 := by
  simp [hellingerGen_def]

private lemma hasDerivAt_hellingerGen {t : ℝ} (ht : 0 < t) :
    HasDerivAt hellingerGen ((1 / 2 : ℝ) * (1 - (Real.sqrt t)⁻¹)) t := by
  have hs : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := Real.hasDerivAt_sqrt ht.ne'
  have hsub : HasDerivAt (fun x : ℝ ↦ Real.sqrt x - 1) (1 / (2 * Real.sqrt t)) t :=
    hs.sub_const 1
  have hpow : HasDerivAt (fun x : ℝ ↦ (Real.sqrt x - 1) ^ 2)
      (2 * (Real.sqrt t - 1) ^ 1 * (1 / (2 * Real.sqrt t))) t :=
    hsub.pow 2
  have hmul : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * (Real.sqrt x - 1) ^ 2)
      ((1 / 2 : ℝ) * (2 * (Real.sqrt t - 1) ^ 1 * (1 / (2 * Real.sqrt t)))) t :=
    hpow.const_mul (1 / 2 : ℝ)
  have hfun : (fun x : ℝ ↦ (1 / 2 : ℝ) * (Real.sqrt x - 1) ^ 2) = hellingerGen := by
    ext x; rfl
  rw [hfun] at hmul
  refine hmul.congr_deriv ?_
  have hsr : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  field_simp [hsr]

/-- First differentiability of `hellingerGen` on `(0, ∞)`. -/
theorem differentiableOn_hellingerGen : DifferentiableOn ℝ hellingerGen (Set.Ioi (0 : ℝ)) :=
  fun _ ht ↦ (hasDerivAt_hellingerGen ht).differentiableAt.differentiableWithinAt

/-- Strict convexity of `hellingerGen` on `(0, ∞)`. -/
theorem strictConvexOn_hellingerGen : StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) hellingerGen := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi (0 : ℝ))
    differentiableOn_hellingerGen.continuousOn ?_
  rw [interior_Ioi]
  intro t₁ ht₁ t₂ ht₂ hlt
  have h1 : 0 < t₁ := ht₁
  have h2 : 0 < t₂ := ht₂
  rw [(hasDerivAt_hellingerGen h1).deriv, (hasDerivAt_hellingerGen h2).deriv]
  have hsr1 : 0 < Real.sqrt t₁ := Real.sqrt_pos.mpr h1
  have hsr_lt : Real.sqrt t₁ < Real.sqrt t₂ := Real.sqrt_lt_sqrt h1.le hlt
  have hinv_lt : (Real.sqrt t₂)⁻¹ < (Real.sqrt t₁)⁻¹ := inv_strictAnti₀ hsr1 hsr_lt
  linarith

/-- Second differentiability of `hellingerGen` on `(0, ∞)`. -/
theorem differentiableOn_deriv_hellingerGen :
    DifferentiableOn ℝ (deriv hellingerGen) (Set.Ioi (0 : ℝ)) := by
  have heq : Set.EqOn (deriv hellingerGen)
      (fun t : ℝ ↦ (1 / 2 : ℝ) * (1 - (Real.sqrt t)⁻¹)) (Set.Ioi (0 : ℝ)) :=
    fun _ ht ↦ (hasDerivAt_hellingerGen ht).deriv
  refine DifferentiableOn.congr ?_ heq
  have hsqrt : DifferentiableOn ℝ Real.sqrt (Set.Ioi (0 : ℝ)) :=
    fun _ ht ↦ (Real.hasDerivAt_sqrt ht.ne').differentiableAt.differentiableWithinAt
  have hinv : DifferentiableOn ℝ (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (Set.Ioi (0 : ℝ)) :=
    hsqrt.inv fun _ ht ↦ (Real.sqrt_pos.mpr ht).ne'
  exact ((differentiableOn_const 1).sub hinv).const_mul (1 / 2 : ℝ)

/-- Symmetric $f$-divergence generated by `hellingerGen` equals `ehellingerSq` for any
probability measures `P, Q`. -/
theorem symmFDiv_hellingerGen {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    symmFDiv hellingerGen P Q = ehellingerSq P Q := by
  have hfun : hellingerGen = fun t : ℝ ↦ (1 / 2 : ℝ) * (Real.sqrt t - 1) ^ 2 := by
    ext t; rfl
  rw [symmFDiv_def, hfun,
    perspectiveFDiv_half_sqrt_sub_one_sq_eq_ehellingerSq P Q,
    perspectiveFDiv_half_sqrt_sub_one_sq_eq_ehellingerSq Q P,
    ehellingerSq_comm Q P, ← two_mul, div_eq_mul_inv, mul_comm 2, mul_assoc,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]

/-- Closed-form binary squared Hellinger distance `g(t) = 1 - √(1 - t^2)` for `t ∈ (-1, 1)`
(Section 4.1, eq. 305). -/
theorem binaryFDivReal_hellingerGen_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    binaryFDivReal hellingerGen t = 1 - Real.sqrt (1 - t ^ 2) := by
  have h1mt : 0 < 1 - t := by linarith [ht.2]
  have h1pt : 0 < 1 + t := by linarith [ht.1]
  rw [binaryFDivReal_def, hellingerGen_def, hellingerGen_def,
    Real.sqrt_div h1pt.le, Real.sqrt_div h1mt.le]
  have hs1 : Real.sqrt (1 - t) ≠ 0 := (Real.sqrt_pos.mpr h1mt).ne'
  have hs2 : Real.sqrt (1 + t) ≠ 0 := (Real.sqrt_pos.mpr h1pt).ne'
  have hsq1 : Real.sqrt (1 - t) ^ 2 = 1 - t := Real.sq_sqrt h1mt.le
  have hsq2 : Real.sqrt (1 + t) ^ 2 = 1 + t := Real.sq_sqrt h1pt.le
  have hmul_sqrt : Real.sqrt (1 + t) * Real.sqrt (1 - t) = Real.sqrt (1 - t ^ 2) := by
    rw [← Real.sqrt_mul h1pt.le]
    congr 1; ring
  calc ((1 - t) / 2) * ((1 / 2 : ℝ) * (Real.sqrt (1 + t) / Real.sqrt (1 - t) - 1) ^ 2) +
        ((1 + t) / 2) * ((1 / 2 : ℝ) * (Real.sqrt (1 - t) / Real.sqrt (1 + t) - 1) ^ 2)
      = (1 / 4 : ℝ) * ((1 - t) / Real.sqrt (1 - t) ^ 2 *
          (Real.sqrt (1 + t) - Real.sqrt (1 - t)) ^ 2 +
          (1 + t) / Real.sqrt (1 + t) ^ 2 *
          (Real.sqrt (1 - t) - Real.sqrt (1 + t)) ^ 2) := by
        field_simp [hs1, hs2]; ring
    _ = (1 / 4 : ℝ) * (1 * (Real.sqrt (1 + t) - Real.sqrt (1 - t)) ^ 2 +
          1 * (Real.sqrt (1 - t) - Real.sqrt (1 + t)) ^ 2) := by
        rw [hsq1, hsq2, div_self h1mt.ne', div_self h1pt.ne']
    _ = (1 / 2 : ℝ) * (Real.sqrt (1 + t) ^ 2 + Real.sqrt (1 - t) ^ 2) -
          Real.sqrt (1 + t) * Real.sqrt (1 - t) := by ring
    _ = 1 - Real.sqrt (1 - t ^ 2) := by
        rw [hsq1, hsq2, hmul_sqrt]; ring

/-- Closed-form binary squared Hellinger distance `g(t) = 1 - √(1 - t^2)` for `t ∈ [0, 1)`
(Section 4.1, eq. 305). -/
theorem binaryFDivReal_hellingerGen {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    binaryFDivReal hellingerGen t = 1 - Real.sqrt (1 - t ^ 2) :=
  binaryFDivReal_hellingerGen_of_mem_Ioo ⟨by linarith, ht1⟩

private lemma binaryWeightLeft_one : binaryWeightLeft 1 = 0 := by
  apply Subtype.ext
  rw [binaryWeightLeft_coe_of_mem_Icc ⟨zero_le_one, le_rfl⟩]
  norm_num

private lemma binaryWeightRight_one : binaryWeightRight 1 = 1 := by
  apply Subtype.ext
  rw [binaryWeightRight_coe_of_mem_Icc ⟨zero_le_one, le_rfl⟩]
  norm_num

/-- Extended binary squared Hellinger distance `binaryFDiv hellingerGen t` on `[0, 1]`. -/
theorem binaryFDiv_hellingerGen {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    binaryFDiv hellingerGen t = ENNReal.ofReal (1 - Real.sqrt (1 - t ^ 2)) := by
  rcases ht.2.eq_or_lt with rfl | ht1
  · have h1 : binaryFDiv hellingerGen 1 =
        ehellingerSq (binaryMeasureLeft 1) (binaryMeasureRight 1) := by
      rw [← symmFDiv_binaryMeasure strictConvexOn_hellingerGen.convexOn hellingerGen_one 1,
        symmFDiv_hellingerGen]
    have hlt : (binaryMeasureLeft 1) {true} = 0 := by
      rw [binaryMeasureLeft_def, binaryWeightLeft_one,
        bernoulliMeasure_apply_of_mem_of_notMem _ (MeasurableSet.singleton true) rfl (by decide)]
      simp
    have hrt : (binaryMeasureRight 1) {true} = 1 := by
      rw [binaryMeasureRight_def, binaryWeightRight_one,
        bernoulliMeasure_apply_of_mem_of_notMem _ (MeasurableSet.singleton true) rfl (by decide)]
      simp
    have hrf : (binaryMeasureRight 1) {false} = 0 := by
      rw [binaryMeasureRight_def, binaryWeightRight_one,
        bernoulliMeasure_apply_of_notMem_of_mem _ (MeasurableSet.singleton false) (by decide) rfl]
      simp
    have haff : ehellingerAffinity (binaryMeasureLeft 1) (binaryMeasureRight 1) = 0 := by
      rw [ehellingerAffinity_def, hellingerIntegral_of_pos_of_le_one (by norm_num) (by norm_num),
        lintegral_fintype, Fintype.sum_bool]
      have hrn_true : (binaryMeasureLeft 1).rnDeriv (binaryMeasureRight 1) true = 0 := by
        rw [Measure.rnDeriv_eq_measure_singleton_div (by rw [hrt]; exact one_ne_zero)
          (by rw [hrt]; exact ENNReal.one_ne_top), hlt, hrt]
        simp
      rw [hrn_true, ENNReal.zero_rpow_of_pos (by norm_num), zero_mul, hrf, mul_zero, add_zero]
    have hsum := ehellingerSq_add_ehellingerAffinity
      (μ := binaryMeasureLeft 1) (ν := binaryMeasureRight 1)
    rw [haff, add_zero] at hsum
    rw [h1, hsum]
    norm_num
  · rw [binaryFDiv_eq_ofReal_binaryFDivReal strictConvexOn_hellingerGen.convexOn
      hellingerGen_one ht.1 ht1, binaryFDivReal_hellingerGen ht.1 ht1]

private lemma deriv_binaryFDivReal_hellingerGen {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (binaryFDivReal hellingerGen) t = t * (Real.sqrt (1 - t ^ 2))⁻¹ := by
  have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hinner : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * t) t := by
    refine ((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).pow 2)).congr_deriv ?_
    simp
  have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 - s ^ 2))
      (1 / (2 * Real.sqrt (1 - t ^ 2)) * (-2 * t)) t := by
    change HasDerivAt (Real.sqrt ∘ fun s : ℝ ↦ 1 - s ^ 2) _ t
    exact (Real.hasDerivAt_sqrt h1mt2.ne').comp t hinner
  have hd : HasDerivAt (fun s : ℝ ↦ 1 - Real.sqrt (1 - s ^ 2))
      (t * (Real.sqrt (1 - t ^ 2))⁻¹) t := by
    refine ((hasDerivAt_const t (1 : ℝ)).fun_sub hsqrt).congr_deriv ?_
    have hsr : Real.sqrt (1 - t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1mt2).ne'
    field_simp [hsr]
    ring
  have hev : binaryFDivReal hellingerGen =ᶠ[𝓝 t] fun s : ℝ ↦ 1 - Real.sqrt (1 - s ^ 2) := by
    filter_upwards [Ioo_mem_nhds (by linarith [ht.1] : (-1 : ℝ) < t) ht.2] with s hs
    exact binaryFDivReal_hellingerGen_of_mem_Ioo hs
  exact (hd.congr_of_eventuallyEq hev).deriv

/-- Monotonicity of `t ↦ g'(t) / t = (1 - t^2)^(-1/2)` on `(0, 1)` for the squared Hellinger
generator (Section 4.1, eq. 305). -/
theorem monotoneOn_deriv_binaryFDivReal_hellingerGen_div :
    MonotoneOn (fun t : ℝ ↦ deriv (binaryFDivReal hellingerGen) t / t) (Set.Ioo (0 : ℝ) 1) := by
  intro t₁ ht₁ t₂ ht₂ hle
  dsimp only
  rw [deriv_binaryFDivReal_hellingerGen ht₁, deriv_binaryFDivReal_hellingerGen ht₂,
    mul_div_cancel_left₀ _ ht₁.1.ne', mul_div_cancel_left₀ _ ht₂.1.ne']
  have hpos₂ : 0 < Real.sqrt (1 - t₂ ^ 2) := Real.sqrt_pos.mpr (by nlinarith [ht₂.1, ht₂.2])
  have hsqrt_le : Real.sqrt (1 - t₂ ^ 2) ≤ Real.sqrt (1 - t₁ ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith [ht₁.1, ht₂.2])
  exact inv_anti₀ hpos₂ hsqrt_le

/-- Algebraic identity in eq. (308): for `d ≤ 1`,
`d / (1 + √(1 - d)) = 1 - √(1 - d)`. -/
theorem div_one_add_sqrt_one_sub_eq {d : ℝ} (hd1 : d ≤ 1) :
    d / (1 + Real.sqrt (1 - d)) = 1 - Real.sqrt (1 - d) := by
  have hden : 0 < 1 + Real.sqrt (1 - d) := by linarith [Real.sqrt_nonneg (1 - d)]
  have hsq : Real.sqrt (1 - d) ^ 2 = 1 - d := Real.sq_sqrt (by linarith)
  rw [div_eq_iff hden.ne']
  symm
  calc (1 - Real.sqrt (1 - d)) * (1 + Real.sqrt (1 - d))
      = 1 - Real.sqrt (1 - d) ^ 2 := by ring
    _ = d := by rw [hsq]; ring

/-- **Eq. (308)**: sharp lower bound on the squared Hellinger distance in terms of triangular
discrimination, `H^2(P, Q) ≥ 1 - √(1 - Δ(P, Q))` (in `ℝ≥0∞` and `ℝ`). -/
theorem ehellingerSq_ge_one_sub_sqrt_triangularDisc {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ENNReal.ofReal (1 - Real.sqrt (1 - (triangularDisc P Q).toReal)) ≤ ehellingerSq P Q ∧
      1 - Real.sqrt (1 - (triangularDisc P Q).toReal) ≤ (ehellingerSq P Q).toReal := by
  have hthm := symmFDiv_ge_binaryFDiv_sqrt_triangularDisc strictConvexOn_hellingerGen
    hellingerGen_one differentiableOn_hellingerGen differentiableOn_deriv_hellingerGen
    monotoneOn_deriv_binaryFDivReal_hellingerGen_div P Q
  have hΔ0 : 0 ≤ (triangularDisc P Q).toReal := ENNReal.toReal_nonneg
  have hΔ1 : (triangularDisc P Q).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (triangularDisc_le_one P Q)
  have hsqrt_mem : Real.sqrt (triangularDisc P Q).toReal ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr hΔ1⟩
  rw [binaryFDiv_hellingerGen hsqrt_mem, Real.sq_sqrt hΔ0, symmFDiv_hellingerGen] at hthm
  have hhel_le_one : ehellingerSq P Q ≤ 1 := by
    have hsum := ehellingerSq_add_ehellingerAffinity (μ := P) (ν := Q)
    exact le_of_add_le_of_nonneg_left hsum.le bot_le
  have hhel_ne_top : ehellingerSq P Q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hhel_le_one
  refine ⟨hthm, ?_⟩
  have hr := ENNReal.toReal_mono hhel_ne_top hthm
  have hnonneg : 0 ≤ 1 - Real.sqrt (1 - (triangularDisc P Q).toReal) := by
    have : Real.sqrt (1 - (triangularDisc P Q).toReal) ≤ 1 :=
      Real.sqrt_le_one.mpr (by linarith)
    linarith
  rwa [ENNReal.toReal_ofReal hnonneg] at hr

/-- Equivalent `hellingerSq P Q / 2` form of eq. (308). -/
theorem half_hellingerSq_ge_one_sub_sqrt_triangularDisc {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    1 - Real.sqrt (1 - (triangularDisc P Q).toReal) ≤ hellingerSq P Q / 2 := by
  have h := (ehellingerSq_ge_one_sub_sqrt_triangularDisc P Q).2
  have h2 := congrArg ENNReal.toReal (two_mul_ehellingerSq_eq_ofReal_hellingerSq (μ := P) (ν := Q))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (hellingerSq_nonneg P Q)] at h2
  linarith

/-- **Eq. (310)**: tightness comparison with Le Cam's bound: for all `d ≤ 1`,
`(1 / 2) * d ≤ 1 - √(1 - d)`. -/
theorem half_le_one_sub_sqrt_one_sub {d : ℝ} (hd1 : d ≤ 1) :
    (1 / 2 : ℝ) * d ≤ 1 - Real.sqrt (1 - d) := by
  have hsqrt : Real.sqrt (1 - d) ≤ 1 - d / 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    nlinarith [sq_nonneg d]
  linarith

/-- **Eq. (310)** applied to probability measures:
`(1 / 2) Δ(P, Q) ≤ 1 - √(1 - Δ(P, Q)) ≤ H^2(P, Q)`. -/
theorem half_triangularDisc_le_ehellingerSq {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    (1 / 2 : ℝ) * (triangularDisc P Q).toReal ≤ 1 - Real.sqrt (1 - (triangularDisc P Q).toReal) ∧
      (1 / 2 : ℝ) * (triangularDisc P Q).toReal ≤ (ehellingerSq P Q).toReal := by
  have hΔ1 : (triangularDisc P Q).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (triangularDisc_le_one P Q)
  have h1 := half_le_one_sub_sqrt_one_sub hΔ1
  exact ⟨h1, h1.trans (ehellingerSq_ge_one_sub_sqrt_triangularDisc P Q).2⟩

/-- **Eq. (312)**: Bhattacharyya coefficient inequality `Δ(P, Q) + Z(P, Q)^2 ≤ 1`. -/
theorem triangularDisc_add_hellingerAffinity_sq_le_one {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    (triangularDisc P Q).toReal + (hellingerAffinity P Q) ^ 2 ≤ 1 := by
  have hsum := congrArg ENNReal.toReal (ehellingerSq_add_ehellingerAffinity (μ := P) (ν := Q))
  have hhel_le_one : ehellingerSq P Q ≤ 1 := by
    have hs := ehellingerSq_add_ehellingerAffinity (μ := P) (ν := Q)
    exact le_of_add_le_of_nonneg_left hs.le bot_le
  have haff_le_one : ehellingerAffinity P Q ≤ 1 := by
    have hs := ehellingerSq_add_ehellingerAffinity (μ := P) (ν := Q)
    exact le_of_add_le_of_nonneg_right hs.le bot_le
  have hhel_ne_top : ehellingerSq P Q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hhel_le_one
  have haff_ne_top : ehellingerAffinity P Q ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top haff_le_one
  have haff_nn : 0 ≤ hellingerAffinity P Q := hellingerAffinity_nonneg P Q
  rw [ENNReal.toReal_add hhel_ne_top haff_ne_top, ENNReal.toReal_one,
    ehellingerAffinity_eq_ofReal_hellingerAffinity, ENNReal.toReal_ofReal haff_nn] at hsum
  have haff_le_sqrt : hellingerAffinity P Q ≤ Real.sqrt (1 - (triangularDisc P Q).toReal) := by
    linarith [(ehellingerSq_ge_one_sub_sqrt_triangularDisc P Q).2]
  have hΔ1 : (triangularDisc P Q).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (triangularDisc_le_one P Q)
  have hsq : (hellingerAffinity P Q) ^ 2 ≤ 1 - (triangularDisc P Q).toReal := by
    calc (hellingerAffinity P Q) ^ 2
        ≤ Real.sqrt (1 - (triangularDisc P Q).toReal) ^ 2 :=
          pow_le_pow_left₀ haff_nn haff_le_sqrt 2
      _ = 1 - (triangularDisc P Q).toReal := Real.sq_sqrt (by linarith)
  linarith

end HellingerApplication

/-! ### Part 2: Jensen–Shannon divergence in arbitrary base `b > 1` -/

section JensenShannonApplication

private noncomputable def jsGenNat (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (t * Real.log t - (t + 1) * Real.log ((t + 1) / 2))

private lemma jsGenNat_one : jsGenNat 1 = 0 := by
  simp [jsGenNat]

/-- Generator `f(t) := (1 / 2) * (t * log_b t - (t + 1) * log_b ((t + 1) / 2))` for the base-`b`
Jensen–Shannon divergence (Section 2, eq. 116 and Section 4.1, eq. 317). -/
noncomputable def jsGenBase (b t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (t * logBase b t - (t + 1) * logBase b ((t + 1) / 2))

/-- Definitional unfolding of `jsGenBase`. -/
theorem jsGenBase_def (b t : ℝ) :
    jsGenBase b t = (1 / 2 : ℝ) * (t * logBase b t - (t + 1) * logBase b ((t + 1) / 2)) := by rfl

/-- `jsGenBase b 1 = 0` for any base `b`. -/
@[simp]
theorem jsGenBase_one (b : ℝ) : jsGenBase b 1 = 0 := by
  simp [jsGenBase_def]

private lemma jsGenBase_eq_inv_log_mul_jsGenNat (b t : ℝ) :
    jsGenBase b t = (Real.log b)⁻¹ * jsGenNat t := by
  rw [jsGenBase_def, jsGenNat, logBase_def, logBase_def]
  ring

/-- Binary entropy `H_b(p) := -p log_b p - (1 - p) log_b (1 - p)` in base `b > 1`, expressed via
`Real.binEntropy p / Real.log b` (Section 4.1, eq. 320). -/
noncomputable def binaryEntropyBase (b p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log b

/-- Definitional unfolding of `binaryEntropyBase`. -/
theorem binaryEntropyBase_def (b p : ℝ) :
    binaryEntropyBase b p = Real.binEntropy p / Real.log b := by rfl

private lemma hasDerivAt_jsGenNat {t : ℝ} (ht : 0 < t) :
    HasDerivAt jsGenNat ((1 / 2 : ℝ) * Real.log (2 * t / (t + 1))) t := by
  have ht1 : 0 < t + 1 := by linarith
  have hhalf : 0 < (t + 1) / 2 := by linarith
  have hd1 : HasDerivAt (fun x : ℝ ↦ x * Real.log x) (1 * Real.log t + t * t⁻¹) t :=
    (hasDerivAt_id t).fun_mul (Real.hasDerivAt_log ht.ne')
  have hinner : HasDerivAt (fun x : ℝ ↦ (x + 1) / 2) (1 / 2 : ℝ) t := by
    refine (((hasDerivAt_id t).add_const (1 : ℝ)).div_const (2 : ℝ)).congr_deriv ?_
    simp
  have hlog2 : HasDerivAt (fun x : ℝ ↦ Real.log ((x + 1) / 2))
      (((t + 1) / 2)⁻¹ * (1 / 2 : ℝ)) t := by
    change HasDerivAt (Real.log ∘ fun x : ℝ ↦ (x + 1) / 2) _ t
    exact (Real.hasDerivAt_log hhalf.ne').comp t hinner
  have hd2 : HasDerivAt (fun x : ℝ ↦ (x + 1) * Real.log ((x + 1) / 2))
      (1 * Real.log ((t + 1) / 2) + (t + 1) * (((t + 1) / 2)⁻¹ * (1 / 2 : ℝ))) t :=
    ((hasDerivAt_id t).add_const (1 : ℝ)).fun_mul hlog2
  have hcomb : HasDerivAt jsGenNat
      ((1 / 2 : ℝ) * ((1 * Real.log t + t * t⁻¹) -
        (1 * Real.log ((t + 1) / 2) + (t + 1) * (((t + 1) / 2)⁻¹ * (1 / 2 : ℝ))))) t :=
    (hd1.fun_sub hd2).const_mul (1 / 2 : ℝ)
  refine hcomb.congr_deriv ?_
  have hcancel : (1 * Real.log t + t * t⁻¹) -
      (1 * Real.log ((t + 1) / 2) + (t + 1) * (((t + 1) / 2)⁻¹ * (1 / 2 : ℝ))) =
      Real.log t - Real.log ((t + 1) / 2) := by
    field_simp [ht.ne', ht1.ne']; ring
  rw [hcancel, ← Real.log_div ht.ne' hhalf.ne']
  congr 1
  field_simp [ht1.ne']

private lemma hasDerivAt_jsGenBase {b t : ℝ} (ht : 0 < t) :
    HasDerivAt (jsGenBase b) ((1 / (2 * Real.log b)) * Real.log (2 * t / (t + 1))) t := by
  have hfun : jsGenBase b = fun x : ℝ ↦ (Real.log b)⁻¹ * jsGenNat x := by
    ext x; exact jsGenBase_eq_inv_log_mul_jsGenNat b x
  rw [hfun]
  refine ((hasDerivAt_jsGenNat ht).const_mul (Real.log b)⁻¹).congr_deriv ?_
  ring

/-- First differentiability of `jsGenBase b` on `(0, ∞)`. -/
theorem differentiableOn_jsGenBase (b : ℝ) :
    DifferentiableOn ℝ (jsGenBase b) (Set.Ioi (0 : ℝ)) :=
  fun _ ht ↦ (hasDerivAt_jsGenBase ht).differentiableAt.differentiableWithinAt

/-- Strict convexity of `jsGenBase b` on `(0, ∞)` for any logarithm base `1 < b`. -/
theorem strictConvexOn_jsGenBase {b : ℝ} (hb : 1 < b) :
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (jsGenBase b) := by
  have hlogb : 0 < Real.log b := Real.log_pos hb
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi (0 : ℝ))
    (differentiableOn_jsGenBase b).continuousOn ?_
  rw [interior_Ioi]
  intro t₁ ht₁ t₂ ht₂ hlt
  have h1 : 0 < t₁ := ht₁
  have h2 : 0 < t₂ := ht₂
  rw [(hasDerivAt_jsGenBase h1).deriv, (hasDerivAt_jsGenBase h2).deriv]
  refine mul_lt_mul_of_pos_left (Real.log_lt_log (by positivity) ?_) (by positivity)
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Second differentiability of `jsGenBase b` on `(0, ∞)`. -/
theorem differentiableOn_deriv_jsGenBase (b : ℝ) :
    DifferentiableOn ℝ (deriv (jsGenBase b)) (Set.Ioi (0 : ℝ)) := by
  have heq : Set.EqOn (deriv (jsGenBase b))
      (fun t : ℝ ↦ (1 / (2 * Real.log b)) * Real.log (2 * t / (t + 1))) (Set.Ioi (0 : ℝ)) :=
    fun _ ht ↦ (hasDerivAt_jsGenBase ht).deriv
  refine DifferentiableOn.congr ?_ heq
  have hquot : DifferentiableOn ℝ (fun t : ℝ ↦ 2 * t / (t + 1)) (Set.Ioi (0 : ℝ)) :=
    ((differentiableOn_const 2).mul differentiableOn_id).div
      (differentiableOn_id.add (differentiableOn_const 1)) fun x ht ↦ by
        have hx : 0 < x := ht
        linarith
  have hlog : DifferentiableOn ℝ (fun t : ℝ ↦ Real.log (2 * t / (t + 1))) (Set.Ioi (0 : ℝ)) := by
    intro t ht
    have ht0 : 0 < t := ht
    have hq0 : 2 * t / (t + 1) ≠ 0 := by positivity
    change DifferentiableWithinAt ℝ (Real.log ∘ fun x : ℝ ↦ 2 * x / (x + 1)) (Set.Ioi (0 : ℝ)) t
    exact ((Real.hasDerivAt_log hq0).differentiableAt.comp
      t ((hquot t ht).differentiableAt (Ioi_mem_nhds ht))).differentiableWithinAt
  exact hlog.const_mul _

private lemma convexOn_jsGenNat : ConvexOn ℝ (Set.Ioi (0 : ℝ)) jsGenNat := by
  have h := strictConvexOn_jsGenBase (b := Real.exp 1) (Real.one_lt_exp_iff.mpr zero_lt_one)
  have hfun : jsGenNat = jsGenBase (Real.exp 1) := by
    ext t; rw [jsGenBase_eq_inv_log_mul_jsGenNat, Real.log_exp, inv_one, one_mul]
  rw [hfun]
  exact h.convexOn

private lemma perspectiveFDiv_const_mul {α : Type*} [MeasurableSpace α]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi (0 : ℝ)) f) (hf1 : f 1 = 0)
    {c : ℝ} (hc : 0 < c) (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    perspectiveFDiv (fun t : ℝ ↦ c * f t) P Q = ENNReal.ofReal c * perspectiveFDiv f P Q := by
  have hcf : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ c * f t) := hf.smul hc.le
  have hcf1 : (fun t : ℝ ↦ c * f t) 1 = 0 := by simp [hf1]
  set a := fDivSubgrad f
  have ha : ∀ u > 0, a * (u - 1) ≤ f u := fun u hu ↦ fDivSubgrad_spec hf hf1 hu
  have hca : ∀ u > 0, (c * a) * (u - 1) ≤ c * f u := fun u hu ↦ by
    calc (c * a) * (u - 1) = c * (a * (u - 1)) := by ring
      _ ≤ c * f u := mul_le_mul_of_nonneg_left (ha u hu) hc.le
  have hacP : P ≪ P + Q := (Measure.le_add_right le_rfl).absolutelyContinuous
  have hacQ : Q ≪ P + Q := (Measure.le_add_left le_rfl).absolutelyContinuous
  rw [perspectiveFDiv_eq_lintegral_of_subgrad hcf hcf1 hca (by rw [measure_univ, measure_univ])
      hacP hacQ,
    perspectiveFDiv_eq_lintegral_of_subgrad hf hf1 ha (by rw [measure_univ, measure_univ])
      hacP hacQ,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x ↦ ?_
  set p := (P.rnDeriv (P + Q) x).toReal
  set q := (Q.rnDeriv (P + Q) x).toReal
  have hp : 0 ≤ p := ENNReal.toReal_nonneg
  have hq : 0 ≤ q := ENNReal.toReal_nonneg
  rcases hq.eq_or_lt with hq0 | hq_pos
  · rcases hp.eq_or_lt with hp0 | hp_pos
    · simp [← hq0, ← hp0]
    · rw [perspectiveFDivIntegrand_of_nonpos_right_of_pos_left _ _ hp_pos hq0.symm.le,
        perspectiveFDivIntegrand_of_nonpos_right_of_pos_left _ _ hp_pos hq0.symm.le]
      have hdual : fDivDual (fun t : ℝ ↦ c * f t) = fun t : ℝ ↦ c * fDivDual f t := by
        ext t; rw [fDivDual_def, fDivDual_def]; ring
      have hshift : fDivShifted (fDivDual (fun t : ℝ ↦ c * f t)) (-(c * a)) 0 =
          ENNReal.ofReal c * fDivShifted (fDivDual f) (-a) 0 := by
        rw [fDivShifted_of_nonpos _ _ le_rfl, fDivShifted_of_nonpos _ _ le_rfl, ENNReal.mul_iSup]
        refine iSup_congr fun s ↦ ?_
        rw [hdual, ← ENNReal.ofReal_mul hc.le]
        congr 1; ring
      rw [hshift]; ring
  · rw [perspectiveFDivIntegrand_of_pos_right _ _ _ hq_pos,
      perspectiveFDivIntegrand_of_pos_right _ _ _ hq_pos]
    have hshift : fDivShifted (fun t : ℝ ↦ c * f t) (c * a) (p / q) =
        ENNReal.ofReal c * fDivShifted f a (p / q) := by
      rcases (div_nonneg hp hq).eq_or_lt with h0 | hpos
      · rw [fDivShifted_of_nonpos _ _ h0.symm.le, fDivShifted_of_nonpos _ _ h0.symm.le,
          ENNReal.mul_iSup]
        refine iSup_congr fun s ↦ ?_
        rw [← ENNReal.ofReal_mul hc.le]
        congr 1; ring
      · rw [fDivShifted_of_pos _ _ hpos, fDivShifted_of_pos _ _ hpos, ← ENNReal.ofReal_mul hc.le]
        congr 1; ring
    rw [hshift]; ring

/-- Symmetric $f$-divergence generated by `jsGenBase b` equals `jensenShannonDivBase b` for
any base `1 < b` and probability measures `P, Q`. -/
theorem symmFDiv_jsGenBase {α : Type*} [MeasurableSpace α] {b : ℝ} (hb : 1 < b)
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    symmFDiv (jsGenBase b) P Q = jensenShannonDivBase b P Q := by
  have hc : 0 < (Real.log b)⁻¹ := inv_pos.mpr (Real.log_pos hb)
  have hfun : jsGenBase b = fun t : ℝ ↦ (Real.log b)⁻¹ * jsGenNat t := by
    ext t; exact jsGenBase_eq_inv_log_mul_jsGenNat b t
  have hnat_fun : jsGenNat = fun t : ℝ ↦
      (1 / 2 : ℝ) * (t * Real.log t - (t + 1) * Real.log ((t + 1) / 2)) := by
    ext t; rfl
  rw [symmFDiv_def, hfun,
    perspectiveFDiv_const_mul convexOn_jsGenNat jsGenNat_one hc P Q,
    perspectiveFDiv_const_mul convexOn_jsGenNat jsGenNat_one hc Q P,
    hnat_fun, perspectiveFDiv_jensenShannon_eq_jensenShannonDiv P Q,
    perspectiveFDiv_jensenShannon_eq_jensenShannonDiv Q P,
    jensenShannonDiv_comm Q P, ← mul_add, ← two_mul, div_eq_mul_inv, mul_comm 2,
    mul_assoc, mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one,
    jensenShannonDivBase_def]

/-- Closed-form binary Jensen–Shannon divergence in base `b` on `(-1, 1)` (Section 4.1, eq. 317):
`g(t) = ((1 + t) / 2) log_b (1 + t) + ((1 - t) / 2) log_b (1 - t)`. -/
theorem binaryFDivReal_jsGenBase_of_mem_Ioo (b : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    binaryFDivReal (jsGenBase b) t =
      ((1 + t) / 2) * logBase b (1 + t) + ((1 - t) / 2) * logBase b (1 - t) := by
  have h1mt : 0 < 1 - t := by linarith [ht.2]
  have h1pt : 0 < 1 + t := by linarith [ht.1]
  have hd1 : (1 + t) / (1 - t) + 1 = 2 / (1 - t) := by field_simp [h1mt.ne']; ring
  have hd2 : (1 - t) / (1 + t) + 1 = 2 / (1 + t) := by field_simp [h1pt.ne']; ring
  have hh1 : (2 / (1 - t)) / 2 = (1 - t)⁻¹ := by field_simp [h1mt.ne']
  have hh2 : (2 / (1 + t)) / 2 = (1 + t)⁻¹ := by field_simp [h1pt.ne']
  rw [binaryFDivReal_def, jsGenBase_eq_inv_log_mul_jsGenNat, jsGenBase_eq_inv_log_mul_jsGenNat,
    jsGenNat, jsGenNat, hd1, hd2, hh1, hh2,
    Real.log_div h1pt.ne' h1mt.ne', Real.log_div h1mt.ne' h1pt.ne',
    Real.log_inv, Real.log_inv, logBase_def, logBase_def]
  have halg : ((1 - t) / 2) * ((1 / 2 : ℝ) *
        (((1 + t) / (1 - t)) * (Real.log (1 + t) - Real.log (1 - t)) -
          (2 / (1 - t)) * -Real.log (1 - t))) +
      ((1 + t) / 2) * ((1 / 2 : ℝ) *
        (((1 - t) / (1 + t)) * (Real.log (1 - t) - Real.log (1 + t)) -
          (2 / (1 + t)) * -Real.log (1 + t))) =
      ((1 + t) / 2) * Real.log (1 + t) + ((1 - t) / 2) * Real.log (1 - t) := by
    field_simp [h1mt.ne', h1pt.ne']; ring
  calc ((1 - t) / 2) * ((Real.log b)⁻¹ * ((1 / 2 : ℝ) *
          (((1 + t) / (1 - t)) * (Real.log (1 + t) - Real.log (1 - t)) -
            (2 / (1 - t)) * -Real.log (1 - t)))) +
        ((1 + t) / 2) * ((Real.log b)⁻¹ * ((1 / 2 : ℝ) *
          (((1 - t) / (1 + t)) * (Real.log (1 - t) - Real.log (1 + t)) -
            (2 / (1 + t)) * -Real.log (1 + t))))
      = (Real.log b)⁻¹ * (((1 - t) / 2) * ((1 / 2 : ℝ) *
          (((1 + t) / (1 - t)) * (Real.log (1 + t) - Real.log (1 - t)) -
            (2 / (1 - t)) * -Real.log (1 - t))) +
        ((1 + t) / 2) * ((1 / 2 : ℝ) *
          (((1 - t) / (1 + t)) * (Real.log (1 - t) - Real.log (1 + t)) -
            (2 / (1 + t)) * -Real.log (1 + t)))) := by ring
    _ = (Real.log b)⁻¹ * (((1 + t) / 2) * Real.log (1 + t) +
          ((1 - t) / 2) * Real.log (1 - t)) := by rw [halg]
    _ = ((1 + t) / 2) * (Real.log (1 + t) / Real.log b) +
          ((1 - t) / 2) * (Real.log (1 - t) / Real.log b) := by ring

/-- Binary entropy identity in eq. (320): for `t ∈ (-1, 1)`,
`binaryFDivReal (jsGenBase b) t = logBase b 2 - binaryEntropyBase b ((1 - t) / 2)`. -/
theorem binaryFDivReal_jsGenBase_eq_sub_binaryEntropyBase (b : ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    binaryFDivReal (jsGenBase b) t = logBase b 2 - binaryEntropyBase b ((1 - t) / 2) := by
  have h1mt : 0 < 1 - t := by linarith [ht.2]
  have h1pt : 0 < 1 + t := by linarith [ht.1]
  have hsub : 1 - (1 - t) / 2 = (1 + t) / 2 := by ring
  rw [binaryFDivReal_jsGenBase_of_mem_Ioo b ht, logBase_def, logBase_def, logBase_def,
    binaryEntropyBase_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, hsub,
    Real.negMulLog, Real.negMulLog,
    Real.log_div h1mt.ne' two_ne_zero, Real.log_div h1pt.ne' two_ne_zero]
  ring

/-- Closed-form binary Jensen–Shannon divergence for `t ∈ [0, 1)` (eqs. 317 and 320). -/
theorem binaryFDivReal_jsGenBase (b : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    binaryFDivReal (jsGenBase b) t = logBase b 2 - binaryEntropyBase b ((1 - t) / 2) :=
  binaryFDivReal_jsGenBase_eq_sub_binaryEntropyBase b ⟨by linarith, ht1⟩

/-- Extended binary Jensen–Shannon divergence `binaryFDiv (jsGenBase b) t` for all `t ∈ [0, 1]`
(including `t = 1`, where `binaryFDiv (jsGenBase b) 1 = ENNReal.ofReal (logBase b 2)`). -/
theorem binaryFDiv_jsGenBase {b : ℝ} (hb : 1 < b) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    binaryFDiv (jsGenBase b) t =
      ENNReal.ofReal (logBase b 2 - binaryEntropyBase b ((1 - t) / 2)) := by
  rcases ht.2.eq_or_lt with rfl | ht1
  · have h1 : binaryFDiv (jsGenBase b) 1 =
        jensenShannonDivBase b (binaryMeasureLeft 1) (binaryMeasureRight 1) := by
      rw [← symmFDiv_binaryMeasure (strictConvexOn_jsGenBase hb).convexOn (jsGenBase_one b) 1,
        symmFDiv_jsGenBase hb]
    have hl : binaryMeasureLeft 1 = Measure.dirac false := by
      refine Measure.ext fun s _ ↦ ?_
      rw [binaryMeasureLeft_def, binaryWeightLeft_one, bernoulliMeasure_def]
      simp
    have hr : binaryMeasureRight 1 = Measure.dirac true := by
      refine Measure.ext fun s _ ↦ ?_
      rw [binaryMeasureRight_def, binaryWeightRight_one, bernoulliMeasure_def]
      simp
    have hlogb : 0 < Real.log b := Real.log_pos hb
    rw [h1, hl, hr, jensenShannonDivBase_def, jensenShannonDiv_dirac_bool_false_true,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hlogb.le), sub_self, zero_div, binaryEntropyBase_def,
      Real.binEntropy_zero, zero_div, sub_zero, logBase_def]
    congr 1; ring
  · rw [binaryFDiv_eq_ofReal_binaryFDivReal (strictConvexOn_jsGenBase hb).convexOn
      (jsGenBase_one b) ht.1 ht1, binaryFDivReal_jsGenBase b ht.1 ht1]

private lemma deriv_binaryFDivReal_jsGenBase {b t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    deriv (binaryFDivReal (jsGenBase b)) t =
      (1 / (2 * Real.log b)) * Real.log ((1 + t) / (1 - t)) := by
  have h1mt : 0 < 1 - t := by linarith [ht.2]
  have h1pt : 0 < 1 + t := by linarith [ht.1]
  have hd1 : HasDerivAt (fun s : ℝ ↦ ((1 + s) / 2) * (Real.log (1 + s) / Real.log b))
      ((1 / 2 : ℝ) * (Real.log (1 + t) / Real.log b) +
        ((1 + t) / 2) * ((1 + t)⁻¹ / Real.log b)) t := by
    have ha : HasDerivAt (fun s : ℝ ↦ (1 + s) / 2) (1 / 2 : ℝ) t := by
      refine (((hasDerivAt_const t (1 : ℝ)).fun_add
        (hasDerivAt_id t)).div_const (2 : ℝ)).congr_deriv ?_
      simp
    have hb : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s) / Real.log b)
        ((1 + t)⁻¹ / Real.log b) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 + t)⁻¹ t := by
        change HasDerivAt (Real.log ∘ fun s : ℝ ↦ 1 + s) _ t
        simpa using (Real.hasDerivAt_log h1pt.ne').comp t h1
      exact h2.div_const _
    exact ha.fun_mul hb
  have hd2 : HasDerivAt (fun s : ℝ ↦ ((1 - s) / 2) * (Real.log (1 - s) / Real.log b))
      ((-1 / 2 : ℝ) * (Real.log (1 - t) / Real.log b) +
        ((1 - t) / 2) * (-(1 - t)⁻¹ / Real.log b)) t := by
    have ha : HasDerivAt (fun s : ℝ ↦ (1 - s) / 2) (-1 / 2 : ℝ) t := by
      refine (((hasDerivAt_const t (1 : ℝ)).fun_sub
        (hasDerivAt_id t)).div_const (2 : ℝ)).congr_deriv ?_
      simp
    have hb : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s) / Real.log b)
        (-(1 - t)⁻¹ / Real.log b) t := by
      have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1 : ℝ) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) (-(1 - t)⁻¹) t := by
        change HasDerivAt (Real.log ∘ fun s : ℝ ↦ 1 - s) _ t
        simpa using (Real.hasDerivAt_log h1mt.ne').comp t hsub
      exact h2.div_const _
    exact ha.fun_mul hb
  have hev : binaryFDivReal (jsGenBase b) =ᶠ[𝓝 t]
      fun s : ℝ ↦ ((1 + s) / 2) * (Real.log (1 + s) / Real.log b) +
        ((1 - s) / 2) * (Real.log (1 - s) / Real.log b) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    rw [binaryFDivReal_jsGenBase_of_mem_Ioo b hs, logBase_def, logBase_def]
  rw [((hd1.fun_add hd2).congr_of_eventuallyEq hev).deriv, Real.log_div h1pt.ne' h1mt.ne']
  field_simp [h1pt.ne', h1mt.ne']; ring

private lemma hasDerivAt_log_one_add_div_one_sub {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ Real.log ((1 + x) / (1 - x))) (2 / (1 - s ^ 2)) s := by
  have h1ms : 0 < 1 - s := by linarith [hs.2]
  have h1ps : 0 < 1 + s := by linarith [hs.1]
  have hquot : 0 < (1 + s) / (1 - s) := div_pos h1ps h1ms
  have ha : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 s := by
    simpa using (hasDerivAt_const s (1 : ℝ)).fun_add (hasDerivAt_id s)
  have hb : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1 : ℝ) s := by
    simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)
  have hq : HasDerivAt (fun x : ℝ ↦ (1 + x) / (1 - x))
      ((1 * (1 - s) - (1 + s) * (-1)) / (1 - s) ^ 2) s := ha.fun_div hb h1ms.ne'
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log ((1 + x) / (1 - x)))
      (((1 + s) / (1 - s))⁻¹ * ((1 * (1 - s) - (1 + s) * (-1)) / (1 - s) ^ 2)) s := by
    change HasDerivAt (Real.log ∘ fun x : ℝ ↦ (1 + x) / (1 - x)) _ s
    exact (Real.hasDerivAt_log hquot.ne').comp s hq
  refine hlog.congr_deriv ?_
  have hfac : 1 - s ^ 2 = (1 - s) * (1 + s) := by ring
  rw [hfac]
  field_simp [h1ms.ne', h1ps.ne']; ring

private lemma hasDerivAt_two_mul_div_one_sub_sq {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ 2 * x / (1 - x ^ 2)) ((2 + 2 * s ^ 2) / (1 - s ^ 2) ^ 2) s := by
  have h1ms : 0 < 1 - s := by linarith [hs.2]
  have h1ps : 0 < 1 + s := by linarith [hs.1]
  have h1ms2 : 0 < 1 - s ^ 2 := by nlinarith
  have hnum : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 s := by
    simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
  have hden : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * s) s := by
    refine ((hasDerivAt_const s (1 : ℝ)).fun_sub ((hasDerivAt_id s).pow 2)).congr_deriv ?_
    simp
  refine (hnum.fun_div hden h1ms2.ne').congr_deriv ?_
  ring

private lemma two_mul_div_one_sub_sq_sub_log_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    0 ≤ 2 * t / (1 - t ^ 2) - Real.log ((1 + t) / (1 - t)) := by
  let φ : ℝ → ℝ := fun s ↦ 2 * s / (1 - s ^ 2) - Real.log ((1 + s) / (1 - s))
  have hmono : MonotoneOn φ (Set.Ico (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
    · intro s hs
      have hmem : s ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
      exact ((hasDerivAt_two_mul_div_one_sub_sq hmem).continuousAt.sub
        (hasDerivAt_log_one_add_div_one_sub hmem).continuousAt).continuousWithinAt
    · rw [interior_Ico]
      intro s hs
      have hmem : s ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
      exact ((hasDerivAt_two_mul_div_one_sub_sq hmem).differentiableAt.fun_sub
        (hasDerivAt_log_one_add_div_one_sub hmem).differentiableAt).differentiableWithinAt
    · rw [interior_Ico]
      intro s hs
      have h1ms : 0 < 1 - s := by linarith [hs.2]
      have h1ps : 0 < 1 + s := by linarith [hs.1]
      have h1ms2 : 0 < 1 - s ^ 2 := by nlinarith
      have hmem : s ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
      rw [((hasDerivAt_two_mul_div_one_sub_sq hmem).fun_sub
        (hasDerivAt_log_one_add_div_one_sub hmem)).deriv]
      have hsimpl : (2 + 2 * s ^ 2) / (1 - s ^ 2) ^ 2 - 2 / (1 - s ^ 2) =
          4 * s ^ 2 / (1 - s ^ 2) ^ 2 := by
        field_simp [h1ms2.ne']; ring
      rw [hsimpl]
      positivity
  have h0 : φ 0 = 0 := by simp [φ]
  rw [← h0]
  exact hmono ⟨le_rfl, zero_lt_one⟩ ⟨ht0, ht1⟩ ht0

/-- Monotonicity of `t ↦ g'(t) / t = (1 / (2 t log b)) log ((1 + t) / (1 - t))` on `(0, 1)` for
the base-`b` Jensen–Shannon generator (`1 < b`, Section 4.1, eq. 317). -/
theorem monotoneOn_deriv_binaryFDivReal_jsGenBase_div {b : ℝ} (hb : 1 < b) :
    MonotoneOn (fun t : ℝ ↦ deriv (binaryFDivReal (jsGenBase b)) t / t) (Set.Ioo (0 : ℝ) 1) := by
  have hlogb : 0 < Real.log b := Real.log_pos hb
  let h : ℝ → ℝ := fun t ↦ Real.log ((1 + t) / (1 - t)) / (2 * t)
  have hmono_h : MonotoneOn h (Set.Ioo (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1) ?_ ?_ ?_
    · intro s hs
      have hmem : s ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
      have h2s : 2 * s ≠ 0 := by linarith [hs.1]
      exact ((hasDerivAt_log_one_add_div_one_sub hmem).continuousAt.div
        (by fun_prop) h2s).continuousWithinAt
    · rw [interior_Ioo]
      intro s hs
      have hmem : s ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
      have h2s : 2 * s ≠ 0 := by linarith [hs.1]
      exact ((hasDerivAt_log_one_add_div_one_sub hmem).differentiableAt.fun_div
        (differentiableAt_id.const_mul 2) h2s).differentiableWithinAt
    · rw [interior_Ioo]
      intro s hs
      have hmem : s ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
      have h2s : 2 * s ≠ 0 := by linarith [hs.1]
      have hden : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 s := by
        simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
      rw [((hasDerivAt_log_one_add_div_one_sub hmem).fun_div hden h2s).deriv]
      have hsimpl : (2 / (1 - s ^ 2) * (2 * s) - Real.log ((1 + s) / (1 - s)) * 2) /
          (2 * s) ^ 2 = (2 * s / (1 - s ^ 2) - Real.log ((1 + s) / (1 - s))) / (2 * s ^ 2) := by
        field_simp [hs.1.ne']
      rw [hsimpl]
      have hs2_pos : 0 < 2 * s ^ 2 := by nlinarith [hs.1]
      exact div_nonneg (two_mul_div_one_sub_sq_sub_log_nonneg hs.1.le hs.2) hs2_pos.le
  intro t₁ ht₁ t₂ ht₂ hle
  dsimp only
  rw [deriv_binaryFDivReal_jsGenBase ⟨by linarith [ht₁.1], ht₁.2⟩,
    deriv_binaryFDivReal_jsGenBase ⟨by linarith [ht₂.1], ht₂.2⟩]
  have heq₁ : ((1 / (2 * Real.log b)) * Real.log ((1 + t₁) / (1 - t₁))) / t₁ =
      (Real.log b)⁻¹ * h t₁ := by dsimp [h]; ring
  have heq₂ : ((1 / (2 * Real.log b)) * Real.log ((1 + t₂) / (1 - t₂))) / t₂ =
      (Real.log b)⁻¹ * h t₂ := by dsimp [h]; ring
  rw [heq₁, heq₂]
  exact mul_le_mul_of_nonneg_left (hmono_h ht₁ ht₂ hle) (inv_nonneg.mpr hlogb.le)

/-- **Eq. (320)** (in `ℝ≥0∞`): for any base `1 < b` and probability measures `P, Q`,
`binaryFDiv (jsGenBase b) (√Δ(P, Q)) ≤ JS_b(P, Q)`. -/
theorem jensenShannonDivBase_ge_binaryFDiv_sqrt_triangularDisc {α : Type*} [MeasurableSpace α]
    {b : ℝ} (hb : 1 < b) (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    binaryFDiv (jsGenBase b) (Real.sqrt (triangularDisc P Q).toReal) ≤
      jensenShannonDivBase b P Q := by
  have hthm := symmFDiv_ge_binaryFDiv_sqrt_triangularDisc (strictConvexOn_jsGenBase hb)
    (jsGenBase_one b) (differentiableOn_jsGenBase b) (differentiableOn_deriv_jsGenBase b)
    (monotoneOn_deriv_binaryFDivReal_jsGenBase_div hb) P Q
  rwa [symmFDiv_jsGenBase hb] at hthm

/-- **Eq. (320)** (in `ℝ`): for any base `1 < b` and probability measures `P, Q`,
`log_b 2 - H_b((1 - √Δ(P, Q)) / 2) ≤ (JS_b(P, Q)).toReal`. -/
theorem jensenShannonDivBase_toReal_ge_sub_binaryEntropyBase {α : Type*} [MeasurableSpace α]
    {b : ℝ} (hb : 1 < b) (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    logBase b 2 - binaryEntropyBase b ((1 - Real.sqrt (triangularDisc P Q).toReal) / 2) ≤
      (jensenShannonDivBase b P Q).toReal := by
  have hlogb : 0 < Real.log b := Real.log_pos hb
  have h := jensenShannonDivBase_ge_binaryFDiv_sqrt_triangularDisc hb P Q
  have hΔ1 : (triangularDisc P Q).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (triangularDisc_le_one P Q)
  have hsqrt_mem : Real.sqrt (triangularDisc P Q).toReal ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr hΔ1⟩
  rw [binaryFDiv_jsGenBase hb hsqrt_mem] at h
  have hjs_ne_top : jensenShannonDivBase b P Q ≠ ⊤ := by
    rw [jensenShannonDivBase_def]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (jensenShannonDiv_le_ofReal_log_two (μ := P) (ν := Q)))
  have hr := ENNReal.toReal_mono hjs_ne_top h
  have hnonneg : 0 ≤ logBase b 2 -
      binaryEntropyBase b ((1 - Real.sqrt (triangularDisc P Q).toReal) / 2) := by
    rw [logBase_def, binaryEntropyBase_def, ← sub_div]
    exact div_nonneg (sub_nonneg.mpr Real.binEntropy_le_log_two) hlogb.le
  rwa [ENNReal.toReal_ofReal hnonneg] at hr

private lemma two_mul_le_log_one_add_div_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * t ≤ Real.log ((1 + t) / (1 - t)) := by
  let ψ : ℝ → ℝ := fun s ↦ Real.log ((1 + s) / (1 - s)) - 2 * s
  have hmono : MonotoneOn ψ (Set.Ico (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
    · intro s hs
      have hmem : s ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
      exact ((hasDerivAt_log_one_add_div_one_sub hmem).continuousAt.sub
        (by fun_prop)).continuousWithinAt
    · rw [interior_Ico]
      intro s hs
      have hmem : s ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
      exact ((hasDerivAt_log_one_add_div_one_sub hmem).differentiableAt.fun_sub
        (differentiableAt_id.const_mul 2)).differentiableWithinAt
    · rw [interior_Ico]
      intro s hs
      have h1ms : 0 < 1 - s := by linarith [hs.2]
      have h1ps : 0 < 1 + s := by linarith [hs.1]
      have h1ms2 : 0 < 1 - s ^ 2 := by nlinarith
      have hmem : s ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
      have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 s := by
        simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
      rw [((hasDerivAt_log_one_add_div_one_sub hmem).fun_sub hlin).deriv]
      have hsimpl : 2 / (1 - s ^ 2) - 2 = 2 * s ^ 2 / (1 - s ^ 2) := by
        field_simp [h1ms2.ne']; ring
      rw [hsimpl]
      positivity
  have hle := hmono ⟨le_rfl, zero_lt_one⟩ ⟨ht0, ht1⟩ ht0
  dsimp [ψ] at hle
  linarith [show Real.log ((1 + (0 : ℝ)) / (1 - 0)) - 2 * 0 = 0 by simp]

/-- **Eq. (322)** (core bound): for any base `1 < b` and `d ∈ [0, 1]`,
`(log_b e / 2) * d ≤ (binaryFDiv (jsGenBase b) (√d)).toReal`. -/
theorem topsoe_bound_le_binaryFDiv_jsGenBase_sqrt {b : ℝ} (hb : 1 < b)
    {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    (logBase b (Real.exp 1) / 2) * d ≤ (binaryFDiv (jsGenBase b) (Real.sqrt d)).toReal := by
  have hlogb : 0 < Real.log b := Real.log_pos hb
  have hsqrt_mem : Real.sqrt d ∈ Set.Icc (0 : ℝ) 1 := ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr hd1⟩
  rw [binaryFDiv_jsGenBase hb hsqrt_mem]
  have hnonneg : 0 ≤ logBase b 2 - binaryEntropyBase b ((1 - Real.sqrt d) / 2) := by
    rw [logBase_def, binaryEntropyBase_def, ← sub_div]
    exact div_nonneg (sub_nonneg.mpr Real.binEntropy_le_log_two) hlogb.le
  rw [ENNReal.toReal_ofReal hnonneg]
  rcases hd1.eq_or_lt with rfl | hd1_lt
  · simp only [Real.sqrt_one, sub_self, zero_div, binaryEntropyBase_def, Real.binEntropy_zero,
      sub_zero, mul_one, logBase_def, Real.log_exp]
    have hlhs : 1 / Real.log b / 2 = (1 / 2 : ℝ) / Real.log b := by ring
    rw [hlhs, div_le_div_iff_of_pos_right hlogb]
    have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by
      linarith [Real.one_sub_inv_le_log_of_pos (zero_lt_two : (0 : ℝ) < 2)]
    exact hlog
  · set t := Real.sqrt d
    have ht0 : 0 ≤ t := Real.sqrt_nonneg d
    have ht1 : t < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith)
    have htsq : t ^ 2 = d := Real.sq_sqrt hd0
    rw [← htsq, ← binaryFDivReal_jsGenBase b ht0 ht1]
    let θ : ℝ → ℝ := fun s ↦ binaryFDivReal (jsGenBase b) s - (logBase b (Real.exp 1) / 2) * s ^ 2
    have hcont : ContinuousOn θ (Set.Ico (0 : ℝ) 1) :=
      ((continuousOn_binaryFDivReal (differentiableOn_jsGenBase b)).sub
        ((continuousOn_const).mul (continuousOn_id.pow 2)))
    have hmono : MonotoneOn θ (Set.Ico (0 : ℝ) 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) hcont ?_ ?_
      · rw [interior_Ico]
        intro s hs
        have ht_sym : s ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
        have hd_g : DifferentiableAt ℝ (binaryFDivReal (jsGenBase b)) s :=
          (hasDerivAt_binaryFDivReal (differentiableOn_jsGenBase b) ht_sym).differentiableAt
        exact (hd_g.fun_sub ((differentiableAt_id.pow 2).const_mul _)).differentiableWithinAt
      · rw [interior_Ico]
        intro s hs
        have ht_sym : s ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
        have hd_g : HasDerivAt (binaryFDivReal (jsGenBase b))
            ((1 / (2 * Real.log b)) * Real.log ((1 + s) / (1 - s))) s := by
          rw [← deriv_binaryFDivReal_jsGenBase ht_sym]
          exact (hasDerivAt_binaryFDivReal (differentiableOn_jsGenBase b) ht_sym).deriv ▸
            hasDerivAt_binaryFDivReal (differentiableOn_jsGenBase b) ht_sym
        have hd_q : HasDerivAt (fun x : ℝ ↦ (logBase b (Real.exp 1) / 2) * x ^ 2)
            ((logBase b (Real.exp 1) / 2) * (2 * s)) s := by
          refine (((hasDerivAt_id s).pow 2).const_mul (logBase b (Real.exp 1) / 2)).congr_deriv ?_
          simp
        rw [(hd_g.fun_sub hd_q).deriv, logBase_exp_one]
        have hsimpl : (1 / (2 * Real.log b)) * Real.log ((1 + s) / (1 - s)) -
            ((Real.log b)⁻¹ / 2) * (2 * s) =
            (Real.log ((1 + s) / (1 - s)) - 2 * s) / (2 * Real.log b) := by
          field_simp [hlogb.ne']
        rw [hsimpl]
        exact div_nonneg (sub_nonneg.mpr (two_mul_le_log_one_add_div_one_sub hs.1.le hs.2))
          (by positivity)
    have h0 : θ 0 = 0 := by simp [θ, binaryFDivReal_zero (jsGenBase_one b)]
    have hle := hmono ⟨le_rfl, zero_lt_one⟩ ⟨ht0, ht1⟩ ht0
    dsimp [θ] at hle
    linarith [h0]

/-- **Eq. (322)** applied to probability measures (tightness comparison with Topsøe's bound):
for any base `1 < b` and probability measures `P, Q`,
`(log_b e / 2) Δ(P, Q) ≤ (JS_b(P, Q)).toReal`. -/
theorem topsoe_bound_le_jensenShannonDivBase {α : Type*} [MeasurableSpace α]
    {b : ℝ} (hb : 1 < b) (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    (logBase b (Real.exp 1) / 2) * (triangularDisc P Q).toReal ≤
      (jensenShannonDivBase b P Q).toReal := by
  have hΔ0 : 0 ≤ (triangularDisc P Q).toReal := ENNReal.toReal_nonneg
  have hΔ1 : (triangularDisc P Q).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (triangularDisc_le_one P Q)
  have htop := topsoe_bound_le_binaryFDiv_jsGenBase_sqrt hb hΔ0 hΔ1
  have hjs_ne_top : jensenShannonDivBase b P Q ≠ ⊤ := by
    rw [jensenShannonDivBase_def]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (jensenShannonDiv_le_ofReal_log_two (μ := P) (ν := Q)))
  have hle := ENNReal.toReal_mono hjs_ne_top
    (jensenShannonDivBase_ge_binaryFDiv_sqrt_triangularDisc hb P Q)
  exact htop.trans hle

end JensenShannonApplication

/-! ### Part 3: Moment-constrained triangular discrimination bound and attainment (eqs. 327–346) -/

section MomentTriangularDiscrimination

/-- **Eq. (327)**: for every `(P, Q) ∈ 𝒫[m_P, σ_P; m_Q, σ_Q]`,
`Δ(P, Q) ≥ s^2` (in `ℝ` and in `ℝ≥0∞`). -/
theorem triangularDisc_ge_momentParamS_sq {mP σP mQ σQ : ℝ} {P Q : Measure ℝ}
    (hpq : (P, Q) ∈ momentConstraintSet mP σP mQ σQ) :
    (momentParamS mP σP mQ σQ) ^ 2 ≤ (triangularDisc P Q).toReal ∧
      ENNReal.ofReal ((momentParamS mP σP mQ σQ) ^ 2) ≤ triangularDisc P Q := by
  obtain ⟨hP_prob, hQ_prob, _⟩ := (mem_momentConstraintSet).mp hpq
  have hreal := momentParamS_sq_le_triangularDisc hpq
  refine ⟨hreal, ?_⟩
  rw [← ENNReal.ofReal_toReal (triangularDisc_ne_top P Q)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Infimum lower bound corresponding to eq. (327). -/
theorem sInf_triangularDisc_momentConstraintSet_ge (mP σP mQ σQ : ℝ) :
    ENNReal.ofReal ((momentParamS mP σP mQ σQ) ^ 2) ≤
      sInf {v : ℝ≥0∞ | ∃ pq ∈ momentConstraintSet mP σP mQ σQ, v = triangularDisc pq.1 pq.2} := by
  refine le_sInf ?_
  rintro v ⟨⟨P, Q⟩, hpq, rfl⟩
  exact (triangularDisc_ge_momentParamS_sq hpq).2

private lemma memLp_two_bernoulliMeasure_real (x y : ℝ) (p : unitInterval) :
    MemLp id 2 (bernoulliMeasure x y p) := by
  refine MemLp.of_bound aestronglyMeasurable_id (max |x| |y|) ?_
  rw [ae_iff]
  have hsub : {z : ℝ | ¬ ‖id z‖ ≤ max |x| |y|} ⊆ ({x, y} : Set ℝ)ᶜ := by
    intro z hz
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hz ⊢
    refine ⟨fun hzx ↦ hz ?_, fun hzy ↦ hz ?_⟩
    · rw [hzx, id_eq, Real.norm_eq_abs]; exact le_max_left _ _
    · rw [hzy, id_eq, Real.norm_eq_abs]; exact le_max_right _ _
  refine measure_mono_null hsub ?_
  rw [bernoulliMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' x (by simp), Measure.dirac_apply' y (by simp)]
  simp

private lemma variance_bernoulliMeasure_real (x y : ℝ) (p : unitInterval) :
    variance id (bernoulliMeasure x y p) = (p : ℝ) * (1 - (p : ℝ)) * (x - y) ^ 2 := by
  have hmem := memLp_two_bernoulliMeasure_real x y p
  rw [variance_eq_integral hmem.aemeasurable, integral_bernoulliMeasure]
  simp only [id_eq]
  rw [integral_bernoulliMeasure]
  ring

private lemma triangularDisc_bernoulliMeasure_of_ne {y₁ y₂ : ℝ} (hne : y₁ ≠ y₂)
    (p q : unitInterval) :
    triangularDisc (bernoulliMeasure y₁ y₂ p) (bernoulliMeasure y₁ y₂ q) =
      ENNReal.ofReal
        (((p : ℝ) - (q : ℝ)) ^ 2 / (2 * ((p : ℝ) + (q : ℝ))) +
          ((1 - (p : ℝ)) - (1 - (q : ℝ))) ^ 2 / (2 * ((1 - (p : ℝ)) + (1 - (q : ℝ))))) := by
  let φ : Bool → ℝ := fun b ↦ bif b then y₁ else y₂
  have hφ_inj : Function.Injective φ := by
    intro b₁ b₂ hb
    cases b₁ <;> cases b₂ <;> simp only [φ, Bool.cond_true, Bool.cond_false] at hb
    · rfl
    · exact False.elim (hne hb.symm)
    · exact False.elim (hne hb)
    · rfl
  have hφ_meas : Measurable φ := measurable_of_countable φ
  have hpre (b : Bool) : φ ⁻¹' {φ b} = {b} := by
    ext b'; simp only [mem_preimage, mem_singleton_iff]; exact hφ_inj.eq_iff
  have hmapP : (bernoulliMeasure true false p).map φ = bernoulliMeasure y₁ y₂ p := by
    rw [map_bernoulliMeasure true false φ p]; rfl
  have hmapQ : (bernoulliMeasure true false q).map φ = bernoulliMeasure y₁ y₂ q := by
    rw [map_bernoulliMeasure true false φ q]; rfl
  set ξ : Measure ℝ := Measure.count.map φ
  have hξ_fin : IsFiniteMeasure ξ := Measure.isFiniteMeasure_map Measure.count φ
  have hac (μ : Measure Bool) : μ.map φ ≪ ξ := Measure.AbsolutelyContinuous.mk fun s hs hξs ↦ by
    rw [Measure.map_apply hφ_meas hs] at hξs ⊢
    have hemp : φ ⁻¹' s = ∅ := by
      by_contra hne_s
      obtain ⟨b, hb⟩ := Set.nonempty_iff_ne_empty.mpr hne_s
      have h1 : (1 : ℝ≥0∞) ≤ Measure.count (φ ⁻¹' s) :=
        (Measure.count_singleton b).symm.trans_le (measure_mono (singleton_subset_iff.mpr hb))
      exact one_ne_zero (le_antisymm (h1.trans_eq hξs) bot_le)
    simp [hemp]
  have hξb (b : Bool) : ξ {φ b} = 1 := by
    rw [Measure.map_apply hφ_meas (measurableSet_singleton _), hpre b, Measure.count_singleton]
  have hmapb (μ : Measure Bool) (b : Bool) : (μ.map φ) {φ b} = μ {b} := by
    rw [Measure.map_apply hφ_meas (measurableSet_singleton _), hpre b]
  have hrn (μ : Measure Bool) [IsProbabilityMeasure μ] (b : Bool) :
      (μ.map φ).rnDeriv ξ (φ b) = μ {b} := by
    rw [Measure.rnDeriv_eq_measure_singleton_div (by rw [hξb]; exact one_ne_zero)
      (by rw [hξb]; exact ENNReal.one_ne_top), hmapb, hξb, div_one]
  rw [← hmapP, ← hmapQ,
    triangularDisc_eq_lintegral
      (by rw [Measure.map_apply hφ_meas MeasurableSet.univ, Set.preimage_univ,
        measure_univ, measure_univ]) (hac _) (hac _),
    lintegral_map (by fun_prop) hφ_meas, lintegral_fintype]
  have hsum_eq : (∑ x : Bool,
      ENNReal.ofReal
          (let p_1 := ((bernoulliMeasure true false p).map φ |>.rnDeriv ξ (φ x)).toReal
           let q_1 := ((bernoulliMeasure true false q).map φ |>.rnDeriv ξ (φ x)).toReal
           (p_1 - q_1) ^ 2 / (2 * (p_1 + q_1))) *
        Measure.count {x}) =
      triangularDisc (bernoulliMeasure true false p) (bernoulliMeasure true false q) := by
    rw [triangularDisc_fintype _ _ (by rw [measure_univ, measure_univ])]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Measure.count_singleton, mul_one, hrn _ b, hrn _ b]
    rfl
  rw [hsum_eq, triangularDisc_bernoulliMeasure]

/-- **Eqs. (330–346) Sedrakyan equality derivation**: any two-point Bernoulli pair
`P = bernoulliMeasure (x₁ + mid) (x₂ + mid) p` and `Q = bernoulliMeasure (x₁ + mid) (x₂ + mid) q`
(with `mid = (m_P + m_Q) / 2`, `x₁ ≠ x₂`, `x₁ ≠ 0`, `x₂ ≠ 0`) in `𝒫[m_P, σ_P; m_Q, σ_Q]` attains
`Δ(P, Q) = s^2`. -/
theorem triangularDisc_twoPoint_eq_momentParamS_sq {mP σP mQ σQ x₁ x₂ : ℝ}
    (hx_ne : x₁ ≠ x₂) (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (p q : unitInterval)
    (hpq : (bernoulliMeasure (x₁ + (mP + mQ) / 2) (x₂ + (mP + mQ) / 2) p,
      bernoulliMeasure (x₁ + (mP + mQ) / 2) (x₂ + (mP + mQ) / 2) q) ∈
      momentConstraintSet mP σP mQ σQ) :
    (triangularDisc (bernoulliMeasure (x₁ + (mP + mQ) / 2) (x₂ + (mP + mQ) / 2) p)
      (bernoulliMeasure (x₁ + (mP + mQ) / 2) (x₂ + (mP + mQ) / 2) q)).toReal =
      (momentParamS mP σP mQ σQ) ^ 2 := by
  obtain ⟨_, _, _, _, hmP, hmQ, hσP, hσQ⟩ := (mem_momentConstraintSet).mp hpq
  set mid : ℝ := (mP + mQ) / 2
  set a : ℝ := mP - mQ
  set p₀ : ℝ := (p : ℝ)
  set q₀ : ℝ := (q : ℝ)
  have hp_mean : p₀ * (x₁ - x₂) + x₂ = a / 2 := by
    rw [integral_bernoulliMeasure] at hmP
    simp only [smul_eq_mul] at hmP
    dsimp [p₀, a, mid] at hmP ⊢
    linarith
  have hq_mean : q₀ * (x₁ - x₂) + x₂ = -a / 2 := by
    rw [integral_bernoulliMeasure] at hmQ
    simp only [smul_eq_mul] at hmQ
    dsimp [q₀, a, mid] at hmQ ⊢
    linarith
  -- Eq. (337): sum relations
  have hsum1 : (p₀ + q₀) * (x₁ - x₂) + 2 * x₂ = 0 := by
    linear_combination hp_mean + hq_mean
  have hsum2 : (1 - p₀ + (1 - q₀)) * (x₂ - x₁) + 2 * x₁ = 0 := by
    linear_combination hsum1
  have hpq_ne : p₀ + q₀ ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_add] at hsum1
    exact hx₂ (by linarith)
  have h1pq_ne : 1 - p₀ + (1 - q₀) ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_add] at hsum2
    exact hx₁ (by linarith)
  -- Eq. (339) and Eq. (341): Sedrakyan proportionality constant `c`
  set c : ℝ := (p₀ - q₀) * (x₂ - x₁) / (2 * x₁ * x₂)
  have hprop1 : p₀ - q₀ = c * (p₀ + q₀) * x₁ := by
    have hrel : (p₀ + q₀) * (x₂ - x₁) = 2 * x₂ := by linear_combination -hsum1
    dsimp [c]
    symm
    calc (p₀ - q₀) * (x₂ - x₁) / (2 * x₁ * x₂) * (p₀ + q₀) * x₁
        = (p₀ - q₀) * ((p₀ + q₀) * (x₂ - x₁)) * x₁ / (2 * x₁ * x₂) := by ring
      _ = (p₀ - q₀) * (2 * x₂) * x₁ / (2 * x₁ * x₂) := by rw [hrel]
      _ = p₀ - q₀ := by field_simp [hx₁, hx₂]
  have hprop2 : (1 - p₀) - (1 - q₀) = c * (1 - p₀ + (1 - q₀)) * x₂ := by
    have hrel : (1 - p₀ + (1 - q₀)) * (x₂ - x₁) = -2 * x₁ := by linear_combination hsum2
    dsimp [c]
    symm
    calc (p₀ - q₀) * (x₂ - x₁) / (2 * x₁ * x₂) * (1 - p₀ + (1 - q₀)) * x₂
        = (p₀ - q₀) * ((1 - p₀ + (1 - q₀)) * (x₂ - x₁)) * x₂ / (2 * x₁ * x₂) := by ring
      _ = (p₀ - q₀) * (-2 * x₁) * x₂ / (2 * x₁ * x₂) := by rw [hrel]
      _ = (1 - p₀) - (1 - q₀) := by field_simp [hx₁, hx₂]; ring
  -- Second moments around `mid`
  have hp_m2 : p₀ * x₁ ^ 2 + (1 - p₀) * x₂ ^ 2 = σP ^ 2 + (a / 2) ^ 2 := by
    rw [variance_bernoulliMeasure_real] at hσP
    change p₀ * (1 - p₀) * (x₁ + mid - (x₂ + mid)) ^ 2 = σP ^ 2 at hσP
    have hp_m : p₀ * x₁ + (1 - p₀) * x₂ = a / 2 := by linear_combination hp_mean
    linear_combination hσP + (a / 2 + (p₀ * x₁ + (1 - p₀) * x₂)) * hp_m
  have hq_m2 : q₀ * x₁ ^ 2 + (1 - q₀) * x₂ ^ 2 = σQ ^ 2 + (a / 2) ^ 2 := by
    rw [variance_bernoulliMeasure_real] at hσQ
    change q₀ * (1 - q₀) * (x₁ + mid - (x₂ + mid)) ^ 2 = σQ ^ 2 at hσQ
    have hq_m : q₀ * x₁ + (1 - q₀) * x₂ = -a / 2 := by linear_combination hq_mean
    linear_combination hσQ + (-a / 2 + (q₀ * x₁ + (1 - q₀) * x₂)) * hq_m
  have hv_sum : 2 * (p₀ + q₀) * x₁ ^ 2 + 2 * (1 - p₀ + (1 - q₀)) * x₂ ^ 2 =
      2 * (σP ^ 2 + σQ ^ 2) + a ^ 2 := by
    linear_combination 2 * hp_m2 + 2 * hq_m2
  have hu_sum : (p₀ - q₀) * x₁ + ((1 - p₀) - (1 - q₀)) * x₂ = a := by
    linear_combination hp_mean - hq_mean
  -- Eq. (345): evaluate `Δ(P, Q)` via Sedrakyan equality
  have hy_ne : x₁ + mid ≠ x₂ + mid := fun h ↦ hx_ne (add_right_cancel h)
  rw [triangularDisc_bernoulliMeasure_of_ne hy_ne p q]
  have hnn : 0 ≤ (p₀ - q₀) ^ 2 / (2 * (p₀ + q₀)) +
      ((1 - p₀) - (1 - q₀)) ^ 2 / (2 * (1 - p₀ + (1 - q₀))) := by
    have hp0 : 0 ≤ p₀ := p.2.1
    have hq0 : 0 ≤ q₀ := q.2.1
    have hp1 : 0 ≤ 1 - p₀ := sub_nonneg.mpr p.2.2
    have hq1 : 0 ≤ 1 - q₀ := sub_nonneg.mpr q.2.2
    positivity
  change (ENNReal.ofReal ((p₀ - q₀) ^ 2 / (2 * (p₀ + q₀)) +
    ((1 - p₀) - (1 - q₀)) ^ 2 / (2 * (1 - p₀ + (1 - q₀))))).toReal = _
  rw [ENNReal.toReal_ofReal hnn]
  have hrewrite : (p₀ - q₀) ^ 2 / (2 * (p₀ + q₀)) +
      ((1 - p₀) - (1 - q₀)) ^ 2 / (2 * (1 - p₀ + (1 - q₀))) =
      ((p₀ - q₀) * x₁) ^ 2 / (2 * (p₀ + q₀) * x₁ ^ 2) +
        (((1 - p₀) - (1 - q₀)) * x₂) ^ 2 / (2 * (1 - p₀ + (1 - q₀)) * x₂ ^ 2) := by
    field_simp [hx₁, hx₂, hpq_ne, h1pq_ne]
  have hsed_eq : ((p₀ - q₀) * x₁) ^ 2 / (2 * (p₀ + q₀) * x₁ ^ 2) +
      (((1 - p₀) - (1 - q₀)) * x₂) ^ 2 / (2 * (1 - p₀ + (1 - q₀)) * x₂ ^ 2) =
      (c / 2) * ((p₀ - q₀) * x₁ + ((1 - p₀) - (1 - q₀)) * x₂) := by
    calc ((p₀ - q₀) * x₁) ^ 2 / (2 * (p₀ + q₀) * x₁ ^ 2) +
          (((1 - p₀) - (1 - q₀)) * x₂) ^ 2 / (2 * (1 - p₀ + (1 - q₀)) * x₂ ^ 2)
        = (c * (p₀ + q₀) * x₁ * x₁) ^ 2 / (2 * (p₀ + q₀) * x₁ ^ 2) +
            (c * (1 - p₀ + (1 - q₀)) * x₂ * x₂) ^ 2 / (2 * (1 - p₀ + (1 - q₀)) * x₂ ^ 2) := by
          rw [← hprop1, ← hprop2]
      _ = (c / 2) * (c * (p₀ + q₀) * x₁ * x₁ + c * (1 - p₀ + (1 - q₀)) * x₂ * x₂) := by
          field_simp [hx₁, hx₂, hpq_ne, h1pq_ne]
      _ = (c / 2) * ((p₀ - q₀) * x₁ + ((1 - p₀) - (1 - q₀)) * x₂) := by
          rw [← hprop1, ← hprop2]
  have hden_eq : (c / 2) * (2 * (p₀ + q₀) * x₁ ^ 2 + 2 * (1 - p₀ + (1 - q₀)) * x₂ ^ 2) =
      (p₀ - q₀) * x₁ + ((1 - p₀) - (1 - q₀)) * x₂ := by
    calc (c / 2) * (2 * (p₀ + q₀) * x₁ ^ 2 + 2 * (1 - p₀ + (1 - q₀)) * x₂ ^ 2)
        = c * (p₀ + q₀) * x₁ * x₁ + c * (1 - p₀ + (1 - q₀)) * x₂ * x₂ := by ring
      _ = (p₀ - q₀) * x₁ + ((1 - p₀) - (1 - q₀)) * x₂ := by rw [← hprop1, ← hprop2]
  have hden_pos : 0 < 2 * (σP ^ 2 + σQ ^ 2) + a ^ 2 := by
    have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
    by_cases ha0 : a = 0
    · rw [ha0] at hv_sum
      have hp0 : 0 ≤ p₀ := p.2.1
      have hq0 : 0 ≤ q₀ := q.2.1
      have hp1 : 0 ≤ 1 - p₀ := sub_nonneg.mpr p.2.2
      have hq1 : 0 ≤ 1 - q₀ := sub_nonneg.mpr q.2.2
      have hx1_sq : 0 < x₁ ^ 2 := sq_pos_of_ne_zero hx₁
      have hx2_sq : 0 < x₂ ^ 2 := sq_pos_of_ne_zero hx₂
      have hv_pos : 0 < 2 * (p₀ + q₀) * x₁ ^ 2 + 2 * (1 - p₀ + (1 - q₀)) * x₂ ^ 2 := by
        have h1 : 0 < p₀ + q₀ := lt_of_le_of_ne (by positivity) hpq_ne.symm
        positivity
      linarith
    · positivity
  rw [hrewrite, hsed_eq, hu_sum, momentParamS_def, div_pow, sq_abs, Real.sq_sqrt hden_pos.le]
  rw [hu_sum, hv_sum] at hden_eq
  rw [eq_div_iff hden_pos.ne']
  calc (c / 2) * a * (2 * (σP ^ 2 + σQ ^ 2) + a ^ 2)
      = ((c / 2) * (2 * (σP ^ 2 + σQ ^ 2) + a ^ 2)) * a := by ring
    _ = a * a := by rw [hden_eq]
    _ = a ^ 2 := by ring

/-- **Explicit Nishiyama (2020) two-point existence & attainment (`m_P ≠ m_Q`, eqs. 330–346)**:
whenever `m_P ≠ m_Q`, solving `t^2 - ((σ_P^2 - σ_Q^2) / a) t - (2(σ_P^2 + σ_Q^2) + a^2) / 4 = 0`
yields explicit `x₁ < 0 < x₂` and `p, q : unitInterval` such that the two-point pair
`(P, Q)` belongs to `𝒫[m_P, σ_P; m_Q, σ_Q]` and attains `Δ(P, Q) = s^2`. -/
theorem exists_twoPoint_triangularDisc_eq_momentParamS_sq {mP σP mQ σQ : ℝ}
    (hne : mP ≠ mQ) :
    ∃ (x₁ x₂ : ℝ) (p q : unitInterval),
      x₁ < 0 ∧ 0 < x₂ ∧
      (bernoulliMeasure (x₁ + (mP + mQ) / 2) (x₂ + (mP + mQ) / 2) p,
        bernoulliMeasure (x₁ + (mP + mQ) / 2) (x₂ + (mP + mQ) / 2) q) ∈
        momentConstraintSet mP σP mQ σQ ∧
      triangularDisc (bernoulliMeasure (x₁ + (mP + mQ) / 2) (x₂ + (mP + mQ) / 2) p)
        (bernoulliMeasure (x₁ + (mP + mQ) / 2) (x₂ + (mP + mQ) / 2) q) =
        ENNReal.ofReal ((momentParamS mP σP mQ σQ) ^ 2) := by
  set a : ℝ := mP - mQ
  have ha_ne : a ≠ 0 := sub_ne_zero.mpr hne
  have ha2_pos : 0 < a ^ 2 := sq_pos_of_ne_zero ha_ne
  set mid : ℝ := (mP + mQ) / 2
  set B : ℝ := (σP ^ 2 - σQ ^ 2) / a
  set C : ℝ := (2 * (σP ^ 2 + σQ ^ 2) + a ^ 2) / 4
  have hC_pos : 0 < C := by dsimp [C]; positivity
  set D : ℝ := B ^ 2 + 4 * C
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hD_sq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_pos.le
  set x₁ : ℝ := (B - Real.sqrt D) / 2
  set x₂ : ℝ := (B + Real.sqrt D) / 2
  have hx₁_neg : x₁ < 0 := by
    dsimp [x₁]
    have hlt : B < Real.sqrt D := by
      rcases le_or_gt B 0 with hB | hB
      · exact hB.trans_lt (Real.sqrt_pos.mpr hD_pos)
      · rw [← Real.sqrt_sq hB.le]
        exact Real.sqrt_lt_sqrt (sq_nonneg B) (by dsimp [D]; linarith)
    linarith
  have hx₂_pos : 0 < x₂ := by
    dsimp [x₂]
    have hlt : -B < Real.sqrt D := by
      rcases le_or_gt (-B) 0 with hB | hB
      · exact hB.trans_lt (Real.sqrt_pos.mpr hD_pos)
      · rw [← Real.sqrt_sq hB.le]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (by dsimp [D]; nlinarith)
    linarith
  have hx_ne : x₁ ≠ x₂ := by linarith
  have hdiff : x₁ - x₂ = -Real.sqrt D := by dsimp [x₁, x₂]; ring
  have hdiff_neg : x₁ - x₂ < 0 := by rw [hdiff]; linarith [Real.sqrt_pos.mpr hD_pos]
  -- Quadratic factorization `(t - x₁) * (t - x₂) = t^2 - B * t - C`
  have hquad_fac : ∀ t : ℝ, (t - x₁) * (t - x₂) = t ^ 2 - B * t - C := by
    intro t
    have h1 : (t - x₁) * (t - x₂) = t ^ 2 - B * t + (B ^ 2 - Real.sqrt D ^ 2) / 4 := by
      dsimp [x₁, x₂]; ring
    rw [h1, hD_sq]
    dsimp [D]; ring
  have hquad_pos : (a / 2 - x₁) * (a / 2 - x₂) = -σP ^ 2 := by
    rw [hquad_fac]
    dsimp [B, C]
    field_simp [ha_ne]; ring
  have hquad_neg : (-a / 2 - x₁) * (-a / 2 - x₂) = -σQ ^ 2 := by
    rw [hquad_fac]
    dsimp [B, C]
    field_simp [ha_ne]; ring
  have hx₁_le_pos : x₁ ≤ a / 2 := by
    by_contra hlt
    push Not at hlt
    have h1 : a / 2 - x₁ < 0 := by linarith
    have h2 : a / 2 - x₂ < 0 := by linarith
    nlinarith [sq_nonneg σP]
  have hpos_le_x₂ : a / 2 ≤ x₂ := by
    by_contra hlt
    push Not at hlt
    have h1 : 0 < a / 2 - x₁ := by linarith
    have h2 : 0 < a / 2 - x₂ := by linarith
    nlinarith [sq_nonneg σP]
  have hx₁_le_neg : x₁ ≤ -a / 2 := by
    by_contra hlt
    push Not at hlt
    have h1 : -a / 2 - x₁ < 0 := by linarith
    have h2 : -a / 2 - x₂ < 0 := by linarith
    nlinarith [sq_nonneg σQ]
  have hneg_le_x₂ : -a / 2 ≤ x₂ := by
    by_contra hlt
    push Not at hlt
    have h1 : 0 < -a / 2 - x₁ := by linarith
    have h2 : 0 < -a / 2 - x₂ := by linarith
    nlinarith [sq_nonneg σQ]
  let p₀ : ℝ := (a / 2 - x₂) / (x₁ - x₂)
  let q₀ : ℝ := (-a / 2 - x₂) / (x₁ - x₂)
  have hp₀_mem : p₀ ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp [p₀]
    refine ⟨div_nonneg_iff.mpr (Or.inr ⟨by linarith, hdiff_neg.le⟩), ?_⟩
    rw [div_le_one_of_neg hdiff_neg]
    linarith
  have hq₀_mem : q₀ ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp [q₀]
    refine ⟨div_nonneg_iff.mpr (Or.inr ⟨by linarith, hdiff_neg.le⟩), ?_⟩
    rw [div_le_one_of_neg hdiff_neg]
    linarith
  let p : unitInterval := ⟨p₀, hp₀_mem⟩
  let q : unitInterval := ⟨q₀, hq₀_mem⟩
  have hmem : (bernoulliMeasure (x₁ + mid) (x₂ + mid) p,
      bernoulliMeasure (x₁ + mid) (x₂ + mid) q) ∈ momentConstraintSet mP σP mQ σQ := by
    rw [mem_momentConstraintSet]
    refine ⟨inferInstance, inferInstance,
      memLp_two_bernoulliMeasure_real _ _ _, memLp_two_bernoulliMeasure_real _ _ _, ?_, ?_, ?_, ?_⟩
    · rw [integral_bernoulliMeasure]
      simp only [smul_eq_mul]
      change p₀ * (x₁ + mid) + (1 - p₀) * (x₂ + mid) = mP
      have hp_lin : p₀ * (x₁ - x₂) = a / 2 - x₂ := div_mul_cancel₀ _ hdiff_neg.ne
      dsimp [a, mid] at hp_lin ⊢
      linarith
    · rw [integral_bernoulliMeasure]
      simp only [smul_eq_mul]
      change q₀ * (x₁ + mid) + (1 - q₀) * (x₂ + mid) = mQ
      have hq_lin : q₀ * (x₁ - x₂) = -a / 2 - x₂ := div_mul_cancel₀ _ hdiff_neg.ne
      dsimp [a, mid] at hq_lin ⊢
      linarith
    · rw [variance_bernoulliMeasure_real]
      change p₀ * (1 - p₀) * (x₁ + mid - (x₂ + mid)) ^ 2 = σP ^ 2
      have h1mp : 1 - p₀ = (x₁ - a / 2) / (x₁ - x₂) := by
        dsimp [p₀]; field_simp [hdiff_neg.ne]; ring
      rw [h1mp]
      dsimp [p₀]
      have hvar_alg : ((a / 2 - x₂) / (x₁ - x₂)) * ((x₁ - a / 2) / (x₁ - x₂)) *
          (x₁ + mid - (x₂ + mid)) ^ 2 = -((a / 2 - x₁) * (a / 2 - x₂)) := by
        field_simp [hdiff_neg.ne]; ring
      rw [hvar_alg, hquad_pos]; ring
    · rw [variance_bernoulliMeasure_real]
      change q₀ * (1 - q₀) * (x₁ + mid - (x₂ + mid)) ^ 2 = σQ ^ 2
      have h1mq : 1 - q₀ = (x₁ - (-a / 2)) / (x₁ - x₂) := by
        dsimp [q₀]; field_simp [hdiff_neg.ne]; ring
      rw [h1mq]
      dsimp [q₀]
      have hvar_alg : ((-a / 2 - x₂) / (x₁ - x₂)) * ((x₁ - (-a / 2)) / (x₁ - x₂)) *
          (x₁ + mid - (x₂ + mid)) ^ 2 = -((-a / 2 - x₁) * (-a / 2 - x₂)) := by
        field_simp [hdiff_neg.ne]; ring
      rw [hvar_alg, hquad_neg]; ring
  have heq_toReal :=
    triangularDisc_twoPoint_eq_momentParamS_sq hx_ne hx₁_neg.ne hx₂_pos.ne' p q hmem
  have heq_enn : triangularDisc (bernoulliMeasure (x₁ + mid) (x₂ + mid) p)
      (bernoulliMeasure (x₁ + mid) (x₂ + mid) q) =
      ENNReal.ofReal ((momentParamS mP σP mQ σQ) ^ 2) := by
    rw [← ENNReal.ofReal_toReal (triangularDisc_ne_top _ _), heq_toReal]
  exact ⟨x₁, x₂, p, q, hx₁_neg, hx₂_pos, hmem, heq_enn⟩

/-- **Exact minimum of triangular discrimination on `𝒫[m_P, σ_P; m_Q, σ_Q]`** whenever
`m_P ≠ m_Q` or `σ_P = σ_Q`:
`min_{(P,Q) ∈ 𝒫[m_P, σ_P; m_Q, σ_Q]} Δ(P, Q) = s^2`. -/
theorem sInf_triangularDisc_momentConstraintSet_eq {mP σP mQ σQ : ℝ}
    (h : mP ≠ mQ ∨ σP = σQ) :
    sInf {v : ℝ≥0∞ | ∃ pq ∈ momentConstraintSet mP σP mQ σQ, v = triangularDisc pq.1 pq.2} =
      ENNReal.ofReal ((momentParamS mP σP mQ σQ) ^ 2) := by
  apply le_antisymm
  · rcases h with hne | rfl
    · obtain ⟨x₁, x₂, p, q, _, _, hmem, heq⟩ :=
        exists_twoPoint_triangularDisc_eq_momentParamS_sq (σP := σP) (σQ := σQ) hne
      exact sInf_le ⟨_, hmem, heq.symm⟩
    · by_cases hm : mP = mQ
      · subst hm
        refine sInf_le ⟨(lemma3MeasureLeft mP σP mP, lemma3MeasureRight mP σP mP),
          lemma3Measure_mem_momentConstraintSet mP σP mP, ?_⟩
        have hr0 : momentParamR mP σP mP = 0 := by simp [momentParamR_def]
        have hwl0 : binaryWeightLeft 0 = binaryWeightRight 0 := by
          apply Subtype.ext
          rw [binaryWeightLeft_coe_of_mem_Icc ⟨le_rfl, zero_le_one⟩,
            binaryWeightRight_coe_of_mem_Icc ⟨le_rfl, zero_le_one⟩]
          norm_num
        have hlr : lemma3MeasureLeft mP σP mP = lemma3MeasureRight mP σP mP := by
          rw [lemma3MeasureLeft_def, lemma3MeasureRight_def, hr0, hwl0]
        rw [hlr, triangularDisc_self, momentParamS_eq_momentParamR, hr0]
        simp
      · obtain ⟨x₁, x₂, p, q, _, _, hmem, heq⟩ :=
          exists_twoPoint_triangularDisc_eq_momentParamS_sq (σP := σP) (σQ := σP) hm
        exact sInf_le ⟨_, hmem, heq.symm⟩
  · exact sInf_triangularDisc_momentConstraintSet_ge mP σP mQ σQ

/-- **Boundary non-attainment when `m_P = m_Q` and `σ_P^2 ≠ σ_Q^2`**: in this regime `s = 0`,
yet every `(P, Q) ∈ 𝒫[m_P, σ_P; m_P, σ_Q]` has distinct variances (`P ≠ Q`) and hence strictly
positive triangular discrimination `0 < Δ(P, Q)`. Moreover, `𝒫[0, 1; 0, 2]` is nonempty. -/
theorem not_exists_triangularDisc_eq_momentParamS_sq_of_eq_mean_ne_var {m σP σQ : ℝ}
    (hvar : σP ^ 2 ≠ σQ ^ 2) :
    (∀ (P Q : Measure ℝ), (P, Q) ∈ momentConstraintSet m σP m σQ →
      ENNReal.ofReal ((momentParamS m σP m σQ) ^ 2) < triangularDisc P Q) ∧
    (∃ (P Q : Measure ℝ), (P, Q) ∈ momentConstraintSet 0 1 0 2) := by
  refine ⟨fun P Q hpq ↦ ?_, ?_⟩
  · obtain ⟨hP, hQ, _, _, _, _, hσP, hσQ⟩ := (mem_momentConstraintSet).mp hpq
    simp only [momentParamS_def, sub_self, abs_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, ENNReal.ofReal_zero]
    refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
    have hPQ : P = Q := (triangularDisc_eq_zero_iff (by rw [measure_univ, measure_univ])).mp h0
    rw [hPQ, hσQ] at hσP
    exact hvar hσP.symm
  · let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    refine ⟨bernoulliMeasure (-1) 1 half, bernoulliMeasure (-2) 2 half, ?_⟩
    rw [mem_momentConstraintSet]
    refine ⟨inferInstance, inferInstance,
      memLp_two_bernoulliMeasure_real _ _ _, memLp_two_bernoulliMeasure_real _ _ _, ?_, ?_, ?_, ?_⟩
    · rw [integral_bernoulliMeasure]; dsimp [half]; norm_num
    · rw [integral_bernoulliMeasure]; dsimp [half]; norm_num
    · rw [variance_bernoulliMeasure_real]; dsimp [half]; norm_num
    · rw [variance_bernoulliMeasure_real]; dsimp [half]; norm_num

end MomentTriangularDiscrimination

end Papers.arxiv_2210_09571
