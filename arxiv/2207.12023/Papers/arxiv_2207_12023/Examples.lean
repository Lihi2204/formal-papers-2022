module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Ernö Csetnek, Mikhail A.
   Karapetyants, "A fast continuous time approach for non-smooth convex optimization with time
   scaling and Tikhonov regularization", arXiv:2207.12023, https://arxiv.org/abs/2207.12023.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Papers.arxiv_2207_12023.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2207_12023.EnergyQLyapunov
import Papers.arxiv_2207_12023.FastRates
import Papers.arxiv_2207_12023.FastRatesLittleO
import Papers.arxiv_2207_12023.ParameterSettings
import Papers.arxiv_2207_12023.StrongConvergence
import Papers.arxiv_2207_12023.WellPosedness

/-!
# Section 6 Examples and Joint Infinite-Dimensional Non-Vacuity Witnesses for `arxiv-2207.12023`

Concrete Section 6 objective functions and joint non-vacuity witnesses for
Csetnek–Karapetyants (`arXiv:2207.12023`):

1. Section 6.1 scalar objective `phiEx1 x = |x| + x^2 / 2` (`argminSet = {0}`, `optimalValue = 0`,
   `minNormMinimizer = 0`) jointly instantiating global well-posedness
   (`existsUnique_strongGlobalSolution`), Theorem `Th_0` (`fastRates_bigO_and_integrability`),
   and Theorem `Th_1` (`fastRates_littleO`)
   for `t₀ = 7 / 5`, `α = 10`, `β = 1`, `λ(t) = 1`, `b(t) = t`, `ε(t) = t⁻³`, `x₀ = 10`, `dx₀ = 0`.
2. General Hilbert-space distance-excess functional `normExcess x = max (‖x‖ - 1) 0` and its
   scalar piecewise specialization `phiEx2` from Section 6.2 (`argminSet = closedBall 0 1`,
   `optimalValue = 0`, `minNormMinimizer = 0`), jointly instantiating Theorem `Str_conv` (`α = 6`,
   `b(t) = t^(7/10)`, `ε(t) = t^(-3/2)`, `λ(t) = 1 - 1 / t`) and Theorem `Str_conv_1` (`α = 3`,
   `b(t) = 2`, `ε(t) = t^(-3/2)`, `λ(t) = 1 - 1 / t`).
3. An explicit infinite-dimensional real Hilbert-space witness on `lp (fun _ : ℕ ↦ ℝ) 2`
   (`¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2)`) jointly satisfying well-posedness, fast
   little-`o` convergence (`Th_1`), and strong convergence (`Str_conv` and `Str_conv_1`) on
   `normExcess`.

## Main declarations

* `Papers.arxiv_2207_12023.phiEx1`: Section 6.1 objective `x ↦ |x| + x^2 / 2`.
* `Papers.arxiv_2207_12023.sec6_1_fastRates_witness`: joint Section 6.1 well-posedness and fast
  `O`/`o` convergence witness.
* `Papers.arxiv_2207_12023.normExcess`, `Papers.arxiv_2207_12023.phiEx2`: Hilbert-space norm
  excess functional and Section 6.2 scalar piecewise objective.
* `Papers.arxiv_2207_12023.sec6_2_strongConv_gt_three_witness`,
  `Papers.arxiv_2207_12023.sec6_2_strongConv_alpha_eq_three_witness`: Section 6.2 strong
  convergence witnesses for `α = 6` and `α = 3`.
* `Papers.arxiv_2207_12023.not_finiteDimensional_l2`,
  `Papers.arxiv_2207_12023.l2_normExcess_joint_witness`: infinite-dimensional `ℓ²(ℕ)` witness
  jointly satisfying all main theorems.

## Source correspondence

* `arXiv:2207.12023`, Section 6:
  * Section 6.1 (lines 1356–1427): `phiEx1`, `sec6_1_fastRates_witness`.
  * Section 6.2 (lines 1429–1493): `normExcess`, `phiEx2`, `sec6_2_strongConv_gt_three_witness`,
    `sec6_2_strongConv_alpha_eq_three_witness`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2207_12023

section Section6_1

/-- The Section 6.1 scalar objective `Φ(x) = |x| + x^2 / 2`. -/
@[expose] noncomputable def phiEx1 (x : ℝ) : EReal :=
  ((|x| + x ^ 2 / 2 : ℝ) : EReal)

theorem phiEx1_def (x : ℝ) : phiEx1 x = ((|x| + x ^ 2 / 2 : ℝ) : EReal) := rfl

@[simp, grind =]
theorem phiEx1_apply (x : ℝ) : phiEx1 x = ((|x| + x ^ 2 / 2 : ℝ) : EReal) := rfl

theorem isProper_phiEx1 : TauCeti.IsProper phiEx1 :=
  TauCeti.isProper_coe _

theorem convex_epigraph_phiEx1 : Convex ℝ {p : ℝ × ℝ | phiEx1 p.1 ≤ p.2} := by
  intro p hp q hq a b ha hb hab
  simp only [mem_ofPred_eq, phiEx1_apply, EReal.coe_le_coe_iff, Prod.smul_fst, smul_eq_mul,
    Prod.fst_add, Prod.smul_snd, Prod.snd_add] at hp hq ⊢
  have habs : |a * p.1 + b * q.1| ≤ a * |p.1| + b * |q.1| := by
    calc |a * p.1 + b * q.1| ≤ |a * p.1| + |b * q.1| := abs_add_le _ _
      _ = |a| * |p.1| + |b| * |q.1| := by rw [abs_mul, abs_mul]
      _ = a * |p.1| + b * |q.1| := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
  have hsq : (a * p.1 + b * q.1) ^ 2 / 2 ≤ a * (p.1 ^ 2 / 2) + b * (q.1 ^ 2 / 2) := by
    have hdiff : a * p.1 ^ 2 + b * q.1 ^ 2 - (a * p.1 + b * q.1) ^ 2 =
        a * b * (p.1 - q.1) ^ 2 := by
      have ha1 : a = 1 - b := by linarith
      rw [ha1]; ring
    nlinarith [sq_nonneg (p.1 - q.1), mul_nonneg ha hb]
  nlinarith

theorem lowerSemicontinuous_phiEx1 : LowerSemicontinuous phiEx1 :=
  (continuous_coe_real_ereal.comp
    (continuous_abs.add ((continuous_pow 2).div_const 2))).lowerSemicontinuous

theorem argminSet_phiEx1 : argminSet phiEx1 = {0} := by
  ext x
  rw [mem_argminSet_iff, mem_singleton_iff]
  constructor
  · intro hx
    have hx0 := hx 0
    simp only [phiEx1_apply, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, add_zero, EReal.coe_zero] at hx0
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hx0
    have habs0 : |x| = 0 := by linarith [abs_nonneg x, sq_nonneg x]
    exact abs_eq_zero.mp habs0
  · rintro rfl z
    simp only [phiEx1_apply, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, add_zero, EReal.coe_zero]
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
    positivity

theorem optimalValue_phiEx1 : optimalValue phiEx1 = 0 := by
  have h0 : (0 : ℝ) ∈ argminSet phiEx1 := by rw [argminSet_phiEx1]; exact mem_singleton 0
  have hcoe := coe_optimalValue_eq_apply isProper_phiEx1 h0
  simp only [phiEx1_apply, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, add_zero, EReal.coe_zero, EReal.coe_eq_zero] at hcoe
  exact hcoe

theorem minNormMinimizer_phiEx1
    (hne : (argminSet phiEx1).Nonempty := ⟨0, by rw [argminSet_phiEx1]; exact mem_singleton 0⟩) :
    minNormMinimizer convex_epigraph_phiEx1 lowerSemicontinuous_phiEx1 hne = 0 := by
  have h0 : (0 : ℝ) ∈ argminSet phiEx1 := by rw [argminSet_phiEx1]; exact mem_singleton 0
  exact (eq_minNormMinimizer_of_mem_argminSet_of_norm_le convex_epigraph_phiEx1
    lowerSemicontinuous_phiEx1 hne h0 (by simp)).symm

/-- Joint Section 6.1 non-vacuity witness on `phiEx1` (`Φ(x) = |x| + x^2 / 2`) with `t₀ = 7 / 5`,
`α = 10`, `β = 1`, `λ(t) = 1`, `b(t) = t`, `ε(t) = t⁻³`, `x₀ = 10`, `dx₀ = 0`: establishes global
existence/uniqueness together with all conclusions of `Th_0` and `Th_1`. -/
theorem sec6_1_fastRates_witness :
    let lam : ℝ → ℝ := fun _ ↦ 1
    let b : ℝ → ℝ := fun t ↦ 1 * t ^ (1 : ℝ)
    let eps : ℝ → ℝ := fun t ↦ 1 / t ^ (3 : ℝ)
    ∃ x : ℝ → ℝ,
      IsStrongGlobalSolution phiEx1 (7 / 5) 10 1 lam b eps 10 0 x ∧
        (∀ y : ℝ → ℝ,
          IsStrongGlobalSolution phiEx1 (7 / 5) 10 1 lam b eps 10 0 y →
            Set.EqOn y x (Ici (7 / 5))) ∧
        (fun t ↦ TauCeti.moreauEnvelope phiEx1 (lam t).toNNReal (x t)) =o[atTop]
          (fun t ↦ 1 / (t ^ 2 * b t)) ∧
        (fun t ↦ ‖derivWithin x (Ici (7 / 5)) t + (1 : ℝ) • moreauGrad phiEx1 (lam t) (x t)‖)
          =o[atTop] (fun t ↦ 1 / t) ∧
        (fun t ↦ (phiEx1 (TauCeti.proximalMap phiEx1 (lam t).toNNReal (x t))).toReal) =o[atTop]
          (fun t ↦ 1 / (t ^ 2 * b t)) ∧
        (fun t ↦ ‖TauCeti.proximalMap phiEx1 (lam t).toNNReal (x t) - x t‖) =o[atTop]
          (fun t ↦ Real.sqrt (lam t) / (t * Real.sqrt (b t))) ∧
        (fun t ↦ ‖moreauGrad phiEx1 (lam t) (x t)‖) =o[atTop]
          (fun t ↦ 1 / (t * Real.sqrt (b t * lam t))) ∧
        Bornology.IsBounded (x '' Ici (7 / 5)) ∧
        IntegrableOn (fun t ↦ t * ‖derivWithin x (Ici (7 / 5)) t‖ ^ 2) (Ici (7 / 5)) ∧
        IntegrableOn (fun t ↦ t * eps t * ‖x t‖ ^ 2) (Ici (7 / 5)) := by
  intro lam b eps
  have ht₀ : (0 : ℝ) < 7 / 5 := by norm_num
  have hlam_lb : ∃ lam₀ > 0, ∀ t ≥ (7 / 5 : ℝ), lam₀ ≤ lam t := ⟨1, zero_lt_one, fun _ _ ↦ le_rfl⟩
  have hlam_pos : ∀ t ≥ (7 / 5 : ℝ), 0 < lam t := fun _ _ ↦ zero_lt_one
  have hlam_mono : MonotoneOn lam (Ici (7 / 5)) := monotoneOn_const
  have hlam_diff : ∀ t ≥ (7 / 5 : ℝ), DifferentiableWithinAt ℝ lam (Ici (7 / 5)) t :=
    fun _ _ ↦ differentiableWithinAt_const 1
  have hb_mono : MonotoneOn b (Ici (7 / 5)) := monotoneOn_polyScale zero_le_one zero_le_one ht₀.le
  have hb_diff : ∀ t ≥ (7 / 5 : ℝ), DifferentiableWithinAt ℝ b (Ici (7 / 5)) t :=
    fun _ ht ↦ differentiableWithinAt_polyScale 1 1 ht₀ ht
  have heps_nonneg : ∀ t ≥ (7 / 5 : ℝ), 0 ≤ eps t :=
    fun _ ht ↦ (polyTikhonov_pos zero_lt_one ht₀ ht).le
  have heps_anti : AntitoneOn eps (Ici (7 / 5)) :=
    antitoneOn_polyTikhonov zero_le_one (by norm_num) ht₀
  have heps_diff : ∀ t ≥ (7 / 5 : ℝ), DifferentiableWithinAt ℝ eps (Ici (7 / 5)) t :=
    fun _ ht ↦ differentiableWithinAt_polyTikhonov 1 3 ht₀ ht
  have hparam := polynomial_fastRates_explicit_t0 (α := 10) (β := 1) (n := 1) (b₀ := 1)
    (eps₀ := 1) (d := 3) (t₀ := 7 / 5) (by norm_num) zero_le_one zero_le_one zero_lt_one zero_lt_one
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [Real.rpow_one]; norm_num)
    (by
      have hpow : ((7 / 5 : ℝ) ^ (1 + 1 : ℝ)) = 49 / 25 := by
        norm_num [show (1 + 1 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
      rw [hpow]; norm_num)
    (by rw [Real.rpow_one]; norm_num)
  obtain ⟨hA9, hIntT, hTbt, hA6⟩ := hparam
  obtain ⟨x, hx_sol, hx_uniq⟩ := existsUnique_strongGlobalSolution isProper_phiEx1
    convex_epigraph_phiEx1 lowerSemicontinuous_phiEx1 ht₀ zero_le_one hlam_lb hlam_mono hlam_diff
    hb_mono hb_diff heps_diff 10 0
  have hne : (argminSet phiEx1).Nonempty := ⟨0, by rw [argminSet_phiEx1]; exact mem_singleton 0⟩
  have hbigO := fastRates_bigO_and_integrability isProper_phiEx1 convex_epigraph_phiEx1
    lowerSemicontinuous_phiEx1 hne ht₀ (by norm_num) zero_le_one le_rfl hlam_pos hlam_mono hlam_diff
    hb_mono hb_diff heps_nonneg heps_anti heps_diff
    (condA6_imp_condA6_0 ht₀ (fun t ht ↦ (polyScale_pos zero_lt_one ht₀ ht).le) hA6)
    hA9 hIntT hTbt hx_sol
  have hextra := fastRates_extra_integrability isProper_phiEx1 convex_epigraph_phiEx1
    lowerSemicontinuous_phiEx1 hne ht₀ (by norm_num) zero_le_one le_rfl hlam_pos hlam_mono hlam_diff
    hb_mono hb_diff heps_nonneg heps_anti heps_diff hA9 hIntT hTbt hA6 hx_sol
  have hlittleO := fastRates_littleO isProper_phiEx1 convex_epigraph_phiEx1
    lowerSemicontinuous_phiEx1 hne ht₀ (by norm_num) zero_le_one le_rfl hlam_pos hlam_mono hlam_diff
    hb_mono hb_diff heps_nonneg heps_anti heps_diff hA9 hIntT hTbt hA6 hx_sol
  simp only [optimalValue_phiEx1, minNormMinimizer_phiEx1, sub_zero] at hbigO hlittleO
  exact ⟨x, hx_sol, hx_uniq, hlittleO.2.2.1, hlittleO.2.2.2.1, hlittleO.2.2.2.2.1,
    hlittleO.2.2.2.2.2.1, hlittleO.2.2.2.2.2.2, hextra.1, hextra.2.1, hbigO.2.2.2.1⟩

end Section6_1

section NormExcessAndSection6_2

/-- General Hilbert-space norm-excess functional `x ↦ max (‖x‖ - 1) 0`, specializing on `ℝ` to
the Section 6.2 objective `phiEx2`. -/
@[expose] noncomputable def normExcess {H : Type*} [NormedAddCommGroup H] (x : H) : EReal :=
  ((max (‖x‖ - 1) 0 : ℝ) : EReal)

theorem normExcess_def {H : Type*} [NormedAddCommGroup H] (x : H) :
    normExcess x = ((max (‖x‖ - 1) 0 : ℝ) : EReal) := rfl

@[simp, grind =]
theorem normExcess_apply {H : Type*} [NormedAddCommGroup H] (x : H) :
    normExcess x = ((max (‖x‖ - 1) 0 : ℝ) : EReal) := rfl

theorem isProper_normExcess {H : Type*} [NormedAddCommGroup H] :
    TauCeti.IsProper (normExcess (H := H)) :=
  TauCeti.isProper_coe _

theorem convex_epigraph_normExcess {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] :
    Convex ℝ {p : H × ℝ | normExcess p.1 ≤ p.2} := by
  intro p hp q hq a b ha hb hab
  simp only [mem_ofPred_eq, normExcess_apply, EReal.coe_le_coe_iff, Prod.smul_fst, Prod.fst_add,
    Prod.smul_snd, smul_eq_mul, Prod.snd_add] at hp hq ⊢
  have hp_nonneg : 0 ≤ p.2 := (le_max_right (‖p.1‖ - 1) 0).trans hp
  have hq_nonneg : 0 ≤ q.2 := (le_max_right (‖q.1‖ - 1) 0).trans hq
  have hp_norm : ‖p.1‖ - 1 ≤ p.2 := (le_max_left (‖p.1‖ - 1) 0).trans hp
  have hq_norm : ‖q.1‖ - 1 ≤ q.2 := (le_max_left (‖q.1‖ - 1) 0).trans hq
  refine max_le ?_ (add_nonneg (mul_nonneg ha hp_nonneg) (mul_nonneg hb hq_nonneg))
  calc ‖a • p.1 + b • q.1‖ - 1
      ≤ ‖a • p.1‖ + ‖b • q.1‖ - (a + b) := by linarith [norm_add_le (a • p.1) (b • q.1)]
    _ = a * (‖p.1‖ - 1) + b * (‖q.1‖ - 1) := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]; ring
    _ ≤ a * p.2 + b * q.2 := by nlinarith

theorem lowerSemicontinuous_normExcess {H : Type*} [NormedAddCommGroup H] :
    LowerSemicontinuous (normExcess (H := H)) :=
  (continuous_coe_real_ereal.comp
    ((continuous_norm.sub continuous_const).max continuous_const)).lowerSemicontinuous

theorem argminSet_normExcess {H : Type*} [NormedAddCommGroup H] :
    argminSet (normExcess (H := H)) = Metric.closedBall 0 1 := by
  ext x
  rw [mem_argminSet_iff, Metric.mem_closedBall, dist_zero_right]
  constructor
  · intro hx
    have hx0 := hx 0
    simp only [normExcess_apply, norm_zero, zero_sub, max_eq_right (by norm_num : (-1 : ℝ) ≤ 0),
      EReal.coe_zero] at hx0
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hx0
    linarith [le_max_left (‖x‖ - 1) 0]
  · intro hx z
    simp only [normExcess_apply, EReal.coe_le_coe_iff]
    rw [max_eq_right (sub_nonpos.mpr hx)]
    exact le_max_right _ _

theorem optimalValue_normExcess {H : Type*} [NormedAddCommGroup H] :
    optimalValue (normExcess (H := H)) = 0 := by
  have h0 : (0 : H) ∈ argminSet (normExcess (H := H)) := by
    rw [argminSet_normExcess, Metric.mem_closedBall, dist_zero_right, norm_zero]
    exact zero_le_one
  have hcoe := coe_optimalValue_eq_apply isProper_normExcess h0
  simp only [normExcess_apply, norm_zero, zero_sub, max_eq_right (by norm_num : (-1 : ℝ) ≤ 0),
    EReal.coe_zero, EReal.coe_eq_zero] at hcoe
  exact hcoe

theorem minNormMinimizer_normExcess {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (hne : (argminSet (normExcess (H := H))).Nonempty :=
      ⟨0, by rw [argminSet_normExcess]; simp⟩) :
    minNormMinimizer convex_epigraph_normExcess lowerSemicontinuous_normExcess hne = 0 := by
  have h0 : (0 : H) ∈ argminSet (normExcess (H := H)) := by
    rw [argminSet_normExcess]; simp
  exact (eq_minNormMinimizer_of_mem_argminSet_of_norm_le convex_epigraph_normExcess
    lowerSemicontinuous_normExcess hne h0 (by simp)).symm

/-- The Section 6.2 piecewise scalar objective `Φ(x) = |x - 1|` (`x > 1`), `0` (`x ∈ [-1, 1]`),
`|x + 1|` (`x < -1`). -/
@[expose] noncomputable def phiEx2 (x : ℝ) : EReal :=
  if 1 < x then ((|x - 1| : ℝ) : EReal)
  else if x < -1 then ((|x + 1| : ℝ) : EReal)
  else (0 : ℝ)

theorem phiEx2_def (x : ℝ) :
    phiEx2 x =
      if 1 < x then ((|x - 1| : ℝ) : EReal)
      else if x < -1 then ((|x + 1| : ℝ) : EReal)
      else (0 : ℝ) := rfl

theorem phiEx2_eq_normExcess : phiEx2 = (normExcess (H := ℝ)) := by
  ext x
  simp only [phiEx2, normExcess_apply, Real.norm_eq_abs]
  split_ifs with hgt hlt
  · have hpos : 0 ≤ |x| - 1 := by rw [abs_of_pos (zero_lt_one.trans hgt)]; linarith
    rw [max_eq_left hpos, abs_of_pos (zero_lt_one.trans hgt), abs_of_pos (sub_pos.mpr hgt)]
  · have hpos : 0 ≤ |x| - 1 := by rw [abs_of_neg (by linarith)]; linarith
    rw [max_eq_left hpos, abs_of_neg (by linarith), abs_of_neg (by linarith)]
    ring_nf
  · have hle : |x| ≤ 1 := abs_le.mpr ⟨not_lt.mp hlt, not_lt.mp hgt⟩
    rw [max_eq_right (sub_nonpos.mpr hle)]

theorem isProper_phiEx2 : TauCeti.IsProper phiEx2 := by
  rw [phiEx2_eq_normExcess]; exact isProper_normExcess

theorem convex_epigraph_phiEx2 : Convex ℝ {p : ℝ × ℝ | phiEx2 p.1 ≤ p.2} := by
  rw [phiEx2_eq_normExcess]; exact convex_epigraph_normExcess

theorem lowerSemicontinuous_phiEx2 : LowerSemicontinuous phiEx2 := by
  rw [phiEx2_eq_normExcess]; exact lowerSemicontinuous_normExcess

theorem argminSet_phiEx2 : argminSet phiEx2 = Icc (-1) 1 := by
  rw [phiEx2_eq_normExcess, argminSet_normExcess, Real.closedBall_eq_Icc]
  norm_num

theorem optimalValue_phiEx2 : optimalValue phiEx2 = 0 := by
  rw [phiEx2_eq_normExcess]; exact optimalValue_normExcess

theorem minNormMinimizer_phiEx2
    (hne : (argminSet phiEx2).Nonempty := ⟨0, by rw [argminSet_phiEx2]; norm_num⟩) :
    minNormMinimizer convex_epigraph_phiEx2 lowerSemicontinuous_phiEx2 hne = 0 := by
  have h0 : (0 : ℝ) ∈ argminSet phiEx2 := by rw [argminSet_phiEx2]; norm_num
  exact (eq_minNormMinimizer_of_mem_argminSet_of_norm_le convex_epigraph_phiEx2
    lowerSemicontinuous_phiEx2 hne h0 (by simp)).symm

end NormExcessAndSection6_2

section TailAndLambdaHelpers

private theorem lamInv_monotoneOn : MonotoneOn (fun t : ℝ ↦ 1 - 1 / t) (Ici 1) := by
  intro r hr s hs hrs
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hdiv : 1 / s ≤ 1 / r := one_div_le_one_div_of_le hr_pos hrs
  linarith

private theorem lamInv_bounds {t : ℝ} (ht : 2 ≤ t) :
    1 / 2 ≤ 1 - 1 / t ∧ 1 - 1 / t ≤ 1 := by
  have hpos : 0 < t := by linarith
  have h1 : 0 ≤ 1 / t := by positivity
  have h2 : 1 / t ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) ht
  exact ⟨by linarith, by linarith⟩

private theorem lamInv_differentiableWithinAt {T t : ℝ} (hT : 2 ≤ T) (ht : T ≤ t) :
    DifferentiableWithinAt ℝ (fun s : ℝ ↦ 1 - 1 / s) (Ici T) t := by
  have ht_ne : t ≠ 0 := by linarith
  exact ((differentiableAt_const 1).sub
    ((differentiableAt_const 1).div differentiableAt_id ht_ne)).differentiableWithinAt

private theorem condIntT0_mono_start {t₀ T : ℝ} {b eps : ℝ → ℝ} (hT : t₀ ≤ T)
    (h : condIntT0 t₀ b eps) : condIntT0 T b eps :=
  (condIntT0_iff.mp h).mono_set (Ici_subset_Ici.mpr hT)

private theorem condA9_mono_start {t₀ T β a : ℝ} {eps : ℝ → ℝ} (hT : t₀ ≤ T)
    (heps_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ eps (Ici t₀) t)
    (h : condA9 t₀ β a eps) : condA9 T β a eps := by
  intro t ht
  rw [derivWithin_Ici_eq_of_le hT ht heps_diff]
  exact condA9_iff.mp h t (hT.trans ht)

private theorem condA6_0_mono_start {t₀ T α β : ℝ} {b : ℝ → ℝ} (hT : t₀ ≤ T)
    (hb_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ b (Ici t₀) t)
    (h : condA6_0 t₀ α β b) : condA6_0 T α β b := by
  intro t ht
  rw [derivWithin_Ici_eq_of_le hT ht hb_diff]
  exact condA6_0_iff.mp h t (hT.trans ht)

private theorem condA10_mono_start {t₀ T α β : ℝ} {b : ℝ → ℝ} (hT : t₀ ≤ T)
    (hb_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ b (Ici t₀) t)
    (h : condA10 t₀ α β b) : condA10 T α β b := by
  intro t ht
  rw [derivWithin_Ici_eq_of_le hT ht hb_diff]
  exact condA10_iff.mp h t (hT.trans ht)

private theorem condA3_mono_start {t₀ T α β : ℝ} {lam b : ℝ → ℝ} (hT : t₀ ≤ T)
    (hlam_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ lam (Ici t₀) t)
    (h : condA3 t₀ α β lam b) : condA3 T α β lam b := by
  intro t ht
  rw [derivWithin_Ici_eq_of_le hT ht hlam_diff]
  exact condA3_iff.mp h t (hT.trans ht)

private theorem condA3_3_mono_start {t₀ T β bVal : ℝ} {lam : ℝ → ℝ} (hT : t₀ ≤ T)
    (hlam_diff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ lam (Ici t₀) t)
    (h : condA3_3 t₀ β bVal lam) : condA3_3 T β bVal lam := by
  intro t ht
  rw [derivWithin_Ici_eq_of_le hT ht hlam_diff]
  exact condA3_3_iff.mp h t (hT.trans ht)

private theorem condA5_mono_start {t₀ T α β : ℝ} {eps : ℝ → ℝ} (ht₀ : 0 < t₀) (hT : t₀ ≤ T)
    (hβ : 0 ≤ β) (heps_pos : ∀ t ≥ t₀, 0 < eps t)
    (heps_cont : ContinuousOn eps (Ici t₀))
    (h : condA5 t₀ α β eps) : condA5 T α β eps := by
  rw [condA5_iff]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (condA5_iff.mp h) ?_ ?_
  · filter_upwards [eventually_ge_atTop T] with t ht
    have ht_pos : 0 < t := (ht₀.trans_le hT).trans_le ht
    refine mul_nonneg (div_nonneg hβ (mul_nonneg (Real.rpow_nonneg ht_pos.le _)
      (heps_pos t (hT.trans ht)).le)) (intervalIntegral.integral_nonneg ht fun s hs ↦ ?_)
    exact mul_nonneg (Real.rpow_nonneg ((ht₀.trans_le hT).trans_le hs.1).le _) (sq_nonneg _)
  · filter_upwards [eventually_ge_atTop T] with t ht
    have ht_pos : 0 < t := (ht₀.trans_le hT).trans_le ht
    have hcoeff_nn : 0 ≤ β / (t ^ (α / 3 + 1) * eps t) :=
      div_nonneg hβ (mul_nonneg (Real.rpow_nonneg ht_pos.le _) (heps_pos t (hT.trans ht)).le)
    refine mul_le_mul_of_nonneg_left ?_ hcoeff_nn
    have hint_t0T : IntervalIntegrable (fun s ↦ s ^ (α / 3 + 1) * eps s ^ 2) volume t₀ T :=
      ((ContinuousOn.rpow_const continuousOn_id
        fun s hs ↦ Or.inl (ht₀.trans_le hs).ne').mul (heps_cont.pow 2) |>.mono
        (uIcc_of_le hT ▸ fun _ hs ↦ hs.1)).intervalIntegrable
    have hint_Tt : IntervalIntegrable (fun s ↦ s ^ (α / 3 + 1) * eps s ^ 2) volume T t :=
      ((ContinuousOn.rpow_const continuousOn_id
        fun s hs ↦ Or.inl (ht₀.trans_le hs).ne').mul (heps_cont.pow 2) |>.mono
        (uIcc_of_le ht ▸ fun _ hs ↦ hT.trans hs.1)).intervalIntegrable
    have hnn_t0T : 0 ≤ ∫ s in t₀..T, s ^ (α / 3 + 1) * eps s ^ 2 :=
      intervalIntegral.integral_nonneg hT fun s hs ↦
        mul_nonneg (Real.rpow_nonneg (ht₀.trans_le hs.1).le _) (sq_nonneg _)
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint_t0T hint_Tt
    linarith

private theorem condA5_5_mono_start {t₀ T β : ℝ} {eps : ℝ → ℝ} (hT : t₀ ≤ T)
    (hβ : 0 ≤ β) (heps_pos : ∀ t ≥ t₀, 0 < eps t)
    (heps_cont : ContinuousOn eps (Ici t₀))
    (h : condA5_5 t₀ β eps) : condA5_5 T β eps := by
  rw [condA5_5_iff]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (condA5_5_iff.mp h) ?_ ?_
  · filter_upwards [eventually_ge_atTop T] with t ht
    refine mul_nonneg (div_nonneg hβ (mul_nonneg (sq_nonneg t) (heps_pos t (hT.trans ht)).le))
      (intervalIntegral.integral_nonneg ht fun s _ ↦ mul_nonneg (sq_nonneg s) (sq_nonneg _))
  · filter_upwards [eventually_ge_atTop T] with t ht
    have hcoeff_nn : 0 ≤ β / (t ^ 2 * eps t) :=
      div_nonneg hβ (mul_nonneg (sq_nonneg t) (heps_pos t (hT.trans ht)).le)
    refine mul_le_mul_of_nonneg_left ?_ hcoeff_nn
    have hint_t0T : IntervalIntegrable (fun s ↦ s ^ 2 * eps s ^ 2) volume t₀ T :=
      ((continuousOn_id.pow 2).mul (heps_cont.pow 2) |>.mono
        (uIcc_of_le hT ▸ fun _ hs ↦ hs.1)).intervalIntegrable
    have hint_Tt : IntervalIntegrable (fun s ↦ s ^ 2 * eps s ^ 2) volume T t :=
      ((continuousOn_id.pow 2).mul (heps_cont.pow 2) |>.mono
        (uIcc_of_le ht ▸ fun _ hs ↦ hT.trans hs.1)).intervalIntegrable
    have hnn_t0T : 0 ≤ ∫ s in t₀..T, s ^ 2 * eps s ^ 2 :=
      intervalIntegral.integral_nonneg hT fun s _ ↦ mul_nonneg (sq_nonneg s) (sq_nonneg _)
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint_t0T hint_Tt
    linarith

private theorem hilbert_strongConv_gt_three_witness
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (hne : (argminSet Φ).Nonempty) (x₀ dx₀ : H) :
    let lam : ℝ → ℝ := fun t ↦ 1 - 1 / t
    let b : ℝ → ℝ := fun t ↦ 1 * t ^ (7 / 10 : ℝ)
    let eps : ℝ → ℝ := fun t ↦ 1 / t ^ (3 / 2 : ℝ)
    let xStar := minNormMinimizer hconv hlsc hne
    ∃ T ≥ (2 : ℝ), ∃ x : ℝ → H,
      IsStrongGlobalSolution Φ T 6 1 lam b eps x₀ dx₀ x ∧
        (∀ y : ℝ → H,
          IsStrongGlobalSolution Φ T 6 1 lam b eps x₀ dx₀ y → Set.EqOn y x (Ici T)) ∧
        ((∃ S ≥ T, (∀ t ≥ S, ‖xStar‖ ≤ ‖x t‖) ∨ (∀ t ≥ S, ‖x t‖ ≤ ‖xStar‖)) →
          Tendsto x atTop (𝓝 xStar)) ∧
        Filter.liminf (fun t ↦ ‖x t - xStar‖) atTop = 0 := by
  intro lam b eps xStar
  obtain ⟨t₀, ht₀1, a, ha1, hb_half, _, hA6₀, hA9, hIntT0, hA10, hA2, hA3, hA5⟩ :=
    polynomial_strongConv_exists_t0 (α := 6) (β := 1) (n := 7 / 10) (b₀ := 1) (eps₀ := 1)
      (d := 3 / 2) (lam := lam) (by norm_num) zero_le_one (by norm_num) (by norm_num)
      zero_lt_one zero_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) lamInv_monotoneOn
  set T : ℝ := max t₀ 2
  have hT_ge : t₀ ≤ T := le_max_left _ _
  have hT_ge2 : 2 ≤ T := le_max_right _ _
  have ht₀_pos : 0 < t₀ := zero_lt_one.trans_le ht₀1
  have hT_pos : 0 < T := by linarith
  have hlam_lb : ∃ lam₀ > 0, ∀ t ≥ T, lam₀ ≤ lam t :=
    ⟨1 / 2, by norm_num, fun t ht ↦ (lamInv_bounds (hT_ge2.trans ht)).1⟩
  have hlam_pos : ∀ t ≥ T, 0 < lam t := fun t ht ↦ by
    linarith [(lamInv_bounds (hT_ge2.trans ht)).1]
  have hlam_mono : MonotoneOn lam (Ici T) :=
    lamInv_monotoneOn.mono (Ici_subset_Ici.mpr (ht₀1.trans hT_ge))
  have hlam_diff_t₀ : ∀ t ≥ t₀, DifferentiableWithinAt ℝ lam (Ici t₀) t := fun t ht ↦
    ((differentiableAt_const 1).sub ((differentiableAt_const 1).div differentiableAt_id
      (ht₀_pos.trans_le ht).ne')).differentiableWithinAt
  have hlam_diff : ∀ t ≥ T, DifferentiableWithinAt ℝ lam (Ici T) t :=
    fun _ ht ↦ lamInv_differentiableWithinAt hT_ge2 ht
  have hlam_bdd : ∃ Λ : ℝ, ∀ t ≥ T, lam t ≤ Λ :=
    ⟨1, fun t ht ↦ (lamInv_bounds (hT_ge2.trans ht)).2⟩
  have hb_mono_t₀ : MonotoneOn b (Ici t₀) :=
    monotoneOn_polyScale zero_le_one (by norm_num) ht₀_pos.le
  have hb_mono : MonotoneOn b (Ici T) := hb_mono_t₀.mono (Ici_subset_Ici.mpr hT_ge)
  have hb_diff_t₀ : ∀ t ≥ t₀, DifferentiableWithinAt ℝ b (Ici t₀) t :=
    fun _ ht ↦ differentiableWithinAt_polyScale 1 (7 / 10) ht₀_pos ht
  have hb_diff : ∀ t ≥ T, DifferentiableWithinAt ℝ b (Ici T) t :=
    fun _ ht ↦ differentiableWithinAt_polyScale 1 (7 / 10) hT_pos ht
  have hb_half_T : 1 / 2 + 1 / T ≤ b T := by
    have hdiv : 1 / T ≤ 1 / t₀ := one_div_le_one_div_of_le ht₀_pos hT_ge
    have hbm : b t₀ ≤ b T := hb_mono_t₀ le_rfl hT_ge hT_ge
    linarith
  have heps_pos_t₀ : ∀ t ≥ t₀, 0 < eps t :=
    fun _ ht ↦ polyTikhonov_pos zero_lt_one ht₀_pos ht
  have heps_nonneg : ∀ t ≥ T, 0 ≤ eps t := fun t ht ↦ (heps_pos_t₀ t (hT_ge.trans ht)).le
  have heps_anti : AntitoneOn eps (Ici T) :=
    (antitoneOn_polyTikhonov zero_le_one (by norm_num) ht₀_pos).mono (Ici_subset_Ici.mpr hT_ge)
  have heps_diff_t₀ : ∀ t ≥ t₀, DifferentiableWithinAt ℝ eps (Ici t₀) t :=
    fun _ ht ↦ differentiableWithinAt_polyTikhonov 1 (3 / 2) ht₀_pos ht
  have heps_diff : ∀ t ≥ T, DifferentiableWithinAt ℝ eps (Ici T) t :=
    fun _ ht ↦ differentiableWithinAt_polyTikhonov 1 (3 / 2) hT_pos ht
  have heps_cont_t₀ := monotoneOn_continuousOn_of_differentiableWithinAt heps_diff_t₀
  have heps_lim : Tendsto eps atTop (𝓝 0) := tendsto_polyTikhonov_atTop 1 (by norm_num)
  obtain ⟨x, hx_sol, hx_uniq⟩ := existsUnique_strongGlobalSolution hΦ hconv hlsc hT_pos
    zero_le_one hlam_lb hlam_mono hlam_diff hb_mono hb_diff heps_diff x₀ dx₀
  have hsc := strongConv_gt_three hΦ hconv hlsc hne hT_pos (by norm_num) zero_le_one ha1 hlam_pos
    hlam_mono hlam_diff hlam_bdd hb_half_T hb_mono hb_diff heps_nonneg heps_anti heps_diff heps_lim
    (condA6_0_mono_start hT_ge hb_diff_t₀ hA6₀) (condA9_mono_start hT_ge heps_diff_t₀ hA9)
    (condIntT0_mono_start hT_ge hIntT0) (condA10_mono_start hT_ge hb_diff_t₀ hA10)
    (fun t ht ↦ condA2_iff.mp hA2 t (hT_ge.trans ht))
    (condA3_mono_start hT_ge hlam_diff_t₀ hA3)
    (condA5_mono_start ht₀_pos hT_ge zero_le_one heps_pos_t₀ heps_cont_t₀ hA5) hx_sol
  exact ⟨T, hT_ge2, x, hx_sol, hx_uniq, hsc.1, hsc.2⟩

private theorem hilbert_strongConv_alpha_eq_three_witness
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (hne : (argminSet Φ).Nonempty) (x₀ dx₀ : H) :
    let lam : ℝ → ℝ := fun t ↦ 1 - 1 / t
    let eps : ℝ → ℝ := fun t ↦ 1 / t ^ (3 / 2 : ℝ)
    let xStar := minNormMinimizer hconv hlsc hne
    ∃ T ≥ (2 : ℝ), ∃ x : ℝ → H,
      IsStrongGlobalSolution Φ T 3 1 lam (fun _ ↦ 2) eps x₀ dx₀ x ∧
        (∀ y : ℝ → H,
          IsStrongGlobalSolution Φ T 3 1 lam (fun _ ↦ 2) eps x₀ dx₀ y → Set.EqOn y x (Ici T)) ∧
        ((∃ S ≥ T, (∀ t ≥ S, ‖xStar‖ ≤ ‖x t‖) ∨ (∀ t ≥ S, ‖x t‖ ≤ ‖xStar‖)) →
          Tendsto x atTop (𝓝 xStar)) ∧
        Filter.liminf (fun t ↦ ‖x t - xStar‖) atTop = 0 := by
  intro lam eps xStar
  obtain ⟨t₀, ht₀1, a, ha1, hb_half, _, hA9, hIntT0, hA2_2, hA3_3, hA5_5⟩ :=
    polynomial_strongConv_alpha_eq_three_exists_t0 (β := 1) (bVal := 2) (eps₀ := 1) (d := 3 / 2)
      (lam := lam) zero_le_one (by norm_num) (fun _ ↦ by norm_num) zero_lt_one (by norm_num)
      (by norm_num) (by norm_num) lamInv_monotoneOn
  set T : ℝ := max t₀ 2
  have hT_ge : t₀ ≤ T := le_max_left _ _
  have hT_ge2 : 2 ≤ T := le_max_right _ _
  have ht₀_pos : 0 < t₀ := zero_lt_one.trans_le ht₀1
  have hT_pos : 0 < T := by linarith
  have hlam_lb : ∃ lam₀ > 0, ∀ t ≥ T, lam₀ ≤ lam t :=
    ⟨1 / 2, by norm_num, fun t ht ↦ (lamInv_bounds (hT_ge2.trans ht)).1⟩
  have hlam_pos : ∀ t ≥ T, 0 < lam t := fun t ht ↦ by
    linarith [(lamInv_bounds (hT_ge2.trans ht)).1]
  have hlam_mono : MonotoneOn lam (Ici T) :=
    lamInv_monotoneOn.mono (Ici_subset_Ici.mpr (ht₀1.trans hT_ge))
  have hlam_diff_t₀ : ∀ t ≥ t₀, DifferentiableWithinAt ℝ lam (Ici t₀) t := fun t ht ↦
    ((differentiableAt_const 1).sub ((differentiableAt_const 1).div differentiableAt_id
      (ht₀_pos.trans_le ht).ne')).differentiableWithinAt
  have hlam_diff : ∀ t ≥ T, DifferentiableWithinAt ℝ lam (Ici T) t :=
    fun _ ht ↦ lamInv_differentiableWithinAt hT_ge2 ht
  have hlam_bdd : ∃ Λ : ℝ, ∀ t ≥ T, lam t ≤ Λ :=
    ⟨1, fun t ht ↦ (lamInv_bounds (hT_ge2.trans ht)).2⟩
  have hb_half_T : 1 / 2 + 1 / T ≤ (2 : ℝ) := by
    have hdiv : 1 / T ≤ 1 / t₀ := one_div_le_one_div_of_le ht₀_pos hT_ge
    linarith
  have heps_pos_t₀ : ∀ t ≥ t₀, 0 < eps t :=
    fun _ ht ↦ polyTikhonov_pos zero_lt_one ht₀_pos ht
  have heps_nonneg : ∀ t ≥ T, 0 ≤ eps t := fun t ht ↦ (heps_pos_t₀ t (hT_ge.trans ht)).le
  have heps_anti : AntitoneOn eps (Ici T) :=
    (antitoneOn_polyTikhonov zero_le_one (by norm_num) ht₀_pos).mono (Ici_subset_Ici.mpr hT_ge)
  have heps_diff_t₀ : ∀ t ≥ t₀, DifferentiableWithinAt ℝ eps (Ici t₀) t :=
    fun _ ht ↦ differentiableWithinAt_polyTikhonov 1 (3 / 2) ht₀_pos ht
  have heps_diff : ∀ t ≥ T, DifferentiableWithinAt ℝ eps (Ici T) t :=
    fun _ ht ↦ differentiableWithinAt_polyTikhonov 1 (3 / 2) hT_pos ht
  have heps_cont_t₀ := monotoneOn_continuousOn_of_differentiableWithinAt heps_diff_t₀
  obtain ⟨x, hx_sol, hx_uniq⟩ := existsUnique_strongGlobalSolution hΦ hconv hlsc hT_pos
    zero_le_one hlam_lb hlam_mono hlam_diff monotoneOn_const
    (fun _ _ ↦ differentiableWithinAt_const 2) heps_diff x₀ dx₀
  have hsc := strongConv_alpha_eq_three hΦ hconv hlsc hne hT_pos zero_le_one ha1 hb_half_T hlam_pos
    hlam_mono hlam_diff hlam_bdd heps_nonneg heps_anti heps_diff
    (condA9_mono_start hT_ge heps_diff_t₀ hA9) (hIntT0.mono_set (Ici_subset_Ici.mpr hT_ge))
    hA2_2 (condA3_3_mono_start hT_ge hlam_diff_t₀ hA3_3)
    (condA5_5_mono_start hT_ge zero_le_one heps_pos_t₀ heps_cont_t₀ hA5_5) hx_sol
  exact ⟨T, hT_ge2, x, hx_sol, hx_uniq, hsc.1, hsc.2⟩

end TailAndLambdaHelpers

section Section6_2Witnesses

/-- Section 6.2 strong-convergence witness on `phiEx2` for `α = 6`, `β = 1`, `λ(t) = 1 - 1 / t`,
`b(t) = t^(7/10)`, `ε(t) = t^(-3/2)` and any Cauchy data `(x₀, dx₀)`. -/
theorem sec6_2_strongConv_gt_three_witness (x₀ dx₀ : ℝ) :
    let lam : ℝ → ℝ := fun t ↦ 1 - 1 / t
    let b : ℝ → ℝ := fun t ↦ 1 * t ^ (7 / 10 : ℝ)
    let eps : ℝ → ℝ := fun t ↦ 1 / t ^ (3 / 2 : ℝ)
    ∃ T ≥ (2 : ℝ), ∃ x : ℝ → ℝ,
      IsStrongGlobalSolution phiEx2 T 6 1 lam b eps x₀ dx₀ x ∧
        (∀ y : ℝ → ℝ,
          IsStrongGlobalSolution phiEx2 T 6 1 lam b eps x₀ dx₀ y → Set.EqOn y x (Ici T)) ∧
        ((∃ S ≥ T, (∀ t ≥ S, 0 ≤ ‖x t‖) ∨ (∀ t ≥ S, ‖x t‖ ≤ 0)) →
          Tendsto x atTop (𝓝 0)) ∧
        Filter.liminf (fun t ↦ ‖x t‖) atTop = 0 := by
  have hne : (argminSet phiEx2).Nonempty := ⟨0, by rw [argminSet_phiEx2]; norm_num⟩
  have hw := hilbert_strongConv_gt_three_witness isProper_phiEx2 convex_epigraph_phiEx2
    lowerSemicontinuous_phiEx2 hne x₀ dx₀
  simpa only [minNormMinimizer_phiEx2, norm_zero, sub_zero] using hw

/-- Section 6.2 strong-convergence witness on `phiEx2` for critical damping `α = 3`, `β = 1`,
`λ(t) = 1 - 1 / t`, constant `b(t) = 2`, `ε(t) = t^(-3/2)` and any Cauchy data `(x₀, dx₀)`. -/
theorem sec6_2_strongConv_alpha_eq_three_witness (x₀ dx₀ : ℝ) :
    let lam : ℝ → ℝ := fun t ↦ 1 - 1 / t
    let eps : ℝ → ℝ := fun t ↦ 1 / t ^ (3 / 2 : ℝ)
    ∃ T ≥ (2 : ℝ), ∃ x : ℝ → ℝ,
      IsStrongGlobalSolution phiEx2 T 3 1 lam (fun _ ↦ 2) eps x₀ dx₀ x ∧
        (∀ y : ℝ → ℝ,
          IsStrongGlobalSolution phiEx2 T 3 1 lam (fun _ ↦ 2) eps x₀ dx₀ y → Set.EqOn y x (Ici T)) ∧
        ((∃ S ≥ T, (∀ t ≥ S, 0 ≤ ‖x t‖) ∨ (∀ t ≥ S, ‖x t‖ ≤ 0)) →
          Tendsto x atTop (𝓝 0)) ∧
        Filter.liminf (fun t ↦ ‖x t‖) atTop = 0 := by
  have hne : (argminSet phiEx2).Nonempty := ⟨0, by rw [argminSet_phiEx2]; norm_num⟩
  have hw := hilbert_strongConv_alpha_eq_three_witness isProper_phiEx2 convex_epigraph_phiEx2
    lowerSemicontinuous_phiEx2 hne x₀ dx₀
  simpa only [minNormMinimizer_phiEx2, norm_zero, sub_zero] using hw

end Section6_2Witnesses

section InfiniteDimWitness

/-- The real sequence Hilbert space `ℓ²(ℕ) = lp (fun _ : ℕ ↦ ℝ) 2` is not finite-dimensional. -/
theorem not_finiteDimensional_l2 : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfin
  have horth : Orthonormal ℝ (fun n : ℕ ↦ lp.single 2 n (1 : ℝ)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [lp.inner_single_left]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  have hfinN : Finite ℕ := horth.linearIndependent.finite
  exact not_finite ℕ

/-- Joint infinite-dimensional real Hilbert-space non-vacuity witness on `ℓ²(ℕ)` and
`Φ = normExcess`: jointly instantiates global well-posedness, fast little-`o` convergence (`Th_1`),
super-critical strong convergence (`Str_conv`, `α = 6`), and critical strong convergence
(`Str_conv_1`, `α = 3`). -/
theorem l2_normExcess_joint_witness (x₀ dx₀ : lp (fun _ : ℕ ↦ ℝ) 2) :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let Φ : H → EReal := normExcess
    let lam₁ : ℝ → ℝ := fun _ ↦ 1
    let b₁ : ℝ → ℝ := fun t ↦ 1 * t ^ (1 : ℝ)
    let eps₁ : ℝ → ℝ := fun t ↦ 1 / t ^ (3 : ℝ)
    let lam₂ : ℝ → ℝ := fun t ↦ 1 - 1 / t
    let b₂ : ℝ → ℝ := fun t ↦ 1 * t ^ (7 / 10 : ℝ)
    let eps₂ : ℝ → ℝ := fun t ↦ 1 / t ^ (3 / 2 : ℝ)
    ¬ FiniteDimensional ℝ H ∧
      TauCeti.IsProper Φ ∧
      Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2} ∧
      LowerSemicontinuous Φ ∧
      argminSet Φ = Metric.closedBall 0 1 ∧
      optimalValue Φ = 0 ∧
      (∃ x : ℝ → H,
        IsStrongGlobalSolution Φ (7 / 5) 10 1 lam₁ b₁ eps₁ x₀ dx₀ x ∧
          (∀ y : ℝ → H,
            IsStrongGlobalSolution Φ (7 / 5) 10 1 lam₁ b₁ eps₁ x₀ dx₀ y →
              Set.EqOn y x (Ici (7 / 5))) ∧
          (fun t ↦ TauCeti.moreauEnvelope Φ (lam₁ t).toNNReal (x t)) =o[atTop]
            (fun t ↦ 1 / (t ^ 2 * b₁ t)) ∧
          (fun t ↦ ‖derivWithin x (Ici (7 / 5)) t + (1 : ℝ) • moreauGrad Φ (lam₁ t) (x t)‖)
            =o[atTop] (fun t ↦ 1 / t) ∧
          (fun t ↦ (Φ (TauCeti.proximalMap Φ (lam₁ t).toNNReal (x t))).toReal) =o[atTop]
            (fun t ↦ 1 / (t ^ 2 * b₁ t)) ∧
          (fun t ↦ ‖TauCeti.proximalMap Φ (lam₁ t).toNNReal (x t) - x t‖) =o[atTop]
            (fun t ↦ Real.sqrt (lam₁ t) / (t * Real.sqrt (b₁ t))) ∧
          (fun t ↦ ‖moreauGrad Φ (lam₁ t) (x t)‖) =o[atTop]
            (fun t ↦ 1 / (t * Real.sqrt (b₁ t * lam₁ t)))) ∧
      (∃ T ≥ (2 : ℝ), ∃ x : ℝ → H,
        IsStrongGlobalSolution Φ T 6 1 lam₂ b₂ eps₂ x₀ dx₀ x ∧
          (∀ y : ℝ → H,
            IsStrongGlobalSolution Φ T 6 1 lam₂ b₂ eps₂ x₀ dx₀ y → Set.EqOn y x (Ici T)) ∧
          ((∃ S ≥ T, (∀ t ≥ S, 0 ≤ ‖x t‖) ∨ (∀ t ≥ S, ‖x t‖ ≤ 0)) →
            Tendsto x atTop (𝓝 0)) ∧
          Filter.liminf (fun t ↦ ‖x t‖) atTop = 0) ∧
      (∃ T ≥ (2 : ℝ), ∃ x : ℝ → H,
        IsStrongGlobalSolution Φ T 3 1 lam₂ (fun _ ↦ 2) eps₂ x₀ dx₀ x ∧
          (∀ y : ℝ → H,
            IsStrongGlobalSolution Φ T 3 1 lam₂ (fun _ ↦ 2) eps₂ x₀ dx₀ y → Set.EqOn y x (Ici T)) ∧
          ((∃ S ≥ T, (∀ t ≥ S, 0 ≤ ‖x t‖) ∨ (∀ t ≥ S, ‖x t‖ ≤ 0)) →
            Tendsto x atTop (𝓝 0)) ∧
          Filter.liminf (fun t ↦ ‖x t‖) atTop = 0) := by
  intro H Φ lam₁ b₁ eps₁ lam₂ b₂ eps₂
  have hne : (argminSet Φ).Nonempty := ⟨0, by rw [argminSet_normExcess]; simp⟩
  have ht₀ : (0 : ℝ) < 7 / 5 := by norm_num
  have hlam₁_lb : ∃ lam₀ > 0, ∀ t ≥ (7 / 5 : ℝ), lam₀ ≤ lam₁ t :=
    ⟨1, zero_lt_one, fun _ _ ↦ le_rfl⟩
  have hb₁_mono : MonotoneOn b₁ (Ici (7 / 5)) := monotoneOn_polyScale zero_le_one zero_le_one ht₀.le
  have hb₁_diff : ∀ t ≥ (7 / 5 : ℝ), DifferentiableWithinAt ℝ b₁ (Ici (7 / 5)) t :=
    fun _ ht ↦ differentiableWithinAt_polyScale 1 1 ht₀ ht
  have heps₁_nonneg : ∀ t ≥ (7 / 5 : ℝ), 0 ≤ eps₁ t :=
    fun _ ht ↦ (polyTikhonov_pos zero_lt_one ht₀ ht).le
  have heps₁_anti : AntitoneOn eps₁ (Ici (7 / 5)) :=
    antitoneOn_polyTikhonov zero_le_one (by norm_num) ht₀
  have heps₁_diff : ∀ t ≥ (7 / 5 : ℝ), DifferentiableWithinAt ℝ eps₁ (Ici (7 / 5)) t :=
    fun _ ht ↦ differentiableWithinAt_polyTikhonov 1 3 ht₀ ht
  obtain ⟨hA9, hIntT, hTbt, hA6⟩ := polynomial_fastRates_explicit_t0 (α := 10) (β := 1) (n := 1)
    (b₀ := 1) (eps₀ := 1) (d := 3) (t₀ := 7 / 5) (by norm_num) zero_le_one zero_le_one zero_lt_one
    zero_lt_one (by norm_num) (by norm_num) (by norm_num)
    (by rw [Real.rpow_one]; norm_num)
    (by
      have hpow : ((7 / 5 : ℝ) ^ (1 + 1 : ℝ)) = 49 / 25 := by
        norm_num [show (1 + 1 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
      rw [hpow]; norm_num)
    (by rw [Real.rpow_one]; norm_num)
  obtain ⟨x₁, hx₁_sol, hx₁_uniq⟩ := existsUnique_strongGlobalSolution isProper_normExcess
    convex_epigraph_normExcess lowerSemicontinuous_normExcess ht₀ zero_le_one hlam₁_lb
    monotoneOn_const (fun _ _ ↦ differentiableWithinAt_const 1) hb₁_mono hb₁_diff heps₁_diff x₀ dx₀
  have hlittleO := fastRates_littleO isProper_normExcess convex_epigraph_normExcess
    lowerSemicontinuous_normExcess hne ht₀ (by norm_num) zero_le_one le_rfl
    (fun _ _ ↦ zero_lt_one) monotoneOn_const (fun _ _ ↦ differentiableWithinAt_const 1)
    hb₁_mono hb₁_diff heps₁_nonneg heps₁_anti heps₁_diff hA9 hIntT hTbt hA6 hx₁_sol
  simp only [optimalValue_normExcess, sub_zero] at hlittleO
  have hsc_gt := hilbert_strongConv_gt_three_witness isProper_normExcess
    convex_epigraph_normExcess lowerSemicontinuous_normExcess hne x₀ dx₀
  have hsc_eq := hilbert_strongConv_alpha_eq_three_witness isProper_normExcess
    convex_epigraph_normExcess lowerSemicontinuous_normExcess hne x₀ dx₀
  simp only [minNormMinimizer_normExcess, norm_zero, sub_zero] at hsc_gt hsc_eq
  exact ⟨not_finiteDimensional_l2, isProper_normExcess, convex_epigraph_normExcess,
    lowerSemicontinuous_normExcess, argminSet_normExcess, optimalValue_normExcess,
    ⟨x₁, hx₁_sol, hx₁_uniq, hlittleO.2.2.1, hlittleO.2.2.2.1, hlittleO.2.2.2.2.1,
      hlittleO.2.2.2.2.2.1, hlittleO.2.2.2.2.2.2⟩,
    hsc_gt, hsc_eq⟩

end InfiniteDimWitness

end Papers.arxiv_2207_12023
