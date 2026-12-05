module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuusuke Sugiyama, "Global existence and
   Blow-up for the 1D damped compressible Euler equations with time and space dependent
   perturbation", arXiv:2212.11072v2, https://arxiv.org/abs/2212.11072, DOI:
   https://doi.org/10.1016/j.na.2024.113658. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_11072.CauchyProblem
public import Papers.arxiv_2212_11072.InviscidRiccati

import Papers.arxiv_2212_11072.PerturbedEstimates
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Case-1 Source Discrepancy Counterexamples (`arXiv:2212.11072v2`)

Public standard-Lean-axioms counterexample theorems on genuine `IsPerturbedDampingBound`,
`IsSeparatedDampingBound`, `IsClassicalEulerDampedSolOn`, `IsSeparatedVacuumEulerSolOn`, and
`IsBoundedC1Real` carriers refuting every literal Case-1 equation, argument, and exponential-weight
discrepancy in `arXiv:2212.11072v2` (`main.tex`).

## Main declarations

- `Papers.arxiv_2212_11072.not_riv_siv_literal_exp_and_timeArg`: refutes the literal `v2`
  `\eqref{riv}`–`\eqref{siv}` identities with $e^{\tau/2}$ and $\bar{a}(t, x_\pm(\tau))$, as well
  as each discrepancy individually (`main.tex:585–590`), on a genuine `IsPerturbedDampingBound` +
  `IsClassicalEulerDampedSolOn` solution.
- `Papers.arxiv_2212_11072.not_siv_literal_spaceArg`: refutes the literal `s(t, y)` argument on
  the left-hand side of `\eqref{siv}` (`main.tex:588–590`).
- `Papers.arxiv_2212_11072.not_riccati_literal_timeArg_and_factor`: complements
  `not_riccati_without_half_factor` by refuting the literal $a(t, x_\pm(\tau))$ evaluation and
  the `A_+(t, t, x)` boundary argument in `\eqref{eq1x}`–`\eqref{eq2x}` (`main.tex:626–638`) even
  when the $1/2$ factor is included.
- `Papers.arxiv_2212_11072.not_rsx_literal_signs`: refutes both literal PDEs of `\eqref{rsx}`
  (`main.tex:592–597`) on a genuine local solution with nontrivial gradients.
- `Papers.arxiv_2212_11072.not_lemma_esA_literal_exp_shift`: refutes the literal
  $e^{\mu_0(\tau - t)/2}$ bound in `\eqref{A-1}` and $e^{\mu_0(t - \tau)/2}$ formula in the proof
  of Lemma 2.2 (`\label{esA}`, `main.tex:669–695`).
- `Papers.arxiv_2212_11072.not_lemma_esP_literal_b_in_exp_weight`: refutes the literal
  $e^{\tau/2}$ exponential factor in `\eqref{b-in}` (`\label{esP}`, `main.tex:984`) at
  $\mu_0 = 2 \ge 1$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2212.11072v2`), lines
585–597, 626–638, 669–695, and 984.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_11072

open Filter Function intervalIntegral MeasureTheory Set
open scoped ContDiff Topology

/-! ### 1. Shared Helpers for Explicit Solutions, Bounds, and Strict Integrals -/

section CounterexampleHelpers

private lemma isBoundedC1Real_const (c : ℝ) : IsBoundedC1Real (fun _ : ℝ ↦ c) :=
  isBoundedC1Real_iff.mpr ⟨contDiff_const, |c|, abs_nonneg c, fun _ ↦
    ⟨le_rfl, by rw [deriv_const, abs_zero]; exact abs_nonneg c⟩⟩

private lemma setSupNorm_const {S : Set ℝ} (hS : S.Nonempty) (c : ℝ) :
    setSupNorm S (fun _ ↦ c) = |c| :=
  le_antisymm (setSupNorm_le_of_forall_le hS fun _ _ ↦ le_rfl)
    (let ⟨_, hx⟩ := hS; abs_le_setSupNorm (bddAbove_abs_image_of_forall_le fun _ _ ↦ le_rfl) hx)

private lemma integral_lt_of_le_of_gap_on_Icc {f g : ℝ → ℝ} {a b c₀ : ℝ}
    (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) (hc₀ : 0 < c₀)
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hle : ∀ τ ∈ Icc (0 : ℝ) 1, f τ ≤ g τ)
    (hgap : ∀ τ ∈ Icc a b, f τ + c₀ ≤ g τ) :
    (∫ τ in (0 : ℝ)..1, f τ) < ∫ τ in (0 : ℝ)..1, g τ := by
  have hi {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) {φ : ℝ → ℝ}
      (hφ : ContinuousOn φ (Icc 0 1)) : IntervalIntegrable φ volume x y :=
    (hφ.mono (by rw [uIcc_of_le hxy]; exact Icc_subset_Icc hx0 hy1)).intervalIntegrable
  have hf1 := hi le_rfl ha0 (hab.le.trans hb1) hf; have hf2 := hi ha0 hab.le hb1 hf
  have hf3 := hi (ha0.trans hab.le) hb1 le_rfl hf
  have hg1 := hi le_rfl ha0 (hab.le.trans hb1) hg; have hg2 := hi ha0 hab.le hb1 hg
  have hg3 := hi (ha0.trans hab.le) hb1 le_rfl hg
  have h_l := intervalIntegral.integral_mono_on ha0 hf1 hg1 fun τ hτ ↦
    hle τ ⟨hτ.1, hτ.2.trans (hab.le.trans hb1)⟩
  have h_m : (∫ τ in a..b, f τ) + c₀ * (b - a) ≤ ∫ τ in a..b, g τ := by
    rw [← show (∫ τ in a..b, f τ + c₀) = (∫ τ in a..b, f τ) + c₀ * (b - a) by
      rw [intervalIntegral.integral_add hf2 intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, mul_comm]]
    exact intervalIntegral.integral_mono_on hab.le (hf2.add intervalIntegrable_const) hg2 hgap
  have h_r := intervalIntegral.integral_mono_on hb1 hf3 hg3 fun τ hτ ↦
    hle τ ⟨(ha0.trans hab.le).trans hτ.1, hτ.2⟩
  have hpos : 0 < c₀ * (b - a) := mul_pos hc₀ (sub_pos.mpr hab)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf1.trans hf2) hf3,
    ← intervalIntegral.integral_add_adjacent_intervals hf1 hf2,
    ← intervalIntegral.integral_add_adjacent_intervals (hg1.trans hg2) hg3,
    ← intervalIntegral.integral_add_adjacent_intervals hg1 hg2]
  linarith

private lemma isSeparatedDampingBound_pureTime :
    IsSeparatedDampingBound (fun t _ ↦ (1 + t)⁻¹ ^ 2) canonicalDampingTime 0 3 := by
  have hb_can := isSeparatedDampingBound_canonicalDamping
  have hinv_nn {t : ℝ} (ht : 0 ≤ t) : 0 ≤ (1 + t)⁻¹ := inv_nonneg.mpr (by linarith)
  have hinv_le {t : ℝ} (ht : 0 ≤ t) : (1 + t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hdw {t : ℝ} (ht : 0 ≤ t) :
      derivWithin (fun τ : ℝ ↦ (1 + τ)⁻¹ ^ 2) (Ici 0) t = -2 * (1 + t)⁻¹ ^ 3 := by
    have h1t : 1 + t ≠ 0 := by linarith
    have hi : HasDerivAt (fun τ : ℝ ↦ (1 + τ)⁻¹) (-1 / (1 + t) ^ 2) t :=
      ((hasDerivAt_id t).const_add 1).inv h1t
    have hdt : HasDerivAt (fun τ : ℝ ↦ (1 + τ)⁻¹ ^ 2) (-2 * (1 + t)⁻¹ ^ 3) t := by
      refine (hi.pow 2).congr_deriv ?_
      rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, Nat.cast_ofNat, div_eq_mul_inv, ← inv_pow]; ring
    exact hdt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hcd : ContDiffOn ℝ 1 (Function.uncurry fun t _ : ℝ ↦ (1 + t)⁻¹ ^ 2) (Ici 0 ×ˢ univ) :=
    ((contDiffOn_const.add contDiffOn_fst).inv fun p hp ↦ by
      linarith [mem_Ici.mp hp.1]).pow 2
  have hint_time : (∫ t in Ici (0 : ℝ), canonicalDampingTime t) = 3 := by
    have htot := hb_can.integral_add_eq
    have hsp : (∫ x : ℝ, canonicalDampingSpace x) = 2 * Real.pi := by
      simp_rw [canonicalDampingSpace_def]
      rw [MeasureTheory.integral_const_mul, integral_univ_inv_one_add_sq]
    linarith
  rw [isSeparatedDampingBound_iff, isBoundedC1HalfSpace_iff]
  refine ⟨⟨hcd, 2, by norm_num, fun t ht x ↦ ?_⟩,
    hb_can.boundedC1HalfLine, isBoundedC1Real_const 0, fun _ ht ↦ hb_can.a₁_nonneg ht,
    fun _ ↦ le_rfl, fun t ht x ↦ ?_, ⟨hb_can.integrableOn_a₁, integrable_zero _ _ _, ?_⟩,
    fun _ ↦ by simp⟩
  · have hnn := hinv_nn ht; have hle := hinv_le ht
    have hp2 : (1 + t)⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (n := 2) hnn hle
    have hp3 : (1 + t)⁻¹ ^ 3 ≤ 1 := pow_le_one₀ (n := 3) hnn hle
    rw [abs_of_nonneg (sq_nonneg _), hdw ht, abs_mul, show |(-2 : ℝ)| = 2 by norm_num,
      abs_of_nonneg (pow_nonneg hnn 3), deriv_const, abs_zero]
    exact ⟨by linarith, by linarith, by norm_num⟩
  · have hnn := hinv_nn ht; have hle := hinv_le ht
    have hp3 : (1 + t)⁻¹ ^ 3 ≤ (1 + t)⁻¹ ^ 2 := by
      calc (1 + t)⁻¹ ^ 3 = (1 + t)⁻¹ ^ 2 * (1 + t)⁻¹ := by ring
        _ ≤ (1 + t)⁻¹ ^ 2 * 1 := mul_le_mul_of_nonneg_left hle (sq_nonneg _)
        _ = (1 + t)⁻¹ ^ 2 := mul_one _
    rw [abs_of_nonneg (sq_nonneg _), deriv_const, abs_zero, add_zero, hdw ht, abs_mul,
      show |(-2 : ℝ)| = 2 by norm_num, abs_of_nonneg (pow_nonneg hnn 3),
      canonicalDampingTime_def, Pi.zero_apply, add_zero]
    linarith
  · simp only [Pi.zero_apply, MeasureTheory.integral_zero, hint_time, add_zero]

private lemma isPerturbedDampingBound_pureTime {μ₀ : ℝ} (hμ₀ : 0 ≤ μ₀) :
    IsPerturbedDampingBound μ₀ (fun t _ ↦ μ₀ + (1 + t)⁻¹ ^ 2) canonicalDampingTime 0 3 := by
  have hb := isSeparatedDampingBound_pureTime
  obtain ⟨hb_cd, M₀, hM₀_nn, hM₀⟩ := isBoundedC1HalfSpace_iff.mp hb.boundedC1HalfSpace
  have huncurry : Function.uncurry (fun t (_ : ℝ) ↦ μ₀ + (1 + t)⁻¹ ^ 2) =
      fun p : ℝ × ℝ ↦ μ₀ + Function.uncurry (fun t (_ : ℝ) ↦ (1 + t)⁻¹ ^ 2) p := by
    ext ⟨t, x⟩; rfl
  rw [isPerturbedDampingBound_iff, isBoundedC1HalfSpace_iff]
  refine ⟨hμ₀, ⟨huncurry ▸ contDiffOn_const.add hb_cd, μ₀ + M₀, add_nonneg hμ₀ hM₀_nn,
      fun t ht x ↦ ⟨?_, ?_, ?_⟩⟩,
    hb.boundedC1HalfLine, hb.boundedC1Real, fun _ ht ↦ hb.a₁_nonneg ht, hb.a₂_nonneg,
    fun t ht x ↦ ?_, ⟨hb.integrableOn_a₁, hb.integrable_a₂, hb.integral_add_eq⟩,
    hb.mul_deriv_nonpos⟩
  · calc |μ₀ + (1 + t)⁻¹ ^ 2| ≤ |μ₀| + |(1 + t)⁻¹ ^ 2| := abs_add_le _ _
      _ = μ₀ + |(1 + t)⁻¹ ^ 2| := by rw [abs_of_nonneg hμ₀]
      _ ≤ μ₀ + M₀ := add_le_add le_rfl (hM₀ t ht x).1
  · simp only [derivWithin_const_add]; exact (hM₀ t ht x).2.1.trans (le_add_of_nonneg_left hμ₀)
  · simp only [deriv_const_add]; exact (hM₀ t ht x).2.2.trans (le_add_of_nonneg_left hμ₀)
  · simp only [add_sub_cancel_left, deriv_const_add, derivWithin_const_add]
    exact hb.pointwise_bound ht x

private lemma isSeparatedVacuumEulerSolOn_pureTime_shiftedExp :
    IsSeparatedVacuumEulerSolOn 2 (fun t _ ↦ 2 + (1 + t)⁻¹ ^ 2) (fun _ ↦ 1) (fun _ ↦ 1) 1
      (fun _ _ ↦ 1) (fun t _ ↦ Real.exp (-2 * t + (1 + t)⁻¹ - 1)) := by
  let a : ℝ → ℝ → ℝ := fun t _ ↦ 2 + (1 + t)⁻¹ ^ 2
  let u : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  let v : ℝ → ℝ → ℝ := fun t _ ↦ Real.exp (-2 * t + (1 + t)⁻¹ - 1)
  have hdv {t : ℝ} (ht : 0 ≤ t) :
      HasDerivAt (fun τ : ℝ ↦ Real.exp (-2 * τ + (1 + τ)⁻¹ - 1))
        (-(2 + (1 + t)⁻¹ ^ 2) * Real.exp (-2 * t + (1 + t)⁻¹ - 1)) t := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ -2 * τ + (1 + τ)⁻¹ - 1) (-2 - (1 + t)⁻¹ ^ 2) t := by
      have h' := (((hasDerivAt_id t).const_mul (-2 : ℝ)).add
        (((hasDerivAt_id t).const_add 1).inv (by dsimp; linarith))).sub_const 1
      refine (h'.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      simp only [id_eq, mul_one]; rw [div_eq_mul_inv, ← inv_pow]; ring
    exact h1.exp.congr_deriv (by ring)
  have hv_cd : ContDiffOn ℝ 1 (Function.uncurry v) (DiagonalHyperbolic.spaceTimeSlab 0 1) :=
    Real.contDiff_exp.comp_contDiffOn (((contDiffOn_const.mul contDiffOn_fst).add
      ((contDiffOn_const.add contDiffOn_fst).inv fun p hp ↦ by
        linarith [(DiagonalHyperbolic.mem_spaceTimeSlab.mp hp).1])).sub contDiffOn_const)
  rw [isSeparatedVacuumEulerSolOn_iff, isClassicalEulerDampedSolOn_iff]
  refine ⟨⟨zero_le_one, contDiffOn_const, hv_cd, ⟨3, by norm_num, fun t ht x ↦ ?_⟩,
      fun _ _ _ ↦ one_pos, fun _ ↦ ⟨rfl, by simp⟩, fun t ht x ↦ ?_⟩,
    1, one_pos, fun _ _ _ ↦ le_rfl⟩
  · have hinv_le : (1 + t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [ht.1])
    have hinv_nn : 0 ≤ (1 + t)⁻¹ := inv_nonneg.mpr (by linarith [ht.1])
    have hv_pos : 0 < Real.exp (-2 * t + (1 + t)⁻¹ - 1) := Real.exp_pos _
    have hv_le : Real.exp (-2 * t + (1 + t)⁻¹ - 1) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [ht.1])
    rw [abs_one, (hasDerivWithinAt_const t (Icc 0 1) 1).derivWithin (uniqueDiffOn_Icc one_pos t ht),
      deriv_const, deriv_const, abs_zero, abs_of_pos hv_pos,
      (hdv ht.1).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc one_pos t ht), abs_mul, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ 2 + (1 + t)⁻¹ ^ 2), abs_of_pos hv_pos]
    exact ⟨by norm_num, hv_le.trans (by norm_num), by norm_num, by norm_num,
      by nlinarith, by norm_num⟩
  · refine ⟨0, 0, -(2 + (1 + t)⁻¹ ^ 2) * v t x, 0, hasDerivWithinAt_const t (Icc 0 1) 1,
      hasDerivAt_const x 1, (hdv ht.1).hasDerivWithinAt, hasDerivAt_const x (v t x),
      by ring, ?_⟩
    dsimp only [a, u, v]; ring

end CounterexampleHelpers

/-! ### 2. Literal `\eqref{riv}`–`\eqref{siv}` and `\eqref{eq1x}`–`\eqref{eq2x}` Counterexamples -/

section IntegralIdentityCounterexamples

private lemma pureTime_shiftedExp_integrals_lt :
    let v_fn : ℝ → ℝ := fun τ ↦ Real.exp (-2 * τ + (1 + τ)⁻¹ - 1)
    (∫ τ in (0 : ℝ)..1, Real.exp (τ / 2) * (1 / 4) * v_fn τ) <
        (∫ τ in (0 : ℝ)..1, Real.exp τ * (1 + τ)⁻¹ ^ 2 * v_fn τ) ∧
      (∫ τ in (0 : ℝ)..1, Real.exp (τ / 2) * (1 + τ)⁻¹ ^ 2 * v_fn τ) <
        (∫ τ in (0 : ℝ)..1, Real.exp τ * (1 + τ)⁻¹ ^ 2 * v_fn τ) ∧
      (∫ τ in (0 : ℝ)..1, Real.exp τ * (1 / 4) * v_fn τ) <
        (∫ τ in (0 : ℝ)..1, Real.exp τ * (1 + τ)⁻¹ ^ 2 * v_fn τ) := by
  dsimp only
  let v_fn : ℝ → ℝ := fun τ ↦ Real.exp (-2 * τ + (1 + τ)⁻¹ - 1)
  have hv_c : ContinuousOn v_fn (Icc 0 1) := Real.continuous_exp.comp_continuousOn
    (((continuousOn_const.mul (continuousOn_id' (Icc 0 1))).add
      ((continuousOn_const.add (continuousOn_id' (Icc 0 1))).inv₀
        fun τ hτ ↦ by simp only [Pi.add_apply]; linarith [hτ.1])).sub continuousOn_const)
  have ha_c : ContinuousOn (fun τ : ℝ ↦ (1 + τ)⁻¹ ^ 2) (Icc 0 1) :=
    ((continuousOn_const.add (continuousOn_id' (Icc 0 1))).inv₀
      fun τ hτ ↦ by simp only [Pi.add_apply]; linarith [hτ.1]).pow 2
  have hE1_c : ContinuousOn (fun τ : ℝ ↦ Real.exp (τ / 2)) (Icc 0 1) :=
    (Real.continuous_exp.comp (continuous_id.div_const 2)).continuousOn
  have hE2_c : ContinuousOn Real.exp (Icc 0 1) := Real.continuous_exp.continuousOn
  have ha_lo {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) : (1 / 4 : ℝ) ≤ (1 + τ)⁻¹ ^ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ (1 + τ)⁻¹ :=
      (le_inv_comm₀ (by positivity) (by linarith [hτ.1])).mpr (by linarith [hτ.2])
    nlinarith
  have hv_lo {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) : Real.exp (-3) ≤ v_fn τ :=
    Real.exp_le_exp.mpr (by linarith [hτ.2, inv_nonneg.mpr (by linarith [hτ.1] : 0 ≤ 1 + τ)])
  let c₀ : ℝ := Real.exp (-3) * (4 / 9 - 1 / 4)
  let c₁ : ℝ := Real.exp (-3) / 16
  have h3 : (∫ τ in (0 : ℝ)..1, Real.exp τ * (1 / 4) * v_fn τ) <
      ∫ τ in (0 : ℝ)..1, Real.exp τ * (1 + τ)⁻¹ ^ 2 * v_fn τ := by
    refine integral_lt_of_le_of_gap_on_Icc (a := 0) (b := 1 / 2) (c₀ := c₀) le_rfl (by norm_num)
      (by norm_num) (by dsimp [c₀]; positivity) ((hE2_c.mul continuousOn_const).mul hv_c)
      ((hE2_c.mul ha_c).mul hv_c)
      (fun τ hτ ↦ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ha_lo hτ)
        (Real.exp_pos _).le) (Real.exp_pos _).le) fun τ hτ ↦ ?_
    have hτ1 : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1, hτ.2.trans (by norm_num)⟩
    have ha_gap : (4 / 9 : ℝ) ≤ (1 + τ)⁻¹ ^ 2 := by
      have h1 : (2 / 3 : ℝ) ≤ (1 + τ)⁻¹ :=
        (le_inv_comm₀ (by positivity) (by linarith [hτ.1])).mpr (by linarith [hτ.2])
      nlinarith
    have hEv : Real.exp (-3) ≤ Real.exp τ * v_fn τ := (one_mul _).symm.trans_le
      (mul_le_mul (Real.one_le_exp hτ.1) (hv_lo hτ1) (Real.exp_pos _).le (Real.exp_pos _).le)
    have hmul := mul_le_mul hEv (by linarith : 4 / 9 - 1 / 4 ≤ (1 + τ)⁻¹ ^ 2 - 1 / 4)
      (by norm_num) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    dsimp only [c₀] at hmul ⊢; linarith
  have h13 : (∫ τ in (0 : ℝ)..1, Real.exp (τ / 2) * (1 / 4) * v_fn τ) ≤
      ∫ τ in (0 : ℝ)..1, Real.exp τ * (1 / 4) * v_fn τ :=
    intervalIntegral.integral_mono_on zero_le_one
      (((hE1_c.mul continuousOn_const).mul hv_c).mono
        (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
      (((hE2_c.mul continuousOn_const).mul hv_c).mono
        (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
      fun τ hτ ↦ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by linarith [hτ.1])) (by norm_num)) (Real.exp_pos _).le
  have h2 : (∫ τ in (0 : ℝ)..1, Real.exp (τ / 2) * (1 + τ)⁻¹ ^ 2 * v_fn τ) <
      ∫ τ in (0 : ℝ)..1, Real.exp τ * (1 + τ)⁻¹ ^ 2 * v_fn τ := by
    refine integral_lt_of_le_of_gap_on_Icc (a := 1 / 2) (b := 1) (c₀ := c₁) (by norm_num)
      (by norm_num) le_rfl (by dsimp [c₁]; positivity) ((hE1_c.mul ha_c).mul hv_c)
      ((hE2_c.mul ha_c).mul hv_c) (fun τ hτ ↦ mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hτ.1])) (sq_nonneg _))
        (Real.exp_pos _).le) fun τ hτ ↦ ?_
    have hτ1 : τ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hτ.1], hτ.2⟩
    have hE_diff : 1 / 4 ≤ Real.exp τ - Real.exp (τ / 2) := by
      have hsq : Real.exp τ = Real.exp (τ / 2) * Real.exp (τ / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have hmul := mul_le_mul (Real.one_le_exp (by linarith [hτ.1] : 0 ≤ τ / 2))
        (by linarith [Real.add_one_le_exp (τ / 2), hτ.1] : 1 / 4 ≤ Real.exp (τ / 2) - 1)
        (by norm_num) (Real.exp_pos _).le
      linarith
    have h_av : (1 / 4 : ℝ) * Real.exp (-3) ≤ (1 + τ)⁻¹ ^ 2 * v_fn τ :=
      mul_le_mul (ha_lo hτ1) (hv_lo hτ1) (Real.exp_pos _).le (sq_nonneg _)
    have hmul := mul_le_mul hE_diff h_av (by positivity)
      (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith [hτ1.1])))
    dsimp only [c₁] at hmul ⊢; linarith
  exact ⟨h13.trans_lt h3, h2, h3⟩

private lemma pureTime_shiftedExp_riv_siv_ne {K : ℝ → ℝ}
    (hK : (∫ τ in (0 : ℝ)..1, K τ * (2 * Real.exp (-2 * τ + (1 + τ)⁻¹ - 1))) <
      ∫ τ in (0 : ℝ)..1, Real.exp τ * (1 + τ)⁻¹ ^ 2 * Real.exp (-2 * τ + (1 + τ)⁻¹ - 1)) :
    let v : ℝ → ℝ → ℝ := fun t _ ↦ Real.exp (-2 * t + (1 + t)⁻¹ - 1)
    Real.exp (2 * 1 / 2) * riemannR 2 1 (v 1 0) ≠ riemannR 2 1 1 -
      (∫ τ in (0 : ℝ)..1, Real.exp (2 * τ / 2) * (2 * riemannS 2 1 (v τ 0) / 2)) -
      ∫ τ in (0 : ℝ)..1, K τ * (riemannR 2 1 (v τ 0) + riemannS 2 1 (v τ 0)) ∧
    Real.exp (2 * 1 / 2) * riemannS 2 1 (v 1 0) ≠ riemannS 2 1 1 -
      (∫ τ in (0 : ℝ)..1, Real.exp (2 * τ / 2) * (2 * riemannR 2 1 (v τ 0) / 2)) -
      ∫ τ in (0 : ℝ)..1, K τ * (riemannR 2 1 (v τ 0) + riemannS 2 1 (v τ 0)) := by
  dsimp only
  have ha := isPerturbedDampingBound_pureTime (by norm_num : (0 : ℝ) ≤ 2)
  have ha_c := (isBoundedC1HalfSpace_iff.mp ha.boundedC1HalfSpace).1.continuousOn
  have hsol := isSeparatedVacuumEulerSolOn_pureTime_shiftedExp
  have h01 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have h_true_r := exp_mul_riemannR_eq (by norm_num : (1 : ℝ) < 2) hsol ha_c h01 2 0
  have h_true_s := exp_mul_riemannS_eq (by norm_num : (1 : ℝ) < 2) hsol ha_c h01 2 0
  have heq_t : ∀ τ : ℝ, Real.exp (2 * τ / 2) * ((2 + (1 + τ)⁻¹ ^ 2 - 2) / 2) *
      (Real.exp (-2 * τ + (1 + τ)⁻¹ - 1) + Real.exp (-2 * τ + (1 + τ)⁻¹ - 1)) =
      Real.exp τ * (1 + τ)⁻¹ ^ 2 * Real.exp (-2 * τ + (1 + τ)⁻¹ - 1) := fun τ ↦ by
    rw [show (2 : ℝ) * τ / 2 = τ by ring]; ring
  have heq_b : ∀ τ : ℝ, K τ * (Real.exp (-2 * τ + (1 + τ)⁻¹ - 1) +
      Real.exp (-2 * τ + (1 + τ)⁻¹ - 1)) = K τ * (2 * Real.exp (-2 * τ + (1 + τ)⁻¹ - 1)) :=
    fun τ ↦ by ring
  simp only [riemannR_one, riemannS_one] at h_true_r h_true_s ⊢
  simp_rw [heq_t] at h_true_r h_true_s
  simp_rw [heq_b]
  exact ⟨by linarith, by linarith⟩

/-- Counterexample to the literal `v2` shifted-exponential Duhamel identities `\eqref{riv}`–
`\eqref{siv}` (`main.tex`, `v2`, lines 585–590), which print both
$e^{\tau/2}$ instead of $e^{\mu_0 \tau / 2}$ and $\bar{a}(t, x_\pm(\tau))$ instead of
$\bar{a}(\tau, x_\pm(\tau))$: at $\gamma = 2$, $\mu_0 = 2$, $a(t, x) = 2 + (1 + t)^{-2}$
(`IsPerturbedDampingBound`, $a \ge 0$), and the smooth vacuum-separated solution $u \equiv 1$,
$v(t, x) = \exp(-2t + (1 + t)^{-1} - 1)$ on $[0, 1] \times \mathbb{R}$, both literal identities
fail at $(t, x) = (1, 0)$ (both jointly and when isolating either the $e^{\tau/2}$ weight or the
$\bar{a}(t, x_\pm(\tau))$ time evaluation). -/
theorem not_riv_siv_literal_exp_and_timeArg :
    let γ : ℝ := 2
    let μ₀ : ℝ := 2
    let a : ℝ → ℝ → ℝ := fun t _ ↦ 2 + (1 + t)⁻¹ ^ 2
    let u₀ : ℝ → ℝ := fun _ ↦ 1
    let v₀ : ℝ → ℝ := fun _ ↦ 1
    let u : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let v : ℝ → ℝ → ℝ := fun t _ ↦ Real.exp (-2 * t + (1 + t)⁻¹ - 1)
    1 < γ ∧ 0 < μ₀ ∧
    IsPerturbedDampingBound μ₀ a canonicalDampingTime 0 3 ∧
    (∀ t ≥ 0, ∀ x : ℝ, 0 ≤ a t x) ∧
    IsClassicalEulerDampedSolOn γ a u₀ v₀ 1 u v ∧
    IsSeparatedVacuumEulerSolOn γ a u₀ v₀ 1 u v ∧
    (Real.exp (μ₀ * 1 / 2) * riemannR γ (u 1 0) (v 1 0) ≠
      riemannR γ (u₀ (charCurveMinus γ u 1 0 0)) (v₀ (charCurveMinus γ u 1 0 0)) -
        (∫ τ in (0 : ℝ)..1, Real.exp (μ₀ * τ / 2) *
          (μ₀ * riemannS γ (u τ (charCurveMinus γ u 1 0 τ))
            (v τ (charCurveMinus γ u 1 0 τ)) / 2)) -
        ∫ τ in (0 : ℝ)..1, Real.exp (τ / 2) *
          ((a 1 (charCurveMinus γ u 1 0 τ) - μ₀) / 2) *
          (riemannR γ (u τ (charCurveMinus γ u 1 0 τ)) (v τ (charCurveMinus γ u 1 0 τ)) +
            riemannS γ (u τ (charCurveMinus γ u 1 0 τ)) (v τ (charCurveMinus γ u 1 0 τ))) ∧
     Real.exp (μ₀ * 1 / 2) * riemannS γ (u 1 0) (v 1 0) ≠
      riemannS γ (u₀ (charCurvePlus γ u 1 0 0)) (v₀ (charCurvePlus γ u 1 0 0)) -
        (∫ τ in (0 : ℝ)..1, Real.exp (μ₀ * τ / 2) *
          (μ₀ * riemannR γ (u τ (charCurvePlus γ u 1 0 τ))
            (v τ (charCurvePlus γ u 1 0 τ)) / 2)) -
        ∫ τ in (0 : ℝ)..1, Real.exp (τ / 2) *
          ((a 1 (charCurvePlus γ u 1 0 τ) - μ₀) / 2) *
          (riemannR γ (u τ (charCurvePlus γ u 1 0 τ)) (v τ (charCurvePlus γ u 1 0 τ)) +
            riemannS γ (u τ (charCurvePlus γ u 1 0 τ)) (v τ (charCurvePlus γ u 1 0 τ)))) ∧
    (Real.exp (μ₀ * 1 / 2) * riemannR γ (u 1 0) (v 1 0) ≠
      riemannR γ (u₀ (charCurveMinus γ u 1 0 0)) (v₀ (charCurveMinus γ u 1 0 0)) -
        (∫ τ in (0 : ℝ)..1, Real.exp (μ₀ * τ / 2) *
          (μ₀ * riemannS γ (u τ (charCurveMinus γ u 1 0 τ))
            (v τ (charCurveMinus γ u 1 0 τ)) / 2)) -
        ∫ τ in (0 : ℝ)..1, Real.exp (τ / 2) *
          ((a τ (charCurveMinus γ u 1 0 τ) - μ₀) / 2) *
          (riemannR γ (u τ (charCurveMinus γ u 1 0 τ)) (v τ (charCurveMinus γ u 1 0 τ)) +
            riemannS γ (u τ (charCurveMinus γ u 1 0 τ)) (v τ (charCurveMinus γ u 1 0 τ))) ∧
     Real.exp (μ₀ * 1 / 2) * riemannS γ (u 1 0) (v 1 0) ≠
      riemannS γ (u₀ (charCurvePlus γ u 1 0 0)) (v₀ (charCurvePlus γ u 1 0 0)) -
        (∫ τ in (0 : ℝ)..1, Real.exp (μ₀ * τ / 2) *
          (μ₀ * riemannR γ (u τ (charCurvePlus γ u 1 0 τ))
            (v τ (charCurvePlus γ u 1 0 τ)) / 2)) -
        ∫ τ in (0 : ℝ)..1, Real.exp (τ / 2) *
          ((a τ (charCurvePlus γ u 1 0 τ) - μ₀) / 2) *
          (riemannR γ (u τ (charCurvePlus γ u 1 0 τ)) (v τ (charCurvePlus γ u 1 0 τ)) +
            riemannS γ (u τ (charCurvePlus γ u 1 0 τ)) (v τ (charCurvePlus γ u 1 0 τ)))) ∧
    (Real.exp (μ₀ * 1 / 2) * riemannR γ (u 1 0) (v 1 0) ≠
      riemannR γ (u₀ (charCurveMinus γ u 1 0 0)) (v₀ (charCurveMinus γ u 1 0 0)) -
        (∫ τ in (0 : ℝ)..1, Real.exp (μ₀ * τ / 2) *
          (μ₀ * riemannS γ (u τ (charCurveMinus γ u 1 0 τ))
            (v τ (charCurveMinus γ u 1 0 τ)) / 2)) -
        ∫ τ in (0 : ℝ)..1, Real.exp (μ₀ * τ / 2) *
          ((a 1 (charCurveMinus γ u 1 0 τ) - μ₀) / 2) *
          (riemannR γ (u τ (charCurveMinus γ u 1 0 τ)) (v τ (charCurveMinus γ u 1 0 τ)) +
            riemannS γ (u τ (charCurveMinus γ u 1 0 τ)) (v τ (charCurveMinus γ u 1 0 τ))) ∧
     Real.exp (μ₀ * 1 / 2) * riemannS γ (u 1 0) (v 1 0) ≠
      riemannS γ (u₀ (charCurvePlus γ u 1 0 0)) (v₀ (charCurvePlus γ u 1 0 0)) -
        (∫ τ in (0 : ℝ)..1, Real.exp (μ₀ * τ / 2) *
          (μ₀ * riemannR γ (u τ (charCurvePlus γ u 1 0 τ))
            (v τ (charCurvePlus γ u 1 0 τ)) / 2)) -
        ∫ τ in (0 : ℝ)..1, Real.exp (μ₀ * τ / 2) *
          ((a 1 (charCurvePlus γ u 1 0 τ) - μ₀) / 2) *
          (riemannR γ (u τ (charCurvePlus γ u 1 0 τ)) (v τ (charCurvePlus γ u 1 0 τ)) +
            riemannS γ (u τ (charCurvePlus γ u 1 0 τ)) (v τ (charCurvePlus γ u 1 0 τ)))) := by
  have ha := isPerturbedDampingBound_pureTime (by norm_num : (0 : ℝ) ≤ 2)
  have hsol := isSeparatedVacuumEulerSolOn_pureTime_shiftedExp
  have h1 := pureTime_shiftedExp_riv_siv_ne
    (K := fun τ ↦ Real.exp (τ / 2) * ((2 + (1 + (1 : ℝ))⁻¹ ^ 2 - 2) / 2)) (by
      convert pureTime_shiftedExp_integrals_lt.1 using 3; ring)
  have h2 := pureTime_shiftedExp_riv_siv_ne
    (K := fun τ ↦ Real.exp (τ / 2) * ((2 + (1 + τ)⁻¹ ^ 2 - 2) / 2)) (by
      convert pureTime_shiftedExp_integrals_lt.2.1 using 3; ring)
  have h3 := pureTime_shiftedExp_riv_siv_ne
    (K := fun τ ↦ Real.exp (2 * τ / 2) * ((2 + (1 + (1 : ℝ))⁻¹ ^ 2 - 2) / 2)) (by
      convert pureTime_shiftedExp_integrals_lt.2.2 using 3
      rw [show (2 : ℝ) * _ / 2 = _ by ring]; ring)
  exact ⟨by norm_num, by norm_num, ha, fun _ _ _ ↦ by positivity,
    hsol.isClassicalEulerDampedSolOn, hsol, h1, h2, h3⟩

/-- Counterexample to the literal $s(t, y)$ spatial argument on the left-hand side of `\eqref{siv}`
(`main.tex`, `v2`, lines 588–590): on the local vacuum-separated
solution with $\gamma = 2$, $\mu_0 = 2$, `constAddCanonicalDamping 2` (`IsPerturbedDampingBound`),
$u_0 \equiv 1$, and $v_0 = \mathrm{quinticStep}$, taking $t = 0$, $x = 0$, and $y = 1$ refutes
$e^{\mu_0 t / 2} s(t, y) = \dots$ (both with the literal `v2` integrand and with the repaired
integrand) since $s(0, 1) = 8/15 \ne 0 = s(0, 0)$. -/
theorem not_siv_literal_spaceArg :
    let γ : ℝ := 2
    let μ₀ : ℝ := 2
    let a : ℝ → ℝ → ℝ := constAddCanonicalDamping μ₀
    let u₀ : ℝ → ℝ := fun _ ↦ 1
    let v₀ : ℝ → ℝ := quinticStep
    1 < γ ∧ 0 < μ₀ ∧
    IsPerturbedDampingBound μ₀ a canonicalDampingTime canonicalDampingSpace (3 + 2 * Real.pi) ∧
    (∀ t ≥ 0, ∀ x : ℝ, 0 ≤ a t x) ∧
    ∃ T > 0, ∃ u v : ℝ → ℝ → ℝ,
      IsClassicalEulerDampedSolOn γ a u₀ v₀ T u v ∧
      IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v ∧
      ∃ t ∈ Icc 0 T, ∃ x y : ℝ,
        Real.exp (μ₀ * t / 2) * riemannS γ (u t y) (v t y) ≠
          riemannS γ (u₀ (charCurvePlus γ u t x 0)) (v₀ (charCurvePlus γ u t x 0)) -
            (∫ τ in (0 : ℝ)..t, Real.exp (μ₀ * τ / 2) *
              (μ₀ * riemannR γ (u τ (charCurvePlus γ u t x τ))
                (v τ (charCurvePlus γ u t x τ)) / 2)) -
            ∫ τ in (0 : ℝ)..t, Real.exp (τ / 2) *
              ((a t (charCurvePlus γ u t x τ) - μ₀) / 2) *
              (riemannR γ (u τ (charCurvePlus γ u t x τ)) (v τ (charCurvePlus γ u t x τ)) +
                riemannS γ (u τ (charCurvePlus γ u t x τ)) (v τ (charCurvePlus γ u t x τ))) ∧
        Real.exp (μ₀ * t / 2) * riemannS γ (u t y) (v t y) ≠
          riemannS γ (u₀ (charCurvePlus γ u t x 0)) (v₀ (charCurvePlus γ u t x 0)) -
            (∫ τ in (0 : ℝ)..t, Real.exp (μ₀ * τ / 2) *
              (μ₀ * riemannR γ (u τ (charCurvePlus γ u t x τ))
                (v τ (charCurvePlus γ u t x τ)) / 2)) -
            ∫ τ in (0 : ℝ)..t, Real.exp (μ₀ * τ / 2) *
              ((a τ (charCurvePlus γ u t x τ) - μ₀) / 2) *
              (riemannR γ (u τ (charCurvePlus γ u t x τ)) (v τ (charCurvePlus γ u t x τ)) +
                riemannS γ (u τ (charCurvePlus γ u t x τ)) (v τ (charCurvePlus γ u t x τ))) := by
  dsimp only
  have hdamp := isPerturbedDampingBound_constAddCanonicalDamping (by norm_num : (0 : ℝ) ≤ 2)
  have ha_nn := constAddCanonicalDamping_nonneg (by norm_num : (0 : ℝ) ≤ 2)
  obtain ⟨T, hT, u, v, hsol⟩ := exists_isSeparatedVacuumEulerSolOn_local
    (by norm_num : (1 : ℝ) < 2) hdamp.boundedC1HalfSpace
    (isBoundedC1Real_const 1) isBoundedC1Real_quinticStep ⟨1, one_pos, fun _ ↦ le_rfl⟩
  refine ⟨by norm_num, by norm_num, hdamp, ha_nn, T, hT, u, v, hsol.isClassicalEulerDampedSolOn,
    hsol, 0, ⟨le_rfl, hT.le⟩, 0, 1, ?_⟩
  simp only [mul_zero, zero_div, Real.exp_zero, one_mul, hsol.isClassicalEulerDampedSolOn.init_u,
    hsol.isClassicalEulerDampedSolOn.init_v, charCurvePlus_self 2 u le_rfl 0, integral_same,
    sub_zero, riemannS_one, quinticStep_of_one_le le_rfl, quinticStep_zero]
  norm_num

private lemma riccati_pureTime_const_damping_int {A : ℝ → ℝ} (hA0 : A 0 = 1)
    (hA_deriv : ∀ τ ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt A (A τ * ((1 + τ)⁻¹ ^ 2 / 2)) (Icc 0 1) τ) :
    (∫ τ in (0 : ℝ)..1,
      derivWithin (fun s ↦ A s * (1 + (1 : ℝ))⁻¹ ^ 2) (Icc 0 1) τ * thetaAux 2 2) =
      (A 1 * (1 / 4) - 1 / 4) * thetaAux 2 2 := by
  let F : ℝ → ℝ := fun s ↦ A s * (1 / 4 : ℝ) * thetaAux 2 2
  have hA_c : ContinuousOn A (Icc 0 1) := fun s hs ↦ (hA_deriv s hs).continuousWithinAt
  have ha_c : ContinuousOn (fun τ : ℝ ↦ (1 + τ)⁻¹ ^ 2) (Icc 0 1) :=
    ((continuousOn_const.add (continuousOn_id' (Icc 0 1))).inv₀
      fun τ hτ ↦ by simp only [Pi.add_apply]; linarith [hτ.1]).pow 2
  have hdw_eq : ∀ τ ∈ Icc (0 : ℝ) 1,
      derivWithin (fun s ↦ A s * (1 + (1 : ℝ))⁻¹ ^ 2) (Icc 0 1) τ * thetaAux 2 2 =
        A τ * ((1 + τ)⁻¹ ^ 2 / 2) * (1 / 4) * thetaAux 2 2 := fun τ hτ ↦ by
    rw [show (1 + (1 : ℝ))⁻¹ ^ 2 = (1 / 4 : ℝ) by norm_num,
      ((hA_deriv τ hτ).mul_const (1 / 4 : ℝ)).derivWithin (uniqueDiffOn_Icc one_pos τ hτ)]
  have hg_c : ContinuousOn (fun τ ↦ derivWithin (fun s ↦ A s * (1 + (1 : ℝ))⁻¹ ^ 2)
      (Icc 0 1) τ * thetaAux 2 2) (Icc 0 1) :=
    (((hA_c.mul (ha_c.div_const 2)).mul continuousOn_const).mul continuousOn_const).congr hdw_eq
  have hF_d : ∀ τ ∈ Ioo (0 : ℝ) 1, HasDerivAt F
      (derivWithin (fun s ↦ A s * (1 + (1 : ℝ))⁻¹ ^ 2) (Icc 0 1) τ * thetaAux 2 2) τ :=
    fun τ hτ ↦ by
      have hτ_i : τ ∈ Icc 0 1 := Ioo_subset_Icc_self hτ
      rw [hdw_eq τ hτ_i]
      have hd := ((hA_deriv τ hτ_i).hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)).mul_const
        (1 / 4 * thetaAux 2 2)
      exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by dsimp [F]; ring)).congr_deriv
        (by ring)
  have hftc := integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    ((hA_c.mul continuousOn_const).mul continuousOn_const) hF_d
    (hg_c.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  simp only [Pi.mul_apply] at hftc; rw [hftc, hA0]; ring

/-- Counterexample complementing `not_riccati_without_half_factor` by refuting the two remaining
literal discrepancies in `\eqref{eq1x}`–`\eqref{eq2x}` (`main.tex`,
`v2`, lines 626–638; specifically lines 627, 634, 635) even when the missing factor $1/2$ is
included:
1. Using $a(t, x_\pm(\tau))$ instead of $a(\tau, x_\pm(\tau))$ inside the first integral fails on
   $(u, v) = (2, 0)$ with $\gamma = 2$ and $a(t, x) = (1 + t)^{-2}$ at $(t, x_0) = (1, 0)$.
2. Using $A_+(t, x) = A_+(t, t, x)$ instead of $A_+(t, 0, x)$ in the boundary term of `\eqref{eq2x}`
   fails on $(u, v) = (2, 0)$ with $\gamma = 2$ and `canonicalDamping` at $(t, x_0) = (1, 1)$. -/
theorem not_riccati_literal_timeArg_and_factor :
    (let γ : ℝ := 2
     let a : ℝ → ℝ → ℝ := fun t _ ↦ (1 + t)⁻¹ ^ 2
     let u : ℝ → ℝ → ℝ := fun _ _ ↦ 2
     let v : ℝ → ℝ → ℝ := fun _ _ ↦ 0
     IsSeparatedDampingBound a canonicalDampingTime 0 3 ∧
     IsSeparatedVacuumEulerSolOn γ a (fun _ ↦ 2) 0 1 u v ∧
     riccatiY γ a u v 0 1 ≠
       riccatiY γ a u v 0 0 +
       (1 / 2) * (∫ τ in (0 : ℝ)..1,
         derivWithin (fun s ↦ dampingFactorMinus γ a u s 0 0 * a 1 (charCurveMinus γ u 0 0 s))
           (Icc 0 1) τ * thetaAux γ (u τ (charCurveMinus γ u 0 0 τ))) -
       (1 / 2) * (dampingFactorMinus γ a u 1 0 0 * a 1 (charCurveMinus γ u 0 0 1) *
         thetaAux γ (u 1 (charCurveMinus γ u 0 0 1)) - a 0 0 * thetaAux γ (u 0 0)) -
       (∫ τ in (0 : ℝ)..1,
         dampingFactorMinus γ a u τ 0 0 *
           (deriv (fun z ↦ a τ z) (charCurveMinus γ u 0 0 τ) / 2) *
           Real.sqrt (lagrangianSoundSpeed γ (u τ (charCurveMinus γ u 0 0 τ))) *
           (riemannR γ (u τ (charCurveMinus γ u 0 0 τ)) (v τ (charCurveMinus γ u 0 0 τ)) +
             riemannS γ (u τ (charCurveMinus γ u 0 0 τ)) (v τ (charCurveMinus γ u 0 0 τ)))) -
       (∫ τ in (0 : ℝ)..1,
         (dampingFactorMinus γ a u τ 0 0)⁻¹ * ((γ + 1) / 4) *
           (u τ (charCurveMinus γ u 0 0 τ)) ^ ((γ - 3) / 4) * (riccatiY γ a u v 0 τ) ^ 2) ∧
     riccatiQ γ a u v 0 1 ≠
       riccatiQ γ a u v 0 0 +
       (1 / 2) * (∫ τ in (0 : ℝ)..1,
         derivWithin (fun s ↦ dampingFactorPlus γ a u s 0 0 * a 1 (charCurvePlus γ u 0 0 s))
           (Icc 0 1) τ * thetaAux γ (u τ (charCurvePlus γ u 0 0 τ))) -
       (1 / 2) * (dampingFactorPlus γ a u 1 0 0 * a 1 (charCurvePlus γ u 0 0 1) *
         thetaAux γ (u 1 (charCurvePlus γ u 0 0 1)) - a 0 0 * thetaAux γ (u 0 0)) -
       (∫ τ in (0 : ℝ)..1,
         dampingFactorPlus γ a u τ 0 0 *
           (deriv (fun z ↦ a τ z) (charCurvePlus γ u 0 0 τ) / 2) *
           Real.sqrt (lagrangianSoundSpeed γ (u τ (charCurvePlus γ u 0 0 τ))) *
           (riemannR γ (u τ (charCurvePlus γ u 0 0 τ)) (v τ (charCurvePlus γ u 0 0 τ)) +
             riemannS γ (u τ (charCurvePlus γ u 0 0 τ)) (v τ (charCurvePlus γ u 0 0 τ)))) -
       (∫ τ in (0 : ℝ)..1,
         (dampingFactorPlus γ a u τ 0 0)⁻¹ * ((γ + 1) / 4) *
           (u τ (charCurvePlus γ u 0 0 τ)) ^ ((γ - 3) / 4) * (riccatiQ γ a u v 0 τ) ^ 2)) ∧
    (let γ : ℝ := 2
     let a : ℝ → ℝ → ℝ := canonicalDamping
     let u : ℝ → ℝ → ℝ := fun _ _ ↦ 2
     let v : ℝ → ℝ → ℝ := fun _ _ ↦ 0
     IsSeparatedVacuumEulerSolOn γ a (fun _ ↦ 2) 0 1 u v ∧
     dampingFactorPlus γ a u 1 1 1 ≠ dampingFactorPlus γ a u 1 0 1 ∧
     riccatiQ γ a u v 1 1 ≠
       riccatiQ γ a u v 1 0 +
       (1 / 2) * (∫ τ in (0 : ℝ)..1,
         derivWithin (fun s ↦ dampingFactorPlus γ a u s 0 1 * a s (charCurvePlus γ u 0 1 s))
           (Icc 0 1) τ * thetaAux γ (u τ (charCurvePlus γ u 0 1 τ))) -
       (1 / 2) * (dampingFactorPlus γ a u 1 1 1 * a 1 (charCurvePlus γ u 0 1 1) *
         thetaAux γ (u 1 (charCurvePlus γ u 0 1 1)) - a 0 1 * thetaAux γ (u 0 1)) -
       (∫ τ in (0 : ℝ)..1,
         dampingFactorPlus γ a u τ 0 1 *
           (deriv (fun z ↦ a τ z) (charCurvePlus γ u 0 1 τ) / 2) *
           Real.sqrt (lagrangianSoundSpeed γ (u τ (charCurvePlus γ u 0 1 τ))) *
           (riemannR γ (u τ (charCurvePlus γ u 0 1 τ)) (v τ (charCurvePlus γ u 0 1 τ)) +
             riemannS γ (u τ (charCurvePlus γ u 0 1 τ)) (v τ (charCurvePlus γ u 0 1 τ)))) -
       (∫ τ in (0 : ℝ)..1,
         (dampingFactorPlus γ a u τ 0 1)⁻¹ * ((γ + 1) / 4) *
           (u τ (charCurvePlus γ u 0 1 τ)) ^ ((γ - 3) / 4) *
           (riccatiQ γ a u v 1 τ) ^ 2)) := by
  have hγ : (1 : ℝ) < 2 := one_lt_two
  have hθ : 0 < thetaAux 2 2 := by
    rw [thetaAux_of_ne_three (by norm_num : (2 : ℝ) ≠ 3)]
    have hgt : (1 : ℝ) < (2 : ℝ) ^ ((3 - (2 : ℝ)) / 4) := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num : (0 : ℝ) < (3 - 2) / 4)
    linarith
  have hrs_zero : riemannR 2 2 0 + riemannS 2 2 0 = 0 := by simpa using riemannR_add_riemannS 2 2 0
  refine ⟨?_, ?_⟩
  · dsimp only
    let a : ℝ → ℝ → ℝ := fun t _ ↦ (1 + t)⁻¹ ^ 2
    let u : ℝ → ℝ → ℝ := fun _ _ ↦ 2
    let v : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    have ha := isSeparatedDampingBound_pureTime
    have ha_c := (isBoundedC1HalfSpace_iff.mp ha.boundedC1HalfSpace).1.continuousOn
    have hsol := isSeparatedVacuumEulerSolOn_const 2 a two_pos zero_le_one
    have hY0 (t : ℝ) : riccatiY 2 a u v 0 t = 0 := by
      rw [riccatiY_def, show (fun y ↦ riemannR 2 (u t y) (v t y)) = fun _ ↦ riemannR 2 2 0 from rfl,
        deriv_const, mul_zero]
    have hQ0 (t : ℝ) : riccatiQ 2 a u v 0 t = 0 := by
      rw [riccatiQ_def, show (fun y ↦ riemannS 2 (u t y) (v t y)) = fun _ ↦ riemannS 2 2 0 from rfl,
        deriv_const, mul_zero]
    have h01 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    have hAm := riccati_pureTime_const_damping_int (A := fun s ↦ dampingFactorMinus 2 a u s 0 0)
      (dampingFactorMinus_zero 2 a u 0 0)
      fun τ hτ ↦ hasDerivWithinAt_dampingFactorMinus hsol ha_c h01 hτ 0
    have hAp := riccati_pureTime_const_damping_int (A := fun s ↦ dampingFactorPlus 2 a u s 0 0)
      (dampingFactorPlus_zero 2 a u 0 0)
      fun τ hτ ↦ hasDerivWithinAt_dampingFactorPlus hsol ha_c h01 hτ 0
    have ha1_val : (1 + (1 : ℝ))⁻¹ ^ 2 = 1 / 4 := by norm_num
    have ha0_val : (1 + (0 : ℝ))⁻¹ ^ 2 = 1 := by norm_num
    refine ⟨ha, hsol, ?_, ?_⟩
    · have h2 : (∫ τ in (0 : ℝ)..1, dampingFactorMinus 2 a u τ 0 0 *
          (deriv (fun z ↦ a τ z) (charCurveMinus 2 u 0 0 τ) / 2) *
          Real.sqrt (lagrangianSoundSpeed 2 2) * (riemannR 2 2 0 + riemannS 2 2 0)) = 0 := by
        simp [hrs_zero]
      have h3 : (∫ τ in (0 : ℝ)..1, (dampingFactorMinus 2 a u τ 0 0)⁻¹ * ((2 + 1) / 4) *
          (2 : ℝ) ^ (((2 : ℝ) - 3) / 4) * (riccatiY 2 a u v 0 τ) ^ 2) = 0 := by simp [hY0]
      dsimp only [a, u, v] at hY0 hAm h2 h3
      rw [hY0 1, hY0 0, hAm, h2, h3, ha1_val, ha0_val]; linarith
    · have h2 : (∫ τ in (0 : ℝ)..1, dampingFactorPlus 2 a u τ 0 0 *
          (deriv (fun z ↦ a τ z) (charCurvePlus 2 u 0 0 τ) / 2) *
          Real.sqrt (lagrangianSoundSpeed 2 2) * (riemannR 2 2 0 + riemannS 2 2 0)) = 0 := by
        simp [hrs_zero]
      have h3 : (∫ τ in (0 : ℝ)..1, (dampingFactorPlus 2 a u τ 0 0)⁻¹ * ((2 + 1) / 4) *
          (2 : ℝ) ^ (((2 : ℝ) - 3) / 4) * (riccatiQ 2 a u v 0 τ) ^ 2) = 0 := by simp [hQ0]
      dsimp only [a, u, v] at hQ0 hAp h2 h3
      rw [hQ0 1, hQ0 0, hAp, h2, h3, ha1_val, ha0_val]; linarith
  · dsimp only
    let a : ℝ → ℝ → ℝ := canonicalDamping
    let u : ℝ → ℝ → ℝ := fun _ _ ↦ 2
    let v : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    have ha_c1 := isSeparatedDampingBound_canonicalDamping.boundedC1HalfSpace
    have ha_cont := (isBoundedC1HalfSpace_iff.mp ha_c1).1.continuousOn
    have hsol := isSeparatedVacuumEulerSolOn_const 2 a two_pos zero_le_one
    have h01 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    have h11 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
    let c2 : ℝ := lagrangianSoundSpeed 2 2
    have hc2_pos : 0 < c2 := lagrangianSoundSpeed_pos two_pos
    have hc2_sq : c2 ^ 2 = 1 / 8 := by
      dsimp only [c2]
      rw [lagrangianSoundSpeed_def, sq, ← Real.rpow_add two_pos,
        show -((2 : ℝ) + 1) / 2 + -((2 : ℝ) + 1) / 2 = -((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg two_pos.le, Real.rpow_natCast]; norm_num
    have hc2_lt : c2 < 1 / 2 :=
      lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [hc2_sq]; norm_num)
    have hxp0 (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1) : charCurvePlus 2 u 0 1 σ = 1 + c2 * σ := by
      rw [charCurvePlus_eq_integral hsol h01 hσ 1]
      simp only [c2, intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
    have hxp1 (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1) : charCurvePlus 2 u 1 1 σ = 1 + c2 * (σ - 1) := by
      rw [charCurvePlus_eq_integral hsol h11 hσ 1]
      simp only [c2, intervalIntegral.integral_const, smul_eq_mul]; ring
    have hA_lt : dampingFactorPlus 2 a u 1 0 1 < dampingFactorPlus 2 a u 1 1 1 := by
      rw [dampingFactorPlus_def, dampingFactorPlus_def, Real.exp_lt_exp]
      have hcont (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
          ContinuousOn (fun σ ↦ a σ (charCurvePlus 2 u t 1 σ) / 2) (Icc 0 1) :=
        ((ha_cont.comp (continuousOn_id.prodMk (continuousOn_charCurvePlus hsol ht 1))
          fun _ hσ ↦ ⟨hσ.1, mem_univ _⟩)).div_const 2
      let c₀ : ℝ := ((1 + (1 - c2 / 2) ^ 2)⁻¹ - 1 / 2) / 2
      have hc₀ : 0 < c₀ := by
        have hinv_gt : (1 / 2 : ℝ) < (1 + (1 - c2 / 2) ^ 2)⁻¹ := by
          rw [lt_inv_comm₀ (by positivity) (by positivity)]; nlinarith
        dsimp only [c₀]; linarith
      refine integral_lt_of_le_of_gap_on_Icc (a := 0) (b := 1 / 2) le_rfl (by norm_num)
        (by norm_num) hc₀ (hcont 0 h01) (hcont 1 h11) (fun σ hσ ↦ ?_) (fun σ hσ ↦ ?_)
      · rw [hxp0 σ hσ, hxp1 σ hσ, show a = canonicalDamping from rfl, canonicalDamping_def,
          canonicalDamping_def]
        have hsq : (1 + c2 * (σ - 1)) ^ 2 ≤ (1 + c2 * σ) ^ 2 :=
          (sq_le_sq₀ (by nlinarith [hσ.1]) (by nlinarith [hσ.1])).mpr (by nlinarith [hσ.1, hσ.2])
        have hinv : (1 + (1 + c2 * σ) ^ 2)⁻¹ ≤ (1 + (1 + c2 * (σ - 1)) ^ 2)⁻¹ :=
          inv_anti₀ (by positivity) (by linarith)
        linarith
      · have hσ1 : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ.1, hσ.2.trans (by norm_num)⟩
        rw [hxp0 σ hσ1, hxp1 σ hσ1, show a = canonicalDamping from rfl, canonicalDamping_def,
          canonicalDamping_def]
        have hlo0 : 1 ≤ 1 + c2 * σ := by nlinarith [hσ.1, hc2_pos.le]
        have hsq0 : (1 : ℝ) ≤ (1 + c2 * σ) ^ 2 := by nlinarith [hlo0]
        have hinv0 : (1 + (1 + c2 * σ) ^ 2)⁻¹ ≤ 1 / 2 :=
          (inv_anti₀ (by norm_num : (0 : ℝ) < 2) (by linarith)).trans (by norm_num)
        have hsq1 : (1 + c2 * (σ - 1)) ^ 2 ≤ (1 - c2 / 2) ^ 2 :=
          (sq_le_sq₀ (by nlinarith [hσ.1]) (by linarith)).mpr (by nlinarith [hσ.2])
        have hinv1 : (1 + (1 - c2 / 2) ^ 2)⁻¹ ≤ (1 + (1 + c2 * (σ - 1)) ^ 2)⁻¹ :=
          inv_anti₀ (by positivity) (by linarith)
        dsimp only [c₀]; linarith
    have ha1_pos : 0 < a 1 (charCurvePlus 2 u 0 1 1) := by
      rw [show a = canonicalDamping from rfl, canonicalDamping_def]; positivity
    refine ⟨hsol, hA_lt.ne', fun h_false ↦ ?_⟩
    have h_true := riccatiQ_eq hγ hsol ha_c1 h11 1
    have hpos : 0 < (1 / 2 : ℝ) * ((dampingFactorPlus 2 a u 1 1 1 -
        dampingFactorPlus 2 a u 1 0 1) * a 1 (charCurvePlus 2 u 0 1 1) * thetaAux 2 2) :=
      mul_pos (by norm_num) (mul_pos (mul_pos (sub_pos.mpr hA_lt) ha1_pos) hθ)
    linarith [h_true, h_false]

end IntegralIdentityCounterexamples

/-! ### 3. Counterexample to Literal `\eqref{rsx}` Signs -/

section RsxCounterexample

/-- Counterexample to both literal quadratic terms in `\eqref{rsx}`
(`main.tex`, `v2`, lines 592–597): on the genuine local
vacuum-separated solution from $u_0(x) = 1 + \frac{1}{4}\mathrm{quinticStep}(x)$,
$v_0(x) = \frac{1}{2}\mathrm{quinticStep}(x)$ with $\gamma = 2$ and `canonicalDamping`, one has
$r_x(0, 0) = 3/4$ and $s_x(0, 0) = 1/4$, refuting both the printed $(c'/2c) r_x (s_x - r_x)$ term
and the printed $(c'/2c) r_x (r_x - s_x)$ term at $\tau = 0, x_0 = 0$. -/
theorem not_rsx_literal_signs :
    let γ : ℝ := 2
    let a : ℝ → ℝ → ℝ := canonicalDamping
    let u₀ : ℝ → ℝ := fun x ↦ 1 + (1 / 4) * quinticStep x
    let v₀ : ℝ → ℝ := fun x ↦ (1 / 2) * quinticStep x
    1 < γ ∧
    IsSeparatedDampingBound
      a canonicalDampingTime canonicalDampingSpace (3 + 2 * Real.pi) ∧
    IsBoundedC1Real u₀ ∧
    IsBoundedC1Real v₀ ∧
    (∃ δ₀ > 0, ∀ x : ℝ, δ₀ ≤ u₀ x) ∧ ∃ T > 0, ∃ u v : ℝ → ℝ → ℝ,
      IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v ∧
      ¬ HasDerivWithinAt
          (fun s ↦ deriv (fun y ↦ riemannR γ (u s y) (v s y)) (charCurveMinus γ u 0 0 s))
          ((deriv (lagrangianSoundSpeed γ) (u 0 (charCurveMinus γ u 0 0 0)) /
              (2 * lagrangianSoundSpeed γ (u 0 (charCurveMinus γ u 0 0 0)))) *
            deriv (fun y ↦ riemannR γ (u 0 y) (v 0 y)) (charCurveMinus γ u 0 0 0) *
            (deriv (fun y ↦ riemannS γ (u 0 y) (v 0 y)) (charCurveMinus γ u 0 0 0) -
              deriv (fun y ↦ riemannR γ (u 0 y) (v 0 y)) (charCurveMinus γ u 0 0 0)) -
            (a 0 (charCurveMinus γ u 0 0 0) / 2) *
              (deriv (fun y ↦ riemannR γ (u 0 y) (v 0 y)) (charCurveMinus γ u 0 0 0) +
                deriv (fun y ↦ riemannS γ (u 0 y) (v 0 y)) (charCurveMinus γ u 0 0 0)) -
            (deriv (fun z ↦ a 0 z) (charCurveMinus γ u 0 0 0) / 2) *
              (riemannR γ (u 0 (charCurveMinus γ u 0 0 0)) (v 0 (charCurveMinus γ u 0 0 0)) +
                riemannS γ (u 0 (charCurveMinus γ u 0 0 0)) (v 0 (charCurveMinus γ u 0 0 0))))
          (Icc 0 T) 0 ∧
      ¬ HasDerivWithinAt
          (fun s ↦ deriv (fun y ↦ riemannS γ (u s y) (v s y)) (charCurvePlus γ u 0 0 s))
          ((deriv (lagrangianSoundSpeed γ) (u 0 (charCurvePlus γ u 0 0 0)) /
              (2 * lagrangianSoundSpeed γ (u 0 (charCurvePlus γ u 0 0 0)))) *
            deriv (fun y ↦ riemannR γ (u 0 y) (v 0 y)) (charCurvePlus γ u 0 0 0) *
            (deriv (fun y ↦ riemannR γ (u 0 y) (v 0 y)) (charCurvePlus γ u 0 0 0) -
              deriv (fun y ↦ riemannS γ (u 0 y) (v 0 y)) (charCurvePlus γ u 0 0 0)) -
            (a 0 (charCurvePlus γ u 0 0 0) / 2) *
              (deriv (fun y ↦ riemannR γ (u 0 y) (v 0 y)) (charCurvePlus γ u 0 0 0) +
                deriv (fun y ↦ riemannS γ (u 0 y) (v 0 y)) (charCurvePlus γ u 0 0 0)) -
            (deriv (fun z ↦ a 0 z) (charCurvePlus γ u 0 0 0) / 2) *
              (riemannR γ (u 0 (charCurvePlus γ u 0 0 0)) (v 0 (charCurvePlus γ u 0 0 0)) +
                riemannS γ (u 0 (charCurvePlus γ u 0 0 0)) (v 0 (charCurvePlus γ u 0 0 0))))
          (Icc 0 T) 0 := by
  dsimp only
  let u₀ : ℝ → ℝ := fun x ↦ 1 + (1 / 4) * quinticStep x
  let v₀ : ℝ → ℝ := fun x ↦ (1 / 2) * quinticStep x
  have hq := isBoundedC1Real_quinticStep
  have hu₀_c1 : IsBoundedC1Real u₀ := by
    refine isBoundedC1Real_iff.mpr ⟨contDiff_const.add (contDiff_const.mul hq.contDiff),
      2, by norm_num, fun x ↦ ?_⟩
    have hd : HasDerivAt u₀ ((1 / 4 : ℝ) * deriv quinticStep x) x :=
      ((((hasDerivAt_quinticStep x).const_mul (1 / 4 : ℝ)).const_add 1).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by rw [deriv_quinticStep])
    rw [hd.deriv, abs_mul, show |(1 / 4 : ℝ)| = 1 / 4 by norm_num]
    have hqb := abs_quinticStep_le x; have hqd := abs_deriv_quinticStep_le x
    refine ⟨(abs_add_le _ _).trans ?_, by linarith⟩
    rw [abs_one, abs_mul, show |(1 / 4 : ℝ)| = 1 / 4 by norm_num]; linarith
  have hv₀_c1 : IsBoundedC1Real v₀ := by
    refine isBoundedC1Real_iff.mpr ⟨contDiff_const.mul hq.contDiff, 1, zero_le_one, fun x ↦ ?_⟩
    have hd : HasDerivAt v₀ ((1 / 2 : ℝ) * deriv quinticStep x) x :=
      (((hasDerivAt_quinticStep x).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by rw [deriv_quinticStep])
    rw [hd.deriv, abs_mul, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    exact ⟨by linarith [abs_quinticStep_le x], by linarith [abs_deriv_quinticStep_le x]⟩
  have hsep : ∃ δ₀ > 0, ∀ x : ℝ, δ₀ ≤ u₀ x := ⟨13 / 15, by norm_num, fun x ↦ by
    have hlo := (quinticStep_mem_Icc x).1; dsimp only [u₀]; linarith⟩
  have ha := isSeparatedDampingBound_canonicalDamping
  obtain ⟨T, hT, u, v, hsol⟩ := exists_isSeparatedVacuumEulerSolOn_local (by norm_num : (1 : ℝ) < 2)
    ha.boundedC1HalfSpace hu₀_c1 hv₀_c1 hsep
  have hcl := hsol.isClassicalEulerDampedSolOn
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hud : HasDerivAt u₀ (1 / 4) 0 :=
    ((((hasDerivAt_quinticStep 0).const_mul (1 / 4 : ℝ)).const_add 1).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by norm_num)
  have hvd : HasDerivAt v₀ (1 / 2) 0 :=
    (((hasDerivAt_quinticStep 0).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by norm_num)
  have hdη : HasDerivAt (fun y ↦ lagrangianEnthalpyAux 2 (u₀ y)) (-1 / 4) 0 := by
    have h := (hasDerivAt_lagrangianEnthalpyAux (by norm_num : (1 : ℝ) < 2)
      (by rw [show u₀ 0 = 1 by simp [u₀]]; exact one_pos)).comp 0 hud
    rw [show u₀ 0 =
      1 by simp [u₀], lagrangianSoundSpeed_one] at h; exact h.congr_deriv (by norm_num)
  have hu00 : u 0 0 = 1 := by rw [hcl.init_u 0]; simp [u₀]
  have hrx : deriv (fun y ↦ riemannR 2 (u 0 y) (v 0 y)) 0 = 3 / 4 := by
    rw [show (fun y ↦ riemannR 2 (u 0 y) (v 0 y)) = fun y ↦ riemannR 2 (u₀ y) (v₀ y) from
      funext fun y ↦ by rw [hcl.init_u y, hcl.init_v y]]
    rw [(((hvd.sub hdη).add_const (2 / ((2 : ℝ) - 1))).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ riemannR_def 2 (u₀ y) (v₀ y))).deriv]; norm_num
  have hsx : deriv (fun y ↦ riemannS 2 (u 0 y) (v 0 y)) 0 = 1 / 4 := by
    rw [show (fun y ↦ riemannS 2 (u 0 y) (v 0 y)) = fun y ↦ riemannS 2 (u₀ y) (v₀ y) from
      funext fun y ↦ by rw [hcl.init_u y, hcl.init_v y]]
    rw [(((hvd.add hdη).sub_const (2 / ((2 : ℝ) - 1))).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ riemannS_def 2 (u₀ y) (v₀ y))).deriv]; norm_num
  have hdc : deriv (lagrangianSoundSpeed 2) 1 = -3 / 2 := by
    rw [deriv_lagrangianSoundSpeed one_pos, Real.one_rpow]; norm_num
  refine ⟨by norm_num, ha, hu₀_c1, hv₀_c1, hsep, T, hT, u, v, hsol, fun h_lit ↦ ?_, fun h_lit ↦ ?_⟩
  · have h_true := hasDerivWithinAt_deriv_riemannR_charCurveMinus (by norm_num : (1 : ℝ) < 2)
      hsol ha.boundedC1HalfSpace hT h0 0
    have heq := (h_true.derivWithin (uniqueDiffOn_Icc hT 0 h0)).symm.trans
      (h_lit.derivWithin (uniqueDiffOn_Icc hT 0 h0))
    simp only [charCurveMinus_self 2 u le_rfl 0, hu00, hdc, lagrangianSoundSpeed_one, hrx, hsx]
      at heq
    linarith
  · have h_true := hasDerivWithinAt_deriv_riemannS_charCurvePlus (by norm_num : (1 : ℝ) < 2)
      hsol ha.boundedC1HalfSpace hT h0 0
    have heq := (h_true.derivWithin (uniqueDiffOn_Icc hT 0 h0)).symm.trans
      (h_lit.derivWithin (uniqueDiffOn_Icc hT 0 h0))
    simp only [charCurvePlus_self 2 u le_rfl 0, hu00, hdc, lagrangianSoundSpeed_one, hrx, hsx]
      at heq
    linarith

end RsxCounterexample

/-! ### 4. Counterexample to Literal Lemma 2.2 (`\label{esA}`, `\eqref{A-1}`) -/

section LemmaEsACounterexample

/-- Counterexample to the literal exponential weight $e^{\mu_0(\tau - t)/2}$ in `\eqref{A-1}`
and $e^{\mu_0(t - \tau)/2}$ in the proof of Lemma 2.2 (`\label{esA}`,
`main.tex`, `v2`, lines 669–695): at $\gamma = 2$, $\mu_0 = 2$,
$a = \mathrm{constAddCanonicalDamping}\,2$ (`IsPerturbedDampingBound`, $a \ge 0$), and the
stationary solution $(u, v) = (1, 0)$ (which satisfies `\eqref{bo1}` globally):
1. On $[0, 1]$, the proof identity at line 679 fails at $(\tau, t, x) = (0, 1, 0)$ for both
   $A_+$ and $A_-$.
2. For every constant $C > 0$, taking $T = \max 1 C$ yields $A_\pm(T, T, 0) \ge e^T > C =
   C e^{\mu_0(T - T)/2}$ (refuting `\eqref{A-1}` for both $e^{\mu_0(\tau - t)/2}$ and
   $e^{\mu_0(t - \tau)/2}$) and $C^{-1} e^{\mu_0(T - 0)/2} > 1 = A_\pm(0, T, 0)$ (refuting the
   proof's lower bound), while the repaired $e^{\mu_0 \tau / 2}$ bounds from `PerturbedEstimates`
   hold on $[0, T]$. -/
theorem not_lemma_esA_literal_exp_shift :
    let γ : ℝ := 2
    let μ₀ : ℝ := 2
    let a : ℝ → ℝ → ℝ := constAddCanonicalDamping μ₀
    let a₁ : ℝ → ℝ := canonicalDampingTime
    let a₂ : ℝ → ℝ := canonicalDampingSpace
    let Ca : ℝ := 3 + 2 * Real.pi
    let u₀ : ℝ → ℝ := fun _ ↦ 1
    let v₀ : ℝ → ℝ := 0
    let u : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let v : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    1 < γ ∧ 1 ≤ μ₀ ∧ IsPerturbedDampingBound μ₀ a a₁ a₂ Ca ∧ (∀ t ≥ 0, ∀ x : ℝ, 0 ≤ a t x) ∧
    IsClassicalEulerDampedSolOn γ a u₀ v₀ 1 u v ∧
    IsSeparatedVacuumEulerSolOn γ a u₀ v₀ 1 u v ∧
    (∀ σ ∈ Icc (0 : ℝ) 1, ∀ y : ℝ,
      lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u σ y) ∧
        lagrangianSoundSpeed γ (u σ y) ≤ 4 * lagrangianSoundSpeed γ 1) ∧
    dampingFactorPlus γ a u 0 1 0 ≠
      Real.exp (μ₀ * (1 - 0) / 2) *
        Real.exp (∫ σ in (0 : ℝ)..0, (a σ (charCurvePlus γ u 1 0 σ) - μ₀) / 2) ∧
    dampingFactorMinus γ a u 0 1 0 ≠
      Real.exp (μ₀ * (1 - 0) / 2) *
        Real.exp (∫ σ in (0 : ℝ)..0, (a σ (charCurveMinus γ u 1 0 σ) - μ₀) / 2) ∧
    ∀ C > 0, ∃ T > 0,
      IsClassicalEulerDampedSolOn γ a u₀ v₀ T u v ∧
      IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v ∧
      (∀ σ ∈ Icc 0 T, ∀ y : ℝ,
        lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u σ y) ∧
          lagrangianSoundSpeed γ (u σ y) ≤ 4 * lagrangianSoundSpeed γ 1) ∧
      ¬ (dampingFactorPlus γ a u T T 0 ≤ C * Real.exp (μ₀ * (T - T) / 2)) ∧
      ¬ (dampingFactorMinus γ a u T T 0 ≤ C * Real.exp (μ₀ * (T - T) / 2)) ∧
      ¬ (C⁻¹ * Real.exp (μ₀ * (T - 0) / 2) ≤ dampingFactorPlus γ a u 0 T 0) ∧
      ¬ (C⁻¹ * Real.exp (μ₀ * (T - 0) / 2) ≤ dampingFactorMinus γ a u 0 T 0) ∧
      (∀ τ t : ℝ, 0 ≤ τ → τ ≤ t → t ≤ T → ∀ x : ℝ,
        ((dampingFactorBound γ Ca)⁻¹ * Real.exp (μ₀ * τ / 2) ≤ dampingFactorPlus γ a u τ t x ∧
          dampingFactorPlus γ a u τ t x ≤ dampingFactorBound γ Ca * Real.exp (μ₀ * τ / 2)) ∧
        ((dampingFactorBound γ Ca)⁻¹ * Real.exp (μ₀ * τ / 2) ≤ dampingFactorMinus γ a u τ t x ∧
          dampingFactorMinus γ a u τ t x ≤ dampingFactorBound γ Ca * Real.exp (μ₀ * τ / 2))) := by
  dsimp only
  let a : ℝ → ℝ → ℝ := constAddCanonicalDamping 2
  let u : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  have hdamp := isPerturbedDampingBound_constAddCanonicalDamping (by norm_num : (0 : ℝ) ≤ 2)
  have ha_nn := constAddCanonicalDamping_nonneg (by norm_num : (0 : ℝ) ≤ 2)
  have ha_c1 := (isBoundedC1HalfSpace_iff.mp hdamp.boundedC1HalfSpace).1.continuousOn
  have hbo1_pt : lagrangianSoundSpeed 2 1 / 4 ≤ lagrangianSoundSpeed 2 1 ∧
      lagrangianSoundSpeed 2 1 ≤ 4 * lagrangianSoundSpeed 2 1 := by
    rw [lagrangianSoundSpeed_one]; constructor <;> norm_num
  have hsol1 := isSeparatedVacuumEulerSolOn_const 2 a one_pos zero_le_one
  have hexp1 : (1 : ℝ) ≠ Real.exp 1 := ne_of_lt (Real.one_lt_exp_iff.mpr one_pos)
  refine ⟨by norm_num, by norm_num, hdamp, ha_nn, hsol1.isClassicalEulerDampedSolOn, hsol1,
    fun _ _ _ ↦ hbo1_pt, by simpa [dampingFactorPlus_zero] using hexp1,
    by simpa [dampingFactorMinus_zero] using hexp1, fun C hC ↦ ?_⟩
  let T : ℝ := max 1 C
  have hT : 0 < T := lt_of_lt_of_le one_pos (le_max_left 1 C); have hCT : C ≤ T := le_max_right 1 C
  have hsolT := isSeparatedVacuumEulerSolOn_const 2 a one_pos hT.le
  have ha_ge_one (y σ : ℝ) : 1 ≤ a σ y / 2 := by
    have hnn : 0 ≤ (1 + σ)⁻¹ ^ 2 + (1 + y ^ 2)⁻¹ := by positivity
    dsimp only [a]; rw [constAddCanonicalDamping_def, canonicalDamping_def]; linarith
  have hint_ge (Φ : ℝ → ℝ) (hΦ : ContinuousOn Φ (Icc 0 T)) :
      T ≤ ∫ σ in (0 : ℝ)..T, a σ (Φ σ) / 2 := by
    have hc : ContinuousOn (fun σ ↦ a σ (Φ σ) / 2) (Icc 0 T) :=
      (ha_c1.comp (continuousOn_id.prodMk hΦ) fun _ hσ ↦ ⟨hσ.1, mem_univ _⟩).div_const 2
    calc T = ∫ _ in (0 : ℝ)..T, (1 : ℝ) := by simp
      _ ≤ ∫ σ in (0 : ℝ)..T, a σ (Φ σ) / 2 :=
        intervalIntegral.integral_mono_on hT.le (intervalIntegrable_const (μ := volume))
          (hc.mono (by rw [uIcc_of_le hT.le])).intervalIntegrable fun σ _ ↦ ha_ge_one (Φ σ) σ
  have hAp_ge : Real.exp T ≤ dampingFactorPlus 2 a u T T 0 := by
    rw [dampingFactorPlus_def]
    exact Real.exp_le_exp.mpr (hint_ge _ (continuousOn_charCurvePlus hsolT ⟨hT.le, le_rfl⟩ 0))
  have hAm_ge : Real.exp T ≤ dampingFactorMinus 2 a u T T 0 := by
    rw [dampingFactorMinus_def]
    exact Real.exp_le_exp.mpr (hint_ge _ (continuousOn_charCurveMinus hsolT ⟨hT.le, le_rfl⟩ 0))
  have hexp_gt_C : C < Real.exp T := by linarith [Real.add_one_le_exp T]
  have hinv_gt_one : 1 < C⁻¹ * Real.exp T := by
    have hsub := mul_pos (inv_pos.mpr hC) (sub_pos.mpr hexp_gt_C)
    rw [mul_sub, inv_mul_cancel₀ hC.ne'] at hsub; linarith
  refine ⟨T, hT, hsolT.isClassicalEulerDampedSolOn, hsolT, fun _ _ _ ↦ hbo1_pt,
    by simp only [sub_self, mul_zero, zero_div, Real.exp_zero, mul_one]; linarith,
    by simp only [sub_self, mul_zero, zero_div, Real.exp_zero, mul_one]; linarith,
    by rw [dampingFactorPlus_zero, sub_zero, show (2 : ℝ) * T / 2 = T by ring]; linarith,
    by rw [dampingFactorMinus_zero, sub_zero, show (2 : ℝ) * T / 2 = T by ring]; linarith,
    fun τ t hτ0 hτt htT x ↦ ⟨dampingFactorPlus_bounds_of_isPerturbedDampingBound (by norm_num) hdamp
        hsolT.isClassicalEulerDampedSolOn (fun _ _ _ ↦ hbo1_pt) hτ0 hτt htT x,
      dampingFactorMinus_bounds_of_isPerturbedDampingBound (by norm_num) hdamp
        hsolT.isClassicalEulerDampedSolOn (fun _ _ _ ↦ hbo1_pt) hτ0 hτt htT x⟩⟩

end LemmaEsACounterexample

/-! ### 5. Counterexample to Literal `\eqref{b-in}` Weight in Lemma 2.4 -/

section LemmaEsPCounterexample

/-- Counterexample to the literal $e^{\tau/2}$ exponential weight inside `\eqref{b-in}` in the
proof of Lemma 2.4 (`\label{esP}`, `main.tex`, `v2`, line 984):
at $\gamma = 2$, $\mu_0 = 2 \ge 1$, $a = \mathrm{constAddCanonicalDamping}\,2$
(`IsPerturbedDampingBound`, $a \ge 0$), and the stationary solution $(u, v) = (2, 0)$ on $[0, 12]$
(which satisfies `\eqref{bo1}` globally and has constant positive $\Phi_+(t) = \Phi_+(0) > 0$),
the literal `\eqref{b-in}` inequality fails at $t = 12$ while the repaired Lemma 2.4 bound
(`riemannPhiPlus_le_of_isPerturbedDampingBound`) holds on $[0, 12]$. -/
theorem not_lemma_esP_literal_b_in_exp_weight :
    let γ : ℝ := 2
    let μ₀ : ℝ := 2
    let a : ℝ → ℝ → ℝ := constAddCanonicalDamping μ₀
    let a₁ : ℝ → ℝ := canonicalDampingTime
    let a₂ : ℝ → ℝ := canonicalDampingSpace
    let Ca : ℝ := 3 + 2 * Real.pi
    let u₀ : ℝ → ℝ := fun _ ↦ 2
    let v₀ : ℝ → ℝ := 0
    let T : ℝ := 12
    let u : ℝ → ℝ → ℝ := fun _ _ ↦ 2
    let v : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    1 < γ ∧ 1 ≤ μ₀ ∧ IsPerturbedDampingBound μ₀ a a₁ a₂ Ca ∧ (∀ t ≥ 0, ∀ x : ℝ, 0 ≤ a t x) ∧
    0 < T ∧ IsClassicalEulerDampedSolOn γ a u₀ v₀ T u v ∧
    IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v ∧
    (∀ t ∈ Icc 0 T, ∀ x : ℝ,
      lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u t x) ∧
        lagrangianSoundSpeed γ (u t x) ≤ 4 * lagrangianSoundSpeed γ 1) ∧
    0 < riemannPhiPlus γ u v 0 0 ∧
    ¬ (Real.exp (μ₀ * T / 2) * riemannPhiPlus γ u v 0 T ≤
        riemannPhiPlus γ u v 0 0 +
          ∫ τ in (0 : ℝ)..T, (μ₀ / 2 + (2 * a₁ τ + 2 * a₂ (τ / 4))) *
            Real.exp (τ / 2) * riemannPhiPlus γ u v 0 τ) ∧
    ∀ t ∈ Icc 0 T,
      riemannPhiPlus γ u v 0 t ≤ riemannBoundConst γ Ca * riemannPhiPlus γ u v 0 0 := by
  dsimp only
  let a : ℝ → ℝ → ℝ := constAddCanonicalDamping 2
  let u : ℝ → ℝ → ℝ := fun _ _ ↦ 2
  let v : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  have hdamp := isPerturbedDampingBound_constAddCanonicalDamping (by norm_num : (0 : ℝ) ≤ 2)
  have ha_nn := constAddCanonicalDamping_nonneg (by norm_num : (0 : ℝ) ≤ 2)
  have hsol := isSeparatedVacuumEulerSolOn_const 2 a two_pos (by norm_num : (0 : ℝ) ≤ 12)
  have hbo1_pt : lagrangianSoundSpeed 2 1 / 4 ≤ lagrangianSoundSpeed 2 2 ∧
      lagrangianSoundSpeed 2 2 ≤ 4 * lagrangianSoundSpeed 2 1 := by
    have hc2_pos : 0 < lagrangianSoundSpeed 2 2 := lagrangianSoundSpeed_pos two_pos
    have hc2_sq : (lagrangianSoundSpeed 2 2) ^ 2 = 1 / 8 := by
      rw [lagrangianSoundSpeed_def, sq, ← Real.rpow_add two_pos,
        show -((2 : ℝ) + 1) / 2 + -((2 : ℝ) + 1) / 2 = -((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg two_pos.le, Real.rpow_natCast]; norm_num
    rw [lagrangianSoundSpeed_one, mul_one]
    exact ⟨(sq_le_sq₀ (by norm_num) hc2_pos.le).mp (by rw [hc2_sq]; norm_num),
      (sq_le_sq₀ hc2_pos.le (by norm_num)).mp (by rw [hc2_sq]; norm_num)⟩
  let Φ₀ : ℝ := |riemannR 2 2 0| + |riemannS 2 2 0|
  have hΦ_eq (τ : ℝ) : riemannPhiPlus 2 (fun _ _ ↦ 2) (fun _ _ ↦ 0) 0 τ = Φ₀ := by
    rw [riemannPhiPlus_def,
      setSupNorm_const (exteriorDomainPlus_nonempty 2 (fun _ _ ↦ 2) 0 τ) (riemannR 2 2 0),
      setSupNorm_const (exteriorDomainPlus_nonempty 2 (fun _ _ ↦ 2) 0 τ) (riemannS 2 2 0)]
  have hΦ0_pos : 0 < Φ₀ := by
    have hr_pos : 0 < riemannR 2 2 0 := by
      rw [riemannR_def, lagrangianEnthalpyAux_def]
      linarith [Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num : -((2 : ℝ) - 1) / 2 < 0)]
    have := abs_pos.mpr hr_pos.ne'
    dsimp only [Φ₀]; linarith [abs_nonneg (riemannS 2 2 0)]
  refine ⟨by norm_num, by norm_num, hdamp, ha_nn, by norm_num, hsol.isClassicalEulerDampedSolOn,
    hsol, fun _ _ _ ↦ hbo1_pt, by rwa [hΦ_eq 0], ?_, fun t ht ↦ ?_⟩
  · simp_rw [hΦ_eq]
    have ha₁_c : ContinuousOn canonicalDampingTime (Icc 0 12) :=
      (isBoundedC1HalfLine_iff.mp hdamp.boundedC1HalfLine).1.continuousOn.mono
        (Icc_subset_Ici_self : Icc (0 : ℝ) 12 ⊆ Ici 0)
    have ha₂_c : ContinuousOn (fun τ : ℝ ↦ canonicalDampingSpace (τ / 4)) (Icc 0 12) :=
      (hdamp.boundedC1Real.contDiff.continuous.comp (continuous_id.div_const 4)).continuousOn
    have hE_c : ContinuousOn (fun τ : ℝ ↦ Real.exp (τ / 2)) (Icc 0 12) :=
      (Real.continuous_exp.comp (continuous_id.div_const 2)).continuousOn
    have hlhs_c : ContinuousOn (fun τ : ℝ ↦ ((2 : ℝ) / 2 + (2 * canonicalDampingTime τ +
        2 * canonicalDampingSpace (τ / 4))) * Real.exp (τ / 2)) (Icc 0 12) :=
      (continuousOn_const.add ((continuousOn_const.mul ha₁_c).add
        (continuousOn_const.mul ha₂_c))).mul hE_c
    have hrhs_c : ContinuousOn (fun τ ↦ 11 * Real.exp (τ / 2)) (Icc 0 12) :=
      continuousOn_const.mul hE_c
    have hint_le : (∫ τ in (0 : ℝ)..12, ((2 : ℝ) / 2 + (2 * canonicalDampingTime τ +
        2 * canonicalDampingSpace (τ / 4))) * Real.exp (τ / 2)) ≤
          ∫ τ in (0 : ℝ)..12, 11 * Real.exp (τ / 2) :=
      intervalIntegral.integral_mono_on (by norm_num)
        (hlhs_c.mono (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable
        (hrhs_c.mono (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable fun τ hτ ↦ by
        have h1 : canonicalDampingTime τ ≤ 3 := by
          rw [canonicalDampingTime_def]
          linarith [pow_le_one₀ (n := 2) (inv_nonneg.mpr (by linarith [hτ.1] : 0 ≤ 1 + τ))
            (inv_le_one_of_one_le₀ (by linarith [hτ.1] : 1 ≤ 1 + τ))]
        have h2 : canonicalDampingSpace (τ / 4) ≤ 2 := by
          rw [canonicalDampingSpace_def]
          linarith [inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (τ / 4)] : 1 ≤ 1 + (τ / 4) ^ 2)]
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    have hint_eval : (∫ τ in (0 : ℝ)..12, 11 * Real.exp (τ / 2)) = 22 * Real.exp 6 - 22 := by
      have hderiv : ∀ τ ∈ uIcc (0 : ℝ) 12,
          HasDerivAt (fun s : ℝ ↦ 22 * Real.exp (s / 2)) (11 * Real.exp (τ / 2)) τ := fun τ _ ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) τ := by
          simpa using (hasDerivAt_id τ).div_const 2
        exact (h1.exp.const_mul 22).congr_deriv (by ring)
      rw [integral_eq_sub_of_hasDerivAt hderiv
        (hrhs_c.mono (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable]; norm_num
    have h64_le_e6 : (64 : ℝ) ≤ Real.exp 6 := by
      calc (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
        _ ≤ (Real.exp 1) ^ 6 :=
          pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp (1 : ℝ)]) 6
        _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
    rw [intervalIntegral.integral_mul_const Φ₀,
      show Real.exp (2 * 12 / 2) =
        Real.exp 6 * Real.exp 6 by rw [← Real.exp_add]; congr 1; norm_num]
    have h_up : Φ₀ + (∫ τ in (0 : ℝ)..12, ((2 : ℝ) / 2 + (2 * canonicalDampingTime τ +
        2 * canonicalDampingSpace (τ / 4))) * Real.exp (τ / 2)) * Φ₀ ≤
        (22 * Real.exp 6 - 21) * Φ₀ := by nlinarith [hint_le, hint_eval]
    have h_exp := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h64_le_e6 (Real.exp_pos 6).le) hΦ0_pos.le
    nlinarith [Real.exp_pos 6]
  · exact riemannPhiPlus_le_of_isPerturbedDampingBound (by norm_num) hdamp
      hsol.isClassicalEulerDampedSolOn (fun _ _ _ ↦ hbo1_pt) le_rfl ht

end LemmaEsPCounterexample

end Papers.arxiv_2212_11072
