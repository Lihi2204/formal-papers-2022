/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murad Banaji, Balázs Boros, Josef Hofbauer,
   "The smallest bimolecular mass-action system with a vertical Andronov-Hopf bifurcation",
   arXiv:2210.06119, https://arxiv.org/abs/2210.06119, DOI:
   https://doi.org/10.1016/j.aml.2023.108671. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_06119.PoincareSection
public import TauCeti.Analysis.Analytic.Submanifold.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Local Analytic Graph Straightening, Morse Coordinate, and Fourier Synthesis

Local real-analytic graph submanifold straightening charts, the entire analytic potential factor
`potFactor` and local analytic inverse of the Morse potential coordinate `W(q)`, and homogeneous
trigonometric-polynomial Fourier synthesis of real-analytic planar functions near the origin for
Murad Banaji, Balázs Boros, and Josef Hofbauer, *The smallest bimolecular mass-action system with
a vertical Andronov--Hopf bifurcation* (`arXiv:2210.06119`), formalized in Lean with standard
axioms.

## Main declarations

- `Papers.arxiv_2210_06119.isAnalyticSubmanifold_two_of_graph`: any open real-analytic graph
  `{w : Fin 3 → ℝ | ![w 0, w 1] ∈ W ∧ w 2 = g ![w 0, w 1]}` is a `2`-dimensional real-analytic
  submanifold (`TauCeti.IsAnalyticSubmanifold 2`).
- `Papers.arxiv_2210_06119.potFactor`, `Papers.arxiv_2210_06119.analyticOnNhd_potFactor`,
  `Papers.arxiv_2210_06119.morseQ`, `Papers.arxiv_2210_06119.exists_analyticOnNhd_morseQInv`:
  entire analytic Morse potential factor `ψ₀(q) = ∑_{n=0}^∞ 2 q^n / (n + 2)!`, coordinate
  `W(q) = q \sqrt{ψ₀(q)}` satisfying `2 κ_4 (e^q - q - 1) = κ_4 W(q)^2`, and its local
  real-analytic inverse `morseQInv` near `0`.
- `Papers.arxiv_2210_06119.IsTrigPoly`,
  `Papers.arxiv_2210_06119.exists_isTrigPoly_periodic_ode_sol`,
  `Papers.arxiv_2210_06119.exists_analyticOnNhd_of_fourier_coeffs`: homogeneous degree-`n`
  trigonometric polynomials in `(cos θ, sin θ)`, unique `2π`-periodic solutions of
  `c'(θ) + λ c(θ) = P(θ)`, and complexified homogeneous polynomial series convergence to a
  real-analytic function `G(u_1, u_2)` near `(0, 0)`.

## Source correspondence

- `sections/3_analysis.tex`:
  - Analyticity of the local center manifold near the origin (`lines 73–74, 113–114`):
    `isAnalyticSubmanifold_two_of_graph`, `potFactor`, `morseQ`,
    `exists_analyticOnNhd_morseQInv`, `exists_isTrigPoly_periodic_ode_sol`,
    `exists_analyticOnNhd_of_fourier_coeffs`.
-/

@[expose] public section

open Filter Function Metric ODE Set
open scoped ContDiff Topology intervalIntegral

namespace Papers.arxiv_2210_06119

/-! ## 1. Ambient Straightening Charts for Two-Dimensional Real-Analytic Graphs -/

/-- Any nonempty open real-analytic graph `{w : Fin 3 → ℝ | ![w 0, w 1] ∈ W ∧ w 2 = g ![w 0, w 1]}`
is a two-dimensional real-analytic submanifold (`TauCeti.IsAnalyticSubmanifold 2`). -/
theorem isAnalyticSubmanifold_two_of_graph {W : Set (Fin 2 → ℝ)} (hW : IsOpen W)
    {g : (Fin 2 → ℝ) → ℝ} (hg : AnalyticOnNhd ℝ g W)
    (hne : ({w : Fin 3 → ℝ | ![w 0, w 1] ∈ W ∧ w 2 = g ![w 0, w 1]}).Nonempty) :
    TauCeti.IsAnalyticSubmanifold 2
      {w : Fin 3 → ℝ | ![w 0, w 1] ∈ W ∧ w 2 = g ![w 0, w 1]} := by
  let proj12 : (Fin 3 → ℝ) → Fin 2 → ℝ := fun w ↦ ![w 0, w 1]
  have hproj12_cont : Continuous proj12 := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_apply 0
    · exact continuous_apply 1
  have hproj12_an : AnalyticOnNhd ℝ proj12 univ := by
    intro w _
    refine analyticAt_pi_iff.mpr fun i ↦ ?_
    fin_cases i
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).analyticAt w
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).analyticAt w
  let U : Set (Fin 3 → ℝ) := {w | ![w 0, w 1] ∈ W}
  have hU : IsOpen U := hW.preimage hproj12_cont
  have hgU : AnalyticOnNhd ℝ (fun w : Fin 3 → ℝ ↦ g ![w 0, w 1]) U := fun w hw ↦
    (hg (proj12 w) hw).comp (hproj12_an w (mem_univ w))
  let e : OpenPartialHomeomorph (Fin 3 → ℝ) (Fin 3 → ℝ) :=
    { toFun := fun w ↦ ![w 0, w 1, w 2 - g ![w 0, w 1]]
      invFun := fun y ↦ ![y 0, y 1, y 2 + g ![y 0, y 1]]
      source := U
      target := U
      map_source' := fun w hw ↦ by
        change ![w 0, w 1] ∈ W; exact hw
      map_target' := fun y hy ↦ by
        change ![y 0, y 1] ∈ W; exact hy
      left_inv' := fun w _ ↦ by
        ext i; fin_cases i <;> simp
      right_inv' := fun y _ ↦ by
        ext i; fin_cases i <;> simp
      open_source := hU
      open_target := hU
      continuousOn_toFun := by
        refine continuousOn_pi.mpr fun i ↦ ?_
        fin_cases i
        · exact (continuous_apply 0).continuousOn
        · exact (continuous_apply 1).continuousOn
        · exact (continuous_apply 2).continuousOn.sub hgU.continuousOn
      continuousOn_invFun := by
        refine continuousOn_pi.mpr fun i ↦ ?_
        fin_cases i
        · exact (continuous_apply 0).continuousOn
        · exact (continuous_apply 1).continuousOn
        · exact (continuous_apply 2).continuousOn.add hgU.continuousOn }
  have he_chart : TauCeti.IsAnalyticChart 2
      {w : Fin 3 → ℝ | ![w 0, w 1] ∈ W ∧ w 2 = g ![w 0, w 1]} e := by
    refine
      { analyticOnNhd := fun w hw ↦ ?_
        analyticOnNhd_symm := fun y hy ↦ ?_
        isImage := fun w hw ↦ ?_ }
    · refine analyticAt_pi_iff.mpr fun i ↦ ?_
      fin_cases i
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).analyticAt w
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).analyticAt w
      · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).analyticAt w).sub
          (hgU w hw)
    · refine analyticAt_pi_iff.mpr fun i ↦ ?_
      fin_cases i
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).analyticAt y
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).analyticAt y
      · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).analyticAt y).add
          (hgU y hy)
    · change (∀ i : Fin 3, 2 ≤ i.val → (![w 0, w 1, w 2 - g ![w 0, w 1]] : Fin 3 → ℝ) i = 0) ↔
        (![w 0, w 1] ∈ W ∧ w 2 = g ![w 0, w 1])
      refine ⟨fun h ↦ ⟨hw, ?_⟩, fun ⟨_, h2⟩ i hi ↦ ?_⟩
      · have h2 := h 2 le_rfl
        simp only [Matrix.cons_val, sub_eq_zero] at h2
        exact h2
      · fin_cases i
        · simp at hi
        · simp at hi
        · exact sub_eq_zero.mpr h2
  exact ⟨hne, by decide, fun x hx ↦ ⟨e, hx.1, he_chart⟩⟩

/-! ## 2. Morse Potential Coordinate `W(q)` Near `q = 0` -/

/-- Entire analytic factor `ψ₀(q) = ∑_{n=0}^∞ 2 q^n / (n + 2)!` satisfying
`q^2 ψ₀(q) = 2 (e^q - q - 1)` and `ψ₀(0) = 1`. -/
noncomputable def potFactor (q : ℝ) : ℝ :=
  ∑' n : ℕ, 2 * q ^ n / ((n + 2).factorial : ℝ)

theorem potFactor_def (q : ℝ) :
    potFactor q = ∑' n : ℕ, 2 * q ^ n / ((n + 2).factorial : ℝ) := rfl

private lemma summable_potFactor (q : ℝ) :
    Summable (fun n : ℕ ↦ 2 * q ^ n / ((n + 2).factorial : ℝ)) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ ↦ 2 * (|q| ^ n / (n.factorial : ℝ)))
    ((Real.summable_pow_div_factorial |q|).mul_left 2) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos two_pos, abs_pow, Nat.abs_cast]
  have hfac : (n.factorial : ℝ) ≤ ((n + 2).factorial : ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_right n 2))
  have hpos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (inv_anti₀ hpos hfac) (by positivity))
    two_pos.le

/-- Normalization `potFactor 0 = 1`. -/
@[simp] theorem potFactor_zero : potFactor 0 = 1 := by
  rw [potFactor_def, tsum_eq_single 0]
  · norm_num
  · intro n hn; simp [zero_pow hn]

/-- Exact algebraic identity `q^2 * potFactor q = 2 * (Real.exp q - q - 1)`. -/
theorem sq_mul_potFactor (q : ℝ) : q ^ 2 * potFactor q = 2 * (Real.exp q - q - 1) := by
  have hsum : HasSum (fun n : ℕ ↦ q ^ n / (n.factorial : ℝ)) (Real.exp q) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial q).hasSum
  have hshift : HasSum (fun n : ℕ ↦ q ^ (n + 2) / ((n + 2).factorial : ℝ))
      (Real.exp q - (∑ i ∈ Finset.range 2, q ^ i / (i.factorial : ℝ))) :=
    (hasSum_nat_add_iff (f := fun n : ℕ ↦ q ^ n / (n.factorial : ℝ)) 2).mpr
      (by simpa only [sub_add_cancel] using hsum)
  have h2 : HasSum (fun n : ℕ ↦ 2 * (q ^ (n + 2) / ((n + 2).factorial : ℝ)))
      (2 * (Real.exp q - q - 1)) := by
    convert hshift.mul_left 2 using 1
    simp [Finset.sum_range_succ]; ring
  have hmul : HasSum (fun n : ℕ ↦ q ^ 2 * (2 * q ^ n / ((n + 2).factorial : ℝ)))
      (q ^ 2 * potFactor q) :=
    (summable_potFactor q).hasSum.mul_left (q ^ 2)
  have heq : (fun n : ℕ ↦ q ^ 2 * (2 * q ^ n / ((n + 2).factorial : ℝ))) =
      (fun n : ℕ ↦ 2 * (q ^ (n + 2) / ((n + 2).factorial : ℝ))) := by
    ext n; rw [pow_add]; ring
  rw [heq] at hmul
  exact hmul.unique h2

private noncomputable def potFactorC (z : ℂ) : ℂ :=
  ∑' n : ℕ, 2 * z ^ n / ((n + 2).factorial : ℂ)

private lemma summable_potFactorC (z : ℂ) :
    Summable (fun n : ℕ ↦ 2 * z ^ n / ((n + 2).factorial : ℂ)) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ ↦ 2 * (‖z‖ ^ n / (n.factorial : ℝ)))
    ((Real.summable_pow_div_factorial ‖z‖).mul_left 2) fun n ↦ ?_
  rw [norm_div, norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_natCast]
  have hfac : (n.factorial : ℝ) ≤ ((n + 2).factorial : ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_right n 2))
  have hpos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (inv_anti₀ hpos hfac) (by positivity))
    two_pos.le

private lemma potFactorC_ofReal (q : ℝ) : potFactorC q = (potFactor q : ℂ) := by
  simp only [potFactorC, potFactor, Complex.ofReal_tsum]
  congr 1; ext n; push_cast; rfl

private lemma sq_mul_potFactorC (z : ℂ) : z ^ 2 * potFactorC z = 2 * (Complex.exp z - z - 1) := by
  have hsum : HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ)) (Complex.exp z) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    exact (NormedSpace.expSeries_div_summable z).hasSum
  have hshift : HasSum (fun n : ℕ ↦ z ^ (n + 2) / ((n + 2).factorial : ℂ))
      (Complex.exp z - (∑ i ∈ Finset.range 2, z ^ i / (i.factorial : ℂ))) :=
    (hasSum_nat_add_iff (f := fun n : ℕ ↦ z ^ n / (n.factorial : ℂ)) 2).mpr
      (by simpa only [sub_add_cancel] using hsum)
  have h2 : HasSum (fun n : ℕ ↦ 2 * (z ^ (n + 2) / ((n + 2).factorial : ℂ)))
      (2 * (Complex.exp z - z - 1)) := by
    convert hshift.mul_left 2 using 1
    simp [Finset.sum_range_succ]; ring
  have hmul : HasSum (fun n : ℕ ↦ z ^ 2 * (2 * z ^ n / ((n + 2).factorial : ℂ)))
      (z ^ 2 * potFactorC z) :=
    (summable_potFactorC z).hasSum.mul_left (z ^ 2)
  have heq : (fun n : ℕ ↦ z ^ 2 * (2 * z ^ n / ((n + 2).factorial : ℂ))) =
      (fun n : ℕ ↦ 2 * (z ^ (n + 2) / ((n + 2).factorial : ℂ))) := by
    ext n; rw [pow_add]; ring
  rw [heq] at hmul
  exact hmul.unique h2

/-- Real-analyticity of `potFactor` at every `q₀ : ℝ` (`AnalyticOnNhd ℝ potFactor univ`). -/
theorem analyticOnNhd_potFactor : AnalyticOnNhd ℝ potFactor univ := by
  intro q₀ _
  let R : ℝ := |q₀| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hsumR : Summable (fun n : ℕ ↦ 2 * (R ^ n / (n.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial R).mul_left 2
  have hcont : ContinuousOn potFactorC (Metric.ball 0 R) := by
    refine continuousOn_tsum (u := fun n : ℕ ↦ 2 * (R ^ n / (n.factorial : ℝ)))
      (fun n ↦ ((continuous_const.mul (continuous_pow n)).div_const _).continuousOn) hsumR
      fun n z hz ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [norm_div, norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_natCast]
    have hpow : ‖z‖ ^ n ≤ R ^ n := pow_le_pow_left₀ (norm_nonneg _) hz.le n
    have hfac : (n.factorial : ℝ) ≤ ((n + 2).factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_right n 2))
    have hpos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hpow (inv_anti₀ hpos hfac)
      (inv_nonneg.mpr (Nat.cast_nonneg _)) (by positivity)) two_pos.le
  have hdiff : ∀ z ∈ Metric.ball (0 : ℂ) R ∩ ({0}ᶜ : Set ℂ), DifferentiableAt ℂ potFactorC z := by
    rintro z ⟨_, hz0⟩
    have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz0
    have heq : ∀ᶠ w in 𝓝 z, potFactorC w = 2 * (Complex.exp w - w - 1) / w ^ 2 := by
      filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
      exact eq_div_of_mul_eq (pow_ne_zero 2 hw) (by rw [mul_comm]; exact sq_mul_potFactorC w)
    have hquot : DifferentiableAt ℂ (fun w : ℂ ↦ 2 * (Complex.exp w - w - 1) / w ^ 2) z :=
      (((Complex.differentiable_exp.differentiableAt.sub differentiableAt_id).sub
        (differentiableAt_const _)).const_mul 2).div (differentiableAt_id.pow 2) hz2
    exact hquot.congr_of_eventuallyEq heq
  have hanC0 : AnalyticAt ℂ potFactorC 0 :=
    Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      (Filter.mem_of_superset (inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hR))
        self_mem_nhdsWithin) fun z hz ↦ hdiff z hz)
      (hcont.continuousAt (Metric.ball_mem_nhds 0 hR))
  have hanC : AnalyticAt ℂ potFactorC (q₀ : ℂ) := by
    by_cases hq₀ : (q₀ : ℂ) = 0
    · rwa [hq₀]
    · have hmem : (q₀ : ℂ) ∈ Metric.ball (0 : ℂ) R ∩ ({0}ᶜ : Set ℂ) := by
        refine ⟨?_, hq₀⟩
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
        dsimp [R]; linarith
      have hop : IsOpen (Metric.ball (0 : ℂ) R ∩ ({0}ᶜ : Set ℂ)) :=
        Metric.isOpen_ball.inter isOpen_ne
      exact DifferentiableOn.analyticAt (fun z hz ↦ (hdiff z hz).differentiableWithinAt)
        (hop.mem_nhds hmem)
  have hcomp : AnalyticAt ℝ (fun q : ℝ ↦ (potFactorC q).re) q₀ := by
    have hsub : AnalyticAt ℝ (fun q : ℝ ↦ potFactorC (Complex.ofRealCLM q)) q₀ :=
      (hanC.restrictScalars (𝕜 := ℝ)).comp_of_eq (Complex.ofRealCLM.analyticAt q₀) rfl
    exact AnalyticAt.comp (g := Complex.reCLM) (f := fun q ↦ potFactorC (Complex.ofRealCLM q))
      (Complex.reCLM.analyticAt _) hsub
  exact hcomp.congr (Eventually.of_forall fun q ↦ by simp [potFactorC_ofReal])

theorem analyticAt_potFactor_zero : AnalyticAt ℝ potFactor 0 :=
  analyticOnNhd_potFactor 0 (mem_univ 0)

/-- Morse potential coordinate `W(q) = q * √(potFactor q)`. -/
noncomputable def morseQ (q : ℝ) : ℝ := q * Real.sqrt (potFactor q)

theorem morseQ_def (q : ℝ) : morseQ q = q * Real.sqrt (potFactor q) := rfl

@[simp] theorem morseQ_zero : morseQ 0 = 0 := by simp [morseQ]

/-- Exact potential identity `2 * κ 3 * (Real.exp q - q - 1) = κ 3 * (morseQ q) ^ 2` whenever
`0 ≤ potFactor q`. -/
theorem potentialQ_eq_mul_morseQ_sq (κ : Fin 4 → ℝ) {q : ℝ} (hq : 0 ≤ potFactor q) :
    potentialQ κ q = κ 3 * (morseQ q) ^ 2 := by
  rw [potentialQ_def, morseQ_def, mul_pow, Real.sq_sqrt hq]
  have h := sq_mul_potFactor q
  rw [h]; ring

/-- Real-analyticity of `Real.sqrt` at any `x > 0`. -/
theorem analyticAt_sqrt_of_pos {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.sqrt x := by
  let y₀ : ℝ := Real.sqrt x
  have hy₀ : 0 < y₀ := Real.sqrt_pos.mpr hx
  have hy₀_sq : y₀ ^ 2 = x := Real.sq_sqrt hx.le
  have hsq_an : AnalyticAt ℝ (fun y : ℝ ↦ y ^ 2) y₀ := analyticAt_id.pow 2
  have hderiv : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * y₀) y₀ :=
    (hasDerivAt_pow 2 y₀).congr_deriv (by ring)
  let L : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun v ↦ (2 * y₀) * v
      invFun := fun v ↦ (2 * y₀)⁻¹ * v
      left_inv := fun v ↦ inv_mul_cancel_left₀ (by positivity) v
      right_inv := fun v ↦ mul_inv_cancel_left₀ (by positivity) v
      map_add' := fun u v ↦ mul_add _ u v
      map_smul' := fun c v ↦ by simp only [smul_eq_mul, RingHom.id_apply]; ring
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hL : fderiv ℝ (fun y : ℝ ↦ y ^ 2) y₀ = L.toContinuousLinearMap := by
    ext
    simp [hderiv.deriv, L]
  obtain ⟨Θ, hΘ_coe, hy₀_src, hΘ_sub, _, hΘ_symm_an⟩ :=
    hsq_an.exists_openPartialHomeomorph hL (Ioi_mem_nhds hy₀)
  have hx_tgt : x ∈ Θ.target := by
    have hmap := Θ.map_source hy₀_src
    rw [hΘ_coe] at hmap
    change y₀ ^ 2 ∈ Θ.target at hmap
    rwa [hy₀_sq] at hmap
  have hev : ∀ᶠ y in 𝓝 x, Θ.symm y = Real.sqrt y := by
    filter_upwards [Θ.open_target.mem_nhds hx_tgt] with y hy
    have hsym_pos : 0 < Θ.symm y := hΘ_sub (Θ.map_target hy)
    have hsq_y : (Θ.symm y) ^ 2 = y := by
      have hrt := Θ.right_inv hy
      rw [hΘ_coe] at hrt
      change (fun u : ℝ ↦ u ^ 2) (Θ.symm y) = y at hrt
      dsimp only at hrt
      exact hrt
    calc Θ.symm y = Real.sqrt ((Θ.symm y) ^ 2) := (Real.sqrt_sq hsym_pos.le).symm
      _ = Real.sqrt y := congrArg Real.sqrt hsq_y
  exact (hΘ_symm_an x hx_tgt).congr hev

/-- Real-analyticity of `morseQ` at any `q` with `0 < potFactor q`. -/
theorem analyticAt_morseQ_of_potFactor_pos {q : ℝ} (hq : 0 < potFactor q) :
    AnalyticAt ℝ morseQ q := by
  have hsqrt : AnalyticAt ℝ (fun u : ℝ ↦ Real.sqrt (potFactor u)) q :=
    AnalyticAt.comp (g := Real.sqrt) (f := potFactor)
      (analyticAt_sqrt_of_pos hq) (analyticOnNhd_potFactor q (mem_univ q))
  exact analyticAt_id.mul hsqrt

/-- Derivative `HasDerivAt morseQ 1 0`. -/
theorem hasDerivAt_morseQ_zero : HasDerivAt morseQ 1 0 := by
  have hsqrt : AnalyticAt ℝ (fun q : ℝ ↦ Real.sqrt (potFactor q)) 0 :=
    AnalyticAt.comp (g := Real.sqrt) (f := potFactor)
      (analyticAt_sqrt_of_pos (by norm_num : (0 : ℝ) < potFactor 0))
      analyticAt_potFactor_zero
  have hd := (hasDerivAt_id' (0 : ℝ)).mul hsqrt.differentiableAt.hasDerivAt
  exact hd.congr_deriv (by simp [potFactor_zero])

/-- Existence of a local real-analytic inverse `morseQInv` of `morseQ` around `0`. -/
theorem exists_analyticOnNhd_morseQInv :
    ∃ (r_w r_q : ℝ) (morseQInv : ℝ → ℝ),
      0 < r_w ∧ 0 < r_q ∧
      AnalyticOnNhd ℝ morseQInv (Metric.ball 0 r_w) ∧
      morseQInv 0 = 0 ∧
      (∀ w ∈ Metric.ball 0 r_w,
        morseQ (morseQInv w) = w ∧
        0 < potFactor (morseQInv w) ∧ (1 / 2 : ℝ) < deriv morseQ (morseQInv w)) ∧
      (∀ q ∈ Metric.ball 0 r_q,
        morseQ q ∈ Metric.ball 0 r_w ∧ morseQInv (morseQ q) = q ∧
        0 < potFactor q ∧ (1 / 2 : ℝ) < deriv morseQ q) := by
  have hL : fderiv ℝ morseQ 0 = (ContinuousLinearEquiv.refl ℝ ℝ).toContinuousLinearMap := by
    ext
    simp [hasDerivAt_morseQ_zero.deriv]
  obtain ⟨Θ, hΘ_coe, h0_src, _, _, hΘ_symm_an⟩ :=
    (analyticAt_morseQ_of_potFactor_pos
      (by norm_num : (0 : ℝ) < potFactor 0)).exists_openPartialHomeomorph hL univ_mem
  have h0_tgt : (0 : ℝ) ∈ Θ.target := by
    have hmap := Θ.map_source h0_src
    rwa [hΘ_coe, morseQ_zero] at hmap
  obtain ⟨r_w₀, hr_w₀, hr_w₀_sub⟩ := Metric.mem_nhds_iff.mp (Θ.open_target.mem_nhds h0_tgt)
  have hcont_m : ContinuousAt morseQ 0 :=
    (analyticAt_morseQ_of_potFactor_pos (by norm_num : (0 : ℝ) < potFactor 0)).continuousAt
  have hcont_p : ContinuousAt potFactor 0 := analyticAt_potFactor_zero.continuousAt
  have hcont_d : ContinuousAt (deriv morseQ) 0 := by
    have hfun : deriv morseQ = fun q ↦ fderiv ℝ morseQ q 1 := by ext q; rfl
    rw [hfun]
    exact (analyticAt_morseQ_of_potFactor_pos
      (by norm_num : (0 : ℝ) < potFactor 0)).fderiv.continuousAt.clm_apply continuousAt_const
  have hsrc_nhds : Θ.source ∈ 𝓝 (0 : ℝ) := Θ.open_source.mem_nhds h0_src
  have hball_w₀ : Metric.ball (0 : ℝ) r_w₀ ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hr_w₀
  have hev_q : ∀ᶠ q in 𝓝 (0 : ℝ),
      q ∈ Θ.source ∧ morseQ q ∈ Metric.ball 0 r_w₀ ∧
      0 < potFactor q ∧ (1 / 2 : ℝ) < deriv morseQ q :=
    Filter.Eventually.and hsrc_nhds
      (Filter.Eventually.and
        (hcont_m.preimage_mem_nhds (by simpa [morseQ_zero] using hball_w₀))
        (Filter.Eventually.and
          (hcont_p.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < potFactor 0)))
          (hcont_d.eventually (Ioi_mem_nhds
            (by rw [hasDerivAt_morseQ_zero.deriv]; norm_num : (1 / 2 : ℝ) < deriv morseQ 0)))))
  obtain ⟨r_q₀, hr_q₀, hr_q₀_sub⟩ := Metric.mem_nhds_iff.mp hev_q
  have hsymm_0 : Θ.symm 0 = 0 := by
    have hleft := Θ.left_inv h0_src
    rwa [hΘ_coe, morseQ_zero] at hleft
  have hcont_symm : ContinuousAt Θ.symm 0 := (hΘ_symm_an 0 h0_tgt).continuousAt
  have hball_q₀ : Metric.ball (0 : ℝ) r_q₀ ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hr_q₀
  have hev_w : ∀ᶠ w in 𝓝 (0 : ℝ), w ∈ Metric.ball 0 r_w₀ ∧ Θ.symm w ∈ Metric.ball 0 r_q₀ :=
    Filter.Eventually.and hball_w₀
      (hcont_symm.preimage_mem_nhds (by simpa [hsymm_0] using hball_q₀))
  obtain ⟨r_w, hr_w, hr_w_sub⟩ := Metric.mem_nhds_iff.mp hev_w
  have hball_w : Metric.ball (0 : ℝ) r_w ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hr_w
  have hev_q' : ∀ᶠ q in 𝓝 (0 : ℝ), q ∈ Metric.ball 0 r_q₀ ∧ morseQ q ∈ Metric.ball 0 r_w :=
    Filter.Eventually.and hball_q₀
      (hcont_m.preimage_mem_nhds (by simpa [morseQ_zero] using hball_w))
  obtain ⟨r_q, hr_q, hr_q_sub'⟩ := Metric.mem_nhds_iff.mp hev_q'
  refine ⟨r_w, r_q, Θ.symm, hr_w, hr_q,
    hΘ_symm_an.mono fun w hw ↦ hr_w₀_sub (hr_w_sub hw).1, hsymm_0, ?_, ?_⟩
  · intro w hw
    obtain ⟨hw₀, hsym_q₀⟩ := hr_w_sub hw
    have hright := Θ.right_inv (hr_w₀_sub hw₀)
    rw [hΘ_coe] at hright
    obtain ⟨_, _, hpot, hder⟩ := hr_q₀_sub hsym_q₀
    exact ⟨hright, hpot, hder⟩
  · intro q hq
    obtain ⟨hq₀, hq_ball_w⟩ := hr_q_sub' hq
    obtain ⟨hq_src, _, hpot, hder⟩ := hr_q₀_sub hq₀
    have hleft := Θ.left_inv hq_src
    rw [hΘ_coe] at hleft
    exact ⟨hq_ball_w, hleft, hpot, hder⟩

/-! ## 3. Homogeneous Trigonometric Polynomials and Complexified Polar-to-Cartesian Synthesis -/

/-- A function `f : ℝ → ℝ` is a homogeneous trigonometric polynomial of degree `n` if it is a
finite linear combination of `cos(m θ)` and `sin(m θ)` for `0 ≤ m ≤ n` with `m ≡ n (mod 2)`. -/
def IsTrigPoly (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ a b : ℕ → ℝ, ∀ θ : ℝ,
    f θ = ∑ m ∈ Finset.range (n + 1),
      if Even (n - m) then a m * Real.cos (m * θ) + b m * Real.sin (m * θ) else 0

theorem isTrigPoly_zero_fun (n : ℕ) : IsTrigPoly n (fun _ ↦ 0) :=
  ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ by simp⟩

theorem isTrigPoly_zero_const (c : ℝ) : IsTrigPoly 0 (fun _ ↦ c) :=
  ⟨fun _ ↦ c, fun _ ↦ 0, fun _ ↦ by simp⟩

theorem IsTrigPoly.add {n : ℕ} {f g : ℝ → ℝ} (hf : IsTrigPoly n f) (hg : IsTrigPoly n g) :
    IsTrigPoly n (fun θ ↦ f θ + g θ) := by
  obtain ⟨a₁, b₁, hf⟩ := hf
  obtain ⟨a₂, b₂, hg⟩ := hg
  refine ⟨fun m ↦ a₁ m + a₂ m, fun m ↦ b₁ m + b₂ m, fun θ ↦ ?_⟩
  dsimp only
  rw [hf θ, hg θ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  split_ifs <;> ring

theorem IsTrigPoly.const_mul {n : ℕ} (c : ℝ) {f : ℝ → ℝ} (hf : IsTrigPoly n f) :
    IsTrigPoly n (fun θ ↦ c * f θ) := by
  obtain ⟨a, b, hf⟩ := hf
  refine ⟨fun m ↦ c * a m, fun m ↦ c * b m, fun θ ↦ ?_⟩
  dsimp only
  rw [hf θ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  split_ifs <;> ring

private lemma isTrigPoly_single_cos_sin {n m : ℕ} (hm : m ≤ n) (heven : Even (n - m))
    (c₁ c₂ : ℝ) :
    IsTrigPoly n (fun θ ↦ c₁ * Real.cos (m * θ) + c₂ * Real.sin (m * θ)) := by
  refine ⟨fun k ↦ if k = m then c₁ else 0, fun k ↦ if k = m then c₂ else 0, fun θ ↦ ?_⟩
  rw [Finset.sum_eq_single m]
  · simp [heven]
  · intro k _ hne; simp [hne]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hnot

private lemma isTrigPoly_mul_cos_sin_mode {n m : ℕ} (hm : m ≤ n) (heven : Even (n - m)) :
    IsTrigPoly (n + 1) (fun θ ↦ Real.cos θ * Real.cos (m * θ)) ∧
    IsTrigPoly (n + 1) (fun θ ↦ Real.cos θ * Real.sin (m * θ)) ∧
    IsTrigPoly (n + 1) (fun θ ↦ Real.sin θ * Real.cos (m * θ)) ∧
    IsTrigPoly (n + 1) (fun θ ↦ Real.sin θ * Real.sin (m * θ)) := by
  cases m with
  | zero =>
      have h1_le : 1 ≤ n + 1 := Nat.le_add_left 1 n
      have h1_ev : Even ((n + 1) - 1) := by simpa using heven
      refine ⟨?_, ?_, ?_, ?_⟩
      · convert isTrigPoly_single_cos_sin h1_le h1_ev 1 0 using 1; ext θ; simp
      · convert isTrigPoly_zero_fun (n + 1) using 1; ext θ; simp
      · convert isTrigPoly_single_cos_sin h1_le h1_ev 0 1 using 1; ext θ; simp
      · convert isTrigPoly_zero_fun (n + 1) using 1; ext θ; simp
  | succ k =>
      have hk2_le : k + 2 ≤ n + 1 := Nat.succ_le_succ hm
      have hk_le : k ≤ n + 1 := le_trans (Nat.le_add_right k 2) hk2_le
      have hev_hi : Even ((n + 1) - (k + 2)) := by rwa [Nat.succ_sub_succ]
      have hev_lo : Even ((n + 1) - k) := by
        have hsub : (n + 1) - k = (n - (k + 1)) + 2 := by omega
        rw [hsub]; exact heven.add (even_iff_two_dvd.mpr dvd_rfl)
      have hcc : IsTrigPoly (n + 1) (fun θ ↦ Real.cos θ * Real.cos ((k + 1 : ℕ) * θ)) := by
        have h1 := isTrigPoly_single_cos_sin hk2_le hev_hi (1 / 2) 0
        have h2 := isTrigPoly_single_cos_sin hk_le hev_lo (1 / 2) 0
        convert h1.add h2 using 1
        ext θ; push_cast
        have ha := Real.cos_add θ (((k : ℝ) + 1) * θ)
        have hs := Real.cos_sub (((k : ℝ) + 1) * θ) θ
        have he1 : θ + ((k : ℝ) + 1) * θ = ((k : ℝ) + 2) * θ := by ring
        have he2 : ((k : ℝ) + 1) * θ - θ = (k : ℝ) * θ := by ring
        rw [he1] at ha; rw [he2] at hs; linarith
      have hcs : IsTrigPoly (n + 1) (fun θ ↦ Real.cos θ * Real.sin ((k + 1 : ℕ) * θ)) := by
        have h1 := isTrigPoly_single_cos_sin hk2_le hev_hi 0 (1 / 2)
        have h2 := isTrigPoly_single_cos_sin hk_le hev_lo 0 (1 / 2)
        convert h1.add h2 using 1
        ext θ; push_cast
        have ha := Real.sin_add θ (((k : ℝ) + 1) * θ)
        have hs := Real.sin_sub (((k : ℝ) + 1) * θ) θ
        have he1 : θ + ((k : ℝ) + 1) * θ = ((k : ℝ) + 2) * θ := by ring
        have he2 : ((k : ℝ) + 1) * θ - θ = (k : ℝ) * θ := by ring
        rw [he1] at ha; rw [he2] at hs; linarith
      have hsc : IsTrigPoly (n + 1) (fun θ ↦ Real.sin θ * Real.cos ((k + 1 : ℕ) * θ)) := by
        have h1 := isTrigPoly_single_cos_sin hk2_le hev_hi 0 (1 / 2)
        have h2 := isTrigPoly_single_cos_sin hk_le hev_lo 0 (-1 / 2)
        convert h1.add h2 using 1
        ext θ; push_cast
        have ha := Real.sin_add θ (((k : ℝ) + 1) * θ)
        have hs := Real.sin_sub (((k : ℝ) + 1) * θ) θ
        have he1 : θ + ((k : ℝ) + 1) * θ = ((k : ℝ) + 2) * θ := by ring
        have he2 : ((k : ℝ) + 1) * θ - θ = (k : ℝ) * θ := by ring
        rw [he1] at ha; rw [he2] at hs; linarith
      have hss : IsTrigPoly (n + 1) (fun θ ↦ Real.sin θ * Real.sin ((k + 1 : ℕ) * θ)) := by
        have h1 := isTrigPoly_single_cos_sin hk2_le hev_hi (-1 / 2) 0
        have h2 := isTrigPoly_single_cos_sin hk_le hev_lo (1 / 2) 0
        convert h1.add h2 using 1
        ext θ; push_cast
        have ha := Real.cos_add θ (((k : ℝ) + 1) * θ)
        have hs := Real.cos_sub (((k : ℝ) + 1) * θ) θ
        have he1 : θ + ((k : ℝ) + 1) * θ = ((k : ℝ) + 2) * θ := by ring
        have he2 : ((k : ℝ) + 1) * θ - θ = (k : ℝ) * θ := by ring
        rw [he1] at ha; rw [he2] at hs; linarith
      exact ⟨hcc, hcs, hsc, hss⟩

theorem IsTrigPoly.mul_cos_sin {n : ℕ} {f : ℝ → ℝ} (hf : IsTrigPoly n f) :
    IsTrigPoly (n + 1) (fun θ ↦ Real.cos θ * f θ) ∧
    IsTrigPoly (n + 1) (fun θ ↦ Real.sin θ * f θ) := by
  obtain ⟨a, b, hf_eq⟩ := hf
  have hsum : ∀ s : Finset ℕ, (∀ m ∈ s, m ≤ n) →
      IsTrigPoly (n + 1) (fun θ ↦ Real.cos θ * ∑ m ∈ s,
        if Even (n - m) then a m * Real.cos (m * θ) + b m * Real.sin (m * θ) else 0) ∧
      IsTrigPoly (n + 1) (fun θ ↦ Real.sin θ * ∑ m ∈ s,
        if Even (n - m) then a m * Real.cos (m * θ) + b m * Real.sin (m * θ) else 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        intro _
        exact ⟨by simpa using isTrigPoly_zero_fun (n + 1),
          by simpa using isTrigPoly_zero_fun (n + 1)⟩
    | insert m s hnot ih =>
        intro hs_le
        obtain ⟨ihc, ihs⟩ := ih fun k hk ↦ hs_le k (Finset.mem_insert_of_mem hk)
        have hterm : IsTrigPoly (n + 1) (fun θ ↦ Real.cos θ *
              (if Even (n - m) then a m * Real.cos (m * θ) + b m * Real.sin (m * θ) else 0)) ∧
            IsTrigPoly (n + 1) (fun θ ↦ Real.sin θ *
              (if Even (n - m) then a m * Real.cos (m * θ) + b m * Real.sin (m * θ) else 0)) := by
          by_cases hev : Even (n - m)
          · obtain ⟨hcc, hcs, hsc, hss⟩ :=
              isTrigPoly_mul_cos_sin_mode (hs_le m (Finset.mem_insert_self m s)) hev
            refine ⟨?_, ?_⟩
            · convert (hcc.const_mul (a m)).add (hcs.const_mul (b m)) using 1
              ext θ; simp [hev]; ring
            · convert (hsc.const_mul (a m)).add (hss.const_mul (b m)) using 1
              ext θ; simp [hev]; ring
          · exact ⟨by convert isTrigPoly_zero_fun (n + 1) using 1; ext θ; simp [hev],
              by convert isTrigPoly_zero_fun (n + 1) using 1; ext θ; simp [hev]⟩
        refine ⟨?_, ?_⟩
        · convert hterm.1.add ihc using 1
          ext θ; rw [Finset.sum_insert hnot, mul_add]
        · convert hterm.2.add ihs using 1
          ext θ; rw [Finset.sum_insert hnot, mul_add]
  obtain ⟨hc, hs⟩ := hsum (Finset.range (n + 1))
    fun m hm ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  exact ⟨by convert hc using 1; ext θ; rw [hf_eq θ], by convert hs using 1; ext θ; rw [hf_eq θ]⟩

theorem IsTrigPoly.lift_two {n : ℕ} {f : ℝ → ℝ} (hf : IsTrigPoly n f) : IsTrigPoly (n + 2) f := by
  obtain ⟨hc, hs⟩ := hf.mul_cos_sin
  convert (hc.mul_cos_sin.1).add (hs.mul_cos_sin.2) using 1
  ext θ
  have h1 := Real.cos_sq_add_sin_sq θ
  calc f θ = ((Real.cos θ) ^ 2 + (Real.sin θ) ^ 2) * f θ := by rw [h1, one_mul]
    _ = Real.cos θ * (Real.cos θ * f θ) + Real.sin θ * (Real.sin θ * f θ) := by ring

theorem IsTrigPoly.lift_two_mul {n : ℕ} (j : ℕ) {f : ℝ → ℝ} (hf : IsTrigPoly n f) :
    IsTrigPoly (n + 2 * j) f := by
  induction j with
  | zero => simpa using hf
  | succ k ih =>
      have heq : n + 2 * (k + 1) = (n + 2 * k) + 2 := by omega
      rw [heq]; exact ih.lift_two

private lemma isTrigPoly_mode_mul {n₂ : ℕ} {g : ℝ → ℝ} (hg : IsTrigPoly n₂ g) (m : ℕ) :
    IsTrigPoly (m + n₂) (fun θ ↦ Real.cos (m * θ) * g θ) ∧
    IsTrigPoly (m + n₂) (fun θ ↦ Real.sin (m * θ) * g θ) := by
  induction m with
  | zero =>
      rw [zero_add]
      exact ⟨by convert hg using 1; ext θ; simp,
        by convert isTrigPoly_zero_fun n₂ using 1; ext θ; simp⟩
  | succ k ih =>
      have heq : (k + 1) + n₂ = (k + n₂) + 1 := by omega
      rw [heq]
      obtain ⟨ihc, ihs⟩ := ih
      refine ⟨?_, ?_⟩
      · convert (ihc.mul_cos_sin.1).add ((ihs.mul_cos_sin.2).const_mul (-1)) using 1
        ext θ; push_cast
        have ha := Real.cos_add θ ((k : ℝ) * θ)
        have he : ((k : ℝ) + 1) * θ = θ + (k : ℝ) * θ := by ring
        rw [he, ha]; ring
      · convert (ihc.mul_cos_sin.2).add (ihs.mul_cos_sin.1) using 1
        ext θ; push_cast
        have ha := Real.sin_add θ ((k : ℝ) * θ)
        have he : ((k : ℝ) + 1) * θ = θ + (k : ℝ) * θ := by ring
        rw [he, ha]; ring

theorem IsTrigPoly.mul {n₁ n₂ : ℕ} {f₁ f₂ : ℝ → ℝ} (hf₁ : IsTrigPoly n₁ f₁)
    (hf₂ : IsTrigPoly n₂ f₂) : IsTrigPoly (n₁ + n₂) (fun θ ↦ f₁ θ * f₂ θ) := by
  obtain ⟨a, b, hf₁_eq⟩ := hf₁
  have hsum : ∀ s : Finset ℕ, (∀ m ∈ s, m ≤ n₁) →
      IsTrigPoly (n₁ + n₂) (fun θ ↦ (∑ m ∈ s,
        if Even (n₁ - m) then a m * Real.cos (m * θ) + b m * Real.sin (m * θ) else 0) * f₂ θ) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        intro _; convert isTrigPoly_zero_fun (n₁ + n₂) using 1; ext θ; simp
    | insert m s hnot ih =>
        intro hs_le
        have ih' := ih fun k hk ↦ hs_le k (Finset.mem_insert_of_mem hk)
        have hterm : IsTrigPoly (n₁ + n₂) (fun θ ↦
            (if Even (n₁ - m) then a m * Real.cos (m * θ) + b m * Real.sin (m * θ) else 0) *
              f₂ θ) := by
          by_cases hev : Even (n₁ - m)
          · have hm_le : m ≤ n₁ := hs_le m (Finset.mem_insert_self m s)
            obtain ⟨j, hj⟩ := even_iff_two_dvd.mp hev
            have hdeg : (m + n₂) + 2 * j = n₁ + n₂ := by omega
            obtain ⟨mc, ms⟩ := isTrigPoly_mode_mul hf₂ m
            have hcomb := ((mc.const_mul (a m)).add (ms.const_mul (b m))).lift_two_mul j
            rw [hdeg] at hcomb
            convert hcomb using 1
            ext θ; simp [hev]; ring
          · convert isTrigPoly_zero_fun (n₁ + n₂) using 1; ext θ; simp [hev]
        convert hterm.add ih' using 1
        ext θ; rw [Finset.sum_insert hnot, add_mul]
  convert hsum (Finset.range (n₁ + 1))
    (fun m hm ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) using 1
  ext θ; rw [hf₁_eq θ]

/-- Unique `2π`-periodic solution of `c'(θ) + λ c(θ) = P(θ)` (`λ > 0`) for a homogeneous
trigonometric polynomial `P` of degree `n` is itself a homogeneous trigonometric polynomial of
degree `n`. -/
theorem exists_isTrigPoly_periodic_ode_sol {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {P c : ℝ → ℝ} (hP : IsTrigPoly n P)
    (hc_ode : ∀ θ : ℝ, HasDerivAt c (P θ - lam * c θ) θ)
    (hc_per : c (2 * Real.pi) = c 0) :
    IsTrigPoly n c := by
  obtain ⟨a, b, hP_eq⟩ := hP
  let a' : ℕ → ℝ := fun m ↦ (lam * a m - (m : ℝ) * b m) / (lam ^ 2 + (m : ℝ) ^ 2)
  let b' : ℕ → ℝ := fun m ↦ (lam * b m + (m : ℝ) * a m) / (lam ^ 2 + (m : ℝ) ^ 2)
  let cp : ℝ → ℝ := fun θ ↦ ∑ m ∈ Finset.range (n + 1),
    if Even (n - m) then a' m * Real.cos (m * θ) + b' m * Real.sin (m * θ) else 0
  have hcp_trig : IsTrigPoly n cp := ⟨a', b', fun _ ↦ rfl⟩
  have hcp_per : cp (2 * Real.pi) = cp 0 := by
    dsimp [cp]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs with hev
    · have hsin0 : Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 := by
        simpa using Real.sin_periodic.nat_mul m 0
      simp [Real.cos_nat_mul_two_pi, hsin0]
    · rfl
  have hcp_ode : ∀ θ : ℝ, HasDerivAt cp (P θ - lam * cp θ) θ := by
    intro θ
    have hterm : ∀ m ∈ Finset.range (n + 1),
        HasDerivAt (fun s : ℝ ↦
          if Even (n - m) then a' m * Real.cos (m * s) + b' m * Real.sin (m * s) else 0)
          (if Even (n - m) then
            (a m * Real.cos (m * θ) + b m * Real.sin (m * θ)) -
              lam * (a' m * Real.cos (m * θ) + b' m * Real.sin (m * θ))
          else 0) θ := by
      intro m _
      by_cases hev : Even (n - m)
      · simp only [hev, ↓reduceIte]
        have hlin : HasDerivAt (fun s : ℝ ↦ (m : ℝ) * s) (m : ℝ) θ := by
          simpa using (hasDerivAt_id θ).const_mul (m : ℝ)
        have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos ((m : ℝ) * s))
            (-Real.sin ((m : ℝ) * θ) * (m : ℝ)) θ :=
          (Real.hasDerivAt_cos ((m : ℝ) * θ)).comp θ hlin
        have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin ((m : ℝ) * s))
            (Real.cos ((m : ℝ) * θ) * (m : ℝ)) θ :=
          (Real.hasDerivAt_sin ((m : ℝ) * θ)).comp θ hlin
        refine ((hcos.const_mul (a' m)).add (hsin.const_mul (b' m))).congr_deriv ?_
        have hden : lam ^ 2 + (m : ℝ) ^ 2 ≠ 0 := by positivity
        dsimp [a', b']; field_simp [hden]; ring
      · simp only [hev, ↓reduceIte]; exact hasDerivAt_const θ (0 : ℝ)
    have hsum := HasDerivAt.sum fun m hm ↦ hterm m hm
    have hcp_eq :
        (∑ m ∈ Finset.range (n + 1), fun s : ℝ ↦
          if Even (n - m) then a' m * Real.cos (m * s) + b' m * Real.sin (m * s) else 0) =
        cp := by
      ext s; simp [cp]
    rw [hcp_eq] at hsum
    refine hsum.congr_deriv ?_
    rw [hP_eq θ]
    dsimp [cp]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs <;> ring
  let g : ℝ → ℝ := fun θ ↦ (c θ - cp θ) * Real.exp (lam * θ)
  have hg_ode : ∀ θ : ℝ, HasDerivAt g 0 θ := by
    intro θ
    have hlin : HasDerivAt (fun s : ℝ ↦ lam * s) lam θ := by
      simpa using (hasDerivAt_id θ).const_mul lam
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (lam * s)) (Real.exp (lam * θ) * lam) θ :=
      (Real.hasDerivAt_exp (lam * θ)).comp θ hlin
    refine (((hc_ode θ).sub (hcp_ode θ)).mul hexp).congr_deriv ?_
    dsimp [g]; ring
  have hg_const : g (2 * Real.pi) = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg_ode s).differentiableAt)
      (fun s ↦ (hg_ode s).deriv) (2 * Real.pi) 0
  have hdiff0 : c 0 - cp 0 = 0 := by
    dsimp [g] at hg_const
    rw [hc_per, hcp_per, mul_zero, Real.exp_zero, mul_one] at hg_const
    have hexp_ne : Real.exp (lam * (2 * Real.pi)) - 1 ≠ 0 := by
      have hgt : (1 : ℝ) < Real.exp (lam * (2 * Real.pi)) :=
        Real.one_lt_exp_iff.mpr (mul_pos hlam Real.two_pi_pos)
      linarith
    have hfac : (c 0 - cp 0) * (Real.exp (lam * (2 * Real.pi)) - 1) = 0 := by linarith
    exact (mul_eq_zero.mp hfac).resolve_right hexp_ne
  have hc_eq : c = cp := by
    ext θ
    have hg_θ : g θ = g 0 :=
      is_const_of_deriv_eq_zero (fun s ↦ (hg_ode s).differentiableAt)
        (fun s ↦ (hg_ode s).deriv) θ 0
    dsimp [g] at hg_θ
    rw [mul_zero, Real.exp_zero, mul_one, hdiff0, mul_eq_zero] at hg_θ
    exact sub_eq_zero.mp (hg_θ.resolve_right (Real.exp_pos _).ne')
  rwa [hc_eq]

private lemma intervalIntegral_cos_nat_mul (k : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * θ) =
      if k = 0 then 2 * Real.pi else 0 := by
  cases k with
  | zero => simp
  | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hk : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hsin0 : Real.sin (((m + 1 : ℕ) : ℝ) * (2 * Real.pi)) = 0 := by
        simpa using Real.sin_periodic.nat_mul (m + 1) 0
      have hd : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun s : ℝ ↦ (((m + 1 : ℕ) : ℝ))⁻¹ * Real.sin (((m + 1 : ℕ) : ℝ) * s))
            (Real.cos (((m + 1 : ℕ) : ℝ) * θ)) θ := by
        intro θ _
        have hlin : HasDerivAt (fun s : ℝ ↦ ((m + 1 : ℕ) : ℝ) * s) ((m + 1 : ℕ) : ℝ) θ := by
          simpa using (hasDerivAt_id θ).const_mul ((m + 1 : ℕ) : ℝ)
        refine (((Real.hasDerivAt_sin (((m + 1 : ℕ) : ℝ) * θ)).comp θ hlin).const_mul
          (((m + 1 : ℕ) : ℝ))⁻¹).congr_deriv ?_
        field_simp [hk]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
      simp only [mul_zero, Real.sin_zero, sub_zero, mul_eq_zero, inv_eq_zero]
      exact Or.inr hsin0

private lemma intervalIntegral_sin_nat_mul (k : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin ((k : ℝ) * θ) = 0 := by
  cases k with
  | zero => simp
  | succ m =>
      have hk : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hcos0 : Real.cos (((m + 1 : ℕ) : ℝ) * (2 * Real.pi)) = 1 := by
        simpa using Real.cos_nat_mul_two_pi (m + 1)
      have hd : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun s : ℝ ↦ -(((m + 1 : ℕ) : ℝ))⁻¹ * Real.cos (((m + 1 : ℕ) : ℝ) * s))
            (Real.sin (((m + 1 : ℕ) : ℝ) * θ)) θ := by
        intro θ _
        have hlin : HasDerivAt (fun s : ℝ ↦ ((m + 1 : ℕ) : ℝ) * s) ((m + 1 : ℕ) : ℝ) θ := by
          simpa using (hasDerivAt_id θ).const_mul ((m + 1 : ℕ) : ℝ)
        refine (((Real.hasDerivAt_cos (((m + 1 : ℕ) : ℝ) * θ)).comp θ hlin).const_mul
          (-(((m + 1 : ℕ) : ℝ))⁻¹)).congr_deriv ?_
        field_simp [hk]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
      rw [hcos0]
      simp

private lemma intervalIntegral_cos_mul_cos (k m : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * θ) * Real.cos ((m : ℝ) * θ) =
      if k = m then (if m = 0 then 2 * Real.pi else Real.pi) else 0 := by
  let d : ℕ := if k ≤ m then m - k else k - m
  have hcos_d : ∀ θ : ℝ, Real.cos ((d : ℝ) * θ) = Real.cos (((k : ℝ) - (m : ℝ)) * θ) := by
    intro θ; dsimp [d]; split_ifs with hkm
    · rw [Nat.cast_sub hkm]; convert Real.cos_neg (((k : ℝ) - (m : ℝ)) * θ) using 2; ring
    · rw [Nat.cast_sub (le_of_not_ge hkm)]
  have hid : (fun θ : ℝ ↦ Real.cos ((k : ℝ) * θ) * Real.cos ((m : ℝ) * θ)) =
      (fun θ : ℝ ↦ (1 / 2 : ℝ) * Real.cos (((k + m : ℕ) : ℝ) * θ) +
        (1 / 2 : ℝ) * Real.cos ((d : ℝ) * θ)) := by
    ext θ; rw [hcos_d θ]; push_cast
    have ha := Real.cos_add ((k : ℝ) * θ) ((m : ℝ) * θ)
    have hs := Real.cos_sub ((k : ℝ) * θ) ((m : ℝ) * θ)
    have he1 : (k : ℝ) * θ + (m : ℝ) * θ = ((k : ℝ) + (m : ℝ)) * θ := by ring
    have he2 : (k : ℝ) * θ - (m : ℝ) * θ = ((k : ℝ) - (m : ℝ)) * θ := by ring
    rw [he1] at ha; rw [he2] at hs; linarith
  have hi1 : IntervalIntegrable (fun θ : ℝ ↦ (1 / 2 : ℝ) * Real.cos (((k + m : ℕ) : ℝ) * θ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((Real.continuous_cos.comp
      (continuous_const.mul continuous_id)).const_mul _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ : ℝ ↦ (1 / 2 : ℝ) * Real.cos ((d : ℝ) * θ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((Real.continuous_cos.comp
      (continuous_const.mul continuous_id)).const_mul _).intervalIntegrable _ _
  rw [hid, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral_cos_nat_mul (k + m),
    intervalIntegral_cos_nat_mul d]
  have hd_zero : d = 0 ↔ k = m := by dsimp [d]; split_ifs <;> omega
  by_cases hkm : k = m
  · subst hkm; simp only [↓reduceIte, hd_zero.mpr rfl]
    by_cases hk0 : k = 0 <;> simp [hk0]; ring
  · have hkm0 : k + m ≠ 0 := by omega
    simp only [hkm, ↓reduceIte, hkm0, mt hd_zero.mp hkm, mul_zero, add_zero]

private lemma intervalIntegral_sin_mul_cos (k m : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin ((k : ℝ) * θ) * Real.cos ((m : ℝ) * θ) = 0 := by
  let d : ℕ := if k ≤ m then m - k else k - m
  have hsin_d : ∀ θ : ℝ, Real.sin (((k : ℝ) - (m : ℝ)) * θ) =
      if k ≤ m then -Real.sin ((d : ℝ) * θ) else Real.sin ((d : ℝ) * θ) := by
    intro θ; dsimp [d]; split_ifs with hkm
    · rw [Nat.cast_sub hkm]
      have he : (((k : ℝ) - (m : ℝ)) * θ) = -(((m : ℝ) - (k : ℝ)) * θ) := by ring
      rw [he, Real.sin_neg]
    · rw [Nat.cast_sub (le_of_not_ge hkm)]
  have hid : (fun θ : ℝ ↦ Real.sin ((k : ℝ) * θ) * Real.cos ((m : ℝ) * θ)) =
      (fun θ : ℝ ↦ (1 / 2 : ℝ) * Real.sin (((k + m : ℕ) : ℝ) * θ) +
        (1 / 2 : ℝ) * (if k ≤ m then -Real.sin ((d : ℝ) * θ) else Real.sin ((d : ℝ) * θ))) := by
    ext θ; rw [← hsin_d θ]; push_cast
    have ha := Real.sin_add ((k : ℝ) * θ) ((m : ℝ) * θ)
    have hs := Real.sin_sub ((k : ℝ) * θ) ((m : ℝ) * θ)
    have he1 : (k : ℝ) * θ + (m : ℝ) * θ = ((k : ℝ) + (m : ℝ)) * θ := by ring
    have he2 : (k : ℝ) * θ - (m : ℝ) * θ = ((k : ℝ) - (m : ℝ)) * θ := by ring
    rw [he1] at ha; rw [he2] at hs; linarith
  have hi1 : IntervalIntegrable (fun θ : ℝ ↦ (1 / 2 : ℝ) * Real.sin (((k + m : ℕ) : ℝ) * θ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((Real.continuous_sin.comp
      (continuous_const.mul continuous_id)).const_mul _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun θ : ℝ ↦
        (1 / 2 : ℝ) * (if k ≤ m then -Real.sin ((d : ℝ) * θ) else Real.sin ((d : ℝ) * θ)))
      MeasureTheory.volume 0 (2 * Real.pi) := by
    split_ifs
    · exact (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).neg).const_mul
        _).intervalIntegrable _ _
    · exact ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).const_mul
        _).intervalIntegrable _ _
  rw [hid, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral_sin_nat_mul (k + m)]
  split_ifs
  · rw [intervalIntegral.integral_neg, intervalIntegral_sin_nat_mul d]; ring
  · rw [intervalIntegral_sin_nat_mul d]; ring

private lemma intervalIntegral_sin_mul_sin (k m : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin ((k : ℝ) * θ) * Real.sin ((m : ℝ) * θ) =
      if k = m ∧ m ≠ 0 then Real.pi else 0 := by
  let d : ℕ := if k ≤ m then m - k else k - m
  have hcos_d : ∀ θ : ℝ, Real.cos ((d : ℝ) * θ) = Real.cos (((k : ℝ) - (m : ℝ)) * θ) := by
    intro θ; dsimp [d]; split_ifs with hkm
    · rw [Nat.cast_sub hkm]; convert Real.cos_neg (((k : ℝ) - (m : ℝ)) * θ) using 2; ring
    · rw [Nat.cast_sub (le_of_not_ge hkm)]
  have hid : (fun θ : ℝ ↦ Real.sin ((k : ℝ) * θ) * Real.sin ((m : ℝ) * θ)) =
      (fun θ : ℝ ↦ (1 / 2 : ℝ) * Real.cos ((d : ℝ) * θ) -
        (1 / 2 : ℝ) * Real.cos (((k + m : ℕ) : ℝ) * θ)) := by
    ext θ; rw [hcos_d θ]; push_cast
    have ha := Real.cos_add ((k : ℝ) * θ) ((m : ℝ) * θ)
    have hs := Real.cos_sub ((k : ℝ) * θ) ((m : ℝ) * θ)
    have he1 : (k : ℝ) * θ + (m : ℝ) * θ = ((k : ℝ) + (m : ℝ)) * θ := by ring
    have he2 : (k : ℝ) * θ - (m : ℝ) * θ = ((k : ℝ) - (m : ℝ)) * θ := by ring
    rw [he1] at ha; rw [he2] at hs; linarith
  have hi1 : IntervalIntegrable (fun θ : ℝ ↦ (1 / 2 : ℝ) * Real.cos ((d : ℝ) * θ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((Real.continuous_cos.comp
      (continuous_const.mul continuous_id)).const_mul _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ : ℝ ↦ (1 / 2 : ℝ) * Real.cos (((k + m : ℕ) : ℝ) * θ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((Real.continuous_cos.comp
      (continuous_const.mul continuous_id)).const_mul _).intervalIntegrable _ _
  rw [hid, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral_cos_nat_mul d,
    intervalIntegral_cos_nat_mul (k + m)]
  have hd_zero : d = 0 ↔ k = m := by dsimp [d]; split_ifs <;> omega
  by_cases hkm : k = m
  · subst hkm; cases k <;> simp [hd_zero.mpr rfl]
  · have hkm0 : k + m ≠ 0 := by omega
    simp only [hkm, false_and, ↓reduceIte, hkm0, mt hd_zero.mp hkm, mul_zero, sub_self]

private lemma intervalIntegral_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ θ in a..b, ∑ i ∈ s, f i θ) = ∑ i ∈ s, ∫ θ in a..b, f i θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      simp only [Finset.sum_insert hx]
      have hsum_int : IntervalIntegrable (fun θ ↦ ∑ i ∈ s, f i θ) MeasureTheory.volume a b := by
        convert IntervalIntegrable.sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi) using 1
        ext θ; simp
      rw [intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s)) hsum_int]
      rw [ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma fourier_coeff_bounds_of_isTrigPoly {n : ℕ} {f : ℝ → ℝ} (hf : IsTrigPoly n f)
    {B : ℝ} (hB : 0 ≤ B) (hfB : ∀ θ : ℝ, |f θ| ≤ B) :
    ∃ a b : ℕ → ℝ,
      (∀ m ∈ Finset.range (n + 1), |a m| ≤ 2 * B ∧ |b m| ≤ 2 * B) ∧
      ∀ θ : ℝ, f θ = ∑ m ∈ Finset.range (n + 1),
        if Even (n - m) then a m * Real.cos (m * θ) + b m * Real.sin (m * θ) else 0 := by
  obtain ⟨a₀, b₀, hf_eq⟩ := hf
  let a : ℕ → ℝ := fun m ↦ if Even (n - m) then a₀ m else 0
  let b : ℕ → ℝ := fun m ↦ if Even (n - m) ∧ m ≠ 0 then b₀ m else 0
  have hf_ab : ∀ θ : ℝ, f θ = ∑ m ∈ Finset.range (n + 1),
      if Even (n - m) then a m * Real.cos (m * θ) + b m * Real.sin (m * θ) else 0 := by
    intro θ; rw [hf_eq θ]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hev : Even (n - m)
    · simp only [hev, ↓reduceIte, a, b]
      by_cases hm0 : m = 0
      · subst hm0; simp
      · simp [hm0]
    · simp [hev]
  refine ⟨a, b, fun m hm ↦ ?_, hf_ab⟩
  have hm_lt : m ∈ Finset.range (n + 1) := hm
  have ha_int : (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * Real.cos (m * θ)) =
      a m * (if m = 0 then 2 * Real.pi else Real.pi) := by
    have hfun : (fun θ : ℝ ↦ f θ * Real.cos (m * θ)) = fun θ : ℝ ↦
        ∑ k ∈ Finset.range (n + 1),
          if Even (n - k) then
            a k * (Real.cos (k * θ) * Real.cos (m * θ)) +
              b k * (Real.sin (k * θ) * Real.cos (m * θ))
          else 0 := by
      ext θ; rw [hf_ab θ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring
    rw [hfun, intervalIntegral_finset_sum_real]
    · rw [Finset.sum_eq_single m]
      · by_cases hev : Even (n - m)
        · simp only [hev, ↓reduceIte, a]
          have hi1 : IntervalIntegrable
              (fun θ : ℝ ↦ a₀ m * (Real.cos (m * θ) * Real.cos (m * θ)))
              MeasureTheory.volume 0 (2 * Real.pi) := by
            have : Continuous (fun θ : ℝ ↦ a₀ m * (Real.cos (m * θ) * Real.cos (m * θ))) := by
              fun_prop
            exact this.intervalIntegrable _ _
          have hi2 : IntervalIntegrable
              (fun θ : ℝ ↦ b m * (Real.sin (m * θ) * Real.cos (m * θ)))
              MeasureTheory.volume 0 (2 * Real.pi) := by
            have : Continuous (fun θ : ℝ ↦ b m * (Real.sin (m * θ) * Real.cos (m * θ))) := by
              fun_prop
            exact this.intervalIntegrable _ _
          rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul, intervalIntegral_cos_mul_cos m m,
            intervalIntegral_sin_mul_cos m m]
          simp
        · simp [a, hev]
      · intro k _ hne
        split_ifs with hev
        · have hi1 : IntervalIntegrable
              (fun θ : ℝ ↦ a k * (Real.cos (k * θ) * Real.cos (m * θ)))
              MeasureTheory.volume 0 (2 * Real.pi) := by
            have : Continuous (fun θ : ℝ ↦ a k * (Real.cos (k * θ) * Real.cos (m * θ))) := by
              fun_prop
            exact this.intervalIntegrable _ _
          have hi2 : IntervalIntegrable
              (fun θ : ℝ ↦ b k * (Real.sin (k * θ) * Real.cos (m * θ)))
              MeasureTheory.volume 0 (2 * Real.pi) := by
            have : Continuous (fun θ : ℝ ↦ b k * (Real.sin (k * θ) * Real.cos (m * θ))) := by
              fun_prop
            exact this.intervalIntegrable _ _
          rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul, intervalIntegral_cos_mul_cos k m,
            intervalIntegral_sin_mul_cos k m]
          simp [hne]
        · simp
      · intro hnot; exact absurd hm_lt hnot
    · intro k _
      split_ifs
      · have hc : Continuous (fun θ : ℝ ↦ a k * (Real.cos (k * θ) * Real.cos (m * θ)) +
            b k * (Real.sin (k * θ) * Real.cos (m * θ))) := by fun_prop
        exact hc.intervalIntegrable _ _
      · exact continuous_const.intervalIntegrable _ _
  have hb_int : (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * Real.sin (m * θ)) =
      b m * Real.pi := by
    have hfun : (fun θ : ℝ ↦ f θ * Real.sin (m * θ)) = fun θ : ℝ ↦
        ∑ k ∈ Finset.range (n + 1),
          if Even (n - k) then
            a k * (Real.cos (k * θ) * Real.sin (m * θ)) +
              b k * (Real.sin (k * θ) * Real.sin (m * θ))
          else 0 := by
      ext θ; rw [hf_ab θ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring
    rw [hfun, intervalIntegral_finset_sum_real]
    · rw [Finset.sum_eq_single m]
      · by_cases hev : Even (n - m)
        · simp only [hev, ↓reduceIte]
          have hi1 : IntervalIntegrable
              (fun θ : ℝ ↦ a m * (Real.cos (m * θ) * Real.sin (m * θ)))
              MeasureTheory.volume 0 (2 * Real.pi) := by
            have : Continuous (fun θ : ℝ ↦ a m * (Real.cos (m * θ) * Real.sin (m * θ))) := by
              fun_prop
            exact this.intervalIntegrable _ _
          have hi2 : IntervalIntegrable
              (fun θ : ℝ ↦ b m * (Real.sin (m * θ) * Real.sin (m * θ)))
              MeasureTheory.volume 0 (2 * Real.pi) := by
            have : Continuous (fun θ : ℝ ↦ b m * (Real.sin (m * θ) * Real.sin (m * θ))) := by
              fun_prop
            exact this.intervalIntegrable _ _
          rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul, intervalIntegral_sin_mul_sin m m]
          have hcs0 : (∫ θ in (0 : ℝ)..(2 * Real.pi),
              Real.cos (m * θ) * Real.sin (m * θ)) = 0 := by
            simpa only [mul_comm] using intervalIntegral_sin_mul_cos m m
          rw [hcs0]
          by_cases hm0 : m = 0
          · subst hm0; simp [b]
          · simp [hm0]
        · simp [b, hev]
      · intro k _ hne
        split_ifs with hev
        · have hi1 : IntervalIntegrable
              (fun θ : ℝ ↦ a k * (Real.cos (k * θ) * Real.sin (m * θ)))
              MeasureTheory.volume 0 (2 * Real.pi) := by
            have : Continuous (fun θ : ℝ ↦ a k * (Real.cos (k * θ) * Real.sin (m * θ))) := by
              fun_prop
            exact this.intervalIntegrable _ _
          have hi2 : IntervalIntegrable
              (fun θ : ℝ ↦ b k * (Real.sin (k * θ) * Real.sin (m * θ)))
              MeasureTheory.volume 0 (2 * Real.pi) := by
            have : Continuous (fun θ : ℝ ↦ b k * (Real.sin (k * θ) * Real.sin (m * θ))) := by
              fun_prop
            exact this.intervalIntegrable _ _
          rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul, intervalIntegral_sin_mul_sin k m]
          have hcs0 : (∫ θ in (0 : ℝ)..(2 * Real.pi),
              Real.cos (k * θ) * Real.sin (m * θ)) = 0 := by
            simpa only [mul_comm] using intervalIntegral_sin_mul_cos m k
          rw [hcs0]; simp [hne]
        · simp
      · intro hnot; exact absurd hm_lt hnot
    · intro k _
      split_ifs
      · have hc : Continuous (fun θ : ℝ ↦ a k * (Real.cos (k * θ) * Real.sin (m * θ)) +
            b k * (Real.sin (k * θ) * Real.sin (m * θ))) := by fun_prop
        exact hc.intervalIntegrable _ _
      · exact continuous_const.intervalIntegrable _ _
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha_le : |a m| ≤ 2 * B := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi)
      (f := fun θ : ℝ ↦ f θ * Real.cos (m * θ)) (C := B) fun θ _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        calc |f θ| * |Real.cos (m * θ)| ≤ B * 1 :=
              mul_le_mul (hfB θ) (Real.abs_cos_le_one _) (abs_nonneg _) hB
          _ = B := mul_one B
    rw [ha_int, sub_zero, abs_of_pos Real.two_pi_pos, Real.norm_eq_abs, abs_mul] at hnorm
    split_ifs at hnorm with hm0
    · rw [abs_of_pos Real.two_pi_pos] at hnorm
      have h1 : |a m| ≤ B := le_of_mul_le_mul_right hnorm Real.two_pi_pos
      linarith
    · rw [abs_of_pos hpi] at hnorm
      exact le_of_mul_le_mul_right (by nlinarith) hpi
  have hb_le : |b m| ≤ 2 * B := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi)
      (f := fun θ : ℝ ↦ f θ * Real.sin (m * θ)) (C := B) fun θ _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        calc |f θ| * |Real.sin (m * θ)| ≤ B * 1 :=
              mul_le_mul (hfB θ) (Real.abs_sin_le_one _) (abs_nonneg _) hB
          _ = B := mul_one B
    rw [hb_int, sub_zero, abs_of_pos Real.two_pi_pos, Real.norm_eq_abs, abs_mul,
      abs_of_pos hpi] at hnorm
    exact le_of_mul_le_mul_right (by nlinarith) hpi
  exact ⟨ha_le, hb_le⟩

private lemma deMoivre_cos_sin (m : ℕ) (θ : ℝ) :
    ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) ^ m =
      (Real.cos ((m : ℝ) * θ) : ℂ) + Complex.I * (Real.sin ((m : ℝ) * θ) : ℂ) := by
  induction m with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, ih]
      have he : (((k + 1 : ℕ) : ℝ) * θ) = (k : ℝ) * θ + θ := by push_cast; ring
      rw [he, Real.cos_add, Real.sin_add]
      simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination ((Real.sin ((k : ℝ) * θ) : ℂ) * (Real.sin θ : ℂ)) * hI2

/-- Complexified homogeneous polynomial synthesis: if `c n` (`n ≥ 1`) are homogeneous trigonometric
polynomials of degree `n` with Cauchy bounds `|c n θ| ≤ M / δ₁ ^ n`, then there exist `r > 0`
and a real-analytic function `G : (Fin 2 → ℝ) → ℝ` on `Metric.ball 0 r` with `G 0 = 0` whose
value at `(ρ cos θ, ρ sin θ)` (`|ρ| < r`) equals the convergent power series
`∑' k, c (k + 1) θ * ρ ^ (k + 1)`. -/
theorem exists_analyticOnNhd_of_fourier_coeffs {c : ℕ → ℝ → ℝ} {δ₁ M : ℝ}
    (hδ₁ : 0 < δ₁) (hM : 0 ≤ M)
    (htrig : ∀ n ≥ 1, IsTrigPoly n (c n))
    (hcauchy : ∀ n ≥ 1, ∀ θ : ℝ, |c n θ| ≤ M / δ₁ ^ n) :
    ∃ (r : ℝ) (G : (Fin 2 → ℝ) → ℝ),
      0 < r ∧ AnalyticOnNhd ℝ G (Metric.ball 0 r) ∧ G 0 = 0 ∧
      ∀ {ρ θ s : ℝ}, |ρ| < r → HasSum (fun k : ℕ ↦ c (k + 1) θ * ρ ^ (k + 1)) s →
        G ![ρ * Real.cos θ, ρ * Real.sin θ] = s := by
  have hspec : ∀ k : ℕ, ∃ a b : ℕ → ℝ,
      (∀ m ∈ Finset.range (k + 2),
        |a m| ≤ 2 * (M / δ₁ ^ (k + 1)) ∧ |b m| ≤ 2 * (M / δ₁ ^ (k + 1))) ∧
      ∀ θ : ℝ, c (k + 1) θ = ∑ m ∈ Finset.range (k + 2),
        if Even ((k + 1) - m) then a m * Real.cos (m * θ) + b m * Real.sin (m * θ) else 0 :=
    fun k ↦ fourier_coeff_bounds_of_isTrigPoly (htrig (k + 1) (Nat.succ_pos k))
      (div_nonneg hM (pow_nonneg hδ₁.le _)) (hcauchy (k + 1) (Nat.succ_pos k))
  choose a b hab_bound hab_eq using hspec
  let Q : ℕ → (Fin 2 → ℂ) → ℂ := fun k z ↦
    ∑ m ∈ Finset.range (k + 2),
      if Even ((k + 1) - m) then
        ((a k m : ℂ) - Complex.I * (b k m : ℂ)) *
          (z 0 + Complex.I * z 1) ^ m * (z 0 ^ 2 + z 1 ^ 2) ^ (((k + 1) - m) / 2)
      else 0
  let r : ℝ := δ₁ / 8
  have hr : 0 < r := by dsimp [r]; positivity
  let U : Set (Fin 2 → ℂ) := Metric.ball 0 r
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hQ_diff : ∀ k : ℕ, Differentiable ℂ (Q k) := by
    intro k
    have h0 : Differentiable ℂ (fun z : Fin 2 → ℂ ↦ z 0) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 0).differentiable
    have h1 : Differentiable ℂ (fun z : Fin 2 → ℂ ↦ z 1) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1).differentiable
    refine Differentiable.fun_sum fun m _ ↦ ?_
    split_ifs
    · exact (((differentiable_const _).mul ((h0.add (h1.const_mul Complex.I)).pow m)).mul
        (((h0.pow 2).add (h1.pow 2)).pow _))
    · exact differentiable_const 0
  have hQ_bound : ∀ k : ℕ, ∀ z ∈ U, ‖Q k z‖ ≤ 4 * M * (1 / 2 : ℝ) ^ (k + 1) := by
    intro k z hz
    have hz0 : ‖z 0‖ ≤ r := by
      have h := norm_le_pi_norm z 0
      rw [Metric.mem_ball, dist_zero_right] at hz
      exact h.trans hz.le
    have hz1 : ‖z 1‖ ≤ r := by
      have h := norm_le_pi_norm z 1
      rw [Metric.mem_ball, dist_zero_right] at hz
      exact h.trans hz.le
    have hlin : ‖z 0 + Complex.I * z 1‖ ≤ 2 * r := by
      calc ‖z 0 + Complex.I * z 1‖ ≤ ‖z 0‖ + ‖Complex.I * z 1‖ := norm_add_le _ _
        _ = ‖z 0‖ + ‖z 1‖ := by rw [norm_mul, Complex.norm_I, one_mul]
        _ ≤ 2 * r := by linarith
    have hquad : ‖z 0 ^ 2 + z 1 ^ 2‖ ≤ 2 * r ^ 2 := by
      calc ‖z 0 ^ 2 + z 1 ^ 2‖ ≤ ‖z 0 ^ 2‖ + ‖z 1 ^ 2‖ := norm_add_le _ _
        _ = ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 := by rw [norm_pow, norm_pow]
        _ ≤ r ^ 2 + r ^ 2 := add_le_add (pow_le_pow_left₀ (norm_nonneg _) hz0 2)
            (pow_le_pow_left₀ (norm_nonneg _) hz1 2)
        _ = 2 * r ^ 2 := by ring
    have hterm_le : ∀ m ∈ Finset.range (k + 2),
        ‖if Even ((k + 1) - m) then
          ((a k m : ℂ) - Complex.I * (b k m : ℂ)) *
            (z 0 + Complex.I * z 1) ^ m * (z 0 ^ 2 + z 1 ^ 2) ^ (((k + 1) - m) / 2)
        else 0‖ ≤ (4 * M / δ₁ ^ (k + 1)) * (2 * r) ^ (k + 1) := by
      intro m hm
      have hm_le : m ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      by_cases hev : Even ((k + 1) - m)
      · simp only [hev, ↓reduceIte]
        obtain ⟨ha_b, hb_b⟩ := hab_bound k m hm
        have hcoeff : ‖(a k m : ℂ) - Complex.I * (b k m : ℂ)‖ ≤ 4 * M / δ₁ ^ (k + 1) := by
          calc ‖(a k m : ℂ) - Complex.I * (b k m : ℂ)‖
            _ ≤ ‖(a k m : ℂ)‖ + ‖Complex.I * (b k m : ℂ)‖ := norm_sub_le _ _
            _ = |a k m| + |b k m| := by
                rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
                  Complex.norm_real, Real.norm_eq_abs]
            _ ≤ 2 * (M / δ₁ ^ (k + 1)) + 2 * (M / δ₁ ^ (k + 1)) := add_le_add ha_b hb_b
            _ = 4 * M / δ₁ ^ (k + 1) := by ring
        let j : ℕ := ((k + 1) - m) / 2
        have hdeg : m + 2 * j = k + 1 := by
          obtain ⟨t, ht⟩ := even_iff_two_dvd.mp hev
          dsimp [j]; omega
        have hpow_le : ‖z 0 + Complex.I * z 1‖ ^ m * ‖z 0 ^ 2 + z 1 ^ 2‖ ^ j ≤
            (2 * r) ^ (k + 1) := by
          calc ‖z 0 + Complex.I * z 1‖ ^ m * ‖z 0 ^ 2 + z 1 ^ 2‖ ^ j
            _ ≤ (2 * r) ^ m * (2 * r ^ 2) ^ j :=
                mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hlin m)
                  (pow_le_pow_left₀ (norm_nonneg _) hquad j) (pow_nonneg (norm_nonneg _) j)
                  (pow_nonneg (by positivity) m)
            _ ≤ (2 * r) ^ m * ((2 * r) ^ 2) ^ j := by
                refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ j)
                  (pow_nonneg (by positivity) m)
                nlinarith [sq_nonneg r]
            _ = (2 * r) ^ (m + 2 * j) := by rw [← pow_mul, ← pow_add]
            _ = (2 * r) ^ (k + 1) := by rw [hdeg]
        rw [norm_mul, norm_mul, norm_pow, norm_pow]
        calc ‖(a k m : ℂ) - Complex.I * (b k m : ℂ)‖ *
              ‖z 0 + Complex.I * z 1‖ ^ m * ‖z 0 ^ 2 + z 1 ^ 2‖ ^ j
          _ = ‖(a k m : ℂ) - Complex.I * (b k m : ℂ)‖ *
                (‖z 0 + Complex.I * z 1‖ ^ m * ‖z 0 ^ 2 + z 1 ^ 2‖ ^ j) := by ring
          _ ≤ (4 * M / δ₁ ^ (k + 1)) * (2 * r) ^ (k + 1) :=
              mul_le_mul hcoeff hpow_le
                (mul_nonneg (pow_nonneg (norm_nonneg _) m) (pow_nonneg (norm_nonneg _) j))
                (by positivity)
      · simp only [hev, ↓reduceIte, norm_zero]; positivity
    have hcard_nat : k + 2 ≤ 2 ^ (k + 1) := by
      clear hterm_le
      induction k with
      | zero => norm_num
      | succ m ih =>
          calc (m + 1) + 2 ≤ (m + 2) + (m + 2) := by omega
            _ ≤ 2 ^ (m + 1) + 2 ^ (m + 1) := add_le_add ih ih
            _ = 2 ^ ((m + 1) + 1) := by ring
    have hcard : ((Finset.range (k + 2)).card : ℝ) ≤ 2 ^ (k + 1) := by
      rw [Finset.card_range]
      exact_mod_cast hcard_nat
    have hδ_pow : δ₁ ^ (k + 1) ≠ 0 := pow_ne_zero _ hδ₁.ne'
    calc ‖Q k z‖ ≤ ∑ m ∈ Finset.range (k + 2),
          ‖if Even ((k + 1) - m) then
            ((a k m : ℂ) - Complex.I * (b k m : ℂ)) *
              (z 0 + Complex.I * z 1) ^ m * (z 0 ^ 2 + z 1 ^ 2) ^ (((k + 1) - m) / 2)
          else 0‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ Finset.range (k + 2), (4 * M / δ₁ ^ (k + 1)) * (2 * r) ^ (k + 1) :=
          Finset.sum_le_sum hterm_le
      _ = ((Finset.range (k + 2)).card : ℝ) * ((4 * M / δ₁ ^ (k + 1)) * (2 * r) ^ (k + 1)) := by
          simp
      _ ≤ 2 ^ (k + 1) * ((4 * M / δ₁ ^ (k + 1)) * (2 * r) ^ (k + 1)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 4 * M * (1 / 2 : ℝ) ^ (k + 1) := by
          dsimp [r]
          have h2r : 2 * (δ₁ / 8) = δ₁ / 4 := by ring
          have h4pow : (4 : ℝ) ^ (k + 1) = 2 ^ (k + 1) * 2 ^ (k + 1) := by
            rw [← mul_pow]; norm_num
          have h2_pow : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
          rw [h2r, div_pow, h4pow]
          field_simp [hδ_pow, h2_pow]
          rw [mul_right_comm (2 ^ (k + 1) : ℝ) M, ← mul_pow]
          norm_num
  let bound : ℕ → ℝ := fun k ↦ 4 * M * (1 / 2 : ℝ) ^ (k + 1)
  have hsum_bound : Summable bound :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective
      (add_left_injective 1)).mul_left (4 * M)
  let GC : (Fin 2 → ℂ) → ℂ := fun z ↦ ∑' k : ℕ, Q k z
  have hGC_cont : ContinuousOn GC U :=
    continuousOn_tsum (fun k ↦ (hQ_diff k).continuous.continuousOn) hsum_bound hQ_bound
  have hGC_an : AnalyticOnNhd ℂ GC U := by
    refine hGC_cont.analyticOnNhd_of_differentiableAt_update hU_open fun z hz i ↦ ?_
    let V_slice : Set ℂ := {ζ : ℂ | Function.update z i ζ ∈ U}
    have hV_open : IsOpen V_slice := hU_open.preimage (continuous_const.update i continuous_id)
    have hz_mem : z i ∈ V_slice := by simpa [V_slice] using hz
    have hupd_diff : Differentiable ℂ (fun ζ : ℂ ↦ Function.update z i ζ) :=
      differentiable_pi.mpr fun j ↦ by
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj, differentiable_const]
    have hunif : TendstoUniformlyOn
        (fun s : Finset ℕ ↦ fun ζ : ℂ ↦ ∑ k ∈ s, Q k (Function.update z i ζ))
        (fun ζ : ℂ ↦ GC (Function.update z i ζ)) atTop V_slice :=
      tendstoUniformlyOn_tsum hsum_bound fun k ζ hζ ↦ hQ_bound k _ hζ
    have hdiff_on : DifferentiableOn ℂ (fun ζ : ℂ ↦ GC (Function.update z i ζ)) V_slice :=
      hunif.tendstoLocallyUniformlyOn.differentiableOn
        (Eventually.of_forall fun s ↦ Differentiable.differentiableOn
          (Differentiable.fun_sum fun k _ ↦ (hQ_diff k).comp hupd_diff)) hV_open
    exact hdiff_on.differentiableAt (hV_open.mem_nhds hz_mem)
  let emb : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℂ) := ContinuousLinearMap.piMap fun _ ↦ Complex.ofRealCLM
  let G : (Fin 2 → ℝ) → ℝ := fun u ↦ (GC (emb u)).re
  have hG_an : AnalyticOnNhd ℝ G (Metric.ball 0 r) := by
    intro u hu
    have hemb_mem : emb u ∈ U := by
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr] at hu ⊢
      intro i; simpa [emb] using hu i
    exact AnalyticAt.comp (g := Complex.reCLM) (f := fun v ↦ GC (emb v))
      (Complex.reCLM.analyticAt _)
      (((hGC_an (emb u) hemb_mem).restrictScalars (𝕜 := ℝ)).comp (emb.analyticAt u))
  have hG_zero : G 0 = 0 := by
    have hQ0 : ∀ k : ℕ, Q k 0 = 0 := fun k ↦ by
      dsimp [Q]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases hev : Even ((k + 1) - m)
      · simp only [hev, ↓reduceIte, mul_zero, add_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        by_cases hm0 : m = 0
        · subst hm0
          have hk_ne : k ≠ 0 := by
            obtain ⟨t, ht⟩ := even_iff_two_dvd.mp hev
            omega
          simp [hk_ne]
        · simp [hm0]
      · simp [hev]
    simp [G, GC, hQ0]
  refine ⟨r, G, hr, hG_an, hG_zero, ?_⟩
  intro ρ θ s hρ hs
  let u : Fin 2 → ℝ := ![ρ * Real.cos θ, ρ * Real.sin θ]
  have hu_mem : u ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr]
    intro i; fin_cases i
    · change |ρ * Real.cos θ| < r
      rw [abs_mul]
      calc |ρ| * |Real.cos θ| ≤ |ρ| * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg ρ)
        _ = |ρ| := mul_one _
        _ < r := hρ
    · change |ρ * Real.sin θ| < r
      rw [abs_mul]
      calc |ρ| * |Real.sin θ| ≤ |ρ| * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) (abs_nonneg ρ)
        _ = |ρ| := mul_one _
        _ < r := hρ
  have hemb_mem : emb u ∈ U := by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr] at hu_mem ⊢
    intro i; simpa [emb] using hu_mem i
  have hQ_re : ∀ k : ℕ, (Q k (emb u)).re = c (k + 1) θ * ρ ^ (k + 1) := by
    intro k
    rw [hab_eq k θ, Finset.sum_mul]
    dsimp [Q]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    by_cases hev : Even ((k + 1) - m)
    · simp only [hev, ↓reduceIte]
      let j : ℕ := ((k + 1) - m) / 2
      have hdeg : m + 2 * j = k + 1 := by
        obtain ⟨t, ht⟩ := even_iff_two_dvd.mp hev
        dsimp [j]; omega
      have hemb0 : emb u 0 = ((ρ * Real.cos θ : ℝ) : ℂ) := rfl
      have hemb1 : emb u 1 = ((ρ * Real.sin θ : ℝ) : ℂ) := rfl
      have hz01 : emb u 0 + Complex.I * emb u 1 =
          (ρ : ℂ) * ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) := by
        rw [hemb0, hemb1, Complex.ofReal_mul, Complex.ofReal_mul]; ring
      have hz01_pow : (emb u 0 + Complex.I * emb u 1) ^ m =
          (ρ : ℂ) ^ m *
            ((Real.cos ((m : ℝ) * θ) : ℂ) +
              Complex.I * (Real.sin ((m : ℝ) * θ) : ℂ)) := by
        rw [hz01, mul_pow, deMoivre_cos_sin m θ]
      have hzsq : emb u 0 ^ 2 + emb u 1 ^ 2 = (ρ : ℂ) ^ 2 := by
        rw [hemb0, hemb1, Complex.ofReal_mul, Complex.ofReal_mul]
        have h1 : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
          exact_mod_cast Real.cos_sq_add_sin_sq θ
        calc ((ρ : ℂ) * (Real.cos θ : ℂ)) ^ 2 + ((ρ : ℂ) * (Real.sin θ : ℂ)) ^ 2
          _ = (ρ : ℂ) ^ 2 * ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) := by ring
          _ = (ρ : ℂ) ^ 2 := by rw [h1, mul_one]
      have hprod : ((a k m : ℂ) - Complex.I * (b k m : ℂ)) *
          (emb u 0 + Complex.I * emb u 1) ^ m * (emb u 0 ^ 2 + emb u 1 ^ 2) ^ j =
          (((a k m * Real.cos ((m : ℝ) * θ) + b k m * Real.sin ((m : ℝ) * θ)) +
            Complex.I * (a k m * Real.sin ((m : ℝ) * θ) - b k m * Real.cos ((m : ℝ) * θ))) : ℂ) *
            (ρ : ℂ) ^ (k + 1) := by
        rw [hz01_pow, hzsq]
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        calc ((a k m : ℂ) - Complex.I * (b k m : ℂ)) *
              ((ρ : ℂ) ^ m * ((Real.cos ((m : ℝ) * θ) : ℂ) +
                Complex.I * (Real.sin ((m : ℝ) * θ) : ℂ))) *
              ((ρ : ℂ) ^ 2) ^ j
          _ = (((a k m : ℂ) - Complex.I * (b k m : ℂ)) *
                ((Real.cos ((m : ℝ) * θ) : ℂ) + Complex.I * (Real.sin ((m : ℝ) * θ) : ℂ))) *
                ((ρ : ℂ) ^ m * (ρ : ℂ) ^ (2 * j)) := by rw [← pow_mul]; ring
          _ = (((a k m * Real.cos ((m : ℝ) * θ) + b k m * Real.sin ((m : ℝ) * θ)) +
                Complex.I *
                  (a k m * Real.sin ((m : ℝ) * θ) -
                    b k m * Real.cos ((m : ℝ) * θ))) : ℂ) *
                (ρ : ℂ) ^ (k + 1) := by
              rw [← pow_add, hdeg]
              linear_combination
                (-(b k m : ℂ) * (Real.sin ((m : ℝ) * θ) : ℂ) * (ρ : ℂ) ^ (k + 1)) * hI2
      change (((a k m : ℂ) - Complex.I * (b k m : ℂ)) *
        (emb u 0 + Complex.I * emb u 1) ^ m * (emb u 0 ^ 2 + emb u 1 ^ 2) ^ j).re =
        (a k m * Real.cos ((m : ℝ) * θ) + b k m * Real.sin ((m : ℝ) * θ)) * ρ ^ (k + 1)
      rw [hprod, mul_comm, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, Complex.sub_im, Complex.mul_im]
      ring
    · simp [hev]
  have hsum_GC : Summable (fun k : ℕ ↦ Q k (emb u)) :=
    Summable.of_norm_bounded (g := bound) hsum_bound fun k ↦ hQ_bound k (emb u) hemb_mem
  have hhasSum_re : HasSum (fun k : ℕ ↦ (Q k (emb u)).re) (GC (emb u)).re :=
    Complex.reCLM.hasSum hsum_GC.hasSum
  simp_rw [hQ_re] at hhasSum_re
  exact hhasSum_re.unique hs

end Papers.arxiv_2210_06119
