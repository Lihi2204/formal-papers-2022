module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuijiang Tang, "Several improved adaptive
   mapped weighted essentially non-oscillatory scheme for hyperbolic conservation law",
   arXiv:2209.13087, https://arxiv.org/abs/2209.13087. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.Weno5
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mapped WENO Weight Framework and Rational Mapping Calculus

Reusable mapped-WENO weight infrastructure built on `NumericalAnalysis.weno5LinearWeight` and
`NumericalAnalysis.weno5_sufficient_cond_cube`, together with the calculus, monotonicity,
asymptotics, and higher-derivative properties of rational weight-mapping functions
`d + (ω - d) ^ (n + 1) / D ω`.

## Main declarations

* `Papers.arxiv_2209_13087.mappedWeights`, `mappedWeights_pos`, `mappedWeights_nonneg`,
  `sum_mappedWeights_eq_one`, `mappedWeights_lt_one`, `mappedWeights_eq_linear_of_fix`,
  `mappedWeights_sub_linear_isBigO`, `mappedWeno5_fifth_order`,
  `mappedWeno5_fifth_order_of_order_one`.
* `Papers.arxiv_2209_13087.rationalMapping`, `rationalMapping_at_target`,
  `hasDerivAt_rationalMapping`, `rationalMapping_continuousOn`, `rationalMapping_monotoneOn`,
  `rationalMapping_strictMonoOn`, `rationalMapping_sub_isBigO_of_lower_bound`,
  `rationalMapping_sub_isBigO`, `iteratedDeriv_rationalMapping_eq_zero`.

## Source correspondence

Supports the mapped-WENO framework and critical-point convergence analysis in Sections 2 and 3 of
`template.tex` (`arXiv:2209.13087`).

## Formalization Notes

None in this framework module; see `README.md#formalization-notes` for paper errata.
-/

public section

open Filter Set Topology
open scoped Asymptotics

namespace Papers.arxiv_2209_13087

/-! ### 1. Mapped Nonlinear WENO Weights and Fifth-Order Critical-Point Accuracy -/

section MappedWeights

/-- Mapped nonlinear WENO5 weights `ω*_k = g_k (ω_k) / ∑ j, g_j (ω_j)`. -/
noncomputable def mappedWeights (g : Fin 3 → ℝ → ℝ) (ω : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  g k (ω k) / ∑ j : Fin 3, g j (ω j)

theorem mappedWeights_def (g : Fin 3 → ℝ → ℝ) (ω : Fin 3 → ℝ) (k : Fin 3) :
    mappedWeights g ω k = g k (ω k) / ∑ j : Fin 3, g j (ω j) := by rfl

/-- Mapped weights are strictly positive when all `g j (ω j) > 0`. -/
theorem mappedWeights_pos {g : Fin 3 → ℝ → ℝ} {ω : Fin 3 → ℝ}
    (hg : ∀ j : Fin 3, 0 < g j (ω j)) (k : Fin 3) : 0 < mappedWeights g ω k := by
  rw [mappedWeights_def]
  exact div_pos (hg k) (Finset.sum_pos (fun j _ ↦ hg j) Finset.univ_nonempty)

/-- Mapped weights are nonnegative when all `g j (ω j) ≥ 0`. -/
theorem mappedWeights_nonneg {g : Fin 3 → ℝ → ℝ} {ω : Fin 3 → ℝ}
    (hg : ∀ j : Fin 3, 0 ≤ g j (ω j)) (k : Fin 3) : 0 ≤ mappedWeights g ω k := by
  rw [mappedWeights_def]
  exact div_nonneg (hg k) (Finset.sum_nonneg fun j _ ↦ hg j)

/-- Mapped weights sum to `1` whenever the total mapped weight is nonzero. -/
theorem sum_mappedWeights_eq_one {g : Fin 3 → ℝ → ℝ} {ω : Fin 3 → ℝ}
    (hsum : ∑ j : Fin 3, g j (ω j) ≠ 0) : ∑ k : Fin 3, mappedWeights g ω k = 1 := by
  simp only [mappedWeights_def, ← Finset.sum_div]
  exact div_self hsum

/-- Mapped weights lie strictly below `1` when all `g j (ω j) > 0`. -/
theorem mappedWeights_lt_one {g : Fin 3 → ℝ → ℝ} {ω : Fin 3 → ℝ}
    (hg : ∀ j : Fin 3, 0 < g j (ω j)) (k : Fin 3) : mappedWeights g ω k < 1 := by
  have hsum_pos : ∑ j : Fin 3, g j (ω j) ≠ 0 :=
    (Finset.sum_pos (fun j _ ↦ hg j) Finset.univ_nonempty).ne'
  have hsum := sum_mappedWeights_eq_one hsum_pos
  have hpos := fun j ↦ mappedWeights_pos hg j
  rw [Fin.sum_univ_three] at hsum
  have h0 := hpos 0; have h1 := hpos 1; have h2 := hpos 2
  rcases k with ⟨_ | _ | _ | _, hk⟩
  · change mappedWeights g ω 0 < 1; linarith
  · change mappedWeights g ω 1 < 1; linarith
  · change mappedWeights g ω 2 < 1; linarith
  · omega

/-- If every `g j` fixes the ideal weight `d j` and `∑ j, d j = 1`, then `mappedWeights g d = d`. -/
theorem mappedWeights_eq_linear_of_fix {g : Fin 3 → ℝ → ℝ} {d : Fin 3 → ℝ}
    (hfix : ∀ j : Fin 3, g j (d j) = d j) (hd : ∑ j : Fin 3, d j = 1) (k : Fin 3) :
    mappedWeights g d k = d k := by
  simp only [mappedWeights_def, hfix, hd, div_one]

/-- **Mapped Weight Convergence**: if `ω h k - d k = O(h^p)` (`1 ≤ p`) and
`g k w - d k = O((w - d k)^r)` (`1 ≤ r`) as `w → d k`, then
`mappedWeights g (ω h) k - d k = O(h^(p*r))` and `mappedWeights g (ω h)` sums to `1` eventually
along `𝓝[≠] 0`. -/
theorem mappedWeights_sub_linear_isBigO {g : Fin 3 → ℝ → ℝ} {d : Fin 3 → ℝ}
    (hd_sum : ∑ k : Fin 3, d k = 1) {ω : ℝ → Fin 3 → ℝ} {p r : ℕ}
    (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hω : ∀ k : Fin 3, (fun h : ℝ ↦ ω h k - d k) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ p))
    (hg : ∀ k : Fin 3, (fun w : ℝ ↦ g k w - d k) =O[𝓝 (d k)] (fun w : ℝ ↦ (w - d k) ^ r)) :
    (∀ᶠ h in 𝓝[≠] 0, ∑ k : Fin 3, mappedWeights g (ω h) k = 1) ∧
      ∀ k : Fin 3, (fun h : ℝ ↦ mappedWeights g (ω h) k - d k) =O[𝓝[≠] 0]
        (fun h : ℝ ↦ h ^ (p * r)) := by
  have hpr : 1 ≤ p * r := Nat.mul_pos hp hr
  have hp_pow : Tendsto (fun h : ℝ ↦ h ^ p) (𝓝[≠] 0) (𝓝 0) := by
    have hcont : Tendsto (fun h : ℝ ↦ h ^ p) (𝓝 0) (𝓝 ((0 : ℝ) ^ p)) :=
      (continuous_pow p).tendsto 0
    rw [zero_pow (by omega)] at hcont
    exact hcont.mono_left nhdsWithin_le_nhds
  have hpr_pow : Tendsto (fun h : ℝ ↦ h ^ (p * r)) (𝓝[≠] 0) (𝓝 0) := by
    have hcont : Tendsto (fun h : ℝ ↦ h ^ (p * r)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (p * r))) :=
      (continuous_pow (p * r)).tendsto 0
    rw [zero_pow (by omega)] at hcont
    exact hcont.mono_left nhdsWithin_le_nhds
  have hω_tend : ∀ k : Fin 3, Tendsto (fun h : ℝ ↦ ω h k) (𝓝[≠] 0) (𝓝 (d k)) := fun k ↦ by
    have hdiff : Tendsto (fun h : ℝ ↦ ω h k - d k) (𝓝[≠] 0) (𝓝 0) :=
      (hω k).trans_tendsto hp_pow
    simpa using hdiff.add_const (d k)
  have hg_bigO : ∀ k : Fin 3,
      (fun h : ℝ ↦ g k (ω h k) - d k) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ (p * r)) := fun k ↦ by
    have hcomp := (hg k).comp_tendsto (hω_tend k)
    have hpow : (fun h : ℝ ↦ (ω h k - d k) ^ r) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ (p * r)) := by
      simpa [pow_mul] using (hω k).pow r
    exact hcomp.trans hpow
  have hsum_tend : Tendsto (fun h : ℝ ↦ ∑ j : Fin 3, g j (ω h j)) (𝓝[≠] 0) (𝓝 1) := by
    have hg_tend : ∀ j : Fin 3, Tendsto (fun h : ℝ ↦ g j (ω h j)) (𝓝[≠] 0) (𝓝 (d j)) :=
      fun j ↦ by
        have h0 : Tendsto (fun h : ℝ ↦ g j (ω h j) - d j) (𝓝[≠] 0) (𝓝 0) :=
          (hg_bigO j).trans_tendsto hpr_pow
        simpa using h0.add_const (d j)
    have hsum_add : Tendsto
        (fun h : ℝ ↦ g 0 (ω h 0) + g 1 (ω h 1) + g 2 (ω h 2)) (𝓝[≠] 0)
        (𝓝 (d 0 + d 1 + d 2)) := ((hg_tend 0).add (hg_tend 1)).add (hg_tend 2)
    have hd_three : d 0 + d 1 + d 2 = 1 := by simpa [Fin.sum_univ_three] using hd_sum
    have hsum_add' : Tendsto
        (fun h : ℝ ↦ g 0 (ω h 0) + g 1 (ω h 1) + g 2 (ω h 2)) (𝓝[≠] 0) (𝓝 1) :=
      hd_three ▸ hsum_add
    simpa [Fin.sum_univ_three] using hsum_add'
  have hsum_half : ∀ᶠ h in 𝓝[≠] 0, (1 / 2 : ℝ) < ∑ j : Fin 3, g j (ω h j) :=
    hsum_tend (Ioi_mem_nhds (by norm_num))
  refine ⟨hsum_half.mono fun h hh ↦ sum_mappedWeights_eq_one (by linarith), fun k ↦ ?_⟩
  have hnum : (fun h : ℝ ↦ (g k (ω h k) - d k) -
      d k * ∑ j : Fin 3, (g j (ω h j) - d j)) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ (p * r)) :=
    (hg_bigO k).sub ((((hg_bigO 0).add (hg_bigO 1)).add (hg_bigO 2)).congr_left
      (fun h ↦ (Fin.sum_univ_three (fun j ↦ g j (ω h j) - d j)).symm) |>.const_mul_left (d k))
  rw [Asymptotics.isBigO_iff] at hnum ⊢
  obtain ⟨C, hC⟩ := hnum
  refine ⟨2 * C, ?_⟩
  filter_upwards [hC, hsum_half] with h hnh hsh
  have hs_ne : ∑ j : Fin 3, g j (ω h j) ≠ 0 := by linarith
  have hdiff_eq : mappedWeights g (ω h) k - d k =
      ((g k (ω h k) - d k) - d k * ∑ j : Fin 3, (g j (ω h j) - d j)) /
        ∑ j : Fin 3, g j (ω h j) := by
    rw [mappedWeights_def, Finset.sum_sub_distrib, hd_sum]
    field_simp [hs_ne]; ring
  rw [hdiff_eq]
  simp only [Real.norm_eq_abs, abs_div] at hnh ⊢
  rw [abs_of_pos (show (0 : ℝ) < ∑ j : Fin 3, g j (ω h j) by linarith)]
  calc |g k (ω h k) - d k - d k * ∑ j : Fin 3, (g j (ω h j) - d j)| /
        ∑ j : Fin 3, g j (ω h j)
      ≤ |g k (ω h k) - d k - d k * ∑ j : Fin 3, (g j (ω h j) - d j)| / (1 / 2) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by linarith)
    _ = 2 * |g k (ω h k) - d k - d k * ∑ j : Fin 3, (g j (ω h j) - d j)| := by ring
    _ ≤ 2 * (C * |h ^ (p * r)|) := mul_le_mul_of_nonneg_left hnh (by norm_num)
    _ = 2 * C * |h ^ (p * r)| := by ring

/-- **Fifth-Order Accuracy of Mapped WENO5**: if `f` is `C^6` at `x`, raw weights satisfy
`ω - d = O(h^p)` (`1 ≤ p`), and mapping functions satisfy `g k w - d k = O((w - d k)^r)`
(`1 ≤ r`, `3 ≤ p * r`), then the mapped WENO5 flux difference is `O(h^5)` accurate. -/
theorem mappedWeno5_fifth_order {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x)
    {ωPos ωNeg : ℝ → Fin 3 → ℝ} {gPos gNeg : Fin 3 → ℝ → ℝ} {p r : ℕ}
    (hp : 1 ≤ p) (hr : 1 ≤ r) (hpr : 3 ≤ p * r)
    (hωPos : ∀ k : Fin 3,
      (fun h : ℝ ↦ ωPos h k - NumericalAnalysis.weno5LinearWeight k) =O[𝓝[≠] 0]
        (fun h : ℝ ↦ h ^ p))
    (hωNeg : ∀ k : Fin 3,
      (fun h : ℝ ↦ ωNeg h k - NumericalAnalysis.weno5LinearWeight k) =O[𝓝[≠] 0]
        (fun h : ℝ ↦ h ^ p))
    (hgPos : ∀ k : Fin 3,
      (fun w : ℝ ↦ gPos k w - NumericalAnalysis.weno5LinearWeight k) =O[𝓝
        (NumericalAnalysis.weno5LinearWeight k)] (fun w : ℝ ↦
        (w - NumericalAnalysis.weno5LinearWeight k) ^ r))
    (hgNeg : ∀ k : Fin 3,
      (fun w : ℝ ↦ gNeg k w - NumericalAnalysis.weno5LinearWeight k) =O[𝓝
        (NumericalAnalysis.weno5LinearWeight k)] (fun w : ℝ ↦
        (w - NumericalAnalysis.weno5LinearWeight k) ^ r)) :
    (fun h : ℝ ↦
        (NumericalAnalysis.weno5Recon (mappedWeights gPos (ωPos h))
            (NumericalAnalysis.weno5Stencil f x h) -
          NumericalAnalysis.weno5Recon (mappedWeights gNeg (ωNeg h))
            (NumericalAnalysis.weno5Stencil f (x - h) h)) / h - deriv f x)
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) := by
  have hp_pos := mappedWeights_sub_linear_isBigO NumericalAnalysis.sum_weno5LinearWeight_eq_one
    hp hr hωPos hgPos
  have hp_neg := mappedWeights_sub_linear_isBigO NumericalAnalysis.sum_weno5LinearWeight_eq_one
    hp hr hωNeg hgNeg
  have hpow_le : (fun h : ℝ ↦ h ^ (p * r)) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 3) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨1, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self zero_lt_one))] with h hh
    have hlt : |h| < 1 := by simpa [Real.dist_eq] using hh
    simp only [Real.norm_eq_abs, one_mul, abs_pow]
    exact pow_le_pow_of_le_one (abs_nonneg h) hlt.le hpr
  exact NumericalAnalysis.weno5_sufficient_cond_cube hf hp_pos.1 hp_neg.1
    (fun k ↦ (hp_pos.2 k).trans hpow_le) (fun k ↦ (hp_neg.2 k).trans hpow_le)

/-- First-order critical-point specialization (`p = 1`, `r = n + 1`, `2 ≤ n`): if raw weights
converge at `O(h)` near a critical point and mappings satisfy `g k w - d k = O((w - d k)^(n+1))`,
then mapped WENO5 recovers fifth-order accuracy. -/
theorem mappedWeno5_fifth_order_of_order_one {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 6 f x)
    {ωPos ωNeg : ℝ → Fin 3 → ℝ} {gPos gNeg : Fin 3 → ℝ → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hωPos : ∀ k : Fin 3,
      (fun h : ℝ ↦ ωPos h k - NumericalAnalysis.weno5LinearWeight k) =O[𝓝[≠] 0] (fun h : ℝ ↦ h))
    (hωNeg : ∀ k : Fin 3,
      (fun h : ℝ ↦ ωNeg h k - NumericalAnalysis.weno5LinearWeight k) =O[𝓝[≠] 0] (fun h : ℝ ↦ h))
    (hgPos : ∀ k : Fin 3,
      (fun w : ℝ ↦ gPos k w - NumericalAnalysis.weno5LinearWeight k) =O[𝓝
        (NumericalAnalysis.weno5LinearWeight k)] (fun w : ℝ ↦
        (w - NumericalAnalysis.weno5LinearWeight k) ^ (n + 1)))
    (hgNeg : ∀ k : Fin 3,
      (fun w : ℝ ↦ gNeg k w - NumericalAnalysis.weno5LinearWeight k) =O[𝓝
        (NumericalAnalysis.weno5LinearWeight k)] (fun w : ℝ ↦
        (w - NumericalAnalysis.weno5LinearWeight k) ^ (n + 1))) :
    (fun h : ℝ ↦
        (NumericalAnalysis.weno5Recon (mappedWeights gPos (ωPos h))
            (NumericalAnalysis.weno5Stencil f x h) -
          NumericalAnalysis.weno5Recon (mappedWeights gNeg (ωNeg h))
            (NumericalAnalysis.weno5Stencil f (x - h) h)) / h - deriv f x)
      =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) :=
  mappedWeno5_fifth_order hf (p := 1) (r := n + 1) le_rfl (by omega) (by omega)
    (fun k ↦ by simpa using hωPos k) (fun k ↦ by simpa using hωNeg k) hgPos hgNeg

end MappedWeights

/-! ### 2. Rational Mapping Calculus, Monotonicity, Asymptotics, and Higher Derivatives -/

section RationalMapping

/-- General rational weight mapping `g(ω) = d + (ω - d) ^ (n + 1) / D ω`. -/
noncomputable def rationalMapping (d : ℝ) (n : ℕ) (D : ℝ → ℝ) (ω : ℝ) : ℝ :=
  d + (ω - d) ^ (n + 1) / D ω

theorem rationalMapping_def (d : ℝ) (n : ℕ) (D : ℝ → ℝ) (ω : ℝ) :
    rationalMapping d n D ω = d + (ω - d) ^ (n + 1) / D ω := by rfl

@[simp] theorem rationalMapping_at_target (d : ℝ) (n : ℕ) (D : ℝ → ℝ) :
    rationalMapping d n D d = d := by
  simp [rationalMapping_def]

/-- Quotient-rule derivative for `rationalMapping`: when `HasDerivAt D D' ω` and `D ω ≠ 0`,
`g'(ω) = (ω - d)^n * ((n + 1) * D ω - D' * (ω - d)) / (D ω)^2`. -/
theorem hasDerivAt_rationalMapping {d : ℝ} {n : ℕ} {D : ℝ → ℝ} {D' ω : ℝ}
    (hD : HasDerivAt D D' ω) (hD0 : D ω ≠ 0) :
    HasDerivAt (rationalMapping d n D)
      ((ω - d) ^ n * (((n + 1 : ℝ) * D ω - D' * (ω - d))) / (D ω) ^ 2) ω := by
  have hnum : HasDerivAt (fun t : ℝ ↦ (t - d) ^ (n + 1))
      (((n + 1 : ℕ) : ℝ) * (ω - d) ^ n) ω := by
    have hsub : HasDerivAt (fun t : ℝ ↦ t - d) 1 ω := (hasDerivAt_id ω).sub_const d
    simpa [mul_one] using hsub.fun_pow (n + 1)
  have hquot := (hnum.fun_div hD hD0).const_add d
  have hfn : (fun t : ℝ ↦ d + (t - d) ^ (n + 1) / D t) = rationalMapping d n D := by
    ext t; exact (rationalMapping_def d n D t).symm
  rw [hfn] at hquot
  convert hquot using 1
  push_cast
  field_simp [hD0]
  ring

/-- Continuity of `rationalMapping d n D` on a set `s` where `D` is continuous and nonzero. -/
theorem rationalMapping_continuousOn {d : ℝ} {n : ℕ} {D : ℝ → ℝ} {s : Set ℝ}
    (hDc : ContinuousOn D s) (hD0 : ∀ ω ∈ s, D ω ≠ 0) :
    ContinuousOn (rationalMapping d n D) s := by
  have hfn : rationalMapping d n D = fun ω : ℝ ↦ d + (ω - d) ^ (n + 1) / D ω := by
    ext ω; exact rationalMapping_def d n D ω
  rw [hfn]
  refine continuousOn_const.add (ContinuousOn.div ?_ hDc hD0)
  exact (continuousOn_id.sub continuousOn_const).pow (n + 1)

/-- Monotonicity of `rationalMapping d n D` on `[a, b]` when `D` is continuous and positive on
`[a, b]` and `(ω - d)^n * ((n + 1) * D ω - D' * (ω - d)) ≥ 0` on `(a, b)`. -/
theorem rationalMapping_monotoneOn {d a b : ℝ} {n : ℕ} {D : ℝ → ℝ}
    (hDc : ContinuousOn D (Icc a b)) (hDpos : ∀ ω ∈ Icc a b, 0 < D ω)
    (hderiv : ∀ ω ∈ Ioo a b, ∃ D' : ℝ, HasDerivAt D D' ω ∧
      0 ≤ (ω - d) ^ n * (((n + 1 : ℝ) * D ω - D' * (ω - d)))) :
    MonotoneOn (rationalMapping d n D) (Icc a b) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (rationalMapping_continuousOn hDc fun ω hω ↦ (hDpos ω hω).ne') ?_ ?_
  · rw [interior_Icc]
    intro ω hω
    obtain ⟨D', hD', _⟩ := hderiv ω hω
    exact (hasDerivAt_rationalMapping hD' (hDpos ω (Ioo_subset_Icc_self hω)).ne').differentiableAt
      |>.differentiableWithinAt
  · rw [interior_Icc]
    intro ω hω
    obtain ⟨D', hD', hnn⟩ := hderiv ω hω
    have hD0 : D ω ≠ 0 := (hDpos ω (Ioo_subset_Icc_self hω)).ne'
    rw [(hasDerivAt_rationalMapping hD' hD0).deriv]
    exact div_nonneg hnn (sq_nonneg _)

/-- Strict monotonicity of `rationalMapping d n D` on `[a, b]` when `D` is continuous and positive
on `[a, b]`, `(ω - d)^n * ((n + 1) * D ω - D' * (ω - d)) > 0` on `(a, b) \ {d}`. -/
theorem rationalMapping_strictMonoOn {d a b : ℝ} {n : ℕ} {D : ℝ → ℝ}
    (hDc : ContinuousOn D (Icc a b)) (hDpos : ∀ ω ∈ Icc a b, 0 < D ω)
    (hderiv : ∀ ω ∈ Ioo a b, ω ≠ d → ∃ D' : ℝ, HasDerivAt D D' ω ∧
      0 < (ω - d) ^ n * (((n + 1 : ℝ) * D ω - D' * (ω - d)))) :
    StrictMonoOn (rationalMapping d n D) (Icc a b) := by
  have hcont : ContinuousOn (rationalMapping d n D) (Icc a b) :=
    rationalMapping_continuousOn hDc fun ω hω ↦ (hDpos ω hω).ne'
  have hpos_on : ∀ u v : ℝ, u ∈ Icc a b → v ∈ Icc a b → u < v → d ∉ Ioo u v →
      rationalMapping d n D u < rationalMapping d n D v := by
    intro u v hu hv huv hd_not
    refine strictMonoOn_of_deriv_pos (convex_Icc u v)
      (hcont.mono (Icc_subset_Icc hu.1 hv.2)) ?_ (left_mem_Icc.mpr huv.le)
      (right_mem_Icc.mpr huv.le) huv
    rw [interior_Icc]
    intro ω hω
    have hω_ab : ω ∈ Ioo a b := ⟨lt_of_le_of_lt hu.1 hω.1, lt_of_lt_of_le hω.2 hv.2⟩
    have hω_ne : ω ≠ d := fun h ↦ hd_not (h ▸ hω)
    obtain ⟨D', hD', hpos⟩ := hderiv ω hω_ab hω_ne
    have hD0 : D ω ≠ 0 := (hDpos ω (Ioo_subset_Icc_self hω_ab)).ne'
    rw [(hasDerivAt_rationalMapping hD' hD0).deriv]
    exact div_pos hpos (sq_pos_of_ne_zero hD0)
  intro u hu v hv huv
  by_cases hd : d ∈ Ioo u v
  · have hd_ab : d ∈ Icc a b := ⟨le_trans hu.1 hd.1.le, le_trans hd.2.le hv.2⟩
    have h1 := hpos_on u d hu hd_ab hd.1 (fun h ↦ lt_irrefl d h.2)
    have h2 := hpos_on d v hd_ab hv hd.2 (fun h ↦ lt_irrefl d h.1)
    exact lt_trans h1 h2
  · exact hpos_on u v hu hv huv hd

/-- Local `O((ω - d)^(n + 1))` bound for `rationalMapping` from a neighborhood lower bound
`m ≤ |D ω|` (covering both continuous and piecewise denominators). -/
theorem rationalMapping_sub_isBigO_of_lower_bound {d : ℝ} {n : ℕ} {D : ℝ → ℝ}
    (hlow : ∃ δ > 0, ∃ m > 0, ∀ ω : ℝ, |ω - d| < δ → m ≤ |D ω|) :
    (fun ω : ℝ ↦ rationalMapping d n D ω - d) =O[𝓝 d] (fun ω : ℝ ↦ (ω - d) ^ (n + 1)) := by
  obtain ⟨δ, hδ, m, hm, hbd⟩ := hlow
  rw [Asymptotics.isBigO_iff]
  refine ⟨1 / m, ?_⟩
  filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)] with ω hω
  have hω' : |ω - d| < δ := by simpa [Real.dist_eq] using hω
  have hmω : m ≤ |D ω| := hbd ω hω'
  rw [rationalMapping_def, add_sub_cancel_left, Real.norm_eq_abs, abs_div, Real.norm_eq_abs]
  calc |((ω - d) ^ (n + 1))| / |D ω|
      ≤ |((ω - d) ^ (n + 1))| / m :=
        div_le_div_of_nonneg_left (abs_nonneg _) hm hmω
    _ = (1 / m) * |((ω - d) ^ (n + 1))| := by ring

/-- Local `O((ω - d)^(n + 1))` bound for `rationalMapping` when `D` is continuous and nonzero at
`d`. -/
theorem rationalMapping_sub_isBigO {d : ℝ} {n : ℕ} {D : ℝ → ℝ}
    (hDc : ContinuousAt D d) (hD0 : D d ≠ 0) :
    (fun ω : ℝ ↦ rationalMapping d n D ω - d) =O[𝓝 d] (fun ω : ℝ ↦ (ω - d) ^ (n + 1)) := by
  have hm : 0 < |D d| / 2 := half_pos (abs_pos.mpr hD0)
  have hev : ∀ᶠ ω in 𝓝 d, |D d| / 2 ≤ |D ω| := by
    have hcont : ContinuousAt (fun ω ↦ |D ω|) d := hDc.abs
    exact hcont.eventually (le_mem_nhds (by linarith [abs_pos.mpr hD0]))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  exact rationalMapping_sub_isBigO_of_lower_bound ⟨δ, hδ, |D d| / 2, hm, fun ω hω ↦
    hball (by simpa [Real.dist_eq] using hω)⟩

private theorem iteratedDeriv_sub_pow (d : ℝ) (i m : ℕ) :
    iteratedDeriv i (fun ω : ℝ ↦ (ω - d) ^ m) =
      fun ω : ℝ ↦ (m.descFactorial i : ℝ) * (ω - d) ^ (m - i) := by
  induction i generalizing m with
  | zero =>
    ext ω; simp
  | succ i ih =>
    ext ω
    rw [iteratedDeriv_succ']
    have hd : deriv (fun t : ℝ ↦ (t - d) ^ m) =
        fun t : ℝ ↦ (m : ℝ) * (t - d) ^ (m - 1) := by
      ext t
      rcases m with _ | m
      · simp
      · have hsub : HasDerivAt (fun s : ℝ ↦ s - d) 1 t := (hasDerivAt_id t).sub_const d
        have hp := hsub.fun_pow (m + 1)
        simp only [Nat.cast_add, Nat.cast_one, mul_one, Nat.add_sub_cancel] at hp ⊢
        exact hp.deriv
    rcases m with _ | m
    · simp
    · have hih := congrFun (ih m) ω
      rw [hd, iteratedDeriv_const_mul_field]
      simp only [Nat.add_sub_cancel] at hih ⊢
      rw [hih, Nat.succ_descFactorial_succ]
      push_cast
      ring

private theorem iteratedDeriv_sub_pow_eq_zero {d : ℝ} {i m : ℕ} (him : i < m) :
    iteratedDeriv i (fun ω : ℝ ↦ (ω - d) ^ m) d = 0 := by
  rw [congrFun (iteratedDeriv_sub_pow d i m) d, sub_self, zero_pow (by omega), mul_zero]

/-- Higher derivatives at `d` vanish for `rationalMapping d n D`: if `D` is `C^n` at `d` and
`D d ≠ 0`, then `iteratedDeriv j (rationalMapping d n D) d = 0` for all `1 ≤ j ≤ n`. -/
theorem iteratedDeriv_rationalMapping_eq_zero {d : ℝ} {n j : ℕ} {D : ℝ → ℝ}
    (hDc : ContDiffAt ℝ n D d) (hD0 : D d ≠ 0) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    iteratedDeriv j (rationalMapping d n D) d = 0 := by
  have hfn : rationalMapping d n D =
      fun ω ↦ d + (ω - d) ^ (n + 1) * (D ω)⁻¹ := by
    ext ω; rw [rationalMapping_def, div_eq_mul_inv]
  rw [hfn, iteratedDeriv_const_add (by omega)]
  have hpow_cd : ContDiffAt ℝ j (fun ω : ℝ ↦ (ω - d) ^ (n + 1)) d :=
    ((contDiffAt_id.sub contDiffAt_const).pow (n + 1))
  have hinv_cd : ContDiffAt ℝ j (fun ω : ℝ ↦ (D ω)⁻¹) d :=
    (hDc.of_le (by exact_mod_cast hjn)).inv hD0
  rw [show (fun ω : ℝ ↦ (ω - d) ^ (n + 1) * (D ω)⁻¹) =
      (fun ω : ℝ ↦ (ω - d) ^ (n + 1)) * (fun ω : ℝ ↦ (D ω)⁻¹) from rfl]
  rw [iteratedDeriv_mul hpow_cd hinv_cd]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [iteratedDeriv_sub_pow_eq_zero (by omega), mul_zero, zero_mul]

end RationalMapping

end Papers.arxiv_2209_13087
