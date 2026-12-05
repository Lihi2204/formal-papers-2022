module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinying Li, Yun Shang, "Improvement of
   quantum walk-based search algorithms in single marked vertex graphs", arXiv:2209.04162,
   https://arxiv.org/abs/2209.04162. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04162.HittingTime

import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parameter Schedule Optimization, Overlap Identities, and Monotonicity

This module formalizes the analytical core of Section 3.1 of Li & Shang (arXiv:2209.04162):

- **Schedule optimization** (`eq:theta`, `main.tex:350–379`): maximizing
  `G(X, r) = ∏_{i=0}^r cos(ϑ_i)` over nonnegative `ϑ_i` summing to `θ_tot ∈ (0, π/2]` via
  concavity of `log ∘ cos` on `[0, π/2)`.
- **Overlap reduction** (`eq:9`, `eq:ab`, `main.tex:380–400`): exact identity
  `β_k^i = (sin(θ_i - θ_{i-1}) / sin θ_i) α_{k,0}^i` and `‖β_k^i‖ ≤ ‖α_{k,0}^i‖`.
- **Repaired and small-`π_g` interpolation schedules** (`main.tex:379, 619`), together with
  compiling Case-1 counterexamples showing that `s_1 < 0` in the paper's uniform-from-`0`
  schedule whenever `π_g > sin²(π / (2(r+1)))` and that `√((1 - s)/s) > 1` for `s < 1/2`
  (`main.tex:324`).
- **No-soufflé monotonicity and convergence** (`main.tex:466–481`): `f(r) = cos^r(π/(2r))` is
  strictly increasing for `r ≥ 2` and converges to `1` as `r → ∞`.
- **Sharp `4/5` threshold** (`main.tex:481`): compiling counterexample `(cos(π/22)^11)^2 < 4/5`
  for `r = 10` and sharp bound `(cos(π/(2(r+1)))^(r+1))^2 > 4/5` for all `r ≥ 11`.
-/

namespace Papers.arxiv_2209_04162

open Cslib.Probability Cslib.Quantum Filter Topology

public section

/-! ## Elementary cosine Taylor bounds -/

/-- Fourth-order upper Taylor bound `cos x ≤ 1 - x^2 / 2 + x^4 / 24` for `0 ≤ x`. -/
private theorem cos_le_one_sub_sq_div_two_add_pow_four {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h1 : ∀ y : ℝ, 0 ≤ y → Real.sin y ≤ y := fun y hy ↦ Real.sin_le hy
  have h2 : ∀ y : ℝ, 0 ≤ y → 0 ≤ y ^ 2 / 2 - (1 - Real.cos y) := by
    intro y hy
    have hmono : MonotoneOn (fun t ↦ t ^ 2 / 2 - (1 - Real.cos t)) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · fun_prop
      · fun_prop
      · intro t ht
        rw [interior_Ici] at ht
        have hd : HasDerivAt (fun u ↦ u ^ 2 / 2 - (1 - Real.cos u)) (t - Real.sin t) t := by
          have h1' : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := by
            convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
          have h2' : HasDerivAt (fun u : ℝ ↦ 1 - Real.cos u) (Real.sin t) t := by
            convert (hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t) using 1; ring
          exact h1'.sub h2'
        rw [hd.deriv]
        linarith [h1 t ht.le]
    have h0 := hmono (le_rfl : (0 : ℝ) ≤ 0) hy hy
    simpa using h0
  have h3 : ∀ y : ℝ, 0 ≤ y → 0 ≤ y ^ 3 / 6 - (y - Real.sin y) := by
    intro y hy
    have hmono : MonotoneOn (fun t ↦ t ^ 3 / 6 - (t - Real.sin t)) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · fun_prop
      · fun_prop
      · intro t ht
        rw [interior_Ici] at ht
        have hd : HasDerivAt (fun u ↦ u ^ 3 / 6 - (u - Real.sin u))
            (t ^ 2 / 2 - (1 - Real.cos t)) t := by
          have h1' : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 6) (t ^ 2 / 2) t := by
            convert (hasDerivAt_pow 3 t).div_const 6 using 1; ring
          have h2' : HasDerivAt (fun u : ℝ ↦ u - Real.sin u) (1 - Real.cos t) t :=
            (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
          exact h1'.sub h2'
        rw [hd.deriv]
        exact h2 t ht.le
    have h0 := hmono (le_rfl : (0 : ℝ) ≤ 0) hy hy
    simpa using h0
  have h4 : 0 ≤ x ^ 4 / 24 - (x ^ 2 / 2 - (1 - Real.cos x)) := by
    have hmono : MonotoneOn (fun t ↦ t ^ 4 / 24 - (t ^ 2 / 2 - (1 - Real.cos t))) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · fun_prop
      · fun_prop
      · intro t ht
        rw [interior_Ici] at ht
        have hd : HasDerivAt (fun u ↦ u ^ 4 / 24 - (u ^ 2 / 2 - (1 - Real.cos u)))
            (t ^ 3 / 6 - (t - Real.sin t)) t := by
          have h1' : HasDerivAt (fun u : ℝ ↦ u ^ 4 / 24) (t ^ 3 / 6) t := by
            convert (hasDerivAt_pow 4 t).div_const 24 using 1; ring
          have h2' : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2 - (1 - Real.cos u)) (t - Real.sin t) t := by
            have ha : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := by
              convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
            have hb : HasDerivAt (fun u : ℝ ↦ 1 - Real.cos u) (Real.sin t) t := by
              convert (hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t) using 1; ring
            exact ha.sub hb
          exact h1'.sub h2'
        rw [hd.deriv]
        exact h3 t ht.le
    have h0 := hmono (le_rfl : (0 : ℝ) ≤ 0) hx hx
    simpa using h0
  linarith

/-! ## Schedule optimization (`eq:theta`, `main.tex:350–379`) -/

/-- `log ∘ cos` is concave on `[0, π / 2)`. -/
theorem concaveOn_log_cos :
    ConcaveOn ℝ (Set.Ico 0 (Real.pi / 2)) (fun x ↦ Real.log (Real.cos x)) := by
  have hcos_pos : ∀ x ∈ Set.Ico 0 (Real.pi / 2), 0 < Real.cos x := fun x hx ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  have hderiv : ∀ x ∈ Set.Ioo 0 (Real.pi / 2),
      HasDerivAt (fun u ↦ Real.log (Real.cos u)) (-Real.tan x) x := by
    intro x hx
    have hcp : Real.cos x ≠ 0 := (hcos_pos x ⟨hx.1.le, hx.2⟩).ne'
    have h := (Real.hasDerivAt_cos x).log hcp
    convert h using 1
    rw [Real.tan_eq_sin_div_cos, neg_div]
  refine AntitoneOn.concaveOn_of_deriv (convex_Ico 0 (Real.pi / 2)) ?_ ?_ ?_
  · intro x hx
    exact (Real.continuous_cos.continuousAt.log (hcos_pos x hx).ne').continuousWithinAt
  · rw [interior_Ico]
    intro x hx
    exact (hderiv x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ico]
    intro x hx y hy hxy
    rw [(hderiv x hx).deriv, (hderiv y hy).deriv]
    have hx' : x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
    have hy' : y ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩
    exact neg_le_neg (Real.strictMonoOn_tan.monotoneOn hx' hy' hxy)

/-- **Schedule Optimization (`eq:theta`, `main.tex:350–379`)**:
For any `r : ℕ` and nonnegative angle increments `ϑ : Fin (r + 1) → ℝ` with total sum
`∑ i, ϑ i = θ_tot ∈ (0, π / 2]`, the product `∏ i, cos (ϑ i)` is maximized when all increments
are equal to `θ_tot / (r + 1)`. -/
theorem cos_prod_le_cos_avg {r : ℕ} {ϑ : Fin (r + 1) → ℝ} {θ_tot : ℝ}
    (hnn : ∀ i, 0 ≤ ϑ i) (hsum : ∑ i : Fin (r + 1), ϑ i = θ_tot)
    (hθ0 : 0 < θ_tot) (hθpi : θ_tot ≤ Real.pi / 2) :
    ∏ i : Fin (r + 1), Real.cos (ϑ i) ≤ Real.cos (θ_tot / (r + 1 : ℕ)) ^ (r + 1) := by
  have hrpos : (0 : ℝ) < (r + 1 : ℕ) := by positivity
  have havg_nonneg : 0 ≤ θ_tot / (r + 1 : ℕ) := div_nonneg hθ0.le hrpos.le
  have havg_le_pi : θ_tot / (r + 1 : ℕ) ≤ Real.pi / 2 := by
    have h1 : (1 : ℝ) ≤ (r + 1 : ℕ) := by exact_mod_cast Nat.succ_pos r
    calc θ_tot / (r + 1 : ℕ) ≤ θ_tot / 1 := div_le_div_of_nonneg_left hθ0.le one_pos h1
      _ = θ_tot := div_one _
      _ ≤ Real.pi / 2 := hθpi
  have havg_cos_nn : 0 ≤ Real.cos (θ_tot / (r + 1 : ℕ)) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], havg_le_pi⟩
  by_cases hlt : ∀ i : Fin (r + 1), ϑ i < Real.pi / 2
  · have hcos_pos : ∀ i : Fin (r + 1), 0 < Real.cos (ϑ i) := fun i ↦
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hnn i, Real.pi_pos], hlt i⟩
    have havg_lt_pi : θ_tot / (r + 1 : ℕ) < Real.pi / 2 := by
      have hsum_lt : ∑ i : Fin (r + 1), ϑ i < ∑ _i : Fin (r + 1), (Real.pi / 2) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ ↦ hlt i)
      rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
      exact (div_lt_iff₀ hrpos).mpr (by linarith)
    have havg_cos_pos : 0 < Real.cos (θ_tot / (r + 1 : ℕ)) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], havg_lt_pi⟩
    let w : Fin (r + 1) → ℝ := fun _ ↦ ((r + 1 : ℕ) : ℝ)⁻¹
    have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin (r + 1))), 0 ≤ w i := fun _ _ ↦ by
      dsimp [w]; positivity
    have hw_sum : ∑ i : Fin (r + 1), w i = 1 := by
      simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ hrpos.ne'
    have hmem : ∀ i ∈ (Finset.univ : Finset (Fin (r + 1))), ϑ i ∈ Set.Ico 0 (Real.pi / 2) :=
      fun i _ ↦ ⟨hnn i, hlt i⟩
    have hjensen := concaveOn_log_cos.le_map_sum hw_nn hw_sum hmem
    simp only [w, smul_eq_mul, ← Finset.mul_sum] at hjensen
    rw [hsum, inv_mul_eq_div, inv_mul_eq_div] at hjensen
    have hlog_le : ∑ i : Fin (r + 1), Real.log (Real.cos (ϑ i)) ≤
        ((r + 1 : ℕ) : ℝ) * Real.log (Real.cos (θ_tot / (r + 1 : ℕ))) := by
      have h := (div_le_iff₀ hrpos).mp hjensen
      linarith
    have hexp := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_sum] at hexp
    have hlhs : ∏ i : Fin (r + 1), Real.exp (Real.log (Real.cos (ϑ i))) =
        ∏ i : Fin (r + 1), Real.cos (ϑ i) :=
      Finset.prod_congr rfl fun i _ ↦ Real.exp_log (hcos_pos i)
    have hrhs : Real.exp (((r + 1 : ℕ) : ℝ) * Real.log (Real.cos (θ_tot / (r + 1 : ℕ)))) =
        Real.cos (θ_tot / (r + 1 : ℕ)) ^ (r + 1) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log havg_cos_pos, Real.rpow_natCast]
    rwa [hlhs, hrhs] at hexp
  · push Not at hlt
    rcases hlt with ⟨i₀, hi₀⟩
    have hle_sum : ϑ i₀ ≤ θ_tot := by
      rw [← hsum]
      exact Finset.single_le_sum (fun i _ ↦ hnn i) (Finset.mem_univ i₀)
    have heq : ϑ i₀ = Real.pi / 2 := le_antisymm (hle_sum.trans hθpi) hi₀
    have hzero : ∏ i : Fin (r + 1), Real.cos (ϑ i) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      rw [heq, Real.cos_pi_div_two]
    rw [hzero]
    exact pow_nonneg havg_cos_nn _

/-- Specialization of `cos_prod_le_cos_avg` to `θ_tot = π / 2` (`eq:theta`, `main.tex:377`). -/
theorem cos_prod_le_cos_pi_div {r : ℕ} {ϑ : Fin (r + 1) → ℝ}
    (hnn : ∀ i, 0 ≤ ϑ i) (hsum : ∑ i : Fin (r + 1), ϑ i = Real.pi / 2) :
    ∏ i : Fin (r + 1), Real.cos (ϑ i) ≤ Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) := by
  have h := cos_prod_le_cos_avg hnn hsum (by positivity) le_rfl
  convert h using 3
  ring

/-! ## Repaired and small-`π_g` interpolation parameter schedules (`main.tex:379, 619`) -/

/-- **Repaired interpolation angle schedule**: uniformly interpolates from
`θ₀ = arcsin √π_g` (the angle of `|π⟩ = |v₀(0)⟩`) to `θ_{r+1} = π/2` (the angle of `|g⟩`):
`θ_i = θ₀ + i · (π/2 - θ₀) / (r + 1)`.
Unlike the paper's `i π / (2(r+1))` (`main.tex:379, 619`), every intermediate angle for
`1 ≤ i ≤ r` lies strictly in `(arcsin √π_g, π/2)`, giving valid parameters `s_i ∈ (0, 1)` for
EVERY `π_g ∈ (0, 1)`. -/
noncomputable def repairedAngle {V : Type*} (π : PMF V) (g : V) (r i : ℕ) : ℝ :=
  Real.arcsin (Real.sqrt (π g).toReal) +
    (i : ℝ) * (Real.pi / 2 - Real.arcsin (Real.sqrt (π g).toReal)) / (r + 1 : ℕ)

/-- Base angle `repairedAngle π g r 0 = arcsin √π_g`. -/
@[simp]
theorem repairedAngle_zero {V : Type*} (π : PMF V) (g : V) (r : ℕ) :
    repairedAngle π g r 0 = Real.arcsin (Real.sqrt (π g).toReal) := by
  simp [repairedAngle]

/-- Final angle `repairedAngle π g r (r + 1) = π / 2`. -/
@[simp]
theorem repairedAngle_last {V : Type*} (π : PMF V) (g : V) (r : ℕ) :
    repairedAngle π g r (r + 1) = Real.pi / 2 := by
  unfold repairedAngle
  have hr : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hr]
  ring

/-- Constant increment between consecutive repaired angles. -/
theorem repairedAngle_succ_sub {V : Type*} (π : PMF V) (g : V) (r i : ℕ) :
    repairedAngle π g r (i + 1) - repairedAngle π g r i =
      (Real.pi / 2 - Real.arcsin (Real.sqrt (π g).toReal)) / (r + 1 : ℕ) := by
  unfold repairedAngle
  push_cast
  ring

/-- For `π_g < 1`, `arcsin √π_g < π / 2`. -/
theorem arcsin_sqrt_lt_pi_div_two {V : Type*} {π : PMF V} {g : V}
    (hglt : (π g).toReal < 1) :
    Real.arcsin (Real.sqrt (π g).toReal) < Real.pi / 2 := by
  rw [← Real.arcsin_one]
  refine Real.arcsin_lt_arcsin (by linarith [Real.sqrt_nonneg (π g).toReal]) ?_ le_rfl
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt ENNReal.toReal_nonneg hglt

/-- For `0 < π_g`, `0 < arcsin √π_g`. -/
theorem arcsin_sqrt_pos {V : Type*} {π : PMF V} {g : V}
    (hgpos : 0 < (π g).toReal) :
    0 < Real.arcsin (Real.sqrt (π g).toReal) := by
  rw [← Real.arcsin_zero]
  exact Real.arcsin_lt_arcsin (by norm_num) (Real.sqrt_pos.mpr hgpos)
    (Real.sqrt_le_one.mpr (Cslib.Probability.PMF.toReal_apply_le_one π g))

/-- `repairedAngle π g r` is strictly increasing for `π_g < 1`. -/
theorem repairedAngle_strictMono {V : Type*} {π : PMF V} {g : V}
    (hglt : (π g).toReal < 1) (r : ℕ) :
    StrictMono (repairedAngle π g r) := by
  intro i j hij
  unfold repairedAngle
  have hdiff : 0 < Real.pi / 2 - Real.arcsin (Real.sqrt (π g).toReal) :=
    sub_pos.mpr (arcsin_sqrt_lt_pi_div_two hglt)
  have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  have hr : (0 : ℝ) < (r + 1 : ℕ) := by positivity
  have hmul : (i : ℝ) * (Real.pi / 2 - Real.arcsin (Real.sqrt (π g).toReal)) / (r + 1 : ℕ) <
      (j : ℝ) * (Real.pi / 2 - Real.arcsin (Real.sqrt (π g).toReal)) / (r + 1 : ℕ) :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hij' hdiff) hr
  linarith

/-- Each interior repaired angle `repairedAngle π g r (i + 1)` (`i : Fin r`) lies strictly in
`(arcsin √π_g, π / 2)`. -/
theorem repairedAngle_mem_Ioo {V : Type*} {π : PMF V} {g : V}
    (hglt : (π g).toReal < 1) (r : ℕ) (i : Fin r) :
    repairedAngle π g r (i.1 + 1) ∈
      Set.Ioo (Real.arcsin (Real.sqrt (π g).toReal)) (Real.pi / 2) := by
  constructor
  · rw [← repairedAngle_zero π g r]
    exact repairedAngle_strictMono hglt r (Nat.succ_pos i.1)
  · rw [← repairedAngle_last π g r]
    exact repairedAngle_strictMono hglt r (Nat.succ_lt_succ i.2)

/-- **Repaired interpolation parameter `s_i ∈ (0, 1)`** corresponding to `repairedAngle`
for `i : Fin r`. -/
noncomputable def repairedParam {V : Type*} (π : PMF V) (g : V)
    (hgpos : 0 < (π g).toReal) (hglt : (π g).toReal < 1) (r : ℕ) (i : Fin r) :
    Set.Icc (0 : ℝ) 1 :=
  ⟨interpParamOfAngle π g (repairedAngle π g r (i.1 + 1)),
    interpParamOfAngle_mem_Icc hgpos hglt
      (repairedAngle_mem_Ioo hglt r i).1.le (repairedAngle_mem_Ioo hglt r i).2.le⟩

/-- Every repaired interpolation parameter satisfies `s_i < 1`. -/
theorem repairedParam_lt_one {V : Type*} {π : PMF V} {g : V}
    (hgpos : 0 < (π g).toReal) (hglt : (π g).toReal < 1) (r : ℕ) (i : Fin r) :
    (repairedParam π g hgpos hglt r i).1 < 1 :=
  interpParamOfAngle_lt_one hgpos hglt (repairedAngle_mem_Ioo hglt r i).1.le
    (repairedAngle_mem_Ioo hglt r i).2

/-- `repairedParam` recovers `repairedAngle` under `interpAngle`. -/
theorem interpAngle_repairedParam {V : Type*} {π : PMF V} {g : V}
    (hgpos : 0 < (π g).toReal) (hglt : (π g).toReal < 1) (r : ℕ) (i : Fin r) :
    interpAngle π g (repairedParam π g hgpos hglt r i) = repairedAngle π g r (i.1 + 1) :=
  interpAngle_interpParamOfAngle hgpos hglt
    (repairedAngle_mem_Ioo hglt r i).1.le (repairedAngle_mem_Ioo hglt r i).2.le

/-- Every repaired interpolation parameter satisfies `0 < s_i`. -/
theorem repairedParam_pos {V : Type*} {π : PMF V} {g : V}
    (hgpos : 0 < (π g).toReal) (hglt : (π g).toReal < 1) (r : ℕ) (i : Fin r) :
    0 < (repairedParam π g hgpos hglt r i).1 := by
  refine lt_of_le_of_ne (repairedParam π g hgpos hglt r i).2.1 ?_
  intro h0
  have hs0 : repairedParam π g hgpos hglt r i = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext h0.symm
  have hang := interpAngle_repairedParam hgpos hglt r i
  rw [hs0] at hang
  have hsin := sin_interpAngle hgpos ⟨0, le_rfl, zero_le_one⟩
  rw [hang] at hsin
  simp only [zero_mul, sub_zero, div_one] at hsin
  have hmem := repairedAngle_mem_Ioo hglt r i
  have hsin_gt : Real.sqrt (π g).toReal < Real.sin (repairedAngle π g r (i.1 + 1)) := by
    have h1 := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [arcsin_sqrt_pos hgpos, Real.pi_pos]) hmem.2.le hmem.1
    rwa [Real.sin_arcsin (by linarith [Real.sqrt_nonneg (π g).toReal])
      (Real.sqrt_le_one.mpr hglt.le)] at h1
  linarith

/-- The repaired schedule's product of step cosines is at least `cos^{r+1}(π / (2(r+1)))`. -/
theorem cos_pi_div_le_repaired_cos_prod {V : Type*} {π : PMF V} {g : V}
    (hgpos : 0 < (π g).toReal) (hglt : (π g).toReal < 1) (r : ℕ) :
    Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) ≤
      ∏ i : Fin (r + 1),
        Real.cos (repairedAngle π g r (i.1 + 1) - repairedAngle π g r i.1) := by
  simp_rw [repairedAngle_succ_sub]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hrpos : (0 : ℝ) < (r + 1 : ℕ) := by positivity
  have hθ0_pos : 0 < Real.arcsin (Real.sqrt (π g).toReal) := arcsin_sqrt_pos hgpos
  have hθ0_lt : Real.arcsin (Real.sqrt (π g).toReal) < Real.pi / 2 :=
    arcsin_sqrt_lt_pi_div_two hglt
  have hstep_nn : 0 ≤ (Real.pi / 2 - Real.arcsin (Real.sqrt (π g).toReal)) / (r + 1 : ℕ) :=
    div_nonneg (sub_pos.mpr hθ0_lt).le hrpos.le
  have hstep_le :
      (Real.pi / 2 - Real.arcsin (Real.sqrt (π g).toReal)) / (r + 1 : ℕ) ≤
        Real.pi / (2 * (r + 1 : ℕ)) := by
    have h1 : Real.pi / 2 - Real.arcsin (Real.sqrt (π g).toReal) ≤ Real.pi / 2 := by linarith
    calc (Real.pi / 2 - Real.arcsin (Real.sqrt (π g).toReal)) / (r + 1 : ℕ)
        ≤ (Real.pi / 2) / (r + 1 : ℕ) := div_le_div_of_nonneg_right h1 hrpos.le
      _ = Real.pi / (2 * (r + 1 : ℕ)) := by ring
  have hpi_le : Real.pi / (2 * (r + 1 : ℕ)) ≤ Real.pi := by
    have h1 : (1 : ℝ) ≤ (r + 1 : ℕ) := by exact_mod_cast Nat.succ_pos r
    exact div_le_self Real.pi_pos.le (by linarith)
  have hcos_le := Real.cos_le_cos_of_nonneg_of_le_pi hstep_nn hpi_le hstep_le
  have hcos_nn : 0 ≤ Real.cos (Real.pi / (2 * (r + 1 : ℕ))) := by
    refine Real.cos_nonneg_of_mem_Icc
      ⟨le_trans (b := (0 : ℝ)) (by linarith [Real.pi_pos]) (by positivity), ?_⟩
    have h1 : (1 : ℝ) ≤ (r + 1 : ℕ) := by exact_mod_cast Nat.succ_pos r
    calc Real.pi / (2 * (r + 1 : ℕ)) = (Real.pi / 2) / (r + 1 : ℕ) := by ring
      _ ≤ (Real.pi / 2) / 1 := div_le_div_of_nonneg_left (by positivity) one_pos h1
      _ = Real.pi / 2 := div_one _
  exact pow_le_pow_left₀ hcos_nn hcos_le (r + 1)

/-- The paper's uniform-from-`0` angle schedule `θ_i = i π / (2(r+1))` (`main.tex:379, 619`),
valid for `s_i ∈ [0, 1)` whenever `π_g ≤ sin²(π / (2(r+1)))`. -/
noncomputable def unmarkedAngle (r i : ℕ) : ℝ :=
  (i : ℝ) * Real.pi / (2 * (r + 1 : ℕ))

/-- `unmarkedAngle r 0 = 0`. -/
@[simp]
theorem unmarkedAngle_zero (r : ℕ) : unmarkedAngle r 0 = 0 := by
  simp [unmarkedAngle]

/-- `unmarkedAngle r (r + 1) = π / 2`. -/
@[simp]
theorem unmarkedAngle_last (r : ℕ) : unmarkedAngle r (r + 1) = Real.pi / 2 := by
  unfold unmarkedAngle
  have hr : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hr]

/-- Constant step `unmarkedAngle r (i + 1) - unmarkedAngle r i = π / (2(r+1))`. -/
theorem unmarkedAngle_succ_sub (r i : ℕ) :
    unmarkedAngle r (i + 1) - unmarkedAngle r i = Real.pi / (2 * (r + 1 : ℕ)) := by
  unfold unmarkedAngle
  push_cast
  ring

/-- When `π_g ≤ sin²(π / (2(r+1)))`, every interior angle `unmarkedAngle r (i + 1)` (`i : Fin r`)
lies in `[arcsin √π_g, π / 2)`. -/
theorem unmarkedAngle_mem_Ico {V : Type*} {π : PMF V} {g : V} {r : ℕ}
    (hsmall : (π g).toReal ≤ Real.sin (Real.pi / (2 * (r + 1 : ℕ))) ^ 2) (i : Fin r) :
    unmarkedAngle r (i.1 + 1) ∈
      Set.Ico (Real.arcsin (Real.sqrt (π g).toReal)) (Real.pi / 2) := by
  have hrpos : (0 : ℝ) < (r + 1 : ℕ) := by positivity
  have h1le : (1 : ℝ) ≤ (i.1 + 1 : ℕ) := by exact_mod_cast Nat.succ_pos i.1
  have hlt : ((i.1 + 1 : ℕ) : ℝ) < (r + 1 : ℕ) := by exact_mod_cast Nat.succ_lt_succ i.2
  have hfirst_le : Real.pi / (2 * (r + 1 : ℕ)) ≤ unmarkedAngle r (i.1 + 1) := by
    unfold unmarkedAngle
    have hmul : Real.pi ≤ ((i.1 + 1 : ℕ) : ℝ) * Real.pi :=
      le_mul_of_one_le_left Real.pi_pos.le h1le
    exact div_le_div_of_nonneg_right hmul (by positivity)
  have hupper : unmarkedAngle r (i.1 + 1) < Real.pi / 2 := by
    unfold unmarkedAngle
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith [Real.pi_pos]
  have hfirst_lt_pi : Real.pi / (2 * (r + 1 : ℕ)) ≤ Real.pi / 2 := by
    have h1 : (1 : ℝ) ≤ (r + 1 : ℕ) := by exact_mod_cast Nat.succ_pos r
    calc Real.pi / (2 * (r + 1 : ℕ)) = (Real.pi / 2) / (r + 1 : ℕ) := by ring
      _ ≤ (Real.pi / 2) / 1 := div_le_div_of_nonneg_left (by positivity) one_pos h1
      _ = Real.pi / 2 := div_one _
  have hsin_nn : 0 ≤ Real.sin (Real.pi / (2 * (r + 1 : ℕ))) :=
    Real.sin_nonneg_of_mem_Icc ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hsqrt_le : Real.sqrt (π g).toReal ≤ Real.sin (Real.pi / (2 * (r + 1 : ℕ))) := by
    rw [← Real.sqrt_sq hsin_nn]
    exact Real.sqrt_le_sqrt hsmall
  have harc : Real.arcsin (Real.sqrt (π g).toReal) ≤ Real.pi / (2 * (r + 1 : ℕ)) := by
    calc Real.arcsin (Real.sqrt (π g).toReal)
        ≤ Real.arcsin (Real.sin (Real.pi / (2 * (r + 1 : ℕ)))) :=
          Real.arcsin_le_arcsin hsqrt_le
      _ = Real.pi / (2 * (r + 1 : ℕ)) :=
          Real.arcsin_sin
            (le_trans (b := (0 : ℝ)) (by linarith [Real.pi_pos]) (by positivity)) hfirst_lt_pi
  exact ⟨harc.trans hfirst_le, hupper⟩

/-- The paper's parameter schedule `s_i = (1 - π_g / sin²(i π / (2(r+1)))) / (1 - π_g)`
(`main.tex:379, 619`), valid in `[0, 1)` under the necessary small-`π_g` condition
`π_g ≤ sin²(π / (2(r+1)))`. -/
noncomputable def unmarkedParam {V : Type*} (π : PMF V) (g : V)
    (hgpos : 0 < (π g).toReal) (hglt : (π g).toReal < 1) {r : ℕ}
    (hsmall : (π g).toReal ≤ Real.sin (Real.pi / (2 * (r + 1 : ℕ))) ^ 2) (i : Fin r) :
    Set.Icc (0 : ℝ) 1 :=
  ⟨interpParamOfAngle π g (unmarkedAngle r (i.1 + 1)),
    interpParamOfAngle_mem_Icc hgpos hglt
      (unmarkedAngle_mem_Ico hsmall i).1 (unmarkedAngle_mem_Ico hsmall i).2.le⟩

/-- Every `unmarkedParam` satisfies `s_i < 1`. -/
theorem unmarkedParam_lt_one {V : Type*} {π : PMF V} {g : V}
    (hgpos : 0 < (π g).toReal) (hglt : (π g).toReal < 1) {r : ℕ}
    (hsmall : (π g).toReal ≤ Real.sin (Real.pi / (2 * (r + 1 : ℕ))) ^ 2) (i : Fin r) :
    (unmarkedParam π g hgpos hglt hsmall i).1 < 1 :=
  interpParamOfAngle_lt_one hgpos hglt
    (unmarkedAngle_mem_Ico hsmall i).1 (unmarkedAngle_mem_Ico hsmall i).2

/-- `unmarkedParam` recovers `unmarkedAngle` under `interpAngle`. -/
theorem interpAngle_unmarkedParam {V : Type*} {π : PMF V} {g : V}
    (hgpos : 0 < (π g).toReal) (hglt : (π g).toReal < 1) {r : ℕ}
    (hsmall : (π g).toReal ≤ Real.sin (Real.pi / (2 * (r + 1 : ℕ))) ^ 2) (i : Fin r) :
    interpAngle π g (unmarkedParam π g hgpos hglt hsmall i) = unmarkedAngle r (i.1 + 1) :=
  interpAngle_interpParamOfAngle hgpos hglt
    (unmarkedAngle_mem_Ico hsmall i).1 (unmarkedAngle_mem_Ico hsmall i).2.le

/-! ### Case-1 counterexamples to `main.tex:324` and `main.tex:379, 619` -/

/-- **Case-1 counterexample (`main.tex:324`)**: the formula `cos θ_i = √((1 - s_i) / s_i)` written
at `main.tex:324` exceeds `1` for `s_i = 1 / 4 ∈ (0, 1)` (the correct formula is `main.tex:616`,
proved in `cos_interpAngle`). -/
theorem counterexample_line324_cos_formula :
    (1 : ℝ) < Real.sqrt ((1 - (1 / 4 : ℝ)) / (1 / 4 : ℝ)) := by
  have h : (1 - (1 / 4 : ℝ)) / (1 / 4 : ℝ) = 3 := by norm_num
  rw [h, ← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)

/-- **Case-1 counterexample (`main.tex:379, 619`)**: for `π_g = 1 / 2` (e.g. uniform distribution
on `K_2`) and `r = 11`, the paper's formula `s_1 = (1 - π_g / sin²(π / (2(r+1)))) / (1 - π_g)`
is strictly negative and therefore outside `[0, 1]`. -/
theorem counterexample_unmarked_param_neg :
    (1 - (1 / 2 : ℝ) / Real.sin (Real.pi / 24) ^ 2) / (1 - (1 / 2 : ℝ)) < 0 := by
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hsin_pos : 0 < Real.sin (Real.pi / 24) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hsin_le : Real.sin (Real.pi / 24) ≤ Real.pi / 24 := Real.sin_le (by positivity)
  have hsin_lt : Real.sin (Real.pi / 24) < 1 / 2 := by linarith
  have hsq_lt : Real.sin (Real.pi / 24) ^ 2 < 1 / 2 := by nlinarith
  have hdiv_gt : 1 < (1 / 2 : ℝ) / Real.sin (Real.pi / 24) ^ 2 :=
    (one_lt_div (pow_pos hsin_pos 2)).mpr hsq_lt
  exact div_neg_of_neg_of_pos (by linarith) (by norm_num)

/-! ## Overlap reduction identities (`eq:9` and `eq:ab`, `main.tex:380–400`) -/

/-- Trigonometric identity `cos θ_prev - sin θ_prev * (cos θ_cur / sin θ_cur) =
sin (θ_cur - θ_prev) / sin θ_cur`. -/
theorem cos_sub_sin_mul_cot_eq_sin_sub_div {θ_prev θ_cur : ℝ} (hsin : Real.sin θ_cur ≠ 0) :
    Real.cos θ_prev - Real.sin θ_prev * (Real.cos θ_cur / Real.sin θ_cur) =
      Real.sin (θ_cur - θ_prev) / Real.sin θ_cur := by
  rw [Real.sin_sub]
  field_simp [hsin]

/-- For `0 ≤ θ_prev ≤ θ_cur ≤ π / 2` with `0 < θ_cur`, the ratio
`cos θ_prev - sin θ_prev * (cos θ_cur / sin θ_cur)` lies in `[0, 1]`. -/
theorem cos_sub_sin_mul_cot_mem_Icc {θ_prev θ_cur : ℝ}
    (h0 : 0 ≤ θ_prev) (hle : θ_prev ≤ θ_cur) (hpos : 0 < θ_cur) (hpi : θ_cur ≤ Real.pi / 2) :
    Real.cos θ_prev - Real.sin θ_prev * (Real.cos θ_cur / Real.sin θ_cur) ∈ Set.Icc 0 1 := by
  have hsin_pos : 0 < Real.sin θ_cur :=
    Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [Real.pi_pos])
  rw [cos_sub_sin_mul_cot_eq_sin_sub_div hsin_pos.ne']
  constructor
  · exact div_nonneg
      (Real.sin_nonneg_of_mem_Icc ⟨sub_nonneg.mpr hle, by linarith [Real.pi_pos]⟩) hsin_pos.le
  · rw [div_le_one hsin_pos]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos]) hpi (by linarith)

/-- **Overlap identity (`eq:9`, `main.tex:388–396`)**:
If `ψ` is orthogonal to `cos θ_cur |π̄⟩ + sin θ_cur |g⟩` and `sin θ_cur ≠ 0`, then
`⟨ψ, cos θ_prev |π̄⟩ + sin θ_prev |g⟩⟩ = (cos θ_prev - sin θ_prev · cos θ_cur / sin θ_cur) ⟨ψ, π̄⟩`.
-/
theorem inner_ortho_angle_eq_ratio {V : Type*} [Fintype V] [DecidableEq V]
    {π : PMF V} {g : V} {ψ : EuclideanSpace ℂ V} {θ_prev θ_cur : ℝ}
    (hsin : Real.sin θ_cur ≠ 0)
    (horth : inner ℂ ψ ((Real.cos θ_cur : ℂ) • unmarkedStationary π g +
      (Real.sin θ_cur : ℂ) • ket g) = 0) :
    inner ℂ ψ ((Real.cos θ_prev : ℂ) • unmarkedStationary π g +
        (Real.sin θ_prev : ℂ) • ket g) =
      ((Real.cos θ_prev -
          Real.sin θ_prev * (Real.cos θ_cur / Real.sin θ_cur) : ℝ) : ℂ) *
        inner ℂ ψ (unmarkedStationary π g) := by
  rw [inner_add_right, inner_smul_right, inner_smul_right] at horth ⊢
  have hsinC : (Real.sin θ_cur : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have hket : inner ℂ ψ (ket g) =
      -((Real.cos θ_cur : ℂ) / (Real.sin θ_cur : ℂ)) * inner ℂ ψ (unmarkedStationary π g) := by
    have h1 : inner ℂ ψ (ket g) =
        -((Real.cos θ_cur : ℂ) * inner ℂ ψ (unmarkedStationary π g)) / (Real.sin θ_cur : ℂ) :=
      (eq_div_iff hsinC).mpr (by linear_combination horth)
    rw [h1]
    ring
  rw [hket]
  push_cast
  ring

/-- **Overlap bound (`eq:ab`, `main.tex:397–400`)**:
For any `0 ≤ θ_prev ≤ θ_cur ≤ π / 2` with `0 < θ_cur`, if `ψ` is orthogonal to
`cos θ_cur |π̄⟩ + sin θ_cur |g⟩`, then
`‖⟨ψ, cos θ_prev |π̄⟩ + sin θ_prev |g⟩⟩‖ ≤ ‖⟨ψ, π̄⟩‖`. -/
theorem norm_inner_ortho_angle_le {V : Type*} [Fintype V] [DecidableEq V]
    {π : PMF V} {g : V} {ψ : EuclideanSpace ℂ V} {θ_prev θ_cur : ℝ}
    (h0 : 0 ≤ θ_prev) (hle : θ_prev ≤ θ_cur) (hpos : 0 < θ_cur) (hpi : θ_cur ≤ Real.pi / 2)
    (horth : inner ℂ ψ ((Real.cos θ_cur : ℂ) • unmarkedStationary π g +
      (Real.sin θ_cur : ℂ) • ket g) = 0) :
    ‖inner ℂ ψ ((Real.cos θ_prev : ℂ) • unmarkedStationary π g +
        (Real.sin θ_prev : ℂ) • ket g)‖ ≤
      ‖inner ℂ ψ (unmarkedStationary π g)‖ := by
  have hsin_pos : 0 < Real.sin θ_cur :=
    Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [Real.pi_pos])
  rw [inner_ortho_angle_eq_ratio hsin_pos.ne' horth, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hmem := cos_sub_sin_mul_cot_mem_Icc h0 hle hpos hpi
  rw [abs_of_nonneg hmem.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hmem.2

/-- Exact inner product between two angle-parameterized states `cos θ₁ |π̄⟩ + sin θ₁ |g⟩` and
`cos θ₂ |π̄⟩ + sin θ₂ |g⟩` is `cos (θ₂ - θ₁)`. -/
theorem inner_angleState {V : Type*} [Fintype V] [DecidableEq V] {π : PMF V} {g : V}
    (hglt : (π g).toReal < 1) (θ₁ θ₂ : ℝ) :
    inner ℂ ((Real.cos θ₁ : ℂ) • unmarkedStationary π g + (Real.sin θ₁ : ℂ) • ket g)
        ((Real.cos θ₂ : ℂ) • unmarkedStationary π g + (Real.sin θ₂ : ℂ) • ket g) =
      (Real.cos (θ₂ - θ₁) : ℂ) := by
  rw [inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
  have hπ_norm : inner ℂ (unmarkedStationary π g) (unmarkedStationary π g) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_unmarkedStationary hglt]; norm_num
  have hg_norm : inner ℂ (ket g) (ket g) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_ket]; norm_num
  have hπg : inner ℂ (unmarkedStationary π g) (ket g) = 0 := inner_unmarkedStationary_ket π g
  have hgπ : inner ℂ (ket g) (unmarkedStationary π g) = 0 := by
    rw [← inner_conj_symm, hπg, map_zero]
  rw [hπ_norm, hg_norm, hπg, hgπ]
  simp only [Complex.conj_ofReal, mul_one, mul_zero, add_zero, zero_add]
  rw [Real.cos_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]
  ring

/-! ## No-soufflé monotonicity and convergence (`main.tex:466–481`) -/

/-- Auxiliary function `h(y) = cos(y) log(cos(y)) + y sin(y)` from `main.tex:477`. -/
private noncomputable def souffleAux (y : ℝ) : ℝ :=
  Real.cos y * Real.log (Real.cos y) + y * Real.sin y

/-- `h(y) > 0` for all `y ∈ (0, π / 2)` (`main.tex:478–479`). -/
private theorem souffleAux_pos {y : ℝ} (hy0 : 0 < y) (hypi : y < Real.pi / 2) :
    0 < souffleAux y := by
  have hcos_pos : ∀ t ∈ Set.Ico 0 (Real.pi / 2), 0 < Real.cos t := fun t ht ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
  have hderiv : ∀ t ∈ Set.Ioo 0 (Real.pi / 2),
      HasDerivAt souffleAux (-Real.sin t * Real.log (Real.cos t) + t * Real.cos t) t := by
    intro t ht
    have hcp : Real.cos t ≠ 0 := (hcos_pos t ⟨ht.1.le, ht.2⟩).ne'
    have h1 := (Real.hasDerivAt_cos t).mul ((Real.hasDerivAt_cos t).log hcp)
    have h2 := (hasDerivAt_id t).mul (Real.hasDerivAt_sin t)
    have hsum := h1.add h2
    dsimp only [id] at hsum
    have hval : -Real.sin t * Real.log (Real.cos t) + Real.cos t * (-Real.sin t / Real.cos t) +
        (1 * Real.sin t + t * Real.cos t) =
        -Real.sin t * Real.log (Real.cos t) + t * Real.cos t := by
      field_simp [hcp]
      ring
    rw [hval] at hsum
    exact hsum
  have hstrict : StrictMonoOn souffleAux (Set.Ico 0 (Real.pi / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 (Real.pi / 2)) ?_ ?_
    · intro t ht
      have hc1 : ContinuousAt (fun u ↦ Real.cos u * Real.log (Real.cos u)) t :=
        Real.continuous_cos.continuousAt.mul
          (Real.continuous_cos.continuousAt.log (hcos_pos t ht).ne')
      have hc2 : ContinuousAt (fun u ↦ u * Real.sin u) t :=
        continuousAt_id.mul Real.continuous_sin.continuousAt
      exact (hc1.add hc2).continuousWithinAt
    · rw [interior_Ico]
      intro t ht
      rw [(hderiv t ht).deriv]
      have hcp : 0 < Real.cos t := hcos_pos t ⟨ht.1.le, ht.2⟩
      have hsp : 0 < Real.sin t :=
        Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])
      have hclt : Real.cos t < 1 := by
        have h1 : Real.cos t < Real.cos 0 :=
          Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [ht.2, Real.pi_pos]) ht.1
        simpa using h1
      have hlog_neg : Real.log (Real.cos t) < 0 := Real.log_neg hcp hclt
      have hterm1 : 0 < -Real.sin t * Real.log (Real.cos t) := by nlinarith
      have hterm2 : 0 < t * Real.cos t := mul_pos ht.1 hcp
      linarith
  have h0 : souffleAux 0 = 0 := by simp [souffleAux]
  rw [← h0]
  exact hstrict ⟨le_rfl, by positivity⟩ ⟨hy0.le, hypi⟩ hy0

/-- The step-amplitude function `f(r) = cos(π / (2r))^r` on real `r` (`main.tex:467`). -/
noncomputable def cosStepAmp (r : ℝ) : ℝ :=
  Real.cos (Real.pi / (2 * r)) ^ r

/-- **No-soufflé monotonicity on `(1, ∞)` (`main.tex:467–480`)**:
`f(r) = cos(π / (2r))^r` is strictly increasing on `(1, ∞)`. -/
theorem strictMonoOn_cosStepAmp : StrictMonoOn cosStepAmp (Set.Ioi 1) := by
  have hmem : ∀ r ∈ Set.Ioi (1 : ℝ), Real.pi / (2 * r) ∈ Set.Ioo 0 (Real.pi / 2) := by
    intro r hr
    have hr0 : (0 : ℝ) < r := by linarith [hr.out]
    refine ⟨by positivity, ?_⟩
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith [Real.pi_pos, hr.out]
  have hcos_pos : ∀ r ∈ Set.Ioi (1 : ℝ), 0 < Real.cos (Real.pi / (2 * r)) := fun r hr ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(hmem r hr).1, Real.pi_pos], (hmem r hr).2⟩
  let g : ℝ → ℝ := fun r ↦ r * Real.log (Real.cos (Real.pi / (2 * r)))
  have hg_deriv : ∀ r ∈ Set.Ioi (1 : ℝ),
      HasDerivAt g (souffleAux (Real.pi / (2 * r)) / Real.cos (Real.pi / (2 * r))) r := by
    intro r hr
    have hr0 : (0 : ℝ) < r := by linarith [hr.out]
    have hcp : Real.cos (Real.pi / (2 * r)) ≠ 0 := (hcos_pos r hr).ne'
    have harg : HasDerivAt (fun u ↦ Real.pi / (2 * u)) (-(Real.pi / (2 * r ^ 2))) r := by
      have h1 : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 r := by
        simpa using (hasDerivAt_id r).const_mul (2 : ℝ)
      have h2 := (hasDerivAt_const r Real.pi).div h1 (by positivity)
      convert h2 using 1
      field_simp [hr0.ne']
      ring
    have hcos_d : HasDerivAt (fun u ↦ Real.cos (Real.pi / (2 * u)))
        (-Real.sin (Real.pi / (2 * r)) * -(Real.pi / (2 * r ^ 2))) r :=
      (Real.hasDerivAt_cos _).comp r harg
    have hlog_d := hcos_d.log hcp
    have hmul := (hasDerivAt_id r).mul hlog_d
    dsimp only [id] at hmul
    have hval : 1 * Real.log (Real.cos (Real.pi / (2 * r))) +
        r * (-Real.sin (Real.pi / (2 * r)) * -(Real.pi / (2 * r ^ 2)) /
          Real.cos (Real.pi / (2 * r))) =
        souffleAux (Real.pi / (2 * r)) / Real.cos (Real.pi / (2 * r)) := by
      unfold souffleAux
      field_simp [hcp, hr0.ne']
    rw [hval] at hmul
    exact hmul
  have hg_strict : StrictMonoOn g (Set.Ioi 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 1) ?_ ?_
    · intro r hr
      exact (hg_deriv r hr).continuousAt.continuousWithinAt
    · rw [interior_Ioi]
      intro r hr
      rw [(hg_deriv r hr).deriv]
      exact div_pos (souffleAux_pos (hmem r hr).1 (hmem r hr).2) (hcos_pos r hr)
  intro r₁ hr₁ r₂ hr₂ hlt
  have h1 : cosStepAmp r₁ = Real.exp (g r₁) := by
    unfold cosStepAmp
    rw [Real.rpow_def_of_pos (hcos_pos r₁ hr₁), mul_comm]
  have h2 : cosStepAmp r₂ = Real.exp (g r₂) := by
    unfold cosStepAmp
    rw [Real.rpow_def_of_pos (hcos_pos r₂ hr₂), mul_comm]
  rw [h1, h2]
  exact Real.exp_lt_exp.mpr (hg_strict hr₁ hr₂ hlt)

/-- **Discrete no-soufflé monotonicity (`main.tex:480–481`)**:
`n ↦ cos(π / (2(n + 1)))^(n + 1)` is strictly increasing for `n ≥ 1`. -/
theorem strictMono_cos_pow_succ {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    Real.cos (Real.pi / (2 * (m + 1 : ℕ))) ^ (m + 1) <
      Real.cos (Real.pi / (2 * (n + 1 : ℕ))) ^ (n + 1) := by
  have hm1 : (1 : ℝ) < (m + 1 : ℕ) := by exact_mod_cast Nat.succ_lt_succ hm
  have hn1 : (1 : ℝ) < (n + 1 : ℕ) := by exact_mod_cast Nat.succ_lt_succ (hm.trans hmn.le)
  have hlt : ((m + 1 : ℕ) : ℝ) < (n + 1 : ℕ) := by exact_mod_cast Nat.succ_lt_succ hmn
  have h := strictMonoOn_cosStepAmp hm1 hn1 hlt
  unfold cosStepAmp at h
  rwa [Real.rpow_natCast, Real.rpow_natCast] at h

/-- **No-soufflé limit (`main.tex:481`)**:
`cos(π / (2(r + 1)))^(r + 1) → 1` as `r → ∞`, so the success probability approaches `1` with no
soufflé degradation. -/
theorem tendsto_cos_pow_atTop :
    Tendsto (fun r : ℕ ↦ Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1)) atTop (𝓝 1) := by
  have hlo : Tendsto (fun r : ℕ ↦ 1 - Real.pi ^ 2 / (8 * (r + 1 : ℕ))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun r : ℕ ↦ Real.pi ^ 2 / (8 * ((r : ℝ) + 1))) atTop (𝓝 0) := by
      have hden : Tendsto (fun r : ℕ ↦ 8 * ((r : ℝ) + 1)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
          (by norm_num : (0 : ℝ) < 8)
      exact tendsto_const_nhds.div_atTop hden
    have h1 := tendsto_const_nhds (x := (1 : ℝ)) |>.sub h0
    simpa [Nat.cast_add, Nat.cast_one] using h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨2, fun r hr ↦ ?_⟩
    have hrpos : (0 : ℝ) < (r + 1 : ℕ) := by positivity
    set x : ℝ := Real.pi / (2 * (r + 1 : ℕ))
    have hx_le : x ^ 2 / 2 ≤ 1 := by
      have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
      have hr3 : (3 : ℝ) ≤ (r + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ hr
      have hx_lt : x < 1 := by
        dsimp [x]
        rw [div_lt_one (by positivity)]
        linarith
      nlinarith [div_nonneg Real.pi_pos.le (show (0 : ℝ) ≤ 2 * (r + 1 : ℕ) by positivity)]
    have hcos_ge : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
    have hbern : 1 + ((r + 1 : ℕ) : ℝ) * (-(x ^ 2 / 2)) ≤ (1 + (-(x ^ 2 / 2))) ^ (r + 1) :=
      one_add_mul_le_pow (by linarith) (r + 1)
    rw [← sub_eq_add_neg] at hbern
    have hpow : (1 - x ^ 2 / 2) ^ (r + 1) ≤ Real.cos x ^ (r + 1) :=
      pow_le_pow_left₀ (by linarith) hcos_ge (r + 1)
    have hsimp : 1 + ((r + 1 : ℕ) : ℝ) * (-(x ^ 2 / 2)) =
        1 - Real.pi ^ 2 / (8 * (r + 1 : ℕ)) := by
      dsimp [x]
      field_simp [hrpos.ne']
      ring
    linarith [hsimp ▸ hbern]
  · refine Filter.Eventually.of_forall fun r ↦ ?_
    exact pow_le_one₀
      (Real.cos_nonneg_of_mem_Icc
        ⟨le_trans (b := (0 : ℝ)) (by linarith [Real.pi_pos]) (by positivity), by
        have hr1 : (1 : ℝ) ≤ (r + 1 : ℕ) := by exact_mod_cast Nat.succ_pos r
        calc Real.pi / (2 * (r + 1 : ℕ)) = (Real.pi / 2) / (r + 1 : ℕ) := by ring
          _ ≤ (Real.pi / 2) / 1 := div_le_div_of_nonneg_left (by positivity) one_pos hr1
          _ = Real.pi / 2 := div_one _⟩)
      (Real.cos_le_one _)

/-! ## Sharp `4 / 5` threshold and Case-1 counterexample (`main.tex:481`) -/

/-- **Case-1 counterexample to `r ≥ 10` (`main.tex:481`)**:
At `r = 10`, the squared ideal amplitude `(cos(π / 22)^11)^2 ≈ 0.798456 < 4 / 5`, so the lower
bound `(cos^{r+1}(π / (2(r+1))) - ε)^2` cannot exceed `4 / 5` at `r = 10` for any `ε ≥ 0`. -/
theorem counterexample_r10_lt_four_fifths :
    (Real.cos (Real.pi / 22) ^ 11) ^ 2 < (4 : ℝ) / 5 := by
  have hpi_lo : 3.1415 < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
  set x : ℝ := Real.pi / 22
  have hx_lo : (3.1415 : ℝ) / 22 < x := by dsimp [x]; linarith
  have hx_hi : x < (3.1416 : ℝ) / 22 := by dsimp [x]; linarith
  have hx_nn : 0 ≤ x := by linarith
  have hcos_nn : 0 ≤ Real.cos x :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have htaylor := cos_le_one_sub_sq_div_two_add_pow_four hx_nn
  have hsq_gt : ((3.1415 : ℝ) / 22) ^ 2 < x ^ 2 := by nlinarith
  have h4_lt : x ^ 4 < ((3.1416 : ℝ) / 22) ^ 4 := by
    have hx2 : x ^ 2 < ((3.1416 : ℝ) / 22) ^ 2 := by nlinarith
    nlinarith
  have hcos_lt : Real.cos x < 98983 / 100000 := by
    have hnum : (1 : ℝ) - ((3.1415 : ℝ) / 22) ^ 2 / 2 + ((3.1416 : ℝ) / 22) ^ 4 / 24 <
        98983 / 100000 := by norm_num
    linarith
  have hpow : (Real.cos x ^ 11) ^ 2 = Real.cos x ^ 22 := by ring
  rw [hpow]
  calc Real.cos x ^ 22 < (98983 / 100000 : ℝ) ^ 22 :=
        pow_lt_pow_left₀ hcos_lt hcos_nn (by norm_num)
    _ < 4 / 5 := by norm_num

/-- **Sharp `4 / 5` base bound at `r = 11`**: `(cos(π / 24)^12)^2 > 4 / 5`
(`≈ 0.813665 > 0.8`). -/
theorem cos_pow_eleven_gt_four_fifths :
    (4 : ℝ) / 5 < (Real.cos (Real.pi / 24) ^ 12) ^ 2 := by
  have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
  set x : ℝ := Real.pi / 24
  have hx_hi : x < (3.1416 : ℝ) / 24 := by dsimp [x]; linarith
  have hx_nn : 0 ≤ x := by dsimp [x]; positivity
  have hcos_ge : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
  have hsq_lt : x ^ 2 < ((3.1416 : ℝ) / 24) ^ 2 := by nlinarith
  have hcos_gt : (9914 / 10000 : ℝ) < Real.cos x := by
    have hnum : (9914 / 10000 : ℝ) < 1 - ((3.1416 : ℝ) / 24) ^ 2 / 2 := by norm_num
    linarith
  have hpow : (Real.cos x ^ 12) ^ 2 = Real.cos x ^ 24 := by ring
  rw [hpow]
  calc (4 : ℝ) / 5 < (9914 / 10000 : ℝ) ^ 24 := by norm_num
    _ < Real.cos x ^ 24 := pow_lt_pow_left₀ hcos_gt (by norm_num) (by norm_num)

/-- **Sharp repaired threshold (`main.tex:481`)**: for every `r ≥ 11`,
`(cos(π / (2(r + 1)))^(r + 1))^2 > 4 / 5`. -/
theorem cos_pow_ge_eleven_gt_four_fifths {r : ℕ} (hr : 11 ≤ r) :
    (4 : ℝ) / 5 < (Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1)) ^ 2 := by
  have hbase : (4 : ℝ) / 5 < (Real.cos (Real.pi / (2 * (11 + 1 : ℕ))) ^ (11 + 1)) ^ 2 := by
    have harg : Real.pi / (2 * ((11 + 1 : ℕ) : ℝ)) = Real.pi / 24 := by push_cast; ring
    rw [harg]
    exact cos_pow_eleven_gt_four_fifths
  rcases eq_or_lt_of_le hr with rfl | hlt
  · exact hbase
  · have hmono := strictMono_cos_pow_succ (by norm_num : 1 ≤ 11) hlt
    have hnn : 0 ≤ Real.cos (Real.pi / (2 * (11 + 1 : ℕ))) ^ (11 + 1) := by
      refine pow_nonneg (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩) _
      · linarith [Real.pi_pos]
      · have harg : Real.pi / (2 * ((11 + 1 : ℕ) : ℝ)) = Real.pi / 24 := by push_cast; ring
        rw [harg]; linarith [Real.pi_pos]
    have hsq := pow_lt_pow_left₀ hmono hnn two_ne_zero
    exact hbase.trans hsq

/-- Amplitude version of `cos_pow_ge_eleven_gt_four_fifths`:
for every `r ≥ 11`, `√(4/5) < cos(π / (2(r + 1)))^(r + 1)`. -/
theorem sqrt_four_fifths_lt_cos_pow {r : ℕ} (hr : 11 ≤ r) :
    Real.sqrt ((4 : ℝ) / 5) < Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) := by
  have hnn : 0 ≤ Real.cos (Real.pi / (2 * (r + 1 : ℕ))) ^ (r + 1) := by
    refine pow_nonneg (Real.cos_nonneg_of_mem_Icc
      ⟨le_trans (b := (0 : ℝ)) (by linarith [Real.pi_pos]) (by positivity), ?_⟩) _
    have hr1 : (1 : ℝ) ≤ (r + 1 : ℕ) := by exact_mod_cast Nat.succ_pos r
    calc Real.pi / (2 * (r + 1 : ℕ)) = (Real.pi / 2) / (r + 1 : ℕ) := by ring
      _ ≤ (Real.pi / 2) / 1 := div_le_div_of_nonneg_left (by positivity) one_pos hr1
      _ = Real.pi / 2 := div_one _
  rw [← Real.sqrt_sq hnn]
  exact Real.sqrt_lt_sqrt (by norm_num) (cos_pow_ge_eleven_gt_four_fifths hr)

end

end Papers.arxiv_2209_04162
