module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T Curtright, H Alshal, "Newtonian Gravity
   on an N-Sphere", arXiv:2211.08236 (v1), https://arxiv.org/abs/2211.08236. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2211_08236.GreenFunction

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Small-Angle Asymptotic Expansions on $S_2$ and $S_3$

Formalizes the small-angle asymptotic expansions near $\theta = 0^+$ for the radial Green
functions on $S_2$ and $S_3$ from Curtright and Alshal, *Newtonian Gravity on an N-Sphere*
(`arXiv:2211.08236v1`, Eqs. (8)–(9), lines 149–156).
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `nsphereGreenRadial_two_asymptotics`: Eq. (8) expansion
  $G(\theta, 2) = \frac{\ln \theta}{2\pi} - \frac{\ln 2}{4\pi} - \frac{\theta^2}{48\pi} +
  O(\theta^4)$ as $\theta \to 0^+$.
* `nsphereGreenRadial_three_asymptotics`: Eq. (9) expansion
  $G(\theta, 3) = -\frac{1}{4\pi\theta} + \frac{1}{4\pi^2} + \frac{\theta}{12\pi} + O(\theta^2)$
  as $\theta \to 0^+$.

## Source correspondence

* `NewtonianGravityNSphere.tex` (`arXiv:2211.08236v1`):
  - Eqs. (8)–(9) (lines 149–156): `nsphereGreenRadial_two_asymptotics`,
    `nsphereGreenRadial_three_asymptotics`.

## Formalization Notes

None for this section.
-/

public section

noncomputable section

open Real Set Filter Asymptotics
open scoped Topology

namespace Papers.arxiv_2211_08236

/-! ### Small-Angle Asymptotic Expansions for `N = 2` and `N = 3` -/

private lemma hasDerivAt_monom (a : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s ^ n * a) ((n : ℝ) * t ^ (n - 1) * a) t := by
  simpa using ((hasDerivAt_id t).fun_pow n).mul_const a

private lemma hasDerivAt_monom_div (c : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s ^ n / c) ((n : ℝ) * t ^ (n - 1) / c) t := by
  simpa [div_eq_mul_inv] using hasDerivAt_monom c⁻¹ n t

private lemma sin_ge_half_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : x / 2 ≤ Real.sin x := by
  rcases eq_or_lt_of_le hx0 with rfl | hpos
  · simp
  · have h1 := Real.sin_gt_sub_cube hpos
    have h2 : x ^ 3 ≤ x := by nlinarith [sq_nonneg x]
    linarith

private lemma taylor_bounds_on_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (0 ≤ x - Real.sin x ∧ x - Real.sin x ≤ x ^ 3 / 6) ∧
    (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x ∧
      Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24) := by
  have hsin_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ Real.sin t := fun t ht ↦
    Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, Real.two_le_pi])
  have hf1 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ 1 - Real.cos t := by
    have hm : MonotoneOn (fun s : ℝ ↦ 1 - Real.cos s) (Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop) (by fun_prop) (fun t ht ↦ ?_)
      have hd : HasDerivAt (fun s : ℝ ↦ 1 - Real.cos s) (Real.sin t) t := by
        simpa using (Real.hasDerivAt_cos t).const_sub 1
      rw [hd.deriv]
      exact hsin_nn t (interior_subset ht)
    intro t ht
    simpa using hm ⟨le_rfl, zero_le_one⟩ ht ht.1
  have hf2 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ t - Real.sin t := by
    have hm : MonotoneOn (fun s : ℝ ↦ s - Real.sin s) (Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop) (by fun_prop) (fun t ht ↦ ?_)
      have hd : HasDerivAt (fun s : ℝ ↦ s - Real.sin s) (1 - Real.cos t) t :=
        (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
      rw [hd.deriv]
      exact hf1 t (interior_subset ht)
    intro t ht
    simpa using hm ⟨le_rfl, zero_le_one⟩ ht ht.1
  have hf3 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ Real.cos t - (1 - t ^ 2 / 2) := by
    have hm : MonotoneOn (fun s : ℝ ↦ Real.cos s - (1 - s ^ 2 / 2)) (Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop) (by fun_prop) (fun t ht ↦ ?_)
      have hd : HasDerivAt (fun s : ℝ ↦ Real.cos s - (1 - s ^ 2 / 2)) (t - Real.sin t) t := by
        have hp : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2 / 2) (-t) t :=
          ((hasDerivAt_monom_div 2 2 t).const_sub 1).congr_deriv (by ring)
        exact ((Real.hasDerivAt_cos t).sub hp).congr_deriv (by ring)
      rw [hd.deriv]
      exact hf2 t (interior_subset ht)
    intro t ht
    simpa using hm ⟨le_rfl, zero_le_one⟩ ht ht.1
  have hf4 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ Real.sin t - (t - t ^ 3 / 6) := by
    have hm : MonotoneOn (fun s : ℝ ↦ Real.sin s - (s - s ^ 3 / 6)) (Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop) (by fun_prop) (fun t ht ↦ ?_)
      have hd : HasDerivAt (fun s : ℝ ↦ Real.sin s - (s - s ^ 3 / 6))
          (Real.cos t - (1 - t ^ 2 / 2)) t := by
        have hp : HasDerivAt (fun s : ℝ ↦ s - s ^ 3 / 6) (1 - t ^ 2 / 2) t :=
          ((hasDerivAt_id t).sub (hasDerivAt_monom_div 6 3 t)).congr_deriv (by ring)
        exact (Real.hasDerivAt_sin t).sub hp
      rw [hd.deriv]
      exact hf3 t (interior_subset ht)
    intro t ht
    simpa using hm ⟨le_rfl, zero_le_one⟩ ht ht.1
  have hf5 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t := by
    have hm : MonotoneOn (fun s : ℝ ↦ (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s) (Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop) (by fun_prop) (fun t ht ↦ ?_)
      have hd : HasDerivAt (fun s : ℝ ↦ (1 - s ^ 2 / 2 + s ^ 4 / 24) - Real.cos s)
          (Real.sin t - (t - t ^ 3 / 6)) t := by
        have hp1 : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2 / 2) (-t) t :=
          ((hasDerivAt_monom_div 2 2 t).const_sub 1).congr_deriv (by ring)
        have hp2 : HasDerivAt (fun s : ℝ ↦ s ^ 4 / 24) (t ^ 3 / 6) t :=
          (hasDerivAt_monom_div 24 4 t).congr_deriv (by ring)
        exact ((hp1.add hp2).sub (Real.hasDerivAt_cos t)).congr_deriv (by ring)
      rw [hd.deriv]
      exact hf4 t (interior_subset ht)
    intro t ht
    simpa using hm ⟨le_rfl, zero_le_one⟩ ht ht.1
  have hf6 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t := by
    have hm : MonotoneOn (fun s : ℝ ↦ (s - s ^ 3 / 6 + s ^ 5 / 120) - Real.sin s) (Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop) (by fun_prop) (fun t ht ↦ ?_)
      have hd : HasDerivAt (fun s : ℝ ↦ (s - s ^ 3 / 6 + s ^ 5 / 120) - Real.sin s)
          ((1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) t := by
        have hp1 : HasDerivAt (fun s : ℝ ↦ s - s ^ 3 / 6) (1 - t ^ 2 / 2) t :=
          ((hasDerivAt_id t).sub (hasDerivAt_monom_div 6 3 t)).congr_deriv (by ring)
        have hp2 : HasDerivAt (fun s : ℝ ↦ s ^ 5 / 120) (t ^ 4 / 24) t :=
          (hasDerivAt_monom_div 120 5 t).congr_deriv (by ring)
        exact ((hp1.add hp2).sub (Real.hasDerivAt_sin t)).congr_deriv (by ring)
      rw [hd.deriv]
      exact hf5 t (interior_subset ht)
    intro t ht
    simpa using hm ⟨le_rfl, zero_le_one⟩ ht ht.1
  have hf7 : ∀ t ∈ Icc (0 : ℝ) 1,
      0 ≤ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) := by
    have hm : MonotoneOn
        (fun s : ℝ ↦ Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720)) (Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop) (by fun_prop) (fun t ht ↦ ?_)
      have hd : HasDerivAt
          (fun s : ℝ ↦ Real.cos s - (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720))
          ((t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t) t := by
        have hp1 : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2 / 2 + s ^ 4 / 24) (-t + t ^ 3 / 6) t := by
          have ha : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2 / 2) (-t) t :=
            ((hasDerivAt_monom_div 2 2 t).const_sub 1).congr_deriv (by ring)
          have hb : HasDerivAt (fun s : ℝ ↦ s ^ 4 / 24) (t ^ 3 / 6) t :=
            (hasDerivAt_monom_div 24 4 t).congr_deriv (by ring)
          exact ha.add hb
        have hp2 : HasDerivAt (fun s : ℝ ↦ s ^ 6 / 720) (t ^ 5 / 120) t :=
          (hasDerivAt_monom_div 720 6 t).congr_deriv (by ring)
        exact ((Real.hasDerivAt_cos t).sub (hp1.sub hp2)).congr_deriv (by ring)
      rw [hd.deriv]
      exact hf6 t (interior_subset ht)
    intro t ht
    simpa using hm ⟨le_rfl, zero_le_one⟩ ht ht.1
  refine ⟨⟨hf2 x ⟨hx0, hx1⟩, ?_⟩, ⟨?_, ?_⟩⟩
  · linarith [hf4 x ⟨hx0, hx1⟩]
  · linarith [hf7 x ⟨hx0, hx1⟩]
  · linarith [hf5 x ⟨hx0, hx1⟩]

private lemma abs_log_one_sub_add_le_sq {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    |Real.log (1 - u) + u| ≤ u ^ 2 := by
  have h1u : 0 < 1 - u := by linarith
  have hupper : Real.log (1 - u) + u ≤ 0 := by
    have := Real.log_le_sub_one_of_pos h1u
    linarith
  have hm : MonotoneOn (fun s : ℝ ↦ Real.log (1 - s) + s + s ^ 2) (Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ (fun t ht ↦ ?_)
    · refine ContinuousOn.add (ContinuousOn.add ?_ continuousOn_id) (continuous_pow 2).continuousOn
      exact (continuous_const.sub continuous_id).continuousOn.log
        (fun s hs ↦ by dsimp; linarith [hs.2])
    · intro t ht
      have h1t : (1 - t) ≠ 0 := by linarith [(interior_subset ht).2]
      have hd : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s) + s + s ^ 2)
          ((-1 / (1 - t)) + 1 + 2 * t) t := by
        have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) (-1 / (1 - t)) t := by
          have hi : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
            simpa using (hasDerivAt_id t).const_sub 1
          convert hi.log h1t using 1
        have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
          simpa using (hasDerivAt_id t).fun_pow 2
        exact (hlog.add (hasDerivAt_id t)).add hp
      exact hd.differentiableAt.differentiableWithinAt
    · have h1t : 0 < 1 - t := by linarith [(interior_subset ht).2]
      have hd : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s) + s + s ^ 2)
          ((-1 / (1 - t)) + 1 + 2 * t) t := by
        have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) (-1 / (1 - t)) t := by
          have hi : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
            simpa using (hasDerivAt_id t).const_sub 1
          convert hi.log h1t.ne' using 1
        have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
          simpa using (hasDerivAt_id t).fun_pow 2
        exact (hlog.add (hasDerivAt_id t)).add hp
      rw [hd.deriv]
      have hnonneg : 0 ≤ t * (1 - 2 * t) / (1 - t) :=
        div_nonneg (mul_nonneg (interior_subset ht).1 (by linarith [(interior_subset ht).2]))
          h1t.le
      have heq : (-1 / (1 - t)) + 1 + 2 * t = t * (1 - 2 * t) / (1 - t) := by
        field_simp [h1t.ne']; ring
      linarith
  have hlower : 0 ≤ Real.log (1 - u) + u + u ^ 2 := by
    simpa using hm ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
  rw [abs_le]
  constructor <;> linarith

/-- Eq. (8) small-angle asymptotic expansion for `N = 2` as `θ → 0⁺`:
`G(θ, 2) = ln θ / (2π) - ln 2 / (4π) - θ² / (48π) + O(θ⁴)`. -/
theorem nsphereGreenRadial_two_asymptotics :
    (fun θ ↦ nsphereGreenRadial θ 2 -
      (Real.log θ / (2 * Real.pi) - Real.log 2 / (4 * Real.pi) - θ ^ 2 / (48 * Real.pi)))
      =O[𝓝[>] 0] fun θ ↦ θ ^ 4 := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(1 / (4 * Real.pi)) * (1 / 144 + 1 / 360), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with θ hθ
  have hθ_pos : 0 < θ := hθ.1
  have hθ_pi : θ ∈ Ioo (0 : ℝ) Real.pi := ⟨hθ_pos, lt_trans hθ.2 (by linarith [Real.two_le_pi])⟩
  have htb := taylor_bounds_on_Icc hθ_pos.le hθ.2.le
  set u : ℝ := 1 - 2 * (1 - Real.cos θ) / θ ^ 2
  have hu_lo : θ ^ 2 / 12 - θ ^ 4 / 360 ≤ u := by
    dsimp [u]
    have hdiv : 2 * (1 - Real.cos θ) / θ ^ 2 ≤ 1 - θ ^ 2 / 12 + θ ^ 4 / 360 := by
      rw [div_le_iff₀ (pow_pos hθ_pos 2)]
      nlinarith [htb.2.1]
    linarith
  have hu_hi : u ≤ θ ^ 2 / 12 := by
    dsimp [u]
    have hdiv : 1 - θ ^ 2 / 12 ≤ 2 * (1 - Real.cos θ) / θ ^ 2 := by
      rw [le_div_iff₀ (pow_pos hθ_pos 2)]
      nlinarith [htb.2.2]
    linarith
  have hu_nn : 0 ≤ u := by
    have hq : θ ^ 4 ≤ θ ^ 2 := by nlinarith [hθ_pos, hθ.2]
    linarith
  have hu_half : u ≤ 1 / 2 := by nlinarith [hθ_pos, hθ.2]
  have h1mc_eq : 1 - Real.cos θ = (θ ^ 2 / 2) * (1 - u) := by
    dsimp [u]
    field_simp [hθ_pos.ne']
    ring
  have hlog_eq : Real.log (1 - Real.cos θ) =
      2 * Real.log θ - Real.log 2 + Real.log (1 - u) := by
    rw [h1mc_eq, Real.log_mul (by positivity) (by linarith),
      Real.log_div (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  rw [nsphereGreenRadial_two hθ_pi, hlog_eq, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg hθ_pos.le 4)]
  have hrem : (1 / (4 * Real.pi)) * (2 * Real.log θ - Real.log 2 + Real.log (1 - u)) -
      (Real.log θ / (2 * Real.pi) - Real.log 2 / (4 * Real.pi) - θ ^ 2 / (48 * Real.pi)) =
      (1 / (4 * Real.pi)) * ((Real.log (1 - u) + u) + (θ ^ 2 / 12 - u)) := by
    field_simp [Real.pi_ne_zero]
    ring
  rw [hrem, abs_mul, abs_of_pos (by positivity)]
  have habs1 : |Real.log (1 - u) + u| ≤ θ ^ 4 / 144 := by
    have hsq := abs_log_one_sub_add_le_sq hu_nn hu_half
    have hu_sq : u ^ 2 ≤ θ ^ 4 / 144 := by nlinarith
    linarith
  have habs2 : |θ ^ 2 / 12 - u| ≤ θ ^ 4 / 360 := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have htri : |(Real.log (1 - u) + u) + (θ ^ 2 / 12 - u)| ≤
      (1 / 144 + 1 / 360) * θ ^ 4 := by
    linarith [abs_add_le (Real.log (1 - u) + u) (θ ^ 2 / 12 - u)]
  nlinarith [show (0 : ℝ) < 1 / (4 * Real.pi) by positivity]

/-- Eq. (9) small-angle asymptotic expansion for `N = 3` as `θ → 0⁺`:
`G(θ, 3) = -1 / (4π θ) + 1 / (4π²) + θ / (12π) + O(θ²)`. -/
theorem nsphereGreenRadial_three_asymptotics :
    (fun θ ↦ nsphereGreenRadial θ 3 -
      (-1 / (4 * Real.pi * θ) + 1 / (4 * Real.pi ^ 2) + θ / (12 * Real.pi)))
      =O[𝓝[>] 0] fun θ ↦ θ ^ 2 := by
  have hnum1 : ∀ t ∈ Icc (0 : ℝ) 1,
      0 ≤ Real.sin t - t * Real.cos t ∧ Real.sin t - t * Real.cos t ≤ t ^ 3 / 3 := by
    have hm1 : MonotoneOn (fun s : ℝ ↦ Real.sin s - s * Real.cos s) (Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop) (by fun_prop) (fun t ht ↦ ?_)
      have hd : HasDerivAt (fun s : ℝ ↦ Real.sin s - s * Real.cos s) (t * Real.sin t) t :=
        ((Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t))).congr_deriv
          (by dsimp only [id_eq]; ring)
      rw [hd.deriv]
      exact mul_nonneg (interior_subset ht).1
        (Real.sin_nonneg_of_nonneg_of_le_pi (interior_subset ht).1
          (by linarith [(interior_subset ht).2, Real.two_le_pi]))
    have hm2 : MonotoneOn (fun s : ℝ ↦ s ^ 3 / 3 - (Real.sin s - s * Real.cos s)) (Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop) (by fun_prop) (fun t ht ↦ ?_)
      have hd : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3 - (Real.sin s - s * Real.cos s))
          (t * (t - Real.sin t)) t := by
        have hp : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t ^ 2) t :=
          (hasDerivAt_monom_div 3 3 t).congr_deriv (by ring)
        have hq : HasDerivAt (fun s : ℝ ↦ Real.sin s - s * Real.cos s) (t * Real.sin t) t :=
          ((Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t))).congr_deriv
            (by dsimp only [id_eq]; ring)
        exact (hp.sub hq).congr_deriv (by ring)
      rw [hd.deriv]
      exact mul_nonneg (interior_subset ht).1
        (taylor_bounds_on_Icc (interior_subset ht).1 (interior_subset ht).2).1.1
    intro t ht
    refine ⟨?_, ?_⟩
    · simpa using hm1 ⟨le_rfl, zero_le_one⟩ ht ht.1
    · have h0 := hm2 ⟨le_rfl, zero_le_one⟩ ht ht.1
      simp at h0
      linarith
  have hnum2 : ∀ t ∈ Icc (0 : ℝ) 1,
      0 ≤ Real.sin t - t * Real.cos t - t ^ 2 * Real.sin t / 3 ∧
      Real.sin t - t * Real.cos t - t ^ 2 * Real.sin t / 3 ≤ t ^ 5 / 45 := by
    have hm1 : MonotoneOn
        (fun s : ℝ ↦ Real.sin s - s * Real.cos s - s ^ 2 * Real.sin s / 3) (Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop) (by fun_prop) (fun t ht ↦ ?_)
      have hd : HasDerivAt
          (fun s : ℝ ↦ Real.sin s - s * Real.cos s - s ^ 2 * Real.sin s / 3)
          ((t / 3) * (Real.sin t - t * Real.cos t)) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ Real.sin s - s * Real.cos s) (t * Real.sin t) t :=
          ((Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t))).congr_deriv
            (by dsimp only [id_eq]; ring)
        have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * Real.sin s / 3)
            ((2 * t * Real.sin t + t ^ 2 * Real.cos t) / 3) t := by
          have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
            simpa using hasDerivAt_monom 1 2 t
          exact (hp.mul (Real.hasDerivAt_sin t)).div_const 3
        exact (h1.sub h2).congr_deriv (by ring)
      rw [hd.deriv]
      exact mul_nonneg (by linarith [(interior_subset ht).1]) (hnum1 t (interior_subset ht)).1
    have hm2 : MonotoneOn
        (fun s : ℝ ↦ s ^ 5 / 45 - (Real.sin s - s * Real.cos s - s ^ 2 * Real.sin s / 3))
        (Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop) (by fun_prop) (fun t ht ↦ ?_)
      have hd : HasDerivAt
          (fun s : ℝ ↦ s ^ 5 / 45 - (Real.sin s - s * Real.cos s - s ^ 2 * Real.sin s / 3))
          (t ^ 4 / 9 - (t / 3) * (Real.sin t - t * Real.cos t)) t := by
        have hp : HasDerivAt (fun s : ℝ ↦ s ^ 5 / 45) (t ^ 4 / 9) t :=
          (hasDerivAt_monom_div 45 5 t).congr_deriv (by ring)
        have h1 : HasDerivAt (fun s : ℝ ↦ Real.sin s - s * Real.cos s) (t * Real.sin t) t :=
          ((Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t))).congr_deriv
            (by dsimp only [id_eq]; ring)
        have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * Real.sin s / 3)
            ((2 * t * Real.sin t + t ^ 2 * Real.cos t) / 3) t := by
          have hp' : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
            simpa using hasDerivAt_monom 1 2 t
          exact (hp'.mul (Real.hasDerivAt_sin t)).div_const 3
        exact (hp.sub (h1.sub h2)).congr_deriv (by ring)
      rw [hd.deriv]
      have hle := (hnum1 t (interior_subset ht)).2
      nlinarith [(interior_subset ht).1]
    intro t ht
    refine ⟨?_, ?_⟩
    · simpa using hm1 ⟨le_rfl, zero_le_one⟩ ht ht.1
    · have h0 := hm2 ⟨le_rfl, zero_le_one⟩ ht ht.1
      simp at h0
      linarith
  rw [Asymptotics.isBigO_iff]
  refine ⟨1 / (90 * Real.pi) + 1 / (6 * Real.pi ^ 2), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with θ hθ
  have hθ_pi : θ ∈ Ioo (0 : ℝ) Real.pi := ⟨hθ.1, lt_trans hθ.2 (by linarith [Real.two_le_pi])⟩
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo hθ_pi
  have hsin_ge : θ / 2 ≤ Real.sin θ := sin_ge_half_of_mem_Icc hθ.1.le hθ.2.le
  rw [nsphereGreenRadial_three hθ_pi, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg hθ.1.le 2)]
  have hsplit : (1 / (4 * Real.pi ^ 2)) * (θ - Real.pi) * (Real.cos θ / Real.sin θ) -
      (-1 / (4 * Real.pi * θ) + 1 / (4 * Real.pi ^ 2) + θ / (12 * Real.pi)) =
      (Real.sin θ - θ * Real.cos θ - θ ^ 2 * Real.sin θ / 3) / (4 * Real.pi * θ * Real.sin θ) -
        (Real.sin θ - θ * Real.cos θ) / (4 * Real.pi ^ 2 * Real.sin θ) := by
    field_simp [Real.pi_ne_zero, hθ.1.ne', hsin_pos.ne']
    ring
  rw [hsplit]
  have hb1 : |(Real.sin θ - θ * Real.cos θ - θ ^ 2 * Real.sin θ / 3) /
      (4 * Real.pi * θ * Real.sin θ)| ≤ θ ^ 2 / (90 * Real.pi) := by
    have hnn := (hnum2 θ ⟨hθ.1.le, hθ.2.le⟩).1
    have hle := (hnum2 θ ⟨hθ.1.le, hθ.2.le⟩).2
    have hden1 : 0 < 4 * Real.pi * θ * Real.sin θ := mul_pos (mul_pos (by positivity) hθ.1) hsin_pos
    have hden2 : 0 < 90 * Real.pi := by positivity
    rw [abs_of_nonneg (div_nonneg hnn hden1.le), div_le_div_iff₀ hden1 hden2]
    have hstep1 : (Real.sin θ - θ * Real.cos θ - θ ^ 2 * Real.sin θ / 3) * (90 * Real.pi) ≤
        (θ ^ 5 / 45) * (90 * Real.pi) :=
      mul_le_mul_of_nonneg_right hle hden2.le
    have hstep2 : (θ ^ 5 / 45) * (90 * Real.pi) = 2 * Real.pi * θ ^ 5 := by ring
    have hstep3 : θ ^ 2 * (4 * Real.pi * θ * (θ / 2)) ≤ θ ^ 2 * (4 * Real.pi * θ * Real.sin θ) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsin_ge (mul_nonneg (by positivity) hθ.1.le))
        (pow_nonneg hθ.1.le 2)
    calc
      (Real.sin θ - θ * Real.cos θ - θ ^ 2 * Real.sin θ / 3) * (90 * Real.pi)
          ≤ (θ ^ 5 / 45) * (90 * Real.pi) := hstep1
      _ = 2 * Real.pi * θ ^ 5 := hstep2
      _ ≤ 2 * Real.pi * θ ^ 4 := by
        have h45 : θ ^ 5 ≤ θ ^ 4 := by nlinarith [pow_pos hθ.1 4, hθ.2]
        nlinarith [Real.pi_pos]
      _ = θ ^ 2 * (4 * Real.pi * θ * (θ / 2)) := by ring
      _ ≤ θ ^ 2 * (4 * Real.pi * θ * Real.sin θ) := hstep3
  have hb2 : |(Real.sin θ - θ * Real.cos θ) / (4 * Real.pi ^ 2 * Real.sin θ)| ≤
      θ ^ 2 / (6 * Real.pi ^ 2) := by
    have hnn := (hnum1 θ ⟨hθ.1.le, hθ.2.le⟩).1
    have hle := (hnum1 θ ⟨hθ.1.le, hθ.2.le⟩).2
    have hden1 : 0 < 4 * Real.pi ^ 2 * Real.sin θ := mul_pos (by positivity) hsin_pos
    have hden2 : 0 < 6 * Real.pi ^ 2 := by positivity
    rw [abs_of_nonneg (div_nonneg hnn hden1.le), div_le_div_iff₀ hden1 hden2]
    have hstep1 : (Real.sin θ - θ * Real.cos θ) * (6 * Real.pi ^ 2) ≤
        (θ ^ 3 / 3) * (6 * Real.pi ^ 2) :=
      mul_le_mul_of_nonneg_right hle hden2.le
    have hstep2 : θ ^ 2 * (4 * Real.pi ^ 2 * (θ / 2)) ≤ θ ^ 2 * (4 * Real.pi ^ 2 * Real.sin θ) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsin_ge (by positivity))
        (pow_nonneg hθ.1.le 2)
    linarith [show (θ ^ 3 / 3) * (6 * Real.pi ^ 2) = 2 * Real.pi ^ 2 * θ ^ 3 by ring,
      show θ ^ 2 * (4 * Real.pi ^ 2 * (θ / 2)) = 2 * Real.pi ^ 2 * θ ^ 3 by ring]
  have habs := abs_sub
    ((Real.sin θ - θ * Real.cos θ - θ ^ 2 * Real.sin θ / 3) / (4 * Real.pi * θ * Real.sin θ))
    ((Real.sin θ - θ * Real.cos θ) / (4 * Real.pi ^ 2 * Real.sin θ))
  calc
    |(Real.sin θ - θ * Real.cos θ - θ ^ 2 * Real.sin θ / 3) / (4 * Real.pi * θ * Real.sin θ) -
        (Real.sin θ - θ * Real.cos θ) / (4 * Real.pi ^ 2 * Real.sin θ)|
        ≤ |(Real.sin θ - θ * Real.cos θ - θ ^ 2 * Real.sin θ / 3) /
              (4 * Real.pi * θ * Real.sin θ)| +
            |(Real.sin θ - θ * Real.cos θ) / (4 * Real.pi ^ 2 * Real.sin θ)| := habs
    _ ≤ θ ^ 2 / (90 * Real.pi) + θ ^ 2 / (6 * Real.pi ^ 2) := add_le_add hb1 hb2
    _ = (1 / (90 * Real.pi) + 1 / (6 * Real.pi ^ 2)) * θ ^ 2 := by ring

end Papers.arxiv_2211_08236
