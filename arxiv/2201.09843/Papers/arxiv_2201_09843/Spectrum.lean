module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Cabada, Lucía López-Somoza,
   Mouhcine Yousfi, "Constant sign Green's function of a second order perturbed periodic
   problem", arXiv:2201.09843, https://arxiv.org/abs/2201.09843. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_09843.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spectrum Characterization and Green's Kernel Uniqueness

This module proves:
1. The exact spectrum characterization (`isPerturbedPeriodicSol_hom_unique_iff`) showing that the
   homogeneous perturbed periodic problem on `[0, 1]` has only the zero solution if and only if
   `IsNonResonant M δ₂`.
2. Existence and uniqueness of solutions via `greenFun M δ₁ δ₂`
   (`isPerturbedPeriodicSol_greenIntegral`, `eqOn_greenIntegral_of_isPerturbedPeriodicSol`) and
   uniqueness of the Green's kernel (`eq_greenFun_of_isGreenKernel`).

## Main declarations

* `Papers.arxiv_2201_09843.isPerturbedPeriodicSol_hom_unique_iff`
* `Papers.arxiv_2201_09843.isPerturbedPeriodicSol_greenIntegral`
* `Papers.arxiv_2201_09843.eqOn_greenIntegral_of_isPerturbedPeriodicSol`
* `Papers.arxiv_2201_09843.eq_greenFun_of_isGreenKernel`

## Source correspondence

- Source preprint: `arXiv:2201.09843v1` (Cabada, López-Somoza, Yousfi).
- Spectrum of `\eqref{eg}` (`Cabada-Somoza-Yousfi.tex:273-288`):
  `isPerturbedPeriodicSol_hom_unique_iff`, `isPerturbedPeriodicSol_greenIntegral`,
  `eqOn_greenIntegral_of_isPerturbedPeriodicSol`, `eq_greenFun_of_isGreenKernel`.

## Formalization Notes

None.
-/

open Set intervalIntegral Topology

namespace Papers.arxiv_2201_09843

/-! ### 1. Second-Order ODE IVP Uniqueness and Regularity Helpers -/

/-- Second-order IVP uniqueness on `Icc a b`: if `u'' + M u = 0` on `Icc a b` with
`u(t₀) = u'(t₀) = 0` at `t₀ ∈ Icc a b`, then `u = 0` on `Icc a b`. -/
private theorem eqOn_zero_of_ode_ivp {M a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    {u u' : ℝ → ℝ}
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (u' t) (Icc a b) t)
    (hu' : ∀ t ∈ Icc a b, HasDerivWithinAt u' (-M * u t) (Icc a b) t)
    (h0 : u t₀ = 0) (h1 : u' t₀ = 0) :
    EqOn u 0 (Icc a b) := by
  set C : ℝ := |1 - M| + 1
  have hE_deriv : ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun x ↦ u x ^ 2 + u' x ^ 2)
        (2 * (1 - M) * u t * u' t) (Icc a b) t := fun t ht ↦ by
    convert ((hu t ht).pow 2).add ((hu' t ht).pow 2) using 1; ring
  have hE_abs : ∀ t : ℝ, |2 * (1 - M) * u t * u' t| ≤ |1 - M| * (u t ^ 2 + u' t ^ 2) := fun t ↦ by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [sq_nonneg (|u t| - |u' t|), sq_abs (u t), sq_abs (u' t), abs_nonneg (1 - M)]
  intro t ht
  have hE_zero : u t ^ 2 + u' t ^ 2 = 0 := by
    rcases le_total t₀ t with hle | hle
    · have hsub : Icc t₀ b ⊆ Icc a b := Icc_subset_Icc_left ht₀.1
      have hg_deriv : ∀ x ∈ Icc t₀ b,
          HasDerivWithinAt (fun y ↦ Real.exp (-C * y) * (u y ^ 2 + u' y ^ 2))
            (Real.exp (-C * x) * (2 * (1 - M) * u x * u' x - C * (u x ^ 2 + u' x ^ 2)))
            (Icc t₀ b) x := fun x hx ↦ by
        have he : HasDerivWithinAt (fun y ↦ Real.exp (-C * y)) (-C * Real.exp (-C * x))
            (Icc t₀ b) x := by
          have hlin : HasDerivAt (fun y ↦ -C * y) (-C) x := by
            simpa using (hasDerivAt_id x).const_mul (-C)
          convert hlin.exp.hasDerivWithinAt (s := Icc t₀ b) using 1; ring
        convert he.mul ((hE_deriv x (hsub hx)).mono hsub) using 1; ring
      have hanti : AntitoneOn (fun y ↦ Real.exp (-C * y) * (u y ^ 2 + u' y ^ 2)) (Icc t₀ b) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ b)
        · exact fun x hx ↦ (hg_deriv x hx).continuousWithinAt
        · exact fun x hx ↦ (hg_deriv x (interior_subset hx)).mono interior_subset
        · intro x _
          have hb : 2 * (1 - M) * u x * u' x ≤ C * (u x ^ 2 + u' x ^ 2) := by
            have := (le_abs_self _).trans (hE_abs x)
            nlinarith [sq_nonneg (u x), sq_nonneg (u' x)]
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hb)
      have hval : Real.exp (-C * t) * (u t ^ 2 + u' t ^ 2) ≤
          Real.exp (-C * t₀) * (u t₀ ^ 2 + u' t₀ ^ 2) :=
        hanti ⟨le_rfl, ht₀.2⟩ ⟨hle, ht.2⟩ hle
      rw [h0, h1] at hval
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero]
        at hval
      have hle0 : u t ^ 2 + u' t ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hval (Real.exp_pos _)
      nlinarith [sq_nonneg (u t), sq_nonneg (u' t)]
    · have hsub : Icc a t₀ ⊆ Icc a b := Icc_subset_Icc_right ht₀.2
      have hg_deriv : ∀ x ∈ Icc a t₀,
          HasDerivWithinAt (fun y ↦ Real.exp (C * y) * (u y ^ 2 + u' y ^ 2))
            (Real.exp (C * x) * (C * (u x ^ 2 + u' x ^ 2) + 2 * (1 - M) * u x * u' x))
            (Icc a t₀) x := fun x hx ↦ by
        have he : HasDerivWithinAt (fun y ↦ Real.exp (C * y)) (C * Real.exp (C * x))
            (Icc a t₀) x := by
          have hlin : HasDerivAt (fun y ↦ C * y) C x := by
            simpa using (hasDerivAt_id x).const_mul C
          convert hlin.exp.hasDerivWithinAt (s := Icc a t₀) using 1; ring
        convert he.mul ((hE_deriv x (hsub hx)).mono hsub) using 1; ring
      have hmono : MonotoneOn (fun y ↦ Real.exp (C * y) * (u y ^ 2 + u' y ^ 2)) (Icc a t₀) := by
        apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a t₀)
        · exact fun x hx ↦ (hg_deriv x hx).continuousWithinAt
        · exact fun x hx ↦ (hg_deriv x (interior_subset hx)).mono interior_subset
        · intro x _
          have hb : -C * (u x ^ 2 + u' x ^ 2) ≤ 2 * (1 - M) * u x * u' x := by
            have := neg_le_of_abs_le (hE_abs x)
            nlinarith [sq_nonneg (u x), sq_nonneg (u' x)]
          exact mul_nonneg (Real.exp_pos _).le (by linarith)
      have hval : Real.exp (C * t) * (u t ^ 2 + u' t ^ 2) ≤
          Real.exp (C * t₀) * (u t₀ ^ 2 + u' t₀ ^ 2) :=
        hmono ⟨ht.1, hle⟩ ⟨ht₀.1, le_rfl⟩ hle
      rw [h0, h1] at hval
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero]
        at hval
      have hle0 : u t ^ 2 + u' t ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hval (Real.exp_pos _)
      nlinarith [sq_nonneg (u t), sq_nonneg (u' t)]
  change u t = 0
  nlinarith [sq_nonneg (u t), sq_nonneg (u' t)]

/-- Every solution of `u'' + M u = 0` on `[0, 1]` is an explicit linear combination of the
canonical fundamental basis. -/
private theorem eqOn_fundamental_of_hom_ode {M : ℝ} {u : ℝ → ℝ}
    (hc : ContDiffOn ℝ 2 u (Icc 0 1))
    (hode : ∀ t ∈ Icc (0 : ℝ) 1, iteratedDerivWithin 2 u (Icc 0 1) t + M * u t = 0) :
    (0 < M → ∀ t ∈ Icc (0 : ℝ) 1,
      u t = u 0 * Real.cos (Real.sqrt M * t) +
        (derivWithin u (Icc 0 1) 0 / Real.sqrt M) * Real.sin (Real.sqrt M * t)) ∧
    (M < 0 → ∀ t ∈ Icc (0 : ℝ) 1,
      u t = u 0 * Real.cosh (Real.sqrt (-M) * t) +
        (derivWithin u (Icc 0 1) 0 / Real.sqrt (-M)) * Real.sinh (Real.sqrt (-M) * t)) ∧
    (M = 0 → ∀ t ∈ Icc (0 : ℝ) 1,
      u t = u 0 + derivWithin u (Icc 0 1) 0 * t) := by
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hc1 : ContDiffOn ℝ 1 (derivWithin u (Icc 0 1)) (Icc 0 1) :=
    ((contDiffOn_succ_iff_derivWithin (n := 1) hud).mp hc).2.2
  have hu_d : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt u (derivWithin u (Icc 0 1) t) (Icc 0 1) t := fun t ht ↦
    (hc.differentiableOn (by decide) t ht).hasDerivWithinAt
  have hu'_d : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (derivWithin u (Icc 0 1)) (-M * u t) (Icc 0 1) t := fun t ht ↦ by
    have hd := (hc1.differentiableOn (by decide) t ht).hasDerivWithinAt
    have h2eq : derivWithin (derivWithin u (Icc 0 1)) (Icc 0 1) t =
        iteratedDerivWithin 2 u (Icc 0 1) t := by
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
    rw [h2eq] at hd
    have hval : iteratedDerivWithin 2 u (Icc 0 1) t = -M * u t := by linarith [hode t ht]
    rwa [hval] at hd
  refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_, fun h0 ↦ ?_⟩
  · set m := Real.sqrt M
    have hm : 0 < m := Real.sqrt_pos.mpr hpos
    have hsq : m ^ 2 = M := Real.sq_sqrt hpos.le
    set a := u 0
    set b := derivWithin u (Icc 0 1) 0 / m
    set v : ℝ → ℝ := fun t ↦ a * Real.cos (m * t) + b * Real.sin (m * t)
    set v' : ℝ → ℝ := fun t ↦ -a * m * Real.sin (m * t) + b * m * Real.cos (m * t)
    have hv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt v (v' t) (Icc 0 1) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun x ↦ m * x) m t := by simpa using (hasDerivAt_id t).const_mul m
      convert ((hlin.cos.const_mul a).add (hlin.sin.const_mul b)).hasDerivWithinAt (s := Icc 0 1)
        using 1; ring
    have hv' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt v' (-M * v t) (Icc 0 1) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun x ↦ m * x) m t := by simpa using (hasDerivAt_id t).const_mul m
      convert ((hlin.sin.const_mul (-a * m)).add (hlin.cos.const_mul (b * m))).hasDerivWithinAt
        (s := Icc 0 1) using 1
      dsimp only [v]; rw [← hsq]; ring
    have hdiff := eqOn_zero_of_ode_ivp (M := M) (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
      (u := fun t ↦ u t - v t) (u' := fun t ↦ derivWithin u (Icc 0 1) t - v' t)
      (fun t ht ↦ (hu_d t ht).sub (hv t ht))
      (fun t ht ↦ by convert (hu'_d t ht).sub (hv' t ht) using 1; ring)
      (by simp [v, a])
      (by simp [v', b, div_mul_cancel₀ _ hm.ne'])
    intro t ht
    exact sub_eq_zero.mp (hdiff ht)
  · set m := Real.sqrt (-M)
    have hm : 0 < m := Real.sqrt_pos.mpr (by linarith)
    have hsq : m ^ 2 = -M := Real.sq_sqrt (by linarith)
    set a := u 0
    set b := derivWithin u (Icc 0 1) 0 / m
    set v : ℝ → ℝ := fun t ↦ a * Real.cosh (m * t) + b * Real.sinh (m * t)
    set v' : ℝ → ℝ := fun t ↦ a * m * Real.sinh (m * t) + b * m * Real.cosh (m * t)
    have hv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt v (v' t) (Icc 0 1) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun x ↦ m * x) m t := by simpa using (hasDerivAt_id t).const_mul m
      convert ((hlin.cosh.const_mul a).add (hlin.sinh.const_mul b)).hasDerivWithinAt (s := Icc 0 1)
        using 1; ring
    have hv' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt v' (-M * v t) (Icc 0 1) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun x ↦ m * x) m t := by simpa using (hasDerivAt_id t).const_mul m
      convert ((hlin.sinh.const_mul (a * m)).add (hlin.cosh.const_mul (b * m))).hasDerivWithinAt
        (s := Icc 0 1) using 1
      dsimp only [v]; linear_combination (-a * Real.cosh (m * t) - b * Real.sinh (m * t)) * hsq
    have hdiff := eqOn_zero_of_ode_ivp (M := M) (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
      (u := fun t ↦ u t - v t) (u' := fun t ↦ derivWithin u (Icc 0 1) t - v' t)
      (fun t ht ↦ (hu_d t ht).sub (hv t ht))
      (fun t ht ↦ by convert (hu'_d t ht).sub (hv' t ht) using 1; ring)
      (by simp [v, a])
      (by simp [v', b, div_mul_cancel₀ _ hm.ne'])
    intro t ht
    exact sub_eq_zero.mp (hdiff ht)
  · subst h0
    set a := u 0
    set b := derivWithin u (Icc 0 1) 0
    set v : ℝ → ℝ := fun t ↦ a + b * t
    set v' : ℝ → ℝ := fun _ ↦ b
    have hv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt v (v' t) (Icc 0 1) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun x ↦ a + b * x) b t := by
        convert ((hasDerivAt_const t a).add ((hasDerivAt_id t).const_mul b)).congr_deriv
          (by ring) using 1
        ext x; simp
      exact hlin.hasDerivWithinAt
    have hv' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt v' (-(0 : ℝ) * v t) (Icc 0 1) t := fun t _ ↦ by
      simpa [v'] using hasDerivWithinAt_const t (Icc (0 : ℝ) 1) b
    have hdiff := eqOn_zero_of_ode_ivp (M := 0) (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
      (u := fun t ↦ u t - v t) (u' := fun t ↦ derivWithin u (Icc 0 1) t - v' t)
      (fun t ht ↦ (hu_d t ht).sub (hv t ht))
      (fun t ht ↦ by convert (hu'_d t ht).sub (hv' t ht) using 1; ring)
      (by simp [v, a])
      (by simp [v', b])
    intro t ht
    exact sub_eq_zero.mp (hdiff ht)

private theorem contDiffOn_two_Icc_of_hasDerivWithinAt {u u' u'' : ℝ → ℝ}
    (hu' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (u' t) (Icc 0 1) t)
    (hu'' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u' (u'' t) (Icc 0 1) t)
    (hcu'' : ContinuousOn u'' (Icc 0 1)) :
    ContDiffOn ℝ 2 u (Icc 0 1) ∧
      EqOn (derivWithin u (Icc 0 1)) u' (Icc 0 1) ∧
      EqOn (iteratedDerivWithin 2 u (Icc 0 1)) u'' (Icc 0 1) := by
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hdu : EqOn (derivWithin u (Icc 0 1)) u' (Icc 0 1) := fun t ht ↦
    (hu' t ht).derivWithin (hud t ht)
  have hdu2 : EqOn (iteratedDerivWithin 2 u (Icc 0 1)) u'' (Icc 0 1) := fun t ht ↦ by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, derivWithin_congr hdu (hdu ht)]
    exact (hu'' t ht).derivWithin (hud t ht)
  have hc2 : ContDiffOn ℝ 2 u (Icc 0 1) := by
    have h2 : (2 : WithTop ℕ∞) = 1 + 1 := rfl
    have h1 : (1 : WithTop ℕ∞) = 0 + 1 := rfl
    rw [h2, contDiffOn_succ_iff_derivWithin hud]
    refine ⟨fun t ht ↦ (hu' t ht).differentiableWithinAt, by simp, ?_⟩
    rw [h1, contDiffOn_succ_iff_derivWithin hud]
    refine ⟨fun t ht ↦ (hu'' t ht).differentiableWithinAt.congr hdu (hdu ht), by simp, ?_⟩
    rw [contDiffOn_zero]
    exact hcu''.congr fun t ht ↦ by
      have h2eq : derivWithin (derivWithin u (Icc 0 1)) (Icc 0 1) t =
          iteratedDerivWithin 2 u (Icc 0 1) t := by
        rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
      exact h2eq.trans (hdu2 ht)
  exact ⟨hc2, hdu, hdu2⟩

private theorem isPerturbedPeriodicSol_cos_resonance {k : ℕ} (hk : 1 ≤ k) (δ₁ δ₂ : ℝ) :
    IsPerturbedPeriodicSol (4 * (k : ℝ) ^ 2 * Real.pi ^ 2) δ₁ δ₂ 0
      (fun t ↦ Real.cos (2 * (k : ℝ) * Real.pi * t)) := by
  set w : ℝ := 2 * (k : ℝ) * Real.pi
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hw : w ≠ 0 := by positivity
  have hw2 : w ^ 2 = 4 * (k : ℝ) ^ 2 * Real.pi ^ 2 := by dsimp [w]; ring
  let u : ℝ → ℝ := fun t ↦ Real.cos (w * t)
  have hu' : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt u (-w * Real.sin (w * t)) (Icc 0 1) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun x ↦ w * x) w t := by simpa using (hasDerivAt_id t).const_mul w
    convert hlin.cos.hasDerivWithinAt (s := Icc 0 1) using 1; ring
  have hu'' : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun x ↦ -w * Real.sin (w * x))
        (-(4 * (k : ℝ) ^ 2 * Real.pi ^ 2) * u t) (Icc 0 1) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun x ↦ w * x) w t := by simpa using (hasDerivAt_id t).const_mul w
    convert (hlin.sin.const_mul (-w)).hasDerivWithinAt (s := Icc 0 1) using 1
    dsimp [u]; rw [← hw2]; ring
  have ⟨hc2, hdu, hdu2⟩ := contDiffOn_two_Icc_of_hasDerivWithinAt hu' hu'' (by fun_prop)
  have hsin1 : Real.sin (w * 1) = 0 := by
    have : w * 1 = ((2 * k : ℕ) : ℝ) * Real.pi := by push_cast; dsimp [w]; ring
    rw [this, Real.sin_nat_mul_pi]
  have hcos1 : Real.cos (w * 1) = 1 := by
    have : w * 1 = (k : ℝ) * (2 * Real.pi) := by dsimp [w]; ring
    rw [this, Real.cos_nat_mul_two_pi]
  have hint : ∫ s in (0 : ℝ)..1, u s = 0 := by
    have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun y ↦ Real.sin (w * y) / w) (u x) x :=
      fun x _ ↦ by
        have hlin : HasDerivAt (fun y ↦ w * y) w x := by simpa using (hasDerivAt_id x).const_mul w
        convert hlin.sin.div_const w using 1; dsimp [u]; field_simp
    have hcu : Continuous u := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcu.intervalIntegrable _ _)]
    rw [hsin1]; simp
  rw [isPerturbedPeriodicSol_iff]
  refine ⟨hc2, fun t ht ↦ ?_, ?_, ?_⟩
  · rw [hdu2 ht, ← hw2]; dsimp [u]; simp
  · rw [hint, hcos1]; simp
  · rw [hint, hdu ⟨le_rfl, zero_le_one⟩, hdu ⟨zero_le_one, le_rfl⟩]; dsimp only; rw [hsin1]; simp

/-! ### 2. Spectrum Characterization of the Perturbed Periodic BVP -/

/-- Spectrum characterization of the perturbed periodic BVP: the homogeneous problem has only the
zero solution on `[0, 1]` if and only if `IsNonResonant M δ₂`. -/
public theorem isPerturbedPeriodicSol_hom_unique_iff (M δ₁ δ₂ : ℝ) :
    (∀ u, IsPerturbedPeriodicSol M δ₁ δ₂ 0 u → EqOn u 0 (Icc 0 1)) ↔ IsNonResonant M δ₂ := by
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  constructor
  · intro huniq
    rw [isNonResonant_iff]
    refine ⟨?_, fun k hk hM ↦ ?_⟩
    · intro hEq
      rw [hEq] at huniq
      by_cases hM : M = 0
      · subst hM
        let u : ℝ → ℝ := fun t ↦ 1 - δ₁ * (t - 1 / 2)
        have hu' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (-δ₁) (Icc 0 1) t := fun t _ ↦ by
          have h := (hasDerivAt_const t (1 : ℝ)).sub
            (((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).const_mul δ₁)
          exact ((h.hasDerivWithinAt (s := Icc 0 1)).congr_deriv (by ring)).congr
            (fun _ _ ↦ rfl) rfl
        have hu'' : ∀ t ∈ Icc (0 : ℝ) 1,
            HasDerivWithinAt (fun _ : ℝ ↦ -δ₁) 0 (Icc 0 1) t := fun t _ ↦
          hasDerivWithinAt_const t (Icc 0 1) (-δ₁)
        have ⟨hc2, hdu, hdu2⟩ := contDiffOn_two_Icc_of_hasDerivWithinAt hu' hu'' continuousOn_const
        have hint : ∫ s in (0 : ℝ)..1, u s = 1 := by
          have hd : ∀ x ∈ uIcc (0 : ℝ) 1,
              HasDerivAt (fun y ↦ y - δ₁ * (y ^ 2 / 2 - y / 2)) (u x) x := fun x _ ↦ by
            have h := (hasDerivAt_id x).sub
              ((((hasDerivAt_pow 2 x).div_const 2).sub
                ((hasDerivAt_id x).div_const 2)).const_mul δ₁)
            convert h using 1
            · ext y; simp
            · dsimp [u]; norm_num
          have hcu : Continuous u := by fun_prop
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcu.intervalIntegrable _ _)]
          ring
        have hsol : IsPerturbedPeriodicSol 0 δ₁ 0 0 u := by
          rw [isPerturbedPeriodicSol_iff]
          refine ⟨hc2, fun t ht ↦ ?_, ?_, ?_⟩
          · rw [hdu2 ht]; simp
          · rw [hint]; dsimp [u]; ring
          · rw [hdu ⟨le_rfl, zero_le_one⟩, hdu ⟨zero_le_one, le_rfl⟩]; ring
        have hzero := huniq u hsol (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc 0 1)
        dsimp [u] at hzero; norm_num at hzero
      · by_cases hP : IsPeriodicNonResonant M
        · let u : ℝ → ℝ := fun t ↦ δ₁ * omega1 M t + M * omega2 M t
          have hu' : ∀ t ∈ Icc (0 : ℝ) 1,
              HasDerivWithinAt u (-M * δ₁ * omega2 M t + M * omega1 M t) (Icc 0 1) t :=
            fun t _ ↦ by
              have h1 := (hasDerivAt_omega1 hM t).const_mul δ₁
              have h2 := (hasDerivAt_omega2 hM t).const_mul M
              convert (h1.add h2).hasDerivWithinAt (s := Icc 0 1) using 1; ring
          have hu'' : ∀ t ∈ Icc (0 : ℝ) 1,
              HasDerivWithinAt (fun x ↦ -M * δ₁ * omega2 M x + M * omega1 M x) (-M * u t)
                (Icc 0 1) t := fun t _ ↦ by
            have h1 := (hasDerivAt_omega2 hM t).const_mul (-M * δ₁)
            have h2 := (hasDerivAt_omega1 hM t).const_mul M
            convert (h1.add h2).hasDerivWithinAt (s := Icc 0 1) using 1; dsimp [u]; ring
          have hcont1 : Continuous (omega1 M) :=
            continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_omega1 hM t).continuousAt
          have hcont2 : Continuous (omega2 M) :=
            continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_omega2 hM t).continuousAt
          have ⟨hc2, hdu, hdu2⟩ := contDiffOn_two_Icc_of_hasDerivWithinAt hu' hu''
            (continuous_const.mul ((continuous_const.mul hcont1).add
              (continuous_const.mul hcont2))).continuousOn
          have hint : ∫ s in (0 : ℝ)..1, u s = 1 := by
            dsimp [u]
            rw [intervalIntegral.integral_add
              (f := fun s ↦ δ₁ * omega1 M s) (g := fun s ↦ M * omega2 M s)
              ((continuous_const.mul hcont1).intervalIntegrable _ _)
              ((continuous_const.mul hcont2).intervalIntegrable _ _),
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
              integral_omega1_eq_zero, integral_omega2_eq_inv hP]
            field_simp; ring
          have h2sym : omega2 M 1 = omega2 M 0 := by simpa using omega2_symm M 0
          have hsol : IsPerturbedPeriodicSol M δ₁ M 0 u := by
            rw [isPerturbedPeriodicSol_iff]
            refine ⟨hc2, fun t ht ↦ ?_, ?_, ?_⟩
            · rw [hdu2 ht]; simp
            · rw [hint]; dsimp [u]; rw [omega1_zero hP, omega1_one hP, h2sym]; ring
            · rw [hint, hdu ⟨le_rfl, zero_le_one⟩, hdu ⟨zero_le_one, le_rfl⟩]
              dsimp only; rw [omega1_zero hP, omega1_one hP, h2sym]; ring
          have hzero := huniq u hsol
          have hint0 : ∫ s in (0 : ℝ)..1, u s = 0 := by
            have : EqOn u (fun _ ↦ 0) (uIcc 0 1) := by rwa [uIcc_of_le zero_le_one]
            rw [intervalIntegral.integral_congr this]; simp
          linarith
        · rw [isPeriodicNonResonant_iff] at hP
          push Not at hP
          rcases hP with ⟨k, hMk⟩
          have hk : 1 ≤ k := Nat.pos_of_ne_zero fun h ↦ hM (by simpa [h] using hMk)
          have hsol : IsPerturbedPeriodicSol M δ₁ M 0
              (fun t ↦ Real.cos (2 * (k : ℝ) * Real.pi * t)) :=
            hMk ▸ isPerturbedPeriodicSol_cos_resonance hk δ₁ M
          have h0 := huniq (fun t ↦ Real.cos (2 * (k : ℝ) * Real.pi * t)) hsol
            ⟨le_rfl, zero_le_one⟩
          simp at h0
    · rw [hM] at huniq
      have hsol := isPerturbedPeriodicSol_cos_resonance hk δ₁ δ₂
      have h0 := huniq _ hsol ⟨le_rfl, zero_le_one⟩
      simp at h0
  · intro hNR u hsol
    rw [isNonResonant_iff] at hNR
    rw [isPerturbedPeriodicSol_iff] at hsol
    rcases hsol with ⟨hc, hode, hbc1, hbc2⟩
    have hc1 : ContDiffOn ℝ 1 (derivWithin u (Icc 0 1)) (Icc 0 1) :=
      ((contDiffOn_succ_iff_derivWithin (n := 1) hud).mp hc).2.2
    have hode' : ∀ t ∈ Icc (0 : ℝ) 1, iteratedDerivWithin 2 u (Icc 0 1) t + M * u t = 0 := hode
    have hi1 : IntervalIntegrable (fun t ↦ iteratedDerivWithin 2 u (Icc 0 1) t)
        MeasureTheory.volume 0 1 := by
      have hcont : ContinuousOn (fun t ↦ -M * u t) (Icc 0 1) :=
        continuousOn_const.mul hc.continuousOn
      have hcongr : EqOn (fun t ↦ iteratedDerivWithin 2 u (Icc 0 1) t)
          (fun t ↦ -M * u t) (Icc 0 1) := fun t ht ↦ by linarith [hode' t ht]
      exact (hcont.congr hcongr).intervalIntegrable_of_Icc zero_le_one
    have hint_ode : (∫ t in (0 : ℝ)..1, iteratedDerivWithin 2 u (Icc 0 1) t) +
        M * ∫ t in (0 : ℝ)..1, u t = 0 := by
      have hi2 : IntervalIntegrable (fun t ↦ M * u t) MeasureTheory.volume 0 1 :=
        (continuousOn_const.mul hc.continuousOn).intervalIntegrable_of_Icc zero_le_one
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi1 hi2]
      have hzero : EqOn (fun t ↦ iteratedDerivWithin 2 u (Icc 0 1) t + M * u t) 0 (uIcc 0 1) := by
        rw [uIcc_of_le zero_le_one]; exact hode'
      rw [intervalIntegral.integral_congr hzero]; simp
    have hftc : ∫ t in (0 : ℝ)..1, iteratedDerivWithin 2 u (Icc 0 1) t =
        derivWithin u (Icc 0 1) 1 - derivWithin u (Icc 0 1) 0 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc1.continuousOn
      · intro x hx
        have hd := (hc1.differentiableOn (by decide) x (Ioo_subset_Icc_self hx)).hasDerivWithinAt
        have hd' := (hd.mono Ioo_subset_Icc_self).hasDerivAt (Ioo_mem_nhds hx.1 hx.2)
        have h2eq : derivWithin (derivWithin u (Icc 0 1)) (Icc 0 1) x =
            iteratedDerivWithin 2 u (Icc 0 1) x := by
          rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
        rw [← h2eq]; exact hd'
      · exact hi1
    have hint_zero : ∫ s in (0 : ℝ)..1, u s = 0 := by
      have hprod : (M - δ₂) * ∫ s in (0 : ℝ)..1, u s = 0 := by linarith [hint_ode, hftc, hbc2]
      exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hNR.1.symm)
    rw [hint_zero, mul_zero] at hbc1 hbc2
    have hfund := eqOn_fundamental_of_hom_ode hc hode'
    rcases lt_trichotomy M 0 with hneg | rfl | hpos
    · set m := Real.sqrt (-M)
      have hm : 0 < m := Real.sqrt_pos.mpr (by linarith)
      have hu_eq : EqOn u (fun t ↦ u 0 * Real.cosh (m * t) +
          (derivWithin u (Icc 0 1) 0 / m) * Real.sinh (m * t)) (Icc 0 1) := hfund.2.1 hneg
      have hdu_eq : EqOn (derivWithin u (Icc 0 1))
          (fun t ↦ u 0 * m * Real.sinh (m * t) + derivWithin u (Icc 0 1) 0 * Real.cosh (m * t))
          (Icc 0 1) := fun t ht ↦ by
        rw [derivWithin_congr hu_eq (hu_eq ht)]
        have hlin : HasDerivAt (fun x ↦ m * x) m t := by simpa using (hasDerivAt_id t).const_mul m
        have h3 := ((hlin.cosh.const_mul (u 0)).add
          (hlin.sinh.const_mul (derivWithin u (Icc 0 1) 0 / m))).hasDerivWithinAt (s := Icc 0 1)
        convert h3.derivWithin (hud t ht) using 1
        have hm0 : m ≠ 0 := hm.ne'
        field_simp
      have heq1 : u 0 * (Real.cosh m - 1) + (derivWithin u (Icc 0 1) 0 / m) * Real.sinh m = 0 := by
        have h1 := hu_eq ⟨zero_le_one, le_rfl⟩
        simp only [mul_one] at h1; linarith [hbc1]
      have heq2 : u 0 * m * Real.sinh m + derivWithin u (Icc 0 1) 0 * (Real.cosh m - 1) = 0 := by
        have h1 := hdu_eq ⟨zero_le_one, le_rfl⟩
        simp only [mul_one] at h1; linarith [hbc2]
      have hcosh : 1 < Real.cosh m := Real.one_lt_cosh.mpr hm.ne'
      have hdet : (Real.cosh m - 1) ^ 2 - Real.sinh m ^ 2 = 2 * (1 - Real.cosh m) := by
        nlinarith [Real.cosh_sq_sub_sinh_sq m]
      have hdet_ne : 2 * (1 - Real.cosh m) ≠ 0 := by linarith
      have hm0 : m ≠ 0 := hm.ne'
      have h1' : u 0 * m * (Real.cosh m - 1) + derivWithin u (Icc 0 1) 0 * Real.sinh m = 0 := by
        have hmul := congrArg (· * m) heq1
        simp only [zero_mul] at hmul
        have : (u 0 * (Real.cosh m - 1) + derivWithin u (Icc 0 1) 0 / m * Real.sinh m) * m =
            u 0 * m * (Real.cosh m - 1) + derivWithin u (Icc 0 1) 0 * Real.sinh m := by
          field_simp
        linarith
      have hu0 : u 0 = 0 := by
        have hcomb : m * (u 0 * ((Real.cosh m - 1) ^ 2 - Real.sinh m ^ 2)) = 0 := by
          have : m * (u 0 * ((Real.cosh m - 1) ^ 2 - Real.sinh m ^ 2)) =
              (Real.cosh m - 1) * (u 0 * m * (Real.cosh m - 1) +
                derivWithin u (Icc 0 1) 0 * Real.sinh m) -
              Real.sinh m * (u 0 * m * Real.sinh m +
                derivWithin u (Icc 0 1) 0 * (Real.cosh m - 1)) := by ring
          rw [this, h1', heq2]; ring
        have hcomb' := (mul_eq_zero.mp hcomb).resolve_left hm0
        rw [hdet] at hcomb'
        exact (mul_eq_zero.mp hcomb').resolve_right hdet_ne
      have hdu0 : derivWithin u (Icc 0 1) 0 = 0 := by
        rw [hu0] at h1'
        simp only [zero_mul, zero_add] at h1'
        exact (mul_eq_zero.mp h1').resolve_right (Real.sinh_pos_iff.mpr hm).ne'
      intro t ht
      rw [hu_eq ht, hu0, hdu0]; simp
    · have hu_eq : EqOn u (fun t ↦ u 0 + derivWithin u (Icc 0 1) 0 * t) (Icc 0 1) :=
        hfund.2.2 rfl
      have h1 := hu_eq ⟨zero_le_one, le_rfl⟩
      have hb : derivWithin u (Icc 0 1) 0 = 0 := by linarith [hbc1, h1]
      have ha : u 0 = 0 := by
        have hcongr : EqOn u (fun _ ↦ u 0) (uIcc 0 1) := by
          rw [uIcc_of_le zero_le_one]
          intro t ht; rw [hu_eq ht, hb]; ring
        rw [intervalIntegral.integral_congr hcongr] at hint_zero
        simpa using hint_zero
      intro t ht
      rw [hu_eq ht, ha, hb]; simp
    · set m := Real.sqrt M
      have hm : 0 < m := Real.sqrt_pos.mpr hpos
      have hsq : m ^ 2 = M := Real.sq_sqrt hpos.le
      have hsin_half : Real.sin (m / 2) ≠ 0 := by
        apply sin_half_ne_zero_of_isNonResonant hm
        rw [hsq, isNonResonant_iff]
        exact hNR
      have hu_eq : EqOn u (fun t ↦ u 0 * Real.cos (m * t) +
          (derivWithin u (Icc 0 1) 0 / m) * Real.sin (m * t)) (Icc 0 1) := hfund.1 hpos
      have hdu_eq : EqOn (derivWithin u (Icc 0 1))
          (fun t ↦ -u 0 * m * Real.sin (m * t) + derivWithin u (Icc 0 1) 0 * Real.cos (m * t))
          (Icc 0 1) := fun t ht ↦ by
        rw [derivWithin_congr hu_eq (hu_eq ht)]
        have hlin : HasDerivAt (fun x ↦ m * x) m t := by simpa using (hasDerivAt_id t).const_mul m
        have h3 := ((hlin.cos.const_mul (u 0)).add
          (hlin.sin.const_mul (derivWithin u (Icc 0 1) 0 / m))).hasDerivWithinAt (s := Icc 0 1)
        convert h3.derivWithin (hud t ht) using 1
        have hm0 : m ≠ 0 := hm.ne'
        field_simp
      have heq1 : u 0 * (Real.cos m - 1) + (derivWithin u (Icc 0 1) 0 / m) * Real.sin m = 0 := by
        have h1 := hu_eq ⟨zero_le_one, le_rfl⟩
        simp only [mul_one] at h1; linarith [hbc1]
      have heq2 : -u 0 * m * Real.sin m + derivWithin u (Icc 0 1) 0 * (Real.cos m - 1) = 0 := by
        have h1 := hdu_eq ⟨zero_le_one, le_rfl⟩
        simp only [mul_one] at h1; linarith [hbc2]
      have hdet : (Real.cos m - 1) ^ 2 + Real.sin m ^ 2 = 4 * Real.sin (m / 2) ^ 2 := by
        have hcosm : Real.cos m = 1 - 2 * Real.sin (m / 2) ^ 2 := by
          have h := Real.cos_two_mul' (m / 2)
          have h2 : 2 * (m / 2) = m := by ring
          rw [h2] at h; nlinarith [Real.sin_sq_add_cos_sq (m / 2)]
        nlinarith [Real.sin_sq_add_cos_sq m]
      have hdet_ne : 4 * Real.sin (m / 2) ^ 2 ≠ 0 := by positivity
      have hm0 : m ≠ 0 := hm.ne'
      have h1' : u 0 * m * (Real.cos m - 1) + derivWithin u (Icc 0 1) 0 * Real.sin m = 0 := by
        have hmul := congrArg (· * m) heq1
        simp only [zero_mul] at hmul
        have : (u 0 * (Real.cos m - 1) + derivWithin u (Icc 0 1) 0 / m * Real.sin m) * m =
            u 0 * m * (Real.cos m - 1) + derivWithin u (Icc 0 1) 0 * Real.sin m := by
          field_simp
        linarith
      have hu0 : u 0 = 0 := by
        have hcomb : m * (u 0 * ((Real.cos m - 1) ^ 2 + Real.sin m ^ 2)) = 0 := by
          have : m * (u 0 * ((Real.cos m - 1) ^ 2 + Real.sin m ^ 2)) =
              (Real.cos m - 1) * (u 0 * m * (Real.cos m - 1) +
                derivWithin u (Icc 0 1) 0 * Real.sin m) -
              Real.sin m * (-u 0 * m * Real.sin m +
                derivWithin u (Icc 0 1) 0 * (Real.cos m - 1)) := by ring
          rw [this, h1', heq2]; ring
        have hcomb' := (mul_eq_zero.mp hcomb).resolve_left hm0
        rw [hdet] at hcomb'
        exact (mul_eq_zero.mp hcomb').resolve_right hdet_ne
      have hdu0 : derivWithin u (Icc 0 1) 0 = 0 := by
        rw [hu0] at h1' heq2
        simp only [zero_mul, neg_zero, zero_add] at h1' heq2
        have hcomb : derivWithin u (Icc 0 1) 0 * ((Real.cos m - 1) ^ 2 + Real.sin m ^ 2) = 0 := by
          have : derivWithin u (Icc 0 1) 0 * ((Real.cos m - 1) ^ 2 + Real.sin m ^ 2) =
              (Real.cos m - 1) * (derivWithin u (Icc 0 1) 0 * (Real.cos m - 1)) +
              Real.sin m * (derivWithin u (Icc 0 1) 0 * Real.sin m) := by ring
          rw [this, h1', heq2]; ring
        rw [hdet] at hcomb
        exact (mul_eq_zero.mp hcomb).resolve_right hdet_ne
      intro t ht
      rw [hu_eq ht, hu0, hdu0]; simp

/-! ### 3. Green's Integral Existence and Uniqueness -/

private theorem hasDerivWithinAt_integral_left_zero {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun x ↦ ∫ s in (0 : ℝ)..x, f s) (f t) (Icc 0 1) t := by
  let g : ℝ → ℝ := fun s ↦ f (Set.projIcc 0 1 zero_le_one s)
  have hg : Continuous g :=
    hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun s ↦
      (Set.projIcc 0 1 zero_le_one s).2
  have hg_eq : ∀ s ∈ Icc (0 : ℝ) 1, g s = f s := fun s hs ↦ by
    dsimp [g]; rw [Set.projIcc_of_mem zero_le_one hs]
  have hd : HasDerivWithinAt (fun x ↦ ∫ s in (0 : ℝ)..x, g s) (g t) (Icc 0 1) t :=
    (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).hasDerivWithinAt
  rw [hg_eq t ht] at hd
  refine hd.congr (fun x hx ↦ ?_) ?_
  · refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hx.1] at hs
    exact (hg_eq s ⟨hs.1, hs.2.trans hx.2⟩).symm
  · refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    exact (hg_eq s ⟨hs.1, hs.2.trans ht.2⟩).symm

private theorem hasDerivWithinAt_integral_right_one {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun x ↦ ∫ s in x..1, f s) (-f t) (Icc 0 1) t := by
  let g : ℝ → ℝ := fun s ↦ f (Set.projIcc 0 1 zero_le_one s)
  have hg : Continuous g :=
    hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun s ↦
      (Set.projIcc 0 1 zero_le_one s).2
  have hg_eq : ∀ s ∈ Icc (0 : ℝ) 1, g s = f s := fun s hs ↦ by
    dsimp [g]; rw [Set.projIcc_of_mem zero_le_one hs]
  have hd : HasDerivWithinAt (fun x ↦ ∫ s in x..1, g s) (-g t) (Icc 0 1) t :=
    (intervalIntegral.integral_hasDerivAt_left (hg.intervalIntegrable _ _)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).hasDerivWithinAt
  rw [hg_eq t ht] at hd
  refine hd.congr (fun x hx ↦ ?_) ?_
  · refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hx.2] at hs
    exact (hg_eq s ⟨hx.1.trans hs.1, hs.2⟩).symm
  · refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.2] at hs
    exact (hg_eq s ⟨ht.1.trans hs.1, hs.2⟩).symm

private theorem integral_const_add_sum_mul {σ : ℝ → ℝ} (hσ : ContinuousOn σ (Icc 0 1))
    (c : ℝ) (a : Fin 3 → ℝ) {b : Fin 3 → ℝ → ℝ} (hb : ∀ k, Continuous (b k)) :
    c * (∫ s in (0 : ℝ)..1, σ s) + ∑ k : Fin 3, a k * ∫ s in (0 : ℝ)..1, b k s * σ s =
      ∫ s in (0 : ℝ)..1, (c + ∑ k : Fin 3, a k * b k s) * σ s := by
  simp only [Fin.sum_univ_three]
  have hi0 : IntervalIntegrable (fun s ↦ c * σ s) MeasureTheory.volume 0 1 :=
    (hσ.intervalIntegrable_of_Icc zero_le_one).const_mul c
  have hik : ∀ k : Fin 3,
      IntervalIntegrable (fun s ↦ a k * (b k s * σ s)) MeasureTheory.volume 0 1 :=
    fun k ↦ (((hb k).continuousOn.mul hσ).intervalIntegrable_of_Icc zero_le_one).const_mul (a k)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hik 0) (hik 1),
    ← intervalIntegral.integral_add ((hik 0).add (hik 1)) (hik 2),
    ← intervalIntegral.integral_add hi0 (((hik 0).add (hik 1)).add (hik 2))]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  ring

/-- Unified BVP verification for any split Green's kernel
`K(t, s) = if s ≤ t then K₁(t, s) else K₂(t, s)` with separated smooth factors. -/
private theorem isPerturbedPeriodicSol_of_splitKernel {M δ₁ δ₂ : ℝ} {σ : ℝ → ℝ}
    (hσ : ContinuousOn σ (Icc 0 1))
    (c₀ c₀' c₀'' : ℝ → ℝ)
    (a₁ a₁' a₁'' a₂ a₂' a₂'' : Fin 3 → ℝ → ℝ)
    (b₁ b₂ : Fin 3 → ℝ → ℝ)
    (hc₀' : ∀ t, HasDerivAt c₀ (c₀' t) t)
    (hc₀'' : ∀ t, HasDerivAt c₀' (c₀'' t) t)
    (hc₀''_c : Continuous c₀'')
    (hc₀_ode : ∀ t, c₀'' t + M * c₀ t = 0)
    (ha₁' : ∀ k t, HasDerivAt (a₁ k) (a₁' k t) t)
    (ha₁'' : ∀ k t, HasDerivAt (a₁' k) (a₁'' k t) t)
    (ha₁''_c : ∀ k, Continuous (a₁'' k))
    (ha₁_ode : ∀ k t, a₁'' k t + M * a₁ k t = 0)
    (ha₂' : ∀ k t, HasDerivAt (a₂ k) (a₂' k t) t)
    (ha₂'' : ∀ k t, HasDerivAt (a₂' k) (a₂'' k t) t)
    (ha₂''_c : ∀ k, Continuous (a₂'' k))
    (ha₂_ode : ∀ k t, a₂'' k t + M * a₂ k t = 0)
    (hb₁ : ∀ k, Continuous (b₁ k))
    (hb₂ : ∀ k, Continuous (b₂ k))
    (hcont_diag : ∀ t, ∑ k : Fin 3, a₁ k t * b₁ k t = ∑ k : Fin 3, a₂ k t * b₂ k t)
    (hjump_diag : ∀ t, ∑ k : Fin 3, a₁' k t * b₁ k t - ∑ k : Fin 3, a₂' k t * b₂ k t = 1)
    (hbc_val : ∀ s, (c₀ 0 + ∑ k : Fin 3, a₂ k 0 * b₂ k s) -
        (c₀ 1 + ∑ k : Fin 3, a₁ k 1 * b₁ k s) = δ₁ / (M - δ₂))
    (hbc_der : ∀ s, (c₀' 0 + ∑ k : Fin 3, a₂' k 0 * b₂ k s) -
        (c₀' 1 + ∑ k : Fin 3, a₁' k 1 * b₁ k s) = δ₂ / (M - δ₂))
    (hint_u : ∫ t in (0 : ℝ)..1,
      (∫ s in (0 : ℝ)..1,
        (if s ≤ t then c₀ t + ∑ k : Fin 3, a₁ k t * b₁ k s
         else c₀ t + ∑ k : Fin 3, a₂ k t * b₂ k s) * σ s) =
      (1 / (M - δ₂)) * ∫ s in (0 : ℝ)..1, σ s) :
    IsPerturbedPeriodicSol M δ₁ δ₂ σ
      (fun t ↦ ∫ s in (0 : ℝ)..1,
        (if s ≤ t then c₀ t + ∑ k : Fin 3, a₁ k t * b₁ k s
         else c₀ t + ∑ k : Fin 3, a₂ k t * b₂ k s) * σ s) := by
  let K : ℝ → ℝ → ℝ := fun t s ↦
    if s ≤ t then c₀ t + ∑ k : Fin 3, a₁ k t * b₁ k s
    else c₀ t + ∑ k : Fin 3, a₂ k t * b₂ k s
  let u : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..1, K t s * σ s
  set I₀ : ℝ := ∫ s in (0 : ℝ)..1, σ s
  let L₁ : Fin 3 → ℝ → ℝ := fun k t ↦ ∫ s in (0 : ℝ)..t, b₁ k s * σ s
  let L₂ : Fin 3 → ℝ → ℝ := fun k t ↦ ∫ s in t..1, b₂ k s * σ s
  have hL₁_d : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (L₁ k) (b₁ k t * σ t) (Icc 0 1) t := fun k t ht ↦
    hasDerivWithinAt_integral_left_zero ((hb₁ k).continuousOn.mul hσ) ht
  have hL₂_d : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (L₂ k) (-(b₂ k t * σ t)) (Icc 0 1) t := fun k t ht ↦
    hasDerivWithinAt_integral_right_one ((hb₂ k).continuousOn.mul hσ) ht
  let v : ℝ → ℝ := fun t ↦
    c₀ t * I₀ + (∑ k : Fin 3, a₁ k t * L₁ k t) + ∑ k : Fin 3, a₂ k t * L₂ k t
  let v' : ℝ → ℝ := fun t ↦
    c₀' t * I₀ + (∑ k : Fin 3, a₁' k t * L₁ k t) + ∑ k : Fin 3, a₂' k t * L₂ k t
  let v'' : ℝ → ℝ := fun t ↦
    c₀'' t * I₀ + (∑ k : Fin 3, a₁'' k t * L₁ k t) + (∑ k : Fin 3, a₂'' k t * L₂ k t) + σ t
  have huv : EqOn u v (Icc 0 1) := by
    intro t ht
    have hK_cont : Continuous (fun s ↦ K t s) := by
      have heq : (fun s ↦ K t s) = fun s ↦
          c₀ t + (if s ≤ t then ∑ k : Fin 3, a₁ k t * b₁ k s
                  else ∑ k : Fin 3, a₂ k t * b₂ k s) := by
        ext s; dsimp [K]; split_ifs <;> rfl
      rw [heq]
      refine continuous_const.add (Continuous.if_le ?_ ?_ continuous_id continuous_const ?_)
      · simp only [Fin.sum_univ_three]; fun_prop
      · simp only [Fin.sum_univ_three]; fun_prop
      · intro s hst; rw [hst, hcont_diag t]
    have hi : IntervalIntegrable (fun s ↦ K t s * σ s) MeasureTheory.volume 0 1 :=
      (hK_cont.continuousOn.mul hσ).intervalIntegrable_of_Icc zero_le_one
    dsimp only [u, v, I₀, L₁, L₂]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hi.mono_set (by
        rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right ht.2))
      (hi.mono_set (by
        rw [uIcc_of_le ht.2, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left ht.1))]
    have h1 : (∫ s in (0 : ℝ)..t, K t s * σ s) =
        c₀ t * (∫ s in (0 : ℝ)..t, σ s) +
          ∑ k : Fin 3, a₁ k t * ∫ s in (0 : ℝ)..t, b₁ k s * σ s := by
      simp only [Fin.sum_univ_three]
      have hcongr : (∫ s in (0 : ℝ)..t, K t s * σ s) =
          ∫ s in (0 : ℝ)..t,
            (c₀ t * σ s + (a₁ 0 t * (b₁ 0 s * σ s) + a₁ 1 t * (b₁ 1 s * σ s) +
              a₁ 2 t * (b₁ 2 s * σ s))) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht.1] at hs
        dsimp only [K]
        split_ifs with hst
        · simp only [Fin.sum_univ_three]; ring
        · exact absurd hs.2 hst
      have hi_base : IntervalIntegrable σ MeasureTheory.volume 0 t :=
        (hσ.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
      have hi_k : ∀ k : Fin 3,
          IntervalIntegrable (fun s ↦ a₁ k t * (b₁ k s * σ s)) MeasureTheory.volume 0 t :=
        fun k ↦ (((hb₁ k).continuousOn.mul hσ).mono
          (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable.const_mul _
      rw [hcongr,
        intervalIntegral.integral_add (hi_base.const_mul _) (((hi_k 0).add (hi_k 1)).add (hi_k 2)),
        intervalIntegral.integral_add ((hi_k 0).add (hi_k 1)) (hi_k 2),
        intervalIntegral.integral_add (hi_k 0) (hi_k 1),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have h2 : (∫ s in t..1, K t s * σ s) =
        c₀ t * (∫ s in t..1, σ s) + ∑ k : Fin 3, a₂ k t * ∫ s in t..1, b₂ k s * σ s := by
      simp only [Fin.sum_univ_three]
      have hcongr : (∫ s in t..1, K t s * σ s) =
          ∫ s in t..1,
            (c₀ t * σ s + (a₂ 0 t * (b₂ 0 s * σ s) + a₂ 1 t * (b₂ 1 s * σ s) +
              a₂ 2 t * (b₂ 2 s * σ s))) := by
        refine intervalIntegral.integral_congr_Ioo_of_le ht.2 fun s hs ↦ ?_
        dsimp only [K]
        split_ifs with hst
        · linarith [hs.1]
        · simp only [Fin.sum_univ_three]; ring
      have hi_base : IntervalIntegrable σ MeasureTheory.volume t 1 :=
        (hσ.mono (by rw [uIcc_of_le ht.2]; exact Icc_subset_Icc_left ht.1)).intervalIntegrable
      have hi_k : ∀ k : Fin 3,
          IntervalIntegrable (fun s ↦ a₂ k t * (b₂ k s * σ s)) MeasureTheory.volume t 1 :=
        fun k ↦ (((hb₂ k).continuousOn.mul hσ).mono
          (by rw [uIcc_of_le ht.2]; exact Icc_subset_Icc_left ht.1)).intervalIntegrable.const_mul _
      rw [hcongr,
        intervalIntegral.integral_add (hi_base.const_mul _) (((hi_k 0).add (hi_k 1)).add (hi_k 2)),
        intervalIntegral.integral_add ((hi_k 0).add (hi_k 1)) (hi_k 2),
        intervalIntegral.integral_add (hi_k 0) (hi_k 1),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [h1, h2]
    have hσ_split : (∫ s in (0 : ℝ)..t, σ s) + ∫ s in t..1, σ s = ∫ s in (0 : ℝ)..1, σ s := by
      have hiσ : IntervalIntegrable σ MeasureTheory.volume 0 1 :=
        hσ.intervalIntegrable_of_Icc zero_le_one
      exact intervalIntegral.integral_add_adjacent_intervals
        (hiσ.mono_set (by
          rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right ht.2))
        (hiσ.mono_set (by
          rw [uIcc_of_le ht.2, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left ht.1))
    calc
      c₀ t * (∫ s in (0 : ℝ)..t, σ s) + (∑ k : Fin 3, a₁ k t * ∫ s in (0 : ℝ)..t, b₁ k s * σ s) +
          (c₀ t * (∫ s in t..1, σ s) + ∑ k : Fin 3, a₂ k t * ∫ s in t..1, b₂ k s * σ s)
        = c₀ t * ((∫ s in (0 : ℝ)..t, σ s) + ∫ s in t..1, σ s) +
            (∑ k : Fin 3, a₁ k t * ∫ s in (0 : ℝ)..t, b₁ k s * σ s) +
            ∑ k : Fin 3, a₂ k t * ∫ s in t..1, b₂ k s * σ s := by ring
      _ = _ := by rw [hσ_split]
  have hv' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt v (v' t) (Icc 0 1) t := by
    intro t ht
    have h0 : HasDerivWithinAt (fun x ↦ c₀ x * I₀) (c₀' t * I₀) (Icc 0 1) t :=
      ((hc₀' t).hasDerivWithinAt).mul_const I₀
    have hk1 : ∀ k : Fin 3,
        HasDerivWithinAt (fun x ↦ a₁ k x * L₁ k x)
          (a₁' k t * L₁ k t + a₁ k t * (b₁ k t * σ t)) (Icc 0 1) t := fun k ↦
      ((ha₁' k t).hasDerivWithinAt).mul (hL₁_d k t ht)
    have hk2 : ∀ k : Fin 3,
        HasDerivWithinAt (fun x ↦ a₂ k x * L₂ k x)
          (a₂' k t * L₂ k t + a₂ k t * (-(b₂ k t * σ t))) (Icc 0 1) t := fun k ↦
      ((ha₂' k t).hasDerivWithinAt).mul (hL₂_d k t ht)
    have h1 : HasDerivWithinAt (fun x ↦ a₁ 0 x * L₁ 0 x + a₁ 1 x * L₁ 1 x + a₁ 2 x * L₁ 2 x)
        ((a₁' 0 t * L₁ 0 t + a₁ 0 t * (b₁ 0 t * σ t)) +
          (a₁' 1 t * L₁ 1 t + a₁ 1 t * (b₁ 1 t * σ t)) +
          (a₁' 2 t * L₁ 2 t + a₁ 2 t * (b₁ 2 t * σ t))) (Icc 0 1) t :=
      ((hk1 0).add (hk1 1)).add (hk1 2)
    have h2 : HasDerivWithinAt (fun x ↦ a₂ 0 x * L₂ 0 x + a₂ 1 x * L₂ 1 x + a₂ 2 x * L₂ 2 x)
        ((a₂' 0 t * L₂ 0 t + a₂ 0 t * (-(b₂ 0 t * σ t))) +
          (a₂' 1 t * L₂ 1 t + a₂ 1 t * (-(b₂ 1 t * σ t))) +
          (a₂' 2 t * L₂ 2 t + a₂ 2 t * (-(b₂ 2 t * σ t)))) (Icc 0 1) t :=
      ((hk2 0).add (hk2 1)).add (hk2 2)
    have hsum : HasDerivWithinAt v
        (c₀' t * I₀ +
          ((a₁' 0 t * L₁ 0 t + a₁ 0 t * (b₁ 0 t * σ t)) +
            (a₁' 1 t * L₁ 1 t + a₁ 1 t * (b₁ 1 t * σ t)) +
            (a₁' 2 t * L₁ 2 t + a₁ 2 t * (b₁ 2 t * σ t))) +
          ((a₂' 0 t * L₂ 0 t + a₂ 0 t * (-(b₂ 0 t * σ t))) +
            (a₂' 1 t * L₂ 1 t + a₂ 1 t * (-(b₂ 1 t * σ t))) +
            (a₂' 2 t * L₂ 2 t + a₂ 2 t * (-(b₂ 2 t * σ t))))) (Icc 0 1) t :=
      ((h0.add h1).add h2).congr
        (fun x _ ↦ by dsimp [v]; simp only [Fin.sum_univ_three])
        (by dsimp [v]; simp only [Fin.sum_univ_three])
    have hd := hcont_diag t
    simp only [Fin.sum_univ_three] at hd
    have heq : c₀' t * I₀ +
        ((a₁' 0 t * L₁ 0 t + a₁ 0 t * (b₁ 0 t * σ t)) +
          (a₁' 1 t * L₁ 1 t + a₁ 1 t * (b₁ 1 t * σ t)) +
          (a₁' 2 t * L₁ 2 t + a₁ 2 t * (b₁ 2 t * σ t))) +
        ((a₂' 0 t * L₂ 0 t + a₂ 0 t * (-(b₂ 0 t * σ t))) +
          (a₂' 1 t * L₂ 1 t + a₂ 1 t * (-(b₂ 1 t * σ t))) +
          (a₂' 2 t * L₂ 2 t + a₂ 2 t * (-(b₂ 2 t * σ t)))) = v' t := by
      simp only [v', Fin.sum_univ_three]; linear_combination σ t * hd
    rwa [heq] at hsum
  have hv'' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt v' (v'' t) (Icc 0 1) t := by
    intro t ht
    have h0 : HasDerivWithinAt (fun x ↦ c₀' x * I₀) (c₀'' t * I₀) (Icc 0 1) t :=
      ((hc₀'' t).hasDerivWithinAt).mul_const I₀
    have hk1 : ∀ k : Fin 3,
        HasDerivWithinAt (fun x ↦ a₁' k x * L₁ k x)
          (a₁'' k t * L₁ k t + a₁' k t * (b₁ k t * σ t)) (Icc 0 1) t := fun k ↦
      ((ha₁'' k t).hasDerivWithinAt).mul (hL₁_d k t ht)
    have hk2 : ∀ k : Fin 3,
        HasDerivWithinAt (fun x ↦ a₂' k x * L₂ k x)
          (a₂'' k t * L₂ k t + a₂' k t * (-(b₂ k t * σ t))) (Icc 0 1) t := fun k ↦
      ((ha₂'' k t).hasDerivWithinAt).mul (hL₂_d k t ht)
    have h1 : HasDerivWithinAt (fun x ↦ a₁' 0 x * L₁ 0 x + a₁' 1 x * L₁ 1 x + a₁' 2 x * L₁ 2 x)
        ((a₁'' 0 t * L₁ 0 t + a₁' 0 t * (b₁ 0 t * σ t)) +
          (a₁'' 1 t * L₁ 1 t + a₁' 1 t * (b₁ 1 t * σ t)) +
          (a₁'' 2 t * L₁ 2 t + a₁' 2 t * (b₁ 2 t * σ t))) (Icc 0 1) t :=
      ((hk1 0).add (hk1 1)).add (hk1 2)
    have h2 : HasDerivWithinAt (fun x ↦ a₂' 0 x * L₂ 0 x + a₂' 1 x * L₂ 1 x + a₂' 2 x * L₂ 2 x)
        ((a₂'' 0 t * L₂ 0 t + a₂' 0 t * (-(b₂ 0 t * σ t))) +
          (a₂'' 1 t * L₂ 1 t + a₂' 1 t * (-(b₂ 1 t * σ t))) +
          (a₂'' 2 t * L₂ 2 t + a₂' 2 t * (-(b₂ 2 t * σ t)))) (Icc 0 1) t :=
      ((hk2 0).add (hk2 1)).add (hk2 2)
    have hsum : HasDerivWithinAt v'
        (c₀'' t * I₀ +
          ((a₁'' 0 t * L₁ 0 t + a₁' 0 t * (b₁ 0 t * σ t)) +
            (a₁'' 1 t * L₁ 1 t + a₁' 1 t * (b₁ 1 t * σ t)) +
            (a₁'' 2 t * L₁ 2 t + a₁' 2 t * (b₁ 2 t * σ t))) +
          ((a₂'' 0 t * L₂ 0 t + a₂' 0 t * (-(b₂ 0 t * σ t))) +
            (a₂'' 1 t * L₂ 1 t + a₂' 1 t * (-(b₂ 1 t * σ t))) +
            (a₂'' 2 t * L₂ 2 t + a₂' 2 t * (-(b₂ 2 t * σ t))))) (Icc 0 1) t :=
      ((h0.add h1).add h2).congr
        (fun x _ ↦ by dsimp [v']; simp only [Fin.sum_univ_three])
        (by dsimp [v']; simp only [Fin.sum_univ_three])
    have hj := hjump_diag t
    simp only [Fin.sum_univ_three] at hj
    have heq : c₀'' t * I₀ +
        ((a₁'' 0 t * L₁ 0 t + a₁' 0 t * (b₁ 0 t * σ t)) +
          (a₁'' 1 t * L₁ 1 t + a₁' 1 t * (b₁ 1 t * σ t)) +
          (a₁'' 2 t * L₁ 2 t + a₁' 2 t * (b₁ 2 t * σ t))) +
        ((a₂'' 0 t * L₂ 0 t + a₂' 0 t * (-(b₂ 0 t * σ t))) +
          (a₂'' 1 t * L₂ 1 t + a₂' 1 t * (-(b₂ 1 t * σ t))) +
          (a₂'' 2 t * L₂ 2 t + a₂' 2 t * (-(b₂ 2 t * σ t)))) = v'' t := by
      simp only [v'', Fin.sum_univ_three]; linear_combination σ t * hj
    rwa [heq] at hsum
  have hcv'' : ContinuousOn v'' (Icc 0 1) := by
    have hL₁_co : ∀ k, ContinuousOn (L₁ k) (Icc 0 1) := fun k t ht ↦
      (hL₁_d k t ht).continuousWithinAt
    have hL₂_co : ∀ k, ContinuousOn (L₂ k) (Icc 0 1) := fun k t ht ↦
      (hL₂_d k t ht).continuousWithinAt
    have h1_co : ContinuousOn (fun t ↦ ∑ k : Fin 3, a₁'' k t * L₁ k t) (Icc 0 1) := by
      simp only [Fin.sum_univ_three]
      exact (((ha₁''_c 0).continuousOn.mul (hL₁_co 0)).add
        ((ha₁''_c 1).continuousOn.mul (hL₁_co 1))).add
        ((ha₁''_c 2).continuousOn.mul (hL₁_co 2))
    have h2_co : ContinuousOn (fun t ↦ ∑ k : Fin 3, a₂'' k t * L₂ k t) (Icc 0 1) := by
      simp only [Fin.sum_univ_three]
      exact (((ha₂''_c 0).continuousOn.mul (hL₂_co 0)).add
        ((ha₂''_c 1).continuousOn.mul (hL₂_co 1))).add
        ((ha₂''_c 2).continuousOn.mul (hL₂_co 2))
    exact (((hc₀''_c.continuousOn.mul continuousOn_const).add h1_co).add h2_co).add hσ
  have ⟨hcv2, hdv, hdv2⟩ := contDiffOn_two_Icc_of_hasDerivWithinAt hv' hv'' hcv''
  have hcu2 : ContDiffOn ℝ 2 u (Icc 0 1) := hcv2.congr huv
  have hdu_eq : EqOn (derivWithin u (Icc 0 1)) v' (Icc 0 1) := fun t ht ↦ by
    rw [derivWithin_congr huv (huv ht), hdv ht]
  have hdu2_eq : EqOn (iteratedDerivWithin 2 u (Icc 0 1)) v'' (Icc 0 1) := fun t ht ↦ by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, derivWithin_congr hdu_eq (hdu_eq ht)]
    exact (hv'' t ht).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
  rw [isPerturbedPeriodicSol_iff]
  refine ⟨hcu2, fun t ht ↦ ?_, ?_, ?_⟩
  · change iteratedDerivWithin 2 u (Icc 0 1) t + M * u t = σ t
    rw [hdu2_eq ht, huv ht]
    dsimp only [v'', v]
    have h0 := hc₀_ode t
    have h1 : ∀ k, a₁'' k t * L₁ k t + M * (a₁ k t * L₁ k t) = 0 := fun k ↦ by
      have := ha₁_ode k t; linear_combination L₁ k t * this
    have h2 : ∀ k, a₂'' k t * L₂ k t + M * (a₂ k t * L₂ k t) = 0 := fun k ↦ by
      have := ha₂_ode k t; linear_combination L₂ k t * this
    have hs1 : (∑ k : Fin 3, a₁'' k t * L₁ k t) + M * ∑ k : Fin 3, a₁ k t * L₁ k t = 0 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun k _ ↦ h1 k
    have hs2 : (∑ k : Fin 3, a₂'' k t * L₂ k t) + M * ∑ k : Fin 3, a₂ k t * L₂ k t = 0 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun k _ ↦ h2 k
    linear_combination I₀ * h0 + hs1 + hs2
  · change u 0 - u 1 = δ₁ * ∫ s in (0 : ℝ)..1, u s
    rw [hint_u, huv ⟨le_rfl, zero_le_one⟩, huv ⟨zero_le_one, le_rfl⟩]
    dsimp only [v, I₀, L₁, L₂]
    simp only [intervalIntegral.integral_same, mul_zero, Finset.sum_const_zero, add_zero]
    have hc2 : Continuous (fun s ↦ c₀ 0 + ∑ k : Fin 3, a₂ k 0 * b₂ k s) := by
      simp only [Fin.sum_univ_three]
      exact continuous_const.add
        (((continuous_const.mul (hb₂ 0)).add (continuous_const.mul (hb₂ 1))).add
          (continuous_const.mul (hb₂ 2)))
    have hc1 : Continuous (fun s ↦ c₀ 1 + ∑ k : Fin 3, a₁ k 1 * b₁ k s) := by
      simp only [Fin.sum_univ_three]
      exact continuous_const.add
        (((continuous_const.mul (hb₁ 0)).add (continuous_const.mul (hb₁ 1))).add
          (continuous_const.mul (hb₁ 2)))
    have hi2 : IntervalIntegrable (fun s ↦ (c₀ 0 + ∑ k : Fin 3, a₂ k 0 * b₂ k s) * σ s)
        MeasureTheory.volume 0 1 :=
      (hc2.continuousOn.mul hσ).intervalIntegrable_of_Icc zero_le_one
    have hi1 : IntervalIntegrable (fun s ↦ (c₀ 1 + ∑ k : Fin 3, a₁ k 1 * b₁ k s) * σ s)
        MeasureTheory.volume 0 1 :=
      (hc1.continuousOn.mul hσ).intervalIntegrable_of_Icc zero_le_one
    rw [integral_const_add_sum_mul hσ (c₀ 0) (fun k ↦ a₂ k 0) hb₂,
      integral_const_add_sum_mul hσ (c₀ 1) (fun k ↦ a₁ k 1) hb₁,
      ← intervalIntegral.integral_sub hi2 hi1]
    have hcongr : (∫ s in (0 : ℝ)..1,
        ((c₀ 0 + ∑ k : Fin 3, a₂ k 0 * b₂ k s) * σ s -
         (c₀ 1 + ∑ k : Fin 3, a₁ k 1 * b₁ k s) * σ s)) =
        ∫ s in (0 : ℝ)..1, (δ₁ / (M - δ₂)) * σ s := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have := hbc_val s
      calc
        (c₀ 0 + ∑ k : Fin 3, a₂ k 0 * b₂ k s) * σ s -
            (c₀ 1 + ∑ k : Fin 3, a₁ k 1 * b₁ k s) * σ s
          = ((c₀ 0 + ∑ k : Fin 3, a₂ k 0 * b₂ k s) -
              (c₀ 1 + ∑ k : Fin 3, a₁ k 1 * b₁ k s)) * σ s := by ring
        _ = (δ₁ / (M - δ₂)) * σ s := by rw [this]
    rw [hcongr, intervalIntegral.integral_const_mul]; ring
  · rw [hint_u, hdu_eq ⟨le_rfl, zero_le_one⟩, hdu_eq ⟨zero_le_one, le_rfl⟩]
    dsimp only [v', I₀, L₁, L₂]
    simp only [intervalIntegral.integral_same, mul_zero, Finset.sum_const_zero, add_zero]
    have hc2 : Continuous (fun s ↦ c₀' 0 + ∑ k : Fin 3, a₂' k 0 * b₂ k s) := by
      simp only [Fin.sum_univ_three]
      exact continuous_const.add
        (((continuous_const.mul (hb₂ 0)).add (continuous_const.mul (hb₂ 1))).add
          (continuous_const.mul (hb₂ 2)))
    have hc1 : Continuous (fun s ↦ c₀' 1 + ∑ k : Fin 3, a₁' k 1 * b₁ k s) := by
      simp only [Fin.sum_univ_three]
      exact continuous_const.add
        (((continuous_const.mul (hb₁ 0)).add (continuous_const.mul (hb₁ 1))).add
          (continuous_const.mul (hb₁ 2)))
    have hi2 : IntervalIntegrable (fun s ↦ (c₀' 0 + ∑ k : Fin 3, a₂' k 0 * b₂ k s) * σ s)
        MeasureTheory.volume 0 1 :=
      (hc2.continuousOn.mul hσ).intervalIntegrable_of_Icc zero_le_one
    have hi1 : IntervalIntegrable (fun s ↦ (c₀' 1 + ∑ k : Fin 3, a₁' k 1 * b₁ k s) * σ s)
        MeasureTheory.volume 0 1 :=
      (hc1.continuousOn.mul hσ).intervalIntegrable_of_Icc zero_le_one
    rw [integral_const_add_sum_mul hσ (c₀' 0) (fun k ↦ a₂' k 0) hb₂,
      integral_const_add_sum_mul hσ (c₀' 1) (fun k ↦ a₁' k 1) hb₁,
      ← intervalIntegral.integral_sub hi2 hi1]
    have hcongr : (∫ s in (0 : ℝ)..1,
        ((c₀' 0 + ∑ k : Fin 3, a₂' k 0 * b₂ k s) * σ s -
         (c₀' 1 + ∑ k : Fin 3, a₁' k 1 * b₁ k s) * σ s)) =
        ∫ s in (0 : ℝ)..1, (δ₂ / (M - δ₂)) * σ s := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have := hbc_der s
      calc
        (c₀' 0 + ∑ k : Fin 3, a₂' k 0 * b₂ k s) * σ s -
            (c₀' 1 + ∑ k : Fin 3, a₁' k 1 * b₁ k s) * σ s
          = ((c₀' 0 + ∑ k : Fin 3, a₂' k 0 * b₂ k s) -
              (c₀' 1 + ∑ k : Fin 3, a₁' k 1 * b₁ k s)) * σ s := by ring
        _ = (δ₂ / (M - δ₂)) * σ s := by rw [this]
    rw [hcongr, intervalIntegral.integral_const_mul]; ring

/-- Under `IsNonResonant M δ₂` and `ContinuousOn σ (Icc 0 1)`, the Green integral
`u(t) = ∫₀¹ G_{M, δ₁, δ₂}(t, s) σ(s) ds` solves the perturbed periodic BVP. -/
public theorem isPerturbedPeriodicSol_greenIntegral {M δ₁ δ₂ : ℝ} {σ : ℝ → ℝ}
    (hNR : IsNonResonant M δ₂) (hσ : ContinuousOn σ (Icc 0 1)) :
    IsPerturbedPeriodicSol M δ₁ δ₂ σ (fun t ↦ ∫ s in (0 : ℝ)..1, greenFun M δ₁ δ₂ t s * σ s) := by
  have hNR' := (isNonResonant_iff M δ₂).mp hNR
  have hMd : M - δ₂ ≠ 0 := sub_ne_zero.mpr hNR'.1.symm
  have hint_u : ∫ t in (0 : ℝ)..1, (∫ s in (0 : ℝ)..1, greenFun M δ₁ δ₂ t s * σ s) =
      (1 / (M - δ₂)) * ∫ s in (0 : ℝ)..1, σ s := by
    let F : ℝ → ℝ → ℝ := fun t s ↦
      (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1).indicator
        (fun p : ℝ × ℝ ↦ greenFun M δ₁ δ₂ p.1 p.2 * σ p.2) (t, s)
    have hF_int : MeasureTheory.Integrable (Function.uncurry F)
        (MeasureTheory.volume.prod MeasureTheory.volume) := by
      have hc : ContinuousOn (fun p : ℝ × ℝ ↦ greenFun M δ₁ δ₂ p.1 p.2 * σ p.2)
          (Icc 0 1 ×ˢ Icc 0 1) :=
        (continuousOn_greenFun M δ₁ δ₂).mul (hσ.comp continuousOn_snd fun _ hp ↦ hp.2)
      have hon : MeasureTheory.IntegrableOn (fun p : ℝ × ℝ ↦ greenFun M δ₁ δ₂ p.1 p.2 * σ p.2)
          (Ioc 0 1 ×ˢ Ioc 0 1) MeasureTheory.volume :=
        (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      exact hon.integrable_indicator (measurableSet_Ioc.prod measurableSet_Ioc)
    have hleft : (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, greenFun M δ₁ δ₂ t s * σ s) =
        ∫ t, ∫ s, F t s := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      simp_rw [intervalIntegral.integral_of_le zero_le_one,
        ← MeasureTheory.integral_indicator measurableSet_Ioc]
      refine MeasureTheory.integral_congr_ae (μ := MeasureTheory.volume)
        (Filter.Eventually.of_forall fun t : ℝ ↦ ?_)
      by_cases ht : t ∈ Ioc (0 : ℝ) 1
      · simp only [Set.indicator_of_mem ht]
        refine MeasureTheory.integral_congr_ae (μ := MeasureTheory.volume)
          (Filter.Eventually.of_forall fun s : ℝ ↦ ?_)
        by_cases hs : s ∈ Ioc (0 : ℝ) 1
        · have hmem : (t, s) ∈ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1 := ⟨ht, hs⟩
          simp only [F, Set.indicator_of_mem hs, Set.indicator_of_mem hmem]
        · have hnmem : (t, s) ∉ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1 := fun h ↦ hs h.2
          simp only [F, Set.indicator_of_notMem hs, Set.indicator_of_notMem hnmem]
      · simp only [Set.indicator_of_notMem ht]
        have heq : (fun s : ℝ ↦ F t s) = 0 := by
          ext s
          have hnmem : (t, s) ∉ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1 := fun h ↦ ht h.1
          simp only [F, Set.indicator_of_notMem hnmem, Pi.zero_apply]
        rw [heq, Pi.zero_def, MeasureTheory.integral_zero]
    have hright : (∫ s, ∫ t, F t s) = (1 / (M - δ₂)) * ∫ s in (0 : ℝ)..1, σ s := by
      have hinner : (fun s ↦ ∫ t, F t s) =
          (Ioc (0 : ℝ) 1).indicator (fun s ↦ (1 / (M - δ₂)) * σ s) := by
        ext s
        by_cases hs : s ∈ Ioc (0 : ℝ) 1
        · have heq : (fun t ↦ F t s) =
              (Ioc (0 : ℝ) 1).indicator (fun t ↦ greenFun M δ₁ δ₂ t s * σ s) := by
            ext t
            by_cases ht : t ∈ Ioc (0 : ℝ) 1
            · have hmem : (t, s) ∈ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1 := ⟨ht, hs⟩
              simp only [F, Set.indicator_of_mem ht, Set.indicator_of_mem hmem]
            · have hnmem : (t, s) ∉ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1 := fun h ↦ ht h.1
              simp only [F, Set.indicator_of_notMem ht, Set.indicator_of_notMem hnmem]
          rw [heq, MeasureTheory.integral_indicator measurableSet_Ioc,
            MeasureTheory.integral_mul_const, ← intervalIntegral.integral_of_le zero_le_one,
            integral_greenFun_t hNR (Ioc_subset_Icc_self hs), Set.indicator_of_mem hs]
        · have heq : (fun t ↦ F t s) = 0 := by
            ext t
            have hnmem : (t, s) ∉ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1 := fun h ↦ hs h.2
            simp only [F, Set.indicator_of_notMem hnmem, Pi.zero_apply]
          rw [heq, Pi.zero_def, MeasureTheory.integral_zero, Set.indicator_of_notMem hs]
      rw [hinner, MeasureTheory.integral_indicator measurableSet_Ioc,
        MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one]
    rw [hleft, MeasureTheory.integral_integral_swap hF_int, hright]
  rcases lt_trichotomy M 0 with hneg | rfl | hpos
  · set m := Real.sqrt (-M)
    have hm : 0 < m := Real.sqrt_pos.mpr (by linarith)
    have hsq : m ^ 2 = -M := Real.sq_sqrt (by linarith)
    have hsh : Real.sinh (m / 2) ≠ 0 := (sinh_half_pos hm).ne'
    have hm0 : m ≠ 0 := hm.ne'
    have hden : m ^ 2 + δ₂ ≠ 0 := by rw [hsq]; intro h; exact hMd (by linarith)
    set κ : ℝ := 1 / (2 * m * Real.sinh (m / 2))
    let c₀ : ℝ → ℝ := fun t ↦
      κ * ((δ₂ * Real.cosh (m * (1 / 2 - t)) - m * δ₁ * Real.sinh (m * (1 / 2 - t))) / (m ^ 2 + δ₂))
    let c₀' : ℝ → ℝ := fun t ↦
      κ * ((-m * δ₂ * Real.sinh (m * (1 / 2 - t)) + m ^ 2 * δ₁ * Real.cosh (m * (1 / 2 - t))) /
        (m ^ 2 + δ₂))
    let c₀'' : ℝ → ℝ := fun t ↦
      κ * ((m ^ 2 * δ₂ * Real.cosh (m * (1 / 2 - t)) - m ^ 3 * δ₁ * Real.sinh (m * (1 / 2 - t))) /
        (m ^ 2 + δ₂))
    let a₁ : Fin 3 → ℝ → ℝ := fun
      | 0 => fun t ↦ -κ * Real.cosh (m * (1 / 2 - t))
      | 1 => fun t ↦ -κ * Real.sinh (m * (1 / 2 - t))
      | 2 => fun _ ↦ 0
    let a₁' : Fin 3 → ℝ → ℝ := fun
      | 0 => fun t ↦ κ * m * Real.sinh (m * (1 / 2 - t))
      | 1 => fun t ↦ κ * m * Real.cosh (m * (1 / 2 - t))
      | 2 => fun _ ↦ 0
    let a₁'' : Fin 3 → ℝ → ℝ := fun
      | 0 => fun t ↦ -κ * m ^ 2 * Real.cosh (m * (1 / 2 - t))
      | 1 => fun t ↦ -κ * m ^ 2 * Real.sinh (m * (1 / 2 - t))
      | 2 => fun _ ↦ 0
    let a₂ : Fin 3 → ℝ → ℝ := fun
      | 0 => fun t ↦ -κ * Real.cosh (m * (1 / 2 + t))
      | 1 => fun t ↦ κ * Real.sinh (m * (1 / 2 + t))
      | 2 => fun _ ↦ 0
    let a₂' : Fin 3 → ℝ → ℝ := fun
      | 0 => fun t ↦ -κ * m * Real.sinh (m * (1 / 2 + t))
      | 1 => fun t ↦ κ * m * Real.cosh (m * (1 / 2 + t))
      | 2 => fun _ ↦ 0
    let a₂'' : Fin 3 → ℝ → ℝ := fun
      | 0 => fun t ↦ -κ * m ^ 2 * Real.cosh (m * (1 / 2 + t))
      | 1 => fun t ↦ κ * m ^ 2 * Real.sinh (m * (1 / 2 + t))
      | 2 => fun _ ↦ 0
    let b₁ : Fin 3 → ℝ → ℝ := fun
      | 0 => fun s ↦ Real.cosh (m * s)
      | 1 => fun s ↦ Real.sinh (m * s)
      | 2 => fun _ ↦ 0
    let b₂ : Fin 3 → ℝ → ℝ := b₁
    have hG_eq : ∀ t s, greenFun M δ₁ δ₂ t s =
        if s ≤ t then c₀ t + ∑ k : Fin 3, a₁ k t * b₁ k s
        else c₀ t + ∑ k : Fin 3, a₂ k t * b₂ k s := fun t s ↦ by
      rw [greenFun_of_neg hneg, greenFunNeg_def]
      simp only [Fin.sum_univ_three, c₀, a₁, a₂, b₁, b₂, m]
      split_ifs
      · have hch : Real.cosh (m * (1 / 2 + s - t)) =
            Real.cosh (m * (1 / 2 - t)) * Real.cosh (m * s) +
            Real.sinh (m * (1 / 2 - t)) * Real.sinh (m * s) := by
          have : m * (1 / 2 + s - t) = m * (1 / 2 - t) + m * s := by ring
          rw [this, Real.cosh_add]
        rw [hch]; ring
      · have hch : Real.cosh (m * (1 / 2 + t - s)) =
            Real.cosh (m * (1 / 2 + t)) * Real.cosh (m * s) -
            Real.sinh (m * (1 / 2 + t)) * Real.sinh (m * s) := by
          have : m * (1 / 2 + t - s) = m * (1 / 2 + t) - m * s := by ring
          rw [this, Real.cosh_sub]
        rw [hch]; ring
    simp_rw [hG_eq]
    refine isPerturbedPeriodicSol_of_splitKernel hσ c₀ c₀' c₀'' a₁ a₁' a₁'' a₂ a₂' a₂'' b₁ b₂
      (fun t ↦ ?_) (fun t ↦ ?_) (by dsimp [c₀'']; fun_prop) (fun t ↦ ?_)
      (fun k t ↦ ?_) (fun k t ↦ ?_) (fun k ↦ by fin_cases k <;> (dsimp [a₁'']; fun_prop))
      (fun k t ↦ ?_)
      (fun k t ↦ ?_) (fun k t ↦ ?_) (fun k ↦ by fin_cases k <;> (dsimp [a₂'']; fun_prop))
      (fun k t ↦ ?_)
      (fun k ↦ by fin_cases k <;> (dsimp [b₁]; fun_prop))
      (fun k ↦ by fin_cases k <;> (dsimp [b₂, b₁]; fun_prop))
      (fun t ↦ ?_) (fun t ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_) (by simpa [hG_eq] using hint_u)
    · have hl : HasDerivAt (fun x ↦ m * (1 / 2 - x)) (-m) t := by
        simpa using (((hasDerivAt_const t (1 / 2 : ℝ)).sub (hasDerivAt_id t)).const_mul m)
      convert (((hl.cosh.const_mul δ₂).sub (hl.sinh.const_mul (m * δ₁))).div_const
        (m ^ 2 + δ₂)).const_mul κ using 1
      dsimp only [c₀']; ring
    · have hl : HasDerivAt (fun x ↦ m * (1 / 2 - x)) (-m) t := by
        simpa using (((hasDerivAt_const t (1 / 2 : ℝ)).sub (hasDerivAt_id t)).const_mul m)
      convert (((hl.sinh.const_mul (-m * δ₂)).add (hl.cosh.const_mul (m ^ 2 * δ₁))).div_const
        (m ^ 2 + δ₂)).const_mul κ using 1
      dsimp only [c₀'']; ring
    · have hM_eq : M = -(m ^ 2) := by linarith
      dsimp only [c₀'', c₀]; rw [hM_eq]; ring
    · fin_cases k
      · have hl : HasDerivAt (fun x ↦ m * (1 / 2 - x)) (-m) t := by
          simpa using (((hasDerivAt_const t (1 / 2 : ℝ)).sub (hasDerivAt_id t)).const_mul m)
        convert (hl.cosh.const_mul (-κ)) using 1; dsimp [a₁']; ring
      · have hl : HasDerivAt (fun x ↦ m * (1 / 2 - x)) (-m) t := by
          simpa using (((hasDerivAt_const t (1 / 2 : ℝ)).sub (hasDerivAt_id t)).const_mul m)
        convert (hl.sinh.const_mul (-κ)) using 1; dsimp [a₁']; ring
      · simpa [a₁, a₁'] using hasDerivAt_const t (0 : ℝ)
    · fin_cases k
      · have hl : HasDerivAt (fun x ↦ m * (1 / 2 - x)) (-m) t := by
          simpa using (((hasDerivAt_const t (1 / 2 : ℝ)).sub (hasDerivAt_id t)).const_mul m)
        convert (hl.sinh.const_mul (κ * m)) using 1; dsimp [a₁'']; ring
      · have hl : HasDerivAt (fun x ↦ m * (1 / 2 - x)) (-m) t := by
          simpa using (((hasDerivAt_const t (1 / 2 : ℝ)).sub (hasDerivAt_id t)).const_mul m)
        convert (hl.cosh.const_mul (κ * m)) using 1; dsimp [a₁'']; ring
      · simpa [a₁', a₁''] using hasDerivAt_const t (0 : ℝ)
    · fin_cases k
      · dsimp [a₁'', a₁]; rw [hsq]; ring
      · dsimp [a₁'', a₁]; rw [hsq]; ring
      · dsimp [a₁'', a₁]; ring
    · fin_cases k
      · have hl : HasDerivAt (fun x ↦ m * (1 / 2 + x)) m t := by
          simpa using (((hasDerivAt_const t (1 / 2 : ℝ)).add (hasDerivAt_id t)).const_mul m)
        convert (hl.cosh.const_mul (-κ)) using 1; dsimp [a₂']; ring
      · have hl : HasDerivAt (fun x ↦ m * (1 / 2 + x)) m t := by
          simpa using (((hasDerivAt_const t (1 / 2 : ℝ)).add (hasDerivAt_id t)).const_mul m)
        convert (hl.sinh.const_mul κ) using 1; dsimp [a₂']; ring
      · simpa [a₂, a₂'] using hasDerivAt_const t (0 : ℝ)
    · fin_cases k
      · have hl : HasDerivAt (fun x ↦ m * (1 / 2 + x)) m t := by
          simpa using (((hasDerivAt_const t (1 / 2 : ℝ)).add (hasDerivAt_id t)).const_mul m)
        convert (hl.sinh.const_mul (-κ * m)) using 1; dsimp [a₂'']; ring
      · have hl : HasDerivAt (fun x ↦ m * (1 / 2 + x)) m t := by
          simpa using (((hasDerivAt_const t (1 / 2 : ℝ)).add (hasDerivAt_id t)).const_mul m)
        convert (hl.cosh.const_mul (κ * m)) using 1; dsimp [a₂'']; ring
      · simpa [a₂', a₂''] using hasDerivAt_const t (0 : ℝ)
    · fin_cases k
      · dsimp [a₂'', a₂]; rw [hsq]; ring
      · dsimp [a₂'', a₂]; rw [hsq]; ring
      · dsimp [a₂'', a₂]; ring
    · simp only [Fin.sum_univ_three, a₁, a₂, b₁, b₂]
      have h1 : m * (1 / 2 - t) + m * t = m / 2 := by ring
      have h2 : m * (1 / 2 + t) - m * t = m / 2 := by ring
      have hc1 := Real.cosh_add (m * (1 / 2 - t)) (m * t)
      have hc2 := Real.cosh_sub (m * (1 / 2 + t)) (m * t)
      rw [h1] at hc1; rw [h2] at hc2
      linear_combination κ * hc1 - κ * hc2
    · simp only [Fin.sum_univ_three, a₁', a₂', b₁, b₂]
      have h1 : m * (1 / 2 - t) + m * t = m / 2 := by ring
      have h2 : m * (1 / 2 + t) - m * t = m / 2 := by ring
      have hs1 := Real.sinh_add (m * (1 / 2 - t)) (m * t)
      have hs2 := Real.sinh_sub (m * (1 / 2 + t)) (m * t)
      rw [h1] at hs1; rw [h2] at hs2
      have hκh : κ * (2 * m * Real.sinh (m / 2)) = 1 := by dsimp [κ]; field_simp
      linear_combination -κ * m * hs1 - κ * m * hs2 + hκh
    · simp only [Fin.sum_univ_three, c₀, a₁, a₂, b₁, b₂, κ]
      have e0 : m * (1 / 2 - 0) = m / 2 := by ring
      have e1 : m * (1 / 2 + 0) = m / 2 := by ring
      have e2 : m * (1 / 2 - 1) = -(m / 2) := by ring
      have hM_eq : M = -(m ^ 2) := by linarith
      have hden2 : -m ^ 2 - δ₂ ≠ 0 := by intro h; exact hden (by linarith)
      rw [e0, e1, e2, Real.cosh_neg, Real.sinh_neg, hM_eq]
      field_simp [hden, hden2]; ring
    · simp only [Fin.sum_univ_three, c₀', a₁', a₂', b₁, b₂, κ]
      have e0 : m * (1 / 2 - 0) = m / 2 := by ring
      have e1 : m * (1 / 2 + 0) = m / 2 := by ring
      have e2 : m * (1 / 2 - 1) = -(m / 2) := by ring
      have hM_eq : M = -(m ^ 2) := by linarith
      have hden2 : -m ^ 2 - δ₂ ≠ 0 := by intro h; exact hden (by linarith)
      rw [e0, e1, e2, Real.cosh_neg, Real.sinh_neg, hM_eq]
      field_simp [hden, hden2]; ring
  · have hδ₂ : δ₂ ≠ 0 := hNR'.1
    let c₀ : ℝ → ℝ := fun t ↦ (-2 - δ₁) / (2 * δ₂) + (δ₁ / δ₂ - 1) * t
    let c₀' : ℝ → ℝ := fun _ ↦ δ₁ / δ₂ - 1
    let c₀'' : ℝ → ℝ := fun _ ↦ 0
    let a₁ : Fin 3 → ℝ → ℝ := fun
      | 0 => fun t ↦ t - 1 / 2
      | 1 => fun _ ↦ -1 / 2
      | 2 => fun t ↦ t
    let a₁' : Fin 3 → ℝ → ℝ := fun
      | 0 => fun _ ↦ 1
      | 1 => fun _ ↦ 0
      | 2 => fun _ ↦ 1
    let a₁'' : Fin 3 → ℝ → ℝ := fun _ _ ↦ 0
    let a₂ : Fin 3 → ℝ → ℝ := fun
      | 0 => fun t ↦ t + 1 / 2
      | 1 => fun _ ↦ -1 / 2
      | 2 => fun _ ↦ 0
    let a₂' : Fin 3 → ℝ → ℝ := fun
      | 0 => fun _ ↦ 1
      | 1 => fun _ ↦ 0
      | 2 => fun _ ↦ 0
    let a₂'' : Fin 3 → ℝ → ℝ := fun _ _ ↦ 0
    let b₁ : Fin 3 → ℝ → ℝ := fun
      | 0 => fun s ↦ s
      | 1 => fun s ↦ s ^ 2
      | 2 => fun _ ↦ 1
    let b₂ : Fin 3 → ℝ → ℝ := b₁
    have hG_eq : ∀ t s, greenFun 0 δ₁ δ₂ t s =
        if s ≤ t then c₀ t + ∑ k : Fin 3, a₁ k t * b₁ k s
        else c₀ t + ∑ k : Fin 3, a₂ k t * b₂ k s := fun t s ↦ by
      rw [greenFun_zero, greenFunZero_def]
      simp only [Fin.sum_univ_three, c₀, a₁, a₂, b₁, b₂]
      split_ifs <;> (field_simp; ring)
    simp_rw [hG_eq]
    refine isPerturbedPeriodicSol_of_splitKernel hσ c₀ c₀' c₀'' a₁ a₁' a₁'' a₂ a₂' a₂'' b₁ b₂
      (fun t ↦ ?_) (fun t ↦ ?_) continuous_const (fun t ↦ by simp [c₀'', c₀])
      (fun k t ↦ ?_) (fun k t ↦ ?_) (fun _ ↦ continuous_const) (fun k t ↦ by simp [a₁'', a₁])
      (fun k t ↦ ?_) (fun k t ↦ ?_) (fun _ ↦ continuous_const) (fun k t ↦ by simp [a₂'', a₂])
      (fun k ↦ by fin_cases k <;> (dsimp [b₁]; fun_prop))
      (fun k ↦ by fin_cases k <;> (dsimp [b₂, b₁]; fun_prop))
      (fun t ↦ ?_) (fun t ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_) (by simpa [hG_eq] using hint_u)
    · have hc₀ : HasDerivAt (fun x ↦ (-2 - δ₁) / (2 * δ₂) + (δ₁ / δ₂ - 1) * x)
          (0 + (δ₁ / δ₂ - 1) * 1) t :=
        (hasDerivAt_const t ((-2 - δ₁) / (2 * δ₂))).add
          ((hasDerivAt_id t).const_mul (δ₁ / δ₂ - 1))
      convert hc₀ using 1
      dsimp [c₀']; ring
    · simpa [c₀', c₀''] using hasDerivAt_const t (δ₁ / δ₂ - 1)
    · fin_cases k
      · simpa [a₁, a₁'] using (hasDerivAt_id t).sub_const (1 / 2 : ℝ)
      · simpa [a₁, a₁'] using hasDerivAt_const t (-1 / 2 : ℝ)
      · dsimp [a₁, a₁']; exact hasDerivAt_id t
    · fin_cases k <;> (dsimp [a₁', a₁'']; exact hasDerivAt_const t _)
    · fin_cases k
      · simpa [a₂, a₂'] using (hasDerivAt_id t).add_const (1 / 2 : ℝ)
      · simpa [a₂, a₂'] using hasDerivAt_const t (-1 / 2 : ℝ)
      · simpa [a₂, a₂'] using hasDerivAt_const t (0 : ℝ)
    · fin_cases k <;> (dsimp [a₂', a₂'']; exact hasDerivAt_const t _)
    · simp only [Fin.sum_univ_three, a₁, a₂, b₁, b₂]; ring
    · simp only [Fin.sum_univ_three, a₁', a₂', b₁, b₂]; ring
    · simp only [Fin.sum_univ_three, c₀, a₁, a₂, b₁, b₂]; field_simp; ring
    · simp only [Fin.sum_univ_three, c₀', a₁', a₂', b₁, b₂]; field_simp; ring
  · set m := Real.sqrt M
    have hm : 0 < m := Real.sqrt_pos.mpr hpos
    have hsq : m ^ 2 = M := Real.sq_sqrt hpos.le
    have hsin : Real.sin (m / 2) ≠ 0 := by
      apply sin_half_ne_zero_of_isNonResonant hm
      rw [hsq, isNonResonant_iff]
      exact hNR'
    have hm0 : m ≠ 0 := hm.ne'
    have hden : m ^ 2 - δ₂ ≠ 0 := by rw [hsq]; exact hMd
    set κ : ℝ := 1 / (2 * m * Real.sin (m / 2))
    let c₀ : ℝ → ℝ := fun t ↦
      κ * ((δ₂ * Real.cos (m * (1 / 2 - t)) + m * δ₁ * Real.sin (m * (1 / 2 - t))) / (m ^ 2 - δ₂))
    let c₀' : ℝ → ℝ := fun t ↦
      κ * ((m * δ₂ * Real.sin (m * (1 / 2 - t)) - m ^ 2 * δ₁ * Real.cos (m * (1 / 2 - t))) /
        (m ^ 2 - δ₂))
    let c₀'' : ℝ → ℝ := fun t ↦
      κ * ((-m ^ 2 * δ₂ * Real.cos (m * (1 / 2 - t)) - m ^ 3 * δ₁ * Real.sin (m * (1 / 2 - t))) /
        (m ^ 2 - δ₂))
    let a₁ : Fin 3 → ℝ → ℝ := fun
      | 0 => fun t ↦ κ * Real.cos (m * (1 / 2 - t))
      | 1 => fun t ↦ -κ * Real.sin (m * (1 / 2 - t))
      | 2 => fun _ ↦ 0
    let a₁' : Fin 3 → ℝ → ℝ := fun
      | 0 => fun t ↦ κ * m * Real.sin (m * (1 / 2 - t))
      | 1 => fun t ↦ κ * m * Real.cos (m * (1 / 2 - t))
      | 2 => fun _ ↦ 0
    let a₁'' : Fin 3 → ℝ → ℝ := fun
      | 0 => fun t ↦ -κ * m ^ 2 * Real.cos (m * (1 / 2 - t))
      | 1 => fun t ↦ κ * m ^ 2 * Real.sin (m * (1 / 2 - t))
      | 2 => fun _ ↦ 0
    let a₂ : Fin 3 → ℝ → ℝ := fun
      | 0 => fun t ↦ κ * Real.cos (m * (1 / 2 + t))
      | 1 => fun t ↦ κ * Real.sin (m * (1 / 2 + t))
      | 2 => fun _ ↦ 0
    let a₂' : Fin 3 → ℝ → ℝ := fun
      | 0 => fun t ↦ -κ * m * Real.sin (m * (1 / 2 + t))
      | 1 => fun t ↦ κ * m * Real.cos (m * (1 / 2 + t))
      | 2 => fun _ ↦ 0
    let a₂'' : Fin 3 → ℝ → ℝ := fun
      | 0 => fun t ↦ -κ * m ^ 2 * Real.cos (m * (1 / 2 + t))
      | 1 => fun t ↦ -κ * m ^ 2 * Real.sin (m * (1 / 2 + t))
      | 2 => fun _ ↦ 0
    let b₁ : Fin 3 → ℝ → ℝ := fun
      | 0 => fun s ↦ Real.cos (m * s)
      | 1 => fun s ↦ Real.sin (m * s)
      | 2 => fun _ ↦ 0
    let b₂ : Fin 3 → ℝ → ℝ := b₁
    have hG_eq : ∀ t s, greenFun M δ₁ δ₂ t s =
        if s ≤ t then c₀ t + ∑ k : Fin 3, a₁ k t * b₁ k s
        else c₀ t + ∑ k : Fin 3, a₂ k t * b₂ k s := fun t s ↦ by
      rw [greenFun_of_pos hpos, greenFunPos_def]
      simp only [Fin.sum_univ_three, c₀, a₁, a₂, b₁, b₂, m]
      split_ifs
      · have hcs : Real.cos (m * (1 / 2 + s - t)) =
            Real.cos (m * (1 / 2 - t)) * Real.cos (m * s) -
            Real.sin (m * (1 / 2 - t)) * Real.sin (m * s) := by
          have : m * (1 / 2 + s - t) = m * (1 / 2 - t) + m * s := by ring
          rw [this, Real.cos_add]
        rw [hcs]; ring
      · have hcs : Real.cos (m * (1 / 2 + t - s)) =
            Real.cos (m * (1 / 2 + t)) * Real.cos (m * s) +
            Real.sin (m * (1 / 2 + t)) * Real.sin (m * s) := by
          have : m * (1 / 2 + t - s) = m * (1 / 2 + t) - m * s := by ring
          rw [this, Real.cos_sub]
        rw [hcs]; ring
    simp_rw [hG_eq]
    refine isPerturbedPeriodicSol_of_splitKernel hσ c₀ c₀' c₀'' a₁ a₁' a₁'' a₂ a₂' a₂'' b₁ b₂
      (fun t ↦ ?_) (fun t ↦ ?_) (by dsimp [c₀'']; fun_prop) (fun t ↦ ?_)
      (fun k t ↦ ?_) (fun k t ↦ ?_) (fun k ↦ by fin_cases k <;> (dsimp [a₁'']; fun_prop))
      (fun k t ↦ ?_)
      (fun k t ↦ ?_) (fun k t ↦ ?_) (fun k ↦ by fin_cases k <;> (dsimp [a₂'']; fun_prop))
      (fun k t ↦ ?_)
      (fun k ↦ by fin_cases k <;> (dsimp [b₁]; fun_prop))
      (fun k ↦ by fin_cases k <;> (dsimp [b₂, b₁]; fun_prop))
      (fun t ↦ ?_) (fun t ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_) (by simpa [hG_eq] using hint_u)
    · have hl : HasDerivAt (fun x ↦ m * (1 / 2 - x)) (-m) t := by
        simpa using (((hasDerivAt_const t (1 / 2 : ℝ)).sub (hasDerivAt_id t)).const_mul m)
      convert (((hl.cos.const_mul δ₂).add (hl.sin.const_mul (m * δ₁))).div_const
        (m ^ 2 - δ₂)).const_mul κ using 1
      dsimp only [c₀']; ring
    · have hl : HasDerivAt (fun x ↦ m * (1 / 2 - x)) (-m) t := by
        simpa using (((hasDerivAt_const t (1 / 2 : ℝ)).sub (hasDerivAt_id t)).const_mul m)
      convert (((hl.sin.const_mul (m * δ₂)).sub (hl.cos.const_mul (m ^ 2 * δ₁))).div_const
        (m ^ 2 - δ₂)).const_mul κ using 1
      dsimp only [c₀'']; ring
    · dsimp only [c₀'', c₀]; rw [← hsq]; ring
    · fin_cases k
      · have hl : HasDerivAt (fun x ↦ m * (1 / 2 - x)) (-m) t := by
          simpa using (((hasDerivAt_const t (1 / 2 : ℝ)).sub (hasDerivAt_id t)).const_mul m)
        convert (hl.cos.const_mul κ) using 1; dsimp [a₁']; ring
      · have hl : HasDerivAt (fun x ↦ m * (1 / 2 - x)) (-m) t := by
          simpa using (((hasDerivAt_const t (1 / 2 : ℝ)).sub (hasDerivAt_id t)).const_mul m)
        convert (hl.sin.const_mul (-κ)) using 1; dsimp [a₁']; ring
      · simpa [a₁, a₁'] using hasDerivAt_const t (0 : ℝ)
    · fin_cases k
      · have hl : HasDerivAt (fun x ↦ m * (1 / 2 - x)) (-m) t := by
          simpa using (((hasDerivAt_const t (1 / 2 : ℝ)).sub (hasDerivAt_id t)).const_mul m)
        convert (hl.sin.const_mul (κ * m)) using 1; dsimp [a₁'']; ring
      · have hl : HasDerivAt (fun x ↦ m * (1 / 2 - x)) (-m) t := by
          simpa using (((hasDerivAt_const t (1 / 2 : ℝ)).sub (hasDerivAt_id t)).const_mul m)
        convert (hl.cos.const_mul (κ * m)) using 1; dsimp [a₁'']; ring
      · simpa [a₁', a₁''] using hasDerivAt_const t (0 : ℝ)
    · fin_cases k
      · dsimp [a₁'', a₁]; rw [← hsq]; ring
      · dsimp [a₁'', a₁]; rw [← hsq]; ring
      · dsimp [a₁'', a₁]; ring
    · fin_cases k
      · have hl : HasDerivAt (fun x ↦ m * (1 / 2 + x)) m t := by
          simpa using (((hasDerivAt_const t (1 / 2 : ℝ)).add (hasDerivAt_id t)).const_mul m)
        convert (hl.cos.const_mul κ) using 1; dsimp [a₂']; ring
      · have hl : HasDerivAt (fun x ↦ m * (1 / 2 + x)) m t := by
          simpa using (((hasDerivAt_const t (1 / 2 : ℝ)).add (hasDerivAt_id t)).const_mul m)
        convert (hl.sin.const_mul κ) using 1; dsimp [a₂']; ring
      · simpa [a₂, a₂'] using hasDerivAt_const t (0 : ℝ)
    · fin_cases k
      · have hl : HasDerivAt (fun x ↦ m * (1 / 2 + x)) m t := by
          simpa using (((hasDerivAt_const t (1 / 2 : ℝ)).add (hasDerivAt_id t)).const_mul m)
        convert (hl.sin.const_mul (-κ * m)) using 1; dsimp [a₂'']; ring
      · have hl : HasDerivAt (fun x ↦ m * (1 / 2 + x)) m t := by
          simpa using (((hasDerivAt_const t (1 / 2 : ℝ)).add (hasDerivAt_id t)).const_mul m)
        convert (hl.cos.const_mul (κ * m)) using 1; dsimp [a₂'']; ring
      · simpa [a₂', a₂''] using hasDerivAt_const t (0 : ℝ)
    · fin_cases k
      · dsimp [a₂'', a₂]; rw [← hsq]; ring
      · dsimp [a₂'', a₂]; rw [← hsq]; ring
      · dsimp [a₂'', a₂]; ring
    · simp only [Fin.sum_univ_three, a₁, a₂, b₁, b₂]
      have h1 : m * (1 / 2 - t) + m * t = m / 2 := by ring
      have h2 : m * (1 / 2 + t) - m * t = m / 2 := by ring
      have hc1 := Real.cos_add (m * (1 / 2 - t)) (m * t)
      have hc2 := Real.cos_sub (m * (1 / 2 + t)) (m * t)
      rw [h1] at hc1; rw [h2] at hc2
      linear_combination -κ * (hc1 - hc2)
    · simp only [Fin.sum_univ_three, a₁', a₂', b₁, b₂]
      have h1 : m * (1 / 2 - t) + m * t = m / 2 := by ring
      have h2 : m * (1 / 2 + t) - m * t = m / 2 := by ring
      have hs1 := Real.sin_add (m * (1 / 2 - t)) (m * t)
      have hs2 := Real.sin_sub (m * (1 / 2 + t)) (m * t)
      rw [h1] at hs1; rw [h2] at hs2
      have hκ : κ * (2 * m * Real.sin (m / 2)) = 1 := by dsimp [κ]; field_simp
      linear_combination -κ * m * hs1 - κ * m * hs2 + hκ
    · simp only [Fin.sum_univ_three, c₀, a₁, a₂, b₁, b₂]
      have e0 : m * (1 / 2 - 0) = m / 2 := by ring
      have e1 : m * (1 / 2 + 0) = m / 2 := by ring
      have e2 : m * (1 / 2 - 1) = -(m / 2) := by ring
      rw [e0, e1, e2, Real.cos_neg, Real.sin_neg]
      have hκ : κ * (2 * m * Real.sin (m / 2)) = 1 := by dsimp [κ]; field_simp
      have h01 : (κ * ((δ₂ * Real.cos (m / 2) + m * δ₁ * Real.sin (m / 2)) / (m ^ 2 - δ₂)) +
          (κ * Real.cos (m / 2) * Real.cos (m * s) + κ * Real.sin (m / 2) * Real.sin (m * s) +
            0 * 0)) -
          (κ * ((δ₂ * Real.cos (m / 2) + m * δ₁ * -Real.sin (m / 2)) / (m ^ 2 - δ₂)) +
          (κ * Real.cos (m / 2) * Real.cos (m * s) + -κ * -Real.sin (m / 2) * Real.sin (m * s) +
            0 * 0)) =
          (κ * (2 * m * Real.sin (m / 2))) * (δ₁ / (m ^ 2 - δ₂)) := by
        field_simp [hden]; ring
      rw [h01, hκ, hsq]; ring
    · simp only [Fin.sum_univ_three, c₀', a₁', a₂', b₁, b₂]
      have e0 : m * (1 / 2 - 0) = m / 2 := by ring
      have e1 : m * (1 / 2 + 0) = m / 2 := by ring
      have e2 : m * (1 / 2 - 1) = -(m / 2) := by ring
      rw [e0, e1, e2, Real.cos_neg, Real.sin_neg]
      have hκ : κ * (2 * m * Real.sin (m / 2)) = 1 := by dsimp [κ]; field_simp
      have hs : Real.sin (m / 2 - m * s) =
          Real.sin (m / 2) * Real.cos (m * s) - Real.cos (m / 2) * Real.sin (m * s) := by
        rw [Real.sin_sub]
      have h01 : (κ * ((m * δ₂ * Real.sin (m / 2) - m ^ 2 * δ₁ * Real.cos (m / 2)) / (m ^ 2 - δ₂)) +
          (-κ * m * Real.sin (m / 2) * Real.cos (m * s) +
            κ * m * Real.cos (m / 2) * Real.sin (m * s) + 0 * 0)) -
          (κ * ((m * δ₂ * -Real.sin (m / 2) - m ^ 2 * δ₁ * Real.cos (m / 2)) / (m ^ 2 - δ₂)) +
          (κ * m * -Real.sin (m / 2) * Real.cos (m * s) +
            κ * m * Real.cos (m / 2) * Real.sin (m * s) + 0 * 0)) =
          (κ * (2 * m * Real.sin (m / 2))) * (δ₂ / (m ^ 2 - δ₂)) -
            2 * κ * m * (Real.sin (m / 2) * Real.cos (m * s) -
              Real.cos (m / 2) * Real.sin (m * s) - Real.sin (m / 2 - m * s)) := by
        rw [hs]; field_simp [hden]; ring
      rw [h01, hκ, hs, hsq]; ring

/-- Uniqueness representation: any solution `v` of the non-resonant perturbed periodic BVP equals
the Green integral on `[0, 1]`. -/
public theorem eqOn_greenIntegral_of_isPerturbedPeriodicSol {M δ₁ δ₂ : ℝ} {σ v : ℝ → ℝ}
    (hNR : IsNonResonant M δ₂) (hσ : ContinuousOn σ (Icc 0 1))
    (hv : IsPerturbedPeriodicSol M δ₁ δ₂ σ v) :
    EqOn v (fun t ↦ ∫ s in (0 : ℝ)..1, greenFun M δ₁ δ₂ t s * σ s) (Icc 0 1) := by
  set u : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..1, greenFun M δ₁ δ₂ t s * σ s
  have hu : IsPerturbedPeriodicSol M δ₁ δ₂ σ u := isPerturbedPeriodicSol_greenIntegral hNR hσ
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hdiff : IsPerturbedPeriodicSol M δ₁ δ₂ 0 (fun t ↦ v t - u t) := by
    rw [isPerturbedPeriodicSol_iff] at hv hu ⊢
    rcases hv with ⟨hcv, hodev, hbv1, hbv2⟩
    rcases hu with ⟨hcu, hodeu, hbu1, hbu2⟩
    have hc1v := ((contDiffOn_succ_iff_derivWithin (n := 1) hud).mp hcv).2.2
    have hc1u := ((contDiffOn_succ_iff_derivWithin (n := 1) hud).mp hcu).2.2
    have hd_sub : EqOn (derivWithin (fun t ↦ v t - u t) (Icc 0 1))
        (fun t ↦ derivWithin v (Icc 0 1) t - derivWithin u (Icc 0 1) t) (Icc 0 1) := fun t ht ↦
      derivWithin_sub (hcv.differentiableOn (by decide) t ht)
        (hcu.differentiableOn (by decide) t ht)
    have hint_sub : (∫ s in (0 : ℝ)..1, (v s - u s)) =
        (∫ s in (0 : ℝ)..1, v s) - ∫ s in (0 : ℝ)..1, u s :=
      intervalIntegral.integral_sub (hcv.continuousOn.intervalIntegrable_of_Icc zero_le_one)
        (hcu.continuousOn.intervalIntegrable_of_Icc zero_le_one)
    refine ⟨hcv.sub hcu, fun t ht ↦ ?_, ?_, ?_⟩
    · rw [iteratedDerivWithin_succ, iteratedDerivWithin_one,
        derivWithin_congr hd_sub (hd_sub ht)]
      have hd2 := derivWithin_sub (hc1v.differentiableOn (by decide) t ht)
        (hc1u.differentiableOn (by decide) t ht)
      change derivWithin (derivWithin v (Icc 0 1) - derivWithin u (Icc 0 1)) (Icc 0 1) t +
        M * (v t - u t) = 0
      rw [hd2]
      have hv2 : derivWithin (derivWithin v (Icc 0 1)) (Icc 0 1) t =
          iteratedDerivWithin 2 v (Icc 0 1) t := by
        rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
      have hu2 : derivWithin (derivWithin u (Icc 0 1)) (Icc 0 1) t =
          iteratedDerivWithin 2 u (Icc 0 1) t := by
        rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
      rw [hv2, hu2]
      linarith [hodev t ht, hodeu t ht]
    · rw [hint_sub]; linarith [hbv1, hbu1]
    · rw [hd_sub ⟨le_rfl, zero_le_one⟩, hd_sub ⟨zero_le_one, le_rfl⟩, hint_sub]
      linarith [hbv2, hbu2]
  have hzero := (isPerturbedPeriodicSol_hom_unique_iff M δ₁ δ₂).mpr hNR _ hdiff
  intro t ht
  exact sub_eq_zero.mp (hzero ht)

end Papers.arxiv_2201_09843
