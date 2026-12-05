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

public import Papers.arxiv_2201_09843.Spectrum

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Green's Kernel Uniqueness and Section 3 Symmetry & Vanishing Locus

This module proves:
1. Uniqueness of the Green's kernel (`eq_greenFun_of_isGreenKernel`).
2. Section 3 of `arXiv:2201.09843v1`:
   - Symmetry of the Green's function (`greenFun_symm`, Lemma 3.1, ,
     `\eqref{dadah}`): `G_{M, δ₁, δ₂}(t, s) = G_{M, -δ₁, δ₂}(1 - t, 1 - s)`.
   - Average symmetry identity (`greenFun_add_symm_eq_two_mul_zero`):
     `G_{M, δ₁, δ₂}(t, s) + G_{M, δ₁, δ₂}(1 - t, 1 - s) = 2 G_{M, 0, δ₂}(t, s)`.
   - Vanishing-locus characterization for constant-sign Green's functions
     (`vanish_point_of_constant_sign`, Lemma 3.2, ).

## Main declarations

* `Papers.arxiv_2201_09843.eq_greenFun_of_isGreenKernel`
* `Papers.arxiv_2201_09843.greenFun_symm`
* `Papers.arxiv_2201_09843.greenFun_add_symm_eq_two_mul_zero`
* `Papers.arxiv_2201_09843.vanish_point_of_constant_sign`

## Source correspondence

- Source preprint: `arXiv:2201.09843v1` (Cabada, López-Somoza, Yousfi).
- Uniqueness of Green's kernel (`Cabada-Somoza-Yousfi.tex:273-288`):
  `eq_greenFun_of_isGreenKernel`.
- Lemma 3.1 (, `\eqref{dadah}`): `greenFun_symm`,
  `greenFun_add_symm_eq_two_mul_zero`.
- Lemma 3.2: `vanish_point_of_constant_sign`.

## Formalization Notes

None.
-/

open Set intervalIntegral Topology

namespace Papers.arxiv_2201_09843

/-- Second-order IVP uniqueness on `Icc a b`: if `u'' + M u = 0` on `Icc a b` with
`u(t₀) = u'(t₀) = 0` at `t₀ ∈ Icc a b`, then `u = 0` on `Icc a b`. -/
private theorem eqOn_zero_of_ivp {M a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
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

/-- Symmetry property of the Green's function (Lemma 3.1, , `\eqref{dadah}`):
`G_{M, δ₁, δ₂}(t, s) = G_{M, -δ₁, δ₂}(1 - t, 1 - s)`. -/
public theorem greenFun_symm (M δ₁ δ₂ t s : ℝ) :
    greenFun M δ₁ δ₂ t s = greenFun M (-δ₁) δ₂ (1 - t) (1 - s) := by
  rcases lt_trichotomy M 0 with hneg | rfl | hpos
  · rw [greenFun_of_neg hneg, greenFun_of_neg hneg, greenFunNeg_def, greenFunNeg_def]
    set m := Real.sqrt (-M)
    have h1 : m * (1 / 2 - (1 - t)) = -(m * (1 / 2 - t)) := by ring
    rw [h1, Real.cosh_neg, Real.sinh_neg]
    have hif :
        (if s ≤ t then Real.cosh (m * (1 / 2 + s - t)) else Real.cosh (m * (1 / 2 + t - s))) =
        (if 1 - s ≤ 1 - t then Real.cosh (m * (1 / 2 + (1 - s) - (1 - t)))
         else Real.cosh (m * (1 / 2 + (1 - t) - (1 - s)))) := by
      rcases lt_trichotomy s t with hlt | rfl | hgt
      · split_ifs <;> first | linarith | (congr 1; ring)
      · simp
      · split_ifs <;> first | linarith | (congr 1; ring)
    rw [hif]; ring
  · rw [greenFun_zero, greenFun_zero, greenFunZero_def, greenFunZero_def]
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · split_ifs <;> linarith
    · simp only [le_refl, ↓reduceIte]; ring
    · split_ifs <;> linarith
  · rw [greenFun_of_pos hpos, greenFun_of_pos hpos, greenFunPos_def, greenFunPos_def]
    set m := Real.sqrt M
    have h1 : m * (1 / 2 - (1 - t)) = -(m * (1 / 2 - t)) := by ring
    rw [h1, Real.cos_neg, Real.sin_neg]
    have hif :
        (if s ≤ t then Real.cos (m * (1 / 2 + s - t)) else Real.cos (m * (1 / 2 + t - s))) =
        (if 1 - s ≤ 1 - t then Real.cos (m * (1 / 2 + (1 - s) - (1 - t)))
         else Real.cos (m * (1 / 2 + (1 - t) - (1 - s)))) := by
      rcases lt_trichotomy s t with hlt | rfl | hgt
      · split_ifs <;> first | linarith | (congr 1; ring)
      · simp
      · split_ifs <;> first | linarith | (congr 1; ring)
    rw [hif]; ring

/-- Average symmetry identity:
`G_{M, δ₁, δ₂}(t, s) + G_{M, δ₁, δ₂}(1 - t, 1 - s) = 2 G_{M, 0, δ₂}(t, s)`. -/
public theorem greenFun_add_symm_eq_two_mul_zero (M δ₁ δ₂ t s : ℝ) :
    greenFun M δ₁ δ₂ t s + greenFun M δ₁ δ₂ (1 - t) (1 - s) = 2 * greenFun M 0 δ₂ t s := by
  have hsym : greenFun M δ₁ δ₂ (1 - t) (1 - s) = greenFun M (-δ₁) δ₂ t s := by
    have := greenFun_symm M (-δ₁) δ₂ t s
    simpa using this.symm
  rw [hsym]
  by_cases hM : M = 0
  · subst hM
    rw [greenFun_zero, greenFun_zero, greenFun_zero, greenFunZero_eq_add_delta1,
      greenFunZero_eq_add_delta1 (δ₁ := -δ₁)]
    ring
  · rw [greenFun_eq_add_omega1 hM, greenFun_eq_add_omega1 hM (δ₁ := -δ₁)]
    ring

/-- Auxiliary lower-triangle vanishing obstruction for Lemma 3.2: for `M < π²` and `δ₂ ≠ M`, if
`G_{M, δ₁, δ₂}` has constant sign on `[0, 1] × [0, 1]`, it cannot vanish at `(t₀, s₀)` with
`0 ≤ s₀ < t₀ < 1`. -/
private theorem not_vanish_lower_of_constant_sign {M δ₁ δ₂ t₀ s₀ : ℝ}
    (hM : M < Real.pi ^ 2) (hδ : δ₂ ≠ M)
    (hcs : (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ greenFun M δ₁ δ₂ t s) ∨
           (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, greenFun M δ₁ δ₂ t s ≤ 0))
    (hs₀0 : 0 ≤ s₀) (hst : s₀ < t₀) (ht₀1 : t₀ < 1) :
    greenFun M δ₁ δ₂ t₀ s₀ ≠ 0 := by
  intro hvan
  have hNR : IsNonResonant M δ₂ := isNonResonant_of_lt_pi_sq hM hδ
  have hMd : M - δ₂ ≠ 0 := sub_ne_zero.mpr hδ.symm
  have ht₀I : t₀ ∈ Icc (0 : ℝ) 1 := ⟨hs₀0.trans hst.le, ht₀1.le⟩
  have hs₀I : s₀ ∈ Icc (0 : ℝ) 1 := ⟨hs₀0, hst.le.trans ht₀1.le⟩
  have h_ode_cont : ∀ (w w' : ℝ → ℝ),
      (∀ t, s₀ ≤ t → greenFun M δ₁ δ₂ t s₀ = w t) →
      (∀ t, HasDerivAt w (w' t) t) → (∀ t, HasDerivAt w' (-M * w t) t) →
      EqOn w 0 (Icc 0 1) := by
    intro w w' hw_eq hw_d hw_d2
    have hw0 : w t₀ = 0 := by rw [← hw_eq t₀ hst.le, hvan]
    have hw'0 : w' t₀ = 0 := by
      rcases hcs with hge | hle
      · have hmin : IsLocalMin w t₀ := by
          filter_upwards [Ioo_mem_nhds hst ht₀1] with t ht
          rw [hw0, ← hw_eq t ht.1.le]
          exact hge t ⟨hs₀0.trans ht.1.le, ht.2.le⟩ s₀ hs₀I
        exact hmin.hasDerivAt_eq_zero (hw_d t₀)
      · have hmax : IsLocalMax w t₀ := by
          filter_upwards [Ioo_mem_nhds hst ht₀1] with t ht
          rw [hw0, ← hw_eq t ht.1.le]
          exact hle t ⟨hs₀0.trans ht.1.le, ht.2.le⟩ s₀ hs₀I
        exact hmax.hasDerivAt_eq_zero (hw_d t₀)
    exact eqOn_zero_of_ivp ht₀I (fun t _ ↦ (hw_d t).hasDerivWithinAt)
      (fun t _ ↦ (hw_d2 t).hasDerivWithinAt) hw0 hw'0
  have h_contra_sign : (0 < greenFun M δ₁ δ₂ 0 s₀) → (greenFun M δ₁ δ₂ 1 0 < 0) → False := by
    intro hpos0 hneg1
    rcases hcs with hge | hle
    · linarith [hge 1 ⟨zero_le_one, le_rfl⟩ 0 ⟨le_rfl, zero_le_one⟩]
    · linarith [hle 0 ⟨le_rfl, zero_le_one⟩ s₀ hs₀I]
  rcases lt_trichotomy M 0 with hneg | rfl | hpos
  · set m := Real.sqrt (-M)
    have hm : 0 < m := Real.sqrt_pos.mpr (by linarith)
    have hsq : m ^ 2 = -M := Real.sq_sqrt (by linarith)
    have hsh : 0 < Real.sinh (m / 2) := sinh_half_pos hm
    have hm0 : m ≠ 0 := hm.ne'
    have hsh0 : Real.sinh (m / 2) ≠ 0 := hsh.ne'
    have hpref_pos : 0 < 1 / (2 * m * Real.sinh (m / 2)) := by positivity
    let R : ℝ → ℝ := fun t ↦
      (δ₂ * Real.cosh (m * (1 / 2 - t)) - m * δ₁ * Real.sinh (m * (1 / 2 - t))) / (m ^ 2 + δ₂)
    let w : ℝ → ℝ := fun t ↦
      (1 / (2 * m * Real.sinh (m / 2))) * (-Real.cosh (m * (1 / 2 + s₀ - t)) + R t)
    let w' : ℝ → ℝ := fun t ↦
      (1 / (2 * m * Real.sinh (m / 2))) * (m * Real.sinh (m * (1 / 2 + s₀ - t)) +
        (-m * δ₂ * Real.sinh (m * (1 / 2 - t)) + m ^ 2 * δ₁ * Real.cosh (m * (1 / 2 - t))) /
          (m ^ 2 + δ₂))
    have hw_eq : ∀ t, s₀ ≤ t → greenFun M δ₁ δ₂ t s₀ = w t := fun t hst' ↦ by
      rw [greenFun_of_neg hneg, greenFunNeg_def]
      split_ifs; rfl
    have hw_zero : EqOn w 0 (Icc 0 1) := by
      refine h_ode_cont w w' hw_eq (fun t ↦ ?_) (fun t ↦ ?_)
      · have l1 : HasDerivAt (fun x ↦ m * (1 / 2 + s₀ - x)) (-m) t := by
          simpa using (((hasDerivAt_const t (1 / 2 + s₀)).sub (hasDerivAt_id t)).const_mul m)
        have l2 : HasDerivAt (fun x ↦ m * (1 / 2 - x)) (-m) t := by
          simpa using (((hasDerivAt_const t (1 / 2 : ℝ)).sub (hasDerivAt_id t)).const_mul m)
        convert ((l1.cosh.neg).add (((l2.cosh.const_mul δ₂).sub
          (l2.sinh.const_mul (m * δ₁))).div_const (m ^ 2 + δ₂))).const_mul
          (1 / (2 * m * Real.sinh (m / 2))) using 1
        dsimp [w']; ring
      · have l1 : HasDerivAt (fun x ↦ m * (1 / 2 + s₀ - x)) (-m) t := by
          simpa using (((hasDerivAt_const t (1 / 2 + s₀)).sub (hasDerivAt_id t)).const_mul m)
        have l2 : HasDerivAt (fun x ↦ m * (1 / 2 - x)) (-m) t := by
          simpa using (((hasDerivAt_const t (1 / 2 : ℝ)).sub (hasDerivAt_id t)).const_mul m)
        convert ((l1.sinh.const_mul m).add (((l2.sinh.const_mul (-m * δ₂)).add
          (l2.cosh.const_mul (m ^ 2 * δ₁))).div_const (m ^ 2 + δ₂))).const_mul
          (1 / (2 * m * Real.sinh (m / 2))) using 1
        dsimp [w', w, R]; rw [← hsq]; ring
    rcases eq_or_lt_of_le hs₀0 with rfl | hs₀_pos
    · have hint0 : ∫ t in (0 : ℝ)..1, greenFun M δ₁ δ₂ t 0 = 0 := by
        have hcongr : EqOn (fun t ↦ greenFun M δ₁ δ₂ t 0) 0 (uIcc 0 1) := by
          rw [uIcc_of_le zero_le_one]
          intro t ht; dsimp only; rw [hw_eq t ht.1]; exact hw_zero ht
        rw [intervalIntegral.integral_congr hcongr]; simp
      rw [integral_greenFun_t hNR ⟨le_rfl, zero_le_one⟩] at hint0
      exact one_div_ne_zero hMd hint0
    · have hR0 : R 0 = Real.cosh (m * (1 / 2 + s₀ - 0)) := by
        have h0 := hw_zero ⟨le_rfl, zero_le_one⟩
        dsimp only [w] at h0
        have h1 := (mul_eq_zero.mp h0).resolve_left hpref_pos.ne'
        linarith
      have hR1 : R 1 = Real.cosh (m * (1 / 2 + s₀ - 1)) := by
        have h1 := hw_zero ⟨zero_le_one, le_rfl⟩
        dsimp only [w] at h1
        have h2 := (mul_eq_zero.mp h1).resolve_left hpref_pos.ne'
        linarith
      refine h_contra_sign ?_ ?_
      · rw [greenFun_of_neg hneg, greenFunNeg_def]
        split_ifs with hle0
        · linarith
        · change (1 / (2 * m * Real.sinh (m / 2))) *
            (-Real.cosh (m * (1 / 2 + 0 - s₀)) + R 0) > 0
          rw [hR0]
          have e1 : m * (1 / 2 + s₀ - 0) = m / 2 + m * s₀ := by ring
          have e2 : m * (1 / 2 + 0 - s₀) = m / 2 - m * s₀ := by ring
          rw [e1, e2, Real.cosh_add, Real.cosh_sub]
          have hdiff : -((Real.cosh (m / 2) * Real.cosh (m * s₀) -
              Real.sinh (m / 2) * Real.sinh (m * s₀))) +
              (Real.cosh (m / 2) * Real.cosh (m * s₀) + Real.sinh (m / 2) * Real.sinh (m * s₀)) =
              2 * Real.sinh (m / 2) * Real.sinh (m * s₀) := by ring
          rw [hdiff]
          have hshs : 0 < Real.sinh (m * s₀) := Real.sinh_pos_iff.mpr (mul_pos hm hs₀_pos)
          positivity
      · rw [greenFun_of_neg hneg, greenFunNeg_def]
        split_ifs with hle1
        · change (1 / (2 * m * Real.sinh (m / 2))) *
            (-Real.cosh (m * (1 / 2 + 0 - 1)) + R 1) < 0
          rw [hR1]
          have e1 : Real.cosh (m * (1 / 2 + 0 - 1)) = Real.cosh (m / 2) := by
            have : m * (1 / 2 + 0 - 1) = -(m / 2) := by ring
            rw [this, Real.cosh_neg]
          rw [e1]
          have hlt : Real.cosh (m * (1 / 2 + s₀ - 1)) < Real.cosh (m / 2) := by
            rw [Real.cosh_lt_cosh, abs_of_pos (half_pos hm), abs_lt]
            have hms1 : 0 < m * (1 - s₀) := mul_pos hm (sub_pos.mpr (hst.trans ht₀1))
            have hms0 : 0 < m * s₀ := mul_pos hm hs₀_pos
            exact ⟨by linarith, by linarith⟩
          exact mul_neg_of_pos_of_neg hpref_pos (by linarith)
        · norm_num at hle1
  · have hδ₂ : δ₂ ≠ 0 := hδ
    have hpref_ne : (1 / (2 * δ₂) : ℝ) ≠ 0 := by positivity
    let w : ℝ → ℝ := fun t ↦ (1 / (2 * δ₂)) * (-2 + δ₁ * (-1 + 2 * t) - s₀ * δ₂ * (1 + s₀ - 2 * t))
    let w' : ℝ → ℝ := fun _ ↦ (1 / (2 * δ₂)) * (2 * δ₁ + 2 * s₀ * δ₂)
    have hw_eq : ∀ t, s₀ ≤ t → greenFun 0 δ₁ δ₂ t s₀ = w t := fun t hst' ↦ by
      rw [greenFun_zero, greenFunZero_def]
      split_ifs; rfl
    have hw_zero : EqOn w 0 (Icc 0 1) := by
      refine h_ode_cont w w' hw_eq (fun t ↦ ?_) (fun t ↦ ?_)
      · have hlin : HasDerivAt (fun x ↦ -2 + δ₁ * (-1 + 2 * x) - s₀ * δ₂ * (1 + s₀ - 2 * x))
            (2 * δ₁ + 2 * s₀ * δ₂) t := by
          have h1 :=
            ((hasDerivAt_const t (-1 : ℝ)).add ((hasDerivAt_id t).const_mul 2)).const_mul δ₁
          have h2 := ((hasDerivAt_const t (1 + s₀)).sub ((hasDerivAt_id t).const_mul 2)).const_mul
            (s₀ * δ₂)
          convert ((hasDerivAt_const t (-2 : ℝ)).add h1).sub h2 using 1
          · ext x; dsimp
          · ring
        exact hlin.const_mul (1 / (2 * δ₂))
      · simpa [w'] using hasDerivAt_const t (w' 0)
    rcases eq_or_lt_of_le hs₀0 with rfl | hs₀_pos
    · have hint0 : ∫ t in (0 : ℝ)..1, greenFun 0 δ₁ δ₂ t 0 = 0 := by
        have hcongr : EqOn (fun t ↦ greenFun 0 δ₁ δ₂ t 0) 0 (uIcc 0 1) := by
          rw [uIcc_of_le zero_le_one]
          intro t ht; dsimp only; rw [hw_eq t ht.1]; exact hw_zero ht
        rw [intervalIntegral.integral_congr hcongr]; simp
      rw [integral_greenFun_t hNR ⟨le_rfl, zero_le_one⟩] at hint0
      exact one_div_ne_zero hMd hint0
    · have hw0 : -2 - δ₁ = s₀ * δ₂ * (1 + s₀) := by
        have h0 := hw_zero ⟨le_rfl, zero_le_one⟩
        dsimp only [w] at h0
        have h1 := (mul_eq_zero.mp h0).resolve_left hpref_ne
        linarith
      have hw1 : -2 + δ₁ = s₀ * δ₂ * (s₀ - 1) := by
        have h1 := hw_zero ⟨zero_le_one, le_rfl⟩
        dsimp only [w] at h1
        have h2 := (mul_eq_zero.mp h1).resolve_left hpref_ne
        linarith
      refine h_contra_sign ?_ ?_
      · rw [greenFun_zero, greenFunZero_def]
        split_ifs with hle0
        · linarith
        · have heq :
              (1 / (2 * δ₂)) * (-2 + δ₁ * (-1 + 2 * 0) - δ₂ * (s₀ - 1) * (s₀ - 2 * 0)) = s₀ := by
            have : -2 + δ₁ * (-1 + 2 * 0) - δ₂ * (s₀ - 1) * (s₀ - 2 * 0) = 2 * δ₂ * s₀ := by
              linear_combination hw0
            rw [this]; field_simp
          linarith
      · rw [greenFun_zero, greenFunZero_def]
        split_ifs with hle1
        · have heq : (1 / (2 * δ₂)) * (-2 + δ₁ * (-1 + 2 * 1) - 0 * δ₂ * (1 + 0 - 2 * 1)) =
              s₀ * (s₀ - 1) / 2 := by
            have : -2 + δ₁ * (-1 + 2 * 1) - 0 * δ₂ * (1 + 0 - 2 * 1) = δ₂ * (s₀ * (s₀ - 1)) := by
              linear_combination hw1
            rw [this]; field_simp
          rw [heq]
          have : s₀ < 1 := hst.trans ht₀1
          nlinarith
        · norm_num at hle1
  · set m := Real.sqrt M
    have hm : 0 < m := Real.sqrt_pos.mpr hpos
    have hsq : m ^ 2 = M := Real.sq_sqrt hpos.le
    have hmpi : m < Real.pi := by rw [Real.sqrt_lt' Real.pi_pos]; exact hM
    have hsin : 0 < Real.sin (m / 2) := sin_half_pos_of_lt_pi hm hmpi
    have hm0 : m ≠ 0 := hm.ne'
    have hsin0 : Real.sin (m / 2) ≠ 0 := hsin.ne'
    have hpref_pos : 0 < 1 / (2 * m * Real.sin (m / 2)) := by positivity
    let R : ℝ → ℝ := fun t ↦
      (δ₂ * Real.cos (m * (1 / 2 - t)) + m * δ₁ * Real.sin (m * (1 / 2 - t))) / (m ^ 2 - δ₂)
    let w : ℝ → ℝ := fun t ↦
      (1 / (2 * m * Real.sin (m / 2))) * (Real.cos (m * (1 / 2 + s₀ - t)) + R t)
    let w' : ℝ → ℝ := fun t ↦
      (1 / (2 * m * Real.sin (m / 2))) * (m * Real.sin (m * (1 / 2 + s₀ - t)) +
        (m * δ₂ * Real.sin (m * (1 / 2 - t)) - m ^ 2 * δ₁ * Real.cos (m * (1 / 2 - t))) /
          (m ^ 2 - δ₂))
    have hw_eq : ∀ t, s₀ ≤ t → greenFun M δ₁ δ₂ t s₀ = w t := fun t hst' ↦ by
      rw [greenFun_of_pos hpos, greenFunPos_def]
      split_ifs; rfl
    have hw_zero : EqOn w 0 (Icc 0 1) := by
      refine h_ode_cont w w' hw_eq (fun t ↦ ?_) (fun t ↦ ?_)
      · have l1 : HasDerivAt (fun x ↦ m * (1 / 2 + s₀ - x)) (-m) t := by
          simpa using (((hasDerivAt_const t (1 / 2 + s₀)).sub (hasDerivAt_id t)).const_mul m)
        have l2 : HasDerivAt (fun x ↦ m * (1 / 2 - x)) (-m) t := by
          simpa using (((hasDerivAt_const t (1 / 2 : ℝ)).sub (hasDerivAt_id t)).const_mul m)
        convert (l1.cos.add (((l2.cos.const_mul δ₂).add
          (l2.sin.const_mul (m * δ₁))).div_const (m ^ 2 - δ₂))).const_mul
          (1 / (2 * m * Real.sin (m / 2))) using 1
        dsimp [w']; ring
      · have l1 : HasDerivAt (fun x ↦ m * (1 / 2 + s₀ - x)) (-m) t := by
          simpa using (((hasDerivAt_const t (1 / 2 + s₀)).sub (hasDerivAt_id t)).const_mul m)
        have l2 : HasDerivAt (fun x ↦ m * (1 / 2 - x)) (-m) t := by
          simpa using (((hasDerivAt_const t (1 / 2 : ℝ)).sub (hasDerivAt_id t)).const_mul m)
        convert ((l1.sin.const_mul m).add (((l2.sin.const_mul (m * δ₂)).sub
          (l2.cos.const_mul (m ^ 2 * δ₁))).div_const (m ^ 2 - δ₂))).const_mul
          (1 / (2 * m * Real.sin (m / 2))) using 1
        dsimp [w', w, R]; rw [← hsq]; ring
    rcases eq_or_lt_of_le hs₀0 with rfl | hs₀_pos
    · have hint0 : ∫ t in (0 : ℝ)..1, greenFun M δ₁ δ₂ t 0 = 0 := by
        have hcongr : EqOn (fun t ↦ greenFun M δ₁ δ₂ t 0) 0 (uIcc 0 1) := by
          rw [uIcc_of_le zero_le_one]
          intro t ht; dsimp only; rw [hw_eq t ht.1]; exact hw_zero ht
        rw [intervalIntegral.integral_congr hcongr]; simp
      rw [integral_greenFun_t hNR ⟨le_rfl, zero_le_one⟩] at hint0
      exact one_div_ne_zero hMd hint0
    · have hR0 : R 0 = -Real.cos (m * (1 / 2 + s₀ - 0)) := by
        have h0 := hw_zero ⟨le_rfl, zero_le_one⟩
        dsimp only [w] at h0
        have h1 := (mul_eq_zero.mp h0).resolve_left hpref_pos.ne'
        linarith
      have hR1 : R 1 = -Real.cos (m * (1 / 2 + s₀ - 1)) := by
        have h1 := hw_zero ⟨zero_le_one, le_rfl⟩
        dsimp only [w] at h1
        have h2 := (mul_eq_zero.mp h1).resolve_left hpref_pos.ne'
        linarith
      refine h_contra_sign ?_ ?_
      · rw [greenFun_of_pos hpos, greenFunPos_def]
        split_ifs with hle0
        · linarith
        · change (1 / (2 * m * Real.sin (m / 2))) *
            (Real.cos (m * (1 / 2 + 0 - s₀)) + R 0) > 0
          rw [hR0]
          have e1 : m * (1 / 2 + s₀ - 0) = m / 2 + m * s₀ := by ring
          have e2 : m * (1 / 2 + 0 - s₀) = m / 2 - m * s₀ := by ring
          rw [e1, e2, Real.cos_add, Real.cos_sub]
          have hdiff :
              (Real.cos (m / 2) * Real.cos (m * s₀) + Real.sin (m / 2) * Real.sin (m * s₀)) +
              -(Real.cos (m / 2) * Real.cos (m * s₀) - Real.sin (m / 2) * Real.sin (m * s₀)) =
              2 * Real.sin (m / 2) * Real.sin (m * s₀) := by ring
          rw [hdiff]
          have hsins : 0 < Real.sin (m * s₀) :=
            Real.sin_pos_of_pos_of_lt_pi (mul_pos hm hs₀_pos) (by nlinarith [hst.trans ht₀1])
          positivity
      · rw [greenFun_of_pos hpos, greenFunPos_def]
        split_ifs with hle1
        · change (1 / (2 * m * Real.sin (m / 2))) *
            (Real.cos (m * (1 / 2 + 0 - 1)) + R 1) < 0
          rw [hR1]
          have e1 : Real.cos (m * (1 / 2 + 0 - 1)) = Real.cos (m / 2) := by
            have : m * (1 / 2 + 0 - 1) = -(m / 2) := by ring
            rw [this, Real.cos_neg]
          rw [e1]
          have hlt : Real.cos (m / 2) < Real.cos (m * |1 / 2 - s₀|) := by
            apply Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith)
            have habs : |1 / 2 - s₀| < 1 / 2 :=
              abs_lt.mpr ⟨by linarith [hst.trans ht₀1], by linarith⟩
            nlinarith
          have e2 : Real.cos (m * (1 / 2 + s₀ - 1)) = Real.cos (m * |1 / 2 - s₀|) := by
            rcases le_total (1 / 2) s₀ with hge | hle
            · rw [abs_of_nonpos (by linarith)]
              have : m * (1 / 2 + s₀ - 1) = m * -(1 / 2 - s₀) := by ring
              rw [this]
            · rw [abs_of_nonneg (by linarith), ← Real.cos_neg]
              congr 1; ring
          rw [e2]
          exact mul_neg_of_pos_of_neg hpref_pos (by linarith)
        · norm_num at hle1

/-- Vanishing-locus characterization for constant-sign Green's functions (Lemma 3.2,
): if `M < π²`, `δ₂ ≠ M`, and `G_{M, δ₁, δ₂}` has constant sign on
`[0, 1] × [0, 1]` and vanishes at `(t₀, s₀) ∈ [0, 1] × [0, 1]`, then `t₀ = 0`, `t₀ = 1`, or
`t₀ = s₀`. -/
public theorem vanish_point_of_constant_sign {M δ₁ δ₂ t₀ s₀ : ℝ}
    (hM : M < Real.pi ^ 2) (hδ : δ₂ ≠ M)
    (hcs : (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ greenFun M δ₁ δ₂ t s) ∨
           (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, greenFun M δ₁ δ₂ t s ≤ 0))
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    (hvan : greenFun M δ₁ δ₂ t₀ s₀ = 0) :
    t₀ = 0 ∨ t₀ = 1 ∨ t₀ = s₀ := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨ht0, ht1, hts⟩
  have ht₀_int : 0 < t₀ ∧ t₀ < 1 :=
    ⟨lt_of_le_of_ne ht₀.1 (Ne.symm ht0), lt_of_le_of_ne ht₀.2 ht1⟩
  rcases lt_or_gt_of_ne hts with hlt | hgt
  · have hcs' : (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ greenFun M (-δ₁) δ₂ t s) ∨
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, greenFun M (-δ₁) δ₂ t s ≤ 0) := by
      rcases hcs with hge | hle
      · left; intro t ht s hs
        have hsym := greenFun_symm M (-δ₁) δ₂ t s
        simp only [neg_neg] at hsym
        rw [hsym]
        exact hge (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
          (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      · right; intro t ht s hs
        have hsym := greenFun_symm M (-δ₁) δ₂ t s
        simp only [neg_neg] at hsym
        rw [hsym]
        exact hle (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
          (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hvan' : greenFun M (-δ₁) δ₂ (1 - t₀) (1 - s₀) = 0 := by
      rw [← greenFun_symm M δ₁ δ₂ t₀ s₀, hvan]
    exact not_vanish_lower_of_constant_sign hM hδ hcs'
      (by linarith [hs₀.2]) (by linarith) (by linarith [ht₀_int.1]) hvan'
  · exact not_vanish_lower_of_constant_sign hM hδ hcs hs₀.1 hgt ht₀_int.2 hvan

private theorem eqOn_zero_of_integral_mul_eq_zero {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1))
    (h : ∀ σ : ℝ → ℝ, ContinuousOn σ (Icc 0 1) → ∫ s in (0 : ℝ)..1, f s * σ s = 0) :
    EqOn f 0 (Icc 0 1) := by
  have hsq : ∫ s in (0 : ℝ)..1, f s * f s = 0 := h f hf
  have hcont : ContinuousOn (fun s ↦ f s * f s) (Icc 0 1) := hf.mul hf
  intro s₀ ⟨hs₀0, hs₀1⟩
  by_contra hne
  change f s₀ ≠ 0 at hne
  have hpos : 0 < f s₀ * f s₀ := mul_self_pos.mpr hne
  set c : ℝ := (f s₀ * f s₀) / 2
  have hc : 0 < c := half_pos hpos
  have hmem : {s | c < f s * f s} ∈ 𝓝[Icc (0 : ℝ) 1] s₀ :=
    hcont s₀ ⟨hs₀0, hs₀1⟩ (Ioi_mem_nhds (by dsimp [c]; linarith))
  rw [Metric.mem_nhdsWithin_iff] at hmem
  rcases hmem with ⟨ε, hε, hball⟩
  set a : ℝ := max 0 (s₀ - ε / 2)
  set b : ℝ := min 1 (s₀ + ε / 2)
  have hab : a < b := by
    dsimp [a, b]
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    constructor <;> constructor <;> linarith
  have ha0 : 0 ≤ a := le_max_left _ _
  have hb1 : b ≤ 1 := min_le_left _ _
  have hint01 : IntervalIntegrable (fun s ↦ f s * f s) MeasureTheory.volume 0 1 :=
    hcont.intervalIntegrable_of_Icc zero_le_one
  have hint0a : IntervalIntegrable (fun s ↦ f s * f s) MeasureTheory.volume 0 a :=
    hint01.mono_set (by
      rw [uIcc_of_le ha0, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_right (hab.le.trans hb1))
  have hintab : IntervalIntegrable (fun s ↦ f s * f s) MeasureTheory.volume a b :=
    hint01.mono_set (by
      rw [uIcc_of_le hab.le, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc ha0 hb1)
  have hintb1 : IntervalIntegrable (fun s ↦ f s * f s) MeasureTheory.volume b 1 :=
    hint01.mono_set (by
      rw [uIcc_of_le hb1, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_left (ha0.trans hab.le))
  have hsplit : (∫ s in (0 : ℝ)..1, f s * f s) =
      (∫ s in (0 : ℝ)..a, f s * f s) + (∫ s in a..b, f s * f s) + (∫ s in b..1, f s * f s) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hint0a hintab,
      intervalIntegral.integral_add_adjacent_intervals (hint0a.trans hintab) hintb1]
  have hge0a : 0 ≤ ∫ s in (0 : ℝ)..a, f s * f s :=
    intervalIntegral.integral_nonneg ha0 fun s _ ↦ mul_self_nonneg (f s)
  have hgeb1 : 0 ≤ ∫ s in b..1, f s * f s :=
    intervalIntegral.integral_nonneg hb1 fun s _ ↦ mul_self_nonneg (f s)
  have hgeab : c * (b - a) ≤ ∫ s in a..b, f s * f s := by
    have hconst : (∫ _ in a..b, c) = c * (b - a) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hconst]
    apply intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hintab
    intro s hs
    have hmem_Icc : s ∈ Icc (0 : ℝ) 1 := ⟨ha0.trans hs.1, hs.2.trans hb1⟩
    have hdist : dist s s₀ < ε := by
      rw [Real.dist_eq, abs_lt]
      have h1 : s₀ - ε / 2 ≤ s := (le_max_right _ _).trans hs.1
      have h2 : s ≤ s₀ + ε / 2 := hs.2.trans (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩
    exact (hball ⟨hdist, hmem_Icc⟩).le
  have hpos_int : 0 < c * (b - a) := mul_pos hc (sub_pos.mpr hab)
  linarith

/-- Uniqueness of the Green's kernel: any continuous kernel `G` on `[0, 1] × [0, 1]` representing
solutions of `IsPerturbedPeriodicSol M δ₁ δ₂` for all continuous `σ` on `[0, 1]` equals
`greenFun M δ₁ δ₂` on `[0, 1] × [0, 1]`. -/
public theorem eq_greenFun_of_isGreenKernel {M δ₁ δ₂ : ℝ} (hNR : IsNonResonant M δ₂)
    {G : ℝ → ℝ → ℝ} (hG : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1))
    (hrep : ∀ σ : ℝ → ℝ, ContinuousOn σ (Icc 0 1) →
      IsPerturbedPeriodicSol M δ₁ δ₂ σ (fun t ↦ ∫ s in (0 : ℝ)..1, G t s * σ s)) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, G t s = greenFun M δ₁ δ₂ t s := by
  intro t ht
  have hcont : ContinuousOn (fun s ↦ G t s - greenFun M δ₁ δ₂ t s) (Icc 0 1) := by
    have h1 : ContinuousOn (fun s ↦ G t s) (Icc 0 1) :=
      hG.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun s hs ↦ ⟨ht, hs⟩)
    exact h1.sub (continuous_greenFun_right M δ₁ δ₂ t).continuousOn
  have hzero := eqOn_zero_of_integral_mul_eq_zero hcont fun σ hσ ↦ by
    have heq := eqOn_greenIntegral_of_isPerturbedPeriodicSol hNR hσ (hrep σ hσ) ht
    have hi1 : IntervalIntegrable (fun s ↦ G t s * σ s) MeasureTheory.volume 0 1 := by
      have h1 : ContinuousOn (fun s ↦ G t s) (Icc 0 1) :=
        hG.comp (continuous_const.prodMk continuous_id).continuousOn (fun s hs ↦ ⟨ht, hs⟩)
      exact (h1.mul hσ).intervalIntegrable_of_Icc zero_le_one
    have hi2 : IntervalIntegrable (fun s ↦ greenFun M δ₁ δ₂ t s * σ s) MeasureTheory.volume 0 1 :=
      ((continuous_greenFun_right M δ₁ δ₂ t).continuousOn.mul hσ).intervalIntegrable_of_Icc
        zero_le_one
    have hfun : (fun s ↦ (G t s - greenFun M δ₁ δ₂ t s) * σ s) =
        fun s ↦ G t s * σ s - greenFun M δ₁ δ₂ t s * σ s := funext fun s ↦ by ring
    rw [hfun, intervalIntegral.integral_sub hi1 hi2]
    exact sub_eq_zero.mpr heq
  intro s hs
  exact sub_eq_zero.mp (hzero hs)

end Papers.arxiv_2201_09843
