/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciolli, Francesco Fidaleo, "Spectral
   actions for q-particles and their asymptotics", arXiv:2210.06395,
   https://arxiv.org/abs/2210.06395, DOI: https://doi.org/10.1088/1751-8121/ac93ce. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2210_06395.ContinuumLimit
public import Papers.arxiv_2210_06395.FiniteVolumeMassless

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Source Erratum 4 Disproof (`\eqref{anzaf}` at `d = 2, q = 0`) for `arXiv:2210.06395`

Standard-Lean-axiom disproof of the conjectured multi-dimensional massless expansion `\eqref{anzaf}`
(`asyquJTPArev.tex:995–1001`) in dimension `d = 2` for `q = 0, z = c = h = L = 1`, from Fabio
Ciolli and Francesco Fidaleo, *"Spectral actions for $q$-particles and their asymptotics"*
(`arXiv:2210.06395`):

* Uniform `O(1)` bound `|S₂(β) - 2π / β²| ≤ 198` on `β ∈ (0, 1)` via cell-midpoint averaging on
  unit squares centered at `k ∈ ℤ²` (exact cancellation of the `4/β` subleading boundary term).
* Refutation of `\eqref{anzaf}` for any remainder `R = o(1/β)` and at every truncation order `N`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2210_06395

private lemma card_square_shell_le (m : ℕ) (hm : 1 ≤ m) :
    Set.ncard {k : Fin 2 → ℤ | max (k 0).natAbs (k 1).natAbs = m} ≤ 12 * m := by
  let S₀ : Set (Fin 2 → ℤ) :=
    Set.image (fun y : ℤ ↦ ![ (m : ℤ), y]) (Set.Icc (-(m : ℤ)) (m : ℤ)) ∪
    Set.image (fun y : ℤ ↦ ![-(m : ℤ), y]) (Set.Icc (-(m : ℤ)) (m : ℤ)) ∪
    Set.image (fun x : ℤ ↦ ![x, (m : ℤ)]) (Set.Icc (-(m : ℤ)) (m : ℤ)) ∪
    Set.image (fun x : ℤ ↦ ![x, -(m : ℤ)]) (Set.Icc (-(m : ℤ)) (m : ℤ))
  have hsub : {k : Fin 2 → ℤ | max (k 0).natAbs (k 1).natAbs = m} ⊆ S₀ := by
    intro k hk
    change max (k 0).natAbs (k 1).natAbs = m at hk
    have h0le : k 0 ∈ Set.Icc (-(m : ℤ)) (m : ℤ) := by
      have : (k 0).natAbs ≤ m := hk ▸ le_max_left _ _
      exact ⟨by omega, by omega⟩
    have h1le : k 1 ∈ Set.Icc (-(m : ℤ)) (m : ℤ) := by
      have : (k 1).natAbs ≤ m := hk ▸ le_max_right _ _
      exact ⟨by omega, by omega⟩
    have hext : ∀ a b : ℤ, k 0 = a → k 1 = b → ![a, b] = k := fun a b ha hb ↦ by
      ext i; fin_cases i <;> [exact ha.symm; exact hb.symm]
    rcases max_choice (k 0).natAbs (k 1).natAbs with hmax | hmax
    · have habs0 : (k 0).natAbs = m := hk.symm.trans hmax ▸ rfl
      rcases Int.natAbs_eq (k 0) with hpos | hneg
      · exact Or.inl (Or.inl (Or.inl ⟨k 1, h1le, hext _ _ (by rw [hpos, habs0]) rfl⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨k 1, h1le, hext _ _ (by rw [hneg, habs0]) rfl⟩))
    · have habs1 : (k 1).natAbs = m := hk.symm.trans hmax ▸ rfl
      rcases Int.natAbs_eq (k 1) with hpos | hneg
      · exact Or.inl (Or.inr ⟨k 0, h0le, hext _ _ rfl (by rw [hpos, habs1])⟩)
      · exact Or.inr ⟨k 0, h0le, hext _ _ rfl (by rw [hneg, habs1])⟩
  have hfinI : (Set.Icc (-(m : ℤ)) (m : ℤ)).Finite := Set.finite_Icc _ _
  have hcardI : (Set.Icc (-(m : ℤ)) (m : ℤ)).ncard = 2 * m + 1 := by
    have hset : Set.Icc (-(m : ℤ)) (m : ℤ) = (Finset.Icc (-(m : ℤ)) (m : ℤ) : Set ℤ) := by
      ext x; simp
    rw [hset, Set.ncard_coe_finset, Int.card_Icc]
    omega
  have hfinS : S₀.Finite := (((hfinI.image _).union (hfinI.image _)).union
    (hfinI.image _)).union (hfinI.image _)
  have hcardS : S₀.ncard ≤ 4 * (2 * m + 1) := by
    have h1 := Set.ncard_union_le
      (Set.image (fun y : ℤ ↦ ![(m : ℤ), y]) (Set.Icc (-(m : ℤ)) (m : ℤ)) ∪
        Set.image (fun y : ℤ ↦ ![-(m : ℤ), y]) (Set.Icc (-(m : ℤ)) (m : ℤ)) ∪
        Set.image (fun x : ℤ ↦ ![x, (m : ℤ)]) (Set.Icc (-(m : ℤ)) (m : ℤ)))
      (Set.image (fun x : ℤ ↦ ![x, -(m : ℤ)]) (Set.Icc (-(m : ℤ)) (m : ℤ)))
    have h2 := Set.ncard_union_le
      (Set.image (fun y : ℤ ↦ ![(m : ℤ), y]) (Set.Icc (-(m : ℤ)) (m : ℤ)) ∪
        Set.image (fun y : ℤ ↦ ![-(m : ℤ), y]) (Set.Icc (-(m : ℤ)) (m : ℤ)))
      (Set.image (fun x : ℤ ↦ ![x, (m : ℤ)]) (Set.Icc (-(m : ℤ)) (m : ℤ)))
    have h3 := Set.ncard_union_le
      (Set.image (fun y : ℤ ↦ ![(m : ℤ), y]) (Set.Icc (-(m : ℤ)) (m : ℤ)))
      (Set.image (fun y : ℤ ↦ ![-(m : ℤ), y]) (Set.Icc (-(m : ℤ)) (m : ℤ)))
    have hi1 := (Set.ncard_image_le hfinI (f := fun y : ℤ ↦ ![(m : ℤ), y])).trans_eq hcardI
    have hi2 := (Set.ncard_image_le hfinI (f := fun y : ℤ ↦ ![-(m : ℤ), y])).trans_eq hcardI
    have hi3 := (Set.ncard_image_le hfinI (f := fun x : ℤ ↦ ![x, (m : ℤ)])).trans_eq hcardI
    have hi4 := (Set.ncard_image_le hfinI (f := fun x : ℤ ↦ ![x, -(m : ℤ)])).trans_eq hcardI
    dsimp only [S₀]
    omega
  have hle := Set.ncard_le_ncard hsub hfinS
  omega

private lemma symmetric_second_diff_exp_norm_le {β : ℝ} (hβ0 : 0 < β)
    (k : Fin 2 → ℤ) (hm : 2 ≤ max (k 0).natAbs (k 1).natAbs)
    (u : Fin 2 → ℝ) (hu : ∀ i : Fin 2, |u i| ≤ 1 / 2) :
    |(Real.exp (-β * ‖WithLp.toLp 2 (fun i : Fin 2 ↦ (k i : ℝ) + u i)‖) +
        Real.exp (-β * ‖WithLp.toLp 2 (fun i : Fin 2 ↦ (k i : ℝ) - u i)‖)) / 2 -
      Real.exp (-β * ‖WithLp.toLp 2 (fun i : Fin 2 ↦ (k i : ℝ))‖)| ≤
      (β ^ 2 + 2 * β / ((max (k 0).natAbs (k 1).natAbs : ℕ) : ℝ)) *
        Real.exp (-β * ((max (k 0).natAbs (k 1).natAbs : ℕ) : ℝ) / 2) := by
  set m : ℕ := max (k 0).natAbs (k 1).natAbs
  let a₀ : ℝ := k 0
  let a₁ : ℝ := k 1
  let b₀ : ℝ := u 0
  let b₁ : ℝ := u 1
  let s : ℝ → ℝ := fun t ↦ (a₀ + t * b₀) ^ 2 + (a₁ + t * b₁) ^ 2
  let r : ℝ → ℝ := fun t ↦ Real.sqrt (s t)
  let h : ℝ → ℝ := fun t ↦ Real.exp (-β * r t)
  let sdot : ℝ → ℝ := fun t ↦ (a₀ + t * b₀) * b₀ + (a₁ + t * b₁) * b₁
  let r₁ : ℝ → ℝ := fun t ↦ sdot t / r t
  let r₂ : ℝ → ℝ := fun t ↦ ((b₀ ^ 2 + b₁ ^ 2) * s t - (sdot t) ^ 2) / (r t) ^ 3
  let h₁ : ℝ → ℝ := fun t ↦ -β * r₁ t * h t
  let h₂ : ℝ → ℝ := fun t ↦ (β ^ 2 * (r₁ t) ^ 2 - β * r₂ t) * h t
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hr_ge : ∀ t ∈ Set.Icc (-1 : ℝ) 1, (m : ℝ) / 2 ≤ r t := fun t ht ↦ by
    have ht1 : |t| ≤ 1 := abs_le.mpr ht
    have hcoord_sq : ((m : ℝ) - 1 / 2) ^ 2 ≤ s t := by
      rcases max_choice (k 0).natAbs (k 1).natAbs with hmax | hmax
      · have hm0 : (k 0).natAbs = m := hmax.symm
        have hk0 : |(k 0 : ℝ)| = m := by
          rcases Int.natAbs_eq (k 0) with hpos | hneg
          · have : k 0 = (m : ℤ) := by rw [hpos, hm0]
            rw [this, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg m)]
          · have : k 0 = -(m : ℤ) := by rw [hneg, hm0]
            rw [this, Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg m)]
        have hb0 : |t * b₀| ≤ 1 / 2 := by
          rw [abs_mul]
          exact (mul_le_mul ht1 (hu 0) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        have htri : (m : ℝ) - 1 / 2 ≤ |a₀ + t * b₀| := by
          have := abs_sub_abs_le_abs_add a₀ (t * b₀)
          dsimp only [a₀] at *
          linarith
        have hsq := pow_le_pow_left₀ (by linarith) htri 2
        rw [sq_abs] at hsq
        exact hsq.trans (le_add_of_nonneg_right (sq_nonneg _))
      · have hm1 : (k 1).natAbs = m := hmax.symm
        have hk1 : |(k 1 : ℝ)| = m := by
          rcases Int.natAbs_eq (k 1) with hpos | hneg
          · have : k 1 = (m : ℤ) := by rw [hpos, hm1]
            rw [this, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg m)]
          · have : k 1 = -(m : ℤ) := by rw [hneg, hm1]
            rw [this, Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg m)]
        have hb1 : |t * b₁| ≤ 1 / 2 := by
          rw [abs_mul]
          exact (mul_le_mul ht1 (hu 1) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        have htri : (m : ℝ) - 1 / 2 ≤ |a₁ + t * b₁| := by
          have := abs_sub_abs_le_abs_add a₁ (t * b₁)
          dsimp only [a₁] at *
          linarith
        have hsq := pow_le_pow_left₀ (by linarith) htri 2
        rw [sq_abs] at hsq
        exact hsq.trans (le_add_of_nonneg_left (sq_nonneg _))
    exact Real.le_sqrt_of_sq_le ((pow_le_pow_left₀ (by positivity) (by linarith) 2).trans hcoord_sq)
  have hs_pos : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 < s t := fun t ht ↦ by
    have hr0 : 0 < r t := (by positivity : (0 : ℝ) < (m : ℝ) / 2).trans_le (hr_ge t ht)
    exact (Real.sqrt_pos.mp hr0)
  have hr_pos : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 < r t := fun t ht ↦
    (by positivity : (0 : ℝ) < (m : ℝ) / 2).trans_le (hr_ge t ht)
  have hb_sq_le : b₀ ^ 2 + b₁ ^ 2 ≤ 1 / 2 := by
    have h0 : b₀ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hu 0) 2
    have h1 : b₁ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hu 1) 2
    linarith
  have hd_s : ∀ t : ℝ, HasDerivAt s (2 * sdot t) t := fun t ↦ by
    have h0 : HasDerivAt (fun x ↦ (a₀ + x * b₀) ^ 2) (2 * (a₀ + t * b₀) * b₀) t := by
      have hid : HasDerivAt (fun x ↦ a₀ + x * b₀) b₀ t := by
        simpa using ((hasDerivAt_id t).mul_const b₀).const_add a₀
      simpa [pow_one] using hid.fun_pow 2
    have h1 : HasDerivAt (fun x ↦ (a₁ + x * b₁) ^ 2) (2 * (a₁ + t * b₁) * b₁) t := by
      have hid : HasDerivAt (fun x ↦ a₁ + x * b₁) b₁ t := by
        simpa using ((hasDerivAt_id t).mul_const b₁).const_add a₁
      simpa [pow_one] using hid.fun_pow 2
    refine (h0.add h1).congr_deriv ?_
    dsimp only [sdot]; ring
  have hd_sdot : ∀ t : ℝ, HasDerivAt sdot (b₀ ^ 2 + b₁ ^ 2) t := fun t ↦ by
    have h0 : HasDerivAt (fun x ↦ (a₀ + x * b₀) * b₀) (b₀ ^ 2) t := by
      have hid : HasDerivAt (fun x ↦ a₀ + x * b₀) b₀ t := by
        simpa using ((hasDerivAt_id t).mul_const b₀).const_add a₀
      simpa [sq] using hid.mul_const b₀
    have h1 : HasDerivAt (fun x ↦ (a₁ + x * b₁) * b₁) (b₁ ^ 2) t := by
      have hid : HasDerivAt (fun x ↦ a₁ + x * b₁) b₁ t := by
        simpa using ((hasDerivAt_id t).mul_const b₁).const_add a₁
      simpa [sq] using hid.mul_const b₁
    exact h0.add h1
  have hd_r : ∀ t ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt r (r₁ t) t := fun t ht ↦ by
    refine ((hd_s t).sqrt (hs_pos t ht).ne').congr_deriv ?_
    dsimp only [r₁, r]
    field_simp [(Real.sqrt_pos.mpr (hs_pos t ht)).ne']
  have hd_r₁ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt r₁ (r₂ t) t := fun t ht ↦ by
    have hq := (hd_sdot t).div (hd_r t ht) (hr_pos t ht).ne'
    refine hq.congr_deriv ?_
    dsimp only [r₂, r₁, r]
    have hsq : Real.sqrt (s t) ^ 2 = s t := Real.sq_sqrt (hs_pos t ht).le
    field_simp [(hr_pos t ht).ne']
    rw [hsq]
  have hd_h : ∀ t ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt h (h₁ t) t := fun t ht ↦ by
    refine (((hd_r t ht).const_mul (-β)).exp).congr_deriv ?_
    dsimp only [h₁, h]
    ring
  have hd_h₁ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt h₁ (h₂ t) t := fun t ht ↦ by
    have hprod := (((hd_r₁ t ht).const_mul (-β)).mul (hd_h t ht))
    refine hprod.congr_deriv ?_
    dsimp only [h₂, h₁]
    ring
  have h₂_bd : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      |h₂ t| ≤ (β ^ 2 + 2 * β / (m : ℝ)) * Real.exp (-β * (m : ℝ) / 2) := fun t ht ↦ by
    have hrs : (r t) ^ 2 = s t := Real.sq_sqrt (hs_pos t ht).le
    have hr₁_sq : (r₁ t) ^ 2 ≤ 1 := by
      dsimp only [r₁]
      rw [div_pow, hrs, div_le_one (hs_pos t ht)]
      have hlag : (sdot t) ^ 2 ≤ (b₀ ^ 2 + b₁ ^ 2) * s t := by
        dsimp only [sdot, s]
        nlinarith [sq_nonneg ((a₀ + t * b₀) * b₁ - (a₁ + t * b₁) * b₀)]
      exact hlag.trans (mul_le_of_le_one_left (hs_pos t ht).le (by linarith))
    have hr₂_bd : 0 ≤ r₂ t ∧ r₂ t ≤ 2 / (m : ℝ) := by
      have hnum0 : 0 ≤ (b₀ ^ 2 + b₁ ^ 2) * s t - (sdot t) ^ 2 := by
        dsimp only [sdot, s]
        nlinarith [sq_nonneg ((a₀ + t * b₀) * b₁ - (a₁ + t * b₁) * b₀)]
      have hnum_le : (b₀ ^ 2 + b₁ ^ 2) * s t - (sdot t) ^ 2 ≤ 1 * (r t) ^ 2 := by
        rw [hrs, one_mul]
        nlinarith [sq_nonneg (sdot t), hs_pos t ht]
      constructor
      · exact div_nonneg hnum0 (pow_nonneg (hr_pos t ht).le 3)
      · calc
          r₂ t ≤ (1 * (r t) ^ 2) / (r t) ^ 3 :=
              div_le_div_of_nonneg_right hnum_le (pow_nonneg (hr_pos t ht).le 3)
          _ = 1 / r t := by
              rw [one_mul, pow_succ]
              field_simp [(hr_pos t ht).ne']
          _ ≤ 1 / ((m : ℝ) / 2) :=
              one_div_le_one_div_of_le (by positivity) (hr_ge t ht)
          _ = 2 / (m : ℝ) := by ring
    have hh_bd : 0 ≤ h t ∧ h t ≤ Real.exp (-β * (m : ℝ) / 2) := by
      refine ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr ?_⟩
      have := hr_ge t ht
      nlinarith
    have hcoeff_bd : |β ^ 2 * (r₁ t) ^ 2 - β * r₂ t| ≤ β ^ 2 + 2 * β / (m : ℝ) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (sq_nonneg β), abs_of_nonneg (sq_nonneg (r₁ t)),
        abs_mul, abs_of_pos hβ0, abs_of_nonneg hr₂_bd.1]
      have h1 : β ^ 2 * (r₁ t) ^ 2 ≤ β ^ 2 := mul_le_of_le_one_right (sq_nonneg β) hr₁_sq
      have h2 : β * r₂ t ≤ 2 * β / (m : ℝ) := by
        calc β * r₂ t ≤ β * (2 / (m : ℝ)) := mul_le_mul_of_nonneg_left hr₂_bd.2 hβ0.le
          _ = 2 * β / (m : ℝ) := by ring
      linarith
    dsimp only [h₂]
    rw [abs_mul, abs_of_nonneg hh_bd.1]
    exact mul_le_mul hcoeff_bd hh_bd.2 hh_bd.1 (by positivity)
  let g : ℝ → ℝ := fun t ↦ (h t + h (-t)) / 2 - h 0
  let g₁ : ℝ → ℝ := fun t ↦ (h₁ t - h₁ (-t)) / 2
  let g₂ : ℝ → ℝ := fun t ↦ (h₂ t + h₂ (-t)) / 2
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g₁ t) t := fun t ht ↦ by
    have ht1 : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    have htn1 : -t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hneg : HasDerivAt (fun x ↦ h (-x)) (-h₁ (-t)) t :=
      ((hd_h (-t) htn1).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
    refine ((((hd_h t ht1).add hneg).div_const 2).sub_const (h 0)).congr_deriv ?_
    dsimp only [g₁]; ring
  have hg₁_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g₁ (g₂ t) t := fun t ht ↦ by
    have ht1 : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    have htn1 : -t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hneg : HasDerivAt (fun x ↦ h₁ (-x)) (-h₂ (-t)) t :=
      ((hd_h₁ (-t) htn1).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
    refine (((hd_h₁ t ht1).sub hneg).div_const 2).congr_deriv ?_
    dsimp only [g₂]; ring
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := fun t ht ↦
    (hg_deriv t ht).continuousAt.continuousWithinAt
  have hg_mvt : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g₁ t) t := fun t ht ↦
    hg_deriv t (Set.Ioo_subset_Icc_self ht)
  obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope g g₁ zero_lt_one hg_cont hg_mvt
  have hg₁_cont : ContinuousOn g₁ (Set.Icc 0 c₁) := fun t ht ↦
    (hg₁_deriv t ⟨ht.1, ht.2.trans hc₁.2.le⟩).continuousAt.continuousWithinAt
  have hg₁_mvt : ∀ t ∈ Set.Ioo (0 : ℝ) c₁, HasDerivAt g₁ (g₂ t) t := fun t ht ↦
    hg₁_deriv t ⟨ht.1.le, ht.2.le.trans hc₁.2.le⟩
  obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope g₁ g₂ hc₁.1 hg₁_cont hg₁_mvt
  have hg0 : g 0 = 0 := by dsimp only [g]; rw [neg_zero]; ring
  have hg₁0 : g₁ 0 = 0 := by dsimp only [g₁]; rw [neg_zero, sub_self, zero_div]
  rw [hg0, sub_zero, sub_zero, div_one] at hslope₁
  rw [hg₁0, sub_zero, sub_zero] at hslope₂
  have hc₂_mem : c₂ ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [hc₂.1], hc₂.2.le.trans hc₁.2.le⟩
  have hnc₂_mem : -c₂ ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [hc₂.2, hc₁.2], by linarith [hc₂.1]⟩
  have hg1_bd : |g 1| ≤ (β ^ 2 + 2 * β / (m : ℝ)) * Real.exp (-β * (m : ℝ) / 2) := by
    rw [← hslope₁, ← (eq_div_iff hc₁.1.ne').mp hslope₂, abs_mul, abs_of_pos hc₁.1]
    have hg₂_bd : |g₂ c₂| ≤ (β ^ 2 + 2 * β / (m : ℝ)) * Real.exp (-β * (m : ℝ) / 2) := by
      dsimp only [g₂]
      have h2abs : |(2 : ℝ)| = 2 := abs_of_pos zero_lt_two
      rw [abs_div, h2abs]
      have hsum_bd := (abs_add_le (h₂ c₂) (h₂ (-c₂))).trans
        (add_le_add (h₂_bd c₂ hc₂_mem) (h₂_bd (-c₂) hnc₂_mem))
      linarith
    exact (mul_le_mul_of_nonneg_right hg₂_bd hc₁.1.le).trans
      (mul_le_of_le_one_right (by positivity) hc₁.2.le)
  have h1_eq : h 1 = Real.exp (-β * ‖WithLp.toLp 2 (fun i : Fin 2 ↦ (k i : ℝ) + u i)‖) := by
    dsimp only [h, r, s, a₀, a₁, b₀, b₁]
    congr 2
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hm1_eq : h (-1) = Real.exp (-β * ‖WithLp.toLp 2 (fun i : Fin 2 ↦ (k i : ℝ) - u i)‖) := by
    dsimp only [h, r, s, a₀, a₁, b₀, b₁]
    congr 2
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Fin.isValue, Real.norm_eq_abs, sq_abs, neg_mul, one_mul, ← sub_eq_add_neg]
  have h0_eq : h 0 = Real.exp (-β * ‖WithLp.toLp 2 (fun i : Fin 2 ↦ (k i : ℝ))‖) := by
    dsimp only [h, r, s, a₀, a₁]
    congr 2
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  dsimp only [g] at hg1_bd
  rw [h1_eq, hm1_eq, h0_eq] at hg1_bd
  dsimp only [m] at hg1_bd
  exact hg1_bd

private lemma exp_neg_half_one_sub_ge {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    β / 3 ≤ 1 - Real.exp (-β / 2) := by
  have hexp : 1 + β / 2 ≤ Real.exp (β / 2) := by linarith [Real.add_one_le_exp (β / 2)]
  have hinv : Real.exp (-β / 2) ≤ (1 + β / 2)⁻¹ := by
    rw [neg_div, Real.exp_neg]
    exact inv_anti₀ (by linarith) hexp
  have hfrac : β / 3 ≤ 1 - (1 + β / 2)⁻¹ := by
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  linarith

/-- Uniform $O(1)$ bound on `S₂(β) - 2π / β²` for `β ∈ (0, 1)` (`d = 2, q = 0, z = c = h = L = 1`).
Because the quadrant interior corrections cancel the axis terms at order `1/β`, there is no
`4 / β` subleading term (`asyquJTPArev.tex`, `\eqref{anzaf}`, `L995–1001`). -/
theorem torusMasslessNumber_two_zero_sub_leading_bounded :
    ∃ C : ℝ, ∀ β ∈ Set.Ioo (0 : ℝ) 1,
      |torusMasslessNumber 2 1 1 1 0 β 1 - 2 * Real.pi / β ^ 2| ≤ C := by
  refine ⟨198, fun β hβ ↦ ?_⟩
  have hβ0 : 0 < β := hβ.1
  have hβ1 : β < 1 := hβ.2
  have hadm0 : IsAdmissibleActivity 0 β 0 1 :=
    (isAdmissibleActivity_def 0 β 0 1).mpr ⟨one_pos, fun hq ↦ absurd hq (lt_irrefl 0)⟩
  have hs_lat : Summable fun k : Fin 2 → ℤ ↦
      Real.exp (-β * ‖WithLp.toLp 2 (fun i : Fin 2 ↦ (k i : ℝ))‖) := by
    have hs := summable_planckDist_torusMassless 2 one_pos one_pos one_pos hβ0 hadm0
    refine hs.congr fun k ↦ ?_
    rw [planckDist_zero_left, one_mul, torusMasslessEigenvalue_def, one_div_one, mul_one, one_mul]
  have hS_eq : torusMasslessNumber 2 1 1 1 0 β 1 =
      ∑' k : Fin 2 → ℤ, Real.exp (-β * ‖WithLp.toLp 2 (fun i : Fin 2 ↦ (k i : ℝ))‖) := by
    rw [torusMasslessNumber_def, one_mul]
    refine tsum_congr fun k ↦ ?_
    rw [planckDist_zero_left, one_mul, torusMasslessEigenvalue_def, one_div_one, mul_one, one_mul]
  let F : (Fin 2 → ℝ) → ℝ := fun x ↦ Real.exp (-β * ‖WithLp.toLp 2 x‖)
  have hint_euc : Integrable fun p : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-β * ‖p‖) := by
    have hint := integrable_fNumber_massless (d := 2) (h := 1) (c := 1) (q := 0) (β := β) (z := 1)
      one_pos hβ0 hadm0
    refine hint.congr (Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [fNumber_def, one_mul, planckDist_zero_left, one_mul, one_mul]
  have hint_pi : Integrable F :=
    ((PiLp.volume_preserving_toLp (Fin 2)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding).mpr hint_euc
  have hpi_val : ∫ x : Fin 2 → ℝ, F x = 2 * Real.pi / β ^ 2 := by
    have heq := (PiLp.volume_preserving_toLp (Fin 2)).integral_comp'
      (f := MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-β * ‖p‖))
    have hcont := continuumMasslessNumber_zero_eq_factorial (d := 2) (by omega)
      (V := 1) (h := 1) (c := 1) (β := β) (z := 1) one_pos one_pos hβ0 one_pos
    rw [continuumMasslessNumber_def] at hcont
    simp only [one_pow, div_one, one_mul, Nat.reduceSub, Nat.factorial_one, Nat.cast_one, mul_one,
      solidAngle_two, fNumber_def, planckDist_zero_left] at hcont
    exact heq.trans hcont
  let Q : (Fin 2 → ℤ) → Set (Fin 2 → ℝ) :=
    fun k ↦ Set.univ.pi fun i : Fin 2 ↦ Set.Ico ((k i : ℝ) - 1 / 2) ((k i : ℝ) + 1 / 2)
  let B₀ : Set (Fin 2 → ℝ) :=
    Set.univ.pi fun _ : Fin 2 ↦ Set.Ioo (-1 / 2 : ℝ) (1 / 2)
  have hQm : ∀ k, MeasurableSet (Q k) := fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hB₀m : MeasurableSet B₀ := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hQ_disj : Pairwise fun k₁ k₂ ↦ Disjoint (Q k₁) (Q k₂) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    have h1 := hx₁ i (Set.mem_univ i)
    have h2 := hx₂ i (Set.mem_univ i)
    rcases lt_or_gt_of_ne hi with hlt | hlt
    · have : (k₁ i : ℝ) + 1 ≤ k₂ i := by exact_mod_cast Int.add_one_le_of_lt hlt
      linarith [h1.2, h2.1]
    · have : (k₂ i : ℝ) + 1 ≤ k₁ i := by exact_mod_cast Int.add_one_le_of_lt hlt
      linarith [h2.2, h1.1]
  have hQ_univ : (⋃ k : Fin 2 → ℤ, Q k) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨fun i ↦ ⌊x i + 1 / 2⌋, fun i _ ↦ ?_⟩
    have h1 : (⌊x i + 1 / 2⌋ : ℝ) ≤ x i + 1 / 2 := Int.floor_le _
    have h2 : x i + 1 / 2 < (⌊x i + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    exact ⟨by linarith, by linarith⟩
  have hsum_int : HasSum (fun k : Fin 2 → ℤ ↦ ∫ x in Q k, F x) (2 * Real.pi / β ^ 2) := by
    have hi := MeasureTheory.hasSum_integral_iUnion hQm hQ_disj
      (by rw [hQ_univ]; exact hint_pi.integrableOn)
    rw [hQ_univ, setIntegral_univ, hpi_val] at hi
    exact hi
  have hQ_trans : ∀ k : Fin 2 → ℤ,
      ∫ x in Q k, F x = ∫ u in Q 0, F (fun i ↦ (k i : ℝ) + u i) := fun k ↦ by
    rw [← MeasureTheory.integral_indicator (hQm k), ← MeasureTheory.integral_indicator (hQm 0)]
    have htrans := MeasureTheory.integral_add_left_eq_self (μ := (volume : Measure (Fin 2 → ℝ)))
      ((Q k).indicator F) (fun i ↦ (k i : ℝ))
    rw [← htrans]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    have hmem : (fun i ↦ (k i : ℝ) + u i) ∈ Q k ↔ u ∈ Q 0 := by
      simp only [Q, Set.mem_univ_pi, Set.mem_Ico, Pi.zero_apply, Int.cast_zero, zero_sub,
        zero_add]
      exact forall_congr' fun i ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    change (Q k).indicator F (fun i ↦ (k i : ℝ) + u i) =
      (Q 0).indicator (fun u ↦ F (fun i ↦ (k i : ℝ) + u i)) u
    by_cases hu : u ∈ Q 0
    · rw [Set.indicator_of_mem (hmem.mpr hu), Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem (mt hmem.mp hu), Set.indicator_of_notMem hu]
  have hQ₀_ae : B₀ =ᵐ[volume] Q 0 := by
    have hpi_ae : (volume : Measure (Fin 2 → ℝ)) (symmDiff B₀ (Q 0)) = 0 := by
      have hsub : symmDiff B₀ (Q 0) ⊆ ⋃ i : Fin 2, {u : Fin 2 → ℝ | u i = -1 / 2} := by
        intro u hu
        rw [Set.mem_symmDiff] at hu
        rcases hu with ⟨hB, hnQ⟩ | ⟨hQ, hnB⟩
        · exfalso; apply hnQ; intro i hi
          have hBi := hB i hi
          rw [Set.mem_Ico, Pi.zero_apply, Int.cast_zero, zero_sub, zero_add]
          exact ⟨by linarith [hBi.1], by linarith [hBi.2]⟩
        · by_contra hnot
          apply hnB
          intro i hi
          have hiQ := hQ i hi
          rw [Set.mem_Ico, Pi.zero_apply, Int.cast_zero, zero_sub, zero_add] at hiQ
          have hne : u i ≠ -1 / 2 := fun h ↦ hnot (Set.mem_iUnion.mpr ⟨i, h⟩)
          exact ⟨lt_of_le_of_ne (by linarith [hiQ.1]) hne.symm, by linarith [hiQ.2]⟩
      refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
      have hpre : {u : Fin 2 → ℝ | u i = -1 / 2} =
          Set.univ.pi (fun j : Fin 2 ↦ if j = i then {-1 / 2} else Set.univ) := by
        ext u; simp
      rw [hpre]
      change (Measure.pi (fun _ : Fin 2 ↦ (volume : Measure ℝ))) _ = 0
      rw [Measure.pi_pi]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    exact measure_symmDiff_eq_zero_iff.mp hpi_ae
  have hB₀_vol : (volume : Measure (Fin 2 → ℝ)).real B₀ = 1 := by
    have hvol_B₀ : (Measure.pi (fun _ : Fin 2 ↦ (volume : Measure ℝ))) B₀ = 1 := by
      dsimp only [B₀]
      rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Real.volume_Ioo, show (1 / 2 : ℝ) - (-1 / 2) = 1 by norm_num, ENNReal.ofReal_one, one_pow]
    rw [Measure.real_def]
    change ((Measure.pi (fun _ : Fin 2 ↦ (volume : Measure ℝ))) B₀).toReal = 1
    rw [hvol_B₀, ENNReal.toReal_one]
  have hB₀_lt : (volume : Measure (Fin 2 → ℝ)) B₀ < ⊤ := by
    change (Measure.pi (fun _ : Fin 2 ↦ (volume : Measure ℝ))) B₀ < ⊤
    rw [Measure.pi_pi]
    refine ENNReal.prod_lt_top fun _ _ ↦ ?_
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  have hdiff_tsum :
      (∑' k : Fin 2 → ℤ, Real.exp (-β * ‖WithLp.toLp 2 (fun i : Fin 2 ↦ (k i : ℝ))‖)) -
        2 * Real.pi / β ^ 2 =
        ∑' k : Fin 2 → ℤ, (F (fun i ↦ (k i : ℝ)) - ∫ x in Q k, F x) := by
    rw [← hsum_int.tsum_eq, hs_lat.tsum_sub hsum_int.summable]
  let F₁ : Finset (Fin 2 → ℤ) :=
    Finset.image (fun p : ℤ × ℤ ↦ ![p.1, p.2]) (Finset.Icc (-1 : ℤ) 1 ×ˢ Finset.Icc (-1 : ℤ) 1)
  have hF₁_iff : ∀ k : Fin 2 → ℤ, k ∈ F₁ ↔ max (k 0).natAbs (k 1).natAbs ≤ 1 := fun k ↦ by
    simp only [F₁, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, rfl⟩
      exact max_le (by simp only [Matrix.cons_val_zero]; omega)
        (by simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; omega)
    · intro hk
      have h0 : -1 ≤ k 0 ∧ k 0 ≤ 1 := by
        have := (le_max_left _ _).trans hk; omega
      have h1 : -1 ≤ k 1 ∧ k 1 ≤ 1 := by
        have := (le_max_right _ _).trans hk; omega
      refine ⟨(k 0, k 1), ⟨h0, h1⟩, ?_⟩
      ext i; fin_cases i <;> rfl
  have hF₁_card : F₁.card ≤ 9 := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    norm_num
  have hdiff_k_le : ∀ k : Fin 2 → ℤ,
      2 ≤ max (k 0).natAbs (k 1).natAbs →
      |F (fun i ↦ (k i : ℝ)) - ∫ x in Q k, F x| ≤
        (β ^ 2 + 2 * β / ((max (k 0).natAbs (k 1).natAbs : ℕ) : ℝ)) *
          Real.exp (-β * ((max (k 0).natAbs (k 1).natAbs : ℕ) : ℝ) / 2) := fun k hk ↦ by
    rw [hQ_trans k, ← setIntegral_congr_set hQ₀_ae]
    let g_p : (Fin 2 → ℝ) → ℝ := fun u ↦ F (fun i ↦ (k i : ℝ) + u i)
    let g_m : (Fin 2 → ℝ) → ℝ := fun u ↦ F (fun i ↦ (k i : ℝ) - u i)
    have hint_gp : IntegrableOn g_p B₀ := by
      have hlin : Continuous (fun u : Fin 2 → ℝ ↦ fun i : Fin 2 ↦ (k i : ℝ) + u i) :=
        continuous_pi fun i ↦ continuous_const.add (continuous_apply i)
      have hto : Continuous (fun x : Fin 2 → ℝ ↦ WithLp.toLp 2 x) :=
        PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)
      have hcont : ContinuousOn g_p (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
        dsimp only [g_p, F]
        exact (Real.continuous_exp.comp
          (continuous_const.mul (continuous_norm.comp (hto.comp hlin)))).continuousOn
      have hcomp : IsCompact (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
        isCompact_univ_pi fun _ ↦ isCompact_Icc
      exact (hcont.integrableOn_compact hcomp).mono_set
        fun u hu i hi ↦ ⟨(hu i hi).1.le, (hu i hi).2.le⟩
    have href_eq : ∫ u in B₀, g_p u = ∫ u in B₀, g_m u := by
      rw [← MeasureTheory.integral_indicator hB₀m, ← MeasureTheory.integral_indicator hB₀m]
      change ∫ x : Fin 2 → ℝ, B₀.indicator g_p x = ∫ x : Fin 2 → ℝ, B₀.indicator g_m x
      rw [← (Measure.measurePreserving_neg (volume : Measure (Fin 2 → ℝ))).integral_comp
        (MeasurableEquiv.neg (Fin 2 → ℝ)).measurableEmbedding (B₀.indicator g_p)]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      change B₀.indicator g_p (-u) = B₀.indicator g_m u
      have hmem : -u ∈ B₀ ↔ u ∈ B₀ := by
        simp only [B₀, Set.mem_univ_pi, Pi.neg_apply, Set.mem_Ioo]
        exact forall_congr' fun i ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
      by_cases hu : u ∈ B₀
      · rw [Set.indicator_of_mem (hmem.mpr hu), Set.indicator_of_mem hu]
        dsimp only [g_p, g_m]
        simp only [Pi.neg_apply, sub_eq_add_neg]
      · rw [Set.indicator_of_notMem (mt hmem.mp hu), Set.indicator_of_notMem hu]
    have hint_gm : IntegrableOn g_m B₀ := by
      have hlin : Continuous (fun u : Fin 2 → ℝ ↦ fun i : Fin 2 ↦ (k i : ℝ) - u i) :=
        continuous_pi fun i ↦ continuous_const.sub (continuous_apply i)
      have hto : Continuous (fun x : Fin 2 → ℝ ↦ WithLp.toLp 2 x) :=
        PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)
      have hcont : ContinuousOn g_m (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
        dsimp only [g_m, F]
        exact (Real.continuous_exp.comp
          (continuous_const.mul (continuous_norm.comp (hto.comp hlin)))).continuousOn
      have hcomp : IsCompact (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
        isCompact_univ_pi fun _ ↦ isCompact_Icc
      exact (hcont.integrableOn_compact hcomp).mono_set
        fun u hu i hi ↦ ⟨(hu i hi).1.le, (hu i hi).2.le⟩
    have havg_eq : ∫ u in B₀, g_p u = ∫ u in B₀, (g_p u + g_m u) / 2 := by
      have hadd := MeasureTheory.integral_add hint_gp hint_gm
      have hlin : (∫ u in B₀, (g_p u + g_m u) / 2) = (∫ u in B₀, g_p u + g_m u) / 2 :=
        MeasureTheory.integral_div (μ := volume.restrict B₀) 2 (fun u ↦ g_p u + g_m u)
      rw [hlin, hadd, ← href_eq]
      ring
    have hconst_eq : F (fun i ↦ (k i : ℝ)) = ∫ _u in B₀, F (fun i ↦ (k i : ℝ)) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, hB₀_vol, one_mul]
    let M_k : ℝ := (β ^ 2 + 2 * β / ((max (k 0).natAbs (k 1).natAbs : ℕ) : ℝ)) *
      Real.exp (-β * ((max (k 0).natAbs (k 1).natAbs : ℕ) : ℝ) / 2)
    have hsub_eq : F (fun i ↦ (k i : ℝ)) - ∫ u in B₀, g_p u =
        ∫ u in B₀, (F (fun i ↦ (k i : ℝ)) - (g_p u + g_m u) / 2) := by
      rw [havg_eq]
      nth_rw 1 [hconst_eq]
      exact (MeasureTheory.integral_sub (integrableOn_const (hs := hB₀_lt.ne))
        ((hint_gp.add hint_gm).div_const 2)).symm
    rw [hsub_eq]
    calc
      |∫ u in B₀, (F (fun i ↦ (k i : ℝ)) - (g_p u + g_m u) / 2)|
          = ‖∫ u in B₀, (F (fun i ↦ (k i : ℝ)) - (g_p u + g_m u) / 2)‖ :=
            (Real.norm_eq_abs _).symm
      _ ≤ ∫ u in B₀, ‖F (fun i ↦ (k i : ℝ)) - (g_p u + g_m u) / 2‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
      _ = ∫ u in B₀, |F (fun i ↦ (k i : ℝ)) - (g_p u + g_m u) / 2| := by
            simp_rw [Real.norm_eq_abs]
      _ ≤ ∫ _u in B₀, M_k := by
          refine setIntegral_mono_on (((integrableOn_const (hs := hB₀_lt.ne)).sub
            ((hint_gp.add hint_gm).div_const 2)).norm)
            (integrableOn_const (hs := hB₀_lt.ne)) hB₀m fun u hu ↦ ?_
          have hu_bd : ∀ i : Fin 2, |u i| ≤ 1 / 2 := fun i ↦ by
            have hi := hu i (Set.mem_univ i)
            exact abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
          rw [abs_sub_comm]
          dsimp only [M_k, g_p, g_m, F]
          exact symmetric_second_diff_exp_norm_le hβ0 k hk u hu_bd
      _ = M_k := by rw [MeasureTheory.setIntegral_const, smul_eq_mul, hB₀_vol, one_mul]
  let r : ℝ := Real.exp (-β / 2)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hshell_sum : ∀ m : ℕ, 2 ≤ m →
      ∑ k ∈ (Finset.image (fun p : ℤ × ℤ ↦ ![p.1, p.2])
        (Finset.Icc (-(m : ℤ)) (m : ℤ) ×ˢ Finset.Icc (-(m : ℤ)) (m : ℤ))).filter
          (fun k ↦ max (k 0).natAbs (k 1).natAbs = m),
          |F (fun i ↦ (k i : ℝ)) - ∫ x in Q k, F x| ≤
        12 * (m : ℝ) * (β ^ 2 + 2 * β / (m : ℝ)) * r ^ m := by
    intro m hm
    set s_m := (Finset.image (fun p : ℤ × ℤ ↦ ![p.1, p.2])
      (Finset.Icc (-(m : ℤ)) (m : ℤ) ×ˢ Finset.Icc (-(m : ℤ)) (m : ℤ))).filter
        (fun k ↦ max (k 0).natAbs (k 1).natAbs = m)
    have hset_eq : (s_m : Set (Fin 2 → ℤ)) =
        {k : Fin 2 → ℤ | max (k 0).natAbs (k 1).natAbs = m} := by
      ext k
      simp only [s_m, Finset.mem_coe, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
        Finset.mem_Icc, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, hk⟩; exact hk
      · intro hk
        refine ⟨⟨(k 0, k 1), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩, hk⟩
        · have := (le_max_left (k 0).natAbs (k 1).natAbs).trans hk.le; omega
        · have := (le_max_left (k 0).natAbs (k 1).natAbs).trans hk.le; omega
        · have := (le_max_right (k 0).natAbs (k 1).natAbs).trans hk.le; omega
        · have := (le_max_right (k 0).natAbs (k 1).natAbs).trans hk.le; omega
        · ext i; fin_cases i <;> rfl
    have hcard_m : s_m.card ≤ 12 * m := by
      have hnc := card_square_shell_le m (by omega)
      rwa [← hset_eq, Set.ncard_coe_finset] at hnc
    have hterm_le : ∀ k ∈ s_m, |F (fun i ↦ (k i : ℝ)) - ∫ x in Q k, F x| ≤
        (β ^ 2 + 2 * β / (m : ℝ)) * r ^ m := fun k hk ↦ by
      have hkm : max (k 0).natAbs (k 1).natAbs = m := (Finset.mem_filter.mp hk).2
      have hle := hdiff_k_le k (hkm ▸ hm)
      rw [hkm] at hle
      refine hle.trans_eq ?_
      dsimp only [r]
      rw [← Real.exp_nat_mul]
      congr 2; ring
    calc
      ∑ k ∈ s_m, |F (fun i ↦ (k i : ℝ)) - ∫ x in Q k, F x|
          ≤ ∑ _k ∈ s_m, (β ^ 2 + 2 * β / (m : ℝ)) * r ^ m := Finset.sum_le_sum hterm_le
      _ = (s_m.card : ℝ) * ((β ^ 2 + 2 * β / (m : ℝ)) * r ^ m) := by simp
      _ ≤ (12 * (m : ℝ)) * ((β ^ 2 + 2 * β / (m : ℝ)) * r ^ m) := by
          gcongr; exact_mod_cast hcard_m
      _ = 12 * (m : ℝ) * (β ^ 2 + 2 * β / (m : ℝ)) * r ^ m := by ring
  have h1r : β / 3 ≤ 1 - r := exp_neg_half_one_sub_ge hβ0 hβ1
  have hgeom_sum :
      (∑' m : ℕ, (12 * (m : ℝ) * β ^ 2 * r ^ m + 24 * β * r ^ m)) ≤ 180 := by
    have hr_norm : ‖r‖ < 1 := by simpa [Real.norm_of_nonneg hr0] using hr1
    have h1 : Summable fun m : ℕ ↦ (m : ℝ) * r ^ m :=
      (hasSum_coe_mul_geometric_of_norm_lt_one hr_norm).summable
    have h2 : Summable fun m : ℕ ↦ r ^ m := summable_geometric_of_lt_one hr0 hr1
    have heq : (fun m : ℕ ↦ 12 * (m : ℝ) * β ^ 2 * r ^ m + 24 * β * r ^ m) =
        fun m : ℕ ↦ (12 * β ^ 2) * ((m : ℝ) * r ^ m) + (24 * β) * r ^ m := by ext m; ring
    rw [heq, (h1.mul_left _).tsum_add (h2.mul_left _), tsum_mul_left, tsum_mul_left,
      tsum_coe_mul_geometric_of_norm_lt_one hr_norm,
      tsum_geometric_of_lt_one hr0 hr1]
    have hr_le1 : r ≤ 1 := hr1.le
    have hterm1 : 12 * β ^ 2 * (r / (1 - r) ^ 2) ≤ 108 := by
      have hsq : (β / 3) ^ 2 ≤ (1 - r) ^ 2 := pow_le_pow_left₀ (by positivity) h1r 2
      calc
        12 * β ^ 2 * (r / (1 - r) ^ 2) ≤ 12 * β ^ 2 * (1 / (β / 3) ^ 2) := by gcongr
        _ = 108 := by field_simp [hβ0.ne']; ring
    have hterm2 : 24 * β * (1 - r)⁻¹ ≤ 72 := by
      calc
        24 * β * (1 - r)⁻¹ ≤ 24 * β * (β / 3)⁻¹ := by gcongr
        _ = 72 := by field_simp [hβ0.ne']; ring
    linarith
  have htail_bound : ∀ S : Finset (Fin 2 → ℤ), Disjoint S F₁ →
      ∑ k ∈ S, |F (fun i ↦ (k i : ℝ)) - ∫ x in Q k, F x| ≤ 180 := by
    intro S hdisj
    let M : ℕ := 2 + S.sup fun k ↦ max (k 0).natAbs (k 1).natAbs
    let shell : ℕ → Finset (Fin 2 → ℤ) := fun m ↦
      (Finset.image (fun p : ℤ × ℤ ↦ ![p.1, p.2])
        (Finset.Icc (-(m : ℤ)) (m : ℤ) ×ˢ Finset.Icc (-(m : ℤ)) (m : ℤ))).filter
          (fun k ↦ max (k 0).natAbs (k 1).natAbs = m)
    have hsub_u : S ⊆ (Finset.Ico 2 M).biUnion shell := by
      intro k hk
      have hnotF₁ : k ∉ F₁ := (Finset.disjoint_left.mp hdisj) hk
      have hge2 : 2 ≤ max (k 0).natAbs (k 1).natAbs := by
        have := mt (hF₁_iff k).mpr hnotF₁
        omega
      have hltM : max (k 0).natAbs (k 1).natAbs < M :=
        Nat.lt_of_le_of_lt (Finset.le_sup (f := fun k ↦ max (k 0).natAbs (k 1).natAbs) hk)
          (by dsimp only [M]; omega)
      rw [Finset.mem_biUnion]
      refine ⟨max (k 0).natAbs (k 1).natAbs, Finset.mem_Ico.mpr ⟨hge2, hltM⟩, ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(k 0, k 1),
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩,
        ?_⟩, rfl⟩
      · have := le_max_left (k 0).natAbs (k 1).natAbs; omega
      · have := le_max_left (k 0).natAbs (k 1).natAbs; omega
      · have := le_max_right (k 0).natAbs (k 1).natAbs; omega
      · have := le_max_right (k 0).natAbs (k 1).natAbs; omega
      · ext i; fin_cases i <;> rfl
    have hdisj_sh : (Finset.Ico 2 M : Set ℕ).PairwiseDisjoint shell := fun a _ b _ hab ↦ by
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro k hka hkb
      have ha := (Finset.mem_filter.mp hka).2
      have hb := (Finset.mem_filter.mp hkb).2
      exact hab (ha.symm.trans hb)
    calc
      ∑ k ∈ S, |F (fun i ↦ (k i : ℝ)) - ∫ x in Q k, F x|
          ≤ ∑ k ∈ (Finset.Ico 2 M).biUnion shell,
              |F (fun i ↦ (k i : ℝ)) - ∫ x in Q k, F x| :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun _ _ _ ↦ abs_nonneg _
      _ = ∑ m ∈ Finset.Ico 2 M, ∑ k ∈ shell m, |F (fun i ↦ (k i : ℝ)) - ∫ x in Q k, F x| :=
            Finset.sum_biUnion hdisj_sh
      _ ≤ ∑ m ∈ Finset.Ico 2 M, (12 * (m : ℝ) * β ^ 2 * r ^ m + 24 * β * r ^ m) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            have hm2 : 2 ≤ m := (Finset.mem_Ico.mp hm).1
            have hm_pos : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            refine (hshell_sum m hm2).trans_eq ?_
            field_simp [hm_pos]
            ring
      _ ≤ ∑' m : ℕ, (12 * (m : ℝ) * β ^ 2 * r ^ m + 24 * β * r ^ m) := by
            have hs_maj : Summable fun m : ℕ ↦ 12 * (m : ℝ) * β ^ 2 * r ^ m + 24 * β * r ^ m := by
              have hr_norm : ‖r‖ < 1 := by simpa [Real.norm_of_nonneg hr0] using hr1
              have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one hr_norm).summable.mul_left
                (12 * β ^ 2)
              have h2 := (summable_geometric_of_lt_one hr0 hr1).mul_left (24 * β)
              exact (h1.add h2).congr fun m ↦ by ring
            exact hs_maj.sum_le_tsum _ (fun _ _ ↦ by positivity)
      _ ≤ 180 := hgeom_sum
  have hF₁_bound : ∑ k ∈ F₁, |F (fun i ↦ (k i : ℝ)) - ∫ x in Q k, F x| ≤ 18 := by
    have hterm : ∀ k ∈ F₁, |F (fun i ↦ (k i : ℝ)) - ∫ x in Q k, F x| ≤ 2 := fun k _ ↦ by
      have hFk0 : 0 ≤ F (fun i ↦ (k i : ℝ)) := (Real.exp_pos _).le
      have hFk1 : F (fun i ↦ (k i : ℝ)) ≤ 1 := by
        dsimp only [F]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ0.le)
          (norm_nonneg _))
      have hQk0 : 0 ≤ ∫ x in Q k, F x :=
        setIntegral_nonneg (hQm k) fun _ _ ↦ (Real.exp_pos _).le
      have hQk1 : ∫ x in Q k, F x ≤ 1 := by
        have hvol_Q : (volume : Measure (Fin 2 → ℝ)) (Q k) = 1 := by
          change (Measure.pi (fun _ : Fin 2 ↦ (volume : Measure ℝ))) _ = 1
          rw [Measure.pi_pi]
          have h1 : ∀ i : Fin 2,
              (volume : Measure ℝ) (Set.Ico ((k i : ℝ) - 1 / 2) ((k i : ℝ) + 1 / 2)) = 1 :=
            fun i ↦ by
              rw [Real.volume_Ico, show ((k i : ℝ) + 1 / 2) - ((k i : ℝ) - 1 / 2) = 1 by ring,
                ENNReal.ofReal_one]
          simp only [h1, Finset.prod_const_one]
        have hconst1 : (1 : ℝ) = ∫ _x in Q k, (1 : ℝ) := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def, hvol_Q,
            ENNReal.toReal_one, mul_one]
        rw [hconst1]
        refine setIntegral_mono_on hint_pi.integrableOn
          (integrableOn_const (hs := by rw [hvol_Q]; exact ENNReal.one_lt_top.ne)) (hQm k)
          fun x _ ↦ Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr hβ0.le) (norm_nonneg _))
      rw [abs_le]
      constructor <;> linarith
    calc
      ∑ k ∈ F₁, |F (fun i ↦ (k i : ℝ)) - ∫ x in Q k, F x|
          ≤ ∑ _k ∈ F₁, (2 : ℝ) := Finset.sum_le_sum hterm
      _ = (F₁.card : ℝ) * 2 := by simp
      _ ≤ 9 * 2 := by gcongr; exact_mod_cast hF₁_card
      _ = 18 := by norm_num
  have hsum_abs_le :
      (∑' k : Fin 2 → ℤ, |F (fun i ↦ (k i : ℝ)) - ∫ x in Q k, F x|) ≤ 198 := by
    refine Real.tsum_le_of_sum_le (fun _ ↦ abs_nonneg _) fun S ↦ ?_
    have hsplit := S.sum_inter_add_sum_sdiff F₁ fun k ↦ |F (fun i ↦ (k i : ℝ)) - ∫ x in Q k, F x|
    have hsub_F₁ : ∑ k ∈ S ∩ F₁, |F (fun i ↦ (k i : ℝ)) - ∫ x in Q k, F x| ≤ 18 :=
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        fun _ _ _ ↦ abs_nonneg _).trans hF₁_bound
    have hsub_rest : ∑ k ∈ S \ F₁, |F (fun i ↦ (k i : ℝ)) - ∫ x in Q k, F x| ≤ 180 :=
      htail_bound (S \ F₁) Finset.sdiff_disjoint
    linarith
  rw [hS_eq, hdiff_tsum]
  have hnorm_le := norm_tsum_le_tsum_norm (hs_lat.sub hsum_int.summable).norm
  simpa only [Real.norm_eq_abs] using hnorm_le.trans hsum_abs_le

/-- **Erratum 4a** (`asyquJTPArev.tex:995–1001`): the conjectured multi-dimensional massless ansatz
`\eqref{anzaf}` fails in dimension `d = 2` for `q = 0, z = c = h = L = 1`. In particular, for ANY
remainder `R =o[𝓝[>] 0] (fun β ↦ β⁻¹)` (including any constant plus power series tail),
`S₂(β) - (2π / β² + 4 / β + R(β))` is not `o(1/β)` (let alone `o(1)` or `o(β^∞)`). -/
theorem erratum_anzaf_fails_dim_two (R : ℝ → ℝ)
    (hR : R =o[𝓝[>] 0] fun β : ℝ ↦ β⁻¹) :
    ¬ ((fun β : ℝ ↦
        torusMasslessNumber 2 1 1 1 0 β 1 - ((2 * Real.pi / β ^ 2 + 4 / β) + R β))
      =o[𝓝[>] 0] fun β : ℝ ↦ β⁻¹) := by
  intro ho
  obtain ⟨C, hC⟩ := torusMasslessNumber_two_zero_sub_leading_bounded
  have hO_diff : (fun β : ℝ ↦ torusMasslessNumber 2 1 1 1 0 β 1 - 2 * Real.pi / β ^ 2)
      =o[𝓝[>] 0] fun β : ℝ ↦ β⁻¹ := by
    refine isLittleO_of_tendsto' ?_ ?_
    · filter_upwards [eventually_mem_nhdsWithin] with β (hβ : 0 < β) h0
      exact False.elim (inv_ne_zero hβ.ne' h0)
    · refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (g := fun β : ℝ ↦ C * β) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_)
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with β hβ
        rw [div_inv_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hβ.1]
        exact mul_le_mul_of_nonneg_right (hC β hβ) hβ.1.le
      · simpa using ((continuous_const_mul C).tendsto 0).mono_left nhdsWithin_le_nhds
  have hfour : (fun β : ℝ ↦ (4 : ℝ) / β) =o[𝓝[>] 0] fun β : ℝ ↦ β⁻¹ := by
    have h1 := (hO_diff.sub hR).sub ho
    refine h1.congr' ?_ EventuallyEq.rfl
    filter_upwards with β
    ring
  have hbd_ev := isLittleO_iff.mp hfour one_pos
  obtain ⟨β, hbd, hβ⟩ := (hbd_ev.and eventually_mem_nhdsWithin).exists
  have hβ_pos : 0 < β := hβ
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (div_pos (by norm_num) hβ_pos),
    abs_of_pos (inv_pos.mpr hβ_pos), div_eq_mul_inv] at hbd
  have hle1 : (4 : ℝ) ≤ 1 := by
    nlinarith [mul_inv_cancel₀ hβ_pos.ne', inv_pos.mpr hβ_pos]
  norm_num at hle1

/-- **Erratum 4b** (`asyquJTPArev.tex:995–1001`): explicit disproof of the truncated `\eqref{anzaf}`
expansion for `d = 2, q = 0, z = c = h = L = 1` at every truncation order `N : ℕ`. -/
theorem erratum_anzaf_exact_formula_fails_dim_two (N : ℕ) :
    ¬ ((fun β : ℝ ↦
        torusMasslessNumber 2 1 1 1 0 β 1 -
          ((∑ s ∈ Finset.range 2,
            ((Nat.choose 2 s : ℝ) * solidAngle (2 - s) *
              ∫ y in Set.Ioi (0 : ℝ), y ^ (2 - s - 1) * Real.exp (-y)) / β ^ (2 - s)) +
            1 +
            2 * 2 * ∑ n ∈ Finset.range (N + 1),
              (riemannZeta (-(n : ℂ))).re *
                iteratedDeriv n (fun x : ℝ ↦ (Real.exp x)⁻¹) 0 / (n.factorial : ℝ) * β ^ n))
      =o[𝓝[>] 0] fun _ : ℝ ↦ (1 : ℝ)) := by
  intro ho
  let R : ℝ → ℝ := fun β ↦
    1 + 2 * 2 * ∑ n ∈ Finset.range (N + 1),
      (riemannZeta (-(n : ℂ))).re *
        iteratedDeriv n (fun x : ℝ ↦ (Real.exp x)⁻¹) 0 / (n.factorial : ℝ) * β ^ n
  have hR_O : R =O[𝓝[>] 0] fun _ : ℝ ↦ (1 : ℝ) := by
    have hc : Continuous R := by
      dsimp only [R]
      refine continuous_const.add (continuous_const.mul (continuous_finsetSum _ fun n _ ↦ ?_))
      exact continuous_const.mul (continuous_pow n)
    simpa [R] using hc.continuousAt.continuousWithinAt.isBigO_one ℝ
  have h1_inv : (fun _ : ℝ ↦ (1 : ℝ)) =o[𝓝[>] 0] fun β : ℝ ↦ β⁻¹ := by
    refine isLittleO_of_tendsto' ?_ ?_
    · filter_upwards [eventually_mem_nhdsWithin] with β (hβ : 0 < β) h0
      exact False.elim (inv_ne_zero hβ.ne' h0)
    · have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) := continuousWithinAt_id.tendsto
      simpa only [div_inv_eq_mul, one_mul] using hid
  have hR_o : R =o[𝓝[>] 0] fun β : ℝ ↦ β⁻¹ := hR_O.trans_isLittleO h1_inv
  have hsum2 : ∀ β : ℝ,
      (∑ s ∈ Finset.range 2,
        ((Nat.choose 2 s : ℝ) * solidAngle (2 - s) *
          ∫ y in Set.Ioi (0 : ℝ), y ^ (2 - s - 1) * Real.exp (-y)) / β ^ (2 - s)) =
        2 * Real.pi / β ^ 2 + 4 / β := fun β ↦ by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have hi1 : (∫ y in Set.Ioi (0 : ℝ), y * Real.exp (-y)) = 1 := by
      simpa using TauCeti.integral_pow_mul_exp_neg_mul_Ioi 1 one_pos
    have hi0 : (∫ y in Set.Ioi (0 : ℝ), y ^ 0 * Real.exp (-y)) = 1 := by
      simpa using TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 one_pos
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, solidAngle_two,
      Nat.reduceSub, pow_one, hi1, mul_one, Nat.choose_one_right, Nat.cast_ofNat, solidAngle_one,
      Nat.sub_self, hi0]
    ring
  refine erratum_anzaf_fails_dim_two R hR_o ?_
  refine (ho.trans h1_inv).congr' ?_ EventuallyEq.rfl
  filter_upwards with β
  rw [hsum2 β]
  dsimp only [R]
  ring

end Papers.arxiv_2210_06395
