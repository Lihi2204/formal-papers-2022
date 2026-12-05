module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Estaremi, A. Ebadian, S. Esmaeili,
   "Composition operators on Harmonic Bloch-type spaces", arXiv:2202.06553,
   https://arxiv.org/abs/2202.06553. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CoronaCauchyBeltrami.CoronaAlgebra
public import Papers.arxiv_2202_06553.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic

/-!
# Cowen–MacCluer Interpolation Lemma for `arxiv-2202.06553`

Proves Lemma 1.3 ( of `main.tex:175-177`), the
Cowen–MacCluer finite Blaschke interpolation theorem and interior Schwarz decay estimate for
non-automorphic holomorphic self-maps of the open unit disk fixing the origin.

## Main declarations

* `Papers.arxiv_2202_06553.lemma1_3_cowen_macCluer`: strengthened finite Blaschke interpolation
  on forward iteration sequences together with quantitative Schwarz contraction on
  $\|z_k\| \le 1/2$.
* `Papers.arxiv_2202_06553.lemma1_3`: literal source statement of Lemma 1.3 (noting that the
  printed text omitted the interpolation condition $f(z_k) = w_k$).

## Source correspondence

* `main.tex` (Section 1, lines 173–177, ):
  `Papers.arxiv_2202_06553.lemma1_3_cowen_macCluer`, `Papers.arxiv_2202_06553.lemma1_3`.
-/

public section

namespace Papers.arxiv_2202_06553

open Complex Metric PaperLib.Complex Set
open scoped ComplexConjugate

section ElementaryBounds

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) {c : ι → ℝ}
    (hc0 : ∀ i ∈ s, 0 ≤ c i) (hc1 : ∀ i ∈ s, c i ≤ 1) :
    1 - ∑ i ∈ s, c i ≤ ∏ i ∈ s, (1 - c i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.prod_insert has]
    have ha0 : 0 ≤ c a := hc0 a (Finset.mem_insert_self a s)
    have ha1 : 0 ≤ 1 - c a := sub_nonneg.mpr (hc1 a (Finset.mem_insert_self a s))
    have hs0 : 0 ≤ ∑ i ∈ s, c i :=
      Finset.sum_nonneg fun i hi ↦ hc0 i (Finset.mem_insert_of_mem hi)
    have ih' := ih (fun i hi ↦ hc0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hc1 i (Finset.mem_insert_of_mem hi))
    calc 1 - (c a + ∑ i ∈ s, c i)
        ≤ 1 - (c a + ∑ i ∈ s, c i) + c a * ∑ i ∈ s, c i :=
          le_add_of_nonneg_right (mul_nonneg ha0 hs0)
      _ = (1 - c a) * (1 - ∑ i ∈ s, c i) := by ring
      _ ≤ (1 - c a) * ∏ i ∈ s, (1 - c i) := mul_le_mul_of_nonneg_left ih' ha1

private lemma sum_pow_range_le_inv {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (m : ℕ) :
    ∑ k ∈ Finset.range m, q ^ k ≤ 1 / (1 - q) := by
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  have hgeom : (1 - q) * ∑ k ∈ Finset.range m, q ^ k = 1 - q ^ m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  have hle : (1 - q) * ∑ k ∈ Finset.range m, q ^ k ≤ 1 := by
    rw [hgeom]; linarith [pow_nonneg hq0 m]
  exact (le_div_iff₀' h1q_pos).mpr hle

private lemma sum_pow_Ico_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (a b : ℕ) :
    ∑ k ∈ Finset.Ico a b, q ^ k ≤ q ^ a / (1 - q) := by
  by_cases hab : a ≤ b
  · rw [Finset.sum_Ico_eq_sum_range]
    have hpull : ∑ k ∈ Finset.range (b - a), q ^ (a + k) =
        q ^ a * ∑ k ∈ Finset.range (b - a), q ^ k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ pow_add q a k
    rw [hpull]
    calc q ^ a * ∑ k ∈ Finset.range (b - a), q ^ k
        ≤ q ^ a * (1 / (1 - q)) :=
          mul_le_mul_of_nonneg_left (sum_pow_range_le_inv hq0 hq1 (b - a)) (pow_nonneg hq0 a)
      _ = q ^ a / (1 - q) := by ring
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    exact div_nonneg (pow_nonneg hq0 a) (sub_nonneg.mpr hq1.le)

private lemma sum_pow_injOn_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (S : Finset ℤ)
    (a b : ℕ) (f : ℤ → ℕ) (hf_inj : Set.InjOn f S)
    (hf_lo : ∀ k ∈ S, a ≤ f k) (hf_hi : ∀ k ∈ S, f k < b) :
    ∑ k ∈ S, q ^ f k ≤ q ^ a / (1 - q) := by
  have himg : S.image f ⊆ Finset.Ico a b := fun d hd ↦ by
    rcases Finset.mem_image.mp hd with ⟨k, hk, rfl⟩
    exact Finset.mem_Ico.mpr ⟨hf_lo k hk, hf_hi k hk⟩
  calc ∑ k ∈ S, q ^ f k = ∑ d ∈ S.image f, q ^ d := (Finset.sum_image hf_inj).symm
    _ ≤ ∑ d ∈ Finset.Ico a b, q ^ d :=
        Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ pow_nonneg hq0 _
    _ ≤ q ^ a / (1 - q) := sum_pow_Ico_le hq0 hq1 a b

private lemma sum_Ico_sub_succ (F : ℤ → ℝ) (lo : ℤ) (d : ℕ) :
    ∑ j ∈ Finset.Ico lo (lo + d), (F j - F (j + 1)) = F lo - F (lo + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hIco : Finset.Ico lo (lo + ((d + 1 : ℕ) : ℤ)) =
        insert (lo + d) (Finset.Ico lo (lo + d)) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp), ih]
    have hnext : lo + ((d + 1 : ℕ) : ℤ) = (lo + d) + 1 := by omega
    rw [hnext]; ring

private lemma le_two_mul_one_sub_exp_neg {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    s ≤ 2 * (1 - Real.exp (-s)) := by
  have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hexp_neg1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
    (sub_nonneg.mpr hs1) hs0 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_neg, mul_one, zero_add, Real.exp_zero] at hconv
  have hle : Real.exp (-s) ≤ 1 - s + s * (1 / 2) :=
    hconv.trans (by nlinarith [mul_le_mul_of_nonneg_left hexp_neg1 hs0])
  linarith

end ElementaryBounds

section ComplexKernelBounds

private lemma re_one_add_div_one_sub (c : ℂ) :
    ((1 + c) / (1 - c)).re = (1 - ‖c‖ ^ 2) / ‖1 - c‖ ^ 2 := by
  rw [Complex.div_re, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.normSq_apply]
  ring

private lemma one_sub_norm_mul_le_norm_one_sub_star_mul (a z : ℂ) :
    1 - ‖a‖ * ‖z‖ ≤ ‖(1 : ℂ) - star a * z‖ := by
  simpa [norm_mul, norm_star] using norm_sub_norm_le (1 : ℂ) (star a * z)

private lemma norm_one_sub_star_mul_pos {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) : 0 < ‖(1 : ℂ) - star a * z‖ := by
  rw [Complex.star_def]
  exact TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one
    (mem_ball_zero_iff.mp hz).le (mem_ball_zero_iff.mp ha)

private lemma term_re_mem_Icc {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) :
    let s := (1 / 2 : ℝ) * (1 - ‖a‖) * (1 - ‖a‖ ^ 2 * ‖z‖ ^ 2) /
      ‖(1 : ℂ) - star a * z‖ ^ 2
    0 ≤ s ∧ s ≤ 1 := by
  intro s
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have ha0 : 0 ≤ ‖a‖ := norm_nonneg a
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hden_pos : 0 < ‖(1 : ℂ) - star a * z‖ ^ 2 :=
    sq_pos_of_pos (norm_one_sub_star_mul_pos ha hz)
  have h1az_pos : 0 < 1 - ‖a‖ * ‖z‖ := by nlinarith
  have hlow : (1 - ‖a‖ * ‖z‖) ^ 2 ≤ ‖(1 : ℂ) - star a * z‖ ^ 2 :=
    pow_le_pow_left₀ h1az_pos.le (one_sub_norm_mul_le_norm_one_sub_star_mul a z) 2
  have h1a : 0 ≤ 1 - ‖a‖ := by linarith
  have haz_sq : ‖a‖ ^ 2 * ‖z‖ ^ 2 ≤ 1 :=
    (mul_le_mul (by nlinarith) (by nlinarith) (sq_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hs0 : 0 ≤ s := by
    dsimp [s]
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) h1a) (by linarith)) hden_pos.le
  have hnum_le : (1 - ‖a‖) * (1 - ‖a‖ ^ 2 * ‖z‖ ^ 2) ≤ 2 * (1 - ‖a‖ * ‖z‖) ^ 2 := by
    have hfac : 1 - ‖a‖ ^ 2 * ‖z‖ ^ 2 = (1 - ‖a‖ * ‖z‖) * (1 + ‖a‖ * ‖z‖) := by ring
    calc (1 - ‖a‖) * (1 - ‖a‖ ^ 2 * ‖z‖ ^ 2)
        = (1 - ‖a‖) * (1 + ‖a‖ * ‖z‖) * (1 - ‖a‖ * ‖z‖) := by rw [hfac]; ring
      _ ≤ (1 - ‖a‖ * ‖z‖) * 2 * (1 - ‖a‖ * ‖z‖) := by
          refine mul_le_mul_of_nonneg_right ?_ h1az_pos.le
          exact mul_le_mul (by nlinarith) (by nlinarith) (by positivity) h1az_pos.le
      _ = 2 * (1 - ‖a‖ * ‖z‖) ^ 2 := by ring
  have hs1 : s ≤ 1 := by
    change (1 / 2 : ℝ) * (1 - ‖a‖) * (1 - ‖a‖ ^ 2 * ‖z‖ ^ 2) /
      ‖(1 : ℂ) - star a * z‖ ^ 2 ≤ 1
    rw [div_le_one hden_pos]
    linarith
  exact ⟨hs0, hs1⟩

private lemma sq_defect_div_le_four_mul_term_re {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) :
    ((1 - ‖a‖ ^ 2) / ‖(1 : ℂ) - star a * z‖) ^ 2 ≤
      4 * ((1 / 2 : ℝ) * (1 - ‖a‖) * (1 - ‖a‖ ^ 2 * ‖z‖ ^ 2) /
        ‖(1 : ℂ) - star a * z‖ ^ 2) := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1a : 0 ≤ 1 - ‖a‖ := by linarith
  have h1a2 : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have h1az2 : 1 - ‖a‖ ^ 2 ≤ 1 - ‖a‖ ^ 2 * ‖z‖ ^ 2 := by
    have hmul : ‖a‖ ^ 2 * ‖z‖ ^ 2 ≤ ‖a‖ ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [norm_nonneg z])
    linarith
  have hnum : (1 - ‖a‖ ^ 2) ^ 2 ≤ 2 * (1 - ‖a‖) * (1 - ‖a‖ ^ 2 * ‖z‖ ^ 2) := by
    calc (1 - ‖a‖ ^ 2) ^ 2 = (1 - ‖a‖) * (1 + ‖a‖) * (1 - ‖a‖ ^ 2) := by ring
      _ ≤ (1 - ‖a‖) * 2 * (1 - ‖a‖ ^ 2 * ‖z‖ ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) h1a) h1az2 h1a2 (by positivity)
      _ = 2 * (1 - ‖a‖) * (1 - ‖a‖ ^ 2 * ‖z‖ ^ 2) := by ring
  rw [div_pow]
  calc (1 - ‖a‖ ^ 2) ^ 2 / ‖(1 : ℂ) - star a * z‖ ^ 2
      ≤ (2 * (1 - ‖a‖) * (1 - ‖a‖ ^ 2 * ‖z‖ ^ 2)) / ‖(1 : ℂ) - star a * z‖ ^ 2 :=
        div_le_div_of_nonneg_right hnum (sq_nonneg _)
    _ = 4 * ((1 / 2 : ℝ) * (1 - ‖a‖) * (1 - ‖a‖ ^ 2 * ‖z‖ ^ 2) /
          ‖(1 : ℂ) - star a * z‖ ^ 2) := by ring

end ComplexKernelBounds

section IterationDecay

private lemma iter_norm_antitone {φ : ℂ → ℂ} (hφ_schwarz : IsSchwarzMap φ)
    {K : ℕ} {z : ℤ → ℂ} (hz : IsIterationSequence φ K z) {j : ℤ} (hj : -(K : ℤ) ≤ j)
    (d : ℕ) : ‖z (j + d)‖ ≤ ‖z j‖ := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hk : -(K : ℤ) ≤ j + d := by omega
    have hnext : j + ((d + 1 : ℕ) : ℤ) = (j + d) + 1 := by omega
    rw [hnext, (isIterationSequence_iff.mp hz).2 (j + d) hk]
    exact (hφ_schwarz.norm_le_norm ((isIterationSequence_iff.mp hz).1 (j + d) hk)).trans ih

private lemma iter_norm_ge_of_le {φ : ℂ → ℂ} (hφ_schwarz : IsSchwarzMap φ)
    {K : ℕ} {z : ℤ → ℂ} (hz : IsIterationSequence φ K z) {j k : ℤ}
    (hj : -(K : ℤ) ≤ j) (hjk : j ≤ k) : ‖z k‖ ≤ ‖z j‖ := by
  have hkd : j + ((k - j).toNat : ℤ) = k := by omega
  rw [← hkd]
  exact iter_norm_antitone hφ_schwarz hz hj (k - j).toNat

private lemma iter_norm_strictAnti {φ : ℂ → ℂ} (hφ_schwarz : IsSchwarzMap φ)
    (hnot_rot : ¬ IsDiscRotation φ) {K : ℕ} {z : ℤ → ℂ} (hz : IsIterationSequence φ K z)
    {n : ℕ} {r : ℝ} (hr0 : 0 < r) (hrn : r ≤ ‖z n‖) {j k : ℤ} (hj : -(K : ℤ) ≤ j)
    (hjk : j < k) (hk : k ≤ n) : ‖z k‖ < ‖z j‖ := by
  have hstrict_step : ∀ m : ℤ, -(K : ℤ) ≤ m → m ≤ n → ‖z (m + 1)‖ < ‖z m‖ := by
    intro m hm hmn
    have hm_ne : z m ≠ 0 :=
      norm_pos_iff.mp (hr0.trans_le (hrn.trans (iter_norm_ge_of_le hφ_schwarz hz hm hmn)))
    rw [(isIterationSequence_iff.mp hz).2 m hm]
    exact norm_lt_norm_of_not_isDiscRotation hφ_schwarz hnot_rot
      ((isIterationSequence_iff.mp hz).1 m hm) hm_ne
  have hlt_d : ∀ d : ℕ, 1 ≤ d → j + d ≤ n → ‖z (j + d)‖ < ‖z j‖ := by
    intro d hd hjn
    induction d with
    | zero => omega
    | succ d ih =>
      have hnext : j + ((d + 1 : ℕ) : ℤ) = (j + d) + 1 := by omega
      rw [hnext]
      have h1 := hstrict_step (j + d) (by omega) (by omega)
      rcases Nat.eq_zero_or_pos d with rfl | hd1
      · simpa using h1
      · exact h1.trans (ih hd1 (by omega))
  have hkd : j + ((k - j).toNat : ℤ) = k := by omega
  rw [← hkd]
  exact hlt_d (k - j).toNat (by omega) (by omega)

private lemma iter_one_sub_norm_step {φ : ℂ → ℂ} (hφ_schwarz : IsSchwarzMap φ) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) {r : ℝ} (hr0 : 0 < r) (hrw : r ≤ ‖w‖) :
    1 - ‖w‖ ≤ ((1 + ‖deriv φ 0‖ * r) / (1 + r)) * (1 - ‖φ w‖) := by
  set a : ℝ := ‖deriv φ 0‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have ha1 : a ≤ 1 := norm_deriv_zero_le_one hφ_schwarz
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hw0 : 0 ≤ ‖w‖ := norm_nonneg w
  have hdw_pos : 0 < 1 + a * ‖w‖ := by positivity
  have hdr_pos : 0 < 1 + a * r := by positivity
  have h1r_pos : 0 < 1 + r := by positivity
  have hos := norm_le_ossermanInteriorBound hφ_schwarz hw
  have hmul : ‖φ w‖ * (1 + a * ‖w‖) ≤ ‖w‖ * (‖w‖ + a) :=
    (le_div_iff₀ hdw_pos).mp (by simpa [mul_div_assoc] using hos)
  have hlow : (1 - ‖w‖) * (1 + ‖w‖) ≤ (1 - ‖φ w‖) * (1 + a * ‖w‖) := by nlinarith
  have hmono : (1 + r) / (1 + a * r) ≤ (1 + ‖w‖) / (1 + a * ‖w‖) := by
    rw [div_le_div_iff₀ hdr_pos hdw_pos]
    have hdiff : (1 + ‖w‖) * (1 + a * r) - (1 + r) * (1 + a * ‖w‖) =
        (1 - a) * (‖w‖ - r) := by ring
    linarith [mul_nonneg (by linarith : 0 ≤ 1 - a) (by linarith : 0 ≤ ‖w‖ - r)]
  have hstep : (1 - ‖w‖) * ((1 + r) / (1 + a * r)) ≤ 1 - ‖φ w‖ := by
    calc (1 - ‖w‖) * ((1 + r) / (1 + a * r))
        ≤ (1 - ‖w‖) * ((1 + ‖w‖) / (1 + a * ‖w‖)) :=
          mul_le_mul_of_nonneg_left hmono (by linarith)
      _ = (1 - ‖w‖) * (1 + ‖w‖) / (1 + a * ‖w‖) := by ring
      _ ≤ (1 - ‖φ w‖) * (1 + a * ‖w‖) / (1 + a * ‖w‖) :=
          div_le_div_of_nonneg_right hlow hdw_pos.le
      _ = 1 - ‖φ w‖ := by field_simp [hdw_pos.ne']
  calc 1 - ‖w‖ = ((1 + a * r) / (1 + r)) * ((1 - ‖w‖) * ((1 + r) / (1 + a * r))) := by
        field_simp [hdr_pos.ne', h1r_pos.ne']
    _ ≤ ((1 + a * r) / (1 + r)) * (1 - ‖φ w‖) :=
        mul_le_mul_of_nonneg_left hstep (div_pos hdr_pos h1r_pos).le

private lemma iter_one_sub_norm_le {φ : ℂ → ℂ} (hφ_schwarz : IsSchwarzMap φ)
    {K : ℕ} {z : ℤ → ℂ} (hz : IsIterationSequence φ K z) {n : ℕ} {r : ℝ} (hr0 : 0 < r)
    (hrn : r ≤ ‖z n‖) {j k : ℤ} (hj : -(K : ℤ) ≤ j) (hjk : j ≤ k) (hk : k ≤ n) :
    1 - ‖z j‖ ≤ ((1 + ‖deriv φ 0‖ * r) / (1 + r)) ^ (k - j).toNat * (1 - ‖z k‖) := by
  set lam : ℝ := (1 + ‖deriv φ 0‖ * r) / (1 + r)
  have hlam0 : 0 ≤ lam := by positivity
  have hrec : ∀ d : ℕ, j + d ≤ n → 1 - ‖z j‖ ≤ lam ^ d * (1 - ‖z (j + d)‖) := by
    intro d hdn
    induction d with
    | zero => simp
    | succ d ih =>
      have hdn' : j + d ≤ n := by omega
      have hjd : -(K : ℤ) ≤ j + d := by omega
      have hstep := iter_one_sub_norm_step hφ_schwarz ((isIterationSequence_iff.mp hz).1 _ hjd)
        hr0 (hrn.trans (iter_norm_ge_of_le hφ_schwarz hz hjd hdn'))
      rw [← (isIterationSequence_iff.mp hz).2 (j + d) hjd] at hstep
      have hnext : j + ((d + 1 : ℕ) : ℤ) = (j + d) + 1 := by omega
      rw [hnext]
      calc 1 - ‖z j‖ ≤ lam ^ d * (1 - ‖z (j + d)‖) := ih hdn'
        _ ≤ lam ^ d * (lam * (1 - ‖z ((j + d) + 1)‖)) :=
            mul_le_mul_of_nonneg_left hstep (pow_nonneg hlam0 d)
        _ = lam ^ (d + 1) * (1 - ‖z ((j + d) + 1)‖) := by ring
  have hkd : j + ((k - j).toNat : ℤ) = k := by omega
  have hrec' := hrec (k - j).toNat (by omega)
  rwa [hkd] at hrec'

end IterationDecay

section PseudoHyperbolicSeparation

private lemma pseudoHyperbolic_pair_bounds {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hdec : 1 - ‖x‖ ≤ c * (1 - ‖y‖))
    (hxy : ‖y‖ ≤ ‖x‖) :
    1 - TauCeti.pseudoHyperbolicExpr x y ^ 2 ≤ 4 * c ∧
      (1 - c) / (1 + c) ≤ TauCeti.pseudoHyperbolicExpr x y := by
  set u : ℝ := (1 - ‖x‖) * (1 + ‖y‖)
  set v : ℝ := (1 + ‖x‖) * (1 - ‖y‖)
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
  have hy0 : 0 ≤ ‖y‖ := norm_nonneg y
  have hu_pos : 0 < u := mul_pos (by linarith) (by linarith)
  have hv_pos : 0 < v := mul_pos (by linarith) (by linarith)
  have huv_pos : 0 < u + v := add_pos hu_pos hv_pos
  have huv_eq : 1 - ‖x‖ * ‖y‖ = (u + v) / 2 := by dsimp [u, v]; ring
  have huv_mul : (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) = u * v := by dsimp [u, v]; ring
  have hu_le : u ≤ c * v := by
    calc u = (1 - ‖x‖) * (1 + ‖y‖) := rfl
      _ ≤ (c * (1 - ‖y‖)) * (1 + ‖x‖) :=
          mul_le_mul hdec (by linarith) (by positivity) (mul_nonneg hc0 (by linarith))
      _ = c * v := by dsimp [v]; ring
  have hden_pos : 0 < ‖(1 : ℂ) - starRingEnd ℂ y * x‖ :=
    TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hx.le hy
  have hden_low : 1 - ‖x‖ * ‖y‖ ≤ ‖(1 : ℂ) - starRingEnd ℂ y * x‖ := by
    simpa [norm_mul, Complex.norm_conj, mul_comm] using
      norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ y * x)
  have h1xy_pos : 0 < 1 - ‖x‖ * ‖y‖ := by nlinarith
  have h1_sub_sq : 1 - TauCeti.pseudoHyperbolicExpr x y ^ 2 =
      (u * v) / ‖(1 : ℂ) - starRingEnd ℂ y * x‖ ^ 2 := by
    rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, div_pow,
      one_sub_div (pow_ne_zero 2 hden_pos.ne'),
      TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub x y, huv_mul]
  have hle_uv : 1 - TauCeti.pseudoHyperbolicExpr x y ^ 2 ≤ 4 * u * v / (u + v) ^ 2 := by
    rw [h1_sub_sq]
    calc (u * v) / ‖(1 : ℂ) - starRingEnd ℂ y * x‖ ^ 2
        ≤ (u * v) / (1 - ‖x‖ * ‖y‖) ^ 2 :=
          div_le_div_of_nonneg_left (mul_pos hu_pos hv_pos).le (sq_pos_of_pos h1xy_pos)
            (pow_le_pow_left₀ h1xy_pos.le hden_low 2)
      _ = 4 * u * v / (u + v) ^ 2 := by rw [huv_eq]; field_simp; norm_num
  have h4c : 1 - TauCeti.pseudoHyperbolicExpr x y ^ 2 ≤ 4 * c := by
    refine hle_uv.trans ?_
    calc 4 * u * v / (u + v) ^ 2
        ≤ 4 * u * v / v ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hv_pos) (by nlinarith)
      _ = 4 * (u / v) := by field_simp [hv_pos.ne']
      _ ≤ 4 * c := mul_le_mul_of_nonneg_left ((div_le_iff₀ hv_pos).mpr hu_le) (by norm_num)
  have hlow_sq : ((v - u) / (v + u)) ^ 2 ≤ TauCeti.pseudoHyperbolicExpr x y ^ 2 := by
    have h1_eq : 1 - ((v - u) / (v + u)) ^ 2 = 4 * u * v / (u + v) ^ 2 := by
      field_simp [huv_pos.ne']; ring
    linarith
  have hvu_nonneg : 0 ≤ (v - u) / (v + u) :=
    div_nonneg (sub_nonneg.mpr (hu_le.trans (mul_le_of_le_one_left hv_pos.le hc1.le)))
      (add_comm u v ▸ huv_pos.le)
  have hratio_le : (1 - c) / (1 + c) ≤ (v - u) / (v + u) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact ⟨h4c, hratio_le.trans
    ((sq_le_sq₀ hvu_nonneg (TauCeti.pseudoHyperbolicExpr_nonneg x y)).mp hlow_sq)⟩

private lemma blaschke_prod_lower_bound {φ : ℂ → ℂ} (hφ_schwarz : IsSchwarzMap φ)
    (hnot_rot : ¬ IsDiscRotation φ) {r : ℝ} (hr0 : 0 < r) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ 1 / 2 ∧
      ∀ (K : ℕ) (z : ℤ → ℂ), IsIterationSequence φ K z → ∀ (n : ℕ), r ≤ ‖z n‖ →
        ∀ j ∈ Finset.Icc (-(K : ℤ)) (n : ℤ),
          δ₁ ≤ ∏ k ∈ (Finset.Icc (-(K : ℤ)) (n : ℤ)).erase j,
            TauCeti.pseudoHyperbolicExpr (z j) (z k) := by
  set a : ℝ := ‖deriv φ 0‖
  set lam : ℝ := (1 + a * r) / (1 + r)
  have ha0 : 0 ≤ a := norm_nonneg _
  have ha1 : a < 1 := (norm_deriv_zero_lt_one_iff_not_isDiscRotation hφ_schwarz).mpr hnot_rot
  have hlam_pos : 0 < lam := by positivity
  have hlam_lt : lam < 1 := by
    dsimp [lam]; rw [div_lt_one (by positivity)]; nlinarith
  have h1lam_pos : 0 < 1 - lam := sub_pos.mpr hlam_lt
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one hlam_pos.le hlam_lt) ((1 - lam) / 16) (by positivity)
  have hN_le : lam ^ N ≤ (1 - lam) / 16 := by
    have hdist := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hlam_pos.le N)] at hdist
    exact hdist.le
  have hN_bound : 8 * lam ^ N / (1 - lam) ≤ 1 / 2 := by rw [div_le_iff₀ h1lam_pos]; linarith
  set q : ℝ := (1 - lam) / (1 + lam)
  have hq0 : 0 < q := div_pos h1lam_pos (by positivity)
  have hq1 : q < 1 := by dsimp [q]; rw [div_lt_one (by positivity)]; linarith
  refine ⟨(1 / 2 : ℝ) * q ^ (2 * N + 1), by positivity, ?_, ?_⟩
  · linarith [(pow_le_one₀ hq0.le hq1.le : q ^ (2 * N + 1) ≤ 1)]
  · intro K z hz n hrn j hj
    set I : Finset ℤ := Finset.Icc (-(K : ℤ)) (n : ℤ)
    set S : Finset ℤ := I.erase j
    set S_near : Finset ℤ := S.filter (fun k ↦ (j - k).natAbs < N)
    set S_far : Finset ℤ := S.filter (fun k ↦ N ≤ (j - k).natAbs)
    have hz_ball : ∀ m : ℤ, -(K : ℤ) ≤ m → z m ∈ ball (0 : ℂ) 1 :=
      (isIterationSequence_iff.mp hz).1
    have hordered : ∀ {u v : ℤ}, u ∈ I → v ∈ I → u < v →
        1 - TauCeti.pseudoHyperbolicExpr (z u) (z v) ≤ 4 * lam ^ (v - u).toNat ∧
          q ≤ TauCeti.pseudoHyperbolicExpr (z u) (z v) := by
      intro u v hu hv huv
      have hu_b := Finset.mem_Icc.mp hu
      have hv_b := Finset.mem_Icc.mp hv
      have hu1 : ‖z u‖ < 1 := mem_ball_zero_iff.mp (hz_ball u hu_b.1)
      have hv1 : ‖z v‖ < 1 := mem_ball_zero_iff.mp (hz_ball v hv_b.1)
      have hρ0 := TauCeti.pseudoHyperbolicExpr_nonneg (z u) (z v)
      have h1_sub : 1 - TauCeti.pseudoHyperbolicExpr (z u) (z v) ≤
          1 - TauCeti.pseudoHyperbolicExpr (z u) (z v) ^ 2 := by
        nlinarith [TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one hu1 hv1]
      have hnorm_lt := iter_norm_strictAnti hφ_schwarz hnot_rot hz hr0 hrn hu_b.1 huv hv_b.2
      have hdec := iter_one_sub_norm_le hφ_schwarz hz hr0 hrn hu_b.1 huv.le hv_b.2
      have hpow_le : lam ^ (v - u).toNat ≤ lam :=
        pow_le_of_le_one hlam_pos.le hlam_lt.le (by omega)
      have hpow_lt : lam ^ (v - u).toNat < 1 :=
        pow_lt_one₀ hlam_pos.le hlam_lt (by omega)
      have hpb := pseudoHyperbolic_pair_bounds hu1 hv1 (pow_nonneg hlam_pos.le _) hpow_lt
        hdec hnorm_lt.le
      have hq_le : q ≤ (1 - lam ^ (v - u).toNat) / (1 + lam ^ (v - u).toNat) := by
        dsimp [q]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      exact ⟨h1_sub.trans hpb.1, hq_le.trans hpb.2⟩
    have hpair : ∀ k ∈ S,
        1 - TauCeti.pseudoHyperbolicExpr (z j) (z k) ≤ 4 * lam ^ (j - k).natAbs ∧
          q ≤ TauCeti.pseudoHyperbolicExpr (z j) (z k) ∧
          TauCeti.pseudoHyperbolicExpr (z j) (z k) < 1 := by
      intro k hk
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hkI : k ∈ I := (Finset.mem_erase.mp hk).2
      have hρ_lt : TauCeti.pseudoHyperbolicExpr (z j) (z k) < 1 :=
        TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one
          (mem_ball_zero_iff.mp (hz_ball j (Finset.mem_Icc.mp hj).1))
          (mem_ball_zero_iff.mp (hz_ball k (Finset.mem_Icc.mp hkI).1))
      rcases lt_or_gt_of_ne hkj with hkj_lt | hjk_lt
      · have ho := hordered hkI hj hkj_lt
        have habs : (j - k).toNat = (j - k).natAbs := by omega
        rw [TauCeti.pseudoHyperbolicExpr_comm] at ho
        exact ⟨by simpa [habs] using ho.1, ho.2, hρ_lt⟩
      · have ho := hordered hj hkI hjk_lt
        have habs : (k - j).toNat = (j - k).natAbs := by omega
        exact ⟨by simpa [habs] using ho.1, ho.2, hρ_lt⟩
    have hsplit : ∏ k ∈ S, TauCeti.pseudoHyperbolicExpr (z j) (z k) =
        (∏ k ∈ S_near, TauCeti.pseudoHyperbolicExpr (z j) (z k)) *
          (∏ k ∈ S_far, TauCeti.pseudoHyperbolicExpr (z j) (z k)) := by
      have hdisj : Disjoint S_near S_far := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
      have hunion : S_near ∪ S_far = S := by
        ext k; simp only [Finset.mem_union, Finset.mem_filter, S_near, S_far]
        constructor
        · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
        · intro hk; by_cases h : (j - k).natAbs < N
          · exact Or.inl ⟨hk, h⟩
          · exact Or.inr ⟨hk, Nat.le_of_not_lt h⟩
      rw [← hunion, Finset.prod_union hdisj]
    have hnear_card : S_near.card ≤ 2 * N + 1 := by
      have hsub : S_near ⊆ Finset.Icc (j - (N : ℤ)) (j + (N : ℤ)) := fun k hk ↦ by
        have hlt : (j - k).natAbs < N := (Finset.mem_filter.mp hk).2
        rw [Finset.mem_Icc]; omega
      have hcard := Finset.card_le_card hsub
      rw [Int.card_Icc] at hcard; omega
    have hnear_lb : q ^ (2 * N + 1) ≤
        ∏ k ∈ S_near, TauCeti.pseudoHyperbolicExpr (z j) (z k) := by
      calc q ^ (2 * N + 1) ≤ q ^ S_near.card := pow_le_pow_of_le_one hq0.le hq1.le hnear_card
        _ = ∏ _ ∈ S_near, q := (Finset.prod_const q).symm
        _ ≤ ∏ k ∈ S_near, TauCeti.pseudoHyperbolicExpr (z j) (z k) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ hq0.le)
              fun k hk ↦ (hpair k (Finset.mem_filter.mp hk).1).2.1
    have hfar_lb : (1 / 2 : ℝ) ≤ ∏ k ∈ S_far, TauCeti.pseudoHyperbolicExpr (z j) (z k) := by
      set c : ℤ → ℝ := fun k ↦ 1 - TauCeti.pseudoHyperbolicExpr (z j) (z k)
      have hc0 : ∀ k ∈ S_far, 0 ≤ c k := fun k hk ↦
        sub_nonneg.mpr (hpair k (Finset.mem_filter.mp hk).1).2.2.le
      have hc1 : ∀ k ∈ S_far, c k ≤ 1 := fun k hk ↦ by
        dsimp [c]; linarith [TauCeti.pseudoHyperbolicExpr_nonneg (z j) (z k)]
      have hprod_c : 1 - ∑ k ∈ S_far, c k ≤
          ∏ k ∈ S_far, TauCeti.pseudoHyperbolicExpr (z j) (z k) := by
        simpa [c] using one_sub_sum_le_prod_one_sub S_far hc0 hc1
      set S_left : Finset ℤ := S_far.filter (fun k ↦ k < j)
      set S_right : Finset ℤ := S_far.filter (fun k ↦ j < k)
      have hdisj_lr : Disjoint S_left S_right :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
      have hunion_lr : S_left ∪ S_right = S_far := by
        ext k; simp only [Finset.mem_union, Finset.mem_filter, S_left, S_right]
        constructor
        · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
        · intro hk
          have hne : k ≠ j := (Finset.mem_erase.mp (Finset.mem_filter.mp hk).1).1
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inl ⟨hk, hlt⟩
          · exact Or.inr ⟨hk, hgt⟩
      have hleft_sum : ∑ k ∈ S_left, lam ^ (j - k).natAbs ≤ lam ^ N / (1 - lam) := by
        refine sum_pow_injOn_le hlam_pos.le hlam_lt S_left N
          (max N ((j - (-(K : ℤ))).natAbs + 1)) (fun k ↦ (j - k).natAbs) ?_ ?_ ?_
        · intro k₁ hk₁ k₂ hk₂ heq; dsimp only at heq
          have := (Finset.mem_filter.mp hk₁).2
          have := (Finset.mem_filter.mp hk₂).2; omega
        · intro k hk; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
        · intro k hk
          have hk_lt := (Finset.mem_filter.mp hk).2
          have hk_lo := (Finset.mem_Icc.mp
            (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1).2).1
          omega
      have hright_sum : ∑ k ∈ S_right, lam ^ (j - k).natAbs ≤ lam ^ N / (1 - lam) := by
        refine sum_pow_injOn_le hlam_pos.le hlam_lt S_right N
          (max N (((n : ℤ) - j).natAbs + 1)) (fun k ↦ (j - k).natAbs) ?_ ?_ ?_
        · intro k₁ hk₁ k₂ hk₂ heq; dsimp only at heq
          have := (Finset.mem_filter.mp hk₁).2
          have := (Finset.mem_filter.mp hk₂).2; omega
        · intro k hk; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
        · intro k hk
          have hk_gt := (Finset.mem_filter.mp hk).2
          have hk_hi := (Finset.mem_Icc.mp
            (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1).2).2
          omega
      have hsum_c : ∑ k ∈ S_far, c k ≤ 1 / 2 := by
        calc ∑ k ∈ S_far, c k
            ≤ ∑ k ∈ S_far, 4 * lam ^ (j - k).natAbs :=
              Finset.sum_le_sum fun k hk ↦ (hpair k (Finset.mem_filter.mp hk).1).1
          _ = 4 * (∑ k ∈ S_left, lam ^ (j - k).natAbs +
                ∑ k ∈ S_right, lam ^ (j - k).natAbs) := by
              rw [← Finset.mul_sum, ← hunion_lr, Finset.sum_union hdisj_lr]
          _ ≤ 4 * (lam ^ N / (1 - lam) + lam ^ N / (1 - lam)) :=
              mul_le_mul_of_nonneg_left (add_le_add hleft_sum hright_sum) (by norm_num)
          _ = 8 * lam ^ N / (1 - lam) := by ring
          _ ≤ 1 / 2 := hN_bound
      linarith
    have hnear_nonneg : 0 ≤ ∏ k ∈ S_near, TauCeti.pseudoHyperbolicExpr (z j) (z k) :=
      Finset.prod_nonneg fun _ _ ↦ TauCeti.pseudoHyperbolicExpr_nonneg _ _
    rw [hsplit]
    calc (1 / 2 : ℝ) * q ^ (2 * N + 1)
        = q ^ (2 * N + 1) * (1 / 2 : ℝ) := by ring
      _ ≤ (∏ k ∈ S_near, TauCeti.pseudoHyperbolicExpr (z j) (z k)) * (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hnear_lb (by norm_num)
      _ ≤ (∏ k ∈ S_near, TauCeti.pseudoHyperbolicExpr (z j) (z k)) *
            (∏ k ∈ S_far, TauCeti.pseudoHyperbolicExpr (z j) (z k)) :=
          mul_le_mul_of_nonneg_left hfar_lb hnear_nonneg

end PseudoHyperbolicSeparation

section HaymanNewmanInterpolant

private lemma hayman_newman_interpolant {φ : ℂ → ℂ} (hφ_schwarz : IsSchwarzMap φ)
    (hnot_rot : ¬ IsDiscRotation φ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ M : ℝ, 1 ≤ M ∧
      ∀ (K : ℕ) (z : ℤ → ℂ), IsIterationSequence φ K z → ∀ (n : ℕ), r ≤ ‖z n‖ →
        ∀ w : ℤ → ℂ, ∃ f : HInftyBanachAlg (ball (0 : ℂ) 1),
          (∀ k : ℤ, -(K : ℤ) ≤ k → k ≤ n → bcfZeroExtend f.1 (z k) = w k) ∧
            ‖f‖ ≤ M * sSup ((fun k : ℤ ↦ ‖w k‖) '' Set.Icc (-(K : ℤ)) n) := by
  obtain ⟨δ₁, hδ₁_pos, _, hδ₁_lb⟩ :=
    blaschke_prod_lower_bound hφ_schwarz hnot_rot hr0
  set a : ℝ := ‖deriv φ 0‖
  set lam : ℝ := (1 + a * r) / (1 + r)
  have ha0 : 0 ≤ a := norm_nonneg _
  have ha1 : a < 1 := (norm_deriv_zero_lt_one_iff_not_isDiscRotation hφ_schwarz).mpr hnot_rot
  have hlam_pos : 0 < lam := by positivity
  have hlam_lt : lam < 1 := by
    dsimp [lam]; rw [div_lt_one (by positivity)]; nlinarith
  have har_lt : a * r < 1 := (mul_le_of_le_one_right ha0 hr1.le).trans_lt ha1
  set A : ℝ := 2 / ((1 - a) * r)
  have hA_lam : lam / (1 - lam) ≤ A := by
    have h1lam_eq : 1 - lam = (1 - a) * r / (1 + r) := by
      dsimp [lam]; field_simp [(by positivity : (1 + r) ≠ 0)]; ring
    have hratio : lam / (1 - lam) = (1 + a * r) / ((1 - a) * r) := by
      rw [h1lam_eq]; dsimp [lam]
      field_simp [(by positivity : (1 + r) ≠ 0), (by nlinarith : (1 - a) * r ≠ 0)]
    rw [hratio]
    exact div_le_div_of_nonneg_right (by linarith) (by nlinarith)
  refine ⟨max 1 (8 * Real.exp A / δ₁), le_max_left _ _, ?_⟩
  intro K z hz n hrn w
  have hz_ball : ∀ k : ℤ, -(K : ℤ) ≤ k → z k ∈ ball (0 : ℂ) 1 :=
    (isIterationSequence_iff.mp hz).1
  set I : Finset ℤ := Finset.Icc (-(K : ℤ)) (n : ℤ)
  have hmem_ball : ∀ k ∈ I, z k ∈ ball (0 : ℂ) 1 := fun k hk ↦
    hz_ball k (Finset.mem_Icc.mp hk).1
  let B : ℤ → ℂ → ℂ := fun j ζ ↦
    ∏ k ∈ I.erase j, (ζ - z k) / (1 - star (z k) * ζ)
  let α : ℤ → ℂ → ℂ := fun j ζ ↦
    (1 / 2 : ℂ) * ∑ k ∈ Finset.Ico (-(K : ℤ)) j,
      (((1 - ‖z k‖ : ℝ) : ℂ) * ((1 + star (z k) * ζ) / (1 - star (z k) * ζ)))
  let u : ℤ → ℂ → ℂ := fun j ζ ↦
    (B j ζ / B j (z j)) *
      ((((1 - ‖z j‖ ^ 2 : ℝ) : ℂ) / (1 - star (z j) * ζ)) ^ 2) *
      Complex.exp (α j (z j) - α j ζ)
  let g : ℂ → ℂ := fun ζ ↦ ∑ j ∈ I, w j * u j ζ
  have hden_ne : ∀ k ∈ I, ∀ ζ ∈ ball (0 : ℂ) 1, (1 : ℂ) - star (z k) * ζ ≠ 0 := by
    intro k hk ζ hζ
    rw [Complex.star_def]
    exact TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_ball_zero_iff.mp hζ).le (mem_ball_zero_iff.mp (hmem_ball k hk))
  have hB_diff : ∀ j ∈ I, DifferentiableOn ℂ (B j) (ball (0 : ℂ) 1) := by
    intro j _
    refine DifferentiableOn.fun_finsetProd fun k hk ↦ ?_
    have hkI : k ∈ I := (Finset.mem_erase.mp hk).2
    refine (differentiableOn_id.sub_const (z k)).div ?_ fun ζ hζ ↦ hden_ne k hkI ζ hζ
    exact (differentiableOn_const (1 : ℂ)).sub
      ((differentiableOn_const (star (z k))).mul differentiableOn_id)
  have hα_diff : ∀ j ∈ I, DifferentiableOn ℂ (α j) (ball (0 : ℂ) 1) := by
    intro j hj
    have hj_hi : j ≤ n := (Finset.mem_Icc.mp hj).2
    refine (differentiableOn_const (1 / 2 : ℂ)).mul (DifferentiableOn.fun_sum fun k hk ↦ ?_)
    have hkI : k ∈ I := Finset.mem_Icc.mpr
      ⟨(Finset.mem_Ico.mp hk).1, (Finset.mem_Ico.mp hk).2.le.trans hj_hi⟩
    refine (differentiableOn_const _).mul (((differentiableOn_const (1 : ℂ)).add
      ((differentiableOn_const (star (z k))).mul differentiableOn_id)).div
      ((differentiableOn_const (1 : ℂ)).sub
        ((differentiableOn_const (star (z k))).mul differentiableOn_id))
      fun ζ hζ ↦ hden_ne k hkI ζ hζ)
  have hu_diff : ∀ j ∈ I, DifferentiableOn ℂ (u j) (ball (0 : ℂ) 1) := by
    intro j hj
    refine (((hB_diff j hj).div_const (B j (z j))).mul ?_).mul ?_
    · refine DifferentiableOn.pow ((differentiableOn_const _).div
        ((differentiableOn_const (1 : ℂ)).sub
          ((differentiableOn_const (star (z j))).mul differentiableOn_id))
        fun ζ hζ ↦ hden_ne j hj ζ hζ) 2
    · exact ((differentiableOn_const (α j (z j))).sub (hα_diff j hj)).cexp
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    DifferentiableOn.fun_sum fun j hj ↦ (differentiableOn_const (w j)).mul (hu_diff j hj)
  have hB_norm_le_one : ∀ j ∈ I, ∀ ζ ∈ ball (0 : ℂ) 1, ‖B j ζ‖ ≤ 1 := by
    intro j _ ζ hζ
    dsimp [B]; rw [norm_prod]
    refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun k hk ↦ ?_
    have hlt := TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hζ
      (hmem_ball k (Finset.mem_erase.mp hk).2)
    rw [TauCeti.pseudoHyperbolicExpr_def] at hlt
    exact hlt.le
  have hB_lb : ∀ j ∈ I, δ₁ ≤ ‖B j (z j)‖ := by
    intro j hj
    refine (hδ₁_lb K z hz n hrn j hj).trans_eq ?_
    dsimp [B]; rw [norm_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [TauCeti.pseudoHyperbolicExpr_def]
  have hB_ne : ∀ j ∈ I, B j (z j) ≠ 0 := fun j hj ↦
    norm_pos_iff.mp (hδ₁_pos.trans_le (hB_lb j hj))
  have hα_diag_bound : ∀ j ∈ I, ‖α j (z j)‖ ≤ A := by
    intro j hj
    have hj_bounds := Finset.mem_Icc.mp hj
    have h1zj_pos : 0 < 1 - ‖z j‖ := by linarith [mem_ball_zero_iff.mp (hmem_ball j hj)]
    dsimp [α]
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    have hsum_le : ‖∑ k ∈ Finset.Ico (-(K : ℤ)) j,
        (((1 - ‖z k‖ : ℝ) : ℂ) * ((1 + star (z k) * z j) / (1 - star (z k) * z j)))‖ ≤
        2 * ∑ k ∈ Finset.Ico (-(K : ℤ)) j, lam ^ (j - k).toNat := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_b := Finset.mem_Ico.mp hk
      have hkI : k ∈ I := Finset.mem_Icc.mpr ⟨hk_b.1, hk_b.2.le.trans hj_bounds.2⟩
      have h1zk_nonneg : 0 ≤ 1 - ‖z k‖ := by linarith [mem_ball_zero_iff.mp (hmem_ball k hkI)]
      have hdec := iter_one_sub_norm_le hφ_schwarz hz hr0 hrn hk_b.1 hk_b.2.le hj_bounds.2
      have hnum_le : ‖(1 : ℂ) + star (z k) * z j‖ ≤ 2 := by
        calc ‖(1 : ℂ) + star (z k) * z j‖
            ≤ ‖(1 : ℂ)‖ + ‖star (z k) * z j‖ := norm_add_le _ _
          _ = 1 + ‖z k‖ * ‖z j‖ := by rw [norm_one, norm_mul, norm_star]
          _ ≤ 2 := by
            have := mem_ball_zero_iff.mp (hmem_ball k hkI)
            have := mem_ball_zero_iff.mp (hmem_ball j hj)
            nlinarith [norm_nonneg (z k), norm_nonneg (z j)]
      have hden_lb : 1 - ‖z j‖ ≤ ‖(1 : ℂ) - star (z k) * z j‖ := by
        have := mem_ball_zero_iff.mp (hmem_ball k hkI)
        exact (by nlinarith [norm_nonneg (z j)] : 1 - ‖z j‖ ≤ 1 - ‖z k‖ * ‖z j‖).trans
          (one_sub_norm_mul_le_norm_one_sub_star_mul (z k) (z j))
      rw [norm_mul, Complex.norm_of_nonneg h1zk_nonneg, norm_div]
      have hquot : ‖(1 : ℂ) + star (z k) * z j‖ / ‖(1 : ℂ) - star (z k) * z j‖ ≤
          2 / (1 - ‖z j‖) := div_le_div₀ (by norm_num) hnum_le h1zj_pos hden_lb
      calc (1 - ‖z k‖) * (‖(1 : ℂ) + star (z k) * z j‖ / ‖(1 : ℂ) - star (z k) * z j‖)
          ≤ (lam ^ (j - k).toNat * (1 - ‖z j‖)) * (2 / (1 - ‖z j‖)) :=
            mul_le_mul hdec hquot (by positivity) (by positivity)
        _ = 2 * lam ^ (j - k).toNat := by field_simp [h1zj_pos.ne']
    have hgeom_le : ∑ k ∈ Finset.Ico (-(K : ℤ)) j, lam ^ (j - k).toNat ≤
        lam / (1 - lam) := by
      have hpow := sum_pow_injOn_le hlam_pos.le hlam_lt (Finset.Ico (-(K : ℤ)) j) 1
        (max 1 ((j - (-(K : ℤ))).toNat + 1)) (fun k ↦ (j - k).toNat)
        (fun k₁ hk₁ k₂ hk₂ heq ↦ by
          dsimp only at heq
          have := (Finset.mem_Ico.mp hk₁).2; have := (Finset.mem_Ico.mp hk₂).2; omega)
        (fun k hk ↦ by have := (Finset.mem_Ico.mp hk).2; omega)
        (fun k hk ↦ by have := (Finset.mem_Ico.mp hk).1; omega)
      simpa [pow_one] using hpow
    calc (1 / 2 : ℝ) * ‖∑ k ∈ Finset.Ico (-(K : ℤ)) j, _‖
        ≤ (1 / 2 : ℝ) * (2 * ∑ k ∈ Finset.Ico (-(K : ℤ)) j, lam ^ (j - k).toNat) :=
          mul_le_mul_of_nonneg_left hsum_le (by norm_num)
      _ = ∑ k ∈ Finset.Ico (-(K : ℤ)) j, lam ^ (j - k).toNat := by ring
      _ ≤ lam / (1 - lam) := hgeom_le
      _ ≤ A := hA_lam
  have hsum_u : ∀ ζ ∈ ball (0 : ℂ) 1, ∑ j ∈ I, ‖u j ζ‖ ≤ 8 * Real.exp A / δ₁ := by
    intro ζ hζ
    let s : ℤ → ℝ := fun k ↦ (1 / 2 : ℝ) * (1 - ‖z k‖) * (1 - ‖z k‖ ^ 2 * ‖ζ‖ ^ 2) /
      ‖(1 : ℂ) - star (z k) * ζ‖ ^ 2
    let S_re : ℤ → ℝ := fun m ↦ ∑ k ∈ Finset.Ico (-(K : ℤ)) m, s k
    have hterm_re : ∀ k : ℤ,
        ((1 / 2 : ℂ) * (((1 - ‖z k‖ : ℝ) : ℂ) *
          ((1 + star (z k) * ζ) / (1 - star (z k) * ζ)))).re = s k := fun k ↦ by
      have hfac : (1 / 2 : ℂ) * (((1 - ‖z k‖ : ℝ) : ℂ) *
          ((1 + star (z k) * ζ) / (1 - star (z k) * ζ))) =
          (((1 / 2 * (1 - ‖z k‖) : ℝ) : ℂ) *
            ((1 + star (z k) * ζ) / (1 - star (z k) * ζ))) := by push_cast; ring
      rw [hfac, Complex.re_ofReal_mul, re_one_add_div_one_sub (star (z k) * ζ),
        norm_mul, norm_star, mul_pow]
      dsimp [s]; ring
    have hα_re : ∀ j : ℤ, (α j ζ).re = S_re j := fun j ↦ by
      dsimp [α, S_re]; rw [Finset.mul_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by simpa only [Complex.star_def] using hterm_re k
    have htele : ∀ j ∈ I, ‖u j ζ‖ ≤
        (8 * Real.exp A / δ₁) * (Real.exp (-S_re j) - Real.exp (-S_re (j + 1))) := by
      intro j hj
      have hs_Icc := term_re_mem_Icc (hmem_ball j hj) hζ
      have hs_exp := le_two_mul_one_sub_exp_neg hs_Icc.1 hs_Icc.2
      have hS_step : S_re (j + 1) = S_re j + s j := by
        have hIco : Finset.Ico (-(K : ℤ)) (j + 1) = insert j (Finset.Ico (-(K : ℤ)) j) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]
          have := (Finset.mem_Icc.mp hj).1; omega
        dsimp [S_re]; rw [hIco, Finset.sum_insert (by simp), add_comm]
      have hu_norm : ‖u j ζ‖ =
          (‖B j ζ‖ / ‖B j (z j)‖) *
            (((1 - ‖z j‖ ^ 2) / ‖(1 : ℂ) - star (z j) * ζ‖) ^ 2) *
            (Real.exp (α j (z j)).re * Real.exp (-S_re j)) := by
        dsimp [u]
        rw [norm_mul, norm_mul, norm_div, norm_pow, norm_div, Complex.norm_of_nonneg
          (by nlinarith [norm_nonneg (z j), mem_ball_zero_iff.mp (hmem_ball j hj)]),
          Complex.norm_exp, Complex.sub_re, hα_re j, Real.exp_sub,
          div_eq_mul_inv (Real.exp (α j (z j)).re), ← Real.exp_neg]
      have hB_ratio : ‖B j ζ‖ / ‖B j (z j)‖ ≤ 1 / δ₁ :=
        div_le_div₀ zero_le_one (hB_norm_le_one j hj ζ hζ) hδ₁_pos (hB_lb j hj)
      have hexp_A : Real.exp (α j (z j)).re ≤ Real.exp A :=
        Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hα_diag_bound j hj))
      have hprod_le : ‖u j ζ‖ ≤ (4 * Real.exp A / δ₁) * (Real.exp (-S_re j) * s j) := by
        rw [hu_norm]
        have h1 : ‖B j ζ‖ / ‖B j (z j)‖ *
            ((1 - ‖z j‖ ^ 2) / ‖(1 : ℂ) - star (z j) * ζ‖) ^ 2 ≤ (1 / δ₁) * (4 * s j) :=
          mul_le_mul hB_ratio (sq_defect_div_le_four_mul_term_re (hmem_ball j hj) hζ)
            (by positivity) (by positivity)
        have h2 := mul_le_mul h1
          (mul_le_mul_of_nonneg_right hexp_A (Real.exp_pos (-S_re j)).le)
          (mul_nonneg (Real.exp_pos (α j (z j)).re).le (Real.exp_pos (-S_re j)).le)
          (mul_nonneg (by positivity) (mul_nonneg (by norm_num) hs_Icc.1))
        exact h2.trans_eq (by ring)
      have hstep_exp : Real.exp (-S_re j) * s j ≤
          2 * (Real.exp (-S_re j) - Real.exp (-S_re (j + 1))) := by
        calc Real.exp (-S_re j) * s j
            ≤ Real.exp (-S_re j) * (2 * (1 - Real.exp (-s j))) :=
              mul_le_mul_of_nonneg_left hs_exp (Real.exp_pos _).le
          _ = 2 * (Real.exp (-S_re j) - Real.exp (-S_re j) * Real.exp (-s j)) := by ring
          _ = 2 * (Real.exp (-S_re j) - Real.exp (-S_re (j + 1))) := by
              rw [← Real.exp_add, hS_step]; ring_nf
      calc ‖u j ζ‖ ≤ (4 * Real.exp A / δ₁) * (Real.exp (-S_re j) * s j) := hprod_le
        _ ≤ (4 * Real.exp A / δ₁) *
              (2 * (Real.exp (-S_re j) - Real.exp (-S_re (j + 1)))) :=
            mul_le_mul_of_nonneg_left hstep_exp (by positivity)
        _ = (8 * Real.exp A / δ₁) * (Real.exp (-S_re j) - Real.exp (-S_re (j + 1))) := by ring
    have htele_sum : ∑ j ∈ I, (Real.exp (-S_re j) - Real.exp (-S_re (j + 1))) =
        1 - Real.exp (-S_re ((n : ℤ) + 1)) := by
      have hI_eq : I = Finset.Ico (-(K : ℤ)) ((n : ℤ) + 1) := by ext j; simp [I]
      have htop : -(K : ℤ) + ((K + n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
      rw [hI_eq, ← htop, sum_Ico_sub_succ (fun m ↦ Real.exp (-S_re m)) (-(K : ℤ)) (K + n + 1)]
      simp [S_re]
    calc ∑ j ∈ I, ‖u j ζ‖
        ≤ ∑ j ∈ I, (8 * Real.exp A / δ₁) * (Real.exp (-S_re j) - Real.exp (-S_re (j + 1))) :=
          Finset.sum_le_sum htele
      _ = (8 * Real.exp A / δ₁) * (1 - Real.exp (-S_re ((n : ℤ) + 1))) := by
          rw [← Finset.mul_sum, htele_sum]
      _ ≤ (8 * Real.exp A / δ₁) * 1 :=
          mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-S_re ((n : ℤ) + 1))])
            (by positivity)
      _ = 8 * Real.exp A / δ₁ := mul_one _
  set W : ℝ := sSup ((fun k : ℤ ↦ ‖w k‖) '' Set.Icc (-(K : ℤ)) n)
  have hI_bdd : BddAbove ((fun k : ℤ ↦ ‖w k‖) '' Set.Icc (-(K : ℤ)) n) :=
    ((Set.finite_Icc (-(K : ℤ)) (n : ℤ)).image (fun k : ℤ ↦ ‖w k‖)).bddAbove
  have hw_le : ∀ j ∈ I, ‖w j‖ ≤ W := fun j hj ↦
    le_csSup hI_bdd ⟨j, Finset.mem_Icc.mp hj, rfl⟩
  have hW0 : 0 ≤ W :=
    (norm_nonneg (w 0)).trans (hw_le 0 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  have hg_bound : ∀ ζ ∈ ball (0 : ℂ) 1, ‖g ζ‖ ≤ max 1 (8 * Real.exp A / δ₁) * W := by
    intro ζ hζ
    calc ‖g ζ‖ ≤ ∑ j ∈ I, ‖w j * u j ζ‖ := norm_sum_le _ _
      _ = ∑ j ∈ I, ‖w j‖ * ‖u j ζ‖ := by simp_rw [norm_mul]
      _ ≤ ∑ j ∈ I, W * ‖u j ζ‖ :=
          Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right (hw_le j hj) (norm_nonneg _)
      _ = W * ∑ j ∈ I, ‖u j ζ‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ W * (8 * Real.exp A / δ₁) := mul_le_mul_of_nonneg_left (hsum_u ζ hζ) hW0
      _ ≤ W * max 1 (8 * Real.exp A / δ₁) := mul_le_mul_of_nonneg_left (le_max_right _ _) hW0
      _ = max 1 (8 * Real.exp A / δ₁) * W := mul_comm _ _
  have hg_hol : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) g :=
    isBoundedHolomorphicOn_iff.mpr ⟨hg_diff, max 1 (8 * Real.exp A / δ₁) * W,
      mul_nonneg (by positivity) hW0, hg_bound⟩
  refine ⟨toHInftyBanachAlg hg_hol, ?_, ?_⟩
  · intro k hk_lo hk_hi
    have hkI : k ∈ I := Finset.mem_Icc.mpr ⟨hk_lo, hk_hi⟩
    rw [bcfZeroExtend_of_mem _ (hmem_ball k hkI), coe_toHInftyBanachAlg_apply]
    have hu_delta : ∀ j ∈ I, u j (z k) = if j = k then 1 else 0 := by
      intro j hj
      split_ifs with hjk
      · subst hjk; dsimp [u]
        have hB_diag : B j (z j) / B j (z j) = 1 := div_self (hB_ne j hj)
        have h1zj_pos : 0 < 1 - ‖z j‖ ^ 2 := by
          have := mem_ball_zero_iff.mp (hmem_ball j hj); nlinarith [norm_nonneg (z j)]
        have hker_eq : ((1 - ‖z j‖ ^ 2 : ℝ) : ℂ) / (1 - star (z j) * z j) = 1 := by
          have hden_eq : (1 : ℂ) - star (z j) * z j = ((1 - ‖z j‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.conj_mul']; push_cast; ring
          rw [hden_eq]; exact div_self (Complex.ofReal_ne_zero.mpr h1zj_pos.ne')
        simp only [Complex.star_def] at hker_eq ⊢
        rw [hB_diag, hker_eq, one_pow, mul_one, sub_self, Complex.exp_zero, mul_one]
      · have hk_erase : k ∈ I.erase j := Finset.mem_erase.mpr ⟨Ne.symm hjk, hkI⟩
        have hB_zero : B j (z k) = 0 := by
          dsimp [B]; exact Finset.prod_eq_zero hk_erase (by simp)
        dsimp [u]; rw [hB_zero, zero_div, zero_mul, zero_mul]
    calc g (z k) = ∑ j ∈ I, (if j = k then w k else 0) :=
          Finset.sum_congr rfl fun j hj ↦ by
            rw [hu_delta j hj]; split_ifs with hjk <;> simp [hjk]
      _ = w k := by simp [hkI]
  · refine (BoundedContinuousFunction.norm_le (mul_nonneg (by positivity) hW0)).mpr fun ζ ↦ ?_
    change ‖(toHInftyBanachAlg hg_hol).1 ζ‖ ≤ _
    rw [coe_toHInftyBanachAlg_apply]
    exact hg_bound ζ.1 ζ.2

end HaymanNewmanInterpolant

/-- Strengthened Cowen–MacCluer finite Blaschke interpolation lemma and interior Schwarz decay
on forward iteration sequences of a non-automorphic holomorphic self-map of `ball 0 1` fixing `0`.
-/
theorem lemma1_3_cowen_macCluer {φ : ℂ → ℂ} (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (hnot : ¬ IsDiscAutomorphism φ)
    (hφ0 : φ 0 = 0) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (∃ M : ℝ, 1 ≤ M ∧
      ∀ (K : ℕ) (z : ℤ → ℂ) (_ : IsIterationSequence φ K z) (n : ℕ) (_ : r ≤ ‖z n‖)
        (w : ℤ → ℂ),
        ∃ f : HInftyBanachAlg (ball (0 : ℂ) 1),
          (∀ k : ℤ, -(K : ℤ) ≤ k → k ≤ n → bcfZeroExtend f.1 (z k) = w k) ∧
            ‖f‖ ≤ M * sSup ((fun k : ℤ ↦ ‖w k‖) '' Set.Icc (-(K : ℤ)) n))
    ∧ (∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ ∀ (K : ℕ) (z : ℤ → ℂ), IsIterationSequence φ K z →
      ∀ k : ℤ, -(K : ℤ) ≤ k → ‖z k‖ ≤ 1 / 2 → ‖z (k + 1)‖ / ‖z k‖ ≤ b) := by
  have hφ_schwarz : IsSchwarzMap φ := isSchwarzMap_iff.mpr ⟨hφ_diff, hφ_maps, hφ0⟩
  have hnot_rot : ¬ IsDiscRotation φ := fun hrot ↦
    hnot (isDiscAutomorphism_of_isDiscRotation hrot)
  refine ⟨hayman_newman_interpolant hφ_schwarz hnot_rot hr0 hr1, ?_⟩
  set a : ℝ := ‖deriv φ 0‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have ha1 : a < 1 := (norm_deriv_zero_lt_one_iff_not_isDiscRotation hφ_schwarz).mpr hnot_rot
  set b : ℝ := (1 / 2 + a) / (1 + a * (1 / 2))
  have hb0 : 0 ≤ b := by positivity
  have hb1 : b < 1 := by dsimp [b]; rw [div_lt_one (by positivity)]; linarith
  refine ⟨b, hb0, hb1, fun K z hz k hk hzk ↦ ?_⟩
  have hz_ball : z k ∈ ball (0 : ℂ) 1 := (isIterationSequence_iff.mp hz).1 k hk
  have hz_step : z (k + 1) = φ (z k) := (isIterationSequence_iff.mp hz).2 k hk
  have hbound := norm_le_ossermanInteriorBound hφ_schwarz hz_ball
  have hfrac_le : (‖z k‖ + a) / (1 + a * ‖z k‖) ≤ b := by
    dsimp [b]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : (1 / 2 + a) * (1 + a * ‖z k‖) - (‖z k‖ + a) * (1 + a * (1 / 2)) =
        (1 - a ^ 2) * (1 / 2 - ‖z k‖) := by ring
    linarith [mul_nonneg (by nlinarith : 0 ≤ 1 - a ^ 2) (by linarith : 0 ≤ 1 / 2 - ‖z k‖)]
  have hmul_le : ‖z (k + 1)‖ ≤ b * ‖z k‖ := by
    rw [hz_step]
    calc ‖φ (z k)‖ ≤ ‖z k‖ * ((‖z k‖ + a) / (1 + a * ‖z k‖)) := hbound
      _ ≤ ‖z k‖ * b := mul_le_mul_of_nonneg_left hfrac_le (norm_nonneg _)
      _ = b * ‖z k‖ := mul_comm _ _
  exact div_le_of_le_mul₀ (norm_nonneg _) hb0 hmul_le

/-- Weakened bounded-interpolation and interior Schwarz contraction bound deduced from
`lemma1_3_cowen_macCluer`, omitting the pointwise equality condition $f(z_k) = w_k$. -/
theorem lemma1_3 {φ : ℂ → ℂ} (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (hnot : ¬ IsDiscAutomorphism φ)
    (hφ0 : φ 0 = 0) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (∃ M : ℝ, 1 ≤ M ∧
      ∀ (K : ℕ) (z : ℤ → ℂ) (_ : IsIterationSequence φ K z) (n : ℕ) (_ : r ≤ ‖z n‖)
        (w : ℤ → ℂ),
        ∃ f : HInftyBanachAlg (ball (0 : ℂ) 1),
          ‖f‖ ≤ M * sSup ((fun k : ℤ ↦ ‖w k‖) '' Set.Icc (-(K : ℤ)) n))
    ∧ (∃ b : ℝ, b < 1 ∧ ∀ (K : ℕ) (z : ℤ → ℂ), IsIterationSequence φ K z →
      ∀ k : ℤ, -(K : ℤ) ≤ k → ‖z k‖ ≤ 1 / 2 → ‖z (k + 1)‖ / ‖z k‖ ≤ b) := by
  obtain ⟨⟨M, hM, h1⟩, ⟨b, _, hb1, h2⟩⟩ :=
    lemma1_3_cowen_macCluer hφ_diff hφ_maps hnot hφ0 hr0 hr1
  exact ⟨⟨M, hM, fun K z hz n hrn w ↦ let ⟨f, _, hf⟩ := h1 K z hz n hrn w; ⟨f, hf⟩⟩,
    ⟨b, hb1, h2⟩⟩

end Papers.arxiv_2202_06553
