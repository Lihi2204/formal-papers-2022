/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Damnjanović, Slobodan Filipovski,
   Dragan Stevanović, "Spectral properties of balanced trees and dendrimers", arXiv:2210.08337
   (v1), https://arxiv.org/abs/2210.08337, DOI: https://doi.org/10.1016/j.laa.2022.10.020.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2210_08337.AnalyticLemmas
public import Papers.arxiv_2210_08337.Charpoly
public import Papers.arxiv_2210_08337.Spectrum

/-!
# Exact and Approximate Energies of Dendrimers

Formalizes Section 5 (`\section{Energy of dendrimers}`) and the exact low-height energy formulas
from Section 3 and Section 6 of Damnjanović–Filipovski–Stevanović (`arXiv:2210.08337 (v1)`): the
exact root-absolute-value sums of the Dickson factors `W_{l, j}` (`j ≤ l`), the two-sided bounds on
the Geronimus factor `W_{l, l + 1}`, the exact graph energy formulas for `k = 2` and heights
`l = 1, 2`, the telescoping energy identity, and the general `k ≥ 3` dendrimer energy bounds. All
declarations live inside `namespace Papers.arxiv_2210_08337`.

## Main declarations

- **Exact and approximate `absRootsSum` for dendrimer factors (`Papers.arxiv_2210_08337`)**:
  `Papers.arxiv_2210_08337.absRootsSum_dendrimerPoly_of_le`,
  `Papers.arxiv_2210_08337.absRootsSum_dendrimerPoly_of_even`,
  `Papers.arxiv_2210_08337.absRootsSum_dendrimerPoly_of_odd`,
  `Papers.arxiv_2210_08337.absRootsSum_dendrimerPoly_succ_lt`,
  `Papers.arxiv_2210_08337.absRootsSum_dendrimerPoly_succ_gt`,
  `Papers.arxiv_2210_08337.absRootsSum_dendrimerPoly_succ_lt_of_even`,
  `Papers.arxiv_2210_08337.absRootsSum_dendrimerPoly_succ_gt_of_even`,
  `Papers.arxiv_2210_08337.absRootsSum_dendrimerPoly_succ_lt_of_odd`,
  `Papers.arxiv_2210_08337.absRootsSum_dendrimerPoly_succ_gt_of_odd`,
  `Papers.arxiv_2210_08337.absRootsSum_dendrimerPoly_add_two_sub`.
- **Exact energy formulas for `k = 2` and `l = 1, 2` (`Papers.arxiv_2210_08337`)**:
  `Papers.arxiv_2210_08337.energy_dendrimer_two`,
  `Papers.arxiv_2210_08337.energy_of_isDendrimer_two`,
  `Papers.arxiv_2210_08337.energy_of_isDendrimer_height_one`,
  `Papers.arxiv_2210_08337.energy_dendrimer_height_one`,
  `Papers.arxiv_2210_08337.energy_of_isDendrimer_height_two`,
  `Papers.arxiv_2210_08337.energy_dendrimer_height_two`.
- **Telescoping identity and general `k ≥ 3` energy bounds (`Papers.arxiv_2210_08337`)**:
  `Papers.arxiv_2210_08337.energy_of_isDendrimer_eq_sum_sub`,
  `Papers.arxiv_2210_08337.energy_dendrimer_eq_sum_sub`,
  `Papers.arxiv_2210_08337.energy_of_isDendrimer_lt`,
  `Papers.arxiv_2210_08337.energy_dendrimer_lt`,
  `Papers.arxiv_2210_08337.energy_of_isDendrimer_gt`,
  `Papers.arxiv_2210_08337.energy_dendrimer_gt`.
- **Concrete witnesses (`Papers.arxiv_2210_08337`)**:
  `Papers.arxiv_2210_08337.absRootsSum_dendrimerPoly_two_three_two`,
  `Papers.arxiv_2210_08337.absRootsSum_dendrimerPoly_two_three_three_bounds`,
  `Papers.arxiv_2210_08337.energy_dendrimer_one_two`,
  `Papers.arxiv_2210_08337.energy_dendrimer_one_three`,
  `Papers.arxiv_2210_08337.energy_dendrimer_two_three`,
  `Papers.arxiv_2210_08337.energy_dendrimer_two_three_bounds`.

## Source correspondence

Corresponds to `main.tex`:
- `\label{l_is_1}` (and line 867): `Papers.arxiv_2210_08337.energy_of_isDendrimer_height_one`,
  `Papers.arxiv_2210_08337.energy_dendrimer_height_one`.
- `\label{l_is_2}` (and line 917): `Papers.arxiv_2210_08337.energy_of_isDendrimer_height_two`,
  `Papers.arxiv_2210_08337.energy_dendrimer_height_two`.
- `\label{all_wj_exact}`: `Papers.arxiv_2210_08337.absRootsSum_dendrimerPoly_of_le`,
  `Papers.arxiv_2210_08337.absRootsSum_dendrimerPoly_of_even`,
  `Papers.arxiv_2210_08337.absRootsSum_dendrimerPoly_of_odd`.
- `\label{last_wj_approx}`: `Papers.arxiv_2210_08337.absRootsSum_dendrimerPoly_succ_lt`,
  `Papers.arxiv_2210_08337.absRootsSum_dendrimerPoly_succ_gt`,
  `Papers.arxiv_2210_08337.absRootsSum_dendrimerPoly_succ_lt_of_even`,
  `Papers.arxiv_2210_08337.absRootsSum_dendrimerPoly_succ_gt_of_even`,
  `Papers.arxiv_2210_08337.absRootsSum_dendrimerPoly_succ_lt_of_odd`,
  `Papers.arxiv_2210_08337.absRootsSum_dendrimerPoly_succ_gt_of_odd`.
- `\label{energy_approx}`, `\label{simple_l2}`: `Papers.arxiv_2210_08337.energy_dendrimer_two`,
  `Papers.arxiv_2210_08337.energy_of_isDendrimer_two`.
- `\label{energy_approx}`, `\label{complicated_l3_2}`:
  `Papers.arxiv_2210_08337.energy_of_isDendrimer_eq_sum_sub`,
  `Papers.arxiv_2210_08337.energy_dendrimer_eq_sum_sub`,
  `Papers.arxiv_2210_08337.absRootsSum_dendrimerPoly_add_two_sub`,
  `Papers.arxiv_2210_08337.energy_of_isDendrimer_lt`,
  `Papers.arxiv_2210_08337.energy_dendrimer_lt`,
  `Papers.arxiv_2210_08337.energy_of_isDendrimer_gt`,
  `Papers.arxiv_2210_08337.energy_dendrimer_gt`.

## Formalization Notes

- In `main.tex` (line 651), the telescoping rewrite of
  `E(d(l, k))` prints `W_{l, k}(x, k)` in the second term `(k - 1)\Psi(W_{l, k}(x, k))` instead
  of `W_{l, l}(x, k)`. The corrected identity is formalized in
  `Papers.arxiv_2210_08337.energy_of_isDendrimer_eq_sum_sub` and
  `Papers.arxiv_2210_08337.energy_dendrimer_eq_sum_sub`.
-/

public section

namespace Papers.arxiv_2210_08337

open SimpleGraph Polynomial Real
open scoped Polynomial

/-! ### 1. Exact and Approximate `absRootsSum` for Dendrimer Factors -/

section DendrimerFactorAbsRootsSum

/-- Exact closed form for the sum of absolute values of the real roots of
`dendrimerPoly ℝ l k j` when `2 ≤ k` and `j ≤ l`. -/
theorem absRootsSum_dendrimerPoly_of_le (l : ℕ) {k j : ℕ} (hk : 2 ≤ k) (hjl : j ≤ l) :
    absRootsSum (dendrimerPoly ℝ l k j) =
      if Even j then 2 * √((k : ℝ) - 1) * ((Real.sin (Real.pi / (2 * (j : ℝ) + 2)))⁻¹ - 1)
      else 2 * √((k : ℝ) - 1) * (Real.cot (Real.pi / (2 * (j : ℝ) + 2)) - 1) := by
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have h2r_pos : 0 < 2 * √((k : ℝ) - 1) := by positivity
  have hanti :
      StrictAntiOn
        (fun h : ℕ ↦ 2 * √((k : ℝ) - 1) * Real.cos ((h : ℝ) * Real.pi / ((j : ℝ) + 1)))
        (Finset.Icc 1 j) := by
    intro h₁ hh₁ h₂ hh₂ hlt
    have hh₁' := Finset.mem_Icc.mp (Finset.mem_coe.mp hh₁)
    have hh₂' := Finset.mem_Icc.mp (Finset.mem_coe.mp hh₂)
    have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hmem : ∀ h : ℕ, h ≤ j →
        (h : ℝ) * Real.pi / ((j : ℝ) + 1) ∈ Set.Icc 0 Real.pi := fun h hh ↦
      ⟨by positivity, (div_le_iff₀ hj_pos).mpr <| by
        have : (h : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast hh.trans (Nat.le_succ j)
        nlinarith [Real.pi_pos]⟩
    have hcos : Real.cos ((h₂ : ℝ) * Real.pi / ((j : ℝ) + 1)) <
        Real.cos ((h₁ : ℝ) * Real.pi / ((j : ℝ) + 1)) :=
      Real.strictAntiOn_cos (hmem h₁ hh₁'.2) (hmem h₂ hh₂'.2) (by gcongr)
    exact mul_lt_mul_of_pos_left hcos h2r_pos
  rw [absRootsSum_def, roots_dendrimerPoly_of_le l hk hjl,
    Finset.image_val_of_injOn hanti.injOn, Multiset.map_map, Function.comp_def,
    ← Finset.sum_eq_multiset_sum]
  have hsum :
      (∑ h ∈ Finset.Icc 1 j,
          |2 * √((k : ℝ) - 1) * Real.cos ((h : ℝ) * Real.pi / ((j : ℝ) + 1))|) =
        √((k : ℝ) - 1) *
          (2 * ∑ h ∈ Finset.Icc 1 j, |Real.cos ((h : ℝ) * Real.pi / ((j : ℝ) + 1))|) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [abs_mul, abs_of_nonneg h2r_pos.le]
    ring
  rw [hsum, sum_abs_cos_pi_div j]
  split_ifs <;> ring

/-- Exact closed form for `absRootsSum (dendrimerPoly ℝ l k j)` when `2 ≤ k`, `j ≤ l`, and `j` is
even. -/
theorem absRootsSum_dendrimerPoly_of_even (l : ℕ) {k j : ℕ} (hk : 2 ≤ k) (hjl : j ≤ l)
    (hj : Even j) :
    absRootsSum (dendrimerPoly ℝ l k j) =
      2 * √((k : ℝ) - 1) * ((Real.sin (Real.pi / (2 * (j : ℝ) + 2)))⁻¹ - 1) := by
  simp only [absRootsSum_dendrimerPoly_of_le l hk hjl, hj, ↓reduceIte]

/-- Exact closed form for `absRootsSum (dendrimerPoly ℝ l k j)` when `2 ≤ k`, `j ≤ l`, and `j` is
odd. -/
theorem absRootsSum_dendrimerPoly_of_odd (l : ℕ) {k j : ℕ} (hk : 2 ≤ k) (hjl : j ≤ l)
    (hj : Odd j) :
    absRootsSum (dendrimerPoly ℝ l k j) =
      2 * √((k : ℝ) - 1) * (Real.cot (Real.pi / (2 * (j : ℝ) + 2)) - 1) := by
  simp only [absRootsSum_dendrimerPoly_of_le l hk hjl, Nat.not_even_iff_odd.mpr hj, ↓reduceIte]

/-- Strict upper bound on `absRootsSum (dendrimerPoly ℝ l k (l + 1))` for `3 ≤ k`. -/
theorem absRootsSum_dendrimerPoly_succ_lt (l : ℕ) {k : ℕ} (hk : 3 ≤ k) :
    absRootsSum (dendrimerPoly ℝ l k (l + 1)) <
      if Even l then 2 * √((k : ℝ) - 1) * Real.cot (Real.pi / (2 * (l : ℝ) + 4))
      else 2 * √((k : ℝ) - 1) * (Real.sin (Real.pi / (2 * (l : ℝ) + 4)))⁻¹ := by
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hsqrt : 0 < √((k : ℝ) - 1) := Real.sqrt_pos.mpr hk1
  have hlt := (absRootsSum_dendrimerPoly_succ_le_sqrt_mul_sum_cos l k hk).trans_lt
    (mul_lt_mul_of_pos_left (sum_cos_geronimus_upper l) hsqrt)
  split_ifs at hlt ⊢ <;> linarith

/-- Strict lower bound on `absRootsSum (dendrimerPoly ℝ l k (l + 1))` for `3 ≤ k`. -/
theorem absRootsSum_dendrimerPoly_succ_gt (l : ℕ) {k : ℕ} (hk : 3 ≤ k) :
    (if Even l then 2 * √((k : ℝ) - 1) * (Real.cot (Real.pi / (2 * (l : ℝ) + 4)) - 2.2)
    else 2 * √((k : ℝ) - 1) * ((Real.sin (Real.pi / (2 * (l : ℝ) + 4)))⁻¹ - 2.2)) <
      absRootsSum (dendrimerPoly ℝ l k (l + 1)) := by
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hsqrt : 0 < √((k : ℝ) - 1) := Real.sqrt_pos.mpr hk1
  have hlt := (mul_lt_mul_of_pos_left (sum_cos_geronimus_lower l) hsqrt).trans_le
    (sqrt_mul_sum_cos_le_absRootsSum_dendrimerPoly_succ l k hk)
  split_ifs at hlt ⊢ <;> linarith

/-- Strict upper bound on `absRootsSum (dendrimerPoly ℝ l k (l + 1))` for `3 ≤ k` and even
`l`. -/
theorem absRootsSum_dendrimerPoly_succ_lt_of_even (l : ℕ) {k : ℕ} (hk : 3 ≤ k) (hl : Even l) :
    absRootsSum (dendrimerPoly ℝ l k (l + 1)) <
      2 * √((k : ℝ) - 1) * Real.cot (Real.pi / (2 * (l : ℝ) + 4)) := by
  simpa [hl] using absRootsSum_dendrimerPoly_succ_lt l hk

/-- Strict lower bound on `absRootsSum (dendrimerPoly ℝ l k (l + 1))` for `3 ≤ k` and even
`l`. -/
theorem absRootsSum_dendrimerPoly_succ_gt_of_even (l : ℕ) {k : ℕ} (hk : 3 ≤ k) (hl : Even l) :
    2 * √((k : ℝ) - 1) * (Real.cot (Real.pi / (2 * (l : ℝ) + 4)) - 2.2) <
      absRootsSum (dendrimerPoly ℝ l k (l + 1)) := by
  simpa [hl] using absRootsSum_dendrimerPoly_succ_gt l hk

/-- Strict upper bound on `absRootsSum (dendrimerPoly ℝ l k (l + 1))` for `3 ≤ k` and odd `l`. -/
theorem absRootsSum_dendrimerPoly_succ_lt_of_odd (l : ℕ) {k : ℕ} (hk : 3 ≤ k) (hl : Odd l) :
    absRootsSum (dendrimerPoly ℝ l k (l + 1)) <
      2 * √((k : ℝ) - 1) * (Real.sin (Real.pi / (2 * (l : ℝ) + 4)))⁻¹ := by
  simpa [Nat.not_even_iff_odd.mpr hl] using absRootsSum_dendrimerPoly_succ_lt l hk

/-- Strict lower bound on `absRootsSum (dendrimerPoly ℝ l k (l + 1))` for `3 ≤ k` and odd `l`. -/
theorem absRootsSum_dendrimerPoly_succ_gt_of_odd (l : ℕ) {k : ℕ} (hk : 3 ≤ k) (hl : Odd l) :
    2 * √((k : ℝ) - 1) * ((Real.sin (Real.pi / (2 * (l : ℝ) + 4)))⁻¹ - 2.2) <
      absRootsSum (dendrimerPoly ℝ l k (l + 1)) := by
  simpa [Nat.not_even_iff_odd.mpr hl] using absRootsSum_dendrimerPoly_succ_gt l hk

/-- Sub-level difference identity for `2 ≤ k` and `j + 2 ≤ l`:
`absRootsSum (dendrimerPoly ℝ l k (j + 2)) - absRootsSum (dendrimerPoly ℝ l k j) =
  dendrimerEnergyCoeff j * √((k : ℝ) - 1)`. -/
theorem absRootsSum_dendrimerPoly_add_two_sub (l : ℕ) {k j : ℕ} (hk : 2 ≤ k) (hjl : j + 2 ≤ l) :
    absRootsSum (dendrimerPoly ℝ l k (j + 2)) - absRootsSum (dendrimerPoly ℝ l k j) =
      dendrimerEnergyCoeff j * √((k : ℝ) - 1) := by
  rcases Nat.even_or_odd j with hj | hj
  · rw [absRootsSum_dendrimerPoly_of_even l hk hjl (hj.add even_two),
      absRootsSum_dendrimerPoly_of_even l hk (by omega) hj,
      dendrimerEnergyCoeff_of_even hj, dendrimerSeqA_def]
    push_cast
    rw [show 2 * ((j : ℝ) + 2) + 2 = 2 * (j : ℝ) + 6 by ring]
    ring
  · rw [absRootsSum_dendrimerPoly_of_odd l hk hjl (hj.add_even even_two),
      absRootsSum_dendrimerPoly_of_odd l hk (by omega) hj,
      dendrimerEnergyCoeff_of_odd hj, dendrimerSeqB_def]
    push_cast
    rw [show 2 * ((j : ℝ) + 2) + 2 = 2 * (j : ℝ) + 6 by ring]
    ring

end DendrimerFactorAbsRootsSum

/-! ### 2. Exact Energy Formulas for `k = 2` and Low Heights `l = 1, 2` -/

section ExactLowEnergy

private lemma absRootsSum_X_sq_sub_C {a : ℝ} (ha : 0 ≤ a) :
    absRootsSum (Polynomial.X ^ 2 - Polynomial.C a) = 2 * √a := by
  have hC : Polynomial.C a = Polynomial.C √a ^ 2 := by rw [← map_pow, Real.sq_sqrt ha]
  have hfac : Polynomial.X ^ 2 - Polynomial.C a =
      (Polynomial.X - Polynomial.C √a) * (Polynomial.X + Polynomial.C √a) := by
    rw [hC]
    ring
  have hne1 : Polynomial.X - Polynomial.C √a ≠ 0 := Polynomial.X_sub_C_ne_zero √a
  have hne2 : Polynomial.X + Polynomial.C √a ≠ 0 := by simpa using Polynomial.X_sub_C_ne_zero (-√a)
  rw [hfac, absRootsSum_mul hne1 hne2, absRootsSum_def,
    absRootsSum_def, Polynomial.roots_X_sub_C, Polynomial.roots_X_add_C]
  simp only [Multiset.map_singleton, Multiset.sum_singleton, abs_neg,
    abs_of_nonneg (Real.sqrt_nonneg a)]
  ring

/-- Exact energy formula for the canonical degree-`2` dendrimer `dendrimer l 2 _`:
`E(d(l, 2)) = 2 * (Real.cot (Real.pi / (4 * l + 4)) - 1)`. -/
theorem energy_dendrimer_two (l : ℕ) :
    (dendrimer l 2 (by omega)).energy = 2 * (Real.cot (Real.pi / (4 * (l : ℝ) + 4)) - 1) := by
  rw [energy_dendrimer_two_eq_energy_pathGraph l, energy_def]
  have hsum1 :
      (∑ i : Fin (Fintype.card (Fin (2 * l + 1))),
          |(pathGraph (2 * l + 1)).adjEigenvalues i|) =
        ∑ i : Fin (2 * l + 1),
          |2 * Real.cos (((i.val : ℝ) + 1) * Real.pi / (((2 * l + 1 : ℕ) : ℝ) + 1))| := by
    rw [← (finCongr (Fintype.card_fin (2 * l + 1))).symm.sum_comp
      (fun x ↦ |(pathGraph (2 * l + 1)).adjEigenvalues x|)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change |((pathGraph (2 * l + 1)).adjEigenvalues
        (Fin.cast (Fintype.card_fin (2 * l + 1)).symm i))| = _
    rw [adjEigenvalues_pathGraph_eq_pathAdjEigenvalue, pathAdjEigenvalue_apply]
  have hsum2 :
      (∑ i : Fin (2 * l + 1),
          |2 * Real.cos (((i.val : ℝ) + 1) * Real.pi / (((2 * l + 1 : ℕ) : ℝ) + 1))|) =
        2 * ∑ h ∈ Finset.Icc 1 (2 * l + 1),
          |Real.cos ((h : ℝ) * Real.pi / (((2 * l + 1 : ℕ) : ℝ) + 1))| := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun i _ ↦ i.val + 1)
      (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, i.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by omega))
      (fun h hh ↦ by
        have hh' := Finset.mem_Icc.mp hh
        exact ⟨⟨h - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩)
      fun i _ ↦ by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        push_cast
        rfl
  have hodd : ¬ Even (2 * l + 1) := Nat.not_even_iff_odd.mpr ⟨l, rfl⟩
  rw [hsum1, hsum2, sum_abs_cos_pi_div (2 * l + 1)]
  simp only [hodd, ↓reduceIte]
  push_cast
  rw [show 2 * (2 * (l : ℝ) + 1) + 2 = 4 * (l : ℝ) + 4 by ring]

/-- Exact energy formula for any finite degree-`2` dendrimer `(G, hG, o)` of height `l`:
`G.energy = 2 * (Real.cot (Real.pi / (4 * l + 4)) - 1)`. -/
theorem energy_of_isDendrimer_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {o : V} (l : ℕ)
    (hden : IsDendrimer hG o l 2) :
    G.energy = 2 * (Real.cot (Real.pi / (4 * (l : ℝ) + 4)) - 1) := by
  obtain ⟨e⟩ := nonempty_iso_dendrimer_of_isDendrimer (by omega) hden
  exact e.energy_eq.trans (energy_dendrimer_two l)

/-- Exact energy formula for any finite dendrimer `(G, hG, o)` of height `1` and internal degree
`2 ≤ k`: `G.energy = 2 * √k`. -/
theorem energy_of_isDendrimer_height_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {o : V} {k : ℕ} (hk : 2 ≤ k)
    (hden : IsDendrimer hG o 1 k) :
    G.energy = 2 * √(k : ℝ) := by
  rw [energy_eq_absRootsSum_charpoly, charpoly_adjMatrix_of_isDendrimer_one hG hk hden ℝ]
  have hne1 : Polynomial.X ^ 2 - Polynomial.C (k : ℝ) ≠ 0 :=
    (Polynomial.monic_X_pow_sub_C (k : ℝ) (by norm_num)).ne_zero
  have hne2 : (Polynomial.X : ℝ[X]) ^ (k - 1) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  rw [absRootsSum_mul hne1 hne2, absRootsSum_pow, absRootsSum_X,
    mul_zero, add_zero, absRootsSum_X_sq_sub_C (Nat.cast_nonneg k)]

/-- Exact energy formula for the canonical height-`1` dendrimer `dendrimer 1 k hk`:
`E(d(1, k)) = 2 * √k`. -/
theorem energy_dendrimer_height_one {k : ℕ} (hk : 2 ≤ k) :
    (dendrimer 1 k hk).energy = 2 * √(k : ℝ) :=
  energy_of_isDendrimer_height_one (dendrimer_isTree 1 k hk) hk
    (isDendrimer_dendrimer 1 k hk)

/-- Exact energy formula for any finite dendrimer `(G, hG, o)` of height `2` and internal degree
`2 ≤ k`: `G.energy = 2 * (k - 1) ^ (3 / 2 : ℝ) + 2 * √(2 * k - 1)`. -/
theorem energy_of_isDendrimer_height_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {o : V} {k : ℕ} (hk : 2 ≤ k)
    (hden : IsDendrimer hG o 2 k) :
    G.energy = 2 * ((k : ℝ) - 1) ^ ((3 : ℝ) / 2) + 2 * √(2 * (k : ℝ) - 1) := by
  rw [energy_eq_absRootsSum_charpoly, charpoly_adjMatrix_of_isDendrimer_two hG hk hden ℝ]
  have hsub : Polynomial.X ^ 2 - Polynomial.C (k : ℝ) + 1 =
      Polynomial.X ^ 2 - Polynomial.C ((k : ℝ) - 1) := by
    simp only [map_sub, map_one]
    ring
  rw [hsub]
  have hk1_nonneg : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have h2k1_nonneg : (0 : ℝ) ≤ 2 * (k : ℝ) - 1 := by linarith
  have hne1 : (Polynomial.X : ℝ[X]) ^ (k - 1) ^ 2 ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  have hne2 : (Polynomial.X ^ 2 - Polynomial.C ((k : ℝ) - 1)) ^ (k - 1) ≠ 0 :=
    pow_ne_zero _ (Polynomial.monic_X_pow_sub_C _ (by norm_num)).ne_zero
  have hne3 : Polynomial.X ^ 2 - Polynomial.C (2 * (k : ℝ) - 1) ≠ 0 :=
    (Polynomial.monic_X_pow_sub_C _ (by norm_num)).ne_zero
  rw [absRootsSum_mul (mul_ne_zero hne1 hne2) hne3, absRootsSum_mul hne1 hne2,
    absRootsSum_pow, absRootsSum_pow, absRootsSum_X, mul_zero,
    zero_add, absRootsSum_X_sq_sub_C hk1_nonneg, absRootsSum_X_sq_sub_C h2k1_nonneg]
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hrpow : ((k : ℝ) - 1) * √((k : ℝ) - 1) = ((k : ℝ) - 1) ^ ((3 : ℝ) / 2) := by
    calc ((k : ℝ) - 1) * √((k : ℝ) - 1)
        = ((k : ℝ) - 1) ^ (1 : ℝ) * ((k : ℝ) - 1) ^ (1 / 2 : ℝ) := by
          rw [Real.rpow_one, Real.sqrt_eq_rpow]
      _ = ((k : ℝ) - 1) ^ ((1 : ℝ) + 1 / 2) := (Real.rpow_add hk1_pos _ _).symm
      _ = ((k : ℝ) - 1) ^ ((3 : ℝ) / 2) := by norm_num
  rw [hcast]
  linear_combination 2 * hrpow

/-- Exact energy formula for the canonical height-`2` dendrimer `dendrimer 2 k hk`:
`E(d(2, k)) = 2 * (k - 1) ^ (3 / 2 : ℝ) + 2 * √(2 * k - 1)`. -/
theorem energy_dendrimer_height_two {k : ℕ} (hk : 2 ≤ k) :
    (dendrimer 2 k hk).energy = 2 * ((k : ℝ) - 1) ^ ((3 : ℝ) / 2) + 2 * √(2 * (k : ℝ) - 1) :=
  energy_of_isDendrimer_height_two (dendrimer_isTree 2 k hk) hk
    (isDendrimer_dendrimer 2 k hk)

end ExactLowEnergy

/-! ### 3. Telescoping Identity and General Dendrimer Energy Bounds -/

section GeneralEnergyBounds

private lemma sum_dendrimer_telescope (l : ℕ) (hl : 1 ≤ l) (r : ℝ) (a : ℕ → ℝ)
    (ha0 : a 0 = 0) (ha1 : a 1 = 0) :
    a (l + 1) + r * a l +
        ∑ j ∈ Finset.Icc 1 (l - 1), (r ^ 2 - 1) * r ^ (l - 1 - j) * a j =
      ∑ j ∈ Finset.Icc 1 l, r ^ (l - j) * (a (j + 1) - a (j - 1)) := by
  induction l, hl using Nat.le_induction with
  | base => simp [ha0, ha1]
  | succ m hm ih =>
    have hsplit_rhs :
        (∑ j ∈ Finset.Icc 1 (m + 1), r ^ (m + 1 - j) * (a (j + 1) - a (j - 1))) =
          r * (∑ j ∈ Finset.Icc 1 m, r ^ (m - j) * (a (j + 1) - a (j - 1))) +
            (a (m + 2) - a m) := by
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), Nat.sub_self, pow_zero, one_mul,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_mem := Finset.mem_Icc.mp hj
      rw [show m + 1 - j = (m - j) + 1 by omega, pow_succ']
      ring
    have hsplit_lhs :
        (∑ j ∈ Finset.Icc 1 m, (r ^ 2 - 1) * r ^ (m - j) * a j) =
          r * (∑ j ∈ Finset.Icc 1 (m - 1), (r ^ 2 - 1) * r ^ (m - 1 - j) * a j) +
            (r ^ 2 - 1) * a m := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs =>
        rw [hm_eq, Finset.sum_Icc_succ_top (by omega : 1 ≤ (m - 1) + 1), ← hm_eq,
          Nat.sub_self, pow_zero, mul_one]
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_mem := Finset.mem_Icc.mp hj
      rw [show m - j = (m - 1 - j) + 1 by omega, pow_succ']
      ring
    rw [hsplit_rhs, ← ih, Nat.add_sub_cancel, hsplit_lhs]
    ring

/-- Exact telescoping identity for the graph energy of any finite dendrimer `(G, hG, o)` of height
`1 ≤ l` and internal degree `2 ≤ k`. -/
theorem energy_of_isDendrimer_eq_sum_sub {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {o : V} {l k : ℕ}
    (hl : 1 ≤ l) (hk : 2 ≤ k) (hden : IsDendrimer hG o l k) :
    G.energy =
      ∑ j ∈ Finset.Icc 1 l, ((k : ℝ) - 1) ^ (l - j) *
        (absRootsSum (dendrimerPoly ℝ l k (j + 1)) -
          absRootsSum (dendrimerPoly ℝ l k (j - 1))) := by
  rw [energy_eq_absRootsSum_charpoly, charpoly_adjMatrix_of_isDendrimer hG hl hk hden ℝ]
  have hne1 : dendrimerPoly ℝ l k (l + 1) ≠ 0 :=
    dendrimerPoly_ne_zero ℝ k le_rfl
  have hne2 : dendrimerPoly ℝ l k l ^ (k - 1) ≠ 0 :=
    pow_ne_zero _ (dendrimerPoly_ne_zero ℝ k (by omega))
  have hne_prod :
      (∏ j ∈ Finset.Icc 1 (l - 1),
          dendrimerPoly ℝ l k j ^ (k * (k - 2) * (k - 1) ^ (l - 1 - j))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦
      pow_ne_zero _ (dendrimerPoly_ne_zero ℝ k (by
        have := Finset.mem_Icc.mp hj; omega))
  rw [absRootsSum_mul (mul_ne_zero hne1 hne2) hne_prod,
    absRootsSum_mul hne1 hne2, absRootsSum_pow,
    absRootsSum_prod _ _ fun j hj ↦
      pow_ne_zero _ (dendrimerPoly_ne_zero ℝ k (by
        have := Finset.mem_Icc.mp hj; omega))]
  have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hk2_cast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
    rw [Nat.cast_sub hk, Nat.cast_ofNat]
  have hsum_cast :
      (∑ j ∈ Finset.Icc 1 (l - 1),
          absRootsSum (dendrimerPoly ℝ l k j ^ (k * (k - 2) * (k - 1) ^ (l - 1 - j)))) =
        ∑ j ∈ Finset.Icc 1 (l - 1),
          (((k : ℝ) - 1) ^ 2 - 1) * ((k : ℝ) - 1) ^ (l - 1 - j) *
            absRootsSum (dendrimerPoly ℝ l k j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [absRootsSum_pow]
    push_cast
    rw [hk1_cast, hk2_cast]
    ring
  rw [hk1_cast, hsum_cast]
  refine sum_dendrimer_telescope l hl ((k : ℝ) - 1)
    (fun j ↦ absRootsSum (dendrimerPoly ℝ l k j)) ?_ ?_
  · rw [dendrimerPoly_zero, absRootsSum_one]
  · rw [dendrimerPoly_one, absRootsSum_X]

/-- Exact telescoping identity for the graph energy of the canonical dendrimer
`dendrimer l k hk` when `1 ≤ l` and `2 ≤ k`. -/
theorem energy_dendrimer_eq_sum_sub {l k : ℕ} (hl : 1 ≤ l) (hk : 2 ≤ k) :
    (dendrimer l k hk).energy =
      ∑ j ∈ Finset.Icc 1 l, ((k : ℝ) - 1) ^ (l - j) *
        (absRootsSum (dendrimerPoly ℝ l k (j + 1)) -
          absRootsSum (dendrimerPoly ℝ l k (j - 1))) :=
  energy_of_isDendrimer_eq_sum_sub (dendrimer_isTree l k hk) hl hk
    (isDendrimer_dendrimer l k hk)

private lemma rpow_sub_one_add_half {x : ℝ} (hx : 0 < x) {l m : ℕ} (hm : m + 1 ≤ l) :
    x ^ (l - (m + 1)) * √x = x ^ (((l : ℝ) - 1 / 2) - (m : ℝ)) := by
  have hcast : ((l - (m + 1) : ℕ) : ℝ) + 1 / 2 = ((l : ℝ) - 1 / 2) - (m : ℝ) := by
    rw [Nat.cast_sub hm]
    push_cast
    ring
  calc x ^ (l - (m + 1)) * √x
      = x ^ ((l - (m + 1) : ℕ) : ℝ) * x ^ (1 / 2 : ℝ) := by
        rw [Real.rpow_natCast, Real.sqrt_eq_rpow]
    _ = x ^ (((l - (m + 1) : ℕ) : ℝ) + 1 / 2) := (Real.rpow_add hx _ _).symm
    _ = x ^ (((l : ℝ) - 1 / 2) - (m : ℝ)) := by rw [hcast]

private lemma energy_of_isDendrimer_eq_partial_sum_add {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {o : V} {l k : ℕ}
    (hl : 1 ≤ l) (hk : 2 ≤ k) (hden : IsDendrimer hG o l k) :
    G.energy =
      (∑ m ∈ Finset.range (l - 1),
          dendrimerEnergyCoeff m * ((k : ℝ) - 1) ^ (((l : ℝ) - 1 / 2) - (m : ℝ))) +
        (absRootsSum (dendrimerPoly ℝ l k (l + 1)) -
          absRootsSum (dendrimerPoly ℝ l k (l - 1))) := by
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  rw [energy_of_isDendrimer_eq_sum_sub hG hl hk hden]
  have hl_eq : l = (l - 1) + 1 := by omega
  conv_lhs =>
    rw [hl_eq, Finset.sum_Icc_succ_top (by omega : 1 ≤ (l - 1) + 1), ← hl_eq,
      Nat.sub_self, pow_zero, one_mul]
  congr 1
  refine Finset.sum_bij (fun j _ ↦ j - 1)
    (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
    (fun j₁ hj₁ j₂ hj₂ h ↦ by
      have h1 := Finset.mem_Icc.mp hj₁
      have h2 := Finset.mem_Icc.mp hj₂
      omega)
    (fun m hm ↦ ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hm; omega⟩,
      by simp⟩)
    fun j hj ↦ ?_
  have hj_mem := Finset.mem_Icc.mp hj
  have hj_sub : j - 1 + 2 = j + 1 := by omega
  have hj_eq : j - 1 + 1 = j := by omega
  rw [← hj_sub, absRootsSum_dendrimerPoly_add_two_sub l hk (by omega : j - 1 + 2 ≤ l),
    ← mul_assoc, mul_comm (((k : ℝ) - 1) ^ (l - j)), mul_assoc]
  conv_lhs => rw [← hj_eq]
  rw [rpow_sub_one_add_half hk1_pos (by omega), Nat.add_sub_cancel]

private lemma absRootsSum_dendrimerPoly_top_sub_bounds {l k : ℕ} (hl : 1 ≤ l) (hk : 3 ≤ k) :
    dendrimerEnergyCoeff (l - 1) * ((k : ℝ) - 1) ^ ((1 : ℝ) / 2) -
        2.4 * ((k : ℝ) - 1) ^ ((1 : ℝ) / 2) <
      absRootsSum (dendrimerPoly ℝ l k (l + 1)) -
        absRootsSum (dendrimerPoly ℝ l k (l - 1)) ∧
    absRootsSum (dendrimerPoly ℝ l k (l + 1)) -
        absRootsSum (dendrimerPoly ℝ l k (l - 1)) <
      dendrimerEnergyCoeff (l - 1) * ((k : ℝ) - 1) ^ ((1 : ℝ) / 2) +
        2 * ((k : ℝ) - 1) ^ ((1 : ℝ) / 2) := by
  have hk2 : 2 ≤ k := by omega
  have hcast : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
    rw [Nat.cast_sub hl, Nat.cast_one]
  rw [← Real.sqrt_eq_rpow]
  rcases Nat.even_or_odd l with he | ho
  · have ho1 : Odd (l - 1) := by obtain ⟨m, rfl⟩ := he; exact ⟨m - 1, by omega⟩
    have hgt := absRootsSum_dendrimerPoly_succ_gt_of_even l hk he
    have hlt := absRootsSum_dendrimerPoly_succ_lt_of_even l hk he
    have hbot := absRootsSum_dendrimerPoly_of_odd l hk2 (by omega : l - 1 ≤ l) ho1
    rw [dendrimerEnergyCoeff_of_odd ho1, dendrimerSeqB_def, hcast]
    rw [hcast, show 2 * ((l : ℝ) - 1) + 2 = 2 * (l : ℝ) by ring] at hbot
    rw [show 2 * ((l : ℝ) - 1) + 6 = 2 * (l : ℝ) + 4 by ring,
      show 2 * ((l : ℝ) - 1) + 2 = 2 * (l : ℝ) by ring]
    exact ⟨by linarith, by linarith⟩
  · have he1 : Even (l - 1) := by obtain ⟨m, rfl⟩ := ho; exact ⟨m, by omega⟩
    have hgt := absRootsSum_dendrimerPoly_succ_gt_of_odd l hk ho
    have hlt := absRootsSum_dendrimerPoly_succ_lt_of_odd l hk ho
    have hbot := absRootsSum_dendrimerPoly_of_even l hk2 (by omega : l - 1 ≤ l) he1
    rw [dendrimerEnergyCoeff_of_even he1, dendrimerSeqA_def, hcast]
    rw [hcast, show 2 * ((l : ℝ) - 1) + 2 = 2 * (l : ℝ) by ring] at hbot
    rw [show 2 * ((l : ℝ) - 1) + 6 = 2 * (l : ℝ) + 4 by ring,
      show 2 * ((l : ℝ) - 1) + 2 = 2 * (l : ℝ) by ring]
    exact ⟨by linarith, by linarith⟩

/-- Upper energy bound for any finite dendrimer `(G, hG, o)` of height `1 ≤ l` and internal degree
`3 ≤ k`. -/
theorem energy_of_isDendrimer_lt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {o : V} {l k : ℕ}
    (hl : 1 ≤ l) (hk : 3 ≤ k) (hden : IsDendrimer hG o l k) :
    G.energy <
      (∑ j ∈ Finset.range l,
          dendrimerEnergyCoeff j * ((k : ℝ) - 1) ^ (((l : ℝ) - 1 / 2) - (j : ℝ))) +
        2 * ((k : ℝ) - 1) ^ ((1 : ℝ) / 2) := by
  have hl_eq : l = (l - 1) + 1 := by omega
  have hexp : ((l : ℝ) - 1 / 2) - ((l - 1 : ℕ) : ℝ) = (1 : ℝ) / 2 := by
    rw [Nat.cast_sub hl, Nat.cast_one]
    ring
  rw [energy_of_isDendrimer_eq_partial_sum_add hG hl (by omega) hden]
  conv_rhs => rw [hl_eq, Finset.sum_range_succ, ← hl_eq, hexp]
  linarith [(absRootsSum_dendrimerPoly_top_sub_bounds hl hk).2]

/-- Upper energy bound for the canonical dendrimer `dendrimer l k _` when `1 ≤ l` and `3 ≤ k`. -/
theorem energy_dendrimer_lt {l k : ℕ} (hl : 1 ≤ l) (hk : 3 ≤ k) :
    (dendrimer l k (by omega)).energy <
      (∑ j ∈ Finset.range l,
          dendrimerEnergyCoeff j * ((k : ℝ) - 1) ^ (((l : ℝ) - 1 / 2) - (j : ℝ))) +
        2 * ((k : ℝ) - 1) ^ ((1 : ℝ) / 2) :=
  energy_of_isDendrimer_lt (dendrimer_isTree l k (by omega)) hl hk
    (isDendrimer_dendrimer l k (by omega))

/-- Lower energy bound for any finite dendrimer `(G, hG, o)` of height `1 ≤ l` and internal degree
`3 ≤ k`. -/
theorem energy_of_isDendrimer_gt {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {o : V} {l k : ℕ}
    (hl : 1 ≤ l) (hk : 3 ≤ k) (hden : IsDendrimer hG o l k) :
    (∑ j ∈ Finset.range l,
        dendrimerEnergyCoeff j * ((k : ℝ) - 1) ^ (((l : ℝ) - 1 / 2) - (j : ℝ))) -
      2.4 * ((k : ℝ) - 1) ^ ((1 : ℝ) / 2) < G.energy := by
  have hl_eq : l = (l - 1) + 1 := by omega
  have hexp : ((l : ℝ) - 1 / 2) - ((l - 1 : ℕ) : ℝ) = (1 : ℝ) / 2 := by
    rw [Nat.cast_sub hl, Nat.cast_one]
    ring
  rw [energy_of_isDendrimer_eq_partial_sum_add hG hl (by omega) hden]
  conv_lhs => rw [hl_eq, Finset.sum_range_succ, ← hl_eq, hexp]
  linarith [(absRootsSum_dendrimerPoly_top_sub_bounds hl hk).1]

/-- Lower energy bound for the canonical dendrimer `dendrimer l k _` when `1 ≤ l` and `3 ≤ k`. -/
theorem energy_dendrimer_gt {l k : ℕ} (hl : 1 ≤ l) (hk : 3 ≤ k) :
    (∑ j ∈ Finset.range l,
        dendrimerEnergyCoeff j * ((k : ℝ) - 1) ^ (((l : ℝ) - 1 / 2) - (j : ℝ))) -
      2.4 * ((k : ℝ) - 1) ^ ((1 : ℝ) / 2) < (dendrimer l k (by omega)).energy :=
  energy_of_isDendrimer_gt (dendrimer_isTree l k (by omega)) hl hk
    (isDendrimer_dendrimer l k (by omega))

end GeneralEnergyBounds

/-! ### 4. Concrete Energy and Approximation Witnesses -/

section EnergyWitnesses

/-- Concrete exact root-absolute-value sum witness for `W_{2, 2}(X, 3) = X ^ 2 - 2`:
`absRootsSum (dendrimerPoly ℝ 2 3 2) = 2 * √2`. -/
theorem absRootsSum_dendrimerPoly_two_three_two :
    absRootsSum (dendrimerPoly ℝ 2 3 2) = 2 * √2 := by
  rw [absRootsSum_dendrimerPoly_of_even 2 (by omega) (by omega) even_two]
  norm_num [Real.sin_pi_div_six]

/-- Concrete Geronimus root-absolute-value sum witness for `W_{2, 3}(X, 3)`: both the strict lower
and strict upper bounds of `absRootsSum_dendrimerPoly_succ_gt_of_even` and `_lt_of_even` hold
jointly at `(l, k) = (2, 3)`. -/
theorem absRootsSum_dendrimerPoly_two_three_three_bounds :
    2 * √2 * (Real.cot (Real.pi / 8) - 2.2) < absRootsSum (dendrimerPoly ℝ 2 3 3) ∧
      absRootsSum (dendrimerPoly ℝ 2 3 3) < 2 * √2 * Real.cot (Real.pi / 8) := by
  have hgt := absRootsSum_dendrimerPoly_succ_gt_of_even 2 (k := 3) (by omega) even_two
  have hlt := absRootsSum_dendrimerPoly_succ_lt_of_even 2 (k := 3) (by omega) even_two
  have h3 : ((3 : ℕ) : ℝ) - 1 = 2 := by norm_num
  have h8 : 2 * ((2 : ℕ) : ℝ) + 4 = 8 := by norm_num
  rw [h3, h8] at hgt hlt
  exact ⟨hgt, hlt⟩

private lemma cot_pi_div_eight : Real.cot (Real.pi / 8) = √2 + 1 := by
  have hsin_pos : 0 < Real.sin (Real.pi / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos (Real.pi / 8) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcot_pos : 0 < Real.cot (Real.pi / 8) := by
    rw [Real.cot_eq_cos_div_sin]
    exact div_pos hcos_pos hsin_pos
  have hcos_eq_sin : Real.cos (Real.pi / 4) = Real.sin (Real.pi / 4) := by
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hdouble : Real.cos (Real.pi / 8) ^ 2 - Real.sin (Real.pi / 8) ^ 2 =
      2 * Real.sin (Real.pi / 8) * Real.cos (Real.pi / 8) := by
    have hc := Real.cos_two_mul (Real.pi / 8)
    have hs := Real.sin_two_mul (Real.pi / 8)
    have htrig := Real.sin_sq_add_cos_sq (Real.pi / 8)
    rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring] at hc hs
    linarith
  have hquad : (Real.cot (Real.pi / 8) - 1) ^ 2 = 2 := by
    rw [Real.cot_eq_cos_div_sin]
    have hsin_ne : Real.sin (Real.pi / 8) ≠ 0 := hsin_pos.ne'
    field_simp
    linear_combination hdouble
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1lt : 1 < √2 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  nlinarith

/-- Concrete exact energy witness for `dendrimer 1 2` (`P_3`):
`(dendrimer 1 2 _).energy = 2 * √2`. -/
theorem energy_dendrimer_one_two : (dendrimer 1 2 (by omega)).energy = 2 * √2 := by
  rw [energy_dendrimer_two 1]
  have harg : Real.pi / (4 * ((1 : ℕ) : ℝ) + 4) = Real.pi / 8 := by norm_num
  rw [harg, cot_pi_div_eight]
  ring

/-- Concrete exact energy witness for `dendrimer 1 3` (`K_{1, 3}`):
`(dendrimer 1 3 _).energy = 2 * √3`. -/
theorem energy_dendrimer_one_three : (dendrimer 1 3 (by omega)).energy = 2 * √3 := by
  rw [energy_dendrimer_height_one (by omega)]
  norm_num

/-- Concrete exact energy witness for `dendrimer 2 3`:
`(dendrimer 2 3 _).energy = 2 * (2 : ℝ) ^ (3 / 2 : ℝ) + 2 * √5`. -/
theorem energy_dendrimer_two_three :
    (dendrimer 2 3 (by omega)).energy = 2 * (2 : ℝ) ^ ((3 : ℝ) / 2) + 2 * √5 := by
  rw [energy_dendrimer_height_two (by omega)]
  norm_num

/-- Joint strict-inequality witness verifying both `energy_dendrimer_gt` and `energy_dendrimer_lt`
simultaneously on `(l, k) = (2, 3)`. -/
theorem energy_dendrimer_two_three_bounds :
    4 + 1.6 * √2 < (dendrimer 2 3 (by omega)).energy ∧
      (dendrimer 2 3 (by omega)).energy < 4 + 6 * √2 := by
  have hgt := energy_dendrimer_gt (l := 2) (k := 3) (by omega) (by omega)
  have hlt := energy_dendrimer_lt (l := 2) (k := 3) (by omega) (by omega)
  have hrpow1 : ((3 : ℝ) - 1) ^ ((1 : ℝ) / 2) = √2 := by
    norm_num [← Real.sqrt_eq_rpow]
  have hrpow3 : ((3 : ℝ) - 1) ^ ((3 : ℝ) / 2) = 2 * √2 := by
    calc ((3 : ℝ) - 1) ^ ((3 : ℝ) / 2)
        = (2 : ℝ) ^ ((1 : ℝ) + 1 / 2) := by norm_num
      _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_add (by norm_num) _ _
      _ = 2 * √2 := by rw [Real.rpow_one, Real.sqrt_eq_rpow]
  have hsum :
      (∑ j ∈ Finset.range 2,
          dendrimerEnergyCoeff j * ((3 : ℝ) - 1) ^ (((2 : ℝ) - 1 / 2) - (j : ℝ))) =
        4 + 4 * √2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, dendrimerEnergyCoeff_zero,
      dendrimerEnergyCoeff_one]
    have h0 : ((2 : ℝ) - 1 / 2) - ((0 : ℕ) : ℝ) = (3 : ℝ) / 2 := by norm_num
    have h1 : ((2 : ℝ) - 1 / 2) - ((1 : ℕ) : ℝ) = (1 : ℝ) / 2 := by norm_num
    rw [h0, h1, hrpow3, hrpow1]
    have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
  have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [h3, h2, hsum, hrpow1] at hgt hlt
  exact ⟨by linarith, by linarith⟩

end EnergyWitnesses

end Papers.arxiv_2210_08337
