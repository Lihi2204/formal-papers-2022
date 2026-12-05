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

public import Papers.arxiv_2210_08337.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Topology.Algebra.Polynomial

/-!
# Eigenvalues and Spectral Approximation of Dendrimers

Formalizes Section 4 (`\section{Eigenvalues of dendrimers}`) of Damnjanović–Filipovski–Stevanović
(`arXiv:2210.08337 (v1)`): the spectral characterizations of finite dendrimers `d(l, k)` for
`k ≥ 3` and `k = 2`, the explicit Dickson trigonometric roots of sub-level recurrence polynomials
`W_{l, j}` (`j ≤ l`), the trigonometric eigenvalue descriptions, and the standard Lean axioms
interlacing, symmetry, root-set, and root-absolute-value sum theory for the Geronimus factor
`W_{l, l + 1} = G_{l + 1}`. All declarations live inside `namespace Papers.arxiv_2210_08337`.

## Main declarations

- **Dendrimer spectrum**:
  `Papers.arxiv_2210_08337.range_adjEigenvalues_of_isDendrimer`,
  `Papers.arxiv_2210_08337.range_adjEigenvalues_dendrimer`,
  `Papers.arxiv_2210_08337.range_adjEigenvalues_of_isDendrimer_two`,
  `Papers.arxiv_2210_08337.range_adjEigenvalues_dendrimer_two`.
- **Dickson and sub-level dendrimer roots**:
  `Papers.arxiv_2210_08337.roots_dickson_two_real`,
  `Papers.arxiv_2210_08337.nodup_roots_dickson_two_real`,
  `Papers.arxiv_2210_08337.roots_dendrimerPoly_of_le`,
  `Papers.arxiv_2210_08337.nodup_roots_dendrimerPoly_of_le`,
  `Papers.arxiv_2210_08337.eval_dendrimerPoly_eq_zero_iff_of_le`,
  `Papers.arxiv_2210_08337.iUnion_rootSet_dendrimerPoly_of_le`.
- **Trigonometric dendrimer spectra**:
  `Papers.arxiv_2210_08337.range_adjEigenvalues_of_isDendrimer_trig`,
  `Papers.arxiv_2210_08337.range_adjEigenvalues_dendrimer_trig`,
  `Papers.arxiv_2210_08337.range_adjEigenvalues_of_isDendrimer_two_trig`,
  `Papers.arxiv_2210_08337.range_adjEigenvalues_dendrimer_two_trig`.
- **Geronimus trigonometric identity, interlacing roots, and root-sum**:
  `Papers.arxiv_2210_08337.eval_geronimusPoly_two_mul_sqrt_mul_cos_mul_sin`,
  `Papers.arxiv_2210_08337.exists_root_geronimusPoly_Ioo`,
  `Papers.arxiv_2210_08337.geronimusRoot`,
  `Papers.arxiv_2210_08337.geronimusRoot_gt_cos`,
  `Papers.arxiv_2210_08337.geronimusRoot_lt_cos`,
  `Papers.arxiv_2210_08337.eval_geronimusPoly_geronimusRoot`,
  `Papers.arxiv_2210_08337.eval_dendrimerPoly_succ_geronimusRoot`,
  `Papers.arxiv_2210_08337.geronimusRoot_eq_of_eval_eq_zero`,
  `Papers.arxiv_2210_08337.strictAnti_geronimusRoot`,
  `Papers.arxiv_2210_08337.roots_geronimusPoly_succ`,
  `Papers.arxiv_2210_08337.nodup_roots_geronimusPoly_succ`,
  `Papers.arxiv_2210_08337.roots_dendrimerPoly_succ`,
  `Papers.arxiv_2210_08337.nodup_roots_dendrimerPoly_succ`,
  `Papers.arxiv_2210_08337.geronimusRoot_rev`,
  `Papers.arxiv_2210_08337.geronimusRoot_pos`,
  `Papers.arxiv_2210_08337.geronimusRoot_neg`,
  `Papers.arxiv_2210_08337.geronimusRoot_mid_eq_zero`,
  `Papers.arxiv_2210_08337.rootSet_dendrimerPoly_succ_of_even`,
  `Papers.arxiv_2210_08337.rootSet_dendrimerPoly_succ_of_odd`,
  `Papers.arxiv_2210_08337.sum_abs_geronimusRoot`,
  `Papers.arxiv_2210_08337.sum_map_abs_roots_dendrimerPoly_succ`,
  `Papers.arxiv_2210_08337.absRootsSum_dendrimerPoly_succ`,
  `Papers.arxiv_2210_08337.absRootsSum_dendrimerPoly_succ_le_sqrt_mul_sum_cos`,
  `Papers.arxiv_2210_08337.sqrt_mul_sum_cos_le_absRootsSum_dendrimerPoly_succ`.
- **Concrete spectral and Geronimus root witnesses**:
  `Papers.arxiv_2210_08337.geronimusRoot_one_three_zero`,
  `Papers.arxiv_2210_08337.geronimusRoot_one_three_one`,
  `Papers.arxiv_2210_08337.geronimusRoot_one_three_bounds`,
  `Papers.arxiv_2210_08337.geronimusRoot_two_three_one`,
  `Papers.arxiv_2210_08337.range_adjEigenvalues_dendrimer_one_three`,
  `Papers.arxiv_2210_08337.range_adjEigenvalues_dendrimer_one_two`.

## Source correspondence

Corresponds to Section 4 of `main.tex`:
- `\label{dendrimer-spectrum}`: `Papers.arxiv_2210_08337.range_adjEigenvalues_dendrimer`,
  `Papers.arxiv_2210_08337.range_adjEigenvalues_of_isDendrimer`,
  `Papers.arxiv_2210_08337.range_adjEigenvalues_dendrimer_two`,
  `Papers.arxiv_2210_08337.range_adjEigenvalues_of_isDendrimer_two`.
- `\label{some_sets}`: `Papers.arxiv_2210_08337.roots_dickson_two_real`,
  `Papers.arxiv_2210_08337.nodup_roots_dickson_two_real`,
  `Papers.arxiv_2210_08337.roots_dendrimerPoly_of_le`,
  `Papers.arxiv_2210_08337.eval_dendrimerPoly_eq_zero_iff_of_le`,
  `Papers.arxiv_2210_08337.iUnion_rootSet_dendrimerPoly_of_le`.
- `\label{spectra}`: `Papers.arxiv_2210_08337.range_adjEigenvalues_dendrimer_trig`,
  `Papers.arxiv_2210_08337.range_adjEigenvalues_of_isDendrimer_trig`,
  `Papers.arxiv_2210_08337.range_adjEigenvalues_dendrimer_two_trig`,
  `Papers.arxiv_2210_08337.range_adjEigenvalues_of_isDendrimer_two_trig`.
- `\label{geronimus_approx}`:
  `Papers.arxiv_2210_08337.eval_geronimusPoly_two_mul_sqrt_mul_cos_mul_sin`,
  `Papers.arxiv_2210_08337.geronimusRoot*`,
  `Papers.arxiv_2210_08337.strictAnti_geronimusRoot`,
  `Papers.arxiv_2210_08337.roots_geronimusPoly_succ`,
  `Papers.arxiv_2210_08337.roots_dendrimerPoly_succ`,
  `Papers.arxiv_2210_08337.rootSet_dendrimerPoly_succ_of_even`,
  `Papers.arxiv_2210_08337.rootSet_dendrimerPoly_succ_of_odd`,
  `Papers.arxiv_2210_08337.sum_abs_geronimusRoot`,
  `Papers.arxiv_2210_08337.sum_map_abs_roots_dendrimerPoly_succ`,
  `Papers.arxiv_2210_08337.absRootsSum_dendrimerPoly_succ*`,
  `Papers.arxiv_2210_08337.sqrt_mul_sum_cos_le_absRootsSum_dendrimerPoly_succ`.

## Formalization Notes

- In `main.tex` (line 351, `Theorem \ref{dendrimer-spectrum}`),
  the `k = 2` spectrum formula prints `W_{l, l+1}(x, k)` and `W_{l, l}(x, k)` with a stray
  parameter `k`; the actual parameter is `2`, formalized in
  `Papers.arxiv_2210_08337.range_adjEigenvalues_dendrimer_two` and
  `Papers.arxiv_2210_08337.range_adjEigenvalues_of_isDendrimer_two`.
-/

public section

namespace Papers.arxiv_2210_08337

open SimpleGraph Polynomial
open scoped Polynomial

/-! ### 1. Eigenvalue Characterization of Dendrimers -/

section DendrimerSpectrum

/-- For any finite dendrimer `(G, hG, o)` of height `1 ≤ l` and internal degree `3 ≤ k`,
the set of distinct real adjacency eigenvalues of `G` is the union of the real root sets of
`dendrimerPoly ℝ l k j` for `1 ≤ j ≤ l + 1`. -/
theorem range_adjEigenvalues_of_isDendrimer {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {o : V} {l k : ℕ}
    (hl : 1 ≤ l) (hk : 3 ≤ k) (hden : IsDendrimer hG o l k) :
    Set.range G.adjEigenvalues =
      ⋃ j ∈ Finset.Icc 1 (l + 1), {x : ℝ | (dendrimerPoly ℝ l k j).eval x = 0} := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
  have hbal := (isDendrimer_iff_isBalancedTree hG o (m + 1) (by omega)).mp hden
  rw [range_adjEigenvalues_of_isBalancedTree hG hbal,
    balancedTreeActiveLevels_dendrimerBranching (m + 1) hk]
  refine Set.iUnion₂_congr fun j _ ↦ ?_
  rw [balancedTreePoly_dendrimerBranching]

/-- For `1 ≤ l` and `3 ≤ k`, the distinct real adjacency eigenvalues of the canonical dendrimer
`dendrimer l k _` form the union of the real root sets of `dendrimerPoly ℝ l k j` for
`1 ≤ j ≤ l + 1`. -/
theorem range_adjEigenvalues_dendrimer (l : ℕ) {k : ℕ} (hl : 1 ≤ l) (hk : 3 ≤ k) :
    Set.range (dendrimer l k (by omega)).adjEigenvalues =
      ⋃ j ∈ Finset.Icc 1 (l + 1), {x : ℝ | (dendrimerPoly ℝ l k j).eval x = 0} :=
  range_adjEigenvalues_of_isDendrimer (dendrimer_isTree l k (by omega)) hl hk
    (isDendrimer_dendrimer l k (by omega))

/-- For any finite dendrimer `(G, hG, o)` of height `1 ≤ l` and internal degree `k = 2`, the set
of distinct real adjacency eigenvalues of `G` consists of the real roots of
`dendrimerPoly ℝ l 2 (l + 1)` and `dendrimerPoly ℝ l 2 l`. -/
theorem range_adjEigenvalues_of_isDendrimer_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {o : V} {l : ℕ}
    (hl : 1 ≤ l) (hden : IsDendrimer hG o l 2) :
    Set.range G.adjEigenvalues =
      {x : ℝ | (dendrimerPoly ℝ l 2 (l + 1)).eval x = 0 ∨
        (dendrimerPoly ℝ l 2 l).eval x = 0} := by
  have hbal := (isDendrimer_iff_isBalancedTree hG o l (by omega)).mp hden
  rw [range_adjEigenvalues_of_isBalancedTree hG hbal,
    balancedTreeActiveLevels_dendrimerBranching_two hl]
  ext x
  simp [balancedTreePoly_dendrimerBranching, or_comm]

/-- For `1 ≤ l`, the distinct real adjacency eigenvalues of the canonical degree-`2` dendrimer
`dendrimer l 2 _` are the real roots of `dendrimerPoly ℝ l 2 (l + 1)` and
`dendrimerPoly ℝ l 2 l`. -/
theorem range_adjEigenvalues_dendrimer_two (l : ℕ) (hl : 1 ≤ l) :
    Set.range (dendrimer l 2 (by omega)).adjEigenvalues =
      {x : ℝ | (dendrimerPoly ℝ l 2 (l + 1)).eval x = 0 ∨
        (dendrimerPoly ℝ l 2 l).eval x = 0} :=
  range_adjEigenvalues_of_isDendrimer_two (dendrimer_isTree l 2 (by omega)) hl
    (isDendrimer_dendrimer l 2 (by omega))

end DendrimerSpectrum

/-! ### 2. Dickson Roots and Sub-Level Dendrimer Roots -/

section DicksonRoots

private lemma monic_and_natDegree_dickson_two (R : Type*) [CommRing R] (a : R) (j : ℕ) :
    (dickson 2 a j).Monic ∧ (∀ [Nontrivial R], (dickson 2 a j).natDegree = j) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    match j with
    | 0 => rw [show dickson 2 a 0 = 1 by rw [dickson_zero]; norm_num]
           exact ⟨monic_one, fun {_} ↦ natDegree_one⟩
    | 1 => rw [dickson_one]; exact ⟨monic_X, fun {_} ↦ natDegree_X⟩
    | m + 2 =>
      obtain ⟨h1m, h1d⟩ := ih (m + 1) (by omega)
      obtain ⟨_, h0d⟩ := ih m (by omega)
      rw [dickson_add_two]
      have hdeg [Nontrivial R] :
          (C a * dickson 2 a m).natDegree < (X * dickson 2 a (m + 1)).natDegree := by
        rw [natDegree_X_mul h1m.ne_zero, h1d]
        exact ((natDegree_C_mul_le a _).trans h0d.le).trans_lt (by omega)
      constructor
      · rcases subsingleton_or_nontrivial R with _ | hnt
        · exact monic_of_subsingleton _
        · exact (monic_X.mul h1m).sub_of_left (degree_lt_degree (@hdeg hnt))
      · intro _
        rw [natDegree_sub_eq_left_of_natDegree_lt hdeg, natDegree_X_mul h1m.ne_zero, h1d]

private lemma strictAntiOn_two_mul_sqrt_mul_cos {a : ℝ} (ha : 0 < a) (j : ℕ) :
    StrictAntiOn
      (fun h : ℕ ↦ 2 * √a * Real.cos ((h : ℝ) * Real.pi / ((j : ℝ) + 1)))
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
  have hsqrt_pos : 0 < 2 * √a := by positivity
  exact mul_lt_mul_of_pos_left hcos hsqrt_pos

/-- For `0 < a` and `j : ℕ`, the real roots of the Dickson polynomial of the second kind
`Polynomial.dickson 2 a j` are the `j` distinct simple values
`2 * √a * Real.cos (h * π / (j + 1))` for `1 ≤ h ≤ j`. -/
theorem roots_dickson_two_real {a : ℝ} (ha : 0 < a) (j : ℕ) :
    (dickson 2 a j).roots =
      ((Finset.Icc 1 j).image
        fun h : ℕ ↦ 2 * √a * Real.cos ((h : ℝ) * Real.pi / ((j : ℝ) + 1))).val := by
  let S : Finset ℝ :=
    (Finset.Icc 1 j).image fun h : ℕ ↦ 2 * √a * Real.cos ((h : ℝ) * Real.pi / ((j : ℝ) + 1))
  have hinj : Set.InjOn
      (fun h : ℕ ↦ 2 * √a * Real.cos ((h : ℝ) * Real.pi / ((j : ℝ) + 1))) (Finset.Icc 1 j) :=
    (strictAntiOn_two_mul_sqrt_mul_cos ha j).injOn
  obtain ⟨hm, hd⟩ := monic_and_natDegree_dickson_two ℝ a j
  refine roots_eq_of_degree_eq_card (fun x hx ↦ ?_) ?_
  · obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hx
    have hh' := Finset.mem_Icc.mp hh
    have hj_pos : 0 < j := by omega
    have hU : (Chebyshev.U ℝ (j : ℤ)).eval
        (Real.cos ((h : ℝ) * Real.pi / ((j : ℝ) + 1))) = 0 := by
      refine isRoot_of_mem_roots ?_
      rw [Chebyshev.roots_U_real j, Finset.mem_val, Finset.mem_image]
      refine ⟨h - 1, Finset.mem_range.mpr (by omega), ?_⟩
      congr 2
      have hcast : ((h - 1 : ℕ) : ℝ) + 1 = (h : ℝ) := by exact_mod_cast Nat.sub_add_cancel hh'.1
      rw [hcast]
    have hS : (Chebyshev.S ℝ (j : ℤ)).eval
        (2 * Real.cos ((h : ℝ) * Real.pi / ((j : ℝ) + 1))) = 0 := by
      calc (Chebyshev.S ℝ (j : ℤ)).eval (2 * Real.cos ((h : ℝ) * Real.pi / ((j : ℝ) + 1)))
          = ((Chebyshev.S ℝ (j : ℤ)).comp (2 * X)).eval
              (Real.cos ((h : ℝ) * Real.pi / ((j : ℝ) + 1))) := by simp [eval_comp]
        _ = (Chebyshev.U ℝ (j : ℤ)).eval (Real.cos ((h : ℝ) * Real.pi / ((j : ℝ) + 1))) := by
              rw [Chebyshev.S_comp_two_mul_X]
        _ = 0 := hU
    calc (dickson 2 a j).eval (2 * √a * Real.cos ((h : ℝ) * Real.pi / ((j : ℝ) + 1)))
        = (dickson 2 (√a ^ 2) j).eval
            (√a * (2 * Real.cos ((h : ℝ) * Real.pi / ((j : ℝ) + 1)))) := by
            rw [Real.sq_sqrt ha.le]
            congr 1; ring
      _ = √a ^ j * (Chebyshev.S ℝ (j : ℤ)).eval
            (2 * Real.cos ((h : ℝ) * Real.pi / ((j : ℝ) + 1))) := dickson_two_sq_eval_mul _ _ _
      _ = 0 := by rw [hS, mul_zero]
  · change S.card = (dickson 2 a j).degree
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc, Nat.add_sub_cancel,
      degree_eq_natDegree hm.ne_zero, hd]

/-- For `0 < a` and `j : ℕ`, all real roots of `Polynomial.dickson 2 a j` are simple. -/
theorem nodup_roots_dickson_two_real {a : ℝ} (ha : 0 < a) (j : ℕ) :
    (dickson 2 a j).roots.Nodup := by
  rw [roots_dickson_two_real ha j]; exact Finset.nodup _

/-- For `2 ≤ k` and `j ≤ l`, the real roots of `dendrimerPoly ℝ l k j` are the `j` distinct
simple values `2 * √(k - 1) * Real.cos (h * π / (j + 1))` for `1 ≤ h ≤ j`. -/
theorem roots_dendrimerPoly_of_le (l : ℕ) {k j : ℕ} (hk : 2 ≤ k) (hjl : j ≤ l) :
    (dendrimerPoly ℝ l k j).roots =
      ((Finset.Icc 1 j).image
        fun h : ℕ ↦ 2 * √((k : ℝ) - 1) * Real.cos ((h : ℝ) * Real.pi / ((j : ℝ) + 1))).val := by
  have ha : (0 : ℝ) < (k : ℝ) - 1 := by
    have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  rw [dendrimerPoly_eq_dickson ℝ k hjl]
  exact roots_dickson_two_real ha j

/-- For `2 ≤ k` and `j ≤ l`, all real roots of `dendrimerPoly ℝ l k j` are simple. -/
theorem nodup_roots_dendrimerPoly_of_le (l : ℕ) {k j : ℕ} (hk : 2 ≤ k) (hjl : j ≤ l) :
    (dendrimerPoly ℝ l k j).roots.Nodup := by
  rw [roots_dendrimerPoly_of_le l hk hjl]; exact Finset.nodup _

/-- For `2 ≤ k` and `j ≤ l`, a real number `x` is a root of `dendrimerPoly ℝ l k j` if and only
if `x = 2 * √(k - 1) * Real.cos (h * π / (j + 1))` for some `1 ≤ h ≤ j`. -/
theorem eval_dendrimerPoly_eq_zero_iff_of_le (l : ℕ) {k j : ℕ} (hk : 2 ≤ k) (hjl : j ≤ l)
    (x : ℝ) :
    (dendrimerPoly ℝ l k j).eval x = 0 ↔
      ∃ h ∈ Finset.Icc 1 j,
        x = 2 * √((k : ℝ) - 1) * Real.cos ((h : ℝ) * Real.pi / ((j : ℝ) + 1)) := by
  have hne : dendrimerPoly ℝ l k j ≠ 0 := dendrimerPoly_ne_zero ℝ k (by omega)
  rw [← IsRoot.def, ← mem_roots hne, roots_dendrimerPoly_of_le l hk hjl,
    Finset.mem_val, Finset.mem_image]
  simp only [eq_comm]

/-- For `2 ≤ k`, the union of the real root sets of `dendrimerPoly ℝ l k j` for `1 ≤ j ≤ l`
equals `{2 * √(k - 1) * Real.cos (h / (j + 1) * π) | 1 ≤ h ≤ j ≤ l}`. -/
theorem iUnion_rootSet_dendrimerPoly_of_le (l : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    (⋃ j ∈ Finset.Icc 1 l, {x : ℝ | (dendrimerPoly ℝ l k j).eval x = 0}) =
      {x : ℝ | ∃ h j : ℕ, 1 ≤ h ∧ h ≤ j ∧ j ≤ l ∧
        x = 2 * √((k : ℝ) - 1) * Real.cos ((h : ℝ) / ((j : ℝ) + 1) * Real.pi)} := by
  ext x
  simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨j, ⟨_, hjl⟩, hx⟩
    obtain ⟨h, hh, rfl⟩ := (eval_dendrimerPoly_eq_zero_iff_of_le l hk hjl x).mp hx
    rw [Finset.mem_Icc] at hh
    exact ⟨h, j, hh.1, hh.2, hjl, by rw [mul_div_right_comm]⟩
  · rintro ⟨h, j, hh1, hhj, hjl, rfl⟩
    refine ⟨j, ⟨by omega, hjl⟩, (eval_dendrimerPoly_eq_zero_iff_of_le l hk hjl _).mpr ?_⟩
    exact ⟨h, Finset.mem_Icc.mpr ⟨hh1, hhj⟩, by rw [mul_div_right_comm]⟩

end DicksonRoots

/-! ### 3. Explicit Trigonometric Spectra of Dendrimers -/

section DendrimerTrigSpectrum

/-- Trigonometric spectrum of any finite dendrimer `(G, hG, o)` of height `1 ≤ l` and internal
degree `3 ≤ k`: the distinct real eigenvalues of `G` are the sub-level Dickson roots
`2 * √(k - 1) * Real.cos (h / (j + 1) * π)` for `1 ≤ h ≤ j ≤ l` together with the real roots of
`dendrimerPoly ℝ l k (l + 1)`. -/
theorem range_adjEigenvalues_of_isDendrimer_trig {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {o : V} {l k : ℕ}
    (hl : 1 ≤ l) (hk : 3 ≤ k) (hden : IsDendrimer hG o l k) :
    Set.range G.adjEigenvalues =
      {x : ℝ | ∃ h j : ℕ, 1 ≤ h ∧ h ≤ j ∧ j ≤ l ∧
        x = 2 * √((k : ℝ) - 1) * Real.cos ((h : ℝ) / ((j : ℝ) + 1) * Real.pi)} ∪
        {x : ℝ | (dendrimerPoly ℝ l k (l + 1)).eval x = 0} := by
  rw [range_adjEigenvalues_of_isDendrimer hG hl hk hden,
    ← iUnion_rootSet_dendrimerPoly_of_le l (by omega)]
  ext x
  simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_union, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨j, ⟨hj1, hjl1⟩, hx⟩
    rcases eq_or_lt_of_le hjl1 with rfl | hlt
    · exact Or.inr hx
    · exact Or.inl ⟨j, ⟨hj1, Nat.lt_succ_iff.mp hlt⟩, hx⟩
  · rintro (⟨j, ⟨hj1, hjl⟩, hx⟩ | hx)
    · exact ⟨j, ⟨hj1, Nat.le_succ_of_le hjl⟩, hx⟩
    · exact ⟨l + 1, ⟨by omega, le_rfl⟩, hx⟩

/-- Trigonometric spectrum of the canonical dendrimer `dendrimer l k _` for `1 ≤ l` and
`3 ≤ k`. -/
theorem range_adjEigenvalues_dendrimer_trig (l : ℕ) {k : ℕ} (hl : 1 ≤ l) (hk : 3 ≤ k) :
    Set.range (dendrimer l k (by omega)).adjEigenvalues =
      {x : ℝ | ∃ h j : ℕ, 1 ≤ h ∧ h ≤ j ∧ j ≤ l ∧
        x = 2 * √((k : ℝ) - 1) * Real.cos ((h : ℝ) / ((j : ℝ) + 1) * Real.pi)} ∪
        {x : ℝ | (dendrimerPoly ℝ l k (l + 1)).eval x = 0} :=
  range_adjEigenvalues_of_isDendrimer_trig (dendrimer_isTree l k (by omega)) hl hk
    (isDendrimer_dendrimer l k (by omega))

/-- Explicit trigonometric spectrum of any finite degree-`2` dendrimer `(G, hG, o)` of height
`1 ≤ l`: the distinct real eigenvalues of `G` are `2 * Real.cos (h / (2 * l + 2) * π)` for
`1 ≤ h ≤ 2 * l + 1`. -/
theorem range_adjEigenvalues_of_isDendrimer_two_trig {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) {o : V} {l : ℕ}
    (hl : 1 ≤ l) (hden : IsDendrimer hG o l 2) :
    Set.range G.adjEigenvalues =
      {x : ℝ | ∃ h : ℕ, 1 ≤ h ∧ h ≤ 2 * l + 1 ∧
        x = 2 * Real.cos ((h : ℝ) / (2 * (l : ℝ) + 2) * Real.pi)} := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
  obtain ⟨e⟩ := nonempty_iso_dendrimer_of_isDendrimer (by omega) hden
  let eP : G ≃g pathGraph (2 * (m + 1) + 1) := e.trans (dendrimerIsoPathGraph (m + 1))
  rw [eP.adjEigenvalues_eq, (finCongr (Fintype.card_congr eP.toEquiv)).surjective.range_comp]
  ext x
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨j, rfl⟩
    let i : Fin (2 * (m + 1) + 1) := Fin.cast (Fintype.card_fin (2 * (m + 1) + 1)) j
    have hj : j = Fin.cast (Fintype.card_fin (2 * (m + 1) + 1)).symm i := Fin.ext rfl
    rw [hj, adjEigenvalues_pathGraph_eq_pathAdjEigenvalue, pathAdjEigenvalue_apply]
    refine ⟨i.val + 1, by omega, by omega, ?_⟩
    push_cast; ring_nf
  · rintro ⟨h, hh1, hh2, rfl⟩
    let i : Fin (2 * (m + 1) + 1) := ⟨h - 1, by omega⟩
    refine ⟨Fin.cast (Fintype.card_fin (2 * (m + 1) + 1)).symm i, ?_⟩
    rw [adjEigenvalues_pathGraph_eq_pathAdjEigenvalue, pathAdjEigenvalue_apply]
    have hcast : ((i.val : ℝ) + 1) = (h : ℝ) := by exact_mod_cast Nat.sub_add_cancel hh1
    rw [hcast]; push_cast; ring_nf

/-- Explicit trigonometric spectrum of the canonical degree-`2` dendrimer `dendrimer l 2 _` for
`1 ≤ l`. -/
theorem range_adjEigenvalues_dendrimer_two_trig (l : ℕ) (hl : 1 ≤ l) :
    Set.range (dendrimer l 2 (by omega)).adjEigenvalues =
      {x : ℝ | ∃ h : ℕ, 1 ≤ h ∧ h ≤ 2 * l + 1 ∧
        x = 2 * Real.cos ((h : ℝ) / (2 * (l : ℝ) + 2) * Real.pi)} :=
  range_adjEigenvalues_of_isDendrimer_two_trig (dendrimer_isTree l 2 (by omega)) hl
    (isDendrimer_dendrimer l 2 (by omega))

end DendrimerTrigSpectrum

/-! ### 4. Geronimus Polynomial Root Interlacing, Symmetry, and Energy Sum -/

section GeronimusApprox

/-- Trigonometric evaluation formula for `geronimusPoly`: for `1 ≤ a` and `2 ≤ n`,
`G_n(2 √(a - 1) cos θ, a) * sin θ =
  √(a - 1) ^ (n - 2) * ((a - 1) * sin ((n + 1) * θ) - sin ((n - 1) * θ))`. -/
theorem eval_geronimusPoly_two_mul_sqrt_mul_cos_mul_sin (a : ℝ) (ha : 1 ≤ a) {n : ℕ}
    (hn : 2 ≤ n) (θ : ℝ) :
    (geronimusPoly ℝ a n).eval (2 * √(a - 1) * Real.cos θ) * Real.sin θ =
      √(a - 1) ^ (n - 2) *
        ((a - 1) * Real.sin (((n : ℝ) + 1) * θ) - Real.sin (((n : ℝ) - 1) * θ)) := by
  have ha0 : 0 ≤ a - 1 := sub_nonneg.mpr ha
  have hsq : √(a - 1) ^ 2 = a - 1 := Real.sq_sqrt ha0
  have hdickson (m : ℕ) :
      (dickson 2 (a - 1) m).eval (2 * √(a - 1) * Real.cos θ) * Real.sin θ =
        √(a - 1) ^ m * Real.sin (((m : ℤ) + 1) * θ) := by
    rw [show 2 * √(a - 1) * Real.cos θ = √(a - 1) * (2 * Real.cos θ) by ring]
    calc (dickson 2 (a - 1) m).eval (√(a - 1) * (2 * Real.cos θ)) * Real.sin θ
        = (dickson 2 (√(a - 1) ^ 2) m).eval (√(a - 1) * (2 * Real.cos θ)) * Real.sin θ := by
          rw [hsq]
      _ = √(a - 1) ^ m * ((Chebyshev.S ℝ (m : ℤ)).eval (2 * Real.cos θ) * Real.sin θ) := by
          rw [dickson_two_sq_eval_mul, mul_assoc]
      _ = √(a - 1) ^ m * Real.sin (((m : ℤ) + 1) * θ) := by
          rw [Chebyshev.S_two_mul_real_cos]
  have hn_split : √(a - 1) ^ n = √(a - 1) ^ (n - 2) * (a - 1) := by
    calc √(a - 1) ^ n = √(a - 1) ^ ((n - 2) + 2) := by rw [Nat.sub_add_cancel hn]
      _ = √(a - 1) ^ (n - 2) * √(a - 1) ^ 2 := by rw [pow_add]
      _ = √(a - 1) ^ (n - 2) * (a - 1) := by rw [hsq]
  rw [geronimusPoly_eq_dickson_sub ℝ a hn, eval_sub, sub_mul,
    hdickson n, hdickson (n - 2), hn_split]
  have hc1 : (((n : ℤ) : ℝ) + 1) = (n : ℝ) + 1 := by simp
  have hc2 : ((((n - 2 : ℕ) : ℤ) : ℝ) + 1) = (n : ℝ) - 1 := by
    rw [Int.cast_natCast, Nat.cast_sub hn]; push_cast; ring
  rw [hc1, hc2]; ring

private noncomputable def geronimusAngle (l r : ℕ) : ℝ :=
  ((r : ℝ) + 1 / 2) / ((l : ℝ) + 2) * Real.pi

private noncomputable def geronimusGrid (l k r : ℕ) : ℝ :=
  2 * √((k : ℝ) - 1) * Real.cos (geronimusAngle l r)

private lemma geronimusGrid_succ (l k r : ℕ) :
    geronimusGrid l k (r + 1) =
      2 * √((k : ℝ) - 1) * Real.cos (((r : ℝ) + 3 / 2) / ((l : ℝ) + 2) * Real.pi) := by
  simp only [geronimusGrid, geronimusAngle]; push_cast; ring_nf

private lemma geronimusAngle_pos (l r : ℕ) : 0 < geronimusAngle l r := by
  unfold geronimusAngle; positivity

private lemma geronimusAngle_lt_pi {l r : ℕ} (hr : r ≤ l + 1) :
    geronimusAngle l r < Real.pi := by
  unfold geronimusAngle
  have hl_pos : (0 : ℝ) < (l : ℝ) + 2 := by positivity
  rw [div_mul_eq_mul_div, div_lt_iff₀ hl_pos]
  have hle : (r : ℝ) ≤ (l : ℝ) + 1 := by exact_mod_cast hr
  nlinarith [Real.pi_pos]

private lemma geronimusGrid_strictAnti {l k : ℕ} (hk : 3 ≤ k) :
    ∀ {r₁ r₂ : ℕ}, r₁ < r₂ → r₂ ≤ l + 1 → geronimusGrid l k r₂ < geronimusGrid l k r₁ := by
  intro r₁ r₂ hlt hr₂
  unfold geronimusGrid
  have hmem : ∀ r, r ≤ l + 1 → geronimusAngle l r ∈ Set.Icc 0 Real.pi := fun r hr ↦
    ⟨(geronimusAngle_pos l r).le, (geronimusAngle_lt_pi hr).le⟩
  have hang : geronimusAngle l r₁ < geronimusAngle l r₂ := by unfold geronimusAngle; gcongr
  have hcos : Real.cos (geronimusAngle l r₂) < Real.cos (geronimusAngle l r₁) :=
    Real.strictAntiOn_cos (hmem r₁ (by omega)) (hmem r₂ hr₂) hang
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  exact mul_lt_mul_of_pos_left hcos (by positivity)

private lemma geronimusGrid_antitone {l k : ℕ} (hk : 3 ≤ k) {r₁ r₂ : ℕ}
    (hle : r₁ ≤ r₂) (hr₂ : r₂ ≤ l + 1) : geronimusGrid l k r₂ ≤ geronimusGrid l k r₁ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact (geronimusGrid_strictAnti hk hlt hr₂).le

private lemma neg_cos_geronimusAngle {l r : ℕ} (hr : r ≤ l + 1) :
    -Real.cos (geronimusAngle l r) = Real.cos (geronimusAngle l (l + 1 - r)) := by
  rw [← Real.cos_pi_sub]
  congr 1
  unfold geronimusAngle
  rw [Nat.cast_sub hr]
  have hpos : (l : ℝ) + 2 ≠ 0 := by positivity
  push_cast; field_simp; ring

private lemma geronimusPoly_eval_geronimusGrid_sign {l k r : ℕ} (hk : 3 ≤ k) (hr : r ≤ l + 1) :
    0 < (-1 : ℝ) ^ r * (geronimusPoly ℝ (k : ℝ) (l + 1)).eval (geronimusGrid l k r) := by
  have hk' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by linarith
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [zero_add, geronimusPoly_one, eval_X]
    unfold geronimusGrid geronimusAngle
    have hsqrt : 0 < 2 * √((k : ℝ) - 1) := by positivity
    rcases show r = 0 ∨ r = 1 by omega with rfl | rfl
    · simp only [pow_zero, one_mul, Nat.cast_zero, zero_add]
      rw [show (1 / 2 : ℝ) / 2 * Real.pi = Real.pi / 4 by ring, Real.cos_pi_div_four]
      positivity
    · simp only [pow_one, neg_one_mul, Nat.cast_one, Nat.cast_zero, zero_add]
      rw [show ((1 : ℝ) + 1 / 2) / 2 * Real.pi = Real.pi - Real.pi / 4 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_four]
      nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  · have hsin_pos : 0 < Real.sin (geronimusAngle l r) :=
      Real.sin_pos_of_pos_of_lt_pi (geronimusAngle_pos l r) (geronimusAngle_lt_pi hr)
    have hpow_pos : 0 < √((k : ℝ) - 1) ^ (l + 1 - 2) := by positivity
    have hev := eval_geronimusPoly_two_mul_sqrt_mul_cos_mul_sin (k : ℝ) hk_ge1
      (by omega : 2 ≤ l + 1) (geronimusAngle l r)
    have hmul_ang : (((l + 1 : ℕ) : ℝ) + 1) * geronimusAngle l r =
        Real.pi / 2 + (r : ℝ) * Real.pi := by
      unfold geronimusAngle
      have hpos : (l : ℝ) + 2 ≠ 0 := by positivity
      push_cast; field_simp; ring
    have hsin_top : Real.sin ((((l + 1 : ℕ) : ℝ) + 1) * geronimusAngle l r) = (-1 : ℝ) ^ r := by
      rw [hmul_ang, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one]
    have hprod :
        (-1 : ℝ) ^ r * ((geronimusPoly ℝ (k : ℝ) (l + 1)).eval (geronimusGrid l k r) *
          Real.sin (geronimusAngle l r)) =
          √((k : ℝ) - 1) ^ (l + 1 - 2) * (((k : ℝ) - 1) -
            (-1 : ℝ) ^ r * Real.sin ((((l + 1 : ℕ) : ℝ) - 1) * geronimusAngle l r)) := by
      change (-1 : ℝ) ^ r * ((geronimusPoly ℝ (k : ℝ) (l + 1)).eval
        (2 * √((k : ℝ) - 1) * Real.cos (geronimusAngle l r)) *
        Real.sin (geronimusAngle l r)) = _
      rw [hev, hsin_top]
      have hsq1 : ((-1 : ℝ) ^ r) * ((-1 : ℝ) ^ r) = 1 := by
        rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
      calc (-1 : ℝ) ^ r * (√((k : ℝ) - 1) ^ (l + 1 - 2) * (((k : ℝ) - 1) * (-1 : ℝ) ^ r -
              Real.sin ((((l + 1 : ℕ) : ℝ) - 1) * geronimusAngle l r)))
          = √((k : ℝ) - 1) ^ (l + 1 - 2) * (((k : ℝ) - 1) * ((-1 : ℝ) ^ r * (-1 : ℝ) ^ r) -
              (-1 : ℝ) ^ r * Real.sin ((((l + 1 : ℕ) : ℝ) - 1) * geronimusAngle l r)) := by ring
        _ = _ := by rw [hsq1, mul_one]
    have hsin_bd :
        (-1 : ℝ) ^ r * Real.sin ((((l + 1 : ℕ) : ℝ) - 1) * geronimusAngle l r) ≤ 1 :=
      (le_abs_self _).trans <| by
        simpa [abs_mul, abs_pow] using Real.abs_sin_le_one _
    have hpos_prod :
        0 < (-1 : ℝ) ^ r * (geronimusPoly ℝ (k : ℝ) (l + 1)).eval (geronimusGrid l k r) *
          Real.sin (geronimusAngle l r) := by
      rw [mul_assoc, hprod]; exact mul_pos hpow_pos (by linarith)
    exact pos_of_mul_pos_left hpos_prod hsin_pos.le

/-- For `3 ≤ k` and each `i : Fin (l + 1)`, the Geronimus polynomial `geronimusPoly ℝ k (l + 1)`
has a real root strictly between `2 * √(k - 1) * Real.cos ((i + 3 / 2) / (l + 2) * π)` and
`2 * √(k - 1) * Real.cos ((i + 1 / 2) / (l + 2) * π)`. -/
theorem exists_root_geronimusPoly_Ioo (l k : ℕ) (hk : 3 ≤ k) (i : Fin (l + 1)) :
    ∃ y : ℝ,
      2 * √((k : ℝ) - 1) * Real.cos (((i.val : ℝ) + 3 / 2) / ((l : ℝ) + 2) * Real.pi) < y ∧
      y < 2 * √((k : ℝ) - 1) * Real.cos (((i.val : ℝ) + 1 / 2) / ((l : ℝ) + 2) * Real.pi) ∧
      (geronimusPoly ℝ (k : ℝ) (l + 1)).eval y = 0 := by
  let a := geronimusGrid l k (i.val + 1)
  let b := geronimusGrid l k i.val
  have hab : a < b := geronimusGrid_strictAnti hk (Nat.lt_succ_self i.val) i.isLt
  have ha_sign := geronimusPoly_eval_geronimusGrid_sign (l := l) hk i.isLt
  have hb_sign := geronimusPoly_eval_geronimusGrid_sign (l := l) hk (Nat.le_of_lt i.isLt)
  have hcont : ContinuousOn (geronimusPoly ℝ (k : ℝ) (l + 1)).eval (Set.Icc a b) :=
    (geronimusPoly ℝ (k : ℝ) (l + 1)).continuous.continuousOn
  have ha_eq := geronimusGrid_succ l k i.val
  have hb_eq :
      b = 2 * √((k : ℝ) - 1) * Real.cos (((i.val : ℝ) + 1 / 2) / ((l : ℝ) + 2) * Real.pi) := rfl
  rcases Nat.even_or_odd i.val with hi | hi
  · have hb_pos : 0 < (geronimusPoly ℝ (k : ℝ) (l + 1)).eval b := by
      simpa [b, hi.neg_one_pow] using hb_sign
    have ha_neg : (geronimusPoly ℝ (k : ℝ) (l + 1)).eval a < 0 := by
      have h := ha_sign
      rw [Nat.succ_eq_add_one, (hi.add_odd odd_one).neg_one_pow, neg_one_mul] at h; linarith
    obtain ⟨y, hyIcc, hy_eq⟩ := intermediate_value_Icc hab.le hcont ⟨ha_neg.le, hb_pos.le⟩
    dsimp only at hy_eq
    exact ⟨y, ha_eq ▸ lt_of_le_of_ne hyIcc.1
        (Ne.symm fun h ↦ by subst h; exact absurd hy_eq ha_neg.ne),
      hb_eq ▸ lt_of_le_of_ne hyIcc.2 (fun h ↦ by subst h; exact absurd hy_eq hb_pos.ne'), hy_eq⟩
  · have hb_neg : (geronimusPoly ℝ (k : ℝ) (l + 1)).eval b < 0 := by
      have h := hb_sign; rw [hi.neg_one_pow, neg_one_mul] at h; linarith
    have ha_pos : 0 < (geronimusPoly ℝ (k : ℝ) (l + 1)).eval a := by
      simpa [a, (hi.add_odd odd_one).neg_one_pow] using ha_sign
    obtain ⟨y, hyIcc, hy_eq⟩ := intermediate_value_Icc' hab.le hcont ⟨hb_neg.le, ha_pos.le⟩
    dsimp only at hy_eq
    exact ⟨y, ha_eq ▸ lt_of_le_of_ne hyIcc.1
        (Ne.symm fun h ↦ by subst h; exact absurd hy_eq ha_pos.ne'),
      hb_eq ▸ lt_of_le_of_ne hyIcc.2 (fun h ↦ by subst h; exact absurd hy_eq hb_neg.ne), hy_eq⟩

/-- The `(i + 1)`-st real root `α_{i + 1}` of `geronimusPoly ℝ k (l + 1)` (ordered strictly
decreasingly for `i : Fin (l + 1)` when `3 ≤ k`). -/
noncomputable def geronimusRoot (l k : ℕ) (hk : 3 ≤ k) (i : Fin (l + 1)) : ℝ :=
  Classical.choose (exists_root_geronimusPoly_Ioo l k hk i)

/-- Strict lower cosine bound for `geronimusRoot l k hk i`:
`2 * √(k - 1) * Real.cos ((i + 3 / 2) / (l + 2) * π) < geronimusRoot l k hk i`. -/
theorem geronimusRoot_gt_cos (l k : ℕ) (hk : 3 ≤ k) (i : Fin (l + 1)) :
    2 * √((k : ℝ) - 1) * Real.cos (((i.val : ℝ) + 3 / 2) / ((l : ℝ) + 2) * Real.pi) <
      geronimusRoot l k hk i :=
  (Classical.choose_spec (exists_root_geronimusPoly_Ioo l k hk i)).1

/-- Strict upper cosine bound for `geronimusRoot l k hk i`:
`geronimusRoot l k hk i < 2 * √(k - 1) * Real.cos ((i + 1 / 2) / (l + 2) * π)`. -/
theorem geronimusRoot_lt_cos (l k : ℕ) (hk : 3 ≤ k) (i : Fin (l + 1)) :
    geronimusRoot l k hk i <
      2 * √((k : ℝ) - 1) * Real.cos (((i.val : ℝ) + 1 / 2) / ((l : ℝ) + 2) * Real.pi) :=
  (Classical.choose_spec (exists_root_geronimusPoly_Ioo l k hk i)).2.1

/-- `geronimusRoot l k hk i` is a root of `geronimusPoly ℝ k (l + 1)`. -/
@[simp]
theorem eval_geronimusPoly_geronimusRoot (l k : ℕ) (hk : 3 ≤ k) (i : Fin (l + 1)) :
    (geronimusPoly ℝ (k : ℝ) (l + 1)).eval (geronimusRoot l k hk i) = 0 :=
  (Classical.choose_spec (exists_root_geronimusPoly_Ioo l k hk i)).2.2

/-- `geronimusRoot l k hk i` is a root of `dendrimerPoly ℝ l k (l + 1)`. -/
@[simp]
theorem eval_dendrimerPoly_succ_geronimusRoot (l k : ℕ) (hk : 3 ≤ k) (i : Fin (l + 1)) :
    (dendrimerPoly ℝ l k (l + 1)).eval (geronimusRoot l k hk i) = 0 := by
  rw [dendrimerPoly_succ_eq_geronimusPoly]
  exact eval_geronimusPoly_geronimusRoot l k hk i

/-- The Geronimus roots `geronimusRoot l k hk` are strictly decreasing on `Fin (l + 1)`. -/
theorem strictAnti_geronimusRoot (l k : ℕ) (hk : 3 ≤ k) :
    StrictAnti (geronimusRoot l k hk) := by
  intro i j hij
  have hlt : geronimusRoot l k hk j < geronimusGrid l k j.val :=
    geronimusRoot_lt_cos l k hk j
  have hgt : geronimusGrid l k (i.val + 1) < geronimusRoot l k hk i := by
    rw [geronimusGrid_succ]; exact geronimusRoot_gt_cos l k hk i
  have hle := geronimusGrid_antitone hk (Nat.add_one_le_iff.mpr hij) j.isLt.le
  exact hlt.trans_le (hle.trans hgt.le)

/-- For `3 ≤ k`, the multiset of real roots of `geronimusPoly ℝ k (l + 1)` consists of the
`l + 1` simple roots `geronimusRoot l k hk i` (`i : Fin (l + 1)`). -/
theorem roots_geronimusPoly_succ (l k : ℕ) (hk : 3 ≤ k) :
    (geronimusPoly ℝ (k : ℝ) (l + 1)).roots =
      (Finset.univ.image (geronimusRoot l k hk)).val := by
  refine roots_eq_of_degree_eq_card (fun x hx ↦ ?_) ?_
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact eval_geronimusPoly_geronimusRoot l k hk i
  · rw [Finset.card_image_of_injective _ (strictAnti_geronimusRoot l k hk).injective,
      Finset.card_fin, degree_eq_natDegree (geronimusPoly_ne_zero ℝ (k : ℝ) (l + 1)),
      natDegree_geronimusPoly]

/-- For `3 ≤ k`, all real roots of `geronimusPoly ℝ k (l + 1)` are simple. -/
theorem nodup_roots_geronimusPoly_succ (l k : ℕ) (hk : 3 ≤ k) :
    (geronimusPoly ℝ (k : ℝ) (l + 1)).roots.Nodup := by
  rw [roots_geronimusPoly_succ l k hk]; exact Finset.nodup _

/-- For `3 ≤ k`, the multiset of real roots of `dendrimerPoly ℝ l k (l + 1)` consists of the
`l + 1` simple roots `geronimusRoot l k hk i` (`i : Fin (l + 1)`). -/
theorem roots_dendrimerPoly_succ (l k : ℕ) (hk : 3 ≤ k) :
    (dendrimerPoly ℝ l k (l + 1)).roots =
      (Finset.univ.image (geronimusRoot l k hk)).val := by
  rw [dendrimerPoly_succ_eq_geronimusPoly]; exact roots_geronimusPoly_succ l k hk

/-- For `3 ≤ k`, all real roots of `dendrimerPoly ℝ l k (l + 1)` are simple. -/
theorem nodup_roots_dendrimerPoly_succ (l k : ℕ) (hk : 3 ≤ k) :
    (dendrimerPoly ℝ l k (l + 1)).roots.Nodup := by
  rw [roots_dendrimerPoly_succ l k hk]; exact Finset.nodup _

/-- Uniqueness of `geronimusRoot l k hk i` inside its open cosine bracket. -/
theorem geronimusRoot_eq_of_eval_eq_zero {l k : ℕ} (hk : 3 ≤ k) (i : Fin (l + 1)) {y : ℝ}
    (hy_eval : (geronimusPoly ℝ (k : ℝ) (l + 1)).eval y = 0)
    (hy_gt : 2 * √((k : ℝ) - 1) *
      Real.cos (((i.val : ℝ) + 3 / 2) / ((l : ℝ) + 2) * Real.pi) < y)
    (hy_lt : y < 2 * √((k : ℝ) - 1) *
      Real.cos (((i.val : ℝ) + 1 / 2) / ((l : ℝ) + 2) * Real.pi)) :
    y = geronimusRoot l k hk i := by
  have hmem : y ∈ (geronimusPoly ℝ (k : ℝ) (l + 1)).roots :=
    (mem_roots (geronimusPoly_ne_zero ℝ (k : ℝ) (l + 1))).mpr hy_eval
  rw [roots_geronimusPoly_succ l k hk, Finset.mem_val, Finset.mem_image] at hmem
  obtain ⟨j, _, hj⟩ := hmem
  rcases lt_trichotomy j i with hji | rfl | hij
  · have hgt_j : geronimusGrid l k (j.val + 1) < geronimusRoot l k hk j := by
      rw [geronimusGrid_succ]; exact geronimusRoot_gt_cos l k hk j
    have hgrid := geronimusGrid_antitone hk (Nat.add_one_le_iff.mpr hji) i.isLt.le
    change y < geronimusGrid l k i.val at hy_lt; linarith
  · exact hj.symm
  · have hlt_j : geronimusRoot l k hk j < geronimusGrid l k j.val := geronimusRoot_lt_cos l k hk j
    have hgt_i : geronimusGrid l k (i.val + 1) < y := by rw [geronimusGrid_succ]; exact hy_gt
    have hgrid := geronimusGrid_antitone hk (Nat.add_one_le_iff.mpr hij) j.isLt.le; linarith

/-- Symmetry of the Geronimus roots under index reversal:
`geronimusRoot l k hk i.rev = -geronimusRoot l k hk i`. -/
theorem geronimusRoot_rev (l k : ℕ) (hk : 3 ≤ k) (i : Fin (l + 1)) :
    geronimusRoot l k hk i.rev = -geronimusRoot l k hk i := by
  have hneg_eval : (geronimusPoly ℝ (k : ℝ) (l + 1)).eval (-geronimusRoot l k hk i) = 0 := by
    rcases Nat.even_or_odd (l + 1) with he | ho
    · rw [(isEven_geronimusPoly ℝ (k : ℝ) he).eval_neg, eval_geronimusPoly_geronimusRoot]
    · rw [(isOdd_geronimusPoly ℝ (k : ℝ) ho).eval_neg, eval_geronimusPoly_geronimusRoot, neg_zero]
  have hlt := neg_lt_neg (geronimusRoot_gt_cos l k hk i)
  have hgt := neg_lt_neg (geronimusRoot_lt_cos l k hk i)
  rw [← geronimusGrid_succ] at hlt
  change -geronimusGrid l k i.val < -geronimusRoot l k hk i at hgt
  have hcos1 : -geronimusGrid l k i.val = geronimusGrid l k (i.rev.val + 1) := by
    unfold geronimusGrid
    rw [← mul_neg, neg_cos_geronimusAngle (Nat.le_of_lt i.isLt), Fin.val_rev,
      show l + 1 - i.val = l + 1 - (i.val + 1) + 1 by omega]
  have hcos2 : -geronimusGrid l k (i.val + 1) = geronimusGrid l k i.rev.val := by
    unfold geronimusGrid; rw [← mul_neg, neg_cos_geronimusAngle i.isLt, Fin.val_rev]
  rw [hcos1, geronimusGrid_succ] at hgt; rw [hcos2] at hlt
  exact (geronimusRoot_eq_of_eval_eq_zero hk i.rev hneg_eval hgt hlt).symm

/-- For `i.val < (l + 1) / 2`, `geronimusRoot l k hk i` is strictly positive. -/
theorem geronimusRoot_pos (l k : ℕ) (hk : 3 ≤ k) {i : Fin (l + 1)} (hi : i.val < (l + 1) / 2) :
    0 < geronimusRoot l k hk i := by
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith [(Nat.ofNat_le_cast (α := ℝ)).mpr hk]
  have hle_real : ((i.val : ℝ) + 3 / 2) / ((l : ℝ) + 2) * Real.pi ≤ Real.pi / 2 := by
    have h1 : (i.val : ℝ) + 3 / 2 ≤ ((l : ℝ) + 2) / 2 := by
      have : 2 * (i.val : ℝ) + 3 ≤ (l : ℝ) + 2 := by
        exact_mod_cast show 2 * i.val + 3 ≤ l + 2 by omega
      linarith
    have hpos : (0 : ℝ) < (l : ℝ) + 2 := by positivity
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hpos zero_lt_two]; nlinarith [Real.pi_pos]
  have hpos_ang : 0 ≤ ((i.val : ℝ) + 3 / 2) / ((l : ℝ) + 2) * Real.pi := by positivity
  have hcos_nonneg : 0 ≤ Real.cos (((i.val : ℝ) + 3 / 2) / ((l : ℝ) + 2) * Real.pi) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle_real⟩
  exact (by positivity : 0 ≤ 2 * √((k : ℝ) - 1) *
    Real.cos (((i.val : ℝ) + 3 / 2) / ((l : ℝ) + 2) * Real.pi)).trans_lt
      (geronimusRoot_gt_cos l k hk i)

/-- For `(l + 2) / 2 ≤ i.val`, `geronimusRoot l k hk i` is strictly negative. -/
theorem geronimusRoot_neg (l k : ℕ) (hk : 3 ≤ k) {i : Fin (l + 1)} (hi : (l + 2) / 2 ≤ i.val) :
    geronimusRoot l k hk i < 0 := by
  have hpos := geronimusRoot_pos l k hk (show i.rev.val < (l + 1) / 2 by rw [Fin.val_rev]; omega)
  linarith [geronimusRoot_rev l k hk i]

/-- When `l + 1` is odd, the middle Geronimus root `geronimusRoot l k hk ⟨(l + 1) / 2, _⟩`
equals `0`. -/
theorem geronimusRoot_mid_eq_zero (l k : ℕ) (hk : 3 ≤ k) (hodd : Odd (l + 1)) :
    geronimusRoot l k hk ⟨(l + 1) / 2, by omega⟩ = 0 := by
  let m : Fin (l + 1) := ⟨(l + 1) / 2, by omega⟩
  have hm : m.rev = m := Fin.ext <| by rw [Fin.val_rev]; obtain ⟨t, ht⟩ := hodd; dsimp [m]; omega
  have hrev := geronimusRoot_rev l k hk m
  rw [hm] at hrev; linarith

/-- When `l + 1` is even and `3 ≤ k`, the real root set of `dendrimerPoly ℝ l k (l + 1)`
equals `{± α_1, …, ± α_{(l + 1) / 2}}`. -/
theorem rootSet_dendrimerPoly_succ_of_even {l k : ℕ} (hk : 3 ≤ k) (heven : Even (l + 1)) :
    (dendrimerPoly ℝ l k (l + 1)).rootSet ℝ =
      {x : ℝ | ∃ j : Fin ((l + 1) / 2),
        x = geronimusRoot l k hk ⟨j.val, by omega⟩ ∨
          x = -geronimusRoot l k hk ⟨j.val, by omega⟩} := by
  have hm := monic_dendrimerPoly ℝ k (l := l) (j := l + 1) le_rfl
  ext x
  rw [hm.mem_rootSet, aeval_def, Algebra.algebraMap_self, eval₂_id, ← IsRoot.def,
    ← mem_roots (dendrimerPoly_ne_zero ℝ k le_rfl), roots_dendrimerPoly_succ l k hk,
    Finset.mem_val, Finset.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, _, rfl⟩
    by_cases hi : i.val < (l + 1) / 2
    · exact ⟨⟨i.val, hi⟩, Or.inl rfl⟩
    · have hge : (l + 2) / 2 ≤ i.val := by obtain ⟨t, ht⟩ := heven; omega
      have hrev_lt : i.rev.val < (l + 1) / 2 := by rw [Fin.val_rev]; omega
      refine ⟨⟨i.rev.val, hrev_lt⟩, Or.inr ?_⟩
      have heq : (⟨i.rev.val, by omega⟩ : Fin (l + 1)) = i.rev := Fin.ext rfl
      rw [heq]; linarith [geronimusRoot_rev l k hk i]
  · rintro ⟨j, rfl | rfl⟩
    · exact ⟨⟨j.val, by omega⟩, Finset.mem_univ _, rfl⟩
    · exact ⟨(⟨j.val, by omega⟩ : Fin (l + 1)).rev, Finset.mem_univ _, geronimusRoot_rev l k hk _⟩

/-- When `l + 1` is odd and `3 ≤ k`, the real root set of `dendrimerPoly ℝ l k (l + 1)`
equals `{± α_1, …, ± α_{⌊(l + 1) / 2⌋}} ∪ {0}`. -/
theorem rootSet_dendrimerPoly_succ_of_odd {l k : ℕ} (hk : 3 ≤ k) (hodd : Odd (l + 1)) :
    (dendrimerPoly ℝ l k (l + 1)).rootSet ℝ =
      {x : ℝ | ∃ j : Fin ((l + 1) / 2),
        x = geronimusRoot l k hk ⟨j.val, by omega⟩ ∨
          x = -geronimusRoot l k hk ⟨j.val, by omega⟩} ∪ {0} := by
  have hm := monic_dendrimerPoly ℝ k (l := l) (j := l + 1) le_rfl
  ext x
  rw [hm.mem_rootSet, aeval_def, Algebra.algebraMap_self, eval₂_id, ← IsRoot.def,
    ← mem_roots (dendrimerPoly_ne_zero ℝ k le_rfl), roots_dendrimerPoly_succ l k hk,
    Finset.mem_val, Finset.mem_image, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, _, rfl⟩
    rcases lt_trichotomy i.val ((l + 1) / 2) with hi | heq | hi
    · exact Or.inl ⟨⟨i.val, hi⟩, Or.inl rfl⟩
    · exact Or.inr <| (Fin.ext heq : i = ⟨(l + 1) / 2, by omega⟩) ▸
        geronimusRoot_mid_eq_zero l k hk hodd
    · have hrev_lt : i.rev.val < (l + 1) / 2 := by
        rw [Fin.val_rev]; obtain ⟨t, ht⟩ := hodd; omega
      refine Or.inl ⟨⟨i.rev.val, hrev_lt⟩, Or.inr ?_⟩
      have heq' : (⟨i.rev.val, by omega⟩ : Fin (l + 1)) = i.rev := Fin.ext rfl
      rw [heq']; linarith [geronimusRoot_rev l k hk i]
  · rintro (⟨j, rfl | rfl⟩ | rfl)
    · exact ⟨⟨j.val, by omega⟩, Finset.mem_univ _, rfl⟩
    · exact ⟨(⟨j.val, by omega⟩ : Fin (l + 1)).rev, Finset.mem_univ _, geronimusRoot_rev l k hk _⟩
    · exact ⟨⟨(l + 1) / 2, by omega⟩, Finset.mem_univ _, geronimusRoot_mid_eq_zero l k hk hodd⟩

/-- Sum of absolute values of all `l + 1` Geronimus roots equals twice the sum of the
first `⌊(l + 1) / 2⌋` positive roots. -/
theorem sum_abs_geronimusRoot (l k : ℕ) (hk : 3 ≤ k) :
    ∑ i : Fin (l + 1), |geronimusRoot l k hk i| =
      2 * ∑ j : Fin ((l + 1) / 2), geronimusRoot l k hk ⟨j.val, by omega⟩ := by
  let f : ℕ → ℝ := fun i ↦ if hi : i < l + 1 then |geronimusRoot l k hk ⟨i, hi⟩| else 0
  let g : ℕ → ℝ := fun j ↦ if hj : j < (l + 1) / 2 then geronimusRoot l k hk ⟨j, by omega⟩ else 0
  have hfin : ∑ i : Fin (l + 1), |geronimusRoot l k hk i| = ∑ i ∈ Finset.range (l + 1), f i := by
    rw [← Fin.sum_univ_eq_sum_range f (l + 1)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [f]; rw [dite_eq_left i.isLt]
  have hhalf :
      ∑ j : Fin ((l + 1) / 2), geronimusRoot l k hk ⟨j.val, by omega⟩ =
        ∑ j ∈ Finset.range ((l + 1) / 2), g j := by
    rw [← Fin.sum_univ_eq_sum_range g ((l + 1) / 2)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [g]; rw [dite_eq_left j.isLt]
  have hfirst :
      ∑ j ∈ Finset.range ((l + 1) / 2), f j = ∑ j ∈ Finset.range ((l + 1) / 2), g j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j < (l + 1) / 2 := Finset.mem_range.mp hj
    simp only [f, g, hj', show j < l + 1 by omega, ↓reduceDIte]
    exact abs_of_pos (geronimusRoot_pos l k hk hj')
  have hmirror : ∀ a : ℕ, (l + 1) / 2 ≤ a → l + 1 = a + (l + 1) / 2 →
      ∑ i ∈ Finset.Ico a (l + 1), f i = ∑ j ∈ Finset.range ((l + 1) / 2), g j := by
    intro a ha_ge hlen
    rw [← hfirst]
    refine Finset.sum_bij (fun i _ ↦ l - i)
      (fun i hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hi; omega))
      (fun i₁ hi₁ i₂ hi₂ h ↦ by rw [Finset.mem_Ico] at hi₁ hi₂; omega)
      (fun j hj ↦ ⟨l - j, Finset.mem_Ico.mpr ⟨by rw [Finset.mem_range] at hj; omega, by omega⟩,
        by rw [Finset.mem_range] at hj; omega⟩)
      fun i hi ↦ ?_
    have hi_lt : i < l + 1 := (Finset.mem_Ico.mp hi).2
    have hli_lt : l - i < l + 1 := by omega
    simp only [f, hi_lt, hli_lt, ↓reduceDIte]
    have hrev : (⟨l - i, hli_lt⟩ : Fin (l + 1)) = (⟨i, hi_lt⟩ : Fin (l + 1)).rev :=
      Fin.ext <| by rw [Fin.val_rev]; dsimp only; omega
    rw [hrev, geronimusRoot_rev, abs_neg]
  rw [hfin, hhalf]
  rcases Nat.even_or_odd (l + 1) with he | ho
  · obtain ⟨m, hm⟩ := he
    rw [Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive f (Nat.zero_le ((l + 1) / 2)) (by omega : (l + 1) / 2 ≤ l + 1),
      ← Finset.range_eq_Ico, hfirst, hmirror ((l + 1) / 2) le_rfl (by omega)]
    ring
  · obtain ⟨m, hm⟩ := ho
    have hm_div : (l + 1) / 2 = m := by omega
    have hmid : f m = 0 := by
      have hm_lt : m < l + 1 := by omega
      simp only [f, hm_lt, ↓reduceDIte]
      have hm_eq : (⟨m, hm_lt⟩ : Fin (l + 1)) = ⟨(l + 1) / 2, by omega⟩ := Fin.ext hm_div.symm
      rw [hm_eq, geronimusRoot_mid_eq_zero l k hk ⟨m, hm⟩, abs_zero]
    rw [Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive f (Nat.zero_le m) (by omega : m ≤ l + 1),
      ← Finset.sum_Ico_consecutive f (by omega : m ≤ m + 1) (by omega : m + 1 ≤ l + 1),
      Nat.Ico_succ_singleton, Finset.sum_singleton, ← Finset.range_eq_Ico,
      ← hm_div, hfirst, hm_div, hmid, zero_add, ← hm_div,
      hmirror ((l + 1) / 2 + 1) (by omega) (by omega)]
    ring

/-- Sum of `|x|` over all real roots of `dendrimerPoly ℝ l k (l + 1)` (with multiplicity) equals
`2 * ∑ j : Fin ((l + 1) / 2), geronimusRoot l k hk ⟨j.val, _⟩`. -/
theorem sum_map_abs_roots_dendrimerPoly_succ (l k : ℕ) (hk : 3 ≤ k) :
    ((dendrimerPoly ℝ l k (l + 1)).roots.map fun x : ℝ ↦ |x|).sum =
      2 * ∑ j : Fin ((l + 1) / 2), geronimusRoot l k hk ⟨j.val, by omega⟩ := by
  rw [roots_dendrimerPoly_succ l k hk,
    Finset.image_val_of_injOn (strictAnti_geronimusRoot l k hk).injective.injOn,
    Multiset.map_map, Function.comp_def, ← Finset.sum_eq_multiset_sum]
  exact sum_abs_geronimusRoot l k hk

/-- Root-absolute-value sum `absRootsSum (dendrimerPoly ℝ l k (l + 1))` in terms of
`geronimusRoot`. -/
theorem absRootsSum_dendrimerPoly_succ (l k : ℕ) (hk : 3 ≤ k) :
    absRootsSum (dendrimerPoly ℝ l k (l + 1)) =
      2 * ∑ j : Fin ((l + 1) / 2), geronimusRoot l k hk ⟨j.val, by omega⟩ := by
  rw [absRootsSum_def]; exact sum_map_abs_roots_dendrimerPoly_succ l k hk

private lemma sum_fin_half_eq_sum_Icc (l : ℕ) (f : ℕ → ℝ) :
    ∑ j : Fin ((l + 1) / 2), f (j.val + 1) = ∑ h ∈ Finset.Icc 1 ((l + 1) / 2), f h :=
  Finset.sum_bij (fun j _ ↦ j.val + 1)
    (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun h hh ↦ by
      have hh' := Finset.mem_Icc.mp hh
      exact ⟨⟨h - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩)
    fun _ _ ↦ rfl

private lemma sqrt_mul_four_sum_cos_eq (l k : ℕ) (φ : ℕ → ℝ) :
    √((k : ℝ) - 1) * (4 * ∑ h ∈ Finset.Icc 1 ((l + 1) / 2), Real.cos (φ h)) =
      2 * ∑ j : Fin ((l + 1) / 2), (2 * √((k : ℝ) - 1) * Real.cos (φ (j.val + 1))) := by
  rw [sum_fin_half_eq_sum_Icc l (fun h ↦ 2 * √((k : ℝ) - 1) * Real.cos (φ h)),
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun h _ ↦ by ring

/-- Upper cosine-sum bound for `absRootsSum (dendrimerPoly ℝ l k (l + 1))` matching
`Real.sum_cos_geronimus_upper`. -/
theorem absRootsSum_dendrimerPoly_succ_le_sqrt_mul_sum_cos (l k : ℕ) (hk : 3 ≤ k) :
    absRootsSum (dendrimerPoly ℝ l k (l + 1)) ≤
      √((k : ℝ) - 1) *
        (4 * ∑ h ∈ Finset.Icc 1 ((l + 1) / 2),
          Real.cos (((h : ℝ) - 1 / 2) * Real.pi / ((l : ℝ) + 2))) := by
  rw [absRootsSum_dendrimerPoly_succ l k hk, sqrt_mul_four_sum_cos_eq]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
  have hlt := geronimusRoot_lt_cos l k hk ⟨j.val, by omega⟩
  push_cast
  rw [show ((j.val : ℝ) + 1 - 1 / 2) * Real.pi / ((l : ℝ) + 2) =
    ((j.val : ℝ) + 1 / 2) / ((l : ℝ) + 2) * Real.pi by ring]
  exact hlt.le

/-- Lower cosine-sum bound for `absRootsSum (dendrimerPoly ℝ l k (l + 1))` matching
`Real.sum_cos_geronimus_lower`. -/
theorem sqrt_mul_sum_cos_le_absRootsSum_dendrimerPoly_succ (l k : ℕ) (hk : 3 ≤ k) :
    √((k : ℝ) - 1) *
      (4 * ∑ h ∈ Finset.Icc 1 ((l + 1) / 2),
        Real.cos (((h : ℝ) + 1 / 2) * Real.pi / ((l : ℝ) + 2))) ≤
      absRootsSum (dendrimerPoly ℝ l k (l + 1)) := by
  rw [absRootsSum_dendrimerPoly_succ l k hk, sqrt_mul_four_sum_cos_eq]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
  have hgt := geronimusRoot_gt_cos l k hk ⟨j.val, by omega⟩
  push_cast
  rw [show ((j.val : ℝ) + 1 + 1 / 2) * Real.pi / ((l : ℝ) + 2) =
    ((j.val : ℝ) + 3 / 2) / ((l : ℝ) + 2) * Real.pi by ring]
  exact hgt.le

end GeronimusApprox

/-! ### 5. Concrete Spectral and Geronimus Root Witnesses -/

section SpectrumWitnesses

/-- Concrete Geronimus root witness at `(l, k) = (1, 3)`: `geronimusRoot 1 3 _ 0 = √3`. -/
theorem geronimusRoot_one_three_zero : geronimusRoot 1 3 (by omega) 0 = √3 := by
  symm
  refine geronimusRoot_eq_of_eval_eq_zero (by omega) 0 ?_ ?_ ?_
  · rw [geronimusPoly_two, eval_sub, eval_pow, eval_X, eval_C, Real.sq_sqrt (by norm_num)]
    norm_num
  · simp only [Fin.val_zero, Nat.cast_zero, Nat.cast_one, zero_add]
    rw [show (3 / 2 : ℝ) / (1 + 2) * Real.pi = Real.pi / 2 by ring, Real.cos_pi_div_two, mul_zero]
    positivity
  · simp only [Fin.val_zero, Nat.cast_zero, Nat.cast_one, zero_add]
    rw [show (1 / 2 : ℝ) / (1 + 2) * Real.pi = Real.pi / 6 by ring,
      Real.cos_pi_div_six, show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num]
    have h12 : (1 : ℝ) < √2 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h3 : 0 < √3 := by positivity
    nlinarith

/-- Concrete Geronimus root witness at `(l, k) = (1, 3)`: `geronimusRoot 1 3 _ 1 = -√3`. -/
theorem geronimusRoot_one_three_one : geronimusRoot 1 3 (by omega) 1 = -√3 := by
  rw [show (1 : Fin 2) = (0 : Fin 2).rev by decide, geronimusRoot_rev, geronimusRoot_one_three_zero]

/-- Concrete Geronimus root bounds at `(l, k) = (1, 3)`: `0 < geronimusRoot 1 3 _ 0 < √6`. -/
theorem geronimusRoot_one_three_bounds :
    0 < geronimusRoot 1 3 (by omega) 0 ∧ geronimusRoot 1 3 (by omega) 0 < √6 := by
  rw [geronimusRoot_one_three_zero]
  exact ⟨by positivity, Real.sqrt_lt_sqrt (by norm_num) (by norm_num)⟩

/-- Concrete odd-degree middle Geronimus root witness at `(l, k) = (2, 3)`:
`geronimusRoot 2 3 _ 1 = 0`. -/
theorem geronimusRoot_two_three_one : geronimusRoot 2 3 (by omega) 1 = 0 :=
  geronimusRoot_mid_eq_zero 2 3 (by omega) (by decide)

/-- Concrete spectrum witness for `dendrimer 1 3` (`K_{1, 3}`): its distinct real eigenvalues are
`{-√3, 0, √3}`. -/
theorem range_adjEigenvalues_dendrimer_one_three :
    Set.range (dendrimer 1 3 (by omega)).adjEigenvalues = {-√3, 0, √3} := by
  rw [range_adjEigenvalues_dendrimer 1 (by omega) (by omega)]
  have hev : ∀ x : ℝ, (dendrimerPoly ℝ 1 3 2).eval x = 0 ↔ x ^ 2 = 3 := fun x ↦ by
    rw [dendrimerPoly_succ_eq_geronimusPoly, geronimusPoly_two,
      eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero]
    norm_num
  ext x
  simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_ofPred_eq, exists_prop,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, ⟨hj1, hj2⟩, hx⟩
    rcases show j = 1 ∨ j = 2 by omega with rfl | rfl
    · rw [dendrimerPoly_one, eval_X] at hx; exact Or.inr (Or.inl hx)
    · rw [hev, ← Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at hx
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx with rfl | rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
  · rintro (rfl | rfl | rfl)
    · exact ⟨2, ⟨by omega, by omega⟩, (hev _).mpr (by rw [neg_sq, Real.sq_sqrt (by norm_num)])⟩
    · exact ⟨1, ⟨by omega, by omega⟩, by simp⟩
    · exact ⟨2, ⟨by omega, by omega⟩, (hev _).mpr (Real.sq_sqrt (by norm_num))⟩

/-- Concrete degree-`2` trigonometric spectrum witness for `dendrimer 1 2` (`P_3`): its distinct
real eigenvalues are `{-√2, 0, √2}`. -/
theorem range_adjEigenvalues_dendrimer_one_two :
    Set.range (dendrimer 1 2 (by omega)).adjEigenvalues = {-√2, 0, √2} := by
  rw [range_adjEigenvalues_dendrimer_two_trig 1 (by omega)]
  have h1 : 2 * Real.cos (((1 : ℕ) : ℝ) / (2 * ((1 : ℕ) : ℝ) + 2) * Real.pi) = √2 := by
    rw [show ((1 : ℕ) : ℝ) / (2 * ((1 : ℕ) : ℝ) + 2) * Real.pi = Real.pi / 4 by norm_num; ring,
      Real.cos_pi_div_four]; ring
  have h2 : 2 * Real.cos (((2 : ℕ) : ℝ) / (2 * ((1 : ℕ) : ℝ) + 2) * Real.pi) = 0 := by
    rw [show ((2 : ℕ) : ℝ) / (2 * ((1 : ℕ) : ℝ) + 2) * Real.pi = Real.pi / 2 by norm_num; ring,
      Real.cos_pi_div_two, mul_zero]
  have h3 : 2 * Real.cos (((3 : ℕ) : ℝ) / (2 * ((1 : ℕ) : ℝ) + 2) * Real.pi) = -√2 := by
    rw [show ((3 : ℕ) : ℝ) / (2 * ((1 : ℕ) : ℝ) + 2) * Real.pi =
        Real.pi - Real.pi / 4 by norm_num; ring,
      Real.cos_pi_sub, Real.cos_pi_div_four]; ring
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h, hh1, hh2, rfl⟩
    rcases show h = 1 ∨ h = 2 ∨ h = 3 by omega with rfl | rfl | rfl
    · exact Or.inr (Or.inr h1)
    · exact Or.inr (Or.inl h2)
    · exact Or.inl h3
  · rintro (rfl | rfl | rfl)
    · exact ⟨3, by omega, by omega, h3.symm⟩
    · exact ⟨2, by omega, by omega, h2.symm⟩
    · exact ⟨1, by omega, by omega, h1.symm⟩

end SpectrumWitnesses

end Papers.arxiv_2210_08337
