module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Małgorzata Łazęcka, Bartosz Kołodziejek,
   Jan Mielniczuk, "Analysis of Conditional Randomisation and Permutation schemes with
   application to conditional independence testing", arXiv:2210.01516 (v2),
   https://arxiv.org/abs/2210.01516. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Pi
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Probability.ConditionalProbability
public import TauCeti.Probability.Distributions.Hypergeometric.Basic
public import TauCeti.Probability.Distributions.MultivariateHypergeometric.Basic

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Probability.Distributions.MultivariateHypergeometric.Marginal

/-!
# Contingency-Table Hypergeometric Distribution

Defines, under standard Lean axioms, the contingency-table hypergeometric measure
`tableHypergeomMeasure a b` on `𝒳 × 𝒴 → ℕ` with marginals `a` and `b`, and proves its
row-peeling, normalization, equivariance, marginal, and conditional tail laws (`arXiv.tex`,
`arXiv:2210.01516v2`, Section 3 `\label{conv_ghyper}` `\eqref{eq:law_factorial}`, lines 280–287,
and Appendix Lemma 4, lines 677–696).

## Main declarations

* `validTable`, `tableHypergeomWeight`, `tableHypergeomMeasure`
* `tableHypergeomWeight_fin_succ`, `sum_tableHypergeomWeight`,
  `isProbabilityMeasure_tableHypergeomMeasure`, `ae_tableHypergeomMeasure`
* `map_comp_equiv_tableHypergeomMeasure`, `map_transpose_tableHypergeomMeasure`,
  `map_row0_tableHypergeomMeasure`, `map_row_tableHypergeomMeasure`,
  `map_col_tableHypergeomMeasure`, `map_tail_cond_tableHypergeomMeasure`,
  `map_cell_tableHypergeomMeasure`

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open TauCeti.Probability
open scoped ENNReal

namespace Papers.arxiv_2210_01516

/-! ### 1. Contingency-Table Hypergeometric Weight and Measure -/

section Definitions

variable {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]

/-- A count matrix `k : 𝒳 × 𝒴 → ℕ` is a valid contingency table for row sums `a` and column
sums `b` when every row sums to `a x` and every column sums to `b y`. -/
def validTable (a : 𝒳 → ℕ) (b : 𝒴 → ℕ) (k : 𝒳 × 𝒴 → ℕ) : Prop :=
  (∀ x, ∑ y, k (x, y) = a x) ∧ (∀ y, ∑ x, k (x, y) = b y)

/-- Definitional expansion of `validTable`. -/
theorem validTable_def (a : 𝒳 → ℕ) (b : 𝒴 → ℕ) (k : 𝒳 × 𝒴 → ℕ) :
    validTable a b k = ((∀ x, ∑ y, k (x, y) = a x) ∧ (∀ y, ∑ x, k (x, y) = b y)) := by rfl

/-- Characterization of `validTable`. -/
theorem validTable_iff (a : 𝒳 → ℕ) (b : 𝒴 → ℕ) (k : 𝒳 × 𝒴 → ℕ) :
    validTable a b k ↔ (∀ x, ∑ y, k (x, y) = a x) ∧ (∀ y, ∑ x, k (x, y) = b y) := by rfl

/-- The contingency-table hypergeometric weight assigned to `k : 𝒳 × 𝒴 → ℕ` for row marginals
`a` and column marginals `b`. -/
def tableHypergeomWeight (a : 𝒳 → ℕ) (b : 𝒴 → ℕ) (k : 𝒳 × 𝒴 → ℕ) : ℝ≥0∞ :=
  if (∀ x, ∑ y, k (x, y) = a x) ∧ (∀ y, ∑ x, k (x, y) = b y) then
    ((∏ x : 𝒳, ((a x).factorial : ℝ≥0∞)) * (∏ y : 𝒴, ((b y).factorial : ℝ≥0∞))) /
      (((∑ x : 𝒳, a x).factorial : ℝ≥0∞) *
        ∏ x : 𝒳, ∏ y : 𝒴, ((k (x, y)).factorial : ℝ≥0∞))
  else 0

/-- Definitional unfolding of `tableHypergeomWeight`. -/
theorem tableHypergeomWeight_def (a : 𝒳 → ℕ) (b : 𝒴 → ℕ) (k : 𝒳 × 𝒴 → ℕ) :
    tableHypergeomWeight a b k =
      if (∀ x, ∑ y, k (x, y) = a x) ∧ (∀ y, ∑ x, k (x, y) = b y) then
        ((∏ x : 𝒳, ((a x).factorial : ℝ≥0∞)) * (∏ y : 𝒴, ((b y).factorial : ℝ≥0∞))) /
          (((∑ x : 𝒳, a x).factorial : ℝ≥0∞) *
            ∏ x : 𝒳, ∏ y : 𝒴, ((k (x, y)).factorial : ℝ≥0∞))
      else 0 := by rfl

private lemma prod_factorial_ne_zero {ι : Type*} [Fintype ι] (f : ι → ℕ) :
    (∏ i : ι, ((f i).factorial : ℝ≥0∞)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ by exact_mod_cast (Nat.factorial_pos (f i)).ne'

private lemma prod_factorial_ne_top {ι : Type*} [Fintype ι] (f : ι → ℕ) :
    (∏ i : ι, ((f i).factorial : ℝ≥0∞)) ≠ ∞ :=
  ENNReal.prod_ne_top fun _ _ ↦ ENNReal.natCast_ne_top _

/-- A contingency-table hypergeometric weight is nonzero exactly on valid tables for `(a, b)`. -/
@[simp]
theorem tableHypergeomWeight_ne_zero_iff (a : 𝒳 → ℕ) (b : 𝒴 → ℕ) (k : 𝒳 × 𝒴 → ℕ) :
    tableHypergeomWeight a b k ≠ 0 ↔ validTable a b k := by
  rw [tableHypergeomWeight_def, validTable_iff]
  by_cases hk : (∀ x, ∑ y, k (x, y) = a x) ∧ (∀ y, ∑ x, k (x, y) = b y)
  · have hnum : ((∏ x : 𝒳, ((a x).factorial : ℝ≥0∞)) *
        (∏ y : 𝒴, ((b y).factorial : ℝ≥0∞))) ≠ 0 :=
      mul_ne_zero (prod_factorial_ne_zero a) (prod_factorial_ne_zero b)
    have hden : (((∑ x : 𝒳, a x).factorial : ℝ≥0∞) *
        ∏ x : 𝒳, ∏ y : 𝒴, ((k (x, y)).factorial : ℝ≥0∞)) ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.prod_ne_top fun x _ ↦ prod_factorial_ne_top (fun y ↦ k (x, y)))
    simp [hk, ENNReal.div_eq_zero_iff, hnum, hden]
  · simp [hk]

/-- Every contingency-table hypergeometric weight is finite. -/
@[simp]
theorem tableHypergeomWeight_ne_top (a : 𝒳 → ℕ) (b : 𝒴 → ℕ) (k : 𝒳 × 𝒴 → ℕ) :
    tableHypergeomWeight a b k ≠ ∞ := by
  rw [tableHypergeomWeight_def]; split_ifs
  · exact ENNReal.div_ne_top
      (ENNReal.mul_ne_top (prod_factorial_ne_top a) (prod_factorial_ne_top b))
      (mul_ne_zero (by exact_mod_cast (Nat.factorial_pos _).ne') <|
        Finset.prod_ne_zero_iff.mpr fun _ _ ↦ prod_factorial_ne_zero _)
  · simp

/-- The contingency-table hypergeometric distribution with row marginals `a` and column
marginals `b`, defined as a finite weighted sum of Dirac measures on `𝒳 × 𝒴 → ℕ`. -/
def tableHypergeomMeasure [DecidableEq 𝒳] [DecidableEq 𝒴] (a : 𝒳 → ℕ) (b : 𝒴 → ℕ) :
    Measure (𝒳 × 𝒴 → ℕ) :=
  ∑ k ∈ (Fintype.piFinset fun p : 𝒳 × 𝒴 ↦ Finset.Iic (a p.1)),
    tableHypergeomWeight a b k • Measure.dirac k

/-- Definitional expansion of `tableHypergeomMeasure`. -/
theorem tableHypergeomMeasure_def [DecidableEq 𝒳] [DecidableEq 𝒴] (a : 𝒳 → ℕ) (b : 𝒴 → ℕ) :
    tableHypergeomMeasure a b =
      ∑ k ∈ (Fintype.piFinset fun p : 𝒳 × 𝒴 ↦ Finset.Iic (a p.1)),
        tableHypergeomWeight a b k • Measure.dirac k := by rfl

/-- Every singleton mass of `tableHypergeomMeasure a b` equals `tableHypergeomWeight a b k`. -/
@[simp]
theorem tableHypergeomMeasure_singleton [DecidableEq 𝒳] [DecidableEq 𝒴]
    (a : 𝒳 → ℕ) (b : 𝒴 → ℕ) (k : 𝒳 × 𝒴 → ℕ) :
    tableHypergeomMeasure a b {k} = tableHypergeomWeight a b k := by
  rw [tableHypergeomMeasure_def, _root_.sum_apply]
  simp only [_root_.smul_apply, Measure.dirac_apply, Set.indicator, Pi.one_apply,
    Set.mem_singleton_iff, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hk : k ∈ Fintype.piFinset (fun p : 𝒳 × 𝒴 ↦ Finset.Iic (a p.1))
  · exact (Finset.sum_eq_single k (fun _ _ hne ↦ by simp [hne]) (fun h ↦ absurd hk h)).trans
      (by simp)
  · have hw0 : tableHypergeomWeight a b k = 0 := not_not.mp fun hne ↦ hk <|
      Fintype.mem_piFinset.mpr fun ⟨x, y⟩ ↦ Finset.mem_Iic.mpr <|
        (Finset.single_le_sum (f := fun y' ↦ k (x, y')) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ y)).trans_eq (((tableHypergeomWeight_ne_zero_iff a b k).mp hne).1 x)
    rw [hw0]; exact Finset.sum_eq_zero fun k' hk' ↦ by simp [show k' ≠ k from fun h ↦ hk (h ▸ hk')]

/-- A singleton has nonzero mass under `tableHypergeomMeasure a b` iff `k` is a valid table. -/
theorem tableHypergeomMeasure_singleton_ne_zero_iff [DecidableEq 𝒳] [DecidableEq 𝒴]
    (a : 𝒳 → ℕ) (b : 𝒴 → ℕ) (k : 𝒳 × 𝒴 → ℕ) :
    tableHypergeomMeasure a b {k} ≠ 0 ↔ validTable a b k := by
  rw [tableHypergeomMeasure_singleton, tableHypergeomWeight_ne_zero_iff]

/-- If the row and column marginal totals differ, `tableHypergeomMeasure a b` is zero. -/
theorem tableHypergeomMeasure_eq_zero_of_ne [DecidableEq 𝒳] [DecidableEq 𝒴]
    {a : 𝒳 → ℕ} {b : 𝒴 → ℕ} (hab : ∑ x, a x ≠ ∑ y, b y) :
    tableHypergeomMeasure a b = 0 := by
  apply Measure.ext_of_singleton; intro k; rw [FunLike.coe_zero, Pi.zero_apply]
  by_contra hne
  have hk := (tableHypergeomMeasure_singleton_ne_zero_iff a b k).mp hne
  exact hab <| (Finset.sum_congr rfl fun x _ ↦ (hk.1 x).symm).trans <|
    Finset.sum_comm.trans (Finset.sum_congr rfl fun y _ ↦ hk.2 y)

/-- Every function is integrable with respect to `tableHypergeomMeasure a b`. -/
theorem integrable_tableHypergeomMeasure [DecidableEq 𝒳] [DecidableEq 𝒴]
    {E : Type*} [SeminormedAddGroup E] (f : (𝒳 × 𝒴 → ℕ) → E) (a : 𝒳 → ℕ) (b : 𝒴 → ℕ) :
    Integrable f (tableHypergeomMeasure a b) := by
  rw [tableHypergeomMeasure_def]
  exact integrable_finsetSum_measure.mpr fun k _ ↦
    (integrable_dirac (by simp)).smul_measure (tableHypergeomWeight_ne_top a b k)

end Definitions

/-! ### 2. Row-0 Peeling Identity -/

private lemma ennreal_div_mul_div_nat (p q r s u v : ℕ) (hq : q ≠ 0) (hs : s ≠ 0)
    (hv : v ≠ 0) (heq : v * (p * r) = q * s * u) :
    (p : ℝ≥0∞) / q * (r / s) = (u : ℝ≥0∞) / v := by
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_mul_mul_comm,
    ← ENNReal.mul_inv (Or.inl (by exact_mod_cast hq)) (Or.inl (ENNReal.natCast_ne_top _)),
    show (p : ℝ≥0∞) * r * ((q : ℝ≥0∞) * s)⁻¹ = ((p * r : ℕ) : ℝ≥0∞) / ((q * s : ℕ) : ℝ≥0∞) by
      rw [div_eq_mul_inv]; push_cast; rfl,
    ENNReal.div_eq_div_iff (by exact_mod_cast hv) (ENNReal.natCast_ne_top _)
      (by exact_mod_cast mul_ne_zero hq hs) (ENNReal.natCast_ne_top _)]
  exact_mod_cast heq

/-- Row-0 peeling factorization of the contingency-table hypergeometric weight. -/
theorem tableHypergeomWeight_fin_succ {d : ℕ} {𝒴 : Type*} [Fintype 𝒴]
    (a : Fin (d + 1) → ℕ) (b : 𝒴 → ℕ) (hab : ∑ i, a i = ∑ y, b y)
    (k : Fin (d + 1) × 𝒴 → ℕ) :
    tableHypergeomWeight a b k =
      (if ∑ y, k (0, y) = a 0 then
        multivariateHypergeometricWeight b (fun y ↦ k (0, y)) else 0) *
        tableHypergeomWeight (a ∘ Fin.succ) (fun y ↦ b y - k (0, y))
          (fun p ↦ k (p.1.succ, p.2)) := by
  set k₀ : 𝒴 → ℕ := fun y ↦ k (0, y); set a' : Fin d → ℕ := a ∘ Fin.succ
  set b' : 𝒴 → ℕ := fun y ↦ b y - k₀ y; set k' : Fin d × 𝒴 → ℕ := fun p ↦ k (p.1.succ, p.2)
  by_cases hrow0 : ∑ y, k₀ y = a 0 ∧ ∀ y, k₀ y ≤ b y
  · rcases hrow0 with ⟨hk0_sum, hk0_le⟩
    have hvalid_iff : validTable a b k ↔ validTable a' b' k' := by
      simp only [validTable_iff]
      refine ⟨fun ⟨hr, hc⟩ ↦ ⟨fun j ↦ hr j.succ, fun y ↦ ?_⟩,
          fun ⟨hr', hc'⟩ ↦ ⟨Fin.cases hk0_sum hr', fun y ↦ ?_⟩⟩
      · have hy := hc y; rw [Fin.sum_univ_succ] at hy; have := hk0_le y
        dsimp [b', k₀, k'] at *; omega
      · rw [Fin.sum_univ_succ]; have hy := hc' y; have := hk0_le y
        dsimp [b', k₀, k'] at *; omega
    by_cases hvalid : validTable a b k
    · have hvalid' : validTable a' b' k' := hvalid_iff.mp hvalid
      set N := ∑ i : Fin (d + 1), a i; set N' := ∑ j : Fin d, a' j
      have ha0_le_N : a 0 ≤ N := by dsimp [N]; rw [Fin.sum_univ_succ]; omega
      have hN_sub : N - a 0 = N' := by dsimp [N, N', a']; rw [Fin.sum_univ_succ]; omega
      rw [tableHypergeomWeight_def, tableHypergeomWeight_def, multivariateHypergeometricWeight_def]
      split_ifs
      · rw [← hab, hk0_sum]
        set pA' := ∏ j : Fin d, (a' j).factorial; set pB := ∏ y : 𝒴, (b y).factorial
        set pB' := ∏ y : 𝒴, (b' y).factorial; set pK₀ := ∏ y : 𝒴, (k₀ y).factorial
        set pK' := ∏ j : Fin d, ∏ y : 𝒴, (k' (j, y)).factorial
        set pC := ∏ y : 𝒴, (b y).choose (k₀ y)
        have hK'_pos : 0 < pK' :=
          Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _
        have hN_fac : N.choose (a 0) * (a 0).factorial * N'.factorial = N.factorial := by
          rw [← hN_sub]; exact Nat.choose_mul_factorial_mul_factorial ha0_le_N
        have hB_fac : pC * pK₀ * pB' = pB := by
          dsimp [pC, pK₀, pB', pB]; rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun y _ ↦ Nat.choose_mul_factorial_mul_factorial (hk0_le y)
        have heq_nat : (N.factorial * (pK₀ * pK')) * (pC * (pA' * pB')) =
            (N.choose (a 0) * (N'.factorial * pK')) * ((a 0).factorial * pA' * pB) := by
          rw [← hN_fac, ← hB_fac]; ring
        have hkey := (ennreal_div_mul_div_nat pC (N.choose (a 0)) (pA' * pB')
          (N'.factorial * pK') ((a 0).factorial * pA' * pB) (N.factorial * (pK₀ * pK'))
          (Nat.choose_pos ha0_le_N).ne' (mul_pos (Nat.factorial_pos N') hK'_pos).ne'
          (mul_pos (Nat.factorial_pos N) (mul_pos (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
            hK'_pos)).ne' heq_nat).symm
        rw [Fin.prod_univ_succ (f := fun i ↦ ((a i).factorial : ℝ≥0∞)),
          Fin.prod_univ_succ (f := fun i ↦ ∏ y : 𝒴, ((k (i, y)).factorial : ℝ≥0∞))]
        simpa [pA', pB, pB', pK₀, pK', pC, N, N', a', k₀, k'] using hkey
      all_goals first
        | exact absurd ((validTable_iff a b k).mp hvalid) ‹_›
        | exact absurd ((validTable_iff a' b' k').mp hvalid') ‹_›
    · have hw1 : tableHypergeomWeight a b k = 0 :=
        not_not.mp fun h ↦ hvalid ((tableHypergeomWeight_ne_zero_iff a b k).mp h)
      have hw2 : tableHypergeomWeight a' b' k' = 0 := not_not.mp fun h ↦
        hvalid (hvalid_iff.mpr ((tableHypergeomWeight_ne_zero_iff a' b' k').mp h))
      simp [hw1, hw2]
  · have hw0 : tableHypergeomWeight a b k = 0 := not_not.mp fun hne ↦ by
      rcases (tableHypergeomWeight_ne_zero_iff a b k).mp hne with ⟨hr, hc⟩
      exact hrow0 ⟨hr 0, fun y ↦ (Finset.single_le_sum (f := fun i : Fin (d + 1) ↦ k (i, y))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)).trans_eq (hc y)⟩
    by_cases hk0_sum : ∑ y, k₀ y = a 0
    · have hm0 : multivariateHypergeometricWeight b k₀ = 0 := not_not.mp fun hne ↦
        hrow0 ⟨hk0_sum, (multivariateHypergeometricWeight_ne_zero_iff b k₀).mp hne⟩
      simp [hw0, hm0, k₀]
    · simp [hw0, hk0_sum, k₀]

/-! ### 3. Equivariance, Total Mass, and Probability Measure -/

private lemma validTable_comp_equiv_iff {𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂ : Type*}
    [Fintype 𝒳₁] [Fintype 𝒳₂] [Fintype 𝒴₁] [Fintype 𝒴₂]
    (e₁ : 𝒳₁ ≃ 𝒳₂) (e₂ : 𝒴₁ ≃ 𝒴₂) (a : 𝒳₁ → ℕ) (b : 𝒴₁ → ℕ) (l : 𝒳₂ × 𝒴₂ → ℕ) :
    validTable a b (fun p ↦ l (e₁ p.1, e₂ p.2)) ↔
      validTable (a ∘ e₁.symm) (b ∘ e₂.symm) l := by
  simp only [validTable_iff]
  refine ⟨fun ⟨hr, hc⟩ ↦ ⟨fun x₂ ↦ ?_, fun y₂ ↦ ?_⟩, fun ⟨hr, hc⟩ ↦ ⟨fun x₁ ↦ ?_, fun y₁ ↦ ?_⟩⟩
  · have h := hr (e₁.symm x₂)
    rwa [Equiv.sum_comp e₂ (fun y₂ ↦ l (e₁ (e₁.symm x₂), y₂)), e₁.apply_symm_apply] at h
  · have h := hc (e₂.symm y₂)
    rwa [Equiv.sum_comp e₁ (fun x₂ ↦ l (x₂, e₂ (e₂.symm y₂))), e₂.apply_symm_apply] at h
  · rw [Equiv.sum_comp e₂ (fun y₂ ↦ l (e₁ x₁, y₂))]; simpa using hr (e₁ x₁)
  · rw [Equiv.sum_comp e₁ (fun x₂ ↦ l (x₂, e₂ y₁))]; simpa using hc (e₂ y₁)

private lemma tableHypergeomWeight_comp_equiv {𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂ : Type*}
    [Fintype 𝒳₁] [Fintype 𝒳₂] [Fintype 𝒴₁] [Fintype 𝒴₂]
    (e₁ : 𝒳₁ ≃ 𝒳₂) (e₂ : 𝒴₁ ≃ 𝒴₂) (a : 𝒳₁ → ℕ) (b : 𝒴₁ → ℕ) (l : 𝒳₂ × 𝒴₂ → ℕ) :
    tableHypergeomWeight a b (fun p ↦ l (e₁ p.1, e₂ p.2)) =
      tableHypergeomWeight (a ∘ e₁.symm) (b ∘ e₂.symm) l := by
  rw [tableHypergeomWeight_def, tableHypergeomWeight_def]
  have hiff := validTable_comp_equiv_iff e₁ e₂ a b l; simp only [validTable_iff] at hiff
  split_ifs
  · dsimp only [Function.comp_def]
    rw [← Equiv.prod_comp e₁.symm fun x₁ ↦ ((a x₁).factorial : ℝ≥0∞),
      ← Equiv.prod_comp e₂.symm fun y₁ ↦ ((b y₁).factorial : ℝ≥0∞), ← Equiv.sum_comp e₁.symm a,
      ← Fintype.prod_prod_type
        (f := fun q : 𝒳₁ × 𝒴₁ ↦ ((l (e₁ q.1, e₂ q.2)).factorial : ℝ≥0∞)),
      ← Fintype.prod_prod_type (f := fun q : 𝒳₂ × 𝒴₂ ↦ ((l q).factorial : ℝ≥0∞))]
    congr 2; exact Equiv.prod_comp (Equiv.prodCongr e₁ e₂) fun q ↦ ((l q).factorial : ℝ≥0∞)
  · exact absurd (hiff.mp ‹_›) ‹_›
  · exact absurd (hiff.mpr ‹_›) ‹_›
  · rfl

/-- Pushing forward `tableHypergeomMeasure a b` along index equivalences `e₁ : 𝒳₁ ≃ 𝒳₂` and
`e₂ : 𝒴₁ ≃ 𝒴₂` yields `tableHypergeomMeasure (a ∘ e₁.symm) (b ∘ e₂.symm)`. -/
theorem map_comp_equiv_tableHypergeomMeasure {𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂ : Type*}
    [Fintype 𝒳₁] [Fintype 𝒳₂] [Fintype 𝒴₁] [Fintype 𝒴₂]
    [DecidableEq 𝒳₁] [DecidableEq 𝒳₂] [DecidableEq 𝒴₁] [DecidableEq 𝒴₂]
    (e₁ : 𝒳₁ ≃ 𝒳₂) (e₂ : 𝒴₁ ≃ 𝒴₂) (a : 𝒳₁ → ℕ) (b : 𝒴₁ → ℕ) :
    (tableHypergeomMeasure a b).map (fun k p ↦ k (e₁.symm p.1, e₂.symm p.2)) =
      tableHypergeomMeasure (a ∘ e₁.symm) (b ∘ e₂.symm) := by
  apply Measure.ext_of_singleton; intro l
  rw [Measure.map_apply (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
    (measurableSet_singleton l)]
  have hpre : (fun (k : 𝒳₁ × 𝒴₁ → ℕ) (p : 𝒳₂ × 𝒴₂) ↦ k (e₁.symm p.1, e₂.symm p.2)) ⁻¹' {l} =
      {fun p ↦ l (e₁ p.1, e₂ p.2)} := by
    ext k; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun hk ↦ funext fun ⟨x₁, y₁⟩ ↦ by simpa using congrFun hk (e₁ x₁, e₂ y₁),
      fun h ↦ h ▸ funext fun ⟨x₂, y₂⟩ ↦ by simp⟩
  rw [hpre, tableHypergeomMeasure_singleton, tableHypergeomMeasure_singleton]
  exact tableHypergeomWeight_comp_equiv e₁ e₂ a b l

/-- Transposing the row and column indices of `tableHypergeomMeasure a b` swaps the marginals
`a` and `b` whenever `∑ x, a x = ∑ y, b y`. -/
theorem map_transpose_tableHypergeomMeasure {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]
    [DecidableEq 𝒳] [DecidableEq 𝒴]
    (a : 𝒳 → ℕ) (b : 𝒴 → ℕ) (hab : ∑ x, a x = ∑ y, b y) :
    (tableHypergeomMeasure a b).map (fun k (p : 𝒴 × 𝒳) ↦ k (p.2, p.1)) =
      tableHypergeomMeasure b a := by
  apply Measure.ext_of_singleton; intro l
  rw [Measure.map_apply (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
    (measurableSet_singleton l)]
  have hpre : (fun (k : 𝒳 × 𝒴 → ℕ) (p : 𝒴 × 𝒳) ↦ k (p.2, p.1)) ⁻¹' {l} =
      {fun p ↦ l (p.2, p.1)} := by
    ext k; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun hk ↦ funext fun ⟨x, y⟩ ↦ congrFun hk (y, x), fun h ↦ h ▸ rfl⟩
  rw [hpre, tableHypergeomMeasure_singleton, tableHypergeomMeasure_singleton,
    tableHypergeomWeight_def, tableHypergeomWeight_def]
  have hiff : ((∀ x, ∑ y, l (y, x) = a x) ∧ (∀ y, ∑ x, l (y, x) = b y)) ↔
      ((∀ y, ∑ x, l (y, x) = b y) ∧ (∀ x, ∑ y, l (y, x) = a x)) := and_comm
  split_ifs
  · rw [hab, mul_comm (∏ x, _) (∏ y, _), Finset.prod_comm]
  · exact absurd (hiff.mp ‹_›) ‹_›
  · exact absurd (hiff.mpr ‹_›) ‹_›
  · rfl

private lemma sum_piFinset_fin_succ {d : ℕ} {𝒴 : Type*} [Fintype 𝒴]
    [DecidableEq (Fin (d + 1) × 𝒴)] [DecidableEq 𝒴] [DecidableEq (Fin d × 𝒴)]
    (a : Fin (d + 1) → ℕ) (f : (Fin (d + 1) × 𝒴 → ℕ) → ℝ≥0∞) :
    ∑ k ∈ Fintype.piFinset (fun p : Fin (d + 1) × 𝒴 ↦ Finset.Iic (a p.1)), f k =
      ∑ k₀ ∈ Fintype.piFinset (fun _ : 𝒴 ↦ Finset.Iic (a 0)),
        ∑ k' ∈ Fintype.piFinset (fun p : Fin d × 𝒴 ↦ Finset.Iic (a p.1.succ)),
          f (fun p ↦ Fin.cases k₀ (fun j y ↦ k' (j, y)) p.1 p.2) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun k ↦ (fun y ↦ k (0, y), fun p ↦ k (p.1.succ, p.2)))
    (fun q p ↦ Fin.cases q.1 (fun j y ↦ q.2 (j, y)) p.1 p.2) (fun k hk ↦ ?_) (fun q hq ↦ ?_)
    (fun k _ ↦ by ext ⟨x, y⟩; cases x using Fin.cases <;> rfl) (fun ⟨_, _⟩ _ ↦ rfl) (fun k _ ↦ ?_)
  · rw [Fintype.mem_piFinset] at hk
    exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun y ↦ hk (0, y),
      Fintype.mem_piFinset.mpr fun p ↦ hk (p.1.succ, p.2)⟩
  · rcases Finset.mem_product.mp hq with ⟨h1, h2⟩
    refine Fintype.mem_piFinset.mpr fun ⟨x, y⟩ ↦ ?_
    cases x using Fin.cases with
    | zero => exact Fintype.mem_piFinset.mp h1 y
    | succ j => exact Fintype.mem_piFinset.mp h2 (j, y)
  · have hinv : (fun p : Fin (d + 1) × 𝒴 ↦
        Fin.cases (fun y ↦ k (0, y)) (fun j y ↦ k (j.succ, y)) p.1 p.2) = k := by
      ext ⟨x, y⟩; cases x using Fin.cases <;> rfl
    dsimp only; rw [hinv]

private lemma sum_tail_tableHypergeomWeight_fin {d : ℕ} {𝒴 : Type*} [Fintype 𝒴]
    [DecidableEq (Fin d × 𝒴)] (a : Fin (d + 1) → ℕ) (b : 𝒴 → ℕ) (hab : ∑ i, a i = ∑ y, b y)
    (ih : ∀ (a' : Fin d → ℕ) (b' : 𝒴 → ℕ), ∑ j, a' j = ∑ y, b' y →
      ∑ k' ∈ Fintype.piFinset (fun p : Fin d × 𝒴 ↦ Finset.Iic (a' p.1)),
        tableHypergeomWeight a' b' k' = 1) (k₀ : 𝒴 → ℕ) :
    ∑ k' ∈ Fintype.piFinset (fun p : Fin d × 𝒴 ↦ Finset.Iic (a p.1.succ)),
      tableHypergeomWeight a b (fun p ↦ Fin.cases k₀ (fun j y ↦ k' (j, y)) p.1 p.2) =
    if ∑ y, k₀ y = a 0 then multivariateHypergeometricWeight b k₀ else 0 := by
  have hterm (k' : Fin d × 𝒴 → ℕ) :
      tableHypergeomWeight a b (fun p ↦ Fin.cases k₀ (fun j y ↦ k' (j, y)) p.1 p.2) =
        (if ∑ y, k₀ y = a 0 then multivariateHypergeometricWeight b k₀ else 0) *
          tableHypergeomWeight (a ∘ Fin.succ) (fun y ↦ b y - k₀ y) k' :=
    tableHypergeomWeight_fin_succ a b hab _
  simp_rw [hterm, ← Finset.mul_sum]
  by_cases hk0_sum : ∑ y, k₀ y = a 0
  · by_cases hk0_le : ∀ y, k₀ y ≤ b y
    · have hab' : ∑ j : Fin d, (a ∘ Fin.succ) j = ∑ y : 𝒴, (b y - k₀ y) := by
        have h1 : a 0 + ∑ j : Fin d, a j.succ = ∑ y : 𝒴, b y := by
          simpa [Fin.sum_univ_succ] using hab
        have h2 : ∑ y : 𝒴, (k₀ y + (b y - k₀ y)) = ∑ y : 𝒴, b y :=
          Finset.sum_congr rfl fun y _ ↦ Nat.add_sub_of_le (hk0_le y)
        rw [Finset.sum_add_distrib, hk0_sum] at h2
        change ∑ j : Fin d, a j.succ = ∑ y : 𝒴, (b y - k₀ y); omega
      change _ * ∑ k' ∈ Fintype.piFinset (fun p : Fin d × 𝒴 ↦ Finset.Iic ((a ∘ Fin.succ) p.1)),
        tableHypergeomWeight (a ∘ Fin.succ) (fun y ↦ b y - k₀ y) k' = _
      rw [ih (a ∘ Fin.succ) (fun y ↦ b y - k₀ y) hab', mul_one]
    · have hw0 : multivariateHypergeometricWeight b k₀ = 0 :=
        not_not.mp fun hne ↦ hk0_le ((multivariateHypergeometricWeight_ne_zero_iff b k₀).mp hne)
      simp [hk0_sum, hw0]
  · simp [hk0_sum]

private lemma sum_tableHypergeomWeight_fin :
    ∀ (d : ℕ) {𝒴 : Type*} [Fintype 𝒴] [DecidableEq (Fin d × 𝒴)]
      (a : Fin d → ℕ) (b : 𝒴 → ℕ), ∑ i, a i = ∑ y, b y →
      ∑ k ∈ Fintype.piFinset (fun p : Fin d × 𝒴 ↦ Finset.Iic (a p.1)),
        tableHypergeomWeight a b k = 1
  | 0, 𝒴, _, _, a, b, hab => by
    have hb0 : ∀ y : 𝒴, b y = 0 := fun y ↦
      (Finset.sum_eq_zero_iff.mp (by simpa using hab.symm : ∑ y : 𝒴, b y = 0)) y (Finset.mem_univ y)
    let k₀ : Fin 0 × 𝒴 → ℕ := fun p ↦ Fin.elim0 p.1
    rw [Finset.sum_eq_single k₀ (fun k _ hne ↦ absurd (Subsingleton.elim k k₀) hne)
      (fun h ↦ absurd (Fintype.mem_piFinset.mpr fun p ↦ Fin.elim0 p.1) h),
      tableHypergeomWeight_def]
    have hvalid : (∀ x : Fin 0, ∑ y : 𝒴, k₀ (x, y) = a x) ∧
        (∀ y : 𝒴, ∑ x : Fin 0, k₀ (x, y) = b y) := ⟨fun x ↦ Fin.elim0 x, fun y ↦ by simp [hb0 y]⟩
    have hb_prod : ∏ y : 𝒴, ((b y).factorial : ℝ≥0∞) = 1 :=
      Finset.prod_eq_one fun y _ ↦ by simp [hb0 y]
    split_ifs; simp [hb_prod]
  | d + 1, 𝒴, _, _, a, b, hab => by
    classical
    have heq : ∑ k ∈ Fintype.piFinset (fun p : Fin (d + 1) × 𝒴 ↦ Finset.Iic (a p.1)),
        tableHypergeomWeight a b k =
        ∑ k₀ ∈ Fintype.piFinset (fun _ : 𝒴 ↦ Finset.Iic (a 0)),
          ∑ k' ∈ Fintype.piFinset (fun p : Fin d × 𝒴 ↦ Finset.Iic (a p.1.succ)),
            tableHypergeomWeight a b (fun p ↦ Fin.cases k₀ (fun j y ↦ k' (j, y)) p.1 p.2) := by
      convert sum_piFinset_fin_succ a (tableHypergeomWeight a b)
    rw [heq]
    simp_rw [sum_tail_tableHypergeomWeight_fin a b hab
      (fun a' b' hab' ↦ sum_tableHypergeomWeight_fin d a' b' hab'), ← Finset.sum_filter]
    have hfilt : (Fintype.piFinset (fun _ : 𝒴 ↦ Finset.Iic (a 0))).filter
        (fun k₀ ↦ ∑ y : 𝒴, k₀ y = a 0) = Finset.piAntidiag Finset.univ (a 0) := by
      ext k₀; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic,
        Finset.mem_piAntidiag]
      exact ⟨fun ⟨_, hs⟩ ↦ ⟨hs, fun _ _ ↦ Finset.mem_univ _⟩, fun ⟨hs, _⟩ ↦ ⟨fun y ↦
        (Finset.single_le_sum (f := k₀) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ y)).trans_eq hs, hs⟩⟩
    rw [hfilt]
    exact sum_multivariateHypergeometricWeight b (by rw [← hab, Fin.sum_univ_succ]; omega)

/-- The contingency-table hypergeometric weights over the bounding box sum to `1` whenever
`∑ x, a x = ∑ y, b y`. -/
theorem sum_tableHypergeomWeight {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]
    [DecidableEq 𝒳] [DecidableEq 𝒴]
    (a : 𝒳 → ℕ) (b : 𝒴 → ℕ) (hab : ∑ x, a x = ∑ y, b y) :
    ∑ k ∈ Fintype.piFinset (fun p : 𝒳 × 𝒴 ↦ Finset.Iic (a p.1)),
      tableHypergeomWeight a b k = 1 := by
  let e : 𝒳 ≃ Fin (Fintype.card 𝒳) := Fintype.equivFin 𝒳
  have h1 : (tableHypergeomMeasure a b) Set.univ =
      ∑ k ∈ Fintype.piFinset (fun p : 𝒳 × 𝒴 ↦ Finset.Iic (a p.1)),
        tableHypergeomWeight a b k := by rw [tableHypergeomMeasure_def, _root_.sum_apply]; simp
  have h2 : (tableHypergeomMeasure (a ∘ e.symm) b) Set.univ = 1 := by
    rw [tableHypergeomMeasure_def, _root_.sum_apply]
    simp only [_root_.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    convert sum_tableHypergeomWeight_fin (Fintype.card 𝒳) (a ∘ e.symm) b
      (by simpa [Equiv.sum_comp e.symm a] using hab)
  have huniv := congrArg (fun μ : Measure (Fin (Fintype.card 𝒳) × 𝒴 → ℕ) ↦ μ Set.univ)
    (map_comp_equiv_tableHypergeomMeasure e (Equiv.refl 𝒴) a b)
  rw [Measure.map_apply (Measurable.of_eval fun _ ↦ measurable_pi_apply _) MeasurableSet.univ,
    Set.preimage_univ, show b ∘ ⇑(Equiv.refl 𝒴).symm = b from rfl, h1, h2] at huniv
  exact huniv

/-- `tableHypergeomMeasure a b` is a probability measure whenever `∑ x, a x = ∑ y, b y`. -/
theorem isProbabilityMeasure_tableHypergeomMeasure {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]
    [DecidableEq 𝒳] [DecidableEq 𝒴]
    (a : 𝒳 → ℕ) (b : 𝒴 → ℕ) (hab : ∑ x, a x = ∑ y, b y) :
    IsProbabilityMeasure (tableHypergeomMeasure a b) := by
  rw [isProbabilityMeasure_iff, tableHypergeomMeasure_def, _root_.sum_apply]
  convert sum_tableHypergeomWeight a b hab using 1; simp

/-- `tableHypergeomMeasure a b` is a probability measure iff `∑ x, a x = ∑ y, b y`. -/
theorem isProbabilityMeasure_tableHypergeomMeasure_iff {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]
    [DecidableEq 𝒳] [DecidableEq 𝒴] (a : 𝒳 → ℕ) (b : 𝒴 → ℕ) :
    IsProbabilityMeasure (tableHypergeomMeasure a b) ↔ ∑ x, a x = ∑ y, b y :=
  ⟨fun h ↦ by
    by_contra hab; rw [tableHypergeomMeasure_eq_zero_of_ne hab] at h
    exact IsProbabilityMeasure.ne_zero (0 : Measure (𝒳 × 𝒴 → ℕ)) rfl,
    isProbabilityMeasure_tableHypergeomMeasure a b⟩

/-- `tableHypergeomMeasure a b` is concentrated almost everywhere on valid contingency tables. -/
theorem ae_tableHypergeomMeasure {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]
    [DecidableEq 𝒳] [DecidableEq 𝒴] (a : 𝒳 → ℕ) (b : 𝒴 → ℕ) :
    ∀ᵐ k ∂tableHypergeomMeasure a b,
      (∀ x, ∑ y, k (x, y) = a x) ∧ (∀ y, ∑ x, k (x, y) = b y) :=
  ae_iff_of_countable.mpr fun k hk ↦
    (validTable_iff a b k).mp ((tableHypergeomMeasure_singleton_ne_zero_iff a b k).mp hk)

/-! ### 4. Row, Column, Cell Marginals, and Conditional Tail Law -/

/-- Row `0` of `tableHypergeomMeasure a b` follows `multivariateHypergeometricMeasure b (a 0)`. -/
theorem map_row0_tableHypergeomMeasure {d : ℕ} {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    (a : Fin (d + 1) → ℕ) (b : 𝒴 → ℕ) (hab : ∑ i, a i = ∑ y, b y) :
    (tableHypergeomMeasure a b).map (fun k y ↦ k (0, y)) =
      multivariateHypergeometricMeasure b (a 0) := by
  apply Measure.ext_of_singleton; intro k₀
  rw [Measure.map_apply (Measurable.of_eval fun y ↦ measurable_pi_apply (0, y))
    (measurableSet_singleton k₀), tableHypergeomMeasure_def, _root_.sum_apply,
    multivariateHypergeometricMeasure_singleton]
  simp only [_root_.smul_apply, Measure.dirac_apply, Set.indicator, Pi.one_apply,
    Set.mem_preimage, Set.mem_singleton_iff, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [sum_piFinset_fin_succ a]
  classical
  have hfactor (k₀' : 𝒴 → ℕ) :
      ∑ k' ∈ Fintype.piFinset (fun p : Fin d × 𝒴 ↦ Finset.Iic (a p.1.succ)),
        (if (fun y ↦ Fin.cases k₀' (fun j y' ↦ k' (j, y')) (0 : Fin (d + 1)) y) = k₀ then
          tableHypergeomWeight a b (fun p ↦ Fin.cases k₀' (fun j y ↦ k' (j, y)) p.1 p.2) else 0) =
      if k₀' = k₀ then ∑ k' ∈ Fintype.piFinset (fun p : Fin d × 𝒴 ↦ Finset.Iic (a p.1.succ)),
        tableHypergeomWeight a b (fun p ↦ Fin.cases k₀ (fun j y ↦ k' (j, y)) p.1 p.2)
      else 0 := by by_cases he : k₀' = k₀ <;> simp [he]
  simp_rw [hfactor]
  by_cases hk0_mem : k₀ ∈ Fintype.piFinset (fun _ : 𝒴 ↦ Finset.Iic (a 0))
  · rw [Finset.sum_ite_eq' _ k₀ (fun _ ↦ _), ite_eq_left_iff.mpr (fun h ↦ absurd hk0_mem h)]
    exact sum_tail_tableHypergeomWeight_fin a b hab
      (fun a' b' hab' ↦ sum_tableHypergeomWeight_fin d a' b' hab') k₀
  · have hsum_ne : ∑ y, k₀ y ≠ a 0 := fun hsum ↦ hk0_mem <|
      Fintype.mem_piFinset.mpr fun y ↦ Finset.mem_Iic.mpr <|
        (Finset.single_le_sum (f := k₀) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ y)).trans_eq hsum
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsum_ne)]
    exact Finset.sum_eq_zero fun k₀' hk₀' ↦ by simp [show k₀' ≠ k₀ from fun h ↦ hk0_mem (h ▸ hk₀')]

/-- Any row `x` of `tableHypergeomMeasure a b` follows
`multivariateHypergeometricMeasure b (a x)`. -/
theorem map_row_tableHypergeomMeasure {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]
    [DecidableEq 𝒳] [DecidableEq 𝒴]
    (a : 𝒳 → ℕ) (b : 𝒴 → ℕ) (hab : ∑ x', a x' = ∑ y, b y) (x : 𝒳) :
    (tableHypergeomMeasure a b).map (fun k y ↦ k (x, y)) =
      multivariateHypergeometricMeasure b (a x) := by
  set d := Fintype.card 𝒳 - 1
  let e₀ := Fintype.equivFinOfCardEq (Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨x⟩)).symm
  let e : 𝒳 ≃ Fin (d + 1) := e₀.trans (Equiv.swap (e₀ x) 0)
  have he0 : e.symm 0 = x := by apply e.injective; simp [e]
  have hcomp := congrArg (Measure.map (fun k' y ↦ k' (0, y)))
    (map_comp_equiv_tableHypergeomMeasure e (Equiv.refl 𝒴) a b)
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    show b ∘ ⇑(Equiv.refl 𝒴).symm = b from rfl,
    map_row0_tableHypergeomMeasure (a ∘ e.symm) b (by simpa [Equiv.sum_comp e.symm a] using hab)]
      at hcomp
  simpa [Function.comp_def, he0] using hcomp

/-- Any column `y` of `tableHypergeomMeasure a b` follows
`multivariateHypergeometricMeasure a (b y)`. -/
theorem map_col_tableHypergeomMeasure {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]
    [DecidableEq 𝒳] [DecidableEq 𝒴]
    (a : 𝒳 → ℕ) (b : 𝒴 → ℕ) (hab : ∑ x, a x = ∑ y', b y') (y : 𝒴) :
    (tableHypergeomMeasure a b).map (fun k x ↦ k (x, y)) =
      multivariateHypergeometricMeasure a (b y) := by
  have hcomp := congrArg (Measure.map (fun k' x ↦ k' (y, x)))
    (map_transpose_tableHypergeomMeasure a b hab)
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    map_row_tableHypergeomMeasure b a hab.symm y] at hcomp
  simpa [Function.comp_def] using hcomp

/-- Given row `0` equal to `k₀`, the conditional law of rows `1..d` under
`tableHypergeomMeasure a b` is `tableHypergeomMeasure (a ∘ Fin.succ) (fun y ↦ b y - k₀ y)`. -/
theorem map_tail_cond_tableHypergeomMeasure {d : ℕ} {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    (a : Fin (d + 1) → ℕ) (b : 𝒴 → ℕ) (hab : ∑ i, a i = ∑ y, b y) (k₀ : 𝒴 → ℕ)
    (hpos : tableHypergeomMeasure a b {k | (fun y ↦ k (0, y)) = k₀} ≠ 0) :
    ((tableHypergeomMeasure a b)[| {k | (fun y ↦ k (0, y)) = k₀}]).map
        (fun k (p : Fin d × 𝒴) ↦ k (p.1.succ, p.2)) =
      tableHypergeomMeasure (a ∘ Fin.succ) (fun y ↦ b y - k₀ y) := by
  have heval : tableHypergeomMeasure a b {k | (fun y ↦ k (0, y)) = k₀} =
      multivariateHypergeometricMeasure b (a 0) {k₀} := by
    have h1 := congrArg (fun μ : Measure (𝒴 → ℕ) ↦ μ {k₀})
      (map_row0_tableHypergeomMeasure a b hab)
    rwa [Measure.map_apply (Measurable.of_eval fun y ↦ measurable_pi_apply (0, y))
      (measurableSet_singleton k₀)] at h1
  have hsupp := (multivariateHypergeometricMeasure_singleton_ne_zero_iff b (a 0) k₀).mp
    (heval ▸ hpos)
  apply Measure.ext_of_singleton; intro l
  rw [Measure.map_apply (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
    (measurableSet_singleton l), ProbabilityTheory.cond_apply (by measurability)]
  let kStar : Fin (d + 1) × 𝒴 → ℕ := fun p ↦ Fin.cases k₀ (fun j y ↦ l (j, y)) p.1 p.2
  have hinter : ({k : Fin (d + 1) × 𝒴 → ℕ | (fun y ↦ k (0, y)) = k₀} ∩
      (fun k (p : Fin d × 𝒴) ↦ k (p.1.succ, p.2)) ⁻¹' {l}) = {kStar} := by
    ext k; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun ⟨h0, htail⟩ ↦ funext fun ⟨x, y⟩ ↦ ?_, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩
    cases x using Fin.cases with
    | zero => simpa [kStar] using congrFun h0 y
    | succ j => simpa [kStar] using congrFun htail (j, y)
  rw [hinter, heval, multivariateHypergeometricMeasure_singleton,
    ite_eq_left_iff.mpr (fun h ↦ absurd hsupp.1 h), tableHypergeomMeasure_singleton,
    tableHypergeomMeasure_singleton, tableHypergeomWeight_fin_succ a b hab kStar,
    show (fun y ↦ kStar (0, y)) = k₀ from rfl,
    show (fun p : Fin d × 𝒴 ↦ kStar (p.1.succ, p.2)) = l from rfl,
    show (fun y ↦ b y - kStar (0, y)) = fun y ↦ b y - k₀ y from rfl,
    ite_eq_left_iff.mpr (fun h ↦ absurd hsupp.1 h), ← mul_assoc, ENNReal.inv_mul_cancel
      ((multivariateHypergeometricWeight_ne_zero_iff b k₀).mpr hsupp.2)
      (multivariateHypergeometricWeight_ne_top b k₀), one_mul]

/-- Every cell entry `k (x, y)` of `tableHypergeomMeasure a b` follows the scalar hypergeometric
law with parameters `(∑ x', a x', a x, b y)`. -/
theorem map_cell_tableHypergeomMeasure {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]
    [DecidableEq 𝒳] [DecidableEq 𝒴]
    (a : 𝒳 → ℕ) (b : 𝒴 → ℕ) (hab : ∑ x', a x' = ∑ y', b y') (x : 𝒳) (y : 𝒴) :
    (tableHypergeomMeasure a b).map (fun k ↦ k (x, y)) =
      hypergeometricMeasure (∑ x', a x') (a x) (b y) := by
  have hcomp := congrArg (Measure.map (fun r : 𝒳 → ℕ ↦ r x))
    (map_col_tableHypergeomMeasure a b hab y)
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    map_eval_multivariateHypergeometricMeasure a (b y) x] at hcomp
  simpa [Function.comp_def] using hcomp

end Papers.arxiv_2210_01516

end
