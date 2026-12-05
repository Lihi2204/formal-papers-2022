/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Gao, Nengkun Yu, "Sample optimal
   tomography of quantum Markov chains", arXiv:2209.02240, https://arxiv.org/abs/2209.02240,
   DOI: https://doi.org/10.1109/TIT.2025.3584694. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_02240.TomographyPacking

import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Full-Rank Sample Complexity Lower Bounds for State Tomography (Lemma 2.2)

This module proves the full-rank trace-distance lower bound `n ≥ Ω(d² / ε²)` and the full-rank
infidelity lower bound `n ≥ Ω(d² / δ)` of Lemma 2.2 (`HHJ`, Haah–Harrow–Ji–Wu–Yu 2016)
unconditionally under standard Lean axioms.

## Main results

* `Papers.arxiv_2209_02240.lemma_2_2_hhj_lower_trace`: `Ω(d² / ε²)` trace-distance lower bound.
* `Papers.arxiv_2209_02240.hhj_lower_infidelity_fullRank`: `Ω(d² / δ)` full-rank infidelity
  lower bound.
-/

namespace Papers.arxiv_2209_02240

open Matrix ComplexOrder Cslib.Quantum Cslib.Probability.PMF
open scoped MatrixOrder BigOperators Kronecker ComplexConjugate InnerProductSpace

public section

/-! ### Full-rank symmetric Rademacher packing (`Ω(d² / ε²)` and `Ω(d² / δ)`) -/

section FullRankLowerBound

/-- Upper-triangular pair index `{p : Fin d × Fin d // p.1 < p.2}`. -/
abbrev UpperPair (d : ℕ) := {p : Fin d × Fin d // p.1 < p.2}

/-- Sum over `Fin d × Fin d` restricted by `p.1 < p.2` equals the sum over `UpperPair d`. -/
theorem sum_upperPair_eq {d : ℕ} (f : UpperPair d → ℝ) :
    (∑ p : Fin d × Fin d, if h : p.1 < p.2 then f ⟨p, h⟩ else 0) =
      ∑ p : UpperPair d, f p := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun p : Fin d × Fin d =>
      p.1 < p.2))]
  · refine Finset.sum_bij (fun p hp => ⟨p, (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun q _ => ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩, rfl⟩)
      (fun p hp => by simp [(Finset.mem_filter.mp hp).2])
  · intro p _ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp [hp]

/-- Cardinality of `UpperPair d` is `d * (d - 1) / 2`. -/
theorem card_upperPair (d : ℕ) : Fintype.card (UpperPair d) = d * (d - 1) / 2 := by
  have h2 : 2 * Fintype.card (UpperPair d) = d * (d - 1) := by
    have hlt_gt : (Finset.univ.filter fun p : Fin d × Fin d => p.1 < p.2).card =
        (Finset.univ.filter fun p : Fin d × Fin d => p.2 < p.1).card := by
      refine Finset.card_bij (fun p _ => p.swap) ?_ (fun _ _ _ _ h => Prod.swap_injective h) ?_
      · intro p hp; simpa using hp
      · intro p hp; exact ⟨p.swap, by simpa using hp, Prod.swap_swap p⟩
    have hpart : (Finset.univ.filter fun p : Fin d × Fin d => p.1 < p.2).card +
        (Finset.univ.filter fun p : Fin d × Fin d => p.2 < p.1).card +
        (Finset.univ.filter fun p : Fin d × Fin d => p.1 = p.2).card = d * d := by
      have h1 : (Finset.univ.filter fun p : Fin d × Fin d => p.1 < p.2) ∪
          (Finset.univ.filter fun p : Fin d × Fin d => p.2 < p.1) ∪
          (Finset.univ.filter fun p : Fin d × Fin d => p.1 = p.2) = Finset.univ := by
        ext ⟨i, j⟩
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rcases lt_trichotomy i j with h | h | h
        · left; left; exact h
        · right; exact h
        · left; right; exact h
      have hd1 : Disjoint (Finset.univ.filter fun p : Fin d × Fin d => p.1 < p.2)
          (Finset.univ.filter fun p : Fin d × Fin d => p.2 < p.1) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hd2 : Disjoint ((Finset.univ.filter fun p : Fin d × Fin d => p.1 < p.2) ∪
            (Finset.univ.filter fun p : Fin d × Fin d => p.2 < p.1))
          (Finset.univ.filter fun p : Fin d × Fin d => p.1 = p.2) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        have heq := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with h | h
        · exact (ne_of_lt (Finset.mem_filter.mp h).2) heq
        · exact (ne_of_gt (Finset.mem_filter.mp h).2) heq
      rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, h1,
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    have hdiag : (Finset.univ.filter fun p : Fin d × Fin d => p.1 = p.2).card = d := by
      have heq : (Finset.univ.filter fun p : Fin d × Fin d => p.1 = p.2) =
          Finset.univ.image (fun i : Fin d => (i, i)) := by
        ext ⟨i, j⟩; simp [eq_comm]
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
        Finset.card_univ, Fintype.card_fin]
    have hcard_u : Fintype.card (UpperPair d) =
        (Finset.univ.filter fun p : Fin d × Fin d => p.1 < p.2).card := Fintype.card_subtype _
    rw [hcard_u]
    cases d with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      have hmul : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
      omega
  omega

/-- Symmetric zero-diagonal `±1` matrix from a sign vector `ε : UpperPair d → Bool`. -/
noncomputable def rademacherMatrix {d : ℕ} (ε : UpperPair d → Bool) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j =>
    if h : i < j then (if ε ⟨(i, j), h⟩ then (1 : ℂ) else -1)
    else if h' : j < i then (if ε ⟨(j, i), h'⟩ then (1 : ℂ) else -1)
    else 0

theorem rademacherMatrix_apply {d : ℕ} (ε : UpperPair d → Bool) (i j : Fin d) :
    rademacherMatrix ε i j =
      if h : i < j then (if ε ⟨(i, j), h⟩ then (1 : ℂ) else -1)
      else if h' : j < i then (if ε ⟨(j, i), h'⟩ then (1 : ℂ) else -1)
      else 0 := by rfl

theorem isHermitian_rademacherMatrix {d : ℕ} (ε : UpperPair d → Bool) :
    (rademacherMatrix ε).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, rademacherMatrix, of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · have hnot : ¬ j < i := not_lt.mpr h.le
    simp only [h, hnot, ↓reduceDIte]
    cases ε ⟨(i, j), h⟩ <;> simp
  · simp
  · have hnot : ¬ i < j := not_lt.mpr h.le
    simp only [h, hnot, ↓reduceDIte]
    cases ε ⟨(j, i), h⟩ <;> simp

theorem trace_rademacherMatrix {d : ℕ} (ε : UpperPair d → Bool) :
    (rademacherMatrix ε).trace = 0 := by
  simp [Matrix.trace, Matrix.diag_apply, rademacherMatrix]

private theorem hilbertSchmidtNorm_sq_rademacherMatrix_sub {d : ℕ}
    (ε₁ ε₂ : UpperPair d → Bool) :
    hilbertSchmidtNorm (rademacherMatrix ε₁ - rademacherMatrix ε₂) ^ 2 =
      8 * ((Finset.univ.filter fun p : UpperPair d => ε₁ p ≠ ε₂ p).card : ℝ) := by
  rw [hilbertSchmidtNorm_sq]
  have hH : (rademacherMatrix ε₁ - rademacherMatrix ε₂)ᴴ =
      rademacherMatrix ε₁ - rademacherMatrix ε₂ := by
    rw [conjTranspose_sub, (isHermitian_rademacherMatrix ε₁).eq,
      (isHermitian_rademacherMatrix ε₂).eq]
  rw [hH]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply,
    rademacherMatrix, of_apply, Complex.re_sum]
  have hterm : ∀ i j : Fin d,
      (((if h : i < j then if ε₁ ⟨(i, j), h⟩ then (1 : ℂ) else -1
          else if h' : j < i then if ε₁ ⟨(j, i), h'⟩ then 1 else -1 else 0) -
        (if h : i < j then if ε₂ ⟨(i, j), h⟩ then (1 : ℂ) else -1
          else if h' : j < i then if ε₂ ⟨(j, i), h'⟩ then 1 else -1 else 0)) *
       ((if h : j < i then if ε₁ ⟨(j, i), h⟩ then (1 : ℂ) else -1
          else if h' : i < j then if ε₁ ⟨(i, j), h'⟩ then 1 else -1 else 0) -
        (if h : j < i then if ε₂ ⟨(j, i), h⟩ then (1 : ℂ) else -1
          else if h' : i < j then if ε₂ ⟨(i, j), h'⟩ then 1 else -1 else 0))).re =
      if h : i < j then (if ε₁ ⟨(i, j), h⟩ ≠ ε₂ ⟨(i, j), h⟩ then (4 : ℝ) else 0)
      else if h' : j < i then (if ε₁ ⟨(j, i), h'⟩ ≠ ε₂ ⟨(j, i), h'⟩ then (4 : ℝ) else 0)
      else 0 := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · have hnot : ¬ j < i := not_lt.mpr h.le
      simp only [h, hnot, ↓reduceDIte]
      cases h1 : ε₁ ⟨(i, j), h⟩ <;> cases h2 : ε₂ ⟨(i, j), h⟩ <;> norm_num
    · simp
    · have hnot : ¬ i < j := not_lt.mpr h.le
      simp only [h, hnot, ↓reduceDIte]
      cases h1 : ε₁ ⟨(j, i), h⟩ <;> cases h2 : ε₂ ⟨(j, i), h⟩ <;> norm_num
  simp_rw [hterm]
  have hsplit : ∑ i : Fin d, ∑ j : Fin d,
      (if h : i < j then (if ε₁ ⟨(i, j), h⟩ ≠ ε₂ ⟨(i, j), h⟩ then (4 : ℝ) else 0)
        else if h' : j < i then (if ε₁ ⟨(j, i), h'⟩ ≠ ε₂ ⟨(j, i), h'⟩ then (4 : ℝ) else 0)
        else 0) =
      (∑ p : UpperPair d, if ε₁ p ≠ ε₂ p then (4 : ℝ) else 0) +
      (∑ p : UpperPair d, if ε₁ p ≠ ε₂ p then (4 : ℝ) else 0) := by
    rw [← Fintype.sum_prod_type']
    have hsplit_pair : ∀ p : Fin d × Fin d,
        (if h : p.1 < p.2 then (if ε₁ ⟨(p.1, p.2), h⟩ ≠ ε₂ ⟨(p.1, p.2), h⟩ then (4 : ℝ) else 0)
          else if h' : p.2 < p.1 then
            (if ε₁ ⟨(p.2, p.1), h'⟩ ≠ ε₂ ⟨(p.2, p.1), h'⟩ then (4 : ℝ) else 0)
          else 0) =
        (if h : p.1 < p.2 then (if ε₁ ⟨p, h⟩ ≠ ε₂ ⟨p, h⟩ then (4 : ℝ) else 0) else 0) +
        (if h' : p.2 < p.1 then (if ε₁ ⟨p.swap, h'⟩ ≠ ε₂ ⟨p.swap, h'⟩ then (4 : ℝ) else 0)
          else 0) := by
      rintro ⟨i, j⟩
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, not_lt.mpr h.le]
      · simp
      · simp [h, not_lt.mpr h.le]
    simp_rw [hsplit_pair, Finset.sum_add_distrib]
    congr 1
    · exact sum_upperPair_eq fun p => if ε₁ p ≠ ε₂ p then (4 : ℝ) else 0
    · rw [← Equiv.sum_comp (Equiv.prodComm (Fin d) (Fin d))]
      exact sum_upperPair_eq fun p => if ε₁ p ≠ ε₂ p then (4 : ℝ) else 0
  rw [hsplit, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
  ring

/-- Quadratic form of `rademacherMatrix ε` on `u : EuclideanSpace ℂ (Fin d)` equals
`∑ p : UpperPair d, (if ε p then 1 else -1) * (2 * (star (u p.1.1) * u p.1.2).re)`. -/
private theorem quadForm_rademacherMatrix {d : ℕ} (ε : UpperPair d → Bool)
    (u : EuclideanSpace ℂ (Fin d)) :
    (star (u : Fin d → ℂ) ⬝ᵥ (rademacherMatrix ε *ᵥ (u : Fin d → ℂ))).re =
      ∑ p : UpperPair d,
        (if ε p then (1 : ℝ) else -1) * (2 * (star (u p.1.1) * u p.1.2).re) := by
  simp only [dotProduct, Matrix.mulVec, rademacherMatrix, of_apply, Finset.mul_sum, Complex.re_sum,
    Pi.star_apply]
  rw [← Fintype.sum_prod_type']
  have hterm : ∀ p : Fin d × Fin d,
      (star (u p.1) *
        ((if h : p.1 < p.2 then if ε ⟨(p.1, p.2), h⟩ then (1 : ℂ) else -1
          else if h' : p.2 < p.1 then if ε ⟨(p.2, p.1), h'⟩ then 1 else -1 else 0) * u p.2)).re =
      (if h : p.1 < p.2 then
        (if ε ⟨p, h⟩ then (1 : ℝ) else -1) * (star (u p.1) * u p.2).re else 0) +
      (if h' : p.2 < p.1 then
        (if ε ⟨p.swap, h'⟩ then (1 : ℝ) else -1) * (star (u p.2) * u p.1).re else 0) := by
    rintro ⟨i, j⟩
    rcases lt_trichotomy i j with h | rfl | h
    · have hnot : ¬ j < i := not_lt.mpr h.le
      simp only [h, hnot, ↓reduceDIte, add_zero]
      cases ε ⟨(i, j), h⟩ <;> simp
    · simp
    · have hnot : ¬ i < j := not_lt.mpr h.le
      simp only [h, hnot, ↓reduceDIte, zero_add, Prod.swap_prod_mk]
      split_ifs <;> simp <;> ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 : (∑ p : Fin d × Fin d, if h : p.1 < p.2 then
        (if ε ⟨p, h⟩ then (1 : ℝ) else -1) * (star (u p.1) * u p.2).re else 0) =
      ∑ p : UpperPair d, (if ε p then (1 : ℝ) else -1) * (star (u p.1.1) * u p.1.2).re :=
    sum_upperPair_eq fun p => (if ε p then (1 : ℝ) else -1) * (star (u p.1.1) * u p.1.2).re
  have h2 : (∑ p : Fin d × Fin d, if h' : p.2 < p.1 then
        (if ε ⟨p.swap, h'⟩ then (1 : ℝ) else -1) * (star (u p.2) * u p.1).re else 0) =
      ∑ p : UpperPair d, (if ε p then (1 : ℝ) else -1) * (star (u p.1.1) * u p.1.2).re := by
    rw [← Equiv.sum_comp (Equiv.prodComm (Fin d) (Fin d))]
    exact sum_upperPair_eq fun p => (if ε p then (1 : ℝ) else -1) * (star (u p.1.1) * u p.1.2).re
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => by ring

/-- **Hermitian operator-norm bound via `1/4`-net**: if `A` is Hermitian and
`|Re ⟨u | A | u⟩| ≤ M` on a `1/4`-net `𝒩` of the closed unit ball, then every eigenvalue of `A`
satisfies `|hA.eigenvalues i| ≤ 2 M` (and hence `|Re ⟨v | A | v⟩| ≤ 2 M * ‖v‖²` for all `v`). -/
private theorem hermitian_eigenvalues_le_of_quarter_net {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    {𝒩 : Finset (EuclideanSpace ℂ (Fin d))}
    (h𝒩_ball : ∀ u ∈ 𝒩, ‖u‖ ≤ 1)
    (h𝒩_cov : ∀ v : EuclideanSpace ℂ (Fin d), ‖v‖ ≤ 1 → ∃ u ∈ 𝒩, ‖v - u‖ ≤ 1 / 4)
    {M : ℝ}
    (hM : ∀ u ∈ 𝒩, |(star (u : Fin d → ℂ) ⬝ᵥ (A *ᵥ (u : Fin d → ℂ))).re| ≤ M) :
    ∀ i : Fin d, |hA.eigenvalues i| ≤ 2 * M := by
  by_cases hd : d = 0
  · subst hd; intro i; exact i.elim0
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, Nat.pos_of_ne_zero hd⟩, Finset.mem_univ _⟩
  let Λ : ℝ := Finset.sup' Finset.univ hne (fun i : Fin d => |hA.eigenvalues i|)
  have hΛ_ge : ∀ i : Fin d, |hA.eigenvalues i| ≤ Λ := fun i =>
    Finset.le_sup' (fun j : Fin d => |hA.eigenvalues j|) (Finset.mem_univ i)
  have hΛ_nn : 0 ≤ Λ := (abs_nonneg _).trans (hΛ_ge ⟨0, Nat.pos_of_ne_zero hd⟩)
  -- Helper: |⟪x, toEuclideanLin A y⟫| ≤ Λ * ‖x‖ * ‖y‖ via spectral decomposition
  have hbilin : ∀ x y : EuclideanSpace ℂ (Fin d),
      ‖⟪x, A.toEuclideanLin y⟫_ℂ‖ ≤ Λ * ‖x‖ * ‖y‖ := by
    intro x y
    let b := hA.eigenvectorBasis
    have hAx : A.toEuclideanLin y =
        ∑ i : Fin d, ((hA.eigenvalues i : ℂ) * b.repr y i) • b i := by
      have hy : y = ∑ i : Fin d, b.repr y i • b i := (b.sum_repr y).symm
      conv_lhs => rw [hy]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hA.toEuclideanLin_eigenvectorBasis i, smul_smul, mul_comm]; rfl
    have hnorm_Ay : ‖A.toEuclideanLin y‖ ≤ Λ * ‖y‖ := by
      have hsq : ‖A.toEuclideanLin y‖ ^ 2 ≤ (Λ * ‖y‖) ^ 2 := by
        rw [← b.repr.norm_map (A.toEuclideanLin y), EuclideanSpace.norm_sq_eq, hAx]
        have hcoord : ∀ i : Fin d,
            ‖b.repr (∑ j : Fin d, ((hA.eigenvalues j : ℂ) * b.repr y j) • b j) i‖ ^ 2 =
            |hA.eigenvalues i| ^ 2 * ‖b.repr y i‖ ^ 2 := by
          intro i
          rw [b.repr_apply_apply, inner_sum]
          have hterm : ∀ j : Fin d,
              ⟪b i, ((hA.eigenvalues j : ℂ) * b.repr y j) • b j⟫_ℂ =
              if i = j then (hA.eigenvalues i : ℂ) * b.repr y i else 0 := by
            intro j
            rw [inner_smul_right]
            by_cases hij : i = j
            · subst hij; rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
            · rw [b.orthonormal.2 hij]; simp [hij]
          simp_rw [hterm]
          simp [Complex.norm_real, Real.norm_eq_abs, mul_pow]
        simp_rw [hcoord]
        have hle : ∑ i : Fin d, |hA.eigenvalues i| ^ 2 * ‖b.repr y i‖ ^ 2 ≤
            ∑ i : Fin d, Λ ^ 2 * ‖b.repr y i‖ ^ 2 :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hΛ_ge i) 2) (sq_nonneg _)
        rw [← Finset.mul_sum] at hle
        have hparseval : ∑ i : Fin d, ‖b.repr y i‖ ^ 2 = ‖y‖ ^ 2 := by
          rw [← EuclideanSpace.norm_sq_eq (b.repr y), b.repr.norm_map y]
        rw [hparseval, ← mul_pow] at hle
        exact hle
      nlinarith [norm_nonneg (A.toEuclideanLin y), mul_nonneg hΛ_nn (norm_nonneg y)]
    calc ‖⟪x, A.toEuclideanLin y⟫_ℂ‖
        ≤ ‖x‖ * ‖A.toEuclideanLin y‖ := norm_inner_le_norm x (A.toEuclideanLin y)
      _ ≤ ‖x‖ * (Λ * ‖y‖) := mul_le_mul_of_nonneg_left hnorm_Ay (norm_nonneg x)
      _ = Λ * ‖x‖ * ‖y‖ := by ring
  -- Inner product equals dotProduct
  have hinner_eq : ∀ u : EuclideanSpace ℂ (Fin d),
      (⟪u, A.toEuclideanLin u⟫_ℂ).re =
        (star (u : Fin d → ℂ) ⬝ᵥ (A *ᵥ (u : Fin d → ℂ))).re := by
    intro u
    congr 1
    rw [PiLp.inner_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply, mul_comm]
    rfl
  -- Pick i₀ achieving Λ = |hA.eigenvalues i₀|
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne (fun i : Fin d => |hA.eigenvalues i|)
  let v₀ : EuclideanSpace ℂ (Fin d) := hA.eigenvectorBasis i₀
  have hv₀_norm : ‖v₀‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i₀
  obtain ⟨u, hu𝒩, hvu⟩ := h𝒩_cov v₀ hv₀_norm.le
  have hval_v₀ : |(⟪v₀, A.toEuclideanLin v₀⟫_ℂ).re| = Λ := by
    have heig : A.toEuclideanLin v₀ = (hA.eigenvalues i₀ : ℂ) • v₀ :=
      hA.toEuclideanLin_eigenvectorBasis i₀
    rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K, hv₀_norm]
    simpa [Λ] using hi₀.symm
  have hdiff : |(⟪v₀, A.toEuclideanLin v₀⟫_ℂ).re - (⟪u, A.toEuclideanLin u⟫_ℂ).re| ≤
      (1 / 2) * Λ := by
    have hsplit : ⟪v₀, A.toEuclideanLin v₀⟫_ℂ - ⟪u, A.toEuclideanLin u⟫_ℂ =
        ⟪v₀ - u, A.toEuclideanLin v₀⟫_ℂ + ⟪u, A.toEuclideanLin (v₀ - u)⟫_ℂ := by
      rw [inner_sub_left, map_sub, inner_sub_right]; ring
    calc |(⟪v₀, A.toEuclideanLin v₀⟫_ℂ).re - (⟪u, A.toEuclideanLin u⟫_ℂ).re|
        = |(⟪v₀, A.toEuclideanLin v₀⟫_ℂ - ⟪u, A.toEuclideanLin u⟫_ℂ).re| := by rw [Complex.sub_re]
      _ ≤ ‖⟪v₀, A.toEuclideanLin v₀⟫_ℂ - ⟪u, A.toEuclideanLin u⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ = ‖⟪v₀ - u, A.toEuclideanLin v₀⟫_ℂ + ⟪u, A.toEuclideanLin (v₀ - u)⟫_ℂ‖ := by rw [hsplit]
      _ ≤ ‖⟪v₀ - u, A.toEuclideanLin v₀⟫_ℂ‖ + ‖⟪u, A.toEuclideanLin (v₀ - u)⟫_ℂ‖ := norm_add_le _ _
      _ ≤ Λ * ‖v₀ - u‖ * ‖v₀‖ + Λ * ‖u‖ * ‖v₀ - u‖ :=
          add_le_add (hbilin (v₀ - u) v₀) (hbilin u (v₀ - u))
      _ ≤ Λ * (1 / 4) * 1 + Λ * 1 * (1 / 4) := by
          have h1 : Λ * ‖v₀ - u‖ * ‖v₀‖ ≤ Λ * (1 / 4) * 1 := by
            rw [hv₀_norm, mul_one, mul_one]; exact mul_le_mul_of_nonneg_left hvu hΛ_nn
          have h2 : Λ * ‖u‖ * ‖v₀ - u‖ ≤ Λ * 1 * (1 / 4) := by
            have ha := mul_le_mul_of_nonneg_left (h𝒩_ball u hu𝒩) hΛ_nn
            have hb := mul_le_mul_of_nonneg_left hvu (mul_nonneg hΛ_nn (norm_nonneg u))
            calc Λ * ‖u‖ * ‖v₀ - u‖ ≤ Λ * ‖u‖ * (1 / 4) := hb
              _ ≤ Λ * 1 * (1 / 4) := mul_le_mul_of_nonneg_right ha (by norm_num)
          linarith
      _ = (1 / 2) * Λ := by ring
  have hΛ_le : Λ ≤ 2 * M := by
    have huM : |(⟪u, A.toEuclideanLin u⟫_ℂ).re| ≤ M := by
      rw [hinner_eq u]; exact hM u hu𝒩
    have htri : Λ ≤ |(⟪v₀, A.toEuclideanLin v₀⟫_ℂ).re - (⟪u, A.toEuclideanLin u⟫_ℂ).re| +
        |(⟪u, A.toEuclideanLin u⟫_ℂ).re| := by
      rw [← hval_v₀]
      have := abs_sub_abs_le_abs_sub (⟪v₀, A.toEuclideanLin v₀⟫_ℂ).re
        (⟪u, A.toEuclideanLin u⟫_ℂ).re
      linarith
    linarith
  intro i
  exact (hΛ_ge i).trans hΛ_le

/-- **Existence of a dense set of bounded-norm symmetric Rademacher matrices**: for `d ≥ 2`, at
least `99/100` of all `2^{d(d-1)/2}` symmetric `±1` matrices `A` satisfy `|λ_i(A)| ≤ 12 √d`. -/
theorem exists_rademacher_good_set (d : ℕ) (hd : 2 ≤ d) :
    let m := Fintype.card (UpperPair d)
    ∃ 𝒢 : Finset (UpperPair d → Bool),
      99 * 2 ^ m ≤ 100 * 𝒢.card ∧
      ∀ ε ∈ 𝒢, ∀ i : Fin d, |(isHermitian_rademacherMatrix ε).eigenvalues i| ≤
        12 * Real.sqrt d := by
  classical
  intro m
  obtain ⟨𝒩, h𝒩_ball, h𝒩_cov, h𝒩_card⟩ := exists_unitBall_quarter_net d (by omega)
  let s : ℝ := 6 * Real.sqrt (d : ℝ)
  let badFor : EuclideanSpace ℂ (Fin d) → Finset (UpperPair d → Bool) := fun u =>
    Finset.univ.filter fun ε =>
      s ≤ |(star (u : Fin d → ℂ) ⬝ᵥ (rademacherMatrix ε *ᵥ (u : Fin d → ℂ))).re|
  let bad : Finset (UpperPair d → Bool) := 𝒩.biUnion badFor
  let 𝒢 : Finset (UpperPair d → Bool) := Finset.univ \ bad
  -- Bound |badFor u| ≤ 2 * 2^m * exp(-9 d) for every u ∈ 𝒩
  have hbad_u : ∀ u ∈ 𝒩, ((badFor u).card : ℝ) ≤ 2 * (2 : ℝ) ^ m * Real.exp (-9 * (d : ℝ)) := by
    intro u hu
    let ePair : UpperPair d ≃ Fin m := Fintype.equivFin (UpperPair d)
    let a : Fin m → ℝ := fun k =>
      2 * (star (u (ePair.symm k).1.1) * u (ePair.symm k).1.2).re
    have ha_sq : ∑ k : Fin m, (a k) ^ 2 ≤ 2 := by
      have h1 : ∑ k : Fin m, (a k) ^ 2 =
          ∑ p : UpperPair d, (2 * (star (u p.1.1) * u p.1.2).re) ^ 2 :=
        (ePair.symm.sum_comp fun p : UpperPair d => (2 * (star (u p.1.1) * u p.1.2).re) ^ 2)
      rw [h1]
      have h2 : ∑ p : UpperPair d, (2 * (star (u p.1.1) * u p.1.2).re) ^ 2 ≤
          4 * ∑ p : UpperPair d, ‖u p.1.1‖ ^ 2 * ‖u p.1.2‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun p _ => ?_
        have hre : |(star (u p.1.1) * u p.1.2).re| ≤ ‖u p.1.1‖ * ‖u p.1.2‖ := by
          calc |(star (u p.1.1) * u p.1.2).re|
              ≤ ‖star (u p.1.1) * u p.1.2‖ := Complex.abs_re_le_norm _
            _ = ‖u p.1.1‖ * ‖u p.1.2‖ := by rw [norm_mul, norm_star]
        have hsq : ((star (u p.1.1) * u p.1.2).re) ^ 2 ≤ (‖u p.1.1‖ * ‖u p.1.2‖) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre 2
        nlinarith
      have h3 : 2 * ∑ p : UpperPair d, ‖u p.1.1‖ ^ 2 * ‖u p.1.2‖ ^ 2 ≤
          (∑ i : Fin d, ‖u i‖ ^ 2) ^ 2 := by
        have hsq_exp : (∑ i : Fin d, ‖u i‖ ^ 2) ^ 2 =
            ∑ i : Fin d, ∑ j : Fin d, ‖u i‖ ^ 2 * ‖u j‖ ^ 2 := by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => Finset.mul_sum ..
        rw [hsq_exp, ← Fintype.sum_prod_type']
        have hlt_gt : ∑ p : Fin d × Fin d, (if p.1 < p.2 then ‖u p.1‖ ^ 2 * ‖u p.2‖ ^ 2 else 0) +
            ∑ p : Fin d × Fin d, (if p.2 < p.1 then ‖u p.1‖ ^ 2 * ‖u p.2‖ ^ 2 else 0) ≤
            ∑ p : Fin d × Fin d, ‖u p.1‖ ^ 2 * ‖u p.2‖ ^ 2 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun ⟨i, j⟩ _ => ?_
          rcases lt_trichotomy i j with h | rfl | h
          · simp [h, not_lt.mpr h.le]
          · simp only [lt_self_iff_false, ↓reduceIte, add_zero]; positivity
          · simp [h, not_lt.mpr h.le]
        have hsym : ∑ p : Fin d × Fin d, (if p.2 < p.1 then ‖u p.1‖ ^ 2 * ‖u p.2‖ ^ 2 else 0) =
            ∑ p : Fin d × Fin d, (if p.1 < p.2 then ‖u p.1‖ ^ 2 * ‖u p.2‖ ^ 2 else 0) := by
          refine (Equiv.sum_comp (Equiv.prodComm (Fin d) (Fin d)) _).symm.trans ?_
          refine Finset.sum_congr rfl fun ⟨i, j⟩ _ => by simp [mul_comm]
        have hsub_sum : ∑ p : Fin d × Fin d, (if p.1 < p.2 then ‖u p.1‖ ^ 2 * ‖u p.2‖ ^ 2 else 0) =
            ∑ p : UpperPair d, ‖u p.1.1‖ ^ 2 * ‖u p.1.2‖ ^ 2 := by
          rw [← sum_upperPair_eq (fun p : UpperPair d => ‖u p.1.1‖ ^ 2 * ‖u p.1.2‖ ^ 2)]
          simp [dite_eq_ite]
        linarith
      have hu_sq : ∑ i : Fin d, ‖u i‖ ^ 2 ≤ 1 := by
        have hnorm := EuclideanSpace.norm_sq_eq u
        have hu1 := h𝒩_ball u hu
        have : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
        simpa [Real.norm_eq_abs, sq_abs] using hnorm ▸ this
      have hu_nn : 0 ≤ ∑ i : Fin d, ‖u i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith
    have hcard_eq : (badFor u).card =
        (Finset.univ.filter fun δ : Fin m → Bool =>
          s ≤ |∑ k : Fin m, (if δ k then (1 : ℝ) else -1) * a k|).card := by
      refine Finset.card_bij (fun ε _ k => ε (ePair.symm k)) ?_ ?_ ?_
      · intro ε hε
        simp only [badFor, Finset.mem_filter, Finset.mem_univ, true_and] at hε ⊢
        rw [quadForm_rademacherMatrix] at hε
        have hsum : ∑ k : Fin m, (if ε (ePair.symm k) then (1 : ℝ) else -1) * a k =
            ∑ p : UpperPair d,
              (if ε p then (1 : ℝ) else -1) * (2 * (star (u p.1.1) * u p.1.2).re) :=
          ePair.symm.sum_comp fun p =>
            (if ε p then (1 : ℝ) else -1) * (2 * (star (u p.1.1) * u p.1.2).re)
        rwa [hsum]
      · intro ε₁ _ ε₂ _ h; funext p; simpa using congrFun h (ePair p)
      · intro δ hδ
        refine ⟨fun p => δ (ePair p), ?_, by funext k; simp⟩
        simp only [badFor, Finset.mem_filter, Finset.mem_univ, true_and] at hδ ⊢
        rw [quadForm_rademacherMatrix]
        have hsum : ∑ p : UpperPair d,
            (if δ (ePair p) then (1 : ℝ) else -1) * (2 * (star (u p.1.1) * u p.1.2).re) =
            ∑ k : Fin m, (if δ k then (1 : ℝ) else -1) * a k :=
          (ePair.symm.sum_comp fun p =>
            (if δ (ePair p) then (1 : ℝ) else -1) * (2 * (star (u p.1.1) * u p.1.2).re)).symm.trans
            (Finset.sum_congr rfl fun k _ => by simp [a])
        rwa [hsum]
    rw [hcard_eq]
    have hhoeff := rademacher_hoeffding_card a ha_sq (by norm_num : (0 : ℝ) < 2)
      (by positivity : 0 ≤ s)
    have hs_sq : - s ^ 2 / (2 * 2) = -9 * (d : ℝ) := by
      simp only [s, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring
    rwa [hs_sq] at hhoeff
  -- Union bound over 𝒩: |bad| ≤ 9^(2d) * 2 * 2^m * exp(-9 d) ≤ (1/100) * 2^m
  have hbad_le : 100 * bad.card ≤ 2 ^ m := by
    have hbad_real : (bad.card : ℝ) ≤
      (𝒩.card : ℝ) * (2 * (2 : ℝ) ^ m * Real.exp (-9 * (d : ℝ))) := by
      have h1 : (bad.card : ℝ) ≤ ∑ u ∈ 𝒩, ((badFor u).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      calc (bad.card : ℝ) ≤ ∑ u ∈ 𝒩, ((badFor u).card : ℝ) := h1
        _ ≤ ∑ _u ∈ 𝒩, (2 * (2 : ℝ) ^ m * Real.exp (-9 * (d : ℝ))) :=
            Finset.sum_le_sum fun u hu => hbad_u u hu
        _ = (𝒩.card : ℝ) * (2 * (2 : ℝ) ^ m * Real.exp (-9 * (d : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have h9e : (9 : ℝ) ^ (2 * d) * Real.exp (-9 * (d : ℝ)) ≤ 1 / 200 := by
      have he9 : (9 : ℝ) ^ 2 * Real.exp (-9) ≤ 1 / 80 := by
        -- e > 2.7 → e^9 > 7625 > 6480 = 80 * 81
        have he2 : (2.7 : ℝ) < Real.exp 1 := by
          have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
          simp [Finset.sum_range_succ, Nat.factorial] at hsum
          linarith
        have he9_gt : (6480 : ℝ) ≤ Real.exp 9 := by
          have hpow : (2.7 : ℝ) ^ 9 ≤ (Real.exp 1) ^ 9 := pow_le_pow_left₀ (by norm_num) he2.le 9
          rw [← Real.exp_nat_mul] at hpow
          norm_num at hpow ⊢
          linarith
        have hpos : (0 : ℝ) < Real.exp 9 := Real.exp_pos 9
        rw [Real.exp_neg]
        have : (9 : ℝ) ^ 2 * (Real.exp 9)⁻¹ ≤ (81 : ℝ) * (6480 : ℝ)⁻¹ := by
          have hinv : (Real.exp 9)⁻¹ ≤ (6480 : ℝ)⁻¹ :=
            inv_anti₀ (by norm_num) he9_gt
          nlinarith
        linarith
      have hpow_eq : (9 : ℝ) ^ (2 * d) * Real.exp (-9 * (d : ℝ)) =
          ((9 : ℝ) ^ 2 * Real.exp (-9)) ^ d := by
        rw [mul_pow, pow_mul, ← Real.exp_nat_mul]
        congr 2; ring
      rw [hpow_eq]
      calc ((9 : ℝ) ^ 2 * Real.exp (-9)) ^ d
          ≤ ((1 : ℝ) / 80) ^ d := pow_le_pow_left₀ (by positivity) he9 d
        _ ≤ ((1 : ℝ) / 80) ^ 2 := pow_le_pow_of_le_one (by positivity) (by norm_num) hd
        _ ≤ 1 / 200 := by norm_num
    have h100 : 100 * (bad.card : ℝ) ≤ (2 : ℝ) ^ m := by
      have hNc : (𝒩.card : ℝ) ≤ (9 : ℝ) ^ (2 * d) := by exact_mod_cast h𝒩_card
      calc 100 * (bad.card : ℝ)
          ≤ 100 * ((9 : ℝ) ^ (2 * d) * (2 * (2 : ℝ) ^ m * Real.exp (-9 * (d : ℝ)))) := by
            have h1 := mul_le_mul_of_nonneg_right hNc (by positivity : (0 : ℝ) ≤
              2 * (2 : ℝ) ^ m * Real.exp (-9 * (d : ℝ)))
            linarith [hbad_real, h1]
        _ = 200 * ((9 : ℝ) ^ (2 * d) * Real.exp (-9 * (d : ℝ))) * (2 : ℝ) ^ m := by ring
        _ ≤ 200 * (1 / 200) * (2 : ℝ) ^ m := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m]
        _ = (2 : ℝ) ^ m := by ring
    exact_mod_cast h100
  refine ⟨𝒢, ?_, ?_⟩
  · have htot : 𝒢.card + bad.card = 2 ^ m := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ bad)
      simpa [𝒢, Fintype.card_fun, Fintype.card_bool, m] using h1
    omega
  · intro ε hε i
    have hnot : ε ∉ bad := (Finset.mem_sdiff.mp hε).2
    have hnet : ∀ u ∈ 𝒩,
        |(star (u : Fin d → ℂ) ⬝ᵥ (rademacherMatrix ε *ᵥ (u : Fin d → ℂ))).re| ≤ s := by
      intro u hu
      by_contra hgt
      push Not at hgt
      apply hnot
      exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt.le⟩⟩
    have heig := hermitian_eigenvalues_le_of_quarter_net (isHermitian_rademacherMatrix ε)
      h𝒩_ball h𝒩_cov hnet i
    simpa [s, show (2 : ℝ) * (6 * Real.sqrt (d : ℝ)) = 12 * Real.sqrt (d : ℝ) by ring] using heig

/-- For any density matrix `ρ` on `Fin d` (`d ≥ 1`),
`(Real.log 2) * (log₂ d - vonNeumannEntropy ρ) ≤ d * Tr(ρ²) - 1`. -/
private theorem log_card_sub_vonNeumannEntropy_le {d : ℕ} (hd : 1 ≤ d)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ) :
    Real.log 2 * (Real.logb 2 (d : ℝ) - vonNeumannEntropy ρ) ≤
      (d : ℝ) * (ρ * ρ).trace.re - 1 := by
  have hH := hρ.posSemidef.isHermitian
  have hdiag : ρ = (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
      Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
      (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
    simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using hH.spectral_theorem
  set U := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have hUu : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hsum_eig : ∑ i : Fin d, hH.eigenvalues i = 1 := by
    have htr : ρ.trace = ∑ i : Fin d, (hH.eigenvalues i : ℂ) := by
      conv_lhs => rw [hdiag]
      rw [Matrix.trace_mul_cycle, hUu, Matrix.one_mul]
      simp [Matrix.trace, Matrix.diag_apply]
    have h1 := congrArg Complex.re htr
    simpa [hρ.trace_eq_one] using h1.symm
  have hsum_sq : ∑ i : Fin d, (hH.eigenvalues i) ^ 2 = (ρ * ρ).trace.re := by
    have hsq : ρ * ρ = U * (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
        Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))) * Uᴴ := by
      conv_lhs => rw [hdiag]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hUu, Matrix.one_mul]
    have hspec : (ρ * ρ).trace.re = ∑ i : Fin d, (hH.eigenvalues i) ^ 2 := by
      rw [hsq, Matrix.trace_mul_cycle, hUu, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
      simp [Matrix.trace, Matrix.diag_apply, sq]
    exact hspec.symm
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [vonNeumannEntropy_eq_sum_eigenvalues hH, Real.logb, mul_sub,
    mul_div_cancel₀ _ hlog2.ne', mul_div_cancel₀ _ hlog2.ne']
  have hlhs : Real.log (d : ℝ) - ∑ i : Fin d, Real.negMulLog (hH.eigenvalues i) =
      ∑ i : Fin d, hH.eigenvalues i * Real.log ((d : ℝ) * hH.eigenvalues i) := by
    have h1 : Real.log (d : ℝ) = ∑ i : Fin d, hH.eigenvalues i * Real.log (d : ℝ) := by
      rw [← Finset.sum_mul, hsum_eig, one_mul]
    rw [h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Real.negMulLog]
    by_cases hi : hH.eigenvalues i = 0
    · simp [hi]
    · have hpos : 0 < hH.eigenvalues i :=
        lt_of_le_of_ne (hρ.posSemidef.eigenvalues_nonneg i) (Ne.symm hi)
      rw [Real.log_mul (by positivity : (d : ℝ) ≠ 0) hpos.ne']
      ring
  rw [hlhs]
  have hterm : ∀ i : Fin d,
      hH.eigenvalues i * Real.log ((d : ℝ) * hH.eigenvalues i) ≤
        (d : ℝ) * (hH.eigenvalues i) ^ 2 - hH.eigenvalues i := by
    intro i
    by_cases hi : hH.eigenvalues i = 0
    · simp [hi]
    · have hpos : 0 < hH.eigenvalues i :=
        lt_of_le_of_ne (hρ.posSemidef.eigenvalues_nonneg i) (Ne.symm hi)
      have hlog_le : Real.log ((d : ℝ) * hH.eigenvalues i) ≤ (d : ℝ) * hH.eigenvalues i - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hlog_le hpos.le
      linarith
  calc ∑ i : Fin d, hH.eigenvalues i * Real.log ((d : ℝ) * hH.eigenvalues i)
      ≤ ∑ i : Fin d, ((d : ℝ) * (hH.eigenvalues i) ^ 2 - hH.eigenvalues i) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = (d : ℝ) * (∑ i : Fin d, (hH.eigenvalues i) ^ 2) - ∑ i : Fin d, hH.eigenvalues i := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = (d : ℝ) * (ρ * ρ).trace.re - 1 := by rw [hsum_sq, hsum_eig]

/-- Von Neumann entropy of an `n`-fold tensor power equals `n` times the single-copy entropy. -/
theorem vonNeumannEntropy_tensorPowerState {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    vonNeumannEntropy (tensorPowerState n ρ) = (n : ℝ) * vonNeumannEntropy ρ := by
  induction n with
  | zero =>
    have h1 : tensorPowerState 0 ρ = 1 := by
      ext x y; simp [tensorPowerState_apply, Matrix.one_apply, Subsingleton.elim x y]
    rw [h1, Nat.cast_zero, zero_mul]
    have hdiag : (1 : Matrix (Fin 0 → ι) (Fin 0 → ι) ℂ) =
        Matrix.diagonal (fun _ : Fin 0 → ι => ((1 : ℝ) : ℂ)) := by
      ext x y; simp [Matrix.one_apply, Subsingleton.elim x y]
    rw [hdiag, vonNeumannEntropy_diagonal]
    simp [Real.negMulLog]
  | succ k ih =>
    let e : (Fin (k + 1) → ι) ≃ (Fin k → ι) × ι :=
      { toFun := fun f => (fun i => f i.castSucc, f (Fin.last k))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun f => by
          funext i
          refine Fin.lastCases ?_ ?_ i
          · simp
          · intro j; simp [Fin.snoc_castSucc]
        right_inv := fun ⟨g, x⟩ => by
          ext i
          · simp [Fin.snoc_castSucc]
          · simp }
    let V : Matrix ((Fin k → ι) × ι) (Fin (k + 1) → ι) ℂ :=
      Matrix.of fun p f => if e f = p then 1 else 0
    have hV : Vᴴ * V = 1 := by
      ext f₁ f₂
      simp only [Matrix.mul_apply, conjTranspose_apply, V, of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (e f₁)]
      · by_cases h : f₁ = f₂
        · subst h; simp
        · have hne : e f₂ ≠ e f₁ := fun hc => h (e.injective hc.symm)
          simp [h, hne]
      · intro p _ hp; simp [Ne.symm hp]
      · simp
    have hconj : V * tensorPowerState (k + 1) ρ * Vᴴ = tensorPowerState k ρ ⊗ₖ ρ := by
      ext ⟨g₁, x₁⟩ ⟨g₂, x₂⟩
      simp only [Matrix.mul_apply, conjTranspose_apply, V, of_apply, kroneckerMap_apply]
      rw [Finset.sum_eq_single (e.symm (g₂, x₂))]
      · rw [Finset.sum_eq_single (e.symm (g₁, x₁))]
        · rw [e.apply_symm_apply, e.apply_symm_apply]
          simp only [↓reduceIte, star_one, one_mul, mul_one,
            tensorPowerState_apply, e, Equiv.coe_fn_symm_mk, Fin.prod_univ_castSucc,
            Fin.snoc_castSucc, Fin.snoc_last]
        · intro f _ hf
          have hne : e f ≠ (g₁, x₁) := fun hc => hf (by rw [← hc, Equiv.symm_apply_apply])
          simp [hne]
        · simp
      · intro f _ hf
        have hne : e f ≠ (g₂, x₂) := fun hc => hf (by rw [← hc, Equiv.symm_apply_apply])
        simp [hne]
      · simp
    have hEnt := vonNeumannEntropy_conj_isometry hV
      (isDensityMatrix_tensorPowerState (k + 1) hρ).posSemidef.isHermitian
    rw [hconj, vonNeumannEntropy_kronecker (isDensityMatrix_tensorPowerState k hρ) hρ, ih] at hEnt
    rw [← hEnt, Nat.cast_succ]
    ring

/-- **Full-rank Holevo bound for perturbed maximally mixed states**: if `ρ_k` are density matrices
on `Fin d` with `(d : ℝ) * Tr(ρ_k²) - 1 ≤ α²`, then for any `p : PMF (Fin M)`,
`Real.log 2 * holevoInformation p (fun k => tensorPowerState n (ρ k)) ≤ n * α²`. -/
private theorem holevoInformation_fullRank_le {d M n : ℕ} (hd : 1 ≤ d)
    (p : PMF (Fin M)) (ρ : Fin M → Matrix (Fin d) (Fin d) ℂ)
    (hρ : ∀ k, IsDensityMatrix (ρ k)) {α : ℝ}
    (hpur : ∀ k, (d : ℝ) * (ρ k * ρ k).trace.re - 1 ≤ α ^ 2) :
    Real.log 2 * holevoInformation p (fun k => tensorPowerState n (ρ k)) ≤ (n : ℝ) * α ^ 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let ρn : Fin M → Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ := fun k => tensorPowerState n (ρ k)
  have hρn : ∀ k, IsDensityMatrix (ρn k) := fun k => isDensityMatrix_tensorPowerState n (hρ k)
  let ρbar := ∑ k : Fin M, (p k).toReal • ρn k
  have hρbar_d : IsDensityMatrix ρbar := by
    have hsum1 : ∑ k : Fin M, (p k).toReal = 1 := by
      rw [← ENNReal.toReal_sum (fun k _ => PMF.apply_ne_top _ _)]
      have hts := p.tsum_coe; rw [tsum_fintype] at hts; rw [hts, ENNReal.toReal_one]
    refine ⟨posSemidef_sum _ fun k _ => (hρn k).posSemidef.smul ENNReal.toReal_nonneg, ?_⟩
    have htr : ∑ k : Fin M, ((p k).toReal • (ρn k)).trace = 1 := by
      simp only [trace_smul]
      have h2 : ∀ k : Fin M, (p k).toReal • (ρn k).trace = ((p k).toReal : ℂ) := fun k => by
        rw [(hρn k).trace_eq_one, Complex.real_smul, mul_one]
      simp_rw [h2, ← Complex.ofReal_sum, hsum1, Complex.ofReal_one]
    simpa [ρbar, trace_sum] using htr
  have hbar_le : vonNeumannEntropy ρbar ≤ (n : ℝ) * Real.logb 2 (d : ℝ) := by
    have h1 := vonNeumannEntropy_le_logb_card hρbar_d
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.logb_pow] at h1
    exact h1
  have hsum1 : ∑ k : Fin M, (p k).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun k _ => PMF.apply_ne_top _ _)]
    have hts := p.tsum_coe; rw [tsum_fintype] at hts; rw [hts, ENNReal.toReal_one]
  have hhol_def : holevoInformation p ρn =
      vonNeumannEntropy ρbar - ∑ k : Fin M, (p k).toReal * vonNeumannEntropy (ρn k) := rfl
  rw [hhol_def]
  have hdiff : vonNeumannEntropy ρbar - ∑ k : Fin M, (p k).toReal * vonNeumannEntropy (ρn k) ≤
      (n : ℝ) * ∑ k : Fin M, (p k).toReal * (Real.logb 2 (d : ℝ) - vonNeumannEntropy (ρ k)) := by
    have hvn : ∀ k : Fin M, vonNeumannEntropy (ρn k) = (n : ℝ) * vonNeumannEntropy (ρ k) :=
      fun k => vonNeumannEntropy_tensorPowerState n (hρ k)
    simp_rw [hvn]
    have hrew : (n : ℝ) * ∑ k : Fin M, (p k).toReal * (Real.logb 2 (d : ℝ) -
      vonNeumannEntropy (ρ k)) =
        (n : ℝ) * Real.logb 2 (d : ℝ) -
          ∑ k : Fin M, (p k).toReal * ((n : ℝ) * vonNeumannEntropy (ρ k)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul, mul_sub,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hrew]; linarith
  calc Real.log 2 * (vonNeumannEntropy ρbar - ∑ k : Fin M, (p k).toReal * vonNeumannEntropy (ρn k))
      ≤ Real.log 2 * ((n : ℝ) * ∑ k : Fin M, (p k).toReal *
          (Real.logb 2 (d : ℝ) - vonNeumannEntropy (ρ k))) :=
        mul_le_mul_of_nonneg_left hdiff hlog2.le
    _ = (n : ℝ) * ∑ k : Fin M, (p k).toReal *
          (Real.log 2 * (Real.logb 2 (d : ℝ) - vonNeumannEntropy (ρ k))) := by
        rw [mul_left_comm, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ (n : ℝ) * ∑ k : Fin M, (p k).toReal * α ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left ((log_card_sub_vonNeumannEntropy_le hd (hρ k)).trans (hpur k))
            ENNReal.toReal_nonneg) (Nat.cast_nonneg n)
    _ = (n : ℝ) * α ^ 2 := by rw [← Finset.sum_mul, hsum1, one_mul]

/-- **Full-rank master lower bound** for `d ≥ 6`: constructs a packing of
`M ≥ (3/4) 2^{3 d(d-1)/16}` density matrices `ρ_k = (1 + (α / (12 √d)) A_k) / d` on `Fin d`
(`0 < α ≤ 1/2`), with pairwise trace norm `≥ α / 864`, yielding `(d : ℝ)^2 / (60 * α^2) ≤ n`. -/
private theorem fullRank_rademacher_master {d n : ℕ} (hd : 6 ≤ d) {α : ℝ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1 / 2)
    (P : TomographyProtocol (Fin d) n)
    (Q : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ → Prop)
    (hsep_Q : ∀ ρ₁ ρ₂ σ, IsDensityMatrix ρ₁ → IsDensityMatrix ρ₂ →
      α / 864 ≤ traceNorm (ρ₁ - ρ₂) → ¬ (Q ρ₁ σ ∧ Q ρ₂ σ))
    (hsucc : ∀ ρ, IsDensityMatrix ρ → (2 : ℝ) / 3 ≤ P.successProb ρ (Q ρ)) :
    (d : ℝ) ^ 2 / (60 * α ^ 2) ≤ (n : ℝ) := by
  classical
  obtain ⟨𝒢, h𝒢_card, h𝒢_eig⟩ := exists_rademacher_good_set d (by omega)
  let m := Fintype.card (UpperPair d)
  let ePair : UpperPair d ≃ Fin m := Fintype.equivFin (UpperPair d)
  let 𝒢fin : Finset (Fin m → Bool) := 𝒢.image (fun ε k => ε (ePair.symm k))
  have h𝒢fin_card : 𝒢fin.card = 𝒢.card :=
    Finset.card_image_of_injective 𝒢 fun ε₁ ε₂ h => by
      funext p; simpa using congrFun h (ePair p)
  have h𝒢fin_dense : 3 * 2 ^ m ≤ 4 * 𝒢fin.card := by dsimp only [m]; omega
  obtain ⟨𝒞fin, h𝒞_sub, h𝒞_sep, h𝒞_card⟩ := exists_hamming_packing 𝒢fin h𝒢fin_dense
  have hm_eq : m = d * (d - 1) / 2 := card_upperPair d
  have hm_ge6 : 6 ≤ m := by
    rw [hm_eq]
    have hd1 : 5 ≤ d - 1 := by omega
    have h1 : 12 ≤ d * (d - 1) := by nlinarith
    omega
  have hM_ge : 2 ≤ 𝒞fin.card := by
    have hpow : (2 : ℝ) ^ (2 : ℝ) ≤ (2 : ℝ) ^ ((3 * (m : ℝ)) / 8) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge6
        linarith)
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    have hC3 : (3 : ℝ) ≤ (𝒞fin.card : ℝ) := by linarith
    have : (2 : ℝ) ≤ (𝒞fin.card : ℝ) := by linarith
    exact_mod_cast this
  let M := 𝒞fin.card
  let e𝒞 : Fin M ≃ 𝒞fin :=
    (finCongr (Fintype.card_coe 𝒞fin).symm).trans (Fintype.equivFin 𝒞fin).symm
  let εOf : Fin M → (UpperPair d → Bool) := fun k p => (e𝒞 k).1 (ePair p)
  have hε_mem : ∀ k : Fin M, εOf k ∈ 𝒢 := by
    intro k
    have h1 : (e𝒞 k).1 ∈ 𝒢fin := h𝒞_sub (e𝒞 k).2
    rcases Finset.mem_image.mp h1 with ⟨ε, hε𝒢, hεeq⟩
    have heq : εOf k = ε := by funext p; simpa [εOf] using (congrFun hεeq (ePair p)).symm
    rwa [heq]
  -- Define ρ_k = (1/d) (I + (α / (12 √d)) rademacherMatrix (εOf k))
  let c : ℝ := α / (12 * Real.sqrt (d : ℝ))
  let ρ : Fin M → Matrix (Fin d) (Fin d) ℂ := fun k =>
    ((d : ℂ)⁻¹) • (1 + (c : ℂ) • rademacherMatrix (εOf k))
  have hρ_dens : ∀ k : Fin M, IsDensityMatrix (ρ k) := by
    intro k
    have hH := isHermitian_rademacherMatrix (εOf k)
    have hI_psd : (1 + (c : ℂ) • rademacherMatrix (εOf k)).PosSemidef := by
      have hH_sum : (1 + (c : ℂ) • rademacherMatrix (εOf k)).IsHermitian := by
        change (1 + (c : ℂ) • rademacherMatrix (εOf k))ᴴ = _
        rw [conjTranspose_add, conjTranspose_one, conjTranspose_smul, Complex.star_def,
          Complex.conj_ofReal, hH.eq]
      refine ⟨hH_sum, fun x => ?_⟩
      -- Expand via eigenvectorBasis of rademacherMatrix (εOf k)
      have hspec : rademacherMatrix (εOf k) =
          (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
            Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
            (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
        simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using hH.spectral_theorem
      set U := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
      have hUu : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
      have hdiag_sum : 1 + (c : ℂ) • rademacherMatrix (εOf k) =
          U * Matrix.diagonal (fun i => ((1 + c * hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
        conv_lhs => rw [← hUu, hspec]
        rw [← Matrix.smul_mul, ← Matrix.mul_smul]
        have h1 : U * Uᴴ = U * (1 : Matrix (Fin d) (Fin d) ℂ) * Uᴴ := by rw [Matrix.mul_one]
        rw [h1, ← Matrix.add_mul, ← Matrix.mul_add]
        congr 2
        ext i j
        by_cases hij : i = j
        · subst hij; simp [Complex.ofReal_add, Complex.ofReal_mul]
        · simp [hij]
      have hdiag_psd : (Matrix.diagonal fun i : Fin d =>
          ((1 + c * hH.eigenvalues i : ℝ) : ℂ)).PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]
        intro i
        have heig := h𝒢_eig (εOf k) (hε_mem k) i
        have hc_nn : 0 ≤ c := by positivity
        have hprod : |c * hH.eigenvalues i| ≤ 1 / 2 := by
          rw [abs_mul, abs_of_nonneg hc_nn]
          calc c * |hH.eigenvalues i| ≤ c * (12 * Real.sqrt (d : ℝ)) :=
                mul_le_mul_of_nonneg_left heig hc_nn
            _ = α := by
                simp only [c]
                have hne : 12 * Real.sqrt (d : ℝ) ≠ 0 := by positivity
                exact div_mul_cancel₀ α hne
            _ ≤ 1 / 2 := hα_le
        have hge : (0 : ℝ) ≤ 1 + c * hH.eigenvalues i := by
          linarith [(abs_le.mp hprod).1]
        exact_mod_cast hge
      have hconj := hdiag_psd.mul_mul_conjTranspose_same U
      rw [hdiag_sum]
      exact hconj.2 x
    refine ⟨?_, ?_⟩
    · have hreal : ρ k = ((d : ℝ)⁻¹) • (1 + (c : ℂ) • rademacherMatrix (εOf k)) := by
        ext i j; simp [ρ, Complex.real_smul]
      rw [hreal]
      exact hI_psd.smul (by positivity)
    · simp only [ρ, trace_smul, trace_add, trace_one, trace_rademacherMatrix, smul_eq_mul,
        mul_zero, add_zero, Fintype.card_fin]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
  -- Bound purity: d * Tr(ρ_k²) - 1 ≤ α²
  have hpur : ∀ k : Fin M, (d : ℝ) * (ρ k * ρ k).trace.re - 1 ≤ α ^ 2 := by
    intro k
    have hH := isHermitian_rademacherMatrix (εOf k)
    have hsq_tr : (ρ k * ρ k).trace.re =
        ((1 : ℝ) / (d : ℝ)) + ((c ^ 2) / ((d : ℝ) ^ 2)) *
          hilbertSchmidtNorm (rademacherMatrix (εOf k)) ^ 2 := by
      set R := rademacherMatrix (εOf k)
      have h1 : ρ k * ρ k = (((d : ℝ) ^ 2)⁻¹ : ℂ) •
          (1 + ((2 * c : ℝ) : ℂ) • R + ((c ^ 2 : ℝ) : ℂ) • (R * R)) := by
        simp only [ρ, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        have hcoef : (d : ℂ)⁻¹ * (d : ℂ)⁻¹ = (((d : ℝ) ^ 2)⁻¹ : ℂ) := by push_cast; ring
        rw [hcoef]
        congr 1
        ext i j
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        push_cast; ring
      rw [h1, trace_smul, trace_add, trace_add, trace_one, trace_smul, trace_smul,
        trace_rademacherMatrix, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
        Fintype.card_fin]
      have hhs : (R * R).trace.re = hilbertSchmidtNorm R ^ 2 := by
        rw [hilbertSchmidtNorm_sq, hH.eq]
      have htr_im : (R * R).trace.im = 0 := by
        have hpsd : (R * R).PosSemidef := by
          simpa [hH.eq] using posSemidef_conjTranspose_mul_self R
        exact (Complex.nonneg_iff.mp hpsd.trace_nonneg).2.symm
      have hre_c : ((((d : ℝ) ^ 2)⁻¹ : ℂ) * ((d : ℂ) + ((c ^ 2 : ℝ) : ℂ) * (R * R).trace)).re =
          ((d : ℝ) ^ 2)⁻¹ * ((d : ℝ) + c ^ 2 * (R * R).trace.re) := by
        have hinv : (((d : ℝ) ^ 2)⁻¹ : ℂ) = ((((d : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
        rw [hinv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.add_re, Complex.natCast_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
      rw [hre_c, hhs]
      field_simp [show (d : ℝ) ≠ 0 by positivity]
    have hhs_le : hilbertSchmidtNorm (rademacherMatrix (εOf k)) ^ 2 ≤ (d : ℝ) ^ 2 := by
      rw [hilbertSchmidtNorm_sq, hH.eq]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, rademacherMatrix, of_apply,
        Complex.re_sum]
      have hterm : ∀ i j : Fin d,
          ((if h : i < j then if εOf k ⟨(i, j), h⟩ then (1 : ℂ) else -1
              else if h' : j < i then if εOf k ⟨(j, i), h'⟩ then 1 else -1 else 0) *
           (if h : j < i then if εOf k ⟨(j, i), h⟩ then (1 : ℂ) else -1
              else if h' : i < j then if εOf k ⟨(i, j), h'⟩ then 1 else -1 else 0)).re ≤ 1 := by
        intro i j
        rcases lt_trichotomy i j with h | rfl | h
        · have hnot : ¬ j < i := not_lt.mpr h.le
          simp only [h, hnot, ↓reduceDIte]
          cases εOf k ⟨(i, j), h⟩ <;> norm_num
        · simp
        · have hnot : ¬ i < j := not_lt.mpr h.le
          simp only [h, hnot, ↓reduceDIte]
          cases εOf k ⟨(j, i), h⟩ <;> norm_num
      calc ∑ i : Fin d, ∑ j : Fin d, _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
        _ = (d : ℝ) ^ 2 := by simp [sq]
    rw [hsq_tr]
    have hd_ne : (d : ℝ) ≠ 0 := by positivity
    have hsimp : (d : ℝ) * (1 / (d : ℝ) + c ^ 2 / (d : ℝ) ^ 2 *
          hilbertSchmidtNorm (rademacherMatrix (εOf k)) ^ 2) - 1 =
        (c ^ 2 / (d : ℝ)) * hilbertSchmidtNorm (rademacherMatrix (εOf k)) ^ 2 := by
      field_simp [hd_ne]; ring
    rw [hsimp]
    calc (c ^ 2 / (d : ℝ)) * hilbertSchmidtNorm (rademacherMatrix (εOf k)) ^ 2
        ≤ (c ^ 2 / (d : ℝ)) * (d : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hhs_le (by positivity)
      _ = α ^ 2 / 144 := by
          simp only [c, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
          field_simp [hd_ne]; ring
      _ ≤ α ^ 2 := by nlinarith [sq_nonneg α]
  -- Pairwise trace-norm separation: for k₁ ≠ k₂, traceNorm (ρ k₁ - ρ k₂) ≥ α / 864
  have htrace_sep : ∀ k₁ k₂ : Fin M, k₁ ≠ k₂ → α / 864 ≤ traceNorm (ρ k₁ - ρ k₂) := by
    intro k₁ k₂ hne
    have hdiff_ne : (e𝒞 k₁).1 ≠ (e𝒞 k₂).1 := fun h => hne (e𝒞.injective (Subtype.ext h))
    have hham := h𝒞_sep (e𝒞 k₁).1 (e𝒞 k₁).2 (e𝒞 k₂).1 (e𝒞 k₂).2 hdiff_ne
    have hham_pair : m ≤
      8 * (Finset.univ.filter fun p : UpperPair d => εOf k₁ p ≠ εOf k₂ p).card := by
      have hcard_eq : (Finset.univ.filter fun p : UpperPair d => εOf k₁ p ≠ εOf k₂ p).card =
          (Finset.univ.filter fun i : Fin m => (e𝒞 k₁).1 i ≠ (e𝒞 k₂).1 i).card :=
        Finset.card_bij (fun p _ => ePair p) (fun p hp => by simpa [εOf] using hp)
          (fun _ _ _ _ h => ePair.injective h)
          (fun i hi => ⟨ePair.symm i, by simpa [εOf] using hi, by simp⟩)
      rw [hcard_eq]; exact hham
    let Δ := rademacherMatrix (εOf k₁) - rademacherMatrix (εOf k₂)
    have hΔH : Δ.IsHermitian :=
      (isHermitian_rademacherMatrix _).sub (isHermitian_rademacherMatrix _)
    have hΔ_hs : (m : ℝ) ≤ hilbertSchmidtNorm Δ ^ 2 := by
      rw [hilbertSchmidtNorm_sq_rademacherMatrix_sub]
      exact_mod_cast hham_pair
    -- Every eigenvalue of Δ satisfies |λ_i(Δ)| ≤ 24 √d
    have hΔ_eig : ∀ i : Fin d, |hΔH.eigenvalues i| ≤ 24 * Real.sqrt (d : ℝ) := by
      intro i
      let v : EuclideanSpace ℂ (Fin d) := hΔH.eigenvectorBasis i
      have hv1 : ‖v‖ = 1 := hΔH.eigenvectorBasis.orthonormal.1 i
      have hquad : ∀ (B : Matrix (Fin d) (Fin d) ℂ) (hB : B.IsHermitian) {L : ℝ},
          (∀ j, |hB.eigenvalues j| ≤ L) →
          |(⟪v, B.toEuclideanLin v⟫_ℂ).re| ≤ L := by
        intro B hB L hL
        let b := hB.eigenvectorBasis
        have hBv : B.toEuclideanLin v =
          ∑ j : Fin d, ((hB.eigenvalues j : ℂ) * b.repr v j) • b j := by
          have hv_eq : v = ∑ j : Fin d, b.repr v j • b j := (b.sum_repr v).symm
          conv_lhs => rw [hv_eq]
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, hB.toEuclideanLin_eigenvectorBasis j, smul_smul, mul_comm]; rfl
        have hinner : ⟪v, B.toEuclideanLin v⟫_ℂ =
            ∑ j : Fin d, (hB.eigenvalues j : ℂ) * ((‖b.repr v j‖ ^ 2 : ℝ) : ℂ) := by
          rw [hBv, inner_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [inner_smul_right]
          have hvj : ⟪v, b j⟫_ℂ = star (b.repr v j) := by
            rw [← inner_conj_symm, ← b.repr_apply_apply]; rfl
          rw [hvj, Complex.star_def]
          calc ((hB.eigenvalues j : ℂ) * b.repr v j) * starRingEnd ℂ (b.repr v j)
              = (hB.eigenvalues j : ℂ) * (b.repr v j * starRingEnd ℂ (b.repr v j)) := by ring
            _ = (hB.eigenvalues j : ℂ) * ((‖b.repr v j‖ ^ 2 : ℝ) : ℂ) := by
                rw [Complex.mul_conj']; push_cast; rfl
        have hre : (⟪v, B.toEuclideanLin v⟫_ℂ).re =
          ∑ j : Fin d, hB.eigenvalues j * ‖b.repr v j‖ ^ 2 := by
          rw [hinner, Complex.re_sum]
          refine Finset.sum_congr rfl fun j _ => by
            rw [← Complex.ofReal_mul, Complex.ofReal_re]
        rw [hre]
        have hparseval : ∑ j : Fin d, ‖b.repr v j‖ ^ 2 = 1 := by
          rw [← EuclideanSpace.norm_sq_eq (b.repr v), b.repr.norm_map v, hv1, one_pow]
        calc |∑ j : Fin d, hB.eigenvalues j * ‖b.repr v j‖ ^ 2|
            ≤ ∑ j : Fin d, |hB.eigenvalues j * ‖b.repr v j‖ ^ 2| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : Fin d, |hB.eigenvalues j| * ‖b.repr v j‖ ^ 2 :=
              Finset.sum_congr rfl fun j _ => by
                rw [abs_mul, abs_of_nonneg (sq_nonneg ‖b.repr v j‖)]
          _ ≤ ∑ j : Fin d, L * ‖b.repr v j‖ ^ 2 :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hL j) (sq_nonneg _)
          _ = L := by rw [← Finset.mul_sum, hparseval, mul_one]
      have hev : (⟪v, Δ.toEuclideanLin v⟫_ℂ).re = hΔH.eigenvalues i := by
        have h1 : Δ.toEuclideanLin v = (hΔH.eigenvalues i : ℂ) • v :=
          hΔH.toEuclideanLin_eigenvectorBasis i
        rw [h1, inner_smul_right, inner_self_eq_norm_sq_to_K, hv1]; simp
      have hsplit : (⟪v, Δ.toEuclideanLin v⟫_ℂ).re =
          (⟪v, (rademacherMatrix (εOf k₁)).toEuclideanLin v⟫_ℂ).re -
          (⟪v, (rademacherMatrix (εOf k₂)).toEuclideanLin v⟫_ℂ).re := by
        simp only [Δ, map_sub, LinearMap.sub_apply, inner_sub_right, Complex.sub_re]
      rw [← hev, hsplit]
      have h1 := hquad _ (isHermitian_rademacherMatrix (εOf k₁)) (h𝒢_eig (εOf k₁) (hε_mem k₁))
      have h2 := hquad _ (isHermitian_rademacherMatrix (εOf k₂)) (h𝒢_eig (εOf k₂) (hε_mem k₂))
      have htri := abs_sub ((⟪v, (rademacherMatrix (εOf k₁)).toEuclideanLin v⟫_ℂ).re)
        ((⟪v, (rademacherMatrix (εOf k₂)).toEuclideanLin v⟫_ℂ).re)
      linarith
    -- Hölder: ‖Δ‖₂² = ∑ λ_i² ≤ (24 √d) * ∑ |λ_i| = (24 √d) * traceNorm Δ
    have hholder : hilbertSchmidtNorm Δ ^ 2 ≤ (24 * Real.sqrt (d : ℝ)) * traceNorm Δ := by
      have hhs_eig : hilbertSchmidtNorm Δ ^ 2 = ∑ i : Fin d, (hΔH.eigenvalues i) ^ 2 := by
        rw [hilbertSchmidtNorm_sq, hΔH.eq]
        have hdiag : Δ = (hΔH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
            Matrix.diagonal (fun i => (hΔH.eigenvalues i : ℂ)) *
            (hΔH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
          simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using hΔH.spectral_theorem
        set U := (hΔH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
        have hUu : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hΔH.eigenvectorUnitary.2
        have hsq : Δ * Δ = U * (Matrix.diagonal (fun i => (hΔH.eigenvalues i : ℂ)) *
            Matrix.diagonal (fun i => (hΔH.eigenvalues i : ℂ))) * Uᴴ := by
          conv_lhs => rw [hdiag]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Uᴴ U, hUu, Matrix.one_mul]
        rw [hsq, Matrix.trace_mul_cycle, hUu, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
        simp [Matrix.trace, Matrix.diag_apply, sq]
      rw [hhs_eig, hΔH.traceNorm_eq_sum_abs_eigenvalues, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      calc (hΔH.eigenvalues i) ^ 2 = |hΔH.eigenvalues i| * |hΔH.eigenvalues i| := by
            rw [← sq_abs, sq]
        _ ≤ (24 * Real.sqrt (d : ℝ)) * |hΔH.eigenvalues i| :=
            mul_le_mul_of_nonneg_right (hΔ_eig i) (abs_nonneg _)
    -- Scale back to ρ k₁ - ρ k₂ = (c / d) • Δ
    have hdiff_eq : ρ k₁ - ρ k₂ = (((c / (d : ℝ)) : ℝ) : ℂ) • Δ := by
      ext i j; simp [ρ, Δ]; ring
    have htr_scale : traceNorm (ρ k₁ - ρ k₂) = (c / (d : ℝ)) * traceNorm Δ := by
      rw [hdiff_eq, traceNorm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ c / (d : ℝ))]
    rw [htr_scale]
    have hm_lower : (d : ℝ) ^ 2 / 3 ≤ (m : ℝ) := by
      have hm_nat : 2 * m = d * (d - 1) := by
        rw [hm_eq]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self d).two_dvd
      have hcast : 2 * (m : ℝ) = (d : ℝ) * ((d : ℝ) - 1) := by
        have h1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
          simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ d)
        rw [← h1]; exact_mod_cast hm_nat
      have hd4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 4 ≤ d)
      nlinarith
    have htr_Δ : (d : ℝ) ^ 2 / (72 * Real.sqrt (d : ℝ)) ≤ traceNorm Δ := by
      have hpos : (0 : ℝ) < 24 * Real.sqrt (d : ℝ) := by positivity
      have h1 : (d : ℝ) ^ 2 / 3 ≤ (24 * Real.sqrt (d : ℝ)) * traceNorm Δ :=
        hm_lower.trans (hΔ_hs.trans hholder)
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hcd : (c / (d : ℝ)) * ((d : ℝ) ^ 2 / (72 * Real.sqrt (d : ℝ))) = α / 864 := by
      simp only [c]
      have hd_ne : (d : ℝ) ≠ 0 := by positivity
      field_simp [hd_ne, (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < d)).ne']
      rw [Real.sq_sqrt (Nat.cast_nonneg d)]
      ring
    rw [← hcd]
    exact mul_le_mul_of_nonneg_left htr_Δ (by positivity)
  -- Combine Holevo-Fano with hpur
  have : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  have hfano := fano_holevo_lower_bound hM_ge ρ hρ_dens P (fun k => Q (ρ k))
    (fun k₁ k₂ σ h1 h2 => by
      by_contra hne
      exact hsep_Q (ρ k₁) (ρ k₂) σ (hρ_dens k₁) (hρ_dens k₂) (htrace_sep k₁ k₂ hne) ⟨h1, h2⟩)
    (fun k => hsucc (ρ k) (hρ_dens k))
  have hhol := holevoInformation_fullRank_le (n := n) (by omega)
    (uniformOfFintype (Fin M)) ρ hρ_dens hpur
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogM : (3 * (m : ℝ)) / 8 - 1 ≤ Real.logb 2 (M : ℝ) := by
    have hM_ge' : (2 : ℝ) ^ ((3 * (m : ℝ)) / 8 - 1) ≤ (M : ℝ) := by
      have h1 : (2 : ℝ) ^ ((3 * (m : ℝ)) / 8 - 1) = (1 / 2) * (2 : ℝ) ^ ((3 * (m : ℝ)) / 8) := by
        rw [Real.rpow_sub (by norm_num), Real.rpow_one]; ring
      rw [h1]
      linarith [h𝒞_card]
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hM_ge'
    simpa [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] using hlog
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have h1 := Real.add_one_le_exp (-(1 / 2 : ℝ))
    rw [Real.exp_neg] at h1
    have hpos : (0 : ℝ) < Real.exp (1 / 2) := Real.exp_pos _
    have h2 : (1 / 2 : ℝ) * Real.exp (1 / 2) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h1 hpos.le
      rw [inv_mul_cancel₀ hpos.ne'] at this
      linarith
    linarith
  have hm_lower2 : (d : ℝ) ^ 2 / 3 ≤ (m : ℝ) := by
    have hm_nat : 2 * m = d * (d - 1) := by
      rw [hm_eq]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self d).two_dvd
    have hcast : 2 * (m : ℝ) = (d : ℝ) * ((d : ℝ) - 1) := by
      have h1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ d)
      rw [← h1]; exact_mod_cast hm_nat
    have hd6 : (6 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  have hd6 : (6 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hinfo_lb : (d : ℝ) ^ 2 / 30 ≤ (2 : ℝ) / 3 * Real.logb 2 (M : ℝ) - 1 := by
    -- (2/3)*(3m/8 - 1) - 1 = m/4 - 5/3 ≥ d²/12 - 5/3; for d ≥ 6, d² ≥ 36 so 5/3 ≤ (5/108) d²
    nlinarith
  have hcomb : (d : ℝ) ^ 2 / 60 ≤ (n : ℝ) * α ^ 2 := by
    have h1 : (1 / 2) * ((d : ℝ) ^ 2 / 30) ≤
        Real.log 2 * holevoInformation (uniformOfFintype (Fin M))
          (fun k => tensorPowerState n (ρ k)) := by
      have hge : (d : ℝ) ^ 2 / 30 ≤
          holevoInformation (uniformOfFintype (Fin M)) (fun k => tensorPowerState n (ρ k)) :=
        hinfo_lb.trans hfano
      have hnn : (0 : ℝ) ≤ (d : ℝ) ^ 2 / 30 := by positivity
      calc (1 / 2) * ((d : ℝ) ^ 2 / 30)
          ≤ Real.log 2 * ((d : ℝ) ^ 2 / 30) := mul_le_mul_of_nonneg_right hlog2_ge hnn
        _ ≤ Real.log 2 * holevoInformation (uniformOfFintype (Fin M))
              (fun k => tensorPowerState n (ρ k)) := mul_le_mul_of_nonneg_left hge hlog2.le
    linarith
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **Lemma 2.2 (`HHJ` Trace-Distance Lower Bound, `main.tex` L474–477)**:
There exists an absolute constant `c > 0` such that for every `d ≥ 2`, every `ε ∈ (0, 1 / 4000]`,
and every `n`-copy quantum tomography protocol `P` on `Fin d` achieving trace-norm error `≤ ε`
with probability `≥ 2/3` on all density matrices, `c * d² / ε² ≤ n`. -/
theorem lemma_2_2_hhj_lower_trace :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ), 2 ≤ d → ∀ (ε : ℝ), 0 < ε → ε ≤ 1 / 4000 →
      ∀ (n : ℕ) (P : TomographyProtocol (Fin d) n),
        (∀ ρ, IsDensityMatrix ρ →
          (2 : ℝ) / 3 ≤ P.successProb ρ (fun σ => traceNorm (σ - ρ) ≤ ε)) →
        c * (d : ℝ) ^ 2 / ε ^ 2 ≤ (n : ℝ) := by
  refine ⟨1 / (60 * 2000 ^ 2), by positivity, fun d hd ε hε_pos hε_le n P hsucc => ?_⟩
  by_cases hd6 : 6 ≤ d
  · have hα_pos : 0 < 2000 * ε := by positivity
    have hα_le : 2000 * ε ≤ 1 / 2 := by linarith
    have hm := fullRank_rademacher_master hd6 hα_pos hα_le P
      (fun ρ σ => traceNorm (σ - ρ) ≤ ε)
      (fun ρ₁ ρ₂ σ _ _ hsep ⟨h1, h2⟩ => by
        have htri : traceNorm (ρ₁ - ρ₂) ≤ traceNorm (σ - ρ₁) + traceNorm (σ - ρ₂) := by
          have hsp : ρ₁ - ρ₂ = -(σ - ρ₁) + (σ - ρ₂) := by abel
          rw [hsp]
          have h := Matrix.traceNorm_add_le (-(σ - ρ₁)) (σ - ρ₂)
          have hneg : ∀ A : Matrix (Fin d) (Fin d) ℂ, (-A).traceNorm = A.traceNorm := fun A => by
            simp [Matrix.traceNorm]
          rwa [hneg (σ - ρ₁)] at h
        linarith)
      hsucc
    calc (1 / (60 * 2000 ^ 2)) * (d : ℝ) ^ 2 / ε ^ 2
        = (d : ℝ) ^ 2 / (60 * (2000 * ε) ^ 2) := by ring
      _ ≤ (n : ℝ) := hm
  · -- Small dimension 2 ≤ d ≤ 5: two diagonal mixed states diag(1/2 ± ε, 1/2 ∓ ε, 0, ...)
    let i0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨1, by omega⟩
    have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    let d0 : Fin d → ℝ := fun i => if i = i0 then 1 / 2 + ε else if i = i1 then 1 / 2 - ε else 0
    let d1 : Fin d → ℝ := fun i => if i = i0 then 1 / 2 - ε else if i = i1 then 1 / 2 + ε else 0
    let ρ0 : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun i => (d0 i : ℂ)
    let ρ1 : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun i => (d1 i : ℂ)
    have hρ0 : IsDensityMatrix ρ0 := by
      refine ⟨?_, ?_⟩
      · rw [Matrix.posSemidef_diagonal_iff]; intro i
        have hnn : 0 ≤ d0 i := by dsimp [d0]; split_ifs <;> linarith
        exact_mod_cast hnn
      · simp only [Matrix.trace, Matrix.diag_apply, ρ0, Matrix.diagonal_apply_eq]
        rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin d)))]
        · rw [Finset.sum_pair hne]; simp [d0, Ne.symm hne]; ring
        · intro i _ hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          simp [d0, hi.1, hi.2]
    have hρ1 : IsDensityMatrix ρ1 := by
      refine ⟨?_, ?_⟩
      · rw [Matrix.posSemidef_diagonal_iff]; intro i
        have hnn : 0 ≤ d1 i := by dsimp [d1]; split_ifs <;> linarith
        exact_mod_cast hnn
      · simp only [Matrix.trace, Matrix.diag_apply, ρ1, Matrix.diagonal_apply_eq]
        rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin d)))]
        · rw [Finset.sum_pair hne]; simp [d1, Ne.symm hne]; ring
        · intro i _ hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          simp [d1, hi.1, hi.2]
    have htr01 : traceNorm (ρ0 - ρ1) = 4 * ε := by
      have hdiff : ρ0 - ρ1 = Matrix.diagonal fun i => ((d0 i - d1 i : ℝ) : ℂ) := by
        ext i j; by_cases h : i = j <;> simp [ρ0, ρ1, h]
      have hsq : (ρ0 - ρ1)ᴴ * (ρ0 - ρ1) =
          Matrix.diagonal fun i => (((|d0 i - d1 i| ^ 2 : ℝ) : ℂ)) := by
        rw [hdiff, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
        congr 1; funext i
        simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
        rw [← Complex.ofReal_mul, ← sq, ← sq_abs]
      have hsqrt : CFC.sqrt ((ρ0 - ρ1)ᴴ * (ρ0 - ρ1)) =
          Matrix.diagonal fun i => ((|d0 i - d1 i| : ℝ) : ℂ) := by
        rw [hsq]
        have hL : (Matrix.diagonal fun i => (((|d0 i - d1 i| ^ 2 : ℝ) : ℂ))).PosSemidef := by
          rw [Matrix.posSemidef_diagonal_iff]; intro i; exact_mod_cast sq_nonneg |d0 i - d1 i|
        have hR : (Matrix.diagonal fun i => ((|d0 i - d1 i| : ℝ) : ℂ)).PosSemidef := by
          rw [Matrix.posSemidef_diagonal_iff]; intro i; exact_mod_cast abs_nonneg (d0 i - d1 i)
        refine (CFC.sqrt_eq_iff _ _ hL.nonneg hR.nonneg).mpr ?_
        rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i
        rw [← Complex.ofReal_mul, ← sq]
      rw [Matrix.traceNorm, hsqrt]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq, Complex.re_sum,
        Complex.ofReal_re]
      rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin d)))]
      · rw [Finset.sum_pair hne]
        simp only [d0, d1, ↓reduceIte, Ne.symm hne]
        have h1 : |(1 / 2 + ε) - (1 / 2 - ε)| = 2 * ε := by
          rw [show (1 / 2 + ε) - (1 / 2 - ε) = 2 * ε by ring, abs_of_pos (by positivity)]
        have h2 : |(1 / 2 - ε) - (1 / 2 + ε)| = 2 * ε := by
          rw [show (1 / 2 - ε) - (1 / 2 + ε) = -(2 * ε) by ring, abs_neg,
            abs_of_pos (by positivity)]
        rw [h1, h2]; ring
      · intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [d0, d1, hi.1, hi.2]
    have hfid01 : rootFidelity ρ0 ρ1 = Real.sqrt (1 - 4 * ε ^ 2) := by
      have hsqrt0 : CFC.sqrt ρ0 = Matrix.diagonal fun i => ((Real.sqrt (d0 i) : ℝ) : ℂ) := by
        have hR : (Matrix.diagonal fun i => ((Real.sqrt (d0 i) : ℝ) : ℂ)).PosSemidef := by
          rw [Matrix.posSemidef_diagonal_iff]; intro i; exact_mod_cast Real.sqrt_nonneg (d0 i)
        refine (CFC.sqrt_eq_iff _ _ hρ0.posSemidef.nonneg hR.nonneg).mpr ?_
        rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i
        have hnn : 0 ≤ d0 i := by dsimp [d0]; split_ifs <;> linarith
        exact_mod_cast Real.mul_self_sqrt hnn
      have hsqrt1 : CFC.sqrt ρ1 = Matrix.diagonal fun i => ((Real.sqrt (d1 i) : ℝ) : ℂ) := by
        have hR : (Matrix.diagonal fun i => ((Real.sqrt (d1 i) : ℝ) : ℂ)).PosSemidef := by
          rw [Matrix.posSemidef_diagonal_iff]; intro i; exact_mod_cast Real.sqrt_nonneg (d1 i)
        refine (CFC.sqrt_eq_iff _ _ hρ1.posSemidef.nonneg hR.nonneg).mpr ?_
        rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i
        have hnn : 0 ≤ d1 i := by dsimp [d1]; split_ifs <;> linarith
        exact_mod_cast Real.mul_self_sqrt hnn
      have hprod : CFC.sqrt ρ0 * CFC.sqrt ρ1 =
          Matrix.diagonal fun i => ((Real.sqrt (d0 i * d1 i) : ℝ) : ℂ) := by
        rw [hsqrt0, hsqrt1, Matrix.diagonal_mul_diagonal]
        congr 1; funext i
        have hnn0 : 0 ≤ d0 i := by dsimp [d0]; split_ifs <;> linarith
        rw [← Complex.ofReal_mul, ← Real.sqrt_mul hnn0]
      have hprod_psd : (CFC.sqrt ρ0 * CFC.sqrt ρ1).PosSemidef := by
        rw [hprod, Matrix.posSemidef_diagonal_iff]; intro i; exact_mod_cast Real.sqrt_nonneg _
      have hsqrt_sq : CFC.sqrt ((CFC.sqrt ρ0 * CFC.sqrt ρ1)ᴴ * (CFC.sqrt ρ0 * CFC.sqrt ρ1)) =
          CFC.sqrt ρ0 * CFC.sqrt ρ1 := by
        have hsq_psd : ((CFC.sqrt ρ0 * CFC.sqrt ρ1) * (CFC.sqrt ρ0 * CFC.sqrt ρ1)).PosSemidef := by
          simpa [hprod_psd.isHermitian.eq] using
            posSemidef_conjTranspose_mul_self (CFC.sqrt ρ0 * CFC.sqrt ρ1)
        rw [hprod_psd.isHermitian.eq]
        exact (CFC.sqrt_eq_iff _ _ hsq_psd.nonneg hprod_psd.nonneg).mpr rfl
      rw [rootFidelity, Matrix.traceNorm, hsqrt_sq, hprod]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq, Complex.re_sum,
        Complex.ofReal_re]
      rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin d)))]
      · rw [Finset.sum_pair hne]
        simp only [d0, d1, ↓reduceIte, Ne.symm hne]
        have hprod1 : (1 / 2 + ε) * (1 / 2 - ε) = (1 - 4 * ε ^ 2) / 4 := by ring
        have hprod2 : (1 / 2 - ε) * (1 / 2 + ε) = (1 - 4 * ε ^ 2) / 4 := by ring
        rw [hprod1, hprod2, Real.sqrt_div (by nlinarith),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        ring
      · intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [d0, d1, hi.1, hi.2]
    have hdisj : ∀ σ, ¬ (traceNorm (σ - ρ0) ≤ ε ∧ traceNorm (σ - ρ1) ≤ ε) := by
      intro σ ⟨h0, h1⟩
      have htri : traceNorm (ρ0 - ρ1) ≤ traceNorm (σ - ρ0) + traceNorm (σ - ρ1) := by
        have hsp : ρ0 - ρ1 = -(σ - ρ0) + (σ - ρ1) := by abel
        rw [hsp]
        have h := Matrix.traceNorm_add_le (-(σ - ρ0)) (σ - ρ1)
        have hneg : ∀ A : Matrix (Fin d) (Fin d) ℂ, (-A).traceNorm = A.traceNorm := fun A => by
          simp [Matrix.traceNorm]
        rwa [hneg (σ - ρ0)] at h
      linarith
    have h2st := two_state_fidelity_lower_bound hρ0 hρ1 P _ _ hdisj (hsucc ρ0 hρ0) (hsucc ρ1 hρ1)
    rw [hfid01, pow_mul, Real.sq_sqrt (by nlinarith)] at h2st
    have hbern : 1 - (n : ℝ) * (4 * ε ^ 2) ≤ (1 - 4 * ε ^ 2) ^ n := by
      have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(4 * ε ^ 2) by nlinarith) n
      simpa [sub_eq_add_neg, mul_neg] using h1
    have h4n : 1 / 9 ≤ (n : ℝ) * (4 * ε ^ 2) := by linarith
    have hd5 : (d : ℝ) ≤ 5 := by exact_mod_cast (by omega : d ≤ 5)
    have hd2 : (d : ℝ) ^ 2 ≤ 25 := by nlinarith
    have h1 : 1 / (36 * ε ^ 2) ≤ (n : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; linarith
    calc (1 / (60 * 2000 ^ 2)) * (d : ℝ) ^ 2 / ε ^ 2
        ≤ 1 / (36 * ε ^ 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
      _ ≤ (n : ℝ) := h1

/-- **Full-rank Infidelity Lower Bound**: there exists `c > 0` such that for all `d ≥ 2`,
`0 < δ ≤ 1 / 144000000`, and any `n`-copy tomography protocol achieving fidelity `≥ 1 - δ` on all
density matrices with probability `≥ 2/3`, `c * d² / δ ≤ n`. -/
theorem hhj_lower_infidelity_fullRank :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ), 2 ≤ d → ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 144000000 →
      ∀ (n : ℕ) (P : TomographyProtocol (Fin d) n),
        (∀ ρ, IsDensityMatrix ρ →
          (2 : ℝ) / 3 ≤ P.successProb ρ (fun σ => 1 - δ ≤ rootFidelity σ ρ)) →
        c * (d : ℝ) ^ 2 / δ ≤ (n : ℝ) := by
  refine ⟨1 / (60 * 6000 ^ 2), by positivity, fun d hd δ hδ_pos hδ_le n P hsucc => ?_⟩
  by_cases hd6 : 6 ≤ d
  · have hα_pos : 0 < 6000 * Real.sqrt δ := by positivity
    have hα_le : 6000 * Real.sqrt δ ≤ 1 / 2 := by
      have hsq : Real.sqrt δ ≤ 1 / 12000 := by
        rw [Real.sqrt_le_iff]; constructor <;> norm_num; linarith
      linarith
    have hm := fullRank_rademacher_master hd6 hα_pos hα_le P
      (fun ρ σ => IsDensityMatrix σ ∧ 1 - δ ≤ rootFidelity σ ρ)
      (fun ρ₁ ρ₂ σ hρ₁ hρ₂ hsep ⟨⟨hσ, hf1⟩, ⟨_, hf2⟩⟩ => by
        have hb1 := lemma_2_1_b_repaired hσ hρ₁
        have hb2 := lemma_2_1_b_repaired hσ hρ₂
        have htr1 : traceNorm (σ - ρ₁) ≤ 2 * Real.sqrt (2 * δ) := by
          have hsq1 : (traceNorm (σ - ρ₁) / 2) ^ 2 ≤ 2 * δ := by
            have h1 : (1 - δ) ^ 2 ≤ rootFidelity σ ρ₁ ^ 2 :=
              pow_le_pow_left₀ (by linarith) hf1 2
            nlinarith [sq_nonneg δ]
          linarith [Real.le_sqrt_of_sq_le hsq1]
        have htr2 : traceNorm (σ - ρ₂) ≤ 2 * Real.sqrt (2 * δ) := by
          have hsq2 : (traceNorm (σ - ρ₂) / 2) ^ 2 ≤ 2 * δ := by
            have h1 : (1 - δ) ^ 2 ≤ rootFidelity σ ρ₂ ^ 2 :=
              pow_le_pow_left₀ (by linarith) hf2 2
            nlinarith [sq_nonneg δ]
          linarith [Real.le_sqrt_of_sq_le hsq2]
        have htri : traceNorm (ρ₁ - ρ₂) ≤ traceNorm (σ - ρ₁) + traceNorm (σ - ρ₂) := by
          have hsp : ρ₁ - ρ₂ = -(σ - ρ₁) + (σ - ρ₂) := by abel
          rw [hsp]
          have h := Matrix.traceNorm_add_le (-(σ - ρ₁)) (σ - ρ₂)
          have hneg : ∀ A : Matrix (Fin d) (Fin d) ℂ, (-A).traceNorm = A.traceNorm := fun A => by
            simp [Matrix.traceNorm]
          rwa [hneg (σ - ρ₁)] at h
        have h42 : 4 * Real.sqrt (2 * δ) < 6000 * Real.sqrt δ / 864 := by
          have hsq : (4 * Real.sqrt (2 * δ)) ^ 2 < (6 * Real.sqrt δ) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * δ),
              Real.sq_sqrt hδ_pos.le]
            linarith
          have hlt : 4 * Real.sqrt (2 * δ) < 6 * Real.sqrt δ := by
            nlinarith [Real.sqrt_nonneg (2 * δ), Real.sqrt_nonneg δ]
          have h6 : 6 * Real.sqrt δ ≤ 6000 * Real.sqrt δ / 864 := by
            have : (0 : ℝ) ≤ Real.sqrt δ := Real.sqrt_nonneg δ
            linarith
          linarith
        linarith)
      (fun ρ hρ => by
        have heq : P.successProb ρ (fun σ => IsDensityMatrix σ ∧ 1 - δ ≤ rootFidelity σ ρ) =
            P.successProb ρ (fun σ => 1 - δ ≤ rootFidelity σ ρ) := by
          classical
          classical
          let _ := P.fintypeOutcome
          simp only [TomographyProtocol.successProb_eq]
          refine Finset.sum_congr rfl fun a _ => by simp [P.estimate_isDensity a]
        rw [heq]; exact hsucc ρ hρ)
    calc (1 / (60 * 6000 ^ 2)) * (d : ℝ) ^ 2 / δ
        = (d : ℝ) ^ 2 / (60 * (6000 * Real.sqrt δ) ^ 2) := by
          rw [mul_pow, Real.sq_sqrt hδ_pos.le]; ring
      _ ≤ (n : ℝ) := hm
  · have hinf := two_pure_state_infidelity_lower hd hδ_pos (by linarith) P
      (fun ρ hρ _ => hsucc ρ hρ)
    have hd5 : (d : ℝ) ≤ 5 := by exact_mod_cast (by omega : d ≤ 5)
    have hd2 : (d : ℝ) ^ 2 ≤ 25 := by nlinarith
    calc (1 / (60 * 6000 ^ 2)) * (d : ℝ) ^ 2 / δ
        ≤ 1 / (81 * δ) := by
          rw [div_le_div_iff₀ hδ_pos (by positivity)]
          nlinarith
      _ ≤ (n : ℝ) := hinf

end FullRankLowerBound

end

end Papers.arxiv_2209_02240
