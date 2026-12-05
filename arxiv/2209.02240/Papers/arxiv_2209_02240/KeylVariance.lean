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


public import Papers.arxiv_2209_02240.KeylUnbiased

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.Combinatorics.Young.StandardTableau.Reading
import TauCeti.RepresentationTheory.Symmetric.RowColumnSubgroup

/-!
# Transposition Sum Content Eigenvalue and Keyl Variance Bound

This module establishes the Frobenius transposition-sum eigenvalue identity
`T P_μ = c(μ) P_μ` on Young projectors via column-swap involution pairing on Slater vectors, and
derives the O'Donnell–Wright Hilbert–Schmidt variance bound
`𝔼[‖M̂ - ρ‖₂²] ≤ 2 d / n + d³ / n²` (and `≤ 3 d / n` for `n ≥ d²`).

## Main definitions

* `Papers.arxiv_2209_02240.transpositionSum` and `Papers.arxiv_2209_02240.partitionContent`:
  sum of all transpositions on `(ℂ^d)^{⊗ n}` and Young diagram content `c(μ)`.

## Main results

* `Papers.arxiv_2209_02240.transpositionSum_mul_youngProj`: `T P_μ = c(μ) P_μ`.
* `Papers.arxiv_2209_02240.keyl_unbiased_variance_le`: `𝔼[‖M̂ - ρ‖₂²] ≤ 2 d / n + d³ / n²`.
* `Papers.arxiv_2209_02240.keyl_unbiased_variance_le_three_mul`: `𝔼[‖M̂ - ρ‖₂²] ≤ 3 d / n`.
-/

namespace Papers.arxiv_2209_02240

open Matrix ComplexOrder Cslib.Quantum TauCeti MeasureTheory
open scoped MatrixOrder BigOperators Kronecker ComplexConjugate

public section


section KeylVariance

/-- Sum of all transpositions `T = ∑_{p < q} P_{(p,q)}` on `(ℂ^d)^{⊗ n}`. -/
noncomputable def transpositionSum (n d : ℕ) : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  ∑ p : Fin n, ∑ q ∈ Finset.univ.filter (fun q : Fin n => p < q),
    permTensorMatrix n d (Equiv.swap p q)

/-- Content of a partition `μ`: `c(μ) = ∑_{(r, c) ∈ μ} (c - r)`. -/
def partitionContent {n : ℕ} (μ : n.Partition) : ℤ :=
  ∑ cell ∈ (YoungDiagram.ofPartition μ).cells, ((cell.2 : ℤ) - (cell.1 : ℤ))

/-- `2 * c(μ) = ∑_{r : Fin d} (μ_r² - (2 r + 1) μ_r)` when `μ.parts.card ≤ d`. -/
theorem two_mul_partitionContent_eq {n d : ℕ} (μ : n.Partition) (hμ : μ.parts.card ≤ d) :
    2 * (partitionContent μ : ℝ) =
      ∑ r : Fin d, ((partRowLen μ r : ℝ) ^ 2 - (2 * (r.1 : ℝ) + 1) * (partRowLen μ r : ℝ)) := by
  let D := YoungDiagram.ofPartition μ
  have hcol : D.colLen 0 ≤ d := by rwa [YoungDiagram.colLen_zero_ofPartition]
  have hcells : D.cells = Finset.univ.biUnion fun r : Fin d =>
      (Finset.range (partRowLen μ r)).map
        ⟨fun c => (r.1, c), fun _ _ h => (Prod.mk.inj h).2⟩ := by
    ext ⟨r, c⟩
    simp only [YoungDiagram.mem_cells, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_map, Finset.mem_range, partRowLen_eq]
    constructor
    · intro hmem
      have hr : r < d := lt_of_lt_of_le
        (YoungDiagram.mem_iff_lt_colLen.mp
          (D.isLowerSet (Prod.mk_le_mk.mpr ⟨le_rfl, Nat.zero_le c⟩) hmem)) hcol
      exact ⟨⟨r, hr⟩, c, YoungDiagram.mem_iff_lt_rowLen.mp hmem, rfl⟩
    · rintro ⟨r', c', hc', hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact YoungDiagram.mem_iff_lt_rowLen.mpr hc'
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin d)) : Set (Fin d))
      (fun r : Fin d => (Finset.range (partRowLen μ r)).map
        ⟨fun c => (r.1, c), fun _ _ h => (Prod.mk.inj h).2⟩) := by
    intro r₁ _ r₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_map, Finset.mem_range] at hp₁ hp₂
    rcases hp₁ with ⟨_, _, rfl⟩; rcases hp₂ with ⟨_, _, h⟩
    exact hne (Fin.ext (Prod.mk.inj h).1.symm)
  have hsum : (partitionContent μ : ℝ) =
      ∑ r : Fin d, ∑ c ∈ Finset.range (partRowLen μ r), ((c : ℝ) - (r.1 : ℝ)) := by
    unfold partitionContent
    rw [hcells, Finset.sum_biUnion hdisj]
    push_cast
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun c _ => rfl
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have htri : 2 * ∑ c ∈ Finset.range (partRowLen μ r), (c : ℝ) =
      (partRowLen μ r : ℝ) * ((partRowLen μ r : ℝ) - 1) := by
    have hnat : 2 * ∑ c ∈ Finset.range (partRowLen μ r), c =
        partRowLen μ r * (partRowLen μ r - 1) := by
      have h := Finset.sum_range_id_mul_two (partRowLen μ r)
      linarith
    rcases Nat.eq_zero_or_pos (partRowLen μ r) with h0 | hpos
    · simp [h0]
    · have hcast : (2 : ℝ) * ∑ c ∈ Finset.range (partRowLen μ r), (c : ℝ) =
          (partRowLen μ r : ℝ) * (((partRowLen μ r - 1 : ℕ) : ℝ)) := by
        have h := congrArg (Nat.cast (R := ℝ)) hnat
        push_cast at h
        exact h
      rw [Nat.cast_sub hpos] at hcast
      simpa using hcast
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub, htri]
  ring

private lemma disjoint_filter_lt_gt {n : ℕ} (p : Fin n) :
    Disjoint (Finset.univ.filter fun q : Fin n => p < q)
      (Finset.univ.filter fun q : Fin n => q < p) :=
  Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2

private lemma filter_lt_union_filter_gt {n : ℕ} (p : Fin n) :
    (Finset.univ.filter fun q : Fin n => p < q) ∪
      (Finset.univ.filter fun q : Fin n => q < p) = Finset.univ.erase p := by
  ext q
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_erase, ne_iff_lt_or_gt, or_comm, and_true]

/-- `transpositionSum n d` commutes with `permTensorMatrix n d π` and `tensorPowerState n U`. -/
theorem commute_transpositionSum_permTensorMatrix (n d : ℕ) (π : Equiv.Perm (Fin n)) :
    transpositionSum n d * permTensorMatrix n d π =
      permTensorMatrix n d π * transpositionSum n d := by
  have hsum_pair : transpositionSum n d =
      ((2 : ℂ)⁻¹) • ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p,
        permTensorMatrix n d (Equiv.swap p q) := by
    have h2 : (2 : ℂ) • transpositionSum n d =
        ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p, permTensorMatrix n d (Equiv.swap p q) := by
      have hgt : ∑ p : Fin n, ∑ q ∈ Finset.univ.filter (fun q : Fin n => q < p),
            permTensorMatrix n d (Equiv.swap p q) = transpositionSum n d := by
        unfold transpositionSum
        simp only [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        by_cases h : p < q
        · simp [h, Equiv.swap_comm]
        · simp [h]
      rw [two_smul]
      conv_lhs => rhs; rw [← hgt]
      conv_lhs => lhs; unfold transpositionSum
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_union (disjoint_filter_lt_gt p), filter_lt_union_filter_gt p]
    rw [← h2, smul_smul]; norm_num
  rw [hsum_pair, Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum]
  congr 1
  refine (Equiv.sum_comp π _).symm.trans ?_
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_bij (fun q _ => π.symm q)
    (fun q hq => by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hq ⊢
      intro h; apply hq; exact π.symm.injective (by simpa using h))
    (fun a _ b _ h => π.symm.injective h)
    (fun q hq => ⟨π q, by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hq ⊢
      intro h; apply hq; exact π.injective h, by simp⟩)
    (fun q _ => ?_)
  rw [← permTensorMatrix_mul, ← permTensorMatrix_mul]
  congr 1
  ext i
  simp only [Equiv.Perm.mul_apply]
  by_cases hi : i = p
  · subst hi; simp [Equiv.swap_apply_left]
  · by_cases hiq : i = π.symm q
    · subst hiq; simp [Equiv.swap_apply_right]
    · have h1 : π i ≠ π p := fun h => hi (π.injective h)
      have h2 : π i ≠ q := fun h => hiq (π.injective (by simpa using h))
      simp [Equiv.swap_apply_of_ne_of_ne hi hiq, Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- `transpositionSum n d` commutes with `tensorPowerState n A` for any `d × d` matrix `A`. -/
theorem commute_transpositionSum_tensorPowerState (n d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) :
    transpositionSum n d * tensorPowerState n A =
      tensorPowerState n A * transpositionSum n d := by
  simp only [transpositionSum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    commute_permTensorMatrix_tensorPowerState n d (Equiv.swap p q) A

/-- **Frobenius transposition-sum eigenvalue on `rawSlaterVec`**:
`T *ᵥ rawSlaterVec = c(μ) • rawSlaterVec`, proved directly via the fixed-point-free
sign-reversing involution on inter-column swap pairs. -/
theorem transpositionSum_mulVec_rawSlaterVec {n d : ℕ} (μ : n.Partition) (hμ : μ.parts.card ≤ d) :
    transpositionSum n d *ᵥ rawSlaterVec n d μ hμ =
      (partitionContent μ : ℂ) • rawSlaterVec n d μ hμ := by
  let D := YoungDiagram.ofPartition μ
  let hcard : D.card = n := YoungDiagram.card_ofPartition μ
  let e : Fin D.card ≃ Fin n := finCongr hcard
  let t := (TauCeti.StandardYoungTableau.rowSuperstandard D).toTableau
  let hcol : D.colLen 0 ≤ d := by rwa [YoungDiagram.colLen_zero_ofPartition]
  let W := D.rowLen 0
  have hcol_le : ∀ j : Fin W, D.colLen j.1 ≤ d := fun j =>
    (D.colLen_anti 0 j.1 (Nat.zero_le j.1)).trans hcol
  let cellOf : (Σ j : Fin W, Fin (D.colLen j.1)) → Fin n := fun ⟨j, r⟩ =>
    e (t ⟨(r.1, j.1), by rw [YoungDiagram.mem_cells]; exact YoungDiagram.mem_iff_lt_colLen.mpr r.2⟩)
  let cellEquiv : (Σ j : Fin W, Fin (D.colLen j.1)) ≃ Fin n :=
    { toFun := cellOf
      invFun := fun i =>
        let c := (t.symm (e.symm i)).1
        have hc : c ∈ D := by have hm := (t.symm (e.symm i)).2; rwa [YoungDiagram.mem_cells] at hm
        have hj : c.2 < W := YoungDiagram.mem_iff_lt_rowLen.mp
          (D.isLowerSet (Prod.mk_le_mk.mpr ⟨Nat.zero_le c.1, le_rfl⟩) hc)
        ⟨⟨c.2, hj⟩, ⟨c.1, YoungDiagram.mem_iff_lt_colLen.mp hc⟩⟩
      left_inv := fun ⟨j, r⟩ => by
        dsimp only [cellOf]
        have h1 : (t.symm (e.symm (e (t ⟨(r.1, j.1),
            by rw [YoungDiagram.mem_cells]; exact YoungDiagram.mem_iff_lt_colLen.mpr r.2⟩)))).1 =
            (r.1, j.1) := by rw [e.symm_apply_apply, t.symm_apply_apply]
        refine Sigma.ext (Fin.ext (congrArg Prod.snd h1)) ?_
        rw [Fin.heq_ext_iff (congrArg D.colLen (congrArg Prod.snd h1))]
        exact congrArg Prod.fst h1
      right_inv := fun i => by
        simp only [cellOf]
        exact (congrArg e (t.apply_symm_apply (e.symm i))).trans (e.apply_symm_apply i) }
  -- Helper: swapping two positions in the same column negates rawSlaterVec
  have hsame_col_swap : ∀ (j : Fin W) (r₁ r₂ : Fin (D.colLen j.1)), r₁ ≠ r₂ →
      Equiv.swap (cellEquiv ⟨j, r₁⟩) (cellEquiv ⟨j, r₂⟩) ∈ shapeColSubgroup μ := by
    intro j r₁ r₂ hne
    let p₁ : Fin D.card := e.symm (cellEquiv ⟨j, r₁⟩)
    let p₂ : Fin D.card := e.symm (cellEquiv ⟨j, r₂⟩)
    have hmem : Equiv.swap p₁ p₂ ∈ TauCeti.YoungTableau.colSubgroup t := by
      rw [TauCeti.YoungTableau.mem_colSubgroup]
      intro a
      have hc : ∀ r : Fin (D.colLen j.1),
          TauCeti.YoungTableau.colIndex t (e.symm (cellEquiv ⟨j, r⟩)) = j.1 := fun r => by
        rw [TauCeti.YoungTableau.colIndex_def]
        dsimp only [cellEquiv, Equiv.coe_fn_mk, cellOf]
        rw [e.symm_apply_apply, t.symm_apply_apply]
      by_cases ha1 : a = p₁
      · subst ha1; rw [Equiv.swap_apply_left, hc r₂, hc r₁]
      · by_cases ha2 : a = p₂
        · subst ha2; rw [Equiv.swap_apply_right, hc r₁, hc r₂]
        · rw [Equiv.swap_apply_of_ne_of_ne ha1 ha2]
    rw [mem_shapeColSubgroup_iff]
    refine ⟨Equiv.swap p₁ p₂, hmem, ?_⟩
    apply Equiv.ext
    intro i
    change e.permCongr (Equiv.swap p₁ p₂) i = _
    simp only [Equiv.permCongr_apply]
    by_cases hi1 : i = cellEquiv ⟨j, r₁⟩
    · subst hi1; simp [p₁, p₂]
    · by_cases hi2 : i = cellEquiv ⟨j, r₂⟩
      · subst hi2; simp [p₁, p₂]
      · have h1 : e.symm i ≠ p₁ := fun h => hi1 (e.symm.injective h)
        have h2 : e.symm i ≠ p₂ := fun h => hi2 (e.symm.injective h)
        simp [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hi1 hi2]
  have hraw_col_act : ∀ (q₀ : Equiv.Perm (Fin n)), q₀ ∈ shapeColSubgroup μ →
      ∀ f : Fin n → Fin d,
        rawSlaterVec n d μ hμ (fun i => f (q₀ i)) =
          (Equiv.Perm.sign q₀ : ℂ) * rawSlaterVec n d μ hμ f := by
    intro q₀ hq₀ f
    simp only [rawSlaterVec_apply, Finset.mul_sum]
    refine Finset.sum_bij (fun q _ => q₀ * q)
      (fun q hq => (mem_shapeColSubgroupFinset μ _).mpr
        (Subgroup.mul_mem _ hq₀ ((mem_shapeColSubgroupFinset μ q).mp hq)))
      (fun a _ b _ h => mul_left_cancel h)
      (fun q hq => ⟨q₀⁻¹ * q, (mem_shapeColSubgroupFinset μ _).mpr
        (Subgroup.mul_mem _ (Subgroup.inv_mem _ hq₀) ((mem_shapeColSubgroupFinset μ q).mp hq)),
        mul_inv_cancel_left q₀ q⟩)
      (fun q _ => ?_)
    have hiff : ((fun i => f (q₀ i)) = fun i => shapeRowFilling μ hμ (q.symm i)) ↔
        (f = fun i => shapeRowFilling μ hμ ((q₀ * q).symm i)) := by
      have hsymm_mul : ∀ i, (q₀ * q).symm i = q.symm (q₀.symm i) := fun i => rfl
      constructor
      · intro h; funext i
        have hi := congrFun h (q₀.symm i)
        rw [hsymm_mul]
        simpa using hi
      · intro h; funext i
        have hi := congrFun h (q₀ i)
        rw [hsymm_mul] at hi
        simpa using hi
    have hsgn : (Equiv.Perm.sign (q₀ * q) : ℂ) =
        (Equiv.Perm.sign q₀ : ℂ) * (Equiv.Perm.sign q : ℂ) := by
      rw [map_mul]; push_cast; rfl
    have hsign_sq : (Equiv.Perm.sign q₀ : ℂ) * (Equiv.Perm.sign q₀ : ℂ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign q₀) with h | h <;> simp [h]
    by_cases h1 : (fun i => f (q₀ i)) = fun i => shapeRowFilling μ hμ (q.symm i)
    · have h2 := hiff.mp h1
      rw [ite_eq_left h1, ite_eq_left h2,
        mul_one, mul_one, hsgn, ← mul_assoc, hsign_sq, one_mul]
    · have h2 : f ≠ fun i => shapeRowFilling μ hμ ((q₀ * q).symm i) := fun h => h1 (hiff.mpr h)
      rw [ite_eq_right h1, ite_eq_right h2,
        mul_zero, mul_zero, mul_zero]
  -- Support characterization of rawSlaterVec: nonzero iff each column j maps bijectively to [h_j]
  have hcol_img : ∀ (f : Fin n → Fin d),
      rawSlaterVec n d μ hμ f ≠ 0 →
      ∀ (j : Fin W),
        (∀ r : Fin (D.colLen j.1), (f (cellEquiv ⟨j, r⟩)).1 < D.colLen j.1) ∧
        Function.Injective (fun r : Fin (D.colLen j.1) => f (cellEquiv ⟨j, r⟩)) := by
    intro f hnz j
    have hex : ∃ q ∈ shapeColSubgroupFinset μ,
        f = fun i => shapeRowFilling μ hμ (q.symm i) := by
      by_contra hall; push Not at hall
      apply hnz
      rw [rawSlaterVec_apply]
      exact Finset.sum_eq_zero fun q hq => by simp [hall q hq]
    rcases hex with ⟨q, hq, rfl⟩
    rcases (mem_shapeColSubgroup_iff μ q).mp ((mem_shapeColSubgroupFinset μ q).mp hq) with
      ⟨p, hp, rfl⟩
    have hpinv_col := TauCeti.YoungTableau.mem_colSubgroup.mp (Subgroup.inv_mem _ hp)
    have hcell_val : ∀ r : Fin (D.colLen j.1),
        (shapeRowFilling μ hμ ((e.permCongrHom p).symm (cellEquiv ⟨j, r⟩))).1 =
          TauCeti.YoungTableau.rowIndex t (p⁻¹ (e.symm (cellEquiv ⟨j, r⟩))) := by
      intro r
      rw [shapeRowFilling_val]
      have harg : e.symm ((e.permCongrHom p).symm (cellEquiv ⟨j, r⟩)) =
          p⁻¹ (e.symm (cellEquiv ⟨j, r⟩)) := by
        have h1 : (e.permCongrHom p).symm (cellEquiv ⟨j, r⟩) =
            e (p⁻¹ (e.symm (cellEquiv ⟨j, r⟩))) := by
          rw [Equiv.symm_apply_eq]
          change cellEquiv ⟨j, r⟩ = e.permCongr p (e (p⁻¹ (e.symm (cellEquiv ⟨j, r⟩))))
          simp [Equiv.permCongr_apply]
        rw [h1, e.symm_apply_apply]
      exact congrArg (TauCeti.YoungTableau.rowIndex t) harg
    have hcol_eq : ∀ r : Fin (D.colLen j.1),
        TauCeti.YoungTableau.colIndex t (p⁻¹ (e.symm (cellEquiv ⟨j, r⟩))) = j.1 := by
      intro r
      rw [hpinv_col, TauCeti.YoungTableau.colIndex_def]
      dsimp only [cellEquiv, Equiv.coe_fn_mk, cellOf]
      rw [e.symm_apply_apply, t.symm_apply_apply]
    constructor
    · intro r
      rw [hcell_val r, TauCeti.YoungTableau.rowIndex_def]
      have hmem := (t.symm (p⁻¹ (e.symm (cellEquiv ⟨j, r⟩)))).2
      rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen] at hmem
      have hc := hcol_eq r
      rw [TauCeti.YoungTableau.colIndex_def] at hc
      rwa [hc] at hmem
    · intro r₁ r₂ hr
      have hrow : TauCeti.YoungTableau.rowIndex t (p⁻¹ (e.symm (cellEquiv ⟨j, r₁⟩))) =
          TauCeti.YoungTableau.rowIndex t (p⁻¹ (e.symm (cellEquiv ⟨j, r₂⟩))) := by
        have := congrArg Fin.val hr
        rwa [hcell_val r₁, hcell_val r₂] at this
      have heq1 := TauCeti.YoungTableau.rowIndex_colIndex_injective t
        (Prod.ext hrow ((hcol_eq r₁).trans (hcol_eq r₂).symm))
      have heq2 : cellEquiv ⟨j, r₁⟩ = cellEquiv ⟨j, r₂⟩ :=
        e.symm.injective (p⁻¹.injective heq1)
      exact eq_of_heq (Sigma.mk.inj (cellEquiv.injective heq2)).2
  -- Rewrite LHS as half the sum over all ordered pairs (p ≠ q) in Fin n, then pull back via
  -- cellEquiv
  ext f
  have hsum_ord : (transpositionSum n d *ᵥ rawSlaterVec n d μ hμ) f =
      (2 : ℂ)⁻¹ * ∑ a : (Σ j : Fin W, Fin (D.colLen j.1)),
        ∑ b ∈ Finset.univ.erase a,
          rawSlaterVec n d μ hμ (fun i => f (Equiv.swap (cellEquiv a) (cellEquiv b) i)) := by
    have h2 : (2 : ℂ) * (transpositionSum n d *ᵥ rawSlaterVec n d μ hμ) f =
        ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p,
          rawSlaterVec n d μ hμ (fun i => f (Equiv.swap p q i)) := by
      have hlhs : (transpositionSum n d *ᵥ rawSlaterVec n d μ hμ) f =
          ∑ p : Fin n, ∑ q ∈ Finset.univ.filter (fun q : Fin n => p < q),
            rawSlaterVec n d μ hμ (fun i => f (Equiv.swap p q i)) := by
        simp only [transpositionSum, Matrix.sum_mulVec, Finset.sum_apply, permTensorMatrix_mulVec]
      rw [hlhs, two_mul]
      have hgt : ∑ p : Fin n, ∑ q ∈ Finset.univ.filter (fun q : Fin n => p < q),
            rawSlaterVec n d μ hμ (fun i => f (Equiv.swap p q i)) =
          ∑ p : Fin n, ∑ q ∈ Finset.univ.filter (fun q : Fin n => q < p),
            rawSlaterVec n d μ hμ (fun i => f (Equiv.swap p q i)) := by
        simp only [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        by_cases h : q < p
        · simp [h, Equiv.swap_comm]
        · simp [h]
      conv_lhs => rhs; rw [hgt]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_union (disjoint_filter_lt_gt p), filter_lt_union_filter_gt p]
    have hre : ∑ p : Fin n, ∑ q ∈ Finset.univ.erase p,
          rawSlaterVec n d μ hμ (fun i => f (Equiv.swap p q i)) =
        ∑ a : (Σ j : Fin W, Fin (D.colLen j.1)), ∑ b ∈ Finset.univ.erase a,
          rawSlaterVec n d μ hμ (fun i => f (Equiv.swap (cellEquiv a) (cellEquiv b) i)) := by
      refine (cellEquiv.sum_comp _).symm.trans ?_
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_bij (fun q _ => cellEquiv.symm q)
        (fun q hq => by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hq ⊢
          intro h; apply hq; exact cellEquiv.symm.injective (by simpa using h))
        (fun q₁ _ q₂ _ h => cellEquiv.symm.injective h)
        (fun b hb => ⟨cellEquiv b, by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hb ⊢
          intro h; apply hb; exact cellEquiv.injective h, by simp⟩)
        (fun q _ => by simp)
    rw [← hre, ← h2, ← mul_assoc]; norm_num
  rw [hsum_ord]
  -- Split inner sum into same column (a.1 = b.1) and different columns (a.1 ≠ b.1)
  have hsplit_col :
      (∑ a : (Σ j : Fin W, Fin (D.colLen j.1)), ∑ b ∈ Finset.univ.erase a,
        rawSlaterVec n d μ hμ (fun i => f (Equiv.swap (cellEquiv a) (cellEquiv b) i))) =
      (∑ j : Fin W, ∑ r₁ : Fin (D.colLen j.1), ∑ r₂ ∈ Finset.univ.erase r₁,
        rawSlaterVec n d μ hμ
          (fun i => f (Equiv.swap (cellEquiv ⟨j, r₁⟩) (cellEquiv ⟨j, r₂⟩) i))) +
      (2 : ℂ) * ∑ j₁ : Fin W, ∑ j₂ ∈ Finset.univ.filter (fun j₂ : Fin W => j₁ < j₂),
        ∑ r₁ : Fin (D.colLen j₁.1), ∑ r₂ : Fin (D.colLen j₂.1),
          rawSlaterVec n d μ hμ
            (fun i => f (Equiv.swap (cellEquiv ⟨j₁, r₁⟩) (cellEquiv ⟨j₂, r₂⟩) i)) := by
    rw [Fintype.sum_sigma]
    have hsplit_a : ∀ (j₁ : Fin W) (r₁ : Fin (D.colLen j₁.1)),
        (∑ b ∈ Finset.univ.erase (⟨j₁, r₁⟩ : Σ j : Fin W, Fin (D.colLen j.1)),
          rawSlaterVec n d μ hμ
            (fun i => f (Equiv.swap (cellEquiv ⟨j₁, r₁⟩) (cellEquiv b) i))) =
        (∑ r₂ ∈ Finset.univ.erase r₁,
          rawSlaterVec n d μ hμ
            (fun i => f (Equiv.swap (cellEquiv ⟨j₁, r₁⟩) (cellEquiv ⟨j₁, r₂⟩) i))) +
        (∑ j₂ ∈ Finset.univ.erase j₁, ∑ r₂ : Fin (D.colLen j₂.1),
          rawSlaterVec n d μ hμ
            (fun i => f (Equiv.swap (cellEquiv ⟨j₁, r₁⟩) (cellEquiv ⟨j₂, r₂⟩) i))) := by
      intro j₁ r₁
      rw [← Finset.sum_filter_add_sum_filter_not
        (s := (Finset.univ : Finset (Σ j : Fin W, Fin (D.colLen j.1))).erase ⟨j₁, r₁⟩)
        (p := fun b : Σ j : Fin W, Fin (D.colLen j.1) => b.1 = j₁)]
      congr 1
      · symm
        refine Finset.sum_bij
          (fun r₂ _ => (⟨j₁, r₂⟩ : Σ j : Fin W, Fin (D.colLen j.1))) ?_ ?_ ?_ ?_
        · intro r₂ hr₂
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
          intro h; exact (Finset.mem_erase.mp hr₂).1 (eq_of_heq (Sigma.mk.inj h).2)
        · intro r₂ _ r₂' _ h
          exact eq_of_heq (Sigma.mk.inj h).2
        · intro ⟨j, r⟩ hb
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hb
          rcases hb with ⟨hne, rfl⟩
          exact ⟨r, Finset.mem_erase.mpr ⟨fun h => hne (by subst h; rfl), Finset.mem_univ _⟩, rfl⟩
        · intro _ _; rfl
      · symm
        have hsig := Finset.sum_sigma (Finset.univ.erase j₁)
          (fun j₂ : Fin W => (Finset.univ : Finset (Fin (D.colLen j₂.1))))
          (fun x : Σ j : Fin W, Fin (D.colLen j.1) =>
            rawSlaterVec n d μ hμ fun i => f (Equiv.swap (cellEquiv ⟨j₁, r₁⟩) (cellEquiv x) i))
        rw [← hsig]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext ⟨j, r⟩
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_sigma]
        constructor
        · intro hne; exact ⟨fun h => hne (Sigma.mk.inj h).1, hne⟩
        · rintro ⟨_, hne⟩; exact hne
    simp_rw [hsplit_a, Finset.sum_add_distrib]
    congr 1
    -- Pair j₁ < j₂ with j₂ < j₁ via symmetry of swap
    have hgt_col :
        (∑ j₁ : Fin W, ∑ r₁ : Fin (D.colLen j₁.1),
          ∑ j₂ ∈ Finset.univ.erase j₁, ∑ r₂ : Fin (D.colLen j₂.1),
            rawSlaterVec n d μ hμ
              (fun i => f (Equiv.swap (cellEquiv ⟨j₁, r₁⟩) (cellEquiv ⟨j₂, r₂⟩) i))) =
        (∑ j₁ : Fin W, ∑ j₂ ∈ Finset.univ.filter (fun j₂ : Fin W => j₁ < j₂),
          ∑ r₁ : Fin (D.colLen j₁.1), ∑ r₂ : Fin (D.colLen j₂.1),
            rawSlaterVec n d μ hμ
              (fun i => f (Equiv.swap (cellEquiv ⟨j₁, r₁⟩) (cellEquiv ⟨j₂, r₂⟩) i))) +
        (∑ j₁ : Fin W, ∑ j₂ ∈ Finset.univ.filter (fun j₂ : Fin W => j₂ < j₁),
          ∑ r₁ : Fin (D.colLen j₁.1), ∑ r₂ : Fin (D.colLen j₂.1),
            rawSlaterVec n d μ hμ
              (fun i => f (Equiv.swap (cellEquiv ⟨j₁, r₁⟩) (cellEquiv ⟨j₂, r₂⟩) i))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.sum_comm]
      rw [← Finset.sum_union (disjoint_filter_lt_gt j₁), filter_lt_union_filter_gt j₁]
    have hsym_col :
        (∑ j₁ : Fin W, ∑ j₂ ∈ Finset.univ.filter (fun j₂ : Fin W => j₂ < j₁),
          ∑ r₁ : Fin (D.colLen j₁.1), ∑ r₂ : Fin (D.colLen j₂.1),
            rawSlaterVec n d μ hμ
              (fun i => f (Equiv.swap (cellEquiv ⟨j₁, r₁⟩) (cellEquiv ⟨j₂, r₂⟩) i))) =
        (∑ j₁ : Fin W, ∑ j₂ ∈ Finset.univ.filter (fun j₂ : Fin W => j₁ < j₂),
          ∑ r₁ : Fin (D.colLen j₁.1), ∑ r₂ : Fin (D.colLen j₂.1),
            rawSlaterVec n d μ hμ
              (fun i => f (Equiv.swap (cellEquiv ⟨j₁, r₁⟩) (cellEquiv ⟨j₂, r₂⟩) i))) := by
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
      by_cases h : j₁ < j₂
      · simp only [h, ↓reduceIte]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => by
          rw [Equiv.swap_comm]
      · simp [h]
    rw [hgt_col, hsym_col, two_mul]
  rw [hsplit_col]
  -- Evaluate same-column sum: - ∑_j h_j (h_j - 1) * rawSlaterVec f
  have hsame_val :
      (∑ j : Fin W, ∑ r₁ : Fin (D.colLen j.1), ∑ r₂ ∈ Finset.univ.erase r₁,
        rawSlaterVec n d μ hμ
          (fun i => f (Equiv.swap (cellEquiv ⟨j, r₁⟩) (cellEquiv ⟨j, r₂⟩) i))) =
      -(∑ j : Fin W, ((D.colLen j.1 : ℂ) * ((D.colLen j.1 : ℂ) - 1))) *
        rawSlaterVec n d μ hμ f := by
    have ht : ∀ (j : Fin W) (r₁ : Fin (D.colLen j.1)) (r₂ : Fin (D.colLen j.1)),
        r₂ ∈ Finset.univ.erase r₁ →
        rawSlaterVec n d μ hμ
          (fun i => f (Equiv.swap (cellEquiv ⟨j, r₁⟩) (cellEquiv ⟨j, r₂⟩) i)) =
        -rawSlaterVec n d μ hμ f := by
      intro j r₁ r₂ hr₂
      have hne : r₁ ≠ r₂ := (Finset.mem_erase.mp hr₂).1.symm
      rw [hraw_col_act _ (hsame_col_swap j r₁ r₂ hne)]
      have hne_c : cellEquiv ⟨j, r₁⟩ ≠ cellEquiv ⟨j, r₂⟩ :=
        fun h => hne (eq_of_heq (Sigma.mk.inj (cellEquiv.injective h)).2)
      rw [Equiv.Perm.sign_swap hne_c]
      simp
    have hj_sum : ∀ j : Fin W,
        (∑ r₁ : Fin (D.colLen j.1), ∑ r₂ ∈ Finset.univ.erase r₁,
          rawSlaterVec n d μ hμ
            (fun i => f (Equiv.swap (cellEquiv ⟨j, r₁⟩) (cellEquiv ⟨j, r₂⟩) i))) =
        -((D.colLen j.1 : ℂ) * ((D.colLen j.1 : ℂ) - 1)) * rawSlaterVec n d μ hμ f := by
      intro j
      have h1 : ∀ r₁ : Fin (D.colLen j.1),
          (∑ r₂ ∈ Finset.univ.erase r₁,
            rawSlaterVec n d μ hμ
              (fun i => f (Equiv.swap (cellEquiv ⟨j, r₁⟩) (cellEquiv ⟨j, r₂⟩) i))) =
          -(((D.colLen j.1 - 1 : ℕ) : ℂ) * rawSlaterVec n d μ hμ f) := by
        intro r₁
        rw [Finset.sum_congr rfl (ht j r₁), Finset.sum_const, Finset.card_erase_of_mem
          (Finset.mem_univ r₁), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rcases Nat.eq_zero_or_pos (D.colLen j.1) with h0 | hpos
      · simp [h0]
      · rw [Nat.cast_sub hpos]; push_cast; ring
    simp_rw [hj_sum, ← Finset.sum_mul, Finset.sum_neg_distrib]
  -- Evaluate inter-column sum for j₁ < j₂: + h_{j₂} * rawSlaterVec f!
  have hinter_val : ∀ (j₁ j₂ : Fin W), j₁ < j₂ →
      (∑ r₁ : Fin (D.colLen j₁.1), ∑ r₂ : Fin (D.colLen j₂.1),
        rawSlaterVec n d μ hμ
          (fun i => f (Equiv.swap (cellEquiv ⟨j₁, r₁⟩) (cellEquiv ⟨j₂, r₂⟩) i))) =
      (D.colLen j₂.1 : ℂ) * rawSlaterVec n d μ hμ f := by
    intro j₁ j₂ hj12
    have hle : D.colLen j₂.1 ≤ D.colLen j₁.1 := D.colLen_anti j₁.1 j₂.1 (le_of_lt hj12)
    have hne_j : j₁ ≠ j₂ := ne_of_lt hj12
    by_cases hf : rawSlaterVec n d μ hμ f = 0
    · -- Fixed-point-free sign-reversing involution on pairs (r₁, r₂) with nonzero summand!
      rw [hf, mul_zero]
      have hcol_r2 : ∀ r₂ : Fin (D.colLen j₂.1),
          (∑ r₁ : Fin (D.colLen j₁.1),
            rawSlaterVec n d μ hμ
              (fun i => f (Equiv.swap (cellEquiv ⟨j₁, r₁⟩) (cellEquiv ⟨j₂, r₂⟩) i))) = 0 := by
        intro r₂
        let c₂ := cellEquiv ⟨j₂, r₂⟩
        let S : Finset (Fin (D.colLen j₁.1)) := Finset.univ.filter fun r₁ =>
          rawSlaterVec n d μ hμ (fun i => f (Equiv.swap (cellEquiv ⟨j₁, r₁⟩) c₂ i)) ≠ 0
        rw [← Finset.sum_subset (Finset.subset_univ S) (fun r₁ _ hr₁ => by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hr₁; exact hr₁)]
        -- For every r₁ ∈ S, there is a unique partner r₁' ≠ r₁ in col j₁ with f(r₁') = f(r₁)!
        have hpartner : ∀ r₁ ∈ S,
            ∃! r₁' : Fin (D.colLen j₁.1), r₁' ≠ r₁ ∧
              f (cellEquiv ⟨j₁, r₁'⟩) = f (cellEquiv ⟨j₁, r₁⟩) := by
          intro r₁ hr₁
          have hnz : rawSlaterVec n d μ hμ
              (fun i => f (Equiv.swap (cellEquiv ⟨j₁, r₁⟩) c₂ i)) ≠ 0 :=
            (Finset.mem_filter.mp hr₁).2
          have hne_val : f (cellEquiv ⟨j₁, r₁⟩) ≠ f c₂ := by
            intro heq
            have hfix : (fun i => f (Equiv.swap (cellEquiv ⟨j₁, r₁⟩) c₂ i)) = f := by
              funext i
              by_cases hi1 : i = cellEquiv ⟨j₁, r₁⟩
              · subst hi1; rw [Equiv.swap_apply_left, heq]
              · by_cases hi2 : i = c₂
                · subst hi2; rw [Equiv.swap_apply_right, heq]
                · rw [Equiv.swap_apply_of_ne_of_ne hi1 hi2]
            rw [hfix] at hnz; exact hnz hf
          let g := fun i => f (Equiv.swap (cellEquiv ⟨j₁, r₁⟩) c₂ i)
          have hg1 := hcol_img g hnz j₁
          have hg2 := hcol_img g hnz j₂
          -- a := f(cellEquiv ⟨j₁, r₁⟩) = g(c₂) has a.1 < colLen j₂ ≤ colLen j₁
          have ha_lt : (f (cellEquiv ⟨j₁, r₁⟩)).1 < D.colLen j₁.1 := by
            have h1 := hg2.1 r₂
            have hgc2 : g c₂ = f (cellEquiv ⟨j₁, r₁⟩) := by simp [g, c₂]
            exact lt_of_lt_of_le (hgc2 ▸ h1) hle
          -- g maps col j₁ bijectively onto {c : Fin d | c.1 < colLen j₁}, so ∃! r₁' with g(r₁') = a
          let img1 : Fin (D.colLen j₁.1) → Fin (D.colLen j₁.1) :=
            fun r => ⟨(g (cellEquiv ⟨j₁, r⟩)).1, hg1.1 r⟩
          have himg_bij : Function.Bijective img1 :=
            Finite.injective_iff_bijective.mp fun a b h => by
              have hval : (g (cellEquiv ⟨j₁, a⟩)).1 = (g (cellEquiv ⟨j₁, b⟩)).1 :=
                congrArg (Fin.val (n := D.colLen j₁.1)) h
              exact hg1.2 (Fin.ext hval)
          obtain ⟨r₁', hr₁'⟩ := himg_bij.2 ⟨(f (cellEquiv ⟨j₁, r₁⟩)).1, ha_lt⟩
          have hgr₁' : g (cellEquiv ⟨j₁, r₁'⟩) = f (cellEquiv ⟨j₁, r₁⟩) := by
            have hval : (g (cellEquiv ⟨j₁, r₁'⟩)).1 = (f (cellEquiv ⟨j₁, r₁⟩)).1 :=
              congrArg (Fin.val (n := D.colLen j₁.1)) hr₁'
            exact Fin.ext hval
          have hne_r : r₁' ≠ r₁ := by
            intro heq; subst heq
            have : g (cellEquiv ⟨j₁, r₁'⟩) = f c₂ := by simp [g]
            exact hne_val (hgr₁'.symm.trans this)
          have hne_c1 : cellEquiv ⟨j₁, r₁'⟩ ≠ cellEquiv ⟨j₁, r₁⟩ :=
            fun h => hne_r (eq_of_heq (Sigma.mk.inj (cellEquiv.injective h)).2)
          have hne_c2 : cellEquiv ⟨j₁, r₁'⟩ ≠ c₂ :=
            fun h => hne_j (Sigma.mk.inj (cellEquiv.injective h)).1
          have hf_eq : f (cellEquiv ⟨j₁, r₁'⟩) = f (cellEquiv ⟨j₁, r₁⟩) := by
            have h1 : g (cellEquiv ⟨j₁, r₁'⟩) = f (cellEquiv ⟨j₁, r₁'⟩) := by
              simp [g, Equiv.swap_apply_of_ne_of_ne hne_c1 hne_c2]
            exact h1.symm.trans hgr₁'
          refine ⟨r₁', ⟨hne_r, hf_eq⟩, ?_⟩
          rintro r'' ⟨hne'', hf''⟩
          have hne_c1'' : cellEquiv ⟨j₁, r''⟩ ≠ cellEquiv ⟨j₁, r₁⟩ :=
            fun h => hne'' (eq_of_heq (Sigma.mk.inj (cellEquiv.injective h)).2)
          have hne_c2'' : cellEquiv ⟨j₁, r''⟩ ≠ c₂ :=
            fun h => hne_j (Sigma.mk.inj (cellEquiv.injective h)).1
          have hg'' : g (cellEquiv ⟨j₁, r''⟩) = g (cellEquiv ⟨j₁, r₁'⟩) := by
            rw [hgr₁']
            simpa [g, Equiv.swap_apply_of_ne_of_ne hne_c1'' hne_c2''] using hf''
          exact hg1.2 hg''
        -- Define the involution τ on S using Classical.choose (private, inside proof)
        let τ : Fin (D.colLen j₁.1) → Fin (D.colLen j₁.1) := fun r₁ =>
          if h : r₁ ∈ S then Classical.choose (hpartner r₁ h) else r₁
        have hτ_spec : ∀ r₁ (hr₁ : r₁ ∈ S),
            τ r₁ ≠ r₁ ∧ f (cellEquiv ⟨j₁, τ r₁⟩) = f (cellEquiv ⟨j₁, r₁⟩) := fun r₁ hr₁ => by
          simpa [τ, hr₁] using (Classical.choose_spec (hpartner r₁ hr₁)).1
        have hτ_swap_eq : ∀ r₁ (hr₁ : r₁ ∈ S),
            (fun i => f (Equiv.swap (cellEquiv ⟨j₁, τ r₁⟩) c₂ i)) =
            fun i => (fun k => f (Equiv.swap (cellEquiv ⟨j₁, r₁⟩) c₂ k))
              (Equiv.swap (cellEquiv ⟨j₁, r₁⟩) (cellEquiv ⟨j₁, τ r₁⟩) i) := by
          intro r₁ hr₁
          rcases hτ_spec r₁ hr₁ with ⟨hne_r, hfeq⟩
          have hne_1 : cellEquiv ⟨j₁, r₁⟩ ≠ cellEquiv ⟨j₁, τ r₁⟩ :=
            fun h => hne_r (eq_of_heq (Sigma.mk.inj (cellEquiv.injective h)).2).symm
          have hne_2 : c₂ ≠ cellEquiv ⟨j₁, r₁⟩ :=
            fun h => hne_j (Sigma.mk.inj (cellEquiv.injective h)).1.symm
          have hne_3 : c₂ ≠ cellEquiv ⟨j₁, τ r₁⟩ :=
            fun h => hne_j (Sigma.mk.inj (cellEquiv.injective h)).1.symm
          funext i
          dsimp only
          by_cases hi1 : i = cellEquiv ⟨j₁, r₁⟩
          · subst hi1
            rw [Equiv.swap_apply_of_ne_of_ne hne_1 hne_2.symm, Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne hne_1.symm hne_3.symm, hfeq]
          · by_cases hi2 : i = cellEquiv ⟨j₁, τ r₁⟩
            · subst hi2
              rw [Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_left]
            · by_cases hi3 : i = c₂
              · subst hi3
                rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hne_2 hne_3,
                  Equiv.swap_apply_right, hfeq]
              · rw [Equiv.swap_apply_of_ne_of_ne hi2 hi3,
                  Equiv.swap_apply_of_ne_of_ne hi1 hi2,
                  Equiv.swap_apply_of_ne_of_ne hi1 hi3]
        have hτ_neg : ∀ r₁ (hr₁ : r₁ ∈ S),
            rawSlaterVec n d μ hμ (fun i => f (Equiv.swap (cellEquiv ⟨j₁, τ r₁⟩) c₂ i)) =
            -rawSlaterVec n d μ hμ (fun i => f (Equiv.swap (cellEquiv ⟨j₁, r₁⟩) c₂ i)) := by
          intro r₁ hr₁
          have hne_r := (hτ_spec r₁ hr₁).1.symm
          have hne_c : cellEquiv ⟨j₁, r₁⟩ ≠ cellEquiv ⟨j₁, τ r₁⟩ :=
            fun h => hne_r (eq_of_heq (Sigma.mk.inj (cellEquiv.injective h)).2)
          have hact := hraw_col_act _ (hsame_col_swap j₁ r₁ (τ r₁) hne_r)
            (fun k => f (Equiv.swap (cellEquiv ⟨j₁, r₁⟩) c₂ k))
          rw [hτ_swap_eq r₁ hr₁, hact, Equiv.Perm.sign_swap hne_c]
          simp
        have hτ_mem : ∀ r₁ ∈ S, τ r₁ ∈ S := fun r₁ hr₁ => by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hτ_neg r₁ hr₁, neg_ne_zero]
          exact (Finset.mem_filter.mp hr₁).2
        have hτ_inv : ∀ r₁ ∈ S, τ (τ r₁) = r₁ := fun r₁ hr₁ => by
          have hmem' := hτ_mem r₁ hr₁
          have hspec := Classical.choose_spec (hpartner (τ r₁) hmem')
          have huniq := hspec.2 r₁ ⟨(hτ_spec r₁ hr₁).1.symm, (hτ_spec r₁ hr₁).2.symm⟩
          have hdef : τ (τ r₁) = Classical.choose (hpartner (τ r₁) hmem') := by
            dsimp only [τ]; rw [dite_eq_left hmem']
          rw [hdef, ← huniq]
        have hsum_eq :
            ∑ r₁ ∈ S, rawSlaterVec n d μ hμ
              (fun i => f (Equiv.swap (cellEquiv ⟨j₁, r₁⟩) c₂ i)) =
            -(∑ r₁ ∈ S, rawSlaterVec n d μ hμ
              (fun i => f (Equiv.swap (cellEquiv ⟨j₁, r₁⟩) c₂ i))) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_bij (fun r₁ _ => τ r₁) hτ_mem
            (fun a ha b hb h => by rw [← hτ_inv a ha, ← hτ_inv b hb, h])
            (fun b hb => ⟨τ b, hτ_mem b hb, hτ_inv b hb⟩)
            (fun r₁ hr₁ => by rw [hτ_neg r₁ hr₁, neg_neg])
        have h2z : (2 : ℂ) * ∑ r₁ ∈ S, rawSlaterVec n d μ hμ
            (fun i => f (Equiv.swap (cellEquiv ⟨j₁, r₁⟩) c₂ i)) = 0 := by
          linear_combination hsum_eq
        exact (mul_eq_zero.mp h2z).resolve_left (by norm_num)
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun r₂ _ => hcol_r2 r₂
    · -- Case rawSlaterVec f ≠ 0: only pairs with f(r₁) = f(r₂) survive, exactly h_{j₂} of them!
      have hf1 := hcol_img f hf j₁
      have hf2 := hcol_img f hf j₂
      let img1 : Fin (D.colLen j₁.1) → Fin (D.colLen j₁.1) :=
        fun r => ⟨(f (cellEquiv ⟨j₁, r⟩)).1, hf1.1 r⟩
      have himg_bij : Function.Bijective img1 :=
        Finite.injective_iff_bijective.mp fun a b h => by
          have hval : (f (cellEquiv ⟨j₁, a⟩)).1 = (f (cellEquiv ⟨j₁, b⟩)).1 :=
            congrArg (Fin.val (n := D.colLen j₁.1)) h
          exact hf1.2 (Fin.ext hval)
      rw [Finset.sum_comm]
      have hfor_r2 : ∀ r₂ : Fin (D.colLen j₂.1),
          (∑ r₁ : Fin (D.colLen j₁.1),
            rawSlaterVec n d μ hμ
              (fun i => f (Equiv.swap (cellEquiv ⟨j₁, r₁⟩) (cellEquiv ⟨j₂, r₂⟩) i))) =
          rawSlaterVec n d μ hμ f := by
        intro r₂
        obtain ⟨r₁₀, hr₁₀⟩ := himg_bij.2 ⟨(f (cellEquiv ⟨j₂, r₂⟩)).1, lt_of_lt_of_le (hf2.1 r₂) hle⟩
        have hval_eq : f (cellEquiv ⟨j₁, r₁₀⟩) = f (cellEquiv ⟨j₂, r₂⟩) := by
          have hval : (f (cellEquiv ⟨j₁, r₁₀⟩)).1 = (f (cellEquiv ⟨j₂, r₂⟩)).1 :=
            congrArg (Fin.val (n := D.colLen j₁.1)) hr₁₀
          exact Fin.ext hval
        rw [Finset.sum_eq_single r₁₀]
        · have hfix : (fun i => f (Equiv.swap (cellEquiv ⟨j₁, r₁₀⟩) (cellEquiv ⟨j₂, r₂⟩) i)) =
          f := by
            funext i
            by_cases hi1 : i = cellEquiv ⟨j₁, r₁₀⟩
            · subst hi1; rw [Equiv.swap_apply_left, hval_eq]
            · by_cases hi2 : i = cellEquiv ⟨j₂, r₂⟩
              · subst hi2; rw [Equiv.swap_apply_right, hval_eq]
              · rw [Equiv.swap_apply_of_ne_of_ne hi1 hi2]
          rw [hfix]
        · intro r₁ _ hr₁
          by_contra hnz
          have hg1 := hcol_img _ hnz j₁
          have hne_c1 : cellEquiv ⟨j₁, r₁₀⟩ ≠ cellEquiv ⟨j₁, r₁⟩ :=
            fun h => hr₁ (eq_of_heq (Sigma.mk.inj (cellEquiv.injective h)).2).symm
          have hne_c2 : cellEquiv ⟨j₁, r₁₀⟩ ≠ cellEquiv ⟨j₂, r₂⟩ :=
            fun h => hne_j (Sigma.mk.inj (cellEquiv.injective h)).1
          have hdup : (fun i => f (Equiv.swap (cellEquiv ⟨j₁, r₁⟩) (cellEquiv ⟨j₂, r₂⟩) i))
                (cellEquiv ⟨j₁, r₁₀⟩) =
              (fun i => f (Equiv.swap (cellEquiv ⟨j₁, r₁⟩) (cellEquiv ⟨j₂, r₂⟩) i))
                (cellEquiv ⟨j₁, r₁⟩) := by
            simp only [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne_c1 hne_c2, hval_eq]
          exact hr₁ (hg1.2 hdup).symm
        · simp
      simp_rw [hfor_r2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsame_val]
  have hinter_sum :
      (∑ j₁ : Fin W, ∑ j₂ ∈ Finset.univ.filter (fun j₂ : Fin W => j₁ < j₂),
        ∑ r₁ : Fin (D.colLen j₁.1), ∑ r₂ : Fin (D.colLen j₂.1),
          rawSlaterVec n d μ hμ
            (fun i => f (Equiv.swap (cellEquiv ⟨j₁, r₁⟩) (cellEquiv ⟨j₂, r₂⟩) i))) =
      (∑ j₂ : Fin W, (j₂.1 : ℂ) * (D.colLen j₂.1 : ℂ)) * rawSlaterVec n d μ hμ f := by
    have h1 : ∀ j₁ : Fin W,
        (∑ j₂ ∈ Finset.univ.filter (fun j₂ : Fin W => j₁ < j₂),
          ∑ r₁ : Fin (D.colLen j₁.1), ∑ r₂ : Fin (D.colLen j₂.1),
            rawSlaterVec n d μ hμ
              (fun i => f (Equiv.swap (cellEquiv ⟨j₁, r₁⟩) (cellEquiv ⟨j₂, r₂⟩) i))) =
        ∑ j₂ ∈ Finset.univ.filter (fun j₂ : Fin W => j₁ < j₂),
          (D.colLen j₂.1 : ℂ) * rawSlaterVec n d μ hμ f := fun j₁ =>
      Finset.sum_congr rfl fun j₂ hj₂ => hinter_val j₁ j₂ (Finset.mem_filter.mp hj₂).2
    simp_rw [h1, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j₂ _ => ?_
    have hcard_lt : (Finset.univ.filter fun j₁ : Fin W => j₁ < j₂).card = j₂.1 := by
      have heq : (Finset.univ.filter fun j₁ : Fin W => j₁ < j₂) =
          (Finset.range j₂.1).attach.image
            (fun k => ⟨k.1, lt_trans (Finset.mem_range.mp k.2) j₂.2⟩) := by
        ext j₁; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image, Finset.mem_attach, Subtype.exists, Finset.mem_range]
        constructor
        · intro h; exact ⟨j₁.1, h, Fin.ext rfl⟩
        · rintro ⟨k, hk, hkj⟩
          have : j₁.1 = k := congrArg Fin.val hkj.symm
          exact Fin.lt_def.mpr (this ▸ hk)
      rw [heq, Finset.card_image_of_injective _ (fun a b h => by
        apply Subtype.ext; exact congrArg Fin.val h), Finset.card_attach, Finset.card_range]
    rw [hcard_lt]
  rw [hinter_sum]
  -- Match the scalar against partitionContent μ summed by columns!
  have hcont_col : (2 : ℂ) * (partitionContent μ : ℂ) =
      (2 : ℂ) * (∑ j : Fin W, (j.1 : ℂ) * (D.colLen j.1 : ℂ)) -
        ∑ j : Fin W, (D.colLen j.1 : ℂ) * ((D.colLen j.1 : ℂ) - 1) := by
    have hcells : D.cells = Finset.univ.biUnion fun j : Fin W =>
        (Finset.range (D.colLen j.1)).map
          ⟨fun r => (r, j.1), fun _ _ h => (Prod.mk.inj h).1⟩ := by
      ext ⟨r, c⟩
      simp only [YoungDiagram.mem_cells, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_map, Finset.mem_range]
      constructor
      · intro hmem
        have hc : c < W := YoungDiagram.mem_iff_lt_rowLen.mp
          (D.isLowerSet (Prod.mk_le_mk.mpr ⟨Nat.zero_le r, le_rfl⟩) hmem)
        exact ⟨⟨c, hc⟩, r, YoungDiagram.mem_iff_lt_colLen.mp hmem, rfl⟩
      · rintro ⟨j, r', hr', hEq⟩
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact YoungDiagram.mem_iff_lt_colLen.mpr hr'
    have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin W)) : Set (Fin W))
        (fun j : Fin W => (Finset.range (D.colLen j.1)).map
          ⟨fun r => (r, j.1), fun _ _ h => (Prod.mk.inj h).1⟩) := by
      intro j₁ _ j₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_map, Finset.mem_range] at hp₁ hp₂
      rcases hp₁ with ⟨_, _, rfl⟩; rcases hp₂ with ⟨_, _, h⟩
      exact hne (Fin.ext (Prod.mk.inj h).2.symm)
    have hsum : (partitionContent μ : ℂ) =
        ∑ j : Fin W, ∑ r ∈ Finset.range (D.colLen j.1), ((j.1 : ℂ) - (r : ℂ)) := by
      unfold partitionContent
      rw [hcells, Finset.sum_biUnion hdisj]
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun r _ => rfl
    rw [hsum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have htri : (2 : ℂ) * ∑ r ∈ Finset.range (D.colLen j.1), (r : ℂ) =
        (D.colLen j.1 : ℂ) * ((D.colLen j.1 : ℂ) - 1) := by
      have hnat : 2 * ∑ r ∈ Finset.range (D.colLen j.1), r = D.colLen j.1 * (D.colLen j.1 - 1) := by
        have h := Finset.sum_range_id_mul_two (D.colLen j.1); linarith
      rcases Nat.eq_zero_or_pos (D.colLen j.1) with h0 | hpos
      · simp [h0]
      · have hcast : (2 : ℂ) * ∑ r ∈ Finset.range (D.colLen j.1), (r : ℂ) =
            (D.colLen j.1 : ℂ) * (((D.colLen j.1 - 1 : ℕ) : ℂ)) := by
          have h := congrArg (Nat.cast (R := ℂ)) hnat
          push_cast at h
          exact h
        rw [Nat.cast_sub hpos] at hcast
        simpa using hcast
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub, htri]
    ring
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination -(2 : ℂ)⁻¹ * rawSlaterVec n d μ hμ f * hcont_col

/-- **Frobenius transposition-sum eigenvalue on `youngProj`**:
`transpositionSum n d * youngProj n d μ = (partitionContent μ : ℂ) • youngProj n d μ`. -/
theorem transpositionSum_mul_youngProj {n d : ℕ} (μ : n.Partition) (hμ : μ.parts.card ≤ d) :
    transpositionSum n d * youngProj n d μ = (partitionContent μ : ℂ) • youngProj n d μ := by
  have hT_slater : transpositionSum n d * slaterProj n d μ hμ =
      (partitionContent μ : ℂ) • slaterProj n d μ hμ := by
    ext x y
    simp only [Matrix.mul_apply, slaterProj_apply, Matrix.smul_apply, smul_eq_mul]
    have hfac : ∑ z, transpositionSum n d x z *
          (slaterVec n d μ hμ z * star (slaterVec n d μ hμ y)) =
        (transpositionSum n d *ᵥ slaterVec n d μ hμ) x * star (slaterVec n d μ hμ y) := by
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => by ring
    have hv : transpositionSum n d *ᵥ slaterVec n d μ hμ =
        (partitionContent μ : ℂ) • slaterVec n d μ hμ := by
      rw [slaterVec_eq_smul_rawSlaterVec, Matrix.mulVec_smul,
        transpositionSum_mulVec_rawSlaterVec μ hμ, smul_comm]
    rw [hfac, hv]
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hT_kd : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      transpositionSum n d * keylDensity n d μ hμ U =
        (partitionContent μ : ℂ) • keylDensity n d μ hμ U := by
    intro U
    simp only [keylDensity_eq, Matrix.mul_smul, Finset.mul_sum, smul_comm (partitionContent μ : ℂ)]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    set W := permTensorMatrix n d π * tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ)
    have hcommW : transpositionSum n d * W = W * transpositionSum n d := by
      calc transpositionSum n d * (permTensorMatrix n d π *
              tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ))
          = (transpositionSum n d * permTensorMatrix n d π) *
              tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ) := by rw [Matrix.mul_assoc]
        _ = permTensorMatrix n d π * (transpositionSum n d *
              tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ)) := by
            rw [commute_transpositionSum_permTensorMatrix, Matrix.mul_assoc]
        _ = (permTensorMatrix n d π * tensorPowerState n (U : Matrix (Fin d) (Fin d) ℂ)) *
              transpositionSum n d := by
            rw [commute_transpositionSum_tensorPowerState, ← Matrix.mul_assoc]
    calc transpositionSum n d * (W * slaterProj n d μ hμ * Wᴴ)
        = (transpositionSum n d * W) * slaterProj n d μ hμ * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = W * (transpositionSum n d * slaterProj n d μ hμ) * Wᴴ := by
          rw [hcommW]; simp only [Matrix.mul_assoc]
      _ = (partitionContent μ : ℂ) • (W * slaterProj n d μ hμ * Wᴴ) := by
          rw [hT_slater, Matrix.mul_smul, Matrix.smul_mul]
  rw [← keylOp_eq_youngProj n d μ hμ]
  let _ : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := borel _
  have : BorelSpace (Matrix.unitaryGroup (Fin d) ℂ) := ⟨rfl⟩
  have hmeas_eq := unitaryHaarProb_eq d
  have hint : ∀ a b, Integrable (fun U => keylDensity n d μ hμ U a b) (unitaryHaarProb d) := by
    intro a b; rw [hmeas_eq]
    exact ((continuous_apply b).comp ((continuous_apply a).comp
      (continuous_keylDensity n d μ hμ))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  ext x y
  simp only [Matrix.mul_apply, keylOp_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← MeasureTheory.integral_const_mul]
  have hsum : ∑ z : Fin n → Fin d, transpositionSum n d x z *
        ∫ U : Matrix.unitaryGroup (Fin d) ℂ, keylDensity n d μ hμ U z y ∂(unitaryHaarProb d) =
      ∫ U : Matrix.unitaryGroup (Fin d) ℂ,
        (transpositionSum n d * keylDensity n d μ hμ U) x y ∂(unitaryHaarProb d) := by
    simp only [Matrix.mul_apply]
    rw [MeasureTheory.integral_finsetSum _ fun z _ => (hint z y).const_mul _]
    refine Finset.sum_congr rfl fun z _ => (MeasureTheory.integral_const_mul _ _).symm
  rw [hsum]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  rw [hT_kd U]; rfl

/-- Expected partition content under Schur–Weyl sampling equals `(n(n-1)/2) Tr(ρ²)`. -/
theorem sum_partitionContent_mul_trace_youngProj {n d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsDensityMatrix ρ) :
    ∑ μ : {μ : n.Partition // μ.parts.card ≤ d},
      (partitionContent μ.1 : ℝ) * (youngProj n d μ.1 * tensorPowerState n ρ).trace.re =
    ((n : ℝ) * ((n : ℝ) - 1) / 2) * (ρ * ρ).trace.re := by
  have hcomplex : ∑ μ : {μ : n.Partition // μ.parts.card ≤ d},
      (partitionContent μ.1 : ℂ) * (youngProj n d μ.1 * tensorPowerState n ρ).trace =
      (transpositionSum n d * tensorPowerState n ρ).trace := by
    have ht : ∀ μ : {μ : n.Partition // μ.parts.card ≤ d},
        (partitionContent μ.1 : ℂ) * (youngProj n d μ.1 * tensorPowerState n ρ).trace =
        (transpositionSum n d * youngProj n d μ.1 * tensorPowerState n ρ).trace := fun μ => by
      rw [transpositionSum_mul_youngProj μ.1 μ.2, Matrix.smul_mul, trace_smul, smul_eq_mul]
    simp_rw [ht, ← trace_sum, ← Finset.sum_mul, ← Finset.mul_sum,
      sum_youngProj_subtype_eq_one, Matrix.mul_one]
  -- Compute Tr(P_{(p,q)} * ρ^{⊗ n}) = Tr(ρ²) for p ≠ q
  have hswap_tr : ∀ {p q : Fin n}, p ≠ q →
      (permTensorMatrix n d (Equiv.swap p q) * tensorPowerState n ρ).trace = (ρ * ρ).trace := by
    intro p q hpq
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, permTensorMatrix_apply,
      tensorPowerState_apply]
    have hinner : ∀ x : Fin n → Fin d,
        ∑ y : Fin n → Fin d,
            (if x = fun i => y ((Equiv.swap p q).symm i) then (1 : ℂ) else 0) *
            ∏ i : Fin n, ρ (y i) (x i) =
          (ρ (x q) (x p) * ρ (x p) (x q)) *
            ∏ i ∈ (Finset.univ.erase p).erase q, ρ (x i) (x i) := by
      intro x
      rw [Finset.sum_eq_single (fun i => x (Equiv.swap p q i))]
      · simp only [Equiv.symm_swap, Equiv.swap_apply_self, ↓reduceIte, one_mul]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p),
          ← Finset.mul_prod_erase (Finset.univ.erase p) _
            (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩)]
        simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
        rw [← mul_assoc]
        congr 1
        refine Finset.prod_congr rfl fun i hi => ?_
        have hiq : i ≠ q := (Finset.mem_erase.mp hi).1
        have hip : i ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        rw [Equiv.swap_apply_of_ne_of_ne hip hiq]
      · intro y _ hy
        have hne : x ≠ fun i => y (Equiv.swap p q i) := by
          intro h; apply hy; funext i; rw [h]; simp
        simp [Equiv.symm_swap, hne]
      · simp
    simp_rw [hinner]
    -- Factor sum over x : Fin n → Fin d into (x p, x q) and the remaining indices!
    let rest := (Finset.univ.erase p).erase q
    let e : (Fin n → Fin d) ≃ (Fin d × Fin d) × (rest → Fin d) :=
      { toFun := fun x => ((x p, x q), fun i => x i.1)
        invFun := fun ⟨⟨a, b⟩, r⟩ i =>
          if h1 : i = p then a else if h2 : i = q then b
          else r ⟨i, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩⟩⟩
        left_inv := fun x => by
          funext i
          by_cases h1 : i = p
          · subst h1; simp
          · by_cases h2 : i = q
            · subst h2; simp [h1]
            · simp [h1, h2]
        right_inv := fun ⟨⟨a, b⟩, r⟩ => by
          ext
          · simp
          · simp [hpq.symm]
          · rename_i i
            have hiq : i.1 ≠ q := (Finset.mem_erase.mp i.2).1
            have hip : i.1 ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp i.2).2).1
            simp [hip, hiq] }
    rw [← e.symm.sum_comp]
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ (ab : Fin d × Fin d) (r : rest → Fin d),
        ρ (e.symm (ab, r) q) (e.symm (ab, r) p) * ρ (e.symm (ab, r) p) (e.symm (ab, r) q) *
          ∏ i ∈ rest, ρ (e.symm (ab, r) i) (e.symm (ab, r) i) =
        (ρ ab.2 ab.1 * ρ ab.1 ab.2) * ∏ i : rest, ρ (r i) (r i) := by
      intro ⟨a, b⟩ r
      have hep : e.symm ((a, b), r) p = a := by simp [e]
      have heq : e.symm ((a, b), r) q = b := by simp [e, hpq.symm]
      rw [hep, heq]
      congr 1
      rw [← Finset.prod_coe_sort rest]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hiq : i.1 ≠ q := (Finset.mem_erase.mp i.2).1
      have hip : i.1 ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp i.2).2).1
      simp [e, hip, hiq]
    have hsum_split :
        (∑ ab : Fin d × Fin d, ∑ r : rest → Fin d,
          ρ (e.symm (ab, r) q) (e.symm (ab, r) p) * ρ (e.symm (ab, r) p) (e.symm (ab, r) q) *
            ∏ i ∈ rest, ρ (e.symm (ab, r) i) (e.symm (ab, r) i)) =
        ∑ ab : Fin d × Fin d, (ρ ab.2 ab.1 * ρ ab.1 ab.2) *
          ∑ r : rest → Fin d, ∏ i : rest, ρ (r i) (r i) := by
      refine Finset.sum_congr rfl fun ab _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => hsplit ab r
    rw [hsum_split]
    have hrest_one : ∑ r : rest → Fin d, ∏ i : rest, ρ (r i) (r i) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : rest) (c : Fin d) => ρ c c)]
      exact Finset.prod_eq_one fun _ _ => hρ.trace_eq_one
    rw [← Finset.sum_mul, hrest_one, mul_one, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_comm _ _
  have htrT : (transpositionSum n d * tensorPowerState n ρ).trace =
      ((n : ℂ) * ((n : ℂ) - 1) / 2) * (ρ * ρ).trace := by
    simp only [transpositionSum, Finset.sum_mul, trace_sum]
    have ht : ∀ p : Fin n,
        ∑ q ∈ Finset.univ.filter (fun q : Fin n => p < q),
          (permTensorMatrix n d (Equiv.swap p q) * tensorPowerState n ρ).trace =
        ((Finset.univ.filter fun q : Fin n => p < q).card : ℂ) * (ρ * ρ).trace := fun p => by
      rw [Finset.sum_congr rfl fun q hq => hswap_tr (ne_of_lt (Finset.mem_filter.mp hq).2),
        Finset.sum_const, nsmul_eq_mul]
    simp_rw [ht, ← Finset.sum_mul]
    congr 1
    have hcard_pairs : 2 * ∑ p : Fin n, (Finset.univ.filter fun q : Fin n => p < q).card =
        n * (n - 1) := by
      have h1 : ∀ p : Fin n, (Finset.univ.filter fun q : Fin n => p < q).card +
          (Finset.univ.filter fun q : Fin n => q < p).card = n - 1 := by
        intro p
        rw [← Finset.card_union_of_disjoint (disjoint_filter_lt_gt p), filter_lt_union_filter_gt p,
          Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_fin]
      have hsym : ∑ p : Fin n, (Finset.univ.filter fun q : Fin n => q < p).card =
          ∑ p : Fin n, (Finset.univ.filter fun q : Fin n => p < q).card := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
      have hsum_add : (∑ p : Fin n, (Finset.univ.filter fun q : Fin n => p < q).card) +
          (∑ p : Fin n, (Finset.univ.filter fun q : Fin n => q < p).card) = n * (n - 1) := by
        rw [← Finset.sum_add_distrib]
        simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hcast : (2 : ℂ) * ∑ p : Fin n, ((Finset.univ.filter fun q : Fin n => p < q).card : ℂ) =
          (n : ℂ) * (((n - 1 : ℕ) : ℂ)) := by exact_mod_cast hcard_pairs
      rw [Nat.cast_sub hn] at hcast
      linear_combination (2 : ℂ)⁻¹ * hcast
  have hre := congrArg Complex.re (hcomplex.trans htrT)
  rw [Complex.re_sum] at hre
  have hlhs_eq : ∑ μ : {μ : n.Partition // μ.parts.card ≤ d},
        ((partitionContent μ.1 : ℂ) * (youngProj n d μ.1 * tensorPowerState n ρ).trace).re =
      ∑ μ : {μ : n.Partition // μ.parts.card ≤ d},
        (partitionContent μ.1 : ℝ) * (youngProj n d μ.1 * tensorPowerState n ρ).trace.re :=
    Finset.sum_congr rfl fun μ _ => by
      simp [Complex.mul_re]
  rw [hlhs_eq] at hre
  rw [hre]
  have hreal_c : (((n : ℂ) * ((n : ℂ) - 1) / 2) * (ρ * ρ).trace).re =
      ((n : ℝ) * ((n : ℝ) - 1) / 2) * (ρ * ρ).trace.re := by
    have hcoeff : ((n : ℂ) * ((n : ℂ) - 1) / 2) = (((n : ℝ) * ((n : ℝ) - 1) / 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcoeff]; simp
  exact hreal_c

/-- **Keyl unbiased estimator `ℓ₂` variance bound**: for `1 ≤ n`, `1 ≤ d`, and any density matrix
`ρ` on `Fin d`,
`𝔼[‖M̂(μ, U) - ρ‖₂²] ≤ 2 d / n + d³ / n²`. -/
theorem keyl_unbiased_variance_le {n d : ℕ} (hn : 1 ≤ n) (_hd : 1 ≤ d)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ) :
    let _ : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := borel _
    (∑ μ : {μ : n.Partition // μ.parts.card ≤ d},
      ∫ U : Matrix.unitaryGroup (Fin d) ℂ,
        hilbertSchmidtNorm (keylUnbiasedEst n d μ.1 U - ρ) ^ 2 *
        (keylDensity n d μ.1 μ.2 U * tensorPowerState n ρ).trace.re ∂(unitaryHaarProb d)) ≤
      2 * (d : ℝ) / (n : ℝ) + (d : ℝ) ^ 3 / (n : ℝ) ^ 2 := by
  let _ : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := borel _
  have : BorelSpace (Matrix.unitaryGroup (Fin d) ℂ) := ⟨rfl⟩
  have hmeas_eq := unitaryHaarProb_eq d
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  -- Expand ‖M̂ - ρ‖₂² = Tr(M̂²) - 2 Re Tr(M̂ ρ) + Tr(ρ²)
  have hexp_hs : ∀ (μ : {μ : n.Partition // μ.parts.card ≤ d})
      (U : Matrix.unitaryGroup (Fin d) ℂ),
      hilbertSchmidtNorm (keylUnbiasedEst n d μ.1 U - ρ) ^ 2 =
        (∑ r : Fin d, ((partRowLen μ.1 r : ℝ) + (d : ℝ) - 1 - 2 * (r.1 : ℝ)) ^ 2) / (n : ℝ) ^ 2 -
        2 * (keylUnbiasedEst n d μ.1 U * ρ).trace.re + (ρ * ρ).trace.re := by
    intro μ U
    have hH : (keylUnbiasedEst n d μ.1 U - ρ).IsHermitian :=
      (isHermitian_keylUnbiasedEst n d μ.1 U).sub hρ.posSemidef.isHermitian
    rw [hilbertSchmidtNorm_sq, hH.eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      trace_sub, trace_sub, trace_sub]
    have hcomm : (ρ * keylUnbiasedEst n d μ.1 U).trace = (keylUnbiasedEst n d μ.1 U * ρ).trace :=
      Matrix.trace_mul_comm _ _
    rw [hcomm]
    have hsq_est : (keylUnbiasedEst n d μ.1 U * keylUnbiasedEst n d μ.1 U).trace.re =
        (∑ r : Fin d, ((partRowLen μ.1 r : ℝ) + (d : ℝ) - 1 - 2 * (r.1 : ℝ)) ^ 2) /
          (n : ℝ) ^ 2 := by
      set U₀ : Matrix (Fin d) (Fin d) ℂ := (U : Matrix (Fin d) (Fin d) ℂ)
      have hUhU : U₀ᴴ * U₀ = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
      have hmul : keylUnbiasedEst n d μ.1 U * keylUnbiasedEst n d μ.1 U =
          (((n : ℂ)⁻¹) * ((n : ℂ)⁻¹)) •
            (U₀ * (keylUnbiasedDiag d μ.1 * keylUnbiasedDiag d μ.1) * U₀ᴴ) := by
        simp only [keylUnbiasedEst_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, U₀]
        congr 1
        calc U₀ * keylUnbiasedDiag d μ.1 * U₀ᴴ * (U₀ * keylUnbiasedDiag d μ.1 * U₀ᴴ)
            = U₀ * keylUnbiasedDiag d μ.1 * (U₀ᴴ * U₀) * keylUnbiasedDiag d μ.1 * U₀ᴴ := by
              simp only [Matrix.mul_assoc]
          _ = U₀ * (keylUnbiasedDiag d μ.1 * keylUnbiasedDiag d μ.1) * U₀ᴴ := by
              rw [hUhU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [hmul, trace_smul, smul_eq_mul]
      have hcyc : (U₀ * (keylUnbiasedDiag d μ.1 * keylUnbiasedDiag d μ.1) * U₀ᴴ).trace =
          (keylUnbiasedDiag d μ.1 * keylUnbiasedDiag d μ.1).trace := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUhU, Matrix.one_mul]
      rw [hcyc]
      have hdiag : (keylUnbiasedDiag d μ.1 * keylUnbiasedDiag d μ.1).trace =
          ((∑ r : Fin d, ((partRowLen μ.1 r : ℝ) + (d : ℝ) - 1 - 2 * (r.1 : ℝ)) ^ 2 : ℝ) : ℂ) := by
        simp only [keylUnbiasedDiag_eq, Matrix.diagonal_mul_diagonal, Matrix.trace,
          Matrix.diag_apply, Matrix.diagonal_apply_eq, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun r _ => by push_cast; ring
      rw [hdiag]
      have hinv : ((n : ℂ)⁻¹ * (n : ℂ)⁻¹) = (((n : ℝ) ^ 2)⁻¹ : ℝ) := by push_cast; ring
      rw [hinv, ← Complex.ofReal_mul, Complex.ofReal_re, div_eq_inv_mul]
    simp only [Complex.sub_re, hsq_est]
    ring
  -- Integrability helpers for each term
  have hc_prob : ∀ μ : {μ : n.Partition // μ.parts.card ≤ d},
      Continuous fun U : Matrix.unitaryGroup (Fin d) ℂ =>
        (keylDensity n d μ.1 μ.2 U * tensorPowerState n ρ).trace.re := fun μ =>
    Complex.continuous_re.comp (continuous_finsetSum _ fun x _ =>
      continuous_finsetSum _ fun y _ =>
        ((continuous_apply y).comp ((continuous_apply x).comp
          (continuous_keylDensity n d μ.1 μ.2))).mul continuous_const)
  have hc_cross : ∀ μ : {μ : n.Partition // μ.parts.card ≤ d},
      Continuous fun U : Matrix.unitaryGroup (Fin d) ℂ =>
        (keylUnbiasedEst n d μ.1 U * ρ).trace.re := by
    intro μ
    have htr : (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
          (keylUnbiasedEst n d μ.1 U * ρ).trace.re) =
        fun U => (∑ i : Fin d, ∑ j : Fin d, keylUnbiasedEst n d μ.1 U i j * ρ j i).re := by
      funext U; simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [htr]
    exact Complex.continuous_re.comp (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ =>
        ((continuous_apply j).comp ((continuous_apply i).comp
          (continuous_keylUnbiasedEst n d μ.1))).mul continuous_const)
  -- Integral of probability density equals Re Tr(youngProj * ρ^{⊗ n})
  have hint_prob_eq : ∀ μ : {μ : n.Partition // μ.parts.card ≤ d},
      (∫ U : Matrix.unitaryGroup (Fin d) ℂ,
        (keylDensity n d μ.1 μ.2 U * tensorPowerState n ρ).trace.re ∂(unitaryHaarProb d)) =
      (youngProj n d μ.1 * tensorPowerState n ρ).trace.re := by
    intro μ
    have hint_kd : ∀ x y, Integrable (fun U => keylDensity n d μ.1 μ.2 U x y)
        (unitaryHaarProb d) := fun x y => by
      rw [hmeas_eq]
      exact ((continuous_apply y).comp ((continuous_apply x).comp
        (continuous_keylDensity n d μ.1 μ.2))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hcomp_int : (∫ U : Matrix.unitaryGroup (Fin d) ℂ,
        (keylDensity n d μ.1 μ.2 U * tensorPowerState n ρ).trace ∂(unitaryHaarProb d)) =
        (youngProj n d μ.1 * tensorPowerState n ρ).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      rw [MeasureTheory.integral_finsetSum _ fun x _ =>
        MeasureTheory.integrable_finsetSum _ fun y _ => (hint_kd x y).mul_const _]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [MeasureTheory.integral_finsetSum _ fun y _ => (hint_kd x y).mul_const _]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [MeasureTheory.integral_mul_const, ← keylOp_eq_youngProj n d μ.1 μ.2, keylOp_apply]
    have hre_int : (∫ U : Matrix.unitaryGroup (Fin d) ℂ,
        (keylDensity n d μ.1 μ.2 U * tensorPowerState n ρ).trace.re ∂(unitaryHaarProb d)) =
        (∫ U : Matrix.unitaryGroup (Fin d) ℂ,
          (keylDensity n d μ.1 μ.2 U * tensorPowerState n ρ).trace ∂(unitaryHaarProb d)).re := by
      have hint_tr : Integrable (fun U => (keylDensity n d μ.1 μ.2 U *
          tensorPowerState n ρ).trace) (unitaryHaarProb d) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        exact MeasureTheory.integrable_finsetSum _ fun x _ =>
          MeasureTheory.integrable_finsetSum _ fun y _ => (hint_kd x y).mul_const _
      simpa [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm hint_tr
    rw [hre_int, hcomp_int]
  -- Total probability = 1
  have hsum_prob : ∑ μ : {μ : n.Partition // μ.parts.card ≤ d},
      (youngProj n d μ.1 * tensorPowerState n ρ).trace.re = 1 := by
    rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, sum_youngProj_subtype_eq_one,
      Matrix.one_mul, (isDensityMatrix_tensorPowerState n hρ).trace_eq_one, Complex.one_re]
  -- Cross term sum: ∑_μ ∫ Re Tr(M̂ ρ) * Re Tr(K_μ ρ^{⊗ n}) = Re Tr(ρ²)
  have hsum_cross :
      (∑ μ : {μ : n.Partition // μ.parts.card ≤ d},
        ∫ U : Matrix.unitaryGroup (Fin d) ℂ,
          (keylUnbiasedEst n d μ.1 U * ρ).trace.re *
          (keylDensity n d μ.1 μ.2 U * tensorPowerState n ρ).trace.re ∂(unitaryHaarProb d)) =
      (ρ * ρ).trace.re := by
    -- Since K_μ(U) and ρ^{⊗ n} are PSD, Tr(K_μ(U) ρ^{⊗ n}) is real, and Tr(M̂ ρ) is real!
    have hreal_prob : ∀ (μ : {μ : n.Partition // μ.parts.card ≤ d})
        (U : Matrix.unitaryGroup (Fin d) ℂ),
        (keylDensity n d μ.1 μ.2 U * tensorPowerState n ρ).trace =
          ((keylDensity n d μ.1 μ.2 U * tensorPowerState n ρ).trace.re : ℂ) := by
      intro μ U
      have hnn := (posSemidef_keylDensity n d μ.1 μ.2 U).trace_mul_nonneg
        (isDensityMatrix_tensorPowerState n hρ).posSemidef
      exact Complex.ext rfl (by simp [(Complex.nonneg_iff.mp hnn).2])
    have hreal_cross : ∀ (μ : {μ : n.Partition // μ.parts.card ≤ d})
        (U : Matrix.unitaryGroup (Fin d) ℂ),
        (keylUnbiasedEst n d μ.1 U * ρ).trace =
          ((keylUnbiasedEst n d μ.1 U * ρ).trace.re : ℂ) := by
      intro μ U
      have hstar : star (keylUnbiasedEst n d μ.1 U * ρ).trace =
          (keylUnbiasedEst n d μ.1 U * ρ).trace := by
        rw [← trace_conjTranspose, conjTranspose_mul, (isHermitian_keylUnbiasedEst n d μ.1 U).eq,
          hρ.posSemidef.isHermitian.eq, Matrix.trace_mul_comm]
      exact Complex.ext rfl (by
        have him := congrArg Complex.im hstar
        simp only [Complex.star_def, Complex.conj_im] at him
        simp only [Complex.ofReal_im]
        linarith)
    have hcomplex_cross :
        (∑ μ : {μ : n.Partition // μ.parts.card ≤ d},
          ∫ U : Matrix.unitaryGroup (Fin d) ℂ,
            (keylUnbiasedEst n d μ.1 U * ρ).trace *
            (keylDensity n d μ.1 μ.2 U * tensorPowerState n ρ).trace ∂(unitaryHaarProb d)) =
        (ρ * ρ).trace := by
      have hint_ij : ∀ (μ : {μ : n.Partition // μ.parts.card ≤ d}) (i j : Fin d),
          Integrable (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
            keylUnbiasedEst n d μ.1 U i j *
            (keylDensity n d μ.1 μ.2 U * tensorPowerState n ρ).trace) (unitaryHaarProb d) := by
        intro μ i j; rw [hmeas_eq]
        have hcE : Continuous fun U : Matrix.unitaryGroup (Fin d) ℂ =>
            keylUnbiasedEst n d μ.1 U i j :=
          (continuous_apply j).comp ((continuous_apply i).comp
            (continuous_keylUnbiasedEst n d μ.1))
        have hcT : Continuous fun U : Matrix.unitaryGroup (Fin d) ℂ =>
            (keylDensity n d μ.1 μ.2 U * tensorPowerState n ρ).trace :=
          continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
            ((continuous_apply y).comp ((continuous_apply x).comp
              (continuous_keylDensity n d μ.1 μ.2))).mul continuous_const
        exact (hcE.mul hcT).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hterm : ∀ μ : {μ : n.Partition // μ.parts.card ≤ d},
          (∫ U : Matrix.unitaryGroup (Fin d) ℂ,
            (keylUnbiasedEst n d μ.1 U * ρ).trace *
            (keylDensity n d μ.1 μ.2 U * tensorPowerState n ρ).trace ∂(unitaryHaarProb d)) =
          ∑ i : Fin d, ∑ j : Fin d,
            (∫ U : Matrix.unitaryGroup (Fin d) ℂ,
              keylUnbiasedEst n d μ.1 U i j *
              (keylDensity n d μ.1 μ.2 U * tensorPowerState n ρ).trace ∂(unitaryHaarProb d)) *
            ρ j i := by
        intro μ
        have hpt : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
            (keylUnbiasedEst n d μ.1 U * ρ).trace *
              (keylDensity n d μ.1 μ.2 U * tensorPowerState n ρ).trace =
            ∑ i : Fin d, ∑ j : Fin d,
              (keylUnbiasedEst n d μ.1 U i j *
                (keylDensity n d μ.1 μ.2 U * tensorPowerState n ρ).trace) * ρ j i := by
          intro U
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        simp_rw [hpt]
        rw [MeasureTheory.integral_finsetSum _ fun i _ =>
          MeasureTheory.integrable_finsetSum _ fun j _ => (hint_ij μ i j).mul_const _]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [MeasureTheory.integral_finsetSum _ fun j _ => (hint_ij μ i j).mul_const _]
        refine Finset.sum_congr rfl fun j _ => MeasureTheory.integral_mul_const _ _
      simp_rw [hterm]
      rw [Finset.sum_comm]
      conv_rhs => simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, keyl_unbiased_mean_eq hn hρ i j]
    have hre_cross : ∀ μ : {μ : n.Partition // μ.parts.card ≤ d},
        (∫ U : Matrix.unitaryGroup (Fin d) ℂ,
          (keylUnbiasedEst n d μ.1 U * ρ).trace.re *
          (keylDensity n d μ.1 μ.2 U * tensorPowerState n ρ).trace.re ∂(unitaryHaarProb d)) =
        (∫ U : Matrix.unitaryGroup (Fin d) ℂ,
          (keylUnbiasedEst n d μ.1 U * ρ).trace *
          (keylDensity n d μ.1 μ.2 U * tensorPowerState n ρ).trace ∂(unitaryHaarProb d)).re := by
      intro μ
      have hpt : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
          (keylUnbiasedEst n d μ.1 U * ρ).trace *
            (keylDensity n d μ.1 μ.2 U * tensorPowerState n ρ).trace =
          (((keylUnbiasedEst n d μ.1 U * ρ).trace.re *
            (keylDensity n d μ.1 μ.2 U * tensorPowerState n ρ).trace.re : ℝ) : ℂ) := fun U => by
        conv_lhs => rw [hreal_cross μ U, hreal_prob μ U]
        push_cast; rfl
      simp_rw [hpt]
      have hint_r : Integrable (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
          (keylUnbiasedEst n d μ.1 U * ρ).trace.re *
          (keylDensity n d μ.1 μ.2 U * tensorPowerState n ρ).trace.re) (unitaryHaarProb d) := by
        rw [hmeas_eq]
        exact ((hc_cross μ).mul (hc_prob μ)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hcomm := Complex.ofRealCLM.integral_comp_comm hint_r
      have hre := congrArg Complex.re hcomm
      simpa [Complex.ofRealCLM_apply] using hre.symm
    simp_rw [hre_cross, ← Complex.re_sum, hcomplex_cross]
  -- Assemble the full sum over μ
  have hterm_split : ∀ μ : {μ : n.Partition // μ.parts.card ≤ d},
      (∫ U : Matrix.unitaryGroup (Fin d) ℂ,
        hilbertSchmidtNorm (keylUnbiasedEst n d μ.1 U - ρ) ^ 2 *
        (keylDensity n d μ.1 μ.2 U * tensorPowerState n ρ).trace.re ∂(unitaryHaarProb d)) =
      ((∑ r : Fin d, ((partRowLen μ.1 r : ℝ) + (d : ℝ) - 1 - 2 * (r.1 : ℝ)) ^ 2) / (n : ℝ) ^ 2) *
        (youngProj n d μ.1 * tensorPowerState n ρ).trace.re -
      2 * (∫ U : Matrix.unitaryGroup (Fin d) ℂ,
        (keylUnbiasedEst n d μ.1 U * ρ).trace.re *
        (keylDensity n d μ.1 μ.2 U * tensorPowerState n ρ).trace.re ∂(unitaryHaarProb d)) +
      (ρ * ρ).trace.re * (youngProj n d μ.1 * tensorPowerState n ρ).trace.re := by
    intro μ
    have hint1 : Integrable (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
        (keylDensity n d μ.1 μ.2 U * tensorPowerState n ρ).trace.re) (unitaryHaarProb d) := by
      rw [hmeas_eq]
      exact (hc_prob μ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
        (keylUnbiasedEst n d μ.1 U * ρ).trace.re *
        (keylDensity n d μ.1 μ.2 U * tensorPowerState n ρ).trace.re) (unitaryHaarProb d) := by
      rw [hmeas_eq]
      exact ((hc_cross μ).mul (hc_prob μ)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    set c1 : ℝ := (∑ r : Fin d, ((partRowLen μ.1 r : ℝ) + (d : ℝ) - 1 - 2 * (r.1 : ℝ)) ^ 2) /
      (n : ℝ) ^ 2
    set c3 : ℝ := (ρ * ρ).trace.re
    have hpt : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
        hilbertSchmidtNorm (keylUnbiasedEst n d μ.1 U - ρ) ^ 2 *
          (keylDensity n d μ.1 μ.2 U * tensorPowerState n ρ).trace.re =
        (c1 * (keylDensity n d μ.1 μ.2 U * tensorPowerState n ρ).trace.re -
          2 * ((keylUnbiasedEst n d μ.1 U * ρ).trace.re *
            (keylDensity n d μ.1 μ.2 U * tensorPowerState n ρ).trace.re)) +
        c3 * (keylDensity n d μ.1 μ.2 U * tensorPowerState n ρ).trace.re := fun U => by
      rw [hexp_hs μ U]; ring
    simp_rw [hpt]
    have hadd := MeasureTheory.integral_add
      (f := fun U => c1 * (keylDensity n d μ.1 μ.2 U * tensorPowerState n ρ).trace.re -
        2 * ((keylUnbiasedEst n d μ.1 U * ρ).trace.re *
          (keylDensity n d μ.1 μ.2 U * tensorPowerState n ρ).trace.re))
      (g := fun U => c3 * (keylDensity n d μ.1 μ.2 U * tensorPowerState n ρ).trace.re)
      ((hint1.const_mul c1).sub (hint2.const_mul 2)) (hint1.const_mul c3)
    have hsub := MeasureTheory.integral_sub
      (f := fun U => c1 * (keylDensity n d μ.1 μ.2 U * tensorPowerState n ρ).trace.re)
      (g := fun U => 2 * ((keylUnbiasedEst n d μ.1 U * ρ).trace.re *
        (keylDensity n d μ.1 μ.2 U * tensorPowerState n ρ).trace.re))
      (hint1.const_mul c1) (hint2.const_mul 2)
    rw [hadd, hsub, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, hint_prob_eq μ]
  simp_rw [hterm_split, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hsum_cross, hsum_prob, mul_one]
  -- Bound ∑_r (μ_r + d - 1 - 2 r)² ≤ 2 c(μ) + 2 d n + d³ for every μ
  have hdiag_bound : ∀ μ : {μ : n.Partition // μ.parts.card ≤ d},
      (∑ r : Fin d, ((partRowLen μ.1 r : ℝ) + (d : ℝ) - 1 - 2 * (r.1 : ℝ)) ^ 2) ≤
        2 * (partitionContent μ.1 : ℝ) + 2 * (d : ℝ) * (n : ℝ) + (d : ℝ) ^ 3 := by
    intro μ
    have hsum_n : ∑ r : Fin d, (partRowLen μ.1 r : ℝ) = (n : ℝ) := by
      exact_mod_cast sum_partRowLen_eq μ.1 μ.2
    have h2c := two_mul_partitionContent_eq μ.1 μ.2
    have hsq_bound : ∑ r : Fin d, ((d : ℝ) - 1 - 2 * (r.1 : ℝ)) ^ 2 ≤ (d : ℝ) ^ 3 := by
      have hterm_le : ∀ r : Fin d, ((d : ℝ) - 1 - 2 * (r.1 : ℝ)) ^ 2 ≤ (d : ℝ) ^ 2 := fun r => by
        have hr1 : (0 : ℝ) ≤ (r.1 : ℝ) := Nat.cast_nonneg _
        have hr2 : (r.1 : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast r.2
        have habs : |(d : ℝ) - 1 - 2 * (r.1 : ℝ)| ≤ (d : ℝ) := by
          rw [abs_le]; constructor <;> linarith
        nlinarith [sq_abs ((d : ℝ) - 1 - 2 * (r.1 : ℝ))]
      calc ∑ r : Fin d, ((d : ℝ) - 1 - 2 * (r.1 : ℝ)) ^ 2
          ≤ ∑ _r : Fin d, (d : ℝ) ^ 2 := Finset.sum_le_sum fun r _ => hterm_le r
        _ = (d : ℝ) ^ 3 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hcross_nn : 0 ≤ ∑ r : Fin d, (r.1 : ℝ) * (partRowLen μ.1 r : ℝ) :=
      Finset.sum_nonneg fun r _ => by positivity
    have hexpand :
        (∑ r : Fin d, ((partRowLen μ.1 r : ℝ) + (d : ℝ) - 1 - 2 * (r.1 : ℝ)) ^ 2) =
        2 * (partitionContent μ.1 : ℝ) + (2 * (d : ℝ) - 1) * (n : ℝ) -
          2 * (∑ r : Fin d, (r.1 : ℝ) * (partRowLen μ.1 r : ℝ)) +
          ∑ r : Fin d, ((d : ℝ) - 1 - 2 * (r.1 : ℝ)) ^ 2 := by
      rw [h2c, ← hsum_n, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hprob_nn : ∀ μ : {μ : n.Partition // μ.parts.card ≤ d},
      0 ≤ (youngProj n d μ.1 * tensorPowerState n ρ).trace.re := fun μ =>
    (Complex.nonneg_iff.mp ((posSemidef_youngProj n d μ.1).trace_mul_nonneg
      (isDensityMatrix_tensorPowerState n hρ).posSemidef)).1
  have hmain_le :
      (∑ μ : {μ : n.Partition // μ.parts.card ≤ d},
        (∑ r : Fin d, ((partRowLen μ.1 r : ℝ) + (d : ℝ) - 1 - 2 * (r.1 : ℝ)) ^ 2) / (n : ℝ) ^ 2 *
          (youngProj n d μ.1 * tensorPowerState n ρ).trace.re) ≤
      (ρ * ρ).trace.re + 2 * (d : ℝ) / (n : ℝ) + (d : ℝ) ^ 3 / (n : ℝ) ^ 2 := by
    have hstep := Finset.sum_le_sum
      (s := (Finset.univ : Finset {μ : n.Partition // μ.parts.card ≤ d}))
      fun (μ : {μ : n.Partition // μ.parts.card ≤ d}) _ =>
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (hdiag_bound μ) (sq_nonneg (n : ℝ))) (hprob_nn μ)
    have hrhs_eq :
        (∑ μ : {μ : n.Partition // μ.parts.card ≤ d},
          (2 * (partitionContent μ.1 : ℝ) + 2 * (d : ℝ) * (n : ℝ) + (d : ℝ) ^ 3) / (n : ℝ) ^ 2 *
            (youngProj n d μ.1 * tensorPowerState n ρ).trace.re) =
        ((n : ℝ) * ((n : ℝ) - 1) / (n : ℝ) ^ 2) * (ρ * ρ).trace.re +
          2 * (d : ℝ) / (n : ℝ) + (d : ℝ) ^ 3 / (n : ℝ) ^ 2 := by
      have hpt : ∀ μ : {μ : n.Partition // μ.parts.card ≤ d},
          (2 * (partitionContent μ.1 : ℝ) + 2 * (d : ℝ) * (n : ℝ) + (d : ℝ) ^ 3) / (n : ℝ) ^ 2 *
            (youngProj n d μ.1 * tensorPowerState n ρ).trace.re =
          (2 / (n : ℝ) ^ 2) * ((partitionContent μ.1 : ℝ) *
            (youngProj n d μ.1 * tensorPowerState n ρ).trace.re) +
          ((2 * (d : ℝ) * (n : ℝ) + (d : ℝ) ^ 3) / (n : ℝ) ^ 2) *
            (youngProj n d μ.1 * tensorPowerState n ρ).trace.re := fun μ => by ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_partitionContent_mul_trace_youngProj hρ, hsum_prob, mul_one]
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp [hn_ne]; ring
    have hpur_nn : 0 ≤ (ρ * ρ).trace.re :=
      (Complex.nonneg_iff.mp (hρ.posSemidef.trace_mul_nonneg hρ.posSemidef)).1
    have hfac_le : (n : ℝ) * ((n : ℝ) - 1) / (n : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos hn_pos)]
      nlinarith
    have h1 : ((n : ℝ) * ((n : ℝ) - 1) / (n : ℝ) ^ 2) * (ρ * ρ).trace.re ≤ (ρ * ρ).trace.re := by
      simpa using mul_le_mul_of_nonneg_right hfac_le hpur_nn
    linarith [hstep, hrhs_eq]
  linarith

/-- **Keyl variance bound in the `n ≥ d²` regime**: `𝔼[‖M̂ - ρ‖₂²] ≤ 3 d / n`. -/
theorem keyl_unbiased_variance_le_three_mul {n d : ℕ} (hd : 1 ≤ d) (hn : d ^ 2 ≤ n)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ) :
    let _ : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := borel _
    (∑ μ : {μ : n.Partition // μ.parts.card ≤ d},
      ∫ U : Matrix.unitaryGroup (Fin d) ℂ,
        hilbertSchmidtNorm (keylUnbiasedEst n d μ.1 U - ρ) ^ 2 *
        (keylDensity n d μ.1 μ.2 U * tensorPowerState n ρ).trace.re ∂(unitaryHaarProb d)) ≤
      3 * (d : ℝ) / (n : ℝ) := by
  have hn1 : 1 ≤ n := by nlinarith
  have h1 := keyl_unbiased_variance_le hn1 hd hρ
  have hd2_le : (d : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hterm : (d : ℝ) ^ 3 / (n : ℝ) ^ 2 ≤ (d : ℝ) / (n : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (d : ℝ) ^ 3 * (n : ℝ) = (d : ℝ) * (n : ℝ) * (d : ℝ) ^ 2 := by ring
    nlinarith [show (0 : ℝ) ≤ (d : ℝ) * (n : ℝ) by positivity]
  have hsum : 2 * (d : ℝ) / (n : ℝ) + (d : ℝ) ^ 3 / (n : ℝ) ^ 2 ≤ 3 * (d : ℝ) / (n : ℝ) := by
    have : 3 * (d : ℝ) / (n : ℝ) = 2 * (d : ℝ) / (n : ℝ) + (d : ℝ) / (n : ℝ) := by ring
    linarith
  exact h1.trans hsum

end KeylVariance

end

end Papers.arxiv_2209_02240
