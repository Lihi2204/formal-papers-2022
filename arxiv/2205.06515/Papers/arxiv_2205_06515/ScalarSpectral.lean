module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyi Tong, Jian Xu, Shao-Lun Huang, "An
   Information-theoretic Method for Collaborative Distributed Learning with Limited
   Communication", arXiv:2205.06515 (v1), https://arxiv.org/abs/2205.06515. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2205_06515.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Instances.Matrix
import TauCeti.Topology.Instances.Matrix

/-!
# Spectral Reduction, Single/Two-Node Solutions, and Refutation of Eigenvector Optimality

This module formalizes Section III Step (ii) and Appendix C of Xinyi Tong, Jian Xu, and
Shao-Lun Huang, *"An Information-theoretic Method for Collaborative Distributed Learning with
Limited Communication"* (`arXiv:2205.06515v1`) under standard Lean axioms.

## Main declarations

- Canonical spectral bridge and `IsOrthonormalEigenbasis` API:
  `IsOrthonormalEigenbasis.outerProd_mul_outerProd`, `IsOrthonormalEigenbasis.dotProduct_self`,
  `IsOrthonormalEigenbasis.sum_smul_outerProd_mul`,
  `IsOrthonormalEigenbasis.sum_smul_outerProd_mulVec`,
  `IsOrthonormalEigenbasis.mulVec_eigenvector`, `exists_isOrthonormalEigenbasis_antitone`,
  `exists_isOrthonormalEigenbasis_posSemidef`.
- Spectral reduction, Lagrange stationarity, and single-node global optimality:
  `IsOrthonormalEigenbasis.unitScalarPrecisionMatrix_eq_sum`,
  `IsOrthonormalEigenbasis.unitScalarPrecisionMatrix_inv_eq_sum`,
  `trace_mul_unitScalarPrecisionMatrix_inv_eq_discreteScalarEPR`,
  `trace_mul_unitScalarPrecisionMatrix_inv_of_signed_eigenvectors`,
  `lagrangeStationarity_of_eigenvector_allocation`, `unitScalarPrecisionMatrix_fin_one_inv`,
  `singleNode_trace_inv_eq_sub_rayleigh`, `singleNode_trace_inv_ge_eigenvector`.
- Single-node and two-node discrete EPR optimization:
  `discreteScalarEPR_fin_one`, `singleNodeEPR_eq_base_sub_deduction`, `singleNodeEPR_zero_le`,
  `singleNodeEPR_zero_lt_of_lt`, `discreteScalarEPR_fin_two_of_ne`,
  `discreteScalarEPR_fin_two_of_eq`, `twoNodeDiffEPR_eq_base_sub_deductions`,
  `twoNodeDiffEPR_zero_one_le`, `twoNodeSameEPR_zero_le`, `min_twoNodeEPR_le_discreteScalarEPR`,
  `twoNodeDiffEPR_sub_twoNodeSameEPR`, `twoNodeSameEPR_zero_le_twoNodeDiffEPR_zero_one_iff`,
  `twoNodeDiffEPR_zero_one_le_twoNodeSameEPR_zero_iff`.
- Standing-hypothesis non-vacuity and refutation of global eigenvector optimality:
  `exists_theorem3_standing_hypotheses_witness`, `exists_theorem3_strict_counterexample`,
  `refute_theorem3_eigenvector_optimality`.
-/

public section

noncomputable section

open Finset Matrix

namespace Papers.arxiv_2205_06515

/-! ### Canonical Mathlib spectral bridge and `IsOrthonormalEigenbasis` API -/

section SpectralBridge

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Product of two eigenvector outer products in an orthonormal eigenbasis. -/
theorem IsOrthonormalEigenbasis.outerProd_mul_outerProd {d : ℕ} {H : Matrix X X ℝ}
    {lam : Fin d → ℝ} {v : Fin d → X → ℝ} (hE : IsOrthonormalEigenbasis H lam v)
    (j₁ j₂ : Fin d) :
    outerProd (v j₁) * outerProd (v j₂) = if j₁ = j₂ then outerProd (v j₁) else 0 := by
  split_ifs with h
  · subst h
    rw [outerProd_mul_outerProd_self, hE.ortho j₁ j₁]
    simp
  · exact outerProd_mul_outerProd_of_ortho (by simp [hE.ortho j₁ j₂, h])

/-- Every basis vector in an orthonormal eigenbasis has unit Euclidean norm. -/
theorem IsOrthonormalEigenbasis.dotProduct_self {d : ℕ} {H : Matrix X X ℝ}
    {lam : Fin d → ℝ} {v : Fin d → X → ℝ} (hE : IsOrthonormalEigenbasis H lam v) (j : Fin d) :
    v j ⬝ᵥ v j = 1 := by
  simpa using hE.ortho j j

/-- Multiplication of two matrices diagonal in an orthonormal eigenbasis. -/
theorem IsOrthonormalEigenbasis.sum_smul_outerProd_mul {d : ℕ} {H : Matrix X X ℝ}
    {lam : Fin d → ℝ} {v : Fin d → X → ℝ} (hE : IsOrthonormalEigenbasis H lam v)
    (a b : Fin d → ℝ) :
    (∑ j : Fin d, a j • outerProd (v j)) * (∑ j : Fin d, b j • outerProd (v j)) =
      ∑ j : Fin d, (a j * b j) • outerProd (v j) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [Finset.mul_sum]
  calc
    ∑ j₂ : Fin d, a j₁ • outerProd (v j₁) * (b j₂ • outerProd (v j₂))
        = ∑ j₂ : Fin d, if j₁ = j₂ then (a j₁ * b j₂) • outerProd (v j₁) else 0 := by
          refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
          rw [Matrix.smul_mul, Matrix.mul_smul, hE.outerProd_mul_outerProd j₁ j₂]
          split_ifs
          · rw [smul_smul]
          · simp
    _ = (a j₁ * b j₁) • outerProd (v j₁) := by simp

/-- Action of a matrix diagonal in an orthonormal eigenbasis on a basis vector. -/
theorem IsOrthonormalEigenbasis.sum_smul_outerProd_mulVec {d : ℕ} {H : Matrix X X ℝ}
    {lam : Fin d → ℝ} {v : Fin d → X → ℝ} (hE : IsOrthonormalEigenbasis H lam v)
    (a : Fin d → ℝ) (j : Fin d) :
    (∑ l : Fin d, a l • outerProd (v l)) *ᵥ v j = a j • v j := by
  rw [sum_mulVec]
  calc
    ∑ l : Fin d, (a l • outerProd (v l)) *ᵥ v j
        = ∑ l : Fin d, if l = j then a l • v l else 0 := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [smul_mulVec, outerProd_mulVec, hE.ortho l j]
          split_ifs <;> simp
    _ = a j • v j := by simp

/-- Each vector in an orthonormal eigenbasis of `H` is an eigenvector of `H`. -/
theorem IsOrthonormalEigenbasis.mulVec_eigenvector {d : ℕ} {H : Matrix X X ℝ}
    {lam : Fin d → ℝ} {v : Fin d → X → ℝ} (hE : IsOrthonormalEigenbasis H lam v) (j : Fin d) :
    H *ᵥ v j = lam j • v j := by
  rw [hE.spectral]
  exact hE.sum_smul_outerProd_mulVec lam j

/-- Inverse of a nonsingular matrix diagonal in an orthonormal eigenbasis. -/
theorem IsOrthonormalEigenbasis.sum_smul_outerProd_inv {d : ℕ} {H : Matrix X X ℝ}
    {lam : Fin d → ℝ} {v : Fin d → X → ℝ} (hE : IsOrthonormalEigenbasis H lam v)
    {a : Fin d → ℝ} (ha : ∀ j, a j ≠ 0) :
    (∑ j : Fin d, a j • outerProd (v j))⁻¹ = ∑ j : Fin d, (a j)⁻¹ • outerProd (v j) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [hE.sum_smul_outerProd_mul]
  calc
    ∑ j : Fin d, (a j * (a j)⁻¹) • outerProd (v j)
        = ∑ j : Fin d, outerProd (v j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_inv_cancel₀ (ha j), one_smul]
    _ = 1 := hE.sum_outerProd

/-- Trace of a matrix diagonal in an orthonormal eigenbasis. -/
theorem IsOrthonormalEigenbasis.trace_sum_smul_outerProd {d : ℕ} {H : Matrix X X ℝ}
    {lam : Fin d → ℝ} {v : Fin d → X → ℝ} (hE : IsOrthonormalEigenbasis H lam v)
    (a : Fin d → ℝ) :
    (∑ j : Fin d, a j • outerProd (v j)).trace = ∑ j : Fin d, a j := by
  rw [trace_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [trace_smul, trace_outerProd, hE.dotProduct_self j, smul_eq_mul, mul_one]

/-- Every real symmetric (Hermitian) matrix admits an orthonormal eigenbasis whose eigenvalues are
`hH.eigenvalues₀` in antitone (nonincreasing) order. -/
theorem exists_isOrthonormalEigenbasis_antitone {H : Matrix X X ℝ} (hH : H.IsHermitian) :
    ∃ v : Fin (Fintype.card X) → X → ℝ,
      IsOrthonormalEigenbasis H hH.eigenvalues₀ v ∧ Antitone hH.eigenvalues₀ := by
  let e : Fin (Fintype.card X) ≃ X := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card X))
  let U : Matrix X X ℝ := (hH.eigenvectorUnitary : Matrix X X ℝ)
  let v : Fin (Fintype.card X) → X → ℝ := fun j ↦ ⇑(hH.eigenvectorBasis (e j))
  have hU_apply : ∀ x y, U x y = ⇑(hH.eigenvectorBasis y) x := fun x y ↦
    hH.eigenvectorUnitary_apply x y
  have hU_mul_left : Uᵀ * U = 1 := by
    have hmem := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.prop
    simpa [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hmem
  have hU_mul_right : U * Uᵀ = 1 := by
    have hmem := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.prop
    simpa [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hmem
  have heig : ∀ j, hH.eigenvalues (e j) = hH.eigenvalues₀ j := by
    intro j
    simp [Matrix.IsHermitian.eigenvalues, e]
  refine ⟨v, ⟨?_, ?_, ?_⟩, hH.eigenvalues₀_antitone⟩
  · intro j₁ j₂
    have hent := congr_fun (congr_fun hU_mul_left (e j₁)) (e j₂)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hU_apply, Matrix.one_apply] at hent
    change ∑ x : X, ⇑(hH.eigenvectorBasis (e j₁)) x * ⇑(hH.eigenvectorBasis (e j₂)) x =
      if j₁ = j₂ then 1 else 0
    simp [hent, e.injective.eq_iff]
  · refine Matrix.ext fun x₁ x₂ ↦ ?_
    have hent := congr_fun (congr_fun hU_mul_right x₁) x₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hU_apply] at hent
    rw [← hent, Matrix.sum_apply]
    simpa [outerProd_apply, v] using
      (e.sum_comp fun y ↦ ⇑(hH.eigenvectorBasis y) x₁ * ⇑(hH.eigenvectorBasis y) x₂)
  · refine Matrix.ext fun x₁ x₂ ↦ ?_
    have hspec : H = U * diagonal hH.eigenvalues * Uᵀ := by
      have h0 := hH.spectral_theorem
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial] using h0
    have hent := congr_fun (congr_fun hspec x₁) x₂
    simp only [Matrix.mul_apply, diagonal_apply, Matrix.transpose_apply] at hent
    rw [hent, Matrix.sum_apply]
    have hsum :
        ∑ y : X, (∑ z : X, U x₁ z * if z = y then hH.eigenvalues z else 0) * U x₂ y =
          ∑ y : X, hH.eigenvalues y * (U x₁ y * U x₂ y) := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp [mul_assoc, mul_left_comm]
    rw [hsum, (e.sum_comp fun y ↦ hH.eigenvalues y * (U x₁ y * U x₂ y)).symm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.smul_apply, smul_eq_mul, outerProd_apply, hU_apply, heig, v]

/-- Every positive semidefinite real matrix admits an orthonormal eigenbasis whose eigenvalues are
antitone and nonnegative. -/
theorem exists_isOrthonormalEigenbasis_posSemidef {H : Matrix X X ℝ} (hH : H.PosSemidef) :
    ∃ v : Fin (Fintype.card X) → X → ℝ,
      IsOrthonormalEigenbasis H hH.isHermitian.eigenvalues₀ v ∧
      Antitone hH.isHermitian.eigenvalues₀ ∧
      ∀ j, 0 ≤ hH.isHermitian.eigenvalues₀ j := by
  obtain ⟨v, hE, hanti⟩ := exists_isOrthonormalEigenbasis_antitone hH.isHermitian
  refine ⟨v, hE, hanti, fun j ↦ ?_⟩
  let e : Fin (Fintype.card X) ≃ X := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card X))
  have hnonneg := hH.eigenvalues_nonneg (e j)
  simpa [Matrix.IsHermitian.eigenvalues, e] using hnonneg

end SpectralBridge

/-! ### Spectral reduction, Lagrange stationarity, and single-node global optimality -/

section SpectralReduction

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- When each node selects an eigenvector $\boldsymbol{v}_{c_i}$, the unit scalar precision matrix
is diagonal in the eigenbasis with diagonal entries $n_0 + \sum_{c_i = j} n_i$. -/
theorem IsOrthonormalEigenbasis.unitScalarPrecisionMatrix_eq_sum {d k : ℕ} {H : Matrix X X ℝ}
    {lam : Fin d → ℝ} {v : Fin d → X → ℝ} (hE : IsOrthonormalEigenbasis H lam v)
    (n₀ : ℝ) (n : Fin k → ℝ) (c : Fin k → Fin d) :
    unitScalarPrecisionMatrix n₀ n (fun i ↦ v (c i)) =
      ∑ j : Fin d,
        (n₀ + ∑ i ∈ Finset.univ.filter (fun i ↦ c i = j), n i) • outerProd (v j) := by
  rw [unitScalarPrecisionMatrix_def, ← hE.sum_outerProd, Finset.smul_sum]
  have hgroup :
      (∑ i : Fin k, n i • outerProd (v (c i))) =
        ∑ j : Fin d,
          (∑ i ∈ Finset.univ.filter (fun i ↦ c i = j), n i) • outerProd (v j) := by
    have hfiber := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := c) (fun _ _ ↦ Finset.mem_univ _) (f := fun i ↦ n i • outerProd (v (c i)))
    rw [← hfiber]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(Finset.mem_filter.mp hi).2]
  rw [hgroup, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [add_smul]

/-- Inverse of the unit scalar precision matrix under an eigenvector allocation. -/
theorem IsOrthonormalEigenbasis.unitScalarPrecisionMatrix_inv_eq_sum {d k : ℕ} {H : Matrix X X ℝ}
    {lam : Fin d → ℝ} {v : Fin d → X → ℝ} (hE : IsOrthonormalEigenbasis H lam v)
    {n₀ : ℝ} {n : Fin k → ℝ} (hn₀ : 0 < n₀) (hn : ∀ i, 0 ≤ n i) (c : Fin k → Fin d) :
    (unitScalarPrecisionMatrix n₀ n (fun i ↦ v (c i)))⁻¹ =
      ∑ j : Fin d,
        (n₀ + ∑ i ∈ Finset.univ.filter (fun i ↦ c i = j), n i)⁻¹ • outerProd (v j) := by
  rw [hE.unitScalarPrecisionMatrix_eq_sum n₀ n c]
  refine hE.sum_smul_outerProd_inv fun j ↦ ?_
  have hsum : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ c i = j), n i :=
    Finset.sum_nonneg fun i _ ↦ hn i
  linarith

/-- Spectral reduction of the scalar-transmission trace objective under eigenvector allocations. -/
theorem trace_mul_unitScalarPrecisionMatrix_inv_eq_discreteScalarEPR {d k : ℕ} {H : Matrix X X ℝ}
    {lam : Fin d → ℝ} {v : Fin d → X → ℝ} (hE : IsOrthonormalEigenbasis H lam v)
    {n₀ : ℝ} {n : Fin k → ℝ} (hn₀ : 0 < n₀) (hn : ∀ i, 0 ≤ n i) (c : Fin k → Fin d) :
    (H * (unitScalarPrecisionMatrix n₀ n (fun i ↦ v (c i)))⁻¹).trace =
      discreteScalarEPR lam n₀ n c := by
  rw [hE.unitScalarPrecisionMatrix_inv_eq_sum hn₀ hn c, hE.spectral, hE.sum_smul_outerProd_mul,
    hE.trace_sum_smul_outerProd, discreteScalarEPR_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [div_eq_mul_inv]

/-- Signed eigenvector allocations `s i • v (c i)` with `s i ^ 2 = 1` yield the same discrete
scalar EPR objective as `v (c i)`. -/
theorem trace_mul_unitScalarPrecisionMatrix_inv_of_signed_eigenvectors {d k : ℕ}
    {H : Matrix X X ℝ} {lam : Fin d → ℝ} {v : Fin d → X → ℝ}
    (hE : IsOrthonormalEigenbasis H lam v) {n₀ : ℝ} {n : Fin k → ℝ} (hn₀ : 0 < n₀)
    (hn : ∀ i, 0 ≤ n i) (c : Fin k → Fin d) {s : Fin k → ℝ} (hs : ∀ i, s i ^ 2 = 1) :
    (H * (unitScalarPrecisionMatrix n₀ n (fun i ↦ s i • v (c i)))⁻¹).trace =
      discreteScalarEPR lam n₀ n c := by
  have hprec :
      unitScalarPrecisionMatrix n₀ n (fun i ↦ s i • v (c i)) =
        unitScalarPrecisionMatrix n₀ n (fun i ↦ v (c i)) := by
    simp only [unitScalarPrecisionMatrix_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [outerProd_smul, hs i, one_smul]
  rw [hprec]
  exact trace_mul_unitScalarPrecisionMatrix_inv_eq_discreteScalarEPR hE hn₀ hn c

/-- Every eigenvector allocation satisfies the Lagrange stationarity equation
`A⁻¹ H A⁻¹ μ_i = ξ_i μ_i` with multiplier `ξ_i = λ_{c_i} / (n₀ + ∑_{c_j = c_i} n_j)²`. -/
theorem lagrangeStationarity_of_eigenvector_allocation {d k : ℕ} {H : Matrix X X ℝ}
    {lam : Fin d → ℝ} {v : Fin d → X → ℝ} (hE : IsOrthonormalEigenbasis H lam v)
    {n₀ : ℝ} {n : Fin k → ℝ} (hn₀ : 0 < n₀) (hn : ∀ i, 0 ≤ n i) (c : Fin k → Fin d)
    (i : Fin k) :
    ((unitScalarPrecisionMatrix n₀ n (fun a ↦ v (c a)))⁻¹ * H *
        (unitScalarPrecisionMatrix n₀ n (fun a ↦ v (c a)))⁻¹) *ᵥ v (c i) =
      (lam (c i) / (n₀ + ∑ j ∈ Finset.univ.filter (fun j ↦ c j = c i), n j) ^ 2) • v (c i) := by
  rw [hE.unitScalarPrecisionMatrix_inv_eq_sum hn₀ hn c, hE.spectral,
    hE.sum_smul_outerProd_mul, hE.sum_smul_outerProd_mul, hE.sum_smul_outerProd_mulVec]
  congr 1
  rw [div_eq_mul_inv, ← inv_pow]
  ring

/-- Sherman–Morrison formula for the single-node unit scalar precision matrix. -/
theorem unitScalarPrecisionMatrix_fin_one_inv {n₀ n₁ : ℝ} (hn₀ : n₀ ≠ 0) (hn01 : n₀ + n₁ ≠ 0)
    {μ : X → ℝ} (hμ : μ ⬝ᵥ μ = 1) :
    (unitScalarPrecisionMatrix n₀ ![n₁] ![μ])⁻¹ =
      n₀⁻¹ • (1 : Matrix X X ℝ) - (n₁ / (n₀ * (n₀ + n₁))) • outerProd μ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [unitScalarPrecisionMatrix_def, Fin.sum_univ_one]
  simp only [Matrix.cons_val_zero]
  rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one,
    outerProd_mul_outerProd_self, hμ, one_smul, smul_smul, smul_smul, smul_smul, smul_smul,
    mul_inv_cancel₀ hn₀, one_smul]
  have hcoeff :
      n₁ * n₀⁻¹ - n₀ * (n₁ / (n₀ * (n₀ + n₁))) - n₁ * (n₁ / (n₀ * (n₀ + n₁))) = 0 := by
    field_simp
    ring
  calc
    (1 : Matrix X X ℝ) - (n₀ * (n₁ / (n₀ * (n₀ + n₁)))) • outerProd μ +
        ((n₁ * n₀⁻¹) • outerProd μ - (n₁ * (n₁ / (n₀ * (n₀ + n₁)))) • outerProd μ)
        = (1 : Matrix X X ℝ) +
            (n₁ * n₀⁻¹ - n₀ * (n₁ / (n₀ * (n₀ + n₁))) -
              n₁ * (n₁ / (n₀ * (n₀ + n₁)))) • outerProd μ := by
          simp only [sub_smul]
          abel
    _ = 1 := by rw [hcoeff, zero_smul, add_zero]

/-- Trace of `H * A(μ)⁻¹` for a single node expressed via the Rayleigh quotient `μᵀ H μ`. -/
theorem singleNode_trace_inv_eq_sub_rayleigh (H : Matrix X X ℝ) {n₀ n₁ : ℝ} (hn₀ : n₀ ≠ 0)
    (hn01 : n₀ + n₁ ≠ 0) {μ : X → ℝ} (hμ : μ ⬝ᵥ μ = 1) :
    (H * (unitScalarPrecisionMatrix n₀ ![n₁] ![μ])⁻¹).trace =
      H.trace / n₀ - (n₁ / (n₀ * (n₀ + n₁))) * (μ ⬝ᵥ (H *ᵥ μ)) := by
  rw [unitScalarPrecisionMatrix_fin_one_inv hn₀ hn01 hμ, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_smul, trace_smul, trace_mul_outerProd,
    smul_eq_mul, smul_eq_mul]
  ring

/-- Global optimality of the leading eigenvector for single-node scalar transmission (`k = 1`)
over all unit vectors `μ`. -/
theorem singleNode_trace_inv_ge_eigenvector {d : ℕ} (hd : 0 < d) {H : Matrix X X ℝ}
    {lam : Fin d → ℝ} {v : Fin d → X → ℝ} (hE : IsOrthonormalEigenbasis H lam v)
    (hanti : Antitone lam) {n₀ n₁ : ℝ} (hn₀ : 0 < n₀) (hn₁ : 0 ≤ n₁) {μ : X → ℝ}
    (hμ : μ ⬝ᵥ μ = 1) :
    (H * (unitScalarPrecisionMatrix n₀ ![n₁] ![v ⟨0, hd⟩])⁻¹).trace ≤
      (H * (unitScalarPrecisionMatrix n₀ ![n₁] ![μ])⁻¹).trace := by
  have hn01 : n₀ + n₁ ≠ 0 := by linarith
  rw [singleNode_trace_inv_eq_sub_rayleigh H hn₀.ne' hn01 (hE.dotProduct_self ⟨0, hd⟩),
    singleNode_trace_inv_eq_sub_rayleigh H hn₀.ne' hn01 hμ]
  have hcoeff : 0 ≤ n₁ / (n₀ * (n₀ + n₁)) := div_nonneg hn₁ (by positivity)
  have hray_v : v ⟨0, hd⟩ ⬝ᵥ (H *ᵥ v ⟨0, hd⟩) = lam ⟨0, hd⟩ := by
    rw [hE.mulVec_eigenvector, dotProduct_smul, smul_eq_mul, hE.dotProduct_self, mul_one]
  have hray_μ : μ ⬝ᵥ (H *ᵥ μ) ≤ lam ⟨0, hd⟩ := by
    have hexpand : μ ⬝ᵥ (H *ᵥ μ) = ∑ j : Fin d, lam j * (v j ⬝ᵥ μ) ^ 2 := by
      rw [hE.spectral, sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_outerProd_mulVec]
    have hnorm : ∑ j : Fin d, (v j ⬝ᵥ μ) ^ 2 = 1 := by
      have h1 : μ ⬝ᵥ ((∑ j : Fin d, outerProd (v j)) *ᵥ μ) = 1 := by
        rw [hE.sum_outerProd, one_mulVec, hμ]
      rw [sum_mulVec, dotProduct_sum] at h1
      simp_rw [dotProduct_outerProd_mulVec] at h1
      exact h1
    rw [hexpand]
    calc
      ∑ j : Fin d, lam j * (v j ⬝ᵥ μ) ^ 2
          ≤ ∑ j : Fin d, lam ⟨0, hd⟩ * (v j ⬝ᵥ μ) ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hle : (⟨0, hd⟩ : Fin d) ≤ j := Nat.zero_le j.val
            exact mul_le_mul_of_nonneg_right (hanti hle) (sq_nonneg _)
      _ = lam ⟨0, hd⟩ * ∑ j : Fin d, (v j ⬝ᵥ μ) ^ 2 := (Finset.mul_sum ..).symm
      _ = lam ⟨0, hd⟩ := by rw [hnorm, mul_one]
  rw [hray_v]
  linarith [mul_le_mul_of_nonneg_left hray_μ hcoeff]

end SpectralReduction

/-! ### Single-node and two-node discrete EPR optimization -/

section SingleAndTwoNode

/-- Specialization of `discreteScalarEPR` to a single worker node (`k = 1`). -/
theorem discreteScalarEPR_fin_one {d : ℕ} (lam : Fin d → ℝ) (n₀ n₁ : ℝ) (c₁ : Fin d) :
    discreteScalarEPR lam n₀ ![n₁] ![c₁] = singleNodeEPR lam n₀ n₁ c₁ := by
  rw [discreteScalarEPR_def, singleNodeEPR_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ c₁)]
  congr 1
  · have hfilt :
        Finset.univ.filter (fun i : Fin 1 ↦ (![c₁] : Fin 1 → Fin d) i = c₁) = Finset.univ :=
      Finset.filter_eq_self.mpr fun i _ ↦ by
        fin_cases i
        rfl
    rw [hfilt, Fin.sum_univ_one]
    simp
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : c₁ ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hfilt : Finset.univ.filter (fun i : Fin 1 ↦ (![c₁] : Fin 1 → Fin d) i = j) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun i _ ↦ ?_
      fin_cases i
      simpa using hne
    rw [hfilt, Finset.sum_empty, add_zero]

/-- Rewriting the single-node EPR as baseline EPR minus the error deduction along `c₁`. -/
theorem singleNodeEPR_eq_base_sub_deduction {d : ℕ} (lam : Fin d → ℝ) {n₀ n₁ : ℝ}
    (hn₀ : n₀ ≠ 0) (hn01 : n₀ + n₁ ≠ 0) (c₁ : Fin d) :
    singleNodeEPR lam n₀ n₁ c₁ =
      (∑ j : Fin d, lam j / n₀) - lam c₁ * (n₁ / (n₀ * (n₀ + n₁))) := by
  rw [singleNodeEPR_def]
  have hsplit : ∑ j : Fin d, lam j / n₀ = lam c₁ / n₀ + ∑ j ∈ Finset.univ.erase c₁, lam j / n₀ :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ c₁)).symm
  rw [hsplit]
  have hdiff : lam c₁ / (n₀ + n₁) = lam c₁ / n₀ - lam c₁ * (n₁ / (n₀ * (n₀ + n₁))) := by
    field_simp
    ring
  linarith

/-- For antitone eigenvalues, allocating the single worker node to index `0` minimizes
`singleNodeEPR`. -/
theorem singleNodeEPR_zero_le {d : ℕ} (hd : 0 < d) {lam : Fin d → ℝ} (hanti : Antitone lam)
    {n₀ n₁ : ℝ} (hn₀ : 0 < n₀) (hn₁ : 0 ≤ n₁) (c₁ : Fin d) :
    singleNodeEPR lam n₀ n₁ ⟨0, hd⟩ ≤ singleNodeEPR lam n₀ n₁ c₁ := by
  have hn01 : n₀ + n₁ ≠ 0 := by linarith
  rw [singleNodeEPR_eq_base_sub_deduction lam hn₀.ne' hn01 ⟨0, hd⟩,
    singleNodeEPR_eq_base_sub_deduction lam hn₀.ne' hn01 c₁]
  have hcoeff : 0 ≤ n₁ / (n₀ * (n₀ + n₁)) := div_nonneg hn₁ (by positivity)
  have hle : (⟨0, hd⟩ : Fin d) ≤ c₁ := Nat.zero_le c₁.val
  have hlam : lam c₁ ≤ lam ⟨0, hd⟩ := hanti hle
  linarith [mul_le_mul_of_nonneg_right hlam hcoeff]

/-- Strict optimality of index `0` for `singleNodeEPR` when `n₁ > 0` and `lam c₁ < lam 0`. -/
theorem singleNodeEPR_zero_lt_of_lt {d : ℕ} (hd : 0 < d) {lam : Fin d → ℝ} {n₀ n₁ : ℝ}
    (hn₀ : 0 < n₀) (hn₁ : 0 < n₁) {c₁ : Fin d} (hlt : lam c₁ < lam ⟨0, hd⟩) :
    singleNodeEPR lam n₀ n₁ ⟨0, hd⟩ < singleNodeEPR lam n₀ n₁ c₁ := by
  have hn01 : n₀ + n₁ ≠ 0 := by linarith
  rw [singleNodeEPR_eq_base_sub_deduction lam hn₀.ne' hn01 ⟨0, hd⟩,
    singleNodeEPR_eq_base_sub_deduction lam hn₀.ne' hn01 c₁]
  have hcoeff : 0 < n₁ / (n₀ * (n₀ + n₁)) := div_pos hn₁ (by positivity)
  linarith [mul_lt_mul_of_pos_right hlt hcoeff]

/-- Specialization of `discreteScalarEPR` to two worker nodes selecting distinct directions. -/
theorem discreteScalarEPR_fin_two_of_ne {d : ℕ} (lam : Fin d → ℝ) (n₀ n₁ n₂ : ℝ)
    {c₁ c₂ : Fin d} (hne : c₁ ≠ c₂) :
    discreteScalarEPR lam n₀ ![n₁, n₂] ![c₁, c₂] = twoNodeDiffEPR lam n₀ n₁ n₂ c₁ c₂ := by
  rw [discreteScalarEPR_def, twoNodeDiffEPR_def,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ c₁)]
  have hc₂_mem : c₂ ∈ Finset.univ.erase c₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ c₂⟩
  rw [← Finset.add_sum_erase _ _ hc₂_mem, ← add_assoc]
  have hf1 :
      ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ (![c₁, c₂] : Fin 2 → Fin d) i = c₁),
          (![n₁, n₂] : Fin 2 → ℝ) i = n₁ := by
    rw [Finset.sum_filter, Fin.sum_univ_two]
    simp [hne.symm]
  have hf2 :
      ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ (![c₁, c₂] : Fin 2 → Fin d) i = c₂),
          (![n₁, n₂] : Fin 2 → ℝ) i = n₂ := by
    rw [Finset.sum_filter, Fin.sum_univ_two]
    simp [hne]
  rw [hf1, hf2]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj2 : j ≠ c₂ := (Finset.mem_erase.mp hj).1
  have hj1 : j ≠ c₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
  have hfj :
      ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ (![c₁, c₂] : Fin 2 → Fin d) i = j),
          (![n₁, n₂] : Fin 2 → ℝ) i = 0 := by
    rw [Finset.sum_filter, Fin.sum_univ_two]
    simp [hj1.symm, hj2.symm]
  rw [hfj, add_zero]

/-- Specialization of `discreteScalarEPR` to two worker nodes selecting the same direction. -/
theorem discreteScalarEPR_fin_two_of_eq {d : ℕ} (lam : Fin d → ℝ) (n₀ n₁ n₂ : ℝ) (c₁ : Fin d) :
    discreteScalarEPR lam n₀ ![n₁, n₂] ![c₁, c₁] = twoNodeSameEPR lam n₀ n₁ n₂ c₁ := by
  rw [discreteScalarEPR_def, twoNodeSameEPR_def,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ c₁)]
  have hf1 :
      ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ (![c₁, c₁] : Fin 2 → Fin d) i = c₁),
          (![n₁, n₂] : Fin 2 → ℝ) i = n₁ + n₂ := by
    rw [Finset.sum_filter, Fin.sum_univ_two]
    simp
  rw [hf1, ← add_assoc]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : j ≠ c₁ := (Finset.mem_erase.mp hj).1
  have hfj :
      ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ (![c₁, c₁] : Fin 2 → Fin d) i = j),
          (![n₁, n₂] : Fin 2 → ℝ) i = 0 := by
    rw [Finset.sum_filter, Fin.sum_univ_two]
    simp [hj1.symm]
  rw [hfj, add_zero]

/-- Rewriting Strategy (a) two-node EPR as baseline EPR minus the two directional deductions. -/
theorem twoNodeDiffEPR_eq_base_sub_deductions {d : ℕ} (lam : Fin d → ℝ) {n₀ n₁ n₂ : ℝ}
    (hn₀ : n₀ ≠ 0) (hn01 : n₀ + n₁ ≠ 0) (hn02 : n₀ + n₂ ≠ 0) {c₁ c₂ : Fin d} (hne : c₁ ≠ c₂) :
    twoNodeDiffEPR lam n₀ n₁ n₂ c₁ c₂ =
      (∑ j : Fin d, lam j / n₀) - lam c₁ * (n₁ / (n₀ * (n₀ + n₁))) -
        lam c₂ * (n₂ / (n₀ * (n₀ + n₂))) := by
  rw [twoNodeDiffEPR_def]
  have hc₂_mem : c₂ ∈ Finset.univ.erase c₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ c₂⟩
  have hsplit :
      ∑ j : Fin d, lam j / n₀ =
        lam c₁ / n₀ + lam c₂ / n₀ + ∑ j ∈ (Finset.univ.erase c₁).erase c₂, lam j / n₀ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₁),
      ← Finset.add_sum_erase _ _ hc₂_mem, add_assoc]
  rw [hsplit]
  have hd1 : lam c₁ / (n₀ + n₁) = lam c₁ / n₀ - lam c₁ * (n₁ / (n₀ * (n₀ + n₁))) := by
    field_simp
    ring
  have hd2 : lam c₂ / (n₀ + n₂) = lam c₂ / n₀ - lam c₂ * (n₂ / (n₀ * (n₀ + n₂))) := by
    field_simp
    ring
  linarith

/-- Under Strategy (a) (`c₁ ≠ c₂`) with `n₂ ≤ n₁` and antitone eigenvalues, `(0, 1)` minimizes
`twoNodeDiffEPR`. -/
theorem twoNodeDiffEPR_zero_one_le {d : ℕ} (hd : 2 ≤ d) {lam : Fin d → ℝ} (hanti : Antitone lam)
    {n₀ n₁ n₂ : ℝ} (hn₀ : 0 < n₀) (hn₁ : 0 ≤ n₁) (hn₂ : 0 ≤ n₂) (hn12 : n₂ ≤ n₁)
    {c₁ c₂ : Fin d} (hne : c₁ ≠ c₂) :
    twoNodeDiffEPR lam n₀ n₁ n₂ ⟨0, by omega⟩ ⟨1, by omega⟩ ≤
      twoNodeDiffEPR lam n₀ n₁ n₂ c₁ c₂ := by
  have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hn01 : n₀ + n₁ ≠ 0 := by linarith
  have hn02 : n₀ + n₂ ≠ 0 := by linarith
  rw [twoNodeDiffEPR_eq_base_sub_deductions lam hn₀.ne' hn01 hn02 h01,
    twoNodeDiffEPR_eq_base_sub_deductions lam hn₀.ne' hn01 hn02 hne]
  set a₁ : ℝ := n₁ / (n₀ * (n₀ + n₁))
  set a₂ : ℝ := n₂ / (n₀ * (n₀ + n₂))
  have ha₁ : 0 ≤ a₁ := div_nonneg hn₁ (by positivity)
  have ha₂ : 0 ≤ a₂ := div_nonneg hn₂ (by positivity)
  have ha12 : a₂ ≤ a₁ := by
    have hdiff : a₁ - a₂ = (n₁ - n₂) / ((n₀ + n₁) * (n₀ + n₂)) := by
      dsimp only [a₁, a₂]
      field_simp
      ring
    have hnonneg : 0 ≤ a₁ - a₂ := by
      rw [hdiff]
      exact div_nonneg (sub_nonneg.mpr hn12) (by positivity)
    linarith
  have hded : lam c₁ * a₁ + lam c₂ * a₂ ≤ lam ⟨0, by omega⟩ * a₁ + lam ⟨1, by omega⟩ * a₂ := by
    by_cases hc1 : c₁ = ⟨0, by omega⟩
    · subst hc1
      have hc2_ge : (⟨1, by omega⟩ : Fin d) ≤ c₂ := by
        change 1 ≤ c₂.val
        have h0 : c₂.val ≠ 0 := fun h ↦ hne (Fin.ext h.symm)
        omega
      have hlam2 : lam c₂ ≤ lam ⟨1, by omega⟩ := hanti hc2_ge
      linarith [mul_le_mul_of_nonneg_right hlam2 ha₂]
    · have hc1_ge : (⟨1, by omega⟩ : Fin d) ≤ c₁ := by
        change 1 ≤ c₁.val
        have h0 : c₁.val ≠ 0 := fun h ↦ hc1 (Fin.ext h)
        omega
      have hlam1 : lam c₁ ≤ lam ⟨1, by omega⟩ := hanti hc1_ge
      have hle2 : (⟨0, by omega⟩ : Fin d) ≤ c₂ := Nat.zero_le c₂.val
      have hlam2 : lam c₂ ≤ lam ⟨0, by omega⟩ := hanti hle2
      have hlam01 : lam ⟨1, by omega⟩ ≤ lam ⟨0, by omega⟩ := hanti (by simp [Fin.le_iff_val_le_val])
      have hswap :
          lam ⟨1, by omega⟩ * a₁ + lam ⟨0, by omega⟩ * a₂ ≤
            lam ⟨0, by omega⟩ * a₁ + lam ⟨1, by omega⟩ * a₂ := by
        nlinarith
      nlinarith
  linarith

/-- Under Strategy (b) (`c₁ = c₂`) with antitone eigenvalues, index `0` minimizes
`twoNodeSameEPR`. -/
theorem twoNodeSameEPR_zero_le {d : ℕ} (hd : 0 < d) {lam : Fin d → ℝ} (hanti : Antitone lam)
    {n₀ n₁ n₂ : ℝ} (hn₀ : 0 < n₀) (hn₁ : 0 ≤ n₁) (hn₂ : 0 ≤ n₂) (c₁ : Fin d) :
    twoNodeSameEPR lam n₀ n₁ n₂ ⟨0, hd⟩ ≤ twoNodeSameEPR lam n₀ n₁ n₂ c₁ := by
  have heq : ∀ c : Fin d, twoNodeSameEPR lam n₀ n₁ n₂ c = singleNodeEPR lam n₀ (n₁ + n₂) c := by
    intro c
    simp [twoNodeSameEPR_def, singleNodeEPR_def, add_assoc]
  rw [heq, heq]
  exact singleNodeEPR_zero_le hd hanti hn₀ (add_nonneg hn₁ hn₂) c₁

/-- Global optimality of the two candidate allocations `(0, 1)` (Strategy (a)) and `(0, 0)`
(Strategy (b)) over all discrete two-node eigenvector allocations `c : Fin 2 → Fin d` when
`2 ≤ d`, `n₀ > 0`, `0 ≤ n₂ ≤ n₁`, and `lam` is antitone. -/
theorem min_twoNodeEPR_le_discreteScalarEPR {d : ℕ} (hd : 2 ≤ d) {lam : Fin d → ℝ}
    (hanti : Antitone lam) {n₀ n₁ n₂ : ℝ} (hn₀ : 0 < n₀) (hn₁ : 0 ≤ n₁) (hn₂ : 0 ≤ n₂)
    (hn12 : n₂ ≤ n₁) (c : Fin 2 → Fin d) :
    min (twoNodeDiffEPR lam n₀ n₁ n₂ ⟨0, by omega⟩ ⟨1, by omega⟩)
        (twoNodeSameEPR lam n₀ n₁ n₂ ⟨0, by omega⟩) ≤
      discreteScalarEPR lam n₀ ![n₁, n₂] c := by
  by_cases hc : c 0 = c 1
  · have hvec : c = ![c 0, c 0] := by
      ext i
      fin_cases i <;> simp [hc]
    rw [hvec, discreteScalarEPR_fin_two_of_eq]
    exact min_le_of_right_le (twoNodeSameEPR_zero_le (by omega) hanti hn₀ hn₁ hn₂ (c 0))
  · have hvec : c = ![c 0, c 1] := by
      ext i
      fin_cases i <;> rfl
    rw [hvec, discreteScalarEPR_fin_two_of_ne lam n₀ n₁ n₂ hc]
    exact min_le_of_left_le (twoNodeDiffEPR_zero_one_le hd hanti hn₀ hn₁ hn₂ hn12 hc)

/-- Exact difference between the optimal Strategy (a) and Strategy (b) two-node EPR values. -/
theorem twoNodeDiffEPR_sub_twoNodeSameEPR {d : ℕ} (hd : 2 ≤ d) (lam : Fin d → ℝ)
    {n₀ n₁ n₂ : ℝ} (hn₀ : n₀ ≠ 0) (hn01 : n₀ + n₁ ≠ 0) (hn02 : n₀ + n₂ ≠ 0)
    (hn012 : n₀ + n₁ + n₂ ≠ 0) :
    twoNodeDiffEPR lam n₀ n₁ n₂ ⟨0, by omega⟩ ⟨1, by omega⟩ -
        twoNodeSameEPR lam n₀ n₁ n₂ ⟨0, by omega⟩ =
      n₂ * (lam ⟨0, by omega⟩ / ((n₀ + n₁) * (n₀ + n₁ + n₂)) -
        lam ⟨1, by omega⟩ / (n₀ * (n₀ + n₂))) := by
  have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have h1_mem : (⟨1, by omega⟩ : Fin d) ∈ Finset.univ.erase ⟨0, by omega⟩ :=
    Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩
  rw [twoNodeDiffEPR_def, twoNodeSameEPR_def, ← Finset.add_sum_erase _ _ h1_mem]
  have hcancel :
      lam ⟨0, by omega⟩ / (n₀ + n₁) + lam ⟨1, by omega⟩ / (n₀ + n₂) +
          ∑ j ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, lam j / n₀ -
        (lam ⟨0, by omega⟩ / (n₀ + n₁ + n₂) +
          (lam ⟨1, by omega⟩ / n₀ +
            ∑ j ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, lam j / n₀)) =
      lam ⟨0, by omega⟩ / (n₀ + n₁) - lam ⟨0, by omega⟩ / (n₀ + n₁ + n₂) +
        (lam ⟨1, by omega⟩ / (n₀ + n₂) - lam ⟨1, by omega⟩ / n₀) := by ring
  rw [hcancel]
  field_simp
  ring

/-- Threshold criterion for Strategy (b) to be at least as good as Strategy (a) in two-node
transmission. -/
theorem twoNodeSameEPR_zero_le_twoNodeDiffEPR_zero_one_iff {d : ℕ} (hd : 2 ≤ d)
    {lam : Fin d → ℝ} {n₀ n₁ n₂ : ℝ} (hn₀ : 0 < n₀) (hn₁ : 0 ≤ n₁) (hn₂ : 0 < n₂)
    (hlam1 : 0 < lam ⟨1, by omega⟩) :
    twoNodeSameEPR lam n₀ n₁ n₂ ⟨0, by omega⟩ ≤
        twoNodeDiffEPR lam n₀ n₁ n₂ ⟨0, by omega⟩ ⟨1, by omega⟩ ↔
      ((n₀ + n₁) * (n₀ + n₁ + n₂)) / (n₀ * (n₂ + n₀)) ≤
        lam ⟨0, by omega⟩ / lam ⟨1, by omega⟩ := by
  have hn01 : 0 < n₀ + n₁ := by linarith
  have hn02 : 0 < n₀ + n₂ := by linarith
  have hn012 : 0 < n₀ + n₁ + n₂ := by linarith
  have hdiff := twoNodeDiffEPR_sub_twoNodeSameEPR hd lam hn₀.ne' hn01.ne' hn02.ne' hn012.ne'
  rw [← sub_nonneg, hdiff, mul_nonneg_iff_of_pos_left hn₂, sub_nonneg,
    div_le_div_iff₀ (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) hlam1]
  constructor <;> intro h <;> nlinarith

/-- Threshold criterion for Strategy (a) to be at least as good as Strategy (b) in two-node
transmission. -/
theorem twoNodeDiffEPR_zero_one_le_twoNodeSameEPR_zero_iff {d : ℕ} (hd : 2 ≤ d)
    {lam : Fin d → ℝ} {n₀ n₁ n₂ : ℝ} (hn₀ : 0 < n₀) (hn₁ : 0 ≤ n₁) (hn₂ : 0 < n₂)
    (hlam1 : 0 < lam ⟨1, by omega⟩) :
    twoNodeDiffEPR lam n₀ n₁ n₂ ⟨0, by omega⟩ ⟨1, by omega⟩ ≤
        twoNodeSameEPR lam n₀ n₁ n₂ ⟨0, by omega⟩ ↔
      lam ⟨0, by omega⟩ / lam ⟨1, by omega⟩ ≤
        ((n₀ + n₁) * (n₀ + n₁ + n₂)) / (n₀ * (n₂ + n₀)) := by
  have hn01 : 0 < n₀ + n₁ := by linarith
  have hn02 : 0 < n₀ + n₂ := by linarith
  have hn012 : 0 < n₀ + n₁ + n₂ := by linarith
  have hdiff := twoNodeDiffEPR_sub_twoNodeSameEPR hd lam hn₀.ne' hn01.ne' hn02.ne' hn012.ne'
  rw [← sub_nonpos, hdiff]
  have hmul :
      n₂ * (lam ⟨0, by omega⟩ / ((n₀ + n₁) * (n₀ + n₁ + n₂)) -
          lam ⟨1, by omega⟩ / (n₀ * (n₀ + n₂))) ≤ 0 ↔
        lam ⟨0, by omega⟩ / ((n₀ + n₁) * (n₀ + n₁ + n₂)) ≤
          lam ⟨1, by omega⟩ / (n₀ * (n₀ + n₂)) := by
    constructor
    · intro h
      have h0 : lam ⟨0, by omega⟩ / ((n₀ + n₁) * (n₀ + n₁ + n₂)) -
          lam ⟨1, by omega⟩ / (n₀ * (n₀ + n₂)) ≤ 0 := by
        by_contra hlt
        push Not at hlt
        linarith [mul_pos hn₂ hlt]
      linarith
    · intro h
      exact mul_nonpos_of_nonneg_of_nonpos hn₂.le (sub_nonpos.mpr h)
  rw [hmul, div_le_div_iff₀ (by positivity) (by positivity),
    div_le_div_iff₀ hlam1 (by positivity)]
  constructor <;> intro h <;> nlinarith

end SingleAndTwoNode

/-! ### Standing-hypothesis non-vacuity and refutation of global eigenvector optimality -/

section CounterexampleRefutation

private def ceP : Fin 3 → ℝ := fun _ ↦ 1 / 3

private def ceV : Fin 3 → Fin 3 → ℝ :=
  ![![1 / Real.sqrt 2, -(1 / Real.sqrt 2), 0],
    ![1 / Real.sqrt 6, 1 / Real.sqrt 6, -(2 / Real.sqrt 6)],
    ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3]]

private def cePhi (a t : ℝ) : ℝ :=
  Real.sqrt (1 + t ^ 2) + a * Real.sin t

private def ceLoss (x : Fin 3) (θ : Fin 2 → ℝ) : ℝ :=
  cePhi (3 * ceV 0 x) (θ 0) + cePhi (Real.sqrt 3 * ceV 1 x) (θ 1)

private def ceLam : Fin 3 → ℝ := ![3, 1, 0]

private def ceMu1 : Fin 3 → ℝ :=
  (1 / Real.sqrt 2) • ceV 0 + (1 / Real.sqrt 2) • ceV 1

private def ceMu2 : Fin 3 → ℝ :=
  (2 / Real.sqrt 5) • ceV 0 - (1 / Real.sqrt 5) • ceV 1

private theorem ceP_isPos : IsPosDistribution ceP := by
  rw [isPosDistribution_iff]
  refine ⟨fun _ ↦ by norm_num [ceP], ?_⟩
  rw [Fin.sum_univ_three]
  norm_num [ceP]

private theorem ceV_ortho (j₁ j₂ : Fin 3) :
    ceV j₁ ⬝ᵥ ceV j₂ = if j₁ = j₂ then 1 else 0 := by
  fin_cases j₁ <;> fin_cases j₂ <;>
    simp [ceV, dotProduct, Fin.sum_univ_three] <;> ring_nf <;> norm_num

private theorem ceV_sum_outerProd : ∑ j : Fin 3, outerProd (ceV j) = 1 := by
  refine Matrix.ext fun x₁ x₂ ↦ ?_
  fin_cases x₁ <;> fin_cases x₂ <;>
    simp [Matrix.sum_apply, outerProd_apply, ceV, Fin.sum_univ_three] <;> ring_nf <;> norm_num

private theorem ceV_zero_sum : ∑ x : Fin 3, ceV 0 x = 0 := by
  simp [ceV, Fin.sum_univ_three]

private theorem ceV_one_sum : ∑ x : Fin 3, ceV 1 x = 0 := by
  simp [ceV, Fin.sum_univ_three]
  ring

private theorem ceLam_strictAnti : StrictAnti ceLam := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd hij (by decide)
    | norm_num [ceLam]

private theorem cePhi_contDiff (a : ℝ) : ContDiff ℝ 2 (cePhi a) := by
  unfold cePhi
  have hbase : ContDiff ℝ 2 (fun t : ℝ ↦ 1 + t ^ 2) :=
    contDiff_const.add (contDiff_id.pow 2)
  have hsqrt : ContDiff ℝ 2 (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2)) :=
    hbase.sqrt fun t ↦ by positivity
  exact hsqrt.add (contDiff_const.mul Real.contDiff_sin)

private theorem cePhi_hasDerivAt (a t : ℝ) :
    HasDerivAt (cePhi a) (t / Real.sqrt (1 + t ^ 2) + a * Real.cos t) t := by
  unfold cePhi
  have hsq : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add (1 : ℝ)
  have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 + s ^ 2)) (t / Real.sqrt (1 + t ^ 2)) t := by
    have h0 := hsq.sqrt (by positivity : (1 + t ^ 2 : ℝ) ≠ 0)
    have heq : 2 * t / (2 * Real.sqrt (1 + t ^ 2)) = t / Real.sqrt (1 + t ^ 2) := by
      have hpos : Real.sqrt (1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp
    rwa [heq] at h0
  have hsin : HasDerivAt (fun s : ℝ ↦ a * Real.sin s) (a * Real.cos t) t :=
    (Real.hasDerivAt_sin t).const_mul a
  exact hsqrt.fun_add hsin

private theorem cePhi_lipschitz (a : ℝ) : ∃ K : NNReal, LipschitzWith K (cePhi a) := by
  let K : NNReal := ⟨1 + |a|, by positivity⟩
  refine ⟨K, ?_⟩
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun t ↦ (cePhi_hasDerivAt a t).differentiableAt) fun t ↦ ?_
  rw [(cePhi_hasDerivAt a t).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
  have h1 : |t / Real.sqrt (1 + t ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity : 0 < 1 + t ^ 2)),
      div_le_one (Real.sqrt_pos.mpr (by positivity : 0 < 1 + t ^ 2))]
    calc
      |t| = Real.sqrt (t ^ 2) := (Real.sqrt_sq_eq_abs t).symm
      _ ≤ Real.sqrt (1 + t ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have h2 : |a * Real.cos t| ≤ |a| := by
    rw [abs_mul]
    calc
      |a| * |Real.cos t| ≤ |a| * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t) (abs_nonneg a)
      _ = |a| := mul_one _
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

private theorem ceLoss_contDiff (x : Fin 3) : ContDiff ℝ 2 (ceLoss x) := by
  unfold ceLoss
  exact ((cePhi_contDiff _).comp (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2))).add
    ((cePhi_contDiff _).comp (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)))

private theorem ceLoss_lipschitz (x : Fin 3) : ∃ K : NNReal, LipschitzWith K (ceLoss x) := by
  obtain ⟨K₀, hK₀⟩ := cePhi_lipschitz (3 * ceV 0 x)
  obtain ⟨K₁, hK₁⟩ := cePhi_lipschitz (Real.sqrt 3 * ceV 1 x)
  refine ⟨K₀ + K₁, ?_⟩
  have h0 : LipschitzWith K₀ (fun θ : Fin 2 → ℝ ↦ cePhi (3 * ceV 0 x) (θ 0)) := by
    simpa [Function.comp_def] using hK₀.comp (LipschitzWith.eval (α := fun _ : Fin 2 ↦ ℝ) 0)
  have h1 : LipschitzWith K₁ (fun θ : Fin 2 → ℝ ↦ cePhi (Real.sqrt 3 * ceV 1 x) (θ 1)) := by
    simpa [Function.comp_def] using hK₁.comp (LipschitzWith.eval (α := fun _ : Fin 2 ↦ ℝ) 1)
  exact h0.add h1

private theorem cePopRisk_eq (θ : Fin 2 → ℝ) :
    popRisk ceP ceLoss θ = Real.sqrt (1 + (θ 0) ^ 2) + Real.sqrt (1 + (θ 1) ^ 2) := by
  rw [popRisk_def]
  have hsum :
      ∑ x : Fin 3, ceP x * ceLoss x θ =
        (∑ x : Fin 3, (1 / 3 : ℝ) * (Real.sqrt (1 + (θ 0) ^ 2) + Real.sqrt (1 + (θ 1) ^ 2))) +
        (∑ x : Fin 3, ceV 0 x) * Real.sin (θ 0) +
        (Real.sqrt 3 / 3) * (∑ x : Fin 3, ceV 1 x) * Real.sin (θ 1) := by
    simp only [ceP, ceLoss, cePhi, Fin.sum_univ_three]
    ring
  rw [hsum, ceV_zero_sum, ceV_one_sum]
  simp only [Fin.sum_univ_three]
  ring

private theorem cePopRisk_strict_min (θ : Fin 2 → ℝ) (hθ : θ ≠ 0) :
    popRisk ceP ceLoss 0 < popRisk ceP ceLoss θ := by
  rw [cePopRisk_eq, cePopRisk_eq]
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    Real.sqrt_one]
  have h0_ge : 1 ≤ Real.sqrt (1 + (θ 0) ^ 2) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + (θ 0) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have h1_ge : 1 ≤ Real.sqrt (1 + (θ 1) ^ 2) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + (θ 1) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have hne : θ 0 ≠ 0 ∨ θ 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hθ
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  rcases hne with h0 | h1
  · have hlt : 1 < Real.sqrt (1 + (θ 0) ^ 2) :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt (1 + (θ 0) ^ 2) :=
          Real.sqrt_lt_sqrt (by norm_num) (by nlinarith [sq_pos_of_ne_zero h0])
    linarith
  · have hlt : 1 < Real.sqrt (1 + (θ 1) ^ 2) :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt (1 + (θ 1) ^ 2) :=
          Real.sqrt_lt_sqrt (by norm_num) (by nlinarith [sq_pos_of_ne_zero h1])
    linarith

private theorem ceLossGrad_eq (x : Fin 3) (θ : Fin 2 → ℝ) (d : Fin 2) :
    lossGrad ceLoss x θ d =
      if d = 0 then θ 0 / Real.sqrt (1 + (θ 0) ^ 2) + (3 * ceV 0 x) * Real.cos (θ 0)
      else θ 1 / Real.sqrt (1 + (θ 1) ^ 2) + (Real.sqrt 3 * ceV 1 x) * Real.cos (θ 1) := by
  rw [lossGrad_apply]
  have hf0 : HasFDerivAt (fun θ' : Fin 2 → ℝ ↦ cePhi (3 * ceV 0 x) (θ' 0))
      ((θ 0 / Real.sqrt (1 + (θ 0) ^ 2) + (3 * ceV 0 x) * Real.cos (θ 0)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) θ := by
    simpa [Function.comp_def] using
      (cePhi_hasDerivAt (3 * ceV 0 x) (θ 0)).comp_hasFDerivAt θ
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
  have hf1 : HasFDerivAt (fun θ' : Fin 2 → ℝ ↦ cePhi (Real.sqrt 3 * ceV 1 x) (θ' 1))
      ((θ 1 / Real.sqrt (1 + (θ 1) ^ 2) + (Real.sqrt 3 * ceV 1 x) * Real.cos (θ 1)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) θ := by
    simpa [Function.comp_def] using
      (cePhi_hasDerivAt (Real.sqrt 3 * ceV 1 x) (θ 1)).comp_hasFDerivAt θ
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
  have hf : HasFDerivAt (ceLoss x) _ θ := hf0.add hf1
  rw [hf.fderiv]
  fin_cases d <;> simp

private theorem ceLossGrad_zero (x : Fin 3) :
    lossGrad ceLoss x 0 = ![3 * ceV 0 x, Real.sqrt 3 * ceV 1 x] := by
  ext d
  rw [ceLossGrad_eq]
  fin_cases d <;> simp

private theorem cePhiDeriv_hasDerivAt_zero (a : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t / Real.sqrt (1 + t ^ 2) + a * Real.cos t) 1 0 := by
  have hnum : HasDerivAt (fun t : ℝ ↦ t) 1 0 := hasDerivAt_id 0
  have hsq : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_add (1 : ℝ)
  have hden : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2)) 0 0 := by
    simpa using hsq.sqrt (by norm_num : (1 + (0 : ℝ) ^ 2) ≠ 0)
  have hq : HasDerivAt (fun t : ℝ ↦ t / Real.sqrt (1 + t ^ 2)) 1 0 := by
    simpa using hnum.fun_div hden (by norm_num : Real.sqrt (1 + (0 : ℝ) ^ 2) ≠ 0)
  have hc : HasDerivAt (fun t : ℝ ↦ a * Real.cos t) 0 0 := by
    simpa using (Real.hasDerivAt_cos (0 : ℝ)).const_mul a
  simpa using hq.fun_add hc

private theorem ceLossHess_zero (x : Fin 3) :
    lossHess ceLoss x 0 = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine Matrix.ext fun d₁ d₂ ↦ ?_
  rw [lossHess_apply]
  fin_cases d₁
  · change (fderiv ℝ (fun θ' ↦ lossGrad ceLoss x θ' 0) 0) (Pi.single d₂ 1) =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 d₂
    have hfn :
        (fun θ' : Fin 2 → ℝ ↦ lossGrad ceLoss x θ' 0) =
          fun θ' ↦ θ' 0 / Real.sqrt (1 + (θ' 0) ^ 2) + (3 * ceV 0 x) * Real.cos (θ' 0) := by
      ext θ'
      rw [ceLossGrad_eq]
      simp
    rw [hfn]
    have hf : HasFDerivAt
        (fun θ' : Fin 2 → ℝ ↦
          θ' 0 / Real.sqrt (1 + (θ' 0) ^ 2) + (3 * ceV 0 x) * Real.cos (θ' 0))
        ((1 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) 0 := by
      simpa [Function.comp_def] using
        (cePhiDeriv_hasDerivAt_zero (3 * ceV 0 x)).comp_hasFDerivAt (0 : Fin 2 → ℝ)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
    rw [hf.fderiv]
    fin_cases d₂ <;> simp [Matrix.one_apply]
  · change (fderiv ℝ (fun θ' ↦ lossGrad ceLoss x θ' 1) 0) (Pi.single d₂ 1) =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 d₂
    have hfn :
        (fun θ' : Fin 2 → ℝ ↦ lossGrad ceLoss x θ' 1) =
          fun θ' ↦ θ' 1 / Real.sqrt (1 + (θ' 1) ^ 2) +
            (Real.sqrt 3 * ceV 1 x) * Real.cos (θ' 1) := by
      ext θ'
      rw [ceLossGrad_eq]
      simp
    rw [hfn]
    have hf : HasFDerivAt
        (fun θ' : Fin 2 → ℝ ↦
          θ' 1 / Real.sqrt (1 + (θ' 1) ^ 2) + (Real.sqrt 3 * ceV 1 x) * Real.cos (θ' 1))
        ((1 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) 0 := by
      simpa [Function.comp_def] using
        (cePhiDeriv_hasDerivAt_zero (Real.sqrt 3 * ceV 1 x)).comp_hasFDerivAt (0 : Fin 2 → ℝ)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
    rw [hf.fderiv]
    fin_cases d₂ <;> simp [Matrix.one_apply]

private theorem ceExpectedHessian_eq_one :
    expectedHessian ceP (fun x ↦ lossHess ceLoss x 0) = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [expectedHessian_def]
  simp only [ceLossHess_zero, ceP, Fin.sum_univ_three]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

private theorem ceEPRNormMatrix_eigenbasis :
    IsOrthonormalEigenbasis (lossEPRNormMatrix ceP ceLoss 0) ceLam ceV := by
  refine ⟨ceV_ortho, ceV_sum_outerProd, ?_⟩
  rw [lossEPRNormMatrix_def, ceExpectedHessian_eq_one]
  have hinv1 : (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  refine Matrix.ext fun x₁ x₂ ↦ ?_
  rw [eprNormMatrix_apply, Matrix.covariancePseudoInverse_of_posDef Matrix.PosDef.one,
    hinv1, Matrix.one_mulVec, ceLossGrad_zero, ceLossGrad_zero, Matrix.sum_apply]
  simp only [ceP, ceLam, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    Matrix.smul_apply, smul_eq_mul, outerProd_apply]
  have hsq3 : Real.sqrt (1 / 3 * (1 / 3)) = 1 / 3 := by
    rw [← sq, Real.sqrt_sq (by norm_num)]
  rw [hsq3]
  have hr3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  calc
    1 / 3 * (3 * ceV 0 x₁ * (3 * ceV 0 x₂) +
        Real.sqrt 3 * ceV 1 x₁ * (Real.sqrt 3 * ceV 1 x₂))
        = 1 / 3 * (9 * (ceV 0 x₁ * ceV 0 x₂) +
            (Real.sqrt 3 * Real.sqrt 3) * (ceV 1 x₁ * ceV 1 x₂)) := by ring
    _ = 3 * (ceV 0 x₁ * ceV 0 x₂) + 1 * (ceV 1 x₁ * ceV 1 x₂) +
          0 * (ceV 2 x₁ * ceV 2 x₂) := by rw [hr3]; ring

private theorem ceMu1_unit : ceMu1 ⬝ᵥ ceMu1 = 1 := by
  simp only [ceMu1, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, ceV_ortho]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  simp only [h01, h10, ↓reduceIte, mul_zero, add_zero, zero_add, mul_one]
  field_simp [h2ne]
  linarith [h2]

private theorem ceMu2_unit : ceMu2 ⬝ᵥ ceMu2 = 1 := by
  simp only [ceMu2, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, ceV_ortho]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5ne : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  simp only [h01, h10, ↓reduceIte, mul_zero, sub_zero, zero_sub, mul_one]
  field_simp [h5ne]
  linarith [h5]

private theorem cePrecision_eq_diag :
    unitScalarPrecisionMatrix (3 : ℝ) ![4, 5] ![ceMu1, ceMu2] =
      ∑ j : Fin 3, (![9, 6, 3] : Fin 3 → ℝ) j • outerProd (ceV j) := by
  rw [unitScalarPrecisionMatrix_def, ← ceV_sum_outerProd, Finset.smul_sum, Fin.sum_univ_two]
  refine Matrix.ext fun x₁ x₂ ↦ ?_
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, outerProd_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Fin.sum_univ_three, ceMu1, ceMu2, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h5ne : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [h2ne, h5ne]
  rw [h2, h5]
  ring

private theorem ceNonEigenvector_trace :
    (lossEPRNormMatrix ceP ceLoss 0 *
        (unitScalarPrecisionMatrix (3 : ℝ) ![4, 5] ![ceMu1, ceMu2])⁻¹).trace = 1 / 2 := by
  rw [cePrecision_eq_diag, ceEPRNormMatrix_eigenbasis.sum_smul_outerProd_inv
    (by intro j; fin_cases j <;> norm_num), ceEPRNormMatrix_eigenbasis.spectral,
    ceEPRNormMatrix_eigenbasis.sum_smul_outerProd_mul,
    ceEPRNormMatrix_eigenbasis.trace_sum_smul_outerProd]
  simp [ceLam, Fin.sum_univ_three]
  norm_num

private theorem ceEigenvector_trace_ge (c : Fin 2 → Fin 3) {s : Fin 2 → ℝ}
    (hs : ∀ i, s i ^ 2 = 1) :
    (29 / 56 : ℝ) ≤
      (lossEPRNormMatrix ceP ceLoss 0 *
        (unitScalarPrecisionMatrix (3 : ℝ) ![4, 5] (fun i ↦ s i • ceV (c i)))⁻¹).trace := by
  rw [trace_mul_unitScalarPrecisionMatrix_inv_of_signed_eigenvectors ceEPRNormMatrix_eigenbasis
    (by norm_num) (fun i ↦ by fin_cases i <;> norm_num) c hs, discreteScalarEPR_def]
  generalize hc0 : c 0 = a0
  generalize hc1 : c 1 = a1
  fin_cases a0 <;> fin_cases a1 <;>
    simp [ceLam, Fin.sum_univ_three, Finset.sum_filter, Fin.sum_univ_two, hc0, hc1] <;> norm_num

private theorem continuous_unitScalarPrecisionMatrix_inv {n₀ : ℝ} {n : Fin 2 → ℝ}
    (hn₀ : 0 < n₀) (hn : ∀ i, 0 ≤ n i) :
    Continuous (fun μ : Fin 2 → Fin 3 → ℝ ↦ (unitScalarPrecisionMatrix n₀ n μ)⁻¹) := by
  have hcoord : ∀ (i : Fin 2) (x : Fin 3), Continuous (fun μ : Fin 2 → Fin 3 → ℝ ↦ μ i x) :=
    fun i x ↦ (continuous_apply x).comp (continuous_apply i)
  have hA : Continuous (fun μ : Fin 2 → Fin 3 → ℝ ↦ unitScalarPrecisionMatrix n₀ n μ) := by
    refine continuous_matrix fun x₁ x₂ ↦ ?_
    have hfun :
        (fun μ : Fin 2 → Fin 3 → ℝ ↦ unitScalarPrecisionMatrix n₀ n μ x₁ x₂) =
          fun μ ↦ n₀ * (1 : Matrix (Fin 3) (Fin 3) ℝ) x₁ x₂ +
            (n 0 * (μ 0 x₁ * μ 0 x₂) + n 1 * (μ 1 x₁ * μ 1 x₂)) := by
      ext μ
      simp [unitScalarPrecisionMatrix_def, outerProd_apply, Fin.sum_univ_two]
    rw [hfun]
    have h0 : Continuous (fun μ : Fin 2 → Fin 3 → ℝ ↦ n 0 * (μ 0 x₁ * μ 0 x₂)) :=
      continuous_const.mul ((hcoord 0 x₁).mul (hcoord 0 x₂))
    have h1 : Continuous (fun μ : Fin 2 → Fin 3 → ℝ ↦ n 1 * (μ 1 x₁ * μ 1 x₂)) :=
      continuous_const.mul ((hcoord 1 x₁).mul (hcoord 1 x₂))
    exact continuous_const.add (h0.add h1)
  rw [continuous_iff_continuousAt]
  intro μ
  exact (hA.continuousAt).matrix_inv (posDef_unitScalarPrecisionMatrix hn₀ hn μ).det_pos.ne'

private theorem exists_globalMin_ceObj :
    ∃ μStar : Fin 2 → Fin 3 → ℝ,
      (∀ i, μStar i ⬝ᵥ μStar i = 1) ∧
      ∀ μ : Fin 2 → Fin 3 → ℝ, (∀ i, μ i ⬝ᵥ μ i = 1) →
        (lossEPRNormMatrix ceP ceLoss 0 *
            (unitScalarPrecisionMatrix (3 : ℝ) ![4, 5] μStar)⁻¹).trace ≤
          (lossEPRNormMatrix ceP ceLoss 0 *
            (unitScalarPrecisionMatrix (3 : ℝ) ![4, 5] μ)⁻¹).trace := by
  let S : Set (Fin 2 → Fin 3 → ℝ) := {μ | ∀ i, μ i ⬝ᵥ μ i = 1}
  have hcoord : ∀ (i : Fin 2) (x : Fin 3), Continuous (fun μ : Fin 2 → Fin 3 → ℝ ↦ μ i x) :=
    fun i x ↦ (continuous_apply x).comp (continuous_apply i)
  have hS_closed : IsClosed S := by
    have hEq : S = ⋂ i : Fin 2, {μ : Fin 2 → Fin 3 → ℝ | μ i ⬝ᵥ μ i = 1} := by
      ext μ
      simp [S]
    rw [hEq]
    refine isClosed_iInter fun i ↦ isClosed_eq ?_ continuous_const
    have hdot : (fun μ : Fin 2 → Fin 3 → ℝ ↦ μ i ⬝ᵥ μ i) =
        fun μ ↦ μ i 0 * μ i 0 + μ i 1 * μ i 1 + μ i 2 * μ i 2 := by
      ext μ
      simp [dotProduct, Fin.sum_univ_three]
    rw [hdot]
    have hc : ∀ x : Fin 3, Continuous (fun μ : Fin 2 → Fin 3 → ℝ ↦ μ i x * μ i x) := fun x ↦
      (hcoord i x).mul (hcoord i x)
    exact ((hc 0).add (hc 1)).add (hc 2)
  have hS_sub :
      S ⊆ Set.pi Set.univ
        (fun _ : Fin 2 ↦ Set.pi Set.univ (fun _ : Fin 3 ↦ Set.Icc (-1 : ℝ) 1)) := by
    intro μ hμ i _ x _
    have hsq : (μ i x) ^ 2 ≤ 1 := by
      have h1 := hμ i
      have hle : μ i x * μ i x ≤ ∑ y : Fin 3, μ i y * μ i y :=
        Finset.single_le_sum (fun y _ ↦ mul_self_nonneg (μ i y)) (Finset.mem_univ x)
      rw [sq]
      exact hle.trans_eq h1
    constructor <;> nlinarith
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
      hS_closed hS_sub
  have hS_nonempty : S.Nonempty := ⟨![ceMu1, ceMu2], fun i ↦ by
    fin_cases i
    · exact ceMu1_unit
    · exact ceMu2_unit⟩
  have hcont :
      Continuous (fun μ : Fin 2 → Fin 3 → ℝ ↦
        (lossEPRNormMatrix ceP ceLoss 0 *
          (unitScalarPrecisionMatrix (3 : ℝ) ![4, 5] μ)⁻¹).trace) := by
    have hinv := continuous_unitScalarPrecisionMatrix_inv (n₀ := (3 : ℝ)) (n := ![4, 5])
      (by norm_num) (fun i ↦ by fin_cases i <;> norm_num)
    exact (continuous_const.matrix_mul hinv).matrix_trace
  obtain ⟨μStar, hμStarS, hmin⟩ := hS_compact.exists_isMinOn hS_nonempty hcont.continuousOn
  exact ⟨μStar, hμStarS, fun μ hμ ↦ hmin hμ⟩

/-- Standing-hypothesis non-vacuity witness: there exist a strictly positive distribution on
`Fin 3`, a `C²` globally Lipschitz loss on `ℝ²` with a unique global risk minimizer `θStar`,
positive definite expected Hessian, strictly decreasing nonnegative eigenvalues of the EPR norm
matrix, and distinct positive natural sample sizes. -/
theorem exists_theorem3_standing_hypotheses_witness :
    ∃ (P : Fin 3 → ℝ) (l : Fin 3 → (Fin 2 → ℝ) → ℝ) (θStar : Fin 2 → ℝ)
      (lam : Fin 3 → ℝ) (v : Fin 3 → Fin 3 → ℝ) (n₀ : ℕ) (n : Fin 2 → ℕ),
      IsPosDistribution P ∧
      (∀ x, ContDiff ℝ 2 (l x)) ∧
      (∀ x, ∃ K : NNReal, LipschitzWith K (l x)) ∧
      (∀ θ, θ ≠ θStar → popRisk P l θStar < popRisk P l θ) ∧
      (expectedHessian P (fun x ↦ lossHess l x θStar)).PosDef ∧
      IsOrthonormalEigenbasis (lossEPRNormMatrix P l θStar) lam v ∧
      StrictAnti lam ∧
      (∀ j, 0 ≤ lam j) ∧
      0 < n₀ ∧ (∀ i, 0 < n i) ∧ n 0 ≠ n 1 ∧ n₀ ≠ n 0 ∧ n₀ ≠ n 1 := by
  refine ⟨ceP, ceLoss, 0, ceLam, ceV, 3, ![4, 5],
    ceP_isPos, ceLoss_contDiff, ceLoss_lipschitz, cePopRisk_strict_min, ?_,
    ceEPRNormMatrix_eigenbasis, ceLam_strictAnti, ?_, by omega, ?_, by simp, by simp, by simp⟩
  · rw [ceExpectedHessian_eq_one]
    exact Matrix.PosDef.one
  · intro j
    fin_cases j <;> norm_num [ceLam]
  · intro i
    fin_cases i <;> simp

/-- Quantitative ERM-realizable counterexample to global eigenvector optimality on `Fin 3` with
`D = 2`, `k = 2`, and distinct positive natural sample sizes `n₀ = 3, n₁ = 4, n₂ = 5`: there
exists a unit-norm tuple `μ` achieving trace objective `1 / 2`, whereas every signed eigenvector
allocation achieves at least `29 / 56 > 1 / 2`, so no signed eigenvector tuple is optimal. -/
theorem exists_theorem3_strict_counterexample :
    ∃ (P : Fin 3 → ℝ) (l : Fin 3 → (Fin 2 → ℝ) → ℝ) (θStar : Fin 2 → ℝ)
      (lam : Fin 3 → ℝ) (v : Fin 3 → Fin 3 → ℝ) (μ : Fin 2 → Fin 3 → ℝ),
      IsPosDistribution P ∧
      (∀ x, ContDiff ℝ 2 (l x)) ∧
      (∀ x, ∃ K : NNReal, LipschitzWith K (l x)) ∧
      (∀ θ, θ ≠ θStar → popRisk P l θStar < popRisk P l θ) ∧
      (expectedHessian P (fun x ↦ lossHess l x θStar)).PosDef ∧
      IsOrthonormalEigenbasis (lossEPRNormMatrix P l θStar) lam v ∧
      StrictAnti lam ∧
      (∀ j, 0 ≤ lam j) ∧
      (∀ i, μ i ⬝ᵥ μ i = 1) ∧
      (lossEPRNormMatrix P l θStar *
          (unitScalarPrecisionMatrix (3 : ℝ) ![4, 5] μ)⁻¹).trace = 1 / 2 ∧
      (∀ (c : Fin 2 → Fin 3) (s : Fin 2 → ℝ), (∀ i, s i ^ 2 = 1) →
        (29 / 56 : ℝ) ≤ (lossEPRNormMatrix P l θStar *
          (unitScalarPrecisionMatrix (3 : ℝ) ![4, 5] (fun i ↦ s i • v (c i)))⁻¹).trace) ∧
      (∀ (c : Fin 2 → Fin 3) (s : Fin 2 → ℝ), (∀ i, s i ^ 2 = 1) →
        (lossEPRNormMatrix P l θStar *
            (unitScalarPrecisionMatrix (3 : ℝ) ![4, 5] μ)⁻¹).trace <
          (lossEPRNormMatrix P l θStar *
            (unitScalarPrecisionMatrix (3 : ℝ) ![4, 5] (fun i ↦ s i • v (c i)))⁻¹).trace) := by
  refine ⟨ceP, ceLoss, 0, ceLam, ceV, ![ceMu1, ceMu2],
    ceP_isPos, ceLoss_contDiff, ceLoss_lipschitz, cePopRisk_strict_min,
    by rw [ceExpectedHessian_eq_one]; exact Matrix.PosDef.one,
    ceEPRNormMatrix_eigenbasis, ceLam_strictAnti,
    fun j ↦ by fin_cases j <;> norm_num [ceLam],
    fun i ↦ by
      fin_cases i
      · exact ceMu1_unit
      · exact ceMu2_unit,
    ceNonEigenvector_trace,
    fun c s hs ↦ ceEigenvector_trace_ge c hs,
    fun c s hs ↦ by
      rw [ceNonEigenvector_trace]
      linarith [ceEigenvector_trace_ge c hs]⟩

/-- Exact refutation of global eigenvector optimality under all standing and local hypotheses of
the ERM distributed learning model: on `Fin 3` with `D = 2`, `k = 2`, and distinct positive
natural sample sizes `n₀ = 3, n₁ = 4, n₂ = 5`, the continuous unit-sphere objective attains a
global minimum strictly below the best signed eigenvector allocation (`1/2 < 29/56`), so no
global minimizer can consist solely of eigenvectors of the EPR norm matrix. -/
theorem refute_theorem3_eigenvector_optimality :
    ¬ (∀ (P : Fin 3 → ℝ) (l : Fin 3 → (Fin 2 → ℝ) → ℝ) (θStar : Fin 2 → ℝ)
      (lam : Fin 3 → ℝ) (v : Fin 3 → Fin 3 → ℝ) (n₀ : ℕ) (n : Fin 2 → ℕ),
      IsPosDistribution P →
      (∀ x, ContDiff ℝ 2 (l x)) →
      (∀ x, ∃ K : NNReal, LipschitzWith K (l x)) →
      (∀ θ, θ ≠ θStar → popRisk P l θStar < popRisk P l θ) →
      (expectedHessian P (fun x ↦ lossHess l x θStar)).PosDef →
      IsOrthonormalEigenbasis (lossEPRNormMatrix P l θStar) lam v →
      StrictAnti lam →
      (∀ j, 0 ≤ lam j) →
      0 < n₀ →
      (∀ i, 0 < n i) →
      n 0 ≠ n 1 →
      n₀ ≠ n 0 →
      n₀ ≠ n 1 →
      ∀ (μStar : Fin 2 → Fin 3 → ℝ),
        (∀ i, μStar i ⬝ᵥ μStar i = 1) →
        (∀ μ : Fin 2 → Fin 3 → ℝ, (∀ i, μ i ⬝ᵥ μ i = 1) →
          (lossEPRNormMatrix P l θStar *
              (unitScalarPrecisionMatrix (n₀ : ℝ) (fun i ↦ (n i : ℝ)) μStar)⁻¹).trace ≤
            (lossEPRNormMatrix P l θStar *
              (unitScalarPrecisionMatrix (n₀ : ℝ) (fun i ↦ (n i : ℝ)) μ)⁻¹).trace) →
        ∀ i, ∃ j : Fin 3, μStar i = v j ∨ μStar i = -v j) := by
  intro hThm
  obtain ⟨μStar, hμStar_unit, hμStar_min⟩ := exists_globalMin_ceObj
  have hcast : (fun i : Fin 2 ↦ ((![4, 5] : Fin 2 → ℕ) i : ℝ)) = ![4, 5] := by
    ext i
    fin_cases i <;> norm_num
  have hmin_cast :
      ∀ μ : Fin 2 → Fin 3 → ℝ, (∀ i, μ i ⬝ᵥ μ i = 1) →
        (lossEPRNormMatrix ceP ceLoss 0 *
            (unitScalarPrecisionMatrix ((3 : ℕ) : ℝ) (fun i ↦ ((![4, 5] : Fin 2 → ℕ) i : ℝ))
              μStar)⁻¹).trace ≤
          (lossEPRNormMatrix ceP ceLoss 0 *
            (unitScalarPrecisionMatrix ((3 : ℕ) : ℝ) (fun i ↦ ((![4, 5] : Fin 2 → ℕ) i : ℝ))
              μ)⁻¹).trace := by
    simpa [hcast] using hμStar_min
  have heig :=
    hThm ceP ceLoss 0 ceLam ceV 3 ![4, 5]
      ceP_isPos ceLoss_contDiff ceLoss_lipschitz cePopRisk_strict_min
      (by rw [ceExpectedHessian_eq_one]; exact Matrix.PosDef.one)
      ceEPRNormMatrix_eigenbasis ceLam_strictAnti
      (fun j ↦ by fin_cases j <;> norm_num [ceLam])
      (by omega) (fun i ↦ by fin_cases i <;> simp) (by simp) (by simp) (by simp)
      μStar hμStar_unit hmin_cast
  choose c hc using heig
  let s : Fin 2 → ℝ := fun i ↦ if μStar i = ceV (c i) then 1 else -1
  have hs : ∀ i, s i ^ 2 = 1 := by
    intro i
    dsimp only [s]
    split_ifs <;> norm_num
  have hμStar_eq : μStar = fun i ↦ s i • ceV (c i) := by
    ext i x
    dsimp only [s]
    rcases hc i with hpos | hneg
    · simp [hpos]
    · split_ifs with h
      · simp [h]
      · simp [hneg]
  have hlower : (29 / 56 : ℝ) ≤
      (lossEPRNormMatrix ceP ceLoss 0 *
        (unitScalarPrecisionMatrix (3 : ℝ) ![4, 5] μStar)⁻¹).trace := by
    rw [hμStar_eq]
    exact ceEigenvector_trace_ge c hs
  have hupper :
      (lossEPRNormMatrix ceP ceLoss 0 *
        (unitScalarPrecisionMatrix (3 : ℝ) ![4, 5] μStar)⁻¹).trace ≤ 1 / 2 := by
    rw [← ceNonEigenvector_trace]
    exact hμStar_min ![ceMu1, ceMu2] fun i ↦ by
      fin_cases i
      · exact ceMu1_unit
      · exact ceMu2_unit
  linarith

end CounterexampleRefutation

end Papers.arxiv_2205_06515
