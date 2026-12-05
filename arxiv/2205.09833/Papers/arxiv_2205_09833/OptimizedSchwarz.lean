module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Taghibakhshi, Nicolas Nytko,
Tareq Zaman, Scott MacLachlan, Luke Olson, Matthew West, "Learning Interface Conditions
in Domain Decomposition Solvers", arXiv:2205.09833 (v1), https://arxiv.org/abs/2205.09833.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.LinearAlgebra.Matrix.DiagDominant

/-!
# Optimized Restricted Additive Schwarz (ORAS) Preconditioners

Formalization of non-overlapping subdomain decompositions, recursive `δ`-overlap expansion,
restricted additive Schwarz (RAS), optimized restricted additive Schwarz (ORAS), interface
boundary sparsity constraints, stationary error-propagation identities, and a concrete 4-node grid
witness from Sections 2–3 of Taghibakhshi et al., *Learning Interface Conditions in Domain
Decomposition Solvers* (`arXiv:2205.09833v1`), under standard Lean axioms.

## Main declarations

- **Partitions & overlap**: `IsNonOverlappingPartition`,
  `IsNonOverlappingPartition.existsUnique_mem`, `IsNonOverlappingPartition.card_sum`,
  `overlapSubdomain`, `overlapSubdomain_zero`, `overlapSubdomain_succ`,
  `subset_overlapSubdomain_succ`, `subset_overlapSubdomain`, `overlapSubdomain_mono`,
  `biUnion_overlapSubdomain_eq_univ`.
- **Restrictions, Galerkin submatrices & RAS**: `subdomainRestriction`,
  `subdomainRestriction_mul_transpose`, `modifiedSubdomainRestriction`,
  `modifiedSubdomainRestriction_self`,
  `transpose_modifiedSubdomainRestriction_mul_subdomainRestriction`, `subdomainGalerkinMatrix`,
  `subdomainGalerkinMatrix_eq_submatrix`, `isSymm_subdomainGalerkinMatrix`,
  `posDef_subdomainGalerkinMatrix`,
  `sum_transpose_modifiedSubdomainRestriction_mul_subdomainRestriction`,
  `sum_transpose_modifiedSubdomainRestriction_mul_overlapSubdomain`, `rasPreconditioner`,
  `rasPreconditioner_zero`, `posDef_rasPreconditioner_zero`.
- **ORAS, boundary sparsity & stationary iteration**: `subdomainBoundaryNodes`,
  `mem_subdomainBoundaryNodes`, `IsInterfaceBoundaryMatrix`, `isInterfaceBoundaryMatrix_zero`,
  `IsInterfaceBoundaryMatrix.add`, `IsInterfaceBoundaryMatrix.smul`, `orasSubdomainMatrix`,
  `orasSubdomainMatrix_zero_right`, `posDef_orasSubdomainMatrix`, `orasPreconditioner`,
  `orasPreconditioner_zero_interface`, `orasErrorPropagation`, `orasStationaryStep`,
  `orasStationaryStep_eq_add_mulVec_sub`, `orasStationaryStep_fixed_of_mulVec_eq`,
  `orasStationaryStep_iterate_sub_of_mulVec_eq`, `orasStationaryStep_iterate_zero_rhs`.
- **Concrete witness**: `exists_nonOverlappingPartition_oras_witness`.

## Source correspondence

- `paper-oras-neurips.tex` (`arXiv:2205.09833v1`):
  - Section 2, lines 271–278: `IsNonOverlappingPartition`,
    `overlapSubdomain`, `subdomainRestriction`, `modifiedSubdomainRestriction`,
    `subdomainGalerkinMatrix` (note: line 277 has a transpose typo `(R_i^\delta)ᵀ A R_i^\delta`,
    whereas line 271 and Eq. (2) line 275 use `R_i^\delta A (R_i^\delta)ᵀ`), `rasPreconditioner`.
  - Section 2, lines 279–308, , :
    `subdomainBoundaryNodes`, `IsInterfaceBoundaryMatrix`, `orasSubdomainMatrix`,
    `orasPreconditioner`, `orasPreconditioner_zero_interface`.
  - Section 3, lines 318, 338, 350: `orasErrorPropagation`,
    `orasStationaryStep`, `orasStationaryStep_iterate_zero_rhs`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_09833

open Matrix

/-! ### 1. Non-Overlapping Subdomain Partition & Recursive Overlap Expansion -/

section Partition
variable {D S : Type*} [Fintype D] [DecidableEq D] [Fintype S]

/-- A partition `D0 : S → Finset D` of degrees of freedom `D` is non-overlapping if distinct
subdomains are pairwise disjoint and their union covers `D`. -/
def IsNonOverlappingPartition (D0 : S → Finset D) : Prop :=
  (∀ i j, i ≠ j → Disjoint (D0 i) (D0 j)) ∧ Finset.univ.biUnion D0 = Finset.univ

/-- Definitional expansion of `IsNonOverlappingPartition`. -/
theorem isNonOverlappingPartition_def (D0 : S → Finset D) :
    IsNonOverlappingPartition D0 ↔
      (∀ i j, i ≠ j → Disjoint (D0 i) (D0 j)) ∧ Finset.univ.biUnion D0 = Finset.univ := Iff.rfl

/-- Characterization of `IsNonOverlappingPartition`. -/
@[simp, grind =]
theorem isNonOverlappingPartition_iff (D0 : S → Finset D) :
    IsNonOverlappingPartition D0 ↔
      (∀ i j, i ≠ j → Disjoint (D0 i) (D0 j)) ∧ Finset.univ.biUnion D0 = Finset.univ := Iff.rfl

/-- Every degree of freedom `k : D` belongs to a unique subdomain of `D0`. -/
theorem IsNonOverlappingPartition.existsUnique_mem {D0 : S → Finset D}
    (h : IsNonOverlappingPartition D0) (k : D) : ∃! i : S, k ∈ D0 i := by
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (h.2.symm ▸ Finset.mem_univ k)
  exact ⟨i, hi, fun j hj ↦ by_contra fun hji ↦ Finset.disjoint_left.mp (h.1 j i hji) hj hi⟩

/-- The sum of subdomain cardinalities equals `Fintype.card D` for a non-overlapping partition. -/
theorem IsNonOverlappingPartition.card_sum {D0 : S → Finset D}
    (h : IsNonOverlappingPartition D0) : ∑ i : S, (D0 i).card = Fintype.card D := by
  rw [← Finset.card_biUnion (fun i _ j _ hij ↦ h.1 i j hij), h.2, Finset.card_univ]

end Partition

section Overlap
variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Recursive `δ`-overlap subdomain expansion `D_i^\delta` defined from `A : Matrix D D ℝ` by
`D_i^0 = U` and `D_i^{\delta+1} = D_i^\delta ∪ {j | ∃ k ∈ D_i^\delta, A k j ≠ 0}`. -/
noncomputable def overlapSubdomain (A : Matrix D D ℝ) (U : Finset D) : ℕ → Finset D
  | 0 => U
  | δ + 1 =>
    overlapSubdomain A U δ ∪
      Finset.univ.filter (fun j ↦ ∃ k ∈ overlapSubdomain A U δ, A k j ≠ 0)

/-- Base case `δ = 0` of `overlapSubdomain`. -/
@[simp, grind =]
theorem overlapSubdomain_zero (A : Matrix D D ℝ) (U : Finset D) :
    overlapSubdomain A U 0 = U := by rfl

/-- Recursive step `δ + 1` of `overlapSubdomain`. -/
theorem overlapSubdomain_succ (A : Matrix D D ℝ) (U : Finset D) (δ : ℕ) :
    overlapSubdomain A U (δ + 1) =
      overlapSubdomain A U δ ∪
        Finset.univ.filter (fun j ↦ ∃ k ∈ overlapSubdomain A U δ, A k j ≠ 0) := by rfl

/-- One step of overlap expansion preserves membership (`D_i^\delta ⊆ D_i^{\delta+1}`). -/
theorem subset_overlapSubdomain_succ (A : Matrix D D ℝ) (U : Finset D) (δ : ℕ) :
    overlapSubdomain A U δ ⊆ overlapSubdomain A U (δ + 1) := by
  rw [overlapSubdomain_succ]; exact Finset.subset_union_left

/-- The initial subdomain is contained in every overlap level (`U ⊆ overlapSubdomain A U δ`). -/
theorem subset_overlapSubdomain (A : Matrix D D ℝ) (U : Finset D) (δ : ℕ) :
    U ⊆ overlapSubdomain A U δ := by
  induction δ with
  | zero => exact Finset.Subset.rfl
  | succ δ ih => exact ih.trans (subset_overlapSubdomain_succ A U δ)

/-- Monotonicity of `overlapSubdomain` in both the initial set `U` and overlap depth `δ`. -/
theorem overlapSubdomain_mono (A : Matrix D D ℝ) {U₁ U₂ : Finset D} (hU : U₁ ⊆ U₂)
    {δ₁ δ₂ : ℕ} (hδ : δ₁ ≤ δ₂) : overlapSubdomain A U₁ δ₁ ⊆ overlapSubdomain A U₂ δ₂ := by
  have hmono_U : ∀ δ, overlapSubdomain A U₁ δ ⊆ overlapSubdomain A U₂ δ := fun δ ↦ by
    induction δ with
    | zero => simpa using hU
    | succ δ ih =>
      intro j hj
      rw [overlapSubdomain_succ, Finset.mem_union, Finset.mem_filter] at hj ⊢
      exact hj.elim (fun h ↦ Or.inl (ih h)) fun ⟨_, k, hk, hAkj⟩ ↦
        Or.inr ⟨Finset.mem_univ j, k, ih hk, hAkj⟩
  have hmono_delta : ∀ {d₁ d₂}, d₁ ≤ d₂ →
      overlapSubdomain A U₂ d₁ ⊆ overlapSubdomain A U₂ d₂ := fun hd ↦ by
    induction hd with
    | refl => exact Finset.Subset.rfl
    | @step m _ ih => exact ih.trans (subset_overlapSubdomain_succ A U₂ m)
  exact (hmono_U δ₁).trans (hmono_delta hδ)

end Overlap

/-- Overlapping subdomains generated from a non-overlapping partition cover all of `D`. -/
theorem biUnion_overlapSubdomain_eq_univ {D S : Type*} [Fintype D] [DecidableEq D] [Fintype S]
    (A : Matrix D D ℝ) {D0 : S → Finset D} (hpart : IsNonOverlappingPartition D0) (δ : ℕ) :
    Finset.univ.biUnion (fun i ↦ overlapSubdomain A (D0 i) δ) = Finset.univ := by
  rw [Finset.eq_univ_iff_forall]
  intro k
  obtain ⟨i, hi, _⟩ := hpart.existsUnique_mem k
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, subset_overlapSubdomain A (D0 i) δ hi⟩

/-! ### 2. Restriction Operators, Galerkin Submatrices, and RAS Preconditioner -/

section Restrictions
variable {D : Type*} [DecidableEq D]

/-- Standard restriction matrix `R_i^\delta : Matrix U D ℝ` sending `x : D → ℝ` to its entries
on `U : Finset D`. -/
def subdomainRestriction (U : Finset D) : Matrix U D ℝ :=
  Matrix.of fun (u : U) (j : D) ↦ if (u : D) = j then 1 else 0

/-- Definitional expansion of `subdomainRestriction`. -/
theorem subdomainRestriction_def (U : Finset D) :
    subdomainRestriction U =
      Matrix.of fun (u : U) (j : D) ↦ if (u : D) = j then 1 else 0 := by rfl

/-- Entry formula for `subdomainRestriction`. -/
@[simp, grind =]
theorem subdomainRestriction_apply (U : Finset D) (u : U) (j : D) :
    subdomainRestriction U u j = if (u : D) = j then 1 else 0 := by rfl

/-- Modified RAS restriction matrix `\tilde{R}_i^\delta : Matrix U D ℝ` retaining nonzero
entries only on the non-overlapping core `D0 ⊆ U`. -/
def modifiedSubdomainRestriction (D0 U : Finset D) : Matrix U D ℝ :=
  Matrix.of fun (u : U) (j : D) ↦ if (u : D) = j ∧ j ∈ D0 then 1 else 0

/-- Definitional expansion of `modifiedSubdomainRestriction`. -/
theorem modifiedSubdomainRestriction_def (D0 U : Finset D) :
    modifiedSubdomainRestriction D0 U =
      Matrix.of fun (u : U) (j : D) ↦ if (u : D) = j ∧ j ∈ D0 then 1 else 0 := by rfl

/-- Entry formula for `modifiedSubdomainRestriction`. -/
@[simp, grind =]
theorem modifiedSubdomainRestriction_apply (D0 U : Finset D) (u : U) (j : D) :
    modifiedSubdomainRestriction D0 U u j = if (u : D) = j ∧ j ∈ D0 then 1 else 0 := by rfl

/-- At zero overlap (`U = D0`), the modified restriction coincides with `subdomainRestriction`. -/
@[simp, grind =]
theorem modifiedSubdomainRestriction_self (D0 : Finset D) :
    modifiedSubdomainRestriction D0 D0 = subdomainRestriction D0 := by
  ext u j
  by_cases huj : (u : D) = j
  · simp [huj, huj ▸ u.2]
  · simp [huj]

/-- When `D0 ⊆ U`, `(\tilde{R}_i^\delta)ᵀ * R_i^\delta` equals the diagonal indicator of `D0`. -/
theorem transpose_modifiedSubdomainRestriction_mul_subdomainRestriction
    (D0 U : Finset D) (h : D0 ⊆ U) :
    (modifiedSubdomainRestriction D0 U)ᵀ * subdomainRestriction U =
      Matrix.diagonal (fun j : D ↦ if j ∈ D0 then 1 else 0) := by
  ext j k
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  simp only [transpose_apply, modifiedSubdomainRestriction_apply, subdomainRestriction_apply]
  by_cases hj : j ∈ D0
  · let uj : U := ⟨j, h hj⟩
    rw [Finset.sum_eq_single uj]
    · by_cases hjk : j = k <;> simp [uj, hj, hjk]
    · intro u _ huj; simp [show (u : D) ≠ j from fun hval ↦ huj (Subtype.ext hval)]
    · simp
  · simp [hj]

end Restrictions

section Galerkin
variable {D : Type*} [Fintype D] [DecidableEq D]

/-- `R_i * R_iᵀ = 1` on every subdomain `U : Finset D`. -/
@[simp, grind =]
theorem subdomainRestriction_mul_transpose (U : Finset D) :
    subdomainRestriction U * (subdomainRestriction U)ᵀ = 1 := by
  ext u v
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [transpose_apply, subdomainRestriction_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (u : D)]
  · by_cases huv : u = v
    · subst huv; simp
    · simp [huv, show (v : D) ≠ (u : D) from fun h ↦ huv (Subtype.ext h.symm)]
  · intro j _ hju; simp [Ne.symm hju]
  · simp

/-- Subdomain Galerkin stiffness matrix `A_i^\delta = R_i^\delta * A * (R_i^\delta)ᵀ`.
Note that the prose immediately following the RAS definition in `paper-oras-neurips.tex` contains
a transpose typo `(R_i^\delta)ᵀ A R_i^\delta`, whereas the preceding restriction definition and
the RAS preconditioner formula both use `R_i^\delta A (R_i^\delta)ᵀ`. -/
def subdomainGalerkinMatrix (A : Matrix D D ℝ) (U : Finset D) : Matrix U U ℝ :=
  subdomainRestriction U * A * (subdomainRestriction U)ᵀ

/-- Definitional expansion of `subdomainGalerkinMatrix`. -/
theorem subdomainGalerkinMatrix_def (A : Matrix D D ℝ) (U : Finset D) :
    subdomainGalerkinMatrix A U = subdomainRestriction U * A * (subdomainRestriction U)ᵀ := by rfl

/-- Entry formula `(R_U A R_Uᵀ)_{u v} = A_{u v}` for `subdomainGalerkinMatrix`. -/
@[simp, grind =]
theorem subdomainGalerkinMatrix_apply (A : Matrix D D ℝ) (U : Finset D) (u v : U) :
    subdomainGalerkinMatrix A U u v = A u v := by
  rw [subdomainGalerkinMatrix_def, Matrix.mul_apply]
  have hrow : ∀ k : D, (subdomainRestriction U * A) u k = A u k := fun k ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single (u : D)]
    · simp
    · intro l _ hlu; simp [Ne.symm hlu]
    · simp
  simp_rw [hrow, transpose_apply, subdomainRestriction_apply]
  rw [Finset.sum_eq_single (v : D)]
  · simp
  · intro k _ hkv; simp [Ne.symm hkv]
  · simp

/-- `subdomainGalerkinMatrix A U` equals the principal submatrix of `A` on `U`. -/
theorem subdomainGalerkinMatrix_eq_submatrix (A : Matrix D D ℝ) (U : Finset D) :
    subdomainGalerkinMatrix A U = A.submatrix Subtype.val Subtype.val := by
  ext u v; exact subdomainGalerkinMatrix_apply A U u v

/-- Symmetry preservation for `subdomainGalerkinMatrix`. -/
theorem isSymm_subdomainGalerkinMatrix {A : Matrix D D ℝ} (hA : A.IsSymm) (U : Finset D) :
    (subdomainGalerkinMatrix A U).IsSymm := by
  rw [subdomainGalerkinMatrix_eq_submatrix]; exact hA.submatrix Subtype.val

/-- Positive-definiteness preservation for `subdomainGalerkinMatrix`. -/
theorem posDef_subdomainGalerkinMatrix {A : Matrix D D ℝ} (hA : A.PosDef) (U : Finset D) :
    (subdomainGalerkinMatrix A U).PosDef := by
  rw [subdomainGalerkinMatrix_eq_submatrix]; exact hA.submatrix Subtype.val_injective

private lemma ras_term_congr (A : Matrix D D ℝ) (D0 : Finset D) {U V : Finset D} (h : U = V) :
    (modifiedSubdomainRestriction D0 U)ᵀ * (subdomainGalerkinMatrix A U)⁻¹ *
        subdomainRestriction U =
      (modifiedSubdomainRestriction D0 V)ᵀ * (subdomainGalerkinMatrix A V)⁻¹ *
        subdomainRestriction V := by
  subst h; rfl

end Galerkin

section RAS
variable {D S : Type*} [Fintype D] [DecidableEq D] [Fintype S]

/-- **RAS partition of unity**: for any non-overlapping partition `D0` and overlapping family `U`
satisfying `D0 i ⊆ U i`, `∑ i, (\tilde{R}_i)ᵀ * R_i = 1`. -/
theorem sum_transpose_modifiedSubdomainRestriction_mul_subdomainRestriction
    {D0 U : S → Finset D} (hpart : IsNonOverlappingPartition D0) (hsub : ∀ i, D0 i ⊆ U i) :
    ∑ i : S, (modifiedSubdomainRestriction (D0 i) (U i))ᵀ * subdomainRestriction (U i) =
      (1 : Matrix D D ℝ) := by
  simp_rw [fun i ↦ transpose_modifiedSubdomainRestriction_mul_subdomainRestriction (D0 i) (U i)
    (hsub i)]
  ext j k
  rw [Matrix.sum_apply, Matrix.one_apply]
  by_cases hjk : j = k
  · subst hjk
    simp only [Matrix.diagonal_apply_eq, ↓reduceIte]
    obtain ⟨i₀, hi₀, huniq⟩ := hpart.existsUnique_mem j
    rw [Finset.sum_eq_single i₀]
    · simp [hi₀]
    · intro i _ hi; simp [show j ∉ D0 i from fun hm ↦ hi (huniq i hm)]
    · simp
  · simp [hjk]

/-- Partition of unity for recursive overlap subdomains `overlapSubdomain A (D0 i) δ`. -/
theorem sum_transpose_modifiedSubdomainRestriction_mul_overlapSubdomain
    (A : Matrix D D ℝ) {D0 : S → Finset D} (hpart : IsNonOverlappingPartition D0) (δ : ℕ) :
    ∑ i : S,
        (modifiedSubdomainRestriction (D0 i) (overlapSubdomain A (D0 i) δ))ᵀ *
          subdomainRestriction (overlapSubdomain A (D0 i) δ) =
      (1 : Matrix D D ℝ) :=
  sum_transpose_modifiedSubdomainRestriction_mul_subdomainRestriction hpart
    (fun i ↦ subset_overlapSubdomain A (D0 i) δ)

/-- The conventional Restricted Additive Schwarz (RAS) preconditioner
`M_{RAS} = ∑ i, (\tilde{R}_i^\delta)ᵀ (A_i^\delta)⁻¹ R_i^\delta`. -/
noncomputable def rasPreconditioner (A : Matrix D D ℝ) (D0 : S → Finset D) (δ : ℕ) :
    Matrix D D ℝ :=
  ∑ i : S,
    (modifiedSubdomainRestriction (D0 i) (overlapSubdomain A (D0 i) δ))ᵀ *
      (subdomainGalerkinMatrix A (overlapSubdomain A (D0 i) δ))⁻¹ *
        subdomainRestriction (overlapSubdomain A (D0 i) δ)

/-- Definitional expansion of `rasPreconditioner`. -/
theorem rasPreconditioner_def (A : Matrix D D ℝ) (D0 : S → Finset D) (δ : ℕ) :
    rasPreconditioner A D0 δ =
      ∑ i : S,
        (modifiedSubdomainRestriction (D0 i) (overlapSubdomain A (D0 i) δ))ᵀ *
          (subdomainGalerkinMatrix A (overlapSubdomain A (D0 i) δ))⁻¹ *
            subdomainRestriction (overlapSubdomain A (D0 i) δ) := by rfl

/-- At zero overlap `δ = 0`, `rasPreconditioner` reduces to the block-Jacobi additive Schwarz
preconditioner `∑ i, (R_i^0)ᵀ (A_i^0)⁻¹ R_i^0`. -/
theorem rasPreconditioner_zero (A : Matrix D D ℝ) (D0 : S → Finset D) :
    rasPreconditioner A D0 0 =
      ∑ i : S,
        (subdomainRestriction (D0 i))ᵀ * (subdomainGalerkinMatrix A (D0 i))⁻¹ *
          subdomainRestriction (D0 i) := by
  rw [rasPreconditioner_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ras_term_congr A (D0 i) (overlapSubdomain_zero A (D0 i)), modifiedSubdomainRestriction_self]

/-- For symmetric positive definite `A` and any non-overlapping partition `D0`, the zero-overlap
RAS preconditioner `rasPreconditioner A D0 0` is positive definite. -/
theorem posDef_rasPreconditioner_zero {A : Matrix D D ℝ} (hA : A.PosDef) {D0 : S → Finset D}
    (hpart : IsNonOverlappingPartition D0) : (rasPreconditioner A D0 0).PosDef := by
  rw [rasPreconditioner_zero]
  have hterm_psd : ∀ i : S,
      ((subdomainRestriction (D0 i))ᵀ * (subdomainGalerkinMatrix A (D0 i))⁻¹ *
        subdomainRestriction (D0 i)).PosSemidef := fun i ↦ by
    simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
      (posDef_subdomainGalerkinMatrix hA (D0 i)).inv.posSemidef.conjTranspose_mul_mul_same
        (subdomainRestriction (D0 i))
  have hsum_psd : (∑ i : S, (subdomainRestriction (D0 i))ᵀ *
      (subdomainGalerkinMatrix A (D0 i))⁻¹ * subdomainRestriction (D0 i)).PosSemidef :=
    posSemidef_sum Finset.univ fun i _ ↦ hterm_psd i
  refine PosDef.of_dotProduct_mulVec_pos hsum_psd.isHermitian fun x hx ↦ ?_
  rw [star_trivial, sum_mulVec, dotProduct_sum]
  obtain ⟨k, hxk⟩ := Function.ne_iff.mp hx
  obtain ⟨i₀, hi₀, _⟩ := hpart.existsUnique_mem k
  have hRx_ne : subdomainRestriction (D0 i₀) *ᵥ x ≠ 0 := by
    intro h0
    have hk0 := congr_fun h0 ⟨k, hi₀⟩
    rw [mulVec, dotProduct, Finset.sum_eq_single k] at hk0
    · simp only [subdomainRestriction_apply, ↓reduceIte, one_mul, Pi.zero_apply] at hk0
      exact hxk hk0
    · intro j _ hjk; simp [Ne.symm hjk]
    · simp
  have hterm_pos : 0 < dotProduct x
      (((subdomainRestriction (D0 i₀))ᵀ * (subdomainGalerkinMatrix A (D0 i₀))⁻¹ *
        subdomainRestriction (D0 i₀)) *ᵥ x) := by
    have hpd := (posDef_subdomainGalerkinMatrix hA (D0 i₀)).inv.dotProduct_mulVec_pos hRx_ne
    simpa only [star_trivial, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_transpose] using hpd
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, hterm_pos⟩
  simpa only [star_trivial] using (hterm_psd i).dotProduct_mulVec_nonneg x

end RAS

/-! ### 3. Interface Boundary Sparsity, ORAS Preconditioner, and Error Propagation -/

section BoundaryAndIteration
variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Nodes of subdomain `U` that are not on `globalBoundary` and are adjacent in `A` to at least
one node outside `U`. -/
noncomputable def subdomainBoundaryNodes (A : Matrix D D ℝ) (globalBoundary U : Finset D) :
    Finset U :=
  Finset.univ.filter (fun u : U ↦
    (u : D) ∉ globalBoundary ∧ ∃ j : D, j ∉ U ∧ (A (u : D) j ≠ 0 ∨ A j (u : D) ≠ 0))

/-- Definitional expansion of `subdomainBoundaryNodes`. -/
theorem subdomainBoundaryNodes_def (A : Matrix D D ℝ) (globalBoundary U : Finset D) :
    subdomainBoundaryNodes A globalBoundary U =
      Finset.univ.filter (fun u : U ↦
        (u : D) ∉ globalBoundary ∧
          ∃ j : D, j ∉ U ∧ (A (u : D) j ≠ 0 ∨ A j (u : D) ≠ 0)) := by rfl

/-- Membership characterization for `subdomainBoundaryNodes`. -/
@[simp, grind =]
theorem mem_subdomainBoundaryNodes (A : Matrix D D ℝ) (globalBoundary U : Finset D) (u : U) :
    u ∈ subdomainBoundaryNodes A globalBoundary U ↔
      (u : D) ∉ globalBoundary ∧ ∃ j : D, j ∉ U ∧ (A (u : D) j ≠ 0 ∨ A j (u : D) ≠ 0) := by
  simp [subdomainBoundaryNodes_def]

/-- Sparsity constraint on the learned/Robin interface matrix `L : Matrix U U ℝ`: every nonzero
entry `(u, v)` connects two interior subdomain-boundary nodes along a graph edge or self-loop. -/
def IsInterfaceBoundaryMatrix (A : Matrix D D ℝ) (globalBoundary U : Finset D)
    (L : Matrix U U ℝ) : Prop :=
  ∀ u v : U, L u v ≠ 0 →
    u ∈ subdomainBoundaryNodes A globalBoundary U ∧
      v ∈ subdomainBoundaryNodes A globalBoundary U ∧
      (u = v ∨ A (u : D) (v : D) ≠ 0 ∨ A (v : D) (u : D) ≠ 0)

/-- Definitional expansion of `IsInterfaceBoundaryMatrix`. -/
theorem isInterfaceBoundaryMatrix_def (A : Matrix D D ℝ) (globalBoundary U : Finset D)
    (L : Matrix U U ℝ) :
    IsInterfaceBoundaryMatrix A globalBoundary U L ↔
      ∀ u v : U, L u v ≠ 0 →
        u ∈ subdomainBoundaryNodes A globalBoundary U ∧
          v ∈ subdomainBoundaryNodes A globalBoundary U ∧
          (u = v ∨ A (u : D) (v : D) ≠ 0 ∨ A (v : D) (u : D) ≠ 0) := Iff.rfl

/-- Characterization of `IsInterfaceBoundaryMatrix`. -/
@[simp, grind =]
theorem isInterfaceBoundaryMatrix_iff (A : Matrix D D ℝ) (globalBoundary U : Finset D)
    (L : Matrix U U ℝ) :
    IsInterfaceBoundaryMatrix A globalBoundary U L ↔
      ∀ u v : U, L u v ≠ 0 →
        u ∈ subdomainBoundaryNodes A globalBoundary U ∧
          v ∈ subdomainBoundaryNodes A globalBoundary U ∧
          (u = v ∨ A (u : D) (v : D) ≠ 0 ∨ A (v : D) (u : D) ≠ 0) := Iff.rfl

/-- The zero matrix trivially satisfies `IsInterfaceBoundaryMatrix`. -/
theorem isInterfaceBoundaryMatrix_zero (A : Matrix D D ℝ) (globalBoundary U : Finset D) :
    IsInterfaceBoundaryMatrix A globalBoundary U 0 := fun _ _ h ↦ (h rfl).elim

/-- Sum closure of `IsInterfaceBoundaryMatrix`. -/
theorem IsInterfaceBoundaryMatrix.add {A : Matrix D D ℝ} {globalBoundary U : Finset D}
    {L₁ L₂ : Matrix U U ℝ} (h₁ : IsInterfaceBoundaryMatrix A globalBoundary U L₁)
    (h₂ : IsInterfaceBoundaryMatrix A globalBoundary U L₂) :
    IsInterfaceBoundaryMatrix A globalBoundary U (L₁ + L₂) := fun u v huv ↦
  if h1 : L₁ u v = 0 then h₂ u v fun h ↦ huv (by simp [h1, h]) else h₁ u v h1

/-- Scalar-multiple closure of `IsInterfaceBoundaryMatrix`. -/
theorem IsInterfaceBoundaryMatrix.smul {A : Matrix D D ℝ} {globalBoundary U : Finset D}
    {L : Matrix U U ℝ} (hL : IsInterfaceBoundaryMatrix A globalBoundary U L) (c : ℝ) :
    IsInterfaceBoundaryMatrix A globalBoundary U (c • L) := fun u v huv ↦
  hL u v (right_ne_zero_of_mul huv)

/-- The stationary error-propagation operator `T = 1 - M_{ORAS} * A`. -/
def orasErrorPropagation (A M_oras : Matrix D D ℝ) : Matrix D D ℝ := 1 - M_oras * A

/-- Definitional expansion of `orasErrorPropagation`. -/
theorem orasErrorPropagation_def (A M_oras : Matrix D D ℝ) :
    orasErrorPropagation A M_oras = 1 - M_oras * A := by rfl

/-- One step of stationary Richardson iteration `x ↦ (1 - M_{ORAS} A) x + M_{ORAS} b`
preconditioned by `M_{ORAS}`. -/
def orasStationaryStep (A M_oras : Matrix D D ℝ) (b x : D → ℝ) : D → ℝ :=
  orasErrorPropagation A M_oras *ᵥ x + M_oras *ᵥ b

/-- Definitional expansion of `orasStationaryStep`. -/
theorem orasStationaryStep_def (A M_oras : Matrix D D ℝ) (b x : D → ℝ) :
    orasStationaryStep A M_oras b x = orasErrorPropagation A M_oras *ᵥ x + M_oras *ᵥ b := by rfl

/-- Residual-update form of stationary Richardson iteration:
`orasStationaryStep A M_oras b x = x + M_oras *ᵥ (b - A *ᵥ x)`. -/
theorem orasStationaryStep_eq_add_mulVec_sub (A M_oras : Matrix D D ℝ) (b x : D → ℝ) :
    orasStationaryStep A M_oras b x = x + M_oras *ᵥ (b - A *ᵥ x) := by
  rw [orasStationaryStep_def, orasErrorPropagation_def, sub_mulVec, one_mulVec,
    ← mulVec_mulVec, mulVec_sub]
  abel

/-- Every exact solution `A *ᵥ x = b` is a fixed point of `orasStationaryStep`. -/
theorem orasStationaryStep_fixed_of_mulVec_eq {A M_oras : Matrix D D ℝ} {b x : D → ℝ}
    (h : A *ᵥ x = b) : orasStationaryStep A M_oras b x = x := by
  rw [orasStationaryStep_eq_add_mulVec_sub, h, sub_self, mulVec_zero, add_zero]

/-- Exact `K`-step error propagation formula: if `A *ᵥ x_star = b`, then
`(orasStationaryStep A M_oras b)^[K] x0 - x_star = (1 - M_oras * A)^K *ᵥ (x0 - x_star)`. -/
theorem orasStationaryStep_iterate_sub_of_mulVec_eq (A M_oras : Matrix D D ℝ)
    {b x_star : D → ℝ} (h : A *ᵥ x_star = b) (x0 : D → ℝ) (K : ℕ) :
    (orasStationaryStep A M_oras b)^[K] x0 - x_star =
      (orasErrorPropagation A M_oras) ^ K *ᵥ (x0 - x_star) := by
  have hstep : ∀ y : D → ℝ,
      orasStationaryStep A M_oras b y - x_star =
        orasErrorPropagation A M_oras *ᵥ (y - x_star) := fun y ↦ by
    have hfix := orasStationaryStep_fixed_of_mulVec_eq (M_oras := M_oras) h
    calc
      orasStationaryStep A M_oras b y - x_star
          = orasStationaryStep A M_oras b y - orasStationaryStep A M_oras b x_star := by rw [hfix]
      _ = orasErrorPropagation A M_oras *ᵥ y - orasErrorPropagation A M_oras *ᵥ x_star := by
            rw [orasStationaryStep_def, orasStationaryStep_def]; abel
      _ = orasErrorPropagation A M_oras *ᵥ (y - x_star) := by rw [← mulVec_sub]
  induction K with
  | zero => simp
  | succ K ih => rw [Function.iterate_succ_apply', hstep, ih, mulVec_mulVec, ← pow_succ']

/-- Homogeneous iteration formula: `K` steps on `A x = 0` from initial guess `x0` evaluate to
`(1 - M_oras * A)^K *ᵥ x0`. -/
theorem orasStationaryStep_iterate_zero_rhs (A M_oras : Matrix D D ℝ) (x0 : D → ℝ) (K : ℕ) :
    (orasStationaryStep A M_oras 0)^[K] x0 = (orasErrorPropagation A M_oras) ^ K *ᵥ x0 := by
  simpa only [sub_zero] using
    orasStationaryStep_iterate_sub_of_mulVec_eq A M_oras (mulVec_zero A) x0 K

end BoundaryAndIteration

section ORASSubdomain
variable {U : Type*}

/-- Modified subdomain operator `\tilde{A}_i^\delta = A_i + L_i` incorporating the Robin
interface matrix `L_i`. -/
def orasSubdomainMatrix (Ai Li : Matrix U U ℝ) : Matrix U U ℝ := Ai + Li

/-- Definitional expansion of `orasSubdomainMatrix`. -/
theorem orasSubdomainMatrix_def (Ai Li : Matrix U U ℝ) :
    orasSubdomainMatrix Ai Li = Ai + Li := by rfl

/-- Entry formula for `orasSubdomainMatrix`. -/
@[simp, grind =]
theorem orasSubdomainMatrix_apply (Ai Li : Matrix U U ℝ) (u v : U) :
    orasSubdomainMatrix Ai Li u v = Ai u v + Li u v := by rfl

/-- Zero interface matrix leaves the subdomain operator unchanged. -/
@[simp, grind =]
theorem orasSubdomainMatrix_zero_right (Ai : Matrix U U ℝ) :
    orasSubdomainMatrix Ai 0 = Ai := add_zero Ai

/-- Positive definiteness of `orasSubdomainMatrix` when `Ai.PosDef` and `Li.PosSemidef`. -/
theorem posDef_orasSubdomainMatrix {Ai Li : Matrix U U ℝ}
    (hAi : Ai.PosDef) (hLi : Li.PosSemidef) : (orasSubdomainMatrix Ai Li).PosDef := by
  rw [orasSubdomainMatrix_def]; exact hAi.add_posSemidef hLi

end ORASSubdomain

section ORASPreconditioner
variable {D S : Type*} [DecidableEq D] [Fintype S]

/-- The Optimized Restricted Additive Schwarz (ORAS) preconditioner
`M_{ORAS} = ∑ i, (\tilde{R}_i^\delta)ᵀ (A_i + L_i)⁻¹ R_i^\delta`. -/
noncomputable def orasPreconditioner (D0 U : S → Finset D)
    (Ai Li : ∀ i : S, Matrix (U i) (U i) ℝ) : Matrix D D ℝ :=
  ∑ i : S,
    (modifiedSubdomainRestriction (D0 i) (U i))ᵀ *
      (orasSubdomainMatrix (Ai i) (Li i))⁻¹ * subdomainRestriction (U i)

/-- Definitional expansion of `orasPreconditioner`. -/
theorem orasPreconditioner_def (D0 U : S → Finset D) (Ai Li : ∀ i : S, Matrix (U i) (U i) ℝ) :
    orasPreconditioner D0 U Ai Li =
      ∑ i : S,
        (modifiedSubdomainRestriction (D0 i) (U i))ᵀ *
          (orasSubdomainMatrix (Ai i) (Li i))⁻¹ * subdomainRestriction (U i) := by rfl

end ORASPreconditioner

/-- With Galerkin subdomain systems `A_i^\delta` and zero interface matrices `L_i = 0`,
`orasPreconditioner` coincides with `rasPreconditioner`. -/
@[simp]
theorem orasPreconditioner_zero_interface {D S : Type*} [Fintype D] [DecidableEq D] [Fintype S]
    (A : Matrix D D ℝ) (D0 : S → Finset D) (δ : ℕ) :
    orasPreconditioner D0 (fun i ↦ overlapSubdomain A (D0 i) δ)
      (fun i ↦ subdomainGalerkinMatrix A (overlapSubdomain A (D0 i) δ)) (fun _ ↦ 0) =
      rasPreconditioner A D0 δ := by
  rw [orasPreconditioner_def, rasPreconditioner_def]
  simp only [orasSubdomainMatrix_zero_right]

/-! ### 4. Concrete Non-Degenerate Intended-Domain Witness on a 4-Node Grid -/

section ConcreteWitness

private def witnessGrid4Mat : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 3 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0

private def witnessD0 : Fin 2 → Finset (Fin 4)
  | 0 => {0, 1}
  | 1 => {2, 3}

private def witnessGlobalBoundary : Finset (Fin 4) := {0, 3}

private def witnessL :
    ∀ i : Fin 2,
      Matrix (overlapSubdomain witnessGrid4Mat (witnessD0 i) 1)
        (overlapSubdomain witnessGrid4Mat (witnessD0 i) 1) ℝ
  | 0 => Matrix.of fun u v ↦ if (u : Fin 4) = 2 ∧ (v : Fin 4) = 2 then 1 else 0
  | 1 => Matrix.of fun u v ↦ if (u : Fin 4) = 1 ∧ (v : Fin 4) = 1 then 1 else 0

private lemma posDef_witnessGrid4Mat : witnessGrid4Mat.PosDef := by
  have hH : witnessGrid4Mat.IsHermitian := isHermitian_iff_isSymm.mpr <|
    IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [witnessGrid4Mat]
  refine hH.posDef_of_isStrictlyRowDiagDominant (fun i ↦ by simp [witnessGrid4Mat]) ?_
  rw [isStrictlyRowDiagDominant_iff]
  intro i
  rw [offDiagRowSum_def]
  fin_cases i <;>
    simp [Finset.sum_erase_eq_sub, Fin.sum_univ_four, witnessGrid4Mat] <;> norm_num

private lemma witnessD0_isNonOverlappingPartition : IsNonOverlappingPartition witnessD0 := by
  rw [isNonOverlappingPartition_iff]
  refine ⟨fun i j hij ↦ ?_, by ext k; fin_cases k <;> simp [witnessD0]⟩
  fin_cases i <;> fin_cases j <;> simp [witnessD0] at hij ⊢

private lemma overlapSubdomain_witnessD0_zero :
    overlapSubdomain witnessGrid4Mat (witnessD0 0) 1 = {0, 1, 2} := by
  ext j
  rw [overlapSubdomain_succ, overlapSubdomain_zero]
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, witnessD0,
    Finset.mem_insert, Finset.mem_singleton]
  fin_cases j <;> simp [witnessGrid4Mat]

private lemma overlapSubdomain_witnessD0_one :
    overlapSubdomain witnessGrid4Mat (witnessD0 1) 1 = {1, 2, 3} := by
  ext j
  rw [overlapSubdomain_succ, overlapSubdomain_zero]
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, witnessD0,
    Finset.mem_insert, Finset.mem_singleton]
  fin_cases j <;> simp [witnessGrid4Mat]

private lemma witnessL_spec_aux {U : Finset (Fin 4)} {b e : Fin 4}
    (hbU : b ∈ U) (hbG : b ∉ witnessGlobalBoundary) (heU : e ∉ U) (hA : witnessGrid4Mat b e ≠ 0) :
    let L : Matrix U U ℝ := Matrix.of fun u v ↦ if (u : Fin 4) = b ∧ (v : Fin 4) = b then 1 else 0
    L ≠ 0 ∧ (subdomainBoundaryNodes witnessGrid4Mat witnessGlobalBoundary U).Nonempty ∧
      IsInterfaceBoundaryMatrix witnessGrid4Mat witnessGlobalBoundary U L := by
  intro L
  let ub : U := ⟨b, hbU⟩
  have hub : ub ∈ subdomainBoundaryNodes witnessGrid4Mat witnessGlobalBoundary U :=
    (mem_subdomainBoundaryNodes _ _ _ _).mpr ⟨hbG, e, heU, Or.inl hA⟩
  refine ⟨fun h0 ↦ ?_, ⟨ub, hub⟩, fun u v huv ↦ ?_⟩
  · have hval := congr_fun₂ h0 ub ub
    simp [L, ub] at hval
  · simp only [L, Matrix.of_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at huv
    obtain rfl : u = ub := Subtype.ext huv.1
    obtain rfl : v = ub := Subtype.ext huv.2
    exact ⟨hub, hub, Or.inl rfl⟩

private lemma witnessL_spec (i : Fin 2) :
    witnessL i ≠ 0 ∧
      (subdomainBoundaryNodes witnessGrid4Mat witnessGlobalBoundary
        (overlapSubdomain witnessGrid4Mat (witnessD0 i) 1)).Nonempty ∧
      IsInterfaceBoundaryMatrix witnessGrid4Mat witnessGlobalBoundary
        (overlapSubdomain witnessGrid4Mat (witnessD0 i) 1) (witnessL i) := by
  fin_cases i
  · exact witnessL_spec_aux (b := 2) (e := 3)
      (by rw [overlapSubdomain_witnessD0_zero]; decide) (by decide)
      (by rw [overlapSubdomain_witnessD0_zero]; decide) (by simp [witnessGrid4Mat])
  · exact witnessL_spec_aux (b := 1) (e := 0)
      (by rw [overlapSubdomain_witnessD0_one]; decide) (by decide)
      (by rw [overlapSubdomain_witnessD0_one]; decide) (by simp [witnessGrid4Mat])

private lemma witnessL_posSemidef (i : Fin 2) : (witnessL i).PosSemidef := by
  have hsingle : ∀ {U : Finset (Fin 4)} (u0 : U),
      (Matrix.of fun u v : U ↦ if u = u0 ∧ v = u0 then (1 : ℝ) else 0).PosSemidef := fun u0 ↦
    PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr (IsSymm.ext fun u v ↦ by simp [and_comm])) fun x ↦ by
      simp [star_trivial, dotProduct, mulVec, ite_and, Finset.sum_ite_eq', mul_self_nonneg]
  fin_cases i <;> dsimp
  · convert hsingle (⟨2, by rw [overlapSubdomain_witnessD0_zero]; decide⟩ :
      overlapSubdomain witnessGrid4Mat (witnessD0 0) 1) using 1
    ext u v; simp [witnessL, Subtype.ext_iff]
  · convert hsingle (⟨1, by rw [overlapSubdomain_witnessD0_one]; decide⟩ :
      overlapSubdomain witnessGrid4Mat (witnessD0 1) 1) using 1
    ext u v; simp [witnessL, Subtype.ext_iff]

private lemma witness_oras_ne_ras :
    orasPreconditioner witnessD0 (fun i ↦ overlapSubdomain witnessGrid4Mat (witnessD0 i) 1)
        (fun i ↦ subdomainGalerkinMatrix witnessGrid4Mat
          (overlapSubdomain witnessGrid4Mat (witnessD0 i) 1)) witnessL ≠
      rasPreconditioner witnessGrid4Mat witnessD0 1 := by
  intro heq
  let U := fun i ↦ overlapSubdomain witnessGrid4Mat (witnessD0 i) 1
  let Ai := fun i ↦ subdomainGalerkinMatrix witnessGrid4Mat (U i)
  let u0 : U 0 := ⟨0, by dsimp [U]; rw [overlapSubdomain_witnessD0_zero]; decide⟩
  let u1 : U 0 := ⟨1, by dsimp [U]; rw [overlapSubdomain_witnessD0_zero]; decide⟩
  let u2 : U 0 := ⟨2, by dsimp [U]; rw [overlapSubdomain_witnessD0_zero]; decide⟩
  have hrow1 : ∀ (B : Matrix (U 0) (U 0) ℝ) (B1 : Matrix (U 1) (U 1) ℝ) (v : U 0),
      (((modifiedSubdomainRestriction (witnessD0 0) (U 0))ᵀ * B * subdomainRestriction (U 0) +
        (modifiedSubdomainRestriction (witnessD0 1) (U 1))ᵀ * B1 * subdomainRestriction (U 1))
        1 (v : Fin 4)) = B u1 v := fun B B1 v ↦ by
    have hzero1 : ((modifiedSubdomainRestriction (witnessD0 1) (U 1))ᵀ * B1 *
        subdomainRestriction (U 1)) 1 (v : Fin 4) = 0 := by
      simp [Matrix.mul_apply, modifiedSubdomainRestriction_apply, witnessD0]
    rw [Matrix.add_apply, hzero1, add_zero, Matrix.mul_apply, Finset.sum_eq_single v]
    · simp only [subdomainRestriction_apply, ↓reduceIte, mul_one, Matrix.mul_apply]
      rw [Finset.sum_eq_single u1]
      · simp [transpose_apply, modifiedSubdomainRestriction_apply, u1, witnessD0]
      · intro a _ ha; simp [modifiedSubdomainRestriction_apply,
          show (a : Fin 4) ≠ 1 from fun h ↦ ha (Subtype.ext h)]
      · simp
    · intro b _ hb; simp [show (b : Fin 4) ≠ (v : Fin 4) from fun h ↦ hb (Subtype.ext h)]
    · simp
  let w : U 0 → ℝ := fun v ↦ (Ai 0)⁻¹ u1 v
  let w' : U 0 → ℝ := fun v ↦ (orasSubdomainMatrix (Ai 0) (witnessL 0))⁻¹ u1 v
  have hww' : ∀ v : U 0, w' v = w v := fun v ↦ by
    have hM := congr_fun₂ heq 1 (v : Fin 4)
    rwa [orasPreconditioner_def, rasPreconditioner_def, Fin.sum_univ_two, Fin.sum_univ_two,
      hrow1, hrow1] at hM
  have hAi_pd : (Ai 0).PosDef := posDef_subdomainGalerkinMatrix posDef_witnessGrid4Mat (U 0)
  have hAtilde_pd : (orasSubdomainMatrix (Ai 0) (witnessL 0)).PosDef :=
    posDef_orasSubdomainMatrix hAi_pd (witnessL_posSemidef 0)
  have hAi_inv : ∀ k : U 0, ∑ v : U 0, w v * Ai 0 v k = if u1 = k then 1 else 0 := fun k ↦ by
    simpa only [Matrix.mul_apply, Matrix.one_apply] using congr_fun₂
      (nonsing_inv_mul (Ai 0) ((isUnit_iff_isUnit_det _).mp hAi_pd.isUnit)) u1 k
  have hAtilde_inv : ∀ k : U 0,
      ∑ v : U 0, w' v * (Ai 0 v k + witnessL 0 v k) = if u1 = k then 1 else 0 := fun k ↦ by
    simpa only [Matrix.mul_apply, orasSubdomainMatrix_apply, Matrix.one_apply] using congr_fun₂
      (nonsing_inv_mul (orasSubdomainMatrix (Ai 0) (witnessL 0))
        ((isUnit_iff_isUnit_det _).mp hAtilde_pd.isUnit)) u1 k
  have hwu2 : w u2 = 0 := by
    have h1eq := (hAtilde_inv u2).trans (hAi_inv u2).symm
    simp_rw [hww', mul_add, Finset.sum_add_distrib] at h1eq
    have hL0 : ∑ v : U 0, w v * witnessL 0 v u2 = 0 := by linarith
    rw [Finset.sum_eq_single u2] at hL0
    · simpa [witnessL, u2] using hL0
    · intro v _ hv; simp [witnessL, show (v : Fin 4) ≠ 2 from fun h ↦ hv (Subtype.ext h)]
    · simp
  have hsumU0 : ∀ f : U 0 → ℝ, ∑ v : U 0, f v = f u0 + f u1 + f u2 := fun f ↦ by
    have huniv : (Finset.univ : Finset (U 0)) = {u0, u1, u2} := by
      ext ⟨val, hval⟩
      dsimp [U] at hval; rw [overlapSubdomain_witnessD0_zero] at hval
      fin_cases val <;> simp_all [u0, u1, u2]
    rw [huniv, Finset.sum_insert (by simp [Subtype.ext_iff, u0, u1, u2]),
      Finset.sum_insert (by simp [Subtype.ext_iff, u1, u2]), Finset.sum_singleton]
    ring
  have heq0 := hAi_inv u0; have heq1 := hAi_inv u1; have heq2 := hAi_inv u2
  rw [hsumU0] at heq0 heq1 heq2
  simp only [Ai, subdomainGalerkinMatrix_apply, witnessGrid4Mat, Matrix.of_apply, u0, u1, u2,
    Subtype.ext_iff] at heq0 heq1 heq2
  norm_num at heq0 heq1 heq2
  linarith

/-- **Concrete non-degenerate intended-domain ORAS witness**: on the 4-node 1D grid `Fin 4`
split into two non-overlapping 2-node subdomains `{0, 1}` and `{2, 3}` with overlap `δ = 1`
(producing 3-node overlapping subdomains `{0, 1, 2}` and `{1, 2, 3}` with nonempty interior
interface boundaries `{2}` and `{1}` excluding global boundary `{0, 3}`), there exist a
symmetric positive definite Helmholtz stiffness matrix `A` and nonzero Robin interface matrices
`L₀, L₁` satisfying `IsInterfaceBoundaryMatrix`, such that every modified subdomain system
`A_i + L_i` is symmetric positive definite (hence invertible), the RAS partition-of-unity holds,
and `M_ORAS ≠ M_RAS`. -/
theorem exists_nonOverlappingPartition_oras_witness :
    ∃ (A : Matrix (Fin 4) (Fin 4) ℝ) (globalBoundary : Finset (Fin 4))
      (D0 : Fin 2 → Finset (Fin 4))
      (L : ∀ i : Fin 2,
        Matrix (overlapSubdomain A (D0 i) 1) (overlapSubdomain A (D0 i) 1) ℝ),
      let U : Fin 2 → Finset (Fin 4) := fun i ↦ overlapSubdomain A (D0 i) 1
      let Ai : ∀ i : Fin 2, Matrix (U i) (U i) ℝ := fun i ↦ subdomainGalerkinMatrix A (U i)
      A.PosDef ∧
      IsNonOverlappingPartition D0 ∧
      (∀ i, (D0 i).card = 2) ∧
      (∀ i, (U i).card = 3) ∧
      (∀ i, (subdomainBoundaryNodes A globalBoundary (U i)).Nonempty) ∧
      (∀ i, L i ≠ 0) ∧
      (∀ i, IsInterfaceBoundaryMatrix A globalBoundary (U i) (L i)) ∧
      (∀ i, (orasSubdomainMatrix (Ai i) (L i)).PosDef) ∧
      (∑ i : Fin 2,
        (modifiedSubdomainRestriction (D0 i) (U i))ᵀ * subdomainRestriction (U i) =
          (1 : Matrix (Fin 4) (Fin 4) ℝ)) ∧
      orasPreconditioner D0 U Ai L ≠ rasPreconditioner A D0 1 := by
  refine ⟨witnessGrid4Mat, witnessGlobalBoundary, witnessD0, witnessL, ?_⟩
  intro U Ai
  have hpart := witnessD0_isNonOverlappingPartition
  refine ⟨posDef_witnessGrid4Mat, hpart, fun i ↦ by fin_cases i <;> decide,
    fun i ↦ by fin_cases i <;> dsimp [U]
               · rw [overlapSubdomain_witnessD0_zero]; decide
               · rw [overlapSubdomain_witnessD0_one]; decide,
    fun i ↦ (witnessL_spec i).2.1, fun i ↦ (witnessL_spec i).1, fun i ↦ (witnessL_spec i).2.2,
    fun i ↦ posDef_orasSubdomainMatrix
      (posDef_subdomainGalerkinMatrix posDef_witnessGrid4Mat (U i)) (witnessL_posSemidef i),
    sum_transpose_modifiedSubdomainRestriction_mul_overlapSubdomain witnessGrid4Mat hpart 1,
    witness_oras_ne_ras⟩

end ConcreteWitness

end Papers.arxiv_2205_09833
