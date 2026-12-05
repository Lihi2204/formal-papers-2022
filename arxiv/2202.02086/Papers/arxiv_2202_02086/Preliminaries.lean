module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Iliya Bouyukliev and Stefka Bouyuklieva, "About Code Equivalence -- a Geometric Approach",
arXiv:2202.02086 (v1), https://arxiv.org/abs/2202.02086. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TauCeti.InformationTheory.Coding.RowOperations
public import TauCeti.InformationTheory.Coding.Semilinear.Aut
public import TauCeti.InformationTheory.Coding.Tetracode

/-!
# Preliminaries: Linear Codes and Code Equivalence

This module formalizes Section 2 and Section 2.1 of Bouyukliev and Bouyuklieva,
*"About Code Equivalence -- a Geometric Approach"*, establishing `[n, k, d]_q` code parameters,
full-row-rank generator matrices, elementary equivalence steps and sequential equivalence,
automorphism groups over general, prime, and binary fields, and generator-matrix characterizations
of code equivalence and monomial automorphisms.

Support (`Function.support`), Hamming weight (`hammingNorm`), Hamming distance (`hammingDist`),
and minimum Hamming distance (`Set.hammingMinDist`) are imported from `TauCeti.InformationTheory`.

## Main declarations

* `IsQaryCode`, `isQaryCode_def`, `isQaryCode_iff`: `[n, k, d]_q` code predicate.
* `IsFullRankGenerator`, `isFullRankGenerator_def`, `isFullRankGenerator_iff`,
  `exists_isFullRankGenerator`: full-row-rank `k × n` generator matrices.
* `ElementaryCodeStep`, `IsSeqCodeEquivalent`, `isSeqCodeEquivalent_def`, `isSeqCodeEquivalent_iff`,
  `isSeqCodeEquivalent_iff_isSemilinearEquivalent`, `isSeqCodeEquivalent_iff_isMonomialEquivalent`,
  `isSeqCodeEquivalent_zmod_iff_isMonomialEquivalent`,
  `isSeqCodeEquivalent_iff_isPermutationEquivalent`, `IsSeqCodeEquivalent.isQaryCode`:
  elementary steps, equivalence with semilinear, monomial, and permutation equivalence, and
  invariance of `[n, k, d]_q` parameters.
* `mem_semilinearAut_iff_exists`, `semilinearMonomialEquiv_mem_semilinearAut_iff_forall`,
  `semilinearAut_zmod_eq_map_monomialAut`, `semilinearAut_zmod_two_eq_map_permutationAut`,
  `permutationAutEquivSubgroupPerm`, `semilinearAutZModTwoEquivSubgroupPerm`:
  characterizations and prime/binary reductions of `TauCeti.semilinearAut C`.
* `matrixMapRingEquiv`, `isSemilinearEquivalent_iff_exists_matrix_eq`,
  `isSemilinearEquivalent_iff_exists_matrix_map_eq`, `isMonomialEquivalent_iff_exists_matrix_eq`,
  `eq_of_mul_eq_of_linearIndependent`: generator-matrix equations and left-factor uniqueness.
* `monomialMatrixGL`, `monomialMatrixSubgroup`, `monomialMatrixSubgroupEquiv`,
  `monomialAutEquivMatrixAut`: subgroup of invertible monomial matrices, bijection with
  `Equiv.Perm (Fin n) × (Fin n → Fˣ)`, and isomorphism with `TauCeti.monomialAut C`.
* `isFullRankGenerator_tetracode`, `isQaryCode_tetracode`, `isSeqCodeEquivalent_tetracode`:
  non-vacuity check on `TauCeti.tetracode` (`[4, 2, 3]_3`).

## Source correspondence

* `main.tex` (, Section 2 & Section 2.1):
  * Lines 108--120: `Function.support`, `hammingNorm`, `hammingDist`, `IsQaryCode`,
    `IsFullRankGenerator`, `exists_isFullRankGenerator`.
  * Definition 1 (lines 123--138): `ElementaryCodeStep`, `IsSeqCodeEquivalent`,
    `isSeqCodeEquivalent_iff_isSemilinearEquivalent`,
    `isSeqCodeEquivalent_iff_isMonomialEquivalent`,
    `isSeqCodeEquivalent_zmod_iff_isMonomialEquivalent`,
    `isSeqCodeEquivalent_iff_isPermutationEquivalent`, `IsSeqCodeEquivalent.isQaryCode`.
  * Lines 143--152: `mem_semilinearAut_iff_exists`,
    `semilinearMonomialEquiv_mem_semilinearAut_iff_forall`,
    `semilinearAut_zmod_eq_map_monomialAut`, `semilinearAut_zmod_two_eq_map_permutationAut`,
    `permutationAutEquivSubgroupPerm`, `semilinearAutZModTwoEquivSubgroupPerm`,
    `matrixMapRingEquiv`, `isSemilinearEquivalent_iff_exists_matrix_eq`,
    `isSemilinearEquivalent_iff_exists_matrix_map_eq`,
    `isMonomialEquivalent_iff_exists_matrix_eq`, `eq_of_mul_eq_of_linearIndependent`,
    `monomialMatrixSubgroup`, `monomialMatrixSubgroupEquiv`, `monomialAutEquivMatrixAut`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_02086

open Function Matrix TauCeti

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-! ### Code parameters and full-rank generator matrices -/

section CodeParameters

variable {F : Type*} [Field F] {n k : ℕ}

/-- A linear code `C` of length `n` over `F` is a `q`-ary `[n, k, d]_q` code when its dimension
over `F` is `k` and its minimum Hamming distance is `d`. -/
def IsQaryCode [DecidableEq F] (C : LinearCode F (Fin n)) (k d : ℕ) : Prop :=
  Module.finrank F C = k ∧ (C : Set (Fin n → F)).hammingMinDist = d

/-- Definitional expansion of `IsQaryCode`. -/
theorem isQaryCode_def [DecidableEq F] (C : LinearCode F (Fin n)) (k d : ℕ) :
    IsQaryCode C k d ↔ Module.finrank F C = k ∧ (C : Set (Fin n → F)).hammingMinDist = d := Iff.rfl

/-- Characterization of `IsQaryCode` in terms of dimension and minimum Hamming distance. -/
@[simp, grind =]
theorem isQaryCode_iff [DecidableEq F] {C : LinearCode F (Fin n)} {k d : ℕ} :
    IsQaryCode C k d ↔ Module.finrank F C = k ∧ (C : Set (Fin n → F)).hammingMinDist = d := Iff.rfl

/-- A `k × n` matrix `G` is a full-row-rank generator matrix for a linear code `C` when `G`
generates `C` and its rows are linearly independent over `F`. -/
def IsFullRankGenerator (C : LinearCode F (Fin n)) (G : Matrix (Fin k) (Fin n) F) : Prop :=
  C.IsGeneratorMatrix G ∧ LinearIndependent F G.row

/-- Definitional expansion of `IsFullRankGenerator`. -/
theorem isFullRankGenerator_def (C : LinearCode F (Fin n)) (G : Matrix (Fin k) (Fin n) F) :
    IsFullRankGenerator C G ↔ C.IsGeneratorMatrix G ∧ LinearIndependent F G.row := Iff.rfl

/-- Characterization of `IsFullRankGenerator`. -/
@[simp, grind =]
theorem isFullRankGenerator_iff {C : LinearCode F (Fin n)} {G : Matrix (Fin k) (Fin n) F} :
    IsFullRankGenerator C G ↔ C.IsGeneratorMatrix G ∧ LinearIndependent F G.row := Iff.rfl

/-- Every `k`-dimensional linear code of length `n` admits a full-row-rank `k × n` generator
matrix. -/
theorem exists_isFullRankGenerator {C : LinearCode F (Fin n)} (hk : Module.finrank F C = k) :
    ∃ G : Matrix (Fin k) (Fin n) F, IsFullRankGenerator C G := by
  let b := Module.finBasisOfFinrankEq F C hk
  exact ⟨_, LinearCode.isGeneratorMatrix_of_basis b, LinearCode.linearIndependent_row_of_basis b⟩

end CodeParameters

/-! ### Elementary code transformations and sequential equivalence -/

section SequentialEquivalence

/-- An elementary transformation between linear codes of length `n` over `F`:
coordinate permutation `perm`, single-coordinate nonzero scaling `scale`, or field automorphism
`fieldAut`. -/
inductive ElementaryCodeStep {F : Type*} [Field F] {n : ℕ} :
    LinearCode F (Fin n) → LinearCode F (Fin n) → Prop where
  | perm (C : LinearCode F (Fin n)) (σ : Equiv.Perm (Fin n)) :
      ElementaryCodeStep C (C.map (LinearEquiv.funCongrLeft F F σ.symm).toLinearMap)
  | scale (C : LinearCode F (Fin n)) (i : Fin n) (a : Fˣ) :
      ElementaryCodeStep C
        (C.map (monomialEquiv (Function.update (1 : Fin n → Fˣ) i a)
          (Equiv.refl (Fin n))).toLinearMap)
  | fieldAut (C : LinearCode F (Fin n)) (ρ : F ≃+* F) :
      ElementaryCodeStep C
        (C.map (semilinearMonomialEquiv (1 : Fin n → Fˣ)
          (Equiv.refl (Fin n)) ρ).toLinearMap)

/-- Two linear codes of length `n` are sequentially equivalent when one can be obtained from the
other by a finite sequence of elementary coordinate permutations, single-coordinate nonzero
scalings, and global field automorphisms. -/
def IsSeqCodeEquivalent {F : Type*} [Field F] {n : ℕ}
    (C₁ C₂ : LinearCode F (Fin n)) : Prop :=
  Relation.ReflTransGen ElementaryCodeStep C₁ C₂

/-- Definitional expansion of `IsSeqCodeEquivalent`. -/
theorem isSeqCodeEquivalent_def {F : Type*} [Field F] {n : ℕ}
    (C₁ C₂ : LinearCode F (Fin n)) :
    IsSeqCodeEquivalent C₁ C₂ ↔ Relation.ReflTransGen ElementaryCodeStep C₁ C₂ := Iff.rfl

/-- Characterization of `IsSeqCodeEquivalent` as the reflexive-transitive closure of
`ElementaryCodeStep`. -/
@[simp, grind =]
theorem isSeqCodeEquivalent_iff {F : Type*} [Field F] {n : ℕ}
    {C₁ C₂ : LinearCode F (Fin n)} :
    IsSeqCodeEquivalent C₁ C₂ ↔ Relation.ReflTransGen ElementaryCodeStep C₁ C₂ := Iff.rfl

private lemma elementaryCodeStep_isSemilinearEquivalent {F : Type*} [Field F] {n : ℕ}
    {C₁ C₂ : LinearCode F (Fin n)} (h : ElementaryCodeStep C₁ C₂) :
    IsSemilinearEquivalent C₁ C₂ := by
  rw [isSemilinearEquivalent_iff]
  cases h with
  | perm σ => exact ⟨RingEquiv.refl F, 1, σ, by ext x; simp⟩
  | scale i a =>
    exact ⟨RingEquiv.refl F, Function.update (1 : Fin n → Fˣ) i a, Equiv.refl (Fin n),
      by ext x; simp⟩
  | fieldAut ρ => exact ⟨ρ, 1, Equiv.refl (Fin n), rfl⟩

private lemma isSeqCodeEquivalent_prefix_scale {F : Type*} [Field F] {n : ℕ}
    (C₁ : LinearCode F (Fin n)) (u : Fin n → Fˣ) (ρ : F ≃+* F) :
    ∀ k : ℕ, k ≤ n →
      IsSeqCodeEquivalent C₁
        (C₁.map (semilinearMonomialEquiv (fun i : Fin n ↦ if (i : ℕ) < k then u i else 1)
          (Equiv.refl (Fin n)) ρ).toLinearMap) := by
  intro k; induction k with
  | zero =>
    intro _
    have hu : (fun i : Fin n ↦ if (i : ℕ) < 0 then u i else 1) = 1 := by ext i; simp
    rw [hu]; exact Relation.ReflTransGen.single (ElementaryCodeStep.fieldAut C₁ ρ)
  | succ k ih =>
    intro hk; let i₀ : Fin n := ⟨k, hk⟩
    refine Relation.ReflTransGen.tail (ih (Nat.le_of_succ_le hk)) ?_
    have hstep := ElementaryCodeStep.scale
      (C₁.map (semilinearMonomialEquiv (fun i : Fin n ↦ if (i : ℕ) < k then u i else 1)
        (Equiv.refl (Fin n)) ρ).toLinearMap) i₀ (u i₀)
    have hmap :
        (C₁.map (semilinearMonomialEquiv (fun i : Fin n ↦ if (i : ℕ) < k then u i else 1)
          (Equiv.refl (Fin n)) ρ).toLinearMap).map
          (monomialEquiv (Function.update (1 : Fin n → Fˣ) i₀ (u i₀))
            (Equiv.refl (Fin n))).toLinearMap =
        C₁.map (semilinearMonomialEquiv (fun i : Fin n ↦ if (i : ℕ) < k + 1 then u i else 1)
          (Equiv.refl (Fin n)) ρ).toLinearMap := by
      ext x; simp only [Submodule.mem_map, LinearEquiv.coe_coe, exists_exists_and_eq_and]
      refine exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
      rw [funext_iff, funext_iff]; refine forall_congr' fun j ↦ ?_
      simp only [monomialEquiv_apply, semilinearMonomialEquiv_apply, Equiv.refl_symm,
        Equiv.refl_apply]
      by_cases hj : j = i₀
      · subst hj; simp [i₀]
      · have hlt_iff : (j : ℕ) < k + 1 ↔ (j : ℕ) < k :=
          Nat.lt_succ_iff_lt_or_eq.trans (or_iff_left fun h ↦ hj (Fin.ext h))
        simp only [Function.update_of_ne hj, hlt_iff]
        by_cases hlt : (j : ℕ) < k <;> simp [hlt]
    rw [hmap] at hstep; exact hstep

/-- Two linear codes of length `n` over `F` are sequentially equivalent if and only if they are
semilinearly equivalent. -/
theorem isSeqCodeEquivalent_iff_isSemilinearEquivalent {F : Type*} [Field F] {n : ℕ}
    {C₁ C₂ : LinearCode F (Fin n)} :
    IsSeqCodeEquivalent C₁ C₂ ↔ IsSemilinearEquivalent C₁ C₂ := by
  constructor
  · intro h; induction h with
    | refl => exact IsSemilinearEquivalent.refl C₁
    | tail _ hstep ih => exact ih.trans (elementaryCodeStep_isSemilinearEquivalent hstep)
  · intro h; rw [isSemilinearEquivalent_iff] at h; obtain ⟨ρ, u, σ, rfl⟩ := h
    have hscale := isSeqCodeEquivalent_prefix_scale C₁ u ρ n le_rfl
    have hu : (fun i : Fin n ↦ if (i : ℕ) < n then u i else 1) = u := by ext i; simp [i.isLt]
    rw [hu] at hscale; refine Relation.ReflTransGen.tail hscale ?_
    have hperm := ElementaryCodeStep.perm
      (C₁.map (semilinearMonomialEquiv u (Equiv.refl (Fin n)) ρ).toLinearMap) σ
    have hmap :
        (C₁.map (semilinearMonomialEquiv u (Equiv.refl (Fin n)) ρ).toLinearMap).map
          (LinearEquiv.funCongrLeft F F σ.symm).toLinearMap =
        C₁.map (semilinearMonomialEquiv u σ ρ).toLinearMap := by
      ext x; simp only [Submodule.mem_map, LinearEquiv.coe_coe, exists_exists_and_eq_and]
      refine exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
      rw [funext_iff, funext_iff]; refine forall_congr' fun j ↦ ?_
      simp [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, semilinearMonomialEquiv_apply]
    rw [hmap] at hperm; exact hperm

/-- Reflexivity of sequential code equivalence. -/
@[refl]
theorem IsSeqCodeEquivalent.refl {F : Type*} [Field F] {n : ℕ}
    (C : LinearCode F (Fin n)) : IsSeqCodeEquivalent C C := Relation.ReflTransGen.refl

/-- Symmetry of sequential code equivalence. -/
@[symm]
theorem IsSeqCodeEquivalent.symm {F : Type*} [Field F] {n : ℕ}
    {C₁ C₂ : LinearCode F (Fin n)} (h : IsSeqCodeEquivalent C₁ C₂) :
    IsSeqCodeEquivalent C₂ C₁ :=
  isSeqCodeEquivalent_iff_isSemilinearEquivalent.mpr
    (isSeqCodeEquivalent_iff_isSemilinearEquivalent.mp h).symm

/-- Transitivity of sequential code equivalence. -/
@[trans]
theorem IsSeqCodeEquivalent.trans {F : Type*} [Field F] {n : ℕ}
    {C₁ C₂ C₃ : LinearCode F (Fin n)} (h₁ : IsSeqCodeEquivalent C₁ C₂)
    (h₂ : IsSeqCodeEquivalent C₂ C₃) : IsSeqCodeEquivalent C₁ C₃ :=
  Relation.ReflTransGen.trans h₁ h₂

/-- Over a field whose only ring automorphism is the identity, sequential code equivalence
coincides with monomial equivalence. -/
theorem isSeqCodeEquivalent_iff_isMonomialEquivalent {F : Type*} [Field F]
    [Subsingleton (F ≃+* F)] {n : ℕ} {C₁ C₂ : LinearCode F (Fin n)} :
    IsSeqCodeEquivalent C₁ C₂ ↔ IsMonomialEquivalent C₁ C₂ :=
  isSeqCodeEquivalent_iff_isSemilinearEquivalent.trans
    isSemilinearEquivalent_iff_isMonomialEquivalent

private lemma subsingleton_zmod_ringEquiv (p : ℕ) [NeZero p] :
    Subsingleton (ZMod p ≃+* ZMod p) := by
  refine ⟨fun σ τ ↦ RingEquiv.ext fun x ↦ ?_⟩
  rw [← ZMod.natCast_zmod_val x, ← RingEquiv.coe_toRingHom,
    ← RingEquiv.coe_toRingHom, map_natCast, map_natCast]

/-- Over a prime field `ZMod p`, sequential code equivalence coincides with monomial equivalence. -/
theorem isSeqCodeEquivalent_zmod_iff_isMonomialEquivalent {p : ℕ} [Fact p.Prime] {n : ℕ}
    {C₁ C₂ : LinearCode (ZMod p) (Fin n)} :
    IsSeqCodeEquivalent C₁ C₂ ↔ IsMonomialEquivalent C₁ C₂ := by
  have : Subsingleton (ZMod p ≃+* ZMod p) := subsingleton_zmod_ringEquiv p
  exact isSeqCodeEquivalent_iff_isMonomialEquivalent

private lemma subsingleton_zmod_two_units : Subsingleton (ZMod 2)ˣ := by
  refine ⟨fun u v ↦ Units.ext ?_⟩
  have h : ∀ x : (ZMod 2)ˣ, (x : ZMod 2) = 1 := by decide
  exact (h u).trans (h v).symm

/-- Over the binary field `ZMod 2`, sequential code equivalence coincides with permutation
equivalence. -/
theorem isSeqCodeEquivalent_iff_isPermutationEquivalent {n : ℕ}
    {C₁ C₂ : LinearCode (ZMod 2) (Fin n)} :
    IsSeqCodeEquivalent C₁ C₂ ↔ IsPermutationEquivalent C₁ C₂ := by
  have : Subsingleton (ZMod 2)ˣ := subsingleton_zmod_two_units
  exact isSeqCodeEquivalent_zmod_iff_isMonomialEquivalent.trans
    isMonomialEquivalent_iff_isPermutationEquivalent

/-- Sequential code equivalence preserves `[n, k, d]_q` code parameters. -/
theorem IsSeqCodeEquivalent.isQaryCode {F : Type*} [Field F] [DecidableEq F] {n k d : ℕ}
    {C₁ C₂ : LinearCode F (Fin n)} (h : IsSeqCodeEquivalent C₁ C₂)
    (hC₁ : IsQaryCode C₁ k d) : IsQaryCode C₂ k d := by
  have hsem := isSeqCodeEquivalent_iff_isSemilinearEquivalent.mp h
  rw [isQaryCode_iff] at hC₁ ⊢
  exact ⟨hsem.finrank_eq.symm.trans hC₁.1, hsem.hammingMinDist_eq.symm.trans hC₁.2⟩

end SequentialEquivalence

/-! ### Automorphism groups of linear codes -/

section AutomorphismGroup

/-- A permutation of the word space belongs to `TauCeti.semilinearAut C` if and only if it is
induced by a semilinear monomial transformation mapping `C` onto itself. -/
theorem mem_semilinearAut_iff_exists {R ι : Type*} [CommSemiring R]
    {C : Submodule R (ι → R)} {f : Equiv.Perm (ι → R)} :
    f ∈ semilinearAut C ↔
      ∃ (σ : R ≃+* R) (u : ι → Rˣ) (e : Equiv.Perm ι),
        (semilinearMonomialEquiv u e σ).toEquiv = f ∧
          C.map (semilinearMonomialEquiv u e σ).toLinearMap = C := by
  constructor
  · intro hf
    obtain ⟨hf_mon, _⟩ := mem_semilinearAut.mp hf
    obtain ⟨σ, u, e, rfl⟩ := mem_semilinearMonomialGroup.mp hf_mon
    exact ⟨σ, u, e, rfl, (semilinearMonomialEquiv_toEquiv_mem_semilinearAut_iff u e σ).mp hf⟩
  · rintro ⟨σ, u, e, rfl, hmap⟩
    exact (semilinearMonomialEquiv_toEquiv_mem_semilinearAut_iff u e σ).mpr hmap

/-- Over a field, a semilinear monomial transformation on a finite coordinate type lies in
`TauCeti.semilinearAut C` if and only if it maps every codeword of `C` into `C`. -/
theorem semilinearMonomialEquiv_mem_semilinearAut_iff_forall {F ι : Type*} [Field F] [Finite ι]
    {C : LinearCode F ι} (u : ι → Fˣ) (e : Equiv.Perm ι) (σ : F ≃+* F) :
    (semilinearMonomialEquiv u e σ).toEquiv ∈ semilinearAut C ↔
      ∀ x ∈ C, semilinearMonomialEquiv u e σ x ∈ C := by
  rw [semilinearMonomialEquiv_toEquiv_mem_semilinearAut_iff]
  refine ⟨fun hmap x hx ↦ hmap ▸ Submodule.mem_map_of_mem hx, fun hforall ↦ ?_⟩
  have hle : C.map (semilinearMonomialEquiv u e σ).toLinearMap ≤ C := by
    rintro y ⟨x, hx, rfl⟩; exact hforall x hx
  have hfin : Module.finrank F (C.map (semilinearMonomialEquiv u e σ).toLinearMap) =
      Module.finrank F C := by
    let g := (semilinearMonomialEquiv u e σ).submoduleMap C
    simpa only [Cardinal.toNat_lift, Module.finrank] using (congrArg Cardinal.toNat
      (lift_rank_eq_of_equiv_equiv σ g.toAddEquiv σ.bijective
        (fun r x ↦ g.map_smulₛₗ r x))).symm
  exact Submodule.eq_of_le_of_finrank_eq hle hfin

/-- Over a prime field `ZMod p`, the semilinear automorphism group of a linear code coincides
with the image of its monomial automorphism group. -/
theorem semilinearAut_zmod_eq_map_monomialAut {p : ℕ} [Fact p.Prime] {ι : Type*}
    (C : LinearCode (ZMod p) ι) :
    semilinearAut C =
      (monomialAut C).map
        (MulAction.toPermHom ((ι → ZMod p) ≃ₗ[ZMod p] (ι → ZMod p)) (ι → ZMod p)) := by
  have : Subsingleton (ZMod p ≃+* ZMod p) := subsingleton_zmod_ringEquiv p
  exact semilinearAut_eq_map_monomialAut (C := C)

/-- Over the binary field `ZMod 2`, the semilinear automorphism group of a linear code coincides
with the image of its coordinate-permutation automorphism group. -/
theorem semilinearAut_zmod_two_eq_map_permutationAut {ι : Type*}
    (C : LinearCode (ZMod 2) ι) :
    semilinearAut C =
      (permutationAut C).map
        (MulAction.toPermHom ((ι → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2)) (ι → ZMod 2)) := by
  have : Subsingleton (ZMod 2)ˣ := subsingleton_zmod_two_units
  rw [semilinearAut_zmod_eq_map_monomialAut C, monomialAut_eq_permutationAut C]

/-- Group structure on the subtype of coordinate permutations stabilizing a linear code `C`. -/
scoped instance instGroupPermStabilizer {F ι : Type*} [Field F] (C : LinearCode F ι) :
    Group { σ : Equiv.Perm ι //
      C.map (LinearEquiv.funCongrLeft F F σ.symm).toLinearMap = C } where
  mul σ τ := ⟨σ.1 * τ.1, by
    rw [Equiv.Perm.mul_def, Equiv.symm_trans, LinearEquiv.funCongrLeft_comp,
      LinearEquiv.coe_trans, Submodule.map_comp, τ.2, σ.2]⟩
  one := ⟨1, by rw [Equiv.Perm.one_def]; simp⟩
  inv σ := ⟨σ.1⁻¹, by
    have h := (Submodule.map_symm_eq_iff (LinearEquiv.funCongrLeft F F σ.1.symm)).2 σ.2
    rw [Equiv.Perm.inv_def, Equiv.symm_symm]; exact h⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (one_mul a.1)
  mul_one a := Subtype.ext (mul_one a.1)
  inv_mul_cancel a := Subtype.ext (inv_mul_cancel a.1)

end AutomorphismGroup

/-! ### Matrix entrywise map and generator-matrix equivalence equations -/

section MatrixEquations

/-- Entrywise application of a ring homomorphism `φ : R →+* S` to a matrix `M : Matrix m n R`. -/
def matrixMapRingEquiv {m n R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    (φ : R →+* S) (M : Matrix m n R) : Matrix m n S :=
  M.map φ

/-- Definitional expansion of `matrixMapRingEquiv`. -/
theorem matrixMapRingEquiv_def {m n R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    (φ : R →+* S) (M : Matrix m n R) : matrixMapRingEquiv φ M = M.map φ := rfl

/-- Entrywise evaluation of `matrixMapRingEquiv`. -/
@[simp, grind =]
theorem matrixMapRingEquiv_apply {m n R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    (φ : R →+* S) (M : Matrix m n R) (i : m) (j : n) :
    matrixMapRingEquiv φ M i j = φ (M i j) := rfl

/-- `matrixMapRingEquiv` preserves matrix multiplication. -/
@[simp, grind =]
theorem matrixMapRingEquiv_mul {m n p R S : Type*} [Fintype n] [NonAssocSemiring R]
    [NonAssocSemiring S] (φ : R →+* S) (A : Matrix m n R) (B : Matrix n p R) :
    matrixMapRingEquiv φ (A * B) = matrixMapRingEquiv φ A * matrixMapRingEquiv φ B := by
  ext i k; simp [matrixMapRingEquiv_apply, Matrix.mul_apply, map_sum, map_mul]

/-- `matrixMapRingEquiv` sends the identity matrix to the identity matrix. -/
@[simp, grind =]
theorem matrixMapRingEquiv_one {n R S : Type*} [DecidableEq n] [NonAssocSemiring R]
    [NonAssocSemiring S] (φ : R →+* S) : matrixMapRingEquiv φ (1 : Matrix n n R) = 1 := by
  ext i j; by_cases h : i = j <;> simp [matrixMapRingEquiv_apply, Matrix.one_apply, h]

/-- `matrixMapRingEquiv` preserves permutation matrices. -/
@[simp, grind =]
theorem matrixMapRingEquiv_permMatrix {n R S : Type*} [DecidableEq n] [NonAssocSemiring R]
    [NonAssocSemiring S] (φ : R →+* S) (σ : Equiv.Perm n) :
    matrixMapRingEquiv φ (σ.permMatrix R) = σ.permMatrix S := by
  ext i j; by_cases h : j = σ i <;> simp [matrixMapRingEquiv_apply, PEquiv.toMatrix_apply, h]

/-- `matrixMapRingEquiv` commutes with `Matrix.diagonal`. -/
@[simp, grind =]
theorem matrixMapRingEquiv_diagonal {n R S : Type*} [DecidableEq n] [NonAssocSemiring R]
    [NonAssocSemiring S] (φ : R →+* S) (d : n → R) :
    matrixMapRingEquiv φ (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ φ (d i)) := by
  ext i j; by_cases h : i = j <;> simp [matrixMapRingEquiv_apply, h]

/-- **Left-factor uniqueness**: if the rows of `G` are linearly independent, then `Q₁ * G = Q₂ * G`
implies `Q₁ = Q₂`. -/
theorem eq_of_mul_eq_of_linearIndependent {F : Type*} [Field F] {m k n : Type*} [Fintype k]
    {G : Matrix k n F} (hG : LinearIndependent F G.row) {Q₁ Q₂ : Matrix m k F}
    (h : Q₁ * G = Q₂ * G) : Q₁ = Q₂ := by
  ext r i
  have h0 : (Q₁ - Q₂) * G = 0 := by rw [Matrix.sub_mul, h, sub_self]
  have hsum : ∑ l : k, (Q₁ r l - Q₂ r l) • G.row l = 0 := by
    ext j
    simpa [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      congrFun (congrFun h0 r) j
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hG (fun l ↦ Q₁ r l - Q₂ r l) hsum i)

private lemma generatedBy_semilinear_matrix {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (σ : Equiv.Perm (Fin n)) (lam : Fin n → Fˣ)
    (ρ : F ≃+* F) :
    (matrixMapRingEquiv ρ.toRingHom G * σ.permMatrix F *
        Matrix.diagonal (fun j ↦ (lam j : F))).generatedBy =
      (G.generatedBy).map
        (semilinearMonomialEquiv (fun i ↦ lam (σ i)) σ ρ).toLinearMap := by
  let H : Matrix (Fin k) (Fin n) F :=
    matrixMapRingEquiv ρ.toRingHom G * σ.permMatrix F * Matrix.diagonal (fun j ↦ (lam j : F))
  have hvec : ∀ b : Fin k → F,
      semilinearMonomialEquiv (fun i ↦ lam (σ i)) σ ρ (b ᵥ* G) = (fun r ↦ ρ (b r)) ᵥ* H := by
    intro b; ext j
    simp only [H, Matrix.mul_assoc, ← Matrix.vecMul_vecMul, Matrix.vecMul_diagonal,
      Matrix.vecMul_permMatrix, Function.comp_apply, semilinearMonomialEquiv_apply,
      Equiv.apply_symm_apply]
    rw [mul_comm (lam j : F)]; congr 1; simp [Matrix.vecMul_eq_sum, map_sum, map_mul]
  ext x; rw [Matrix.mem_generatedBy_iff, Submodule.mem_map]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, rfl⟩
    refine ⟨(fun r ↦ ρ.symm (a r)) ᵥ* G, Matrix.mem_generatedBy_iff.mpr ⟨_, rfl⟩, ?_⟩
    have h := hvec (fun r ↦ ρ.symm (a r))
    simp only [RingEquiv.apply_symm_apply] at h; exact h
  · rintro ⟨y, hy, rfl⟩; obtain ⟨b, rfl⟩ := Matrix.mem_generatedBy_iff.mp hy
    exact ⟨fun r ↦ ρ (b r), (hvec b).symm⟩

private lemma exists_gl_mul_eq_of_generatedBy_eq {F : Type*} [Field F] {k n : ℕ}
    {C : LinearCode F (Fin n)} {G : Matrix (Fin k) (Fin n) F}
    (hG : IsFullRankGenerator C G) {H : Matrix (Fin k) (Fin n) F}
    (hH : H.generatedBy = C) :
    ∃ Q : Matrix.GeneralLinearGroup (Fin k) F, Q.1 * G = H := by
  have hgen : G.generatedBy = C := (LinearCode.isGeneratorMatrix_def C G).mp hG.1
  let enc := hG.1.encodingEquiv hG.2
  let Qmat : Matrix (Fin k) (Fin k) F :=
    Matrix.of fun r ↦ enc.symm ⟨H.row r, hH ▸ H.row_mem_generatedBy r⟩
  have hQG : Qmat * G = H := by
    ext r j; simpa [Qmat, Matrix.mul_apply, Matrix.vecMul_eq_sum] using
      congrFun (hG.1.vecMul_encodingEquiv_symm_apply hG.2
        ⟨H.row r, hH ▸ H.row_mem_generatedBy r⟩) j
  have hsurj : Function.Surjective Qmat.vecMul := by
    intro a
    obtain ⟨v, hv⟩ := Matrix.mem_generatedBy_iff.mp
      (hH ▸ hgen ▸ Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩)
    refine ⟨v, congrFun (eq_of_mul_eq_of_linearIndependent hG.2 (by
      ext _ j; simpa [Matrix.mul_apply, Matrix.vecMul_eq_sum] using
        congrFun (by rw [Matrix.vecMul_vecMul, hQG, hv] : (v ᵥ* Qmat) ᵥ* G = a ᵥ* G) j)) 0⟩
  exact ⟨((Matrix.vecMul_surjective_iff_isUnit (A := Qmat)).mp hsurj).unit, hQG⟩

/-- **Matrix equation for semilinear equivalence (left-`ρ` form)**: two full-row-rank generator
matrices `G₁, G₂` of `[n, k]_q` codes `C₁, C₂` generate semilinearly equivalent codes if and only
if `Q * G₂ = ρ(G₁) * P * D` for some `Q ∈ GL_k(F)`, permutation matrix `P`, invertible diagonal
matrix `D`, and field automorphism `ρ`. -/
theorem isSemilinearEquivalent_iff_exists_matrix_eq {F : Type*} [Field F] {n k : ℕ}
    {C₁ C₂ : LinearCode F (Fin n)} {G₁ G₂ : Matrix (Fin k) (Fin n) F}
    (hG₁ : IsFullRankGenerator C₁ G₁) (hG₂ : IsFullRankGenerator C₂ G₂) :
    IsSemilinearEquivalent C₁ C₂ ↔
      ∃ (Q : Matrix.GeneralLinearGroup (Fin k) F) (σ : Equiv.Perm (Fin n))
        (lam : Fin n → Fˣ) (ρ : F ≃+* F),
        Q.1 * G₂ =
          matrixMapRingEquiv ρ.toRingHom G₁ * σ.permMatrix F *
            Matrix.diagonal (fun j ↦ (lam j : F)) := by
  constructor
  · intro h; rw [isSemilinearEquivalent_iff] at h
    obtain ⟨ρ, u, (σ : Equiv.Perm (Fin n)), hmap⟩ := h
    let lam : Fin n → Fˣ := fun j ↦ u (σ.symm j)
    have hH : (matrixMapRingEquiv ρ.toRingHom G₁ * σ.permMatrix F *
        Matrix.diagonal (fun j ↦ (lam j : F))).generatedBy = C₂ := by
      rw [generatedBy_semilinear_matrix G₁ σ lam ρ,
        (LinearCode.isGeneratorMatrix_def C₁ G₁).mp hG₁.1]
      convert hmap using 3; ext i; simp [lam]
    obtain ⟨Q, hQ⟩ := exists_gl_mul_eq_of_generatedBy_eq hG₂ hH
    exact ⟨Q, σ, lam, ρ, hQ⟩
  · rintro ⟨Q, σ, lam, ρ, hQ⟩
    refine isSemilinearEquivalent_iff.mpr ⟨ρ, fun i ↦ lam (σ i), σ, ?_⟩
    rw [← (LinearCode.isGeneratorMatrix_def C₁ G₁).mp hG₁.1,
      ← generatedBy_semilinear_matrix G₁ σ lam ρ, ← hQ,
      Matrix.generatedBy_mul_eq_of_isUnit Q.1 G₂ Q.isUnit,
      (LinearCode.isGeneratorMatrix_def C₂ G₂).mp hG₂.1]

/-- **Matrix equation for semilinear equivalence (right-`ρ` form)**: two full-row-rank generator
matrices `G₁, G₂` of `[n, k]_q` codes `C₁, C₂` generate semilinearly equivalent codes if and only
if `Q * G₂ = ρ(G₁ * P * D)` for some `Q ∈ GL_k(F)`, permutation matrix `P`, invertible diagonal
matrix `D`, and field automorphism `ρ`. -/
theorem isSemilinearEquivalent_iff_exists_matrix_map_eq {F : Type*} [Field F] {n k : ℕ}
    {C₁ C₂ : LinearCode F (Fin n)} {G₁ G₂ : Matrix (Fin k) (Fin n) F}
    (hG₁ : IsFullRankGenerator C₁ G₁) (hG₂ : IsFullRankGenerator C₂ G₂) :
    IsSemilinearEquivalent C₁ C₂ ↔
      ∃ (Q : Matrix.GeneralLinearGroup (Fin k) F) (σ : Equiv.Perm (Fin n))
        (lam : Fin n → Fˣ) (ρ : F ≃+* F),
        Q.1 * G₂ = matrixMapRingEquiv ρ.toRingHom
          (G₁ * σ.permMatrix F * Matrix.diagonal (fun j ↦ (lam j : F))) := by
  rw [isSemilinearEquivalent_iff_exists_matrix_eq hG₁ hG₂]
  refine ⟨fun ⟨Q, σ, lam, ρ, hQ⟩ ↦ ⟨Q, σ, fun j ↦ Units.map ρ.symm.toMonoidHom (lam j), ρ, ?_⟩,
    fun ⟨Q, σ, lam, ρ, hQ⟩ ↦ ⟨Q, σ, fun j ↦ Units.map ρ.toMonoidHom (lam j), ρ, ?_⟩⟩ <;>
    simpa [matrixMapRingEquiv_mul, matrixMapRingEquiv_permMatrix, matrixMapRingEquiv_diagonal]
      using hQ

private lemma generatedBy_monomial_matrix {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (σ : Equiv.Perm (Fin n)) (lam : Fin n → Fˣ) :
    (G * σ.permMatrix F * Matrix.diagonal (fun j ↦ (lam j : F))).generatedBy =
      (G.generatedBy).map (monomialEquiv (fun i ↦ lam (σ i)) σ :
        (Fin n → F) →ₗ[F] (Fin n → F)) := by
  have h1 := generatedBy_semilinear_matrix G σ lam (RingEquiv.refl F)
  have hGmap : matrixMapRingEquiv (RingEquiv.refl F).toRingHom G = G := by ext i j; rfl
  rw [hGmap, semilinearMonomialEquiv_refl] at h1
  ext y; have hy1 := congrArg (y ∈ ·) h1
  simp only [Submodule.mem_map, LinearEquiv.coe_coe] at hy1 ⊢
  exact iff_of_eq hy1

/-- **Matrix equation for monomial equivalence**: two full-row-rank generator matrices `G₁, G₂` of
`[n, k]_q` codes `C₁, C₂` generate monomially equivalent codes if and only if `Q * G₂ = G₁ * P * D`
for some `Q ∈ GL_k(F)`, permutation matrix `P`, and invertible diagonal matrix `D`. -/
theorem isMonomialEquivalent_iff_exists_matrix_eq {F : Type*} [Field F] {n k : ℕ}
    {C₁ C₂ : LinearCode F (Fin n)} {G₁ G₂ : Matrix (Fin k) (Fin n) F}
    (hG₁ : IsFullRankGenerator C₁ G₁) (hG₂ : IsFullRankGenerator C₂ G₂) :
    IsMonomialEquivalent C₁ C₂ ↔
      ∃ (Q : Matrix.GeneralLinearGroup (Fin k) F) (σ : Equiv.Perm (Fin n))
        (lam : Fin n → Fˣ),
        Q.1 * G₂ = G₁ * σ.permMatrix F * Matrix.diagonal (fun j ↦ (lam j : F)) := by
  constructor
  · intro h; rw [isMonomialEquivalent_iff] at h
    obtain ⟨u, (σ : Equiv.Perm (Fin n)), hmap⟩ := h
    let lam : Fin n → Fˣ := fun j ↦ u (σ.symm j)
    have hH : (G₁ * σ.permMatrix F * Matrix.diagonal (fun j ↦ (lam j : F))).generatedBy = C₂ := by
      rw [generatedBy_monomial_matrix, (LinearCode.isGeneratorMatrix_def C₁ G₁).mp hG₁.1]
      have hu : (fun i ↦ lam (σ i)) = u := funext fun i ↦ by simp [lam]
      simpa [hu] using hmap
    obtain ⟨Q, hQ⟩ := exists_gl_mul_eq_of_generatedBy_eq hG₂ hH
    exact ⟨Q, σ, lam, hQ⟩
  · rintro ⟨Q, σ, lam, hQ⟩
    refine isMonomialEquivalent_iff.mpr ⟨fun i ↦ lam (σ i), σ, ?_⟩
    rw [← (LinearCode.isGeneratorMatrix_def C₁ G₁).mp hG₁.1,
      ← generatedBy_monomial_matrix G₁ σ lam, ← hQ,
      Matrix.generatedBy_mul_eq_of_isUnit Q.1 G₂ Q.isUnit,
      (LinearCode.isGeneratorMatrix_def C₂ G₂).mp hG₂.1]

end MatrixEquations

/-! ### Subgroup of monomial matrices and automorphism group isomorphism -/

section MonomialMatrices

private lemma diagonal_mul_permMatrix {F : Type*} [Field F] {n : ℕ}
    (d : Fin n → F) (σ : Equiv.Perm (Fin n)) :
    Matrix.diagonal d * σ.permMatrix F =
      σ.permMatrix F * Matrix.diagonal (fun j ↦ d (σ.symm j)) := by
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  by_cases h : σ i = j
  · subst h; simp
  · simp [h]

/-- Construct an invertible `n × n` matrix in `GL_n(F)` from a permutation `σ` and nonzero
diagonal entries `lam`. -/
def monomialMatrixGL (F : Type*) [Field F] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (lam : Fin n → Fˣ) :
    Matrix.GeneralLinearGroup (Fin n) F where
  val := σ.permMatrix F * Matrix.diagonal (fun j ↦ (lam j : F))
  inv := σ⁻¹.permMatrix F * Matrix.diagonal (fun j ↦ (((lam (σ j))⁻¹ : Fˣ) : F))
  val_inv := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _),
      diagonal_mul_permMatrix (fun j ↦ (lam j : F)) σ⁻¹, ← Matrix.mul_assoc (σ.permMatrix F),
      ← Matrix.mul_assoc (σ.permMatrix F), ← Matrix.permMatrix_mul, inv_mul_cancel,
      Matrix.permMatrix_one, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
    ext i j; have hsymm : (σ⁻¹).symm i = σ i := rfl
    simp [Matrix.diagonal_apply, Matrix.one_apply, hsymm]
  inv_val := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _),
      diagonal_mul_permMatrix (fun j ↦ (((lam (σ j))⁻¹ : Fˣ) : F)) σ,
      ← Matrix.mul_assoc (σ⁻¹.permMatrix F), ← Matrix.mul_assoc (σ⁻¹.permMatrix F),
      ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one, Matrix.one_mul,
      Matrix.diagonal_mul_diagonal]
    ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]

/-- The underlying matrix of `monomialMatrixGL F σ lam`. -/
@[simp, grind =]
theorem coe_monomialMatrixGL (F : Type*) [Field F] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (lam : Fin n → Fˣ) :
    (monomialMatrixGL F σ lam : Matrix (Fin n) (Fin n) F) =
      σ.permMatrix F * Matrix.diagonal (fun j ↦ (lam j : F)) := rfl

/-- The subgroup of `GL_n(F)` consisting of invertible monomial matrices `P * D`, where `P` is a
permutation matrix and `D` is an invertible diagonal matrix. -/
def monomialMatrixSubgroup (F : Type*) [Field F] (n : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) F) where
  carrier := { M | ∃ (σ : Equiv.Perm (Fin n)) (lam : Fin n → Fˣ),
    M.1 = σ.permMatrix F * Matrix.diagonal (fun j ↦ (lam j : F)) }
  one_mem' := ⟨1, 1, by simp⟩
  mul_mem' := by
    rintro M₁ M₂ ⟨σ₁, lam₁, h₁⟩ ⟨σ₂, lam₂, h₂⟩
    refine ⟨σ₂ * σ₁, fun j ↦ lam₁ (σ₂.symm j) * lam₂ j, ?_⟩
    rw [Units.val_mul, h₁, h₂, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _),
      diagonal_mul_permMatrix (fun j ↦ (lam₁ j : F)) σ₂, ← Matrix.mul_assoc (σ₁.permMatrix F),
      ← Matrix.mul_assoc (σ₁.permMatrix F), ← Matrix.permMatrix_mul, Matrix.mul_assoc,
      Matrix.diagonal_mul_diagonal]
    simp
  inv_mem' := by
    rintro M ⟨σ, lam, hM⟩
    refine ⟨σ⁻¹, fun j ↦ (lam (σ j))⁻¹, ?_⟩
    have hunit : M = monomialMatrixGL F σ lam := Units.ext hM
    rw [hunit]; rfl

/-- Membership characterization of `monomialMatrixSubgroup`. -/
@[simp, grind =]
theorem mem_monomialMatrixSubgroup {F : Type*} [Field F] {n : ℕ}
    {M : Matrix.GeneralLinearGroup (Fin n) F} :
    M ∈ monomialMatrixSubgroup F n ↔
      ∃ (σ : Equiv.Perm (Fin n)) (lam : Fin n → Fˣ),
        M.1 = σ.permMatrix F * Matrix.diagonal (fun j ↦ (lam j : F)) := Iff.rfl

/-- Every `monomialMatrixGL F σ lam` belongs to `monomialMatrixSubgroup F n`. -/
theorem monomialMatrixGL_mem (F : Type*) [Field F] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (lam : Fin n → Fˣ) :
    monomialMatrixGL F σ lam ∈ monomialMatrixSubgroup F n := ⟨σ, lam, rfl⟩

/-- Group structure on the subtype of monomial matrices in `monomialMatrixSubgroup F n`
that stabilize the row space of a generator matrix `G`. -/
scoped instance instGroupMatrixAut {F : Type*} [Field F] {n k : ℕ} (G : Matrix (Fin k) (Fin n) F) :
    Group { M : monomialMatrixSubgroup F n //
      ∃ Q : Matrix.GeneralLinearGroup (Fin k) F, Q.1 * G = G * M.1.1 } where
  mul M₁ M₂ := ⟨M₁.1 * M₂.1, by
    obtain ⟨Q₁, hQ₁⟩ := M₁.2; obtain ⟨Q₂, hQ₂⟩ := M₂.2
    exact ⟨Q₁ * Q₂, by
      rw [Units.val_mul, Matrix.mul_assoc, hQ₂, ← Matrix.mul_assoc, hQ₁, Matrix.mul_assoc,
        Subgroup.coe_mul, Units.val_mul]⟩⟩
  one := ⟨1, ⟨1, by simp⟩⟩
  inv M := ⟨M.1⁻¹, by
    obtain ⟨Q, hQ⟩ := M.2; refine ⟨Q⁻¹, ?_⟩
    have hMinv : (M.1⁻¹ : monomialMatrixSubgroup F n).1.1 =
        (M.1 : Matrix.GeneralLinearGroup (Fin n) F)⁻¹.1 := rfl
    calc Q⁻¹.1 * G = Q⁻¹.1 * G * (M.1.1.1 * (M.1 : Matrix.GeneralLinearGroup (Fin n) F)⁻¹.1) := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
      _ = Q⁻¹.1 * (G * M.1.1.1) * (M.1 : Matrix.GeneralLinearGroup (Fin n) F)⁻¹.1 := by
          simp only [Matrix.mul_assoc]
      _ = Q⁻¹.1 * (Q.1 * G) * (M.1 : Matrix.GeneralLinearGroup (Fin n) F)⁻¹.1 := by rw [hQ]
      _ = G * (M.1⁻¹ : monomialMatrixSubgroup F n).1.1 := by
          rw [← Matrix.mul_assoc Q⁻¹.1 Q.1 G, ← Units.val_mul, inv_mul_cancel, Units.val_one,
            Matrix.one_mul, hMinv]⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (one_mul a.1)
  mul_one a := Subtype.ext (mul_one a.1)
  inv_mul_cancel a := Subtype.ext (inv_mul_cancel a.1)

end MonomialMatrices

end Papers.arxiv_2202_02086

end

public section

namespace Papers.arxiv_2202_02086

open Function Matrix TauCeti

section AutomorphismEquivs

private lemma perm_eq_of_funCongrLeft_eq {F ι : Type*} [Field F] {σ τ : Equiv.Perm ι}
    (h : LinearEquiv.funCongrLeft F F σ.symm = LinearEquiv.funCongrLeft F F τ.symm) :
    σ = τ := by
  classical
  ext i
  have h1 := congrFun (DFunLike.congr_fun h (Pi.single (M := fun _ ↦ F) i 1)) (σ i)
  by_contra hne
  have hij : τ.symm (σ i) ≠ i := fun h' ↦ hne ((Equiv.symm_apply_eq τ).mp h')
  simp [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
    Pi.single_eq_of_ne (M := fun _ ↦ F) hij 1] at h1

private noncomputable def permOfPermAut {F ι : Type*} [Field F] {C : LinearCode F ι}
    (f : permutationAut C) : Equiv.Perm ι :=
  Classical.choose (mem_permutationGroup.mp (permutationAut_le_permutationGroup f.2))

private lemma funCongrLeft_permOfPermAut {F ι : Type*} [Field F] {C : LinearCode F ι}
    (f : permutationAut C) : LinearEquiv.funCongrLeft F F (permOfPermAut f).symm = f.1 :=
  Classical.choose_spec (mem_permutationGroup.mp (permutationAut_le_permutationGroup f.2))

/-- Group isomorphism identifying `TauCeti.permutationAut C` with the subgroup of coordinate
permutations stabilizing `C`. -/
noncomputable def permutationAutEquivSubgroupPerm {F ι : Type*} [Field F]
    (C : LinearCode F ι) :
    permutationAut C ≃*
      { σ : Equiv.Perm ι //
        C.map (LinearEquiv.funCongrLeft F F σ.symm).toLinearMap = C } where
  toFun f := ⟨permOfPermAut f, by
    have hmap := (mem_permutationAut.mp f.2).2
    rw [← funCongrLeft_permOfPermAut f] at hmap; exact hmap⟩
  invFun σ := ⟨LinearEquiv.funCongrLeft F F σ.1.symm,
    mem_permutationAut.mpr ⟨funCongrLeft_mem_permutationGroup σ.1, σ.2⟩⟩
  left_inv f := Subtype.ext (funCongrLeft_permOfPermAut f)
  right_inv σ := Subtype.ext (perm_eq_of_funCongrLeft_eq (F := F) (funCongrLeft_permOfPermAut _))
  map_mul' f g := Subtype.ext (perm_eq_of_funCongrLeft_eq (F := F) (by
    change LinearEquiv.funCongrLeft F F (permOfPermAut (f * g)).symm =
      LinearEquiv.funCongrLeft F F (permOfPermAut f * permOfPermAut g).symm
    rw [funCongrLeft_permOfPermAut (f * g), Equiv.Perm.mul_def, Equiv.symm_trans,
      LinearEquiv.funCongrLeft_comp, ← LinearEquiv.mul_eq_trans, funCongrLeft_permOfPermAut f,
      funCongrLeft_permOfPermAut g]
    rfl))

/-- Over the binary field `ZMod 2`, `TauCeti.semilinearAut C` is isomorphic as a group to the
subgroup of coordinate permutations stabilizing `C`. -/
noncomputable def semilinearAutZModTwoEquivSubgroupPerm {ι : Type*}
    (C : LinearCode (ZMod 2) ι) :
    semilinearAut C ≃*
      { σ : Equiv.Perm ι //
        C.map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) σ.symm).toLinearMap = C } :=
  let φ := MulAction.toPermHom ((ι → ZMod 2) ≃ₗ[ZMod 2] (ι → ZMod 2)) (ι → ZMod 2)
  have hinj : Function.Injective φ := fun _ _ h ↦ LinearEquiv.ext fun x ↦ DFunLike.congr_fun h x
  ((MulEquiv.subgroupCongr (semilinearAut_zmod_two_eq_map_permutationAut C)).trans
    (Subgroup.equivMapOfInjective (permutationAut C) φ hinj).symm).trans
    (permutationAutEquivSubgroupPerm C)

private lemma perm_units_eq_of_permMatrix_mul_diagonal_eq {F : Type*} [Field F] {n : ℕ}
    {σ₁ σ₂ : Equiv.Perm (Fin n)} {lam₁ lam₂ : Fin n → Fˣ}
    (h : σ₁.permMatrix F * Matrix.diagonal (fun j ↦ (lam₁ j : F)) =
      σ₂.permMatrix F * Matrix.diagonal (fun j ↦ (lam₂ j : F))) : σ₁ = σ₂ ∧ lam₁ = lam₂ := by
  have hentry : ∀ i j : Fin n,
      (if σ₁ i = j then (lam₁ j : F) else 0) = (if σ₂ i = j then (lam₂ j : F) else 0) :=
    fun i j ↦ by simpa [Matrix.mul_diagonal, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      eq_comm] using congrFun (congrFun h i) j
  have hσ : σ₁ = σ₂ := Equiv.ext fun i ↦ by
    have h1 := hentry i (σ₁ i); simp only [↓reduceIte] at h1
    by_cases hne : σ₂ i = σ₁ i
    · exact hne.symm
    · simp only [hne, ↓reduceIte] at h1; exact False.elim ((lam₁ (σ₁ i)).ne_zero h1)
  refine ⟨hσ, ?_⟩; subst hσ; ext j; simpa using hentry (σ₁.symm j) j

/-- Explicit bijection between `monomialMatrixSubgroup F n` and
`Equiv.Perm (Fin n) × (Fin n → Fˣ)`. -/
noncomputable def monomialMatrixSubgroupEquiv (F : Type*) [Field F] (n : ℕ) :
    monomialMatrixSubgroup F n ≃ Equiv.Perm (Fin n) × (Fin n → Fˣ) where
  toFun M :=
    let hM := mem_monomialMatrixSubgroup.mp M.2
    (Classical.choose hM, Classical.choose (Classical.choose_spec hM))
  invFun p := ⟨monomialMatrixGL F p.1 p.2, monomialMatrixGL_mem F p.1 p.2⟩
  left_inv M := Subtype.ext (Units.ext
    (Classical.choose_spec (Classical.choose_spec (mem_monomialMatrixSubgroup.mp M.2))).symm)
  right_inv p :=
    let h := perm_units_eq_of_permMatrix_mul_diagonal_eq (Classical.choose_spec
      (Classical.choose_spec (mem_monomialMatrixSubgroup.mp (monomialMatrixGL_mem F p.1 p.2)))).symm
    Prod.ext h.1 h.2

/-- Evaluation of the inverse of `monomialMatrixSubgroupEquiv`. -/
@[simp]
theorem coe_monomialMatrixSubgroupEquiv_symm_apply (F : Type*) [Field F] (n : ℕ)
    (p : Equiv.Perm (Fin n) × (Fin n → Fˣ)) :
    (((monomialMatrixSubgroupEquiv F n).symm p : Matrix.GeneralLinearGroup (Fin n) F) :
      Matrix (Fin n) (Fin n) F) =
      p.1.permMatrix F * Matrix.diagonal (fun j ↦ (p.2 j : F)) := by rfl

/-- Evaluation of `monomialMatrixSubgroupEquiv` on a monomial matrix constructed from
`(σ, lam)`. -/
@[simp]
theorem monomialMatrixSubgroupEquiv_mk (F : Type*) [Field F] (n : ℕ)
    (σ : Equiv.Perm (Fin n)) (lam : Fin n → Fˣ) :
    monomialMatrixSubgroupEquiv F n ⟨monomialMatrixGL F σ lam, monomialMatrixGL_mem F σ lam⟩ =
      (σ, lam) := (monomialMatrixSubgroupEquiv F n).right_inv (σ, lam)

private def rowMatrixOfLinearMap {F : Type*} [Semiring F] {n : ℕ}
    (φ : (Fin n → F) →ₗ[F] (Fin n → F)) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j ↦ φ (Pi.single i 1) j

private lemma vecMul_rowMatrixOfLinearMap {F : Type*} [CommSemiring F] {n : ℕ}
    (φ : (Fin n → F) →ₗ[F] (Fin n → F)) (x : Fin n → F) : x ᵥ* rowMatrixOfLinearMap φ = φ x := by
  ext j
  have hx : (∑ i : Fin n, x i • Pi.single i (1 : F)) = x := by ext k; simp [Pi.single_apply]
  conv_rhs => rw [← hx, map_sum]
  simp [rowMatrixOfLinearMap, Matrix.vecMul_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private lemma rowMatrixOfLinearMap_comp {F : Type*} [CommSemiring F] {n : ℕ}
    (ψ φ : (Fin n → F) →ₗ[F] (Fin n → F)) :
    rowMatrixOfLinearMap (ψ.comp φ) = rowMatrixOfLinearMap φ * rowMatrixOfLinearMap ψ := by
  ext i j
  have h1 := congrFun (vecMul_rowMatrixOfLinearMap ψ (φ (Pi.single i 1))) j
  rw [← vecMul_rowMatrixOfLinearMap φ (Pi.single i 1), Matrix.vecMul_vecMul] at h1
  simpa [rowMatrixOfLinearMap, Matrix.vecMul] using h1.symm

private lemma rowMatrixOfLinearMap_id {F : Type*} [Semiring F] {n : ℕ} :
    rowMatrixOfLinearMap (LinearMap.id : (Fin n → F) →ₗ[F] (Fin n → F)) = 1 := by
  ext i j; by_cases hij : i = j <;> simp [rowMatrixOfLinearMap, Matrix.one_apply, hij, eq_comm]

private def glOfLinearEquiv {F : Type*} [Field F] {n : ℕ}
    (f : (Fin n → F) ≃ₗ[F] (Fin n → F)) : Matrix.GeneralLinearGroup (Fin n) F where
  val := rowMatrixOfLinearMap f.symm.toLinearMap
  inv := rowMatrixOfLinearMap f.toLinearMap
  val_inv := by rw [← rowMatrixOfLinearMap_comp]; convert rowMatrixOfLinearMap_id; ext x; simp
  inv_val := by rw [← rowMatrixOfLinearMap_comp]; convert rowMatrixOfLinearMap_id; ext x; simp

private def linearEquivOfGL {F : Type*} [Field F] {n : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin n) F) : (Fin n → F) ≃ₗ[F] (Fin n → F) where
  toFun x := x ᵥ* M⁻¹.1
  invFun y := y ᵥ* M.1
  left_inv x := by
    dsimp only
    rw [Matrix.vecMul_vecMul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.vecMul_one]
  right_inv y := by
    dsimp only
    rw [Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.vecMul_one]
  map_add' x y := by ext j; simp [Matrix.vecMul_eq_sum, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by ext j; simp [Matrix.vecMul_eq_sum, mul_assoc, Finset.mul_sum]

private lemma glOfLinearEquiv_mul {F : Type*} [Field F] {n : ℕ}
    (f g : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    glOfLinearEquiv (f * g) = glOfLinearEquiv f * glOfLinearEquiv g := by
  apply Units.ext
  have hsymm : (f * g).symm.toLinearMap = g.symm.toLinearMap.comp f.symm.toLinearMap := by
    ext x; rfl
  exact (congrArg rowMatrixOfLinearMap hsymm).trans (rowMatrixOfLinearMap_comp _ _)

private lemma glOfLinearEquiv_monomialEquiv {F : Type*} [Field F] {n : ℕ}
    (u : Fin n → Fˣ) (σ : Equiv.Perm (Fin n)) :
    glOfLinearEquiv (monomialEquiv u σ) = monomialMatrixGL F σ⁻¹ (fun j ↦ (u j)⁻¹) := by
  apply Units.ext; ext i j
  simp only [glOfLinearEquiv, rowMatrixOfLinearMap, Matrix.of_apply, LinearEquiv.coe_coe,
    monomialEquiv_symm, monomialEquiv_apply, Equiv.Perm.inv_def, Equiv.symm_symm,
    coe_monomialMatrixGL, Matrix.mul_diagonal, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  by_cases h : σ.symm i = j
  · subst h; simp [mul_comm]
  · simp [Option.mem_def, h,
      Pi.single_eq_of_ne (fun h' : σ j = i ↦ h ((Equiv.symm_apply_eq σ).mpr h'.symm))]

private lemma linearEquivOfGL_monomialMatrixGL {F : Type*} [Field F] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (lam : Fin n → Fˣ) :
    linearEquivOfGL (monomialMatrixGL F σ lam) = monomialEquiv (fun i ↦ (lam i)⁻¹) σ⁻¹ := by
  ext x j
  have hinv : ((monomialMatrixGL F σ lam)⁻¹ : Matrix.GeneralLinearGroup (Fin n) F).1 =
      σ⁻¹.permMatrix F * Matrix.diagonal (fun j ↦ (((lam (σ j))⁻¹ : Fˣ) : F)) := rfl
  change (x ᵥ* ((monomialMatrixGL F σ lam)⁻¹ : Matrix.GeneralLinearGroup (Fin n) F).1) j =
    monomialEquiv (fun i ↦ (lam i)⁻¹) σ⁻¹ x j
  rw [hinv, ← Matrix.vecMul_vecMul, Matrix.vecMul_diagonal, Matrix.vecMul_permMatrix]
  simp only [Function.comp_apply, monomialEquiv_apply, Equiv.Perm.inv_def, Equiv.symm_symm]
  rw [mul_comm]

/-- Given a full-row-rank generator matrix `G` of a code `C`, an explicit group isomorphism
between `TauCeti.monomialAut C` and the subgroup of monomial matrices `M` satisfying `Q * G = G * M`
for some `Q ∈ GL_k(F)`. -/
noncomputable def monomialAutEquivMatrixAut {F : Type*} [Field F] {n k : ℕ}
    {C : LinearCode F (Fin n)} {G : Matrix (Fin k) (Fin n) F}
    (hG : IsFullRankGenerator C G) :
    TauCeti.monomialAut C ≃*
      { M : monomialMatrixSubgroup F n //
        ∃ Q : Matrix.GeneralLinearGroup (Fin k) F, Q.1 * G = G * M.1.1 } where
  toFun f :=
    have hmem : glOfLinearEquiv f.1 ∈ monomialMatrixSubgroup F n := by
      obtain ⟨u, σ, hfu⟩ := mem_monomialGroup.mp (monomialAut_le_monomialGroup f.2)
      rw [← hfu, glOfLinearEquiv_monomialEquiv]
      exact monomialMatrixGL_mem F σ⁻¹ (fun j ↦ (u j)⁻¹)
    ⟨⟨glOfLinearEquiv f.1, hmem⟩, exists_gl_mul_eq_of_generatedBy_eq hG (by
      have hgen : G.generatedBy = C := (LinearCode.isGeneratorMatrix_def C G).mp hG.1
      have hsymm : C.map f.1.symm.toLinearMap = C :=
        (Submodule.map_symm_eq_iff f.1).2 (mem_monomialAut.mp f.2).2
      ext x; have hx : x ∈ C ↔ x ∈ C.map f.1.symm.toLinearMap := by rw [hsymm]
      rw [Matrix.mem_generatedBy_iff, hx, Submodule.mem_map]
      simp only [← hgen, Matrix.mem_generatedBy_iff]
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨a ᵥ* G, ⟨a, rfl⟩,
          ((Matrix.vecMul_vecMul a G (glOfLinearEquiv f.1).1).symm.trans
            (vecMul_rowMatrixOfLinearMap f.1.symm.toLinearMap (a ᵥ* G))).symm⟩
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
        exact ⟨a, (Matrix.vecMul_vecMul a G (glOfLinearEquiv f.1).1).symm.trans
          (vecMul_rowMatrixOfLinearMap f.1.symm.toLinearMap (a ᵥ* G))⟩)⟩
  invFun M :=
    have hmon : linearEquivOfGL M.1.1 ∈ monomialGroup F (Fin n) := by
      obtain ⟨σ, lam, hM⟩ := mem_monomialMatrixSubgroup.mp M.1.2
      have hunit : M.1.1 = monomialMatrixGL F σ lam := Units.ext hM
      rw [hunit, linearEquivOfGL_monomialMatrixGL]
      exact monomialEquiv_mem_monomialGroup (fun i ↦ (lam i)⁻¹) σ⁻¹
    ⟨linearEquivOfGL M.1.1, mem_monomialAut.mpr ⟨hmon, (Submodule.map_symm_eq_iff _).1 (by
      obtain ⟨Q, hQ⟩ := M.2
      have hgen : G.generatedBy = C := (LinearCode.isGeneratorMatrix_def C G).mp hG.1
      have hGM : (G * M.1.1.1).generatedBy = C := by
        rw [← hQ, Matrix.generatedBy_mul_eq_of_isUnit Q.1 G Q.isUnit, hgen]
      ext x; have hx : x ∈ C ↔ x ∈ (G * M.1.1.1).generatedBy := by rw [hGM]
      rw [Submodule.mem_map, hx, Matrix.mem_generatedBy_iff]
      simp only [← hgen, Matrix.mem_generatedBy_iff]
      constructor
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨a, (Matrix.vecMul_vecMul a G M.1.1.1).symm⟩
      · rintro ⟨a, rfl⟩; exact ⟨a ᵥ* G, ⟨a, rfl⟩, Matrix.vecMul_vecMul a G M.1.1.1⟩)⟩⟩
  left_inv f := Subtype.ext (LinearEquiv.ext fun x ↦ by
    have hinv : ((glOfLinearEquiv f.1)⁻¹ : Matrix.GeneralLinearGroup (Fin n) F).1 =
        rowMatrixOfLinearMap f.1.toLinearMap := rfl
    change (x ᵥ* ((glOfLinearEquiv f.1)⁻¹ : Matrix.GeneralLinearGroup (Fin n) F).1) = f.1 x
    rw [hinv, vecMul_rowMatrixOfLinearMap]; rfl)
  right_inv M := Subtype.ext (Subtype.ext (Units.ext (by
    ext i j; change (Pi.single i (1 : F) ᵥ* M.1.1.1) j = M.1.1.1 i j; simp [Matrix.vecMul])))
  map_mul' f g := by exact Subtype.ext (Subtype.ext (glOfLinearEquiv_mul f.1 g.1))

end AutomorphismEquivs

/-! ### Non-vacuity check on the `[4, 2, 3]_3` ternary tetracode -/

section SanityCheck

/-- `TauCeti.tetracodeGenerator` is a full-row-rank generator matrix for `TauCeti.tetracode`. -/
theorem isFullRankGenerator_tetracode :
    IsFullRankGenerator TauCeti.tetracode TauCeti.tetracodeGenerator := by
  refine ⟨TauCeti.tetracode_def ▸ TauCeti.tetracodeGenerator.isGeneratorMatrix_generatedBy, ?_⟩
  rw [Fintype.linearIndependent_iff]; intro g hg i
  fin_cases i
  · simpa [TauCeti.tetracodeGenerator_def, Fin.sum_univ_two] using congrFun hg 0
  · simpa [TauCeti.tetracodeGenerator_def, Fin.sum_univ_two] using congrFun hg 1

/-- `TauCeti.tetracode` is a `[4, 2, 3]_3` ternary linear code. -/
theorem isQaryCode_tetracode : IsQaryCode TauCeti.tetracode 2 3 :=
  ⟨TauCeti.finrank_tetracode, TauCeti.hammingMinDist_tetracode⟩

/-- Coordinate-permuted `[4, 2, 3]_3` code obtained from `TauCeti.tetracode` by swapping
the last two coordinates. -/
def tetracodePerm : LinearCode (ZMod 3) (Fin 4) :=
  TauCeti.tetracode.map (LinearEquiv.funCongrLeft (ZMod 3) (ZMod 3)
    (Equiv.swap (2 : Fin 4) 3).symm).toLinearMap

/-- `TauCeti.tetracode` and `tetracodePerm` are sequentially equivalent. -/
theorem isSeqCodeEquivalent_tetracode :
    IsSeqCodeEquivalent TauCeti.tetracode tetracodePerm :=
  Relation.ReflTransGen.single (ElementaryCodeStep.perm TauCeti.tetracode (Equiv.swap 2 3))

/-- `tetracodePerm` is also a `[4, 2, 3]_3` ternary linear code. -/
theorem isQaryCode_tetracodePerm : IsQaryCode tetracodePerm 2 3 :=
  isSeqCodeEquivalent_tetracode.isQaryCode isQaryCode_tetracode

end SanityCheck

end Papers.arxiv_2202_02086
