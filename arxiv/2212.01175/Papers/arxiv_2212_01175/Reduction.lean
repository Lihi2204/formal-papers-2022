module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Kauers, Jakob Moosbauer, "Flip
   Graphs for Matrix Multiplication", arXiv:2212.01175, https://arxiv.org/abs/2212.01175.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01175.Defs
public import Papers.arxiv_2212_01175.Symmetry

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Reductions, Splits, and Proposition 3

This module formalizes the reduction theory from Sections 2–3 of Manuel Kauers and Jakob
Moosbauer, *"Flip Graphs for Matrix Multiplication"* (`arXiv:2212.01175`).

## Main results

- `Papers.arxiv_2212_01175.reduction_example_identity`: the illustrative 3-to-2 tensor
  reduction identity from Section 2 (`main.tex` lines 238–243).
- `Papers.arxiv_2212_01175.exists_isReduction_of_isReducible`: every reducible matrix
  multiplication scheme admits a reduction to a scheme of strictly smaller rank.
- `Papers.arxiv_2212_01175.isStrictReductionAB_split` and
  `Papers.arxiv_2212_01175.isReduction_of_splitC`: splitting a rank-one tensor into two
  summands is the reverse of a strict 2-element reduction (Section 3, lines 514–518).
- `exists_scheme_rank_sub_one_of_isReducible`: **Proposition 3**, proving unconditionally over
  every field `K` (finite or infinite)
  and all `n, m, p : ℕ` that if there exists a reducible `(n, m, p)`-scheme of rank `r`,
  then there exists an `(n, m, p)`-scheme of rank `r - 1`.
-/

namespace Papers.arxiv_2212_01175

open scoped TensorProduct

public section

/-! ### Illustrative reduction example (Section 2) -/

section ReductionExample

variable {K : Type*} [Field K]

/-- The illustrative 3-to-2 rank-one tensor reduction identity from Section 2
(`main.tex`, lines 238–243 of `arXiv:2212.01175`). -/
theorem reduction_example_identity {U V W : Type*}
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (a₁₁ : U) (b₁₁ b₁₂ : V) (c₁₁ c₃₁ c₂₂ : W) :
    a₁₁ ⊗ₜ[K] b₁₁ ⊗ₜ[K] c₁₁ + a₁₁ ⊗ₜ[K] b₁₂ ⊗ₜ[K] c₃₁ +
      a₁₁ ⊗ₜ[K] (b₁₁ + b₁₂) ⊗ₜ[K] c₂₂ =
    a₁₁ ⊗ₜ[K] b₁₁ ⊗ₜ[K] (c₁₁ + c₂₂) + a₁₁ ⊗ₜ[K] b₁₂ ⊗ₜ[K] (c₃₁ + c₂₂) := by
  simp only [TensorProduct.tmul_add, TensorProduct.add_tmul]
  abel

end ReductionExample

/-! ### Reduction existence and splitting -/

section ReductionAndSplit

variable {K : Type*} [Field K]

/-- Every slot-`(1, 2)` reducible finite set of rank-one tensors admits a slot-`(1, 2)` reduction
with the same sum, all rank-one elements, and strictly smaller cardinality. -/
private lemma exists_isReductionAB_of_isReducibleAB {U V W : Type*}
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {S : Finset (U ⊗[K] V ⊗[K] W)} (hS : ∀ x ∈ S, IsRankOne K x)
    (hred : IsReducibleAB (K := K) S) :
    ∃ S' : Finset (U ⊗[K] V ⊗[K] W),
      IsReductionAB (K := K) S S' ∧
      (∀ y ∈ S', IsRankOne K y) ∧
      ∑ y ∈ S', y = ∑ x ∈ S, x ∧
      S'.card < S.card := by
  classical
  rcases (isReducibleAB_iff S).mp hred with ⟨I, hIS, hIne, A₀, B₀, Γ₀, hfac₀, hdim, hdep⟩
  rw [Fintype.not_linearIndependent_iff] at hdep
  rcases hdep with ⟨c, hcsum, t₀, hct0⟩
  -- Extend A₀, B₀, Γ₀ from `I` to all of `U ⊗ V ⊗ W`.
  let A : U ⊗[K] V ⊗[K] W → U := fun x ↦ if hx : x ∈ I then A₀ ⟨x, hx⟩ else 0
  let B : U ⊗[K] V ⊗[K] W → V := fun x ↦ if hx : x ∈ I then B₀ ⟨x, hx⟩ else 0
  let Γ : U ⊗[K] V ⊗[K] W → W := fun x ↦ if hx : x ∈ I then Γ₀ ⟨x, hx⟩ else 0
  have hfac : ∀ x ∈ I, x = A x ⊗ₜ[K] B x ⊗ₜ[K] Γ x := fun x hx ↦ by
    simpa [A, B, Γ, hx] using hfac₀ ⟨x, hx⟩
  -- Every A₀ x is nonzero since x ∈ I ⊆ S is rank-one.
  have hA0_ne : ∀ x : I, A₀ x ≠ 0 := fun x ↦ by
    have hx0 : (x : U ⊗[K] V ⊗[K] W) ≠ 0 := (hS x.1 (hIS x.2)).ne_zero K
    rw [hfac₀ x] at hx0
    exact (tmul3_ne_zero_iff.mp hx0).1
  have _ : FiniteDimensional K (Submodule.span K (Set.range A₀)) :=
    FiniteDimensional.span_of_finite K (Set.finite_range A₀)
  have hspan_eq : ∀ x : I, Submodule.span K ({A₀ x} : Set U) =
      Submodule.span K (Set.range A₀) := fun x ↦ by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span ⟨x, rfl⟩
    · rw [finrank_span_singleton (hA0_ne x), hdim]
  have hα_ex : ∀ x : U ⊗[K] V ⊗[K] W, ∃ α : K, x ∈ I.erase t₀.1 → A t₀.1 = α • A x := fun x ↦ by
    by_cases hx : x ∈ I.erase t₀.1
    · have hxI : x ∈ I := (Finset.mem_erase.mp hx).2
      have hmem : A₀ t₀ ∈ Submodule.span K ({A₀ ⟨x, hxI⟩} : Set U) := by
        rw [hspan_eq ⟨x, hxI⟩]
        exact Submodule.subset_span ⟨t₀, rfl⟩
      rw [Submodule.mem_span_singleton] at hmem
      rcases hmem with ⟨α, hα⟩
      exact ⟨α, fun _ ↦ by simpa [A, t₀.2, hxI] using hα.symm⟩
    · exact ⟨0, fun h ↦ absurd h hx⟩
  choose α hα using hα_ex
  let β : U ⊗[K] V ⊗[K] W → K := fun x ↦
    if hx : x ∈ I then -(c t₀)⁻¹ * c ⟨x, hx⟩ else 0
  -- Express B t₀ as a linear combination of B x for x ∈ I.erase t₀.1.
  have hB : B t₀.1 = ∑ x ∈ I.erase t₀.1, β x • B x := by
    have hsumI : ∑ x ∈ I, (if hx : x ∈ I then c ⟨x, hx⟩ else 0) • B x = 0 := by
      have h1 : (∑ x ∈ I, (if hx : x ∈ I then c ⟨x, hx⟩ else 0) • B x) =
          ∑ x : I, c x • B₀ x := by
        rw [← Finset.sum_attach I]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp [B, x.2]
      rw [h1, hcsum]
    rw [← Finset.add_sum_erase _ _ t₀.2] at hsumI
    simp only [t₀.2, ↓reduceDIte] at hsumI
    have hctB : c t₀ • B t₀.1 = -(∑ x ∈ I.erase t₀.1,
        (if hx : x ∈ I then c ⟨x, hx⟩ else 0) • B x) := eq_neg_of_add_eq_zero_left hsumI
    calc B t₀.1 = (c t₀)⁻¹ • (c t₀ • B t₀.1) := by rw [inv_smul_smul₀ hct0]
      _ = (c t₀)⁻¹ • -(∑ x ∈ I.erase t₀.1,
            (if hx : x ∈ I then c ⟨x, hx⟩ else 0) • B x) := by rw [hctB]
      _ = ∑ x ∈ I.erase t₀.1, β x • B x := by
        rw [smul_neg, ← neg_smul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hxI : x ∈ I := (Finset.mem_erase.mp hx).2
        simp only [β, hxI, ↓reduceDIte, smul_smul]
  -- Form the reduced multiset M.
  let f : U ⊗[K] V ⊗[K] W → U ⊗[K] V ⊗[K] W :=
    fun x ↦ A x ⊗ₜ[K] B x ⊗ₜ[K] (Γ x + (α x * β x) • Γ t₀.1)
  let M : Multiset (U ⊗[K] V ⊗[K] W) := (S \ I).val + (I.erase t₀.1).val.map f
  have hM_sum : M.sum = ∑ x ∈ S, x := by
    have hmap : ((I.erase t₀.1).val.map f).sum = ∑ x ∈ I, x := by
      change ∑ x ∈ I.erase t₀.1, f x = ∑ x ∈ I, x
      have hsplit : ∑ x ∈ I.erase t₀.1, f x =
          (∑ x ∈ I.erase t₀.1, A x ⊗ₜ[K] B x ⊗ₜ[K] Γ x) +
          ∑ x ∈ I.erase t₀.1, A x ⊗ₜ[K] B x ⊗ₜ[K] ((α x * β x) • Γ t₀.1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [f, TensorProduct.tmul_add]
      have hterm1 : ∑ x ∈ I.erase t₀.1, A x ⊗ₜ[K] B x ⊗ₜ[K] Γ x =
          ∑ x ∈ I.erase t₀.1, x := Finset.sum_congr rfl fun x hx ↦
        (hfac x (Finset.mem_erase.mp hx).2).symm
      have hterm2 : ∑ x ∈ I.erase t₀.1, A x ⊗ₜ[K] B x ⊗ₜ[K] ((α x * β x) • Γ t₀.1) = t₀.1 := by
        calc ∑ x ∈ I.erase t₀.1, A x ⊗ₜ[K] B x ⊗ₜ[K] ((α x * β x) • Γ t₀.1)
            = ∑ x ∈ I.erase t₀.1, A t₀.1 ⊗ₜ[K] (β x • B x) ⊗ₜ[K] Γ t₀.1 := by
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              rw [hα x hx]
              simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul, mul_comm]
          _ = A t₀.1 ⊗ₜ[K] (∑ x ∈ I.erase t₀.1, β x • B x) ⊗ₜ[K] Γ t₀.1 := by
              simp only [TensorProduct.tmul_sum, TensorProduct.sum_tmul]
          _ = A t₀.1 ⊗ₜ[K] B t₀.1 ⊗ₜ[K] Γ t₀.1 := by rw [← hB]
          _ = t₀.1 := (hfac t₀.1 t₀.2).symm
      rw [hsplit, hterm1, hterm2, add_comm, Finset.add_sum_erase I (fun x ↦ x) t₀.2]
    have hs : (S \ I).val.sum = ∑ x ∈ S \ I, x := by
      rw [Finset.sum_eq_multiset_sum, Multiset.map_id']
    rw [Multiset.sum_add, hmap, hs]
    exact Finset.sum_sdiff hIS
  obtain ⟨S', hcol⟩ := exists_multisetCollapse (K := K) M
  have hS'_r1 : ∀ y ∈ S', IsRankOne K y := by
    refine hcol.isRankOne_of_mem fun x hx ↦ ?_
    rw [Multiset.mem_add] at hx
    rcases hx with hx | hx
    · right
      exact hS x (Finset.sdiff_subset hx)
    · rcases Multiset.mem_map.mp hx with ⟨z, _, rfl⟩
      by_cases hf0 : f z = 0
      · exact Or.inl hf0
      · exact Or.inr (IsRankOne.of_tmul_ne_zero K hf0)
  have hRedAB : IsReductionAB (K := K) S S' :=
    (isReductionAB_iff S S').mpr ⟨I, hIS, t₀.1, t₀.2, A, B, Γ, α, β, hfac, hα, hB, hcol⟩
  exact ⟨S', hRedAB, hS'_r1, hcol.sum_eq.trans hM_sum, card_lt_of_isReductionAB hRedAB⟩

/-- Pull back a reduction along a rank-one-preserving linear equivalence on the 3-tensor space. -/
private lemma exists_scheme_of_isReducibleAB_map {n m p : ℕ} {U V W : Type*}
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (e : MatrixMulTensorSpace K n m p ≃ₗ[K] U ⊗[K] V ⊗[K] W)
    (he_r1 : ∀ x, IsRankOne K (e x) ↔ IsRankOne K x)
    (S : MatrixMulScheme K n m p)
    (hred : IsReducibleAB (K := K) (S.tensors.map e.toEquiv.toEmbedding)) :
    ∃ S' : MatrixMulScheme K n m p,
      IsReductionAB (K := K)
        (S.tensors.map e.toEquiv.toEmbedding)
        (S'.tensors.map e.toEquiv.toEmbedding) ∧
      S'.rank < S.rank := by
  have hmap_r1 : ∀ y ∈ S.tensors.map e.toEquiv.toEmbedding, IsRankOne K y := by
    intro y hy
    rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact (he_r1 x).mpr (S.rankOne_mem x hx)
  obtain ⟨T', hRedAB, hT'_r1, hT'_sum, hT'_card⟩ :=
    exists_isReductionAB_of_isReducibleAB hmap_r1 hred
  let S' : MatrixMulScheme K n m p :=
    { tensors := T'.map e.symm.toEquiv.toEmbedding
      rankOne_mem := fun x hx ↦ by
        rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
        have : e (e.symm y) = y := e.apply_symm_apply y
        exact (he_r1 (e.symm y)).mp (this.symm ▸ hT'_r1 y hy)
      sum_eq := by
        simp only [Finset.sum_map, Equiv.coe_toEmbedding, LinearEquiv.coe_toEquiv]
        rw [← map_sum, hT'_sum]
        simp only [Finset.sum_map, Equiv.coe_toEmbedding, LinearEquiv.coe_toEquiv]
        rw [← map_sum, LinearEquiv.symm_apply_apply, S.sum_eq] }
  have hS'_map : S'.tensors.map e.toEquiv.toEmbedding = T' := by
    ext y
    simp only [S', Finset.mem_map, Equiv.coe_toEmbedding, LinearEquiv.coe_toEquiv]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rwa [e.apply_symm_apply]
    · intro hy
      exact ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩
  refine ⟨S', hS'_map.symm ▸ hRedAB, ?_⟩
  rw [MatrixMulScheme.rank_eq_card, MatrixMulScheme.rank_eq_card]
  simpa [S', Finset.card_map] using hT'_card

private lemma isRankOne_swapAB_iff {U V W : Type*}
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (x : U ⊗[K] V ⊗[K] W) : IsRankOne K (swapAB (K := K) x) ↔ IsRankOne K x := by
  constructor
  · intro h; obtain ⟨hne, b, a, c, hEq⟩ := (isRankOne_iff K).mp h
    have hx : x = a ⊗ₜ[K] b ⊗ₜ[K] c := (swapAB (K := K)).injective (by rw [hEq, swapAB_tmul])
    exact hx ▸ IsRankOne.of_tmul_ne_zero K fun h0 ↦ hne (by rw [hx, h0, map_zero])
  · intro h; obtain ⟨hne, a, b, c, rfl⟩ := (isRankOne_iff K).mp h
    rw [swapAB_tmul]
    exact IsRankOne.of_tmul_ne_zero K fun h0 ↦
      hne ((swapAB (K := K)).injective (by rw [swapAB_tmul, h0, map_zero]))

private lemma isRankOne_swapBC_iff {U V W : Type*}
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (x : U ⊗[K] V ⊗[K] W) : IsRankOne K (swapBC (K := K) x) ↔ IsRankOne K x := by
  constructor
  · intro h; obtain ⟨hne, a, c, b, hEq⟩ := (isRankOne_iff K).mp h
    have hx : x = a ⊗ₜ[K] b ⊗ₜ[K] c := (swapBC (K := K)).injective (by rw [hEq, swapBC_tmul])
    exact hx ▸ IsRankOne.of_tmul_ne_zero K fun h0 ↦ hne (by rw [hx, h0, map_zero])
  · intro h; obtain ⟨hne, a, b, c, rfl⟩ := (isRankOne_iff K).mp h
    rw [swapBC_tmul]
    exact IsRankOne.of_tmul_ne_zero K fun h0 ↦
      hne ((swapBC (K := K)).injective (by rw [swapBC_tmul, h0, map_zero]))

private lemma isRankOne_rotLeft_iff {U V W : Type*}
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (x : U ⊗[K] V ⊗[K] W) : IsRankOne K (rotLeft (K := K) x) ↔ IsRankOne K x := by
  constructor
  · intro h; obtain ⟨hne, b, c, a, hEq⟩ := (isRankOne_iff K).mp h
    have hx : x = a ⊗ₜ[K] b ⊗ₜ[K] c := (rotLeft (K := K)).injective (by rw [hEq, rotLeft_tmul])
    exact hx ▸ IsRankOne.of_tmul_ne_zero K fun h0 ↦ hne (by rw [hx, h0, map_zero])
  · intro h; obtain ⟨hne, a, b, c, rfl⟩ := (isRankOne_iff K).mp h
    rw [rotLeft_tmul]
    exact IsRankOne.of_tmul_ne_zero K fun h0 ↦
      hne ((rotLeft (K := K)).injective (by rw [rotLeft_tmul, h0, map_zero]))

private lemma isRankOne_rotRight_iff {U V W : Type*}
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (x : U ⊗[K] V ⊗[K] W) : IsRankOne K (rotRight (K := K) x) ↔ IsRankOne K x := by
  constructor
  · intro h; obtain ⟨hne, c, a, b, hEq⟩ := (isRankOne_iff K).mp h
    have hx : x = a ⊗ₜ[K] b ⊗ₜ[K] c := (rotRight (K := K)).injective (by rw [hEq, rotRight_tmul])
    exact hx ▸ IsRankOne.of_tmul_ne_zero K fun h0 ↦ hne (by rw [hx, h0, map_zero])
  · intro h; obtain ⟨hne, a, b, c, rfl⟩ := (isRankOne_iff K).mp h
    rw [rotRight_tmul]
    exact IsRankOne.of_tmul_ne_zero K fun h0 ↦
      hne ((rotRight (K := K)).injective (by rw [rotRight_tmul, h0, map_zero]))

private lemma isRankOne_swapAC_iff {U V W : Type*}
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (x : U ⊗[K] V ⊗[K] W) : IsRankOne K (swapAC (K := K) x) ↔ IsRankOne K x := by
  constructor
  · intro h; obtain ⟨hne, c, b, a, hEq⟩ := (isRankOne_iff K).mp h
    have hx : x = a ⊗ₜ[K] b ⊗ₜ[K] c := (swapAC (K := K)).injective (by rw [hEq, swapAC_tmul])
    exact hx ▸ IsRankOne.of_tmul_ne_zero K fun h0 ↦ hne (by rw [hx, h0, map_zero])
  · intro h; obtain ⟨hne, a, b, c, rfl⟩ := (isRankOne_iff K).mp h
    rw [swapAC_tmul]
    exact IsRankOne.of_tmul_ne_zero K fun h0 ↦
      hne ((swapAC (K := K)).injective (by rw [swapAC_tmul, h0, map_zero]))

/-- Every reducible `(n, m, p)`-matrix multiplication scheme admits a reduction to a scheme of
strictly smaller rank (Proposition 3 / Section 3 of `arXiv:2212.01175`). -/
theorem exists_isReduction_of_isReducible {n m p : ℕ} {S : MatrixMulScheme K n m p}
    (hred : IsReducible S) :
    ∃ S' : MatrixMulScheme K n m p, IsReduction S S' ∧ S'.rank < S.rank := by
  rcases (isReducible_iff S).mp hred with h | h | h | h | h | h
  · obtain ⟨T', hRedAB, hT'_r1, hT'_sum, hT'_card⟩ :=
      exists_isReductionAB_of_isReducibleAB S.rankOne_mem h
    let S' : MatrixMulScheme K n m p :=
      { tensors := T'
        rankOne_mem := hT'_r1
        sum_eq := hT'_sum.trans S.sum_eq }
    exact ⟨S', (isReduction_iff S S').mpr (Or.inl hRedAB), by
      rw [MatrixMulScheme.rank_eq_card, MatrixMulScheme.rank_eq_card]; exact hT'_card⟩
  · obtain ⟨S', hRed, hlt⟩ :=
      exists_scheme_of_isReducibleAB_map (swapAB (K := K)) (isRankOne_swapAB_iff (K := K)) S h
    exact ⟨S', (isReduction_iff S S').mpr (Or.inr (Or.inl hRed)), hlt⟩
  · obtain ⟨S', hRed, hlt⟩ :=
      exists_scheme_of_isReducibleAB_map (swapBC (K := K)) (isRankOne_swapBC_iff (K := K)) S h
    exact ⟨S', (isReduction_iff S S').mpr (Or.inr (Or.inr (Or.inl hRed))), hlt⟩
  · obtain ⟨S', hRed, hlt⟩ :=
      exists_scheme_of_isReducibleAB_map (rotRight (K := K)) (isRankOne_rotRight_iff (K := K)) S h
    exact ⟨S', (isReduction_iff S S').mpr (Or.inr (Or.inr (Or.inr (Or.inl hRed)))), hlt⟩
  · obtain ⟨S', hRed, hlt⟩ :=
      exists_scheme_of_isReducibleAB_map (rotLeft (K := K)) (isRankOne_rotLeft_iff (K := K)) S h
    exact ⟨S', (isReduction_iff S S').mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hRed))))), hlt⟩
  · obtain ⟨S', hRed, hlt⟩ :=
      exists_scheme_of_isReducibleAB_map (swapAC (K := K)) (isRankOne_swapAC_iff (K := K)) S h
    exact ⟨S', (isReduction_iff S S').mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hRed))))), hlt⟩

/-- Splitting a single tensor `A ⊗ B ⊗ (Γ₁ + Γ₂)` in a finite set `S` into `A ⊗ B ⊗ Γ₁` and
`A ⊗ B ⊗ Γ₂` is the reverse of a strict 2-element slot-`(1, 2)` reduction
(Section 3, lines 514–518 of `arXiv:2212.01175`). -/
theorem isStrictReductionAB_split {U V W : Type*}
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [DecidableEq (U ⊗[K] V ⊗[K] W)]
    {S : Finset (U ⊗[K] V ⊗[K] W)} (hS0 : ∀ x ∈ S, x ≠ 0)
    {A : U} {B : V} {Γ₁ Γ₂ : W}
    (hmem : A ⊗ₜ[K] B ⊗ₜ[K] (Γ₁ + Γ₂) ∈ S)
    (hne : A ⊗ₜ[K] B ⊗ₜ[K] Γ₁ ≠ A ⊗ₜ[K] B ⊗ₜ[K] Γ₂)
    (h1not : A ⊗ₜ[K] B ⊗ₜ[K] Γ₁ ∉ S.erase (A ⊗ₜ[K] B ⊗ₜ[K] (Γ₁ + Γ₂)))
    (h2not : A ⊗ₜ[K] B ⊗ₜ[K] Γ₂ ∉ S.erase (A ⊗ₜ[K] B ⊗ₜ[K] (Γ₁ + Γ₂))) :
    IsStrictReductionAB (K := K)
      (insert (A ⊗ₜ[K] B ⊗ₜ[K] Γ₁)
        (insert (A ⊗ₜ[K] B ⊗ₜ[K] Γ₂) (S.erase (A ⊗ₜ[K] B ⊗ₜ[K] (Γ₁ + Γ₂))))) S := by
  set t := A ⊗ₜ[K] B ⊗ₜ[K] (Γ₁ + Γ₂)
  set t₁ := A ⊗ₜ[K] B ⊗ₜ[K] Γ₁
  set t₂ := A ⊗ₜ[K] B ⊗ₜ[K] Γ₂
  set S' := insert t₁ (insert t₂ (S.erase t))
  rw [isStrictReductionAB_iff]
  refine ⟨{t₁, t₂}, ?_, t₂, by simp, fun _ ↦ A, fun _ ↦ B,
    fun x ↦ if x = t₁ then Γ₁ else Γ₂, fun _ ↦ 1, fun _ ↦ 1, ?_, ?_, ?_, ?_, hS0⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [S']
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · simp [t₁]
    · simp [t₂, Ne.symm hne]
  · intro x _
    simp
  · have herase : ({t₁, t₂} : Finset _).erase t₂ = {t₁} := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h, h'⟩ ↦ h'.resolve_right h, fun hx ↦ ⟨hx ▸ hne, Or.inl hx⟩⟩
    rw [herase, Finset.sum_singleton, one_smul]
  · have herase : ({t₁, t₂} : Finset _).erase t₂ = {t₁} := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h, h'⟩ ↦ h'.resolve_right h, fun hx ↦ ⟨hx ▸ hne, Or.inl hx⟩⟩
    have hsdiff : S' \ {t₁, t₂} = S.erase t := by
      ext x
      simp only [S', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | hx, hnot⟩
        · exact absurd (Or.inl rfl) hnot
        · exact absurd (Or.inr rfl) hnot
        · exact hx
      · intro hx
        refine ⟨Or.inr (Or.inr hx), ?_⟩
        rintro (rfl | rfl)
        · exact h1not hx
        · exact h2not hx
    rw [hsdiff, herase]
    simp only [Finset.singleton_val, Multiset.map_singleton, ↓reduceIte, mul_one, one_smul]
    have hval : (S.erase t).val + {t} = S.val := by
      rw [add_comm]
      exact (Finset.insert_val_of_notMem (Finset.notMem_erase t S)).symm.trans
        (congrArg Finset.val (Finset.insert_erase hmem))
    simpa [t, Ne.symm hne] using hval

/-- Splitting a tensor in the third factor of a matrix multiplication scheme gives a scheme `S'`
with `IsReduction S' S` (Section 3, lines 514–518 of `arXiv:2212.01175`). -/
theorem isReduction_of_splitC {n m p : ℕ} [DecidableEq (MatrixMulTensorSpace K n m p)]
    (S : MatrixMulScheme K n m p)
    {A : Matrix (Fin n) (Fin m) K} {B : Matrix (Fin m) (Fin p) K}
    {Γ₁ Γ₂ : Matrix (Fin p) (Fin n) K}
    (hmem : A ⊗ₜ[K] B ⊗ₜ[K] (Γ₁ + Γ₂) ∈ S.tensors)
    (h1ne : A ⊗ₜ[K] B ⊗ₜ[K] Γ₁ ≠ 0) (h2ne : A ⊗ₜ[K] B ⊗ₜ[K] Γ₂ ≠ 0)
    (hne : A ⊗ₜ[K] B ⊗ₜ[K] Γ₁ ≠ A ⊗ₜ[K] B ⊗ₜ[K] Γ₂)
    (h1not : A ⊗ₜ[K] B ⊗ₜ[K] Γ₁ ∉ S.tensors.erase (A ⊗ₜ[K] B ⊗ₜ[K] (Γ₁ + Γ₂)))
    (h2not : A ⊗ₜ[K] B ⊗ₜ[K] Γ₂ ∉ S.tensors.erase (A ⊗ₜ[K] B ⊗ₜ[K] (Γ₁ + Γ₂))) :
    ∃ S' : MatrixMulScheme K n m p,
      S'.tensors = insert (A ⊗ₜ[K] B ⊗ₜ[K] Γ₁)
        (insert (A ⊗ₜ[K] B ⊗ₜ[K] Γ₂) (S.tensors.erase (A ⊗ₜ[K] B ⊗ₜ[K] (Γ₁ + Γ₂)))) ∧
      IsReduction S' S := by
  set t := A ⊗ₜ[K] B ⊗ₜ[K] (Γ₁ + Γ₂)
  set t₁ := A ⊗ₜ[K] B ⊗ₜ[K] Γ₁
  set t₂ := A ⊗ₜ[K] B ⊗ₜ[K] Γ₂
  let S' : MatrixMulScheme K n m p :=
    { tensors := insert t₁ (insert t₂ (S.tensors.erase t))
      rankOne_mem := fun x hx ↦ by
        simp only [Finset.mem_insert] at hx
        rcases hx with rfl | rfl | hx
        · exact IsRankOne.of_tmul_ne_zero K h1ne
        · exact IsRankOne.of_tmul_ne_zero K h2ne
        · exact S.rankOne_mem x (Finset.mem_of_mem_erase hx)
      sum_eq := by
        have h1not' : t₁ ∉ insert t₂ (S.tensors.erase t) := by
          simp only [Finset.mem_insert, not_or]
          exact ⟨hne, h1not⟩
        rw [Finset.sum_insert h1not', Finset.sum_insert h2not, ← add_assoc]
        have hadd : t₁ + t₂ = t := by simp [t₁, t₂, t, TensorProduct.tmul_add]
        rw [hadd, Finset.add_sum_erase S.tensors (fun x ↦ x) hmem, S.sum_eq] }
  refine ⟨S', rfl, (isReduction_iff S' S).mpr (Or.inl ?_)⟩
  exact (isStrictReductionAB_split (fun x hx ↦ (S.rankOne_mem x hx).ne_zero K)
    hmem hne h1not h2not).toIsReductionAB

/-- Splitting a tensor in the second factor of a matrix multiplication scheme gives a scheme `S'`
with `IsReduction S' S`. -/
theorem isReduction_of_splitB {n m p : ℕ} [DecidableEq (MatrixMulTensorSpace K n m p)]
    (S : MatrixMulScheme K n m p)
    {A : Matrix (Fin n) (Fin m) K} {B₁ B₂ : Matrix (Fin m) (Fin p) K}
    {Γ : Matrix (Fin p) (Fin n) K}
    (hmem : A ⊗ₜ[K] (B₁ + B₂) ⊗ₜ[K] Γ ∈ S.tensors)
    (h1ne : A ⊗ₜ[K] B₁ ⊗ₜ[K] Γ ≠ 0) (h2ne : A ⊗ₜ[K] B₂ ⊗ₜ[K] Γ ≠ 0)
    (hne : A ⊗ₜ[K] B₁ ⊗ₜ[K] Γ ≠ A ⊗ₜ[K] B₂ ⊗ₜ[K] Γ)
    (h1not : A ⊗ₜ[K] B₁ ⊗ₜ[K] Γ ∉ S.tensors.erase (A ⊗ₜ[K] (B₁ + B₂) ⊗ₜ[K] Γ))
    (h2not : A ⊗ₜ[K] B₂ ⊗ₜ[K] Γ ∉ S.tensors.erase (A ⊗ₜ[K] (B₁ + B₂) ⊗ₜ[K] Γ)) :
    ∃ S' : MatrixMulScheme K n m p,
      S'.tensors = insert (A ⊗ₜ[K] B₁ ⊗ₜ[K] Γ)
        (insert (A ⊗ₜ[K] B₂ ⊗ₜ[K] Γ) (S.tensors.erase (A ⊗ₜ[K] (B₁ + B₂) ⊗ₜ[K] Γ))) ∧
      IsReduction S' S := by
  classical
  set t := A ⊗ₜ[K] (B₁ + B₂) ⊗ₜ[K] Γ
  set t₁ := A ⊗ₜ[K] B₁ ⊗ₜ[K] Γ
  set t₂ := A ⊗ₜ[K] B₂ ⊗ₜ[K] Γ
  let S' : MatrixMulScheme K n m p :=
    { tensors := insert t₁ (insert t₂ (S.tensors.erase t))
      rankOne_mem := fun x hx ↦ by
        simp only [Finset.mem_insert] at hx
        rcases hx with rfl | rfl | hx
        · exact IsRankOne.of_tmul_ne_zero K h1ne
        · exact IsRankOne.of_tmul_ne_zero K h2ne
        · exact S.rankOne_mem x (Finset.mem_of_mem_erase hx)
      sum_eq := by
        have h1not' : t₁ ∉ insert t₂ (S.tensors.erase t) := by
          simp only [Finset.mem_insert, not_or]
          exact ⟨hne, h1not⟩
        rw [Finset.sum_insert h1not', Finset.sum_insert h2not, ← add_assoc]
        have hadd : t₁ + t₂ = t := by
          simp [t₁, t₂, t, TensorProduct.tmul_add, TensorProduct.add_tmul]
        rw [hadd, Finset.add_sum_erase S.tensors (fun x ↦ x) hmem, S.sum_eq] }
  refine ⟨S', rfl, (isReduction_iff S' S).mpr (Or.inr (Or.inr (Or.inl ?_)))⟩
  let E := swapBC (K := K) (U := Matrix (Fin n) (Fin m) K)
    (V := Matrix (Fin m) (Fin p) K) (W := Matrix (Fin p) (Fin n) K)
  have hS_map : (S'.tensors.map E.toEquiv.toEmbedding) =
      insert (A ⊗ₜ[K] Γ ⊗ₜ[K] B₁)
        (insert (A ⊗ₜ[K] Γ ⊗ₜ[K] B₂)
          ((S.tensors.map E.toEquiv.toEmbedding).erase (A ⊗ₜ[K] Γ ⊗ₜ[K] (B₁ + B₂)))) := by
    ext y
    simp only [S', Finset.mem_map, Finset.mem_insert, Finset.mem_erase, Equiv.coe_toEmbedding,
      LinearEquiv.coe_toEquiv]
    constructor
    · rintro ⟨x, rfl | rfl | ⟨hxt, hxS⟩, rfl⟩
      · exact Or.inl (swapBC_tmul A B₁ Γ)
      · exact Or.inr (Or.inl (swapBC_tmul A B₂ Γ))
      · refine Or.inr (Or.inr ⟨fun hEq ↦ hxt (E.injective (hEq.trans (swapBC_tmul A _ Γ).symm)),
          ⟨x, hxS, rfl⟩⟩)
    · rintro (rfl | rfl | ⟨hyne, x, hxS, rfl⟩)
      · exact ⟨t₁, Or.inl rfl, swapBC_tmul A B₁ Γ⟩
      · exact ⟨t₂, Or.inr (Or.inl rfl), swapBC_tmul A B₂ Γ⟩
      · refine ⟨x, Or.inr (Or.inr ⟨fun hxt ↦ hyne (hxt ▸ swapBC_tmul A (B₁ + B₂) Γ), hxS⟩), rfl⟩
  rw [hS_map]
  refine (isStrictReductionAB_split ?_ ?_ ?_ ?_ ?_).toIsReductionAB
  · intro y hy
    rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact fun h0 ↦ (S.rankOne_mem x hx).ne_zero K (E.injective (by simpa using h0))
  · exact Finset.mem_map.mpr ⟨t, hmem, swapBC_tmul A (B₁ + B₂) Γ⟩
  · intro hEq
    exact hne (E.injective (by simpa [E, t₁, t₂] using hEq))
  · intro hIn
    rw [Finset.mem_erase] at hIn
    rcases Finset.mem_map.mp hIn.2 with ⟨x, hxS, hEx⟩
    have hxt1 : x = t₁ := E.injective (hEx.trans (swapBC_tmul A B₁ Γ).symm)
    have hxt : x ≠ t := fun h ↦ hIn.1 (hEx.symm.trans (h ▸ swapBC_tmul A (B₁ + B₂) Γ))
    exact h1not (Finset.mem_erase.mpr ⟨hxt1 ▸ hxt, hxt1 ▸ hxS⟩)
  · intro hIn
    rw [Finset.mem_erase] at hIn
    rcases Finset.mem_map.mp hIn.2 with ⟨x, hxS, hEx⟩
    have hxt2 : x = t₂ := E.injective (hEx.trans (swapBC_tmul A B₂ Γ).symm)
    have hxt : x ≠ t := fun h ↦ hIn.1 (hEx.symm.trans (h ▸ swapBC_tmul A (B₁ + B₂) Γ))
    exact h2not (Finset.mem_erase.mpr ⟨hxt2 ▸ hxt, hxt2 ▸ hxS⟩)

end ReductionAndSplit

/-! ### Proposition 3 over arbitrary fields -/

section Proposition3

variable {K : Type*} [Field K]

private lemma two_le_card_of_isReducibleAB {U V W : Type*}
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {T : Finset (U ⊗[K] V ⊗[K] W)}
    (hT0 : ∀ x ∈ T, x ≠ 0) (hT : IsReducibleAB (K := K) T) : 2 ≤ T.card := by
  rcases (isReducibleAB_iff T).mp hT with ⟨I, hIT, hIne, A, B, Γ, hfac, _, hdep⟩
  have hI2 : 2 ≤ I.card := by
    by_contra hlt
    have h1 : I.card = 1 := by
      have hpos := Finset.card_pos.mpr hIne
      omega
    rcases Finset.card_eq_one.mp h1 with ⟨x, rfl⟩
    apply hdep
    rw [Fintype.linearIndependent_iff]
    intro g hsum i
    have hi : i = ⟨x, Finset.mem_singleton_self x⟩ := Subtype.ext (Finset.mem_singleton.mp i.2)
    subst hi
    have hsum1 : g ⟨x, Finset.mem_singleton_self x⟩ • B ⟨x, Finset.mem_singleton_self x⟩ = 0 := by
      have huniq : ∑ j : ↥({x} : Finset _), g j • B j =
          g ⟨x, Finset.mem_singleton_self x⟩ • B ⟨x, Finset.mem_singleton_self x⟩ := by
        rw [Fintype.sum_unique]
        congr 1
      exact huniq.symm.trans hsum
    have hBne : B ⟨x, Finset.mem_singleton_self x⟩ ≠ 0 := by
      have hx0 := hT0 x (hIT (Finset.mem_singleton_self x))
      have hfac1 : x = A ⟨x, Finset.mem_singleton_self x⟩ ⊗ₜ[K]
          B ⟨x, Finset.mem_singleton_self x⟩ ⊗ₜ[K] Γ ⟨x, Finset.mem_singleton_self x⟩ :=
        hfac ⟨x, Finset.mem_singleton_self x⟩
      rw [hfac1] at hx0
      exact (tmul3_ne_zero_iff.mp hx0).2.1
    exact (smul_eq_zero.mp hsum1).resolve_right hBne
  exact hI2.trans (Finset.card_le_card hIT)

private lemma two_le_card_of_isReducibleAB_map {n m p : ℕ} {U V W : Type*}
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (e : MatrixMulTensorSpace K n m p ≃ₗ[K] U ⊗[K] V ⊗[K] W)
    {S : MatrixMulScheme K n m p}
    (h : IsReducibleAB (K := K) (S.tensors.map e.toEquiv.toEmbedding)) :
    2 ≤ S.tensors.card := by
  simpa [Finset.card_map] using two_le_card_of_isReducibleAB (fun y hy ↦ by
    rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact fun h0 ↦ (S.rankOne_mem x hx).ne_zero K (e.injective (by simpa using h0))) h

/-- Every reducible scheme has rank at least `2` and all three matrix dimensions positive. -/
private lemma two_le_rank_and_dims_pos_of_isReducible {n m p : ℕ}
    {S : MatrixMulScheme K n m p} (hred : IsReducible S) :
    2 ≤ S.rank ∧ 0 < n ∧ 0 < m ∧ 0 < p := by
  have h2 : 2 ≤ S.rank := by
    rw [MatrixMulScheme.rank_eq_card]
    rcases (isReducible_iff S).mp hred with h | h | h | h | h | h
    · exact two_le_card_of_isReducibleAB (fun x hx ↦ (S.rankOne_mem x hx).ne_zero K) h
    · exact two_le_card_of_isReducibleAB_map (swapAB (K := K)) h
    · exact two_le_card_of_isReducibleAB_map (swapBC (K := K)) h
    · exact two_le_card_of_isReducibleAB_map (rotRight (K := K)) h
    · exact two_le_card_of_isReducibleAB_map (rotLeft (K := K)) h
    · exact two_le_card_of_isReducibleAB_map (swapAC (K := K)) h
  have hneS : S.tensors.Nonempty :=
    Finset.card_pos.mp (by rw [← MatrixMulScheme.rank_eq_card]; omega)
  rcases hneS with ⟨x, hx⟩
  obtain ⟨hx0, A, B, Γ, rfl⟩ := (isRankOne_iff K).mp (S.rankOne_mem x hx)
  have ⟨hA, hB, hΓ⟩ := tmul3_ne_zero_iff.mp hx0
  have hn : 0 < n := by
    by_contra hn0; obtain rfl : n = 0 := by omega
    exact hA (Matrix.ext fun i _ ↦ Fin.elim0 i)
  have hm : 0 < m := by
    by_contra hm0; obtain rfl : m = 0 := by omega
    exact hB (Matrix.ext fun j _ ↦ Fin.elim0 j)
  have hp : 0 < p := by
    by_contra hp0; obtain rfl : p = 0 := by omega
    exact hΓ (Matrix.ext fun k _ ↦ Fin.elim0 k)
  exact ⟨h2, hn, hm, hp⟩

/-- When `n, m, p > 0`, `matrixMulTensor K n m p` is nonzero. -/
private lemma matrixMulTensor_ne_zero {n m p : ℕ} (hn : 0 < n) (hm : 0 < m) (hp : 0 < p) :
    matrixMulTensor K n m p ≠ 0 := by
  intro h0
  have hc := congrArg (tensorCoord K ⟨0, hn⟩ ⟨0, hm⟩ ⟨0, hm⟩ ⟨0, hp⟩ ⟨0, hp⟩ ⟨0, hn⟩) h0
  simp only [tensorCoord_matrixMulTensor, map_zero, and_self, ↓reduceIte] at hc
  exact one_ne_zero hc

/-- When `n, m, p > 0` and `2 ≤ n * m * p`, `matrixMulTensor K n m p` is not rank-one. -/
private lemma not_isRankOne_matrixMulTensor {n m p : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hp : 0 < p) (h2 : 2 ≤ n * m * p) :
    ¬ IsRankOne K (matrixMulTensor K n m p) := by
  intro hr1
  obtain ⟨_, A, B, Γ, hEq⟩ := (isRankOne_iff K).mp hr1
  have hcoord : ∀ i₁ i₂ j₁ j₂ k₁ k₂,
      A i₁ i₂ * B j₁ j₂ * Γ k₁ k₂ =
        if i₂ = j₁ ∧ j₂ = k₁ ∧ k₂ = i₁ then (1 : K) else 0 := fun i₁ i₂ j₁ j₂ k₁ k₂ ↦ by
    have := congrArg (tensorCoord K i₁ i₂ j₁ j₂ k₁ k₂) hEq.symm
    simpa [tensorCoord_matrixMulTensor, tensorCoord_tmul] using this
  let i0 : Fin n := ⟨0, hn⟩
  let j0 : Fin m := ⟨0, hm⟩
  let k0 : Fin p := ⟨0, hp⟩
  have h000 : A i0 j0 * B j0 k0 * Γ k0 i0 = 1 := by
    simpa [i0, j0, k0] using hcoord i0 j0 j0 k0 k0 i0
  have hA0 : A i0 j0 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (h000.symm ▸ one_ne_zero))
  have hB0 : B j0 k0 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (h000.symm ▸ one_ne_zero))
  have hΓ0 : Γ k0 i0 ≠ 0 := right_ne_zero_of_mul (h000.symm ▸ one_ne_zero)
  have hcases : 2 ≤ n ∨ 2 ≤ m ∨ 2 ≤ p := by
    by_contra hall
    push Not at hall
    have hnm : n * m ≤ 1 := Nat.mul_le_mul (by omega : n ≤ 1) (by omega : m ≤ 1)
    have hnmp : n * m * p ≤ 1 := Nat.mul_le_mul hnm (by omega : p ≤ 1)
    omega
  rcases hcases with hn2 | hm2 | hp2
  · let i1 : Fin n := ⟨1, hn2⟩
    have hi01 : i1 ≠ i0 := by simp [i0, i1, Fin.ext_iff]
    have h1 : A i1 j0 * B j0 k0 * Γ k0 i1 = 1 := by
      simpa [i1, j0, k0] using hcoord i1 j0 j0 k0 k0 i1
    have hΓ1 : Γ k0 i1 ≠ 0 := right_ne_zero_of_mul (h1.symm ▸ one_ne_zero)
    have h0 : A i0 j0 * B j0 k0 * Γ k0 i1 = 0 := by
      simpa [i0, i1, j0, k0, hi01] using hcoord i0 j0 j0 k0 k0 i1
    exact mul_ne_zero (mul_ne_zero hA0 hB0) hΓ1 h0
  · let j1 : Fin m := ⟨1, hm2⟩
    have hj01 : j0 ≠ j1 := by simp [j0, j1, Fin.ext_iff]
    have h1 : A i0 j1 * B j1 k0 * Γ k0 i0 = 1 := by
      simpa [i0, j1, k0] using hcoord i0 j1 j1 k0 k0 i0
    have hB1 : B j1 k0 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (h1.symm ▸ one_ne_zero))
    have h0 : A i0 j0 * B j1 k0 * Γ k0 i0 = 0 := by
      simpa [i0, j0, j1, k0, hj01] using hcoord i0 j0 j1 k0 k0 i0
    exact mul_ne_zero (mul_ne_zero hA0 hB1) hΓ0 h0
  · let k1 : Fin p := ⟨1, hp2⟩
    have hk01 : k0 ≠ k1 := by simp [k0, k1, Fin.ext_iff]
    have h1 : A i0 j0 * B j0 k1 * Γ k1 i0 = 1 := by
      simpa [i0, j0, k1] using hcoord i0 j0 j0 k1 k1 i0
    have hΓ1 : Γ k1 i0 ≠ 0 := right_ne_zero_of_mul (h1.symm ▸ one_ne_zero)
    have h0 : A i0 j0 * B j0 k0 * Γ k1 i0 = 0 := by
      simpa [i0, j0, k0, k1, hk01] using hcoord i0 j0 j0 k0 k1 i0
    exact mul_ne_zero (mul_ne_zero hA0 hB0) hΓ1 h0

/-- Over an infinite field `K`, any nonempty scheme of rank `r` can be expanded to rank `r + 1`
by splitting one tensor into `c • x + (1 - c) • x`. -/
private lemma exists_scheme_rank_add_one_of_infinite [Infinite K] {n m p : ℕ}
    (S : MatrixMulScheme K n m p) (hpos : 0 < S.rank) :
    ∃ S' : MatrixMulScheme K n m p, S'.rank = S.rank + 1 := by
  classical
  have hneS : S.tensors.Nonempty :=
    Finset.card_pos.mp (by rw [← MatrixMulScheme.rank_eq_card]; exact hpos)
  rcases hneS with ⟨x, hx⟩
  obtain ⟨hx0, A, B, Γ, rfl⟩ := (isRankOne_iff K).mp (S.rankOne_mem x hx)
  set t := A ⊗ₜ[K] B ⊗ₜ[K] Γ
  have hfin1 : ({c : K | c = 0 ∨ c = 1 ∨ c = 1 - c}).Finite := by
    have hsub : {c : K | c = 0 ∨ c = 1 ∨ c = 1 - c} ⊆ ({0, 1, (2 : K)⁻¹} : Set K) := by
      rintro c (rfl | rfl | hc)
      · simp
      · simp
      · have h2c : (2 : K) * c = 1 := by linear_combination hc
        have h2ne : (2 : K) ≠ 0 := fun h2 ↦ by rw [h2, zero_mul] at h2c; exact zero_ne_one h2c
        have : c = (2 : K)⁻¹ := eq_inv_of_mul_eq_one_right h2c
        simp [this]
    exact (Set.toFinite ({0, 1, (2 : K)⁻¹} : Set K)).subset hsub
  have hfin2 : ({c : K | c • t ∈ S.tensors}).Finite := by
    have hinj : Function.Injective (fun c : K ↦ c • t) := fun c₁ c₂ h ↦ by
      dsimp only at h
      have : (c₁ - c₂) • t = 0 := by rw [sub_smul, h, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hx0)
    exact S.tensors.finite_toSet.preimage hinj.injOn
  have hfin3 : ({c : K | (1 - c) • t ∈ S.tensors}).Finite := by
    have hinj : Function.Injective (fun c : K ↦ (1 - c) • t) := fun c₁ c₂ h ↦ by
      dsimp only at h
      have : ((1 - c₁) - (1 - c₂)) • t = 0 := by rw [sub_smul, h, sub_self]
      have hsub := (smul_eq_zero.mp this).resolve_right hx0
      linear_combination -hsub
    exact S.tensors.finite_toSet.preimage hinj.injOn
  obtain ⟨c, -, hcnot⟩ := Set.Infinite.exists_notMem_finite (Set.infinite_univ (α := K))
    ((hfin1.union hfin2).union hfin3)
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hcnot
  rcases hcnot with ⟨⟨⟨hc0, hc1, hc2⟩, hct1⟩, hct2⟩
  have h1c0 : 1 - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hc1)
  have h1ne : A ⊗ₜ[K] B ⊗ₜ[K] (c • Γ) ≠ 0 := by
    rw [TensorProduct.tmul_smul]; exact smul_ne_zero hc0 hx0
  have h2ne : A ⊗ₜ[K] B ⊗ₜ[K] ((1 - c) • Γ) ≠ 0 := by
    rw [TensorProduct.tmul_smul]; exact smul_ne_zero h1c0 hx0
  have hne12 : A ⊗ₜ[K] B ⊗ₜ[K] (c • Γ) ≠ A ⊗ₜ[K] B ⊗ₜ[K] ((1 - c) • Γ) := by
    intro hEq
    rw [TensorProduct.tmul_smul, TensorProduct.tmul_smul] at hEq
    have : (c - (1 - c)) • t = 0 := by rw [sub_smul, hEq, sub_self]
    exact hc2 (sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hx0))
  have haddΓ : c • Γ + (1 - c) • Γ = Γ := by rw [← add_smul, add_sub_cancel, one_smul]
  have hmem' : A ⊗ₜ[K] B ⊗ₜ[K] (c • Γ + (1 - c) • Γ) ∈ S.tensors := haddΓ.symm ▸ hx
  have h1not : A ⊗ₜ[K] B ⊗ₜ[K] (c • Γ) ∉ S.tensors.erase (A ⊗ₜ[K] B ⊗ₜ[K] (c • Γ + (1 - c) • Γ)) :=
    fun h ↦ hct1 (by simpa [t, TensorProduct.tmul_smul] using Finset.mem_of_mem_erase h)
  have h2not : A ⊗ₜ[K] B ⊗ₜ[K] ((1 - c) • Γ) ∉
      S.tensors.erase (A ⊗ₜ[K] B ⊗ₜ[K] (c • Γ + (1 - c) • Γ)) :=
    fun h ↦ hct2 (by simpa [t, TensorProduct.tmul_smul] using Finset.mem_of_mem_erase h)
  obtain ⟨S', hS'_tensors, _⟩ :=
    isReduction_of_splitC S hmem' h1ne h2ne hne12 h1not h2not
  refine ⟨S', ?_⟩
  rw [MatrixMulScheme.rank_eq_card, MatrixMulScheme.rank_eq_card, hS'_tensors]
  have h1not' : A ⊗ₜ[K] B ⊗ₜ[K] (c • Γ) ∉
      insert (A ⊗ₜ[K] B ⊗ₜ[K] ((1 - c) • Γ))
        (S.tensors.erase (A ⊗ₜ[K] B ⊗ₜ[K] (c • Γ + (1 - c) • Γ))) := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨hne12, h1not⟩
  rw [Finset.card_insert_of_notMem h1not', Finset.card_insert_of_notMem h2not]
  have he := Finset.card_erase_add_one hmem'
  omega

/-- Over a finite field with `|K| ≥ 3`, the sum of all elements in any finite `K`-vector space is
zero. -/
private lemma sum_univ_eq_zero_of_three_le_card_field {W : Type*}
    [AddCommGroup W] [Module K W] [Fintype K] [Fintype W]
    (hK : 3 ≤ Fintype.card K) : ∑ x : W, x = 0 := by
  classical
  have hne : (Finset.univ.erase (0 : K) |>.erase (1 : K)).Nonempty := by
    rw [← Finset.card_pos,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    omega
  rcases hne with ⟨a, ha⟩
  have ha1 : a ≠ 1 := (Finset.mem_erase.mp ha).1
  have ha0 : a ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
  have hsmul : a • ∑ x : W, x = ∑ x : W, x := by
    rw [Finset.smul_sum]
    let e : W ≃ W :=
      { toFun := fun x ↦ a • x
        invFun := fun x ↦ a⁻¹ • x
        left_inv := fun x ↦ inv_smul_smul₀ ha0 x
        right_inv := fun x ↦ smul_inv_smul₀ ha0 x }
    exact Fintype.sum_equiv e (fun x ↦ a • x) id (fun _ ↦ rfl)
  have hsub : (a - 1) • ∑ x : W, x = 0 := by
    rw [sub_smul, one_smul, hsmul, sub_self]
  exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr ha1)

omit [Field K] in
private lemma card_matrix_fin [Fintype K] (a b : ℕ) :
    Fintype.card (Matrix (Fin a) (Fin b) K) = Fintype.card K ^ (a * b) := by
  change Fintype.card (Fin a → Fin b → K) = Fintype.card K ^ (a * b)
  rw [Fintype.card_congr (Equiv.curry (Fin a) (Fin b) K).symm, Fintype.card_fun,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- In a finite matrix space `Matrix (Fin a) (Fin b) K` of cardinality at least `4`, the sum of
all matrices is zero. -/
private lemma sum_univ_matrix_eq_zero {a b : ℕ} [Fintype K]
    (hcard : 4 ≤ Fintype.card (Matrix (Fin a) (Fin b) K)) :
    ∑ M : Matrix (Fin a) (Fin b) K, M = 0 := by
  classical
  by_cases hK : 3 ≤ Fintype.card K
  · exact sum_univ_eq_zero_of_three_le_card_field hK
  · have hK2 : Fintype.card K = 2 := by have : 2 ≤ Fintype.card K := Fintype.one_lt_card; omega
    have hpair : ({0, 1} : Finset K) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_univ, hK2, Finset.card_pair zero_ne_one])
    have h2K : (2 : K) = 0 := by
      have hm : (2 : K) ∈ ({0, 1} : Finset K) := hpair.symm ▸ Finset.mem_univ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h0 | h1
      · exact h0
      · exact absurd (by linear_combination h1 : (1 : K) = 0) one_ne_zero
    have hab : 2 ≤ a * b := by
      rw [card_matrix_fin, hK2] at hcard
      by_contra hlt
      have : 2 ^ (a * b) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    ext i j
    rw [Matrix.sum_apply, Matrix.zero_apply]
    have hex : ∃ p : Fin a × Fin b, p ≠ (i, j) := by
      refine Fintype.exists_ne_of_one_lt_card ?_ (i, j)
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega
    rcases hex with ⟨⟨i', j'⟩, hne⟩
    let A := Finset.univ.filter (fun M : Matrix (Fin a) (Fin b) K ↦ M i' j' = 0)
    let τ : Matrix (Fin a) (Fin b) K → Matrix (Fin a) (Fin b) K :=
      fun M ↦ M + Matrix.single i' j' (1 : K)
    have hτ_inj : Function.Injective τ := fun _ _ h ↦ add_right_cancel h
    have hτ_apply : ∀ M, (τ M) i j = M i j := fun M ↦ by
      simp only [τ, Matrix.add_apply, Matrix.single_apply]
      have : ¬ (i' = i ∧ j' = j) := fun ⟨hi, hj⟩ ↦ hne (Prod.ext hi hj)
      simp [this]
    have hpart : Finset.univ = A ∪ A.image τ := by
      ext M
      simp only [A, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
        Finset.mem_image, true_iff]
      by_cases h0 : M i' j' = 0
      · exact Or.inl h0
      · right
        have h1 : M i' j' = 1 := by
          have hm : M i' j' ∈ ({0, 1} : Finset K) := hpair.symm ▸ Finset.mem_univ _
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          exact hm.resolve_left h0
        refine ⟨τ M, ?_, ?_⟩
        · simp only [τ, Matrix.add_apply, Matrix.single_apply, and_self, ↓reduceIte, h1]
          linear_combination h2K
        · ext u v
          simp only [τ, Matrix.add_apply, Matrix.single_apply]
          split_ifs
          · linear_combination h2K
          · simp
    have hdisj : Disjoint A (A.image τ) := by
      rw [Finset.disjoint_left]
      intro M hM hM'
      rw [Finset.mem_filter] at hM
      rcases Finset.mem_image.mp hM' with ⟨N, hN, rfl⟩
      rw [Finset.mem_filter] at hN
      have : (τ N) i' j' = 1 := by simp [τ, hN.2]
      rw [hM.2] at this
      exact zero_ne_one this
    rw [hpart, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ hτ_inj h),
      Finset.sum_congr rfl fun M _ ↦ hτ_apply M, ← two_mul, h2K, zero_mul]

/-- In any finite `K`-vector space `W` with `|W| ≥ 4` and `∑ x : W, x = 0`, every nonzero vector
`v` is a sum of `k` distinct nonzero vectors for every `1 ≤ k ≤ |W| - 2`. -/
private lemma finset_nonzero_sum_eq_of_card {W : Type*}
    [AddCommGroup W] [Module K W] [Fintype W]
    (hW : 4 ≤ Fintype.card W) (hsum0 : ∑ x : W, x = 0)
    (v : W) (hv : v ≠ 0) (k : ℕ) (h1 : 1 ≤ k) (h2 : k + 2 ≤ Fintype.card W) :
    ∃ A : Finset W, (∀ x ∈ A, x ≠ 0) ∧ A.card = k ∧ ∑ x ∈ A, x = v := by
  classical
  have hlow : ∀ m : ℕ, 1 ≤ m → 2 * m ≤ Fintype.card W →
      ∃ A : Finset W, (∀ x ∈ A, x ≠ 0) ∧ A.card = m ∧ ∑ x ∈ A, x = v := by
    intro m hm1 hm2
    induction m with
    | zero => omega
    | succ j ih =>
      by_cases hj : j = 0
      · subst hj
        exact ⟨{v}, fun x hx ↦ (Finset.mem_singleton.mp hx) ▸ hv, Finset.card_singleton v, by simp⟩
      · obtain ⟨A, hA0, hAcard, hAsum⟩ := ih (by omega) (by omega)
        rcases Finset.card_pos.mp (by omega : 0 < A.card) with ⟨a, haA⟩
        have ha0 : a ≠ 0 := hA0 a haA
        let A0 := insert (0 : W) A
        let A1 := A0.image (fun y ↦ a - y)
        let A2 : Finset W := if (2 : K) = 0 then ∅ else {(2 : K)⁻¹ • a}
        let Bad := (A0 ∪ A1) ∪ A2
        have h0notA : (0 : W) ∉ A := fun h ↦ hA0 0 h rfl
        have hA0_card : A0.card = j + 1 := by rw [Finset.card_insert_of_notMem h0notA, hAcard]
        have hA1_card : A1.card = j + 1 := by
          rw [Finset.card_image_of_injective _ (fun x y h ↦ by
            have := congrArg (fun z ↦ a - z) h; simpa using this), hA0_card]
        have hinter : ({0, a} : Finset W) ⊆ A0 ∩ A1 := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Finset.mem_inter]
          rcases hx with rfl | rfl
          · exact ⟨Finset.mem_insert_self 0 A,
              Finset.mem_image.mpr ⟨a, Finset.mem_insert_of_mem haA, sub_self a⟩⟩
          · exact ⟨Finset.mem_insert_of_mem haA,
              Finset.mem_image.mpr ⟨0, Finset.mem_insert_self 0 A, sub_zero x⟩⟩
        have hinter_card : 2 ≤ (A0 ∩ A1).card := by
          simpa [Finset.card_pair ha0.symm] using Finset.card_le_card hinter
        have hunion_card : (A0 ∪ A1).card ≤ 2 * j := by
          have := Finset.card_union_add_card_inter A0 A1; omega
        have hA2_card : A2.card ≤ 1 := by dsimp only [A2]; split_ifs <;> simp
        have hBad_card : Bad.card < Fintype.card W := by
          have h1 : Bad.card ≤ (A0 ∪ A1).card + A2.card := Finset.card_union_le (A0 ∪ A1) A2
          omega
        have hcompl_ne : (Finset.univ \ Bad).Nonempty := by
          rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]; omega
        rcases hcompl_ne with ⟨x, hx⟩
        rw [Finset.mem_sdiff] at hx
        have hxnot0 : x ∉ A0 := fun h ↦ hx.2 (Finset.mem_union_left _ (Finset.mem_union_left _ h))
        have hxnot1 : x ∉ A1 := fun h ↦ hx.2 (Finset.mem_union_left _ (Finset.mem_union_right _ h))
        have hxnot2 : x ∉ A2 := fun h ↦ hx.2 (Finset.mem_union_right _ h)
        have hx0 : x ≠ 0 := fun h ↦ hxnot0 (h ▸ Finset.mem_insert_self 0 A)
        have hxnotA : x ∉ A := fun h ↦ hxnot0 (Finset.mem_insert_of_mem h)
        have hax0 : a - x ≠ 0 := fun h ↦ hxnotA (sub_eq_zero.mp h ▸ haA)
        have haxnotA : a - x ∉ A := fun h ↦ hxnot1 (Finset.mem_image.mpr
          ⟨a - x, Finset.mem_insert_of_mem h, sub_sub_cancel a x⟩)
        have hxneax : x ≠ a - x := by
          intro hEq
          have h2x : (2 : K) • x = a := by
            rw [two_smul]; exact (eq_add_of_sub_eq hEq.symm).symm
          by_cases h2K : (2 : K) = 0
          · rw [h2K, zero_smul] at h2x; exact ha0 h2x.symm
          · apply hxnot2
            simp only [A2, h2K, ↓reduceIte, Finset.mem_singleton]
            rw [← h2x, inv_smul_smul₀ h2K]
        have hxnot' : x ∉ insert (a - x) (A.erase a) := by
          simp only [Finset.mem_insert, Finset.mem_erase, not_or]
          exact ⟨hxneax, fun h ↦ hxnotA h.2⟩
        have haxnot' : a - x ∉ A.erase a := fun h ↦ haxnotA (Finset.mem_of_mem_erase h)
        refine ⟨insert x (insert (a - x) (A.erase a)), ?_, ?_, ?_⟩
        · intro y hy
          simp only [Finset.mem_insert, Finset.mem_erase] at hy
          rcases hy with rfl | rfl | ⟨_, hyA⟩
          · exact hx0
          · exact hax0
          · exact hA0 y hyA
        · rw [Finset.card_insert_of_notMem hxnot', Finset.card_insert_of_notMem haxnot']
          have := Finset.card_erase_add_one haA; omega
        · rw [Finset.sum_insert hxnot', Finset.sum_insert haxnot', ← add_assoc, add_sub_cancel,
            Finset.add_sum_erase A (fun x ↦ x) haA, hAsum]
  by_cases hle : 2 * k ≤ Fintype.card W
  · exact hlow k h1 hle
  · let k' := Fintype.card W - 1 - k
    obtain ⟨A', hA'0, hA'card, hA'sum⟩ := hlow k' (by omega) (by omega)
    let U0 := Finset.univ.erase (0 : W)
    have hA'sub : A' ⊆ U0 := fun x hx ↦ Finset.mem_erase.mpr ⟨hA'0 x hx, Finset.mem_univ x⟩
    let B := (U0 \ A').image (fun x ↦ -x)
    refine ⟨B, ?_, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact neg_ne_zero.mpr (Finset.mem_erase.mp (Finset.sdiff_subset hx)).1
    · rw [Finset.card_image_of_injective _ neg_injective, Finset.card_sdiff,
        Finset.inter_eq_left.mpr hA'sub]
      have hU0 : U0.card = Fintype.card W - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      omega
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ neg_injective h), Finset.sum_neg_distrib]
      have hU0sum : ∑ x ∈ U0, x = 0 := by simp [U0, hsum0]
      have hsdiff := Finset.sum_sdiff hA'sub (f := fun x : W ↦ x)
      rw [hA'sum, hU0sum] at hsdiff
      rw [eq_neg_of_add_eq_zero_left hsdiff, neg_neg]

/-- Helper: distribute `rem ≤ I.card * B` across elements of `I` with each weight `≤ B`. -/
private lemma exists_bounded_sum_eq {α : Type*} (I : Finset α) (B rem : ℕ)
    (hrem : rem ≤ I.card * B) :
    ∃ f : α → ℕ, (∀ i ∈ I, f i ≤ B) ∧ ∑ i ∈ I, f i = rem := by
  classical
  induction I using Finset.induction_on generalizing rem with
  | empty =>
    have h0 : rem = 0 := by simpa using hrem
    exact ⟨fun _ ↦ 0, fun _ h ↦ absurd h (Finset.notMem_empty _), by simp [h0]⟩
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, Nat.add_mul, one_mul] at hrem
    let fa := min B rem
    have hrem' : rem - fa ≤ s.card * B := by
      by_cases h : B ≤ rem
      · rw [show fa = B from min_eq_left h]; omega
      · rw [show fa = rem from min_eq_right (le_of_not_ge h), Nat.sub_self]; exact Nat.zero_le _
    obtain ⟨f, hfB, hfsum⟩ := ih (rem - fa) hrem'
    refine ⟨Function.update f a fa, ?_, ?_⟩
    · intro i hi
      rw [Finset.mem_insert] at hi
      rcases hi with rfl | his
      · simp [fa]
      · rw [Function.update_of_ne (fun h : i = a ↦ ha (h ▸ his))]
        exact hfB i his
    · rw [Finset.sum_insert ha, Function.update_self]
      have hrest : ∑ i ∈ s, Function.update f a fa i = ∑ i ∈ s, f i :=
        Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (fun h : i = a ↦ ha (h ▸ hi)) _ _
      rw [hrest, hfsum]
      have hfa_le : fa ≤ rem := min_le_right B rem
      omega

/-- Fiber/interval construction over a finite field `K`: if the third factor `W` satisfies
`4 ≤ |W|` and `∑ w : W, w = 0`, and `M : U ⊗ V ⊗ W` is nonzero and not rank-one, then whenever `M`
has a rank-one decomposition `S` and a strictly shorter rank-one decomposition `S_lt`, it also has
a rank-one decomposition of cardinality `S.card - 1`. -/
private lemma exists_rankOne_finset_card_sub_one_of_finite {U V W : Type*}
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [Fintype W] [Finite (U ⊗[K] V ⊗[K] W)]
    (hW : 4 ≤ Fintype.card W) (hsumW : ∑ w : W, w = 0)
    {M : U ⊗[K] V ⊗[K] W} (hM0 : M ≠ 0) (hM1 : ¬ IsRankOne K M)
    {S S_lt : Finset (U ⊗[K] V ⊗[K] W)}
    (hS_r1 : ∀ x ∈ S, IsRankOne K x) (hS_sum : ∑ x ∈ S, x = M)
    (hSlt_r1 : ∀ x ∈ S_lt, IsRankOne K x) (hSlt_sum : ∑ x ∈ S_lt, x = M)
    (hlt : S_lt.card < S.card) :
    ∃ T : Finset (U ⊗[K] V ⊗[K] W),
      (∀ x ∈ T, IsRankOne K x) ∧ ∑ x ∈ T, x = M ∧ T.card = S.card - 1 := by
  classical
  let _ : Fintype (U ⊗[K] V ⊗[K] W) := Fintype.ofFinite _
  -- All rank-one tensors in U ⊗ V ⊗ W.
  let Uall : Finset (U ⊗[K] V ⊗[K] W) := Finset.univ.filter (fun t ↦ IsRankOne K t)
  -- Map each rank-one tensor to its 1D line in U ⊗ V.
  let fiberOf : U ⊗[K] V ⊗[K] W → Submodule K (U ⊗[K] V) := fun t ↦
    if ht : IsRankOne K t then
      let a := (IsRankOne.exists_tmul K ht).choose
      let b := (IsRankOne.exists_tmul K ht).choose_spec.choose
      Submodule.span K ({a ⊗ₜ[K] b} : Set (U ⊗[K] V))
    else ⊥
  have hfiberOf_eq : ∀ {a : U} {b : V} {w : W}, a ⊗ₜ[K] b ⊗ₜ[K] w ≠ 0 →
      fiberOf (a ⊗ₜ[K] b ⊗ₜ[K] w) = Submodule.span K ({a ⊗ₜ[K] b} : Set (U ⊗[K] V)) := by
    intro a b w hne
    have hr1 : IsRankOne K (a ⊗ₜ[K] b ⊗ₜ[K] w) := IsRankOne.of_tmul_ne_zero K hne
    simp only [fiberOf, hr1, ↓reduceDIte]
    generalize_proofs h1 h2
    set a' := h1.choose
    set b' := h2.choose
    obtain ⟨w', hw'⟩ := h2.choose_spec
    have hab_ne : a ⊗ₜ[K] b ≠ 0 := (tmul_ne_zero_iff.mp hne).1
    have hw_ne : w ≠ 0 := (tmul_ne_zero_iff.mp hne).2
    obtain ⟨c, hc0, hab', -⟩ := exists_smul_of_tmul_eq hw'.symm (hw' ▸ hne)
    ext x
    simp only [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨d, rfl⟩
      exact ⟨d * c⁻¹, calc
        (d * c⁻¹) • (a ⊗ₜ[K] b) = (d * c⁻¹) • (c • (a' ⊗ₜ[K] b')) := congrArg ((d * c⁻¹) • ·) hab'
        _ = d • (a' ⊗ₜ[K] b') := by rw [smul_smul, mul_assoc, inv_mul_cancel₀ hc0, mul_one]⟩
    · rintro ⟨d, rfl⟩
      exact ⟨d * c, by rw [mul_smul]; exact congrArg (d • ·) hab'.symm⟩
  -- Set of lines `L` realized by rank-one tensors.
  let L : Finset (Submodule K (U ⊗[K] V)) := Uall.image fiberOf
  -- For each line ℓ ∈ L, pick a rank-one representative a_ℓ ⊗ b_ℓ ∈ U ⊗ V.
  have hrep_ex : ∀ ℓ : Submodule K (U ⊗[K] V),
      ∃ p : U × V, ℓ ∈ L → p.1 ⊗ₜ[K] p.2 ≠ 0 ∧
        Submodule.span K ({p.1 ⊗ₜ[K] p.2} : Set (U ⊗[K] V)) = ℓ := by
    intro ℓ
    by_cases hℓ : ℓ ∈ L
    · rcases Finset.mem_image.mp hℓ with ⟨t, ht, rfl⟩
      have hr1 : IsRankOne K t := (Finset.mem_filter.mp ht).2
      obtain ⟨hne, a, b, w, rfl⟩ := (isRankOne_iff K).mp hr1
      exact ⟨(a, b), fun _ ↦ ⟨(tmul_ne_zero_iff.mp hne).1, (hfiberOf_eq hne).symm⟩⟩
    · exact ⟨(0, 0), fun h ↦ absurd h hℓ⟩
  choose rep hrep using hrep_ex
  -- Linear map ι ℓ : W →ₗ[K] U ⊗ V ⊗ W sending w ↦ (rep ℓ).1 ⊗ (rep ℓ).2 ⊗ w.
  let ι : Submodule K (U ⊗[K] V) → (W →ₗ[K] U ⊗[K] V ⊗[K] W) := fun ℓ ↦
    TensorProduct.mk K (U ⊗[K] V) W ((rep ℓ).1 ⊗ₜ[K] (rep ℓ).2)
  have hι_apply : ∀ ℓ w, ι ℓ w = (rep ℓ).1 ⊗ₜ[K] (rep ℓ).2 ⊗ₜ[K] w := fun _ _ ↦ rfl
  have hι_inj : ∀ ℓ ∈ L, Function.Injective (ι ℓ) := fun ℓ hℓ w₁ w₂ hEq ↦ by
    have hsub : (rep ℓ).1 ⊗ₜ[K] (rep ℓ).2 ⊗ₜ[K] (w₁ - w₂) = 0 := by
      rw [TensorProduct.tmul_sub, sub_eq_zero]
      exact hEq
    by_contra hne
    exact tmul_ne_zero_iff.mpr ⟨(hrep ℓ hℓ).1, sub_ne_zero.mpr hne⟩ hsub
  -- Fiber F ℓ := image of W \ {0} under ι ℓ.
  let W0 : Finset W := Finset.univ.erase 0
  let F : Submodule K (U ⊗[K] V) → Finset (U ⊗[K] V ⊗[K] W) := fun ℓ ↦ W0.image (ι ℓ)
  have hF_r1 : ∀ ℓ ∈ L, ∀ t ∈ F ℓ, IsRankOne K t := by
    intro ℓ hℓ t ht
    rcases Finset.mem_image.mp ht with ⟨w, hw, rfl⟩
    have hw0 : w ≠ 0 := (Finset.mem_erase.mp hw).1
    exact IsRankOne.of_tmul_ne_zero K (tmul_ne_zero_iff.mpr ⟨(hrep ℓ hℓ).1, hw0⟩)
  have hF_fiber : ∀ ℓ ∈ L, ∀ t ∈ F ℓ, fiberOf t = ℓ := by
    intro ℓ hℓ t ht
    rcases Finset.mem_image.mp ht with ⟨w, hw, rfl⟩
    have hw0 : w ≠ 0 := (Finset.mem_erase.mp hw).1
    have hne : (rep ℓ).1 ⊗ₜ[K] (rep ℓ).2 ⊗ₜ[K] w ≠ 0 := tmul_ne_zero_iff.mpr ⟨(hrep ℓ hℓ).1, hw0⟩
    rw [hι_apply, hfiberOf_eq hne, (hrep ℓ hℓ).2]
  have hF_disj : Set.PairwiseDisjoint (L : Set (Submodule K (U ⊗[K] V))) F := by
    intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
    change Disjoint (F ℓ₁) (F ℓ₂)
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    exact hne ((hF_fiber ℓ₁ hℓ₁ t ht1).symm.trans (hF_fiber ℓ₂ hℓ₂ t ht2))
  have hUall_eq : Uall = L.biUnion F := by
    ext t
    rw [Finset.mem_biUnion]
    constructor
    · intro ht
      have hr1 : IsRankOne K t := (Finset.mem_filter.mp ht).2
      obtain ⟨hne, a, b, w, rfl⟩ := (isRankOne_iff K).mp hr1
      let ℓ := fiberOf (a ⊗ₜ[K] b ⊗ₜ[K] w)
      have hℓ : ℓ ∈ L := Finset.mem_image.mpr ⟨_, ht, rfl⟩
      refine ⟨ℓ, hℓ, ?_⟩
      have hmem : a ⊗ₜ[K] b ∈ Submodule.span K ({(rep ℓ).1 ⊗ₜ[K] (rep ℓ).2} : Set (U ⊗[K] V)) := by
        rw [(hrep ℓ hℓ).2]
        dsimp only [ℓ]
        rw [hfiberOf_eq hne]
        exact Submodule.subset_span (Set.mem_singleton _)
      rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
      have hc0 : c ≠ 0 := fun h0 ↦ by
        rw [h0, zero_smul] at hc
        exact (tmul_ne_zero_iff.mp hne).1 hc.symm
      have hw0 : w ≠ 0 := (tmul_ne_zero_iff.mp hne).2
      refine Finset.mem_image.mpr ⟨c • w, Finset.mem_erase.mpr ⟨smul_ne_zero hc0 hw0,
        Finset.mem_univ _⟩, ?_⟩
      rw [hι_apply, ← TensorProduct.smul_tmul, hc]
    · rintro ⟨ℓ, hℓ, ht⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF_r1 ℓ hℓ t ht⟩
  let MW : ℕ := Fintype.card W - 1
  have hMW_ge : 3 ≤ MW := by omega
  have hF_card : ∀ ℓ ∈ L, (F ℓ).card = MW := fun ℓ hℓ ↦ by
    rw [Finset.card_image_of_injective _ (hι_inj ℓ hℓ),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hF_sum : ∀ ℓ ∈ L, ∑ t ∈ F ℓ, t = 0 := fun ℓ hℓ ↦ by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hι_inj ℓ hℓ h), ← map_sum]
    have hW0sum : ∑ w ∈ W0, w = 0 := by simp [W0, hsumW]
    rw [hW0sum, map_zero]
  have hUall_sum : ∑ t ∈ Uall, t = 0 := by
    rw [hUall_eq, Finset.sum_biUnion hF_disj]
    exact Finset.sum_eq_zero hF_sum
  have hUall_card : Uall.card = L.card * MW := by
    rw [hUall_eq, Finset.card_biUnion hF_disj, Finset.sum_congr rfl hF_card, Finset.sum_const,
      smul_eq_mul]
  -- Pick a minimal-cardinality rank-one decomposition `S₀` of `M`.
  have hex_min : ∃ r : ℕ, ∃ T : Finset (U ⊗[K] V ⊗[K] W),
      (∀ x ∈ T, IsRankOne K x) ∧ ∑ x ∈ T, x = M ∧ T.card = r :=
    ⟨S_lt.card, S_lt, hSlt_r1, hSlt_sum, rfl⟩
  let rmin := Nat.find hex_min
  obtain ⟨S₀, hS0_r1, hS0_sum, hS0_card⟩ := Nat.find_spec hex_min
  have hrmin_le : ∀ T : Finset (U ⊗[K] V ⊗[K] W),
      (∀ x ∈ T, IsRankOne K x) → ∑ x ∈ T, x = M → rmin ≤ T.card := fun T hT1 hTs ↦
    Nat.find_min' hex_min ⟨T, hT1, hTs, rfl⟩
  -- `2 ≤ rmin` because `M ≠ 0` and `¬ IsRankOne K M`.
  have hrmin_ge2 : 2 ≤ rmin := by
    by_contra hlt2
    have hcases : S₀.card = 0 ∨ S₀.card = 1 := by omega
    rcases hcases with h0 | h1
    · rw [Finset.card_eq_zero] at h0
      rw [h0, Finset.sum_empty] at hS0_sum
      exact hM0 hS0_sum.symm
    · rcases Finset.card_eq_one.mp h1 with ⟨x, hx⟩
      rw [hx, Finset.sum_singleton] at hS0_sum
      exact hM1 (hS0_sum ▸ hS0_r1 x (hx ▸ Finset.mem_singleton_self x))
  -- Complement of `S` gives `S.card ≤ Uall.card - rmin`.
  have hS_sub : S ⊆ Uall := fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_r1 x hx⟩
  have hScomp_le : rmin ≤ Uall.card - S.card := by
    let Sc := (Uall \ S).image (fun x ↦ -x)
    have hSc_r1 : ∀ y ∈ Sc, IsRankOne K y := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      have hx1 : IsRankOne K x := (Finset.mem_filter.mp (Finset.sdiff_subset hx)).2
      simpa using IsRankOne.smul K hx1 (c := (-1 : K)) (neg_ne_zero.mpr one_ne_zero)
    have hSc_sum : ∑ y ∈ Sc, y = M := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ neg_injective h), Finset.sum_neg_distrib]
      have hsdiff := Finset.sum_sdiff hS_sub (f := fun x ↦ x)
      rw [hS_sum, hUall_sum] at hsdiff
      rw [eq_neg_of_add_eq_zero_left hsdiff, neg_neg]
    have hSc_card : Sc.card = Uall.card - S.card := by
      rw [Finset.card_image_of_injective _ neg_injective, Finset.card_sdiff,
        Finset.inter_eq_left.mpr hS_sub]
    rw [← hSc_card]
    exact hrmin_le Sc hSc_r1 hSc_sum
  have hrmin_le_Slt : rmin ≤ S_lt.card := hrmin_le S_lt hSlt_r1 hSlt_sum
  -- In minimal `S₀`, every fiber contains at most one element of `S₀`.
  have hfiber_le1 : ∀ ℓ ∈ L, (S₀ ∩ F ℓ).card ≤ 1 := by
    intro ℓ hℓ
    by_contra hgt
    have h2 : 1 < (S₀ ∩ F ℓ).card := by omega
    rcases Finset.one_lt_card.mp h2 with ⟨x, hx, y, hy, hxy⟩
    rw [Finset.mem_inter] at hx hy
    rcases Finset.mem_image.mp hx.2 with ⟨w₁, hw₁, rfl⟩
    rcases Finset.mem_image.mp hy.2 with ⟨w₂, hw₂, rfl⟩
    let rest := (S₀.erase (ι ℓ w₁)).erase (ι ℓ w₂)
    let M' : Multiset (U ⊗[K] V ⊗[K] W) := ι ℓ (w₁ + w₂) ::ₘ rest.val
    obtain ⟨T', hcol⟩ := exists_multisetCollapse (K := K) M'
    have hT'_r1 : ∀ z ∈ T', IsRankOne K z := by
      refine hcol.isRankOne_of_mem fun z hz ↦ ?_
      rw [Multiset.mem_cons] at hz
      rcases hz with rfl | hz
      · by_cases hw0 : w₁ + w₂ = 0
        · exact Or.inl (by rw [hw0, map_zero])
        · exact Or.inr (IsRankOne.of_tmul_ne_zero K (tmul_ne_zero_iff.mpr ⟨(hrep ℓ hℓ).1, hw0⟩))
      · exact Or.inr (hS0_r1 z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)))
    have hT'_sum : ∑ z ∈ T', z = M := by
      rw [hcol.sum_eq]
      dsimp only [M']
      rw [Multiset.sum_cons,
        show rest.val.sum = ∑ z ∈ rest, z from by rw [Finset.sum_eq_multiset_sum, Multiset.map_id']]
      have hy_er : ι ℓ w₂ ∈ S₀.erase (ι ℓ w₁) := Finset.mem_erase.mpr ⟨hxy.symm, hy.1⟩
      rw [map_add, add_assoc, Finset.add_sum_erase (S₀.erase (ι ℓ w₁)) (fun z ↦ z) hy_er,
        Finset.add_sum_erase S₀ (fun z ↦ z) hx.1, hS0_sum]
    have hT'_card : T'.card < rmin := by
      have hle := hcol.card_le
      simp only [M', Multiset.card_cons, Finset.card_def] at hle
      have hy_er : ι ℓ w₂ ∈ S₀.erase (ι ℓ w₁) := Finset.mem_erase.mpr ⟨hxy.symm, hy.1⟩
      have h1 : rest.card + 1 = (S₀.erase (ι ℓ w₁)).card := Finset.card_erase_add_one hy_er
      have h2 := Finset.card_erase_add_one hx.1
      have hS0c : S₀.card = rmin := hS0_card
      change T'.card ≤ rest.card + 1 at hle
      omega
    exact absurd (hrmin_le T' hT'_r1 hT'_sum) (not_le.mpr hT'_card)
  -- Partition L into Lused (each containing exactly 1 element of S₀) and Lempty.
  let Lused := L.filter (fun ℓ ↦ (S₀ ∩ F ℓ).Nonempty)
  let Lempty := L \ Lused
  have hLused_card_one : ∀ ℓ ∈ Lused, (S₀ ∩ F ℓ).card = 1 := fun ℓ hℓ ↦ by
    have hpos := Finset.card_pos.mpr (Finset.mem_filter.mp hℓ).2
    have hle1 := hfiber_le1 ℓ (Finset.mem_filter.mp hℓ).1
    omega
  have hS0_biUnion : S₀ = Lused.biUnion (fun ℓ ↦ S₀ ∩ F ℓ) := by
    ext t
    rw [Finset.mem_biUnion]
    constructor
    · intro ht
      have htU : t ∈ Uall := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS0_r1 t ht⟩
      rw [hUall_eq, Finset.mem_biUnion] at htU
      rcases htU with ⟨ℓ, hℓ, htF⟩
      exact ⟨ℓ, Finset.mem_filter.mpr ⟨hℓ, ⟨t, Finset.mem_inter.mpr ⟨ht, htF⟩⟩⟩,
        Finset.mem_inter.mpr ⟨ht, htF⟩⟩
    · rintro ⟨ℓ, _, ht⟩
      exact (Finset.mem_inter.mp ht).1
  have hS0_disj : Set.PairwiseDisjoint (Lused : Set (Submodule K (U ⊗[K] V)))
      (fun ℓ ↦ S₀ ∩ F ℓ) := fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne ↦
    (hF_disj (Finset.mem_filter.mp hℓ₁).1 (Finset.mem_filter.mp hℓ₂).1 hne).mono
      Finset.inter_subset_right Finset.inter_subset_right
  have hLused_card : Lused.card = rmin := by
    have h1 := congrArg Finset.card hS0_biUnion
    rw [Finset.card_biUnion hS0_disj, Finset.sum_congr rfl hLused_card_one, Finset.sum_const,
      smul_eq_mul, mul_one, hS0_card] at h1
    exact h1.symm
  have hLempty_card : Lempty.card + rmin = L.card := by
    have := Finset.card_sdiff_add_card_eq_card
      (Finset.filter_subset (fun ℓ ↦ (S₀ ∩ F ℓ).Nonempty) L)
    simpa [Lempty, Lused, hLused_card] using this
  -- Extract the unique vector v_ℓ ≠ 0 for each ℓ ∈ Lused.
  have hv_ex : ∀ ℓ : Submodule K (U ⊗[K] V),
      ∃ v : W, ℓ ∈ Lused → v ≠ 0 ∧ S₀ ∩ F ℓ = {ι ℓ v} := fun ℓ ↦ by
    by_cases hℓ : ℓ ∈ Lused
    · rcases Finset.card_eq_one.mp (hLused_card_one ℓ hℓ) with ⟨t, ht⟩
      have htF : t ∈ F ℓ := (Finset.mem_inter.mp (ht ▸ Finset.mem_singleton_self t)).2
      rcases Finset.mem_image.mp htF with ⟨v, hv, rfl⟩
      exact ⟨v, fun _ ↦ ⟨(Finset.mem_erase.mp hv).1, ht⟩⟩
    · exact ⟨0, fun h ↦ absurd h hℓ⟩
  choose v_f hv_f using hv_ex
  have hv_sum : ∑ ℓ ∈ Lused, ι ℓ (v_f ℓ) = M := by
    calc ∑ ℓ ∈ Lused, ι ℓ (v_f ℓ)
        = ∑ ℓ ∈ Lused, ∑ t ∈ S₀ ∩ F ℓ, t := Finset.sum_congr rfl fun ℓ hℓ ↦ by
          rw [(hv_f ℓ hℓ).2, Finset.sum_singleton]
      _ = ∑ t ∈ S₀, t := by rw [← Finset.sum_biUnion hS0_disj, ← hS0_biUnion]
      _ = M := hS0_sum
  -- Target cardinality `k = S.card - 1` lies in `[rmin, L.card * MW - rmin]`.
  let k := S.card - 1
  have hk_lo : rmin ≤ k := by omega
  have hk_hi : k ≤ Lempty.card * MW + rmin * (MW - 1) := by
    have h1 : k ≤ Uall.card - rmin := by omega
    have h2 : Uall.card = (Lempty.card + rmin) * MW := by rw [hUall_card, hLempty_card]
    have h3 : rmin ≤ rmin * MW := Nat.le_mul_of_pos_right rmin (by omega)
    have h4 : (Lempty.card + rmin) * MW - rmin = Lempty.card * MW + rmin * (MW - 1) := by
      have : rmin * MW = rmin * (MW - 1) + rmin := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
      rw [Nat.add_mul, this]
      omega
    omega
  let d := k - rmin
  have hd_hi : d ≤ Lempty.card * MW + rmin * (MW - 2) := by
    have : rmin * (MW - 1) = rmin * (MW - 2) + rmin := by
      rw [← Nat.mul_add_one]; congr 1; omega
    omega
  let c := min Lempty.card (d / MW)
  have hc_le_empty : c ≤ Lempty.card := min_le_left _ _
  have hc_mul_le : c * MW ≤ d := by
    have hc2 : c ≤ d / MW := min_le_right _ _
    exact (Nat.mul_le_mul_right MW hc2).trans (Nat.div_mul_le_self d MW)
  let rem := d - c * MW
  have hrem_le : rem ≤ Lused.card * (MW - 2) := by
    rw [hLused_card]
    by_cases hle : d / MW ≤ Lempty.card
    · have hc_eq : c = d / MW := min_eq_right hle
      have hmod : rem = d % MW := by
        dsimp only [rem]
        rw [hc_eq]
        have := Nat.div_add_mod d MW
        rw [Nat.mul_comm]
        omega
      have hmod_lt : d % MW < MW := Nat.mod_lt d (by omega)
      have h2m : MW - 1 ≤ rmin * (MW - 2) :=
        calc MW - 1 ≤ 2 * (MW - 2) := by omega
          _ ≤ rmin * (MW - 2) := Nat.mul_le_mul_right _ hrmin_ge2
      omega
    · have hc_eq : c = Lempty.card := min_eq_left (le_of_not_ge hle)
      dsimp only [rem]
      rw [hc_eq]
      omega
  obtain ⟨Epick, hEpick_sub, hEpick_card⟩ := Finset.exists_subset_card_eq hc_le_empty
  obtain ⟨extra, hextra_le, hextra_sum⟩ := exists_bounded_sum_eq Lused (MW - 2) rem hrem_le
  -- Choose subsets A_ℓ ⊆ W \ {0} for each ℓ ∈ Lused of size `1 + extra ℓ` summing to `v_f ℓ`.
  have hA_ex : ∀ ℓ : Submodule K (U ⊗[K] V),
      ∃ A : Finset W, ℓ ∈ Lused →
        (∀ w ∈ A, w ≠ 0) ∧ A.card = 1 + extra ℓ ∧ ∑ w ∈ A, w = v_f ℓ := fun ℓ ↦ by
    by_cases hℓ : ℓ ∈ Lused
    · obtain ⟨A, hA0, hAc, hAs⟩ := finset_nonzero_sum_eq_of_card (K := K) hW hsumW (v_f ℓ)
        (hv_f ℓ hℓ).1 (1 + extra ℓ) (by omega) (by have := hextra_le ℓ hℓ; omega)
      exact ⟨A, fun _ ↦ ⟨hA0, hAc, hAs⟩⟩
    · exact ⟨∅, fun h ↦ absurd h hℓ⟩
  choose A_f hA_f using hA_ex
  let Tused : Finset (U ⊗[K] V ⊗[K] W) := Lused.biUnion (fun ℓ ↦ (A_f ℓ).image (ι ℓ))
  let Tempty : Finset (U ⊗[K] V ⊗[K] W) := Epick.biUnion F
  have hTused_sub_F : ∀ ℓ ∈ Lused, (A_f ℓ).image (ι ℓ) ⊆ F ℓ := fun ℓ hℓ x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
    exact Finset.mem_image.mpr
      ⟨w, Finset.mem_erase.mpr ⟨(hA_f ℓ hℓ).1 w hw, Finset.mem_univ w⟩, rfl⟩
  have hTused_disj : Set.PairwiseDisjoint (Lused : Set (Submodule K (U ⊗[K] V)))
      (fun ℓ ↦ (A_f ℓ).image (ι ℓ)) := fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne ↦
    (hF_disj (Finset.mem_filter.mp hℓ₁).1 (Finset.mem_filter.mp hℓ₂).1 hne).mono
      (hTused_sub_F ℓ₁ hℓ₁) (hTused_sub_F ℓ₂ hℓ₂)
  have hTempty_disj : Set.PairwiseDisjoint (Epick : Set (Submodule K (U ⊗[K] V))) F :=
    fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne ↦
      hF_disj (Finset.sdiff_subset (hEpick_sub hℓ₁)) (Finset.sdiff_subset (hEpick_sub hℓ₂)) hne
  have hDisj_ue : Disjoint Tused Tempty := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    rcases Finset.mem_biUnion.mp ht1 with ⟨ℓ₁, hℓ₁, htF1⟩
    rcases Finset.mem_biUnion.mp ht2 with ⟨ℓ₂, hℓ₂, htF2⟩
    have hℓ₁L : ℓ₁ ∈ L := (Finset.mem_filter.mp hℓ₁).1
    have hℓ₂E : ℓ₂ ∈ Lempty := hEpick_sub hℓ₂
    have hℓ₂L : ℓ₂ ∈ L := (Finset.mem_sdiff.mp hℓ₂E).1
    have hne : ℓ₁ ≠ ℓ₂ := fun h ↦ (Finset.mem_sdiff.mp hℓ₂E).2 (h ▸ hℓ₁)
    exact Finset.disjoint_left.mp (hF_disj hℓ₁L hℓ₂L hne) (hTused_sub_F ℓ₁ hℓ₁ htF1) htF2
  refine ⟨Tused ∪ Tempty, ?_, ?_, ?_⟩
  · intro t ht
    rcases Finset.mem_union.mp ht with ht1 | ht2
    · rcases Finset.mem_biUnion.mp ht1 with ⟨ℓ, hℓ, htF⟩
      exact hF_r1 ℓ (Finset.mem_filter.mp hℓ).1 t (hTused_sub_F ℓ hℓ htF)
    · rcases Finset.mem_biUnion.mp ht2 with ⟨ℓ, hℓ, htF⟩
      exact hF_r1 ℓ (Finset.sdiff_subset (hEpick_sub hℓ)) t htF
  · rw [Finset.sum_union hDisj_ue, Finset.sum_biUnion hTused_disj, Finset.sum_biUnion hTempty_disj]
    have hsum1 : ∑ ℓ ∈ Lused, ∑ t ∈ (A_f ℓ).image (ι ℓ), t = M := by
      calc ∑ ℓ ∈ Lused, ∑ t ∈ (A_f ℓ).image (ι ℓ), t
          = ∑ ℓ ∈ Lused, ι ℓ (v_f ℓ) := Finset.sum_congr rfl fun ℓ hℓ ↦ by
            rw [Finset.sum_image (fun _ _ _ _ h ↦ hι_inj ℓ (Finset.mem_filter.mp hℓ).1 h),
              ← map_sum, (hA_f ℓ hℓ).2.2]
        _ = M := hv_sum
    have hsum2 : ∑ ℓ ∈ Epick, ∑ t ∈ F ℓ, t = 0 :=
      Finset.sum_eq_zero fun ℓ hℓ ↦ hF_sum ℓ (Finset.sdiff_subset (hEpick_sub hℓ))
    rw [hsum1, hsum2, add_zero]
  · rw [Finset.card_union_of_disjoint hDisj_ue, Finset.card_biUnion hTused_disj,
      Finset.card_biUnion hTempty_disj]
    have hcard1 : ∑ ℓ ∈ Lused, ((A_f ℓ).image (ι ℓ)).card = rmin + rem := by
      calc ∑ ℓ ∈ Lused, ((A_f ℓ).image (ι ℓ)).card
          = ∑ ℓ ∈ Lused, (1 + extra ℓ) := Finset.sum_congr rfl fun ℓ hℓ ↦ by
            rw [Finset.card_image_of_injective _ (hι_inj ℓ (Finset.mem_filter.mp hℓ).1),
              (hA_f ℓ hℓ).2.1]
        _ = (∑ _ℓ ∈ Lused, 1) + ∑ ℓ ∈ Lused, extra ℓ := Finset.sum_add_distrib
        _ = rmin + rem := by rw [Finset.sum_const, smul_eq_mul, mul_one, hLused_card, hextra_sum]
    have hcard2 : ∑ ℓ ∈ Epick, (F ℓ).card = c * MW := by
      rw [Finset.sum_congr rfl fun ℓ hℓ ↦ hF_card ℓ (Finset.sdiff_subset (hEpick_sub hℓ)),
        Finset.sum_const, smul_eq_mul, hEpick_card]
    rw [hcard1, hcard2]
    omega

/-- Transfer helper for Proposition 3 in the finite-field case `n * m * p ≥ 2`: reduce via a
rank-one-preserving equivalence whose third factor has dimension `a * b ≥ 2`. -/
private lemma exists_scheme_rank_sub_one_via_equiv [Finite K] {n m p a b : ℕ}
    {U V : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [Finite (MatrixMulTensorSpace K n m p)]
    (hab : 2 ≤ a * b)
    (hM0 : matrixMulTensor K n m p ≠ 0) (hM1 : ¬ IsRankOne K (matrixMulTensor K n m p))
    (S S_lt : MatrixMulScheme K n m p) (hlt : S_lt.rank < S.rank)
    (e : MatrixMulTensorSpace K n m p ≃ₗ[K] U ⊗[K] V ⊗[K] Matrix (Fin a) (Fin b) K)
    (he_r1 : ∀ x, IsRankOne K (e x) ↔ IsRankOne K x) :
    ∃ S' : MatrixMulScheme K n m p, S'.rank = S.rank - 1 := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  have _ : Finite (U ⊗[K] V ⊗[K] Matrix (Fin a) (Fin b) K) := Finite.of_equiv _ e.toEquiv
  have hK2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have h4 : 4 ≤ Fintype.card (Matrix (Fin a) (Fin b) K) := by
    rw [card_matrix_fin]
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ (a * b) := Nat.pow_le_pow_right (by omega) hab
      _ ≤ Fintype.card K ^ (a * b) := Nat.pow_le_pow_left hK2 (a * b)
  have hsumW : ∑ W : Matrix (Fin a) (Fin b) K, W = 0 := sum_univ_matrix_eq_zero h4
  have hMe0 : e (matrixMulTensor K n m p) ≠ 0 :=
    fun h0 ↦ hM0 (e.injective (by rw [map_zero]; exact h0))
  have hMe1 : ¬ IsRankOne K (e (matrixMulTensor K n m p)) :=
    fun h ↦ hM1 ((he_r1 _).mp h)
  obtain ⟨T, hT_r1, hT_sum, hT_card⟩ :=
    exists_rankOne_finset_card_sub_one_of_finite (K := K) h4 hsumW hMe0 hMe1
      (S := S.tensors.map e.toEquiv.toEmbedding)
      (S_lt := S_lt.tensors.map e.toEquiv.toEmbedding)
      (fun y hy ↦ by
        rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
        exact (he_r1 x).mpr (S.rankOne_mem x hx))
      (by
        simp only [Finset.sum_map, Equiv.coe_toEmbedding, LinearEquiv.coe_toEquiv]
        rw [← map_sum, S.sum_eq])
      (fun y hy ↦ by
        rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
        exact (he_r1 x).mpr (S_lt.rankOne_mem x hx))
      (by
        simp only [Finset.sum_map, Equiv.coe_toEmbedding, LinearEquiv.coe_toEquiv]
        rw [← map_sum, S_lt.sum_eq])
      (by
        rw [Finset.card_map, Finset.card_map, ← MatrixMulScheme.rank_eq_card,
          ← MatrixMulScheme.rank_eq_card]
        exact hlt)
  refine ⟨{
    tensors := T.map e.symm.toEquiv.toEmbedding
    rankOne_mem := fun x hx ↦ by
      rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
      exact (he_r1 (e.symm y)).mp (by rw [e.apply_symm_apply]; exact hT_r1 y hy)
    sum_eq := by
      simp only [Finset.sum_map, Equiv.coe_toEmbedding, LinearEquiv.coe_toEquiv]
      rw [← map_sum, hT_sum, e.symm_apply_apply]
  }, ?_⟩
  rw [MatrixMulScheme.rank_eq_card, Finset.card_map, hT_card, Finset.card_map,
    MatrixMulScheme.rank_eq_card]

/-- **Proposition 3** ( of `arXiv:2212.01175`):
If `S` is a reducible `(n, m, p)`-matrix multiplication scheme of rank `r` over an arbitrary field
`K` (finite or infinite), then there exists an `(n, m, p)`-matrix multiplication scheme of rank
`r - 1`. -/
theorem exists_scheme_rank_sub_one_of_isReducible {n m p : ℕ}
    (S : MatrixMulScheme K n m p) (hred : IsReducible S) :
    ∃ S' : MatrixMulScheme K n m p, S'.rank = S.rank - 1 := by
  obtain ⟨hS_ge2, hn, hm, hp⟩ := two_le_rank_and_dims_pos_of_isReducible hred
  obtain ⟨S_lt, _, hlt⟩ := exists_isReduction_of_isReducible hred
  by_cases hInf : Infinite K
  · -- Infinite field: start from S_lt (rank ≤ S.rank - 1) and split one tensor at a time.
    have hSlt_pos : 0 < S_lt.rank := by
      rw [MatrixMulScheme.rank_eq_card, Finset.card_pos]
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have := S_lt.sum_eq
      rw [hempty, Finset.sum_empty] at this
      exact matrixMulTensor_ne_zero (K := K) hn hm hp this.symm
    have hstep : ∀ d : ℕ, ∃ T : MatrixMulScheme K n m p, T.rank = S_lt.rank + d := by
      intro d
      induction d with
      | zero => exact ⟨S_lt, by simp⟩
      | succ d ih =>
        obtain ⟨T, hT⟩ := ih
        obtain ⟨T', hT'⟩ := exists_scheme_rank_add_one_of_infinite T (by omega)
        exact ⟨T', by omega⟩
    obtain ⟨T, hT⟩ := hstep (S.rank - 1 - S_lt.rank)
    exact ⟨T, by omega⟩
  · -- Finite field: split into (1, 1, 1) and n * m * p ≥ 2.
    have _ : Finite K := not_infinite_iff_finite.mp hInf
    let _ : Fintype K := Fintype.ofFinite K
    classical
    by_cases h111 : n = 1 ∧ m = 1 ∧ p = 1
    · rcases h111 with ⟨rfl, rfl, rfl⟩
      -- 1D space: identify MatrixMulTensorSpace K 1 1 1 with K via tensorCoord 0 0 0 0 0 0.
      let φ : K →ₗ[K] MatrixMulTensorSpace K 1 1 1 :=
        LinearMap.toSpanSingleton K (MatrixMulTensorSpace K 1 1 1) (matrixMulTensor K 1 1 1)
      have hM0 : matrixMulTensor K 1 1 1 ≠ 0 := matrixMulTensor_ne_zero hn hm hp
      have hφ_apply : ∀ c : K, φ c = c • matrixMulTensor K 1 1 1 := fun _ ↦ rfl
      have hφ_inj : Function.Injective φ := fun c₁ c₂ h ↦ by
        have : (c₁ - c₂) • matrixMulTensor K 1 1 1 = 0 := by
          rw [sub_smul, ← hφ_apply, ← hφ_apply, h, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hM0)
      have hφ_surj : Function.Surjective φ := fun t ↦ by
        refine ⟨tensorCoord K 0 0 0 0 0 0 t, ?_⟩
        apply tensor_ext_coord K
        intro i₁ i₂ j₁ j₂ k₁ k₂
        obtain rfl := Fin.eq_zero i₁; obtain rfl := Fin.eq_zero i₂
        obtain rfl := Fin.eq_zero j₁; obtain rfl := Fin.eq_zero j₂
        obtain rfl := Fin.eq_zero k₁; obtain rfl := Fin.eq_zero k₂
        rw [hφ_apply, map_smul, tensorCoord_matrixMulTensor]; simp
      have hM_r1 : IsRankOne K (matrixMulTensor K 1 1 1) := by
        rw [show matrixMulTensor K 1 1 1 = stdBasisTensor K 0 0 0 by
          rw [matrixMulTensor_eq_sum, stdBasisTensor_eq]; simp]
        exact isRankOne_stdBasisTensor K 0 0 0
      let A_S : Finset K := S.tensors.image (tensorCoord K 0 0 0 0 0 0)
      have hcoord_φ : ∀ c : K, tensorCoord K 0 0 0 0 0 0 (φ c) = c := fun c ↦ by
        rw [hφ_apply, map_smul, tensorCoord_matrixMulTensor]; simp
      have hcoord_inj :
          Function.Injective (tensorCoord K (n := 1) (m := 1) (p := 1) 0 0 0 0 0 0) := by
        intro x y h
        rcases hφ_surj x with ⟨cx, rfl⟩; rcases hφ_surj y with ⟨cy, rfl⟩
        rw [hcoord_φ, hcoord_φ] at h; rw [h]
      have hAS_card : A_S.card = S.rank := by
        rw [MatrixMulScheme.rank_eq_card, Finset.card_image_of_injective _ hcoord_inj]
      have hAS_nz : ∀ c ∈ A_S, c ≠ 0 := by
        rintro c hc h0
        rcases Finset.mem_image.mp hc with ⟨x, hx, rfl⟩
        exact (S.rankOne_mem x hx).ne_zero K (hcoord_inj (by rw [map_zero]; exact h0))
      have hAS_sum : ∑ c ∈ A_S, c = 1 := by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ hcoord_inj h), ← map_sum, S.sum_eq,
          tensorCoord_matrixMulTensor]; simp
      have hAS_sub : A_S ⊆ Finset.univ.erase (0 : K) :=
        fun c hc ↦ Finset.mem_erase.mpr ⟨hAS_nz c hc, Finset.mem_univ c⟩
      have hAS_le : A_S.card ≤ Fintype.card K - 1 := by
        have h1 := Finset.card_le_card hAS_sub
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at h1; exact h1
      have hsumK : ∑ c : K, c = 0 := sum_univ_eq_zero_of_three_le_card_field (K := K) (by omega)
      have hAS_lt : A_S.card < Fintype.card K - 1 := by
        by_contra hge
        have hAS_eq : A_S = Finset.univ.erase (0 : K) :=
          Finset.eq_of_subset_of_card_le hAS_sub (by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega)
        have h0sum : ∑ c ∈ Finset.univ.erase (0 : K), c = 0 := by simp [hsumK]
        rw [hAS_eq, h0sum] at hAS_sum; exact zero_ne_one hAS_sum
      obtain ⟨A', hA'0, hA'card, hA'sum⟩ := finset_nonzero_sum_eq_of_card (K := K) (by omega) hsumK
        (1 : K) one_ne_zero (S.rank - 1) (by omega) (by omega)
      refine ⟨{
        tensors := A'.image φ
        rankOne_mem := fun y hy ↦ by
          rcases Finset.mem_image.mp hy with ⟨c, hc, rfl⟩
          exact IsRankOne.smul K hM_r1 (hA'0 c hc)
        sum_eq := by
          rw [Finset.sum_image (fun _ _ _ _ h ↦ hφ_inj h), ← map_sum, hA'sum, hφ_apply, one_smul]
      }, ?_⟩
      rw [MatrixMulScheme.rank_eq_card, Finset.card_image_of_injective _ hφ_inj, hA'card]
    · have hnmp2 : 2 ≤ n * m * p := by
        by_contra hlt2
        have h1 : n * m * p = 1 := by
          have : 0 < n * m * p := Nat.mul_pos (Nat.mul_pos hn hm) hp; omega
        have ⟨hnm, hp1⟩ := mul_eq_one.mp h1
        have ⟨hn1, hm1⟩ := mul_eq_one.mp hnm
        exact h111 ⟨hn1, hm1, hp1⟩
      have hM0 : matrixMulTensor K n m p ≠ 0 := matrixMulTensor_ne_zero hn hm hp
      have hM1 : ¬ IsRankOne K (matrixMulTensor K n m p) :=
        not_isRankOne_matrixMulTensor hn hm hp hnmp2
      have _ : Finite (MatrixMulTensorSpace K n m p) :=
        Finite.of_equiv _ (tensorStdBasis K n m p).equivFun.toEquiv.symm
      have hdim_cases : 2 ≤ p * n ∨ 2 ≤ n * m ∨ 2 ≤ m * p := by
        by_contra hall
        push Not at hall
        have h1 : n * m = 1 := by have := Nat.mul_pos hn hm; omega
        have ⟨hn1, hm1⟩ := mul_eq_one.mp h1
        have hp1 : p = 1 := by subst hn1; omega
        exact h111 ⟨hn1, hm1, hp1⟩
      rcases hdim_cases with hpn | hnm | hmp
      · exact exists_scheme_rank_sub_one_via_equiv hpn hM0 hM1 S S_lt hlt
          (LinearEquiv.refl K _) (fun _ ↦ Iff.rfl)
      · exact exists_scheme_rank_sub_one_via_equiv hnm hM0 hM1 S S_lt hlt
          (swapAC (K := K)) (isRankOne_swapAC_iff (K := K))
      · exact exists_scheme_rank_sub_one_via_equiv hmp hM0 hM1 S S_lt hlt
          (swapBC (K := K)) (isRankOne_swapBC_iff (K := K))

end Proposition3

end

end Papers.arxiv_2212_01175
