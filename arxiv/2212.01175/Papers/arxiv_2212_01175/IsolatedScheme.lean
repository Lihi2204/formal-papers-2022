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

public import Papers.arxiv_2212_01175.Examples

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases

/-!
# Isolated Rank-8 Scheme over `ZMod 2` and Non-Vacuity Witnesses

This module formalizes the explicit isolated rank-8 `(2, 2, 2)`-matrix multiplication scheme over
`ZMod 2` from Section 4 of Manuel Kauers and Jakob Moosbauer, *"Flip Graphs for Matrix
Multiplication"* (`arXiv:2212.01175`), proving that `boundedFlipGraph (ZMod 2) 2 2 2 8` is
disconnected, together with unconditional non-degenerate joint non-vacuity witnesses for the main
theorems of the paper, under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2212_01175.isolatedScheme222`: the explicit rank-8 `(2, 2, 2)` scheme over
  `ZMod 2` from Section 4 whose three factor sets are each pairwise distinct.

## Main results

* `Papers.arxiv_2212_01175.isolatedScheme222_rank`,
  `Papers.arxiv_2212_01175.isolatedScheme222_not_isReducible`,
  `Papers.arxiv_2212_01175.isolatedScheme222_no_flip`,
  `Papers.arxiv_2212_01175.isolatedScheme222_isolated`, and
  `Papers.arxiv_2212_01175.boundedFlipGraph_two_eight_not_connected`: `isolatedScheme222` has
  rank `8` and zero neighbors in `boundedFlipGraph (ZMod 2) 2 2 2 8`, proving that the bounded
  `(2, 2, 2)`-flip graph of rank at most `8` over `ZMod 2` is not connected (Section 4).
* `Papers.arxiv_2212_01175.witness_lemma5_lemma6_theorem7`,
  `Papers.arxiv_2212_01175.witness_proposition3`,
  `Papers.arxiv_2212_01175.witness_theorem9`, and
  `Papers.arxiv_2212_01175.witness_corollary10`: unconditional non-degenerate intended-domain
  joint non-vacuity witnesses for Lemma 5, Lemma 6,
  Theorem 7, Proposition 3, Theorem 9, and Corollary 10.
-/

namespace Papers.arxiv_2212_01175

open scoped TensorProduct

public section

/-! ### Part 1: Isolated rank-8 `(2, 2, 2)` scheme over `ZMod 2` (Section 4) -/

section IsolatedScheme

private def isolatedA : Fin 8 → Matrix (Fin 2) (Fin 2) (ZMod 2)
  | 0 => ![![1, 0], ![0, 1]]
  | 1 => ![![0, 0], ![0, 1]]
  | 2 => ![![0, 0], ![1, 1]]
  | 3 => ![![1, 0], ![0, 0]]
  | 4 => ![![0, 1], ![0, 0]]
  | 5 => ![![0, 1], ![1, 0]]
  | 6 => ![![0, 1], ![0, 1]]
  | 7 => ![![1, 1], ![0, 0]]

private def isolatedB : Fin 8 → Matrix (Fin 2) (Fin 2) (ZMod 2)
  | 0 => ![![1, 0], ![0, 1]]
  | 1 => ![![1, 0], ![1, 0]]
  | 2 => ![![1, 0], ![0, 0]]
  | 3 => ![![0, 1], ![0, 1]]
  | 4 => ![![1, 1], ![1, 1]]
  | 5 => ![![1, 1], ![0, 0]]
  | 6 => ![![0, 0], ![1, 1]]
  | 7 => ![![1, 1], ![0, 1]]

private def isolatedC : Fin 8 → Matrix (Fin 2) (Fin 2) (ZMod 2)
  | 0 => ![![0, 0], ![1, 0]]
  | 1 => ![![0, 1], ![1, 1]]
  | 2 => ![![0, 1], ![0, 1]]
  | 3 => ![![1, 0], ![0, 0]]
  | 4 => ![![1, 0], ![1, 1]]
  | 5 => ![![0, 0], ![0, 1]]
  | 6 => ![![0, 0], ![1, 1]]
  | 7 => ![![1, 0], ![1, 0]]

private lemma isolated_brent :
    ∀ i₁ j₁ j₂ k₁ k₂ i₂ : Fin 2,
      ∑ r : Fin 8, isolatedA r i₁ j₁ * isolatedB r j₂ k₁ * isolatedC r k₂ i₂ =
        if j₁ = j₂ ∧ k₁ = k₂ ∧ i₂ = i₁ then (1 : ZMod 2) else 0 := by
  decide

private def isolatedAOneIdx : Fin 8 → Fin 2 × Fin 2 :=
  ![(0, 0), (1, 1), (1, 0), (0, 0), (0, 1), (0, 1), (0, 1), (0, 0)]

private def isolatedBOneIdx : Fin 8 → Fin 2 × Fin 2 :=
  ![(0, 0), (0, 0), (0, 0), (0, 1), (0, 0), (0, 0), (1, 0), (0, 0)]

private def isolatedCOneIdx : Fin 8 → Fin 2 × Fin 2 :=
  ![(1, 0), (0, 1), (0, 1), (0, 0), (0, 0), (1, 1), (1, 0), (0, 0)]

private lemma isolatedA_one :
    ∀ r : Fin 8, isolatedA r (isolatedAOneIdx r).1 (isolatedAOneIdx r).2 = 1 := by
  decide

private lemma isolatedB_one :
    ∀ r : Fin 8, isolatedB r (isolatedBOneIdx r).1 (isolatedBOneIdx r).2 = 1 := by
  decide

private lemma isolatedC_one :
    ∀ r : Fin 8, isolatedC r (isolatedCOneIdx r).1 (isolatedCOneIdx r).2 = 1 := by
  decide

private lemma isolatedA_injective : Function.Injective isolatedA := by
  intro r₁ r₂ h
  have hcheck : ∀ a b : Fin 8,
      (isolatedA a 0 0 = isolatedA b 0 0 ∧ isolatedA a 0 1 = isolatedA b 0 1 ∧
       isolatedA a 1 0 = isolatedA b 1 0 ∧ isolatedA a 1 1 = isolatedA b 1 1) → a = b := by
    decide
  exact hcheck r₁ r₂ ⟨congrFun (congrFun h 0) 0, congrFun (congrFun h 0) 1,
    congrFun (congrFun h 1) 0, congrFun (congrFun h 1) 1⟩

private lemma isolatedB_injective : Function.Injective isolatedB := by
  intro r₁ r₂ h
  have hcheck : ∀ a b : Fin 8,
      (isolatedB a 0 0 = isolatedB b 0 0 ∧ isolatedB a 0 1 = isolatedB b 0 1 ∧
       isolatedB a 1 0 = isolatedB b 1 0 ∧ isolatedB a 1 1 = isolatedB b 1 1) → a = b := by
    decide
  exact hcheck r₁ r₂ ⟨congrFun (congrFun h 0) 0, congrFun (congrFun h 0) 1,
    congrFun (congrFun h 1) 0, congrFun (congrFun h 1) 1⟩

private lemma isolatedC_injective : Function.Injective isolatedC := by
  intro r₁ r₂ h
  have hcheck : ∀ a b : Fin 8,
      (isolatedC a 0 0 = isolatedC b 0 0 ∧ isolatedC a 0 1 = isolatedC b 0 1 ∧
       isolatedC a 1 0 = isolatedC b 1 0 ∧ isolatedC a 1 1 = isolatedC b 1 1) → a = b := by
    decide
  exact hcheck r₁ r₂ ⟨congrFun (congrFun h 0) 0, congrFun (congrFun h 0) 1,
    congrFun (congrFun h 1) 0, congrFun (congrFun h 1) 1⟩

private noncomputable def isolatedTensor (r : Fin 8) : MatrixMulTensorSpace (ZMod 2) 2 2 2 :=
  isolatedA r ⊗ₜ[ZMod 2] isolatedB r ⊗ₜ[ZMod 2] isolatedC r

private lemma isolatedTensor_ne_zero (r : Fin 8) : isolatedTensor r ≠ 0 := by
  rw [isolatedTensor, tmul3_ne_zero_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have hv := congrFun (congrFun h0 (isolatedAOneIdx r).1) (isolatedAOneIdx r).2
    simp [isolatedA_one r] at hv
  · intro h0
    have hv := congrFun (congrFun h0 (isolatedBOneIdx r).1) (isolatedBOneIdx r).2
    simp [isolatedB_one r] at hv
  · intro h0
    have hv := congrFun (congrFun h0 (isolatedCOneIdx r).1) (isolatedCOneIdx r).2
    simp [isolatedC_one r] at hv

private lemma isolatedTensor_injective : Function.Injective isolatedTensor := by
  intro r₁ r₂ h
  exact isolatedA_injective (eq_of_tmul3_eq_zmod2 h (isolatedTensor_ne_zero r₁)).1

/-- The explicit isolated rank-8 `(2, 2, 2)`-matrix multiplication scheme over `ZMod 2` from
Section 4 of `arXiv:2212.01175`. -/
noncomputable def isolatedScheme222 : MatrixMulScheme (ZMod 2) 2 2 2 where
  tensors := by
    classical
    exact Finset.univ.image isolatedTensor
  rankOne_mem t ht := by
    classical
    rcases Finset.mem_image.mp ht with ⟨r, _, rfl⟩
    exact IsRankOne.of_tmul_ne_zero (ZMod 2) (isolatedTensor_ne_zero r)
  sum_eq := by
    classical
    rw [Finset.sum_image (fun r₁ _ r₂ _ h ↦ isolatedTensor_injective h)]
    change ∑ r : Fin 8, isolatedA r ⊗ₜ[ZMod 2] isolatedB r ⊗ₜ[ZMod 2] isolatedC r =
      matrixMulTensor (ZMod 2) 2 2 2
    rw [sum_eq_matrixMulTensor_iff_brent]
    exact isolated_brent

/-- `isolatedScheme222` has rank `8`. -/
theorem isolatedScheme222_rank : isolatedScheme222.rank = 8 := by
  classical
  rw [MatrixMulScheme.rank_eq_card]
  change (Finset.univ.image isolatedTensor).card = 8
  rw [Finset.card_image_of_injective _ isolatedTensor_injective, Finset.card_univ, Fintype.card_fin]

private lemma not_reducible_and_no_flipA_of_inj_first {U V W : Type*}
    [AddCommGroup U] [Module (ZMod 2) U] [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W]
    {T : Finset (U ⊗[ZMod 2] V ⊗[ZMod 2] W)}
    (h0 : ∀ x ∈ T, x ≠ 0)
    (hfirst : ∀ {a₁ a₂ : U} {b₁ b₂ : V} {c₁ c₂ : W},
      a₁ ⊗ₜ[ZMod 2] b₁ ⊗ₜ[ZMod 2] c₁ ∈ T → a₂ ⊗ₜ[ZMod 2] b₂ ⊗ₜ[ZMod 2] c₂ ∈ T →
      a₁ = a₂ → a₁ ⊗ₜ[ZMod 2] b₁ ⊗ₜ[ZMod 2] c₁ = a₂ ⊗ₜ[ZMod 2] b₂ ⊗ₜ[ZMod 2] c₂) :
    ¬ IsReducibleAB (K := ZMod 2) T ∧
      ∀ T' : Finset (U ⊗[ZMod 2] V ⊗[ZMod 2] W), (∀ y ∈ T', y ≠ 0) →
        ¬ IsFlipA (K := ZMod 2) T T' := by
  constructor
  · intro hred
    rw [isReducibleAB_iff] at hred
    rcases hred with ⟨I, hIT, ⟨x₀, hx₀⟩, A, B, Γ, hfac, hdimA, hdepB⟩
    have hfac_ne : ∀ z : ↥I, A z ⊗ₜ[ZMod 2] B z ⊗ₜ[ZMod 2] Γ z ≠ 0 := fun z ↦ by
      have hz0 : z.1 ≠ 0 := h0 z.1 (hIT z.2)
      rw [hfac z] at hz0
      exact hz0
    have hcard : I.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      have hAx0 : A ⟨x₀, hx₀⟩ ≠ 0 := (tmul3_ne_zero_iff.mp (hfac_ne ⟨x₀, hx₀⟩)).1
      have hAx : A ⟨x, hx⟩ ≠ 0 := (tmul3_ne_zero_iff.mp (hfac_ne ⟨x, hx⟩)).1
      have hAy : A ⟨y, hy⟩ ≠ 0 := (tmul3_ne_zero_iff.mp (hfac_ne ⟨y, hy⟩)).1
      have _ : FiniteDimensional (ZMod 2) (Submodule.span (ZMod 2) (Set.range A)) :=
        FiniteDimensional.span_of_finite (ZMod 2) (Set.finite_range A)
      have hspan : Submodule.span (ZMod 2) ({A ⟨x₀, hx₀⟩} : Set U) =
          Submodule.span (ZMod 2) (Set.range A) := by
        apply Submodule.eq_of_le_of_finrank_eq
        · rw [Submodule.span_singleton_le_iff_mem]
          exact Submodule.subset_span ⟨⟨x₀, hx₀⟩, rfl⟩
        · rw [finrank_span_singleton hAx0, hdimA]
      have heq0 : ∀ z : ↥I, A z ≠ 0 → A z = A ⟨x₀, hx₀⟩ := fun z hz ↦ by
        have hmem : A z ∈ Submodule.span (ZMod 2) ({A ⟨x₀, hx₀⟩} : Set U) :=
          hspan ▸ Submodule.subset_span ⟨z, rfl⟩
        rw [Submodule.mem_span_singleton] at hmem
        rcases hmem with ⟨c, hc⟩
        have hc01 : c = 0 ∨ c = 1 := by
          fin_cases c
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hc01 with rfl | rfl
        · rw [zero_smul] at hc; exact absurd hc.symm hz
        · rw [one_smul] at hc; exact hc.symm
      have hAxy : A ⟨x, hx⟩ = A ⟨y, hy⟩ := (heq0 ⟨x, hx⟩ hAx).trans (heq0 ⟨y, hy⟩ hAy).symm
      have hxeq : x = A ⟨x, hx⟩ ⊗ₜ[ZMod 2] B ⟨x, hx⟩ ⊗ₜ[ZMod 2] Γ ⟨x, hx⟩ := hfac ⟨x, hx⟩
      have hyeq : y = A ⟨y, hy⟩ ⊗ₜ[ZMod 2] B ⟨y, hy⟩ ⊗ₜ[ZMod 2] Γ ⟨y, hy⟩ := hfac ⟨y, hy⟩
      rw [hxeq, hyeq]
      exact hfirst (hxeq ▸ hIT hx) (hyeq ▸ hIT hy) hAxy
    have hsubsing : Subsingleton ↥I := by
      rw [← Fintype.card_le_one_iff_subsingleton, Fintype.card_coe]
      exact hcard
    apply hdepB
    rw [Fintype.linearIndependent_iff]
    intro f hf z
    have huniq : ∀ w : ↥I, w = z := fun w ↦ Subsingleton.elim w z
    have hsum : ∑ w : ↥I, f w • B w = f z • B z := by
      rw [Finset.sum_eq_single z]
      · intro w _ hwz; exact absurd (huniq w) hwz
      · intro h; exact absurd (Finset.mem_univ z) h
    rw [hsum] at hf
    have hBz : B z ≠ 0 := (tmul3_ne_zero_iff.mp (hfac_ne z)).2.1
    exact (smul_eq_zero.mp hf).resolve_right hBz
  · intro T' h0' hflip
    classical
    rw [isFlipA_iff] at hflip
    rcases hflip with ⟨_, A, B, B', Γ, Γ', T₀, h1, h2, hT₀, hT'eq⟩
    have h12 : A ⊗ₜ[ZMod 2] B ⊗ₜ[ZMod 2] Γ = A ⊗ₜ[ZMod 2] B' ⊗ₜ[ZMod 2] Γ' :=
      hfirst h1 h2 rfl
    obtain ⟨_, hB, hC⟩ := eq_of_tmul3_eq_zmod2 h12 (h0 _ h1)
    have hT0eq : T₀ = A ⊗ₜ[ZMod 2] B' ⊗ₜ[ZMod 2] Γ' := by
      rcases hT₀ with rfl | rfl
      · rw [hB]
      · rw [hC]
    have h0mem : (0 : U ⊗[ZMod 2] V ⊗[ZMod 2] W) ∈ T' := by
      rw [← hT'eq, Finset.mem_union]
      right
      simp [hT0eq]
    exact h0' 0 h0mem rfl

/-- Generic slot-permutation checker for `isolatedScheme222` using injectivity of the mapped
first factor. -/
private lemma isolated_perm_not_red_and_no_flip
    (E : MatrixMulTensorSpace (ZMod 2) 2 2 2 ≃ₗ[ZMod 2] MatrixMulTensorSpace (ZMod 2) 2 2 2)
    (f₁ f₂ f₃ : Fin 8 → Matrix (Fin 2) (Fin 2) (ZMod 2))
    (hE : ∀ r : Fin 8, E (isolatedTensor r) = f₁ r ⊗ₜ[ZMod 2] f₂ r ⊗ₜ[ZMod 2] f₃ r)
    (hinj : Function.Injective f₁) :
    ¬ IsReducibleAB (K := ZMod 2) (isolatedScheme222.tensors.map E.toEquiv.toEmbedding) ∧
      ∀ S' : MatrixMulScheme (ZMod 2) 2 2 2,
        ¬ IsFlipA (K := ZMod 2)
          (isolatedScheme222.tensors.map E.toEquiv.toEmbedding)
          (S'.tensors.map E.toEquiv.toEmbedding) := by
  have hmem_iso : ∀ x ∈ isolatedScheme222.tensors, ∃ r : Fin 8, x = isolatedTensor r := by
    classical
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
    exact ⟨r, rfl⟩
  have h0E : ∀ {T : MatrixMulScheme (ZMod 2) 2 2 2},
      ∀ y ∈ T.tensors.map E.toEquiv.toEmbedding, y ≠ 0 := by
    intro T y hy hz
    rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact (T.rankOne_mem x hx).ne_zero (ZMod 2) (E.injective (by simpa using hz))
  have hres := not_reducible_and_no_flipA_of_inj_first (h0E (T := isolatedScheme222)) ?_
  · exact ⟨hres.1, fun S' ↦ hres.2 _ (h0E (T := S'))⟩
  · intro a₁ a₂ b₁ b₂ c₁ c₂ h1 h2 ha
    rcases Finset.mem_map.mp h1 with ⟨x₁, hx₁, hx1eq⟩
    rcases Finset.mem_map.mp h2 with ⟨x₂, hx₂, hx2eq⟩
    rcases hmem_iso x₁ hx₁ with ⟨r₁, rfl⟩
    rcases hmem_iso x₂ hx₂ with ⟨r₂, rfl⟩
    change E (isolatedTensor r₁) = _ at hx1eq
    change E (isolatedTensor r₂) = _ at hx2eq
    rw [hE] at hx1eq hx2eq
    have hne1 : f₁ r₁ ⊗ₜ[ZMod 2] f₂ r₁ ⊗ₜ[ZMod 2] f₃ r₁ ≠ 0 := by
      rw [← hE]
      exact fun hz ↦ isolatedTensor_ne_zero r₁ (E.injective (by simpa using hz))
    have hne2 : f₁ r₂ ⊗ₜ[ZMod 2] f₂ r₂ ⊗ₜ[ZMod 2] f₃ r₂ ≠ 0 := by
      rw [← hE]
      exact fun hz ↦ isolatedTensor_ne_zero r₂ (E.injective (by simpa using hz))
    have hr : r₁ = r₂ := hinj ((eq_of_tmul3_eq_zmod2 hx1eq hne1).1.trans
      (ha.trans (eq_of_tmul3_eq_zmod2 hx2eq hne2).1.symm))
    rw [← hx1eq, ← hx2eq, hr]

/-- `isolatedScheme222` is irreducible. -/
theorem isolatedScheme222_not_isReducible : ¬ IsReducible isolatedScheme222 := by
  rw [isReducible_iff]
  push Not
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hid : isolatedScheme222.tensors.map
        (LinearEquiv.refl (ZMod 2) _).toEquiv.toEmbedding = isolatedScheme222.tensors := by
      ext x; simp
    rw [← hid]
    exact (isolated_perm_not_red_and_no_flip (LinearEquiv.refl (ZMod 2) _)
      isolatedA isolatedB isolatedC (fun _ ↦ rfl) isolatedA_injective).1
  · exact (isolated_perm_not_red_and_no_flip (swapAB (K := ZMod 2))
      isolatedB isolatedA isolatedC (fun r ↦ swapAB_tmul _ _ _) isolatedB_injective).1
  · exact (isolated_perm_not_red_and_no_flip (swapBC (K := ZMod 2))
      isolatedA isolatedC isolatedB (fun r ↦ swapBC_tmul _ _ _) isolatedA_injective).1
  · exact (isolated_perm_not_red_and_no_flip (rotRight (K := ZMod 2))
      isolatedC isolatedA isolatedB (fun r ↦ rotRight_tmul _ _ _) isolatedC_injective).1
  · exact (isolated_perm_not_red_and_no_flip (rotLeft (K := ZMod 2))
      isolatedB isolatedC isolatedA (fun r ↦ rotLeft_tmul _ _ _) isolatedB_injective).1
  · exact (isolated_perm_not_red_and_no_flip (swapAC (K := ZMod 2))
      isolatedC isolatedB isolatedA (fun r ↦ swapAC_tmul _ _ _) isolatedC_injective).1

/-- `isolatedScheme222` admits no flips. -/
theorem isolatedScheme222_no_flip (S' : MatrixMulScheme (ZMod 2) 2 2 2) :
    ¬ IsFlip isolatedScheme222 S' := by
  rw [isFlip_iff]
  rintro (hA | hB | hC)
  · have hid : ∀ T : MatrixMulScheme (ZMod 2) 2 2 2,
        T.tensors.map (LinearEquiv.refl (ZMod 2) _).toEquiv.toEmbedding = T.tensors := fun T ↦ by
      ext x; simp
    exact (isolated_perm_not_red_and_no_flip (LinearEquiv.refl (ZMod 2) _)
      isolatedA isolatedB isolatedC (fun _ ↦ rfl) isolatedA_injective).2 S'
      (by simpa [hid] using hA)
  · exact (isolated_perm_not_red_and_no_flip (swapAB (K := ZMod 2))
      isolatedB isolatedA isolatedC (fun r ↦ swapAB_tmul _ _ _) isolatedB_injective).2 S' hB
  · exact (isolated_perm_not_red_and_no_flip (swapAC (K := ZMod 2))
      isolatedC isolatedB isolatedA (fun r ↦ swapAC_tmul _ _ _) isolatedC_injective).2 S' hC

/-- **Section 4 isolated-vertex theorem** (`arXiv:2212.01175`):
In `boundedFlipGraph (ZMod 2) 2 2 2 8`, the orbit of `isolatedScheme222` has zero neighbors. -/
theorem isolatedScheme222_isolated :
    ∀ w : { v : SchemeOrbit (ZMod 2) 2 2 2 // v.rank ≤ 8 },
      ¬ (boundedFlipGraph (ZMod 2) 2 2 2 8).Adj
        ⟨toSchemeOrbit isolatedScheme222, by simp [isolatedScheme222_rank]⟩ w := by
  rintro ⟨w, hw⟩ hadj
  rw [boundedFlipGraph_adj_iff, undirectedFlipGraph_adj_iff, flipGraphAdj_iff,
    flipGraphAdj_iff] at hadj
  rcases hadj with ⟨_, (hF | hR) | (hF | hR)⟩
  · obtain ⟨T, rfl⟩ := toSchemeOrbit_surjective w
    rw [flipEdge_mk_iff] at hF
    rcases hF with ⟨g, hflip⟩
    exact isolatedScheme222_no_flip (g • T) hflip
  · obtain ⟨T, rfl⟩ := toSchemeOrbit_surjective w
    rw [reductionEdge_mk_iff] at hR
    rcases hR with ⟨_, hred⟩
    exact isolatedScheme222_not_isReducible (isReducible_of_isReduction hred)
  · have hF' := flipEdge_symm hF
    obtain ⟨T, rfl⟩ := toSchemeOrbit_surjective w
    rw [flipEdge_mk_iff] at hF'
    rcases hF' with ⟨g, hflip⟩
    exact isolatedScheme222_no_flip (g • T) hflip
  · have hlt : (toSchemeOrbit isolatedScheme222).rank < w.rank := reductionEdge_rank_lt hR
    simp only [SchemeOrbit.rank_mk, isolatedScheme222_rank] at hlt
    omega

/-- **Section 4 disconnectedness corollary** (`arXiv:2212.01175`):
The bounded `(2, 2, 2)`-flip graph of rank at most `8` over `ZMod 2` is not connected
(`isolatedScheme222` forms an isolated component distinct from the component of the standard
algorithm), whereas `undirectedFlipGraph (ZMod 2) 2 2 2` connects them by Theorem 9. -/
theorem boundedFlipGraph_two_eight_not_connected :
    ¬ (boundedFlipGraph (ZMod 2) 2 2 2 8).Connected := by
  intro hconn
  let vIso : { v : SchemeOrbit (ZMod 2) 2 2 2 // v.rank ≤ 8 } :=
    ⟨toSchemeOrbit isolatedScheme222, by simp [isolatedScheme222_rank]⟩
  let vStd : { v : SchemeOrbit (ZMod 2) 2 2 2 // v.rank ≤ 8 } :=
    ⟨toSchemeOrbit (standardScheme (ZMod 2) 2 2 2), by simp [standardScheme_rank]⟩
  have hne : vIso ≠ vStd := by
    intro hEq
    have horb : toSchemeOrbit isolatedScheme222 =
        toSchemeOrbit (standardScheme (ZMod 2) 2 2 2) := congrArg Subtype.val hEq
    rw [toSchemeOrbit_eq_iff] at horb
    rcases horb with ⟨g, hg⟩
    have hflip : IsFlip isolatedScheme222 (g • canonicalFlip222) := by
      rw [← hg, isFlip_smul_iff]
      exact isFlip_standardScheme_canonicalFlip222
    exact isolatedScheme222_no_flip _ hflip
  have hno_walk : ∀ {w : { v : SchemeOrbit (ZMod 2) 2 2 2 // v.rank ≤ 8 }},
      (boundedFlipGraph (ZMod 2) 2 2 2 8).Walk vIso w → vIso ≠ w → False := by
    intro w p hvw
    cases p with
    | nil => exact hvw rfl
    | cons hadj _ => exact isolatedScheme222_isolated _ hadj
  rcases hconn.preconnected vIso vStd with ⟨p⟩
  exact hno_walk p hne

end IsolatedScheme

/-! ### Part 2: Non-degenerate joint non-vacuity witnesses for the main theorems -/

section NonVacuityWitnesses

/-- Joint non-vacuity witness for **Lemma 5**,
**Lemma 6**, and **Theorem 7** on non-degenerate
`2 × 2` matrices over `ZMod 2`. -/
theorem witness_lemma5_lemma6_theorem7 :
    let e00 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 0 0 1
    let e01 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 0 1 1
    let e10 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 1 0 1
    (Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({e00, e01} : Set _)) = 2 ∧
     Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({e00, e10} : Set _)) = 2) ∧
    (Submodule.span (ZMod 2) ({e00, e01} : Set _) =
      Submodule.span (ZMod 2) ({e00, e00 + e01} : Set _) ∧
     Submodule.span (ZMod 2) ({e00, e10} : Set _) =
      Submodule.span (ZMod 2) ({e00 + e10, e10} : Set _)) ∧
    ({e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] e00, e01 ⊗ₜ[ZMod 2] e01 ⊗ₜ[ZMod 2] e10} : Set _) =
      {e01 ⊗ₜ[ZMod 2] e01 ⊗ₜ[ZMod 2] e10, e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] e00} := by
  let e00 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 0 0 1
  let e01 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 0 1 1
  let e10 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 1 0 1
  have hB : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({e00, e01} : Set _)) = 2 := by
    rw [finrank_span_pair_eq_two_iff, Fintype.linearIndependent_iff]
    intro c hc i
    rw [Fin.sum_univ_two] at hc
    fin_cases i
    · have hv := congrFun (congrFun hc 0) 0; simpa [e00, e01] using hv
    · have hv := congrFun (congrFun hc 0) 1; simpa [e00, e01] using hv
  have hC : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({e00, e10} : Set _)) = 2 := by
    rw [finrank_span_pair_eq_two_iff, Fintype.linearIndependent_iff]
    intro c hc i
    rw [Fin.sum_univ_two] at hc
    fin_cases i
    · have hv := congrFun (congrFun hc 0) 0; simpa [e00, e10] using hv
    · have hv := congrFun (congrFun hc 1) 0; simpa [e00, e10] using hv
  have hsum : e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] e00 + e00 ⊗ₜ[ZMod 2] e01 ⊗ₜ[ZMod 2] e10 =
      e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] (e00 + e10) + e00 ⊗ₜ[ZMod 2] (e00 + e01) ⊗ₜ[ZMod 2] e10 := by
    simp only [TensorProduct.tmul_add, TensorProduct.add_tmul]
    have h2 : e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] e10 + e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] e10 = 0 := by
      have hc : (2 : ZMod 2) = 0 := rfl
      rw [← two_smul (ZMod 2), hc, zero_smul]
    calc e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] e00 + e00 ⊗ₜ[ZMod 2] e01 ⊗ₜ[ZMod 2] e10
        = e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] e00 + 0 + e00 ⊗ₜ[ZMod 2] e01 ⊗ₜ[ZMod 2] e10 := by abel
      _ = e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] e00 +
          (e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] e10 + e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] e10) +
          e00 ⊗ₜ[ZMod 2] e01 ⊗ₜ[ZMod 2] e10 := by rw [h2]
      _ = e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] e00 + e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] e10 +
          (e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] e10 + e00 ⊗ₜ[ZMod 2] e01 ⊗ₜ[ZMod 2] e10) := by abel
  have hne : ({e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] e00, e00 ⊗ₜ[ZMod 2] e01 ⊗ₜ[ZMod 2] e10} : Set _) ≠
      {e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] (e00 + e10),
       e00 ⊗ₜ[ZMod 2] (e00 + e01) ⊗ₜ[ZMod 2] e10} := by
    intro hEq
    have hmem : e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] (e00 + e10) ∈
        ({e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] e00, e00 ⊗ₜ[ZMod 2] e01 ⊗ₜ[ZMod 2] e10} : Set _) := by
      rw [hEq]; simp
    have hne0 : e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] (e00 + e10) ≠ 0 := by
      rw [tmul3_ne_zero_iff]
      refine ⟨?_, ?_, ?_⟩ <;> intro h0
      · have hv := congrFun (congrFun h0 0) 0; simp [e00] at hv
      · have hv := congrFun (congrFun h0 0) 0; simp [e00] at hv
      · have hv := congrFun (congrFun h0 0) 0; simp [e00, e10] at hv
    rcases hmem with h1 | h2
    · obtain ⟨_, _, hC'⟩ := eq_of_tmul3_eq_zmod2 h1 hne0
      have hv := congrFun (congrFun hC' 1) 0; simp [e00, e10] at hv
    · obtain ⟨_, hB', _⟩ := eq_of_tmul3_eq_zmod2 h2 hne0
      have hv := congrFun (congrFun hB' 0) 0; simp [e00, e01] at hv
  have he00_ne : e00 ≠ 0 := fun h0 ↦ by have hv := congrFun (congrFun h0 0) 0; simp [e00] at hv
  have hthm1 := two_tensor_replacement_structure (K := ZMod 2) he00_ne he00_ne hsum hB hC hne
  have hlem1 := eq_pair_of_sum_tprod_eq_of_finrank_eq_two (K := ZMod 2)
    (add_comm (e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] e00) (e01 ⊗ₜ[ZMod 2] e01 ⊗ₜ[ZMod 2] e10))
    hB hB hC
  exact ⟨⟨hB, hC⟩, ⟨hthm1.2.1, hthm1.2.2⟩, hlem1⟩

/-- Joint non-vacuity witness for **Proposition 3** (`exists_scheme_rank_sub_one_of_isReducible`):
there exists an explicit reducible rank-9 `(2, 2, 2)`-matrix multiplication scheme over `ZMod 2`,
and Proposition 3 yields a rank-8 scheme. -/
theorem witness_proposition3 :
    ∃ S : MatrixMulScheme (ZMod 2) 2 2 2,
      S.rank = 9 ∧ IsReducible S ∧
      ∃ S' : MatrixMulScheme (ZMod 2) 2 2 2, S'.rank = S.rank - 1 := by
  classical
  let e00 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 0 0 1
  let e01 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 0 1 1
  let e10 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 1 0 1
  have hu1mem : e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] (e00 + e10) ∈ canonicalFlip222.tensors :=
    (mem_canonicalFlip222_tensors _).mpr (Or.inr (Or.inl rfl))
  have h1ne : e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] e00 ≠ 0 := by
    rw [← stdBasisTensor_eq]; exact (isRankOne_stdBasisTensor (ZMod 2) 0 0 0).ne_zero (ZMod 2)
  have h2ne : e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] e10 ≠ 0 := by
    rw [tmul3_ne_zero_iff]
    refine ⟨?_, ?_, ?_⟩ <;> intro h0
    · have hv := congrFun (congrFun h0 0) 0; simp [e00] at hv
    · have hv := congrFun (congrFun h0 0) 0; simp [e00] at hv
    · have hv := congrFun (congrFun h0 1) 0; simp [e10] at hv
  have h12 : e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] e00 ≠ e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] e10 := by
    intro hEq
    obtain ⟨_, _, hC⟩ := eq_of_tmul3_eq_zmod2 hEq h1ne
    have hv := congrFun (congrFun hC 0) 0; simp [e00, e10] at hv
  have h1not : e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] e00 ∉
      canonicalFlip222.tensors.erase (e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] (e00 + e10)) := by
    intro hIn
    have hIn' := (mem_canonicalFlip222_tensors _).mp (Finset.mem_of_mem_erase hIn)
    rcases hIn' with ⟨_, hnot, _⟩ | h1 | h2
    · exact hnot (stdBasisTensor_eq (ZMod 2) 0 0 0).symm
    · obtain ⟨_, _, hC⟩ := eq_of_tmul3_eq_zmod2 h1 h1ne
      have hv := congrFun (congrFun hC 1) 0; simp [e00] at hv
    · obtain ⟨_, hB, _⟩ := eq_of_tmul3_eq_zmod2 h2 h1ne
      have hv := congrFun (congrFun hB 0) 1; simp [e00] at hv
  have h2not : e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] e10 ∉
      canonicalFlip222.tensors.erase (e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] (e00 + e10)) := by
    intro hIn
    have hIn' := (mem_canonicalFlip222_tensors _).mp (Finset.mem_of_mem_erase hIn)
    rcases hIn' with ⟨hstd, _, _⟩ | h1 | h2
    · rcases (mem_standardScheme_tensors (ZMod 2)).mp hstd with ⟨i, j, k, hEq⟩
      rw [stdBasisTensor_eq] at hEq
      obtain ⟨hA, hB, hC⟩ := eq_of_tmul3_eq_zmod2 hEq.symm h2ne
      have hi : i = 0 ∧ j = 0 := by
        have hv := congrFun (congrFun hA 0) 0; simp [e00] at hv
        fin_cases i <;> fin_cases j <;> simp at hv ⊢
      have hk1 : k = 0 := by
        have hv := congrFun (congrFun hB 0) 0; simp [e00, hi.2] at hv
        fin_cases k <;> simp at hv ⊢
      have hk2 : k = 1 := by
        have hv := congrFun (congrFun hC 1) 0; simp [e10, hi.1] at hv
        fin_cases k <;> simp at hv ⊢
      exact absurd (hk1.symm.trans hk2) (by decide)
    · obtain ⟨_, _, hC⟩ := eq_of_tmul3_eq_zmod2 h1 h2ne
      have hv := congrFun (congrFun hC 0) 0; simp [e10] at hv
    · obtain ⟨_, hB, _⟩ := eq_of_tmul3_eq_zmod2 h2 h2ne
      have hv := congrFun (congrFun hB 0) 1; simp [e00] at hv
  obtain ⟨S, hStensors, hRed⟩ :=
    isReduction_of_splitC canonicalFlip222 hu1mem h1ne h2ne h12 h1not h2not
  have hSrank : S.rank = 9 := by
    rw [MatrixMulScheme.rank_eq_card, hStensors]
    have h1not' : e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] e00 ∉
        insert (e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] e10)
          (canonicalFlip222.tensors.erase (e00 ⊗ₜ[ZMod 2] e00 ⊗ₜ[ZMod 2] (e00 + e10))) := by
      simp [h12, h1not]
    rw [Finset.card_insert_of_notMem h1not', Finset.card_insert_of_notMem h2not,
      Finset.card_erase_of_mem hu1mem, ← MatrixMulScheme.rank_eq_card, canonicalFlip222_rank]
  have hSirr : IsReducible S := isReducible_of_isReduction hRed
  exact ⟨S, hSrank, hSirr, exists_scheme_rank_sub_one_of_isReducible S hSirr⟩

/-- Joint non-vacuity witness for **Theorem 9** (`flipGraph_weaklyConnected`):
in `undirectedFlipGraph (ZMod 2) 2 2 2`, the distinct orbits of `standardScheme (ZMod 2) 2 2 2`
(rank 8), `strassenScheme (ZMod 2)` (rank 7), and `isolatedScheme222` (rank 8, isolated in
`boundedFlipGraph (ZMod 2) 2 2 2 8`) are all mutually reachable. -/
theorem witness_theorem9 :
    toSchemeOrbit (standardScheme (ZMod 2) 2 2 2) ≠ toSchemeOrbit (strassenScheme (ZMod 2)) ∧
    (undirectedFlipGraph (ZMod 2) 2 2 2).Reachable
      (toSchemeOrbit (standardScheme (ZMod 2) 2 2 2)) (toSchemeOrbit (strassenScheme (ZMod 2))) ∧
    (undirectedFlipGraph (ZMod 2) 2 2 2).Reachable
      (toSchemeOrbit (standardScheme (ZMod 2) 2 2 2)) (toSchemeOrbit isolatedScheme222) := by
  refine ⟨?_, (flipGraph_weaklyConnected (ZMod 2) 2 2 2).preconnected _ _,
    (flipGraph_weaklyConnected (ZMod 2) 2 2 2).preconnected _ _⟩
  intro hEq
  have hr := congrArg SchemeOrbit.rank hEq
  simp only [SchemeOrbit.rank_mk, standardScheme_rank, strassenScheme_rank] at hr
  omega

/-- Joint non-vacuity witness for **Corollary 10** (`isFlip_of_irreducible_diff_two_zmod2`):
`standardScheme (ZMod 2) 2 2 2` and `canonicalFlip222` satisfy all hypotheses of Corollary 10
(`¬ IsReducible`, equal rank `8`, and `(S.tensors \ S'.tensors).card = 2`), yielding
`IsFlip (standardScheme (ZMod 2) 2 2 2) canonicalFlip222`. -/
theorem witness_corollary10 :
    ¬ IsReducible (standardScheme (ZMod 2) 2 2 2) ∧
    (standardScheme (ZMod 2) 2 2 2).rank = canonicalFlip222.rank ∧
    (∀ [DecidableEq (MatrixMulTensorSpace (ZMod 2) 2 2 2)],
      ((standardScheme (ZMod 2) 2 2 2).tensors \ canonicalFlip222.tensors).card = 2) ∧
    IsFlip (standardScheme (ZMod 2) 2 2 2) canonicalFlip222 := by
  have hirr : ¬ IsReducible (standardScheme (ZMod 2) 2 2 2) :=
    standardScheme_not_isReducible (ZMod 2) 2 2 2
  have hrank : (standardScheme (ZMod 2) 2 2 2).rank = canonicalFlip222.rank := by
    rw [standardScheme_rank, canonicalFlip222_rank]
  have hdiff : ∀ [DecidableEq (MatrixMulTensorSpace (ZMod 2) 2 2 2)],
      ((standardScheme (ZMod 2) 2 2 2).tensors \ canonicalFlip222.tensors).card = 2 := by
    intro _
    have hsdiff : (standardScheme (ZMod 2) 2 2 2).tensors \ canonicalFlip222.tensors =
        {stdBasisTensor (ZMod 2) 0 0 0, stdBasisTensor (ZMod 2) 0 0 1} := by
      ext x
      rw [Finset.mem_sdiff, mem_canonicalFlip222_tensors, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hxS, hnot⟩
        by_contra hnotpair
        rw [not_or] at hnotpair
        exact hnot (Or.inl ⟨hxS, hnotpair⟩)
      · rintro (rfl | rfl)
        · refine ⟨(mem_standardScheme_tensors (ZMod 2)).mpr ⟨0, 0, 0, rfl⟩, ?_⟩
          rintro (⟨_, hnot, _⟩ | h1 | h2)
          · exact hnot rfl
          · rw [stdBasisTensor_eq] at h1
            have hne := (isRankOne_stdBasisTensor (ZMod 2) (n := 2) (m := 2) (p := 2) 0 0 0).ne_zero
              (ZMod 2)
            rw [stdBasisTensor_eq] at hne
            obtain ⟨_, _, hC⟩ := eq_of_tmul3_eq_zmod2 h1 hne
            have hv := congrFun (congrFun hC 1) 0; simp at hv
          · rw [stdBasisTensor_eq] at h2
            have hne := (isRankOne_stdBasisTensor (ZMod 2) (n := 2) (m := 2) (p := 2) 0 0 0).ne_zero
              (ZMod 2)
            rw [stdBasisTensor_eq] at hne
            obtain ⟨_, hB, _⟩ := eq_of_tmul3_eq_zmod2 h2 hne
            have hv := congrFun (congrFun hB 0) 1; simp at hv
        · refine ⟨(mem_standardScheme_tensors (ZMod 2)).mpr ⟨0, 0, 1, rfl⟩, ?_⟩
          rintro (⟨_, _, hnot⟩ | h1 | h2)
          · exact hnot rfl
          · rw [stdBasisTensor_eq] at h1
            have hne := (isRankOne_stdBasisTensor (ZMod 2) (n := 2) (m := 2) (p := 2) 0 0 1).ne_zero
              (ZMod 2)
            rw [stdBasisTensor_eq] at hne
            obtain ⟨_, _, hC⟩ := eq_of_tmul3_eq_zmod2 h1 hne
            have hv := congrFun (congrFun hC 0) 0; simp at hv
          · rw [stdBasisTensor_eq] at h2
            have hne := (isRankOne_stdBasisTensor (ZMod 2) (n := 2) (m := 2) (p := 2) 0 0 1).ne_zero
              (ZMod 2)
            rw [stdBasisTensor_eq] at hne
            obtain ⟨_, hB, _⟩ := eq_of_tmul3_eq_zmod2 h2 hne
            have hv := congrFun (congrFun hB 0) 0; simp at hv
    rw [hsdiff, Finset.card_pair]
    intro hEq
    have h := stdBasisTensor_injective (ZMod 2)
      (a₁ := ((0 : Fin 2), (0 : Fin 2), (0 : Fin 2)))
      (a₂ := ((0 : Fin 2), (0 : Fin 2), (1 : Fin 2))) hEq
    simp at h
  have hflip : IsFlip (standardScheme (ZMod 2) 2 2 2) canonicalFlip222 := by
    classical
    exact isFlip_of_irreducible_diff_two_zmod2 hirr hrank hdiff
  exact ⟨hirr, hrank, hdiff, hflip⟩

end NonVacuityWitnesses

end

end Papers.arxiv_2212_01175
