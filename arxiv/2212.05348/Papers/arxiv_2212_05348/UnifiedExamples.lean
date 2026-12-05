module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Veliz-Cuba, Vanessa Newsome-Slade,
   Elena S. Dimitrova, "A unified approach to reverse engineering and data selection for unique
   network identification", arXiv:2212.05348 (v1), https://arxiv.org/abs/2212.05348, DOI:
   https://doi.org/10.1137/22m1540570. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05348.ExperimentalDesign
public import Papers.arxiv_2212_05348.StanleyReisnerIdeals

import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# Unified Ideal Primary Decomposition Benchmarks

Formalization of the finite-field unified primary decomposition benchmarks from Section 3.2 and the
Boolean parity ideal decompositions from Section 4.1 of `arXiv:2212.05348v1`
(`main.tex`), illustrating how the extended squarefree monomial
ideal $I^{\mathrm{ext}}$ simultaneously encodes both unsigned and signed minimal wiring diagrams
and demonstrating the mutual independence of unsigned and signed min-set counts and ideal
primality.

## Main declarations

- **Five-variable quinary dataset**: `example34Data`,
  `extendedDataIdeal_example34Data_eq_span`, `extMinSets_example34Data`,
  `ncard_extMinSets_example34Data`, `isMinimalPrimaryDecomposition_extendedDataIdeal_example34Data`,
  `extendedDataIdeal_example34Data`, `unsignedMinSets_example34Data`,
  `ncard_unsignedMinSets_example34Data`,
  `isMinimalPrimaryDecomposition_unsignedDataIdeal_example34Data`,
  `unsignedDataIdeal_example34Data`, `signedMinSets_example34Data`,
  `ncard_signedMinSets_example34Data`,
  `isMinimalPrimaryDecomposition_signedDataIdeal_example34Data`, `signedDataIdeal_example34Data`.
- **Binary dataset with fewer signed than unsigned min-sets**: `example35Data`,
  `extMinSets_example35Data`, `isMinimalPrimaryDecomposition_extendedDataIdeal_example35Data`,
  `extendedDataIdeal_example35Data`, `not_isPrime_extendedDataIdeal_example35Data`,
  `unsignedMinSets_example35Data`, `ncard_unsignedMinSets_example35Data`,
  `isMinimalPrimaryDecomposition_unsignedDataIdeal_example35Data`,
  `unsignedDataIdeal_example35Data`, `not_isPrime_unsignedDataIdeal_example35Data`,
  `signedMinSets_example35Data`, `ncard_signedMinSets_example35Data`,
  `ncard_signedMinSets_lt_ncard_unsignedMinSets_example35Data`,
  `isMinimalPrimaryDecomposition_signedDataIdeal_example35Data`, `signedDataIdeal_example35Data`,
  `isPrime_signedDataIdeal_example35Data`.
- **Ternary dataset with more signed than unsigned min-sets**: `example36Data`,
  `extMinSets_example36Data`, `isMinimalPrimaryDecomposition_extendedDataIdeal_example36Data`,
  `extendedDataIdeal_example36Data`, `not_isPrime_extendedDataIdeal_example36Data`,
  `unsignedMinSets_example36Data`, `ncard_unsignedMinSets_example36Data`,
  `isMinimalPrimaryDecomposition_unsignedDataIdeal_example36Data`,
  `unsignedDataIdeal_example36Data`, `isPrime_unsignedDataIdeal_example36Data`,
  `signedMinSets_example36Data`, `ncard_signedMinSets_example36Data`,
  `ncard_unsignedMinSets_lt_ncard_signedMinSets_example36Data`,
  `isMinimalPrimaryDecomposition_signedDataIdeal_example36Data`, `signedDataIdeal_example36Data`,
  `not_isPrime_signedDataIdeal_example36Data`.
- **Boolean parity dataset ideal decompositions exceeding diagonal length**:
  `extendedDataIdeal_example45Data_eq_span`, `extMinSets_example45Data`,
  `ncard_extMinSets_example45Data`, `isMinimalPrimaryDecomposition_extendedDataIdeal_example45Data`,
  `extendedDataIdeal_example45Data`,
  `isMinimalPrimaryDecomposition_unsignedDataIdeal_example45Data`,
  `unsignedDataIdeal_example45Data`,
  `isMinimalPrimaryDecomposition_signedDataIdeal_example45Data`, `signedDataIdeal_example45Data`.

## Source correspondence

- Quinary five-variable unified primary decomposition benchmark (,
  `main.tex:378–427`): `example34Data`, `extendedDataIdeal_example34Data_eq_span`,
  `extMinSets_example34Data`, `ncard_extMinSets_example34Data`,
  `isMinimalPrimaryDecomposition_extendedDataIdeal_example34Data`,
  `extendedDataIdeal_example34Data`, `unsignedMinSets_example34Data`,
  `ncard_unsignedMinSets_example34Data`,
  `isMinimalPrimaryDecomposition_unsignedDataIdeal_example34Data`,
  `unsignedDataIdeal_example34Data`, `signedMinSets_example34Data`,
  `ncard_signedMinSets_example34Data`,
  `isMinimalPrimaryDecomposition_signedDataIdeal_example34Data`, `signedDataIdeal_example34Data`.
- Non-prime extended and unsigned ideals with prime signed ideal and fewer signed than unsigned
  min-sets (, `main.tex:429–452`):
  `example35Data`, `extMinSets_example35Data`,
  `isMinimalPrimaryDecomposition_extendedDataIdeal_example35Data`,
  `extendedDataIdeal_example35Data`, `not_isPrime_extendedDataIdeal_example35Data`,
  `unsignedMinSets_example35Data`, `ncard_unsignedMinSets_example35Data`,
  `isMinimalPrimaryDecomposition_unsignedDataIdeal_example35Data`,
  `unsignedDataIdeal_example35Data`, `not_isPrime_unsignedDataIdeal_example35Data`,
  `signedMinSets_example35Data`, `ncard_signedMinSets_example35Data`,
  `ncard_signedMinSets_lt_ncard_unsignedMinSets_example35Data`,
  `isMinimalPrimaryDecomposition_signedDataIdeal_example35Data`, `signedDataIdeal_example35Data`,
  `isPrime_signedDataIdeal_example35Data`.
- Non-prime extended and signed ideals with prime unsigned ideal and more signed than unsigned
  min-sets (, `main.tex:429, 454–475`):
  `example36Data`, `extMinSets_example36Data`,
  `isMinimalPrimaryDecomposition_extendedDataIdeal_example36Data`,
  `extendedDataIdeal_example36Data`, `not_isPrime_extendedDataIdeal_example36Data`,
  `unsignedMinSets_example36Data`, `ncard_unsignedMinSets_example36Data`,
  `isMinimalPrimaryDecomposition_unsignedDataIdeal_example36Data`,
  `unsignedDataIdeal_example36Data`, `isPrime_unsignedDataIdeal_example36Data`,
  `signedMinSets_example36Data`, `ncard_signedMinSets_example36Data`,
  `ncard_unsignedMinSets_lt_ncard_signedMinSets_example36Data`,
  `isMinimalPrimaryDecomposition_signedDataIdeal_example36Data`, `signedDataIdeal_example36Data`,
  `not_isPrime_signedDataIdeal_example36Data`.
- Primary decompositions of $I^{\mathrm{ext}}$, $I$, and $I^{\mathrm{sgn}}$ for the Boolean parity
  dataset exceeding diagonal length (`main.tex:639–642`):
  `extendedDataIdeal_example45Data_eq_span`, `extMinSets_example45Data`,
  `ncard_extMinSets_example45Data`, `isMinimalPrimaryDecomposition_extendedDataIdeal_example45Data`,
  `extendedDataIdeal_example45Data`,
  `isMinimalPrimaryDecomposition_unsignedDataIdeal_example45Data`,
  `unsignedDataIdeal_example45Data`,
  `isMinimalPrimaryDecomposition_signedDataIdeal_example45Data`, `signedDataIdeal_example45Data`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_05348
open MvPolynomial

section PrivateHelpers
private lemma set_ne_of_mem_notMem {γ : Type*} {A B : Set γ} {x : γ} (hxA : x ∈ A) (hxB : x ∉ B) :
    A ≠ B := fun h ↦ hxB (h ▸ hxA)
private lemma not_subset_of_mem_notMem {γ : Type*} {A B : Set γ} {x : γ} (hxA : x ∈ A)
    (hxB : x ∉ B) : ¬ A ⊆ B := fun h ↦ hxB (h hxA)
private lemma ncard_triple_sets {γ : Type*} {a b c : γ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Set γ).ncard = 3 := by
  rw [Set.ncard_insert_of_notMem (by simp [hab, hac]), Set.ncard_pair hbc]
private lemma ncard_quad_sets {γ : Type*} {a b c d : γ} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : ({a, b, c, d} : Set γ).ncard = 4 := by
  rw [Set.ncard_insert_of_notMem (by simp [hab, hac, had]), ncard_triple_sets hbc hbd hcd]
private lemma incomp_pair {γ : Type*} {a b : Set γ} (hab : ¬ a ⊆ b) (hba : ¬ b ⊆ a) :
    ∀ A ∈ ({a, b} : Set (Set γ)), ∀ B ∈ ({a, b} : Set (Set γ)), A ⊆ B → A = B := by
  rintro A (rfl | rfl) B (rfl | rfl) hAB; exacts [rfl, absurd hAB hab, absurd hAB hba, rfl]
private lemma incomp_triple {γ : Type*} {a b c : Set γ} (hab : ¬ a ⊆ b) (hac : ¬ a ⊆ c)
    (hba : ¬ b ⊆ a) (hbc : ¬ b ⊆ c) (hca : ¬ c ⊆ a) (hcb : ¬ c ⊆ b) :
    ∀ A ∈ ({a, b, c} : Set (Set γ)), ∀ B ∈ ({a, b, c} : Set (Set γ)), A ⊆ B → A = B := by
  rintro A (rfl | rfl | rfl) B (rfl | rfl | rfl) hAB
  exacts [rfl, absurd hAB hab, absurd hAB hac, absurd hAB hba, rfl, absurd hAB hbc,
    absurd hAB hca, absurd hAB hcb, rfl]
private lemma incomp_quad_of_mem {γ : Type*} {a b c d : Set γ} {xa xb xc xd : γ}
    (ha : xa ∈ a ∧ xa ∉ b ∧ xa ∉ c ∧ xa ∉ d) (hb : xb ∈ b ∧ xb ∉ a ∧ xb ∉ c ∧ xb ∉ d)
    (hc : xc ∈ c ∧ xc ∉ a ∧ xc ∉ b ∧ xc ∉ d) (hd : xd ∈ d ∧ xd ∉ a ∧ xd ∉ b ∧ xd ∉ c) :
    (∀ A ∈ ({a, b, c, d} : Set (Set γ)), ∀ B ∈ ({a, b, c, d} : Set (Set γ)), A ⊆ B → A = B) ∧
      ({a, b, c, d} : Set (Set γ)).ncard = 4 := by
  refine ⟨?_, ncard_quad_sets (set_ne_of_mem_notMem ha.1 ha.2.1)
    (set_ne_of_mem_notMem ha.1 ha.2.2.1) (set_ne_of_mem_notMem ha.1 ha.2.2.2)
    (set_ne_of_mem_notMem hb.1 hb.2.2.1) (set_ne_of_mem_notMem hb.1 hb.2.2.2)
    (set_ne_of_mem_notMem hc.1 hc.2.2.2)⟩
  rintro A (rfl | rfl | rfl | rfl) B (rfl | rfl | rfl | rfl) hAB
  exacts [rfl, absurd (hAB ha.1) ha.2.1, absurd (hAB ha.1) ha.2.2.1, absurd (hAB ha.1) ha.2.2.2,
    absurd (hAB hb.1) hb.2.1, rfl, absurd (hAB hb.1) hb.2.2.1, absurd (hAB hb.1) hb.2.2.2,
    absurd (hAB hc.1) hc.2.1, absurd (hAB hc.1) hc.2.2.1, rfl, absurd (hAB hc.1) hc.2.2.2,
    absurd (hAB hd.1) hd.2.1, absurd (hAB hd.1) hd.2.2.1, absurd (hAB hd.1) hd.2.2.2, rfl]
private lemma exists_mem_extendedDiffSet_iff {ι α : Type*} [Finite ι] [Preorder α] {s₁ s₂ : ι → α}
    {σ : Finset (ι ⊕ ι)} (hσ : (extendedDiffSet s₁ s₂).toFinite.toFinset = σ) {Y : Set (ι ⊕ ι)} :
    (∃ w ∈ Y, w ∈ extendedDiffSet s₁ s₂) ↔ ∃ w ∈ σ, w ∈ Y :=
  ⟨fun ⟨w, hwY, hdiff⟩ ↦ ⟨w, hσ ▸ (Set.Finite.mem_toFinset _).mpr hdiff, hwY⟩,
   fun ⟨w, hwσ, hwY⟩ ↦ ⟨w, hwY, (Set.Finite.mem_toFinset _).mp (hσ.symm ▸ hwσ)⟩⟩
private lemma minimal_iff_mem_of_incomparable {γ : Type*} {P : Set γ → Prop} {F : Set (Set γ)}
    (hinc : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → A = B) (hP : ∀ Y, P Y ↔ ∃ S ∈ F, S ⊆ Y) (Y : Set γ) :
    Minimal P Y ↔ Y ∈ F := by
  refine ⟨fun hmin ↦ ?_,
    fun hYF ↦ ⟨(hP Y).mpr ⟨Y, hYF, Set.Subset.rfl⟩, fun Z hZ hZY ↦ ?_⟩⟩
  · obtain ⟨S, hSF, hSY⟩ := (hP Y).mp hmin.prop
    rwa [hmin.eq_of_superset ((hP S).mpr ⟨S, hSF, Set.Subset.rfl⟩) hSY]
  · obtain ⟨S, hSF, hSZ⟩ := (hP Z).mp hZ
    exact hinc S hSF Y hYF (hSZ.trans hZY) ▸ hSZ
private lemma minimal_dropSigns_eq_of_incomparable {ι : Type*} {M : Set (Set (ι ⊕ ι))}
    {F : Set (Set ι)} (himg : dropSigns '' M = F) (hinc : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → A = B) :
    {U : Set ι | Minimal (fun Y ↦ ∃ W ∈ M, dropSigns W = Y) U} = F := by
  have hmem : ∀ Y, (∃ W ∈ M, dropSigns W = Y) ↔ Y ∈ F := fun Y ↦ by rw [← himg]; rfl
  ext U; simp only [Set.mem_ofPred_eq, minimal_iff, hmem]
  exact ⟨fun ⟨hUF, _⟩ ↦ hUF, fun hUF ↦ ⟨hUF, fun V hVF hVU ↦ (hinc V hVF U hUF hVU).symm⟩⟩
private lemma toFinset_image_singleton {α β : Type*} [DecidableEq β] (f : α → β) {S : Set α}
    (hs : S.Finite) {a : α} (hS : S = {a}) : hs.toFinset.image f = {f a} := by ext y; simp [hS]
private lemma toFinset_image_pair {α β : Type*} [DecidableEq β] (f : α → β) {S : Set α}
    (hs : S.Finite) {a b : α} (hS : S = {a, b}) : hs.toFinset.image f = {f a, f b} := by
  ext y; simp only [Finset.mem_image, Set.Finite.mem_toFinset, hS, Set.mem_insert_iff,
    Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨x, hx, hy⟩ ↦ by rcases hx with rfl | rfl <;> simp [hy.symm],
    fun hy ↦ by rcases hy with rfl | rfl; exacts [⟨a, .inl rfl, rfl⟩, ⟨b, .inr rfl, rfl⟩]⟩
private lemma toFinset_image_triple {α β : Type*} [DecidableEq β] (f : α → β) {S : Set α}
    (hs : S.Finite) {a b c : α} (hS : S = {a, b, c}) : hs.toFinset.image f = {f a, f b, f c} := by
  ext y; simp only [Finset.mem_image, Set.Finite.mem_toFinset, hS, Set.mem_insert_iff,
    Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨x, hx, hy⟩ ↦ by rcases hx with rfl | rfl | rfl <;> simp [hy.symm], fun hy ↦ by
    rcases hy with rfl | rfl | rfl
    exacts [⟨a, .inl rfl, rfl⟩, ⟨b, .inr (.inl rfl), rfl⟩, ⟨c, .inr (.inr rfl), rfl⟩]⟩
private lemma toFinset_image_quad {α β : Type*} [DecidableEq β] (f : α → β) {S : Set α}
    (hs : S.Finite) {a b c d : α} (hS : S = {a, b, c, d}) :
    hs.toFinset.image f = {f a, f b, f c, f d} := by
  ext y; simp only [Finset.mem_image, Set.Finite.mem_toFinset, hS, Set.mem_insert_iff,
    Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨x, hx, hy⟩ ↦ by rcases hx with rfl | rfl | rfl | rfl <;> simp [hy.symm], fun hy ↦ by
    rcases hy with rfl | rfl | rfl | rfl
    exacts [⟨a, .inl rfl, rfl⟩, ⟨b, .inr (.inl rfl), rfl⟩,
      ⟨c, .inr (.inr (.inl rfl)), rfl⟩, ⟨d, .inr (.inr (.inr rfl)), rfl⟩]⟩
private lemma isSignConflictFree_singleton_inl {ι : Type*} (k : ι) :
    IsSignConflictFree ({Sum.inl k} : Set (ι ⊕ ι)) := fun _ ⟨_, hr⟩ ↦ by simp at hr
private lemma isSignConflictFree_inl_pair {ι : Type*} (j k : ι) :
    IsSignConflictFree ({Sum.inl j, Sum.inl k} : Set (ι ⊕ ι)) := fun _ ⟨_, hr⟩ ↦ by simp at hr
private lemma isSignConflictFree_inr_inl_of_ne {ι : Type*} {j k : ι} (h : j ≠ k) :
    IsSignConflictFree ({Sum.inr j, Sum.inl k} : Set (ι ⊕ ι)) := fun i ⟨hl, hr⟩ ↦
  h ((by simpa using hr : i = j).symm.trans (by simpa using hl : i = k))
private lemma not_isSignConflictFree_of_mem {ι : Type*} {W : Set (ι ⊕ ι)} {k : ι}
    (hl : Sum.inl k ∈ W) (hr : Sum.inr k ∈ W) : ¬ IsSignConflictFree W := fun h ↦ h k ⟨hl, hr⟩
private lemma not_isPrime_of_isMinimalPrimaryDecomposition {A : Type*} [CommRing A]
    {I Q₁ Q₂ : Ideal A} {t : Finset (Ideal A)} (ht : I.IsMinimalPrimaryDecomposition t)
    (h₁ : Q₁ ∈ t) (h₂ : Q₂ ∈ t) (hne : Q₁ ≠ Q₂) : ¬ I.IsPrime := by
  classical
  obtain ⟨hinf, _, _, hirr⟩ := Ideal.isMinimalPrimaryDecomposition_iff_ideal.mp ht; intro hp
  have hJI : ¬ (t.erase Q₁).inf id ≤ I := fun hle ↦ hirr h₁ (hle.trans (hinf ▸ Finset.inf_le h₁))
  have hQ₁I : ¬ Q₁ ≤ I := fun hle ↦ hirr h₂
    ((Finset.inf_le (Finset.mem_erase.mpr ⟨hne, h₁⟩)).trans (hle.trans (hinf ▸ Finset.inf_le h₂)))
  obtain ⟨x, hxJ, hxI⟩ := Set.not_subset.mp hJI; obtain ⟨y, hyQ₁, hyI⟩ := Set.not_subset.mp hQ₁I
  have hxy : x * y ∈ I := by
    rw [← hinf, ← Finset.insert_erase h₁, Finset.inf_insert]
    exact ⟨Q₁.mul_mem_left x hyQ₁, ((t.erase Q₁).inf id).mul_mem_right y hxJ⟩
  exact (hp.mem_or_mem hxy).elim hxI hyI
private lemma not_isPrime_of_decomp_pair {A : Type*} [CommRing A] {I Q₁ Q₂ : Ideal A}
    [DecidableEq (Ideal A)] (ht : I.IsMinimalPrimaryDecomposition {Q₁, Q₂}) (hne : Q₁ ≠ Q₂) :
    ¬ I.IsPrime :=
  not_isPrime_of_isMinimalPrimaryDecomposition ht (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hne
private lemma not_isPrime_of_decomp_triple {A : Type*} [CommRing A] {I Q₁ Q₂ Q₃ : Ideal A}
    [DecidableEq (Ideal A)] (ht : I.IsMinimalPrimaryDecomposition {Q₁, Q₂, Q₃}) (hne : Q₁ ≠ Q₂) :
    ¬ I.IsPrime :=
  not_isPrime_of_isMinimalPrimaryDecomposition ht (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hne
private lemma squarefreeMonomial_pair (R : Type*) [CommSemiring R] {ι : Type*} [DecidableEq ι]
    {a b : ι} (hab : a ≠ b) : squarefreeMonomial R ({a, b} : Finset ι) = X a * X b := by
  rw [squarefreeMonomial_insert R (by simp [hab]), squarefreeMonomial_singleton]
private lemma squarefreeMonomial_triple (R : Type*) [CommSemiring R] {ι : Type*} [DecidableEq ι]
    {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    squarefreeMonomial R ({a, b, c} : Finset ι) = X a * X b * X c := by
  rw [squarefreeMonomial_insert R (by simp [hab, hac]), squarefreeMonomial_pair R hbc, mul_assoc]
private lemma squarefreeMonomial_quad (R : Type*) [CommSemiring R] {ι : Type*} [DecidableEq ι]
    {a b c d : ι} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) : squarefreeMonomial R ({a, b, c, d} : Finset ι) = X a * X b * X c * X d := by
  rw [squarefreeMonomial_insert R (by simp [hab, hac, had]),
    squarefreeMonomial_triple R hbc hbd hcd]; simp only [mul_assoc]
private lemma squarefreeMonomial_quint (R : Type*) [CommSemiring R] {ι : Type*} [DecidableEq ι]
    {a b c d e : ι} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hbc : b ≠ c)
    (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    squarefreeMonomial R ({a, b, c, d, e} : Finset ι) = X a * X b * X c * X d * X e := by
  rw [squarefreeMonomial_insert R (by simp [hab, hac, had, hae]),
    squarefreeMonomial_quad R hbc hbd hbe hcd hce hde]; simp only [mul_assoc]
end PrivateHelpers

section Example34
/-- Five-point dataset over $\mathrm{Fin}(5)^5 \times \mathrm{Fin}(5)$ assigning
$(0, 1, 2, 1, 0) \mapsto 0$, $(0, 1, 2, 1, 1) \mapsto 0$, $(0, 1, 2, 1, 4) \mapsto 1$,
$(3, 0, 0, 0, 0) \mapsto 3$, and $(1, 1, 1, 1, 3) \mapsto 4$. -/
def example34Data : Set ((Fin 5 → Fin 5) × Fin 5) :=
  {(![0, 1, 2, 1, 0], 0), (![0, 1, 2, 1, 1], 0), (![0, 1, 2, 1, 4], 1),
   (![3, 0, 0, 0, 0], 3), (![1, 1, 1, 1, 3], 4)}
lemma example34Data_def : example34Data =
    {(![0, 1, 2, 1, 0], 0), (![0, 1, 2, 1, 1], 0), (![0, 1, 2, 1, 4], 1),
     (![3, 0, 0, 0, 0], 3), (![1, 1, 1, 1, 3], 4)} := rfl
@[simp, grind =] lemma mem_example34Data_iff {p : (Fin 5 → Fin 5) × Fin 5} :
    p ∈ example34Data ↔ p = (![0, 1, 2, 1, 0], 0) ∨ p = (![0, 1, 2, 1, 1], 0) ∨
      p = (![0, 1, 2, 1, 4], 1) ∨ p = (![3, 0, 0, 0, 0], 3) ∨ p = (![1, 1, 1, 1, 3], 4) := by
  simp [example34Data_def]
private lemma extDiffFinset_example34 :
    (extendedDiffSet (![0, 1, 2, 1, 0] : Fin 5 → Fin 5) ![0, 1, 2, 1, 4]).toFinite.toFinset =
      {Sum.inl 4} ∧
    (extendedDiffSet (![0, 1, 2, 1, 1] : Fin 5 → Fin 5) ![0, 1, 2, 1, 4]).toFinite.toFinset =
      {Sum.inl 4} ∧
    (extendedDiffSet (![0, 1, 2, 1, 0] : Fin 5 → Fin 5) ![1, 1, 1, 1, 3]).toFinite.toFinset =
      {Sum.inl 0, Sum.inr 2, Sum.inl 4} ∧
    (extendedDiffSet (![0, 1, 2, 1, 1] : Fin 5 → Fin 5) ![1, 1, 1, 1, 3]).toFinite.toFinset =
      {Sum.inl 0, Sum.inr 2, Sum.inl 4} ∧
    (extendedDiffSet (![0, 1, 2, 1, 1] : Fin 5 → Fin 5) ![3, 0, 0, 0, 0]).toFinite.toFinset =
      {Sum.inl 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4} ∧
    (extendedDiffSet (![0, 1, 2, 1, 4] : Fin 5 → Fin 5) ![3, 0, 0, 0, 0]).toFinite.toFinset =
      {Sum.inl 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4} ∧
    (extendedDiffSet (![0, 1, 2, 1, 0] : Fin 5 → Fin 5) ![3, 0, 0, 0, 0]).toFinite.toFinset =
      {Sum.inl 0, Sum.inr 1, Sum.inr 2, Sum.inr 3} ∧
    (extendedDiffSet (![3, 0, 0, 0, 0] : Fin 5 → Fin 5) ![1, 1, 1, 1, 3]).toFinite.toFinset =
      {Sum.inr 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4} ∧
    (extendedDiffSet (![0, 1, 2, 1, 4] : Fin 5 → Fin 5) ![1, 1, 1, 1, 3]).toFinite.toFinset =
      {Sum.inl 0, Sum.inr 2, Sum.inr 4} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext w; rcases w with k | k <;> fin_cases k <;> simp)
/-- Over a field $K$, `extendedDataIdeal K example34Data` is generated by the six pairwise
difference monomials $x_4$, $x_0 \overline{x_2} x_4$,
$x_0 \overline{x_1} \overline{x_2} \overline{x_3} \overline{x_4}$,
$x_0 \overline{x_1} \overline{x_2} \overline{x_3}$, $\overline{x_0} x_1 x_2 x_3 x_4$, and
$x_0 \overline{x_2} \overline{x_4}$. -/
theorem extendedDataIdeal_example34Data_eq_span (K : Type*) [Field K] :
    extendedDataIdeal K example34Data = Ideal.span
      {X (Sum.inl 4), X (Sum.inl 0) * X (Sum.inr 2) * X (Sum.inl 4),
       X (Sum.inl 0) * X (Sum.inr 1) * X (Sum.inr 2) * X (Sum.inr 3) * X (Sum.inr 4),
       X (Sum.inl 0) * X (Sum.inr 1) * X (Sum.inr 2) * X (Sum.inr 3),
       X (Sum.inr 0) * X (Sum.inl 1) * X (Sum.inl 2) * X (Sum.inl 3) * X (Sum.inl 4),
       X (Sum.inl 0) * X (Sum.inr 2) * X (Sum.inr 4)} := by
  obtain ⟨h13, h23, h15, h25, h24, h34, h14, h45, h35⟩ := extDiffFinset_example34
  have hm13 : extendedMonomial K (![0, 1, 2, 1, 0] : Fin 5 → Fin 5) ![0, 1, 2, 1, 4] =
      X (Sum.inl 4) := by rw [extendedMonomial_def, h13, squarefreeMonomial_singleton]
  have hm23 : extendedMonomial K (![0, 1, 2, 1, 1] : Fin 5 → Fin 5) ![0, 1, 2, 1, 4] =
      X (Sum.inl 4) := by rw [extendedMonomial_def, h23, squarefreeMonomial_singleton]
  have hm15 : extendedMonomial K (![0, 1, 2, 1, 0] : Fin 5 → Fin 5) ![1, 1, 1, 1, 3] =
      X (Sum.inl 0) * X (Sum.inr 2) * X (Sum.inl 4) := by
    rw [extendedMonomial_def, h15, squarefreeMonomial_triple K (by decide) (by decide) (by decide)]
  have hm25 : extendedMonomial K (![0, 1, 2, 1, 1] : Fin 5 → Fin 5) ![1, 1, 1, 1, 3] =
      X (Sum.inl 0) * X (Sum.inr 2) * X (Sum.inl 4) := by
    rw [extendedMonomial_def, h25, squarefreeMonomial_triple K (by decide) (by decide) (by decide)]
  have hm24 : extendedMonomial K (![0, 1, 2, 1, 1] : Fin 5 → Fin 5) ![3, 0, 0, 0, 0] =
      X (Sum.inl 0) * X (Sum.inr 1) * X (Sum.inr 2) * X (Sum.inr 3) * X (Sum.inr 4) := by
    rw [extendedMonomial_def, h24, squarefreeMonomial_quint K (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  have hm34 : extendedMonomial K (![0, 1, 2, 1, 4] : Fin 5 → Fin 5) ![3, 0, 0, 0, 0] =
      X (Sum.inl 0) * X (Sum.inr 1) * X (Sum.inr 2) * X (Sum.inr 3) * X (Sum.inr 4) := by
    rw [extendedMonomial_def, h34, squarefreeMonomial_quint K (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  have hm14 : extendedMonomial K (![0, 1, 2, 1, 0] : Fin 5 → Fin 5) ![3, 0, 0, 0, 0] =
      X (Sum.inl 0) * X (Sum.inr 1) * X (Sum.inr 2) * X (Sum.inr 3) := by
    rw [extendedMonomial_def, h14, squarefreeMonomial_quad K (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]
  have hm45 : extendedMonomial K (![3, 0, 0, 0, 0] : Fin 5 → Fin 5) ![1, 1, 1, 1, 3] =
      X (Sum.inr 0) * X (Sum.inl 1) * X (Sum.inl 2) * X (Sum.inl 3) * X (Sum.inl 4) := by
    rw [extendedMonomial_def, h45, squarefreeMonomial_quint K (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  have hm35 : extendedMonomial K (![0, 1, 2, 1, 4] : Fin 5 → Fin 5) ![1, 1, 1, 1, 3] =
      X (Sum.inl 0) * X (Sum.inr 2) * X (Sum.inr 4) := by
    rw [extendedMonomial_def, h35, squarefreeMonomial_triple K (by decide) (by decide) (by decide)]
  rw [extendedDataIdeal_def]; congr 1; ext m
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨p, hp, q, hq, hlt, rfl⟩
    rcases mem_example34Data_iff.mp hp with rfl | rfl | rfl | rfl | rfl <;>
      rcases mem_example34Data_iff.mp hq with rfl | rfl | rfl | rfl | rfl <;>
      try (exfalso; revert hlt; decide)
    exacts [.inl hm13, .inr (.inr (.inr (.inl hm14))), .inr (.inl hm15), .inl hm23,
      .inr (.inr (.inl hm24)), .inr (.inl hm25), .inr (.inr (.inl hm34)),
      .inr (.inr (.inr (.inr (.inr hm35)))), .inr (.inr (.inr (.inr (.inl hm45))))]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [⟨(![0, 1, 2, 1, 0], 0), by simp, (![0, 1, 2, 1, 4], 1), by simp, by decide, hm13.symm⟩,
      ⟨(![0, 1, 2, 1, 0], 0), by simp, (![1, 1, 1, 1, 3], 4), by simp, by decide, hm15.symm⟩,
      ⟨(![0, 1, 2, 1, 1], 0), by simp, (![3, 0, 0, 0, 0], 3), by simp, by decide, hm24.symm⟩,
      ⟨(![0, 1, 2, 1, 0], 0), by simp, (![3, 0, 0, 0, 0], 3), by simp, by decide, hm14.symm⟩,
      ⟨(![3, 0, 0, 0, 0], 3), by simp, (![1, 1, 1, 1, 3], 4), by simp, by decide, hm45.symm⟩,
      ⟨(![0, 1, 2, 1, 4], 1), by simp, (![1, 1, 1, 1, 3], 4), by simp, by decide, hm35.symm⟩]
private lemma hitting_ext_example34Data_iff {Y : Set (Fin 5 ⊕ Fin 5)} :
    (∀ p ∈ example34Data, ∀ q ∈ example34Data, p.2 < q.2 →
      ∃ w ∈ Y, w ∈ extendedDiffSet p.1 q.1) ↔
      ∃ S ∈ ({{Sum.inl 0, Sum.inl 4}, {Sum.inr 2, Sum.inl 4}, {Sum.inr 1, Sum.inr 4, Sum.inl 4},
        {Sum.inr 3, Sum.inr 4, Sum.inl 4}} : Set (Set (Fin 5 ⊕ Fin 5))), S ⊆ Y := by
  obtain ⟨h13, h23, h15, h25, h24, h34, h14, h45, h35⟩ := extDiffFinset_example34
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
    Set.insert_subset_iff, Set.singleton_subset_iff]
  refine ⟨fun h ↦ ?_, fun hsub p hp q hq hlt ↦ ?_⟩
  · have c13 := (exists_mem_extendedDiffSet_iff h13).mp
      (h (![0, 1, 2, 1, 0], 0) (by simp) (![0, 1, 2, 1, 4], 1) (by simp) (by decide))
    have c14 := (exists_mem_extendedDiffSet_iff h14).mp
      (h (![0, 1, 2, 1, 0], 0) (by simp) (![3, 0, 0, 0, 0], 3) (by simp) (by decide))
    have c35 := (exists_mem_extendedDiffSet_iff h35).mp
      (h (![0, 1, 2, 1, 4], 1) (by simp) (![1, 1, 1, 1, 3], 4) (by simp) (by decide))
    simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
      at c13 c14 c35; tauto
  · rcases mem_example34Data_iff.mp hp with rfl | rfl | rfl | rfl | rfl <;>
      rcases mem_example34Data_iff.mp hq with rfl | rfl | rfl | rfl | rfl <;>
      try (exfalso; revert hlt; decide)
    all_goals
      rw [exists_mem_extendedDiffSet_iff
        (by assumption : (extendedDiffSet _ _).toFinite.toFinset = _)]
      simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]; tauto
private lemma incomp_ext_example34 :
    (∀ A ∈ ({{Sum.inl 0, Sum.inl 4}, {Sum.inr 2, Sum.inl 4}, {Sum.inr 1, Sum.inr 4, Sum.inl 4},
      {Sum.inr 3, Sum.inr 4, Sum.inl 4}} : Set (Set (Fin 5 ⊕ Fin 5))),
      ∀ B ∈ ({{Sum.inl 0, Sum.inl 4}, {Sum.inr 2, Sum.inl 4}, {Sum.inr 1, Sum.inr 4, Sum.inl 4},
        {Sum.inr 3, Sum.inr 4, Sum.inl 4}} : Set (Set (Fin 5 ⊕ Fin 5))), A ⊆ B → A = B) ∧
    ({{Sum.inl 0, Sum.inl 4}, {Sum.inr 2, Sum.inl 4}, {Sum.inr 1, Sum.inr 4, Sum.inl 4},
      {Sum.inr 3, Sum.inr 4, Sum.inl 4}} : Set (Set (Fin 5 ⊕ Fin 5))).ncard = 4 :=
  incomp_quad_of_mem (xa := Sum.inl 0) (xb := Sum.inr 2) (xc := Sum.inr 1) (xd := Sum.inr 3)
    (by simp) (by simp) (by simp) (by simp)
/-- The extended min-sets of `example34Data` are $\{\mathrm{inl}\ 0, \mathrm{inl}\ 4\}$,
$\{\mathrm{inr}\ 2, \mathrm{inl}\ 4\}$, $\{\mathrm{inr}\ 1, \mathrm{inr}\ 4, \mathrm{inl}\ 4\}$,
and $\{\mathrm{inr}\ 3, \mathrm{inr}\ 4, \mathrm{inl}\ 4\}$. -/
theorem extMinSets_example34Data : extMinSets example34Data =
    {{Sum.inl 0, Sum.inl 4}, {Sum.inr 2, Sum.inl 4},
     {Sum.inr 1, Sum.inr 4, Sum.inl 4}, {Sum.inr 3, Sum.inr 4, Sum.inl 4}} := by
  ext W; rw [mem_extMinSets_iff]
  exact minimal_iff_mem_of_incomparable incomp_ext_example34.1
    (fun _ ↦ hitting_ext_example34Data_iff) W
/-- Dataset `example34Data` has $4$ extended min-sets. -/
theorem ncard_extMinSets_example34Data : (extMinSets example34Data).ncard = 4 := by
  rw [extMinSets_example34Data]; exact incomp_ext_example34.2
/-- Minimal primary decomposition of `extendedDataIdeal K example34Data` over a field $K$. -/
theorem isMinimalPrimaryDecomposition_extendedDataIdeal_example34Data (K : Type*) [Field K] :
    (extendedDataIdeal K example34Data).IsMinimalPrimaryDecomposition
      {coordVarIdeal K {Sum.inl 0, Sum.inl 4}, coordVarIdeal K {Sum.inr 2, Sum.inl 4},
       coordVarIdeal K {Sum.inr 1, Sum.inr 4, Sum.inl 4},
       coordVarIdeal K {Sum.inr 3, Sum.inr 4, Sum.inl 4}} := by
  classical
  simpa only [toFinset_image_quad (coordVarIdeal K) _ extMinSets_example34Data] using
    isMinimalPrimaryDecomposition_extendedDataIdeal K example34Data
/-- Over a field $K$, `extendedDataIdeal K example34Data` equals the intersection of its four
coordinate prime components. -/
theorem extendedDataIdeal_example34Data (K : Type*) [Field K] :
    extendedDataIdeal K example34Data =
      coordVarIdeal K {Sum.inl 0, Sum.inl 4} ⊓ coordVarIdeal K {Sum.inr 2, Sum.inl 4} ⊓
      coordVarIdeal K {Sum.inr 1, Sum.inr 4, Sum.inl 4} ⊓
      coordVarIdeal K {Sum.inr 3, Sum.inr 4, Sum.inl 4} := by
  classical
  simpa only [Finset.inf_insert, Finset.inf_singleton, id_eq, inf_assoc] using
    (isMinimalPrimaryDecomposition_extendedDataIdeal_example34Data K).inf_eq.symm
private lemma incomp_unsigned_example34 :
    (∀ A ∈ ({{0, 4}, {2, 4}, {1, 4}, {3, 4}} : Set (Set (Fin 5))),
      ∀ B ∈ ({{0, 4}, {2, 4}, {1, 4}, {3, 4}} : Set (Set (Fin 5))), A ⊆ B → A = B) ∧
    ({{0, 4}, {2, 4}, {1, 4}, {3, 4}} : Set (Set (Fin 5))).ncard = 4 :=
  incomp_quad_of_mem (xa := 0) (xb := 2) (xc := 1) (xd := 3)
    (by simp) (by simp) (by simp) (by simp)
/-- The unsigned min-sets of `example34Data` are $\{0, 4\}$, $\{2, 4\}$, $\{1, 4\}$, and
$\{3, 4\}$. -/
theorem unsignedMinSets_example34Data :
    unsignedMinSets example34Data = {{0, 4}, {2, 4}, {1, 4}, {3, 4}} := by
  have hd0 : dropSigns ({Sum.inl 0, Sum.inl 4} : Set (Fin 5 ⊕ Fin 5)) = {0, 4} := by ext k; simp
  have hd2 : dropSigns ({Sum.inr 2, Sum.inl 4} : Set (Fin 5 ⊕ Fin 5)) = {2, 4} := by
    ext k; simp; tauto
  have hd1 : dropSigns ({Sum.inr 1, Sum.inr 4, Sum.inl 4} : Set (Fin 5 ⊕ Fin 5)) = {1, 4} := by
    ext k; simp; tauto
  have hd3 : dropSigns ({Sum.inr 3, Sum.inr 4, Sum.inl 4} : Set (Fin 5 ⊕ Fin 5)) = {3, 4} := by
    ext k; simp; tauto
  rw [unsignedMinSets_eq_minimal_dropSigns_extMinSets example34Data]
  exact minimal_dropSigns_eq_of_incomparable
    (by simp [extMinSets_example34Data, hd0, hd2, hd1, hd3]) incomp_unsigned_example34.1
/-- Dataset `example34Data` has $4$ unsigned min-sets. -/
theorem ncard_unsignedMinSets_example34Data : (unsignedMinSets example34Data).ncard = 4 := by
  rw [unsignedMinSets_example34Data]; exact incomp_unsigned_example34.2
/-- Minimal primary decomposition of `unsignedDataIdeal K example34Data` over a field $K$. -/
theorem isMinimalPrimaryDecomposition_unsignedDataIdeal_example34Data (K : Type*) [Field K] :
    (unsignedDataIdeal K example34Data).IsMinimalPrimaryDecomposition
      {coordVarIdeal K {0, 4}, coordVarIdeal K {2, 4},
       coordVarIdeal K {1, 4}, coordVarIdeal K {3, 4}} := by
  classical
  simpa only [toFinset_image_quad (coordVarIdeal K) _ unsignedMinSets_example34Data] using
    isMinimalPrimaryDecomposition_unsignedDataIdeal K example34Data
/-- Over a field $K$, `unsignedDataIdeal K example34Data` equals the intersection of its four
coordinate prime components. -/
theorem unsignedDataIdeal_example34Data (K : Type*) [Field K] :
    unsignedDataIdeal K example34Data =
      coordVarIdeal K {0, 4} ⊓ coordVarIdeal K {2, 4} ⊓
      coordVarIdeal K {1, 4} ⊓ coordVarIdeal K {3, 4} := by
  classical
  simpa only [Finset.inf_insert, Finset.inf_singleton, id_eq, inf_assoc] using
    (isMinimalPrimaryDecomposition_unsignedDataIdeal_example34Data K).inf_eq.symm
/-- The signed min-sets of `example34Data` are $\{\mathrm{inl}\ 0, \mathrm{inl}\ 4\}$ and
$\{\mathrm{inr}\ 2, \mathrm{inl}\ 4\}$. -/
theorem signedMinSets_example34Data :
    signedMinSets example34Data = {{Sum.inl 0, Sum.inl 4}, {Sum.inr 2, Sum.inl 4}} := by
  rw [signedMinSets_eq_sep_extMinSets example34Data, extMinSets_example34Data]
  have hcf0 := isSignConflictFree_inl_pair (0 : Fin 5) 4
  have hcf2 := isSignConflictFree_inr_inl_of_ne (j := (2 : Fin 5)) (k := 4) (by decide)
  have hncf1 : ¬ IsSignConflictFree ({Sum.inr 1, Sum.inr 4, Sum.inl 4} : Set (Fin 5 ⊕ Fin 5)) :=
    not_isSignConflictFree_of_mem (k := 4) (by simp) (by simp)
  have hncf3 : ¬ IsSignConflictFree ({Sum.inr 3, Sum.inr 4, Sum.inl 4} : Set (Fin 5 ⊕ Fin 5)) :=
    not_isSignConflictFree_of_mem (k := 4) (by simp) (by simp)
  ext W; change (W ∈ _ ∧ IsSignConflictFree W) ↔ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hW, hcf⟩ ↦ by
      rcases hW with rfl | rfl | rfl | rfl
      exacts [.inl rfl, .inr rfl, absurd hcf hncf1, absurd hcf hncf3],
    fun hW ↦ by rcases hW with rfl | rfl; exacts [⟨.inl rfl, hcf0⟩, ⟨.inr (.inl rfl), hcf2⟩]⟩
/-- Dataset `example34Data` has $2$ signed min-sets. -/
theorem ncard_signedMinSets_example34Data : (signedMinSets example34Data).ncard = 2 := by
  rw [signedMinSets_example34Data]
  exact Set.ncard_pair (set_ne_of_mem_notMem (x := Sum.inl 0) (by simp) (by simp))
/-- Minimal primary decomposition of `signedDataIdeal K example34Data` over a field $K$ with
$(2 : K) \neq 0$. -/
theorem isMinimalPrimaryDecomposition_signedDataIdeal_example34Data (K : Type*) [Field K]
    (h2 : (2 : K) ≠ 0) :
    (signedDataIdeal K example34Data).IsMinimalPrimaryDecomposition
      {signedCoordIdeal K {Sum.inl 0, Sum.inl 4}, signedCoordIdeal K {Sum.inr 2, Sum.inl 4}} := by
  classical
  simpa only [toFinset_image_pair (signedCoordIdeal K) _ signedMinSets_example34Data] using
    isMinimalPrimaryDecomposition_signedDataIdeal_field K h2 example34Data
/-- Over a field $K$ with $(2 : K) \neq 0$, `signedDataIdeal K example34Data` equals the
intersection of its two shifted linear prime ideals. -/
theorem signedDataIdeal_example34Data (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    signedDataIdeal K example34Data =
      signedCoordIdeal K {Sum.inl 0, Sum.inl 4} ⊓ signedCoordIdeal K {Sum.inr 2, Sum.inl 4} := by
  classical
  simpa only [Finset.inf_insert, Finset.inf_singleton, id_eq] using
    (isMinimalPrimaryDecomposition_signedDataIdeal_example34Data K h2).inf_eq.symm
end Example34

section Example35
/-- Four-point binary dataset over $\mathrm{Fin}(2)^3 \times \mathrm{Fin}(2)$ assigning
$(0, 0, 0) \mapsto 0$, $(1, 0, 1) \mapsto 0$, $(1, 1, 0) \mapsto 1$, and $(0, 1, 1) \mapsto 1$. -/
def example35Data : Set ((Fin 3 → Fin 2) × Fin 2) :=
  {(![0, 0, 0], 0), (![1, 0, 1], 0), (![1, 1, 0], 1), (![0, 1, 1], 1)}
lemma example35Data_def :
    example35Data = {(![0, 0, 0], 0), (![1, 0, 1], 0), (![1, 1, 0], 1), (![0, 1, 1], 1)} := rfl
@[simp, grind =] lemma mem_example35Data_iff {p : (Fin 3 → Fin 2) × Fin 2} :
    p ∈ example35Data ↔ p = (![0, 0, 0], 0) ∨ p = (![1, 0, 1], 0) ∨
      p = (![1, 1, 0], 1) ∨ p = (![0, 1, 1], 1) := by simp [example35Data_def]
private lemma extDiffFinset_example35 :
    (extendedDiffSet (![0, 0, 0] : Fin 3 → Fin 2) ![1, 1, 0]).toFinite.toFinset =
      {Sum.inl 0, Sum.inl 1} ∧
    (extendedDiffSet (![0, 0, 0] : Fin 3 → Fin 2) ![0, 1, 1]).toFinite.toFinset =
      {Sum.inl 1, Sum.inl 2} ∧
    (extendedDiffSet (![1, 0, 1] : Fin 3 → Fin 2) ![1, 1, 0]).toFinite.toFinset =
      {Sum.inl 1, Sum.inr 2} ∧
    (extendedDiffSet (![1, 0, 1] : Fin 3 → Fin 2) ![0, 1, 1]).toFinite.toFinset =
      {Sum.inr 0, Sum.inl 1} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext w; rcases w with k | k <;> fin_cases k <;> simp)
private lemma hitting_ext_example35Data_iff {Y : Set (Fin 3 ⊕ Fin 3)} :
    (∀ p ∈ example35Data, ∀ q ∈ example35Data, p.2 < q.2 →
      ∃ w ∈ Y, w ∈ extendedDiffSet p.1 q.1) ↔
      ∃ S ∈ ({{Sum.inl 1},
        {Sum.inl 0, Sum.inr 0, Sum.inl 2, Sum.inr 2}} : Set (Set (Fin 3 ⊕ Fin 3))), S ⊆ Y := by
  obtain ⟨h13, h14, h23, h24⟩ := extDiffFinset_example35
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
    Set.insert_subset_iff, Set.singleton_subset_iff]
  refine ⟨fun h ↦ ?_, fun hsub p hp q hq hlt ↦ ?_⟩
  · have c13 := (exists_mem_extendedDiffSet_iff h13).mp
      (h (![0, 0, 0], 0) (by simp) (![1, 1, 0], 1) (by simp) (by decide))
    have c14 := (exists_mem_extendedDiffSet_iff h14).mp
      (h (![0, 0, 0], 0) (by simp) (![0, 1, 1], 1) (by simp) (by decide))
    have c23 := (exists_mem_extendedDiffSet_iff h23).mp
      (h (![1, 0, 1], 0) (by simp) (![1, 1, 0], 1) (by simp) (by decide))
    have c24 := (exists_mem_extendedDiffSet_iff h24).mp
      (h (![1, 0, 1], 0) (by simp) (![0, 1, 1], 1) (by simp) (by decide))
    simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
      at c13 c14 c23 c24; tauto
  · rcases mem_example35Data_iff.mp hp with rfl | rfl | rfl | rfl <;>
      rcases mem_example35Data_iff.mp hq with rfl | rfl | rfl | rfl <;>
      try (exfalso; revert hlt; decide)
    all_goals
      rw [exists_mem_extendedDiffSet_iff
        (by assumption : (extendedDiffSet _ _).toFinite.toFinset = _)]
      simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]; tauto
/-- The extended min-sets of `example35Data` are $\{\mathrm{inl}\ 1\}$ and
$\{\mathrm{inl}\ 0, \mathrm{inr}\ 0, \mathrm{inl}\ 2, \mathrm{inr}\ 2\}$. -/
theorem extMinSets_example35Data : extMinSets example35Data =
    {{Sum.inl 1}, {Sum.inl 0, Sum.inr 0, Sum.inl 2, Sum.inr 2}} := by
  ext W; rw [mem_extMinSets_iff]
  exact minimal_iff_mem_of_incomparable
    (incomp_pair (not_subset_of_mem_notMem (x := Sum.inl 1) (by simp) (by simp))
      (not_subset_of_mem_notMem (x := Sum.inl 0) (by simp) (by simp)))
    (fun _ ↦ hitting_ext_example35Data_iff) W
/-- Minimal primary decomposition of `extendedDataIdeal K example35Data` over a field $K$. -/
theorem isMinimalPrimaryDecomposition_extendedDataIdeal_example35Data (K : Type*) [Field K] :
    (extendedDataIdeal K example35Data).IsMinimalPrimaryDecomposition
      {coordVarIdeal K {Sum.inl 1},
       coordVarIdeal K {Sum.inl 0, Sum.inr 0, Sum.inl 2, Sum.inr 2}} := by
  classical
  simpa only [toFinset_image_pair (coordVarIdeal K) _ extMinSets_example35Data] using
    isMinimalPrimaryDecomposition_extendedDataIdeal K example35Data
/-- Over a field $K$, `extendedDataIdeal K example35Data` equals the intersection of
$\langle x_1 \rangle$ and $\langle x_0, \overline{x_0}, x_2, \overline{x_2} \rangle$. -/
theorem extendedDataIdeal_example35Data (K : Type*) [Field K] :
    extendedDataIdeal K example35Data = coordVarIdeal K {Sum.inl 1} ⊓
      coordVarIdeal K {Sum.inl 0, Sum.inr 0, Sum.inl 2, Sum.inr 2} := by
  classical
  simpa only [Finset.inf_insert, Finset.inf_singleton, id_eq] using
    (isMinimalPrimaryDecomposition_extendedDataIdeal_example35Data K).inf_eq.symm
/-- Over a field $K$, `extendedDataIdeal K example35Data` is not prime. -/
theorem not_isPrime_extendedDataIdeal_example35Data (K : Type*) [Field K] :
    ¬ (extendedDataIdeal K example35Data).IsPrime := by
  classical
  exact not_isPrime_of_decomp_pair (isMinimalPrimaryDecomposition_extendedDataIdeal_example35Data K)
    fun h ↦ set_ne_of_mem_notMem (x := Sum.inl 1) (by simp) (by simp)
      (coordVarIdeal_injective K h)
/-- The unsigned min-sets of `example35Data` are $\{1\}$ and $\{0, 2\}$. -/
theorem unsignedMinSets_example35Data : unsignedMinSets example35Data = {{1}, {0, 2}} := by
  have hd1 : dropSigns ({Sum.inl 1} : Set (Fin 3 ⊕ Fin 3)) = {1} := by ext k; simp
  have hd02 : dropSigns ({Sum.inl 0, Sum.inr 0, Sum.inl 2, Sum.inr 2} : Set (Fin 3 ⊕ Fin 3)) =
      {0, 2} := by ext k; simp
  rw [unsignedMinSets_eq_minimal_dropSigns_extMinSets example35Data]
  exact minimal_dropSigns_eq_of_incomparable (by simp [extMinSets_example35Data, hd1, hd02])
    (incomp_pair (not_subset_of_mem_notMem (x := (1 : Fin 3)) (by simp) (by decide))
      (not_subset_of_mem_notMem (x := (0 : Fin 3)) (by simp) (by decide)))
/-- Dataset `example35Data` has $2$ unsigned min-sets. -/
theorem ncard_unsignedMinSets_example35Data : (unsignedMinSets example35Data).ncard = 2 := by
  rw [unsignedMinSets_example35Data]
  exact Set.ncard_pair (set_ne_of_mem_notMem (x := (1 : Fin 3)) (by simp) (by decide))
/-- Minimal primary decomposition of `unsignedDataIdeal K example35Data` over a field $K$. -/
theorem isMinimalPrimaryDecomposition_unsignedDataIdeal_example35Data (K : Type*) [Field K] :
    (unsignedDataIdeal K example35Data).IsMinimalPrimaryDecomposition
      {coordVarIdeal K {1}, coordVarIdeal K {0, 2}} := by
  classical
  simpa only [toFinset_image_pair (coordVarIdeal K) _ unsignedMinSets_example35Data] using
    isMinimalPrimaryDecomposition_unsignedDataIdeal K example35Data
/-- Over a field $K$, `unsignedDataIdeal K example35Data` equals
$\langle x_1 \rangle \cap \langle x_0, x_2 \rangle$. -/
theorem unsignedDataIdeal_example35Data (K : Type*) [Field K] :
    unsignedDataIdeal K example35Data = coordVarIdeal K {1} ⊓ coordVarIdeal K {0, 2} := by
  classical
  simpa only [Finset.inf_insert, Finset.inf_singleton, id_eq] using
    (isMinimalPrimaryDecomposition_unsignedDataIdeal_example35Data K).inf_eq.symm
/-- Over a field $K$, `unsignedDataIdeal K example35Data` is not prime. -/
theorem not_isPrime_unsignedDataIdeal_example35Data (K : Type*) [Field K] :
    ¬ (unsignedDataIdeal K example35Data).IsPrime := by
  classical
  exact not_isPrime_of_decomp_pair (isMinimalPrimaryDecomposition_unsignedDataIdeal_example35Data K)
    fun h ↦ set_ne_of_mem_notMem (x := (1 : Fin 3)) (by simp) (by decide)
      (coordVarIdeal_injective K h)
/-- Dataset `example35Data` has the unique signed min-set $\{\mathrm{inl}\ 1\}$. -/
theorem signedMinSets_example35Data : signedMinSets example35Data = {{Sum.inl 1}} := by
  rw [signedMinSets_eq_sep_extMinSets example35Data, extMinSets_example35Data]
  have hcf1 := isSignConflictFree_singleton_inl (1 : Fin 3)
  have hncf02 : ¬ IsSignConflictFree
      ({Sum.inl 0, Sum.inr 0, Sum.inl 2, Sum.inr 2} : Set (Fin 3 ⊕ Fin 3)) :=
    not_isSignConflictFree_of_mem (k := 0) (by simp) (by simp)
  ext W; change (W ∈ _ ∧ IsSignConflictFree W) ↔ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hW, hcf⟩ ↦ by rcases hW with rfl | rfl; exacts [rfl, absurd hcf hncf02],
    fun hW ↦ by subst hW; exact ⟨.inl rfl, hcf1⟩⟩
/-- Dataset `example35Data` has $1$ signed min-set. -/
theorem ncard_signedMinSets_example35Data : (signedMinSets example35Data).ncard = 1 := by
  rw [signedMinSets_example35Data, Set.ncard_singleton]
/-- Dataset `example35Data` has strictly fewer signed min-sets ($1$) than unsigned min-sets
($2$). -/
theorem ncard_signedMinSets_lt_ncard_unsignedMinSets_example35Data :
    (signedMinSets example35Data).ncard < (unsignedMinSets example35Data).ncard := by
  rw [ncard_signedMinSets_example35Data, ncard_unsignedMinSets_example35Data]; decide
/-- Minimal primary decomposition of `signedDataIdeal K example35Data` over a field $K$ with
$(2 : K) \neq 0$. -/
theorem isMinimalPrimaryDecomposition_signedDataIdeal_example35Data (K : Type*) [Field K]
    (h2 : (2 : K) ≠ 0) : (signedDataIdeal K example35Data).IsMinimalPrimaryDecomposition
      {signedCoordIdeal K {Sum.inl 1}} := by
  classical
  simpa only [toFinset_image_singleton (signedCoordIdeal K) _ signedMinSets_example35Data] using
    isMinimalPrimaryDecomposition_signedDataIdeal_field K h2 example35Data
/-- Over a field $K$ with $(2 : K) \neq 0$, `signedDataIdeal K example35Data` equals the single
shifted linear prime ideal $\langle x_1 - 1 \rangle$. -/
theorem signedDataIdeal_example35Data (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    signedDataIdeal K example35Data = signedCoordIdeal K {Sum.inl 1} := by
  classical
  simpa only [Finset.inf_singleton, id_eq] using
    (isMinimalPrimaryDecomposition_signedDataIdeal_example35Data K h2).inf_eq.symm
/-- Over a field $K$ with $(2 : K) \neq 0$, `signedDataIdeal K example35Data` is prime. -/
theorem isPrime_signedDataIdeal_example35Data (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    (signedDataIdeal K example35Data).IsPrime := by
  rw [signedDataIdeal_example35Data K h2]
  exact isPrime_signedCoordIdeal K (isSignConflictFree_singleton_inl 1)
end Example35

section Example36
/-- Four-point ternary dataset over $\mathrm{Fin}(3)^3 \times \mathrm{Fin}(3)$ assigning
$(1, 0, 1) \mapsto 0$, $(0, 0, 0) \mapsto 0$, $(0, 2, 0) \mapsto 1$, and $(2, 1, 1) \mapsto 2$. -/
def example36Data : Set ((Fin 3 → Fin 3) × Fin 3) :=
  {(![1, 0, 1], 0), (![0, 0, 0], 0), (![0, 2, 0], 1), (![2, 1, 1], 2)}
lemma example36Data_def :
    example36Data = {(![1, 0, 1], 0), (![0, 0, 0], 0), (![0, 2, 0], 1), (![2, 1, 1], 2)} := rfl
@[simp, grind =] lemma mem_example36Data_iff {p : (Fin 3 → Fin 3) × Fin 3} :
    p ∈ example36Data ↔ p = (![1, 0, 1], 0) ∨ p = (![0, 0, 0], 0) ∨
      p = (![0, 2, 0], 1) ∨ p = (![2, 1, 1], 2) := by simp [example36Data_def]
private lemma extDiffFinset_example36 :
    (extendedDiffSet (![1, 0, 1] : Fin 3 → Fin 3) ![0, 2, 0]).toFinite.toFinset =
      {Sum.inr 0, Sum.inl 1, Sum.inr 2} ∧
    (extendedDiffSet (![0, 0, 0] : Fin 3 → Fin 3) ![0, 2, 0]).toFinite.toFinset =
      {Sum.inl 1} ∧
    (extendedDiffSet (![1, 0, 1] : Fin 3 → Fin 3) ![2, 1, 1]).toFinite.toFinset =
      {Sum.inl 0, Sum.inl 1} ∧
    (extendedDiffSet (![0, 0, 0] : Fin 3 → Fin 3) ![2, 1, 1]).toFinite.toFinset =
      {Sum.inl 0, Sum.inl 1, Sum.inl 2} ∧
    (extendedDiffSet (![0, 2, 0] : Fin 3 → Fin 3) ![2, 1, 1]).toFinite.toFinset =
      {Sum.inl 0, Sum.inr 1, Sum.inl 2} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (ext w; rcases w with k | k <;> fin_cases k <;> simp)
private lemma hitting_ext_example36Data_iff {Y : Set (Fin 3 ⊕ Fin 3)} :
    (∀ p ∈ example36Data, ∀ q ∈ example36Data, p.2 < q.2 →
      ∃ w ∈ Y, w ∈ extendedDiffSet p.1 q.1) ↔
      ∃ S ∈ ({{Sum.inl 1, Sum.inr 1}, {Sum.inl 0, Sum.inl 1},
        {Sum.inl 1, Sum.inl 2}} : Set (Set (Fin 3 ⊕ Fin 3))), S ⊆ Y := by
  obtain ⟨h13, h23, h14, h24, h34⟩ := extDiffFinset_example36
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
    Set.insert_subset_iff, Set.singleton_subset_iff]
  refine ⟨fun h ↦ ?_, fun hsub p hp q hq hlt ↦ ?_⟩
  · have c23 := (exists_mem_extendedDiffSet_iff h23).mp
      (h (![0, 0, 0], 0) (by simp) (![0, 2, 0], 1) (by simp) (by decide))
    have c34 := (exists_mem_extendedDiffSet_iff h34).mp
      (h (![0, 2, 0], 1) (by simp) (![2, 1, 1], 2) (by simp) (by decide))
    simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
      at c23 c34; tauto
  · rcases mem_example36Data_iff.mp hp with rfl | rfl | rfl | rfl <;>
      rcases mem_example36Data_iff.mp hq with rfl | rfl | rfl | rfl <;>
      try (exfalso; revert hlt; decide)
    all_goals
      rw [exists_mem_extendedDiffSet_iff
        (by assumption : (extendedDiffSet _ _).toFinite.toFinset = _)]
      simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]; tauto
/-- The extended min-sets of `example36Data` are $\{\mathrm{inl}\ 1, \mathrm{inr}\ 1\}$,
$\{\mathrm{inl}\ 0, \mathrm{inl}\ 1\}$, and $\{\mathrm{inl}\ 1, \mathrm{inl}\ 2\}$. -/
theorem extMinSets_example36Data : extMinSets example36Data =
    {{Sum.inl 1, Sum.inr 1}, {Sum.inl 0, Sum.inl 1}, {Sum.inl 1, Sum.inl 2}} := by
  ext W; rw [mem_extMinSets_iff]
  exact minimal_iff_mem_of_incomparable
    (incomp_triple
      (not_subset_of_mem_notMem (x := Sum.inr 1) (by simp) (by simp))
      (not_subset_of_mem_notMem (x := Sum.inr 1) (by simp) (by simp))
      (not_subset_of_mem_notMem (x := Sum.inl 0) (by simp) (by simp))
      (not_subset_of_mem_notMem (x := Sum.inl 0) (by simp) (by simp))
      (not_subset_of_mem_notMem (x := Sum.inl 2) (by simp) (by simp))
      (not_subset_of_mem_notMem (x := Sum.inl 2) (by simp) (by simp)))
    (fun _ ↦ hitting_ext_example36Data_iff) W
/-- Minimal primary decomposition of `extendedDataIdeal K example36Data` over a field $K$. -/
theorem isMinimalPrimaryDecomposition_extendedDataIdeal_example36Data (K : Type*) [Field K] :
    (extendedDataIdeal K example36Data).IsMinimalPrimaryDecomposition
      {coordVarIdeal K {Sum.inl 1, Sum.inr 1}, coordVarIdeal K {Sum.inl 0, Sum.inl 1},
       coordVarIdeal K {Sum.inl 1, Sum.inl 2}} := by
  classical
  simpa only [toFinset_image_triple (coordVarIdeal K) _ extMinSets_example36Data] using
    isMinimalPrimaryDecomposition_extendedDataIdeal K example36Data
/-- Over a field $K$, `extendedDataIdeal K example36Data` equals the intersection of its three
coordinate prime components. -/
theorem extendedDataIdeal_example36Data (K : Type*) [Field K] :
    extendedDataIdeal K example36Data =
      coordVarIdeal K {Sum.inl 1, Sum.inr 1} ⊓ coordVarIdeal K {Sum.inl 0, Sum.inl 1} ⊓
      coordVarIdeal K {Sum.inl 1, Sum.inl 2} := by
  classical
  simpa only [Finset.inf_insert, Finset.inf_singleton, id_eq, inf_assoc] using
    (isMinimalPrimaryDecomposition_extendedDataIdeal_example36Data K).inf_eq.symm
/-- Over a field $K$, `extendedDataIdeal K example36Data` is not prime. -/
theorem not_isPrime_extendedDataIdeal_example36Data (K : Type*) [Field K] :
    ¬ (extendedDataIdeal K example36Data).IsPrime := by
  classical
  exact not_isPrime_of_decomp_triple
    (isMinimalPrimaryDecomposition_extendedDataIdeal_example36Data K)
    fun h ↦ set_ne_of_mem_notMem (x := Sum.inr 1) (by simp) (by simp)
      (coordVarIdeal_injective K h)
/-- Dataset `example36Data` has the unique unsigned min-set $\{1\}$. -/
theorem unsignedMinSets_example36Data : unsignedMinSets example36Data = {{1}} := by
  have hd0 : dropSigns ({Sum.inl 1, Sum.inr 1} : Set (Fin 3 ⊕ Fin 3)) = {1} := by ext k; simp
  have hd1 : dropSigns ({Sum.inl 0, Sum.inl 1} : Set (Fin 3 ⊕ Fin 3)) = {0, 1} := by ext k; simp
  have hd2 : dropSigns ({Sum.inl 1, Sum.inl 2} : Set (Fin 3 ⊕ Fin 3)) = {1, 2} := by ext k; simp
  rw [unsignedMinSets_eq_minimal_dropSigns_extMinSets example36Data]
  ext U; rw [Set.mem_ofPred_eq, minimal_iff, Set.mem_singleton_iff]
  simp only [extMinSets_example36Data, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨⟨W, hW, hWU⟩, hmin⟩ ↦ ?_, fun hU ↦ ?_⟩
  · subst hWU; refine hmin ⟨{Sum.inl 1, Sum.inr 1}, .inl rfl, hd0⟩ ?_
    rcases hW with rfl | rfl | rfl <;> simp [hd0, hd1, hd2]
  · subst hU; refine ⟨⟨{Sum.inl 1, Sum.inr 1}, .inl rfl, hd0⟩, ?_⟩
    rintro V ⟨W, rfl | rfl | rfl, rfl⟩ hsub
    exacts [hd0.symm,
      absurd (hsub (by rw [hd1]; simp : (0 : Fin 3) ∈ dropSigns {Sum.inl 0, Sum.inl 1}))
        (by decide),
      absurd (hsub (by rw [hd2]; simp : (2 : Fin 3) ∈ dropSigns {Sum.inl 1, Sum.inl 2}))
        (by decide)]
/-- Dataset `example36Data` has $1$ unsigned min-set. -/
theorem ncard_unsignedMinSets_example36Data : (unsignedMinSets example36Data).ncard = 1 := by
  rw [unsignedMinSets_example36Data, Set.ncard_singleton]
/-- Minimal primary decomposition of `unsignedDataIdeal K example36Data` over a field $K$. -/
theorem isMinimalPrimaryDecomposition_unsignedDataIdeal_example36Data (K : Type*) [Field K] :
    (unsignedDataIdeal K example36Data).IsMinimalPrimaryDecomposition {coordVarIdeal K {1}} := by
  classical
  simpa only [toFinset_image_singleton (coordVarIdeal K) _ unsignedMinSets_example36Data] using
    isMinimalPrimaryDecomposition_unsignedDataIdeal K example36Data
/-- Over a field $K$, `unsignedDataIdeal K example36Data` equals the coordinate prime ideal
$\langle x_1 \rangle$. -/
theorem unsignedDataIdeal_example36Data (K : Type*) [Field K] :
    unsignedDataIdeal K example36Data = coordVarIdeal K {1} := by
  classical
  simpa only [Finset.inf_singleton, id_eq] using
    (isMinimalPrimaryDecomposition_unsignedDataIdeal_example36Data K).inf_eq.symm
/-- Over a field $K$, `unsignedDataIdeal K example36Data` is prime. -/
theorem isPrime_unsignedDataIdeal_example36Data (K : Type*) [Field K] :
    (unsignedDataIdeal K example36Data).IsPrime := by
  rw [unsignedDataIdeal_example36Data K]; exact isPrime_coordVarIdeal K {1}
/-- The signed min-sets of `example36Data` are $\{\mathrm{inl}\ 0, \mathrm{inl}\ 1\}$ and
$\{\mathrm{inl}\ 1, \mathrm{inl}\ 2\}$. -/
theorem signedMinSets_example36Data :
    signedMinSets example36Data = {{Sum.inl 0, Sum.inl 1}, {Sum.inl 1, Sum.inl 2}} := by
  rw [signedMinSets_eq_sep_extMinSets example36Data, extMinSets_example36Data]
  have hncf1 : ¬ IsSignConflictFree ({Sum.inl 1, Sum.inr 1} : Set (Fin 3 ⊕ Fin 3)) :=
    not_isSignConflictFree_of_mem (k := 1) (by simp) (by simp)
  have hcf01 := isSignConflictFree_inl_pair (0 : Fin 3) 1
  have hcf12 := isSignConflictFree_inl_pair (1 : Fin 3) 2
  ext W; change (W ∈ _ ∧ IsSignConflictFree W) ↔ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hW, hcf⟩ ↦ by
      rcases hW with rfl | rfl | rfl; exacts [absurd hcf hncf1, .inl rfl, .inr rfl],
    fun hW ↦ by
      rcases hW with rfl | rfl; exacts [⟨.inr (.inl rfl), hcf01⟩, ⟨.inr (.inr rfl), hcf12⟩]⟩
/-- Dataset `example36Data` has $2$ signed min-sets. -/
theorem ncard_signedMinSets_example36Data : (signedMinSets example36Data).ncard = 2 := by
  rw [signedMinSets_example36Data]
  exact Set.ncard_pair (set_ne_of_mem_notMem (x := Sum.inl 0) (by simp) (by simp))
/-- Dataset `example36Data` has strictly fewer unsigned min-sets ($1$) than signed min-sets
($2$). -/
theorem ncard_unsignedMinSets_lt_ncard_signedMinSets_example36Data :
    (unsignedMinSets example36Data).ncard < (signedMinSets example36Data).ncard := by
  rw [ncard_unsignedMinSets_example36Data, ncard_signedMinSets_example36Data]; decide
/-- Minimal primary decomposition of `signedDataIdeal K example36Data` over a field $K$ with
$(2 : K) \neq 0$. -/
theorem isMinimalPrimaryDecomposition_signedDataIdeal_example36Data (K : Type*) [Field K]
    (h2 : (2 : K) ≠ 0) :
    (signedDataIdeal K example36Data).IsMinimalPrimaryDecomposition
      {signedCoordIdeal K {Sum.inl 0, Sum.inl 1}, signedCoordIdeal K {Sum.inl 1, Sum.inl 2}} := by
  classical
  simpa only [toFinset_image_pair (signedCoordIdeal K) _ signedMinSets_example36Data] using
    isMinimalPrimaryDecomposition_signedDataIdeal_field K h2 example36Data
/-- Over a field $K$ with $(2 : K) \neq 0$, `signedDataIdeal K example36Data` equals
$\langle x_0 - 1, x_1 - 1 \rangle \cap \langle x_1 - 1, x_2 - 1 \rangle$. -/
theorem signedDataIdeal_example36Data (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    signedDataIdeal K example36Data =
      signedCoordIdeal K {Sum.inl 0, Sum.inl 1} ⊓ signedCoordIdeal K {Sum.inl 1, Sum.inl 2} := by
  classical
  simpa only [Finset.inf_insert, Finset.inf_singleton, id_eq] using
    (isMinimalPrimaryDecomposition_signedDataIdeal_example36Data K h2).inf_eq.symm
/-- Over a field $K$ with $(2 : K) \neq 0$, `signedDataIdeal K example36Data` is not prime. -/
theorem not_isPrime_signedDataIdeal_example36Data (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    ¬ (signedDataIdeal K example36Data).IsPrime := by
  classical
  exact not_isPrime_of_decomp_pair
    (isMinimalPrimaryDecomposition_signedDataIdeal_example36Data K h2)
    fun h ↦ set_ne_of_mem_notMem (x := Sum.inl 0) (by simp) (by simp)
      (injOn_signedCoordIdeal_isSignConflictFree K h2.isUnit
        (isSignConflictFree_inl_pair 0 1) (isSignConflictFree_inl_pair 1 2) h)
end Example36

section Example45Ideals
private lemma extDiffFinset_example45 :
    (extendedDiffSet (![false, false, false] : Fin 3 → Bool)
      ![true, false, true]).toFinite.toFinset = {Sum.inl 0, Sum.inl 2} ∧
    (extendedDiffSet (![true, true, false] : Fin 3 → Bool)
      ![true, false, true]).toFinite.toFinset = {Sum.inr 1, Sum.inl 2} ∧
    (extendedDiffSet (![false, true, true] : Fin 3 → Bool)
      ![true, false, true]).toFinite.toFinset = {Sum.inl 0, Sum.inr 1} := by
  refine ⟨?_, ?_, ?_⟩ <;> (ext w; rcases w with k | k <;> fin_cases k <;> simp)
/-- Over a field $K$, `extendedDataIdeal K example45Data` is generated by the three quadratic
monomials $x_0 x_2$, $\overline{x_1} x_2$, and $x_0 \overline{x_1}$. -/
theorem extendedDataIdeal_example45Data_eq_span (K : Type*) [Field K] :
    extendedDataIdeal K example45Data = Ideal.span
      {X (Sum.inl 0) * X (Sum.inl 2), X (Sum.inr 1) * X (Sum.inl 2),
       X (Sum.inl 0) * X (Sum.inr 1)} := by
  obtain ⟨hd1, hd2, hd3⟩ := extDiffFinset_example45
  have hm1 : extendedMonomial K (![false, false, false] : Fin 3 → Bool) ![true, false, true] =
      X (Sum.inl 0) * X (Sum.inl 2) := by
    rw [extendedMonomial_def, hd1, squarefreeMonomial_pair K (by decide)]
  have hm2 : extendedMonomial K (![true, true, false] : Fin 3 → Bool) ![true, false, true] =
      X (Sum.inr 1) * X (Sum.inl 2) := by
    rw [extendedMonomial_def, hd2, squarefreeMonomial_pair K (by decide)]
  have hm3 : extendedMonomial K (![false, true, true] : Fin 3 → Bool) ![true, false, true] =
      X (Sum.inl 0) * X (Sum.inr 1) := by
    rw [extendedMonomial_def, hd3, squarefreeMonomial_pair K (by decide)]
  rw [extendedDataIdeal_def]; congr 1; ext m
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨p, hp, q, hq, hlt, rfl⟩
    rcases mem_example45Data_iff.mp hp with rfl | rfl | rfl | rfl <;>
      rcases mem_example45Data_iff.mp hq with rfl | rfl | rfl | rfl <;>
      try (exfalso; revert hlt; decide)
    exacts [.inl hm1, .inr (.inl hm2), .inr (.inr hm3)]
  · rintro (rfl | rfl | rfl)
    exacts [⟨(![false, false, false], false), by simp, (![true, false, true], true), by simp,
        by decide, hm1.symm⟩,
      ⟨(![true, true, false], false), by simp, (![true, false, true], true), by simp,
        by decide, hm2.symm⟩,
      ⟨(![false, true, true], false), by simp, (![true, false, true], true), by simp,
        by decide, hm3.symm⟩]
private lemma hitting_ext_example45Data_iff {Y : Set (Fin 3 ⊕ Fin 3)} :
    (∀ p ∈ example45Data, ∀ q ∈ example45Data, p.2 < q.2 →
      ∃ w ∈ Y, w ∈ extendedDiffSet p.1 q.1) ↔
      ∃ S ∈ ({{Sum.inl 0, Sum.inr 1}, {Sum.inr 1, Sum.inl 2},
        {Sum.inl 0, Sum.inl 2}} : Set (Set (Fin 3 ⊕ Fin 3))), S ⊆ Y := by
  obtain ⟨hd1, hd2, hd3⟩ := extDiffFinset_example45
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
    Set.insert_subset_iff, Set.singleton_subset_iff]
  refine ⟨fun h ↦ ?_, fun hsub p hp q hq hlt ↦ ?_⟩
  · have c1 := (exists_mem_extendedDiffSet_iff hd1).mp
      (h (![false, false, false], false) (by simp) (![true, false, true], true) (by simp)
        (by decide))
    have c2 := (exists_mem_extendedDiffSet_iff hd2).mp
      (h (![true, true, false], false) (by simp) (![true, false, true], true) (by simp)
        (by decide))
    have c3 := (exists_mem_extendedDiffSet_iff hd3).mp
      (h (![false, true, true], false) (by simp) (![true, false, true], true) (by simp)
        (by decide))
    simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
      at c1 c2 c3; tauto
  · rcases mem_example45Data_iff.mp hp with rfl | rfl | rfl | rfl <;>
      rcases mem_example45Data_iff.mp hq with rfl | rfl | rfl | rfl <;>
      try (exfalso; revert hlt; decide)
    all_goals
      rw [exists_mem_extendedDiffSet_iff
        (by assumption : (extendedDiffSet _ _).toFinite.toFinset = _)]
      simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]; tauto
/-- The extended min-sets of `example45Data` are $\{\mathrm{inl}\ 0, \mathrm{inr}\ 1\}$,
$\{\mathrm{inr}\ 1, \mathrm{inl}\ 2\}$, and $\{\mathrm{inl}\ 0, \mathrm{inl}\ 2\}$. -/
theorem extMinSets_example45Data : extMinSets example45Data =
    {{Sum.inl 0, Sum.inr 1}, {Sum.inr 1, Sum.inl 2}, {Sum.inl 0, Sum.inl 2}} := by
  ext W; rw [mem_extMinSets_iff]
  exact minimal_iff_mem_of_incomparable
    (incomp_triple
      (not_subset_of_mem_notMem (x := Sum.inl 0) (by simp) (by simp))
      (not_subset_of_mem_notMem (x := Sum.inr 1) (by simp) (by simp))
      (not_subset_of_mem_notMem (x := Sum.inl 2) (by simp) (by simp))
      (not_subset_of_mem_notMem (x := Sum.inr 1) (by simp) (by simp))
      (not_subset_of_mem_notMem (x := Sum.inl 2) (by simp) (by simp))
      (not_subset_of_mem_notMem (x := Sum.inl 0) (by simp) (by simp)))
    (fun _ ↦ hitting_ext_example45Data_iff) W
/-- Dataset `example45Data` has $3$ extended min-sets. -/
theorem ncard_extMinSets_example45Data : (extMinSets example45Data).ncard = 3 := by
  rw [extMinSets_example45Data]
  exact ncard_triple_sets (set_ne_of_mem_notMem (x := Sum.inl 0) (by simp) (by simp))
    (set_ne_of_mem_notMem (x := Sum.inr 1) (by simp) (by simp))
    (set_ne_of_mem_notMem (x := Sum.inr 1) (by simp) (by simp))
/-- Minimal primary decomposition of `extendedDataIdeal K example45Data` over a field $K$. -/
theorem isMinimalPrimaryDecomposition_extendedDataIdeal_example45Data (K : Type*) [Field K] :
    (extendedDataIdeal K example45Data).IsMinimalPrimaryDecomposition
      {coordVarIdeal K {Sum.inl 0, Sum.inr 1}, coordVarIdeal K {Sum.inr 1, Sum.inl 2},
       coordVarIdeal K {Sum.inl 0, Sum.inl 2}} := by
  classical
  simpa only [toFinset_image_triple (coordVarIdeal K) _ extMinSets_example45Data] using
    isMinimalPrimaryDecomposition_extendedDataIdeal K example45Data
/-- Over a field $K$, `extendedDataIdeal K example45Data` equals
$\langle x_0, \overline{x_1} \rangle \cap \langle \overline{x_1}, x_2 \rangle \cap
\langle x_0, x_2 \rangle$. -/
theorem extendedDataIdeal_example45Data (K : Type*) [Field K] :
    extendedDataIdeal K example45Data =
      coordVarIdeal K {Sum.inl 0, Sum.inr 1} ⊓ coordVarIdeal K {Sum.inr 1, Sum.inl 2} ⊓
      coordVarIdeal K {Sum.inl 0, Sum.inl 2} := by
  classical
  simpa only [Finset.inf_insert, Finset.inf_singleton, id_eq, inf_assoc] using
    (isMinimalPrimaryDecomposition_extendedDataIdeal_example45Data K).inf_eq.symm
/-- Minimal primary decomposition of `unsignedDataIdeal K example45Data` over a field $K$. -/
theorem isMinimalPrimaryDecomposition_unsignedDataIdeal_example45Data (K : Type*) [Field K] :
    (unsignedDataIdeal K example45Data).IsMinimalPrimaryDecomposition
      {coordVarIdeal K {0, 1}, coordVarIdeal K {1, 2}, coordVarIdeal K {0, 2}} := by
  classical
  have hswap : ({coordVarIdeal K {0, 1}, coordVarIdeal K {0, 2},
      coordVarIdeal K {1, 2}} : Finset (Ideal (MvPolynomial (Fin 3) K))) =
      {coordVarIdeal K {0, 1}, coordVarIdeal K {1, 2}, coordVarIdeal K {0, 2}} := by
    ext Q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  simpa only [toFinset_image_triple (coordVarIdeal K) _ unsignedMinSets_example45Data, hswap] using
    isMinimalPrimaryDecomposition_unsignedDataIdeal K example45Data
/-- Over a field $K$, `unsignedDataIdeal K example45Data` equals
$\langle x_0, x_1 \rangle \cap \langle x_1, x_2 \rangle \cap \langle x_0, x_2 \rangle$. -/
theorem unsignedDataIdeal_example45Data (K : Type*) [Field K] :
    unsignedDataIdeal K example45Data =
      coordVarIdeal K {0, 1} ⊓ coordVarIdeal K {1, 2} ⊓ coordVarIdeal K {0, 2} := by
  classical
  simpa only [Finset.inf_insert, Finset.inf_singleton, id_eq, inf_assoc] using
    (isMinimalPrimaryDecomposition_unsignedDataIdeal_example45Data K).inf_eq.symm
/-- Minimal primary decomposition of `signedDataIdeal K example45Data` over a field $K$ with
$(2 : K) \neq 0$. -/
theorem isMinimalPrimaryDecomposition_signedDataIdeal_example45Data (K : Type*) [Field K]
    (h2 : (2 : K) ≠ 0) :
    (signedDataIdeal K example45Data).IsMinimalPrimaryDecomposition
      {signedCoordIdeal K {Sum.inl 0, Sum.inr 1}, signedCoordIdeal K {Sum.inr 1, Sum.inl 2},
       signedCoordIdeal K {Sum.inl 0, Sum.inl 2}} := by
  classical
  simpa only [toFinset_image_triple (signedCoordIdeal K) _ signedMinSets_example45Data] using
    isMinimalPrimaryDecomposition_signedDataIdeal_field K h2 example45Data
/-- Over a field $K$ with $(2 : K) \neq 0$, `signedDataIdeal K example45Data` equals
$\langle x_0 - 1, x_1 + 1 \rangle \cap \langle x_1 + 1, x_2 - 1 \rangle \cap
\langle x_0 - 1, x_2 - 1 \rangle$. -/
theorem signedDataIdeal_example45Data (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    signedDataIdeal K example45Data =
      signedCoordIdeal K {Sum.inl 0, Sum.inr 1} ⊓ signedCoordIdeal K {Sum.inr 1, Sum.inl 2} ⊓
      signedCoordIdeal K {Sum.inl 0, Sum.inl 2} := by
  classical
  simpa only [Finset.inf_insert, Finset.inf_singleton, id_eq, inf_assoc] using
    (isMinimalPrimaryDecomposition_signedDataIdeal_example45Data K h2).inf_eq.symm
end Example45Ideals

end Papers.arxiv_2212_05348
