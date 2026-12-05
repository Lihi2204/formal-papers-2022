module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George M. Bergman, "An elementary result on
   infinite and finite direct sums of modules", arXiv:2208.06511,
   https://arxiv.org/abs/2208.06511. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Noetherian.DuallySlender

import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Infinite and Finite Direct Sums of Modules

This file formalizes Section 1, Section 2 (Nazemian's question), and Section 3.2 (the dually
slender generalization) of George M. Bergman's paper *An elementary result on infinite and finite
direct sums of modules* (`arxiv:2208.06511`).

Given two (generally infinite) direct sum decompositions
`A ⊕ (⨁ i : I, C i) = M = B ⊕ (⨁ j : J, D j)` where `A`, `B`, and every `D j` are dually slender
(in particular, finitely generated), with no assumption on the summands `C i`, there exist finite
subsets `I₀ : Finset I`, `J₀ : Finset J`, and a direct summand `Y` of `⨆ i ∈ I₀, C i` such that
`A ⊕ Y = B ⊕ (⨆ j ∈ J₀, D j)`.

## Main declarations

- `Papers.arxiv_2208_06511.disjoint_and_sup_inf_eq_of_le`,
  `Papers.arxiv_2208_06511.disjoint_and_sup_inf_eq_of_isCompl`: modular-lattice direct-sum
  restriction for a submodule containing one summand.
- `Papers.arxiv_2208_06511.inf_sup_eq_sup_inf_inf`,
  `Papers.arxiv_2208_06511.fourTerm_directSum_decomp`,
  `Papers.arxiv_2208_06511.fourTerm_directSum_decomp_of_isCompl`,
  `Papers.arxiv_2208_06511.exists_fourTerm_directSum_decomp_not_le`: the four-term direct-sum
  decomposition proposition of Nielsen and Medina-Bárcenas, together with a nontrivial witness
  with `¬ X ≤ V`.
- `Papers.arxiv_2208_06511.isInternal_option_iff`: characterization of internal direct sums of
  the form `A ⊕ ⨁ i, C i`.
- `Papers.arxiv_2208_06511.isDuallySlender_iff_not_strictMono_iSup_eq_top`,
  `Papers.arxiv_2208_06511.exists_finset_directSummand_explicit_of_isDuallySlender`,
  `Papers.arxiv_2208_06511.exists_finset_directSummand_of_isDuallySlender`: dually slender
  characterization and generalization of the main theorem.
- `Papers.arxiv_2208_06511.exists_finset_directSummand_of_fg`,
  `Papers.arxiv_2208_06511.exists_finset_directSummand_of_isInternal_fg`: finitely generated
  internal main theorem.
- `Papers.arxiv_2208_06511.exists_finset_directSummand_linearEquiv_of_isDuallySlender`,
  `Papers.arxiv_2208_06511.exists_finset_directSummand_linearEquiv_of_finite`,
  `Papers.arxiv_2208_06511.exists_finset_directSummand_non_fg_summand_witness`: external
  direct-sum corollaries and a concrete witness where the `C i` summands are not finitely
  generated.
- `Papers.arxiv_2208_06511.exists_fin_power_linearEquiv_of_directSum_nat`,
  `Papers.arxiv_2208_06511.exists_fin_power_linearEquiv_of_directSum_nat_witness`: affirmative
  answer to Nazemian's question and a concrete nontrivial witness over `ℚ`.

## Source correspondence

- : `Papers.arxiv_2208_06511.disjoint_and_sup_inf_eq_of_le`,
  `Papers.arxiv_2208_06511.disjoint_and_sup_inf_eq_of_isCompl`.
- , , , ,
  : `Papers.arxiv_2208_06511.inf_sup_eq_sup_inf_inf`,
  `Papers.arxiv_2208_06511.fourTerm_directSum_decomp`,
  `Papers.arxiv_2208_06511.fourTerm_directSum_decomp_of_isCompl`,
  `Papers.arxiv_2208_06511.exists_fourTerm_directSum_decomp_not_le`.
- , , :
  `Papers.arxiv_2208_06511.isInternal_option_iff`,
  `Papers.arxiv_2208_06511.exists_finset_directSummand_of_fg`,
  `Papers.arxiv_2208_06511.exists_finset_directSummand_of_isInternal_fg`.
- , :
  `Papers.arxiv_2208_06511.exists_finset_directSummand_linearEquiv_of_isDuallySlender`,
  `Papers.arxiv_2208_06511.exists_finset_directSummand_linearEquiv_of_finite`,
  `Papers.arxiv_2208_06511.exists_finset_directSummand_non_fg_summand_witness`.
-  (Nazemian's question):
  `Papers.arxiv_2208_06511.exists_fin_power_linearEquiv_of_directSum_nat`,
  `Papers.arxiv_2208_06511.exists_fin_power_linearEquiv_of_directSum_nat_witness`.
- ,  (dually slender generalization):
  `Papers.arxiv_2208_06511.isDuallySlender_iff_not_strictMono_iSup_eq_top`,
  `Papers.arxiv_2208_06511.exists_finset_directSummand_explicit_of_isDuallySlender`,
  `Papers.arxiv_2208_06511.exists_finset_directSummand_of_isDuallySlender`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_06511

open PaperLib
open scoped DirectSum

/-! ### 1. Modular direct-sum restriction and the four-term decomposition -/

section FourTerm

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- If `S` and `T` are disjoint submodules and `S ≤ P ≤ S ⊔ T`, then `P` splits as the internal
direct sum `S ⊕ (T ⊓ P)`. -/
theorem disjoint_and_sup_inf_eq_of_le {S T P : Submodule R M}
    (hST : Disjoint S T) (hSP : S ≤ P) (hP : P ≤ S ⊔ T) :
    Disjoint S (T ⊓ P) ∧ S ⊔ (T ⊓ P) = P := by
  refine ⟨hST.mono_right inf_le_left, ?_⟩
  rw [← sup_inf_assoc_of_le T hSP, inf_eq_right.mpr hP]

/-- If `S` and `T` are complementary submodules and `S ≤ P`, then `P` splits as the internal
direct sum `S ⊕ (T ⊓ P)`. -/
theorem disjoint_and_sup_inf_eq_of_isCompl {S T P : Submodule R M}
    (hST : IsCompl S T) (hSP : S ≤ P) :
    Disjoint S (T ⊓ P) ∧ S ⊔ (T ⊓ P) = P :=
  disjoint_and_sup_inf_eq_of_le hST.disjoint hSP (by rw [hST.sup_eq_top]; exact le_top)

/-- Key modular identity in the four-term decomposition: for any submodules `A`, `X`, `V` of a
module over a ring, `X ⊓ (A ⊔ V) = (A ⊔ (V ⊓ (A ⊔ X))) ⊓ X`. -/
theorem inf_sup_eq_sup_inf_inf (A X V : Submodule R M) :
    X ⊓ (A ⊔ V) = (A ⊔ (V ⊓ (A ⊔ X))) ⊓ X := by
  refine le_antisymm ?_ ?_
  · rintro x ⟨hxX, hxAV⟩
    rcases Submodule.mem_sup.mp hxAV with ⟨a, ha, v, hv, rfl⟩
    have hvAX : v ∈ A ⊔ X := by
      have hneg : -a + (a + v) = v := neg_add_cancel_left a v
      rw [← hneg]
      exact Submodule.add_mem_sup (Submodule.neg_mem A ha) hxX
    exact ⟨Submodule.add_mem_sup ha ⟨hv, hvAX⟩, hxX⟩
  · refine le_inf inf_le_right ?_
    exact inf_le_left.trans (sup_le_sup_left inf_le_left A)

/-- Four-term direct-sum decomposition (Nielsen and Medina-Bárcenas): given submodules
`A ≤ B ≤ A ⊔ X ≤ B ⊔ V` with `Disjoint B V` and `Disjoint A X`, we obtain internal direct-sum
decompositions `B = A ⊕ (X ⊓ B)` and `X = (X ⊓ B) ⊕ (X ⊓ (A ⊔ V))`. -/
theorem fourTerm_directSum_decomp {A B X V : Submodule R M}
    (hBV : Disjoint B V) (hAX : Disjoint A X)
    (hAB : A ≤ B) (hBAX : B ≤ A ⊔ X) (hAXBV : A ⊔ X ≤ B ⊔ V) :
    (Disjoint A (X ⊓ B) ∧ A ⊔ (X ⊓ B) = B) ∧
      (Disjoint (X ⊓ B) (X ⊓ (A ⊔ V)) ∧ (X ⊓ B) ⊔ (X ⊓ (A ⊔ V)) = X) := by
  have h1 : Disjoint A (X ⊓ B) ∧ A ⊔ (X ⊓ B) = B :=
    disjoint_and_sup_inf_eq_of_le hAX hAB hBAX
  have h2 : Disjoint B (V ⊓ (A ⊔ X)) ∧ B ⊔ (V ⊓ (A ⊔ X)) = A ⊔ X :=
    disjoint_and_sup_inf_eq_of_le hBV hBAX hAXBV
  have hdisj_messy : Disjoint (X ⊓ B) (A ⊔ (V ⊓ (A ⊔ X))) := by
    have hdisj_ABV : Disjoint ((X ⊓ B) ⊔ A) (V ⊓ (A ⊔ X)) := by
      simpa only [sup_comm (X ⊓ B) A, h1.2] using h2.1
    exact Disjoint.disjoint_sup_right_of_disjoint_sup_left h1.1.symm hdisj_ABV
  have hXle : X ≤ (X ⊓ B) ⊔ (A ⊔ (V ⊓ (A ⊔ X))) := by
    calc
      X ≤ A ⊔ X := le_sup_right
      _ = B ⊔ (V ⊓ (A ⊔ X)) := h2.2.symm
      _ = (A ⊔ (X ⊓ B)) ⊔ (V ⊓ (A ⊔ X)) := by rw [h1.2]
      _ = (X ⊓ B) ⊔ (A ⊔ (V ⊓ (A ⊔ X))) := by rw [sup_comm A (X ⊓ B), sup_assoc]
  have h3 := disjoint_and_sup_inf_eq_of_le hdisj_messy inf_le_left hXle
  have hrew : (A ⊔ (V ⊓ (A ⊔ X))) ⊓ X = X ⊓ (A ⊔ V) := (inf_sup_eq_sup_inf_inf A X V).symm
  rw [hrew] at h3
  exact ⟨h1, h3⟩

/-- Ambient-decomposition specialization of the four-term direct-sum decomposition when
`IsCompl B V`. -/
theorem fourTerm_directSum_decomp_of_isCompl {A B X V : Submodule R M}
    (hBV : IsCompl B V) (hAX : Disjoint A X) (hAB : A ≤ B) (hBAX : B ≤ A ⊔ X) :
    (Disjoint A (X ⊓ B) ∧ A ⊔ (X ⊓ B) = B) ∧
      (Disjoint (X ⊓ B) (X ⊓ (A ⊔ V)) ∧ (X ⊓ B) ⊔ (X ⊓ (A ⊔ V)) = X) :=
  fourTerm_directSum_decomp hBV.disjoint hAX hAB hBAX (by rw [hBV.sup_eq_top]; exact le_top)

end FourTerm

/-- Nontrivial witness on `Fin 3 → ℤ` showing that the hypotheses of
`fourTerm_directSum_decomp_of_isCompl` hold with all four submodules nontrivial, `A ≠ B`, `X ≠ ⊤`,
and `¬ X ≤ V`. -/
theorem exists_fourTerm_directSum_decomp_not_le :
    ∃ A B X V : Submodule ℤ (Fin 3 → ℤ),
      A ≠ ⊥ ∧ B ≠ ⊥ ∧ X ≠ ⊥ ∧ V ≠ ⊥ ∧ A ≠ B ∧ X ≠ ⊤ ∧
      IsCompl B V ∧ Disjoint A X ∧ A ≤ B ∧ B ≤ A ⊔ X ∧ ¬ X ≤ V := by
  let e₀ : Fin 3 → ℤ := Pi.single 0 1
  let e₁ : Fin 3 → ℤ := Pi.single 1 1
  let e₂ : Fin 3 → ℤ := Pi.single 2 1
  let A : Submodule ℤ (Fin 3 → ℤ) := Submodule.span ℤ {e₀}
  let B : Submodule ℤ (Fin 3 → ℤ) := Submodule.span ℤ {e₀, e₁}
  let V : Submodule ℤ (Fin 3 → ℤ) := Submodule.span ℤ {e₂}
  let X : Submodule ℤ (Fin 3 → ℤ) := Submodule.span ℤ {e₁, e₂}
  have he₀_A : e₀ ∈ A := Submodule.subset_span (Set.mem_singleton e₀)
  have he₀_B : e₀ ∈ B := Submodule.subset_span (by simp)
  have he₁_B : e₁ ∈ B := Submodule.subset_span (by simp)
  have he₁_X : e₁ ∈ X := Submodule.subset_span (by simp)
  have he₂_X : e₂ ∈ X := Submodule.subset_span (by simp)
  have he₂_V : e₂ ∈ V := Submodule.subset_span (Set.mem_singleton e₂)
  have hA_ne : A ≠ ⊥ := by
    intro hA
    rw [hA, Submodule.mem_bot] at he₀_A
    exact (one_ne_zero : (1 : ℤ) ≠ 0) (by simpa [e₀] using congrFun he₀_A 0)
  have hB_ne : B ≠ ⊥ := by
    intro hB
    rw [hB, Submodule.mem_bot] at he₀_B
    exact (one_ne_zero : (1 : ℤ) ≠ 0) (by simpa [e₀] using congrFun he₀_B 0)
  have hX_ne : X ≠ ⊥ := by
    intro hX
    rw [hX, Submodule.mem_bot] at he₁_X
    exact (one_ne_zero : (1 : ℤ) ≠ 0) (by simpa [e₁] using congrFun he₁_X 1)
  have hV_ne : V ≠ ⊥ := by
    intro hV
    rw [hV, Submodule.mem_bot] at he₂_V
    exact (one_ne_zero : (1 : ℤ) ≠ 0) (by simpa [e₂] using congrFun he₂_V 2)
  have hAB_ne : A ≠ B := by
    intro hAB
    rcases Submodule.mem_span_singleton.mp (hAB ▸ he₁_B) with ⟨a, ha⟩
    have h10 : a * (0 : ℤ) = 1 := by simpa [e₀, e₁] using congrFun ha 1
    simp at h10
  have hX_ne_top : X ≠ ⊤ := by
    intro hX
    have he₀_X : e₀ ∈ X := hX ▸ Submodule.mem_top
    have hmem : e₀ ∈ Submodule.span ℤ ({e₁} : Set (Fin 3 → ℤ)) ⊔
        Submodule.span ℤ ({e₂} : Set (Fin 3 → ℤ)) := by
      rw [← Submodule.span_union, Set.singleton_union]
      exact he₀_X
    rcases Submodule.mem_sup.mp hmem with ⟨u, hu, v, hv, huv⟩
    rcases Submodule.mem_span_singleton.mp hu with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.mp hv with ⟨b, rfl⟩
    have h10 : a * (0 : ℤ) + b * (0 : ℤ) = 1 := by
      simpa [e₀, e₁, e₂] using congrFun huv 0
    simp at h10
  have hBV : IsCompl B V := by
    constructor
    · rw [disjoint_iff]
      refine le_antisymm ?_ bot_le
      intro x ⟨hxB, hxV⟩
      have hxB' : x ∈ Submodule.span ℤ ({e₀} : Set (Fin 3 → ℤ)) ⊔
          Submodule.span ℤ ({e₁} : Set (Fin 3 → ℤ)) := by
        rwa [← Submodule.span_union, Set.singleton_union]
      rcases Submodule.mem_sup.mp hxB' with ⟨u, hu, v, hv, rfl⟩
      rcases Submodule.mem_span_singleton.mp hu with ⟨a, rfl⟩
      rcases Submodule.mem_span_singleton.mp hv with ⟨b, rfl⟩
      rcases Submodule.mem_span_singleton.mp hxV with ⟨c, hc⟩
      have h0 : a = 0 := by simpa [e₀, e₁, e₂] using (congrFun hc 0).symm
      have h1 : b = 0 := by simpa [e₀, e₁, e₂] using (congrFun hc 1).symm
      simp [h0, h1]
    · rw [codisjoint_iff]
      refine Submodule.eq_top_iff'.mpr fun x ↦ ?_
      have hdecomp : x = (x 0 • e₀ + x 1 • e₁) + x 2 • e₂ := by
        ext i
        fin_cases i <;> simp [e₀, e₁, e₂]
      rw [hdecomp]
      exact Submodule.add_mem_sup
        (Submodule.add_mem _ (Submodule.smul_mem B (x 0) he₀_B)
          (Submodule.smul_mem B (x 1) he₁_B))
        (Submodule.smul_mem V (x 2) he₂_V)
  have hAX : Disjoint A X := by
    rw [disjoint_iff]
    refine le_antisymm ?_ bot_le
    intro x ⟨hxA, hxX⟩
    rcases Submodule.mem_span_singleton.mp hxA with ⟨a, rfl⟩
    have hxX' : a • e₀ ∈ Submodule.span ℤ ({e₁} : Set (Fin 3 → ℤ)) ⊔
        Submodule.span ℤ ({e₂} : Set (Fin 3 → ℤ)) := by
      rwa [← Submodule.span_union, Set.singleton_union]
    rcases Submodule.mem_sup.mp hxX' with ⟨u, hu, v, hv, huv⟩
    rcases Submodule.mem_span_singleton.mp hu with ⟨b, rfl⟩
    rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
    have ha0 : a = 0 := by simpa [e₀, e₁, e₂] using (congrFun huv 0).symm
    simp [ha0]
  have hAB : A ≤ B := Submodule.span_mono (by intro z hz; simp_all)
  have hBAX : B ≤ A ⊔ X := by
    refine Submodule.span_le.mpr ?_
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact Submodule.mem_sup_left he₀_A
    · exact Submodule.mem_sup_right he₁_X
  have hnotXV : ¬ X ≤ V := by
    intro hXV
    rcases Submodule.mem_span_singleton.mp (hXV he₁_X) with ⟨c, hc⟩
    have h10 : c * (0 : ℤ) = 1 := by simpa [e₁, e₂] using congrFun hc 1
    simp at h10
  exact ⟨A, B, X, V, hA_ne, hB_ne, hX_ne, hV_ne, hAB_ne, hX_ne_top,
    hBV, hAX, hAB, hBAX, hnotXV⟩

/-! ### 2. Internal direct-sum characterization for `Option` families -/

private theorem iSup_option_elim {α : Type*} [CompleteLattice α] {I : Type*}
    (A : α) (C : I → α) :
    (⨆ o : Option I, Option.elim o A C) = A ⊔ ⨆ i, C i := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun o ↦ ?_
    cases o with
    | none => exact le_sup_left
    | some i => exact le_trans (le_iSup C i) le_sup_right
  · refine sup_le (le_iSup (fun o : Option I ↦ Option.elim o A C) none) ?_
    exact iSup_le fun i ↦ le_iSup (fun o : Option I ↦ Option.elim o A C) (some i)

private theorem iSupIndep_option_elim_iff {α : Type*} [CompleteLattice α] [IsModularLattice α]
    {I : Type*} (A : α) (C : I → α) :
    iSupIndep (fun o : Option I ↦ Option.elim o A C) ↔
      Disjoint A (⨆ i, C i) ∧ iSupIndep C := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have hnone := h none
      refine hnone.mono_right (iSup_le fun i ↦ ?_)
      exact le_iSup₂_of_le (some i) (Option.some_ne_none i) le_rfl
    · intro i
      have hsome := h (some i)
      refine hsome.mono_right (iSup₂_le fun j hji ↦ ?_)
      exact le_iSup₂_of_le (some j) ((Option.some_injective I).ne hji) le_rfl
  · rintro ⟨hAC, hC⟩ o
    cases o with
    | none =>
      refine hAC.mono_right (iSup₂_le fun o' ho' ↦ ?_)
      cases o' with
      | none => exact (ho' rfl).elim
      | some i => exact le_iSup C i
    | some i =>
      have hrest : (⨆ (o' : Option I) (_ : o' ≠ some i), Option.elim o' A C) ≤
          A ⊔ ⨆ (j : I) (_ : j ≠ i), C j := by
        refine iSup₂_le fun o' ho' ↦ ?_
        cases o' with
        | none => exact le_sup_left
        | some j =>
          have hji : j ≠ i := fun h ↦ ho' (congrArg some h)
          exact le_trans (le_iSup₂_of_le j hji le_rfl) le_sup_right
      refine Disjoint.mono_right hrest ?_
      have hA_disj : Disjoint (C i ⊔ ⨆ (j : I) (_ : j ≠ i), C j) A := by
        refine hAC.symm.mono_left ?_
        exact sup_le (le_iSup C i) (iSup₂_le fun j _ ↦ le_iSup C j)
      have hCi_disj : Disjoint (C i) (⨆ (j : I) (_ : j ≠ i), C j) := hC i
      rw [sup_comm A]
      exact Disjoint.disjoint_sup_right_of_disjoint_sup_left hCi_disj hA_disj

/-- An `Option`-indexed family `Option.elim · A C` of submodules over a ring forms an internal
direct sum if and only if `A` is complementary to `⨆ i, C i` and `C` is independent. -/
theorem isInternal_option_iff {R M I : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (A : Submodule R M) (C : I → Submodule R M) :
    @DirectSum.IsInternal (Option I) M (Submodule R M) (Classical.decEq (Option I)) _ _ _
        (fun o : Option I ↦ Option.elim o A C) ↔
      IsCompl A (⨆ i, C i) ∧ iSupIndep C := by
  let _ : DecidableEq (Option I) := Classical.decEq (Option I)
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top,
    iSupIndep_option_elim_iff, iSup_option_elim]
  constructor
  · rintro ⟨⟨hdisj, hC⟩, htop⟩
    exact ⟨⟨hdisj, codisjoint_iff.mpr htop⟩, hC⟩
  · rintro ⟨hcompl, hC⟩
    exact ⟨⟨hcompl.disjoint, hC⟩, hcompl.sup_eq_top⟩

/-! ### 3. Dually slender generalization and finitely generated internal main theorem -/

/-- A module over a ring is dually slender if and only if it is not the union of a strictly
increasing `ℕ`-indexed chain of submodules. -/
theorem isDuallySlender_iff_not_strictMono_iSup_eq_top {R M : Type*}
    [Ring R] [AddCommGroup M] [Module R M] :
    Module.IsDuallySlender R M ↔ ¬ ∃ A : ℕ → Submodule R M, StrictMono A ∧ ⨆ n, A n = ⊤ :=
  Module.isDuallySlender_iff_not_strictMono_iSup_eq_top

section DuallySlenderMain

universe u v w₁ w₂

variable {R : Type u} {M : Type v} {I : Type w₁} {J : Type w₂}
  [Ring R] [AddCommGroup M] [Module R M]

private lemma exists_finset_le_sup_biSup_of_isDuallySlender
    {P B : Submodule R M} {D : J → Submodule R M}
    [Module.IsDuallySlender R P]
    (hB : IsCompl B (⨆ j, D j)) (hD : iSupIndep D) :
    ∃ J₀ : Finset J, P ≤ B ⊔ ⨆ j ∈ J₀, D j := by
  let _ : DecidableEq (Option J) := Classical.decEq (Option J)
  let F : Option J → Submodule R M := fun o ↦ Option.elim o B D
  have hF_int : DirectSum.IsInternal F :=
    (isInternal_option_iff B D).mpr ⟨hB, hD⟩
  have hF_indep : iSupIndep F := hF_int.submodule_iSupIndep
  have hP_le : P ≤ ⨆ o : Option J, F o := by
    rw [hF_int.submodule_iSup_eq_top]
    exact le_top
  obtain ⟨s, hs⟩ := Module.IsDuallySlender.le_biSup_of_iSupIndep hF_indep hP_le
  refine ⟨s.eraseNone, hs.trans (iSup₂_le fun o ho ↦ ?_)⟩
  cases o with
  | none => exact le_sup_left
  | some j =>
    exact le_trans (le_biSup D (Finset.mem_eraseNone.mpr ho)) le_sup_right

private lemma isCompl_sup_biSup_compl
    {B : Submodule R M} {D : J → Submodule R M}
    (hB : IsCompl B (⨆ j, D j)) (hD : iSupIndep D) (J₀ : Finset J) :
    IsCompl (B ⊔ ⨆ j ∈ J₀, D j) (⨆ j ∈ (J₀ᶜ : Set J), D j) := by
  have hsplit : (⨆ j ∈ J₀, D j) ⊔ (⨆ j ∈ (J₀ᶜ : Set J), D j) = ⨆ j, D j := by
    refine le_antisymm
      (sup_le (iSup₂_le fun j _ ↦ le_iSup D j) (iSup₂_le fun j _ ↦ le_iSup D j))
      (iSup_le fun j ↦ ?_)
    by_cases hj : j ∈ J₀
    · exact le_trans (le_biSup D hj) le_sup_left
    · exact le_trans (le_biSup D (show j ∈ (J₀ᶜ : Set J) from hj)) le_sup_right
  have hdisj_split : Disjoint (⨆ j ∈ J₀, D j) (⨆ j ∈ (J₀ᶜ : Set J), D j) := by
    have hdisj_set : Disjoint (J₀ : Set J) (J₀ᶜ : Set J) := disjoint_compl_right
    simpa only [Finset.mem_coe] using
      hD.disjoint_biSup_biSup' hdisj_set J₀.finite_toSet
  have hB' : IsCompl B ((⨆ j ∈ J₀, D j) ⊔ ⨆ j ∈ (J₀ᶜ : Set J), D j) := by
    rwa [hsplit]
  exact Disjoint.isCompl_sup_left_of_isCompl_sup_right hdisj_split hB'

/-- Dually slender generalization of the main direct-sum theorem, with explicit summands `Y` and
`Z`: given two decompositions `A ⊕ ⨁ i, C i = M = B ⊕ ⨁ j, D j` where `A`, `B`, and each `D j`
are dually slender (with no finiteness or dually-slender hypothesis on the `C i`), there exist
`I₀ : Finset I` and `J₀ : Finset J` such that `X := ⨆ i ∈ I₀, C i` splits as `Y ⊕ Z` and
`B' := B ⊔ ⨆ j ∈ J₀, D j` splits as `A ⊕ Y` for `Y := X ⊓ B'` and
`Z := X ⊓ (A ⊔ ⨆ j ∈ (J₀ᶜ : Set J), D j)`. -/
theorem exists_finset_directSummand_explicit_of_isDuallySlender
    {A B : Submodule R M} {C : I → Submodule R M} {D : J → Submodule R M}
    (hA : IsCompl A (⨆ i, C i)) (hC : iSupIndep C)
    (hB : IsCompl B (⨆ j, D j)) (hD : iSupIndep D)
    [Module.IsDuallySlender R A] [Module.IsDuallySlender R B]
    [∀ j, Module.IsDuallySlender R (D j)] :
    ∃ (I₀ : Finset I) (J₀ : Finset J),
      let X := ⨆ i ∈ I₀, C i
      let B' := B ⊔ ⨆ j ∈ J₀, D j
      let V' := ⨆ j ∈ (J₀ᶜ : Set J), D j
      let Y := X ⊓ B'
      let Z := X ⊓ (A ⊔ V')
      Disjoint Y Z ∧ Y ⊔ Z = X ∧ Disjoint A Y ∧ A ⊔ Y = B' := by
  classical
  obtain ⟨J₀, hAJ₀⟩ := exists_finset_le_sup_biSup_of_isDuallySlender (P := A) hB hD
  obtain ⟨I_B, hBI⟩ := exists_finset_le_sup_biSup_of_isDuallySlender (P := B) hA hC
  have hD_le : ∀ j : J, ∃ s : Finset I, D j ≤ A ⊔ ⨆ i ∈ s, C i :=
    fun j ↦ exists_finset_le_sup_biSup_of_isDuallySlender (P := D j) hA hC
  choose I_D hI_D using hD_le
  let I₀ : Finset I := I_B ∪ J₀.biUnion I_D
  let X : Submodule R M := ⨆ i ∈ I₀, C i
  let B' : Submodule R M := B ⊔ ⨆ j ∈ J₀, D j
  let V' : Submodule R M := ⨆ j ∈ (J₀ᶜ : Set J), D j
  have hB'V' : IsCompl B' V' := isCompl_sup_biSup_compl hB hD J₀
  have hAX : Disjoint A X :=
    hA.disjoint.mono_right (iSup₂_le fun i _ ↦ le_iSup C i)
  have hB'le : B' ≤ A ⊔ X := by
    refine sup_le ?_ (iSup₂_le fun j hj ↦ ?_)
    · exact hBI.trans (sup_le_sup_left
        (biSup_mono fun i hi ↦ Finset.mem_union_left _ hi) A)
    · exact (hI_D j).trans (sup_le_sup_left
        (biSup_mono fun i hi ↦ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hj, hi⟩)) A)
  have h4 := fourTerm_directSum_decomp_of_isCompl hB'V' hAX hAJ₀ hB'le
  exact ⟨I₀, J₀, h4.2.1, h4.2.2, h4.1.1, h4.1.2⟩

/-- Existential form of the dually slender direct-sum theorem: under the same hypotheses, there
exist finite subsets `I₀ : Finset I`, `J₀ : Finset J`, and submodules `Y`, `Z` giving internal
direct-sum decompositions `Y ⊕ Z = ⨆ i ∈ I₀, C i` and `A ⊕ Y = B ⊔ ⨆ j ∈ J₀, D j`. -/
theorem exists_finset_directSummand_of_isDuallySlender
    {A B : Submodule R M} {C : I → Submodule R M} {D : J → Submodule R M}
    (hA : IsCompl A (⨆ i, C i)) (hC : iSupIndep C)
    (hB : IsCompl B (⨆ j, D j)) (hD : iSupIndep D)
    [Module.IsDuallySlender R A] [Module.IsDuallySlender R B]
    [∀ j, Module.IsDuallySlender R (D j)] :
    ∃ (I₀ : Finset I) (J₀ : Finset J) (Y Z : Submodule R M),
      Disjoint Y Z ∧ Y ⊔ Z = (⨆ i ∈ I₀, C i) ∧ Disjoint A Y ∧ A ⊔ Y = B ⊔ ⨆ j ∈ J₀, D j := by
  obtain ⟨I₀, J₀, hYZ, hYZeq, hAY, hAYeq⟩ :=
    exists_finset_directSummand_explicit_of_isDuallySlender hA hC hB hD
  exact ⟨I₀, J₀, _, _, hYZ, hYZeq, hAY, hAYeq⟩

/-- Finitely generated main direct-sum theorem: given two internal decompositions
`A ⊕ ⨁ i, C i = M = B ⊕ ⨁ j, D j` where `A`, `B`, and each `D j` are finitely generated (with no
finiteness hypothesis on the `C i`), there exist finite subsets `I₀ : Finset I`, `J₀ : Finset J`,
and submodules `Y`, `Z` with `Disjoint Y Z`, `Y ⊔ Z = ⨆ i ∈ I₀, C i`, `Disjoint A Y`, and
`A ⊔ Y = B ⊔ ⨆ j ∈ J₀, D j`. -/
theorem exists_finset_directSummand_of_fg
    {A B : Submodule R M} {C : I → Submodule R M} {D : J → Submodule R M}
    (hA : IsCompl A (⨆ i, C i)) (hC : iSupIndep C)
    (hB : IsCompl B (⨆ j, D j)) (hD : iSupIndep D)
    (hA_fg : A.FG) (hB_fg : B.FG) (hD_fg : ∀ j, (D j).FG) :
    ∃ (I₀ : Finset I) (J₀ : Finset J) (Y Z : Submodule R M),
      Disjoint Y Z ∧ Y ⊔ Z = (⨆ i ∈ I₀, C i) ∧ Disjoint A Y ∧ A ⊔ Y = B ⊔ ⨆ j ∈ J₀, D j := by
  have : Module.Finite R A := Module.Finite.iff_fg.mpr hA_fg
  have : Module.Finite R B := Module.Finite.iff_fg.mpr hB_fg
  have : ∀ j, Module.Finite R (D j) := fun j ↦ Module.Finite.iff_fg.mpr (hD_fg j)
  exact exists_finset_directSummand_of_isDuallySlender hA hC hB hD

end DuallySlenderMain

/-! ### 4. Internal and external direct-sum forms -/

section InternalMain

universe u v w₁ w₂

variable {R : Type u} {M : Type v} {I : Type w₁} {J : Type w₂}
  [Ring R] [AddCommGroup M] [Module R M]

/-- Packaged internal direct-sum form of the main theorem: given internal direct-sum decompositions
`Option.elim · A C` and `Option.elim · B D` of `M` where `A`, `B`, and every `D j` are finitely
generated (with no hypothesis on the `C i`), there exist `I₀ : Finset I`, `J₀ : Finset J`, and
submodules `Y`, `Z` with `Disjoint Y Z`, `Y ⊔ Z = ⨆ i ∈ I₀, C i`, `Disjoint A Y`, and
`A ⊔ Y = B ⊔ ⨆ j ∈ J₀, D j`. -/
theorem exists_finset_directSummand_of_isInternal_fg
    {A B : Submodule R M} {C : I → Submodule R M} {D : J → Submodule R M}
    [DecidableEq (Option I)] [DecidableEq (Option J)]
    (hA : DirectSum.IsInternal (fun o : Option I ↦ Option.elim o A C))
    (hB : DirectSum.IsInternal (fun o : Option J ↦ Option.elim o B D))
    (hA_fg : A.FG) (hB_fg : B.FG) (hD_fg : ∀ j, (D j).FG) :
    ∃ (I₀ : Finset I) (J₀ : Finset J) (Y Z : Submodule R M),
      Disjoint Y Z ∧ Y ⊔ Z = (⨆ i ∈ I₀, C i) ∧ Disjoint A Y ∧ A ⊔ Y = B ⊔ ⨆ j ∈ J₀, D j := by
  have hA' : IsCompl A (⨆ i, C i) ∧ iSupIndep C :=
    (isInternal_option_iff A C).mp (by convert hA)
  have hB' : IsCompl B (⨆ j, D j) ∧ iSupIndep D :=
    (isInternal_option_iff B D).mp (by convert hB)
  exact exists_finset_directSummand_of_fg hA'.1 hA'.2 hB'.1 hB'.2 hA_fg hB_fg hD_fg

end InternalMain

section ExternalMain

universe u uA uB uI uJ uC uD

private noncomputable def prodDirectSumInclLeft
    (R : Type u) (A : Type uA) {I : Type uI} (C : I → Type uC)
    [Ring R] [AddCommGroup A] [Module R A]
    [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] :
    A →ₗ[R] A × ⨁ i, C i :=
  LinearMap.inl R A (⨁ i, C i)

private noncomputable def prodDirectSumInclRight
    (R : Type u) (A : Type uA) {I : Type uI} (C : I → Type uC)
    [Ring R] [AddCommGroup A] [Module R A]
    [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]
    [DecidableEq I] (i : I) :
    C i →ₗ[R] A × ⨁ i, C i :=
  (LinearMap.inr R A (⨁ i, C i)).comp (DirectSum.lof R I C i)

private theorem isCompl_and_iSupIndep_prodDirectSum
    {R : Type u} {A : Type uA} {I : Type uI} {C : I → Type uC}
    [Ring R] [AddCommGroup A] [Module R A]
    [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]
    [DecidableEq I] :
    IsCompl (LinearMap.range (prodDirectSumInclLeft R A C))
      (⨆ i : I, LinearMap.range (prodDirectSumInclRight R A C i)) ∧
      iSupIndep (fun i : I ↦ LinearMap.range (prodDirectSumInclRight R A C i)) := by
  have hr_eq : ∀ i : I, LinearMap.range (prodDirectSumInclRight R A C i) =
      (DirectSum.summand R C i).map (LinearMap.inr R A (⨁ i, C i)) := fun i ↦ by
    rw [prodDirectSumInclRight, LinearMap.range_comp, DirectSum.summand_def]
  have hsup_summand : (⨆ i : I, DirectSum.summand R C i) = ⊤ :=
    (DirectSum.isInternal_summand (R := R) (M := C)).submodule_iSup_eq_top
  have hindep_summand : iSupIndep (DirectSum.summand R C) :=
    (DirectSum.isInternal_summand (R := R) (M := C)).submodule_iSupIndep
  have hsup_eq : (⨆ i : I, LinearMap.range (prodDirectSumInclRight R A C i)) =
      LinearMap.range (LinearMap.inr R A (⨁ i, C i)) := by
    simp_rw [hr_eq]
    rw [← Submodule.map_iSup, hsup_summand, Submodule.map_top]
  refine ⟨?_, ?_⟩
  · rw [hsup_eq, prodDirectSumInclLeft]
    constructor
    · rw [disjoint_iff]
      refine le_antisymm ?_ bot_le
      rintro ⟨a, x⟩ ⟨⟨a', ha'⟩, ⟨x', hx'⟩⟩
      simp only [LinearMap.inl_apply, LinearMap.inr_apply, Prod.mk.injEq] at ha' hx'
      simp [← ha'.2, ← hx'.1]
    · rw [codisjoint_iff]
      refine Submodule.eq_top_iff'.mpr fun ⟨a, x⟩ ↦ ?_
      have hdecomp : (a, x) = (a, 0) + (0, x) := by ext <;> simp
      rw [hdecomp]
      exact Submodule.add_mem_sup ⟨a, rfl⟩ ⟨x, rfl⟩
  · simp_rw [hr_eq]
    intro i
    have hi := hindep_summand i
    have hinj : Function.Injective (LinearMap.inr R A (⨁ i, C i)) :=
      fun _ _ h ↦ (Prod.mk.inj h).2
    have hmap2 :
        (⨆ j, ⨆ (_ : j ≠ i), (DirectSum.summand R C j).map (LinearMap.inr R A (⨁ i, C i))) =
        (⨆ j, ⨆ (_ : j ≠ i), DirectSum.summand R C j).map (LinearMap.inr R A (⨁ i, C i)) := by
      simp_rw [Submodule.map_iSup]
    rw [hmap2, disjoint_iff]
    refine le_antisymm ?_ bot_le
    rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, hxy⟩⟩
    have hxy' : x = y := hinj hxy.symm
    subst hxy'
    have hx0 : x = 0 := Submodule.disjoint_def.mp hi x hx hy
    simp [hx0]

private noncomputable def finsetDirectSumEquivBiSup
    {R : Type u} {A : Type uA} {I : Type uI} {C : I → Type uC}
    [Ring R] [AddCommGroup A] [Module R A]
    [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]
    [DecidableEq I] (I₀ : Finset I) :
    (⨁ i : I₀, C i) ≃ₗ[R]
      ↥(⨆ i ∈ I₀, LinearMap.range (prodDirectSumInclRight R A C i)) := by
  let f : (⨁ i : I₀, C i) →ₗ[R] A × ⨁ i, C i :=
    DirectSum.toModule R (↥I₀) (A × ⨁ i, C i) fun i ↦ prodDirectSumInclRight R A C i.1
  have hf_apply : ∀ (x : ⨁ i : I₀, C i),
      f x = (0, DirectSum.toModule R (↥I₀) (⨁ i, C i) (fun i ↦ DirectSum.lof R I C i.1) x) := by
    intro x
    induction x using DirectSum.induction_on with
    | zero =>
      simp only [map_zero]
      rfl
    | of i c =>
      rw [← DirectSum.lof_eq_of R (M := fun k : I₀ ↦ C k.1)]
      simp only [f, DirectSum.toModule_lof, prodDirectSumInclRight, LinearMap.comp_apply,
        LinearMap.inr_apply]
    | add x y hx hy =>
      simp [map_add, hx, hy]
  have hf_inj : Function.Injective f := by
    intro x y hxy
    rw [hf_apply, hf_apply, Prod.mk.injEq] at hxy
    have hcomp : ∀ (z : ⨁ i : I₀, C i) (i : I₀),
        DirectSum.toModule R (↥I₀) (⨁ i, C i) (fun k ↦ DirectSum.lof R I C k.1) z i.1 = z i := by
      intro z i
      induction z using DirectSum.induction_on with
      | zero => simp
      | of k c =>
        rw [← DirectSum.lof_eq_of R (M := fun k : I₀ ↦ C k.1), DirectSum.toModule_lof,
          DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.of_apply, DirectSum.of_apply]
        by_cases hki : k = i
        · subst hki; simp
        · have hne : k.1 ≠ i.1 := fun h ↦ hki (Subtype.ext h)
          simp [hki, hne]
      | add z₁ z₂ hz₁ hz₂ =>
        simp [map_add, DirectSum.add_apply, hz₁, hz₂]
    refine DirectSum.ext fun i ↦ ?_
    have hi := congrArg (fun g : ⨁ k, C k ↦ g i.1) hxy.2
    simpa only [hcomp] using hi
  have hf_range : LinearMap.range f =
      ⨆ i ∈ I₀, LinearMap.range (prodDirectSumInclRight R A C i) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      induction x using DirectSum.induction_on with
      | zero => simp
      | of i c =>
        rw [← DirectSum.lof_eq_of R (M := fun k : I₀ ↦ C k.1)]
        simp only [f, DirectSum.toModule_lof]
        exact Submodule.mem_iSup_of_mem i.1
          (Submodule.mem_iSup_of_mem i.2 (LinearMap.mem_range_self _ c))
      | add x y hx hy =>
        rw [map_add]
        exact Submodule.add_mem _ hx hy
    · refine iSup₂_le fun i hi ↦ ?_
      rintro _ ⟨c, rfl⟩
      exact ⟨DirectSum.lof R (↥I₀) (fun k : I₀ ↦ C k.1) ⟨i, hi⟩ c, by
        simp [f, DirectSum.toModule_lof]⟩
  exact (LinearEquiv.ofInjective f hf_inj).trans (LinearEquiv.ofEq _ _ hf_range)

private noncomputable def prodSubmoduleEquivSup
    {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {P Q : Submodule R M} (hPQ : Disjoint P Q) :
    (P × Q) ≃ₗ[R] ↥(P ⊔ Q) := by
  let f : P × Q →ₗ[R] ↥(P ⊔ Q) :=
    (P.subtype.coprod Q.subtype).codRestrict (P ⊔ Q) fun x ↦
      Submodule.add_mem_sup x.1.2 x.2.2
  have hf_bij : Function.Bijective f := by
    constructor
    · intro x y hxy
      have hval : (x.1 : M) + (x.2 : M) = (y.1 : M) + (y.2 : M) :=
        congrArg Subtype.val hxy
      have hdiff : ((x.1 : M) - (y.1 : M)) = ((y.2 : M) - (x.2 : M)) :=
        eq_sub_of_add_eq (by rw [sub_add_eq_add_sub, hval, add_sub_cancel_left])
      have hmemP : (x.1 : M) - (y.1 : M) ∈ P := P.sub_mem x.1.2 y.1.2
      have hmemQ : (x.1 : M) - (y.1 : M) ∈ Q := hdiff ▸ Q.sub_mem y.2.2 x.2.2
      have hzero : (x.1 : M) - (y.1 : M) = 0 :=
        Submodule.disjoint_def.mp hPQ _ hmemP hmemQ
      have h1 : x.1 = y.1 := Subtype.ext (sub_eq_zero.mp hzero)
      have h2 : x.2 = y.2 := Subtype.ext (sub_eq_zero.mp (hdiff.symm.trans hzero)).symm
      exact Prod.ext h1 h2
    · rintro ⟨z, hz⟩
      rcases Submodule.mem_sup.mp hz with ⟨p, hp, q, hq, rfl⟩
      exact ⟨(⟨p, hp⟩, ⟨q, hq⟩), Subtype.ext rfl⟩
  exact LinearEquiv.ofBijective f hf_bij

/-- External direct-sum corollary in the dually slender setting: given an `R`-linear equivalence
`(A × ⨁ i, C i) ≃ₗ[R] (B × ⨁ j, D j)` where `A`, `B`, and each `D j` are dually slender (with no
assumption on the `C i`), there exist finite subsets `I₀ : Finset I`, `J₀ : Finset J`, and
complementary submodules `Y`, `Z` of `⨁ i : I₀, C i` such that
`(A × Y) ≃ₗ[R] (B × ⨁ j : J₀, D j)`. -/
theorem exists_finset_directSummand_linearEquiv_of_isDuallySlender
    {R : Type u} {A : Type uA} {B : Type uB} {I : Type uI} {J : Type uJ}
    {C : I → Type uC} {D : J → Type uD}
    [Ring R]
    [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B]
    [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]
    [∀ j, AddCommGroup (D j)] [∀ j, Module R (D j)]
    [Module.IsDuallySlender R A] [Module.IsDuallySlender R B]
    [∀ j, Module.IsDuallySlender R (D j)]
    (e : (A × ⨁ i, C i) ≃ₗ[R] (B × ⨁ j, D j)) :
    ∃ (I₀ : Finset I) (J₀ : Finset J) (Y Z : Submodule R (⨁ i : I₀, C i)),
      IsCompl Y Z ∧ Nonempty ((A × Y) ≃ₗ[R] (B × ⨁ j : J₀, D j)) := by
  classical
  let M := A × ⨁ i, C i
  let A' : Submodule R M := LinearMap.range (prodDirectSumInclLeft R A C)
  let C' : I → Submodule R M := fun i ↦ LinearMap.range (prodDirectSumInclRight R A C i)
  let B₀ : Submodule R (B × ⨁ j, D j) := LinearMap.range (prodDirectSumInclLeft R B D)
  let D₀ : J → Submodule R (B × ⨁ j, D j) :=
    fun j ↦ LinearMap.range (prodDirectSumInclRight R B D j)
  let B' : Submodule R M := B₀.map e.symm.toLinearMap
  let D' : J → Submodule R M := fun j ↦ (D₀ j).map e.symm.toLinearMap
  have hAC : IsCompl A' (⨆ i, C' i) ∧ iSupIndep C' :=
    isCompl_and_iSupIndep_prodDirectSum
  have hBD₀ : IsCompl B₀ (⨆ j, D₀ j) ∧ iSupIndep D₀ :=
    isCompl_and_iSupIndep_prodDirectSum
  let iso : Submodule R (B × ⨁ j, D j) ≃o Submodule R M :=
    Submodule.orderIsoMapComap e.symm
  have hB' : IsCompl B' (⨆ j, D' j) := by
    have h1 : IsCompl (iso B₀) (iso (⨆ j, D₀ j)) :=
      (iso.isCompl_iff).mp hBD₀.1
    simpa only [iso, Submodule.orderIsoMapComap_apply, Submodule.map_iSup] using h1
  have hD' : iSupIndep D' := by
    simpa only [iso, Function.comp_def, Submodule.orderIsoMapComap_apply] using
      hBD₀.2.map_orderIso iso
  let eA : A ≃ₗ[R] A' :=
    LinearEquiv.ofInjective (prodDirectSumInclLeft R A C) fun _ _ h ↦ (Prod.mk.inj h).1
  let eB : B ≃ₗ[R] B' :=
    (LinearEquiv.ofInjective (prodDirectSumInclLeft R B D) fun _ _ h ↦ (Prod.mk.inj h).1).trans
      (Submodule.equivMapOfInjective e.symm.toLinearMap e.symm.injective B₀)
  let eD (j : J) : D j ≃ₗ[R] D' j :=
    (LinearEquiv.ofInjective (prodDirectSumInclRight R B D j)
      (fun _ _ h ↦ DirectSum.of_injective j (Prod.mk.inj h).2)).trans
      (Submodule.equivMapOfInjective e.symm.toLinearMap e.symm.injective (D₀ j))
  have : Module.IsDuallySlender R A' :=
    (Module.IsDuallySlender.congr eA).mp inferInstance
  have : Module.IsDuallySlender R B' :=
    (Module.IsDuallySlender.congr eB).mp inferInstance
  have : ∀ j, Module.IsDuallySlender R (D' j) :=
    fun j ↦ (Module.IsDuallySlender.congr (eD j)).mp inferInstance
  obtain ⟨I₀, J₀, Y₀, Z₀, hYZ_disj, hYZ_sup, hAY_disj, hAY_eq⟩ :=
    exists_finset_directSummand_of_isDuallySlender hAC.1 hAC.2 hB' hD'
  let X₀ : Submodule R M := ⨆ i ∈ I₀, C' i
  let eX : (⨁ i : I₀, C i) ≃ₗ[R] X₀ := finsetDirectSumEquivBiSup I₀
  let Y : Submodule R (⨁ i : I₀, C i) :=
    (Y₀.comap X₀.subtype).map eX.symm.toLinearMap
  let Z : Submodule R (⨁ i : I₀, C i) :=
    (Z₀.comap X₀.subtype).map eX.symm.toLinearMap
  have hY₀le : Y₀ ≤ X₀ := by
    change Y₀ ≤ ⨆ i ∈ I₀, C' i
    rw [← hYZ_sup]
    exact le_sup_left
  have hZ₀le : Z₀ ≤ X₀ := by
    change Z₀ ≤ ⨆ i ∈ I₀, C' i
    rw [← hYZ_sup]
    exact le_sup_right
  have hcompl_sub : IsCompl (Y₀.comap X₀.subtype) (Z₀.comap X₀.subtype) := by
    constructor
    · rw [disjoint_iff]
      refine le_antisymm ?_ bot_le
      intro x ⟨hxY, hxZ⟩
      have h0 : (x : M) = 0 := Submodule.disjoint_def.mp hYZ_disj x.1 hxY hxZ
      exact Subtype.ext h0
    · rw [codisjoint_iff]
      refine Submodule.eq_top_iff'.mpr fun ⟨x, hx⟩ ↦ ?_
      have hx' : x ∈ Y₀ ⊔ Z₀ := hYZ_sup.symm ▸ hx
      rcases Submodule.mem_sup.mp hx' with ⟨y, hy, z, hz, rfl⟩
      have hdecomp : (⟨y + z, hx⟩ : X₀) = ⟨y, hY₀le hy⟩ + ⟨z, hZ₀le hz⟩ := rfl
      rw [hdecomp]
      exact Submodule.add_mem_sup hy hz
  have hYZ_compl : IsCompl Y Z :=
    ((Submodule.orderIsoMapComap eX.symm).isCompl_iff).mp hcompl_sub
  let eY : Y ≃ₗ[R] Y₀ :=
    (Submodule.equivMapOfInjective eX.symm.toLinearMap eX.symm.injective
      (Y₀.comap X₀.subtype)).symm.trans
      ((Submodule.equivMapOfInjective X₀.subtype X₀.injective_subtype
        (Y₀.comap X₀.subtype)).trans
        (LinearEquiv.ofEq _ _ (by rw [Submodule.map_comap_subtype, inf_of_le_right hY₀le])))
  let DJ₀ : Submodule R (B × ⨁ j, D j) := ⨆ j ∈ J₀, D₀ j
  let DJ' : Submodule R M := ⨆ j ∈ J₀, D' j
  have hDJ'_eq : DJ' = DJ₀.map e.symm.toLinearMap := by
    simp [DJ', DJ₀, D', Submodule.map_iSup]
  have hB'DJ' : Disjoint B' DJ' :=
    hB'.disjoint.mono_right (iSup₂_le fun j _ ↦ le_iSup D' j)
  let eDsum : (⨁ j : J₀, D j) ≃ₗ[R] DJ' :=
    (finsetDirectSumEquivBiSup J₀).trans
      ((Submodule.equivMapOfInjective e.symm.toLinearMap e.symm.injective DJ₀).trans
        (LinearEquiv.ofEq _ _ hDJ'_eq.symm))
  let eFin : (A × Y) ≃ₗ[R] (B × ⨁ j : J₀, D j) :=
    (LinearEquiv.prodCongr eA eY).trans
      ((prodSubmoduleEquivSup hAY_disj).trans
        ((LinearEquiv.ofEq _ _ hAY_eq).trans
          ((prodSubmoduleEquivSup hB'DJ').symm.trans
            (LinearEquiv.prodCongr eB.symm eDsum.symm))))
  exact ⟨I₀, J₀, Y, Z, hYZ_compl, ⟨eFin⟩⟩

/-- Finitely generated external direct-sum corollary: given an `R`-linear equivalence
`(A × ⨁ i, C i) ≃ₗ[R] (B × ⨁ j, D j)` where `A`, `B`, and each `D j` are finitely generated (with
no finiteness assumption on the `C i`), there exist finite subsets `I₀ : Finset I`, `J₀ : Finset J`,
and complementary submodules `Y`, `Z` of `⨁ i : I₀, C i` such that
`(A × Y) ≃ₗ[R] (B × ⨁ j : J₀, D j)`. -/
theorem exists_finset_directSummand_linearEquiv_of_finite
    {R : Type u} {A : Type uA} {B : Type uB} {I : Type uI} {J : Type uJ}
    {C : I → Type uC} {D : J → Type uD}
    [Ring R]
    [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B]
    [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]
    [∀ j, AddCommGroup (D j)] [∀ j, Module R (D j)]
    [Module.Finite R A] [Module.Finite R B] [∀ j, Module.Finite R (D j)]
    (e : (A × ⨁ i, C i) ≃ₗ[R] (B × ⨁ j, D j)) :
    ∃ (I₀ : Finset I) (J₀ : Finset J) (Y Z : Submodule R (⨁ i : I₀, C i)),
      IsCompl Y Z ∧ Nonempty ((A × Y) ≃ₗ[R] (B × ⨁ j : J₀, D j)) :=
  exists_finset_directSummand_linearEquiv_of_isDuallySlender e

/-- Concrete witness over `ℤ` with countably infinite index sets `I = ℕ` and `J = ℕ` satisfying
all hypotheses of `exists_finset_directSummand_linearEquiv_of_finite` with non-finitely-generated
summands `C _ = ⨁ _ : ℕ, ℤ` and finitely generated summands `D _ = ℤ`, confirming that no
finiteness assumption on `C` is required. -/
theorem exists_finset_directSummand_non_fg_summand_witness :
    ¬ Module.Finite ℤ (⨁ _ : ℕ, ℤ) ∧
    Module.Finite ℤ ℤ ∧
    Nonempty ((ℤ × ⨁ _ : ℕ, ⨁ _ : ℕ, ℤ) ≃ₗ[ℤ] (ℤ × ⨁ _ : ℕ, ℤ)) ∧
    ∃ (I₀ J₀ : Finset ℕ) (Y Z : Submodule ℤ (⨁ _ : I₀, ⨁ _ : ℕ, ℤ)),
      IsCompl Y Z ∧ Nonempty ((ℤ × Y) ≃ₗ[ℤ] (ℤ × ⨁ _ : J₀, ℤ)) := by
  let toFun : (⨁ _ : ℕ, ⨁ _ : ℕ, ℤ) →ₗ[ℤ] (⨁ _ : ℕ, ℤ) :=
    DirectSum.toModule ℤ ℕ (⨁ _ : ℕ, ℤ) fun i ↦
      DirectSum.toModule ℤ ℕ (⨁ _ : ℕ, ℤ) fun j ↦
        DirectSum.lof ℤ ℕ (fun _ ↦ ℤ) (Nat.pairEquiv (i, j))
  let invFun : (⨁ _ : ℕ, ℤ) →ₗ[ℤ] (⨁ _ : ℕ, ⨁ _ : ℕ, ℤ) :=
    DirectSum.toModule ℤ ℕ (⨁ _ : ℕ, ⨁ _ : ℕ, ℤ) fun k ↦
      (DirectSum.lof ℤ ℕ (fun _ ↦ ⨁ _ : ℕ, ℤ) (Nat.pairEquiv.symm k).1).comp
        (DirectSum.lof ℤ ℕ (fun _ ↦ ℤ) (Nat.pairEquiv.symm k).2)
  let eDouble : (⨁ _ : ℕ, ⨁ _ : ℕ, ℤ) ≃ₗ[ℤ] (⨁ _ : ℕ, ℤ) :=
    { toFun := toFun
      invFun := invFun
      map_add' := map_add toFun
      map_smul' := map_smul toFun
      left_inv := fun x ↦ by
        induction x using DirectSum.induction_on with
        | zero => simp
        | of i y =>
          rw [← DirectSum.lof_eq_of ℤ (M := fun _ : ℕ ↦ ⨁ _ : ℕ, ℤ)]
          induction y using DirectSum.induction_on with
          | zero => simp
          | of j c =>
            rw [← DirectSum.lof_eq_of ℤ (M := fun _ : ℕ ↦ ℤ)]
            simp only [toFun, invFun, DirectSum.toModule_lof, LinearMap.comp_apply,
              Nat.pairEquiv.symm_apply_apply]
          | add y₁ y₂ hy₁ hy₂ =>
            simp only [map_add, hy₁, hy₂]
        | add x₁ x₂ hx₁ hx₂ =>
          simp only [map_add, hx₁, hx₂]
      right_inv := fun z ↦ by
        induction z using DirectSum.induction_on with
        | zero => simp
        | of k c =>
          rw [← DirectSum.lof_eq_of ℤ (M := fun _ : ℕ ↦ ℤ)]
          simp only [toFun, invFun, DirectSum.toModule_lof, LinearMap.comp_apply,
            Nat.pairEquiv.apply_symm_apply]
        | add z₁ z₂ hz₁ hz₂ =>
          simp only [map_add, hz₁, hz₂] }
  let e : (ℤ × ⨁ _ : ℕ, ⨁ _ : ℕ, ℤ) ≃ₗ[ℤ] (ℤ × ⨁ _ : ℕ, ℤ) :=
    LinearEquiv.prodCongr (LinearEquiv.refl ℤ ℤ) eDouble
  have hC_not_fg : ¬ Module.Finite ℤ (⨁ _ : ℕ, ℤ) := fun _ ↦
    Module.not_isDuallySlender_directSum_nat ℤ inferInstance
  exact ⟨hC_not_fg, inferInstance, ⟨e⟩, exists_finset_directSummand_linearEquiv_of_finite e⟩

end ExternalMain

/-! ### 5. Nazemian's question -/

section Nazemian

universe u v₁ v₂

/-- Affirmative answer to Nazemian's question: if `Q` and `P` are finitely generated `R`-modules
such that every direct summand of `Fin a → P` is isomorphic to `Fin b → P` for some `b : ℕ`, and
`(Fin m → Q) × (⨁ _ : ℕ, P) ≃ₗ[R] (Fin n → Q) × (⨁ _ : ℕ, P)`, then there exist `k l : ℕ` with
`(Fin m → Q) × (Fin k → P) ≃ₗ[R] (Fin n → Q) × (Fin l → P)`. -/
theorem exists_fin_power_linearEquiv_of_directSum_nat
    {R : Type u} {Q : Type v₁} {P : Type v₂}
    [Ring R] [AddCommGroup Q] [Module R Q] [AddCommGroup P] [Module R P]
    [Module.Finite R Q] [Module.Finite R P]
    (hP : ∀ (a : ℕ) (Y Z : Submodule R (Fin a → P)),
      IsCompl Y Z → ∃ b : ℕ, Nonempty (Y ≃ₗ[R] (Fin b → P)))
    {m n : ℕ}
    (hiso : Nonempty (((Fin m → Q) × ⨁ _ : ℕ, P) ≃ₗ[R] ((Fin n → Q) × ⨁ _ : ℕ, P))) :
    ∃ k l : ℕ, Nonempty (((Fin m → Q) × (Fin k → P)) ≃ₗ[R] ((Fin n → Q) × (Fin l → P))) := by
  classical
  obtain ⟨e⟩ := hiso
  obtain ⟨I₀, J₀, Y, Z, hYZ, ⟨eFin⟩⟩ :=
    exists_finset_directSummand_linearEquiv_of_finite e
  let eI : (⨁ _ : I₀, P) ≃ₗ[R] (Fin I₀.card → P) :=
    (DirectSum.linearEquivFunOnFintype R (↥I₀) (fun _ ↦ P)).trans
      (LinearEquiv.funCongrLeft R P (Fintype.equivFinOfCardEq (Fintype.card_coe I₀)).symm)
  let eJ : (⨁ _ : J₀, P) ≃ₗ[R] (Fin J₀.card → P) :=
    (DirectSum.linearEquivFunOnFintype R (↥J₀) (fun _ ↦ P)).trans
      (LinearEquiv.funCongrLeft R P (Fintype.equivFinOfCardEq (Fintype.card_coe J₀)).symm)
  let Y' : Submodule R (Fin I₀.card → P) := Y.map eI.toLinearMap
  let Z' : Submodule R (Fin I₀.card → P) := Z.map eI.toLinearMap
  have hY'Z' : IsCompl Y' Z' :=
    ((Submodule.orderIsoMapComap eI).isCompl_iff).mp hYZ
  obtain ⟨k, ⟨ek⟩⟩ := hP I₀.card Y' Z' hY'Z'
  let eY : Y ≃ₗ[R] (Fin k → P) :=
    (Submodule.equivMapOfInjective eI.toLinearMap eI.injective Y).trans ek
  let eOut : ((Fin m → Q) × (Fin k → P)) ≃ₗ[R] ((Fin n → Q) × (Fin J₀.card → P)) :=
    (LinearEquiv.prodCongr (LinearEquiv.refl R _) eY.symm).trans
      (eFin.trans (LinearEquiv.prodCongr (LinearEquiv.refl R _) eJ))
  exact ⟨k, J₀.card, ⟨eOut⟩⟩

/-- Concrete nontrivial witness over `ℚ` confirming that all hypotheses of
`exists_fin_power_linearEquiv_of_directSum_nat` are jointly satisfiable (with `Q = ℚ`, `P = ℚ`,
`m = 1`, `n = 2`). -/
theorem exists_fin_power_linearEquiv_of_directSum_nat_witness :
    (∀ (a : ℕ) (Y Z : Submodule ℚ (Fin a → ℚ)),
      IsCompl Y Z → ∃ b : ℕ, Nonempty (Y ≃ₗ[ℚ] (Fin b → ℚ))) ∧
    Nonempty (((Fin 1 → ℚ) × ⨁ _ : ℕ, ℚ) ≃ₗ[ℚ] ((Fin 2 → ℚ) × ⨁ _ : ℕ, ℚ)) ∧
    ∃ k l : ℕ, Nonempty (((Fin 1 → ℚ) × (Fin k → ℚ)) ≃ₗ[ℚ] ((Fin 2 → ℚ) × (Fin l → ℚ))) := by
  have hP : ∀ (a : ℕ) (Y Z : Submodule ℚ (Fin a → ℚ)),
      IsCompl Y Z → ∃ b : ℕ, Nonempty (Y ≃ₗ[ℚ] (Fin b → ℚ)) := fun a Y _ _ ↦ by
    refine ⟨Module.finrank ℚ Y, ⟨?_⟩⟩
    exact (Module.finBasis ℚ Y).equivFun
  let eOptNat : Option ℕ ≃ ℕ :=
    { toFun := fun o ↦ Option.elim o 0 Nat.succ
      invFun := fun n ↦ match n with | 0 => none | k + 1 => some k
      left_inv := fun o ↦ by cases o <;> rfl
      right_inv := fun n ↦ by cases n <;> rfl }
  let eNat : (ℚ × ⨁ _ : ℕ, ℚ) ≃ₗ[ℚ] (⨁ _ : ℕ, ℚ) :=
    (DirectSum.lequivProdDirectSum (R := ℚ) (α := fun _ : Option ℕ ↦ ℚ)).symm.trans
      (DirectSum.lequivCongrLeft ℚ eOptNat)
  let eFin1 : (Fin 1 → ℚ) ≃ₗ[ℚ] ℚ := LinearEquiv.funUnique (Fin 1) ℚ ℚ
  let eFin2 : (Fin 2 → ℚ) ≃ₗ[ℚ] (ℚ × ℚ) :=
    { toFun := fun f ↦ (f 0, f 1)
      invFun := fun p i ↦ if i = 0 then p.1 else p.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun f ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let eProdAssoc : ((ℚ × ℚ) × ⨁ _ : ℕ, ℚ) ≃ₗ[ℚ] (ℚ × (ℚ × ⨁ _ : ℕ, ℚ)) :=
    LinearEquiv.prodAssoc ℚ ℚ ℚ (⨁ _ : ℕ, ℚ)
  let eIso : ((Fin 1 → ℚ) × ⨁ _ : ℕ, ℚ) ≃ₗ[ℚ] ((Fin 2 → ℚ) × ⨁ _ : ℕ, ℚ) :=
    (LinearEquiv.prodCongr eFin1 (LinearEquiv.refl ℚ _)).trans
      ((LinearEquiv.prodCongr (LinearEquiv.refl ℚ ℚ) eNat.symm).trans
        (eProdAssoc.symm.trans
          (LinearEquiv.prodCongr eFin2.symm (LinearEquiv.refl ℚ _))))
  exact ⟨hP, ⟨eIso⟩, exists_fin_power_linearEquiv_of_directSum_nat hP ⟨eIso⟩⟩

end Nazemian

end Papers.arxiv_2208_06511
