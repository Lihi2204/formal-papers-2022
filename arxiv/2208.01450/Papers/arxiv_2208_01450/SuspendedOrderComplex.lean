module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saugata Basu, Negin Karisani, Laxmi Parida,
   "Sequents, barcodes, and homology", arXiv:2208.01450, https://arxiv.org/abs/2208.01450.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01450.PosetSuspension
public import Mathlib.AlgebraicTopology.SimplicialSet.Subdivision
public import Mathlib.CategoryTheory.Category.Preorder

import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Types.Colimits

/-!
# Suspended Order Complex of a Poset

This module formalizes under standard Lean axioms the top-down chain suspension diagram
`suspendedChainFunctor`, the suspended order complex $\widetilde{\Delta}(P)$ of a partially ordered
set $P$, its functoriality along order-embeddings, the canonical bijection between its
$0$-simplices and $P$, its levelwise finiteness on finite posets, its barycentric subdivision, and
the induced simplicial-set filtration $\widetilde{\Delta}(\mathcal{F})$, following Section 3 of
`arXiv:2208.01450v1` (`main.tex` lines 1137–1173).

## Main declarations

* `Papers.«arxiv-2208.01450».PosetChain`, `Papers.«arxiv-2208.01450».topDownSuspList`,
  `Papers.«arxiv-2208.01450».topDownSuspSublistMap`,
  `Papers.«arxiv-2208.01450».suspendedChainFunctor`,
  `Papers.«arxiv-2208.01450».suspendedOrderComplexPoset`:
  the top-down iterated chain suspension diagram and colimit simplicial set $\widetilde{\Delta}(P)$.
* `Papers.«arxiv-2208.01450».suspendedOrderComplexMapOfOrderEmbedding`,
  `Papers.«arxiv-2208.01450».suspendedOrderComplex`,
  `Papers.«arxiv-2208.01450».suspendedOrderComplexSubsetMap`:
  functoriality along order-embeddings and subposet inclusions.
* `Papers.«arxiv-2208.01450».suspendedOrderComplexPoset_zero_equiv`,
  `Papers.«arxiv-2208.01450».suspendedOrderComplexSubdivision`,
  `Papers.«arxiv-2208.01450».suspendedFiltrationFunctor`:
  the canonical $0$-simplex bijection $(\widetilde{\Delta}(P))_0 \simeq P$, the barycentric
  subdivision realizing $\widetilde{\Delta}(P)$ as a simplicial complex, and the filtration functor
  $\widetilde{\Delta}(\mathcal{F})$.

## Source correspondence

* Section 3, Definition 3.2 (`main.tex` lines 1137–1173):
  `PosetChain`, `topDownSuspList`, `suspendedChainFunctor`, `suspendedOrderComplexPoset`,
  `suspendedOrderComplex`, `suspendedOrderComplexPoset_zero_equiv`,
  `suspendedOrderComplexSubdivision`, `suspendedFiltrationFunctor`.
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory ConcreteCategory
open scoped Simplicial

namespace Papers.arxiv_2208_01450

/-! ### 1. Top-down chain suspension and $\widetilde{\Delta}(P)$ -/

/-- Type of nonempty finite chains in a partially ordered set `P`. -/
abbrev PosetChain (P : Type) [PartialOrder P] : Type :=
  PartialOrder.NonemptyFiniteChains P

/-- Top-down iterated suspension on a strict chain `[x₀, x₁, ..., xₘ]` (`x₀ < x₁ < ... < xₘ`):
* `topDownSuspList [] = ⊥_ SSet.{0}`,
* `topDownSuspList [x₀] = Δ[0]`,
* `topDownSuspList (x :: b :: xs) = suspPlus.obj (topDownSuspList (b :: xs))`. -/
@[expose]
noncomputable def topDownSuspList {α : Type} : List α → SSet.{0}
  | [] => ⊥_ SSet.{0}
  | [_] => (Δ[0] : SSet.{0})
  | _ :: b :: xs => suspPlus.obj (topDownSuspList (b :: xs))

@[simp]
theorem topDownSuspList_nil {α : Type} :
    topDownSuspList ([] : List α) = ⊥_ SSet.{0} :=
  rfl

@[simp]
theorem topDownSuspList_singleton {α : Type} (a : α) :
    topDownSuspList [a] = (Δ[0] : SSet.{0}) :=
  rfl

@[simp]
theorem topDownSuspList_cons_cons {α : Type} (a b : α) (xs : List α) :
    topDownSuspList (a :: b :: xs) = suspPlus.obj (topDownSuspList (b :: xs)) :=
  rfl

/-- `topDownSuspList` depends only on the length of the list, so mapping by `f` preserves the
resulting simplicial set up to equality. -/
theorem topDownSuspList_map {α β : Type} (f : α → β) :
    ∀ l : List α, topDownSuspList (l.map f) = topDownSuspList l
  | [] => rfl
  | [_] => rfl
  | _ :: b :: ys => congrArg suspPlus.obj (topDownSuspList_map f (b :: ys))

/-- Canonical morphism `topDownSuspList l₁ ⟶ topDownSuspList l₂` induced by a sublist witness
`h : List.Sublist l₁ l₂` when `l₁ ≠ []`, defined by structural recursion on `l₂` using
`Classical.propDecidable`:
* if `l₂ = []` or `l₁ = []`, unreachable by `h` / `hne`;
* if `l₂ = [b]`, `l₁ = [b]`, identity on `Δ[0]`;
* if `l₂ = b :: d :: xs` and `List.Sublist l₁ (d :: xs)`, compose the recursive morphism
  `topDownSuspList l₁ ⟶ topDownSuspList (d :: xs)` with `suspPlusEquator.app`;
* otherwise `l₁ = b :: ys` with `List.Sublist ys (d :: xs)`: if `ys = []`, use `suspPlusApex`; if
  `ys = c :: ys'`, apply `suspPlus.map` to the recursive morphism. -/
@[expose]
noncomputable def topDownSuspSublistMap {α : Type} :
    ∀ (l₁ l₂ : List α), List.Sublist l₁ l₂ → l₁ ≠ [] → (topDownSuspList l₁ ⟶ topDownSuspList l₂)
  | [], _, _, hne => absurd rfl hne
  | _, [], h, hne => absurd (List.eq_nil_of_sublist_nil h) hne
  | [_], [_], _, _ => 𝟙 (Δ[0] : SSet.{0})
  | _ :: _ :: _, [_], h, _ => by
    exfalso
    cases h with
    | cons _ h' => exact List.cons_ne_nil _ _ (List.eq_nil_of_sublist_nil h')
    | cons_cons _ h' => exact List.cons_ne_nil _ _ (List.eq_nil_of_sublist_nil h')
  | l₁, b :: d :: xs, h, hne => by
    classical
    by_cases htail : List.Sublist l₁ (d :: xs)
    · exact topDownSuspSublistMap l₁ (d :: xs) htail hne ≫
        suspPlusEquator.app (topDownSuspList (d :: xs))
    · have hcons : ∃ ys, l₁ = b :: ys ∧ List.Sublist ys (d :: xs) := by
        cases h with
        | cons _ h' => exact absurd h' htail
        | cons_cons _ h' => exact ⟨_, rfl, h'⟩
      cases l₁ with
      | nil => exact absurd rfl hne
      | cons a ys =>
        have hy : List.Sublist ys (d :: xs) := by
          rcases hcons with ⟨_, hEq, hy⟩
          exact List.tail_eq_of_cons_eq hEq ▸ hy
        cases ys with
        | nil => exact suspPlusApex (topDownSuspList (d :: xs))
        | cons c ys' =>
          exact suspPlus.map (topDownSuspSublistMap (c :: ys') (d :: xs) hy
            (List.cons_ne_nil c ys'))

/-- Two sublist witnesses between nodup lists are equal (`Subsingleton (List.Sublist l₁ l₂)` when
`l₂.Nodup`), so `topDownSuspSublistMap` is proof-irrelevant on nodup chains. -/
theorem sublist_eq_of_nodup {α : Type} :
    ∀ {l₁ l₂ : List α} (_ : l₂.Nodup) (h₁ h₂ : List.Sublist l₁ l₂), h₁ = h₂
  | _, [], _, .slnil, .slnil => rfl
  | _, _ :: _, hnd, .cons _ h₁, .cons _ h₂ =>
    congrArg _ (sublist_eq_of_nodup (List.nodup_cons.mp hnd).2 h₁ h₂)
  | _, _ :: _, hnd, .cons_cons _ h₁, .cons_cons _ h₂ =>
    congrArg _ (sublist_eq_of_nodup (List.nodup_cons.mp hnd).2 h₁ h₂)
  | _, _ :: _, hnd, .cons _ h₁, .cons_cons _ _ =>
    absurd (h₁.subset List.mem_cons_self) (List.nodup_cons.mp hnd).1
  | _, _ :: _, hnd, .cons_cons _ _, .cons _ h₂ =>
    absurd (h₂.subset List.mem_cons_self) (List.nodup_cons.mp hnd).1

/-- Reduction of `topDownSuspSublistMap` when `l₁` is already a sublist of the tail `d :: xs`. -/
theorem topDownSuspSublistMap_cons_of_sublist {α : Type} {l₁ : List α} {b d : α} {xs : List α}
    (h : List.Sublist l₁ (b :: d :: xs)) (htail : List.Sublist l₁ (d :: xs)) (hne : l₁ ≠ []) :
    topDownSuspSublistMap l₁ (b :: d :: xs) h hne =
      topDownSuspSublistMap l₁ (d :: xs) htail hne ≫
        suspPlusEquator.app (topDownSuspList (d :: xs)) := by
  classical
  rcases List.exists_cons_of_ne_nil hne with ⟨a, ys, rfl⟩
  cases ys <;> { dsimp [topDownSuspSublistMap]; simp [htail] }

/-- Reduction of `topDownSuspSublistMap` on a singleton head `[a]` of `a :: d :: xs`. -/
theorem topDownSuspSublistMap_singleton_cons_cons {α : Type} {a d : α} {xs : List α}
    (h : List.Sublist [a] (a :: d :: xs)) (hne : ¬ List.Sublist [a] (d :: xs)) :
    topDownSuspSublistMap [a] (a :: d :: xs) h (List.cons_ne_nil a []) =
      suspPlusApex (topDownSuspList (d :: xs)) := by
  classical
  dsimp [topDownSuspSublistMap]; simp [hne]

/-- Reduction of `topDownSuspSublistMap` when both lists share the head `a` and have nonempty
tails. -/
theorem topDownSuspSublistMap_cons_cons_of_not_sublist {α : Type} {a c d : α}
    {ys xs : List α} (h : List.Sublist (a :: c :: ys) (a :: d :: xs))
    (htail : List.Sublist (c :: ys) (d :: xs)) (hne : ¬ List.Sublist (a :: c :: ys) (d :: xs)) :
    topDownSuspSublistMap (a :: c :: ys) (a :: d :: xs) h (List.cons_ne_nil a (c :: ys)) =
      suspPlus.map (topDownSuspSublistMap (c :: ys) (d :: xs) htail (List.cons_ne_nil c ys)) := by
  classical
  dsimp [topDownSuspSublistMap]; simp [hne]

/-- Proof irrelevance of `topDownSuspSublistMap` in both the sublist and nonemptiness witnesses. -/
theorem topDownSuspSublistMap_proof_irrel {α : Type} :
    ∀ (l₁ l₂ : List α) (h₁ h₂ : List.Sublist l₁ l₂) (hne₁ hne₂ : l₁ ≠ []),
      topDownSuspSublistMap l₁ l₂ h₁ hne₁ = topDownSuspSublistMap l₁ l₂ h₂ hne₂
  | [], _, _, _, hne₁, _ => absurd rfl hne₁
  | _, [], h₁, _, hne₁, _ => absurd (List.eq_nil_of_sublist_nil h₁) hne₁
  | [_], [_], _, _, _, _ => rfl
  | _ :: _ :: _, [_], h₁, _, _, _ => by
    cases h₁ with
    | cons _ h' => exact absurd (List.eq_nil_of_sublist_nil h') (List.cons_ne_nil _ _)
    | cons_cons _ h' => exact absurd (List.eq_nil_of_sublist_nil h') (List.cons_ne_nil _ _)
  | a :: ys, b :: d :: xs, h₁, h₂, hne₁, hne₂ => by
    classical
    by_cases htail : List.Sublist (a :: ys) (d :: xs)
    · exact (topDownSuspSublistMap_cons_of_sublist h₁ htail hne₁).trans
        ((congrArg (· ≫ _) (topDownSuspSublistMap_proof_irrel (a :: ys) (d :: xs)
          htail htail hne₁ hne₂)).trans
          (topDownSuspSublistMap_cons_of_sublist h₂ htail hne₂).symm)
    · have hcons₁ : a = b ∧ List.Sublist ys (d :: xs) := by
        cases h₁ with
        | cons _ h' => exact absurd h' htail
        | cons_cons _ h' => exact ⟨rfl, h'⟩
      rcases hcons₁ with ⟨rfl, hy₁⟩
      cases ys with
      | nil =>
        exact (topDownSuspSublistMap_singleton_cons_cons h₁ htail).trans
          (topDownSuspSublistMap_singleton_cons_cons h₂ htail).symm
      | cons c ys'' =>
        have hy₂ : List.Sublist (c :: ys'') (d :: xs) := by
          cases h₂ with
          | cons _ h' => exact absurd h' htail
          | cons_cons _ h' => exact h'
        exact (topDownSuspSublistMap_cons_cons_of_not_sublist h₁ hy₁ htail).trans
          ((congrArg suspPlus.map (topDownSuspSublistMap_proof_irrel (c :: ys'') (d :: xs)
            hy₁ hy₂ _ _)).trans
            (topDownSuspSublistMap_cons_cons_of_not_sublist h₂ hy₂ htail).symm)

/-- Identity law for `topDownSuspSublistMap`. -/
theorem topDownSuspSublistMap_refl {α : Type} :
    ∀ (l : List α) (hne : l ≠ []), topDownSuspSublistMap l l (List.Sublist.refl l) hne = 𝟙 _
  | [], hne => absurd rfl hne
  | [_], _ => rfl
  | a :: b :: xs, _ => by
    have hnot : ¬ List.Sublist (a :: b :: xs) (b :: xs) := fun h ↦ by
      have hl := h.length_le
      simp only [List.length_cons] at hl
      omega
    rw [topDownSuspSublistMap_cons_cons_of_not_sublist (List.Sublist.refl (a :: b :: xs))
      (List.Sublist.refl (b :: xs)) hnot,
      topDownSuspSublistMap_refl (b :: xs) (List.cons_ne_nil b xs), suspPlus.map_id]
    rfl

/-- Composition law for `topDownSuspSublistMap` on nodup chains. -/
theorem topDownSuspSublistMap_trans {α : Type} :
    ∀ {l₁ l₂ l₃ : List α} (_ : l₃.Nodup)
      (h₁₂ : List.Sublist l₁ l₂) (h₂₃ : List.Sublist l₂ l₃) (hne₁ : l₁ ≠ []),
      topDownSuspSublistMap l₁ l₃ (h₁₂.trans h₂₃) hne₁ =
        topDownSuspSublistMap l₁ l₂ h₁₂ hne₁ ≫
          topDownSuspSublistMap l₂ l₃ h₂₃
            (fun h0 ↦ hne₁ (List.eq_nil_of_sublist_nil (h0 ▸ h₁₂))) := by
  intro l₁ l₂ l₃
  induction l₃ generalizing l₁ l₂ with
  | nil =>
    intro _ h₁₂ h₂₃ hne₁
    exact absurd (List.eq_nil_of_sublist_nil (h₁₂.trans h₂₃)) hne₁
  | cons x xs ih =>
    intro hnd₃ h₁₂ h₂₃ hne₁
    rcases List.nodup_cons.mp hnd₃ with ⟨hx_not, hnd_xs⟩
    cases xs with
    | nil =>
      have h₂_eq : l₂ = [x] := by
        cases h₂₃ with
        | cons _ h' => exact absurd (List.eq_nil_of_sublist_nil (h₁₂.trans h')) hne₁
        | cons_cons _ h' => cases h'; rfl
      subst h₂_eq
      have h₁_eq : l₁ = [x] := by
        cases h₁₂ with
        | cons _ h'' => exact absurd (List.eq_nil_of_sublist_nil h'') hne₁
        | cons_cons _ h'' => cases h''; rfl
      subst h₁_eq
      change 𝟙 (Δ[0] : SSet.{0}) = 𝟙 (Δ[0] : SSet.{0}) ≫ 𝟙 (Δ[0] : SSet.{0})
      simp
    | cons d xs' =>
      classical
      have hne₂ : l₂ ≠ [] := fun h0 ↦ hne₁ (List.eq_nil_of_sublist_nil (h0 ▸ h₁₂))
      by_cases htail₁ : List.Sublist l₁ (d :: xs')
      · rw [topDownSuspSublistMap_cons_of_sublist (h₁₂.trans h₂₃) htail₁ hne₁]
        by_cases htail₂ : List.Sublist l₂ (d :: xs')
        · rw [topDownSuspSublistMap_cons_of_sublist h₂₃ htail₂ hne₂,
            ih hnd_xs h₁₂ htail₂ hne₁, Category.assoc]
          exact congrArg (fun f ↦ f ≫ (topDownSuspSublistMap l₂ (d :: xs') htail₂ hne₂ ≫
            suspPlusEquator.app (topDownSuspList (d :: xs'))))
            (topDownSuspSublistMap_proof_irrel _ _ _ _ _ _)
        · have hcons₂ : ∃ ys₂, l₂ = x :: ys₂ ∧ List.Sublist ys₂ (d :: xs') := by
            cases h₂₃ with
            | cons _ h' => exact absurd h' htail₂
            | cons_cons _ h' => exact ⟨_, rfl, h'⟩
          rcases hcons₂ with ⟨ys₂, rfl, hy₂⟩
          have h₁₂_tail : List.Sublist l₁ ys₂ := by
            cases h₁₂ with
            | cons _ h' => exact h'
            | cons_cons _ h' => exact absurd (htail₁.subset List.mem_cons_self) hx_not
          cases ys₂ with
          | nil => exact absurd (List.eq_nil_of_sublist_nil h₁₂_tail) hne₁
          | cons e ys₂' =>
            have h₂₃' : List.Sublist (x :: e :: ys₂') (x :: d :: xs') := .cons_cons x hy₂
            have hL1 := ih hnd_xs h₁₂_tail hy₂ hne₁
            have hR1 := topDownSuspSublistMap_cons_of_sublist h₁₂ h₁₂_tail hne₁
            have hR2 : topDownSuspSublistMap (x :: e :: ys₂') (x :: d :: xs') h₂₃ hne₂ =
                suspPlus.map (topDownSuspSublistMap (e :: ys₂') (d :: xs') hy₂
                  (List.cons_ne_nil e ys₂')) := by
              rw [topDownSuspSublistMap_proof_irrel (x :: e :: ys₂') (x :: d :: xs') h₂₃ h₂₃' _
                    (List.cons_ne_nil x _),
                topDownSuspSublistMap_cons_cons_of_not_sublist h₂₃' hy₂ htail₂]
            have hnat := (suspPlusEquator.naturality (topDownSuspSublistMap (e :: ys₂') (d :: xs')
              hy₂ (List.cons_ne_nil e ys₂'))).symm
            have hmid :
                (topDownSuspSublistMap l₁ (e :: ys₂') h₁₂_tail hne₁ ≫
                  topDownSuspSublistMap (e :: ys₂') (d :: xs') hy₂ (List.cons_ne_nil e ys₂')) ≫
                    suspPlusEquator.app (topDownSuspList (d :: xs')) =
                (topDownSuspSublistMap l₁ (e :: ys₂') h₁₂_tail hne₁ ≫
                  suspPlusEquator.app (topDownSuspList (e :: ys₂'))) ≫
                    suspPlus.map (topDownSuspSublistMap (e :: ys₂') (d :: xs') hy₂
                      (List.cons_ne_nil e ys₂')) :=
              (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hnat.symm).trans
                (Category.assoc _ _ _).symm)
            exact (congrArg (· ≫ suspPlusEquator.app (topDownSuspList (d :: xs')))
              ((topDownSuspSublistMap_proof_irrel _ _ _ _ _ _).trans hL1)).trans
              (hmid.trans (congrArg₂ (· ≫ ·) hR1 hR2).symm)
      · have h₂_not : ¬ List.Sublist l₂ (d :: xs') := fun hsub ↦ htail₁ (h₁₂.trans hsub)
        have hcons₁ : ∃ ys₁, l₁ = x :: ys₁ ∧ List.Sublist ys₁ (d :: xs') := by
          cases h₁₂.trans h₂₃ with
          | cons _ h' => exact absurd h' htail₁
          | cons_cons _ h' => exact ⟨_, rfl, h'⟩
        have hcons₂ : ∃ ys₂, l₂ = x :: ys₂ ∧ List.Sublist ys₂ (d :: xs') := by
          cases h₂₃ with
          | cons _ h' => exact absurd h' h₂_not
          | cons_cons _ h' => exact ⟨_, rfl, h'⟩
        rcases hcons₁ with ⟨ys₁, rfl, hy₁⟩
        rcases hcons₂ with ⟨ys₂, rfl, hy₂⟩
        have h₁₂_sub : List.Sublist ys₁ ys₂ := by
          cases h₁₂ with
          | cons _ h' => exact absurd (h'.trans hy₂) htail₁
          | cons_cons _ h' => exact h'
        have h₂₃' : List.Sublist (x :: ys₂) (x :: d :: xs') := .cons_cons x hy₂
        cases ys₁ with
        | nil =>
          rw [topDownSuspSublistMap_singleton_cons_cons (h₁₂.trans h₂₃) htail₁]
          cases ys₂ with
          | nil =>
            rw [topDownSuspSublistMap_proof_irrel [x] (x :: d :: xs') h₂₃ h₂₃' hne₂
                  (List.cons_ne_nil x []),
              topDownSuspSublistMap_singleton_cons_cons h₂₃' h₂_not]
            exact (Category.id_comp _).symm
          | cons e ys₂' =>
            have h₁₂' : List.Sublist [x] (x :: e :: ys₂') := .cons_cons x h₁₂_sub
            have hnot₁₂ : ¬ List.Sublist [x] (e :: ys₂') := fun h' ↦ htail₁ (h'.trans hy₂)
            rw [topDownSuspSublistMap_proof_irrel [x] (x :: e :: ys₂') h₁₂ h₁₂' hne₁
                  (List.cons_ne_nil x []),
              topDownSuspSublistMap_singleton_cons_cons h₁₂' hnot₁₂,
              topDownSuspSublistMap_proof_irrel (x :: e :: ys₂') (x :: d :: xs') h₂₃ h₂₃' hne₂
                  (List.cons_ne_nil x (e :: ys₂')),
              topDownSuspSublistMap_cons_cons_of_not_sublist h₂₃' hy₂ h₂_not]
            exact (suspPlusApex_naturality _).symm
        | cons c ys₁' =>
          cases ys₂ with
          | nil => exact absurd (List.eq_nil_of_sublist_nil h₁₂_sub) (List.cons_ne_nil c ys₁')
          | cons e ys₂' =>
            have h₁₂' : List.Sublist (x :: c :: ys₁') (x :: e :: ys₂') := .cons_cons x h₁₂_sub
            have hnot₁₂ : ¬ List.Sublist (x :: c :: ys₁') (e :: ys₂') :=
              fun h' ↦ htail₁ (h'.trans hy₂)
            have h₁₃' : List.Sublist (x :: c :: ys₁') (x :: d :: xs') :=
              .cons_cons x (h₁₂_sub.trans hy₂)
            rw [topDownSuspSublistMap_proof_irrel (x :: c :: ys₁') (x :: d :: xs')
                  (h₁₂.trans h₂₃) h₁₃' hne₁ (List.cons_ne_nil x (c :: ys₁')),
              topDownSuspSublistMap_cons_cons_of_not_sublist h₁₃' (h₁₂_sub.trans hy₂) htail₁,
              topDownSuspSublistMap_proof_irrel (x :: c :: ys₁') (x :: e :: ys₂') h₁₂ h₁₂' hne₁
                  (List.cons_ne_nil x (c :: ys₁')),
              topDownSuspSublistMap_cons_cons_of_not_sublist h₁₂' h₁₂_sub hnot₁₂,
              topDownSuspSublistMap_proof_irrel (x :: e :: ys₂') (x :: d :: xs') h₂₃ h₂₃' hne₂
                  (List.cons_ne_nil x (e :: ys₂')),
              topDownSuspSublistMap_cons_cons_of_not_sublist h₂₃' hy₂ h₂_not]
            change suspPlus.map (topDownSuspSublistMap (c :: ys₁') (d :: xs')
                (h₁₂_sub.trans hy₂) (List.cons_ne_nil c ys₁')) =
              suspPlus.map (topDownSuspSublistMap (c :: ys₁') (e :: ys₂') h₁₂_sub
                (List.cons_ne_nil c ys₁')) ≫
                suspPlus.map (topDownSuspSublistMap (e :: ys₂') (d :: xs') hy₂
                  (List.cons_ne_nil e ys₂'))
            rw [← suspPlus.map_comp, ih hnd_xs h₁₂_sub hy₂ (List.cons_ne_nil c ys₁')]

/-- Canonical sorted list of elements of a nonempty finite chain `c : PosetChain P`. -/
noncomputable def sortedChainList {P : Type} [PartialOrder P] (c : PosetChain P) : List P := by
  classical
  have : Std.Total (fun a b : ↥c.finset ↦ a ≤ b) := ⟨fun a b ↦ c.comparable a b⟩
  exact ((Finset.univ : Finset ↥c.finset).sort (· ≤ ·)).map Subtype.val

private lemma sortedList_sublist_of_subset {α : Type} [PartialOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x ∈ l₁, x ∈ l₂) → List.Sublist l₁ l₂
  | [], l₂, _, _, _ => List.nil_sublist l₂
  | a :: _, [], _, _, hsub => absurd (hsub a List.mem_cons_self) List.not_mem_nil
  | a :: xs, b :: ys, hp₁, hp₂, hsub => by
    rcases List.mem_cons.mp (hsub a List.mem_cons_self) with hab | ha_ys
    · subst hab
      refine .cons_cons a (sortedList_sublist_of_subset (List.pairwise_cons.mp hp₁).2
        (List.pairwise_cons.mp hp₂).2 fun x hx ↦ ?_)
      rcases List.mem_cons.mp (hsub x (List.mem_cons_of_mem a hx)) with rfl | hx_ys
      · exact absurd ((List.pairwise_cons.mp hp₁).1 x hx) (lt_irrefl x)
      · exact hx_ys
    · refine .cons b (sortedList_sublist_of_subset hp₁ (List.pairwise_cons.mp hp₂).2 fun x hx ↦ ?_)
      rcases List.mem_cons.mp (hsub x hx) with hxb | hx_ys
      · subst hxb
        have hba : x < a := (List.pairwise_cons.mp hp₂).1 a ha_ys
        rcases List.mem_cons.mp hx with rfl | hx_xs
        · exact absurd hba (lt_irrefl x)
        · exact absurd (hba.trans ((List.pairwise_cons.mp hp₁).1 x hx_xs)) (lt_irrefl x)
      · exact hx_ys

theorem mem_sortedChainList_iff {P : Type} [PartialOrder P] (c : PosetChain P) (x : P) :
    x ∈ sortedChainList c ↔ x ∈ c.finset := by
  classical
  dsimp [sortedChainList]
  have : Std.Total (fun a b : ↥c.finset ↦ a ≤ b) := ⟨fun a b ↦ c.comparable a b⟩
  constructor
  · intro hx; rcases List.mem_map.mp hx with ⟨⟨y, hy⟩, _, rfl⟩; exact hy
  · intro hx; refine List.mem_map.mpr ⟨⟨x, hx⟩, ?_, rfl⟩
    rw [Finset.mem_sort]; exact Finset.mem_univ _

theorem sortedChainList_pairwise_lt {P : Type} [PartialOrder P] (c : PosetChain P) :
    (sortedChainList c).Pairwise (· < ·) := by
  classical
  dsimp [sortedChainList]
  have : Std.Total (fun a b : ↥c.finset ↦ a ≤ b) := ⟨fun a b ↦ c.comparable a b⟩
  let u : Finset ↥c.finset := Finset.univ
  have hp_lt : (u.sort (· ≤ ·)).Pairwise (· < ·) :=
    ((u.pairwise_sort (· ≤ ·)).and (u.sort_nodup (· ≤ ·))).imp
      fun {a b} ⟨hab, hne⟩ ↦ lt_of_le_of_ne hab hne
  exact List.Pairwise.map Subtype.val (fun {a b} hab ↦ hab) hp_lt

theorem sortedChainList_nodup {P : Type} [PartialOrder P] (c : PosetChain P) :
    (sortedChainList c).Nodup :=
  (sortedChainList_pairwise_lt c).imp fun hab ↦ ne_of_lt hab

theorem sortedChainList_ne_nil {P : Type} [PartialOrder P] (c : PosetChain P) :
    sortedChainList c ≠ [] := by
  obtain ⟨x, hx⟩ := c.nonempty
  intro hnil
  have hmem := (mem_sortedChainList_iff c x).mpr hx
  rw [hnil] at hmem; exact List.not_mem_nil hmem

theorem sortedChainList_eq_of_pairwise {P : Type} [PartialOrder P] (c : PosetChain P)
    {l : List P} (hl : l.Pairwise (· < ·)) (hmem : ∀ x, x ∈ l ↔ x ∈ c.finset) :
    sortedChainList c = l :=
  (sortedList_sublist_of_subset (sortedChainList_pairwise_lt c) hl fun x hx ↦
    (hmem x).mpr ((mem_sortedChainList_iff c x).mp hx)).antisymm
    (sortedList_sublist_of_subset hl (sortedChainList_pairwise_lt c) fun x hx ↦
      (mem_sortedChainList_iff c x).mpr ((hmem x).mp hx))

theorem sortedChainList_sublist_of_le {P : Type} [PartialOrder P]
    {c₁ c₂ : PosetChain P} (hle : c₁ ≤ c₂) :
    List.Sublist (sortedChainList c₁) (sortedChainList c₂) :=
  sortedList_sublist_of_subset (sortedChainList_pairwise_lt c₁) (sortedChainList_pairwise_lt c₂)
    fun x hx ↦ (mem_sortedChainList_iff c₂ x).mpr (hle ((mem_sortedChainList_iff c₁ x).mp hx))

/-- Top-down chain suspension diagram functor `PosetChain P ⥤ SSet.{0}`. -/
@[expose]
noncomputable def suspendedChainFunctor (P : Type) [PartialOrder P] :
    PosetChain P ⥤ SSet.{0} where
  obj c := topDownSuspList (sortedChainList c)
  map f := topDownSuspSublistMap (sortedChainList _) (sortedChainList _)
    (sortedChainList_sublist_of_le f.le) (sortedChainList_ne_nil _)
  map_id c := by
    have heq := sublist_eq_of_nodup (sortedChainList_nodup c)
      (sortedChainList_sublist_of_le (le_refl c)) (List.Sublist.refl (sortedChainList c))
    rw [heq]; exact topDownSuspSublistMap_refl (sortedChainList c) (sortedChainList_ne_nil c)
  map_comp {c₁ c₂ c₃} f g := by
    have heq := sublist_eq_of_nodup (sortedChainList_nodup c₃)
      (sortedChainList_sublist_of_le (f ≫ g).le)
      ((sortedChainList_sublist_of_le f.le).trans (sortedChainList_sublist_of_le g.le))
    rw [heq]
    exact topDownSuspSublistMap_trans (sortedChainList_nodup c₃) _ _ (sortedChainList_ne_nil c₁)

@[simp]
theorem suspendedChainFunctor_obj {P : Type} [PartialOrder P] (c : PosetChain P) :
    (suspendedChainFunctor P).obj c = topDownSuspList (sortedChainList c) := by
  rfl

@[simp]
theorem suspendedChainFunctor_map {P : Type} [PartialOrder P] {c₁ c₂ : PosetChain P}
    (f : c₁ ⟶ c₂) :
    (suspendedChainFunctor P).map f =
      topDownSuspSublistMap (sortedChainList c₁) (sortedChainList c₂)
        (sortedChainList_sublist_of_le f.le) (sortedChainList_ne_nil c₁) := by
  rfl

/-- Suspended order complex $\widetilde{\Delta}(P) = \mathrm{colim}_{c} \widetilde{\Delta}(c)$. -/
noncomputable abbrev suspendedOrderComplexPoset (P : Type) [PartialOrder P] : SSet.{0} :=
  colimit (suspendedChainFunctor P)

/-- Canonical isomorphism `topDownSuspList l ≅ topDownSuspList (l.map f)`. -/
@[expose]
noncomputable def topDownSuspListMapIso {α β : Type} (f : α → β) (l : List α) :
    topDownSuspList l ≅ topDownSuspList (l.map f) :=
  eqToIso (topDownSuspList_map f l).symm

@[simp]
theorem topDownSuspListMapIso_hom {α β : Type} (f : α → β) (l : List α) :
    (topDownSuspListMapIso f l).hom = eqToHom (topDownSuspList_map f l).symm := by
  rfl

theorem topDownSuspListMapIso_singleton {α β : Type} (f : α → β) (a : α) :
    (topDownSuspListMapIso f [a]).hom = 𝟙 (Δ[0] : SSet.{0}) := by
  rfl

theorem topDownSuspListMapIso_cons_cons {α β : Type} (f : α → β) (a b : α) (ys : List α) :
    (topDownSuspListMapIso f (a :: b :: ys)).hom =
      suspPlus.map (topDownSuspListMapIso f (b :: ys)).hom := by
  exact (eqToHom_map suspPlus (topDownSuspList_map f (b :: ys)).symm).symm

/-- Naturality of `topDownSuspSublistMap` with respect to `topDownSuspListMapIso` for an injective
map `f`. -/
theorem topDownSuspSublistMap_mapIso {α β : Type} (f : α → β) (hf : Function.Injective f) :
    ∀ (l₁ l₂ : List α) (h : List.Sublist l₁ l₂) (hne : l₁ ≠ []),
      topDownSuspSublistMap l₁ l₂ h hne ≫ (topDownSuspListMapIso f l₂).hom =
        (topDownSuspListMapIso f l₁).hom ≫
          topDownSuspSublistMap (l₁.map f) (l₂.map f) (h.map f)
            (by intro hm; exact hne (List.map_eq_nil_iff.mp hm)) := by
  intro l₁ l₂ h hne
  induction l₂ generalizing l₁ with
  | nil => exact absurd (List.eq_nil_of_sublist_nil h) hne
  | cons b l₂t ih =>
    cases l₂t with
    | nil =>
      have hl₁ : l₁ = [b] := by
        cases h with
        | cons _ h' => exact absurd (List.eq_nil_of_sublist_nil h') hne
        | cons_cons _ h' => cases h'; rfl
      subst hl₁
      change 𝟙 (Δ[0] : SSet.{0}) ≫ 𝟙 (Δ[0] : SSet.{0}) =
        𝟙 (Δ[0] : SSet.{0}) ≫ topDownSuspSublistMap [f b] [f b] (h.map f) _
      rfl
    | cons d xs =>
      classical
      by_cases htail : List.Sublist l₁ (d :: xs)
      · rw [topDownSuspSublistMap_cons_of_sublist h htail hne, topDownSuspListMapIso_cons_cons]
        have htail_f : List.Sublist (l₁.map f) (f d :: xs.map f) := htail.map f
        have hne_f : l₁.map f ≠ [] := fun hm ↦ hne (List.map_eq_nil_iff.mp hm)
        change (topDownSuspSublistMap l₁ (d :: xs) htail hne ≫
            suspPlusEquator.app (topDownSuspList (d :: xs))) ≫
            suspPlus.map (topDownSuspListMapIso f (d :: xs)).hom =
          (topDownSuspListMapIso f l₁).hom ≫
            topDownSuspSublistMap (l₁.map f) (f b :: f d :: xs.map f) (h.map f) hne_f
        rw [topDownSuspSublistMap_cons_of_sublist (h.map f) htail_f hne_f, Category.assoc]
        have hnat : suspPlusEquator.app (topDownSuspList (d :: xs)) ≫
              suspPlus.map (topDownSuspListMapIso f (d :: xs)).hom =
            (topDownSuspListMapIso f (d :: xs)).hom ≫
              suspPlusEquator.app (topDownSuspList (f d :: xs.map f)) :=
          (suspPlusEquator.naturality (topDownSuspListMapIso f (d :: xs)).hom).symm
        rw [hnat, ← Category.assoc, ih l₁ htail hne, Category.assoc]
        rfl
      · have hcons : ∃ ys, l₁ = b :: ys ∧ List.Sublist ys (d :: xs) := by
          cases h with
          | cons _ h' => exact absurd h' htail
          | cons_cons _ h' => exact ⟨_, rfl, h'⟩
        rcases hcons with ⟨ys, rfl, hy⟩
        have hf_tail : ¬ List.Sublist ((b :: ys).map f) (f d :: xs.map f) := fun hsub ↦ by
          have hsub' : List.Sublist (List.map f (b :: ys)) (List.map f (d :: xs)) := by
            simpa using hsub
          obtain ⟨l', hl', heq⟩ := List.sublist_map_iff.mp hsub'
          have hlb : l' = b :: ys := List.map_injective_iff.mpr hf heq.symm
          exact htail (hlb ▸ hl')
        cases ys with
        | nil =>
          have h1 : List.Sublist [b] (b :: d :: xs) := .cons_cons b hy
          have h2 : List.Sublist [f b] (f b :: f d :: xs.map f) := .cons_cons (f b) (hy.map f)
          have hL : topDownSuspSublistMap [b] (b :: d :: xs) h hne =
              suspPlusApex (topDownSuspList (d :: xs)) := by
            rw [topDownSuspSublistMap_proof_irrel [b] (b :: d :: xs) h h1 hne
                  (List.cons_ne_nil b []),
              topDownSuspSublistMap_singleton_cons_cons h1 htail]
          have hR : topDownSuspSublistMap ([b].map f) ((b :: d :: xs).map f) (h.map f)
              (by intro hm; exact hne (List.map_eq_nil_iff.mp hm)) =
              suspPlusApex (topDownSuspList ((d :: xs).map f)) := by
            change topDownSuspSublistMap [f b] (f b :: f d :: xs.map f) (h.map f)
                (List.cons_ne_nil (f b) []) = _
            rw [topDownSuspSublistMap_proof_irrel [f b] (f b :: f d :: xs.map f) (h.map f) h2
                  (List.cons_ne_nil (f b) []) (List.cons_ne_nil (f b) []),
              topDownSuspSublistMap_singleton_cons_cons h2 hf_tail]
            rfl
          rw [topDownSuspListMapIso_cons_cons]
          have hleft : topDownSuspSublistMap [b] (b :: d :: xs) h hne ≫
              suspPlus.map (topDownSuspListMapIso f (d :: xs)).hom =
              suspPlusApex (topDownSuspList (d :: xs)) ≫
                suspPlus.map (topDownSuspListMapIso f (d :: xs)).hom :=
            congrArg (· ≫ suspPlus.map (topDownSuspListMapIso f (d :: xs)).hom) hL
          have hright : (topDownSuspListMapIso f [b]).hom ≫
              topDownSuspSublistMap ([b].map f) ((b :: d :: xs).map f) (h.map f) _ =
              suspPlusApex (topDownSuspList ((d :: xs).map f)) :=
            (congrArg (𝟙 (Δ[0] : SSet.{0}) ≫ ·) hR).trans (Category.id_comp _)
          exact hleft.trans
            ((suspPlusApex_naturality (topDownSuspListMapIso f (d :: xs)).hom).trans hright.symm)
        | cons c ys' =>
          have h1 : List.Sublist (b :: c :: ys') (b :: d :: xs) := .cons_cons b hy
          have h2 : List.Sublist (f b :: f c :: ys'.map f) (f b :: f d :: xs.map f) :=
            .cons_cons (f b) (hy.map f)
          have hL : topDownSuspSublistMap (b :: c :: ys') (b :: d :: xs) h hne =
              suspPlus.map (topDownSuspSublistMap (c :: ys') (d :: xs) hy
                (List.cons_ne_nil c ys')) := by
            rw [topDownSuspSublistMap_proof_irrel (b :: c :: ys') (b :: d :: xs) h h1 hne
                  (List.cons_ne_nil b (c :: ys')),
              topDownSuspSublistMap_cons_cons_of_not_sublist h1 hy htail]
          have hR : topDownSuspSublistMap ((b :: c :: ys').map f)
              ((b :: d :: xs).map f) (h.map f)
              (by intro hm; exact hne (List.map_eq_nil_iff.mp hm)) =
              suspPlus.map (topDownSuspSublistMap ((c :: ys').map f) ((d :: xs).map f)
                (hy.map f) (List.cons_ne_nil (f c) _)) := by
            change topDownSuspSublistMap (f b :: f c :: ys'.map f) (f b :: f d :: xs.map f)
                (h.map f) (List.cons_ne_nil (f b) _) = _
            rw [topDownSuspSublistMap_proof_irrel (f b :: f c :: ys'.map f)
                  (f b :: f d :: xs.map f) (h.map f) h2 (List.cons_ne_nil (f b) _)
                  (List.cons_ne_nil (f b) _),
              topDownSuspSublistMap_cons_cons_of_not_sublist h2 (hy.map f) hf_tail]
            rfl
          rw [topDownSuspListMapIso_cons_cons, topDownSuspListMapIso_cons_cons]
          exact ((congrArg (· ≫ suspPlus.map (topDownSuspListMapIso f (d :: xs)).hom) hL).trans
            (suspPlus.map_comp _ _).symm).trans
            ((congrArg suspPlus.map (ih (c :: ys') hy (List.cons_ne_nil c ys'))).trans
              (((congrArg (suspPlus.map (topDownSuspListMapIso f (c :: ys')).hom ≫ ·) hR).trans
                (suspPlus.map_comp _ _).symm).symm))

theorem sortedChainList_orderHomMap {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (f : P ↪o Q) (c : PosetChain P) :
    sortedChainList ((PartialOrder.NonemptyFiniteChains.orderHomMap f.toOrderHom) c) =
      (sortedChainList c).map f := by
  apply sortedChainList_eq_of_pairwise
  · exact List.Pairwise.map f (fun {a b} hab ↦ f.strictMono hab) (sortedChainList_pairwise_lt c)
  · intro y; simp [List.mem_map, mem_sortedChainList_iff]

/-- Functoriality of `suspendedChainFunctor` along any order-embedding `f : P ↪o Q`. -/
noncomputable def suspendedChainNatIsoOfOrderEmbedding {P Q : Type}
    [PartialOrder P] [PartialOrder Q] (f : P ↪o Q) :
    suspendedChainFunctor P ≅
      (PartialOrder.NonemptyFiniteChains.orderHomMap f.toOrderHom).monotone.functor ⋙
        suspendedChainFunctor Q := by
  refine NatIso.ofComponents
    (fun c ↦ topDownSuspListMapIso f (sortedChainList c) ≪≫
      eqToIso (congrArg topDownSuspList (sortedChainList_orderHomMap f c).symm))
    (fun {c₁ c₂} φ ↦ ?_)
  dsimp [suspendedChainFunctor]
  rw [← Category.assoc, topDownSuspSublistMap_mapIso f f.injective, Category.assoc,
    Category.assoc ((topDownSuspListMapIso f (sortedChainList c₁)).hom)]
  refine congrArg ((topDownSuspListMapIso f (sortedChainList c₁)).hom ≫ ·) ?_
  let d₁ := (PartialOrder.NonemptyFiniteChains.orderHomMap f.toOrderHom) c₁
  let d₂ := (PartialOrder.NonemptyFiniteChains.orderHomMap f.toOrderHom) c₂
  have gen : ∀ (L₁' L₂' : List Q)
      (_ : L₁' = sortedChainList d₁) (_ : L₂' = sortedChainList d₂)
      (hs : List.Sublist (sortedChainList d₁) (sortedChainList d₂))
      (hne : sortedChainList d₁ ≠ [])
      (hs' : List.Sublist L₁' L₂') (hne' : L₁' ≠ [])
      (h₁ : topDownSuspList L₁' = topDownSuspList (sortedChainList d₁))
      (h₂ : topDownSuspList L₂' = topDownSuspList (sortedChainList d₂)),
      topDownSuspSublistMap L₁' L₂' hs' hne' ≫ eqToHom h₂ =
        eqToHom h₁ ≫ topDownSuspSublistMap (sortedChainList d₁) (sortedChainList d₂) hs hne := by
    rintro _ _ rfl rfl hs hne hs' hne' h₁ h₂
    have : h₁ = rfl := Subsingleton.elim _ _
    have : h₂ = rfl := Subsingleton.elim _ _
    subst_vars
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  have h1 : (sortedChainList c₁).map f = sortedChainList d₁ :=
    (sortedChainList_orderHomMap f c₁).symm
  have h2 : (sortedChainList c₂).map f = sortedChainList d₂ :=
    (sortedChainList_orderHomMap f c₂).symm
  exact gen ((sortedChainList c₁).map f) ((sortedChainList c₂).map f) h1 h2
    (sortedChainList_sublist_of_le
      ((PartialOrder.NonemptyFiniteChains.orderHomMap f.toOrderHom).monotone φ.le))
    (sortedChainList_ne_nil d₁)
    ((sortedChainList_sublist_of_le φ.le).map f)
    (by intro hm; exact sortedChainList_ne_nil c₁ (List.map_eq_nil_iff.mp hm))
    (congrArg topDownSuspList h1) (congrArg topDownSuspList h2)

@[simp]
theorem suspendedChainNatIsoOfOrderEmbedding_hom_app {P Q : Type}
    [PartialOrder P] [PartialOrder Q] (f : P ↪o Q) (c : PosetChain P) :
    (suspendedChainNatIsoOfOrderEmbedding f).hom.app c =
      eqToHom (by
        dsimp [suspendedChainFunctor]
        rw [sortedChainList_orderHomMap, topDownSuspList_map]) := by
  exact eqToHom_trans (topDownSuspList_map f (sortedChainList c)).symm
    (congrArg topDownSuspList (sortedChainList_orderHomMap f c).symm)

/-- Morphism $\widetilde{\Delta}(P) \to \widetilde{\Delta}(Q)$ induced by `f : P ↪o Q`. -/
noncomputable def suspendedOrderComplexMapOfOrderEmbedding {P Q : Type}
    [PartialOrder P] [PartialOrder Q] (f : P ↪o Q) :
    suspendedOrderComplexPoset P ⟶ suspendedOrderComplexPoset Q :=
  (HasColimit.isoOfNatIso (suspendedChainNatIsoOfOrderEmbedding f)).hom ≫
    colimit.pre (suspendedChainFunctor Q)
      (PartialOrder.NonemptyFiniteChains.orderHomMap f.toOrderHom).monotone.functor

@[simp, reassoc]
theorem suspendedOrderComplexMapOfOrderEmbedding_ι {P Q : Type}
    [PartialOrder P] [PartialOrder Q] (f : P ↪o Q) (c : PosetChain P) :
    colimit.ι (suspendedChainFunctor P) c ≫ suspendedOrderComplexMapOfOrderEmbedding f =
      (suspendedChainNatIsoOfOrderEmbedding f).hom.app c ≫
        colimit.ι (suspendedChainFunctor Q)
          ((PartialOrder.NonemptyFiniteChains.orderHomMap f.toOrderHom) c) := by
  dsimp [suspendedOrderComplexMapOfOrderEmbedding]
  rw [HasColimit.ι_isoOfNatIso_hom_assoc, colimit.ι_pre]; rfl

theorem suspendedOrderComplexMapOfOrderEmbedding_refl (P : Type) [PartialOrder P] :
    suspendedOrderComplexMapOfOrderEmbedding (RelEmbedding.refl (· ≤ ·) : P ↪o P) = 𝟙 _ := by
  let idEmb : P ↪o P := RelEmbedding.refl (· ≤ ·)
  apply colimit.hom_ext
  intro c
  rw [suspendedOrderComplexMapOfOrderEmbedding_ι, Category.comp_id,
    suspendedChainNatIsoOfOrderEmbedding_hom_app]
  have hc : c = (PartialOrder.NonemptyFiniteChains.orderHomMap idEmb.toOrderHom) c := by
    ext x; simp [idEmb]
  have gen : ∀ (c' : PosetChain P) (_ : c = c')
      (h : (suspendedChainFunctor P).obj c = (suspendedChainFunctor P).obj c'),
      eqToHom h ≫ colimit.ι (suspendedChainFunctor P) c' =
        colimit.ι (suspendedChainFunctor P) c := by
    rintro _ rfl h
    have : h = rfl := Subsingleton.elim _ _
    subst this; exact Category.id_comp _
  exact gen _ hc _

theorem suspendedOrderComplexMapOfOrderEmbedding_trans {P Q R : Type}
    [PartialOrder P] [PartialOrder Q] [PartialOrder R] (f : P ↪o Q) (g : Q ↪o R) :
    suspendedOrderComplexMapOfOrderEmbedding (f.trans g : P ↪o R) =
      suspendedOrderComplexMapOfOrderEmbedding f ≫ suspendedOrderComplexMapOfOrderEmbedding g := by
  let fg : P ↪o R := f.trans g
  apply colimit.hom_ext
  intro c
  rw [suspendedOrderComplexMapOfOrderEmbedding_ι,
    suspendedOrderComplexMapOfOrderEmbedding_ι_assoc,
    suspendedOrderComplexMapOfOrderEmbedding_ι,
    suspendedChainNatIsoOfOrderEmbedding_hom_app,
    suspendedChainNatIsoOfOrderEmbedding_hom_app,
    suspendedChainNatIsoOfOrderEmbedding_hom_app,
    ← Category.assoc, eqToHom_trans]
  let cQ := (PartialOrder.NonemptyFiniteChains.orderHomMap f.toOrderHom) c
  let cfg := (PartialOrder.NonemptyFiniteChains.orderHomMap fg.toOrderHom) c
  let cg := (PartialOrder.NonemptyFiniteChains.orderHomMap g.toOrderHom) cQ
  have hcc : cfg = cg := by ext z; simp [cQ, cfg, cg, fg]
  have gen : ∀ (c₁ c₂ : PosetChain R) (_ : c₁ = c₂)
      (h₁ : (suspendedChainFunctor P).obj c = (suspendedChainFunctor R).obj c₁)
      (h₂ : (suspendedChainFunctor P).obj c = (suspendedChainFunctor R).obj c₂),
      eqToHom h₁ ≫ colimit.ι (suspendedChainFunctor R) c₁ =
        eqToHom h₂ ≫ colimit.ι (suspendedChainFunctor R) c₂ := by
    rintro c₁ _ rfl h₁ h₂; rfl
  exact gen cfg cg hcc _ _

/-- Singleton chain `{p}` in a poset `P`. -/
def singletonPosetChain {P : Type} [PartialOrder P] (p : P) : PosetChain P where
  finset := {p}
  nonempty := Finset.singleton_nonempty p
  comparable a b := by
    have ha := Finset.mem_singleton.mp a.2
    have hb := Finset.mem_singleton.mp b.2
    left; change a.1 ≤ b.1; rw [ha, hb]

@[simp, grind =]
theorem mem_singletonPosetChain_iff {P : Type} [PartialOrder P] (p x : P) :
    x ∈ (singletonPosetChain p).finset ↔ x = p :=
  Finset.mem_singleton

@[simp]
theorem singletonPosetChain_sortedList {P : Type} [PartialOrder P] (p : P) :
    sortedChainList (singletonPosetChain p) = [p] := by
  apply sortedChainList_eq_of_pairwise _ (List.pairwise_singleton _ p)
  intro x; simp

/-- Vertex inclusion $\Delta[0] \to \widetilde{\Delta}(P)$ corresponding to $p \in P$. -/
noncomputable def posetVertexSimplexMap {P : Type} [PartialOrder P] (p : P) :
    (Δ[0] : SSet.{0}) ⟶ suspendedOrderComplexPoset P :=
  eqToHom (congrArg topDownSuspList (singletonPosetChain_sortedList p).symm) ≫
    colimit.ι (suspendedChainFunctor P) (singletonPosetChain p)

/-- Vertex `0`-simplex of $\widetilde{\Delta}(P)$ associated to $p \in P$. -/
noncomputable def posetVertex0 {P : Type} [PartialOrder P] (p : P) :
    (suspendedOrderComplexPoset P) _⦋0⦌ :=
  (posetVertexSimplexMap p).app (op ⦋0⦌) (ptSimplex 0)

/-! #### Explicit identification `(suspendedOrderComplexPoset P) _⦋0⦌ ≃ P` -/

/-- `0`-simplices of `topDownSuspList l` map canonically to elements of `l`. -/
noncomputable def topDownSuspListZeroToElem {α : Type} :
    ∀ (l : List α), l ≠ [] → (topDownSuspList l) _⦋0⦌ → α
  | [], hne => absurd rfl hne
  | [a], _ => fun _ ↦ a
  | a :: b :: xs, _ => fun z ↦
    match suspPlusZeroEquiv (topDownSuspList (b :: xs)) z with
    | .inl y => topDownSuspListZeroToElem (b :: xs) (List.cons_ne_nil b xs) y
    | .inr () => a

private lemma topDownSuspListZeroToElem_mem {α : Type} :
    ∀ (l : List α) (hne : l ≠ []) (z : (topDownSuspList l) _⦋0⦌),
      topDownSuspListZeroToElem l hne z ∈ l
  | [], hne, _ => absurd rfl hne
  | [_], _, _ => List.mem_cons_self
  | a :: b :: xs, _, z => by
    dsimp [topDownSuspListZeroToElem]
    cases suspPlusZeroEquiv (topDownSuspList (b :: xs)) z with
    | inl y => exact List.mem_cons_of_mem a (topDownSuspListZeroToElem_mem (b :: xs) _ y)
    | inr _ => exact List.mem_cons_self

private lemma topDownSuspListZeroToElem_cons_apex {α : Type} (a b : α) (xs : List α)
    (hne : a :: b :: xs ≠ []) :
    topDownSuspListZeroToElem (a :: b :: xs) hne
      (suspPlusApexSimplex (topDownSuspList (b :: xs)) 0) = a := by
  dsimp [topDownSuspListZeroToElem]; rw [suspPlusZeroEquiv_apex]

private lemma topDownSuspListZeroToElem_cons_equator {α : Type} (a b : α) (xs : List α)
    (hne : a :: b :: xs ≠ []) (y : (topDownSuspList (b :: xs)) _⦋0⦌) :
    topDownSuspListZeroToElem (a :: b :: xs) hne
      ((suspPlusEquator.app (topDownSuspList (b :: xs))).app (op ⦋0⦌) y) =
      topDownSuspListZeroToElem (b :: xs) (List.cons_ne_nil b xs) y := by
  dsimp [topDownSuspListZeroToElem]; rw [suspPlusZeroEquiv_equator]

private lemma topDownSuspListZeroToElem_sublist {α : Type} :
    ∀ {l₁ l₂ : List α} (h : List.Sublist l₁ l₂) (hne₁ : l₁ ≠ []) (z : (topDownSuspList l₁) _⦋0⦌),
      topDownSuspListZeroToElem l₂ (fun h0 ↦ hne₁ (List.eq_nil_of_sublist_nil (h0 ▸ h)))
        ((topDownSuspSublistMap l₁ l₂ h hne₁).app (op ⦋0⦌) z) =
        topDownSuspListZeroToElem l₁ hne₁ z := by
  intro l₁ l₂ h hne₁ z
  induction l₂ generalizing l₁ with
  | nil => exact absurd (List.eq_nil_of_sublist_nil h) hne₁
  | cons a xs ih =>
    cases xs with
    | nil =>
      have hl₁ : l₁ = [a] := by
        cases h with
        | cons _ h' => exact absurd (List.eq_nil_of_sublist_nil h') hne₁
        | cons_cons _ h' => cases h'; rfl
      subst hl₁; rfl
    | cons b xs' =>
      classical
      by_cases htail : List.Sublist l₁ (b :: xs')
      · rw [topDownSuspSublistMap_cons_of_sublist h htail hne₁]
        change topDownSuspListZeroToElem (a :: b :: xs') _
            ((suspPlusEquator.app (topDownSuspList (b :: xs'))).app (op ⦋0⦌)
              ((topDownSuspSublistMap l₁ (b :: xs') htail hne₁).app (op ⦋0⦌) z)) = _
        rw [topDownSuspListZeroToElem_cons_equator]; exact ih htail hne₁ z
      · have hcons : ∃ ys, l₁ = a :: ys ∧ List.Sublist ys (b :: xs') := by
          cases h with
          | cons _ h' => exact absurd h' htail
          | cons_cons _ h' => exact ⟨_, rfl, h'⟩
        rcases hcons with ⟨ys, rfl, hy⟩
        cases ys with
        | nil =>
          have h1 : List.Sublist [a] (a :: b :: xs') := .cons_cons a hy
          rw [topDownSuspSublistMap_proof_irrel [a] (a :: b :: xs') h h1 hne₁
                (List.cons_ne_nil a []),
            topDownSuspSublistMap_singleton_cons_cons h1 htail]
          have hz := suspPlusApex_app_apply (topDownSuspList (b :: xs')) z
          exact (congrArg (topDownSuspListZeroToElem (a :: b :: xs') _) hz).trans
            (topDownSuspListZeroToElem_cons_apex a b xs' _)
        | cons d ys' =>
          have h1 : List.Sublist (a :: d :: ys') (a :: b :: xs') := .cons_cons a hy
          rw [topDownSuspSublistMap_proof_irrel (a :: d :: ys') (a :: b :: xs') h h1 hne₁
                (List.cons_ne_nil a (d :: ys')),
            topDownSuspSublistMap_cons_cons_of_not_sublist h1 hy htail]
          let φ := topDownSuspSublistMap (d :: ys') (b :: xs') hy (List.cons_ne_nil d ys')
          rcases suspPlus_simplex_cases (topDownSuspList (d :: ys')) z with rfl | ⟨y, σ, hσ, rfl⟩
          · have hz := suspPlus_map_apexSimplex φ 0
            exact (congrArg (topDownSuspListZeroToElem (a :: b :: xs') _) hz).trans
              ((topDownSuspListZeroToElem_cons_apex a b xs' _).trans
                (topDownSuspListZeroToElem_cons_apex a d ys' _).symm)
          · have h0 : σ.obj 0 = .mid := by
              by_contra hne; exact hσ ((isBaryBoundary_iff_obj_zero σ).mpr hne)
            have hσeq : σ = baryConstSimplex 0 .mid := by ext i; fin_cases i; simpa using h0
            rw [hσeq]
            have hz : (suspPlus.map φ).app (op ⦋0⦌)
                (suspPlusMk (topDownSuspList (d :: ys')) y (baryConstSimplex 0 .mid)) =
                (suspPlusEquator.app (topDownSuspList (b :: xs'))).app (op ⦋0⦌)
                  (φ.app (op ⦋0⦌) y) := by
              rw [suspPlus_map_mk, suspPlusEquator_app_apply]
            have hmk := (suspPlusEquator_app_apply (topDownSuspList (d :: ys')) y).symm
            exact (congrArg (topDownSuspListZeroToElem (a :: b :: xs') _) hz).trans
              ((topDownSuspListZeroToElem_cons_equator a b xs' _ _).trans
                ((ih hy (List.cons_ne_nil d ys') y).trans
                  ((congrArg (topDownSuspListZeroToElem (a :: d :: ys') _) hmk).trans
                    (topDownSuspListZeroToElem_cons_equator a d ys' _ y)).symm))

private lemma exists_singleton_sublist_map_eq {α : Type} :
    ∀ (l : List α) (_ : l.Nodup) (hne : l ≠ []) (z : (topDownSuspList l) _⦋0⦌),
      ∃ (h : List.Sublist [topDownSuspListZeroToElem l hne z] l),
        (topDownSuspSublistMap [topDownSuspListZeroToElem l hne z] l h
          (List.cons_ne_nil _ [])).app (op ⦋0⦌) (ptSimplex 0) = z
  | [], _, hne, _ => absurd rfl hne
  | [a], _, _, z =>
    ⟨List.Sublist.refl [a], SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)⟩
  | a :: b :: xs, hnd, hne, z => by
    rcases List.nodup_cons.mp hnd with ⟨ha_not, hnd_tail⟩
    rcases suspPlus_simplex_cases (topDownSuspList (b :: xs)) z with rfl | ⟨y, σ, hσ, rfl⟩
    · rw [topDownSuspListZeroToElem_cons_apex a b xs hne]
      have hnot : ¬ List.Sublist [a] (b :: xs) := fun hsub ↦
        ha_not (hsub.subset List.mem_cons_self)
      refine ⟨.cons_cons a (List.nil_sublist (b :: xs)), ?_⟩
      rw [topDownSuspSublistMap_singleton_cons_cons (.cons_cons a (List.nil_sublist (b :: xs)))
        hnot]
      exact suspPlusApex_app_apply (topDownSuspList (b :: xs)) (ptSimplex 0)
    · have h0 : σ.obj 0 = .mid := by
        by_contra hne'; exact hσ ((isBaryBoundary_iff_obj_zero σ).mpr hne')
      have hσeq : σ = baryConstSimplex 0 .mid := by ext i; fin_cases i; simpa using h0
      rw [hσeq, ← suspPlusEquator_app_apply, topDownSuspListZeroToElem_cons_equator a b xs hne y]
      obtain ⟨hsub, hy⟩ :=
        exists_singleton_sublist_map_eq (b :: xs) hnd_tail (List.cons_ne_nil b xs) y
      refine ⟨.cons a hsub, ?_⟩
      rw [topDownSuspSublistMap_cons_of_sublist (.cons a hsub) hsub (List.cons_ne_nil _ [])]
      exact congrArg ((suspPlusEquator.app (topDownSuspList (b :: xs))).app (op ⦋0⦌)) hy

/-- Canonical bijection `(suspendedOrderComplexPoset P) _⦋0⦌ ≃ P` between the $0$-simplices of
$\widetilde{\Delta}(P)$ and the elements of $P$. -/
noncomputable def suspendedOrderComplexPoset_zero_equiv (P : Type) [PartialOrder P] :
    (suspendedOrderComplexPoset P) _⦋0⦌ ≃ P := by
  let F₀ : PosetChain P ⥤ Type 0 :=
    suspendedChainFunctor P ⋙ (evaluation SimplexCategoryᵒᵖ (Type 0)).obj (op ⦋0⦌)
  let eColim : (suspendedOrderComplexPoset P) _⦋0⦌ ≃ F₀.ColimitType :=
    (colimitObjIsoColimitCompEvaluation (suspendedChainFunctor P) (op ⦋0⦌)).toEquiv.trans
      (Types.colimitEquivColimitType F₀)
  let coc : F₀.CoconeTypes :=
    { pt := P
      ι := fun c z ↦ topDownSuspListZeroToElem (sortedChainList c) (sortedChainList_ne_nil c) z
      ι_naturality := fun {c₁ c₂} f ↦ by
        ext z
        exact topDownSuspListZeroToElem_sublist
          (sortedChainList_sublist_of_le f.le) (sortedChainList_ne_nil c₁) z }
  let toP : F₀.ColimitType → P := F₀.descColimitType coc
  let fromP : P → F₀.ColimitType := fun p ↦
    F₀.ιColimitType (singletonPosetChain p)
      ((eqToHom (congrArg topDownSuspList (singletonPosetChain_sortedList p).symm)).app
        (op ⦋0⦌) (ptSimplex 0))
  have hright : ∀ p : P, toP (fromP p) = p := by
    intro p
    change topDownSuspListZeroToElem (sortedChainList (singletonPosetChain p)) _
      ((eqToHom (congrArg topDownSuspList (singletonPosetChain_sortedList p).symm)).app
        (op ⦋0⦌) (ptSimplex 0)) = p
    have gen : ∀ (l : List P) (hl : l = [p]) (hne : l ≠ []),
        topDownSuspListZeroToElem l hne
          ((eqToHom (congrArg topDownSuspList hl.symm)).app (op ⦋0⦌) (ptSimplex 0)) = p := by
      rintro _ rfl _; rfl
    exact gen _ (singletonPosetChain_sortedList p) _
  have hleft : ∀ q : F₀.ColimitType, fromP (toP q) = q := by
    intro q
    obtain ⟨c, z, rfl⟩ := F₀.ιColimitType_jointly_surjective q
    let p := topDownSuspListZeroToElem (sortedChainList c) (sortedChainList_ne_nil c) z
    change fromP p = F₀.ιColimitType c z
    have hp_mem : p ∈ c.finset :=
      (mem_sortedChainList_iff c p).mp (topDownSuspListZeroToElem_mem (sortedChainList c) _ z)
    have hle : singletonPosetChain p ≤ c := fun x hx ↦
      (Finset.mem_singleton.mp hx) ▸ hp_mem
    have hnat := F₀.ιColimitType_map (homOfLE hle)
      ((eqToHom (congrArg topDownSuspList (singletonPosetChain_sortedList p).symm)).app
        (op ⦋0⦌) (ptSimplex 0))
    change F₀.ιColimitType (singletonPosetChain p) _ = F₀.ιColimitType c z
    rw [← hnat]; congr 1
    obtain ⟨hsub, hz⟩ := exists_singleton_sublist_map_eq (sortedChainList c)
      (sortedChainList_nodup c) (sortedChainList_ne_nil c) z
    change ((suspendedChainFunctor P).map (homOfLE hle)).app (op ⦋0⦌)
      ((eqToHom (congrArg topDownSuspList (singletonPosetChain_sortedList p).symm)).app
        (op ⦋0⦌) (ptSimplex 0)) = z
    rw [← hz]
    have gen : ∀ (l₁ : List P) (hl₁ : l₁ = [p]) (hne₁ : l₁ ≠ [])
        (hs₁ : List.Sublist l₁ (sortedChainList c)),
        (topDownSuspSublistMap l₁ (sortedChainList c) hs₁ hne₁).app (op ⦋0⦌)
          ((eqToHom (congrArg topDownSuspList hl₁.symm)).app (op ⦋0⦌) (ptSimplex 0)) =
        (topDownSuspSublistMap [p] (sortedChainList c) hsub
          (List.cons_ne_nil p [])).app (op ⦋0⦌) (ptSimplex 0) := by
      rintro _ rfl hne₁ hs₁
      rw [topDownSuspSublistMap_proof_irrel [p] (sortedChainList c) hs₁ hsub hne₁
        (List.cons_ne_nil p [])]
      simp only [eqToHom_refl, NatTrans.id_app]; rfl
    exact gen (sortedChainList (singletonPosetChain p)) (singletonPosetChain_sortedList p)
      (sortedChainList_ne_nil (singletonPosetChain p))
      (sortedChainList_sublist_of_le hle)
  exact eColim.trans { toFun := toP, invFun := fromP, left_inv := hleft, right_inv := hright }

@[simp]
theorem suspendedOrderComplexPoset_zero_equiv_symm (P : Type) [PartialOrder P] (p : P) :
    (suspendedOrderComplexPoset_zero_equiv P).symm p = posetVertex0 p := by
  dsimp [suspendedOrderComplexPoset_zero_equiv, posetVertex0, posetVertexSimplexMap]
  let F₀ : PosetChain P ⥤ Type 0 :=
    suspendedChainFunctor P ⋙ (evaluation SimplexCategoryᵒᵖ (Type 0)).obj (op ⦋0⦌)
  let x := (eqToHom (congrArg topDownSuspList (singletonPosetChain_sortedList p).symm)).app
    (op ⦋0⦌) (ptSimplex 0)
  have h1 : (Types.colimitEquivColimitType F₀).symm
      (F₀.ιColimitType (singletonPosetChain p) x) =
      colimit.ι F₀ (singletonPosetChain p) x :=
    Types.colimitEquivColimitType_symm_apply F₀ (singletonPosetChain p) x
  change (colimitObjIsoColimitCompEvaluation (suspendedChainFunctor P) (op ⦋0⦌)).inv
      ((Types.colimitEquivColimitType F₀).symm (F₀.ιColimitType (singletonPosetChain p) x)) = _
  rw [h1]
  exact ConcreteCategory.congr_hom
    (colimitObjIsoColimitCompEvaluation_ι_inv (suspendedChainFunctor P)
      (singletonPosetChain p) (op ⦋0⦌)) x

/-! #### Levelwise finiteness, `suspendedOrderComplex`, subdivision, and filtration -/

/-- A finite poset has finitely many nonempty chains. -/
scoped instance instFinitePosetChain (P : Type) [PartialOrder P] [Finite P] :
    Finite (PosetChain P) :=
  Finite.of_injective (fun c : PosetChain P ↦ c.finset) fun _ _ h ↦
    PartialOrder.NonemptyFiniteChains.ext h

instance instFiniteTopDownSuspListObj {α : Type} :
    ∀ (l : List α) (n : ℕ), Finite ((topDownSuspList l) _⦋n⦌)
  | [], n => by
    change Finite ((⊥_ SSet.{0}) _⦋n⦌)
    let ev := (evaluation SimplexCategoryᵒᵖ (Type 0)).obj (op ⦋n⦌)
    have hinit : IsInitial ((⊥_ SSet.{0}).obj (op ⦋n⦌)) :=
      IsInitial.isInitialObj ev (⊥_ SSet.{0}) (initialIsInitial (C := SSet.{0}))
    have : IsEmpty ((⊥_ SSet.{0}) _⦋n⦌) := ⟨fun x ↦ PEmpty.elim (hinit.to PEmpty x)⟩
    infer_instance
  | [_], n => by
    change Finite ((Δ[0] : SSet.{0}) _⦋n⦌)
    exact Finite.of_equiv _ SSet.stdSimplex.objEquiv.symm
  | _ :: b :: xs, n => by
    change Finite ((suspPlus.obj (topDownSuspList (b :: xs))) _⦋n⦌)
    have := instFiniteTopDownSuspListObj (b :: xs) n
    exact instFiniteSuspPlusObj (topDownSuspList (b :: xs)) n

instance instFiniteSuspendedOrderComplexPosetObj (P : Type) [PartialOrder P] [Finite P]
    (n : SimplexCategoryᵒᵖ) : Finite ((suspendedOrderComplexPoset P).obj n) := by
  obtain ⟨n⟩ := n
  induction n using SimplexCategory.rec with | _ n =>
  let Fn : PosetChain P ⥤ Type 0 :=
    suspendedChainFunctor P ⋙ (evaluation SimplexCategoryᵒᵖ (Type 0)).obj (op ⦋n⦌)
  have : ∀ c : PosetChain P, Finite (Fn.obj c) := fun c ↦
    instFiniteTopDownSuspListObj (sortedChainList c) n
  have : Finite Fn.ColimitType := Quot.finite _
  let e : (suspendedOrderComplexPoset P).obj (op ⦋n⦌) ≃ Fn.ColimitType :=
    (colimitObjIsoColimitCompEvaluation (suspendedChainFunctor P) (op ⦋n⦌)).toEquiv.trans
      (Types.colimitEquivColimitType Fn)
  exact Finite.of_equiv Fn.ColimitType e.symm

/-- Subposet version $\widetilde{\Delta}(S)$ on the induced subtype poset `↥S`. -/
noncomputable abbrev suspendedOrderComplex {P : Type} [PartialOrder P] (S : Set P) : SSet.{0} :=
  suspendedOrderComplexPoset ↥S

/-- Barycentric subdivision `SSet.sd.obj (suspendedOrderComplexPoset P)`. -/
noncomputable abbrev suspendedOrderComplexSubdivision (P : Type) [PartialOrder P] : SSet.{0} :=
  SSet.sd.{0}.obj (suspendedOrderComplexPoset P)

/-- Order-embedding `↥S ↪o ↥T` associated to an inclusion `hST : S ⊆ T`. -/
@[expose]
def subsetOrderEmbedding {P : Type} [PartialOrder P] {S T : Set P} (hST : S ⊆ T) : ↥S ↪o ↥T where
  toFun x := ⟨x.1, hST x.2⟩
  inj' a b h := by exact Subtype.ext (by simpa using congrArg Subtype.val h)
  map_rel_iff' := by exact Iff.rfl

@[simp]
theorem subsetOrderEmbedding_refl {P : Type} [PartialOrder P] (S : Set P) :
    subsetOrderEmbedding (Set.Subset.refl S) = (RelEmbedding.refl (· ≤ ·) : ↥S ↪o ↥S) := by
  ext x; rfl

@[simp]
theorem subsetOrderEmbedding_trans {P : Type} [PartialOrder P] {S T U : Set P}
    (hST : S ⊆ T) (hTU : T ⊆ U) :
    ((subsetOrderEmbedding hST).trans (subsetOrderEmbedding hTU) : ↥S ↪o ↥U) =
      subsetOrderEmbedding (hST.trans hTU) := by
  ext x; rfl

/-- Morphism $\widetilde{\Delta}(S) \to \widetilde{\Delta}(T)$ induced by $S \subseteq T$. -/
noncomputable def suspendedOrderComplexSubsetMap {P : Type} [PartialOrder P]
    {S T : Set P} (hST : S ⊆ T) :
    suspendedOrderComplex S ⟶ suspendedOrderComplex T :=
  suspendedOrderComplexMapOfOrderEmbedding (subsetOrderEmbedding hST)

theorem suspendedOrderComplexSubsetMap_def {P : Type} [PartialOrder P]
    {S T : Set P} (hST : S ⊆ T) :
    suspendedOrderComplexSubsetMap hST =
      suspendedOrderComplexMapOfOrderEmbedding (subsetOrderEmbedding hST) := by
  rfl

@[simp]
theorem suspendedOrderComplexSubsetMap_refl {P : Type} [PartialOrder P] (S : Set P) :
    suspendedOrderComplexSubsetMap (Set.Subset.refl S) = 𝟙 (suspendedOrderComplex S) := by
  dsimp [suspendedOrderComplexSubsetMap]
  rw [subsetOrderEmbedding_refl, suspendedOrderComplexMapOfOrderEmbedding_refl]

@[simp, reassoc]
theorem suspendedOrderComplexSubsetMap_trans {P : Type} [PartialOrder P]
    {S T U : Set P} (hST : S ⊆ T) (hTU : T ⊆ U) :
    suspendedOrderComplexSubsetMap hST ≫ suspendedOrderComplexSubsetMap hTU =
      suspendedOrderComplexSubsetMap (hST.trans hTU) := by
  dsimp [suspendedOrderComplexSubsetMap]
  rw [← suspendedOrderComplexMapOfOrderEmbedding_trans, subsetOrderEmbedding_trans]

/-- Induced simplicial-set filtration $\widetilde{\Delta}(\mathcal{F})$. -/
@[expose]
noncomputable def suspendedFiltrationFunctor {P : Type} [PartialOrder P]
    (F : PosetFiltration P) : UnitInterval ⥤ SSet.{0} where
  obj t := suspendedOrderComplex (F.sets t)
  map f := suspendedOrderComplexSubsetMap (F.mono f.le)
  map_id t := by exact suspendedOrderComplexSubsetMap_refl (F.sets t)
  map_comp f g := by exact (suspendedOrderComplexSubsetMap_trans (F.mono f.le) (F.mono g.le)).symm

@[simp]
theorem suspendedFiltrationFunctor_obj {P : Type} [PartialOrder P]
    (F : PosetFiltration P) (t : UnitInterval) :
    (suspendedFiltrationFunctor F).obj t = suspendedOrderComplex (F.sets t) := by
  rfl

@[simp]
theorem suspendedFiltrationFunctor_map {P : Type} [PartialOrder P]
    (F : PosetFiltration P) {s t : UnitInterval} (f : s ⟶ t) :
    (suspendedFiltrationFunctor F).map f = suspendedOrderComplexSubsetMap (F.mono f.le) := by
  rfl

end Papers.arxiv_2208_01450
