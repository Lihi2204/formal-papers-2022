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

public import Papers.arxiv_2208_01450.SuspendedOrderComplex

import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomologyZero
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate

/-!
# Minimal-Element Circle Retractions and Chain-Prepend Homology Vanishing

This module formalizes under standard Lean axioms the minimal-element circle retraction
$\widetilde{\Delta}(Q) \to S^1$ associated to any minimal element $p \in Q$, the splitting of the
two-element chain leg $\{p, p_0\}$ ($p < p_0$), the isomorphism $\widetilde{\Delta}(Q) \cong S^1$
on two-element posets, vanishing on subposets avoiding $p$, and the homology-killing property in
all positive degrees when an element $q$ strictly below a chain is prepended, following Section 3
of `arXiv:2208.01450v1` (`main.tex` lines 1174–1185).

## Main declarations

* `Papers.«arxiv-2208.01450».pairPosetChain`,
  `Papers.«arxiv-2208.01450».collapseListToSuspCircle`,
  `Papers.«arxiv-2208.01450».minimalElementRetraction`,
  `Papers.«arxiv-2208.01450».pairChainCircleInclusion`,
  `Papers.«arxiv-2208.01450».pairChainCircleInclusion_minimalElementRetraction`:
  the minimal-element retraction $\widetilde{\Delta}(Q) \to S^1$ and its splitting of the chain
  leg $\{p, p_0\}$ ($p < p_0$).
* `Papers.«arxiv-2208.01450».minimalElementRetraction_pairChainCircleInclusion_of_two_elems`,
  `Papers.«arxiv-2208.01450».pairPosetOrderComplexIsoSuspCircle`:
  the isomorphism $\widetilde{\Delta}(Q) \cong S^1$ when $Q = \{p < p_0\}$.
* `Papers.«arxiv-2208.01450».suspendedOrderComplexMap_minimalElementRetraction`,
  `Papers.«arxiv-2208.01450».pairChainCircleInclusion_comp_map`,
  `Papers.«arxiv-2208.01450».homologyMap_minimalElementRetraction_eq_zero_of_notMem`:
  functoriality along order-embeddings and vanishing on subposets avoiding $p$.
* `Papers.«arxiv-2208.01450».pairChainCircleInclusion_fundClass_ne_zero`,
  `Papers.«arxiv-2208.01450».consPosetChain`,
  `Papers.«arxiv-2208.01450».suspendedChainFunctor_map_consPosetChain_homologyMap_succ_eq_zero`,
  `Papers.«arxiv-2208.01450».colimit_ι_homologyMap_succ_eq_zero_of_lt`,
  `Papers.«arxiv-2208.01450».chainPrepend_homologyMap_succ_eq_zero`,
  `Papers.«arxiv-2208.01450».chainPrepend_homologyMap_one_eq_zero`:
  nontriviality of the minimal-element fundamental class in $H_1(\widetilde{\Delta}(Q); \mathbb{Q})$
  and homology vanishing in all positive degrees when a strictly smaller element $q$ enters.

## Source correspondence

* Section 3 (`main.tex` lines 1174–1185): `minimalElementRetraction`, `pairChainCircleInclusion`,
  `pairChainCircleInclusion_minimalElementRetraction`,
  `pairChainCircleInclusion_fundClass_ne_zero`, `consPosetChain`,
  `suspendedChainFunctor_map_consPosetChain_homologyMap_succ_eq_zero`,
  `colimit_ι_homologyMap_succ_eq_zero_of_lt`,
  `chainPrepend_homologyMap_succ_eq_zero`, `chainPrepend_homologyMap_one_eq_zero`.
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory ConcreteCategory
open scoped Simplicial

namespace Papers.arxiv_2208_01450

/-! ### 1. Two-element chains and minimal-element collapse maps to `suspCircle` -/

/-- Two-element chain `{a, b}` in a poset `P` when `a < b`. -/
noncomputable def pairPosetChain {P : Type} [PartialOrder P] {a b : P} (hab : a < b) :
    PosetChain P where
  finset := by classical exact {a, b}
  nonempty := by classical exact ⟨a, by simp⟩
  comparable x y := by
    classical
    rcases Finset.mem_insert.mp x.2 with hx | hx'
    · rcases Finset.mem_insert.mp y.2 with hy | hy'
      · left; change x.1 ≤ y.1; rw [hx, hy]
      · left; change x.1 ≤ y.1; rw [hx, Finset.mem_singleton.mp hy']; exact hab.le
    · rcases Finset.mem_insert.mp y.2 with hy | hy'
      · right; change y.1 ≤ x.1; rw [hy, Finset.mem_singleton.mp hx']; exact hab.le
      · left; change x.1 ≤ y.1; rw [Finset.mem_singleton.mp hx', Finset.mem_singleton.mp hy']

@[simp, grind =]
theorem mem_pairPosetChain_iff {P : Type} [PartialOrder P] {a b : P} (hab : a < b) (x : P) :
    x ∈ (pairPosetChain hab).finset ↔ x = a ∨ x = b := by
  classical
  simp [pairPosetChain]

@[simp]
theorem pairPosetChain_sortedList {P : Type} [PartialOrder P] {a b : P} (hab : a < b) :
    sortedChainList (pairPosetChain hab) = [a, b] := by
  apply sortedChainList_eq_of_pairwise
  · simp [hab]
  · intro x; simp

/-- Collapse map `topDownSuspList l ⟶ suspCircle` associated to a distinguished element `p : α`:
* empty list maps by the initial morphism;
* singleton `[a]` maps to the suspension apex if `a = p`, and to the equator basepoint otherwise;
* `a :: b :: xs` suspends the terminal collapse of `b :: xs` when `a = p`, and collapses the whole
  suspension to the equator basepoint when `a ≠ p`. -/
noncomputable def collapseListToSuspCircle {α : Type} (p : α) :
    ∀ l : List α, topDownSuspList l ⟶ suspCircle
  | [] => initial.to suspCircle
  | [a] => by
    classical
    exact if a = p then suspPlusApex (Δ[0] : SSet.{0}) else suspPlusEquator.app (Δ[0] : SSet.{0})
  | a :: b :: xs => by
    classical
    exact if a = p then
      suspPlus.map (SSet.stdSimplex.isTerminalObj₀.from (topDownSuspList (b :: xs)))
    else
      SSet.stdSimplex.isTerminalObj₀.from (suspPlus.obj (topDownSuspList (b :: xs))) ≫
        suspPlusEquator.app (Δ[0] : SSet.{0})

@[simp]
theorem collapseListToSuspCircle_singleton_pos {α : Type} (p : α) :
    collapseListToSuspCircle p [p] = suspPlusApex (Δ[0] : SSet.{0}) := by
  classical
  dsimp [collapseListToSuspCircle]; exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

@[simp]
theorem collapseListToSuspCircle_singleton_neg {α : Type} {p a : α} (h : a ≠ p) :
    collapseListToSuspCircle p [a] = suspPlusEquator.app (Δ[0] : SSet.{0}) := by
  classical
  dsimp [collapseListToSuspCircle]; exact ite_eq_right_iff.mpr fun heq ↦ absurd heq h

@[simp]
theorem collapseListToSuspCircle_cons_cons_pos {α : Type} (p b : α) (xs : List α) :
    collapseListToSuspCircle p (p :: b :: xs) =
      suspPlus.map (SSet.stdSimplex.isTerminalObj₀.from (topDownSuspList (b :: xs))) := by
  classical
  dsimp [collapseListToSuspCircle]; exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

@[simp]
theorem collapseListToSuspCircle_cons_cons_neg {α : Type} {p a : α} (b : α)
    (xs : List α) (h : a ≠ p) :
    collapseListToSuspCircle p (a :: b :: xs) =
      SSet.stdSimplex.isTerminalObj₀.from (suspPlus.obj (topDownSuspList (b :: xs))) ≫
        suspPlusEquator.app (Δ[0] : SSet.{0}) := by
  classical
  dsimp [collapseListToSuspCircle]; exact ite_eq_right_iff.mpr fun heq ↦ absurd heq h

/-- Whenever `p ∉ l` and `l ≠ []`, `collapseListToSuspCircle p l` factors through `Δ[0]` via the
equator basepoint inclusion. -/
theorem collapseListToSuspCircle_eq_equator_of_notMem {α : Type} (p : α) :
    ∀ {l : List α} (_ : l ≠ []) (_ : p ∉ l),
      collapseListToSuspCircle p l =
        SSet.stdSimplex.isTerminalObj₀.from (topDownSuspList l) ≫
          suspPlusEquator.app (Δ[0] : SSet.{0})
  | [], hne, _ => absurd rfl hne
  | [a], _, hp => by
    have hap : a ≠ p := fun h ↦ hp (h ▸ List.mem_cons_self)
    rw [collapseListToSuspCircle_singleton_neg hap]
    change suspPlusEquator.app (Δ[0] : SSet.{0}) =
      SSet.stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{0}) ≫ suspPlusEquator.app (Δ[0] : SSet.{0})
    rw [SSet.stdSimplex.isTerminalObj₀.hom_ext
      (SSet.stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{0})) (𝟙 (Δ[0] : SSet.{0})),
      Category.id_comp]
  | a :: b :: xs, _, hp =>
    collapseListToSuspCircle_cons_cons_neg b xs (fun h ↦ hp (h ▸ List.mem_cons_self))

private lemma collapseListToSuspCircle_sublist {P : Type} [PartialOrder P]
    {p : P} (hmin : ∀ x : P, ¬ x < p) :
    ∀ {l₁ l₂ : List P} (_ : l₂.Pairwise (· < ·)) (h : List.Sublist l₁ l₂) (hne₁ : l₁ ≠ []),
      topDownSuspSublistMap l₁ l₂ h hne₁ ≫ collapseListToSuspCircle p l₂ =
        collapseListToSuspCircle p l₁ := by
  intro l₁ l₂ hp₂ h hne₁
  induction l₂ generalizing l₁ with
  | nil => exact absurd (List.eq_nil_of_sublist_nil h) hne₁
  | cons a xs ih =>
    cases xs with
    | nil =>
      have hl₁ : l₁ = [a] := by
        cases h with
        | cons _ h' => exact absurd (List.eq_nil_of_sublist_nil h') hne₁
        | cons_cons _ h' => cases h'; rfl
      subst hl₁
      rw [topDownSuspSublistMap_proof_irrel [a] [a] h (.refl [a]) hne₁ (List.cons_ne_nil a []),
        topDownSuspSublistMap_refl]
      exact Category.id_comp _
    | cons b xs' =>
      classical
      by_cases htail : List.Sublist l₁ (b :: xs')
      · have hp_not_tail : p ∉ b :: xs' :=
          fun hmem ↦ hmin a ((List.pairwise_cons.mp hp₂).1 p hmem)
        have hp_not_l₁ : p ∉ l₁ := fun hm ↦ hp_not_tail (htail.subset hm)
        rw [collapseListToSuspCircle_eq_equator_of_notMem p hne₁ hp_not_l₁,
          topDownSuspSublistMap_cons_of_sublist h htail hne₁]
        change (topDownSuspSublistMap l₁ (b :: xs') htail hne₁ ≫
            suspPlusEquator.app (topDownSuspList (b :: xs'))) ≫
            collapseListToSuspCircle p (a :: b :: xs') =
          SSet.stdSimplex.isTerminalObj₀.from (topDownSuspList l₁) ≫
            suspPlusEquator.app (Δ[0] : SSet.{0})
        by_cases hap : a = p
        · subst hap
          rw [collapseListToSuspCircle_cons_cons_pos, Category.assoc]
          have hnat := suspPlusEquator.naturality
            (SSet.stdSimplex.isTerminalObj₀.from (topDownSuspList (b :: xs')))
          change topDownSuspSublistMap l₁ (b :: xs') htail hne₁ ≫
              (suspPlusEquator.app (topDownSuspList (b :: xs')) ≫
                suspPlus.map (SSet.stdSimplex.isTerminalObj₀.from (topDownSuspList (b :: xs')))) =
            SSet.stdSimplex.isTerminalObj₀.from (topDownSuspList l₁) ≫
              suspPlusEquator.app (Δ[0] : SSet.{0})
          rw [← hnat, ← Category.assoc]
          exact congrArg (· ≫ suspPlusEquator.app (Δ[0] : SSet.{0}))
            (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
        · rw [collapseListToSuspCircle_cons_cons_neg b xs' hap, ← Category.assoc]
          exact congrArg (· ≫ suspPlusEquator.app (Δ[0] : SSet.{0}))
            (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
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
          change suspPlusApex (topDownSuspList (b :: xs')) ≫
              collapseListToSuspCircle p (a :: b :: xs') = collapseListToSuspCircle p [a]
          by_cases hap : a = p
          · subst hap
            rw [collapseListToSuspCircle_cons_cons_pos, collapseListToSuspCircle_singleton_pos]
            exact suspPlusApex_naturality _
          · rw [collapseListToSuspCircle_cons_cons_neg b xs' hap,
              collapseListToSuspCircle_singleton_neg hap, ← Category.assoc]
            have hterm : suspPlusApex (topDownSuspList (b :: xs')) ≫
                SSet.stdSimplex.isTerminalObj₀.from
                  (suspPlus.obj (topDownSuspList (b :: xs'))) =
                𝟙 (Δ[0] : SSet.{0}) := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
            rw [hterm, Category.id_comp]
        | cons d ys' =>
          have h1 : List.Sublist (a :: d :: ys') (a :: b :: xs') := .cons_cons a hy
          rw [topDownSuspSublistMap_proof_irrel (a :: d :: ys') (a :: b :: xs') h h1 hne₁
                (List.cons_ne_nil a (d :: ys')),
            topDownSuspSublistMap_cons_cons_of_not_sublist h1 hy htail]
          change suspPlus.map (topDownSuspSublistMap (d :: ys') (b :: xs') hy
                (List.cons_ne_nil d ys')) ≫
              collapseListToSuspCircle p (a :: b :: xs') =
            collapseListToSuspCircle p (a :: d :: ys')
          by_cases hap : a = p
          · subst hap
            rw [collapseListToSuspCircle_cons_cons_pos, collapseListToSuspCircle_cons_cons_pos,
              ← suspPlus.map_comp]
            exact congrArg suspPlus.map (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
          · rw [collapseListToSuspCircle_cons_cons_neg b xs' hap,
              collapseListToSuspCircle_cons_cons_neg d ys' hap, ← Category.assoc]
            exact congrArg (· ≫ suspPlusEquator.app (Δ[0] : SSet.{0}))
              (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-! ### 2. Minimal-element circle retraction and two-element chain leg splitting -/

/-- Minimal-element circle retraction `suspendedOrderComplexPoset Q ⟶ suspCircle` associated to a
minimal element `p : Q` (`∀ x : Q, ¬ x < p`). -/
noncomputable def minimalElementRetraction {Q : Type} [PartialOrder Q]
    (p : Q) (hmin : ∀ x : Q, ¬ x < p) :
    suspendedOrderComplexPoset Q ⟶ suspCircle :=
  let coc : Cocone (suspendedChainFunctor Q) :=
    { pt := suspCircle
      ι := {
        app := fun c ↦ collapseListToSuspCircle p (sortedChainList c)
        naturality := fun {c₁ c₂} f ↦
          (collapseListToSuspCircle_sublist hmin (sortedChainList_pairwise_lt c₂)
            (sortedChainList_sublist_of_le f.le) (sortedChainList_ne_nil c₁)).trans
            (Category.comp_id _).symm } }
  colimit.desc (suspendedChainFunctor Q) coc

@[simp, reassoc]
theorem ι_minimalElementRetraction {Q : Type} [PartialOrder Q]
    (p : Q) (hmin : ∀ x : Q, ¬ x < p) (c : PosetChain Q) :
    colimit.ι (suspendedChainFunctor Q) c ≫ minimalElementRetraction p hmin =
      collapseListToSuspCircle p (sortedChainList c) := by
  dsimp [minimalElementRetraction]
  exact colimit.ι_desc _ _

/-- Inclusion `suspCircle ⟶ suspendedOrderComplexPoset Q` of the chain leg `{p, p₀}` (`p < p₀`). -/
noncomputable def pairChainCircleInclusion {Q : Type} [PartialOrder Q] {p p₀ : Q}
    (hpp₀ : p < p₀) :
    suspCircle ⟶ suspendedOrderComplexPoset Q :=
  eqToHom (by rw [suspendedChainFunctor_obj, pairPosetChain_sortedList]; rfl) ≫
    colimit.ι (suspendedChainFunctor Q) (pairPosetChain hpp₀)

/-- `minimalElementRetraction p hmin` splits `pairChainCircleInclusion hpp₀`. -/
@[simp, reassoc]
theorem pairChainCircleInclusion_minimalElementRetraction {Q : Type} [PartialOrder Q]
    {p p₀ : Q} (hpp₀ : p < p₀) (hmin : ∀ x : Q, ¬ x < p) :
    pairChainCircleInclusion hpp₀ ≫ minimalElementRetraction p hmin = 𝟙 suspCircle := by
  dsimp [pairChainCircleInclusion]
  rw [Category.assoc, ι_minimalElementRetraction]
  have hsorted : sortedChainList (pairPosetChain hpp₀) = [p, p₀] := pairPosetChain_sortedList hpp₀
  have gen : ∀ (L : List Q) (hL : L = [p, p₀]),
      eqToHom (congrArg topDownSuspList hL.symm) ≫ collapseListToSuspCircle p L =
        𝟙 suspCircle := by
    rintro _ rfl
    rw [eqToHom_refl, Category.id_comp, collapseListToSuspCircle_cons_cons_pos]
    change suspPlus.map (SSet.stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{0})) = 𝟙 suspCircle
    have hterm : SSet.stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{0}) = 𝟙 (Δ[0] : SSet.{0}) :=
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hterm, suspPlus.map_id]
  exact gen (sortedChainList (pairPosetChain hpp₀)) hsorted

/-- When `p` is minimal in `Q` and `p < p₀`, the image of `suspCircleFundClass` along
`pairChainCircleInclusion hpp₀` is nonzero in $H_1(\widetilde{\Delta}(Q); \mathbb{Q})$. -/
theorem pairChainCircleInclusion_fundClass_ne_zero {Q : Type} [PartialOrder Q]
    {p p₀ : Q} (hpp₀ : p < p₀) (hmin : ∀ x : Q, ¬ x < p) :
    ModuleCat.Hom.hom (SSet.homologyMap (pairChainCircleInclusion hpp₀) (ModuleCat.of ℚ ℚ) 1)
      suspCircleFundClass ≠ 0 := by
  intro h0
  let R : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
  have hret : ModuleCat.Hom.hom (SSet.homologyMap (minimalElementRetraction p hmin) R 1)
      (ModuleCat.Hom.hom (SSet.homologyMap (pairChainCircleInclusion hpp₀) R 1)
        suspCircleFundClass) = suspCircleFundClass := by
    change ModuleCat.Hom.hom
      (SSet.homologyMap (pairChainCircleInclusion hpp₀) R 1 ≫
        SSet.homologyMap (minimalElementRetraction p hmin) R 1)
      suspCircleFundClass = suspCircleFundClass
    rw [← SSet.homologyMap_comp, pairChainCircleInclusion_minimalElementRetraction hpp₀ hmin,
      SSet.homologyMap_id]
    rfl
  rw [h0, map_zero] at hret
  exact suspCircleFundClass_ne_zero hret.symm

/-- Whenever a poset `Q` possesses a minimal element `p` strictly below some `p₀`, its suspended
order complex has nontrivial rational first homology $H_1(\widetilde{\Delta}(Q); \mathbb{Q})$. -/
theorem nontrivial_suspendedOrderComplexPoset_homology_one_of_minimal {Q : Type} [PartialOrder Q]
    {p p₀ : Q} (hpp₀ : p < p₀) (hmin : ∀ x : Q, ¬ x < p) :
    Nontrivial ↥(SSet.homology (suspendedOrderComplexPoset Q) (ModuleCat.of ℚ ℚ) 1) :=
  ⟨_, 0, pairChainCircleInclusion_fundClass_ne_zero hpp₀ hmin⟩

/-- On a two-element poset `Q = {p, p₀}` with `p < p₀`, `minimalElementRetraction` and
`pairChainCircleInclusion` are mutually inverse isomorphisms. -/
theorem minimalElementRetraction_pairChainCircleInclusion_of_two_elems {Q : Type} [PartialOrder Q]
    {p p₀ : Q} (hpp₀ : p < p₀) (hmin : ∀ x : Q, ¬ x < p) (htwo : ∀ x : Q, x = p ∨ x = p₀) :
    minimalElementRetraction p hmin ≫ pairChainCircleInclusion hpp₀ =
      𝟙 (suspendedOrderComplexPoset Q) := by
  apply colimit.hom_ext
  intro c
  rw [Category.comp_id, ι_minimalElementRetraction_assoc]
  have hcases : c = singletonPosetChain p ∨ c = singletonPosetChain p₀ ∨
      c = pairPosetChain hpp₀ := by
    classical
    by_cases hpc : p ∈ c.finset <;> by_cases hp₀c : p₀ ∈ c.finset
    · right; right; ext x; rcases htwo x with rfl | rfl <;> simp [hpc, hp₀c]
    · left; ext x; rcases htwo x with rfl | rfl <;> simp [hpc, hp₀c, hpp₀.ne']
    · right; left; ext x; rcases htwo x with rfl | rfl <;> simp [hpc, hp₀c, hpp₀.ne]
    · obtain ⟨x, hx⟩ := c.nonempty
      rcases htwo x with rfl | rfl <;> contradiction
  rcases hcases with rfl | rfl | rfl
  · have hle_pair : singletonPosetChain p ≤ pairPosetChain hpp₀ := by
      intro x hx; rw [(mem_singletonPosetChain_iff _ _).mp hx]; simp
    rw [← colimit.w (suspendedChainFunctor Q) (homOfLE hle_pair)]
    dsimp [pairChainCircleInclusion]
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    have gen : ∀ (L₁ L₂ : List Q) (_ : L₁ = [p]) (_ : L₂ = [p, p₀])
        (hs : List.Sublist L₁ L₂) (hne : L₁ ≠ [])
        (h : suspCircle = topDownSuspList L₂),
        collapseListToSuspCircle p L₁ ≫ eqToHom h = topDownSuspSublistMap L₁ L₂ hs hne := by
      rintro _ _ rfl rfl hs hne h
      have hid : collapseListToSuspCircle p [p] ≫ eqToHom h = collapseListToSuspCircle p [p] :=
        (congrArg (collapseListToSuspCircle p [p] ≫ ·)
          (congrArg eqToHom (Subsingleton.elim h rfl))).trans (Category.comp_id _)
      refine hid.trans ?_
      rw [collapseListToSuspCircle_singleton_pos]
      have hnd : ([p, p₀] : List Q).Nodup := by simp [hpp₀.ne]
      have hs0 : List.Sublist [p] [p, p₀] := .cons_cons p (.cons p₀ .slnil)
      rw [sublist_eq_of_nodup hnd hs hs0,
        topDownSuspSublistMap_singleton_cons_cons hs0 (by simp [hpp₀.ne])]
      rfl
    exact gen _ _ (singletonPosetChain_sortedList p) (pairPosetChain_sortedList hpp₀) _ _ _
  · have hle_pair : singletonPosetChain p₀ ≤ pairPosetChain hpp₀ := by
      intro x hx; rw [(mem_singletonPosetChain_iff _ _).mp hx]; simp
    rw [← colimit.w (suspendedChainFunctor Q) (homOfLE hle_pair)]
    dsimp [pairChainCircleInclusion]
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    have gen : ∀ (L₁ L₂ : List Q) (_ : L₁ = [p₀]) (_ : L₂ = [p, p₀])
        (hs : List.Sublist L₁ L₂) (hne : L₁ ≠ [])
        (h : suspCircle = topDownSuspList L₂),
        collapseListToSuspCircle p L₁ ≫ eqToHom h = topDownSuspSublistMap L₁ L₂ hs hne := by
      rintro _ _ rfl rfl hs hne h
      have hid : collapseListToSuspCircle p [p₀] ≫ eqToHom h = collapseListToSuspCircle p [p₀] :=
        (congrArg (collapseListToSuspCircle p [p₀] ≫ ·)
          (congrArg eqToHom (Subsingleton.elim h rfl))).trans (Category.comp_id _)
      refine hid.trans ?_
      rw [collapseListToSuspCircle_singleton_neg hpp₀.ne']
      have hnd : ([p, p₀] : List Q).Nodup := by simp [hpp₀.ne]
      have hs0 : List.Sublist [p₀] [p, p₀] := .cons p (.refl [p₀])
      rw [sublist_eq_of_nodup hnd hs hs0,
        topDownSuspSublistMap_cons_of_sublist hs0 (.refl [p₀]) (List.cons_ne_nil p₀ []),
        topDownSuspSublistMap_refl, Category.id_comp]
      rfl
    exact gen _ _ (singletonPosetChain_sortedList p₀) (pairPosetChain_sortedList hpp₀) _ _ _
  · dsimp [pairChainCircleInclusion]
    have gen : ∀ (L : List Q) (_ : L = [p, p₀]) (h : suspCircle = topDownSuspList L),
        collapseListToSuspCircle p L ≫ eqToHom h = 𝟙 _ := by
      rintro _ rfl h
      have hid : collapseListToSuspCircle p [p, p₀] ≫ eqToHom h =
          collapseListToSuspCircle p [p, p₀] :=
        (congrArg (collapseListToSuspCircle p [p, p₀] ≫ ·)
          (congrArg eqToHom (Subsingleton.elim h rfl))).trans (Category.comp_id _)
      refine hid.trans ?_
      rw [collapseListToSuspCircle_cons_cons_pos]
      change suspPlus.map (SSet.stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{0})) = 𝟙 suspCircle
      have hterm : SSet.stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{0}) = 𝟙 _ :=
        SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hterm, suspPlus.map_id]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (gen _ (pairPosetChain_sortedList hpp₀) _)).trans
        (Category.id_comp _))

/-- Canonical isomorphism `suspendedOrderComplexPoset Q ≅ suspCircle` on any two-element poset
`Q = {p < p₀}`. -/
noncomputable def pairPosetOrderComplexIsoSuspCircle {Q : Type} [PartialOrder Q]
    {p p₀ : Q} (hpp₀ : p < p₀) (hmin : ∀ x : Q, ¬ x < p) (htwo : ∀ x : Q, x = p ∨ x = p₀) :
    suspendedOrderComplexPoset Q ≅ suspCircle where
  hom := minimalElementRetraction p hmin
  inv := pairChainCircleInclusion hpp₀
  hom_inv_id := minimalElementRetraction_pairChainCircleInclusion_of_two_elems hpp₀ hmin htwo
  inv_hom_id := pairChainCircleInclusion_minimalElementRetraction hpp₀ hmin

/-! ### 3. Functoriality along order-embeddings and vanishing on subposets avoiding `p` -/

private lemma collapseListToSuspCircle_map {S T : Type} {f : S → T} (hf : Function.Injective f)
    (p : S) :
    ∀ (l : List S) (_ : l ≠ []),
      (topDownSuspListMapIso f l).hom ≫ collapseListToSuspCircle (f p) (l.map f) =
        collapseListToSuspCircle p l
  | [], hl => absurd rfl hl
  | [a], _ => by
    refine (Category.id_comp (collapseListToSuspCircle (f p) [f a])).trans ?_
    by_cases hap : a = p
    · subst hap; simp
    · exact (collapseListToSuspCircle_singleton_neg fun h ↦ hap (hf h)).trans
        (collapseListToSuspCircle_singleton_neg hap).symm
  | a :: b :: ys, _ => by
    rw [topDownSuspListMapIso_cons_cons]
    by_cases hap : a = p
    · subst hap
      change suspPlus.map (topDownSuspListMapIso f (b :: ys)).hom ≫
          collapseListToSuspCircle (f a) (f a :: f b :: ys.map f) =
        collapseListToSuspCircle a (a :: b :: ys)
      rw [collapseListToSuspCircle_cons_cons_pos, collapseListToSuspCircle_cons_cons_pos,
        ← suspPlus.map_comp]
      exact congrArg suspPlus.map (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    · have hfap : f a ≠ f p := fun h ↦ hap (hf h)
      change suspPlus.map (topDownSuspListMapIso f (b :: ys)).hom ≫
          collapseListToSuspCircle (f p) (f a :: f b :: ys.map f) =
        collapseListToSuspCircle p (a :: b :: ys)
      rw [collapseListToSuspCircle_cons_cons_neg _ _ hfap,
        collapseListToSuspCircle_cons_cons_neg _ _ hap, ← Category.assoc]
      exact congrArg (· ≫ suspPlusEquator.app (Δ[0] : SSet.{0}))
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- Naturality of `minimalElementRetraction` under an order-embedding `f : S ↪o T`. -/
theorem suspendedOrderComplexMap_minimalElementRetraction {S T : Type}
    [PartialOrder S] [PartialOrder T] (f : S ↪o T) (p : S)
    (hminT : ∀ y : T, ¬ y < f p) :
    suspendedOrderComplexMapOfOrderEmbedding f ≫ minimalElementRetraction (f p) hminT =
      minimalElementRetraction p (fun x hx ↦ hminT (f x) (f.strictMono hx)) := by
  apply colimit.hom_ext
  intro c
  rw [suspendedOrderComplexMapOfOrderEmbedding_ι_assoc, ι_minimalElementRetraction,
    ι_minimalElementRetraction, suspendedChainNatIsoOfOrderEmbedding_hom_app]
  let d := (PartialOrder.NonemptyFiniteChains.orderHomMap f.toOrderHom) c
  have hord : (sortedChainList c).map f = sortedChainList d :=
    (sortedChainList_orderHomMap f c).symm
  have hstep :
      eqToHom (by rw [sortedChainList_orderHomMap, topDownSuspList_map]) ≫
        collapseListToSuspCircle (f p) (sortedChainList d) =
      (topDownSuspListMapIso f (sortedChainList c)).hom ≫
        collapseListToSuspCircle (f p) ((sortedChainList c).map f) := by
    have gen : ∀ (L : List T) (_ : L = sortedChainList d)
        (h0 : topDownSuspList (sortedChainList c) = topDownSuspList (sortedChainList d))
        (h1 : topDownSuspList (sortedChainList c) = topDownSuspList L),
        eqToHom h0 ≫ collapseListToSuspCircle (f p) (sortedChainList d) =
          eqToHom h1 ≫ collapseListToSuspCircle (f p) L := by
      rintro _ rfl h0 h1; rfl
    exact gen ((sortedChainList c).map f) hord _ (topDownSuspList_map f (sortedChainList c)).symm
  exact hstep.trans
    (collapseListToSuspCircle_map f.injective p (sortedChainList c) (sortedChainList_ne_nil c))

/-- Compatibility of `pairChainCircleInclusion` with an order-embedding `f : S ↪o T`. -/
theorem pairChainCircleInclusion_comp_map {S T : Type}
    [PartialOrder S] [PartialOrder T] (f : S ↪o T) {p p₀ : S} (hpp₀ : p < p₀) :
    pairChainCircleInclusion hpp₀ ≫ suspendedOrderComplexMapOfOrderEmbedding f =
      pairChainCircleInclusion (f.strictMono hpp₀) := by
  dsimp [pairChainCircleInclusion]
  rw [Category.assoc, suspendedOrderComplexMapOfOrderEmbedding_ι,
    suspendedChainNatIsoOfOrderEmbedding_hom_app, ← Category.assoc, eqToHom_trans]
  have hc : (PartialOrder.NonemptyFiniteChains.orderHomMap f.toOrderHom) (pairPosetChain hpp₀) =
      pairPosetChain (f.strictMono hpp₀) := by
    ext y
    simp only [PartialOrder.NonemptyFiniteChains.orderHomMap_coe,
      PartialOrder.NonemptyFiniteChains.mem_map_iff, mem_pairPosetChain_iff]
    aesop
  have gen : ∀ (c₁ c₂ : PosetChain T) (_ : c₁ = c₂)
      (h₁ : suspCircle = (suspendedChainFunctor T).obj c₁)
      (h₂ : suspCircle = (suspendedChainFunctor T).obj c₂),
      eqToHom h₁ ≫ colimit.ι (suspendedChainFunctor T) c₁ =
        eqToHom h₂ ≫ colimit.ι (suspendedChainFunctor T) c₂ := by
    rintro c₁ _ rfl h₁ h₂; rfl
  exact gen _ _ hc _ _

/-- If a subposet `S ⊆ T` does not contain `p`, then every chain in `S` avoids `p`, so the
composite `suspendedOrderComplexSubsetMap hST ≫ minimalElementRetraction ⟨p, hpT⟩ hminT` factors
through `Δ[0]` via the equator basepoint inclusion. -/
theorem suspendedOrderComplexSubsetMap_minimalElementRetraction_of_notMem
    {P : Type} [PartialOrder P] {S T : Set P} (hST : S ⊆ T) {p : P} (hpT : p ∈ T)
    (hminT : ∀ y : ↥T, ¬ y < (⟨p, hpT⟩ : ↥T)) (hpS : p ∉ S) :
    suspendedOrderComplexSubsetMap hST ≫ minimalElementRetraction (⟨p, hpT⟩ : ↥T) hminT =
      SSet.stdSimplex.isTerminalObj₀.from (suspendedOrderComplex S) ≫
        suspPlusEquator.app (Δ[0] : SSet.{0}) := by
  let pT : ↥T := ⟨p, hpT⟩
  apply colimit.hom_ext
  intro c
  rw [suspendedOrderComplexSubsetMap_def, suspendedOrderComplexMapOfOrderEmbedding_ι_assoc,
    ι_minimalElementRetraction]
  let d := (PartialOrder.NonemptyFiniteChains.orderHomMap (subsetOrderEmbedding hST).toOrderHom) c
  have hp_not_d : pT ∉ sortedChainList d := by
    rw [mem_sortedChainList_iff]
    simp only [d, PartialOrder.NonemptyFiniteChains.orderHomMap_coe,
      PartialOrder.NonemptyFiniteChains.mem_map_iff, Subtype.exists]
    rintro ⟨x, hxS, _, hxp⟩
    have hxp' : x = p := congrArg Subtype.val hxp
    exact hpS (hxp' ▸ hxS)
  rw [collapseListToSuspCircle_eq_equator_of_notMem pT (sortedChainList_ne_nil d) hp_not_d]
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ suspPlusEquator.app (Δ[0] : SSet.{0}))
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)).trans (Category.assoc _ _ _))

/-- If a subposet `S ⊆ T` avoids a minimal element `p ∈ minElements T`, then the composite
`suspendedOrderComplexSubsetMap hST ≫ minimalElementRetraction` vanishes on positive-degree
homology $H_{k + 1}$ over any coefficient ring `k₀`. -/
theorem homologyMap_minimalElementRetraction_eq_zero_of_notMem {P : Type} [PartialOrder P]
    {S T : Set P} (hST : S ⊆ T) {p : P} (hpT : p ∈ minElements T) (hpS : p ∉ S)
    {k₀ : Type} [Ring k₀] (k : ℕ) :
    SSet.homologyMap
        (suspendedOrderComplexSubsetMap hST ≫
          minimalElementRetraction (⟨p, (mem_minElements_iff_eq.mp hpT).1⟩ : ↥T)
            (fun y hy ↦ hy.ne (Subtype.ext ((mem_minElements_iff_eq.mp hpT).2 y.1 y.2 hy.le))))
        (ModuleCat.of k₀ k₀) (k + 1) = 0 := by
  let R : ModuleCat.{0} k₀ := ModuleCat.of k₀ k₀
  rw [suspendedOrderComplexSubsetMap_minimalElementRetraction_of_notMem hST
      (mem_minElements_iff_eq.mp hpT).1 _ hpS,
    SSet.homologyMap_comp]
  have hz : IsZero (SSet.homology (Δ[0] : SSet.{0}) R (k + 1)) :=
    SSet.isZero_homology_of_hasDimensionLT (Δ[0] : SSet.{0}) R (k + 1) 1 (by omega)
  have hf0 : SSet.homologyMap
      (SSet.stdSimplex.isTerminalObj₀.from (suspendedOrderComplex S)) R (k + 1) = 0 :=
    hz.eq_of_tgt _ 0
  rw [hf0, Limits.zero_comp]

/-! ### 4. Chain-prepend homology vanishing in all positive degrees -/

/-- Prepending an element `q` strictly below every element of a nonempty chain `c : PosetChain Q`
yields a strictly larger chain `{q} ∪ c`. -/
noncomputable def consPosetChain {Q : Type} [PartialOrder Q] (c : PosetChain Q) {q : Q}
    (hq : ∀ x ∈ c.finset, q < x) : PosetChain Q where
  finset := by classical exact insert q c.finset
  nonempty := by classical exact Finset.insert_nonempty q c.finset
  comparable a b := by
    classical
    rcases Finset.mem_insert.mp a.2 with haq | hac
    · rcases Finset.mem_insert.mp b.2 with hbq | hbc
      · left; change a.1 ≤ b.1; rw [haq, hbq]
      · left; change a.1 ≤ b.1; rw [haq]; exact (hq b.1 hbc).le
    · rcases Finset.mem_insert.mp b.2 with hbq | hbc
      · right; change b.1 ≤ a.1; rw [hbq]; exact (hq a.1 hac).le
      · exact c.comparable ⟨a.1, hac⟩ ⟨b.1, hbc⟩

@[simp, grind =]
theorem mem_consPosetChain_iff {Q : Type} [PartialOrder Q] (c : PosetChain Q) {q : Q}
    (hq : ∀ x ∈ c.finset, q < x) (x : Q) :
    x ∈ (consPosetChain c hq).finset ↔ x = q ∨ x ∈ c.finset := by
  classical
  simp [consPosetChain]

theorem le_consPosetChain {Q : Type} [PartialOrder Q] (c : PosetChain Q) {q : Q}
    (hq : ∀ x ∈ c.finset, q < x) :
    c ≤ consPosetChain c hq := by
  intro x hx; rw [mem_consPosetChain_iff]; exact Or.inr hx

@[simp]
theorem consPosetChain_sortedList {Q : Type} [PartialOrder Q] (c : PosetChain Q) {q : Q}
    (hq : ∀ x ∈ c.finset, q < x) :
    sortedChainList (consPosetChain c hq) = q :: sortedChainList c := by
  apply sortedChainList_eq_of_pairwise
  · rw [List.pairwise_cons]
    exact ⟨fun x hx ↦ hq x ((mem_sortedChainList_iff c x).mp hx), sortedChainList_pairwise_lt c⟩
  · intro x; simp [mem_sortedChainList_iff]

/-- Prepending `q` strictly below every element of `c` induces a diagram map
`Δ̃(c) ⟶ Δ̃(consPosetChain c hq)` that factors through `suspPlusEquator`, and therefore induces `0`
on positive-degree homology $H_{k + 1}$ over any coefficient ring `k₀`. -/
theorem suspendedChainFunctor_map_consPosetChain_homologyMap_succ_eq_zero
    {Q : Type} [PartialOrder Q] (c : PosetChain Q) {q : Q} (hq : ∀ x ∈ c.finset, q < x)
    {k₀ : Type} [Ring k₀] (k : ℕ) :
    SSet.homologyMap ((suspendedChainFunctor Q).map (homOfLE (le_consPosetChain c hq)))
      (ModuleCat.of k₀ k₀) (k + 1) = 0 := by
  rcases List.exists_cons_of_ne_nil (sortedChainList_ne_nil c) with ⟨p, xs, hp_eq⟩
  have hd_eq : sortedChainList (consPosetChain c hq) = q :: p :: xs := by
    rw [consPosetChain_sortedList, hp_eq]
  have heqL : (suspendedChainFunctor Q).obj c = topDownSuspList (p :: xs) := by
    rw [suspendedChainFunctor_obj, hp_eq]
  have heqR : suspPlus.obj (topDownSuspList (p :: xs)) =
      (suspendedChainFunctor Q).obj (consPosetChain c hq) := by
    rw [suspendedChainFunctor_obj, hd_eq]; rfl
  have hfac : (suspendedChainFunctor Q).map (homOfLE (le_consPosetChain c hq)) =
      eqToHom heqL ≫ suspPlusEquator.app (topDownSuspList (p :: xs)) ≫ eqToHom heqR := by
    rw [suspendedChainFunctor_map]
    have gen : ∀ (A B : List Q) (_ : A = p :: xs) (_ : B = q :: p :: xs)
        (hs : List.Sublist A B) (hne : A ≠ [])
        (h₁ : topDownSuspList A = topDownSuspList (p :: xs))
        (h₂ : suspPlus.obj (topDownSuspList (p :: xs)) = topDownSuspList B),
        topDownSuspSublistMap A B hs hne =
          eqToHom h₁ ≫ suspPlusEquator.app (topDownSuspList (p :: xs)) ≫ eqToHom h₂ := by
      rintro _ _ rfl rfl hs hne h₁ h₂
      have : h₁ = rfl := Subsingleton.elim _ _
      have : h₂ = rfl := Subsingleton.elim _ _
      subst_vars
      simp only [eqToHom_refl, Category.id_comp]
      rw [topDownSuspSublistMap_cons_of_sublist hs (.refl (p :: xs)) hne,
        topDownSuspSublistMap_refl, Category.id_comp]
      exact (Category.comp_id _).symm
    exact gen _ _ hp_eq hd_eq
      (sortedChainList_sublist_of_le (le_consPosetChain c hq))
      (sortedChainList_ne_nil c) heqL heqR
  rw [hfac, SSet.homologyMap_comp, SSet.homologyMap_comp,
    homologyMap_suspPlusEquator_succ_eq_zero, Limits.zero_comp, Limits.comp_zero]

/-- For any chain `c` in `Q` bounded strictly below by some `q ∈ Q`, the colimit leg
`colimit.ι (suspendedChainFunctor Q) c` induces `0` on $H_{k + 1}$ for all `k : ℕ`. -/
theorem colimit_ι_homologyMap_succ_eq_zero_of_lt
    {Q : Type} [PartialOrder Q] (c : PosetChain Q) {q : Q} (hq : ∀ x ∈ c.finset, q < x)
    {k₀ : Type} [Ring k₀] (k : ℕ) :
    SSet.homologyMap (colimit.ι (suspendedChainFunctor Q) c) (ModuleCat.of k₀ k₀) (k + 1) = 0 := by
  rw [← colimit.w (suspendedChainFunctor Q) (homOfLE (le_consPosetChain c hq)),
    SSet.homologyMap_comp,
    suspendedChainFunctor_map_consPosetChain_homologyMap_succ_eq_zero c hq k,
    Limits.zero_comp]

/-- Three-element chain `{q, p, p₀}` in a poset `Q` when `q < p` and `p < p₀`. -/
noncomputable def triplePosetChain {Q : Type} [PartialOrder Q] {q p p₀ : Q}
    (hqp : q < p) (hpp₀ : p < p₀) : PosetChain Q :=
  consPosetChain (pairPosetChain hpp₀) fun x hx ↦ by
    rcases (mem_pairPosetChain_iff hpp₀ x).mp hx with rfl | rfl
    · exact hqp
    · exact hqp.trans hpp₀

@[simp, grind =]
theorem mem_triplePosetChain_iff {Q : Type} [PartialOrder Q] {q p p₀ : Q}
    (hqp : q < p) (hpp₀ : p < p₀) (x : Q) :
    x ∈ (triplePosetChain hqp hpp₀).finset ↔ x = q ∨ x = p ∨ x = p₀ := by
  simp [triplePosetChain]

@[simp]
theorem triplePosetChain_sortedList {Q : Type} [PartialOrder Q] {q p p₀ : Q}
    (hqp : q < p) (hpp₀ : p < p₀) :
    sortedChainList (triplePosetChain hqp hpp₀) = [q, p, p₀] := by
  simp [triplePosetChain]

/-- When `q < p` is present in `Q`, `pairChainCircleInclusion hpp₀` induces `0` on `H_{k + 1}`. -/
theorem chainPrepend_homologyMap_succ_eq_zero {Q : Type} [PartialOrder Q]
    {q p p₀ : Q} (hqp : q < p) (hpp₀ : p < p₀) {k₀ : Type} [Ring k₀] (k : ℕ) :
    SSet.homologyMap (pairChainCircleInclusion hpp₀) (ModuleCat.of k₀ k₀) (k + 1) = 0 := by
  dsimp [pairChainCircleInclusion]
  rw [SSet.homologyMap_comp, colimit_ι_homologyMap_succ_eq_zero_of_lt (pairPosetChain hpp₀)
    (q := q) (fun x hx ↦ by
      rcases (mem_pairPosetChain_iff hpp₀ x).mp hx with rfl | rfl
      · exact hqp
      · exact hqp.trans hpp₀) k,
    Limits.comp_zero]

/-- Specialization of `chainPrepend_homologyMap_succ_eq_zero` to degree `1` (`H_1`). -/
theorem chainPrepend_homologyMap_one_eq_zero {Q : Type} [PartialOrder Q]
    {q p p₀ : Q} (hqp : q < p) (hpp₀ : p < p₀) {k₀ : Type} [Ring k₀] :
    SSet.homologyMap (pairChainCircleInclusion hpp₀) (ModuleCat.of k₀ k₀) 1 = 0 :=
  chainPrepend_homologyMap_succ_eq_zero hqp hpp₀ 0

end Papers.arxiv_2208_01450
