module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Paul Doignon, Kota Saito, "Adjacencies
   on random ordering polytopes and flow polytopes", arXiv:2207.06925v1,
   https://arxiv.org/abs/2207.06925. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_06925.FacetAdjacency
public import Mathlib.Order.Defs.Unbundled
public import Mathlib.Order.RelClasses

import Mathlib.Analysis.Convex.Extreme
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Basic

/-!
# The Multiple Choice Polytope and Falmagne Theorem

Formalization of Section 3 (`SEC_MCP`) of Jean-Paul Doignon and Kota Saito, *Adjacencies on
random ordering polytopes and flow polytopes* (`arXiv:2207.06925v1`): linear orderings, the
Multiple Choice Model, Fiorini's network $D_{\mathrm{LO}}^{\mathcal{C}}$, the Möbius linear
isomorphism $\rho$ / $\sigma$, the ending-set path correspondence, and Falmagne's theorem.

## Main declarations

- `Papers.«arxiv-2207.06925».LinearOrdering`, `Papers.«arxiv-2207.06925».ChoicePair`,
  `Papers.«arxiv-2207.06925».probSimplex`, `Papers.«arxiv-2207.06925».mcmLinearMap`,
  `Papers.«arxiv-2207.06925».mcp`: linear orderings, beginning/ending sets, probability simplex,
  Multiple Choice Model, and Multiple Choice Polytope $\mathcal{P}_{\mathrm{MC}}^{\mathcal{C}}$.
- `Papers.«arxiv-2207.06925».dloDigraph`, `Papers.«arxiv-2207.06925».qCoord`,
  `Papers.«arxiv-2207.06925».rhoLinearEquiv`, `Papers.«arxiv-2207.06925».endingSetPath`,
  `Papers.«arxiv-2207.06925».rhoMap_image_mcp`, `Papers.«arxiv-2207.06925».falmagne_theorem`:
  Fiorini's network $D_{\mathrm{LO}}^{\mathcal{C}}$, Möbius transform $\rho$ / $\sigma$,
  ending-set paths, and Falmagne's characterization of $\mathcal{P}_{\mathrm{MC}}^{\mathcal{C}}$.

## Source correspondence

- `SEC_MCP`: `LinearOrdering`, `ChoicePair`, `probSimplex`, `pointOfLinearOrdering`,
  `mcmLinearMap`, `mcp`, `dloDigraph`, `qCoord`, `rhoMap`, `sigmaMap`, `rhoLinearEquiv`,
  `endingSetPath`, `rhoMap_pointOfLinearOrdering`, `isSTPath_dloDigraph_iff`,
  `rhoMap_image_mcp`, `falmagne_theorem`.
-/

@[expose] public section

open Set Finset Function Relation TauCeti

namespace Papers.arxiv_2207_06925

/-! ### Linear orderings, beginning sets, and ending sets -/

section LinearOrderings

/-- A strict linear ordering on a choice set `C`, represented on Mathlib's canonical
`IsStrictTotalOrder` relation class (`L.1 x y` denotes `x >_L y`). -/
abbrev LinearOrdering (C : Type*) : Type _ :=
  {gt : C → C → Prop // IsStrictTotalOrder C gt}

scoped instance instIsStrictTotalOrderLinearOrdering {C : Type*} (L : LinearOrdering C) :
    IsStrictTotalOrder C L.1 := L.2

namespace LinearOrdering

variable {C : Type*}

/-- Strict preference relation `i >_L j` of a linear ordering `L`. -/
abbrev gt (L : LinearOrdering C) : C → C → Prop := L.1

lemma gt_def (L : LinearOrdering C) : L.gt = L.1 := rfl

/-- Proof that `L.gt` is a strict total order on `C`. -/
lemma sto (L : LinearOrdering C) : IsStrictTotalOrder C L.1 := L.2

/-- Extensionality for strict linear orderings. -/
lemma ext {L₁ L₂ : LinearOrdering C} (h : ∀ x y, L₁.1 x y ↔ L₂.1 x y) :
    L₁ = L₂ :=
  Subtype.ext (funext₂ fun x y ↦ propext (h x y))

scoped[Papers.arxiv_2207_06925] attribute [ext] LinearOrdering.ext

/-- Convert a strict linear ordering `L` on `C` into a `LinearOrder C` (with `x < y` given by
`L.gt x y`). -/
@[instance_reducible]
noncomputable def toLinearOrder (L : LinearOrdering C) : LinearOrder C :=
  let _ : IsStrictTotalOrder C L.1 := L.2
  let _ : DecidableRel L.1 := Classical.decRel L.1
  linearOrderOfSTO L.1

@[simp] lemma toLinearOrder_lt_iff (L : LinearOrdering C) (x y : C) :
    @LT.lt C L.toLinearOrder.toLT x y ↔ L.gt x y :=
  Iff.rfl

/-- Weak preference `i ≥_L j` induced by a strict linear ordering `L`. -/
def ge (L : LinearOrdering C) (i j : C) : Prop := i = j ∨ L.gt i j

lemma ge_def (L : LinearOrdering C) (i j : C) : L.ge i j = (i = j ∨ L.gt i j) := rfl

lemma trichotomous_or (L : LinearOrdering C) (i j : C) : L.gt i j ∨ i = j ∨ L.gt j i := by
  by_cases h1 : L.gt i j
  · exact Or.inl h1
  · by_cases h2 : L.gt j i
    · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl (Std.Trichotomous.trichotomous i j h1 h2))

lemma ge_refl (L : LinearOrdering C) (i : C) : L.ge i i := Or.inl rfl

lemma ge_trans (L : LinearOrdering C) {i j k : C} (hij : L.ge i j) (hjk : L.ge j k) :
    L.ge i k := by
  rcases hij with rfl | hij
  · exact hjk
  · rcases hjk with rfl | hjk
    · exact Or.inr hij
    · exact Or.inr (_root_.trans hij hjk)

lemma ge_antisymm (L : LinearOrdering C) {i j : C} (hij : L.ge i j) (hji : L.ge j i) :
    i = j := by
  rcases hij with rfl | hij
  · rfl
  · rcases hji with rfl | hji
    · rfl
    · exact absurd hji (asymm_of L.gt hij)

lemma ge_total (L : LinearOrdering C) (i j : C) : L.ge i j ∨ L.ge j i := by
  rcases L.trichotomous_or i j with h | rfl | h
  · exact Or.inl (Or.inr h)
  · exact Or.inl (L.ge_refl i)
  · exact Or.inr (Or.inr h)

lemma ge_iff_not_gt (L : LinearOrdering C) {i j : C} : L.ge i j ↔ ¬ L.gt j i := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro (rfl | h)
    · exact irrefl_of L.gt _
    · exact asymm_of L.gt h
  · rcases L.trichotomous_or i j with h' | rfl | h'
    · exact Or.inr h'
    · exact Or.inl rfl
    · exact absurd h' h

theorem instFinite [Finite C] : Finite (LinearOrdering C) := by
  classical
  refine Finite.of_injective (fun L : LinearOrdering C ↦ fun x y ↦ decide (L.gt x y))
    fun L₁ L₂ h ↦ ?_
  ext x y; simpa only [decide_eq_decide] using congrFun (congrFun h x) y

scoped[Papers.arxiv_2207_06925] attribute [instance] LinearOrdering.instFinite

/-- `Fintype` instance on `LinearOrdering C` when `C` is finite. -/
@[instance_reducible] noncomputable def instFintype [Finite C] : Fintype (LinearOrdering C) :=
  Fintype.ofFinite _

scoped[Papers.arxiv_2207_06925] attribute [instance] LinearOrdering.instFintype

/-- The beginning set `L⁻(i) = {j ∈ C | j ≥_L i}`. -/
noncomputable def beginningSet [Fintype C] (L : LinearOrdering C) (i : C) : Finset C :=
  let _ : DecidablePred (fun j : C ↦ L.ge j i) := fun j ↦ Classical.propDecidable (L.ge j i)
  Finset.univ.filter fun j ↦ L.ge j i

lemma beginningSet_def [Fintype C] (L : LinearOrdering C) (i : C) : L.beginningSet i =
    @Finset.filter C (fun j ↦ L.ge j i) (fun j ↦ Classical.propDecidable (L.ge j i)) Finset.univ :=
  rfl

@[simp, grind =] theorem mem_beginningSet_iff [Fintype C] (L : LinearOrdering C) (i j : C) :
    j ∈ L.beginningSet i ↔ L.ge j i := by classical simp [beginningSet]

theorem self_mem_beginningSet [Fintype C] (L : LinearOrdering C) (i : C) :
    i ∈ L.beginningSet i := (mem_beginningSet_iff L i i).mpr (L.ge_refl i)

/-- The ending set `L(i) = {j ∈ C | i ≥_L j}`. -/
noncomputable def endingSet [Fintype C] (L : LinearOrdering C) (i : C) : Finset C :=
  let _ : DecidablePred (fun j : C ↦ L.ge i j) := fun j ↦ Classical.propDecidable (L.ge i j)
  Finset.univ.filter fun j ↦ L.ge i j

lemma endingSet_def [Fintype C] (L : LinearOrdering C) (i : C) : L.endingSet i =
    @Finset.filter C (fun j ↦ L.ge i j) (fun j ↦ Classical.propDecidable (L.ge i j)) Finset.univ :=
  rfl

@[simp, grind =] theorem mem_endingSet_iff [Fintype C] (L : LinearOrdering C) (i j : C) :
    j ∈ L.endingSet i ↔ L.ge i j := by classical simp [endingSet]

theorem self_mem_endingSet [Fintype C] (L : LinearOrdering C) (i : C) :
    i ∈ L.endingSet i := (mem_endingSet_iff L i i).mpr (L.ge_refl i)

theorem beginningSet_injective [Fintype C] (L : LinearOrdering C) : Injective L.beginningSet :=
  fun _ _ h ↦ L.ge_antisymm ((mem_beginningSet_iff L _ _).mp (h ▸ L.self_mem_beginningSet _))
    ((mem_beginningSet_iff L _ _).mp (h.symm ▸ L.self_mem_beginningSet _))

theorem endingSet_injective [Fintype C] (L : LinearOrdering C) : Injective L.endingSet :=
  fun _ _ h ↦ L.ge_antisymm ((mem_endingSet_iff L _ _).mp (h.symm ▸ L.self_mem_endingSet _))
    ((mem_endingSet_iff L _ _).mp (h ▸ L.self_mem_endingSet _))

/-- Reversed strict linear ordering `i >_{Lᵒᵖ} j ↔ j >_L i`. -/
def rev (L : LinearOrdering C) : LinearOrdering C :=
  ⟨fun x y ↦ L.gt y x,
    { irrefl := fun x h ↦ irrefl_of L.gt x h
      trans := fun _ _ _ h1 h2 ↦ _root_.trans h2 h1
      trichotomous := fun x y h1 h2 ↦
        (@Std.Trichotomous.trichotomous C L.gt L.2.toTrichotomous y x h1 h2).symm }⟩

lemma existsUnique_max_of_nonempty (L : LinearOrdering C) {S : Finset C}
    (hS : S.Nonempty) : ∃! i ∈ S, ∀ j ∈ S, L.ge i j := by
  classical
  have hex : ∃ i ∈ S, ∀ j ∈ S, L.ge i j := by
    induction S using Finset.induction_on with
    | empty => exact absurd hS Finset.not_nonempty_empty
    | @insert a s _ ih =>
      rcases s.eq_empty_or_nonempty with rfl | hs
      · exact ⟨a, Finset.mem_singleton_self a, fun j hj ↦ by
          rw [Finset.mem_singleton.mp hj]; exact L.ge_refl a⟩
      · obtain ⟨m, hm, hmax⟩ := ih hs
        rcases L.ge_total a m with ham | hma
        · exact ⟨a, Finset.mem_insert_self a s, fun j hj ↦ (Finset.mem_insert.mp hj).elim
            (fun h ↦ h ▸ L.ge_refl a) (fun h ↦ L.ge_trans ham (hmax j h))⟩
        · exact ⟨m, Finset.mem_insert_of_mem hm, fun j hj ↦ (Finset.mem_insert.mp hj).elim
            (fun h ↦ h ▸ hma) (fun h ↦ hmax j h)⟩
  obtain ⟨i, hiS, himax⟩ := hex
  exact ⟨i, ⟨hiS, himax⟩, fun k ⟨hkS, hkmax⟩ ↦ L.ge_antisymm (hkmax i hiS) (himax k hkS)⟩

lemma existsUnique_min_of_nonempty (L : LinearOrdering C) {S : Finset C}
    (hS : S.Nonempty) : ∃! i ∈ S, ∀ j ∈ S, L.ge j i := by
  obtain ⟨i, hi, huniq⟩ := L.rev.existsUnique_max_of_nonempty hS
  refine ⟨i, ⟨hi.1, fun j hj ↦ (hi.2 j hj).elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr h)⟩,
    fun k ⟨hkS, hkmin⟩ ↦ huniq k ⟨hkS, fun j hj ↦
      (hkmin j hj).elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr h)⟩⟩

/-- A subset `S` is a beginning set of `L` if it is upward closed under `L`. -/
def IsBeginningSet (L : LinearOrdering C) (S : Finset C) : Prop :=
  ∀ i ∈ S, ∀ j : C, L.ge j i → j ∈ S

lemma isBeginningSet_def (L : LinearOrdering C) (S : Finset C) :
    IsBeginningSet L S = ∀ i ∈ S, ∀ j : C, L.ge j i → j ∈ S := rfl

/-- A subset `T` is an ending set of `L` if it is downward closed under `L`. -/
def IsEndingSet (L : LinearOrdering C) (T : Finset C) : Prop :=
  ∀ i ∈ T, ∀ j : C, L.ge i j → j ∈ T

lemma isEndingSet_def (L : LinearOrdering C) (T : Finset C) :
    IsEndingSet L T = ∀ i ∈ T, ∀ j : C, L.ge i j → j ∈ T := rfl

theorem isBeginningSet_iff_exists_beginningSet [Fintype C] (L : LinearOrdering C) {S : Finset C}
    (hS : S.Nonempty) : IsBeginningSet L S ↔ ∃ i : C, S = L.beginningSet i := by
  refine ⟨fun hbeg ↦ ?_, fun ⟨i, h⟩ x hx y hyx ↦ ?_⟩
  · obtain ⟨i, ⟨hiS, himin⟩, _⟩ := L.existsUnique_min_of_nonempty hS
    exact ⟨i, Finset.ext fun j ↦ ⟨fun hj ↦ (mem_beginningSet_iff L i j).mpr (himin j hj),
      fun hj ↦ hbeg i hiS j ((mem_beginningSet_iff L i j).mp hj)⟩⟩
  · subst h; rw [mem_beginningSet_iff] at hx ⊢; exact L.ge_trans hyx hx

theorem isEndingSet_iff_exists_endingSet [Fintype C] (L : LinearOrdering C) {T : Finset C}
    (hT : T.Nonempty) : IsEndingSet L T ↔ ∃ i : C, T = L.endingSet i := by
  refine ⟨fun hend ↦ ?_, fun ⟨i, h⟩ x hx y hxy ↦ ?_⟩
  · obtain ⟨i, ⟨hiT, himax⟩, _⟩ := L.existsUnique_max_of_nonempty hT
    exact ⟨i, Finset.ext fun j ↦ ⟨fun hj ↦ (mem_endingSet_iff L i j).mpr (himax j hj),
      fun hj ↦ hend i hiT j ((mem_endingSet_iff L i j).mp hj)⟩⟩
  · subst h; rw [mem_endingSet_iff] at hx ⊢; exact L.ge_trans hx hxy

theorem isEndingSet_sdiff_iff_isBeginningSet [Fintype C] [DecidableEq C]
    (L : LinearOrdering C) (S : Finset C) :
    IsEndingSet L (Finset.univ \ S) ↔ IsBeginningSet L S :=
  ⟨fun h i hiS j hji ↦ by_contra fun hj ↦ (Finset.mem_sdiff.mp (h j (Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ j, hj⟩) i hji)).2 hiS,
   fun h i hic j hij ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ j,
      fun hjS ↦ (Finset.mem_sdiff.mp hic).2 (h j hjS i hij)⟩⟩

/-- Two linear orderings `L₁` and `L₂` coincide on a subset `U`. -/
def CoincideOn (L₁ L₂ : LinearOrdering C) (U : Finset C) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, (L₁.gt x y ↔ L₂.gt x y)

lemma coincideOn_def (L₁ L₂ : LinearOrdering C) (U : Finset C) :
    CoincideOn L₁ L₂ U = ∀ x ∈ U, ∀ y ∈ U, (L₁.gt x y ↔ L₂.gt x y) := rfl

theorem coincideOn_subsingleton {L₁ L₂ : LinearOrdering C} {U : Finset C} (hU : U.card ≤ 1) :
    CoincideOn L₁ L₂ U := fun x hx y hy ↦ by
  have hxy : x = y := Finset.card_le_one.mp hU x hx y hy; subst hxy
  exact ⟨fun h ↦ absurd h (irrefl_of L₁.gt x), fun h ↦ absurd h (irrefl_of L₂.gt x)⟩

theorem coincideOn_univ_iff [Fintype C] {L₁ L₂ : LinearOrdering C} :
    CoincideOn L₁ L₂ Finset.univ ↔ L₁ = L₂ :=
  ⟨fun h ↦ by ext x y; exact h x (Finset.mem_univ x) y (Finset.mem_univ y),
   fun h x _ y _ ↦ h ▸ Iff.rfl⟩

end LinearOrdering

/-- Equivalence between strict linear orderings `LinearOrdering C` and Mathlib `LinearOrder C`. -/
noncomputable def linearOrderingEquivLinearOrder (C : Type*) :
    LinearOrdering C ≃ LinearOrder C where
  toFun L := L.toLinearOrder
  invFun lo :=
    let _ : LinearOrder C := lo
    ⟨lo.lt, inferInstance⟩
  left_inv _ := LinearOrdering.ext fun _ _ ↦ Iff.rfl
  right_inv _ := LinearOrder.ext_lt fun _ _ ↦ Iff.rfl

@[simp] lemma linearOrderingEquivLinearOrder_apply_lt_iff (C : Type*)
    (L : LinearOrdering C) (x y : C) :
    @LT.lt C (linearOrderingEquivLinearOrder C L).toLT x y ↔ L.gt x y :=
  Iff.rfl

@[simp] lemma linearOrderingEquivLinearOrder_symm_apply_gt_iff (C : Type*)
    (lo : LinearOrder C) (x y : C) :
    ((linearOrderingEquivLinearOrder C).symm lo).gt x y ↔ @LT.lt C lo.toLT x y :=
  Iff.rfl

/-- Equivalence between strict linear orderings `LinearOrdering C` and permutations
`Equiv.Perm C` on a finite choice set `C`. -/
noncomputable def linearOrderingEquivPerm (C : Type*) [Fintype C] :
    LinearOrdering C ≃ Equiv.Perm C :=
  let e₀ : C ≃ Fin (Fintype.card C) := Fintype.equivFin C
  { toFun := fun L ↦
      let lo : LinearOrder C := L.toLinearOrder
      let iso : Fin (Fintype.card C) ≃o C := @Fintype.orderIsoFinOfCardEq C lo _ _ rfl
      iso.symm.toEquiv.trans e₀.symm
    invFun := fun σ ↦
      ⟨InvImage (· < ·) (fun x ↦ (e₀ (σ x)).1),
        { irrefl := fun _ h ↦ lt_irrefl _ h
          trans := fun _ _ _ h1 h2 ↦ lt_trans h1 h2
          trichotomous := fun _ _ h1 h2 ↦
            (Fin.val_injective.comp (e₀.injective.comp σ.injective))
              (le_antisymm (not_lt.mp h2) (not_lt.mp h1)) }⟩
    left_inv := fun L ↦ by
      let lo : LinearOrder C := L.toLinearOrder
      let _ : LinearOrder C := lo
      let iso : Fin (Fintype.card C) ≃o C := @Fintype.orderIsoFinOfCardEq C lo _ _ rfl
      refine LinearOrdering.ext fun x y ↦ ?_
      change (e₀ (e₀.symm (iso.symm x))).1 < (e₀ (e₀.symm (iso.symm y))).1 ↔ L.1 x y
      rw [e₀.apply_symm_apply, e₀.apply_symm_apply]
      exact iso.symm.lt_iff_lt
    right_inv := fun σ ↦ by
      let L : LinearOrdering C :=
        ⟨InvImage (· < ·) (fun x ↦ (e₀ (σ x)).1),
          { irrefl := fun _ h ↦ lt_irrefl _ h
            trans := fun _ _ _ h1 h2 ↦ lt_trans h1 h2
            trichotomous := fun _ _ h1 h2 ↦
              (Fin.val_injective.comp (e₀.injective.comp σ.injective))
                (le_antisymm (not_lt.mp h2) (not_lt.mp h1)) }⟩
      let lo : LinearOrder C := L.toLinearOrder
      let iso : Fin (Fintype.card C) ≃o C := @Fintype.orderIsoFinOfCardEq C lo _ _ rfl
      let iso' : Fin (Fintype.card C) ≃o C :=
        { toEquiv := e₀.symm.trans σ.symm
          map_rel_iff' := fun {i j} ↦ by
            let _ : LinearOrder C := lo
            change σ.symm (e₀.symm i) ≤ σ.symm (e₀.symm j) ↔ i ≤ j
            rw [← not_lt, ← not_lt]
            change ¬ (e₀ (σ (σ.symm (e₀.symm j)))).1 <
              (e₀ (σ (σ.symm (e₀.symm i)))).1 ↔ ¬ j < i
            simp only [Equiv.apply_symm_apply, Fin.val_fin_lt] }
      have hiso : iso = iso' := by
        let _ : LinearOrder C := lo
        have hid : iso.symm.trans iso' = OrderIso.refl C := Subsingleton.elim _ _
        ext i
        have h := congrArg (fun f : C ≃o C ↦ f (iso' i)) hid
        have h' : iso' (iso.symm (iso' i)) = iso' i := h
        exact ((iso.apply_symm_apply (iso' i)).symm.trans (congrArg iso (iso'.injective h'))).symm
      ext x
      change e₀.symm (iso.symm x) = σ x
      rw [hiso]
      simp [iso'] }

/-- The number of strict linear orderings on a finite choice set `C` is `|C|!`. -/
theorem card_linearOrdering (C : Type*) [Fintype C] :
    Fintype.card (LinearOrdering C) = Nat.factorial (Fintype.card C) := by
  classical
  exact (Fintype.card_congr (linearOrderingEquivPerm C)).trans Fintype.card_perm

end LinearOrderings

/-! ### Multiple Choice Model and Multiple Choice Polytope (`SEC_MCP`) -/

section MultipleChoiceModel

/-- The index set `E = {(i, S) | i ∈ S ∈ 2^C}` of multiple-choice pairs. -/
abbrev ChoicePair (C : Type*) : Type _ := {p : C × Finset C // p.1 ∈ p.2}

/-- The probability simplex `Λ(α)` of nonnegative functions on `α` summing to `1`. -/
def probSimplex (α : Type*) [Fintype α] : Set (α → ℝ) := {Pr | (∀ x, 0 ≤ Pr x) ∧ ∑ x, Pr x = 1}

lemma probSimplex_def (α : Type*) [Fintype α] :
    probSimplex α = {Pr : α → ℝ | (∀ x, 0 ≤ Pr x) ∧ ∑ x, Pr x = 1} := rfl

@[simp, grind =] theorem mem_probSimplex_iff {α : Type*} [Fintype α] {Pr : α → ℝ} :
    Pr ∈ probSimplex α ↔ (∀ x, 0 ≤ Pr x) ∧ ∑ x, Pr x = 1 := Iff.rfl

theorem convex_probSimplex (α : Type*) [Fintype α] : Convex ℝ (probSimplex α) := by
  rintro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx.2, hy.2, mul_one, mul_one, hab]

theorem single_mem_probSimplex {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Pi.single a (1 : ℝ) ∈ probSimplex α := ⟨fun x ↦ by by_cases h : x = a <;> simp [h], by simp⟩

theorem probSimplex_eq_convexHull (α : Type*) [Fintype α] [DecidableEq α] :
    probSimplex α = convexHull ℝ (Set.range fun a : α ↦ Pi.single a (1 : ℝ)) := by
  refine Subset.antisymm (fun w hw ↦ ?_) (convexHull_min ?_ (convex_probSimplex α))
  · have hweq : w = ∑ a : α, w a • Pi.single a (1 : ℝ) := by
      ext b; simp [Finset.sum_apply, Pi.single_apply]
    rw [hweq]; exact (convex_convexHull ℝ _).sum_mem (fun a _ ↦ hw.1 a) hw.2
      (fun a _ ↦ subset_convexHull ℝ _ ⟨a, rfl⟩)
  · rintro _ ⟨a, rfl⟩; exact single_mem_probSimplex a

/-- The predicted multiple-choice point `p^L = f(Pr^L)` concentrated on `L`. -/
noncomputable def pointOfLinearOrdering (C : Type*) [DecidableEq C]
    (L : LinearOrdering C) : ChoicePair C → ℝ := fun e ↦
  let _ : Decidable (∀ j ∈ e.1.2 \ {e.1.1}, L.gt e.1.1 j) := Classical.propDecidable _
  if ∀ j ∈ e.1.2 \ {e.1.1}, L.gt e.1.1 j then 1 else 0

lemma pointOfLinearOrdering_def (C : Type*) [DecidableEq C] (L : LinearOrdering C) :
    pointOfLinearOrdering C L = fun e ↦
      @ite ℝ (∀ j ∈ e.1.2 \ {e.1.1}, L.gt e.1.1 j) (Classical.propDecidable _) 1 0 := rfl

/-- The linear extension `f̄ : ℝ^{LO_C} → ℝ^E` of the Multiple Choice Model. -/
noncomputable def mcmLinearMap (C : Type*) [Fintype C] [DecidableEq C] :
    (LinearOrdering C → ℝ) →ₗ[ℝ] (ChoicePair C → ℝ) where
  toFun t e := ∑ L : LinearOrdering C, t L * pointOfLinearOrdering C L e
  map_add' t₁ t₂ := by ext e; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c t := by
    ext e; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

lemma mcmLinearMap_apply (C : Type*) [Fintype C] [DecidableEq C]
    (t : LinearOrdering C → ℝ) (e : ChoicePair C) :
    mcmLinearMap C t e = ∑ L : LinearOrdering C, t L * pointOfLinearOrdering C L e := rfl

lemma pointOfLinearOrdering_apply_iff_endingSet {C : Type*} [Fintype C] [DecidableEq C]
    (L : LinearOrdering C) (e : ChoicePair C) :
    (∀ j ∈ e.1.2 \ {e.1.1}, L.gt e.1.1 j) ↔ e.1.2 ⊆ L.endingSet e.1.1 := by
  refine ⟨fun h j hj ↦ (LinearOrdering.mem_endingSet_iff L e.1.1 j).mpr ?_, fun h j hj ↦ ?_⟩
  · by_cases hji : j = e.1.1
    · exact Or.inl hji.symm
    · exact Or.inr (h j (Finset.mem_sdiff.mpr ⟨hj, Finset.notMem_singleton.mpr hji⟩))
  · obtain ⟨hjS, hji⟩ := Finset.mem_sdiff.mp hj
    exact ((LinearOrdering.mem_endingSet_iff L e.1.1 j).mp (h hjS)).resolve_left
      (Ne.symm (Finset.notMem_singleton.mp hji))

theorem mcmLinearMap_single {C : Type*} [Fintype C] [DecidableEq C]
    [DecidableEq (LinearOrdering C)] (L : LinearOrdering C) :
    mcmLinearMap C (Pi.single L (1 : ℝ)) = pointOfLinearOrdering C L := by
  ext e; rw [mcmLinearMap_apply, Finset.sum_eq_single L]
  · simp [Pi.single_eq_same]
  · intro L' _ hne; simp [Pi.single_eq_of_ne hne]
  · intro h; exact (h (Finset.mem_univ L)).elim

theorem pointOfLinearOrdering_injective (C : Type*) [DecidableEq C] :
    Injective (pointOfLinearOrdering C) := by
  classical
  intro L₁ L₂ h; ext i j
  by_cases hne : i = j
  · subst hne
    exact ⟨fun h1 ↦ absurd h1 (irrefl_of L₁.gt i), fun h2 ↦ absurd h2 (irrefl_of L₂.gt i)⟩
  · let e : ChoicePair C := ⟨(i, {i, j}), Finset.mem_insert_self i {j}⟩
    have he := congrFun h e
    have hiff (L : LinearOrdering C) : (∀ k ∈ e.1.2 \ {e.1.1}, L.gt e.1.1 k) ↔ L.gt i j := by
      refine ⟨fun hf ↦ hf j (Finset.mem_sdiff.mpr
        ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self j),
          Finset.notMem_singleton.mpr (Ne.symm hne)⟩), fun hgt k hk ↦ ?_⟩
      obtain ⟨hk1, hk2⟩ := Finset.mem_sdiff.mp hk
      rcases Finset.mem_insert.mp hk1 with rfl | hk3
      · exact absurd rfl (Finset.notMem_singleton.mp hk2)
      · rw [Finset.mem_singleton.mp hk3]; exact hgt
    rw [pointOfLinearOrdering_def, pointOfLinearOrdering_def] at he; dsimp only at he
    rw [hiff L₁, hiff L₂] at he; split_ifs at he <;> simp_all

/-- The Multiple Choice Polytope `P_MC^C = f(Λ(LO_C))`. -/
noncomputable def mcp (C : Type*) [Fintype C] [DecidableEq C] : Set (ChoicePair C → ℝ) :=
  mcmLinearMap C '' probSimplex (LinearOrdering C)

lemma mcp_def (C : Type*) [Fintype C] [DecidableEq C] :
    mcp C = mcmLinearMap C '' probSimplex (LinearOrdering C) := rfl

theorem mcp_eq_convexHull (C : Type*) [Fintype C] [DecidableEq C] :
    mcp C = convexHull ℝ (Set.range (pointOfLinearOrdering C)) := by
  classical
  rw [mcp_def, probSimplex_eq_convexHull, LinearMap.image_convexHull]
  congr 1; ext p; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
  exact ⟨fun ⟨L, hL⟩ ↦ ⟨L, hL ▸ (mcmLinearMap_single L).symm⟩,
    fun ⟨L, hL⟩ ↦ ⟨L, hL ▸ mcmLinearMap_single L⟩⟩

theorem isPolytope_mcp (C : Type*) [Fintype C] [DecidableEq C] : Convex.IsPolytope (mcp C) := by
  rw [mcp_eq_convexHull]
  exact ⟨Finset.univ.image (pointOfLinearOrdering C), by simp [Finset.coe_image]⟩

theorem convex_mcp (C : Type*) [Fintype C] [DecidableEq C] : Convex ℝ (mcp C) :=
  (isPolytope_mcp C).convex

theorem pointOfLinearOrdering_mem_mcp {C : Type*} [Fintype C] [DecidableEq C]
    (L : LinearOrdering C) : pointOfLinearOrdering C L ∈ mcp C := by
  rw [mcp_eq_convexHull]; exact subset_convexHull ℝ _ ⟨L, rfl⟩

theorem extremePoints_mcp (C : Type*) [Fintype C] [DecidableEq C] :
    (mcp C).extremePoints ℝ = Set.range (pointOfLinearOrdering C) := by
  refine Subset.antisymm (mcp_eq_convexHull C ▸ extremePoints_convexHull_subset) ?_
  rintro _ ⟨L, rfl⟩
  refine mem_extremePoints_iff_left.mpr ⟨pointOfLinearOrdering_mem_mcp L, fun x hx y hy hseg ↦ ?_⟩
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
  have h01 (P : ChoicePair C → ℝ) (hP : P ∈ mcp C) (e : ChoicePair C) : P e ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨Pr, hPr, rfl⟩ := hP; rw [mcmLinearMap_apply]
    refine ⟨Finset.sum_nonneg fun M _ ↦ mul_nonneg (hPr.1 M) (by
        rw [pointOfLinearOrdering_def]; dsimp only; split_ifs <;> norm_num),
      (Finset.sum_le_sum fun M _ ↦ mul_le_of_le_one_right (hPr.1 M) (by
        rw [pointOfLinearOrdering_def]; dsimp only; split_ifs <;> norm_num)).trans hPr.2.le⟩
  suffices ∀ e : ChoicePair C,
      x e = pointOfLinearOrdering C L e ∧ y e = pointOfLinearOrdering C L e from
    funext fun e ↦ (this e).1
  intro e; have hce := congrFun hcomb e
  obtain ⟨hx0, hx1⟩ := h01 x hx e; obtain ⟨hy0, hy1⟩ := h01 y hy e
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pointOfLinearOrdering_def] at hce ⊢
  split_ifs at hce ⊢ <;> constructor <;> nlinarith

end MultipleChoiceModel

/-! ### Fiorini's network `D_LO^C`, Möbius transform, and Falmagne's Theorem -/

section FioriniNetwork

/-- Fiorini's network `D_LO^C = (2^C, ≺, ∅, C)` where arcs are covering pairs `(T \ {i}, T)`. -/
def dloDigraph (C : Type*) : Digraph (Finset C) where
  Adj S T := S ⊂ T ∧ T.card = S.card + 1

@[simp, grind =] theorem dloDigraph_adj (C : Type*) (S T : Finset C) :
    (dloDigraph C).Adj S T ↔ S ⊂ T ∧ T.card = S.card + 1 := Iff.rfl

instance instDecidableRelDloDigraph (C : Type*) [DecidableEq C] :
    DecidableRel (dloDigraph C).Adj := fun S T ↦
  inferInstanceAs (Decidable (S ⊂ T ∧ T.card = S.card + 1))

instance instFintypeArcDloDigraph (C : Type*) [Fintype C] [DecidableEq C] :
    Fintype (Arc (dloDigraph C)) :=
  Subtype.fintype (fun p : Finset C × Finset C ↦ (dloDigraph C).Adj p.1 p.2)

theorem dloDigraph_isAcyclic (C : Type*) : (dloDigraph C).IsAcyclic := by
  have htr : ∀ {S T : Finset C}, Relation.TransGen (dloDigraph C).Adj S T → S.card < T.card :=
    fun h ↦ by induction h with
      | single h => rw [dloDigraph_adj] at h; omega
      | tail _ h ih => rw [dloDigraph_adj] at h; omega
  exact fun S h ↦ lt_irrefl S.card (htr h)

/-- Construct the arc `(T \ {i}, T)` of `dloDigraph C` for `i ∈ T`. -/
def dloArc (C : Type*) [DecidableEq C] (T : Finset C) {i : C} (hi : i ∈ T) :
    Arc (dloDigraph C) :=
  ⟨(T \ {i}, T),
    ⟨⟨Finset.sdiff_subset, fun hsub ↦ Finset.notMem_sdiff_of_mem_right
      (Finset.mem_singleton_self i) (hsub hi)⟩,
     by change T.card = (T \ {i}).card + 1
        rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hi), Finset.card_singleton]
        exact (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨i, hi⟩)).symm⟩⟩

/-- The unique element `i ∈ a.1.2 \ a.1.1` added along an arc `a` of `dloDigraph C`. -/
noncomputable def dloArcElem {C : Type*} [DecidableEq C] (a : Arc (dloDigraph C)) : C :=
  Classical.choose (show (a.1.2 \ a.1.1).Nonempty by
    have hadj := a.2; rw [dloDigraph_adj] at hadj
    have hs := Finset.card_sdiff_add_card_eq_card hadj.1.1; exact Finset.card_pos.mp (by omega))

lemma dloArcElem_mem_sdiff {C : Type*} [DecidableEq C] (a : Arc (dloDigraph C)) :
    dloArcElem a ∈ a.1.2 \ a.1.1 := Classical.choose_spec _

lemma dloArcElem_mem {C : Type*} [DecidableEq C] (a : Arc (dloDigraph C)) :
    dloArcElem a ∈ a.1.2 := (Finset.mem_sdiff.mp (dloArcElem_mem_sdiff a)).1

lemma dloArc_fst_eq {C : Type*} [DecidableEq C] (a : Arc (dloDigraph C)) :
    a.1.1 = a.1.2 \ {dloArcElem a} := by
  obtain ⟨hi2, hi1⟩ := Finset.mem_sdiff.mp (dloArcElem_mem_sdiff a)
  have hadj := a.2; rw [dloDigraph_adj] at hadj
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ Finset.mem_sdiff.mpr
    ⟨hadj.1.1 hx, Finset.notMem_singleton.mpr fun hxe ↦ hi1 (hxe ▸ hx)⟩) ?_
  have h1 := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hi2)
  rw [Finset.card_singleton] at h1; have h2 : a.1.2.card = a.1.1.card + 1 := hadj.2; omega

lemma dloArc_eq_dloArc {C : Type*} [DecidableEq C] (a : Arc (dloDigraph C)) :
    a = dloArc C a.1.2 (dloArcElem_mem a) :=
  Subtype.ext (Prod.ext (dloArc_fst_eq a) rfl)

lemma dloArcElem_dloArc {C : Type*} [DecidableEq C] (T : Finset C) {i : C} (hi : i ∈ T) :
    dloArcElem (dloArc C T hi) = i := by
  have hs := dloArcElem_mem_sdiff (dloArc C T hi); dsimp only [dloArc] at hs
  rw [Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_singleton] at hs
  by_contra hne; exact hs.2 ⟨hs.1, hne⟩

/-- Bijection between arcs of `dloDigraph C` and multiple-choice pairs `ChoicePair C`. -/
noncomputable def arcEquivChoicePair (C : Type*) [DecidableEq C] :
    Arc (dloDigraph C) ≃ ChoicePair C where
  toFun a := ⟨(dloArcElem a, a.1.2), dloArcElem_mem a⟩
  invFun e := dloArc C e.1.2 e.2
  left_inv a := (dloArc_eq_dloArc a).symm
  right_inv e := Subtype.ext (Prod.ext (dloArcElem_dloArc e.1.2 e.2) rfl)

theorem card_choicePair (C : Type*) [Fintype C] [DecidableEq C] :
    Fintype.card (ChoicePair C) = Fintype.card C * 2 ^ (Fintype.card C - 1) := by
  have e : ChoicePair C ≃ Σ i : C, Finset {j : C // j ≠ i} :=
    { toFun := fun ⟨(i, S), _⟩ ↦ ⟨i, (S.erase i).subtype (fun j ↦ j ≠ i)⟩
      invFun := fun ⟨i, T⟩ ↦ ⟨(i, insert i (T.map ⟨Subtype.val, Subtype.val_injective⟩)),
        Finset.mem_insert_self i _⟩
      left_inv := fun ⟨(i, S), hi⟩ ↦ Subtype.ext (Prod.ext rfl (by
        ext x; simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_subtype,
          Finset.mem_erase, Function.Embedding.coeFn_mk]
        refine ⟨fun h ↦ h.elim (· ▸ hi) (fun ⟨_, ⟨_, hy⟩, hyx⟩ ↦ hyx ▸ hy), fun hx ↦ ?_⟩
        by_cases hxi : x = i
        · exact Or.inl hxi
        · exact Or.inr ⟨⟨x, hxi⟩, ⟨hxi, hx⟩, rfl⟩))
      right_inv := fun ⟨i, T⟩ ↦ Sigma.ext rfl (heq_of_eq (by
        ext ⟨j, hj⟩
        simp only [Finset.mem_subtype, Finset.mem_erase, Finset.mem_insert, Finset.mem_map,
          Function.Embedding.coeFn_mk, Subtype.exists]
        exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun h1 ↦ absurd h1 hj) (fun ⟨_, _, hm, hkj⟩ ↦ hkj ▸ hm),
          fun h ↦ ⟨hj, Or.inr ⟨j, hj, h, rfl⟩⟩⟩)) }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  have hterm (i : C) : Fintype.card (Finset {j : C // j ≠ i}) = 2 ^ (Fintype.card C - 1) := by
    rw [Fintype.card_finset, show Fintype.card {j : C // j ≠ i} = (Finset.univ.erase i).card from by
        rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.subtypeEquivRight fun j ↦ by simp),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
  simp [hterm, Finset.sum_const]

/-- The Möbius coordinate `q(i, T) = ∑_{S ⊇ T} (-1)^{|S \ T|} p(i, S)`. -/
def qCoord (C : Type*) [Fintype C] [DecidableEq C] (p : ChoicePair C → ℝ) (e : ChoicePair C) : ℝ :=
  ∑ S : Finset C, if h : e.1.2 ⊆ S then (-1 : ℝ) ^ (S \ e.1.2).card * p ⟨(e.1.1, S), h e.2⟩ else 0

lemma qCoord_def (C : Type*) [Fintype C] [DecidableEq C] (p : ChoicePair C → ℝ) (e : ChoicePair C) :
    qCoord C p e = ∑ S : Finset C, if h : e.1.2 ⊆ S then
      (-1 : ℝ) ^ (S \ e.1.2).card * p ⟨(e.1.1, S), h e.2⟩ else 0 := rfl

/-- Fiorini's linear map `ρ : ℝ^E → ℝ^A`, `ρ(p)(T \ {i}, T) = q(i, T)`. -/
noncomputable def rhoMap (C : Type*) [Fintype C] [DecidableEq C] :
    (ChoicePair C → ℝ) →ₗ[ℝ] (Arc (dloDigraph C) → ℝ) where
  toFun p a := qCoord C p ⟨(dloArcElem a, a.1.2), dloArcElem_mem a⟩
  map_add' p₁ p₂ := by
    ext a; simp only [Pi.add_apply, qCoord, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> simp [mul_add]
  map_smul' c p := by
    ext a; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, qCoord, Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> simp [mul_left_comm]

lemma rhoMap_apply {C : Type*} [Fintype C] [DecidableEq C]
    (p : ChoicePair C → ℝ) (a : Arc (dloDigraph C)) :
    rhoMap C p a = qCoord C p ⟨(dloArcElem a, a.1.2), dloArcElem_mem a⟩ := rfl

/-- Inverse linear map `σ : ℝ^A → ℝ^E`, `σ(r)(i, S) = ∑_{T ⊇ S} r(T \ {i}, T)`. -/
def sigmaMap (C : Type*) [Fintype C] [DecidableEq C] :
    (Arc (dloDigraph C) → ℝ) →ₗ[ℝ] (ChoicePair C → ℝ) where
  toFun r e := ∑ T : Finset C, if h : e.1.2 ⊆ T then r (dloArc C T (h e.2)) else 0
  map_add' r₁ r₂ := by
    ext e; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun T _ ↦ by split_ifs <;> simp
  map_smul' c r := by
    ext e; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun T _ ↦ by split_ifs <;> simp

lemma sigmaMap_apply {C : Type*} [Fintype C] [DecidableEq C]
    (r : Arc (dloDigraph C) → ℝ) (e : ChoicePair C) :
    sigmaMap C r e = ∑ T : Finset C, if h : e.1.2 ⊆ T then r (dloArc C T (h e.2)) else 0 := rfl

private lemma sum_powerset_neg_one {C : Type*} [DecidableEq C] (S : Finset C) :
    (∑ U ∈ S.powerset, (-1 : ℝ) ^ U.card) = if S = ∅ then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx _ =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
    · have hsub : ∀ U ∈ s.powerset, (-1 : ℝ) ^ (insert x U).card = -((-1 : ℝ) ^ U.card) := by
        intro U hU
        rw [Finset.card_insert_of_notMem fun h ↦ hx (Finset.mem_powerset.mp hU h), pow_succ]
        ring
      rw [Finset.sum_congr rfl hsub, Finset.sum_neg_distrib, add_neg_cancel]
      simp [Finset.insert_ne_empty x s]
    · intro A hA B hB heq
      rw [← Finset.erase_insert fun h ↦ hx (Finset.mem_powerset.mp hA h), heq,
        Finset.erase_insert fun h ↦ hx (Finset.mem_powerset.mp hB h)]
    · rw [Finset.disjoint_left]; intro U hU hUimg
      obtain ⟨V, _, rfl⟩ := Finset.mem_image.mp hUimg
      exact hx (Finset.mem_powerset.mp hU (Finset.mem_insert_self x V))

private lemma sum_interval_neg_one {C : Type*} [Fintype C] [DecidableEq C]
    {A B : Finset C} (hAB : A ⊆ B) (left : Bool) :
    (∑ T : Finset C, if A ⊆ T ∧ T ⊆ B then
      (-1 : ℝ) ^ (if left then (T \ A).card else (B \ T).card) else 0) =
      if A = B then 1 else 0 := by
  rw [← Finset.sum_filter]
  have hbij : (∑ T ∈ Finset.univ.filter (fun T : Finset C ↦ A ⊆ T ∧ T ⊆ B),
      (-1 : ℝ) ^ (if left then (T \ A).card else (B \ T).card)) =
      ∑ U ∈ (B \ A).powerset, (-1 : ℝ) ^ U.card := by
    cases left
    · refine Finset.sum_bij (fun T _ ↦ B \ T)
        (fun T hT ↦ Finset.mem_powerset.mpr
          (Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.mem_filter.mp hT).2.1))
        (fun T₁ hT₁ T₂ hT₂ heq ↦ by
          have h := congrArg (fun X ↦ B \ X) heq
          simpa only [Finset.sdiff_sdiff_eq_self (Finset.mem_filter.mp hT₁).2.2,
            Finset.sdiff_sdiff_eq_self (Finset.mem_filter.mp hT₂).2.2] using h)
        (fun U hU ↦ ⟨B \ U, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun a ha ↦ Finset.mem_sdiff.mpr ⟨hAB ha, fun haU ↦
            (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hU haU)).2 ha⟩, Finset.sdiff_subset⟩,
          Finset.sdiff_sdiff_eq_self ((Finset.mem_powerset.mp hU).trans Finset.sdiff_subset)⟩)
        (fun _ _ ↦ by simp)
    · refine Finset.sum_bij (fun T _ ↦ T \ A)
        (fun T hT ↦ Finset.mem_powerset.mpr
          (Finset.sdiff_subset_sdiff (Finset.mem_filter.mp hT).2.2 Finset.Subset.rfl))
        (fun T₁ hT₁ T₂ hT₂ heq ↦ by
          have h := congrArg (fun X ↦ A ∪ X) heq
          simpa only [Finset.union_sdiff_of_subset (Finset.mem_filter.mp hT₁).2.1,
            Finset.union_sdiff_of_subset (Finset.mem_filter.mp hT₂).2.1] using h)
        (fun U hU ↦ ⟨A ∪ U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left,
          Finset.union_subset hAB ((Finset.mem_powerset.mp hU).trans Finset.sdiff_subset)⟩,
          by ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
             exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left h2, fun hxU ↦ ⟨Or.inr hxU,
               fun hxA ↦ (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hU hxU)).2 hxA⟩⟩⟩)
        (fun _ _ ↦ by simp)
  rw [hbij, sum_powerset_neg_one]
  by_cases h : A = B
  · subst h; simp
  · have hne : B \ A ≠ ∅ := fun hemp ↦ h (Finset.Subset.antisymm hAB
      (Finset.sdiff_eq_empty_iff_subset.mp hemp))
    simp [h, hne]

theorem sigmaMap_rhoMap {C : Type*} [Fintype C] [DecidableEq C] (p : ChoicePair C → ℝ) :
    sigmaMap C (rhoMap C p) = p := by
  ext ⟨⟨i, S⟩, hiS⟩; rw [sigmaMap_apply]
  let pExt (U : Finset C) : ℝ := if h : i ∈ U then p ⟨(i, U), h⟩ else 0
  have h1 (T : Finset C) :
      (if h : S ⊆ T then rhoMap C p (dloArc C T (h hiS)) else 0) =
      ∑ U : Finset C, if S ⊆ T ∧ T ⊆ U then (-1 : ℝ) ^ (U \ T).card * pExt U else 0 := by
    by_cases hST : S ⊆ T
    · simp only [hST, ↓reduceDIte, rhoMap_apply, qCoord_def]
      refine Finset.sum_congr rfl fun U _ ↦ ?_
      have he1 : dloArcElem (dloArc C T (hST hiS)) = i := dloArcElem_dloArc T (hST hiS)
      dsimp only [dloArc]
      by_cases hTU : T ⊆ U
      · have heq : (⟨(dloArcElem (dloArc C T (hST hiS)), U), hTU (dloArcElem_mem _)⟩ :
            ChoicePair C) = ⟨(i, U), hST.trans hTU hiS⟩ := Subtype.ext (Prod.ext he1 rfl)
        simp only [hTU, ↓reduceDIte, and_self, ↓reduceIte, pExt, hST.trans hTU hiS]
        congr 1; exact congrArg p heq
      · simp only [hTU, ↓reduceDIte, and_false, ↓reduceIte]
    · simp only [hST, ↓reduceDIte, false_and, ↓reduceIte, Finset.sum_const_zero]
  simp_rw [h1]; rw [Finset.sum_comm]
  have h2 (U : Finset C) :
      (∑ T : Finset C, if S ⊆ T ∧ T ⊆ U then (-1 : ℝ) ^ (U \ T).card * pExt U else 0) =
      if U = S then pExt S else 0 := by
    by_cases hSU : S ⊆ U
    · have hsum : (∑ T : Finset C, if S ⊆ T ∧ T ⊆ U then (-1 : ℝ) ^ (U \ T).card * pExt U else 0) =
          (∑ T : Finset C, if S ⊆ T ∧ T ⊆ U then (-1 : ℝ) ^ (U \ T).card else 0) * pExt U := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun T _ ↦ by
          by_cases h : S ⊆ T ∧ T ⊆ U <;> simp [h]
      have hint := sum_interval_neg_one hSU false
      simp only [Bool.false_eq_true, ↓reduceIte] at hint
      rw [hsum, hint]
      by_cases hUS : U = S
      · subst hUS; simp
      · simp [hUS, Ne.symm hUS]
    · have hz : ∀ T : Finset C, ¬ (S ⊆ T ∧ T ⊆ U) := fun T ⟨h1, h2⟩ ↦ hSU (h1.trans h2)
      have hne : U ≠ S := fun h ↦ hSU (h ▸ Finset.Subset.rfl)
      simp [hz, hne]
  simp_rw [h2]; simp [pExt, hiS]

theorem rhoMap_sigmaMap {C : Type*} [Fintype C] [DecidableEq C] (r : Arc (dloDigraph C) → ℝ) :
    rhoMap C (sigmaMap C r) = r := by
  ext a; rw [rhoMap_apply, qCoord_def]; dsimp only
  set i := dloArcElem a; set T := a.1.2; have hiT : i ∈ T := dloArcElem_mem a
  let rExt (U : Finset C) : ℝ := if h : i ∈ U then r (dloArc C U h) else 0
  have h1 (S : Finset C) :
      (if h : T ⊆ S then (-1 : ℝ) ^ (S \ T).card * sigmaMap C r ⟨(i, S), h hiT⟩ else 0) =
      ∑ U : Finset C, if T ⊆ S ∧ S ⊆ U then (-1 : ℝ) ^ (S \ T).card * rExt U else 0 := by
    by_cases hTS : T ⊆ S
    · simp only [hTS, ↓reduceDIte, sigmaMap_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun U _ ↦ ?_
      by_cases hSU : S ⊆ U
      · simp only [hSU, ↓reduceDIte, and_self, ↓reduceIte, rExt, hTS.trans hSU hiT]
      · simp only [hSU, ↓reduceDIte, and_false, ↓reduceIte, mul_zero]
    · simp only [hTS, ↓reduceDIte, false_and, ↓reduceIte, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl fun S _ ↦ h1 S, Finset.sum_comm]
  have h2 (U : Finset C) :
      (∑ S : Finset C, if T ⊆ S ∧ S ⊆ U then (-1 : ℝ) ^ (S \ T).card * rExt U else 0) =
      if U = T then rExt T else 0 := by
    by_cases hTU : T ⊆ U
    · have hsum : (∑ S : Finset C, if T ⊆ S ∧ S ⊆ U then (-1 : ℝ) ^ (S \ T).card * rExt U else 0) =
          (∑ S : Finset C, if T ⊆ S ∧ S ⊆ U then (-1 : ℝ) ^ (S \ T).card else 0) * rExt U := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun S _ ↦ by
          by_cases h : T ⊆ S ∧ S ⊆ U <;> simp [h]
      have hint := sum_interval_neg_one hTU true; simp only [↓reduceIte] at hint
      rw [hsum, hint]
      by_cases hUT : U = T
      · subst hUT; simp
      · simp [hUT, Ne.symm hUT]
    · have hz : ∀ S : Finset C, ¬ (T ⊆ S ∧ S ⊆ U) := fun S ⟨h1, h2⟩ ↦ hTU (h1.trans h2)
      have hne : U ≠ T := fun h ↦ hTU (h ▸ Finset.Subset.rfl)
      simp [hz, hne]
  rw [Finset.sum_congr rfl fun U _ ↦ h2 U]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, rExt, hiT, ↓reduceDIte]
  rw [← dloArc_eq_dloArc a]

/-- Bundled linear equivalence `ρ : ℝ^E ≃ₗ[ℝ] ℝ^A` between choice space and flow space. -/
noncomputable def rhoLinearEquiv (C : Type*) [Fintype C] [DecidableEq C] :
    (ChoicePair C → ℝ) ≃ₗ[ℝ] (Arc (dloDigraph C) → ℝ) where
  toLinearMap := rhoMap C
  invFun := sigmaMap C
  left_inv := sigmaMap_rhoMap
  right_inv := rhoMap_sigmaMap

@[simp] theorem rhoLinearEquiv_apply {C : Type*} [Fintype C] [DecidableEq C]
    (p : ChoicePair C → ℝ) : rhoLinearEquiv C p = rhoMap C p := rfl

@[simp] theorem rhoLinearEquiv_symm_apply {C : Type*} [Fintype C] [DecidableEq C]
    (r : Arc (dloDigraph C) → ℝ) : (rhoLinearEquiv C).symm r = sigmaMap C r := rfl

/-- The `∅`–`C` path in `dloDigraph C` passing through the ending sets of `L`. -/
noncomputable def endingSetPath (C : Type*) [Fintype C] [DecidableEq C]
    (L : LinearOrdering C) : Set (Arc (dloDigraph C)) :=
  {a | ∃ i : C, a.1.2 = L.endingSet i ∧ a.1.1 = L.endingSet i \ {i}}

lemma endingSetPath_def (C : Type*) [Fintype C] [DecidableEq C] (L : LinearOrdering C) :
    endingSetPath C L =
      {a : Arc (dloDigraph C) | ∃ i : C, a.1.2 = L.endingSet i ∧ a.1.1 = L.endingSet i \ {i}} :=
  rfl

theorem mem_endingSetPath_iff {C : Type*} [Fintype C] [DecidableEq C]
    (L : LinearOrdering C) (a : Arc (dloDigraph C)) :
    a ∈ endingSetPath C L ↔ a.1.2 = L.endingSet (dloArcElem a) := by
  refine ⟨fun ⟨i, h2, h1⟩ ↦ ?_, fun h ↦ ⟨dloArcElem a, h, (dloArc_fst_eq a).trans (by rw [h])⟩⟩
  have hm := dloArcElem_mem_sdiff a
  rw [h1, h2, Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_singleton] at hm
  exact (show dloArcElem a = i from by_contra fun hne ↦ hm.2 ⟨hm.1, hne⟩) ▸ h2

theorem dloArc_mem_endingSetPath_iff {C : Type*} [Fintype C] [DecidableEq C]
    (L : LinearOrdering C) (T : Finset C) {i : C} (hi : i ∈ T) :
    dloArc C T hi ∈ endingSetPath C L ↔ T = L.endingSet i := by
  rw [mem_endingSetPath_iff, dloArcElem_dloArc T hi]; rfl

theorem sigmaMap_charVec_endingSetPath {C : Type*} [Fintype C] [DecidableEq C]
    (L : LinearOrdering C) :
    sigmaMap C (charVec (endingSetPath C L)) = pointOfLinearOrdering C L := by
  ext ⟨⟨i, S⟩, hiS⟩; rw [sigmaMap_apply]
  have h1 (T : Finset C) :
      (if h : S ⊆ T then charVec (endingSetPath C L) (dloArc C T (h hiS)) else 0) =
      if T = L.endingSet i ∧ S ⊆ L.endingSet i then 1 else 0 := by
    by_cases hST : S ⊆ T
    · simp only [hST, ↓reduceDIte, charVec_apply, dloArc_mem_endingSetPath_iff]
      by_cases hTL : T = L.endingSet i
      · subst hTL; simp [hST]
      · simp [hTL]
    · simp only [hST, ↓reduceDIte]
      by_cases hTL : T = L.endingSet i
      · subst hTL; simp [hST]
      · simp [hTL]
  simp_rw [h1]
  have hsum : (∑ T : Finset C, if T = L.endingSet i ∧ S ⊆ L.endingSet i then (1 : ℝ) else 0) =
      if S ⊆ L.endingSet i then 1 else 0 := by by_cases hSL : S ⊆ L.endingSet i <;> simp [hSL]
  rw [hsum, pointOfLinearOrdering_def]; dsimp only; classical
  split_ifs with hSL hlt hlt
  · rfl
  · exact absurd ((pointOfLinearOrdering_apply_iff_endingSet L ⟨(i, S), hiS⟩).mpr hSL) hlt
  · exact absurd ((pointOfLinearOrdering_apply_iff_endingSet L ⟨(i, S), hiS⟩).mp hlt) hSL
  · rfl

/-- Repaired path correspondence for `EQ_path_for_L` and `EQ_path_for_L_rep`:
`ρ(p^L)` is the characteristic vector of the ending-set path `endingSetPath C L`. -/
theorem rhoMap_pointOfLinearOrdering {C : Type*} [Fintype C] [DecidableEq C]
    (L : LinearOrdering C) :
    rhoMap C (pointOfLinearOrdering C L) = charVec (endingSetPath C L) := by
  rw [← sigmaMap_charVec_endingSetPath L, rhoMap_sigmaMap]

theorem endingSetPath_injective (C : Type*) [Fintype C] [DecidableEq C] :
    Injective (endingSetPath C) := fun L₁ L₂ h ↦ pointOfLinearOrdering_injective C <| by
  rw [← sigmaMap_charVec_endingSetPath L₁, ← sigmaMap_charVec_endingSetPath L₂, h]

private lemma mem_walk_elem_of_subset {C : Type*} [DecidableEq C] {S T : Finset C}
    (p : ArrowWalk (dloDigraph C).AdjHom S T) {x : C} (hxT : x ∈ T) (hxS : x ∉ S) :
    ∃ a ∈ arcSetOfWalk p, x = dloArcElem a := by
  induction p with
  | nil => exact absurd hxT hxS
  | @cons U V q e ih =>
    let a : Arc (dloDigraph C) := ⟨(U, V), e.down⟩
    by_cases hxU : x ∈ U
    · obtain ⟨b, hb, rfl⟩ := ih hxU
      exact ⟨b, by rw [arcSetOfWalk_cons]; exact Set.mem_insert_of_mem _ hb, rfl⟩
    · refine ⟨a, by rw [arcSetOfWalk_cons]; exact Set.mem_insert _ _, by_contra fun hne ↦ hxU ?_⟩
      have hx_in : x ∈ a.1.1 := by
        rw [dloArc_fst_eq a]; exact Finset.mem_sdiff.mpr ⟨hxT, Finset.notMem_singleton.mpr hne⟩
      exact hx_in

private lemma walk_dlo_subset_end {C : Type*} {S T : Finset C}
    (p : ArrowWalk (dloDigraph C).AdjHom S T) : S ⊆ T := by
  induction p with
  | nil => exact Finset.Subset.rfl
  | @cons _ _ _ e ih => exact ih.trans ((dloDigraph_adj C _ _).mp e.down).1.1

private lemma dlo_walk_nested {C : Type*} {S T : Finset C}
    (p : ArrowWalk (dloDigraph C).AdjHom S T) {a b : Arc (dloDigraph C)}
    (ha : a ∈ arcSetOfWalk p) (hb : b ∈ arcSetOfWalk p) :
    a.1.2 ⊆ b.1.2 ∨ b.1.2 ⊆ a.1.2 := by
  induction p with
  | nil => simp at ha
  | @cons U V q e ih =>
    rw [arcSetOfWalk_cons, Set.mem_insert_iff] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact Or.inl Finset.Subset.rfl
    · right; obtain ⟨_, q₂, _⟩ := walk_split_at_arc q hb
      exact (walk_dlo_subset_end q₂).trans ((dloDigraph_adj C U V).mp e.down).1.1
    · left; obtain ⟨_, q₂, _⟩ := walk_split_at_arc q ha
      exact (walk_dlo_subset_end q₂).trans ((dloDigraph_adj C U V).mp e.down).1.1
    · exact ih ha hb

private lemma mem_walk_elem_unique {C : Type*} [DecidableEq C] {S T : Finset C}
    (p : ArrowWalk (dloDigraph C).AdjHom S T) {a b : Arc (dloDigraph C)}
    (ha : a ∈ arcSetOfWalk p) (hb : b ∈ arcSetOfWalk p)
    (heq : dloArcElem a = dloArcElem b) : a = b := by
  induction p with
  | nil => simp at ha
  | @cons U V q e ih =>
    rw [arcSetOfWalk_cons, Set.mem_insert_iff] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exfalso; obtain ⟨_, q₂, _⟩ := walk_split_at_arc q hb
      exact (Finset.mem_sdiff.mp (dloArcElem_mem_sdiff ⟨(U, V), e.down⟩)).2
        (heq ▸ walk_dlo_subset_end q₂ (dloArcElem_mem b))
    · exfalso; obtain ⟨_, q₂, _⟩ := walk_split_at_arc q ha
      exact (Finset.mem_sdiff.mp (dloArcElem_mem_sdiff ⟨(U, V), e.down⟩)).2
        (heq.symm ▸ walk_dlo_subset_end q₂ (dloArcElem_mem a))
    · exact ih ha hb

private lemma exists_walk_to_endingSet {C : Type*} [Fintype C] [DecidableEq C]
    (L : LinearOrdering C) (T : Finset C) (hT : LinearOrdering.IsEndingSet L T) :
    ∃ p : ArrowWalk (dloDigraph C).AdjHom ∅ T, arcSetOfWalk p ⊆ endingSetPath C L := by
  classical
  suffices h : ∀ (k : ℕ) (U : Finset C), U.card = k → LinearOrdering.IsEndingSet L U →
      ∃ p : ArrowWalk (dloDigraph C).AdjHom ∅ U, arcSetOfWalk p ⊆ endingSetPath C L from
    h T.card T rfl hT
  intro k; induction k with
  | zero =>
    intro U hk _; rw [Finset.card_eq_zero.mp hk]
    exact ⟨ArrowWalk.nil ∅, by rw [arcSetOfWalk_nil]; exact empty_subset _⟩
  | succ k ih =>
    intro U hk hU
    obtain ⟨m, hmU⟩ := (L.isEndingSet_iff_exists_endingSet (Finset.card_pos.mp (by omega))).mp hU
    have hm_mem : m ∈ U := hmU ▸ L.self_mem_endingSet m
    have hU'_end : LinearOrdering.IsEndingSet L (U \ {m}) := fun x hx y hxy ↦ by
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hx ⊢
      exact ⟨hU x hx.1 y hxy, fun hym ↦ hx.2 (L.ge_antisymm (hym ▸ hxy)
        ((LinearOrdering.mem_endingSet_iff L m x).mp (hmU ▸ hx.1)))⟩
    have hcard' : (U \ {m}).card = k := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hm_mem),
        Finset.card_singleton]; omega
    obtain ⟨p', hp'⟩ := ih (U \ {m}) hcard' hU'_end
    refine ⟨p'.cons ⟨(dloArc C U hm_mem).2⟩, fun b hb ↦ ?_⟩
    rw [arcSetOfWalk_cons, Set.mem_insert_iff] at hb
    exact hb.elim (fun h ↦ h ▸ (dloArc_mem_endingSetPath_iff L U hm_mem).mpr hmU) (fun h ↦ hp' h)

theorem isSTPath_endingSetPath {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
    (L : LinearOrdering C) :
    IsSTPath (dloDigraph C) ∅ Finset.univ (endingSetPath C L) := by
  obtain ⟨p, hp_sub⟩ := exists_walk_to_endingSet L Finset.univ fun _ _ j _ ↦ Finset.mem_univ j
  have hne : (∅ : Finset C) ≠ Finset.univ := fun h ↦
    let ⟨c⟩ := ‹Nonempty C›; Finset.notMem_empty c (h ▸ Finset.mem_univ c)
  have hst := isSTPath_arcSetOfWalk (dloDigraph_isAcyclic C) hne p
  have heq : arcSetOfWalk p = endingSetPath C L := by
    refine Subset.antisymm hp_sub fun a ⟨i, ha2, ha1⟩ ↦ ?_
    obtain ⟨b, hb_p, hi_b⟩ := mem_walk_elem_of_subset p (Finset.mem_univ i) (Finset.notMem_empty i)
    have hb2 := (mem_endingSetPath_iff L b).mp (hp_sub hb_p)
    have hba : b = a := Subtype.ext (Prod.ext
      ((dloArc_fst_eq b).trans (by rw [hb2, ← hi_b, ha1])) (hb2.trans (by rw [← hi_b, ha2])))
    exact hba ▸ hb_p
  rwa [heq] at hst

theorem isSTPath_dloDigraph_iff {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
    (P : Set (Arc (dloDigraph C))) :
    IsSTPath (dloDigraph C) ∅ Finset.univ P ↔ ∃ L : LinearOrdering C, P = endingSetPath C L := by
  refine ⟨?_, fun ⟨L, hP⟩ ↦ hP ▸ isSTPath_endingSetPath L⟩
  rintro ⟨p, _, _, rfl⟩
  have hex_arc (x : C) : ∃ a ∈ arcSetOfWalk p, x = dloArcElem a :=
    mem_walk_elem_of_subset p (Finset.mem_univ x) (Finset.notMem_empty x)
  let arcOf (x : C) : Arc (dloDigraph C) := Classical.choose (hex_arc x)
  have harc_mem (x : C) : arcOf x ∈ arcSetOfWalk p := (Classical.choose_spec (hex_arc x)).1
  have harc_elem (x : C) : x = dloArcElem (arcOf x) := (Classical.choose_spec (hex_arc x)).2
  let Tset (x : C) : Finset C := (arcOf x).1.2
  have hxT (x : C) : x ∈ Tset x := by have hm := dloArcElem_mem (arcOf x); rwa [← harc_elem x] at hm
  have harc_inj : Injective Tset := fun x y heq ↦ by
    have hst : (∅ : Finset C) ≠ Finset.univ := fun h ↦
      let ⟨c⟩ := ‹Nonempty C›; Finset.notMem_empty c (h ▸ Finset.mem_univ c)
    have huniq := (isSTPath_arc_at_vertex (dloDigraph_isAcyclic C)
      (isSTPath_arcSetOfWalk (dloDigraph_isAcyclic C) hst p)).2.1
    rw [harc_elem x, harc_elem y, huniq (arcOf x) (harc_mem x) (arcOf y) (harc_mem y) heq]
  let L : LinearOrdering C :=
    ⟨fun x y ↦ Tset y ⊂ Tset x,
      { irrefl := fun _ h ↦ h.ne rfl, trans := fun _ _ _ h1 h2 ↦ h2.trans h1
        trichotomous := fun x y h1 h2 ↦ (dlo_walk_nested p (harc_mem y) (harc_mem x)).elim
          (fun hyx ↦ by_contra fun hne ↦
            h1 (hyx.ssubset_of_ne fun heq ↦ hne (harc_inj heq.symm)))
          (fun hxy ↦ by_contra fun hne ↦
            h2 (hxy.ssubset_of_ne fun heq ↦ hne (harc_inj heq))) }⟩
  have hTset_eq (x : C) : L.endingSet x = Tset x := by
    ext y; rw [LinearOrdering.mem_endingSet_iff]
    refine ⟨fun h ↦ h.elim (· ▸ hxT y) (fun hss ↦ hss.1 (hxT y)), fun hy ↦ ?_⟩
    by_cases hxy : x = y
    · exact Or.inl hxy
    obtain ⟨p₁, _, _, hsp⟩ := walk_split_at_arc p (harc_mem x)
    have hy_fst : y ∈ (arcOf x).1.1 := by
      have he := dloArc_fst_eq (arcOf x)
      change (arcOf x).1.1 = Tset x \ {dloArcElem (arcOf x)} at he; rw [← harc_elem x] at he
      rw [he]; exact Finset.mem_sdiff.mpr ⟨hy, Finset.notMem_singleton.mpr (Ne.symm hxy)⟩
    obtain ⟨b, hb_p₁, hb_elem⟩ := mem_walk_elem_of_subset p₁ hy_fst (Finset.notMem_empty y)
    have hbeq : b = arcOf y := mem_walk_elem_unique p
      (by rw [hsp]; exact Set.mem_insert_of_mem _ (Set.mem_union_left _ hb_p₁))
      (harc_mem y) (hb_elem.symm.trans (harc_elem y))
    obtain ⟨_, q₂, _⟩ := walk_split_at_arc p₁ hb_p₁
    refine Or.inr ?_; change (arcOf y).1.2 ⊂ (arcOf x).1.2; rw [← hbeq]
    exact lt_of_le_of_lt (walk_dlo_subset_end q₂) ((dloDigraph_adj C _ _).mp (arcOf x).2).1
  refine ⟨L, Subset.antisymm (fun a ha ↦ ?_) (fun a ⟨i, ha2, ha1⟩ ↦ ?_)⟩
  · rw [mem_endingSetPath_iff, hTset_eq]
    exact congrArg (fun z : Arc (dloDigraph C) ↦ z.1.2)
      (mem_walk_elem_unique p ha (harc_mem (dloArcElem a)) (harc_elem (dloArcElem a)))
  · have heq : a = arcOf i := Subtype.ext (Prod.ext (by
      rw [ha1, hTset_eq i]; change (arcOf i).1.2 \ {i} = (arcOf i).1.1
      have he := (dloArc_fst_eq (arcOf i)).symm
      rwa [← harc_elem i] at he) (ha2.trans (hTset_eq i)))
    exact heq ▸ harc_mem i

/-- Fiorini's linear isomorphism `ρ` maps `mcp C` onto `flowPolytope (dloDigraph C) ∅ univ`. -/
theorem rhoMap_image_mcp (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C] :
    rhoMap C '' mcp C = flowPolytope (dloDigraph C) ∅ Finset.univ := by
  rw [mcp_eq_convexHull, LinearMap.image_convexHull,
    flowPolytope_eq_convexHull (dloDigraph_isAcyclic C)]
  congr 1; ext r; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, Set.mem_ofPred_eq]
  refine ⟨fun ⟨L, hL⟩ ↦ ⟨endingSetPath C L, isSTPath_endingSetPath L,
      hL ▸ (rhoMap_pointOfLinearOrdering L).symm⟩, fun ⟨P, hP, hPr⟩ ↦ ?_⟩
  obtain ⟨L, rfl⟩ := (isSTPath_dloDigraph_iff P).mp hP
  exact ⟨L, hPr ▸ rhoMap_pointOfLinearOrdering L⟩

private lemma netOutflow_dlo_eq {C : Type*} [Fintype C] [DecidableEq C]
    (x : Arc (dloDigraph C) → ℝ) (T : Finset C) :
    netOutflow x T = (∑ a : Arc (dloDigraph C), if a.1.1 = T then x a else 0) -
      (∑ a : Arc (dloDigraph C), if a.1.2 = T then x a else 0) := by
  classical
  have hsum_op : ∀ (s : Finset (Arc (dloDigraph C)))
      (f : Arc (dloDigraph C) → Arc (dloDigraph C) → ℝ),
      netOutflow (∑ a ∈ s, f a) T = ∑ a ∈ s, netOutflow (f a) T := fun s f ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using netOutflow_smul (D := dloDigraph C) 0 (0 : Arc (dloDigraph C) → ℝ) T
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, netOutflow_add, ih]
  have hx : x = ∑ a : Arc (dloDigraph C), x a • charVec ({a} : Set (Arc (dloDigraph C))) := by
    ext b
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, charVec_apply, Set.mem_singleton_iff]
    rw [Finset.sum_eq_single b] <;> simp +contextual [eq_comm]
  conv_lhs => rw [hx, hsum_op]
  simp_rw [netOutflow_smul, netOutflow_charVec_singleton, mul_sub, Finset.sum_sub_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun a _ ↦ ?_ <;> split_ifs <;> simp

private lemma sum_ssubset_eq {C : Type*} [Fintype C] [DecidableEq C]
    (T : Finset C) (f : Finset C → ℝ) :
    (∑ S : Finset C, if T ⊂ S then f S else 0) =
      (∑ S : Finset C, if T ⊆ S then f S else 0) - f T := by
  have h : (∑ S : Finset C, if T ⊆ S then f S else 0) =
      f T + ∑ S : Finset C, if T ⊂ S then f S else 0 := by
    have hT : f T = ∑ S : Finset C, if S = T then f S else 0 := by simp
    rw [hT, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases hST : S = T
    · subst hST; simp
    · by_cases hTS : T ⊆ S
      · simp [hTS, hTS.ssubset_of_ne (Ne.symm hST), hST]
      · simp [hTS, show ¬ T ⊂ S from fun h ↦ hTS h.1, hST]
  linarith

private lemma netOutflow_rhoMap {C : Type*} [Fintype C] [DecidableEq C] (p : ChoicePair C → ℝ)
    (hsum : ∀ S : Finset C, S.Nonempty → ∑ i : S, p ⟨(i.1, S), i.2⟩ = 1)
    (T : Finset C) (hTt : T ≠ Finset.univ) :
    netOutflow (rhoMap C p) T = if T = ∅ then 1 else 0 := by
  classical
  let pExt (S : Finset C) (j : C) : ℝ := if h : j ∈ S then p ⟨(j, S), h⟩ else 0
  have hpExt_sum (S : Finset C) (hS : S.Nonempty) : ∑ j ∈ S, pExt S j = 1 := by
    have hs : ∑ j ∈ S, pExt S j = ∑ i : S, p ⟨(i.1, S), i.2⟩ := by
      rw [← Finset.sum_coe_sort S (pExt S)]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [pExt, i.2]
    exact hs.trans (hsum S hS)
  have hqExt (i : C) (U : Finset C) (hi : i ∈ U) : qCoord C p ⟨(i, U), hi⟩ =
      ∑ S : Finset C, if U ⊆ S then (-1 : ℝ) ^ (S \ U).card * pExt S i else 0 := by
    rw [qCoord_def]; exact Finset.sum_congr rfl fun S _ ↦ by
      by_cases hUS : U ⊆ S
      · simp [hUS, pExt, hUS hi]
      · simp [hUS]
  have hout : (∑ a : Arc (dloDigraph C), if a.1.1 = T then rhoMap C p a else 0) =
      ∑ j : C, if j ∉ T then qCoord C p ⟨(j, insert j T), Finset.mem_insert_self j T⟩ else 0 := by
    have heq := Fintype.sum_equiv (arcEquivChoicePair C)
      (fun a ↦ if a.1.1 = T then rhoMap C p a else 0)
      (fun e ↦ if e.1.2 \ {e.1.1} = T then qCoord C p e else 0) fun a ↦ by
        simp only [arcEquivChoicePair, Equiv.coe_fn_mk, rhoMap_apply, ← dloArc_fst_eq a]
    rw [heq, ← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun e _ ↦ e.1.1)
      (fun e he ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [← (Finset.mem_filter.mp he).2]; simp⟩)
      (fun e₁ he₁ e₂ he₂ heq ↦ Subtype.ext (Prod.ext heq (by
        have h1 := (Finset.mem_filter.mp he₁).2; have h2 := (Finset.mem_filter.mp he₂).2
        rw [← Finset.insert_sdiff_self_of_mem e₁.2, ← Finset.insert_sdiff_self_of_mem e₂.2,
          heq, ← heq, h1, heq, h2])))
      (fun j hj ↦ ⟨⟨(j, insert j T), Finset.mem_insert_self j T⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hj' := (Finset.mem_filter.mp hj).2; dsimp only; ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left h2,
            fun hx ↦ ⟨Or.inr hx, fun h ↦ hj' (h ▸ hx)⟩⟩⟩, rfl⟩)
      (fun e he ↦ by congr 1; exact Subtype.ext (Prod.ext rfl (by
        dsimp only; rw [← (Finset.mem_filter.mp he).2, Finset.insert_sdiff_self_of_mem e.2])))
  have hin : (∑ a : Arc (dloDigraph C), if a.1.2 = T then rhoMap C p a else 0) =
      ∑ i ∈ T, ∑ S : Finset C, if T ⊆ S then (-1 : ℝ) ^ (S \ T).card * pExt S i else 0 := by
    have heq := Fintype.sum_equiv (arcEquivChoicePair C)
      (fun a ↦ if a.1.2 = T then rhoMap C p a else 0)
      (fun e ↦ if e.1.2 = T then qCoord C p e else 0) fun a ↦ by
        simp only [arcEquivChoicePair, Equiv.coe_fn_mk, rhoMap_apply]; congr 1
    rw [heq, ← Finset.sum_filter]
    have hbij : (∑ e ∈ Finset.univ.filter (fun e : ChoicePair C ↦ e.1.2 = T), qCoord C p e) =
        ∑ i : T, qCoord C p ⟨(i.1, T), i.2⟩ :=
      Finset.sum_bij (fun e he ↦ ⟨e.1.1, (Finset.mem_filter.mp he).2 ▸ e.2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun e₁ he₁ e₂ he₂ heq ↦ Subtype.ext (Prod.ext (congrArg Subtype.val heq)
          ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm)))
        (fun ⟨i, hi⟩ _ ↦ ⟨⟨(i, T), hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
        (fun e he ↦ by congr 1; exact Subtype.ext (Prod.ext rfl (Finset.mem_filter.mp he).2))
    rw [hbij, ← Finset.sum_coe_sort T (fun i ↦
      ∑ S : Finset C, if T ⊆ S then (-1 : ℝ) ^ (S \ T).card * pExt S i else 0)]
    exact Finset.sum_congr rfl fun ⟨i, hi⟩ _ ↦ hqExt i T hi
  have hout_inner :
      (∑ j : C, if j ∉ T then qCoord C p ⟨(j, insert j T), Finset.mem_insert_self j T⟩ else 0) =
      ∑ S : Finset C, if T ⊂ S then
        -((-1 : ℝ) ^ (S \ T).card) * (1 - ∑ i ∈ T, pExt S i) else 0 := by
    have hsw (j : C) : (if j ∉ T then
        qCoord C p ⟨(j, insert j T), Finset.mem_insert_self j T⟩ else 0) =
      ∑ S : Finset C, if T ⊂ S ∧ j ∈ S \ T then
        (-1 : ℝ) ^ (S \ insert j T).card * pExt S j else 0 := by
      by_cases hj : j ∉ T
      · simp only [hj, hqExt j (insert j T) (Finset.mem_insert_self j T)]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        have hiff : insert j T ⊆ S ↔ T ⊂ S ∧ j ∈ S \ T :=
          ⟨fun h ↦ ⟨⟨(Finset.subset_insert j T).trans h,
              fun hST ↦ hj (hST (h (Finset.mem_insert_self j T)))⟩,
            Finset.mem_sdiff.mpr ⟨h (Finset.mem_insert_self j T), hj⟩⟩,
           fun ⟨hTS, hjS⟩ ↦ Finset.insert_subset (Finset.mem_sdiff.mp hjS).1 hTS.1⟩
        by_cases hsub : insert j T ⊆ S
        · simp [hsub, (hiff.mp hsub).1, (hiff.mp hsub).2]
        · simp only [hsub, ↓reduceIte]
          split_ifs with hc
          · exact absurd (hiff.mpr hc) hsub
          · rfl
      · simp only [hj, ↓reduceIte]
        exact (Finset.sum_eq_zero fun S _ ↦ by
          split_ifs with hc
          · exact absurd (Finset.mem_sdiff.mp hc.2).2 hj
          · rfl).symm
    simp_rw [hsw]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases hTS : T ⊂ S
    · have hp1 : (∑ j : C, if T ⊂ S ∧ j ∈ S \ T then
            (-1 : ℝ) ^ (S \ insert j T).card * pExt S j else 0) =
          -((-1 : ℝ) ^ (S \ T).card) * ∑ j ∈ S \ T, pExt S j := by
        rw [Finset.mul_sum, ← Finset.sum_filter]
        have hfl : Finset.univ.filter (fun j : C ↦ T ⊂ S ∧ j ∈ S \ T) = S \ T := by
          ext x; simp [hTS]
        rw [hfl]; exact Finset.sum_congr rfl fun j hj ↦ by
          have hc : (S \ insert j T).card + 1 = (S \ T).card := by
            rw [Finset.sdiff_insert]; exact Finset.card_erase_add_one hj
          rw [← hc, pow_succ]; ring
      have hSne : S.Nonempty := let ⟨x, hx⟩ := Finset.exists_of_ssubset hTS; ⟨x, hx.1⟩
      have hsdiff : ∑ j ∈ S \ T, pExt S j = 1 - ∑ i ∈ T, pExt S i := by
        linarith [Finset.sum_sdiff (f := pExt S) hTS.1, hpExt_sum S hSne]
      have hinner : (∑ j : C, if T ⊂ S ∧ j ∈ S \ T then
            (-1 : ℝ) ^ (S \ insert j T).card * pExt S j else 0) =
          -((-1 : ℝ) ^ (S \ T).card) * (1 - ∑ i ∈ T, pExt S i) := hp1.trans (congrArg _ hsdiff)
      rw [← hinner]; simp [hTS]
    · simp [hTS]
  have hfirst : (∑ S : Finset C, if T ⊂ S then -((-1 : ℝ) ^ (S \ T).card) else 0) = 1 := by
    have hfull := sum_interval_neg_one (Finset.subset_univ T) true
    have heq1 : (∑ S : Finset C, if T ⊆ S ∧ S ⊆ Finset.univ then
        (-1 : ℝ) ^ (if true then (S \ T).card else (Finset.univ \ S).card) else 0) =
        ∑ S : Finset C, if T ⊆ S then (-1 : ℝ) ^ (S \ T).card else 0 :=
      Finset.sum_congr rfl fun S _ ↦ by simp [Finset.subset_univ S]
    have hneg : (∑ S : Finset C, if T ⊂ S then -((-1 : ℝ) ^ (S \ T).card) else 0) =
        -(∑ S : Finset C, if T ⊂ S then (-1 : ℝ) ^ (S \ T).card else 0) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> simp
    rw [heq1] at hfull; simp only [hTt, ↓reduceIte] at hfull
    rw [sum_ssubset_eq T (fun S ↦ (-1 : ℝ) ^ (S \ T).card), hfull] at hneg; simpa using hneg
  have hsecond :
      (∑ S : Finset C, if T ⊂ S then (-1 : ℝ) ^ (S \ T).card * ∑ i ∈ T, pExt S i else 0) =
      (∑ i ∈ T, ∑ S : Finset C, if T ⊆ S then (-1 : ℝ) ^ (S \ T).card * pExt S i else 0) -
        ∑ i ∈ T, pExt T i := by
    have hsw : (∑ S : Finset C, if T ⊂ S then (-1 : ℝ) ^ (S \ T).card * ∑ i ∈ T, pExt S i else 0) =
        ∑ i ∈ T, ∑ S : Finset C, if T ⊂ S then (-1 : ℝ) ^ (S \ T).card * pExt S i else 0 := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun S _ ↦ by
        by_cases hTS : T ⊂ S
        · simp [hTS, Finset.mul_sum]
        · simp [hTS]
    rw [hsw, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsub := sum_ssubset_eq T (fun S ↦ if T ⊆ S then (-1 : ℝ) ^ (S \ T).card * pExt S i else 0)
    have hL : (∑ S : Finset C, if T ⊂ S then (-1 : ℝ) ^ (S \ T).card * pExt S i else 0) =
        ∑ S : Finset C, if T ⊂ S then
          (if T ⊆ S then (-1 : ℝ) ^ (S \ T).card * pExt S i else 0) else 0 :=
      Finset.sum_congr rfl fun S _ ↦ by
        by_cases h1 : T ⊂ S
        · simp [h1, h1.1]
        · simp [h1]
    have hR : (∑ S : Finset C, if T ⊆ S then
          (if T ⊆ S then (-1 : ℝ) ^ (S \ T).card * pExt S i else 0) else 0) =
        ∑ S : Finset C, if T ⊆ S then (-1 : ℝ) ^ (S \ T).card * pExt S i else 0 :=
      Finset.sum_congr rfl fun S _ ↦ by by_cases h1 : T ⊆ S <;> simp [h1]
    rw [hL, hsub, hR]; simp
  rw [netOutflow_dlo_eq, hout, hin, hout_inner]
  have heq_sum : (∑ S : Finset C, if T ⊂ S then
      -((-1 : ℝ) ^ (S \ T).card) * (1 - ∑ i ∈ T, pExt S i) else 0) =
      (∑ S : Finset C, if T ⊂ S then -((-1 : ℝ) ^ (S \ T).card) else 0) +
      (∑ S : Finset C, if T ⊂ S then (-1 : ℝ) ^ (S \ T).card * ∑ i ∈ T, pExt S i else 0) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun S _ ↦ by
      by_cases hTS : T ⊂ S
      · simp [hTS]; ring
      · simp [hTS]
  rw [heq_sum, hfirst, hsecond]
  by_cases hTe : T = ∅
  · subst hTe; simp
  · rw [hpExt_sum T (Finset.nonempty_iff_ne_empty.mpr hTe)]; simp [hTe]

/-- **Falmagne's Theorem**: `p ∈ mcp C` iff `p` satisfies all Block–Marschak inequalities
`qCoord C p e ≥ 0` and all normalization equations `∑_{i ∈ S} p(i, S) = 1` for nonempty `S`. -/
theorem falmagne_theorem {C : Type*} [Fintype C] [DecidableEq C] (p : ChoicePair C → ℝ) :
    p ∈ mcp C ↔
      (∀ e : ChoicePair C, 0 ≤ qCoord C p e) ∧
      (∀ S : Finset C, S.Nonempty → ∑ i : S, p ⟨(i.1, S), i.2⟩ = 1) := by
  rcases isEmpty_or_nonempty C with hEmpty | hNe
  · refine ⟨fun _ ↦ ⟨fun e ↦ False.elim (hEmpty.false e.1.1), fun _ ⟨c, _⟩ ↦
      False.elim (hEmpty.false c)⟩, fun _ ↦ ?_⟩
    have hsub : Subsingleton (ChoicePair C → ℝ) :=
      ⟨fun _ _ ↦ funext fun e ↦ False.elim (hEmpty.false e.1.1)⟩
    let L₀ : LinearOrdering C :=
      ⟨fun a _ ↦ hEmpty.elim a,
        { irrefl := fun a ↦ hEmpty.elim a, trans := fun a ↦ hEmpty.elim a,
          trichotomous := fun a ↦ hEmpty.elim a }⟩
    rw [Subsingleton.elim p (pointOfLinearOrdering C L₀)]; exact pointOfLinearOrdering_mem_mcp L₀
  · refine ⟨fun hp ↦ ⟨fun e ↦ ?_, fun S hS ↦ ?_⟩, fun ⟨hq, hsum⟩ ↦ ?_⟩
    · have h := ((rhoMap_image_mcp C ▸ ⟨p, hp, rfl⟩ :
          rhoMap C p ∈ flowPolytope (dloDigraph C) ∅ univ)).1 (dloArc C e.1.2 e.2)
      rw [rhoMap_apply] at h
      exact (show (⟨(dloArcElem (dloArc C e.1.2 e.2), (dloArc C e.1.2 e.2).1.2),
        dloArcElem_mem _⟩ : ChoicePair C) = e from
          Subtype.ext (Prod.ext (dloArcElem_dloArc _ _) rfl)) ▸ h
    · rw [mcp_eq_convexHull] at hp
      have hsum1 (L : LinearOrdering C) :
          ∑ i : S, pointOfLinearOrdering C L ⟨(i.1, S), i.2⟩ = 1 := by
        obtain ⟨m, ⟨hmS, hmmax⟩, hm_uniq⟩ := L.existsUnique_max_of_nonempty hS
        rw [Finset.sum_eq_single (⟨m, hmS⟩ : S)]
        · rw [pointOfLinearOrdering_def]; dsimp only; split_ifs with hall
          · rfl
          · exfalso; apply hall; intro j hj; obtain ⟨hjS, hjm⟩ := Finset.mem_sdiff.mp hj
            exact (hmmax j hjS).resolve_left (Ne.symm (Finset.notMem_singleton.mp hjm))
        · intro ⟨i, hiS⟩ _ hne; rw [pointOfLinearOrdering_def]; dsimp only; split_ifs with hall
          · exfalso; apply hne; apply Subtype.ext; exact hm_uniq i ⟨hiS, fun j hj ↦ by
              by_cases hji : j = i
              · exact hji ▸ L.ge_refl i
              · exact Or.inr (hall j (Finset.mem_sdiff.mpr ⟨hj, Finset.notMem_singleton.mpr hji⟩))⟩
          · rfl
        · intro h; exact (h (Finset.mem_univ (⟨m, hmS⟩ : S))).elim
      have hK : Convex ℝ {q : ChoicePair C → ℝ | ∑ i : S, q ⟨(i.1, S), i.2⟩ = 1} :=
        fun x hx y hy a b _ _ hab ↦ by
          change ∑ i : S, (a * x ⟨(i.1, S), i.2⟩ + b * y ⟨(i.1, S), i.2⟩) = 1
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          change a * (∑ i : S, x ⟨(i.1, S), i.2⟩) + b * (∑ i : S, y ⟨(i.1, S), i.2⟩) = 1
          rw [hx, hy, mul_one, mul_one, hab]
      exact convexHull_min (fun q hq ↦ by obtain ⟨L, rfl⟩ := hq; exact hsum1 L) hK hp
    · have hrho : rhoMap C p ∈ flowPolytope (dloDigraph C) ∅ Finset.univ :=
        ⟨fun a ↦ hq ⟨(dloArcElem a, a.1.2), dloArcElem_mem a⟩,
         fun T hTs hTt ↦ by simpa [hTs] using netOutflow_rhoMap p hsum T hTt,
         by simpa using netOutflow_rhoMap p hsum ∅ fun he ↦
           let ⟨c⟩ := hNe; Finset.notMem_empty c (he ▸ Finset.mem_univ c)⟩
      exact (rhoLinearEquiv C).injective.mem_set_image.mp (by
        change rhoMap C p ∈ rhoMap C '' mcp C; rw [rhoMap_image_mcp C]; exact hrho)

end FioriniNetwork

end Papers.arxiv_2207_06925
