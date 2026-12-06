module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haotian Tong, Dag Westerståhl, "Carnap's
   problem for intuitionistic propositional logic", arXiv:2207.14705,
   https://arxiv.org/abs/2207.14705. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_14705.NuclearSemantics
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Sets.Opens

/-!
# Topological Semantics and Dragalin Sublocale Representation

Formalization of Section 2.2 Example 2.6, Dragalin's representation
theorem, the fixpoint characterization, and the
connective homomorphism lemma of Haotian Tong and Dag Westerståhl,
*"Carnap's problem for intuitionistic propositional logic"* (`arXiv:2207.14705`), in Lean with
standard axioms.

## Main declarations

- `TopoInterpretation`, `TopoValuation`, `TopoInterpretation.eval`,
  `TopoInterpretation.ConsistentWith`, `TopoInterpretation.eval_eq_univ_of_entails_empty`,
  `standardTopoInterpretation`, `coe_standardTopo_imp`: topological interpretations in the
  signature `{⊥, ∧, ∨, →}`, semantic evaluation, consistency with a consequence relation, and
  standard Stone–Tarski topological semantics on `TopologicalSpace.Opens X`.
- `NonemptyOpen`, `dragalinTopoPrincipal`, `dragalinTopoNucleus`,
  `mem_dragalinTopoNucleus_iff`, `dragalinTopoNucleus_bot`,
  `dragalinTopoNucleus_fixed_iff_exists`, `dragalinTopoNucleus_fixed_iff_bot_or_exists`,
  `dragalinTopoIso`: the Dragalin poset `(Ω(X)⁻, ⊇)` of nonempty open sets, the dense Dragalin
  nucleus `j`, characterization of `j`-fixed upsets as empty or principal, and the order
  isomorphism `TopologicalSpace.Opens X ≃o (dragalinTopoNucleus X).toSublocale`.
- `standardNuclear_dragalinTopo_bot`, `standardNuclear_dragalinTopo_and`,
  `standardNuclear_dragalinTopo_or`, `standardNuclear_dragalinTopo_imp`: agreement of the
  standard nuclear connectives on `(dragalinTopoNucleus X).toSublocale` with the standard
  topological connectives under `dragalinTopoIso X`.
- `TopoInterpretation.toNuclear`, `TopoInterpretation.eval_toNuclear`,
  `TopoInterpretation.consistentWith_toNuclear`, `TopoInterpretation.eq_standard_of_toNuclear_eq`,
  `dragalinTopoNucleus_real_ne_bot`: transport of topological interpretations to nuclear
  interpretations, preservation of consistency, reduction of topological categoricity to nuclear
  categoricity, and nontriviality of `dragalinTopoNucleus ℝ`.

## Source correspondence

- `Carnap_s_problem_for_IL.tex`:
  - Section 2.2 (Example 2.6, topological truth definition): `TopoInterpretation`,
    `TopoValuation`, `TopoInterpretation.eval`, `TopoInterpretation.ConsistentWith`,
    `standardTopoInterpretation`, `coe_standardTopo_imp`.
  - Section 2.2 (Dragalin's representation theorem): `NonemptyOpen`, `dragalinTopoPrincipal`,
    `dragalinTopoNucleus`, `mem_dragalinTopoNucleus_iff`, `dragalinTopoNucleus_bot`,
    `dragalinTopoIso`.
  - Section 2.2 (topological helper lemma and `jA = A` characterization):
    `dragalinTopoNucleus_fixed_iff_exists`, `dragalinTopoNucleus_fixed_iff_bot_or_exists`,
    `standardNuclear_dragalinTopo_bot`, `standardNuclear_dragalinTopo_and`,
    `standardNuclear_dragalinTopo_or`, `standardNuclear_dragalinTopo_imp`.
  - Section 2.3 (Corollary to main theorem): `TopoInterpretation.toNuclear`,
    `TopoInterpretation.eval_toNuclear`, `TopoInterpretation.consistentWith_toNuclear`,
    `TopoInterpretation.eq_standard_of_toNuclear_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_14705

/-! ### Topological Interpretations and Standard Topological Semantics -/

section TopologicalInterpretations

/-- A topological interpretation of intuitionistic propositional logic on
`TopologicalSpace.Opens X`, assigning open sets to `⊥` and binary operations on open sets to
`∧`, `∨`, and `→`. -/
@[ext]
structure TopoInterpretation (X : Type*) [TopologicalSpace X] where
  /-- Interpretation of falsum `⊥` as an open subset of `X`. -/
  bot : TopologicalSpace.Opens X
  /-- Interpretation of conjunction `∧` on open subsets of `X`. -/
  and : TopologicalSpace.Opens X → TopologicalSpace.Opens X → TopologicalSpace.Opens X
  /-- Interpretation of disjunction `∨` on open subsets of `X`. -/
  or : TopologicalSpace.Opens X → TopologicalSpace.Opens X → TopologicalSpace.Opens X
  /-- Interpretation of implication `→` on open subsets of `X`. -/
  imp : TopologicalSpace.Opens X → TopologicalSpace.Opens X → TopologicalSpace.Opens X

/-- A topological valuation assigns an open subset of `X` to each propositional variable in `P`. -/
abbrev TopoValuation (P X : Type*) [TopologicalSpace X] := P → TopologicalSpace.Opens X

namespace TopoInterpretation

variable {P X : Type*} [TopologicalSpace X]

/-- Compositional semantic value `I.eval v φ : TopologicalSpace.Opens X` of `φ : IntFormula P`
under a topological interpretation `I` and valuation `v : TopoValuation P X`. -/
@[expose] def eval (I : TopoInterpretation X) (v : TopoValuation P X) :
    IntFormula P → TopologicalSpace.Opens X
  | .var p => v p
  | .bot => I.bot
  | .and φ ψ => I.and (I.eval v φ) (I.eval v ψ)
  | .or φ ψ => I.or (I.eval v φ) (I.eval v ψ)
  | .imp φ ψ => I.imp (I.eval v φ) (I.eval v ψ)

/-- Semantic value of an atomic variable `var p` under `TopoInterpretation.eval`. -/
@[simp, grind =]
lemma eval_var (I : TopoInterpretation X) (v : TopoValuation P X) (p : P) :
    I.eval v (.var p) = v p := rfl

/-- Semantic value of falsum `bot` under `TopoInterpretation.eval`. -/
@[simp, grind =]
lemma eval_bot (I : TopoInterpretation X) (v : TopoValuation P X) :
    I.eval v .bot = I.bot := rfl

/-- Semantic value of a conjunction `φ.and ψ` under `TopoInterpretation.eval`. -/
@[simp, grind =]
lemma eval_and (I : TopoInterpretation X) (v : TopoValuation P X) (φ ψ : IntFormula P) :
    I.eval v (φ.and ψ) = I.and (I.eval v φ) (I.eval v ψ) := rfl

/-- Semantic value of a disjunction `φ.or ψ` under `TopoInterpretation.eval`. -/
@[simp, grind =]
lemma eval_or (I : TopoInterpretation X) (v : TopoValuation P X) (φ ψ : IntFormula P) :
    I.eval v (φ.or ψ) = I.or (I.eval v φ) (I.eval v ψ) := rfl

/-- Semantic value of an implication `φ.imp ψ` under `TopoInterpretation.eval`. -/
@[simp, grind =]
lemma eval_imp (I : TopoInterpretation X) (v : TopoValuation P X) (φ ψ : IntFormula P) :
    I.eval v (φ.imp ψ) = I.imp (I.eval v φ) (I.eval v ψ) := rfl

/-- A topological interpretation `I` is consistent with a consequence relation `entails` if
whenever `entails Γ φ`, every valuation `v` satisfies
`⋂ ψ ∈ Γ, (I.eval v ψ : Set X) ⊆ I.eval v φ`. -/
@[expose] def ConsistentWith (I : TopoInterpretation X)
    (entails : Set (IntFormula P) → IntFormula P → Prop) : Prop :=
  ∀ (Γ : Set (IntFormula P)) (φ : IntFormula P), entails Γ φ →
    ∀ v : TopoValuation P X, (⋂ ψ ∈ Γ, (I.eval v ψ : Set X)) ⊆ (I.eval v φ : Set X)

/-- Definitional unfolding of `TopoInterpretation.ConsistentWith`. -/
lemma consistentWith_def (I : TopoInterpretation X)
    (entails : Set (IntFormula P) → IntFormula P → Prop) :
    I.ConsistentWith entails =
      ∀ (Γ : Set (IntFormula P)) (φ : IntFormula P), entails Γ φ →
        ∀ v : TopoValuation P X, (⋂ ψ ∈ Γ, (I.eval v ψ : Set X)) ⊆ (I.eval v φ : Set X) := rfl

/-- Special case of consistency on theorems: if `I` is consistent with `entails` and
`entails ∅ φ`, then `(I.eval v φ : Set X) = Set.univ` for every valuation `v`. -/
theorem eval_eq_univ_of_entails_empty {I : TopoInterpretation X}
    {entails : Set (IntFormula P) → IntFormula P → Prop}
    (hI : I.ConsistentWith entails) {φ : IntFormula P} (hφ : entails ∅ φ)
    (v : TopoValuation P X) : (I.eval v φ : Set X) = Set.univ := by
  simpa using hI ∅ φ hφ v

end TopoInterpretation

/-- The standard Stone–Tarski topological interpretation on `TopologicalSpace.Opens X`, using
`⊥`, `⊓`, `⊔`, and Heyting implication `⇨`. -/
@[expose] def standardTopoInterpretation (X : Type*) [TopologicalSpace X] :
    TopoInterpretation X where
  bot := ⊥
  and := (· ⊓ ·)
  or := (· ⊔ ·)
  imp := (· ⇨ ·)

/-- Falsum under `standardTopoInterpretation X` is `⊥`. -/
@[simp, grind =]
lemma standardTopoInterpretation_bot (X : Type*) [TopologicalSpace X] :
    (standardTopoInterpretation X).bot = ⊥ := rfl

/-- Conjunction under `standardTopoInterpretation X` is binary meet `U ⊓ V`. -/
@[simp, grind =]
lemma standardTopoInterpretation_and (X : Type*) [TopologicalSpace X]
    (U V : TopologicalSpace.Opens X) :
    (standardTopoInterpretation X).and U V = U ⊓ V := rfl

/-- Disjunction under `standardTopoInterpretation X` is binary join `U ⊔ V`. -/
@[simp, grind =]
lemma standardTopoInterpretation_or (X : Type*) [TopologicalSpace X]
    (U V : TopologicalSpace.Opens X) :
    (standardTopoInterpretation X).or U V = U ⊔ V := rfl

/-- Implication under `standardTopoInterpretation X` is Heyting implication `U ⇨ V`. -/
@[simp, grind =]
lemma standardTopoInterpretation_imp (X : Type*) [TopologicalSpace X]
    (U V : TopologicalSpace.Opens X) :
    (standardTopoInterpretation X).imp U V = U ⇨ V := rfl

/-- Underlying set of `(standardTopoInterpretation X).imp U V` is
`interior ((U : Set X)ᶜ ∪ (V : Set X))`. -/
@[norm_cast, grind =]
theorem coe_standardTopo_imp {X : Type*} [TopologicalSpace X]
    (U V : TopologicalSpace.Opens X) :
    (((standardTopoInterpretation X).imp U V : TopologicalSpace.Opens X) : Set X) =
      interior ((U : Set X)ᶜ ∪ (V : Set X)) := by
  rw [standardTopoInterpretation_imp, TopologicalSpace.Opens.coe_himp, BooleanAlgebra.himp_eq,
    Set.union_comm]

end TopologicalInterpretations

/-! ### Dragalin Poset `(Ω(X)⁻, ⊇)`, Dense Nucleus, and Sublocale Isomorphism -/

section DragalinTopology

/-- The poset `Ω(X)⁻` of nonempty open subsets of a topological space `X`, ordered by reverse
inclusion `U ≤ V ↔ V.opens ≤ U.opens`. -/
@[ext]
structure NonemptyOpen (X : Type*) [TopologicalSpace X] where
  /-- Underlying open subset in `TopologicalSpace.Opens X`. -/
  opens : TopologicalSpace.Opens X
  /-- Witness that `opens` is nonempty (`opens ≠ ⊥`). -/
  nonempty : opens ≠ ⊥

/-- Reverse-inclusion partial order `U ≤ V ↔ V.opens ≤ U.opens` on `NonemptyOpen X`. -/
@[instance_reducible]
instance NonemptyOpen.instPartialOrder (X : Type*) [TopologicalSpace X] :
    PartialOrder (NonemptyOpen X) where
  le U V := V.opens ≤ U.opens
  le_refl _ := le_rfl
  le_trans _ _ _ hab hbc := hbc.trans hab
  le_antisymm _ _ hab hba := NonemptyOpen.ext (le_antisymm hba hab)

/-- Characterization of the order on `NonemptyOpen X` by reverse inclusion of open sets. -/
@[simp, grind =]
lemma NonemptyOpen.le_iff {X : Type*} [TopologicalSpace X] (U V : NonemptyOpen X) :
    U ≤ V ↔ V.opens ≤ U.opens := Iff.rfl

/-- The upper set `{Z : NonemptyOpen X | Z.opens ≤ U}` of nonempty open subsets contained in `U`,
which is `⊤` (`∅`) when `U = ⊥` and `UpperSet.Ici ⟨U, hU⟩` when `U ≠ ⊥`. -/
@[expose] def dragalinTopoPrincipal (X : Type*) [TopologicalSpace X]
    (U : TopologicalSpace.Opens X) : UpperSet (NonemptyOpen X) where
  carrier := {Z : NonemptyOpen X | Z.opens ≤ U}
  upper' _ _ hle hZU := (NonemptyOpen.le_iff _ _ |>.mp hle).trans hZU

/-- Membership in `dragalinTopoPrincipal X U` is inclusion `Z.opens ≤ U`. -/
@[simp, grind =]
lemma mem_dragalinTopoPrincipal_iff {X : Type*} [TopologicalSpace X]
    (U : TopologicalSpace.Opens X) (Z : NonemptyOpen X) :
    Z ∈ dragalinTopoPrincipal X U ↔ Z.opens ≤ U := by rfl

@[simp]
private lemma dragalinTopoPrincipal_bot (X : Type*) [TopologicalSpace X] :
    dragalinTopoPrincipal X ⊥ = ⊤ := by
  ext Z
  simp [Z.nonempty]

private lemma dragalinTopoPrincipal_of_ne_bot {X : Type*} [TopologicalSpace X]
    {U : TopologicalSpace.Opens X} (hU : U ≠ ⊥) :
    dragalinTopoPrincipal X U = UpperSet.Ici ⟨U, hU⟩ := by
  ext Z
  simp

/-- Joining all nonempty open subsets contained in `U : TopologicalSpace.Opens X` recovers `U`. -/
lemma iSup_dragalinTopoPrincipal {X : Type*} [TopologicalSpace X]
    (U : TopologicalSpace.Opens X) :
    (⨆ Z ∈ dragalinTopoPrincipal X U, Z.opens) = U := by
  refine le_antisymm (iSup₂_le fun _ hZ ↦ hZ) ?_
  by_cases hU : U = ⊥
  · rw [hU]; exact bot_le
  · exact le_biSup (fun Z : NonemptyOpen X ↦ Z.opens)
      ((mem_dragalinTopoPrincipal_iff U ⟨U, hU⟩).mpr le_rfl)

private lemma iSup_opens_sup {X : Type*} [TopologicalSpace X]
    (U V : UpperSet (NonemptyOpen X)) :
    (⨆ Z ∈ U ⊔ V, Z.opens) = (⨆ Z ∈ U, Z.opens) ⊓ (⨆ Z ∈ V, Z.opens) := by
  refine le_antisymm (le_inf
    (iSup₂_le fun Z hZ ↦ le_biSup (fun W : NonemptyOpen X ↦ W.opens)
      (UpperSet.mem_sup_iff.mp hZ).1)
    (iSup₂_le fun Z hZ ↦ le_biSup (fun W : NonemptyOpen X ↦ W.opens)
      (UpperSet.mem_sup_iff.mp hZ).2)) ?_
  rw [iSup_inf_eq]
  refine iSup_le fun Z₁ ↦ ?_
  rw [iSup_inf_eq]
  refine iSup_le fun hZ₁ ↦ ?_
  rw [inf_iSup_eq]
  refine iSup_le fun Z₂ ↦ ?_
  rw [inf_iSup_eq]
  refine iSup_le fun hZ₂ ↦ ?_
  by_cases hbot : Z₁.opens ⊓ Z₂.opens = ⊥
  · rw [hbot]; exact bot_le
  · let W : NonemptyOpen X := ⟨Z₁.opens ⊓ Z₂.opens, hbot⟩
    have hWU : W ∈ U := U.upper ((NonemptyOpen.le_iff Z₁ W).mpr inf_le_left) hZ₁
    have hWV : W ∈ V := V.upper ((NonemptyOpen.le_iff Z₂ W).mpr inf_le_right) hZ₂
    exact le_biSup (fun Z : NonemptyOpen X ↦ Z.opens) (UpperSet.mem_sup_iff.mpr ⟨hWU, hWV⟩)

/-- Dragalin's dense nucleus `j` on `OrderDual (UpperSet (NonemptyOpen X))`, sending an upset `A`
to the principal upset generated by the union of all open sets in `A`. -/
@[expose] def dragalinTopoNucleus (X : Type*) [TopologicalSpace X] :
    Nucleus (OrderDual (UpperSet (NonemptyOpen X))) where
  toFun A := OrderDual.toDual
    (dragalinTopoPrincipal X (⨆ Z ∈ (OrderDual.ofDual A : UpperSet (NonemptyOpen X)), Z.opens))
  map_inf' A B := by
    apply OrderDual.ofDual_inj.mp
    ext Z
    rw [SetLike.mem_coe, SetLike.mem_coe, OrderDual.ofDual_toDual,
      show OrderDual.ofDual (A ⊓ B) = OrderDual.ofDual A ⊔ OrderDual.ofDual B from rfl,
      show OrderDual.ofDual (OrderDual.toDual
        (dragalinTopoPrincipal X (⨆ Z ∈ OrderDual.ofDual A, Z.opens)) ⊓
        OrderDual.toDual (dragalinTopoPrincipal X (⨆ Z ∈ OrderDual.ofDual B, Z.opens))) =
        dragalinTopoPrincipal X (⨆ Z ∈ OrderDual.ofDual A, Z.opens) ⊔
          dragalinTopoPrincipal X (⨆ Z ∈ OrderDual.ofDual B, Z.opens) from rfl,
      UpperSet.mem_sup_iff, mem_dragalinTopoPrincipal_iff, mem_dragalinTopoPrincipal_iff,
      mem_dragalinTopoPrincipal_iff, iSup_opens_sup, le_inf_iff]
  idempotent' A := by
    change dragalinTopoPrincipal X
        (⨆ Z ∈ (OrderDual.ofDual A : UpperSet (NonemptyOpen X)), Z.opens) ≤
      dragalinTopoPrincipal X (⨆ W ∈ dragalinTopoPrincipal X
        (⨆ Z ∈ (OrderDual.ofDual A : UpperSet (NonemptyOpen X)), Z.opens), W.opens)
    rw [iSup_dragalinTopoPrincipal]
  le_apply' A := by
    change dragalinTopoPrincipal X
        (⨆ Z ∈ (OrderDual.ofDual A : UpperSet (NonemptyOpen X)), Z.opens) ≤
      OrderDual.ofDual A
    intro Z hZ
    exact (mem_dragalinTopoPrincipal_iff _ Z).mpr
      (le_biSup (fun W : NonemptyOpen X ↦ W.opens) hZ)

/-- Pointwise membership characterization of `dragalinTopoNucleus X`: `Z` belongs to
`dragalinTopoNucleus X A` if and only if `Z.opens ≤ ⨆ W ∈ OrderDual.ofDual A, W.opens`. -/
@[simp, grind =]
theorem mem_dragalinTopoNucleus_iff {X : Type*} [TopologicalSpace X]
    (A : OrderDual (UpperSet (NonemptyOpen X))) (Z : NonemptyOpen X) :
    Z ∈ (OrderDual.ofDual (dragalinTopoNucleus X A) : UpperSet (NonemptyOpen X)) ↔
      Z.opens ≤ ⨆ W ∈ (OrderDual.ofDual A : UpperSet (NonemptyOpen X)), W.opens := by rfl

/-- The Dragalin nucleus `dragalinTopoNucleus X` is dense (`dragalinTopoNucleus X ⊥ = ⊥`). -/
theorem dragalinTopoNucleus_bot (X : Type*) [TopologicalSpace X] :
    dragalinTopoNucleus X ⊥ = ⊥ := by
  refine OrderDual.ofDual_inj.mp (UpperSet.ext (Set.ext fun Z ↦ ?_))
  simp [Z.nonempty]

/-- An element `A` is fixed by `dragalinTopoNucleus X` if and only if `A` is the dual of
`dragalinTopoPrincipal X U` for some open set `U : TopologicalSpace.Opens X`. -/
theorem dragalinTopoNucleus_fixed_iff_exists {X : Type*} [TopologicalSpace X]
    (A : OrderDual (UpperSet (NonemptyOpen X))) :
    dragalinTopoNucleus X A = A ↔
      ∃ U : TopologicalSpace.Opens X, A = OrderDual.toDual (dragalinTopoPrincipal X U) := by
  refine ⟨fun h ↦ ⟨⨆ Z ∈ (OrderDual.ofDual A : UpperSet (NonemptyOpen X)), Z.opens, h.symm⟩, ?_⟩
  rintro ⟨U, rfl⟩
  apply OrderDual.ofDual_inj.mp
  ext Z
  rw [SetLike.mem_coe, SetLike.mem_coe, mem_dragalinTopoNucleus_iff, OrderDual.ofDual_toDual,
    iSup_dragalinTopoPrincipal, mem_dragalinTopoPrincipal_iff]

/-- Classification of `dragalinTopoNucleus X`-fixed upsets: `A` is fixed by
`dragalinTopoNucleus X` if and only if `A = ⊥` (empty upset) or
`OrderDual.ofDual A = UpperSet.Ici U` for some `U : NonemptyOpen X`. -/
theorem dragalinTopoNucleus_fixed_iff_bot_or_exists {X : Type*} [TopologicalSpace X]
    (A : OrderDual (UpperSet (NonemptyOpen X))) :
    dragalinTopoNucleus X A = A ↔
      A = ⊥ ∨ ∃ U : NonemptyOpen X, OrderDual.ofDual A = UpperSet.Ici U := by
  rw [dragalinTopoNucleus_fixed_iff_exists]
  refine ⟨?_, ?_⟩
  · rintro ⟨V, rfl⟩
    by_cases hV : V = ⊥
    · left; subst hV; simp [OrderDual.toDual_top]
    · right; exact ⟨⟨V, hV⟩, dragalinTopoPrincipal_of_ne_bot hV⟩
  · rintro (rfl | ⟨U, hA⟩)
    · exact ⟨⊥, by simp [OrderDual.toDual_top]⟩
    · refine ⟨U.opens, OrderDual.ofDual_inj.mp ?_⟩
      rw [hA, OrderDual.ofDual_toDual, dragalinTopoPrincipal_of_ne_bot U.nonempty]

/-- Dragalin's order isomorphism `TopologicalSpace.Opens X ≃o (dragalinTopoNucleus X).toSublocale`
identifying the locale of open sets of `X` with the sublocale of `dragalinTopoNucleus X`-fixed
upsets of nonempty open sets. -/
@[expose] def dragalinTopoIso (X : Type*) [TopologicalSpace X] :
    TopologicalSpace.Opens X ≃o (dragalinTopoNucleus X).toSublocale where
  toFun U := ⟨OrderDual.toDual (dragalinTopoPrincipal X U),
    Nucleus.mem_toSublocale.mpr ⟨OrderDual.toDual (dragalinTopoPrincipal X U),
      (dragalinTopoNucleus_fixed_iff_exists _).mpr ⟨U, rfl⟩⟩⟩
  invFun A := ⨆ Z ∈ (OrderDual.ofDual A.val : UpperSet (NonemptyOpen X)), Z.opens
  left_inv U := iSup_dragalinTopoPrincipal U
  right_inv A := by
    obtain ⟨y, hy⟩ := Nucleus.mem_toSublocale.mp A.2
    refine Subtype.ext ?_
    dsimp only
    rw [← hy,
      show OrderDual.ofDual ((dragalinTopoNucleus X) y) =
        dragalinTopoPrincipal X (⨆ Z ∈ OrderDual.ofDual y, Z.opens) from rfl,
      iSup_dragalinTopoPrincipal]
    rfl
  map_rel_iff' {U V} := by
    change OrderDual.toDual (dragalinTopoPrincipal X U) ≤
        OrderDual.toDual (dragalinTopoPrincipal X V) ↔ U ≤ V
    change dragalinTopoPrincipal X V ≤ dragalinTopoPrincipal X U ↔ U ≤ V
    refine ⟨fun h ↦ ?_, fun h Z hZ ↦ (mem_dragalinTopoPrincipal_iff V Z).mpr
      ((mem_dragalinTopoPrincipal_iff U Z).mp hZ |>.trans h)⟩
    rw [← iSup_dragalinTopoPrincipal U]
    exact iSup₂_le fun Z hZ ↦ h hZ

/-- Underlying value in `OrderDual (UpperSet (NonemptyOpen X))` of `dragalinTopoIso X U`. -/
@[simp, grind =]
lemma coe_dragalinTopoIso_apply (X : Type*) [TopologicalSpace X]
    (U : TopologicalSpace.Opens X) :
    ((dragalinTopoIso X U : (dragalinTopoNucleus X).toSublocale) :
        OrderDual (UpperSet (NonemptyOpen X))) =
      OrderDual.toDual (dragalinTopoPrincipal X U) :=
  rfl

/-- Inverse map `(dragalinTopoIso X).symm A` takes the join of all open sets in `A`. -/
@[simp, grind =]
lemma dragalinTopoIso_symm_apply (X : Type*) [TopologicalSpace X]
    (A : (dragalinTopoNucleus X).toSublocale) :
    (dragalinTopoIso X).symm A =
      ⨆ Z ∈ (OrderDual.ofDual A.val : UpperSet (NonemptyOpen X)), Z.opens :=
  rfl

end DragalinTopology

/-! ### Connective Homomorphism Lemma and Topological-to-Nuclear Transport -/

section ConnectiveTransport

private lemma mem_ofDual_sublocale_iff_le_symm {X : Type*} [TopologicalSpace X]
    (A : (dragalinTopoNucleus X).toSublocale) (Z : NonemptyOpen X) :
    Z ∈ (OrderDual.ofDual A.val : UpperSet (NonemptyOpen X)) ↔
      Z.opens ≤ (dragalinTopoIso X).symm A := by
  have hA : A = dragalinTopoIso X ((dragalinTopoIso X).symm A) :=
    ((dragalinTopoIso X).apply_symm_apply A).symm
  conv_lhs => rw [hA, coe_dragalinTopoIso_apply, OrderDual.ofDual_toDual]
  exact mem_dragalinTopoPrincipal_iff ((dragalinTopoIso X).symm A) Z

/-- Agreement of falsum `⊥` between `standardNuclearInterpretation (dragalinTopoNucleus X)` and
`standardTopoInterpretation X` under `dragalinTopoIso X`. -/
theorem standardNuclear_dragalinTopo_bot (X : Type*) [TopologicalSpace X] :
    (standardNuclearInterpretation (dragalinTopoNucleus X)).bot =
      dragalinTopoIso X (standardTopoInterpretation X).bot := by
  apply Subtype.ext
  rw [coe_standardNuclear_bot, dragalinTopoNucleus_bot, coe_dragalinTopoIso_apply,
    standardTopoInterpretation_bot, dragalinTopoPrincipal_bot, OrderDual.toDual_top]

/-- Agreement of conjunction `∧` between `standardNuclearInterpretation (dragalinTopoNucleus X)`
and `standardTopoInterpretation X` under `dragalinTopoIso X`. -/
theorem standardNuclear_dragalinTopo_and (X : Type*) [TopologicalSpace X]
    (A B : (dragalinTopoNucleus X).toSublocale) :
    (standardNuclearInterpretation (dragalinTopoNucleus X)).and A B =
      dragalinTopoIso X
        ((standardTopoInterpretation X).and
          ((dragalinTopoIso X).symm A) ((dragalinTopoIso X).symm B)) := by
  apply Subtype.ext
  apply OrderDual.ofDual_inj.mp
  ext Z
  change Z ∈ ((OrderDual.ofDual ((standardNuclearInterpretation (dragalinTopoNucleus X)).and
      A B).val : UpperSet (NonemptyOpen X)) : Set (NonemptyOpen X)) ↔
    Z ∈ (OrderDual.ofDual (dragalinTopoIso X ((standardTopoInterpretation X).and
      ((dragalinTopoIso X).symm A) ((dragalinTopoIso X).symm B))).val :
      UpperSet (NonemptyOpen X))
  rw [coe_standardNuclear_and, Set.mem_inter_iff, SetLike.mem_coe, SetLike.mem_coe,
    mem_ofDual_sublocale_iff_le_symm, mem_ofDual_sublocale_iff_le_symm,
    coe_dragalinTopoIso_apply, OrderDual.ofDual_toDual, mem_dragalinTopoPrincipal_iff,
    standardTopoInterpretation_and, le_inf_iff]

/-- Agreement of disjunction `∨` between `standardNuclearInterpretation (dragalinTopoNucleus X)`
and `standardTopoInterpretation X` under `dragalinTopoIso X`. -/
theorem standardNuclear_dragalinTopo_or (X : Type*) [TopologicalSpace X]
    (A B : (dragalinTopoNucleus X).toSublocale) :
    (standardNuclearInterpretation (dragalinTopoNucleus X)).or A B =
      dragalinTopoIso X
        ((standardTopoInterpretation X).or
          ((dragalinTopoIso X).symm A) ((dragalinTopoIso X).symm B)) := by
  apply Subtype.ext
  rw [coe_standardNuclear_or, coe_dragalinTopoIso_apply]
  apply OrderDual.ofDual_inj.mp
  ext Z
  rw [SetLike.mem_coe, SetLike.mem_coe, mem_dragalinTopoNucleus_iff, OrderDual.ofDual_toDual,
    mem_dragalinTopoPrincipal_iff, standardTopoInterpretation_or,
    show OrderDual.ofDual (A.val ⊔ B.val) =
      OrderDual.ofDual A.val ⊓ OrderDual.ofDual B.val from rfl]
  have hsup : (⨆ W ∈ (OrderDual.ofDual A.val ⊓ OrderDual.ofDual B.val :
      UpperSet (NonemptyOpen X)), W.opens) =
      (dragalinTopoIso X).symm A ⊔ (dragalinTopoIso X).symm B := by
    refine le_antisymm (iSup₂_le fun W hW ↦ ?_) (sup_le ?_ ?_)
    · rcases UpperSet.mem_inf_iff.mp hW with hWA | hWB
      · exact le_sup_of_le_left (le_biSup (fun U : NonemptyOpen X ↦ U.opens) hWA)
      · exact le_sup_of_le_right (le_biSup (fun U : NonemptyOpen X ↦ U.opens) hWB)
    · exact iSup₂_le fun W hW ↦ le_biSup (fun U : NonemptyOpen X ↦ U.opens)
        (UpperSet.mem_inf_iff.mpr (Or.inl hW))
    · exact iSup₂_le fun W hW ↦ le_biSup (fun U : NonemptyOpen X ↦ U.opens)
        (UpperSet.mem_inf_iff.mpr (Or.inr hW))
  rw [hsup]

/-- Agreement of implication `→` between `standardNuclearInterpretation (dragalinTopoNucleus X)`
and `standardTopoInterpretation X` under `dragalinTopoIso X`. -/
theorem standardNuclear_dragalinTopo_imp (X : Type*) [TopologicalSpace X]
    (A B : (dragalinTopoNucleus X).toSublocale) :
    (standardNuclearInterpretation (dragalinTopoNucleus X)).imp A B =
      dragalinTopoIso X
        ((standardTopoInterpretation X).imp
          ((dragalinTopoIso X).symm A) ((dragalinTopoIso X).symm B)) := by
  apply Subtype.ext
  apply OrderDual.ofDual_inj.mp
  ext Z
  change Z ∈ (OrderDual.ofDual ((standardNuclearInterpretation (dragalinTopoNucleus X)).imp
      A B).val : UpperSet (NonemptyOpen X)) ↔
    Z ∈ (OrderDual.ofDual (dragalinTopoIso X ((standardTopoInterpretation X).imp
      ((dragalinTopoIso X).symm A) ((dragalinTopoIso X).symm B))).val :
      UpperSet (NonemptyOpen X))
  rw [mem_standardNuclear_imp_iff, coe_dragalinTopoIso_apply, OrderDual.ofDual_toDual,
    mem_dragalinTopoPrincipal_iff, standardTopoInterpretation_imp, le_himp_iff]
  simp_rw [NonemptyOpen.le_iff, mem_ofDual_sublocale_iff_le_symm]
  refine ⟨fun h ↦ ?_, fun h W hWZ hWA ↦ le_trans (le_inf hWZ hWA) h⟩
  have hjoin : Z.opens ⊓ (dragalinTopoIso X).symm A =
      ⨆ W ∈ dragalinTopoPrincipal X (Z.opens ⊓ (dragalinTopoIso X).symm A), W.opens :=
    (iSup_dragalinTopoPrincipal _).symm
  rw [hjoin]
  refine iSup₂_le fun W hW ↦ ?_
  rw [mem_dragalinTopoPrincipal_iff, le_inf_iff] at hW
  exact h W hW.1 hW.2

/-- Transport a topological interpretation `I : TopoInterpretation X` along `dragalinTopoIso X` to
a nuclear interpretation on `(NonemptyOpen X, dragalinTopoNucleus X)`. -/
@[expose] def TopoInterpretation.toNuclear {X : Type*} [TopologicalSpace X]
    (I : TopoInterpretation X) : NuclearInterpretation (dragalinTopoNucleus X) where
  bot := dragalinTopoIso X I.bot
  and A B := dragalinTopoIso X (I.and ((dragalinTopoIso X).symm A) ((dragalinTopoIso X).symm B))
  or A B := dragalinTopoIso X (I.or ((dragalinTopoIso X).symm A) ((dragalinTopoIso X).symm B))
  imp A B := dragalinTopoIso X (I.imp ((dragalinTopoIso X).symm A) ((dragalinTopoIso X).symm B))

namespace TopoInterpretation

variable {P X : Type*} [TopologicalSpace X]

/-- Falsum of `I.toNuclear` is `dragalinTopoIso X I.bot`. -/
@[simp, grind =]
lemma toNuclear_bot (I : TopoInterpretation X) :
    I.toNuclear.bot = dragalinTopoIso X I.bot := rfl

/-- Conjunction of `I.toNuclear` conjugates `I.and` by `dragalinTopoIso X`. -/
@[simp, grind =]
lemma toNuclear_and (I : TopoInterpretation X) (A B : (dragalinTopoNucleus X).toSublocale) :
    I.toNuclear.and A B =
      dragalinTopoIso X (I.and ((dragalinTopoIso X).symm A) ((dragalinTopoIso X).symm B)) := rfl

/-- Disjunction of `I.toNuclear` conjugates `I.or` by `dragalinTopoIso X`. -/
@[simp, grind =]
lemma toNuclear_or (I : TopoInterpretation X) (A B : (dragalinTopoNucleus X).toSublocale) :
    I.toNuclear.or A B =
      dragalinTopoIso X (I.or ((dragalinTopoIso X).symm A) ((dragalinTopoIso X).symm B)) := rfl

/-- Implication of `I.toNuclear` conjugates `I.imp` by `dragalinTopoIso X`. -/
@[simp, grind =]
lemma toNuclear_imp (I : TopoInterpretation X) (A B : (dragalinTopoNucleus X).toSublocale) :
    I.toNuclear.imp A B =
      dragalinTopoIso X (I.imp ((dragalinTopoIso X).symm A) ((dragalinTopoIso X).symm B)) := rfl

/-- Evaluation of `φ : IntFormula P` in `I.toNuclear` under a nuclear valuation `v` equals the
`dragalinTopoIso X`-image of evaluating `φ` in `I` under `p ↦ ⨆ Z ∈ v p, Z.opens`. -/
theorem eval_toNuclear (I : TopoInterpretation X) (v : Valuation P (NonemptyOpen X))
    (φ : IntFormula P) :
    I.toNuclear.eval v φ =
      dragalinTopoIso X (I.eval (fun p ↦ ⨆ Z ∈ v p, Z.opens) φ) := by
  induction φ with
  | var p =>
    apply Subtype.ext
    rw [NuclearInterpretation.eval_var, coe_fixedUpperSet, coe_dragalinTopoIso_apply]
    rfl
  | bot => rw [NuclearInterpretation.eval_bot, toNuclear_bot, eval_bot]
  | and φ ψ ih₁ ih₂ =>
    rw [NuclearInterpretation.eval_and, toNuclear_and, ih₁, ih₂,
      (dragalinTopoIso X).symm_apply_apply, (dragalinTopoIso X).symm_apply_apply, eval_and]
  | or φ ψ ih₁ ih₂ =>
    rw [NuclearInterpretation.eval_or, toNuclear_or, ih₁, ih₂,
      (dragalinTopoIso X).symm_apply_apply, (dragalinTopoIso X).symm_apply_apply, eval_or]
  | imp φ ψ ih₁ ih₂ =>
    rw [NuclearInterpretation.eval_imp, toNuclear_imp, ih₁, ih₂,
      (dragalinTopoIso X).symm_apply_apply, (dragalinTopoIso X).symm_apply_apply, eval_imp]

/-- If a topological interpretation `I : TopoInterpretation X` is consistent with `entails`, then
its nuclear transport `I.toNuclear` is also consistent with `entails`. -/
theorem consistentWith_toNuclear {I : TopoInterpretation X}
    {entails : Set (IntFormula P) → IntFormula P → Prop} (hI : I.ConsistentWith entails) :
    I.toNuclear.ConsistentWith entails := by
  rw [NuclearInterpretation.consistentWith_iff]
  intro Γ φ hprov v Z hZ
  let vStar : TopoValuation P X := fun p ↦ ⨆ W ∈ v p, W.opens
  have hmem : ∀ χ : IntFormula P,
      Z ∈ ((OrderDual.ofDual (I.toNuclear.eval v χ).val :
        UpperSet (NonemptyOpen X)) : Set (NonemptyOpen X)) ↔
      (Z.opens : Set X) ⊆ (I.eval vStar χ : Set X) := fun χ ↦ by
    rw [eval_toNuclear, coe_dragalinTopoIso_apply, OrderDual.ofDual_toDual, SetLike.mem_coe,
      mem_dragalinTopoPrincipal_iff, SetLike.coe_subset_coe]
  rw [hmem φ]
  refine Set.Subset.trans (fun x hx ↦ Set.mem_iInter₂.mpr fun ψ hψ ↦ ?_) (hI Γ φ hprov vStar)
  exact (hmem ψ).mp (Set.mem_iInter₂.mp hZ ψ hψ) hx

/-- If the nuclear transport `I.toNuclear` coincides with `standardNuclearInterpretation`, then `I`
coincides with `standardTopoInterpretation X`. -/
theorem eq_standard_of_toNuclear_eq {I : TopoInterpretation X}
    (h : I.toNuclear = standardNuclearInterpretation (dragalinTopoNucleus X)) :
    I = standardTopoInterpretation X := by
  apply TopoInterpretation.ext
  · have hbot : I.toNuclear.bot =
        (standardNuclearInterpretation (dragalinTopoNucleus X)).bot := by rw [h]
    rw [toNuclear_bot, standardNuclear_dragalinTopo_bot] at hbot
    exact (dragalinTopoIso X).injective hbot
  · funext U V
    have hand : I.toNuclear.and (dragalinTopoIso X U) (dragalinTopoIso X V) =
        (standardNuclearInterpretation (dragalinTopoNucleus X)).and
          (dragalinTopoIso X U) (dragalinTopoIso X V) := by rw [h]
    rw [toNuclear_and, standardNuclear_dragalinTopo_and,
      (dragalinTopoIso X).symm_apply_apply, (dragalinTopoIso X).symm_apply_apply] at hand
    exact (dragalinTopoIso X).injective hand
  · funext U V
    have hor : I.toNuclear.or (dragalinTopoIso X U) (dragalinTopoIso X V) =
        (standardNuclearInterpretation (dragalinTopoNucleus X)).or
          (dragalinTopoIso X U) (dragalinTopoIso X V) := by rw [h]
    rw [toNuclear_or, standardNuclear_dragalinTopo_or,
      (dragalinTopoIso X).symm_apply_apply, (dragalinTopoIso X).symm_apply_apply] at hor
    exact (dragalinTopoIso X).injective hor
  · funext U V
    have himp : I.toNuclear.imp (dragalinTopoIso X U) (dragalinTopoIso X V) =
        (standardNuclearInterpretation (dragalinTopoNucleus X)).imp
          (dragalinTopoIso X U) (dragalinTopoIso X V) := by rw [h]
    rw [toNuclear_imp, standardNuclear_dragalinTopo_imp,
      (dragalinTopoIso X).symm_apply_apply, (dragalinTopoIso X).symm_apply_apply] at himp
    exact (dragalinTopoIso X).injective himp

end TopoInterpretation

/-- Nontriviality witness on `ℝ`: `dragalinTopoNucleus ℝ ≠ ⊥` (witnessed by the upset of
nonempty open sets contained in `(-1, 1)` or `(0, 2)`). -/
theorem dragalinTopoNucleus_real_ne_bot : dragalinTopoNucleus ℝ ≠ ⊥ := by
  intro hbot
  let U₁ : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (-1 : ℝ) 1, isOpen_Ioo⟩
  let U₂ : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (0 : ℝ) 2, isOpen_Ioo⟩
  let W : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (-1 : ℝ) 2, isOpen_Ioo⟩
  have hU₁ne : U₁ ≠ ⊥ := fun h ↦ by
    have h0 : (0 : ℝ) ∈ (⊥ : TopologicalSpace.Opens ℝ) := h ▸ ⟨neg_one_lt_zero, zero_lt_one⟩
    exact h0
  have hU₂ne : U₂ ≠ ⊥ := fun h ↦ by
    have h1 : (1 : ℝ) ∈ (⊥ : TopologicalSpace.Opens ℝ) := h ▸ ⟨zero_lt_one, one_lt_two⟩
    exact h1
  have hWne : W ≠ ⊥ := fun h ↦ by
    have h0 : (0 : ℝ) ∈ (⊥ : TopologicalSpace.Opens ℝ) := h ▸ ⟨neg_one_lt_zero, zero_lt_two⟩
    exact h0
  let A : OrderDual (UpperSet (NonemptyOpen ℝ)) :=
    OrderDual.toDual (dragalinTopoPrincipal ℝ U₁ ⊓ dragalinTopoPrincipal ℝ U₂)
  have hWmem : (⟨W, hWne⟩ : NonemptyOpen ℝ) ∈
      (OrderDual.ofDual (dragalinTopoNucleus ℝ A) : UpperSet (NonemptyOpen ℝ)) := by
    rw [mem_dragalinTopoNucleus_iff]
    intro x hx
    rcases lt_or_ge x 1 with hx1 | hx1
    · exact le_biSup (fun Z : NonemptyOpen ℝ ↦ Z.opens)
        (UpperSet.mem_inf_iff.mpr (Or.inl ((mem_dragalinTopoPrincipal_iff U₁ ⟨U₁, hU₁ne⟩).mpr
          le_rfl))) ⟨hx.1, hx1⟩
    · exact le_biSup (fun Z : NonemptyOpen ℝ ↦ Z.opens)
        (UpperSet.mem_inf_iff.mpr (Or.inr ((mem_dragalinTopoPrincipal_iff U₂ ⟨U₂, hU₂ne⟩).mpr
          le_rfl))) ⟨zero_lt_one.trans_le hx1, hx.2⟩
  rw [hbot, Nucleus.bot_apply, OrderDual.ofDual_toDual, UpperSet.mem_inf_iff,
    mem_dragalinTopoPrincipal_iff, mem_dragalinTopoPrincipal_iff] at hWmem
  rcases hWmem with h1 | h2
  · exact lt_irrefl (1 : ℝ) (h1 ⟨neg_one_lt_zero.trans zero_lt_one, one_lt_two⟩).2
  · exact lt_irrefl (0 : ℝ) (h2 ⟨neg_one_lt_zero, zero_lt_two⟩).1

end ConnectiveTransport

end Papers.arxiv_2207_14705
