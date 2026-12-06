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

public import Papers.arxiv_2207_14705.HollidayCounterexample
public import Papers.arxiv_2207_14705.NuclearCategoricity
public import Papers.arxiv_2207_14705.TopologicalSemantics

/-!
# Topological Carnap Categoricity and Alexandroff–Kripke Correspondence

Formalization of the topological part of Corollary 2.10, the Alexandroff–Kripke correspondence in
Example 2.12, and intended-domain non-vacuity checks across topological
and Kripke semantics in Haotian Tong and Dag Westerståhl, *"Carnap's problem for intuitionistic
propositional logic"* (`arXiv:2207.14705`), under standard Lean axioms.

## Main declarations

- `carnapCategorical_topological_of_three_vars`, `carnapCategorical_topological`,
  `carnapCategorical_topological_infinite`,
  `standardTopoInterpretation_consistentWith_intProvable`:
  Carnap categoricity for topological semantics (`TopoInterpretation X`) via Dragalin's
  sublocale representation (`dragalinTopoNucleus X`), together with soundness of
  `standardTopoInterpretation X`.
- `TopoInterpretation.toNegTopo`, `standardTopoInterpretation_toNegTopo`,
  `TopoInterpretation.eval_toNegTopo`, `TopoInterpretation.consistentWith_toNegTopo`,
  `not_exists_topoInterpretation_consistentWith_eq_holliday_real`:
  bridge between `{⊥, ∧, ∨, →}` topological interpretations and `{¬, ∧, ∨, →}` topological
  interpretations, showing that Holliday's regular-open interpretation on `ℝ` cannot arise from
  any consistent `{⊥, ∧, ∨, →}` topological interpretation.
- `literalWes4cTrans`, `erratum_wes4c_counterexample`:
  formal counterexample documenting the unbound metavariable typo in the negation clause of
  Holliday's negative translation.
- `alexandroffTopology`, `alexandroffTopology_fin2_eq`, `AlexandroffSpace`,
  `upperSetOrderIsoAlexandroffOpens`, `sublocaleKripkeToAlexandroff`,
  `alexandroffToSublocaleKripke`, `kripkeToAlexandroffTopo`, `alexandroffTopoToKripke`,
  `kripkeToAlexandroffTopo_consistentWith`, `kripkeToAlexandroffTopo_standard`:
  the Alexandroff upper-set topology on any poset `(X, ≤)`, order isomorphism between
  `UpperSet X` and `TopologicalSpace.Opens (AlexandroffSpace X)`, and exact equivalence between
  Kripke semantics on `X` and topological semantics on `AlexandroffSpace X`.
- `real_topological_categorical`, `real_standardTopo_consistent`,
  `alexandroffForkPoset_topological_categorical`, `alexandroffForkPoset_standardTopo_consistent`:
  concrete non-vacuous instantiations on `ℝ` and on `AlexandroffSpace Order.ForkPoset`.

## Source correspondence

- `Carnap_s_problem_for_IL.tex`:
  - Section 2.3 (Corollary 2.10, topological part): `carnapCategorical_topological`,
    `carnapCategorical_topological_infinite`, `carnapCategorical_topological_of_three_vars`.
  - Section 2.3 (Example 2.8, Alexandroff topology and negative signature):
    `TopoInterpretation.toNegTopo`, `standardTopoInterpretation_toNegTopo`,
    `TopoInterpretation.eval_toNegTopo`, `TopoInterpretation.consistentWith_toNegTopo`,
    `alexandroffTopology`, `alexandroffTopology_fin2_eq`, `AlexandroffSpace`,
    `upperSetOrderIsoAlexandroffOpens`, `kripkeToAlexandroffTopo`, `alexandroffTopoToKripke`.

## Formalization Notes

- `erratum_wes4c_counterexample` supplements `HollidayCounterexample.lean` with a formal
  counterexample for the typo `$g(\neg\varphi) = \neg\neg\neg g(\psi)$` in Wes4(c)
  (line 506 of `Carnap_s_problem_for_IL.tex`).
-/

public section

namespace Papers.arxiv_2207_14705

/-! ### Topological Carnap Categoricity and Soundness -/

section TopologicalCategoricity

/-- Carnap categoricity for topological semantics over any propositional variable type `P`
containing at least three distinct variables: any `TopoInterpretation X` consistent with
`IntProvable` coincides with `standardTopoInterpretation X`. -/
theorem carnapCategorical_topological_of_three_vars {P X : Type*} [TopologicalSpace X]
    (hpqr : ∃ p q r : P, p ≠ q ∧ p ≠ r ∧ q ≠ r)
    (I : TopoInterpretation X) (hI : I.ConsistentWith (IntProvable (P := P))) :
    I = standardTopoInterpretation X :=
  I.eq_standard_of_toNuclear_eq
    (carnapCategorical_nuclear_of_three_vars hpqr (dragalinTopoNucleus X)
      I.toNuclear (I.consistentWith_toNuclear hI))

/-- Carnap categoricity for topological semantics over `ℕ`: any topological interpretation
`I : TopoInterpretation X` consistent with `IntProvable (P := ℕ)` equals
`standardTopoInterpretation X`. -/
theorem carnapCategorical_topological {X : Type*} [TopologicalSpace X]
    (I : TopoInterpretation X) (hI : I.ConsistentWith (IntProvable (P := ℕ))) :
    I = standardTopoInterpretation X :=
  I.eq_standard_of_toNuclear_eq
    (carnapCategorical_nuclear (dragalinTopoNucleus X)
      I.toNuclear (I.consistentWith_toNuclear hI))

/-- Carnap categoricity for topological semantics over any infinite propositional variable type
`[Infinite P]`. -/
theorem carnapCategorical_topological_infinite {P X : Type*} [TopologicalSpace X] [Infinite P]
    (I : TopoInterpretation X) (hI : I.ConsistentWith (IntProvable (P := P))) :
    I = standardTopoInterpretation X :=
  I.eq_standard_of_toNuclear_eq
    (carnapCategorical_nuclear_infinite (dragalinTopoNucleus X)
      I.toNuclear (I.consistentWith_toNuclear hI))

private lemma eval_standardTopo_eq_intFormula_eval {P X : Type*} [TopologicalSpace X]
    (v : TopoValuation P X) (φ : IntFormula P) :
    (standardTopoInterpretation X).eval v φ = φ.eval v := by
  induction φ with
  | var _ => rfl
  | bot => rw [TopoInterpretation.eval_bot, standardTopoInterpretation_bot, IntFormula.eval_bot]
  | and _ _ ih₁ ih₂ =>
    rw [TopoInterpretation.eval_and, standardTopoInterpretation_and, ih₁, ih₂,
      IntFormula.eval_and]
  | or _ _ ih₁ ih₂ =>
    rw [TopoInterpretation.eval_or, standardTopoInterpretation_or, ih₁, ih₂, IntFormula.eval_or]
  | imp _ _ ih₁ ih₂ =>
    rw [TopoInterpretation.eval_imp, standardTopoInterpretation_imp, ih₁, ih₂,
      IntFormula.eval_imp]

/-- Soundness of standard Stone–Tarski topological semantics: for every topological space `X`,
`standardTopoInterpretation X` is consistent with `IntProvable`. -/
theorem standardTopoInterpretation_consistentWith_intProvable
    (P X : Type*) [TopologicalSpace X] :
    (standardTopoInterpretation X).ConsistentWith (IntProvable (P := P)) := by
  rw [TopoInterpretation.consistentWith_def]
  intro Γ φ hprov v
  let E : IntFormula P → TopologicalSpace.Opens X := (standardTopoInterpretation X).eval v
  have hax : ∀ {α : IntFormula P}, IntProvable (∅ : Set (IntFormula P)) α →
      (⋂ ψ ∈ Γ, (E ψ : Set X)) ⊆ (E α : Set X) := by
    intro α h0 x _
    have htop : E α = ⊤ := by
      dsimp only [E]
      rw [eval_standardTopo_eq_intFormula_eval]
      exact h0.eval_eq_top (IntFormula.modelsTheory_empty v)
    rw [htop]
    trivial
  induction hprov with
  | hyp hmem => exact Set.biInter_subset_of_mem hmem
  | @mp χ ψ _ _ ih₁ ih₂ =>
    intro x hx
    have h1 : x ∈ ((E χ ⇨ E ψ : TopologicalSpace.Opens X) : Set X) := by
      change x ∈ (((standardTopoInterpretation X).imp (E χ) (E ψ) :
        TopologicalSpace.Opens X) : Set X)
      exact ih₁ hx
    have h2 : x ∈ (E χ : Set X) := ih₂ hx
    exact (himp_inf_le : (E χ ⇨ E ψ) ⊓ E χ ≤ E ψ) ⟨h1, h2⟩
  | axI1 a b => exact hax (IntProvable.axI1 a b)
  | axI2 a b c => exact hax (IntProvable.axI2 a b c)
  | axC1 a b => exact hax (IntProvable.axC1 a b)
  | axC2 a b => exact hax (IntProvable.axC2 a b)
  | axC3 a b => exact hax (IntProvable.axC3 a b)
  | axD1 a b => exact hax (IntProvable.axD1 a b)
  | axD2 a b => exact hax (IntProvable.axD2 a b)
  | axD3 a b c => exact hax (IntProvable.axD3 a b c)
  | axEFQ a => exact hax (IntProvable.axEFQ a)

end TopologicalCategoricity

/-! ### Bridge to Negative-Signature Topological Semantics and Errata Counterexample -/

section NegativeSignatureBridge

/-- Restrict a `{⊥, ∧, ∨, →}` topological interpretation `I : TopoInterpretation X` to a
`{¬, ∧, ∨, →}` interpretation `NegTopoInterpretation X` by defining `neg U := I.imp U I.bot`. -/
@[expose] def TopoInterpretation.toNegTopo {X : Type*} [TopologicalSpace X]
    (I : TopoInterpretation X) : NegTopoInterpretation X where
  neg U := I.imp U I.bot
  and := I.and
  or := I.or
  imp := I.imp

/-- Negation in `I.toNegTopo` is `I.imp U I.bot`. -/
@[simp, grind =]
lemma TopoInterpretation.toNegTopo_neg {X : Type*} [TopologicalSpace X]
    (I : TopoInterpretation X) (U : TopologicalSpace.Opens X) :
    I.toNegTopo.neg U = I.imp U I.bot := rfl

/-- Conjunction in `I.toNegTopo` is `I.and`. -/
@[simp, grind =]
lemma TopoInterpretation.toNegTopo_and {X : Type*} [TopologicalSpace X]
    (I : TopoInterpretation X) (U V : TopologicalSpace.Opens X) :
    I.toNegTopo.and U V = I.and U V := rfl

/-- Disjunction in `I.toNegTopo` is `I.or`. -/
@[simp, grind =]
lemma TopoInterpretation.toNegTopo_or {X : Type*} [TopologicalSpace X]
    (I : TopoInterpretation X) (U V : TopologicalSpace.Opens X) :
    I.toNegTopo.or U V = I.or U V := rfl

/-- Implication in `I.toNegTopo` is `I.imp`. -/
@[simp, grind =]
lemma TopoInterpretation.toNegTopo_imp {X : Type*} [TopologicalSpace X]
    (I : TopoInterpretation X) (U V : TopologicalSpace.Opens X) :
    I.toNegTopo.imp U V = I.imp U V := rfl

/-- Restricting `standardTopoInterpretation X` to `{¬, ∧, ∨, →}` yields
`standardNegTopoInterpretation X`. -/
@[simp, grind =]
theorem standardTopoInterpretation_toNegTopo (X : Type*) [TopologicalSpace X] :
    (standardTopoInterpretation X).toNegTopo = standardNegTopoInterpretation X := by
  ext U V
  · rw [TopoInterpretation.toNegTopo_neg, standardTopoInterpretation_imp,
      standardTopoInterpretation_bot, standardNegTopoInterpretation_neg, himp_bot]
  · rfl
  · rfl
  · rfl

/-- Evaluation of `φ : NegIntFormula P` in `I.toNegTopo` agrees with evaluation of
`φ.toIntFormula` in `I`. -/
theorem TopoInterpretation.eval_toNegTopo {P X : Type*} [TopologicalSpace X]
    (I : TopoInterpretation X) (v : TopoValuation P X) (φ : NegIntFormula P) :
    I.toNegTopo.eval v φ = I.eval v φ.toIntFormula := by
  induction φ with
  | var _ => rfl
  | neg φ ih =>
    rw [NegTopoInterpretation.eval_neg, toNegTopo_neg, ih, NegIntFormula.toIntFormula_neg,
      IntFormula.neg_def, eval_imp, eval_bot]
  | and _ _ ih₁ ih₂ =>
    rw [NegTopoInterpretation.eval_and, toNegTopo_and, ih₁, ih₂, NegIntFormula.toIntFormula_and,
      eval_and]
  | or _ _ ih₁ ih₂ =>
    rw [NegTopoInterpretation.eval_or, toNegTopo_or, ih₁, ih₂, NegIntFormula.toIntFormula_or,
      eval_or]
  | imp _ _ ih₁ ih₂ =>
    rw [NegTopoInterpretation.eval_imp, toNegTopo_imp, ih₁, ih₂, NegIntFormula.toIntFormula_imp,
      eval_imp]

/-- If `I : TopoInterpretation X` is consistent with `entails`, then `I.toNegTopo` is also
consistent with `entails`. -/
theorem TopoInterpretation.consistentWith_toNegTopo {P X : Type*} [TopologicalSpace X]
    {I : TopoInterpretation X} {entails : Set (IntFormula P) → IntFormula P → Prop}
    (hI : I.ConsistentWith entails) :
    I.toNegTopo.ConsistentWith entails := by
  rw [NegTopoInterpretation.consistentWith_def]
  intro Γ φ hprov v x hx
  rw [I.eval_toNegTopo v φ]
  refine hI (NegIntFormula.toIntFormula '' Γ) φ.toIntFormula hprov v ?_
  rw [Set.mem_iInter₂]
  rintro _ ⟨ψ, hψ, rfl⟩
  rw [← I.eval_toNegTopo v ψ]
  exact Set.mem_iInter₂.mp hx ψ hψ

/-- On `ℝ`, Holliday's regular-open interpretation `hollidayTopoInterpretation ℝ` cannot arise as
`I.toNegTopo` for any `I : TopoInterpretation ℝ` consistent with `IntProvable (P := ℕ)`, even
though it validates every intuitionistic theorem. -/
theorem not_exists_topoInterpretation_consistentWith_eq_holliday_real :
    ¬ ∃ I : TopoInterpretation ℝ,
        I.ConsistentWith (IntProvable (P := ℕ)) ∧
          I.toNegTopo = hollidayTopoInterpretation ℝ := by
  rintro ⟨I, hcons, heq⟩
  have hstd : I = standardTopoInterpretation ℝ := carnapCategorical_topological I hcons
  rw [hstd, standardTopoInterpretation_toNegTopo] at heq
  exact hollidayTopoInterpretation_real_ne_standard heq.symm

/-- Literal negative translation clause using a fixed formula `ψ` in place of `φ` for negation
(`g_lit (¬ φ) = ¬¬¬ g ψ`), illustrating why the unbound metavariable in the negation clause breaks
classical adequacy and semantic equivalence. -/
@[expose] def literalWes4cTrans {P : Type*} (ψ : NegIntFormula P) :
    NegIntFormula P → NegIntFormula P
  | .var p => .var p
  | .and φ₁ φ₂ => (literalWes4cTrans ψ φ₁).neg.neg.and (literalWes4cTrans ψ φ₂).neg.neg
  | .neg _ => ψ.hollidayTrans.neg.neg.neg
  | .imp φ₁ φ₂ => ((literalWes4cTrans ψ φ₁).and (literalWes4cTrans ψ φ₂).neg).neg
  | .or φ₁ φ₂ => ((literalWes4cTrans ψ φ₁).neg.and (literalWes4cTrans ψ φ₂).neg).neg

/-- Counterexample showing that replacing `φ` by a distinct formula `ψ` in the negation clause of
Holliday's negative translation breaks classical adequacy: for `φ = ¬(p₀ ∧ ¬p₀)` and
`ψ = p₁`, `φ` is classically valid whereas `(literalWes4cTrans ψ φ).toIntFormula` is not
intuitionistically provable. -/
theorem erratum_wes4c_counterexample :
    let φ : NegIntFormula ℕ := ((NegIntFormula.var 0).and (NegIntFormula.var 0).neg).neg
    let ψ : NegIntFormula ℕ := NegIntFormula.var 1
    φ.ClassicValid ∧ ¬ IntProvable ∅ (literalWes4cTrans ψ φ).toIntFormula := by
  intro φ ψ
  refine ⟨fun B _ v ↦ ?_, fun hprov ↦ ?_⟩
  · simp only [φ, NegIntFormula.toIntFormula_neg, NegIntFormula.toIntFormula_and,
      IntFormula.eval_neg, IntFormula.eval_and, inf_compl_eq_bot, compl_bot]
  · have heval := hprov.eval_eq_top (v := fun _ : ℕ ↦ true) (IntFormula.modelsTheory_empty _)
    have hfalse : IntFormula.eval (fun _ : ℕ ↦ true)
        (literalWes4cTrans ψ φ).toIntFormula = false := by
      decide
    exact Bool.false_ne_true (hfalse.symm.trans heval)

end NegativeSignatureBridge

/-! ### Alexandroff Upper-Set Topology and Equivalence with Kripke Semantics -/

section AlexandroffBridge

/-- The Alexandroff upper-set topology on a poset `(X, ≤)`, whose open sets are the upward
closed subsets `{s : Set X | IsUpperSet s}`. -/
@[expose, instance_reducible]
def alexandroffTopology (X : Type*) [PartialOrder X] : TopologicalSpace X where
  IsOpen s := IsUpperSet s
  isOpen_univ := isUpperSet_univ
  isOpen_inter _ _ hs ht := hs.inter ht
  isOpen_sUnion _ hS := isUpperSet_sUnion hS

/-- Open sets in `alexandroffTopology X` are upward closed sets (`IsUpperSet`). -/
@[simp, grind =]
lemma isOpen_alexandroffTopology_iff {X : Type*} [PartialOrder X] (s : Set X) :
    @IsOpen X (alexandroffTopology X) s ↔ IsUpperSet s := Iff.rfl

/-- On `Fin 2`, `alexandroffTopology (Fin 2)` agrees definitionally with `alexandroffFin2`. -/
theorem alexandroffTopology_fin2_eq :
    alexandroffTopology (Fin 2) = alexandroffFin2 := rfl

/-- Wrapper equipping a poset `X` with both its partial order and the Alexandroff upper-set
topology as canonical typeclass instances. -/
@[ext]
structure AlexandroffSpace (X : Type*) where
  /-- Underlying element of the poset `X`. -/
  val : X

/-- Partial order on `AlexandroffSpace X` inherited from `X`. -/
@[instance_reducible]
instance AlexandroffSpace.instPartialOrder (X : Type*) [PartialOrder X] :
    PartialOrder (AlexandroffSpace X) where
  le x y := x.val ≤ y.val
  le_refl _ := le_rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h₁ h₂ := AlexandroffSpace.ext (le_antisymm h₁ h₂)

/-- Alexandroff upper-set topology on `AlexandroffSpace X`. -/
@[instance_reducible]
instance AlexandroffSpace.instTopologicalSpace (X : Type*) [PartialOrder X] :
    TopologicalSpace (AlexandroffSpace X) where
  IsOpen s := IsUpperSet s
  isOpen_univ := isUpperSet_univ
  isOpen_inter _ _ hs ht := hs.inter ht
  isOpen_sUnion _ hS := isUpperSet_sUnion hS

/-- Order isomorphism between `OrderDual (UpperSet (AlexandroffSpace X))` and
`TopologicalSpace.Opens (AlexandroffSpace X)`. -/
@[expose] def upperSetOrderIsoAlexandroffOpens (X : Type*) [PartialOrder X] :
    OrderDual (UpperSet (AlexandroffSpace X)) ≃o
      TopologicalSpace.Opens (AlexandroffSpace X) where
  toFun U := ⟨(OrderDual.ofDual U : UpperSet (AlexandroffSpace X)), (OrderDual.ofDual U).upper'⟩
  invFun O := OrderDual.toDual ⟨O, O.isOpen⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Underlying set of `upperSetOrderIsoAlexandroffOpens X U`. -/
@[simp, grind =]
lemma coe_upperSetOrderIsoAlexandroffOpens {X : Type*} [PartialOrder X]
    (U : OrderDual (UpperSet (AlexandroffSpace X))) :
    ((upperSetOrderIsoAlexandroffOpens X U :
      TopologicalSpace.Opens (AlexandroffSpace X)) : Set (AlexandroffSpace X)) =
      ((OrderDual.ofDual U : UpperSet (AlexandroffSpace X)) : Set (AlexandroffSpace X)) :=
  rfl

/-- Map a `kripkeNucleus (AlexandroffSpace X)`-sublocale element to an open set in
`TopologicalSpace.Opens (AlexandroffSpace X)`. -/
@[expose] def sublocaleKripkeToAlexandroff {X : Type*} [PartialOrder X]
    (A : (kripkeNucleus (AlexandroffSpace X)).toSublocale) :
    TopologicalSpace.Opens (AlexandroffSpace X) :=
  upperSetOrderIsoAlexandroffOpens X A.val

/-- Underlying set of `sublocaleKripkeToAlexandroff A`. -/
@[simp, grind =]
lemma coe_sublocaleKripkeToAlexandroff {X : Type*} [PartialOrder X]
    (A : (kripkeNucleus (AlexandroffSpace X)).toSublocale) :
    ((sublocaleKripkeToAlexandroff A :
      TopologicalSpace.Opens (AlexandroffSpace X)) : Set (AlexandroffSpace X)) =
      ((OrderDual.ofDual A.val : UpperSet (AlexandroffSpace X)) : Set (AlexandroffSpace X)) :=
  rfl

/-- Map an open set in `TopologicalSpace.Opens (AlexandroffSpace X)` to an element of
`(kripkeNucleus (AlexandroffSpace X)).toSublocale`. -/
@[expose] def alexandroffToSublocaleKripke {X : Type*} [PartialOrder X]
    (O : TopologicalSpace.Opens (AlexandroffSpace X)) :
    (kripkeNucleus (AlexandroffSpace X)).toSublocale :=
  fixedUpperSet (kripkeNucleus (AlexandroffSpace X))
    (OrderDual.ofDual ((upperSetOrderIsoAlexandroffOpens X).symm O))

/-- Underlying set of `alexandroffToSublocaleKripke O`. -/
@[simp, grind =]
lemma coe_alexandroffToSublocaleKripke {X : Type*} [PartialOrder X]
    (O : TopologicalSpace.Opens (AlexandroffSpace X)) :
    ((OrderDual.ofDual (alexandroffToSublocaleKripke O).val :
      UpperSet (AlexandroffSpace X)) : Set (AlexandroffSpace X)) =
      (O : Set (AlexandroffSpace X)) := by
  rw [alexandroffToSublocaleKripke, coe_fixedUpperSet, kripkeNucleus_apply,
    OrderDual.ofDual_toDual]
  rfl

/-- Round-trip cancellation `sublocaleKripkeToAlexandroff (alexandroffToSublocaleKripke O) = O`. -/
@[simp, grind =]
lemma sublocaleKripkeToAlexandroff_symm {X : Type*} [PartialOrder X]
    (O : TopologicalSpace.Opens (AlexandroffSpace X)) :
    sublocaleKripkeToAlexandroff (alexandroffToSublocaleKripke O) = O := by
  apply TopologicalSpace.Opens.ext
  rw [coe_sublocaleKripkeToAlexandroff, coe_alexandroffToSublocaleKripke]

/-- Round-trip cancellation `alexandroffToSublocaleKripke (sublocaleKripkeToAlexandroff A) = A`. -/
@[simp, grind =]
lemma alexandroffToSublocaleKripke_symm {X : Type*} [PartialOrder X]
    (A : (kripkeNucleus (AlexandroffSpace X)).toSublocale) :
    alexandroffToSublocaleKripke (sublocaleKripkeToAlexandroff A) = A := by
  apply Subtype.ext
  apply OrderDual.ofDual_inj.mp
  apply SetLike.coe_injective
  rw [coe_alexandroffToSublocaleKripke, coe_sublocaleKripkeToAlexandroff]

/-- Convert a `KripkeInterpretation (AlexandroffSpace X)` to a topological interpretation on
`AlexandroffSpace X`. -/
@[expose] def kripkeToAlexandroffTopo {X : Type*} [PartialOrder X]
    (I : KripkeInterpretation (AlexandroffSpace X)) :
    TopoInterpretation (AlexandroffSpace X) where
  bot := sublocaleKripkeToAlexandroff I.bot
  and U V := sublocaleKripkeToAlexandroff
    (I.and (alexandroffToSublocaleKripke U) (alexandroffToSublocaleKripke V))
  or U V := sublocaleKripkeToAlexandroff
    (I.or (alexandroffToSublocaleKripke U) (alexandroffToSublocaleKripke V))
  imp U V := sublocaleKripkeToAlexandroff
    (I.imp (alexandroffToSublocaleKripke U) (alexandroffToSublocaleKripke V))

/-- Convert a topological interpretation on `AlexandroffSpace X` back to a
`KripkeInterpretation (AlexandroffSpace X)`. -/
@[expose] def alexandroffTopoToKripke {X : Type*} [PartialOrder X]
    (I : TopoInterpretation (AlexandroffSpace X)) :
    KripkeInterpretation (AlexandroffSpace X) where
  bot := alexandroffToSublocaleKripke I.bot
  and A B := alexandroffToSublocaleKripke
    (I.and (sublocaleKripkeToAlexandroff A) (sublocaleKripkeToAlexandroff B))
  or A B := alexandroffToSublocaleKripke
    (I.or (sublocaleKripkeToAlexandroff A) (sublocaleKripkeToAlexandroff B))
  imp A B := alexandroffToSublocaleKripke
    (I.imp (sublocaleKripkeToAlexandroff A) (sublocaleKripkeToAlexandroff B))

/-- Round-trip cancellation `alexandroffTopoToKripke (kripkeToAlexandroffTopo I) = I`. -/
@[simp, grind =]
theorem alexandroffTopoToKripke_kripkeToAlexandroffTopo {X : Type*} [PartialOrder X]
    (I : KripkeInterpretation (AlexandroffSpace X)) :
    alexandroffTopoToKripke (kripkeToAlexandroffTopo I) = I := by
  refine NuclearInterpretation.ext ?_ ?_ ?_ ?_
  · exact alexandroffToSublocaleKripke_symm I.bot
  · funext A B
    dsimp [alexandroffTopoToKripke, kripkeToAlexandroffTopo]
    rw [alexandroffToSublocaleKripke_symm, alexandroffToSublocaleKripke_symm,
      alexandroffToSublocaleKripke_symm]
  · funext A B
    dsimp [alexandroffTopoToKripke, kripkeToAlexandroffTopo]
    rw [alexandroffToSublocaleKripke_symm, alexandroffToSublocaleKripke_symm,
      alexandroffToSublocaleKripke_symm]
  · funext A B
    dsimp [alexandroffTopoToKripke, kripkeToAlexandroffTopo]
    rw [alexandroffToSublocaleKripke_symm, alexandroffToSublocaleKripke_symm,
      alexandroffToSublocaleKripke_symm]

/-- Round-trip cancellation `kripkeToAlexandroffTopo (alexandroffTopoToKripke I) = I`. -/
@[simp, grind =]
theorem kripkeToAlexandroffTopo_alexandroffTopoToKripke {X : Type*} [PartialOrder X]
    (I : TopoInterpretation (AlexandroffSpace X)) :
    kripkeToAlexandroffTopo (alexandroffTopoToKripke I) = I := by
  refine TopoInterpretation.ext ?_ ?_ ?_ ?_
  · exact sublocaleKripkeToAlexandroff_symm I.bot
  · funext U V
    dsimp [kripkeToAlexandroffTopo, alexandroffTopoToKripke]
    rw [sublocaleKripkeToAlexandroff_symm, sublocaleKripkeToAlexandroff_symm,
      sublocaleKripkeToAlexandroff_symm]
  · funext U V
    dsimp [kripkeToAlexandroffTopo, alexandroffTopoToKripke]
    rw [sublocaleKripkeToAlexandroff_symm, sublocaleKripkeToAlexandroff_symm,
      sublocaleKripkeToAlexandroff_symm]
  · funext U V
    dsimp [kripkeToAlexandroffTopo, alexandroffTopoToKripke]
    rw [sublocaleKripkeToAlexandroff_symm, sublocaleKripkeToAlexandroff_symm,
      sublocaleKripkeToAlexandroff_symm]

private lemma kripkeToAlexandroffTopo_eval_aux {P X : Type*} [PartialOrder X]
    (I : KripkeInterpretation (AlexandroffSpace X))
    (v : TopoValuation P (AlexandroffSpace X)) (φ : IntFormula P) :
    (kripkeToAlexandroffTopo I).eval v φ =
      sublocaleKripkeToAlexandroff (I.eval
        (fun p ↦ OrderDual.ofDual ((upperSetOrderIsoAlexandroffOpens X).symm (v p))) φ) := by
  induction φ with
  | var p =>
    rw [TopoInterpretation.eval_var, NuclearInterpretation.eval_var]
    apply TopologicalSpace.Opens.ext
    rw [coe_sublocaleKripkeToAlexandroff, coe_fixedUpperSet, kripkeNucleus_apply,
      OrderDual.ofDual_toDual]
    rfl
  | bot => rfl
  | and χ₁ χ₂ ih₁ ih₂ =>
    rw [TopoInterpretation.eval_and, NuclearInterpretation.eval_and, ih₁, ih₂]
    dsimp [kripkeToAlexandroffTopo]
    rw [alexandroffToSublocaleKripke_symm, alexandroffToSublocaleKripke_symm]
  | or χ₁ χ₂ ih₁ ih₂ =>
    rw [TopoInterpretation.eval_or, NuclearInterpretation.eval_or, ih₁, ih₂]
    dsimp [kripkeToAlexandroffTopo]
    rw [alexandroffToSublocaleKripke_symm, alexandroffToSublocaleKripke_symm]
  | imp χ₁ χ₂ ih₁ ih₂ =>
    rw [TopoInterpretation.eval_imp, NuclearInterpretation.eval_imp, ih₁, ih₂]
    dsimp [kripkeToAlexandroffTopo]
    rw [alexandroffToSublocaleKripke_symm, alexandroffToSublocaleKripke_symm]

/-- Evaluation under `kripkeToAlexandroffTopo I` agrees pointwise with Kripke evaluation
under `I`. -/
theorem kripkeToAlexandroffTopo_eval {P X : Type*} [PartialOrder X]
    (I : KripkeInterpretation (AlexandroffSpace X))
    (v : TopoValuation P (AlexandroffSpace X)) (φ : IntFormula P) :
    ((kripkeToAlexandroffTopo I).eval v φ : Set (AlexandroffSpace X)) =
      ((OrderDual.ofDual (I.eval (fun p ↦
        OrderDual.ofDual ((upperSetOrderIsoAlexandroffOpens X).symm (v p))) φ).val :
          UpperSet (AlexandroffSpace X)) : Set (AlexandroffSpace X)) := by
  rw [kripkeToAlexandroffTopo_eval_aux, coe_sublocaleKripkeToAlexandroff]

/-- `kripkeToAlexandroffTopo` preserves consistency with any consequence relation `entails`. -/
theorem kripkeToAlexandroffTopo_consistentWith {P X : Type*} [PartialOrder X]
    {I : KripkeInterpretation (AlexandroffSpace X)}
    {entails : Set (IntFormula P) → IntFormula P → Prop}
    (hI : I.ConsistentWith entails) :
    (kripkeToAlexandroffTopo I).ConsistentWith entails := by
  rw [TopoInterpretation.consistentWith_def]
  intro Γ φ hprov v
  let vK : Valuation P (AlexandroffSpace X) :=
    fun p ↦ OrderDual.ofDual ((upperSetOrderIsoAlexandroffOpens X).symm (v p))
  have hstd := (NuclearInterpretation.consistentWith_iff I entails).mp hI Γ φ hprov vK
  simpa [kripkeToAlexandroffTopo_eval I v] using hstd

/-- `kripkeToAlexandroffTopo` sends `standardKripkeInterpretation (AlexandroffSpace X)` to
`standardTopoInterpretation (AlexandroffSpace X)`. -/
theorem kripkeToAlexandroffTopo_standard {X : Type*} [PartialOrder X] :
    kripkeToAlexandroffTopo (standardKripkeInterpretation (AlexandroffSpace X)) =
      standardTopoInterpretation (AlexandroffSpace X) :=
  carnapCategorical_topological _
    (kripkeToAlexandroffTopo_consistentWith
      (standardKripkeInterpretation_consistentWith_intProvable ℕ (AlexandroffSpace X)))

end AlexandroffBridge

/-! ### Concrete Intended-Domain Non-Vacuity Instantiations -/

section ConcreteTopologicalInstantiations

/-- Non-vacuous topological categoricity on `ℝ` with the Euclidean topology:
`standardTopoInterpretation ℝ` is the unique `TopoInterpretation ℝ` consistent with
`IntProvable (P := ℕ)`. -/
theorem real_topological_categorical (I : TopoInterpretation ℝ)
    (hI : I.ConsistentWith (IntProvable (P := ℕ))) :
    I = standardTopoInterpretation ℝ :=
  carnapCategorical_topological I hI

/-- Inhabitation check for `real_topological_categorical`: `standardTopoInterpretation ℝ`
satisfies the consistency hypothesis. -/
theorem real_standardTopo_consistent :
    (standardTopoInterpretation ℝ).ConsistentWith (IntProvable (P := ℕ)) :=
  standardTopoInterpretation_consistentWith_intProvable ℕ ℝ

/-- Non-vacuous topological categoricity on `AlexandroffSpace Order.ForkPoset`:
a non-discrete, non-linear Alexandroff poset topology. -/
theorem alexandroffForkPoset_topological_categorical
    (I : TopoInterpretation (AlexandroffSpace Order.ForkPoset))
    (hI : I.ConsistentWith (IntProvable (P := ℕ))) :
    I = standardTopoInterpretation (AlexandroffSpace Order.ForkPoset) :=
  carnapCategorical_topological I hI

/-- Inhabitation check for `alexandroffForkPoset_topological_categorical`. -/
theorem alexandroffForkPoset_standardTopo_consistent :
    (standardTopoInterpretation (AlexandroffSpace Order.ForkPoset)).ConsistentWith
      (IntProvable (P := ℕ)) :=
  standardTopoInterpretation_consistentWith_intProvable ℕ (AlexandroffSpace Order.ForkPoset)

end ConcreteTopologicalInstantiations

end Papers.arxiv_2207_14705
