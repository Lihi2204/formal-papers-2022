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

/-!
# Carnap Categoricity for Nuclear, Kripke, Beth, Dragalin, and Classical Semantics

Formalization of Section 2.3 (Theorem 2.9, Corollary 2.10, and Remark 2.11) of
Haotian Tong and Dag Westerståhl, *"Carnap's problem for intuitionistic propositional logic"*
(`arXiv:2207.14705`), under standard Lean axioms.

## Main declarations

- `carnapCategorical_nuclear_of_three_vars`, `carnapCategorical_nuclear`,
  `carnapCategorical_nuclear_infinite`:
  Carnap categoricity for arbitrary nuclear interpretations `I : NuclearInterpretation j`
  consistent with `IntProvable` whenever the propositional variable type has at least three
  distinct atoms (in particular over `ℕ` and any `[Infinite P]`), via subclaims (a)–(f) fixing
  `∧`, `⊥`, upper implication inclusion, global implication, `∨`, and `→`.
- `not_carnapCategorical_empty_vars`:
  variable-count sharpness witness showing that over `Empty` there exists a non-standard Kripke
  interpretation on `Bool` consistent with `IntProvable`.
- `carnapCategorical_kripke`, `carnapCategorical_kripke_infinite`, `carnapCategorical_beth`,
  `carnapCategorical_beth_infinite`, `carnapCategorical_dragalin`,
  `carnapCategorical_dragalin_infinite`:
  Carnap categoricity corollaries for Kripke, Beth, and Dragalin semantics.
- `DiscretePoset`, `ClassicalWorldInterpretation`, `standardClassicalWorldInterpretation`,
  `carnapCategorical_classicalWorld`, `carnapCategorical_classicalWorld_infinite`:
  classical possible-worlds interpretations on `Set W` and Carnap categoricity with respect to
  `ClassicIntProvable` via discrete Kripke frames.
- `BoolInterpretation`, `standardBoolInterpretation`, `carnapCategorical_bool`,
  `carnapCategorical_bool_infinite`:
  classical two-valued truth-table interpretations on `Bool` and Carnap categoricity with respect
  to `ClassicIntProvable`.
- `forkPoset_kripke_categorical`, `forkPoset_beth_categorical`,
  `forkPoset_bethDragalin_categorical`, `finThree_classicalWorld_categorical`, `bool_categorical`:
  concrete non-vacuous instantiations on `Order.ForkPoset`, `Fin 3`, and `Bool`.

## Source correspondence

- `Carnap_s_problem_for_IL.tex`:
  - Section 2.3: subclaims (a)–(f), `carnapCategorical_nuclear_of_three_vars`,
    `carnapCategorical_nuclear`, `carnapCategorical_nuclear_infinite`.
  - Section 2.3 (Corollary 2.10): `carnapCategorical_kripke`, `carnapCategorical_beth`,
    `carnapCategorical_dragalin`.
  - Section 2.3: `DiscretePoset`, `ClassicalWorldInterpretation`,
    `standardClassicalWorldInterpretation`, `carnapCategorical_classicalWorld`,
    `BoolInterpretation`, `standardBoolInterpretation`, `carnapCategorical_bool`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_14705

/-! ### Theorem 2.9: Carnap Categoricity for Nuclear Interpretations -/

section NuclearCategoricity

private lemma eq_of_carrier_eq {X : Type*} [PartialOrder X]
    {j : Nucleus (OrderDual (UpperSet X))} {A B : j.toSublocale}
    (h : ((OrderDual.ofDual A.val : UpperSet X) : Set X) =
      ((OrderDual.ofDual B.val : UpperSet X) : Set X)) : A = B :=
  Subtype.ext (OrderDual.ofDual_inj.mp (SetLike.coe_injective h))

private lemma le_of_carrier_subset {X : Type*} [PartialOrder X]
    {j : Nucleus (OrderDual (UpperSet X))} {A B : j.toSublocale}
    (h : ((OrderDual.ofDual A.val : UpperSet X) : Set X) ⊆
      ((OrderDual.ofDual B.val : UpperSet X) : Set X)) : A ≤ B :=
  h

private lemma carrier_subset_of_le {X : Type*} [PartialOrder X]
    {j : Nucleus (OrderDual (UpperSet X))} {A B : j.toSublocale} (h : A ≤ B) :
    ((OrderDual.ofDual A.val : UpperSet X) : Set X) ⊆
      ((OrderDual.ofDual B.val : UpperSet X) : Set X) :=
  h

private lemma carrier_top_eq_univ {X : Type*} [PartialOrder X]
    (j : Nucleus (OrderDual (UpperSet X))) :
    ((OrderDual.ofDual (⊤ : j.toSublocale).val : UpperSet X) : Set X) = Set.univ := by
  change ((OrderDual.ofDual (⊤ : OrderDual (UpperSet X)) : UpperSet X) : Set X) = Set.univ
  rw [OrderDual.ofDual_top, UpperSet.coe_bot]

private lemma sublocale_eq_top_of_univ_subset {X : Type*} [PartialOrder X]
    {j : Nucleus (OrderDual (UpperSet X))} {A : j.toSublocale}
    (h : Set.univ ⊆ ((OrderDual.ofDual A.val : UpperSet X) : Set X)) : A = ⊤ :=
  eq_of_carrier_eq (Set.eq_univ_of_univ_subset h |>.trans (carrier_top_eq_univ j).symm)

private lemma ite_self_eq {α : Type*} (a b : α) {P : Prop} [Decidable P] (h : P) :
    (if P then a else b) = a := by
  split_ifs
  rfl

private lemma ite_not_eq {α : Type*} (a b : α) {P : Prop} [Decidable P] (h : ¬ P) :
    (if P then a else b) = b := by
  split_ifs
  rfl

private lemma intProvable_and_elim_left_ctx {P : Type*} (p q : P) :
    IntProvable (insert ((IntFormula.var p).and (.var q)) ∅) (IntFormula.var p) :=
  IntProvable.insert_iff.mpr (IntProvable.axC1 (.var p) (.var q))

private lemma intProvable_and_elim_right_ctx {P : Type*} (p q : P) :
    IntProvable (insert ((IntFormula.var p).and (.var q)) ∅) (IntFormula.var q) :=
  IntProvable.insert_iff.mpr (IntProvable.axC2 (.var p) (.var q))

private lemma intProvable_and_intro_ctx {P : Type*} (p q : P) :
    IntProvable ({IntFormula.var p, IntFormula.var q} : Set (IntFormula P))
      ((IntFormula.var p).and (.var q)) :=
  IntProvable.and_intro (.hyp (Set.mem_insert _ _))
    (.hyp (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

private lemma intProvable_efq_ctx {P : Type*} (p : P) :
    IntProvable (insert (IntFormula.bot : IntFormula P) ∅) (IntFormula.var p) :=
  IntProvable.insert_iff.mpr (IntProvable.axEFQ (.var p))

private lemma intProvable_mp_ctx {P : Type*} (p q : P) :
    IntProvable ({IntFormula.var p, (IntFormula.var p).imp (.var q)} : Set (IntFormula P))
      (IntFormula.var q) :=
  IntProvable.mp (.hyp (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    (.hyp (Set.mem_insert _ _))

private lemma intProvable_and_proj_right {P : Type*} (p q : P) :
    IntProvable (∅ : Set (IntFormula P)) (((IntFormula.var p).and (.var q)).imp (.var q)) :=
  IntProvable.axC2 (.var p) (.var q)

private lemma intProvable_or_intro_left_ctx {P : Type*} (p q : P) :
    IntProvable (insert (IntFormula.var p) ∅) ((IntFormula.var p).or (.var q)) :=
  IntProvable.insert_iff.mpr (IntProvable.axD1 (.var p) (.var q))

private lemma intProvable_or_intro_right_ctx {P : Type*} (p q : P) :
    IntProvable (insert (IntFormula.var q) ∅) ((IntFormula.var p).or (.var q)) :=
  IntProvable.insert_iff.mpr (IntProvable.axD2 (.var p) (.var q))

private lemma intProvable_or_elim_ctx {P : Type*} (p q r : P) :
    IntProvable ({(IntFormula.var p).imp (.var r), (IntFormula.var q).imp (.var r),
      (IntFormula.var p).or (.var q)} : Set (IntFormula P)) (IntFormula.var r) :=
  IntProvable.or_elim (.hyp (Set.mem_insert _ _))
    (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))

private lemma intProvable_curry_mp_ctx {P : Type*} (p q r : P) :
    IntProvable ({IntFormula.var p, ((IntFormula.var p).and (.var q)).imp (.var r)} :
      Set (IntFormula P)) ((IntFormula.var q).imp (.var r)) := by
  rw [← IntProvable.insert_iff]
  have hp : IntProvable
      (insert (IntFormula.var q)
        {IntFormula.var p, ((IntFormula.var p).and (.var q)).imp (.var r)})
      (IntFormula.var p) :=
    .hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hq : IntProvable
      (insert (IntFormula.var q)
        {IntFormula.var p, ((IntFormula.var p).and (.var q)).imp (.var r)})
      (IntFormula.var q) :=
    .hyp (Set.mem_insert _ _)
  have hpqr : IntProvable
      (insert (IntFormula.var q)
        {IntFormula.var p, ((IntFormula.var p).and (.var q)).imp (.var r)})
      (((IntFormula.var p).and (.var q)).imp (.var r)) :=
    .hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  exact .mp hpqr (.and_intro hp hq)

/-- Subclaim (a): in any nuclear interpretation consistent with intuitionistic provability over a
language with two distinct variables, conjunction coincides with the standard meet on fixed
upper sets. -/
private theorem nuclear_and_eq_standard {P X : Type*} [PartialOrder X]
    {j : Nucleus (OrderDual (UpperSet X))} (I : NuclearInterpretation j)
    (hI : I.ConsistentWith (IntProvable (P := P))) {p q : P} (hpq : p ≠ q)
    (A B : j.toSublocale) :
    I.and A B = (standardNuclearInterpretation j).and A B := by
  classical
  let v : Valuation P X := fun x ↦ if x = p then OrderDual.ofDual A.val else OrderDual.ofDual B.val
  have hvp : I.eval v (.var p) = A := by
    rw [NuclearInterpretation.eval_var]
    change fixedUpperSet j (if p = p then OrderDual.ofDual A.val else OrderDual.ofDual B.val) = A
    rw [ite_self_eq _ _ rfl, fixedUpperSet_coe]
  have hvq : I.eval v (.var q) = B := by
    rw [NuclearInterpretation.eval_var]
    change fixedUpperSet j (if q = p then OrderDual.ofDual A.val else OrderDual.ofDual B.val) = B
    rw [ite_not_eq _ _ hpq.symm, fixedUpperSet_coe]
  have hcons := (NuclearInterpretation.consistentWith_iff I IntProvable).mp hI
  have hsub1 : ((OrderDual.ofDual (I.and A B).val : UpperSet X) : Set X) ⊆
      ((OrderDual.ofDual A.val : UpperSet X) : Set X) := by
    intro x hx
    have hx' := hcons _ _ (intProvable_and_elim_left_ctx p q) v
      (Set.mem_iInter₂.mpr fun ψ hψ ↦ by
        rcases hψ with rfl | hfalse
        · rw [NuclearInterpretation.eval_and, hvp, hvq]; exact hx
        · exact False.elim hfalse)
    rwa [hvp] at hx'
  have hsub2 : ((OrderDual.ofDual (I.and A B).val : UpperSet X) : Set X) ⊆
      ((OrderDual.ofDual B.val : UpperSet X) : Set X) := by
    intro x hx
    have hx' := hcons _ _ (intProvable_and_elim_right_ctx p q) v
      (Set.mem_iInter₂.mpr fun ψ hψ ↦ by
        rcases hψ with rfl | hfalse
        · rw [NuclearInterpretation.eval_and, hvp, hvq]; exact hx
        · exact False.elim hfalse)
    rwa [hvq] at hx'
  have hsub3 : ((OrderDual.ofDual A.val : UpperSet X) : Set X) ∩
      ((OrderDual.ofDual B.val : UpperSet X) : Set X) ⊆
      ((OrderDual.ofDual (I.and A B).val : UpperSet X) : Set X) := by
    intro x ⟨hxA, hxB⟩
    have hx' := hcons _ _ (intProvable_and_intro_ctx p q) v
      (Set.mem_iInter₂.mpr fun ψ hψ ↦ by
        rcases hψ with rfl | rfl
        · rw [hvp]; exact hxA
        · rw [hvq]; exact hxB)
    rwa [NuclearInterpretation.eval_and, hvp, hvq] at hx'
  refine eq_of_carrier_eq ?_
  rw [coe_standardNuclear_and]
  exact Set.Subset.antisymm (Set.subset_inter hsub1 hsub2) hsub3

/-- Subclaim (b): in any nuclear interpretation consistent with intuitionistic provability over a
nonempty variable type, falsum coincides with the standard bottom element `j ⊥`. -/
private theorem nuclear_bot_eq_standard {P X : Type*} [PartialOrder X]
    {j : Nucleus (OrderDual (UpperSet X))} (I : NuclearInterpretation j)
    (hI : I.ConsistentWith (IntProvable (P := P))) (p : P) :
    I.bot = (standardNuclearInterpretation j).bot := by
  let v : Valuation P X := fun _ ↦ ⊤
  have hcons := (NuclearInterpretation.consistentWith_iff I IntProvable).mp hI
  have h1 : ((OrderDual.ofDual I.bot.val : UpperSet X) : Set X) ⊆
      ((OrderDual.ofDual (fixedUpperSet j (⊤ : UpperSet X)).val : UpperSet X) : Set X) := by
    intro x hx
    have hx' := hcons _ _ (intProvable_efq_ctx p) v
      (Set.mem_iInter₂.mpr fun ψ hψ ↦ by
        rcases hψ with rfl | hfalse
        · exact hx
        · exact False.elim hfalse)
    rwa [NuclearInterpretation.eval_var] at hx'
  have hle : I.bot ≤ (standardNuclearInterpretation j).bot := by
    refine le_of_carrier_subset ?_
    have hbot_eq : ((OrderDual.ofDual (fixedUpperSet j (⊤ : UpperSet X)).val : UpperSet X) :
        Set X) = ((OrderDual.ofDual (standardNuclearInterpretation j).bot.val : UpperSet X) :
        Set X) := by
      rw [coe_fixedUpperSet, coe_standardNuclear_bot]
      rfl
    exact h1.trans_eq hbot_eq
  exact le_antisymm hle bot_le

/-- Subclaim (c): in any nuclear interpretation consistent with intuitionistic provability over a
language with two distinct variables, `I.imp A B` is contained in the standard Heyting implication
`A ⇨ B`. -/
private theorem nuclear_imp_le_standard {P X : Type*} [PartialOrder X]
    {j : Nucleus (OrderDual (UpperSet X))} (I : NuclearInterpretation j)
    (hI : I.ConsistentWith (IntProvable (P := P))) {p q : P} (hpq : p ≠ q)
    (A B : j.toSublocale) :
    I.imp A B ≤ (standardNuclearInterpretation j).imp A B := by
  classical
  let v : Valuation P X := fun x ↦ if x = p then OrderDual.ofDual A.val else OrderDual.ofDual B.val
  have hvp : I.eval v (.var p) = A := by
    rw [NuclearInterpretation.eval_var]
    change fixedUpperSet j (if p = p then OrderDual.ofDual A.val else OrderDual.ofDual B.val) = A
    rw [ite_self_eq _ _ rfl, fixedUpperSet_coe]
  have hvq : I.eval v (.var q) = B := by
    rw [NuclearInterpretation.eval_var]
    change fixedUpperSet j (if q = p then OrderDual.ofDual A.val else OrderDual.ofDual B.val) = B
    rw [ite_not_eq _ _ hpq.symm, fixedUpperSet_coe]
  have hcons := (NuclearInterpretation.consistentWith_iff I IntProvable).mp hI
  have hmp : ((OrderDual.ofDual A.val : UpperSet X) : Set X) ∩
      ((OrderDual.ofDual (I.imp A B).val : UpperSet X) : Set X) ⊆
      ((OrderDual.ofDual B.val : UpperSet X) : Set X) := by
    intro x ⟨hxA, hxImp⟩
    have hx' := hcons _ _ (intProvable_mp_ctx p q) v
      (Set.mem_iInter₂.mpr fun ψ hψ ↦ by
        rcases hψ with rfl | rfl
        · rw [hvp]; exact hxA
        · rw [NuclearInterpretation.eval_imp, hvp, hvq]; exact hxImp)
    rwa [hvq] at hx'
  refine le_of_carrier_subset fun x hx ↦ ?_
  rw [SetLike.mem_coe, mem_standardNuclear_imp_iff]
  intro y hxy hyA
  have hyImp : y ∈ (OrderDual.ofDual (I.imp A B).val : UpperSet X) :=
    (OrderDual.ofDual (I.imp A B).val : UpperSet X).upper hxy hx
  exact hmp ⟨hyA, hyImp⟩

/-- Subclaim (d): `A ≤ B` in `j.toSublocale` holds if and only if `I.imp A B = ⊤`. -/
private theorem nuclear_le_iff_imp_eq_top {P X : Type*} [PartialOrder X]
    {j : Nucleus (OrderDual (UpperSet X))} (I : NuclearInterpretation j)
    (hI : I.ConsistentWith (IntProvable (P := P))) {p q : P} (hpq : p ≠ q)
    (A B : j.toSublocale) :
    A ≤ B ↔ I.imp A B = ⊤ := by
  classical
  refine ⟨fun hle ↦ ?_, fun htop ↦ ?_⟩
  · let v : Valuation P X :=
      fun x ↦ if x = p then OrderDual.ofDual A.val else OrderDual.ofDual B.val
    have hvp : I.eval v (.var p) = A := by
      rw [NuclearInterpretation.eval_var]
      change fixedUpperSet j
        (if p = p then OrderDual.ofDual A.val else OrderDual.ofDual B.val) = A
      rw [ite_self_eq _ _ rfl, fixedUpperSet_coe]
    have hvq : I.eval v (.var q) = B := by
      rw [NuclearInterpretation.eval_var]
      change fixedUpperSet j
        (if q = p then OrderDual.ofDual A.val else OrderDual.ofDual B.val) = B
      rw [ite_not_eq _ _ hpq.symm, fixedUpperSet_coe]
    have hand : I.and A B = A := by
      rw [nuclear_and_eq_standard I hI hpq A B]
      exact inf_eq_left.mpr hle
    have hcons := (NuclearInterpretation.consistentWith_iff I IntProvable).mp hI
    have h := hcons _ _ (intProvable_and_proj_right p q) v
    refine sublocale_eq_top_of_univ_subset fun x _ ↦ ?_
    have hx := h (a := x) (Set.mem_iInter₂.mpr fun _ hmem ↦ False.elim hmem)
    rwa [NuclearInterpretation.eval_imp, NuclearInterpretation.eval_and, hvp, hvq, hand] at hx
  · have hle := nuclear_imp_le_standard I hI hpq A B
    rw [htop] at hle
    refine le_of_carrier_subset fun x hxA ↦ ?_
    have hxStd : x ∈ (OrderDual.ofDual ((standardNuclearInterpretation j).imp A B).val :
        UpperSet X) :=
      carrier_subset_of_le hle (by rw [carrier_top_eq_univ]; trivial)
    exact (mem_standardNuclear_imp_iff j A B x).mp hxStd x le_rfl hxA

/-- Subclaim (e): in any nuclear interpretation consistent with intuitionistic provability over a
language with three distinct variables, disjunction coincides with the standard join `A ⊔ B`. -/
private theorem nuclear_or_eq_standard {P X : Type*} [PartialOrder X]
    {j : Nucleus (OrderDual (UpperSet X))} (I : NuclearInterpretation j)
    (hI : I.ConsistentWith (IntProvable (P := P))) {p q r : P}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (A B : j.toSublocale) :
    I.or A B = (standardNuclearInterpretation j).or A B := by
  classical
  let C : j.toSublocale := (standardNuclearInterpretation j).or A B
  let v : Valuation P X := fun x ↦
    if x = p then OrderDual.ofDual A.val
    else if x = q then OrderDual.ofDual B.val
    else OrderDual.ofDual C.val
  have hvp : I.eval v (.var p) = A := by
    rw [NuclearInterpretation.eval_var]
    change fixedUpperSet j
      (if p = p then OrderDual.ofDual A.val
       else if p = q then OrderDual.ofDual B.val else OrderDual.ofDual C.val) = A
    rw [ite_self_eq _ _ rfl, fixedUpperSet_coe]
  have hvq : I.eval v (.var q) = B := by
    rw [NuclearInterpretation.eval_var]
    change fixedUpperSet j
      (if q = p then OrderDual.ofDual A.val
       else if q = q then OrderDual.ofDual B.val else OrderDual.ofDual C.val) = B
    rw [ite_not_eq _ _ hpq.symm, ite_self_eq _ _ rfl, fixedUpperSet_coe]
  have hvr : I.eval v (.var r) = C := by
    rw [NuclearInterpretation.eval_var]
    change fixedUpperSet j
      (if r = p then OrderDual.ofDual A.val
       else if r = q then OrderDual.ofDual B.val else OrderDual.ofDual C.val) = C
    rw [ite_not_eq _ _ hpr.symm, ite_not_eq _ _ hqr.symm, fixedUpperSet_coe]
  have hcons := (NuclearInterpretation.consistentWith_iff I IntProvable).mp hI
  have hAC : A ≤ I.or A B := by
    refine le_of_carrier_subset fun x hx ↦ ?_
    have hx' := hcons _ _ (intProvable_or_intro_left_ctx p q) v
      (Set.mem_iInter₂.mpr fun ψ hψ ↦ by
        rcases hψ with rfl | hfalse
        · rw [hvp]; exact hx
        · exact False.elim hfalse)
    rwa [NuclearInterpretation.eval_or, hvp, hvq] at hx'
  have hBC : B ≤ I.or A B := by
    refine le_of_carrier_subset fun x hx ↦ ?_
    have hx' := hcons _ _ (intProvable_or_intro_right_ctx p q) v
      (Set.mem_iInter₂.mpr fun ψ hψ ↦ by
        rcases hψ with rfl | hfalse
        · rw [hvq]; exact hx
        · exact False.elim hfalse)
    rwa [NuclearInterpretation.eval_or, hvp, hvq] at hx'
  have hle1 : C ≤ I.or A B := sup_le hAC hBC
  have hIpr : I.imp A C = ⊤ :=
    (nuclear_le_iff_imp_eq_top I hI hpq A C).mp (le_sup_left : A ≤ A ⊔ B)
  have hIqr : I.imp B C = ⊤ :=
    (nuclear_le_iff_imp_eq_top I hI hpq B C).mp (le_sup_right : B ≤ A ⊔ B)
  have hle2 : I.or A B ≤ C := by
    refine le_of_carrier_subset fun x hx ↦ ?_
    have hx' := hcons _ _ (intProvable_or_elim_ctx p q r) v (a := x)
      (Set.mem_iInter₂.mpr fun ψ hψ ↦ ?_)
    · rwa [hvr] at hx'
    · rcases hψ with rfl | rfl | rfl
      · rw [NuclearInterpretation.eval_imp, hvp, hvr, hIpr, carrier_top_eq_univ]
        trivial
      · rw [NuclearInterpretation.eval_imp, hvq, hvr, hIqr, carrier_top_eq_univ]
        trivial
      · rw [NuclearInterpretation.eval_or, hvp, hvq]
        exact hx
  exact le_antisymm hle2 hle1

/-- Subclaim (f): in any nuclear interpretation consistent with intuitionistic provability over a
language with three distinct variables, implication coincides with the standard Heyting implication
`A ⇨ B`. -/
private theorem nuclear_imp_eq_standard {P X : Type*} [PartialOrder X]
    {j : Nucleus (OrderDual (UpperSet X))} (I : NuclearInterpretation j)
    (hI : I.ConsistentWith (IntProvable (P := P))) {p q r : P}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (A B : j.toSublocale) :
    I.imp A B = (standardNuclearInterpretation j).imp A B := by
  classical
  refine le_antisymm (nuclear_imp_le_standard I hI hpq A B) (le_of_carrier_subset fun x hx ↦ ?_)
  let Px : j.toSublocale := fixedUpperSet j (UpperSet.Ici x)
  have hPx_le_imp : Px ≤ (standardNuclearInterpretation j).imp A B := by
    change j.toSublocale.restrict (OrderDual.toDual (UpperSet.Ici x)) ≤ A ⇨ B
    rw [GaloisConnection.le_iff_le j.toSublocale.giRestrict.gc]
    change OrderDual.ofDual (A ⇨ B).val ≤ UpperSet.Ici x
    rw [UpperSet.le_Ici, Sublocale.coe_himp]
    exact hx
  have hPx_inf_le : I.and Px A ≤ B := by
    rw [nuclear_and_eq_standard I hI hpq Px A]
    exact le_himp_iff.mp hPx_le_imp
  have hImp_top : I.imp (I.and Px A) B = ⊤ :=
    (nuclear_le_iff_imp_eq_top I hI hpq (I.and Px A) B).mp hPx_inf_le
  let v : Valuation P X := fun y ↦
    if y = p then UpperSet.Ici x
    else if y = q then OrderDual.ofDual A.val
    else OrderDual.ofDual B.val
  have hvp : I.eval v (.var p) = Px := by
    rw [NuclearInterpretation.eval_var]
    change fixedUpperSet j
      (if p = p then UpperSet.Ici x
       else if p = q then OrderDual.ofDual A.val else OrderDual.ofDual B.val) = Px
    rw [ite_self_eq _ _ rfl]
  have hvq : I.eval v (.var q) = A := by
    rw [NuclearInterpretation.eval_var]
    change fixedUpperSet j
      (if q = p then UpperSet.Ici x
       else if q = q then OrderDual.ofDual A.val else OrderDual.ofDual B.val) = A
    rw [ite_not_eq _ _ hpq.symm, ite_self_eq _ _ rfl, fixedUpperSet_coe]
  have hvr : I.eval v (.var r) = B := by
    rw [NuclearInterpretation.eval_var]
    change fixedUpperSet j
      (if r = p then UpperSet.Ici x
       else if r = q then OrderDual.ofDual A.val else OrderDual.ofDual B.val) = B
    rw [ite_not_eq _ _ hpr.symm, ite_not_eq _ _ hqr.symm, fixedUpperSet_coe]
  have hcons := (NuclearInterpretation.consistentWith_iff I IntProvable).mp hI
  have hsub : ((OrderDual.ofDual Px.val : UpperSet X) : Set X) ⊆
      ((OrderDual.ofDual (I.imp A B).val : UpperSet X) : Set X) := by
    intro y hy
    have hy' := hcons _ _ (intProvable_curry_mp_ctx p q r) v (a := y)
      (Set.mem_iInter₂.mpr fun ψ hψ ↦ ?_)
    · rwa [NuclearInterpretation.eval_imp, hvq, hvr] at hy'
    · rcases hψ with rfl | rfl
      · rw [hvp]
        exact hy
      · rw [NuclearInterpretation.eval_imp, NuclearInterpretation.eval_and, hvp, hvq, hvr,
          hImp_top, carrier_top_eq_univ]
        trivial
  have hxPx : x ∈ ((OrderDual.ofDual Px.val : UpperSet X) : Set X) := by
    change x ∈ (OrderDual.ofDual (fixedUpperSet j (UpperSet.Ici x)).val : UpperSet X)
    rw [← UpperSet.le_Ici]
    change OrderDual.toDual (UpperSet.Ici x) ≤ (fixedUpperSet j (UpperSet.Ici x)).val
    rw [coe_fixedUpperSet]
    exact j.le_apply
  exact hsub hxPx

/-- Carnap categoricity for nuclear interpretations over any propositional variable type `P`
containing at least three distinct variables: any nuclear interpretation `I` consistent with
`IntProvable` equals `standardNuclearInterpretation j`. -/
theorem carnapCategorical_nuclear_of_three_vars {P X : Type*} [PartialOrder X]
    (hpqr : ∃ p q r : P, p ≠ q ∧ p ≠ r ∧ q ≠ r)
    (j : Nucleus (OrderDual (UpperSet X))) (I : NuclearInterpretation j)
    (hI : I.ConsistentWith (IntProvable (P := P))) :
    I = standardNuclearInterpretation j := by
  obtain ⟨p, q, r, hpq, hpr, hqr⟩ := hpqr
  refine NuclearInterpretation.ext ?_ ?_ ?_ ?_
  · exact nuclear_bot_eq_standard I hI p
  · funext A B
    exact nuclear_and_eq_standard I hI hpq A B
  · funext A B
    exact nuclear_or_eq_standard I hI hpq hpr hqr A B
  · funext A B
    exact nuclear_imp_eq_standard I hI hpq hpr hqr A B

/-- Carnap categoricity for nuclear interpretations over the denumerable propositional variable
type `ℕ`: any nuclear interpretation `I : NuclearInterpretation j` consistent with
`IntProvable (P := ℕ)` equals `standardNuclearInterpretation j`. -/
theorem carnapCategorical_nuclear {X : Type*} [PartialOrder X]
    (j : Nucleus (OrderDual (UpperSet X))) (I : NuclearInterpretation j)
    (hI : I.ConsistentWith (IntProvable (P := ℕ))) :
    I = standardNuclearInterpretation j :=
  carnapCategorical_nuclear_of_three_vars
    ⟨0, 1, 2, by decide, by decide, by decide⟩ j I hI

private lemma exists_three_distinct_of_infinite (P : Type*) [Infinite P] :
    ∃ p q r : P, p ≠ q ∧ p ≠ r ∧ q ≠ r := by
  classical
  obtain ⟨p⟩ := Infinite.nonempty P
  obtain ⟨q, hqp⟩ := Infinite.exists_notMem_finset ({p} : Finset P)
  obtain ⟨r, hrpq⟩ := Infinite.exists_notMem_finset ({p, q} : Finset P)
  have hpq : p ≠ q := fun h ↦ hqp (Finset.mem_singleton.mpr h.symm)
  have hpr : p ≠ r := fun h ↦ hrpq (h ▸ Finset.mem_insert_self p {q})
  have hqr : q ≠ r := fun h ↦
    hrpq (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h.symm))
  exact ⟨p, q, r, hpq, hpr, hqr⟩

/-- Carnap categoricity for nuclear interpretations over any infinite propositional variable type
`P` (`[Infinite P]`). -/
theorem carnapCategorical_nuclear_infinite {P X : Type*} [PartialOrder X] [Infinite P]
    (j : Nucleus (OrderDual (UpperSet X))) (I : NuclearInterpretation j)
    (hI : I.ConsistentWith (IntProvable (P := P))) :
    I = standardNuclearInterpretation j :=
  carnapCategorical_nuclear_of_three_vars (exists_three_distinct_of_infinite P) j I hI

/-- Variable-count sharpness witness: over the empty variable type `Empty`, there exists a
non-standard Kripke interpretation on `Bool` (`false < true`) consistent with
`IntProvable (P := Empty)`. -/
theorem not_carnapCategorical_empty_vars :
    ∃ I : KripkeInterpretation Bool,
      I.ConsistentWith (IntProvable (P := Empty)) ∧
        I ≠ standardKripkeInterpretation Bool := by
  classical
  let I : KripkeInterpretation Bool :=
    { bot := ⊥
      and := fun A B ↦ if A = ⊤ ∧ B = ⊤ then ⊤ else ⊥
      or := (standardKripkeInterpretation Bool).or
      imp := (standardKripkeInterpretation Bool).imp }
  have hbot_ne_top : (⊥ : (kripkeNucleus Bool).toSublocale) ≠ ⊤ := by
    intro hbt
    have hmem : true ∈ (OrderDual.ofDual (⊤ : (kripkeNucleus Bool).toSublocale).val :
        UpperSet Bool) := by
      change true ∈ (OrderDual.ofDual (⊤ : OrderDual (UpperSet Bool)) : UpperSet Bool)
      rw [OrderDual.ofDual_top]
      exact UpperSet.mem_bot
    rw [← hbt] at hmem
    change true ∈ (OrderDual.ofDual (standardNuclearInterpretation (kripkeNucleus Bool)).bot.val :
      UpperSet Bool) at hmem
    rw [coe_standardNuclear_bot, kripkeNucleus_apply, OrderDual.ofDual_bot] at hmem
    exact UpperSet.notMem_top hmem
  have heval : ∀ (v : Valuation Empty Bool) (φ : IntFormula Empty),
      I.eval v φ = (standardKripkeInterpretation Bool).eval v φ ∧
        (I.eval v φ = ⊥ ∨ I.eval v φ = ⊤) := by
    intro v φ
    induction φ with
    | var p => exact p.elim
    | bot => exact ⟨rfl, Or.inl rfl⟩
    | and φ ψ ih₁ ih₂ =>
      rcases ih₁ with ⟨heq₁, h1 | h1⟩ <;> rcases ih₂ with ⟨heq₂, h2 | h2⟩
      · have hL : I.eval v (φ.and ψ) = ⊥ := by
          rw [NuclearInterpretation.eval_and, h1, h2]
          exact ite_not_eq _ _ fun ⟨h, _⟩ ↦ hbot_ne_top h
        have hR : (standardKripkeInterpretation Bool).eval v (φ.and ψ) = ⊥ := by
          rw [NuclearInterpretation.eval_and, ← heq₁, ← heq₂, h1, h2]
          exact bot_inf_eq ⊥
        exact ⟨hL.trans hR.symm, Or.inl hL⟩
      · have hL : I.eval v (φ.and ψ) = ⊥ := by
          rw [NuclearInterpretation.eval_and, h1, h2]
          exact ite_not_eq _ _ fun ⟨h, _⟩ ↦ hbot_ne_top h
        have hR : (standardKripkeInterpretation Bool).eval v (φ.and ψ) = ⊥ := by
          rw [NuclearInterpretation.eval_and, ← heq₁, ← heq₂, h1, h2]
          exact bot_inf_eq ⊤
        exact ⟨hL.trans hR.symm, Or.inl hL⟩
      · have hL : I.eval v (φ.and ψ) = ⊥ := by
          rw [NuclearInterpretation.eval_and, h1, h2]
          exact ite_not_eq _ _ fun ⟨_, h⟩ ↦ hbot_ne_top h
        have hR : (standardKripkeInterpretation Bool).eval v (φ.and ψ) = ⊥ := by
          rw [NuclearInterpretation.eval_and, ← heq₁, ← heq₂, h1, h2]
          exact inf_bot_eq ⊤
        exact ⟨hL.trans hR.symm, Or.inl hL⟩
      · have hL : I.eval v (φ.and ψ) = ⊤ := by
          rw [NuclearInterpretation.eval_and, h1, h2]
          exact ite_self_eq _ _ ⟨rfl, rfl⟩
        have hR : (standardKripkeInterpretation Bool).eval v (φ.and ψ) = ⊤ := by
          rw [NuclearInterpretation.eval_and, ← heq₁, ← heq₂, h1, h2]
          exact top_inf_eq ⊤
        exact ⟨hL.trans hR.symm, Or.inr hL⟩
    | or φ ψ ih₁ ih₂ =>
      have heq : I.eval v (φ.or ψ) = (standardKripkeInterpretation Bool).eval v (φ.or ψ) := by
        rw [NuclearInterpretation.eval_or, NuclearInterpretation.eval_or, ih₁.1, ih₂.1]
      refine ⟨heq, ?_⟩
      rcases ih₁.2 with h1 | h1 <;> rcases ih₂.2 with h2 | h2
      · left; rw [NuclearInterpretation.eval_or, h1, h2]; exact bot_sup_eq _
      · right; rw [NuclearInterpretation.eval_or, h1, h2]; exact bot_sup_eq _
      · right; rw [NuclearInterpretation.eval_or, h1, h2]; exact sup_bot_eq _
      · right; rw [NuclearInterpretation.eval_or, h1, h2]; exact top_sup_eq _
    | imp φ ψ ih₁ ih₂ =>
      have heq : I.eval v (φ.imp ψ) = (standardKripkeInterpretation Bool).eval v (φ.imp ψ) := by
        rw [NuclearInterpretation.eval_imp, NuclearInterpretation.eval_imp, ih₁.1, ih₂.1]
      refine ⟨heq, ?_⟩
      rcases ih₁.2 with h1 | h1 <;> rcases ih₂.2 with h2 | h2
      · right; rw [NuclearInterpretation.eval_imp, h1, h2]; exact bot_himp (a := ⊥)
      · right; rw [NuclearInterpretation.eval_imp, h1, h2]; exact himp_top
      · left; rw [NuclearInterpretation.eval_imp, h1, h2]; exact top_himp
      · right; rw [NuclearInterpretation.eval_imp, h1, h2]; exact himp_top
  refine ⟨I, ?_, ?_⟩
  · rw [NuclearInterpretation.consistentWith_iff]
    intro Γ φ hprov v
    have hstd := (NuclearInterpretation.consistentWith_iff
      (standardKripkeInterpretation Bool) IntProvable).mp
      (standardKripkeInterpretation_consistentWith_intProvable Empty Bool) Γ φ hprov v
    have hcongr : ∀ χ : IntFormula Empty,
        ((OrderDual.ofDual (I.eval v χ).val : UpperSet Bool) : Set Bool) =
          ((OrderDual.ofDual ((standardKripkeInterpretation Bool).eval v χ).val :
            UpperSet Bool) : Set Bool) :=
      fun χ ↦ by rw [(heval v χ).1]
    simpa [hcongr] using hstd
  · intro hEq
    let A : (kripkeNucleus Bool).toSublocale :=
      fixedUpperSet (kripkeNucleus Bool) (UpperSet.Ici true)
    have hA_ne_top : A ≠ ⊤ := by
      intro htop
      have hmem : false ∈ (OrderDual.ofDual (⊤ : (kripkeNucleus Bool).toSublocale).val :
          UpperSet Bool) := by
        change false ∈ (OrderDual.ofDual (⊤ : OrderDual (UpperSet Bool)) : UpperSet Bool)
        rw [OrderDual.ofDual_top]
        exact UpperSet.mem_bot
      rw [← htop] at hmem
      change false ∈ (OrderDual.ofDual (fixedUpperSet (kripkeNucleus Bool)
        (UpperSet.Ici true)).val : UpperSet Bool) at hmem
      rw [coe_fixedUpperSet, kripkeNucleus_apply, OrderDual.ofDual_toDual, UpperSet.mem_Ici_iff]
        at hmem
      exact (by decide : ¬ (true ≤ false)) hmem
    have hA_ne_bot : A ≠ ⊥ := by
      intro hbot
      have hmem : true ∈ (OrderDual.ofDual A.val : UpperSet Bool) := by
        change true ∈ (OrderDual.ofDual (fixedUpperSet (kripkeNucleus Bool)
          (UpperSet.Ici true)).val : UpperSet Bool)
        rw [coe_fixedUpperSet, kripkeNucleus_apply, OrderDual.ofDual_toDual, UpperSet.mem_Ici_iff]
      rw [hbot] at hmem
      change true ∈ (OrderDual.ofDual (standardNuclearInterpretation (kripkeNucleus Bool)).bot.val :
        UpperSet Bool) at hmem
      rw [coe_standardNuclear_bot, kripkeNucleus_apply, OrderDual.ofDual_bot] at hmem
      exact UpperSet.notMem_top hmem
    have hand_eq := congrArg (fun J : KripkeInterpretation Bool ↦ J.and A A) hEq
    have hLHS : I.and A A = ⊥ := ite_eq_right fun ⟨h, _⟩ ↦ hA_ne_top h
    have hRHS : (standardKripkeInterpretation Bool).and A A = A := inf_idem A
    exact hA_ne_bot (hLHS.symm.trans (hand_eq.trans hRHS)).symm

end NuclearCategoricity

/-! ### Corollary 2.10: Kripke, Beth, and Dragalin Categoricity -/

section SpecificSemanticsCategoricity

/-- Carnap categoricity for Kripke semantics over `ℕ`: any Kripke interpretation on a poset `X`
consistent with `IntProvable (P := ℕ)` is `standardKripkeInterpretation X`. -/
theorem carnapCategorical_kripke {X : Type*} [PartialOrder X]
    (I : KripkeInterpretation X) (hI : I.ConsistentWith (IntProvable (P := ℕ))) :
    I = standardKripkeInterpretation X :=
  carnapCategorical_nuclear (kripkeNucleus X) I hI

/-- Carnap categoricity for Kripke semantics over any infinite variable type `[Infinite P]`. -/
theorem carnapCategorical_kripke_infinite {P X : Type*} [PartialOrder X] [Infinite P]
    (I : KripkeInterpretation X) (hI : I.ConsistentWith (IntProvable (P := P))) :
    I = standardKripkeInterpretation X :=
  carnapCategorical_nuclear_infinite (kripkeNucleus X) I hI

/-- Carnap categoricity for Beth semantics over `ℕ`: any Beth interpretation on a poset `X`
consistent with `IntProvable (P := ℕ)` is `standardBethInterpretation X`. -/
theorem carnapCategorical_beth {X : Type*} [PartialOrder X]
    (I : BethInterpretation X) (hI : I.ConsistentWith (IntProvable (P := ℕ))) :
    I = standardBethInterpretation X :=
  carnapCategorical_nuclear (bethNucleus X) I hI

/-- Carnap categoricity for Beth semantics over any infinite variable type `[Infinite P]`. -/
theorem carnapCategorical_beth_infinite {P X : Type*} [PartialOrder X] [Infinite P]
    (I : BethInterpretation X) (hI : I.ConsistentWith (IntProvable (P := P))) :
    I = standardBethInterpretation X :=
  carnapCategorical_nuclear_infinite (bethNucleus X) I hI

/-- Carnap categoricity for Dragalin semantics over `ℕ`: for any Dragalin frame `D` on `X`, any
Dragalin interpretation `I : DragalinInterpretation D` consistent with `IntProvable (P := ℕ)`
is `standardDragalinInterpretation D`. -/
theorem carnapCategorical_dragalin {X : Type*} [PartialOrder X]
    (D : DragalinFrame X) (I : DragalinInterpretation D)
    (hI : I.ConsistentWith (IntProvable (P := ℕ))) :
    I = standardDragalinInterpretation D :=
  carnapCategorical_nuclear (dragalinNucleus D) I hI

/-- Carnap categoricity for Dragalin semantics over any infinite variable type `[Infinite P]`. -/
theorem carnapCategorical_dragalin_infinite {P X : Type*} [PartialOrder X] [Infinite P]
    (D : DragalinFrame X) (I : DragalinInterpretation D)
    (hI : I.ConsistentWith (IntProvable (P := P))) :
    I = standardDragalinInterpretation D :=
  carnapCategorical_nuclear_infinite (dragalinNucleus D) I hI

end SpecificSemanticsCategoricity

/-! ### Remark 2.11: Classical Possible-Worlds and Two-Valued Categoricity -/

section ClassicalCategoricity

/-- Discrete poset wrapper on `W : Type*`, equipping `W` with the equality partial order
`x ≤ y ↔ x.val = y.val` without introducing a global `PartialOrder` instance on `W`. -/
@[ext]
structure DiscretePoset (W : Type*) where
  /-- Underlying world in `W`. -/
  val : W

namespace DiscretePoset

/-- Discrete partial order on `DiscretePoset W`, where `x ≤ y ↔ x.val = y.val`. -/
@[instance_reducible]
instance instPartialOrder (W : Type*) : PartialOrder (DiscretePoset W) where
  le x y := x.val = y.val
  le_refl _ := rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ hxy _ := DiscretePoset.ext hxy

/-- Order characterization on `DiscretePoset W`: `x ≤ y ↔ x.val = y.val`. -/
@[simp, grind =]
lemma le_iff {W : Type*} (x y : DiscretePoset W) : x ≤ y ↔ x.val = y.val := Iff.rfl

/-- View any subset `S : Set W` as an upper set of `DiscretePoset W`. -/
@[expose] def upperSet {W : Type*} (S : Set W) : UpperSet (DiscretePoset W) where
  carrier := DiscretePoset.val ⁻¹' S
  upper' _ _ hxy hx := by
    rw [le_iff] at hxy
    simpa [hxy] using hx

/-- Membership in `DiscretePoset.upperSet S`. -/
@[simp, grind =]
lemma mem_upperSet_iff {W : Type*} (S : Set W) (x : DiscretePoset W) :
    x ∈ upperSet S ↔ x.val ∈ S := Iff.rfl

end DiscretePoset

/-- A classical possible-worlds interpretation of the propositional connectives over a set `W`,
assigning subsets `Set W` to falsum and the binary connectives. -/
@[ext]
structure ClassicalWorldInterpretation (W : Type*) where
  /-- Interpretation of falsum `⊥` as a subset of `W`. -/
  bot : Set W
  /-- Interpretation of conjunction `∧` on subsets of `W`. -/
  and : Set W → Set W → Set W
  /-- Interpretation of disjunction `∨` on subsets of `W`. -/
  or : Set W → Set W → Set W
  /-- Interpretation of implication `→` on subsets of `W`. -/
  imp : Set W → Set W → Set W

namespace ClassicalWorldInterpretation

variable {P W : Type*}

/-- Compositional semantic evaluation `I.eval v φ : Set W` of `φ : IntFormula P` under a
classical possible-worlds interpretation `I` and valuation `v : P → Set W`. -/
@[expose] def eval (I : ClassicalWorldInterpretation W) (v : P → Set W) : IntFormula P → Set W
  | .var p => v p
  | .bot => I.bot
  | .and φ ψ => I.and (I.eval v φ) (I.eval v ψ)
  | .or φ ψ => I.or (I.eval v φ) (I.eval v ψ)
  | .imp φ ψ => I.imp (I.eval v φ) (I.eval v ψ)

/-- Semantic value of `var p` under `ClassicalWorldInterpretation.eval`. -/
@[simp, grind =]
lemma eval_var (I : ClassicalWorldInterpretation W) (v : P → Set W) (p : P) :
    I.eval v (.var p) = v p := rfl

/-- Semantic value of `bot` under `ClassicalWorldInterpretation.eval`. -/
@[simp, grind =]
lemma eval_bot (I : ClassicalWorldInterpretation W) (v : P → Set W) :
    I.eval v .bot = I.bot := rfl

/-- Semantic value of `φ.and ψ` under `ClassicalWorldInterpretation.eval`. -/
@[simp, grind =]
lemma eval_and (I : ClassicalWorldInterpretation W) (v : P → Set W) (φ ψ : IntFormula P) :
    I.eval v (φ.and ψ) = I.and (I.eval v φ) (I.eval v ψ) := rfl

/-- Semantic value of `φ.or ψ` under `ClassicalWorldInterpretation.eval`. -/
@[simp, grind =]
lemma eval_or (I : ClassicalWorldInterpretation W) (v : P → Set W) (φ ψ : IntFormula P) :
    I.eval v (φ.or ψ) = I.or (I.eval v φ) (I.eval v ψ) := rfl

/-- Semantic value of `φ.imp ψ` under `ClassicalWorldInterpretation.eval`. -/
@[simp, grind =]
lemma eval_imp (I : ClassicalWorldInterpretation W) (v : P → Set W) (φ ψ : IntFormula P) :
    I.eval v (φ.imp ψ) = I.imp (I.eval v φ) (I.eval v ψ) := rfl

/-- Consistency of a `ClassicalWorldInterpretation W` with a consequence relation `entails`. -/
@[expose] def ConsistentWith (I : ClassicalWorldInterpretation W)
    (entails : Set (IntFormula P) → IntFormula P → Prop) : Prop :=
  ∀ (Γ : Set (IntFormula P)) (φ : IntFormula P), entails Γ φ →
    ∀ v : P → Set W, (⋂ ψ ∈ Γ, I.eval v ψ) ⊆ I.eval v φ

/-- Definitional unfolding of `ClassicalWorldInterpretation.ConsistentWith`. -/
lemma consistentWith_def (I : ClassicalWorldInterpretation W)
    (entails : Set (IntFormula P) → IntFormula P → Prop) :
    I.ConsistentWith entails =
      ∀ (Γ : Set (IntFormula P)) (φ : IntFormula P), entails Γ φ →
        ∀ v : P → Set W, (⋂ ψ ∈ Γ, I.eval v ψ) ⊆ I.eval v φ := rfl

end ClassicalWorldInterpretation

/-- The standard Boolean classical possible-worlds interpretation on `Set W`, with
`bot := ∅`, `and := (· ∩ ·)`, `or := (· ∪ ·)`, and `imp U V := Uᶜ ∪ V`. -/
@[expose] def standardClassicalWorldInterpretation (W : Type*) :
    ClassicalWorldInterpretation W where
  bot := ∅
  and := (· ∩ ·)
  or := (· ∪ ·)
  imp U V := Uᶜ ∪ V

/-- Soundness of `standardClassicalWorldInterpretation W` with respect to `ClassicIntProvable`. -/
theorem standardClassicalWorldInterpretation_consistentWith_classicIntProvable
    (P W : Type*) :
    (standardClassicalWorldInterpretation W).ConsistentWith (ClassicIntProvable (P := P)) := by
  intro Γ φ hprov v
  induction hprov with
  | hyp hmem =>
    rcases hmem with hΓ | ⟨α, rfl⟩
    · exact Set.biInter_subset_of_mem hΓ
    · intro x _
      simp only [standardClassicalWorldInterpretation, ClassicalWorldInterpretation.eval_imp,
        IntFormula.neg_def, ClassicalWorldInterpretation.eval_bot]
      rw [Set.union_empty, compl_compl, Set.union_empty, Set.compl_union_self]
      trivial
  | @mp χ ψ _ _ ih₁ ih₂ =>
    intro x hx
    have h1 : x ∈ ((standardClassicalWorldInterpretation W).eval v χ)ᶜ ∪
        (standardClassicalWorldInterpretation W).eval v ψ := ih₁ hx
    have h2 : x ∈ (standardClassicalWorldInterpretation W).eval v χ := ih₂ hx
    rcases h1 with hc | hp
    · exact (hc h2).elim
    · exact hp
  | axI1 a b =>
    intro x _
    simp only [standardClassicalWorldInterpretation, ClassicalWorldInterpretation.eval_imp,
      Set.mem_union, Set.mem_compl_iff]
    tauto
  | axI2 a b c =>
    intro x _
    simp only [standardClassicalWorldInterpretation, ClassicalWorldInterpretation.eval_imp,
      Set.mem_union, Set.mem_compl_iff]
    tauto
  | axC1 a b =>
    intro x _
    simp only [standardClassicalWorldInterpretation, ClassicalWorldInterpretation.eval_imp,
      ClassicalWorldInterpretation.eval_and, Set.mem_union, Set.mem_compl_iff, Set.mem_inter_iff]
    tauto
  | axC2 a b =>
    intro x _
    simp only [standardClassicalWorldInterpretation, ClassicalWorldInterpretation.eval_imp,
      ClassicalWorldInterpretation.eval_and, Set.mem_union, Set.mem_compl_iff, Set.mem_inter_iff]
    tauto
  | axC3 a b =>
    intro x _
    simp only [standardClassicalWorldInterpretation, ClassicalWorldInterpretation.eval_imp,
      ClassicalWorldInterpretation.eval_and, Set.mem_union, Set.mem_compl_iff, Set.mem_inter_iff]
    tauto
  | axD1 a b =>
    intro x _
    simp only [standardClassicalWorldInterpretation, ClassicalWorldInterpretation.eval_imp,
      ClassicalWorldInterpretation.eval_or, Set.mem_union, Set.mem_compl_iff]
    tauto
  | axD2 a b =>
    intro x _
    simp only [standardClassicalWorldInterpretation, ClassicalWorldInterpretation.eval_imp,
      ClassicalWorldInterpretation.eval_or, Set.mem_union, Set.mem_compl_iff]
    tauto
  | axD3 a b c =>
    intro x _
    simp only [standardClassicalWorldInterpretation, ClassicalWorldInterpretation.eval_imp,
      ClassicalWorldInterpretation.eval_or, Set.mem_union, Set.mem_compl_iff]
    tauto
  | axEFQ a =>
    intro x _
    simp only [standardClassicalWorldInterpretation, ClassicalWorldInterpretation.eval_imp,
      ClassicalWorldInterpretation.eval_bot, Set.mem_union, Set.mem_compl_iff,
      Set.mem_empty_iff_false, not_false_eq_true, true_or]

private def setOfDiscreteSublocale {W : Type*}
    (A : (kripkeNucleus (DiscretePoset W)).toSublocale) : Set W :=
  DiscretePoset.mk ⁻¹'
    ((OrderDual.ofDual A.val : UpperSet (DiscretePoset W)) : Set (DiscretePoset W))

private def discreteSublocaleOfSet {W : Type*} (S : Set W) :
    (kripkeNucleus (DiscretePoset W)).toSublocale :=
  fixedUpperSet (kripkeNucleus (DiscretePoset W)) (DiscretePoset.upperSet S)

private lemma setOfDiscreteSublocale_discreteSublocaleOfSet {W : Type*} (S : Set W) :
    setOfDiscreteSublocale (discreteSublocaleOfSet S) = S := by
  ext w
  change DiscretePoset.mk w ∈ (OrderDual.ofDual (fixedUpperSet (kripkeNucleus (DiscretePoset W))
    (DiscretePoset.upperSet S)).val : UpperSet (DiscretePoset W)) ↔ w ∈ S
  rw [coe_fixedUpperSet, kripkeNucleus_apply, OrderDual.ofDual_toDual,
    DiscretePoset.mem_upperSet_iff]

private lemma mem_discreteSublocaleOfSet_iff {W : Type*} (U : Set W) (y : DiscretePoset W) :
    y ∈ (OrderDual.ofDual (discreteSublocaleOfSet U).val : UpperSet (DiscretePoset W)) ↔
      y.val ∈ U := by
  rw [discreteSublocaleOfSet, coe_fixedUpperSet, kripkeNucleus_apply, OrderDual.ofDual_toDual,
    DiscretePoset.mem_upperSet_iff]

private def classicalWorldToKripke {W : Type*} (I : ClassicalWorldInterpretation W) :
    KripkeInterpretation (DiscretePoset W) where
  bot := discreteSublocaleOfSet I.bot
  and A B := discreteSublocaleOfSet (I.and (setOfDiscreteSublocale A) (setOfDiscreteSublocale B))
  or A B := discreteSublocaleOfSet (I.or (setOfDiscreteSublocale A) (setOfDiscreteSublocale B))
  imp A B := discreteSublocaleOfSet (I.imp (setOfDiscreteSublocale A) (setOfDiscreteSublocale B))

private lemma setOfDiscreteSublocale_eval {P W : Type*} (I : ClassicalWorldInterpretation W)
    (v : Valuation P (DiscretePoset W)) (φ : IntFormula P) :
    setOfDiscreteSublocale ((classicalWorldToKripke I).eval v φ) =
      I.eval (fun p ↦ DiscretePoset.mk ⁻¹' (v p : Set (DiscretePoset W))) φ := by
  induction φ with
  | var p =>
    rw [NuclearInterpretation.eval_var, ClassicalWorldInterpretation.eval_var]
    ext w
    change DiscretePoset.mk w ∈ (OrderDual.ofDual (fixedUpperSet (kripkeNucleus (DiscretePoset W))
      (v p)).val : UpperSet (DiscretePoset W)) ↔ DiscretePoset.mk w ∈ v p
    rw [coe_fixedUpperSet, kripkeNucleus_apply, OrderDual.ofDual_toDual]
  | bot =>
    rw [NuclearInterpretation.eval_bot, ClassicalWorldInterpretation.eval_bot]
    exact setOfDiscreteSublocale_discreteSublocaleOfSet I.bot
  | and φ ψ ih₁ ih₂ =>
    rw [NuclearInterpretation.eval_and, ClassicalWorldInterpretation.eval_and]
    change setOfDiscreteSublocale (discreteSublocaleOfSet (I.and _ _)) = _
    rw [setOfDiscreteSublocale_discreteSublocaleOfSet, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ =>
    rw [NuclearInterpretation.eval_or, ClassicalWorldInterpretation.eval_or]
    change setOfDiscreteSublocale (discreteSublocaleOfSet (I.or _ _)) = _
    rw [setOfDiscreteSublocale_discreteSublocaleOfSet, ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ =>
    rw [NuclearInterpretation.eval_imp, ClassicalWorldInterpretation.eval_imp]
    change setOfDiscreteSublocale (discreteSublocaleOfSet (I.imp _ _)) = _
    rw [setOfDiscreteSublocale_discreteSublocaleOfSet, ih₁, ih₂]

private lemma classicalWorldToKripke_consistentWith {P W : Type*}
    {I : ClassicalWorldInterpretation W}
    (hI : I.ConsistentWith (ClassicIntProvable (P := P))) :
    (classicalWorldToKripke I).ConsistentWith (IntProvable (P := P)) := by
  rw [NuclearInterpretation.consistentWith_iff]
  intro Γ φ hprov v ⟨w⟩ hw
  let vW : P → Set W := fun p ↦ DiscretePoset.mk ⁻¹' (v p : Set (DiscretePoset W))
  have hw' : w ∈ ⋂ ψ ∈ Γ, I.eval vW ψ := by
    rw [Set.mem_iInter₂]
    intro ψ hψ
    rw [← setOfDiscreteSublocale_eval I v ψ]
    exact Set.mem_iInter₂.mp hw ψ hψ
  have hφ : w ∈ I.eval vW φ := hI Γ φ hprov.toClassic vW hw'
  rw [← setOfDiscreteSublocale_eval I v φ] at hφ
  exact hφ

private theorem carnapCategorical_classicalWorld_of_three_vars {P W : Type*}
    (hpqr : ∃ p q r : P, p ≠ q ∧ p ≠ r ∧ q ≠ r)
    (I : ClassicalWorldInterpretation W)
    (hI : I.ConsistentWith (ClassicIntProvable (P := P))) :
    I = standardClassicalWorldInterpretation W := by
  have hK := carnapCategorical_nuclear_of_three_vars hpqr
    (kripkeNucleus (DiscretePoset W)) (classicalWorldToKripke I)
    (classicalWorldToKripke_consistentWith hI)
  refine ClassicalWorldInterpretation.ext ?_ ?_ ?_ ?_
  · have hbot := congrArg NuclearInterpretation.bot hK
    have hset := congrArg setOfDiscreteSublocale hbot
    change setOfDiscreteSublocale (discreteSublocaleOfSet I.bot) =
      setOfDiscreteSublocale (standardNuclearInterpretation (kripkeNucleus (DiscretePoset W))).bot
      at hset
    rw [setOfDiscreteSublocale_discreteSublocaleOfSet] at hset
    rw [hset]
    ext w
    change DiscretePoset.mk w ∈ (OrderDual.ofDual (standardNuclearInterpretation
      (kripkeNucleus (DiscretePoset W))).bot.val : UpperSet (DiscretePoset W)) ↔ w ∈ (∅ : Set W)
    rw [coe_standardNuclear_bot, kripkeNucleus_apply, OrderDual.ofDual_bot]
    simp
  · funext U V
    have hand := congrArg
      (fun J ↦ J.and (discreteSublocaleOfSet U) (discreteSublocaleOfSet V)) hK
    have hset := congrArg setOfDiscreteSublocale hand
    change setOfDiscreteSublocale (discreteSublocaleOfSet (I.and _ _)) = _ at hset
    rw [setOfDiscreteSublocale_discreteSublocaleOfSet,
      setOfDiscreteSublocale_discreteSublocaleOfSet,
      setOfDiscreteSublocale_discreteSublocaleOfSet] at hset
    rw [hset]
    ext w
    change DiscretePoset.mk w ∈ ((OrderDual.ofDual ((standardNuclearInterpretation
      (kripkeNucleus (DiscretePoset W))).and (discreteSublocaleOfSet U)
      (discreteSublocaleOfSet V)).val : UpperSet (DiscretePoset W)) :
      Set (DiscretePoset W)) ↔ w ∈ U ∩ V
    rw [coe_standardNuclear_and, Set.mem_inter_iff, SetLike.mem_coe, SetLike.mem_coe,
      mem_discreteSublocaleOfSet_iff, mem_discreteSublocaleOfSet_iff]
    rfl
  · funext U V
    have hor := congrArg
      (fun J ↦ J.or (discreteSublocaleOfSet U) (discreteSublocaleOfSet V)) hK
    have hset := congrArg setOfDiscreteSublocale hor
    change setOfDiscreteSublocale (discreteSublocaleOfSet (I.or _ _)) = _ at hset
    rw [setOfDiscreteSublocale_discreteSublocaleOfSet,
      setOfDiscreteSublocale_discreteSublocaleOfSet,
      setOfDiscreteSublocale_discreteSublocaleOfSet] at hset
    rw [hset]
    ext w
    change DiscretePoset.mk w ∈ (OrderDual.ofDual ((standardNuclearInterpretation
      (kripkeNucleus (DiscretePoset W))).or (discreteSublocaleOfSet U)
      (discreteSublocaleOfSet V)).val : UpperSet (DiscretePoset W)) ↔ w ∈ U ∪ V
    rw [coe_standardNuclear_or, kripkeNucleus_apply]
    change DiscretePoset.mk w ∈ (OrderDual.ofDual (discreteSublocaleOfSet U).val ⊓
      OrderDual.ofDual (discreteSublocaleOfSet V).val : UpperSet (DiscretePoset W)) ↔ w ∈ U ∪ V
    rw [UpperSet.mem_inf_iff, mem_discreteSublocaleOfSet_iff, mem_discreteSublocaleOfSet_iff]
    rfl
  · funext U V
    have himp := congrArg
      (fun J ↦ J.imp (discreteSublocaleOfSet U) (discreteSublocaleOfSet V)) hK
    have hset := congrArg setOfDiscreteSublocale himp
    change setOfDiscreteSublocale (discreteSublocaleOfSet (I.imp _ _)) = _ at hset
    rw [setOfDiscreteSublocale_discreteSublocaleOfSet,
      setOfDiscreteSublocale_discreteSublocaleOfSet,
      setOfDiscreteSublocale_discreteSublocaleOfSet] at hset
    rw [hset]
    ext w
    change DiscretePoset.mk w ∈ (OrderDual.ofDual ((standardNuclearInterpretation
      (kripkeNucleus (DiscretePoset W))).imp (discreteSublocaleOfSet U)
      (discreteSublocaleOfSet V)).val : UpperSet (DiscretePoset W)) ↔ w ∈ Uᶜ ∪ V
    rw [mem_standardNuclear_imp_iff]
    simp only [DiscretePoset.le_iff, mem_discreteSublocaleOfSet_iff, Set.mem_union,
      Set.mem_compl_iff]
    refine ⟨fun h ↦ ?_, fun h ⟨y⟩ hy hyU ↦ ?_⟩
    · by_cases hwU : w ∈ U
      · exact Or.inr (h ⟨w⟩ rfl hwU)
      · exact Or.inl hwU
    · rcases h with hwU | hwV
      · exact (hwU (hy ▸ hyU)).elim
      · exact hy ▸ hwV

/-- Carnap categoricity for classical possible-worlds semantics over `ℕ`: any
`ClassicalWorldInterpretation W` consistent with `ClassicIntProvable (P := ℕ)` equals
`standardClassicalWorldInterpretation W`. -/
theorem carnapCategorical_classicalWorld {W : Type*}
    (I : ClassicalWorldInterpretation W)
    (hI : I.ConsistentWith (ClassicIntProvable (P := ℕ))) :
    I = standardClassicalWorldInterpretation W :=
  carnapCategorical_classicalWorld_of_three_vars
    ⟨0, 1, 2, by decide, by decide, by decide⟩ I hI

/-- Carnap categoricity for classical possible-worlds semantics over any infinite variable type
`[Infinite P]`. -/
theorem carnapCategorical_classicalWorld_infinite {P W : Type*} [Infinite P]
    (I : ClassicalWorldInterpretation W)
    (hI : I.ConsistentWith (ClassicIntProvable (P := P))) :
    I = standardClassicalWorldInterpretation W :=
  carnapCategorical_classicalWorld_of_three_vars (exists_three_distinct_of_infinite P) I hI

/-- A classical two-valued truth-table interpretation of the propositional connectives on `Bool`. -/
@[ext]
structure BoolInterpretation where
  /-- Truth value assigned to falsum `⊥`. -/
  bot : Bool
  /-- Truth function assigned to conjunction `∧`. -/
  and : Bool → Bool → Bool
  /-- Truth function assigned to disjunction `∨`. -/
  or : Bool → Bool → Bool
  /-- Truth function assigned to implication `→`. -/
  imp : Bool → Bool → Bool

namespace BoolInterpretation

variable {P : Type*}

/-- Compositional Boolean semantic evaluation `I.eval v φ : Bool` of `φ : IntFormula P` under a
two-valued interpretation `I` and valuation `v : P → Bool`. -/
@[expose] def eval (I : BoolInterpretation) (v : P → Bool) : IntFormula P → Bool
  | .var p => v p
  | .bot => I.bot
  | .and φ ψ => I.and (I.eval v φ) (I.eval v ψ)
  | .or φ ψ => I.or (I.eval v φ) (I.eval v ψ)
  | .imp φ ψ => I.imp (I.eval v φ) (I.eval v ψ)

/-- Semantic value of `var p` under `BoolInterpretation.eval`. -/
@[simp, grind =]
lemma eval_var (I : BoolInterpretation) (v : P → Bool) (p : P) :
    I.eval v (.var p) = v p := rfl

/-- Semantic value of `bot` under `BoolInterpretation.eval`. -/
@[simp, grind =]
lemma eval_bot (I : BoolInterpretation) (v : P → Bool) :
    I.eval v .bot = I.bot := rfl

/-- Semantic value of `φ.and ψ` under `BoolInterpretation.eval`. -/
@[simp, grind =]
lemma eval_and (I : BoolInterpretation) (v : P → Bool) (φ ψ : IntFormula P) :
    I.eval v (φ.and ψ) = I.and (I.eval v φ) (I.eval v ψ) := rfl

/-- Semantic value of `φ.or ψ` under `BoolInterpretation.eval`. -/
@[simp, grind =]
lemma eval_or (I : BoolInterpretation) (v : P → Bool) (φ ψ : IntFormula P) :
    I.eval v (φ.or ψ) = I.or (I.eval v φ) (I.eval v ψ) := rfl

/-- Semantic value of `φ.imp ψ` under `BoolInterpretation.eval`. -/
@[simp, grind =]
lemma eval_imp (I : BoolInterpretation) (v : P → Bool) (φ ψ : IntFormula P) :
    I.eval v (φ.imp ψ) = I.imp (I.eval v φ) (I.eval v ψ) := rfl

/-- Consistency of a `BoolInterpretation` with a consequence relation `entails`: whenever
`entails Γ φ`, every valuation making all formulas in `Γ` true also makes `φ` true. -/
@[expose] def ConsistentWith (I : BoolInterpretation)
    (entails : Set (IntFormula P) → IntFormula P → Prop) : Prop :=
  ∀ (Γ : Set (IntFormula P)) (φ : IntFormula P), entails Γ φ →
    ∀ v : P → Bool, (∀ ψ ∈ Γ, I.eval v ψ = true) → I.eval v φ = true

/-- Definitional unfolding of `BoolInterpretation.ConsistentWith`. -/
lemma consistentWith_def (I : BoolInterpretation)
    (entails : Set (IntFormula P) → IntFormula P → Prop) :
    I.ConsistentWith entails =
      ∀ (Γ : Set (IntFormula P)) (φ : IntFormula P), entails Γ φ →
        ∀ v : P → Bool, (∀ ψ ∈ Γ, I.eval v ψ = true) → I.eval v φ = true := rfl

end BoolInterpretation

/-- The standard classical two-valued truth-table interpretation on `Bool`, with `bot := false`,
`and := (· && ·)`, `or := (· || ·)`, and `imp a b := (!a) || b`. -/
@[expose] def standardBoolInterpretation : BoolInterpretation where
  bot := false
  and := (· && ·)
  or := (· || ·)
  imp a b := (!a) || b

/-- Soundness of `standardBoolInterpretation` with respect to `ClassicIntProvable`. -/
theorem standardBoolInterpretation_consistentWith_classicIntProvable (P : Type*) :
    standardBoolInterpretation.ConsistentWith (ClassicIntProvable (P := P)) := by
  intro Γ φ hprov v
  induction hprov with
  | hyp hmem =>
    intro hΓ
    rcases hmem with h | ⟨α, rfl⟩
    · exact hΓ _ h
    · simp only [BoolInterpretation.eval_imp, IntFormula.neg_def, BoolInterpretation.eval_bot]
      generalize standardBoolInterpretation.eval v α = x
      dsimp only [standardBoolInterpretation]
      cases x <;> rfl
  | @mp χ ψ _ _ ih₁ ih₂ =>
    intro hΓ
    have h1 := ih₁ hΓ
    have h2 := ih₂ hΓ
    simp only [BoolInterpretation.eval_imp] at h1
    rw [h2] at h1
    exact h1
  | axI1 a b =>
    intro _
    simp only [BoolInterpretation.eval_imp]
    generalize standardBoolInterpretation.eval v a = x
    generalize standardBoolInterpretation.eval v b = y
    dsimp only [standardBoolInterpretation]
    cases x <;> cases y <;> rfl
  | axI2 a b c =>
    intro _
    simp only [BoolInterpretation.eval_imp]
    generalize standardBoolInterpretation.eval v a = x
    generalize standardBoolInterpretation.eval v b = y
    generalize standardBoolInterpretation.eval v c = z
    dsimp only [standardBoolInterpretation]
    cases x <;> cases y <;> cases z <;> rfl
  | axC1 a b =>
    intro _
    simp only [BoolInterpretation.eval_imp, BoolInterpretation.eval_and]
    generalize standardBoolInterpretation.eval v a = x
    generalize standardBoolInterpretation.eval v b = y
    dsimp only [standardBoolInterpretation]
    cases x <;> cases y <;> rfl
  | axC2 a b =>
    intro _
    simp only [BoolInterpretation.eval_imp, BoolInterpretation.eval_and]
    generalize standardBoolInterpretation.eval v a = x
    generalize standardBoolInterpretation.eval v b = y
    dsimp only [standardBoolInterpretation]
    cases x <;> cases y <;> rfl
  | axC3 a b =>
    intro _
    simp only [BoolInterpretation.eval_imp, BoolInterpretation.eval_and]
    generalize standardBoolInterpretation.eval v a = x
    generalize standardBoolInterpretation.eval v b = y
    dsimp only [standardBoolInterpretation]
    cases x <;> cases y <;> rfl
  | axD1 a b =>
    intro _
    simp only [BoolInterpretation.eval_imp, BoolInterpretation.eval_or]
    generalize standardBoolInterpretation.eval v a = x
    generalize standardBoolInterpretation.eval v b = y
    dsimp only [standardBoolInterpretation]
    cases x <;> cases y <;> rfl
  | axD2 a b =>
    intro _
    simp only [BoolInterpretation.eval_imp, BoolInterpretation.eval_or]
    generalize standardBoolInterpretation.eval v a = x
    generalize standardBoolInterpretation.eval v b = y
    dsimp only [standardBoolInterpretation]
    cases x <;> cases y <;> rfl
  | axD3 a b c =>
    intro _
    simp only [BoolInterpretation.eval_imp, BoolInterpretation.eval_or]
    generalize standardBoolInterpretation.eval v a = x
    generalize standardBoolInterpretation.eval v b = y
    generalize standardBoolInterpretation.eval v c = z
    dsimp only [standardBoolInterpretation]
    cases x <;> cases y <;> cases z <;> rfl
  | axEFQ a =>
    intro _
    simp only [BoolInterpretation.eval_imp, BoolInterpretation.eval_bot]
    generalize standardBoolInterpretation.eval v a = x
    dsimp only [standardBoolInterpretation]
    cases x <;> rfl

private def unitSetOfBool (b : Bool) : Set Unit :=
  if b then Set.univ else ∅

private noncomputable def boolOfUnitSet (S : Set Unit) : Bool := by
  classical exact decide (() ∈ S)

private lemma boolOfUnitSet_unitSetOfBool (b : Bool) :
    boolOfUnitSet (unitSetOfBool b) = b := by
  classical
  cases b <;> simp [unitSetOfBool, boolOfUnitSet]

private lemma unitSetOfBool_boolOfUnitSet (S : Set Unit) :
    unitSetOfBool (boolOfUnitSet S) = S := by
  classical
  ext ⟨⟩
  by_cases h : () ∈ S <;> simp [unitSetOfBool, boolOfUnitSet, h]

private lemma mem_unitSetOfBool_iff (b : Bool) :
    () ∈ unitSetOfBool b ↔ b = true := by
  cases b <;> simp [unitSetOfBool]

private noncomputable def boolToClassicalWorld (I : BoolInterpretation) :
    ClassicalWorldInterpretation Unit where
  bot := unitSetOfBool I.bot
  and S T := unitSetOfBool (I.and (boolOfUnitSet S) (boolOfUnitSet T))
  or S T := unitSetOfBool (I.or (boolOfUnitSet S) (boolOfUnitSet T))
  imp S T := unitSetOfBool (I.imp (boolOfUnitSet S) (boolOfUnitSet T))

private lemma boolToClassicalWorld_eval {P : Type*} (I : BoolInterpretation)
    (v : P → Set Unit) (φ : IntFormula P) :
    (boolToClassicalWorld I).eval v φ =
      unitSetOfBool (I.eval (fun p ↦ boolOfUnitSet (v p)) φ) := by
  induction φ with
  | var p =>
    rw [ClassicalWorldInterpretation.eval_var, BoolInterpretation.eval_var,
      unitSetOfBool_boolOfUnitSet]
  | bot => rfl
  | and φ ψ ih₁ ih₂ =>
    rw [ClassicalWorldInterpretation.eval_and, BoolInterpretation.eval_and]
    change unitSetOfBool (I.and (boolOfUnitSet ((boolToClassicalWorld I).eval v φ))
      (boolOfUnitSet ((boolToClassicalWorld I).eval v ψ))) = _
    rw [ih₁, ih₂, boolOfUnitSet_unitSetOfBool, boolOfUnitSet_unitSetOfBool]
  | or φ ψ ih₁ ih₂ =>
    rw [ClassicalWorldInterpretation.eval_or, BoolInterpretation.eval_or]
    change unitSetOfBool (I.or (boolOfUnitSet ((boolToClassicalWorld I).eval v φ))
      (boolOfUnitSet ((boolToClassicalWorld I).eval v ψ))) = _
    rw [ih₁, ih₂, boolOfUnitSet_unitSetOfBool, boolOfUnitSet_unitSetOfBool]
  | imp φ ψ ih₁ ih₂ =>
    rw [ClassicalWorldInterpretation.eval_imp, BoolInterpretation.eval_imp]
    change unitSetOfBool (I.imp (boolOfUnitSet ((boolToClassicalWorld I).eval v φ))
      (boolOfUnitSet ((boolToClassicalWorld I).eval v ψ))) = _
    rw [ih₁, ih₂, boolOfUnitSet_unitSetOfBool, boolOfUnitSet_unitSetOfBool]

private lemma boolToClassicalWorld_consistentWith {P : Type*} {I : BoolInterpretation}
    (hI : I.ConsistentWith (ClassicIntProvable (P := P))) :
    (boolToClassicalWorld I).ConsistentWith (ClassicIntProvable (P := P)) := by
  intro Γ φ hprov v ⟨⟩ hx
  rw [boolToClassicalWorld_eval, mem_unitSetOfBool_iff]
  refine hI Γ φ hprov (fun p ↦ boolOfUnitSet (v p)) fun ψ hψ ↦ ?_
  have hmem := Set.mem_iInter₂.mp hx ψ hψ
  rwa [boolToClassicalWorld_eval, mem_unitSetOfBool_iff] at hmem

private theorem carnapCategorical_bool_of_three_vars {P : Type*}
    (hpqr : ∃ p q r : P, p ≠ q ∧ p ≠ r ∧ q ≠ r)
    (I : BoolInterpretation) (hI : I.ConsistentWith (ClassicIntProvable (P := P))) :
    I = standardBoolInterpretation := by
  have hW := carnapCategorical_classicalWorld_of_three_vars hpqr
    (boolToClassicalWorld I) (boolToClassicalWorld_consistentWith hI)
  ext
  · have hbot := congrArg (fun J ↦ boolOfUnitSet J.bot) hW
    change boolOfUnitSet (unitSetOfBool I.bot) = boolOfUnitSet (∅ : Set Unit) at hbot
    rw [boolOfUnitSet_unitSetOfBool] at hbot
    rw [hbot]
    classical
    simp [boolOfUnitSet, standardBoolInterpretation]
  · rename_i a b
    have hand := congrArg
      (fun J ↦ boolOfUnitSet (J.and (unitSetOfBool a) (unitSetOfBool b))) hW
    change boolOfUnitSet (unitSetOfBool (I.and (boolOfUnitSet (unitSetOfBool a))
      (boolOfUnitSet (unitSetOfBool b)))) =
      boolOfUnitSet (unitSetOfBool a ∩ unitSetOfBool b) at hand
    rw [boolOfUnitSet_unitSetOfBool, boolOfUnitSet_unitSetOfBool,
      boolOfUnitSet_unitSetOfBool] at hand
    rw [hand]
    classical
    cases a <;> cases b <;> simp [unitSetOfBool, boolOfUnitSet, standardBoolInterpretation]
  · rename_i a b
    have hor := congrArg
      (fun J ↦ boolOfUnitSet (J.or (unitSetOfBool a) (unitSetOfBool b))) hW
    change boolOfUnitSet (unitSetOfBool (I.or (boolOfUnitSet (unitSetOfBool a))
      (boolOfUnitSet (unitSetOfBool b)))) =
      boolOfUnitSet (unitSetOfBool a ∪ unitSetOfBool b) at hor
    rw [boolOfUnitSet_unitSetOfBool, boolOfUnitSet_unitSetOfBool,
      boolOfUnitSet_unitSetOfBool] at hor
    rw [hor]
    classical
    cases a <;> cases b <;> simp [unitSetOfBool, boolOfUnitSet, standardBoolInterpretation]
  · rename_i a b
    have himp := congrArg
      (fun J ↦ boolOfUnitSet (J.imp (unitSetOfBool a) (unitSetOfBool b))) hW
    change boolOfUnitSet (unitSetOfBool (I.imp (boolOfUnitSet (unitSetOfBool a))
      (boolOfUnitSet (unitSetOfBool b)))) =
      boolOfUnitSet ((unitSetOfBool a)ᶜ ∪ unitSetOfBool b) at himp
    rw [boolOfUnitSet_unitSetOfBool, boolOfUnitSet_unitSetOfBool,
      boolOfUnitSet_unitSetOfBool] at himp
    rw [himp]
    classical
    cases a <;> cases b <;> simp [unitSetOfBool, boolOfUnitSet, standardBoolInterpretation]

/-- Carnap categoricity for classical two-valued semantics over `ℕ`: any `BoolInterpretation`
consistent with `ClassicIntProvable (P := ℕ)` equals `standardBoolInterpretation`. -/
theorem carnapCategorical_bool (I : BoolInterpretation)
    (hI : I.ConsistentWith (ClassicIntProvable (P := ℕ))) :
    I = standardBoolInterpretation :=
  carnapCategorical_bool_of_three_vars ⟨0, 1, 2, by decide, by decide, by decide⟩ I hI

/-- Carnap categoricity for classical two-valued semantics over any infinite variable type
`[Infinite P]`. -/
theorem carnapCategorical_bool_infinite {P : Type*} [Infinite P] (I : BoolInterpretation)
    (hI : I.ConsistentWith (ClassicIntProvable (P := P))) :
    I = standardBoolInterpretation :=
  carnapCategorical_bool_of_three_vars (exists_three_distinct_of_infinite P) I hI

end ClassicalCategoricity

/-! ### Concrete Non-Vacuity Instantiations on Intended Domains -/

section ConcreteInstantiations

/-- Non-vacuous Kripke categoricity on the three-world fork poset `Order.ForkPoset`:
`standardKripkeInterpretation Order.ForkPoset` is the unique Kripke interpretation on
`Order.ForkPoset` consistent with `IntProvable (P := ℕ)`. -/
theorem forkPoset_kripke_categorical (I : KripkeInterpretation Order.ForkPoset)
    (hI : I.ConsistentWith (IntProvable (P := ℕ))) :
    I = standardKripkeInterpretation Order.ForkPoset :=
  carnapCategorical_kripke I hI

/-- Inhabitation check for `forkPoset_kripke_categorical`: `standardKripkeInterpretation`
on `Order.ForkPoset` satisfies the consistency hypothesis. -/
theorem forkPoset_standardKripke_consistent :
    (standardKripkeInterpretation Order.ForkPoset).ConsistentWith (IntProvable (P := ℕ)) :=
  standardKripkeInterpretation_consistentWith_intProvable ℕ Order.ForkPoset

/-- Non-vacuous Beth categoricity on the three-world fork poset `Order.ForkPoset`:
`standardBethInterpretation Order.ForkPoset` is the unique Beth interpretation on
`Order.ForkPoset` consistent with `IntProvable (P := ℕ)`. -/
theorem forkPoset_beth_categorical (I : BethInterpretation Order.ForkPoset)
    (hI : I.ConsistentWith (IntProvable (P := ℕ))) :
    I = standardBethInterpretation Order.ForkPoset :=
  carnapCategorical_beth I hI

/-- Inhabitation check for `forkPoset_beth_categorical`: `standardBethInterpretation` on
`Order.ForkPoset` satisfies the consistency hypothesis. -/
theorem forkPoset_standardBeth_consistent :
    (standardBethInterpretation Order.ForkPoset).ConsistentWith (IntProvable (P := ℕ)) :=
  standardBethInterpretation_consistentWith_intProvable ℕ Order.ForkPoset

/-- Non-vacuous Dragalin categoricity on `(Order.ForkPoset, bethDragalinFrame Order.ForkPoset)`:
`standardDragalinInterpretation (bethDragalinFrame Order.ForkPoset)` is the unique Dragalin
interpretation consistent with `IntProvable (P := ℕ)`. -/
theorem forkPoset_bethDragalin_categorical
    (I : DragalinInterpretation (bethDragalinFrame Order.ForkPoset))
    (hI : I.ConsistentWith (IntProvable (P := ℕ))) :
    I = standardDragalinInterpretation (bethDragalinFrame Order.ForkPoset) :=
  carnapCategorical_dragalin (bethDragalinFrame Order.ForkPoset) I hI

/-- Inhabitation check for `forkPoset_bethDragalin_categorical`. -/
theorem forkPoset_standardBethDragalin_consistent :
    (standardDragalinInterpretation (bethDragalinFrame Order.ForkPoset)).ConsistentWith
      (IntProvable (P := ℕ)) :=
  standardDragalinInterpretation_consistentWith_intProvable ℕ Order.ForkPoset
    (bethDragalinFrame Order.ForkPoset)

/-- Non-vacuous classical possible-worlds categoricity on `Fin 3`:
`standardClassicalWorldInterpretation (Fin 3)` is the unique classical possible-worlds
interpretation on `Fin 3` consistent with `ClassicIntProvable (P := ℕ)`. -/
theorem finThree_classicalWorld_categorical (I : ClassicalWorldInterpretation (Fin 3))
    (hI : I.ConsistentWith (ClassicIntProvable (P := ℕ))) :
    I = standardClassicalWorldInterpretation (Fin 3) :=
  carnapCategorical_classicalWorld I hI

/-- Inhabitation check for `finThree_classicalWorld_categorical`. -/
theorem finThree_standardClassicalWorld_consistent :
    (standardClassicalWorldInterpretation (Fin 3)).ConsistentWith
      (ClassicIntProvable (P := ℕ)) :=
  standardClassicalWorldInterpretation_consistentWith_classicIntProvable ℕ (Fin 3)

/-- Non-vacuous classical two-valued categoricity on `Bool`: `standardBoolInterpretation` is the
unique `BoolInterpretation` consistent with `ClassicIntProvable (P := ℕ)`. -/
theorem bool_categorical (I : BoolInterpretation)
    (hI : I.ConsistentWith (ClassicIntProvable (P := ℕ))) :
    I = standardBoolInterpretation :=
  carnapCategorical_bool I hI

/-- Inhabitation check for `bool_categorical`. -/
theorem bool_standard_consistent :
    standardBoolInterpretation.ConsistentWith (ClassicIntProvable (P := ℕ)) :=
  standardBoolInterpretation_consistentWith_classicIntProvable ℕ

end ConcreteInstantiations

end Papers.arxiv_2207_14705
