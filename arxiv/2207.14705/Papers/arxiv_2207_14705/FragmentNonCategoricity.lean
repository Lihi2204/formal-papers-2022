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

public import Papers.arxiv_2207_14705.FragmentSemantics
public import Papers.arxiv_2207_14705.NuclearSemantics

import Mathlib.Tactic.FinCases

/-!
# Kripke Categoricity of `⊢_∧` and Non-Categoricity of `⊢_∨` and `⊢_¬` (Section 5.2, Fact 5.2)

Formalization of the Kripke categoricity of `⊢_∧` and Fact 5.2 in Section 5.2 of Haotian Tong
and Dag Westerståhl, *"Carnap's problem for intuitionistic propositional logic"*
(`arXiv:2207.14705v3`), under standard Lean axioms:

1. **Conjunction fragment `⊢_∧`**:
   - Kripke categoricity (`AndKripkeInterpretation`, `standardAndKripkeInterpretation`,
     `carnapCategorical_kripke_and`): every Kripke interpretation of `L_∧` consistent with `⊢_∧`
     coincides with intersection.
2. **Disjunction fragment `⊢_∨`**:
   - Non-standardness vs Kripke atomic evaluation: formal counterexample
     `erratum_fact52_or_nucleus_counterexample` showing that `I(∨)(U, V) = j(U ∪ V)` under Kripke
     atomic evaluation (`I^{at} = id`) fails `p ∨ p ⊢_∨ p` for every non-identity nucleus `j ≠ ⊥`,
     alongside the nuclear-frame repair `nucleusOrEval_consistentWith` (where atoms evaluate to
     `j(v p)`).
   - Genuine Kripke countermodel `fin3OrKripkeInterpretation` on `Fin 3` (`0 < 1 < 2`) establishing
     `not_carnapCategorical_kripke_or`.
3. **Negation fragment `⊢_¬`**:
   - Normal form `¬^n p` (`FragFormula.negPow`, `FragFormula.toNegPow`), Hilbert calculus
     `NegHilbert` with `(R1)`, `(R2)`, `(R3)`, and repaired characterization `NegChar`
     (`fragProvable_neg_iff_negHilbert`, `fragProvable_neg_iff_negChar`).
   - Counterexample `erratum_negChar_counterexample` to the `m ≥ 2` omission of `p ⊢_¬ p` in (17).
   - 4-element poset `FourNegWorld` (`{0, 0', a, b}` with `0 < a` and `0' < b`) and non-standard
     interpretation `fourNegKripkeInterpretation` satisfying (19) and establishing
     `not_carnapCategorical_kripke_neg`.
-/

public section

namespace Papers.arxiv_2207_14705

/-! ### Kripke Categoricity of `⊢_∧` (Section 5.2) -/

section ConjunctionCategoricity

/-- Kripke interpretation of the conjunction fragment `L_∧` on a poset `X`. -/
@[ext]
structure AndKripkeInterpretation (X : Type*) [PartialOrder X] where
  /-- Interpretation of `∧` on upper sets of `X`. -/
  and : UpperSet X → UpperSet X → UpperSet X

namespace AndKripkeInterpretation

/-- Compositional evaluation of `φ : FragFormula P phiAnd` in `I : AndKripkeInterpretation X`. -/
@[expose]
def eval {P X : Type*} [PartialOrder X] (I : AndKripkeInterpretation X) (v : P → UpperSet X) :
    FragFormula P phiAnd → UpperSet X
  | .var p => v p
  | .and _ φ ψ => I.and (I.eval v φ) (I.eval v ψ)
  | .neg h _ | .or h _ _ | .imp h _ _ => False.elim (by simp [phiAnd] at h)

/-- Consistency of `I : AndKripkeInterpretation X` with a consequence relation on `L_∧`. -/
@[expose]
def ConsistentWith {P X : Type*} [PartialOrder X] (I : AndKripkeInterpretation X)
    (entails : Set (FragFormula P phiAnd) → FragFormula P phiAnd → Prop) : Prop :=
  ∀ (Γ : Set (FragFormula P phiAnd)) (φ : FragFormula P phiAnd), entails Γ φ →
    ∀ v : P → UpperSet X, (⋂ ψ ∈ Γ, (I.eval v ψ : Set X)) ⊆ (I.eval v φ : Set X)

end AndKripkeInterpretation

/-- Standard Kripke interpretation of `L_∧` on a poset `X`: `I(∧)(U, V) = U ∩ V`
(`U ⊔ V` in `UpperSet X`). -/
@[expose]
def standardAndKripkeInterpretation (X : Type*) [PartialOrder X] : AndKripkeInterpretation X where
  and := (· ⊔ ·)

/-- Carrier of `(standardAndKripkeInterpretation X).and U V` is `(U : Set X) ∩ (V : Set X)`. -/
@[simp]
lemma coe_standardAndKripkeInterpretation_and {X : Type*} [PartialOrder X] (U V : UpperSet X) :
    ((standardAndKripkeInterpretation X).and U V : Set X) = (U : Set X) ∩ (V : Set X) :=
  UpperSet.coe_sup U V

private lemma phiAnd_and' : phiAnd .and := rfl

/-- Kripke categoricity of `⊢_∧` over an arbitrary poset `X` and any variable type with at least
two distinct atoms `p ≠ q` (in particular `ℕ`): every `AndKripkeInterpretation X` consistent with
`⊢_∧` coincides with `standardAndKripkeInterpretation X`. -/
theorem carnapCategorical_kripke_and_of_nontrivial {P X : Type*} [PartialOrder X] [Nontrivial P]
    (I : AndKripkeInterpretation X)
    (hcons : I.ConsistentWith (FragProvable (Φ := phiAnd) (P := P))) :
    I = standardAndKripkeInterpretation X := by
  ext U V x
  classical
  obtain ⟨p, q, hpq⟩ := exists_pair_ne P
  let v : P → UpperSet X := fun r ↦ if r = p then U else V
  have hvp : v p = U := by simp [v]
  have hvq : v q = V := by simp [v, hpq.symm]
  let φpq : FragFormula P phiAnd := .and phiAnd_and' (.var p) (.var q)
  have h1 : FragProvable ({φpq} : Set (FragFormula P phiAnd)) (.var p) :=
    .and_elim_left phiAnd_and' (.hyp (Set.mem_singleton _))
  have h2 : FragProvable ({φpq} : Set (FragFormula P phiAnd)) (.var q) :=
    .and_elim_right phiAnd_and' (.hyp (Set.mem_singleton _))
  have h3 : FragProvable ({.var p, .var q} : Set (FragFormula P phiAnd)) φpq :=
    .and_intro phiAnd_and' (.hyp (Set.mem_insert _ _))
      (.hyp (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hs1 := hcons _ _ h1 v
  have hs2 := hcons _ _ h2 v
  have hs3 := hcons _ _ h3 v
  simp only [Set.mem_singleton_iff, Set.iInter_iInter_eq_left, AndKripkeInterpretation.eval,
    φpq, hvp, hvq] at hs1 hs2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.iInter_iInter_eq_or_left,
    Set.iInter_iInter_eq_left, AndKripkeInterpretation.eval, φpq, hvp, hvq] at hs3
  constructor
  · intro hx
    exact ⟨hs1 hx, hs2 hx⟩
  · intro hx
    exact hs3 hx

/-- Kripke categoricity of `⊢_∧` over `ℕ`. -/
theorem carnapCategorical_kripke_and {X : Type*} [PartialOrder X]
    (I : AndKripkeInterpretation X)
    (hcons : I.ConsistentWith (FragProvable (Φ := phiAnd) (P := ℕ))) :
    I = standardAndKripkeInterpretation X :=
  carnapCategorical_kripke_and_of_nontrivial I hcons

end ConjunctionCategoricity

/-! ### Fact 5.2 (Part 1): Kripke Non-Categoricity of `⊢_∨` -/

section DisjunctionNonCategoricity

/-- Kripke interpretation of the disjunction fragment `L_∨` on a poset `X`. -/
@[ext]
structure OrKripkeInterpretation (X : Type*) [PartialOrder X] where
  /-- Interpretation of `∨` on upper sets of `X`. -/
  or : UpperSet X → UpperSet X → UpperSet X

namespace OrKripkeInterpretation

/-- Compositional evaluation of `φ : FragFormula P phiOr` in `I : OrKripkeInterpretation X`. -/
@[expose]
def eval {P X : Type*} [PartialOrder X] (I : OrKripkeInterpretation X) (v : P → UpperSet X) :
    FragFormula P phiOr → UpperSet X
  | .var p => v p
  | .or _ φ ψ => I.or (I.eval v φ) (I.eval v ψ)
  | .neg h _ | .and h _ _ | .imp h _ _ => False.elim (by simp at h)

/-- Consistency of `I : OrKripkeInterpretation X` with a consequence relation on `L_∨`. -/
@[expose]
def ConsistentWith {P X : Type*} [PartialOrder X] (I : OrKripkeInterpretation X)
    (entails : Set (FragFormula P phiOr) → FragFormula P phiOr → Prop) : Prop :=
  ∀ (Γ : Set (FragFormula P phiOr)) (φ : FragFormula P phiOr), entails Γ φ →
    ∀ v : P → UpperSet X, (⋂ ψ ∈ Γ, (I.eval v ψ : Set X)) ⊆ (I.eval v φ : Set X)

end OrKripkeInterpretation

/-- Standard Kripke interpretation of `L_∨` on a poset `X`: `I(∨)(U, V) = U ∪ V`
(`U ⊓ V` in `UpperSet X`). -/
@[expose]
def standardOrKripkeInterpretation (X : Type*) [PartialOrder X] : OrKripkeInterpretation X where
  or := (· ⊓ ·)

/-- Carrier of `(standardOrKripkeInterpretation X).or U V` is `(U : Set X) ∪ (V : Set X)`. -/
@[simp]
lemma coe_standardOrKripkeInterpretation_or {X : Type*} [PartialOrder X] (U V : UpperSet X) :
    ((standardOrKripkeInterpretation X).or U V : Set X) = (U : Set X) ∪ (V : Set X) :=
  UpperSet.coe_inf U V

/-- Literal construction `I(∨)(U, V) = j(U ∪ V)` from Section 5.2 (Fact 5.2 proof outline). -/
@[expose]
def nucleusOrKripkeInterpretation {X : Type*} [PartialOrder X]
    (j : Nucleus (OrderDual (UpperSet X))) : OrKripkeInterpretation X where
  or U V := OrderDual.ofDual (j (OrderDual.toDual (U ⊓ V)))

private lemma phiOr_or' : phiOr .or := rfl

/-- Counterexample to the literal claim in Section 5.2 (Fact 5.2 proof outline): under Kripke
atomic evaluation (`⟦p⟧_v = v p`), for *every* non-identity nucleus `j ≠ ⊥`, the interpretation
`I(∨)(U, V) = j(U ∪ V)` fails `p ∨ p ⊢_∨ p` and is therefore *not* consistent with `⊢_∨`. -/
theorem erratum_fact52_or_nucleus_counterexample {X : Type*} [PartialOrder X]
    {j : Nucleus (OrderDual (UpperSet X))} (hj : j ≠ ⊥) :
    ¬ (nucleusOrKripkeInterpretation j).ConsistentWith
        (FragProvable (Φ := phiOr) (P := ℕ)) := by
  intro hcons
  have hex : ∃ U : UpperSet X, j (OrderDual.toDual U) ≠ OrderDual.toDual U := by
    by_contra hall
    push Not at hall
    exact hj (DFunLike.ext _ _ fun U ↦ hall (OrderDual.ofDual U))
  rcases hex with ⟨U, hU⟩
  have hsub : (U : Set X) ⊆
      ((OrderDual.ofDual (j (OrderDual.toDual U)) : UpperSet X) : Set X) := by
    have hle : OrderDual.toDual U ≤ j (OrderDual.toDual U) := j.le_apply
    exact hle
  have hne : (U : Set X) ≠
      ((OrderDual.ofDual (j (OrderDual.toDual U)) : UpperSet X) : Set X) := by
    intro h
    exact hU (OrderDual.ofDual_inj.mp (SetLike.coe_injective h.symm))
  have hprov : FragProvable
      ({FragFormula.or phiOr_or' (.var 0) (.var 0)} : Set (FragFormula ℕ phiOr)) (.var 0) :=
    orProvable_iff_exists_varSet_subset.mpr ⟨_, rfl, by simp⟩
  have hinc := hcons _ _ hprov (fun _ ↦ U)
  simp only [Set.mem_singleton_iff, Set.iInter_iInter_eq_left, OrKripkeInterpretation.eval,
    nucleusOrKripkeInterpretation, inf_idem] at hinc
  exact hne (Set.Subset.antisymm hsub hinc)

/-- Evaluation of `L_∨` on a nuclear frame `(X, j)` where atoms evaluate to `j(v p)` and
disjunction evaluates to `j(U ∪ V)`. -/
@[expose]
def nucleusOrEval {P X : Type*} [PartialOrder X] (j : Nucleus (OrderDual (UpperSet X)))
    (v : P → UpperSet X) : FragFormula P phiOr → j.toSublocale
  | .var p => fixedUpperSet j (v p)
  | .or _ φ ψ => nucleusOrEval j v φ ⊔ nucleusOrEval j v ψ
  | .neg h _ | .and h _ _ | .imp h _ _ => False.elim (by simp at h)

/-- Nuclear-frame consistency for `⊢_∨`: `nucleusOrEval j` is consistent with `⊢_∨` for every
nucleus `j`. -/
theorem nucleusOrEval_consistentWith {P X : Type*} [PartialOrder X]
    (j : Nucleus (OrderDual (UpperSet X))) {Γ : Set (FragFormula P phiOr)}
    {φ : FragFormula P phiOr} (hΓ : FragProvable Γ φ) (v : P → UpperSet X) :
    (⋂ ψ ∈ Γ, ((OrderDual.ofDual (nucleusOrEval j v ψ).val : UpperSet X) : Set X)) ⊆
      ((OrderDual.ofDual (nucleusOrEval j v φ).val : UpperSet X) : Set X) := by
  obtain ⟨ψ, hψΓ, hsub⟩ := orProvable_iff_exists_varSet_subset.mp hΓ
  refine Set.Subset.trans (Set.biInter_subset_of_mem hψΓ) ?_
  have hmono : ∀ {α β : FragFormula P phiOr}, α.varSet ⊆ β.varSet →
      nucleusOrEval j v α ≤ nucleusOrEval j v β := by
    intro α β hαβ
    induction α with
    | var p =>
      have hp : p ∈ β.varSet := hαβ (by simp)
      clear hαβ
      induction β with
      | var q =>
        simp only [FragFormula.varSet_var, Set.mem_singleton_iff] at hp
        subst hp; exact le_rfl
      | or _ β₁ β₂ ih₁ ih₂ =>
        rcases hp with h1 | h2
        · exact (ih₁ h1).trans le_sup_left
        · exact (ih₂ h2).trans le_sup_right
      | neg hc _ | and hc _ _ | imp hc _ _ => simp at hc
    | or _ α₁ α₂ ih₁ ih₂ =>
      exact sup_le (ih₁ (Set.Subset.trans Set.subset_union_left hαβ))
        (ih₂ (Set.Subset.trans Set.subset_union_right hαβ))
    | neg hc _ | and hc _ _ | imp hc _ _ => simp at hc
  exact hmono hsub

/-- Any `OrKripkeInterpretation X` whose `or` forms a `SemilatticeSup` on `UpperSet X` (ordered
by `U ≤_I V ↔ I.or U V = V`) and satisfies `U ∪ V ⊆ I.or U V` is consistent with `⊢_∨`. -/
theorem orKripkeInterpretation_consistentWith_of_semilattice {P X : Type*} [PartialOrder X]
    (I : OrKripkeInterpretation X)
    (h_idem : ∀ U, I.or U U = U)
    (h_trans : ∀ U V W, I.or U V = V → I.or V W = W → I.or U W = W)
    (h_comm : ∀ U V, I.or U V = I.or V U)
    (h_assoc : ∀ U V W, I.or (I.or U V) W = I.or U (I.or V W))
    (h_sub : ∀ U V : UpperSet X, (U : Set X) ∪ (V : Set X) ⊆ (I.or U V : Set X)) :
    I.ConsistentWith (FragProvable (Φ := phiOr) (P := P)) := by
  have hle_sup_left : ∀ U V : UpperSet X, I.or U (I.or U V) = I.or U V := fun U V ↦ by
    rw [← h_assoc, h_idem]
  have hle_sup_right : ∀ U V : UpperSet X, I.or V (I.or U V) = I.or U V := fun U V ↦ by
    rw [h_comm U V, ← h_assoc, h_idem]
  have hsup_le : ∀ U V W : UpperSet X, I.or U W = W → I.or V W = W →
      I.or (I.or U V) W = W := fun U V W hUW hVW ↦ by
    rw [h_assoc, hVW, hUW]
  intro Γ φ hΓ v x hx
  obtain ⟨ψ, hψΓ, hsub⟩ := orProvable_iff_exists_varSet_subset.mp hΓ
  have hmono : ∀ {α β : FragFormula P phiOr}, α.varSet ⊆ β.varSet →
      I.or (I.eval v α) (I.eval v β) = I.eval v β := by
    intro α β hαβ
    induction α with
    | var p =>
      have hp : p ∈ β.varSet := hαβ (by simp)
      clear hαβ
      induction β with
      | var q =>
        simp only [FragFormula.varSet_var, Set.mem_singleton_iff] at hp
        subst hp; exact h_idem _
      | or _ β₁ β₂ ih₁ ih₂ =>
        rcases hp with h1 | h2
        · exact h_trans _ _ _ (ih₁ h1) (hle_sup_left _ _)
        · exact h_trans _ _ _ (ih₂ h2) (hle_sup_right _ _)
      | neg hc _ | and hc _ _ | imp hc _ _ => simp at hc
    | or _ α₁ α₂ ih₁ ih₂ =>
      exact hsup_le _ _ _ (ih₁ (Set.Subset.trans Set.subset_union_left hαβ))
        (ih₂ (Set.Subset.trans Set.subset_union_right hαβ))
    | neg hc _ | and hc _ _ | imp hc _ _ => simp at hc
  have heq : I.or (I.eval v ψ) (I.eval v φ) = I.eval v φ := hmono hsub
  have hxψ : x ∈ (I.eval v ψ : Set X) := (Set.mem_iInter₂.mp hx) ψ hψΓ
  have hxU := h_sub (I.eval v ψ) (I.eval v φ) (Or.inl hxψ)
  rwa [heq] at hxU

private def fin3IsA (U : UpperSet (Fin 3)) : Prop :=
  (2 : Fin 3) ∈ U ∧ (1 : Fin 3) ∉ U ∧ (0 : Fin 3) ∉ U

private def fin3IsB (U : UpperSet (Fin 3)) : Prop :=
  (2 : Fin 3) ∈ U ∧ (1 : Fin 3) ∈ U ∧ (0 : Fin 3) ∉ U

/-- Non-standard Kripke interpretation on `Fin 3` (`0 < 1 < 2`) for `L_∨`: agrees with `U ∪ V`
except `or {2} {1, 2} = or {1, 2} {2} = Set.univ`. -/
noncomputable def fin3OrKripkeInterpretation : OrKripkeInterpretation (Fin 3) where
  or U V :=
    let _ := Classical.propDecidable
    if (fin3IsA U ∧ fin3IsB V) ∨ (fin3IsB U ∧ fin3IsA V) then ⊥ else U ⊓ V

private inductive Fin3Up : Type where
  | top | a | b | bot
  deriving DecidableEq

private def Fin3Up.toUpperSet : Fin3Up → UpperSet (Fin 3)
  | .top => ⊤
  | .a => UpperSet.Ici 2
  | .b => UpperSet.Ici 1
  | .bot => ⊥

private def Fin3Up.or4 : Fin3Up → Fin3Up → Fin3Up
  | .bot, _ | _, .bot => .bot
  | .top, y => y
  | x, .top => x
  | .a, .b | .b, .a => .bot
  | .a, .a => .a
  | .b, .b => .b

private lemma upperSet_fin3_eq_toUpperSet (U : UpperSet (Fin 3)) :
    ∃ x : Fin3Up, U = x.toUpperSet := by
  by_cases h0 : (0 : Fin 3) ∈ U
  · refine ⟨.bot, ?_⟩
    ext x
    simp only [Fin3Up.toUpperSet, SetLike.mem_coe, UpperSet.coe_bot, Set.mem_univ, iff_true]
    exact U.upper (by omega : (0 : Fin 3) ≤ x) h0
  · by_cases h1 : (1 : Fin 3) ∈ U
    · refine ⟨.b, ?_⟩
      ext x
      simp only [Fin3Up.toUpperSet, SetLike.mem_coe, UpperSet.coe_Ici, Set.mem_Ici]
      refine ⟨fun hx ↦ ?_, fun hx ↦ U.upper hx h1⟩
      fin_cases x <;> simp_all
    · by_cases h2 : (2 : Fin 3) ∈ U
      · refine ⟨.a, ?_⟩
        ext x
        simp only [Fin3Up.toUpperSet, SetLike.mem_coe, UpperSet.coe_Ici, Set.mem_Ici]
        refine ⟨fun hx ↦ ?_, fun hx ↦ U.upper hx h2⟩
        fin_cases x <;> simp_all
      · refine ⟨.top, ?_⟩
        ext x
        simp only [Fin3Up.toUpperSet, SetLike.mem_coe, UpperSet.coe_top,
          Set.mem_empty_iff_false, iff_false]
        fin_cases x <;> simp_all

private lemma fin3Or_toUpperSet (x y : Fin3Up) :
    fin3OrKripkeInterpretation.or x.toUpperSet y.toUpperSet = (x.or4 y).toUpperSet := by
  have hA_top : ¬ fin3IsA Fin3Up.top.toUpperSet := by simp [Fin3Up.toUpperSet, fin3IsA]
  have hA_a : fin3IsA Fin3Up.a.toUpperSet := by simp [Fin3Up.toUpperSet, fin3IsA]
  have hA_b : ¬ fin3IsA Fin3Up.b.toUpperSet := by simp [Fin3Up.toUpperSet, fin3IsA]
  have hA_bot : ¬ fin3IsA Fin3Up.bot.toUpperSet := by simp [Fin3Up.toUpperSet, fin3IsA]
  have hB_top : ¬ fin3IsB Fin3Up.top.toUpperSet := by simp [Fin3Up.toUpperSet, fin3IsB]
  have hB_a : ¬ fin3IsB Fin3Up.a.toUpperSet := by simp [Fin3Up.toUpperSet, fin3IsB]
  have hB_b : fin3IsB Fin3Up.b.toUpperSet := by simp [Fin3Up.toUpperSet, fin3IsB]
  have hB_bot : ¬ fin3IsB Fin3Up.bot.toUpperSet := by simp [Fin3Up.toUpperSet, fin3IsB]
  cases x <;> cases y <;>
    simp only [fin3OrKripkeInterpretation, Fin3Up.or4, hA_top, hA_a, hA_b, hA_bot,
      hB_top, hB_a, hB_b, hB_bot, and_self, and_true, and_false,
      or_self, or_true, or_false, ↓reduceIte] <;>
    (try rfl) <;>
    · ext w; fin_cases w <;> simp [Fin3Up.toUpperSet]

private lemma fin3Up_toUpperSet_injective : Function.Injective Fin3Up.toUpperSet := by
  intro x y hxy
  have h0 := congrArg (fun S : UpperSet (Fin 3) ↦ (0 : Fin 3) ∈ S) hxy
  have h1 := congrArg (fun S : UpperSet (Fin 3) ↦ (1 : Fin 3) ∈ S) hxy
  have h2 := congrArg (fun S : UpperSet (Fin 3) ↦ (2 : Fin 3) ∈ S) hxy
  cases x <;> cases y <;> simp [Fin3Up.toUpperSet, UpperSet.mem_Ici_iff] at h0 h1 h2 <;> rfl

/-- `fin3OrKripkeInterpretation` is consistent with `⊢_∨` yet differs from the standard Kripke
interpretation on `Fin 3`. -/
theorem fin3OrKripkeInterpretation_consistentWith {P : Type*} :
    fin3OrKripkeInterpretation.ConsistentWith (FragProvable (Φ := phiOr) (P := P)) := by
  have hor_idem : ∀ U, fin3OrKripkeInterpretation.or U U = U := by
    intro U
    obtain ⟨x, rfl⟩ := upperSet_fin3_eq_toUpperSet U
    rw [fin3Or_toUpperSet]
    exact congrArg Fin3Up.toUpperSet (by cases x <;> decide)
  have hor_comm : ∀ U V, fin3OrKripkeInterpretation.or U V = fin3OrKripkeInterpretation.or V U := by
    intro U V
    obtain ⟨x, rfl⟩ := upperSet_fin3_eq_toUpperSet U
    obtain ⟨y, rfl⟩ := upperSet_fin3_eq_toUpperSet V
    rw [fin3Or_toUpperSet, fin3Or_toUpperSet]
    exact congrArg Fin3Up.toUpperSet (by cases x <;> cases y <;> decide)
  have hor_assoc : ∀ U V W,
      fin3OrKripkeInterpretation.or (fin3OrKripkeInterpretation.or U V) W =
        fin3OrKripkeInterpretation.or U (fin3OrKripkeInterpretation.or V W) := by
    intro U V W
    obtain ⟨x, rfl⟩ := upperSet_fin3_eq_toUpperSet U
    obtain ⟨y, rfl⟩ := upperSet_fin3_eq_toUpperSet V
    obtain ⟨z, rfl⟩ := upperSet_fin3_eq_toUpperSet W
    simp only [fin3Or_toUpperSet]
    exact congrArg Fin3Up.toUpperSet (by cases x <;> cases y <;> cases z <;> decide)
  have hor_trans : ∀ U V W,
      fin3OrKripkeInterpretation.or U V = V →
        fin3OrKripkeInterpretation.or V W = W →
        fin3OrKripkeInterpretation.or U W = W := by
    intro U V W hUV hVW
    obtain ⟨x, rfl⟩ := upperSet_fin3_eq_toUpperSet U
    obtain ⟨y, rfl⟩ := upperSet_fin3_eq_toUpperSet V
    obtain ⟨z, rfl⟩ := upperSet_fin3_eq_toUpperSet W
    rw [fin3Or_toUpperSet] at hUV hVW ⊢
    have hUV' := fin3Up_toUpperSet_injective hUV
    have hVW' := fin3Up_toUpperSet_injective hVW
    exact congrArg Fin3Up.toUpperSet
      (by revert hUV' hVW'; cases x <;> cases y <;> cases z <;> decide)
  have hor_sub : ∀ U V : UpperSet (Fin 3),
      (U : Set (Fin 3)) ∪ (V : Set (Fin 3)) ⊆
        (fin3OrKripkeInterpretation.or U V : Set (Fin 3)) := by
    intro U V
    dsimp [fin3OrKripkeInterpretation]
    split_ifs
    · simp
    · exact le_rfl
  exact orKripkeInterpretation_consistentWith_of_semilattice fin3OrKripkeInterpretation
    hor_idem hor_trans hor_comm hor_assoc hor_sub

/-- Fact 5.2 (Part 1): `⊢_∨` is not Carnap categorical with respect to Kripke semantics. -/
theorem not_carnapCategorical_kripke_or :
    ∃ (X : Type) (_ : PartialOrder X) (I : OrKripkeInterpretation X),
      I.ConsistentWith (FragProvable (Φ := phiOr) (P := ℕ)) ∧
        I ≠ standardOrKripkeInterpretation X := by
  refine ⟨Fin 3, inferInstance, fin3OrKripkeInterpretation,
    fin3OrKripkeInterpretation_consistentWith, ?_⟩
  intro h
  have h1 := congrArg (fun I : OrKripkeInterpretation (Fin 3) ↦
    (0 : Fin 3) ∈ I.or (UpperSet.Ici 2) (UpperSet.Ici 1)) h
  have hA : fin3IsA (UpperSet.Ici 2) := by simp [fin3IsA]
  have hB : fin3IsB (UpperSet.Ici 1) := by simp [fin3IsB]
  simp [fin3OrKripkeInterpretation, standardOrKripkeInterpretation, hA, hB] at h1

end DisjunctionNonCategoricity

/-! ### Fact 5.2 (Part 2): `⊢_¬` Hilbert Characterization and Kripke Non-Categoricity -/

section NegationNonCategoricity

/-- Kripke interpretation of the negation fragment `L_¬` on a poset `X`. -/
@[ext]
structure NegKripkeInterpretation (X : Type*) [PartialOrder X] where
  /-- Interpretation of `¬` on upper sets of `X`. -/
  neg : UpperSet X → UpperSet X

namespace NegKripkeInterpretation

/-- Compositional evaluation of `φ : FragFormula P phiNeg` in `I : NegKripkeInterpretation X`. -/
@[expose]
def eval {P X : Type*} [PartialOrder X] (I : NegKripkeInterpretation X) (v : P → UpperSet X) :
    FragFormula P phiNeg → UpperSet X
  | .var p => v p
  | .neg _ φ => I.neg (I.eval v φ)
  | .and h _ _ | .or h _ _ | .imp h _ _ => False.elim (by simp at h)

/-- Consistency of `I : NegKripkeInterpretation X` with a consequence relation on `L_¬`. -/
@[expose]
def ConsistentWith {P X : Type*} [PartialOrder X] (I : NegKripkeInterpretation X)
    (entails : Set (FragFormula P phiNeg) → FragFormula P phiNeg → Prop) : Prop :=
  ∀ (Γ : Set (FragFormula P phiNeg)) (φ : FragFormula P phiNeg), entails Γ φ →
    ∀ v : P → UpperSet X, (⋂ ψ ∈ Γ, (I.eval v ψ : Set X)) ⊆ (I.eval v φ : Set X)

end NegKripkeInterpretation

/-- Standard Kripke negation on upper sets of a poset `X`: `{x | ∀ y ≥ x, y ∉ U}`. -/
@[expose]
def upperSetKripkeNeg {X : Type*} [PartialOrder X] (U : UpperSet X) : UpperSet X :=
  ⟨{x : X | ∀ y, x ≤ y → y ∉ U}, fun _ _ hle hx y hy ↦ hx y (hle.trans hy)⟩

/-- Membership characterization for `upperSetKripkeNeg`. -/
lemma mem_upperSetKripkeNeg {X : Type*} [PartialOrder X] (U : UpperSet X) (x : X) :
    x ∈ upperSetKripkeNeg U ↔ ∀ y, x ≤ y → y ∉ U :=
  Iff.rfl

/-- Standard Kripke interpretation of `L_¬` on a poset `X`: `I(¬)(U) = {x | ∀ y ≥ x, y ∉ U}`. -/
@[expose]
def standardNegKripkeInterpretation (X : Type*) [PartialOrder X] : NegKripkeInterpretation X where
  neg U := upperSetKripkeNeg U

lemma phiNeg_neg : phiNeg .neg := rfl

/-- Normal form `¬^n p` in `L_¬`. -/
@[expose]
def FragFormula.negPow {P : Type*} : ℕ → P → FragFormula P phiNeg
  | 0, p => .var p
  | n + 1, p => .neg phiNeg_neg (FragFormula.negPow n p)

/-- Decompose a formula in `L_¬` into `(n, p)` representing `¬^n p`. -/
@[expose]
def FragFormula.toNegPow {P : Type*} : FragFormula P phiNeg → ℕ × P
  | .var p => (0, p)
  | .neg _ φ => let r := φ.toNegPow; (r.1 + 1, r.2)
  | .and h _ _ | .or h _ _ | .imp h _ _ => False.elim (by simp at h)

/-- Every `φ : FragFormula P phiNeg` equals `negPow φ.toNegPow.1 φ.toNegPow.2`. -/
@[simp]
lemma FragFormula.negPow_toNegPow {P : Type*} (φ : FragFormula P phiNeg) :
    FragFormula.negPow φ.toNegPow.1 φ.toNegPow.2 = φ := by
  induction φ with
  | var _ => rfl
  | neg _ φ ih => simp [FragFormula.toNegPow, FragFormula.negPow, ih]
  | and hc _ _ | or hc _ _ | imp hc _ _ => simp at hc

/-- `toNegPow (negPow n p) = (n, p)`. -/
@[simp]
lemma FragFormula.toNegPow_negPow {P : Type*} (n : ℕ) (p : P) :
    (FragFormula.negPow n p).toNegPow = (n, p) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [FragFormula.negPow, FragFormula.toNegPow, ih]

/-- Hilbert calculus for `⊢_¬` with rules (R1) `φ ⊢ ¬¬φ`, (R2) `¬¬¬φ ⊢ ¬φ`, (R3) `φ, ¬φ ⊢ ψ`
(Section 5.2, Fact 5.2 proof). -/
inductive NegHilbert {P : Type*} :
    Set (FragFormula P phiNeg) → FragFormula P phiNeg → Prop where
  /-- Hypothesis rule `φ ∈ Γ → Γ ⊢ φ`. -/
  | hyp {Γ φ} : φ ∈ Γ → NegHilbert Γ φ
  /-- Rule (R1): `Γ ⊢ φ → Γ ⊢ ¬¬φ`. -/
  | r1 {Γ φ} : NegHilbert Γ φ → NegHilbert Γ (.neg phiNeg_neg (.neg phiNeg_neg φ))
  /-- Rule (R2): `Γ ⊢ ¬¬¬φ → Γ ⊢ ¬φ`. -/
  | r2 {Γ φ} :
      NegHilbert Γ (.neg phiNeg_neg (.neg phiNeg_neg (.neg phiNeg_neg φ))) →
        NegHilbert Γ (.neg phiNeg_neg φ)
  /-- Rule (R3): `Γ ⊢ ψ` and `Γ ⊢ ¬ψ` imply `Γ ⊢ φ`. -/
  | r3 {Γ φ ψ} : NegHilbert Γ ψ → NegHilbert Γ (.neg phiNeg_neg ψ) → NegHilbert Γ φ

private lemma NegHilbert.mono {P : Type*} {Γ Δ : Set (FragFormula P phiNeg)}
    {φ : FragFormula P phiNeg} (hsub : Γ ⊆ Δ) (h : NegHilbert Γ φ) : NegHilbert Δ φ := by
  induction h with
  | hyp hmem => exact .hyp (hsub hmem)
  | r1 _ ih => exact .r1 ih
  | r2 _ ih => exact .r2 ih
  | r3 _ _ ih₁ ih₂ => exact .r3 ih₁ ih₂

/-- A set of `L_¬` formulas is contradictory if it contains `¬^{n₁} p` and `¬^{n₂} p` with
`n₁ % 2 ≠ n₂ % 2` (i.e. `|n₁ - n₂|` odd). -/
@[expose]
def NegContradictory {P : Type*} (Γ : Set (FragFormula P phiNeg)) : Prop :=
  ∃ (n₁ n₂ : ℕ) (p : P),
    FragFormula.negPow n₁ p ∈ Γ ∧ FragFormula.negPow n₂ p ∈ Γ ∧ n₁ % 2 ≠ n₂ % 2

/-- Repaired characterization (17) of `Γ ⊢_¬ φ`: either `Γ` is contradictory, or `φ = ¬^m q` is
matched by some `¬^n q ∈ Γ` with `n ≡ m (mod 2)` and `(m = 0 → n = 0)` (including `n = m = 0`). -/
@[expose]
def NegChar {P : Type*} (Γ : Set (FragFormula P phiNeg)) (φ : FragFormula P phiNeg) : Prop :=
  NegContradictory Γ ∨
    ∃ n : ℕ, FragFormula.negPow n φ.toNegPow.2 ∈ Γ ∧
      n % 2 = φ.toNegPow.1 % 2 ∧ (φ.toNegPow.1 = 0 → n = 0)

/-- Counterexample to the literal `m ≥ 2` clause in equation (17) (`Carnap_s_Problem_for_IL.tex`):
`p ⊢_¬ p` holds in `⊢_¬`, whereas `{p}` is not contradictory and `m = 0 < 2`. -/
theorem erratum_negChar_counterexample :
    let Γ : Set (FragFormula ℕ phiNeg) := {.var 0}
    let φ : FragFormula ℕ phiNeg := .var 0
    FragProvable Γ φ ∧
      ¬ (NegContradictory Γ ∨
        ∃ n : ℕ, FragFormula.negPow n φ.toNegPow.2 ∈ Γ ∧
          ((n % 2 = 1 ∧ φ.toNegPow.1 % 2 = 1) ∨
            (n % 2 = 0 ∧ φ.toNegPow.1 % 2 = 0 ∧ 2 ≤ φ.toNegPow.1))) := by
  refine ⟨.hyp (by simp), ?_⟩
  rintro (⟨n₁, n₂, p, h1, h2, hne⟩ | ⟨n, hn, hpar⟩)
  · simp only [Set.mem_singleton_iff] at h1 h2
    have h1' := congrArg FragFormula.toNegPow h1
    have h2' := congrArg FragFormula.toNegPow h2
    simp only [FragFormula.toNegPow_negPow, FragFormula.toNegPow, Prod.mk.injEq] at h1' h2'
    omega
  · simp only [FragFormula.toNegPow, Nat.zero_mod] at hpar
    omega

private lemma negHilbert_raise {P : Type*} {Γ : Set (FragFormula P phiNeg)} {p : P} {a : ℕ} :
    ∀ k : ℕ, NegHilbert Γ (FragFormula.negPow a p) →
      NegHilbert Γ (FragFormula.negPow (a + 2 * k) p)
  | 0, h => h
  | k + 1, h => by
    simpa [Nat.mul_succ, Nat.add_assoc, FragFormula.negPow] using
      NegHilbert.r1 (negHilbert_raise k h)

private lemma negHilbert_reduce_odd {P : Type*} {Γ : Set (FragFormula P phiNeg)} {p : P} :
    ∀ k : ℕ, NegHilbert Γ (FragFormula.negPow (2 * k + 1) p) →
      NegHilbert Γ (FragFormula.negPow 1 p)
  | 0, h => h
  | k + 1, h =>
    negHilbert_reduce_odd k
      (NegHilbert.r2 (φ := FragFormula.negPow (2 * k) p)
        (by simpa [Nat.mul_succ, Nat.add_assoc, FragFormula.negPow] using h))

private lemma negHilbert_reduce_even {P : Type*} {Γ : Set (FragFormula P phiNeg)} {p : P} :
    ∀ k : ℕ, NegHilbert Γ (FragFormula.negPow (2 * (k + 1)) p) →
      NegHilbert Γ (FragFormula.negPow 2 p)
  | 0, h => h
  | k + 1, h =>
    negHilbert_reduce_even k
      (NegHilbert.r2 (φ := FragFormula.negPow (2 * k + 1) p)
        (by simpa [Nat.mul_succ, Nat.add_assoc, FragFormula.negPow] using h))

private lemma negHilbert_to_fragProvable {P : Type*}
    {Γ : Set (FragFormula P phiNeg)} {φ : FragFormula P phiNeg}
    (h : NegHilbert Γ φ) : FragProvable Γ φ := by
  induction h with
  | hyp hmem => exact .hyp hmem
  | @r1 α _ ih =>
    exact .neg_intro phiNeg_neg (ψ := α) (ih.mono (Set.subset_insert _ _)) (.hyp (by simp))
  | @r2 α _ ih =>
    exact .neg_intro phiNeg_neg (ψ := .neg phiNeg_neg (.neg phiNeg_neg α))
      (.neg_intro phiNeg_neg (ψ := α)
        (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        (.hyp (Set.mem_insert _ _)))
      (ih.mono (Set.subset_insert _ _))
  | r3 _ _ ih₁ ih₂ => exact .neg_elim phiNeg_neg ih₁ ih₂

private lemma fragProvable_to_negChar {P : Type*}
    {Γ : Set (FragFormula P phiNeg)} {φ : FragFormula P phiNeg}
    (h : FragProvable Γ φ) : NegChar Γ φ := by
  induction h with
  | @hyp Γ ψ hmem =>
    right
    refine ⟨ψ.toNegPow.1, ?_, rfl, fun h0 ↦ h0⟩
    simpa [FragFormula.negPow_toNegPow] using hmem
  | @neg_elim Γ φ ψ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with hcon | ⟨n₁, hn₁, hp₁, _⟩
    · exact Or.inl hcon
    · rcases ih₂ with hcon | ⟨n₂, hn₂, hp₂, _⟩
      · exact Or.inl hcon
      · left
        refine ⟨n₁, n₂, ψ.toNegPow.2, hn₁, ?_, ?_⟩
        · simpa [FragFormula.toNegPow] using hn₂
        · simp only [FragFormula.toNegPow] at hp₂
          omega
  | @neg_intro Γ α ψ _ _ _ ih₁ ih₂ =>
    have hcon_ins : NegContradictory (insert α Γ) := by
      rcases ih₁ with hcon | ⟨n₁, hn₁, hp₁, _⟩
      · exact hcon
      · rcases ih₂ with hcon | ⟨n₂, hn₂, hp₂, _⟩
        · exact hcon
        · refine ⟨n₁, n₂, ψ.toNegPow.2, hn₁, ?_, ?_⟩
          · simpa [FragFormula.toNegPow] using hn₂
          · simp only [FragFormula.toNegPow] at hp₂
            omega
    rcases hcon_ins with ⟨n₁, n₂, p, h1, h2, hne⟩
    rcases Set.mem_insert_iff.mp h1 with h1eq | h1Γ
    · rcases Set.mem_insert_iff.mp h2 with h2eq | h2Γ
      · have h12 : FragFormula.negPow n₁ p = FragFormula.negPow n₂ p := h1eq.trans h2eq.symm
        have hinj := congrArg FragFormula.toNegPow h12
        simp only [FragFormula.toNegPow_negPow, Prod.mk.injEq] at hinj
        omega
      · right
        have h1' := congrArg FragFormula.toNegPow h1eq
        simp only [FragFormula.toNegPow_negPow] at h1'
        refine ⟨n₂, ?_, ?_, ?_⟩
        · simpa [FragFormula.toNegPow, ← h1'] using h2Γ
        · simp only [FragFormula.toNegPow, ← h1']; omega
        · simp [FragFormula.toNegPow]
    · rcases Set.mem_insert_iff.mp h2 with h2eq | h2Γ
      · right
        have h2' := congrArg FragFormula.toNegPow h2eq
        simp only [FragFormula.toNegPow_negPow] at h2'
        refine ⟨n₁, ?_, ?_, ?_⟩
        · simpa [FragFormula.toNegPow, ← h2'] using h1Γ
        · simp only [FragFormula.toNegPow, ← h2']; omega
        · simp [FragFormula.toNegPow]
      · exact Or.inl ⟨n₁, n₂, p, h1Γ, h2Γ, hne⟩
  | and_intro hc | and_elim_left hc | and_elim_right hc
  | or_intro_left hc | or_intro_right hc | or_elim hc | imp_intro hc | imp_elim hc =>
    simp at hc

private lemma negChar_to_negHilbert {P : Type*}
    {Γ : Set (FragFormula P phiNeg)} {φ : FragFormula P phiNeg}
    (h : NegChar Γ φ) : NegHilbert Γ φ := by
  rcases h with ⟨n₁, n₂, p, h1, h2, hne⟩ | ⟨n, hn, hpar, hzero⟩
  · rcases Nat.lt_trichotomy n₁ n₂ with hlt | heq | hgt
    · obtain ⟨k, hk⟩ : ∃ k, n₂ = n₁ + 2 * k + 1 := ⟨(n₂ - n₁ - 1) / 2, by omega⟩
      have ha : NegHilbert Γ (FragFormula.negPow (n₁ + 2 * k) p) :=
        negHilbert_raise k (.hyp h1)
      have hb : NegHilbert Γ (.neg phiNeg_neg (FragFormula.negPow (n₁ + 2 * k) p)) := by
        rw [hk, FragFormula.negPow] at h2
        exact NegHilbert.hyp h2
      exact .r3 ha hb
    · omega
    · obtain ⟨k, hk⟩ : ∃ k, n₁ = n₂ + 2 * k + 1 := ⟨(n₁ - n₂ - 1) / 2, by omega⟩
      have ha : NegHilbert Γ (FragFormula.negPow (n₂ + 2 * k) p) :=
        negHilbert_raise k (.hyp h2)
      have hb : NegHilbert Γ (.neg phiNeg_neg (FragFormula.negPow (n₂ + 2 * k) p)) := by
        rw [hk, FragFormula.negPow] at h1
        exact NegHilbert.hyp h1
      exact .r3 ha hb
  · rw [← φ.negPow_toNegPow]
    set m := φ.toNegPow.1
    set q := φ.toNegPow.2
    by_cases hm0 : m = 0
    · have hn0 := hzero hm0
      rw [hn0] at hn
      rw [hm0]
      exact .hyp hn
    · by_cases hmod : m % 2 = 1
      · have hn_odd : n % 2 = 1 := by omega
        obtain ⟨kn, hkn⟩ : ∃ kn, n = 2 * kn + 1 := ⟨n / 2, by omega⟩
        obtain ⟨km, hkm⟩ : ∃ km, m = 2 * km + 1 := ⟨m / 2, by omega⟩
        have h1 : NegHilbert Γ (FragFormula.negPow 1 q) :=
          negHilbert_reduce_odd kn (hkn ▸ .hyp hn)
        have hm : NegHilbert Γ (FragFormula.negPow (1 + 2 * km) q) :=
          negHilbert_raise km h1
        simpa [hkm, Nat.add_comm] using hm
      · have hn_even : n % 2 = 0 := by omega
        have hm2 : 2 ≤ m := by omega
        obtain ⟨km, hkm⟩ : ∃ km, m = 2 + 2 * km := ⟨(m - 2) / 2, by omega⟩
        rcases Nat.eq_zero_or_pos n with rfl | hn_pos
        · have hm : NegHilbert Γ (FragFormula.negPow (0 + 2 * (km + 1)) q) :=
            negHilbert_raise (km + 1) (.hyp hn)
          simpa [hkm, Nat.mul_succ, Nat.add_assoc, Nat.add_comm] using hm
        · obtain ⟨kn, hkn⟩ : ∃ kn, n = 2 * (kn + 1) := ⟨n / 2 - 1, by omega⟩
          have h2 : NegHilbert Γ (FragFormula.negPow 2 q) :=
            negHilbert_reduce_even kn (hkn ▸ .hyp hn)
          have hm : NegHilbert Γ (FragFormula.negPow (2 + 2 * km) q) :=
            negHilbert_raise km h2
          simpa [hkm] using hm

/-- Equivalence of natural deduction `⊢_¬` and the Hilbert calculus `{(R1), (R2), (R3)}`
(Section 5.2, Fact 5.2 proof). -/
theorem fragProvable_neg_iff_negHilbert {P : Type*}
    {Γ : Set (FragFormula P phiNeg)} {φ : FragFormula P phiNeg} :
    FragProvable Γ φ ↔ NegHilbert Γ φ :=
  ⟨fun h ↦ negChar_to_negHilbert (fragProvable_to_negChar h), negHilbert_to_fragProvable⟩

/-- Equivalence of natural deduction `⊢_¬` and the repaired characterization `NegChar`
(Section 5.2, Fact 5.2 proof). -/
theorem fragProvable_neg_iff_negChar {P : Type*}
    {Γ : Set (FragFormula P phiNeg)} {φ : FragFormula P phiNeg} :
    FragProvable Γ φ ↔ NegChar Γ φ :=
  ⟨fragProvable_to_negChar, fun h ↦ negHilbert_to_fragProvable (negChar_to_negHilbert h)⟩

/-- Four-element poset `{0, 0', a, b}` with `0 < a` and `0' < b` (Section 5.2, eq. (18)). -/
inductive FourNegWorld : Type where
  | z0 : FourNegWorld
  | z0' : FourNegWorld
  | a : FourNegWorld
  | b : FourNegWorld
  deriving DecidableEq

/-- Partial order on `FourNegWorld` with `z0 < a` and `z0' < b`. -/
@[instance_reducible]
instance FourNegWorld.instPartialOrder : PartialOrder FourNegWorld where
  le x y := x = y ∨ (x = .z0 ∧ y = .a) ∨ (x = .z0' ∧ y = .b)
  le_refl _ := Or.inl rfl
  le_trans x y z hxy hyz := by
    cases x <;> cases y <;> cases z <;> simp_all
  le_antisymm x y hxy hyx := by
    cases x <;> cases y <;> simp_all

private instance FourNegWorld.instDecidableLE :
    DecidableRel (· ≤ · : FourNegWorld → FourNegWorld → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x = y ∨ (x = .z0 ∧ y = .a) ∨ (x = .z0' ∧ y = .b)))

private def fourIsSingletonA (U : UpperSet FourNegWorld) : Prop :=
  FourNegWorld.a ∈ U ∧ FourNegWorld.b ∉ U ∧ FourNegWorld.z0 ∉ U ∧ FourNegWorld.z0' ∉ U

private def fourIsSingletonB (U : UpperSet FourNegWorld) : Prop :=
  FourNegWorld.b ∈ U ∧ FourNegWorld.a ∉ U ∧ FourNegWorld.z0 ∉ U ∧ FourNegWorld.z0' ∉ U

/-- Non-standard Kripke negation interpretation on `FourNegWorld` (Section 5.2, eq. (18)):
agrees with `I_st(¬)(U)` except `N({a}) = {b}` and `N({b}) = {a}`. -/
noncomputable def fourNegKripkeInterpretation : NegKripkeInterpretation FourNegWorld where
  neg U :=
    let _ := Classical.propDecidable
    if fourIsSingletonA U then UpperSet.Ici .b
    else if fourIsSingletonB U then UpperSet.Ici .a
    else upperSetKripkeNeg U

private lemma forall_fourNeg (P : FourNegWorld → Prop) :
    (∀ y : FourNegWorld, P y) ↔ P .z0 ∧ P .z0' ∧ P .a ∧ P .b :=
  ⟨fun h ↦ ⟨h _, h _, h _, h _⟩, fun ⟨h1, h2, h3, h4⟩ y ↦ by cases y <;> assumption⟩

private lemma fourNeg_upperSet_cases (U : UpperSet FourNegWorld) :
    U = ⊤ ∨ U = ⊥ ∨ U = UpperSet.Ici .a ∨ U = UpperSet.Ici .z0 ∨
      U = UpperSet.Ici .b ∨ U = UpperSet.Ici .z0' ∨
      U = UpperSet.Ici .a ⊓ UpperSet.Ici .b ∨
      U = UpperSet.Ici .z0 ⊓ UpperSet.Ici .b ∨
      U = UpperSet.Ici .a ⊓ UpperSet.Ici .z0' := by
  have hmem : ∀ x y : FourNegWorld, x ≤ y → x ∈ U → y ∈ U := fun _ _ hle hx ↦ U.upper hle hx
  have hz0a : FourNegWorld.z0 ≤ FourNegWorld.a := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have hz0'b : FourNegWorld.z0' ≤ FourNegWorld.b := Or.inr (Or.inr ⟨rfl, rfl⟩)
  by_cases ha : FourNegWorld.a ∈ U <;> by_cases hb : FourNegWorld.b ∈ U <;>
    by_cases hz0 : FourNegWorld.z0 ∈ U <;> by_cases hz0' : FourNegWorld.z0' ∈ U
  · right; left; ext w; cases w <;> simp [ha, hb, hz0, hz0']
  · right; right; right; right; right; right; right; left
    ext w; cases w <;>
      simp only [ha, hb, hz0, hz0', SetLike.mem_coe, UpperSet.coe_inf, UpperSet.coe_Ici,
        Set.mem_union, Set.mem_Ici] <;> decide
  · right; right; right; right; right; right; right; right
    ext w; cases w <;>
      simp only [ha, hb, hz0, hz0', SetLike.mem_coe, UpperSet.coe_inf, UpperSet.coe_Ici,
        Set.mem_union, Set.mem_Ici] <;> decide
  · right; right; right; right; right; right; left
    ext w; cases w <;>
      simp only [ha, hb, hz0, hz0', SetLike.mem_coe, UpperSet.coe_inf, UpperSet.coe_Ici,
        Set.mem_union, Set.mem_Ici] <;> decide
  · exact absurd (hmem _ _ hz0'b hz0') hb
  · right; right; right; left
    ext w; cases w <;>
      simp only [ha, hb, hz0, hz0', SetLike.mem_coe, UpperSet.coe_Ici, Set.mem_Ici] <;> decide
  · exact absurd (hmem _ _ hz0'b hz0') hb
  · right; right; left
    ext w; cases w <;>
      simp only [ha, hb, hz0, hz0', SetLike.mem_coe, UpperSet.coe_Ici, Set.mem_Ici] <;> decide
  · exact absurd (hmem _ _ hz0a hz0) ha
  · exact absurd (hmem _ _ hz0a hz0) ha
  · right; right; right; right; right; left
    ext w; cases w <;>
      simp only [ha, hb, hz0, hz0', SetLike.mem_coe, UpperSet.coe_Ici, Set.mem_Ici] <;> decide
  · right; right; right; right; left
    ext w; cases w <;>
      simp only [ha, hb, hz0, hz0', SetLike.mem_coe, UpperSet.coe_Ici, Set.mem_Ici] <;> decide
  · exact absurd (hmem _ _ hz0a hz0) ha
  · exact absurd (hmem _ _ hz0a hz0) ha
  · exact absurd (hmem _ _ hz0'b hz0') hb
  · left; ext w; cases w <;> simp [ha, hb, hz0, hz0']

private lemma fourNeg_laws (U : UpperSet FourNegWorld) :
    (U : Set FourNegWorld) ⊆
        (fourNegKripkeInterpretation.neg (fourNegKripkeInterpretation.neg U) :
          Set FourNegWorld) ∧
      (fourNegKripkeInterpretation.neg
          (fourNegKripkeInterpretation.neg (fourNegKripkeInterpretation.neg U)) :
          Set FourNegWorld) ⊆
        (fourNegKripkeInterpretation.neg U : Set FourNegWorld) ∧
      (U : Set FourNegWorld) ∩ (fourNegKripkeInterpretation.neg U : Set FourNegWorld) = ∅ := by
  have hn_top : fourNegKripkeInterpretation.neg ⊤ = ⊥ := by
    have hA : ¬ fourIsSingletonA (⊤ : UpperSet FourNegWorld) := by simp [fourIsSingletonA]
    have hB : ¬ fourIsSingletonB (⊤ : UpperSet FourNegWorld) := by simp [fourIsSingletonB]
    ext w
    simp [fourNegKripkeInterpretation, hA, hB, mem_upperSetKripkeNeg]
  have hn_bot : fourNegKripkeInterpretation.neg ⊥ = ⊤ := by
    have hA : ¬ fourIsSingletonA (⊥ : UpperSet FourNegWorld) := by simp [fourIsSingletonA]
    have hB : ¬ fourIsSingletonB (⊥ : UpperSet FourNegWorld) := by simp [fourIsSingletonB]
    ext w
    simp only [fourNegKripkeInterpretation, hA, hB, ↓reduceIte, SetLike.mem_coe,
      mem_upperSetKripkeNeg, UpperSet.coe_top, Set.mem_empty_iff_false, iff_false, not_forall,
      not_not]
    exact ⟨w, le_rfl, UpperSet.mem_bot⟩
  have hn_a : fourNegKripkeInterpretation.neg (UpperSet.Ici .a) = UpperSet.Ici .b := by
    have hA : fourIsSingletonA (UpperSet.Ici .a) := by
      simp only [fourIsSingletonA, UpperSet.mem_Ici_iff]; decide
    simp [fourNegKripkeInterpretation, hA]
  have hn_b : fourNegKripkeInterpretation.neg (UpperSet.Ici .b) = UpperSet.Ici .a := by
    have hA : ¬ fourIsSingletonA (UpperSet.Ici .b) := by simp [fourIsSingletonA]
    have hB : fourIsSingletonB (UpperSet.Ici .b) := by
      simp only [fourIsSingletonB, UpperSet.mem_Ici_iff]; decide
    simp [fourNegKripkeInterpretation, hA, hB]
  have hn_z0 : fourNegKripkeInterpretation.neg (UpperSet.Ici .z0) = UpperSet.Ici .z0' := by
    have hA : ¬ fourIsSingletonA (UpperSet.Ici .z0) := by simp [fourIsSingletonA]
    have hB : ¬ fourIsSingletonB (UpperSet.Ici .z0) := by simp [fourIsSingletonB]
    ext w
    simp only [fourNegKripkeInterpretation, hA, hB, ↓reduceIte, SetLike.mem_coe,
      mem_upperSetKripkeNeg, UpperSet.mem_Ici_iff, forall_fourNeg]
    cases w <;> decide
  have hn_z0' : fourNegKripkeInterpretation.neg (UpperSet.Ici .z0') = UpperSet.Ici .z0 := by
    have hA : ¬ fourIsSingletonA (UpperSet.Ici .z0') := by simp [fourIsSingletonA]
    have hB : ¬ fourIsSingletonB (UpperSet.Ici .z0') := by simp [fourIsSingletonB]
    ext w
    simp only [fourNegKripkeInterpretation, hA, hB, ↓reduceIte, SetLike.mem_coe,
      mem_upperSetKripkeNeg, UpperSet.mem_Ici_iff, forall_fourNeg]
    cases w <;> decide
  have hneg_top_of_dense : ∀ V : UpperSet FourNegWorld,
      ¬ fourIsSingletonA V → ¬ fourIsSingletonB V →
      (∀ w : FourNegWorld, ∃ y, w ≤ y ∧ y ∈ V) →
      fourNegKripkeInterpretation.neg V = ⊤ := by
    intro V hA hB hd
    ext w
    simp only [fourNegKripkeInterpretation, hA, hB, ↓reduceIte, SetLike.mem_coe,
      mem_upperSetKripkeNeg, UpperSet.coe_top, Set.mem_empty_iff_false, iff_false, not_forall,
      not_not]
    obtain ⟨y, hy1, hy2⟩ := hd w
    exact ⟨y, hy1, hy2⟩
  have hn_ab : fourNegKripkeInterpretation.neg (UpperSet.Ici .a ⊓ UpperSet.Ici .b) = ⊤ := by
    apply hneg_top_of_dense
    · simp [fourIsSingletonA]
    · simp [fourIsSingletonB]
    · intro w
      change ∃ y, w ≤ y ∧ (FourNegWorld.a ≤ y ∨ FourNegWorld.b ≤ y)
      cases w
      · exact ⟨.a, by decide, Or.inl (by decide)⟩
      · exact ⟨.b, by decide, Or.inr (by decide)⟩
      · exact ⟨.a, by decide, Or.inl (by decide)⟩
      · exact ⟨.b, by decide, Or.inr (by decide)⟩
  have hn_z0b : fourNegKripkeInterpretation.neg (UpperSet.Ici .z0 ⊓ UpperSet.Ici .b) = ⊤ := by
    apply hneg_top_of_dense
    · simp [fourIsSingletonA]
    · simp [fourIsSingletonB]
    · intro w
      change ∃ y, w ≤ y ∧ (FourNegWorld.z0 ≤ y ∨ FourNegWorld.b ≤ y)
      cases w
      · exact ⟨.z0, by decide, Or.inl (by decide)⟩
      · exact ⟨.b, by decide, Or.inr (by decide)⟩
      · exact ⟨.a, by decide, Or.inl (by decide)⟩
      · exact ⟨.b, by decide, Or.inr (by decide)⟩
  have hn_az0' : fourNegKripkeInterpretation.neg (UpperSet.Ici .a ⊓ UpperSet.Ici .z0') = ⊤ := by
    apply hneg_top_of_dense
    · simp [fourIsSingletonA]
    · simp [fourIsSingletonB]
    · intro w
      change ∃ y, w ≤ y ∧ (FourNegWorld.a ≤ y ∨ FourNegWorld.z0' ≤ y)
      cases w
      · exact ⟨.a, by decide, Or.inl (by decide)⟩
      · exact ⟨.z0', by decide, Or.inr (by decide)⟩
      · exact ⟨.a, by decide, Or.inl (by decide)⟩
      · exact ⟨.b, by decide, Or.inr (by decide)⟩
  rcases fourNeg_upperSet_cases U with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by simp [hn_top, hn_bot], by simp [hn_top, hn_bot], by simp [hn_top]⟩
  · refine ⟨by simp [hn_top, hn_bot], by simp [hn_top, hn_bot], by simp [hn_bot]⟩
  · refine ⟨by simp [hn_a, hn_b], by simp [hn_a, hn_b], ?_⟩
    rw [hn_a]; ext w
    simp only [UpperSet.coe_Ici, Set.mem_inter_iff, Set.mem_Ici, Set.mem_empty_iff_false,
      iff_false, not_and]
    cases w <;> decide
  · refine ⟨by simp [hn_z0, hn_z0'], by simp [hn_z0, hn_z0'], ?_⟩
    rw [hn_z0]; ext w
    simp only [UpperSet.coe_Ici, Set.mem_inter_iff, Set.mem_Ici, Set.mem_empty_iff_false,
      iff_false, not_and]
    cases w <;> decide
  · refine ⟨by simp [hn_a, hn_b], by simp [hn_a, hn_b], ?_⟩
    rw [hn_b]; ext w
    simp only [UpperSet.coe_Ici, Set.mem_inter_iff, Set.mem_Ici, Set.mem_empty_iff_false,
      iff_false, not_and]
    cases w <;> decide
  · refine ⟨by simp [hn_z0, hn_z0'], by simp [hn_z0, hn_z0'], ?_⟩
    rw [hn_z0']; ext w
    simp only [UpperSet.coe_Ici, Set.mem_inter_iff, Set.mem_Ici, Set.mem_empty_iff_false,
      iff_false, not_and]
    cases w <;> decide
  · refine ⟨by simp [hn_ab, hn_top], by simp [hn_ab, hn_top, hn_bot], by simp [hn_ab]⟩
  · refine ⟨by simp [hn_z0b, hn_top], by simp [hn_z0b, hn_top, hn_bot], by simp [hn_z0b]⟩
  · refine ⟨by simp [hn_az0', hn_top], by simp [hn_az0', hn_top, hn_bot],
      by simp [hn_az0']⟩

/-- `fourNegKripkeInterpretation` is consistent with `⊢_¬` (Section 5.2, Fact 5.2). -/
theorem fourNegKripkeInterpretation_consistentWith {P : Type*} :
    fourNegKripkeInterpretation.ConsistentWith (FragProvable (Φ := phiNeg) (P := P)) := by
  intro Γ φ hΓ v
  have hhilb := fragProvable_neg_iff_negHilbert.mp hΓ
  clear hΓ
  induction hhilb with
  | hyp hmem => exact Set.biInter_subset_of_mem hmem
  | r1 _ ih =>
    exact ih.trans (fourNeg_laws _).1
  | r2 _ ih =>
    exact ih.trans (fourNeg_laws _).2.1
  | r3 _ _ ih₁ ih₂ =>
    intro x hx
    have hx1 := ih₁ hx
    have hx2 := ih₂ hx
    have hmem : x ∈ (fourNegKripkeInterpretation.eval v _ : Set FourNegWorld) ∩
        (fourNegKripkeInterpretation.neg (fourNegKripkeInterpretation.eval v _) :
          Set FourNegWorld) := ⟨hx1, hx2⟩
    rw [(fourNeg_laws _).2.2] at hmem
    exact hmem.elim

/-- Fact 5.2 (Part 2): `⊢_¬` is not Carnap categorical with respect to Kripke semantics. -/
theorem not_carnapCategorical_kripke_neg :
    ∃ (X : Type) (_ : PartialOrder X) (I : NegKripkeInterpretation X),
      I.ConsistentWith (FragProvable (Φ := phiNeg) (P := ℕ)) ∧
        I ≠ standardNegKripkeInterpretation X := by
  refine ⟨FourNegWorld, inferInstance, fourNegKripkeInterpretation,
    fourNegKripkeInterpretation_consistentWith, ?_⟩
  intro h
  have h1 := congrArg (fun I : NegKripkeInterpretation FourNegWorld ↦
    FourNegWorld.z0' ∈ I.neg (UpperSet.Ici .a)) h
  have hA : fourIsSingletonA (UpperSet.Ici .a) := by
    simp only [fourIsSingletonA, UpperSet.mem_Ici_iff]; decide
  have hz0' : FourNegWorld.z0' ∈
      ((standardNegKripkeInterpretation FourNegWorld).neg (UpperSet.Ici .a) :
        Set FourNegWorld) := by
    simp only [standardNegKripkeInterpretation, SetLike.mem_coe, mem_upperSetKripkeNeg,
      UpperSet.mem_Ici_iff, forall_fourNeg]
    decide
  have hnot : FourNegWorld.z0' ∉ (UpperSet.Ici FourNegWorld.b : Set FourNegWorld) := by
    simp only [SetLike.mem_coe, UpperSet.mem_Ici_iff]; decide
  simp [fourNegKripkeInterpretation, hA] at h1
  exact hnot (h1.mpr hz0')

end NegationNonCategoricity

end Papers.arxiv_2207_14705
