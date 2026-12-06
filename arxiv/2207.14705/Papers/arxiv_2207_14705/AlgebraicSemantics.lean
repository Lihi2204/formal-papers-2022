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

public import PaperLib.Logic.Intuitionistic.Glivenko
public import PaperLib.Order.Frame.Nucleus
public import Mathlib.Order.Nucleus

import PaperLib.Logic.Intuitionistic.Disjunction
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Insert

/-!
# Algebraic Categoricity and Dummett Algebras

Formalization of Section 4 of Haotian Tong and Dag Westerståhl, *"Carnap's problem for
intuitionistic propositional logic"* (`arXiv:2207.14705v3`), under standard Lean axioms:

1. **Algebraic interpretations**: Signatures `(A, 0, 1, ∧, ∨, →)` whose conjunction induces a
   partial order `a ≤ b ↔ a ∧ b = a` with greatest element `1` (`AlgebraicInterpretation`),
   recursive formula evaluation both on `IntFormula` (`AlgebraicInterpretation.eval`) and on the
   primitive-`⊤` syntax algebra `AlgIntFormula` (`AlgebraicInterpretation.evalAlg`), and the
   canonical embeddings `AlgebraicInterpretation.ofHeytingAlgebra` and
   `AlgebraicInterpretation.ofBooleanAlgebra`.
2. **Consistency with a consequence relation**: Inequality-based algebraic consistency
   `AlgebraicInterpretation.ConsistentWith` / `AlgebraicInterpretation.ConsistentWithAlg` (with
   finite premise sets) and set-premise consistency `AlgebraicInterpretation.ConsistentWithSet`,
   equivalence of the two notions for `IntProvable` and `ClassicIntProvable` via syntactic
   compactness, equivalence between primitive-`⊤` and `IntFormula` consistency, and empty-premise
   `1`-evaluation.
3. **Algebraic Carnap categoricity**: Every algebraic interpretation consistent with `IntProvable`
   (or `AlgIntFormula.IntProvable`) over an infinite variable set (and in particular `ℕ`) is a
   Heyting algebra (`AlgebraicInterpretation.toHeytingAlgebraOfInfinite`,
   `AlgebraicInterpretation.toHeytingAlgebra`, `algebraicCategoricity_ipc`,
   `algebraicCategoricity_alg_ipc_iff`), and every algebraic interpretation consistent with
   `ClassicIntProvable` (or `AlgIntFormula.ClassicIntProvable`) is a Boolean algebra with
   complement `a ↦ a → 0` (`AlgebraicInterpretation.toBooleanAlgebraOfInfinite`,
   `AlgebraicInterpretation.toBooleanAlgebra`, `algebraicCategoricity_cpc`,
   `algebraicCategoricity_alg_cpc_iff`).
4. **Dummett algebras**: For any Heyting algebra `H` and nucleus `j : Nucleus H`, the Dummett
   algebra `dummettAlgebra j` on carrier `H` (with `0_j = j ⊥`, `1_j = ⊤`, `a ∧_j b = a ⊓ b`,
   `a ∨_j b = j (a ⊔ b)`, and `a →_j b = a ⇨ j b`) validates all intuitionistic tautologies
   (`eval_dummettAlgebra_eq_one_of_intProvable`, `evalAlg_dummettAlgebra_eq_one_of_intProvable`,
   Bezhanishvili–Holliday Theorem 3.25) while failing to be a Heyting algebra or consistent with
   `IntProvable` on `Fin 3` with the closed nucleus `Nucleus.closedNucleus 1`
   (`not_isHeytingAlgebra_dummettAlgebra_fin3`, `not_consistentWith_dummettAlgebra_fin3`).

## Main declarations

- `AlgIntFormula`, `AlgIntFormula.toIntFormula`, `AlgIntFormula.ofIntFormula`,
  `AlgIntFormula.IntProvable`, `AlgIntFormula.ClassicIntProvable`.
- `AlgebraicInterpretation`, `AlgebraicInterpretation.le`,
  `AlgebraicInterpretation.toPartialOrder`, `AlgebraicInterpretation.toOrderTop`,
  `AlgebraicInterpretation.eval`, `AlgebraicInterpretation.evalAlg`,
  `AlgebraicInterpretation.ofHeytingAlgebra`, `AlgebraicInterpretation.ofBooleanAlgebra`.
- `AlgebraicInterpretation.ConsistentWith`, `AlgebraicInterpretation.ConsistentWithSet`,
  `AlgebraicInterpretation.ConsistentWithAlg`,
  `AlgebraicInterpretation.consistentWith_iff_consistentWithSet_intProvable`,
  `AlgebraicInterpretation.consistentWith_iff_consistentWithSet_classicIntProvable`,
  `AlgebraicInterpretation.consistentWithAlg_iff_consistentWith_intProvable`,
  `AlgebraicInterpretation.consistentWithAlg_iff_consistentWith_classicIntProvable`,
  `AlgebraicInterpretation.eval_eq_one_of_entails_empty`.
- `AlgebraicInterpretation.toHeytingAlgebraOfInfinite`,
  `AlgebraicInterpretation.toHeytingAlgebra`, `algebraicCategoricity_ipc_of_infinite`,
  `algebraicCategoricity_ipc`, `algebraicCategoricity_ipc_iff`,
  `algebraicCategoricity_alg_ipc_iff`, `heyting_equations_algebraic`, `heyting_equations`.
- `AlgebraicInterpretation.toBooleanAlgebraOfInfinite`,
  `AlgebraicInterpretation.toBooleanAlgebra`, `algebraicCategoricity_cpc_of_infinite`,
  `algebraicCategoricity_cpc`, `algebraicCategoricity_cpc_iff`,
  `algebraicCategoricity_alg_cpc_iff`.
- `NuclearFixpoint`, `NuclearFixpoint.orderIsoSublocale`, `dummettAlgebra`,
  `map_eval_dummettAlgebra`, `map_eval_dummettAlgebra_sublocale`,
  `eval_dummettAlgebra_eq_one_of_intProvable`, `evalAlg_dummettAlgebra_eq_one_of_intProvable`,
  `intProvable_empty_iff_forall_dummettAlgebra`,
  `not_isHeytingAlgebra_dummettAlgebra_fin3`, `not_consistentWith_dummettAlgebra_fin3`,
  `not_consistentWithAlg_dummettAlgebra_fin3`, `not_consistentWith_dummettAlgebra_fin3_direct`,
  `exists_nontrivial_consistent_algebraicInterpretation`,
  `exists_nontrivial_consistent_boolean_algebraicInterpretation`.

## Source correspondence

- `Carnap_s_Problem_for_IL.tex` (Section 4, Definition 4.1):
  `AlgIntFormula`, `AlgebraicInterpretation`, `AlgebraicInterpretation.le`,
  `AlgebraicInterpretation.toPartialOrder`, `AlgebraicInterpretation.toOrderTop`,
  `AlgebraicInterpretation.eval`, `AlgebraicInterpretation.evalAlg`,
  `AlgebraicInterpretation.ofHeytingAlgebra`, `AlgebraicInterpretation.ofBooleanAlgebra`.
- `Carnap_s_Problem_for_IL.tex` (Definition 4.2):
  `AlgebraicInterpretation.ConsistentWith`, `AlgebraicInterpretation.ConsistentWithSet`,
  `AlgebraicInterpretation.ConsistentWithAlg`,
  `AlgebraicInterpretation.consistentWith_iff_consistentWithSet_intProvable`,
  `AlgebraicInterpretation.consistentWith_iff_consistentWithSet_classicIntProvable`,
  `AlgebraicInterpretation.consistentWithAlg_iff_consistentWith_intProvable`,
  `AlgebraicInterpretation.consistentWithAlg_iff_consistentWith_classicIntProvable`,
  `AlgebraicInterpretation.eval_eq_one_of_entails_empty`.
- `Carnap_s_Problem_for_IL.tex` (Theorem 4.3):
  `AlgebraicInterpretation.toHeytingAlgebraOfInfinite`,
  `AlgebraicInterpretation.toHeytingAlgebra`, `algebraicCategoricity_ipc_of_infinite`,
  `algebraicCategoricity_ipc`, `algebraicCategoricity_ipc_iff`,
  `algebraicCategoricity_alg_ipc_iff`, `heyting_equations_algebraic`, `heyting_equations`,
  `AlgebraicInterpretation.toBooleanAlgebraOfInfinite`,
  `AlgebraicInterpretation.toBooleanAlgebra`, `algebraicCategoricity_cpc_of_infinite`,
  `algebraicCategoricity_cpc`, `algebraicCategoricity_cpc_iff`,
  `algebraicCategoricity_alg_cpc_iff`.
- `Carnap_s_Problem_for_IL.tex` (Remark 4.4, BH19 Theorem 3.25):
  `NuclearFixpoint`, `NuclearFixpoint.orderIsoSublocale`, `dummettAlgebra`,
  `map_eval_dummettAlgebra`, `map_eval_dummettAlgebra_sublocale`,
  `eval_dummettAlgebra_eq_one_of_intProvable`, `evalAlg_dummettAlgebra_eq_one_of_intProvable`,
  `intProvable_empty_iff_forall_dummettAlgebra`,
  `not_isHeytingAlgebra_dummettAlgebra_fin3`, `not_consistentWith_dummettAlgebra_fin3`,
  `not_consistentWithAlg_dummettAlgebra_fin3`, `not_consistentWith_dummettAlgebra_fin3_direct`,
  `exists_nontrivial_consistent_algebraicInterpretation`,
  `exists_nontrivial_consistent_boolean_algebraicInterpretation`.

## Formalization Notes

1. **Remark 4.4 (Dummett algebra carrier, BH19 Def. 3.24)**: Remark 4.4 describes `D(H, j)` as
   having the operations of `H_j` except `a →^j b = a ⇨ j b`; on carrier `H_j`, `j b = b` would
   collapse `D(H, j)` to `H_j`. Following BH19 Def. 3.24, `dummettAlgebra j` has carrier `H` with
   `zero := j ⊥`, `one := ⊤`, `and := (· ⊓ ·)`, `or a b := j (a ⊔ b)`, `imp a b := a ⇨ j b`.
2. **Theorem 4.3(2) (Material implication)**: `algebraicCategoricity_cpc_iff` characterizes
   `ConsistentWith ClassicIntProvable` via `ofBooleanAlgebra inst` (enforcing `a → b = b ⊔ aᶜ`
   via `BooleanAlgebra.himp_eq`), matching the soundness appeal in the proof of Theorem 4.3(2).
-/

public section

universe u

namespace Papers.arxiv_2207_14705

/-! ### Algebraic Interpretations -/

/-- An algebraic interpretation `(A, 0, 1, ∧, ∨, →)` in the sense of `≤`-based algebraic
semantics: `a ∧ b = a` defines a partial order on `A` with greatest element `1`. -/
@[ext]
structure AlgebraicInterpretation (A : Type*) where
  /-- Designated falsum element $0^{\mathcal{A}}$. -/
  zero : A
  /-- Designated verum element $1^{\mathcal{A}}$. -/
  one : A
  /-- Binary conjunction operation $\land^{\mathcal{A}}$. -/
  and : A → A → A
  /-- Binary disjunction operation $\lor^{\mathcal{A}}$. -/
  or : A → A → A
  /-- Binary implication operation $\to^{\mathcal{A}}$. -/
  imp : A → A → A
  /-- Reflexivity law $a \land^{\mathcal{A}} a = a$. -/
  and_self : ∀ a : A, and a a = a
  /-- Transitivity law: $a \land^{\mathcal{A}} b = a$ and $b \land^{\mathcal{A}} c = b$ imply
  $a \land^{\mathcal{A}} c = a$. -/
  and_trans : ∀ a b c : A, and a b = a → and b c = b → and a c = a
  /-- Antisymmetry law: $a \land^{\mathcal{A}} b = a$ and $b \land^{\mathcal{A}} a = b$ imply
  $a = b$. -/
  and_antisymm : ∀ a b : A, and a b = a → and b a = b → a = b
  /-- Top element law $a \land^{\mathcal{A}} 1^{\mathcal{A}} = a$. -/
  and_one : ∀ a : A, and a one = a

namespace AlgebraicInterpretation

section Basic

variable {P A : Type*}

/-- The induced partial order relation $a \le^{\mathcal{A}} b \iff a \land^{\mathcal{A}} b = a$
on an algebraic interpretation `A_alg`. -/
@[expose] def le (A_alg : AlgebraicInterpretation A) (a b : A) : Prop :=
  A_alg.and a b = a

/-- Definitional unfolding of `AlgebraicInterpretation.le`. -/
lemma le_def (A_alg : AlgebraicInterpretation A) (a b : A) :
    A_alg.le a b = (A_alg.and a b = a) := rfl

/-- Characterization of `AlgebraicInterpretation.le` via `A_alg.and`. -/
@[simp, grind =]
lemma le_iff (A_alg : AlgebraicInterpretation A) (a b : A) :
    A_alg.le a b ↔ A_alg.and a b = a := by rfl

/-- The `PartialOrder` structure on `A` induced by `a ≤ b ↔ A_alg.and a b = a`. -/
@[expose, instance_reducible]
def toPartialOrder (A_alg : AlgebraicInterpretation A) : PartialOrder A where
  le := A_alg.le
  le_refl := A_alg.and_self
  le_trans := A_alg.and_trans
  le_antisymm := A_alg.and_antisymm

/-- The `OrderTop` structure on `A` with greatest element `A_alg.one`. -/
@[expose, instance_reducible]
def toOrderTop (A_alg : AlgebraicInterpretation A) :
    @OrderTop A ({ le := A_alg.le } : LE A) :=
  @OrderTop.mk A ({ le := A_alg.le } : LE A) ⟨A_alg.one⟩ A_alg.and_one

/-- Recursive compositional evaluation of an intuitionistic formula `φ : IntFormula P` in an
algebraic interpretation `A_alg` under valuation `v : P → A`. -/
@[expose] def eval (A_alg : AlgebraicInterpretation A) (v : P → A) : IntFormula P → A
  | .var p => v p
  | .bot => A_alg.zero
  | .and φ ψ => A_alg.and (A_alg.eval v φ) (A_alg.eval v ψ)
  | .or φ ψ => A_alg.or (A_alg.eval v φ) (A_alg.eval v ψ)
  | .imp φ ψ => A_alg.imp (A_alg.eval v φ) (A_alg.eval v ψ)

/-- Evaluation of an atomic variable `IntFormula.var p` in `A_alg`. -/
@[simp, grind =]
lemma eval_var (A_alg : AlgebraicInterpretation A) (v : P → A) (p : P) :
    A_alg.eval v (.var p) = v p := rfl

/-- Evaluation of falsum `IntFormula.bot` in `A_alg`. -/
@[simp, grind =]
lemma eval_bot (A_alg : AlgebraicInterpretation A) (v : P → A) :
    A_alg.eval v .bot = A_alg.zero := rfl

/-- Evaluation of a conjunction `IntFormula.and φ ψ` in `A_alg`. -/
@[simp, grind =]
lemma eval_and (A_alg : AlgebraicInterpretation A) (v : P → A) (φ ψ : IntFormula P) :
    A_alg.eval v (φ.and ψ) = A_alg.and (A_alg.eval v φ) (A_alg.eval v ψ) := rfl

/-- Evaluation of a disjunction `IntFormula.or φ ψ` in `A_alg`. -/
@[simp, grind =]
lemma eval_or (A_alg : AlgebraicInterpretation A) (v : P → A) (φ ψ : IntFormula P) :
    A_alg.eval v (φ.or ψ) = A_alg.or (A_alg.eval v φ) (A_alg.eval v ψ) := rfl

/-- Evaluation of an implication `IntFormula.imp φ ψ` in `A_alg`. -/
@[simp, grind =]
lemma eval_imp (A_alg : AlgebraicInterpretation A) (v : P → A) (φ ψ : IntFormula P) :
    A_alg.eval v (φ.imp ψ) = A_alg.imp (A_alg.eval v φ) (A_alg.eval v ψ) := rfl

end Basic

end AlgebraicInterpretation

/-- Canonical `AlgebraicInterpretation` structure on any Heyting algebra `H`. -/
@[expose] def AlgebraicInterpretation.ofHeytingAlgebra (H : Type*) [HeytingAlgebra H] :
    AlgebraicInterpretation H where
  zero := ⊥
  one := ⊤
  and := (· ⊓ ·)
  or := (· ⊔ ·)
  imp := (· ⇨ ·)
  and_self := inf_idem
  and_trans _ _ _ hab hbc := inf_eq_left.mpr ((inf_eq_left.mp hab).trans (inf_eq_left.mp hbc))
  and_antisymm _ _ hab hba := (inf_eq_left.mp hab).antisymm (inf_eq_left.mp hba)
  and_one := inf_top_eq

/-- Canonical `AlgebraicInterpretation` structure on any Boolean algebra `B`. -/
@[expose, reducible]
def AlgebraicInterpretation.ofBooleanAlgebra (B : Type*) [BooleanAlgebra B] :
    AlgebraicInterpretation B :=
  AlgebraicInterpretation.ofHeytingAlgebra B

/-- Evaluation in `AlgebraicInterpretation.ofHeytingAlgebra H` coincides with `IntFormula.eval`. -/
@[simp]
lemma eval_heytingAlgebra_eq {P H : Type*} [HeytingAlgebra H] (v : P → H)
    (φ : IntFormula P) :
    (AlgebraicInterpretation.ofHeytingAlgebra H).eval v φ = φ.eval v := by
  induction φ with
  | var _ | bot => rfl
  | and _ _ ih₁ ih₂ => rw [AlgebraicInterpretation.eval_and, ih₁, ih₂]; rfl
  | or _ _ ih₁ ih₂ => rw [AlgebraicInterpretation.eval_or, ih₁, ih₂]; rfl
  | imp _ _ ih₁ ih₂ => rw [AlgebraicInterpretation.eval_imp, ih₁, ih₂]; rfl

/-! ### Consistency with a Consequence Relation -/

namespace AlgebraicInterpretation

section Consistency

variable {P A : Type*}

/-- Inequality-based consistency of an algebraic interpretation `A_alg` with a consequence
relation `entails`: whenever `Γ ⊢ φ` holds for a finite premise set `Γ`, every lower bound `c` of
the evaluations of `Γ` under any valuation `v` is also below the evaluation of `φ`. -/
@[expose] def ConsistentWith (A_alg : AlgebraicInterpretation A)
    (entails : Set (IntFormula P) → IntFormula P → Prop) : Prop :=
  ∀ (Γ : Finset (IntFormula P)) (φ : IntFormula P), entails (↑Γ) φ →
    ∀ (v : P → A) (c : A),
      (∀ ψ ∈ Γ, A_alg.le c (A_alg.eval v ψ)) → A_alg.le c (A_alg.eval v φ)

/-- Definitional unfolding of `AlgebraicInterpretation.ConsistentWith`. -/
lemma consistentWith_def (A_alg : AlgebraicInterpretation A)
    (entails : Set (IntFormula P) → IntFormula P → Prop) :
    A_alg.ConsistentWith entails =
      ∀ (Γ : Finset (IntFormula P)) (φ : IntFormula P), entails (↑Γ) φ →
        ∀ (v : P → A) (c : A),
          (∀ ψ ∈ Γ, A_alg.le c (A_alg.eval v ψ)) → A_alg.le c (A_alg.eval v φ) := rfl

/-- Characterization of `AlgebraicInterpretation.ConsistentWith`. -/
@[grind =]
theorem consistentWith_iff (A_alg : AlgebraicInterpretation A)
    (entails : Set (IntFormula P) → IntFormula P → Prop) :
    A_alg.ConsistentWith entails ↔
      ∀ (Γ : Finset (IntFormula P)) (φ : IntFormula P), entails (↑Γ) φ →
        ∀ (v : P → A) (c : A),
          (∀ ψ ∈ Γ, A_alg.le c (A_alg.eval v ψ)) → A_alg.le c (A_alg.eval v φ) := by rfl

/-- Set-premise consistency of an algebraic interpretation `A_alg` with a consequence relation
`entails`: whenever `Γ ⊢ φ` holds for an arbitrary premise set `Γ : Set (IntFormula P)`, every
lower bound `c` of `{eval v ψ | ψ ∈ Γ}` is below `eval v φ`. -/
@[expose] def ConsistentWithSet (A_alg : AlgebraicInterpretation A)
    (entails : Set (IntFormula P) → IntFormula P → Prop) : Prop :=
  ∀ (Γ : Set (IntFormula P)) (φ : IntFormula P), entails Γ φ →
    ∀ (v : P → A) (c : A),
      (∀ ψ ∈ Γ, A_alg.le c (A_alg.eval v ψ)) → A_alg.le c (A_alg.eval v φ)

/-- Definitional unfolding of `AlgebraicInterpretation.ConsistentWithSet`. -/
lemma consistentWithSet_def (A_alg : AlgebraicInterpretation A)
    (entails : Set (IntFormula P) → IntFormula P → Prop) :
    A_alg.ConsistentWithSet entails =
      ∀ (Γ : Set (IntFormula P)) (φ : IntFormula P), entails Γ φ →
        ∀ (v : P → A) (c : A),
          (∀ ψ ∈ Γ, A_alg.le c (A_alg.eval v ψ)) → A_alg.le c (A_alg.eval v φ) := rfl

/-- Characterization of `AlgebraicInterpretation.ConsistentWithSet`. -/
@[grind =]
theorem consistentWithSet_iff (A_alg : AlgebraicInterpretation A)
    (entails : Set (IntFormula P) → IntFormula P → Prop) :
    A_alg.ConsistentWithSet entails ↔
      ∀ (Γ : Set (IntFormula P)) (φ : IntFormula P), entails Γ φ →
        ∀ (v : P → A) (c : A),
          (∀ ψ ∈ Γ, A_alg.le c (A_alg.eval v ψ)) → A_alg.le c (A_alg.eval v φ) := by rfl

/-- For intuitionistic provability `IntProvable`, finite-premise consistency coincides with
arbitrary set-premise consistency by syntactic compactness. -/
theorem consistentWith_iff_consistentWithSet_intProvable
    (A_alg : AlgebraicInterpretation A) :
    A_alg.ConsistentWith (IntProvable (P := P)) ↔
      A_alg.ConsistentWithSet (IntProvable (P := P)) := by
  refine ⟨fun hfin Γ φ hΓ v c hc ↦ ?_, fun hset Γ φ hΓ v c hc ↦ ?_⟩
  · obtain ⟨Γ₀, hsub, h₀⟩ := IntProvable.iff_exists_finset_subset.mp hΓ
    exact hfin Γ₀ φ h₀ v c fun ψ hψ ↦ hc ψ (hsub (Finset.mem_coe.mpr hψ))
  · exact hset (↑Γ) φ hΓ v c fun ψ hψ ↦ hc ψ (Finset.mem_coe.mp hψ)

/-- For classical provability `ClassicIntProvable`, finite-premise consistency coincides with
arbitrary set-premise consistency by syntactic compactness. -/
theorem consistentWith_iff_consistentWithSet_classicIntProvable
    (A_alg : AlgebraicInterpretation A) :
    A_alg.ConsistentWith (ClassicIntProvable (P := P)) ↔
      A_alg.ConsistentWithSet (ClassicIntProvable (P := P)) := by
  refine ⟨fun hfin Γ φ hΓ v c hc ↦ ?_, fun hset Γ φ hΓ v c hc ↦ ?_⟩
  · obtain ⟨Γ₀, hsub, h₀⟩ := ClassicIntProvable.iff_exists_finset_subset.mp hΓ
    exact hfin Γ₀ φ h₀ v c fun ψ hψ ↦ hc ψ (hsub (Finset.mem_coe.mpr hψ))
  · exact hset (↑Γ) φ hΓ v c fun ψ hψ ↦ hc ψ (Finset.mem_coe.mp hψ)

/-- If `A_alg` is consistent with `entails` and `∅ ⊢ φ` holds, then `A_alg.eval v φ = A_alg.one`
for every valuation `v : P → A`. -/
theorem eval_eq_one_of_entails_empty {A_alg : AlgebraicInterpretation A}
    {entails : Set (IntFormula P) → IntFormula P → Prop}
    (hcons : A_alg.ConsistentWith entails) {φ : IntFormula P}
    (hφ : entails ∅ φ) (v : P → A) :
    A_alg.eval v φ = A_alg.one := by
  have hle : A_alg.le A_alg.one (A_alg.eval v φ) :=
    hcons ∅ φ (by simpa using hφ) v A_alg.one fun _ hmem ↦ (Finset.notMem_empty _ hmem).elim
  exact A_alg.and_antisymm _ _ (A_alg.and_one _) hle

end Consistency

/-! ### Algebraic Categoricity for Intuitionistic and Classical Logic -/

section Categoricity

variable {P A : Type*}

private structure DistinctThree (P : Type*) where
  p : P
  q : P
  r : P
  hpq : p ≠ q
  hpr : p ≠ r
  hqr : q ≠ r

private noncomputable def distinctThreeOfInfinite (P : Type*) [Infinite P] : DistinctThree P := by
  classical
  let p : P := Classical.arbitrary P
  have hq := Infinite.exists_notMem_finset ({p} : Finset P)
  let q : P := Classical.choose hq
  have hqp : q ≠ p := fun h ↦ Classical.choose_spec hq (Finset.mem_singleton.mpr h)
  have hr := Infinite.exists_notMem_finset ({p, q} : Finset P)
  let r : P := Classical.choose hr
  have hrnot : r ∉ ({p, q} : Finset P) := Classical.choose_spec hr
  have hrp : r ≠ p := fun h ↦ hrnot (h ▸ Finset.mem_insert_self p {q})
  have hrq : r ≠ q := fun h ↦ hrnot (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h))
  exact ⟨p, q, r, hqp.symm, hrp.symm, hrq.symm⟩

private def valTwo [DecidableEq P] (p : P) (a b : A) : P → A :=
  fun x ↦ if x = p then a else b

private lemma valTwo_fst [DecidableEq P] (p : P) (a b : A) :
    valTwo p a b p = a := by
  simp [valTwo]

private lemma valTwo_snd [DecidableEq P] {p q : P} (hpq : p ≠ q) (a b : A) :
    valTwo p a b q = b := by
  simp [valTwo, hpq.symm]

private def valThree [DecidableEq P] (p q : P) (a b c : A) : P → A :=
  fun x ↦ if x = p then a else if x = q then b else c

private lemma valThree_fst [DecidableEq P] (p q : P) (a b c : A) :
    valThree p q a b c p = a := by
  simp [valThree]

private lemma valThree_snd [DecidableEq P] {p q : P} (hpq : p ≠ q) (a b c : A) :
    valThree p q a b c q = b := by
  simp [valThree, hpq.symm]

private lemma valThree_thd [DecidableEq P] {p q r : P} (hpr : p ≠ r)
    (hqr : q ≠ r) (a b c : A) :
    valThree p q a b c r = c := by
  simp [valThree, hpr.symm, hqr.symm]

private lemma le_of_singleton_ipc (A_alg : AlgebraicInterpretation A)
    (h : A_alg.ConsistentWith (IntProvable (P := P))) {φ ψ : IntFormula P}
    (hprov : IntProvable (↑({φ} : Finset (IntFormula P))) ψ) (v : P → A) :
    A_alg.le (A_alg.eval v φ) (A_alg.eval v ψ) :=
  h {φ} ψ hprov v (A_alg.eval v φ) fun θ hθ ↦ by
    rw [Finset.mem_singleton.mp hθ]
    exact A_alg.and_self _

private lemma imp_eq_one_of_le_ipc
    (A_alg : AlgebraicInterpretation A) (h : A_alg.ConsistentWith (IntProvable (P := P)))
    {p q : P} (hpq : p ≠ q) {x y : A} (hxy : A_alg.le x y) :
    A_alg.imp x y = A_alg.one := by
  classical
  have hev := eval_eq_one_of_entails_empty h
    (IntProvable.axC2 (.var p) (.var q)) (valTwo p x y)
  simp only [eval_imp, eval_and, eval_var, valTwo_fst, valTwo_snd hpq] at hev
  rw [le_iff] at hxy
  rwa [hxy] at hev

private lemma le_imp_of_le_ipc
    (A_alg : AlgebraicInterpretation A) (h : A_alg.ConsistentWith (IntProvable (P := P)))
    {p q : P} (hpq : p ≠ q) (a : A) {x y : A} (hxy : A_alg.le x y) :
    A_alg.le a (A_alg.imp x y) := by
  rw [imp_eq_one_of_le_ipc A_alg h hpq hxy, le_iff]
  exact A_alg.and_one a

private lemma prov_and_left (p q : P) :
    IntProvable (↑({(IntFormula.var p).and (.var q)} : Finset (IntFormula P))) (.var p) :=
  .mp (.axC1 (.var p) (.var q)) (.hyp (Finset.mem_coe.mpr (Finset.mem_singleton_self _)))

private lemma prov_and_right (p q : P) :
    IntProvable (↑({(IntFormula.var p).and (.var q)} : Finset (IntFormula P))) (.var q) :=
  .mp (.axC2 (.var p) (.var q)) (.hyp (Finset.mem_coe.mpr (Finset.mem_singleton_self _)))

private lemma prov_and_intro [DecidableEq P] (p q : P) :
    IntProvable (↑({IntFormula.var p, IntFormula.var q} : Finset (IntFormula P)))
      ((IntFormula.var p).and (.var q)) :=
  .and_intro
    (.hyp (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)))
    (.hyp (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))

private lemma prov_or_left (p q : P) :
    IntProvable (↑({IntFormula.var p} : Finset (IntFormula P)))
      ((IntFormula.var p).or (.var q)) :=
  .mp (.axD1 (.var p) (.var q)) (.hyp (Finset.mem_coe.mpr (Finset.mem_singleton_self _)))

private lemma prov_or_right (p q : P) :
    IntProvable (↑({IntFormula.var q} : Finset (IntFormula P)))
      ((IntFormula.var p).or (.var q)) :=
  .mp (.axD2 (.var p) (.var q)) (.hyp (Finset.mem_coe.mpr (Finset.mem_singleton_self _)))

private lemma prov_or_elim [DecidableEq P] (p q r : P) :
    IntProvable (↑({(IntFormula.var p).or (.var q),
      (IntFormula.var p).imp (.var r), (IntFormula.var q).imp (.var r)} : Finset (IntFormula P)))
      (.var r) :=
  .or_elim
    (.hyp (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
    (.hyp (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
    (.hyp (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)))

private lemma prov_bot (p : P) :
    IntProvable (↑({(IntFormula.bot : IntFormula P)} : Finset (IntFormula P))) (.var p) :=
  .mp (.axEFQ (.var p)) (.hyp (Finset.mem_coe.mpr (Finset.mem_singleton_self _)))

private lemma prov_mp [DecidableEq P] (p q : P) :
    IntProvable (↑({IntFormula.var p, (IntFormula.var p).imp (.var q)} : Finset (IntFormula P)))
      (.var q) :=
  .mp
    (.hyp (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
    (.hyp (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)))

private lemma prov_curry [DecidableEq P] (p q r : P) :
    IntProvable
      (↑({IntFormula.var p, ((IntFormula.var p).and (.var q)).imp (.var r)} :
        Finset (IntFormula P)))
      ((IntFormula.var q).imp (.var r)) := by
  rw [← IntProvable.insert_iff]
  exact .mp
    (.hyp (Set.mem_insert_of_mem _ (Finset.mem_coe.mpr
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
    (.and_intro
      (.hyp (Set.mem_insert_of_mem _ (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))))
      (.hyp (Set.mem_insert _ _)))

/-- Left meet projection law `a ∧ b ≤ a` in an algebraic interpretation consistent with
`IntProvable` over an infinite variable type. -/
lemma inf_le_left_of_ipc [Infinite P]
    (A_alg : AlgebraicInterpretation A) (h : A_alg.ConsistentWith (IntProvable (P := P)))
    (a b : A) : A_alg.le (A_alg.and a b) a := by
  classical
  let d := distinctThreeOfInfinite P
  have hle := le_of_singleton_ipc A_alg h (prov_and_left d.p d.q) (valTwo d.p a b)
  simpa [valTwo_fst, valTwo_snd d.hpq] using hle

/-- Right meet projection law `a ∧ b ≤ b` in an algebraic interpretation consistent with
`IntProvable` over an infinite variable type. -/
lemma inf_le_right_of_ipc [Infinite P]
    (A_alg : AlgebraicInterpretation A) (h : A_alg.ConsistentWith (IntProvable (P := P)))
    (a b : A) : A_alg.le (A_alg.and a b) b := by
  classical
  let d := distinctThreeOfInfinite P
  have hle := le_of_singleton_ipc A_alg h (prov_and_right d.p d.q) (valTwo d.p a b)
  simpa [valTwo_fst, valTwo_snd d.hpq] using hle

/-- Greatest lower bound law `a ≤ b → a ≤ c → a ≤ b ∧ c` in an algebraic interpretation consistent
with `IntProvable` over an infinite variable type. -/
lemma le_inf_of_ipc [Infinite P]
    (A_alg : AlgebraicInterpretation A) (h : A_alg.ConsistentWith (IntProvable (P := P)))
    (a b c : A) (hab : A_alg.le a b) (hac : A_alg.le a c) :
    A_alg.le a (A_alg.and b c) := by
  classical
  let d := distinctThreeOfInfinite P
  have hle := h ({IntFormula.var d.p, IntFormula.var d.q} : Finset (IntFormula P))
    ((IntFormula.var d.p).and (.var d.q)) (prov_and_intro d.p d.q) (valTwo d.p b c) a
    fun θ hθ ↦ by
      rcases Finset.mem_insert.mp hθ with rfl | hθ'
      · simpa [valTwo_fst] using hab
      · rw [Finset.mem_singleton.mp hθ']
        simpa [valTwo_snd d.hpq] using hac
  simpa [valTwo_fst, valTwo_snd d.hpq] using hle

/-- Left join injection law `a ≤ a ∨ b` in an algebraic interpretation consistent with
`IntProvable` over an infinite variable type. -/
lemma le_sup_left_of_ipc [Infinite P]
    (A_alg : AlgebraicInterpretation A) (h : A_alg.ConsistentWith (IntProvable (P := P)))
    (a b : A) : A_alg.le a (A_alg.or a b) := by
  classical
  let d := distinctThreeOfInfinite P
  have hle := le_of_singleton_ipc A_alg h (prov_or_left d.p d.q) (valTwo d.p a b)
  simpa [valTwo_fst, valTwo_snd d.hpq] using hle

/-- Right join injection law `b ≤ a ∨ b` in an algebraic interpretation consistent with
`IntProvable` over an infinite variable type. -/
lemma le_sup_right_of_ipc [Infinite P]
    (A_alg : AlgebraicInterpretation A) (h : A_alg.ConsistentWith (IntProvable (P := P)))
    (a b : A) : A_alg.le b (A_alg.or a b) := by
  classical
  let d := distinctThreeOfInfinite P
  have hle := le_of_singleton_ipc A_alg h (prov_or_right d.p d.q) (valTwo d.p a b)
  simpa [valTwo_fst, valTwo_snd d.hpq] using hle

/-- Least upper bound law `a ≤ c → b ≤ c → a ∨ b ≤ c` in an algebraic interpretation consistent
with `IntProvable` over an infinite variable type. -/
lemma sup_le_of_ipc [Infinite P]
    (A_alg : AlgebraicInterpretation A) (h : A_alg.ConsistentWith (IntProvable (P := P)))
    (a b c : A) (hac : A_alg.le a c) (hbc : A_alg.le b c) :
    A_alg.le (A_alg.or a b) c := by
  classical
  let d := distinctThreeOfInfinite P
  have hac' := le_imp_of_le_ipc A_alg h d.hpq (A_alg.or a b) hac
  have hbc' := le_imp_of_le_ipc A_alg h d.hpq (A_alg.or a b) hbc
  have hle := h ({(IntFormula.var d.p).or (.var d.q), (IntFormula.var d.p).imp (.var d.r),
    (IntFormula.var d.q).imp (.var d.r)} : Finset (IntFormula P)) (.var d.r)
    (prov_or_elim d.p d.q d.r) (valThree d.p d.q a b c) (A_alg.or a b) fun θ hθ ↦ by
      rcases Finset.mem_insert.mp hθ with rfl | hθ'
      · simpa [valThree_fst, valThree_snd d.hpq] using A_alg.and_self (A_alg.or a b)
      · rcases Finset.mem_insert.mp hθ' with rfl | hθ''
        · simpa [valThree_fst, valThree_thd d.hpr d.hqr] using hac'
        · rw [Finset.mem_singleton.mp hθ'']
          simpa [valThree_snd d.hpq, valThree_thd d.hpr d.hqr] using hbc'
  simpa [valThree_thd d.hpr d.hqr] using hle

/-- Least element law `0 ≤ a` in an algebraic interpretation consistent with `IntProvable` over
an infinite variable type. -/
lemma bot_le_of_ipc [Infinite P]
    (A_alg : AlgebraicInterpretation A) (h : A_alg.ConsistentWith (IntProvable (P := P)))
    (a : A) : A_alg.le A_alg.zero a := by
  let d := distinctThreeOfInfinite P
  have hle := le_of_singleton_ipc A_alg h (prov_bot d.p) (fun _ ↦ a)
  simpa using hle

/-- Heyting residuation law `a ≤ (b → c) ↔ a ∧ b ≤ c` in an algebraic interpretation consistent
with `IntProvable` over an infinite variable type. -/
lemma le_himp_iff_of_ipc [Infinite P]
    (A_alg : AlgebraicInterpretation A) (h : A_alg.ConsistentWith (IntProvable (P := P)))
    (a b c : A) : A_alg.le a (A_alg.imp b c) ↔ A_alg.le (A_alg.and a b) c := by
  classical
  let d := distinctThreeOfInfinite P
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have hle := h ({IntFormula.var d.p, (IntFormula.var d.p).imp (.var d.q)} :
      Finset (IntFormula P)) (.var d.q) (prov_mp d.p d.q) (valTwo d.p b c) (A_alg.and a b)
      fun θ hθ ↦ by
        rcases Finset.mem_insert.mp hθ with rfl | hθ'
        · simpa [valTwo_fst] using inf_le_right_of_ipc A_alg h a b
        · rw [Finset.mem_singleton.mp hθ']
          simpa [valTwo_fst, valTwo_snd d.hpq] using
            A_alg.and_trans _ _ _ (inf_le_left_of_ipc A_alg h a b) h1
    simpa [valTwo_snd d.hpq] using hle
  · have h2' := le_imp_of_le_ipc A_alg h d.hpq a h2
    have hle := h ({IntFormula.var d.p, ((IntFormula.var d.p).and (.var d.q)).imp (.var d.r)} :
      Finset (IntFormula P)) ((IntFormula.var d.q).imp (.var d.r)) (prov_curry d.p d.q d.r)
      (valThree d.p d.q a b c) a fun θ hθ ↦ by
        rcases Finset.mem_insert.mp hθ with rfl | hθ'
        · simpa [valThree_fst] using A_alg.and_self a
        · rw [Finset.mem_singleton.mp hθ']
          simpa [valThree_fst, valThree_snd d.hpq, valThree_thd d.hpr d.hqr] using h2'
    simpa [valThree_snd d.hpq, valThree_thd d.hpr d.hqr] using hle

/-- Construct a `HeytingAlgebra A` from any algebraic interpretation `A_alg` consistent with
`IntProvable` over an infinite variable type `P`, preserving all operations definitionally. -/
@[expose, instance_reducible]
noncomputable def toHeytingAlgebraOfInfinite [Infinite P]
    (A_alg : AlgebraicInterpretation A)
    (h : A_alg.ConsistentWith (IntProvable (P := P))) : HeytingAlgebra A where
  le := A_alg.le
  le_refl := A_alg.and_self
  le_trans := A_alg.and_trans
  le_antisymm := A_alg.and_antisymm
  inf := A_alg.and
  inf_le_left := inf_le_left_of_ipc A_alg h
  inf_le_right := inf_le_right_of_ipc A_alg h
  le_inf := le_inf_of_ipc A_alg h
  sup := A_alg.or
  le_sup_left := le_sup_left_of_ipc A_alg h
  le_sup_right := le_sup_right_of_ipc A_alg h
  sup_le := sup_le_of_ipc A_alg h
  top := A_alg.one
  le_top := A_alg.and_one
  bot := A_alg.zero
  bot_le := bot_le_of_ipc A_alg h
  himp := A_alg.imp
  le_himp_iff := le_himp_iff_of_ipc A_alg h
  compl := fun a ↦ A_alg.imp a A_alg.zero
  himp_bot := fun _ ↦ rfl

/-- Construct a `HeytingAlgebra A` from any algebraic interpretation `A_alg` consistent with
`IntProvable` over `ℕ`, preserving all operations definitionally. -/
@[expose, instance_reducible]
noncomputable def toHeytingAlgebra (A_alg : AlgebraicInterpretation A)
    (h : A_alg.ConsistentWith (IntProvable (P := ℕ))) : HeytingAlgebra A :=
  A_alg.toHeytingAlgebraOfInfinite h

/-- Definitional agreement of `⊥` in `toHeytingAlgebraOfInfinite`. -/
lemma toHeytingAlgebraOfInfinite_bot [Infinite P]
    (A_alg : AlgebraicInterpretation A) (h : A_alg.ConsistentWith (IntProvable (P := P))) :
    @Bot.bot A (A_alg.toHeytingAlgebraOfInfinite h).toBot = A_alg.zero := rfl

/-- Definitional agreement of `⊤` in `toHeytingAlgebraOfInfinite`. -/
lemma toHeytingAlgebraOfInfinite_top [Infinite P]
    (A_alg : AlgebraicInterpretation A) (h : A_alg.ConsistentWith (IntProvable (P := P))) :
    @Top.top A (A_alg.toHeytingAlgebraOfInfinite h).toTop = A_alg.one := rfl

/-- Definitional agreement of `⊓` in `toHeytingAlgebraOfInfinite`. -/
lemma toHeytingAlgebraOfInfinite_inf [Infinite P]
    (A_alg : AlgebraicInterpretation A) (h : A_alg.ConsistentWith (IntProvable (P := P))) :
    @Min.min A (A_alg.toHeytingAlgebraOfInfinite h).toMin = A_alg.and := rfl

/-- Definitional agreement of `⊔` in `toHeytingAlgebraOfInfinite`. -/
lemma toHeytingAlgebraOfInfinite_sup [Infinite P]
    (A_alg : AlgebraicInterpretation A) (h : A_alg.ConsistentWith (IntProvable (P := P))) :
    @Max.max A (A_alg.toHeytingAlgebraOfInfinite h).toMax = A_alg.or := rfl

/-- Definitional agreement of `⇨` in `toHeytingAlgebraOfInfinite`. -/
lemma toHeytingAlgebraOfInfinite_himp [Infinite P]
    (A_alg : AlgebraicInterpretation A) (h : A_alg.ConsistentWith (IntProvable (P := P))) :
    @HImp.himp A (A_alg.toHeytingAlgebraOfInfinite h).toHImp = A_alg.imp := rfl

/-- Definitional agreement of `ᶜ` in `toHeytingAlgebraOfInfinite`. -/
lemma toHeytingAlgebraOfInfinite_compl [Infinite P]
    (A_alg : AlgebraicInterpretation A) (h : A_alg.ConsistentWith (IntProvable (P := P))) :
    @Compl.compl A (A_alg.toHeytingAlgebraOfInfinite h).toCompl =
      fun a ↦ A_alg.imp a A_alg.zero := rfl

/-- Definitional agreement of `≤` in `toHeytingAlgebraOfInfinite`. -/
lemma toHeytingAlgebraOfInfinite_le [Infinite P]
    (A_alg : AlgebraicInterpretation A) (h : A_alg.ConsistentWith (IntProvable (P := P))) :
    @LE.le A (A_alg.toHeytingAlgebraOfInfinite h).toLE = A_alg.le := rfl

/-- Converting `A_alg.toHeytingAlgebraOfInfinite h` back to an `AlgebraicInterpretation`
recovers `A_alg` definitionally. -/
@[simp]
lemma toHeytingAlgebraOfInfinite_toAlgebraicInterpretation [Infinite P]
    (A_alg : AlgebraicInterpretation A) (h : A_alg.ConsistentWith (IntProvable (P := P))) :
    @AlgebraicInterpretation.ofHeytingAlgebra A (A_alg.toHeytingAlgebraOfInfinite h) = A_alg :=
  rfl

/-- Excluded middle inequality `1 ≤ x ∨ (x → 0)` in an algebraic interpretation consistent with
`ClassicIntProvable` over an infinite variable type. -/
lemma top_le_sup_compl_of_cpc [Infinite P]
    (A_alg : AlgebraicInterpretation A)
    (h : A_alg.ConsistentWith (ClassicIntProvable (P := P))) (x : A) :
    let _ := A_alg.toHeytingAlgebraOfInfinite (fun Γ φ hΓ ↦ h Γ φ hΓ.toClassic)
    ⊤ ≤ x ⊔ xᶜ := by
  let _ := A_alg.toHeytingAlgebraOfInfinite (fun Γ φ hΓ ↦ h Γ φ hΓ.toClassic)
  let p : P := Classical.arbitrary P
  have hem := eval_eq_one_of_entails_empty h (ClassicIntProvable.em (.var p)) (fun _ ↦ x)
  change x ⊔ xᶜ = ⊤ at hem
  exact hem.ge

/-- Classical material implication identity `(x → y) = y ∨ (x → 0)` in an algebraic interpretation
consistent with `ClassicIntProvable` over an infinite variable type. -/
lemma himp_eq_of_cpc [Infinite P]
    (A_alg : AlgebraicInterpretation A)
    (h : A_alg.ConsistentWith (ClassicIntProvable (P := P))) (x y : A) :
    let _ := A_alg.toHeytingAlgebraOfInfinite (fun Γ φ hΓ ↦ h Γ φ hΓ.toClassic)
    x ⇨ y = y ⊔ xᶜ := by
  let _ := A_alg.toHeytingAlgebraOfInfinite (fun Γ φ hΓ ↦ h Γ φ hΓ.toClassic)
  refine le_antisymm ?_ (sup_le le_himp (@himp_le_himp_left A _ ⊥ y x bot_le))
  calc
    x ⇨ y = (x ⇨ y) ⊓ ⊤ := (inf_top_eq _).symm
    _ = (x ⇨ y) ⊓ (x ⊔ xᶜ) := by rw [top_unique (top_le_sup_compl_of_cpc A_alg h x)]
    _ = (x ⇨ y) ⊓ x ⊔ (x ⇨ y) ⊓ xᶜ := inf_sup_left _ _ _
    _ ≤ y ⊔ xᶜ := sup_le_sup himp_inf_le inf_le_right

/-- Construct a `BooleanAlgebra A` from any algebraic interpretation `A_alg` consistent with
`ClassicIntProvable` over an infinite variable type `P`, with complement
`a ↦ A_alg.imp a A_alg.zero` and all lattice and Heyting operations matching `A_alg`
definitionally. -/
@[expose, instance_reducible]
noncomputable def toBooleanAlgebraOfInfinite [Infinite P]
    (A_alg : AlgebraicInterpretation A)
    (h : A_alg.ConsistentWith (ClassicIntProvable (P := P))) : BooleanAlgebra A :=
  let h_ipc : A_alg.ConsistentWith (IntProvable (P := P)) := fun Γ φ hΓ ↦ h Γ φ hΓ.toClassic
  let instHA := A_alg.toHeytingAlgebraOfInfinite h_ipc
  { instHA,
    @GeneralizedHeytingAlgebra.toDistribLattice A instHA.toGeneralizedHeytingAlgebra with
    inf_compl_le_bot := fun x ↦ (@inf_compl_eq_bot A instHA x).le
    top_le_sup_compl := top_le_sup_compl_of_cpc A_alg h
    le_top := A_alg.and_one
    bot_le := bot_le_of_ipc A_alg h_ipc
    himp_eq := himp_eq_of_cpc A_alg h }

/-- Construct a `BooleanAlgebra A` from any algebraic interpretation `A_alg` consistent with
`ClassicIntProvable` over `ℕ`, with complement `a ↦ A_alg.imp a A_alg.zero` and all lattice
and Heyting operations matching `A_alg` definitionally. -/
@[expose, instance_reducible]
noncomputable def toBooleanAlgebra (A_alg : AlgebraicInterpretation A)
    (h : A_alg.ConsistentWith (ClassicIntProvable (P := ℕ))) : BooleanAlgebra A :=
  A_alg.toBooleanAlgebraOfInfinite h

/-- Definitional agreement of `⊥` in `toBooleanAlgebraOfInfinite`. -/
lemma toBooleanAlgebraOfInfinite_bot [Infinite P]
    (A_alg : AlgebraicInterpretation A)
    (h : A_alg.ConsistentWith (ClassicIntProvable (P := P))) :
    @Bot.bot A (A_alg.toBooleanAlgebraOfInfinite h).toBot = A_alg.zero := rfl

/-- Definitional agreement of `⊤` in `toBooleanAlgebraOfInfinite`. -/
lemma toBooleanAlgebraOfInfinite_top [Infinite P]
    (A_alg : AlgebraicInterpretation A)
    (h : A_alg.ConsistentWith (ClassicIntProvable (P := P))) :
    @Top.top A (A_alg.toBooleanAlgebraOfInfinite h).toTop = A_alg.one := rfl

/-- Definitional agreement of `⊓` in `toBooleanAlgebraOfInfinite`. -/
lemma toBooleanAlgebraOfInfinite_inf [Infinite P]
    (A_alg : AlgebraicInterpretation A)
    (h : A_alg.ConsistentWith (ClassicIntProvable (P := P))) :
    @Min.min A (A_alg.toBooleanAlgebraOfInfinite h).toMin = A_alg.and := rfl

/-- Definitional agreement of `⊔` in `toBooleanAlgebraOfInfinite`. -/
lemma toBooleanAlgebraOfInfinite_sup [Infinite P]
    (A_alg : AlgebraicInterpretation A)
    (h : A_alg.ConsistentWith (ClassicIntProvable (P := P))) :
    @Max.max A (A_alg.toBooleanAlgebraOfInfinite h).toMax = A_alg.or := rfl

/-- Definitional agreement of `⇨` in `toBooleanAlgebraOfInfinite`. -/
lemma toBooleanAlgebraOfInfinite_himp [Infinite P]
    (A_alg : AlgebraicInterpretation A)
    (h : A_alg.ConsistentWith (ClassicIntProvable (P := P))) :
    @HImp.himp A (A_alg.toBooleanAlgebraOfInfinite h).toHImp = A_alg.imp := rfl

/-- Definitional agreement of `ᶜ` in `toBooleanAlgebraOfInfinite`. -/
lemma toBooleanAlgebraOfInfinite_compl [Infinite P]
    (A_alg : AlgebraicInterpretation A)
    (h : A_alg.ConsistentWith (ClassicIntProvable (P := P))) :
    @Compl.compl A (A_alg.toBooleanAlgebraOfInfinite h).toCompl =
      fun a ↦ A_alg.imp a A_alg.zero := rfl

/-- Definitional agreement of `≤` in `toBooleanAlgebraOfInfinite`. -/
lemma toBooleanAlgebraOfInfinite_le [Infinite P]
    (A_alg : AlgebraicInterpretation A)
    (h : A_alg.ConsistentWith (ClassicIntProvable (P := P))) :
    @LE.le A (A_alg.toBooleanAlgebraOfInfinite h).toLE = A_alg.le := rfl

/-- Converting `A_alg.toBooleanAlgebraOfInfinite h` back to an `AlgebraicInterpretation`
recovers `A_alg` definitionally. -/
@[simp]
lemma toBooleanAlgebraOfInfinite_toAlgebraicInterpretation [Infinite P]
    (A_alg : AlgebraicInterpretation A)
    (h : A_alg.ConsistentWith (ClassicIntProvable (P := P))) :
    @AlgebraicInterpretation.ofBooleanAlgebra A (A_alg.toBooleanAlgebraOfInfinite h) = A_alg :=
  rfl

end Categoricity

end AlgebraicInterpretation

/-- Algebraic Carnap categoricity for intuitionistic propositional logic over an infinite variable
type `P`: every algebraic interpretation consistent with `IntProvable` is a Heyting algebra. -/
theorem algebraicCategoricity_ipc_of_infinite {P A : Type*} [Infinite P]
    (A_alg : AlgebraicInterpretation A)
    (h : A_alg.ConsistentWith (IntProvable (P := P))) :
    ∃ inst : HeytingAlgebra A, @AlgebraicInterpretation.ofHeytingAlgebra A inst = A_alg :=
  ⟨A_alg.toHeytingAlgebraOfInfinite h, rfl⟩

/-- Algebraic Carnap categoricity for intuitionistic propositional logic: every algebraic
interpretation consistent with `IntProvable` over `ℕ` is a Heyting algebra. -/
theorem algebraicCategoricity_ipc {A : Type*} (A_alg : AlgebraicInterpretation A)
    (h : A_alg.ConsistentWith (IntProvable (P := ℕ))) :
    ∃ inst : HeytingAlgebra A, @AlgebraicInterpretation.ofHeytingAlgebra A inst = A_alg :=
  ⟨A_alg.toHeytingAlgebra h, rfl⟩

/-- Algebraic Carnap categoricity for classical propositional logic over an infinite variable type
`P`: every algebraic interpretation consistent with `ClassicIntProvable` is a Boolean algebra. -/
theorem algebraicCategoricity_cpc_of_infinite {P A : Type*} [Infinite P]
    (A_alg : AlgebraicInterpretation A)
    (h : A_alg.ConsistentWith (ClassicIntProvable (P := P))) :
    ∃ inst : BooleanAlgebra A, @AlgebraicInterpretation.ofBooleanAlgebra A inst = A_alg :=
  ⟨A_alg.toBooleanAlgebraOfInfinite h, rfl⟩

/-- Algebraic Carnap categoricity for classical propositional logic: every algebraic interpretation
consistent with `ClassicIntProvable` over `ℕ` is a Boolean algebra. -/
theorem algebraicCategoricity_cpc {A : Type*} (A_alg : AlgebraicInterpretation A)
    (h : A_alg.ConsistentWith (ClassicIntProvable (P := ℕ))) :
    ∃ inst : BooleanAlgebra A, @AlgebraicInterpretation.ofBooleanAlgebra A inst = A_alg :=
  ⟨A_alg.toBooleanAlgebra h, rfl⟩

/-- Direct algebraic verification of the four defining Heyting implication identities
`a → a = 1`, `a ∧ (a → b) = a ∧ b`, `(a → b) ∧ b = b`, and
`a → (b ∧ c) = (a → b) ∧ (a → c)` in any algebraic interpretation consistent with `IntProvable`. -/
theorem heyting_equations_algebraic {P A : Type*} [Infinite P]
    (A_alg : AlgebraicInterpretation A)
    (h : A_alg.ConsistentWith (IntProvable (P := P))) (a b c : A) :
    A_alg.imp a a = A_alg.one ∧
      A_alg.and a (A_alg.imp a b) = A_alg.and a b ∧
      A_alg.and (A_alg.imp a b) b = b ∧
      A_alg.imp a (A_alg.and b c) = A_alg.and (A_alg.imp a b) (A_alg.imp a c) := by
  let _ := A_alg.toHeytingAlgebraOfInfinite h
  exact ⟨himp_self, inf_himp_self a b, inf_of_le_right le_himp, himp_inf_distrib a b c⟩

/-- Verification of the four defining Heyting implication identities in the induced Heyting algebra
`A_alg.toHeytingAlgebraOfInfinite h`. -/
theorem heyting_equations {P A : Type*} [Infinite P]
    (A_alg : AlgebraicInterpretation A)
    (h : A_alg.ConsistentWith (IntProvable (P := P))) (a b c : A) :
    let _ := A_alg.toHeytingAlgebraOfInfinite h
    a ⇨ a = ⊤ ∧
      a ⊓ (a ⇨ b) = a ⊓ b ∧
      (a ⇨ b) ⊓ b = b ∧
      a ⇨ (b ⊓ c) = (a ⇨ b) ⊓ (a ⇨ c) := by
  let _ := A_alg.toHeytingAlgebraOfInfinite h
  exact ⟨himp_self, inf_himp_self a b, inf_of_le_right le_himp, himp_inf_distrib a b c⟩

/-! ### Dummett Algebras -/

/-- Fixpoint algebra `{x : H // j x = x}` of a nucleus `j` on a Heyting algebra `H`. -/
@[ext]
structure NuclearFixpoint {H : Type*} [HeytingAlgebra H] (j : Nucleus H) where
  /-- Underlying element of `H`. -/
  val : H
  /-- Fixpoint property `j val = val`. -/
  fixed : j val = val

/-- Residuation inequality `j (x ⇨ y) ≤ x ⇨ j y` for any nucleus `j` on a Heyting algebra. -/
lemma nucleus_map_himp_le {H : Type*} [HeytingAlgebra H] (j : Nucleus H) (x y : H) :
    j (x ⇨ y) ≤ x ⇨ j y := by
  rw [le_himp_iff]
  calc
    j (x ⇨ y) ⊓ x ≤ j (x ⇨ y) ⊓ j x := inf_le_inf_left _ j.le_apply
    _ = j ((x ⇨ y) ⊓ x) := (j.map_inf).symm
    _ ≤ j y := j.monotone himp_inf_le

/-- Fixpoint stability `j (x ⇨ j y) = x ⇨ j y` for any nucleus `j` on a Heyting algebra. -/
lemma nucleus_map_himp_apply {H : Type*} [HeytingAlgebra H] (j : Nucleus H) (x y : H) :
    j (x ⇨ j y) = x ⇨ j y :=
  le_antisymm ((nucleus_map_himp_le j x (j y)).trans_eq (by rw [j.idempotent])) j.le_apply

/-- Antecedent absorption `j x ⇨ j y = x ⇨ j y` for any nucleus `j` on a Heyting algebra. -/
lemma nucleus_himp_nucleus_eq {H : Type*} [HeytingAlgebra H] (j : Nucleus H) (x y : H) :
    j x ⇨ j y = x ⇨ j y := by
  refine le_antisymm (himp_le_himp_right j.le_apply) ?_
  rw [le_himp_iff]
  calc
    (x ⇨ j y) ⊓ j x ≤ j (x ⇨ j y) ⊓ j x := inf_le_inf_right _ j.le_apply
    _ = j ((x ⇨ j y) ⊓ x) := (j.map_inf).symm
    _ ≤ j (j y) := j.monotone himp_inf_le
    _ = j y := j.idempotent y

/-- Join absorption `j (j x ⊔ j y) = j (x ⊔ y)` for any nucleus `j` on a Heyting algebra. -/
lemma nucleus_sup_nucleus_eq {H : Type*} [HeytingAlgebra H] (j : Nucleus H) (x y : H) :
    j (j x ⊔ j y) = j (x ⊔ y) :=
  le_antisymm
    ((j.monotone (sup_le (j.monotone le_sup_left) (j.monotone le_sup_right))).trans_eq
      (j.idempotent _))
    (j.monotone (sup_le_sup j.le_apply j.le_apply))

namespace NuclearFixpoint

section Heyting

variable {H : Type*} [HeytingAlgebra H] (j : Nucleus H)

/-- Canonical restriction map `H → NuclearFixpoint j` sending `x ↦ ⟨j x, j.idempotent x⟩`. -/
@[expose] def restrict (x : H) : NuclearFixpoint j :=
  ⟨j x, j.idempotent x⟩

/-- Underlying element of `NuclearFixpoint.restrict j x` is `j x`. -/
@[simp, grind =]
lemma val_restrict (x : H) : (restrict j x).val = j x := rfl

/-- Partial order on `NuclearFixpoint j` inherited from `H`. -/
instance instPartialOrder : PartialOrder (NuclearFixpoint j) :=
  PartialOrder.lift NuclearFixpoint.val (fun _ _ h ↦ NuclearFixpoint.ext h)

/-- Underlying order on `NuclearFixpoint j` coincides with the order on `H`. -/
@[simp]
lemma val_le_val {a b : NuclearFixpoint j} : a.val ≤ b.val ↔ a ≤ b := Iff.rfl

/-- Heyting algebra structure on the fixpoints `NuclearFixpoint j` of a nucleus `j`. -/
instance instHeytingAlgebra : HeytingAlgebra (NuclearFixpoint j) where
  inf a b := ⟨a.val ⊓ b.val, by rw [j.map_inf, a.fixed, b.fixed]⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf
  sup a b := ⟨j (a.val ⊔ b.val), j.idempotent _⟩
  le_sup_left _ _ := le_sup_left.trans j.le_apply
  le_sup_right _ _ := le_sup_right.trans j.le_apply
  sup_le _ _ c hac hbc := (j.monotone (sup_le hac hbc)).trans_eq c.fixed
  top := ⟨⊤, top_le_iff.mp j.le_apply⟩
  le_top _ := le_top
  bot := ⟨j ⊥, j.idempotent ⊥⟩
  bot_le a := (j.monotone bot_le).trans_eq a.fixed
  himp a b := ⟨a.val ⇨ b.val, by rw [← b.fixed, nucleus_map_himp_apply]⟩
  le_himp_iff _ _ _ := le_himp_iff
  compl a := ⟨a.val ⇨ j ⊥, nucleus_map_himp_apply j a.val ⊥⟩
  himp_bot _ := rfl

/-- Underlying value of `⊥ : NuclearFixpoint j` in `H`. -/
@[simp, grind =]
lemma val_bot : (⊥ : NuclearFixpoint j).val = j ⊥ := rfl

/-- Underlying value of `⊤ : NuclearFixpoint j` in `H`. -/
@[simp, grind =]
lemma val_top : (⊤ : NuclearFixpoint j).val = ⊤ := rfl

/-- Underlying value of `a ⊓ b` in `NuclearFixpoint j`. -/
@[simp, grind =]
lemma val_inf (a b : NuclearFixpoint j) : (a ⊓ b).val = a.val ⊓ b.val := rfl

/-- Underlying value of `a ⊔ b` in `NuclearFixpoint j`. -/
@[simp, grind =]
lemma val_sup (a b : NuclearFixpoint j) : (a ⊔ b).val = j (a.val ⊔ b.val) := rfl

/-- Underlying value of `a ⇨ b` in `NuclearFixpoint j`. -/
@[simp, grind =]
lemma val_himp (a b : NuclearFixpoint j) : (a ⇨ b).val = a.val ⇨ b.val := rfl

/-- Order isomorphism between `NuclearFixpoint j` and `j.toSublocale` when `H` is a frame. -/
@[expose] def orderIsoSublocale {L : Type*} [Order.Frame L] (k : Nucleus L) :
    NuclearFixpoint k ≃o k.toSublocale where
  toFun x := ⟨x.val, x.val, x.fixed⟩
  invFun y := ⟨y.1, by rcases y with ⟨x, z, rfl⟩; exact k.idempotent z⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end Heyting

end NuclearFixpoint

/-- The Dummett algebra `D(H, j)` (BH19 Definition 3.24) associated to a Heyting algebra `H` and
nucleus `j : Nucleus H`: carrier `H` equipped with `0_j = j ⊥`, `1_j = ⊤`, `a ∧_j b = a ⊓ b`,
`a ∨_j b = j (a ⊔ b)`, and `a →_j b = a ⇨ j b`. -/
@[expose] def dummettAlgebra {H : Type*} [HeytingAlgebra H] (j : Nucleus H) :
    AlgebraicInterpretation H where
  zero := j ⊥
  one := ⊤
  and := (· ⊓ ·)
  or a b := j (a ⊔ b)
  imp a b := a ⇨ j b
  and_self := inf_idem
  and_trans _ _ _ hab hbc := inf_eq_left.mpr ((inf_eq_left.mp hab).trans (inf_eq_left.mp hbc))
  and_antisymm _ _ hab hba := (inf_eq_left.mp hab).antisymm (inf_eq_left.mp hba)
  and_one := inf_top_eq

/-- Bottom element of `dummettAlgebra j` is `j ⊥`. -/
@[simp, grind =]
lemma dummettAlgebra_zero {H : Type*} [HeytingAlgebra H] (j : Nucleus H) :
    (dummettAlgebra j).zero = j ⊥ := rfl

/-- Top element of `dummettAlgebra j` is `⊤`. -/
@[simp, grind =]
lemma dummettAlgebra_one {H : Type*} [HeytingAlgebra H] (j : Nucleus H) :
    (dummettAlgebra j).one = ⊤ := rfl

/-- Conjunction in `dummettAlgebra j` is `⊓`. -/
@[simp, grind =]
lemma dummettAlgebra_and {H : Type*} [HeytingAlgebra H] (j : Nucleus H) (a b : H) :
    (dummettAlgebra j).and a b = a ⊓ b := rfl

/-- Disjunction in `dummettAlgebra j` is `j (a ⊔ b)`. -/
@[simp, grind =]
lemma dummettAlgebra_or {H : Type*} [HeytingAlgebra H] (j : Nucleus H) (a b : H) :
    (dummettAlgebra j).or a b = j (a ⊔ b) := rfl

/-- Implication in `dummettAlgebra j` is `a ⇨ j b`. -/
@[simp, grind =]
lemma dummettAlgebra_imp {H : Type*} [HeytingAlgebra H] (j : Nucleus H) (a b : H) :
    (dummettAlgebra j).imp a b = a ⇨ j b := rfl

/-- The induced order on `dummettAlgebra j` coincides with `≤` on `H`. -/
@[grind =]
lemma dummettAlgebra_le_iff {H : Type*} [HeytingAlgebra H] (j : Nucleus H) (a b : H) :
    (dummettAlgebra j).le a b ↔ a ≤ b :=
  inf_eq_left

/-- Applying `j` to the evaluation of `φ` in `dummettAlgebra j` under `v : P → H` equals the
Heyting evaluation of `φ` in `NuclearFixpoint j` under `p ↦ NuclearFixpoint.restrict j (v p)`. -/
theorem map_eval_dummettAlgebra {P H : Type*} [HeytingAlgebra H] (j : Nucleus H)
    (v : P → H) (φ : IntFormula P) :
    j ((dummettAlgebra j).eval v φ) =
      (φ.eval (fun p ↦ NuclearFixpoint.restrict j (v p))).val := by
  induction φ with
  | var p => rfl
  | bot =>
    simp only [AlgebraicInterpretation.eval_bot, dummettAlgebra_zero, j.idempotent,
      IntFormula.eval_bot, NuclearFixpoint.val_bot]
  | and φ ψ ihφ ihψ =>
    simp only [AlgebraicInterpretation.eval_and, dummettAlgebra_and, j.map_inf, ihφ, ihψ,
      IntFormula.eval_and, NuclearFixpoint.val_inf]
  | or φ ψ ihφ ihψ =>
    simp only [AlgebraicInterpretation.eval_or, dummettAlgebra_or, j.idempotent, IntFormula.eval_or,
      NuclearFixpoint.val_sup, ← ihφ, ← ihψ, nucleus_sup_nucleus_eq]
  | imp φ ψ ihφ ihψ =>
    simp only [AlgebraicInterpretation.eval_imp, dummettAlgebra_imp, IntFormula.eval_imp,
      NuclearFixpoint.val_himp, ← ihφ, ← ihψ, nucleus_map_himp_apply, nucleus_himp_nucleus_eq]

/-- Frame/sublocale version of `map_eval_dummettAlgebra`: when `H` is a frame, applying `j` to the
evaluation of `φ` in `dummettAlgebra j` equals the underlying element of the evaluation of `φ` in
the sublocale `j.toSublocale` under `p ↦ j.toSublocale.restrict (v p)`. -/
theorem map_eval_dummettAlgebra_sublocale {P H : Type*} [Order.Frame H] (j : Nucleus H)
    (v : P → H) (φ : IntFormula P) :
    j ((dummettAlgebra j).eval v φ) =
      ((φ.eval (fun p ↦ j.toSublocale.restrict (v p)) : j.toSublocale) : H) := by
  induction φ with
  | var p =>
    rw [AlgebraicInterpretation.eval_var, IntFormula.eval_var, Nucleus.restrict_toSublocale]
  | bot =>
    rw [AlgebraicInterpretation.eval_bot, dummettAlgebra_zero, j.idempotent, IntFormula.eval_bot,
      Sublocale.coe_bot_carrier, Nucleus.toNucleus_toSublocale]
  | and φ ψ ihφ ihψ =>
    rw [AlgebraicInterpretation.eval_and, dummettAlgebra_and, j.map_inf, ihφ, ihψ,
      IntFormula.eval_and, Sublocale.coe_inf]
  | or φ ψ ihφ ihψ =>
    set a := IntFormula.eval (fun p ↦ j.toSublocale.restrict (v p)) φ
    set b := IntFormula.eval (fun p ↦ j.toSublocale.restrict (v p)) ψ
    have ha : j.toSublocale.restrict a.1 = a := Sublocale.restrict_of_mem a.2
    have hb : j.toSublocale.restrict b.1 = b := Sublocale.restrict_of_mem b.2
    have hab : a ⊔ b = j.toSublocale.restrict (a.1 ⊔ b.1) := by
      rw [map_sup, ha, hb]
    have hsup : ((a ⊔ b : j.toSublocale) : H) = j (a.1 ⊔ b.1) := by
      rw [hab, Nucleus.restrict_toSublocale]
    rw [AlgebraicInterpretation.eval_or, dummettAlgebra_or, j.idempotent, IntFormula.eval_or]
    change j ((dummettAlgebra j).eval v φ ⊔ (dummettAlgebra j).eval v ψ) =
      ((a ⊔ b : j.toSublocale) : H)
    rw [hsup, ← ihφ, ← ihψ, nucleus_sup_nucleus_eq]
  | imp φ ψ ihφ ihψ =>
    rw [AlgebraicInterpretation.eval_imp, dummettAlgebra_imp, IntFormula.eval_imp,
      Sublocale.coe_himp, ← ihφ, ← ihψ, nucleus_map_himp_apply, nucleus_himp_nucleus_eq]

/-- Every intuitionistically provable formula (`IntProvable ∅ φ`) evaluates to `⊤` in every
Dummett algebra `dummettAlgebra j` under every valuation `v : P → H` (Bezhanishvili–Holliday
soundness for Dummett algebras). -/
theorem eval_dummettAlgebra_eq_one_of_intProvable {P H : Type*} [HeytingAlgebra H]
    (j : Nucleus H) {φ : IntFormula P} (hφ : IntProvable ∅ φ) (v : P → H) :
    (dummettAlgebra j).eval v φ = ⊤ := by
  induction φ with
  | var p =>
    exact (Bool.false_ne_true
      (hφ.eval_eq_top (v := fun _ ↦ false) (IntFormula.modelsTheory_empty _))).elim
  | bot =>
    exact (IntProvable.not_intProvable_empty_bot hφ).elim
  | and φ₁ φ₂ ih₁ ih₂ =>
    rw [AlgebraicInterpretation.eval_and, dummettAlgebra_and, ih₁ hφ.and_elim_left,
      ih₂ hφ.and_elim_right, inf_top_eq]
  | or φ₁ φ₂ ih₁ ih₂ =>
    rcases IntProvable.empty_or_iff.mp hφ with h₁ | h₂
    · rw [AlgebraicInterpretation.eval_or, dummettAlgebra_or, ih₁ h₁, top_sup_eq,
        top_le_iff.mp j.le_apply]
    · rw [AlgebraicInterpretation.eval_or, dummettAlgebra_or, ih₂ h₂, sup_top_eq,
        top_le_iff.mp j.le_apply]
  | imp φ₁ φ₂ _ _ =>
    let w : P → NuclearFixpoint j := fun p ↦ NuclearFixpoint.restrict j (v p)
    have htop : ((φ₁.imp φ₂).eval w).val = ⊤ := by
      rw [IntProvable.eval_eq_top hφ (IntFormula.modelsTheory_empty w), NuclearFixpoint.val_top]
    rw [← map_eval_dummettAlgebra j v (φ₁.imp φ₂)] at htop
    simpa [nucleus_map_himp_apply] using htop

private lemma eval_dummettAlgebra_bot {P H : Type*} [HeytingAlgebra H] (v : P → H)
    (φ : IntFormula P) :
    (dummettAlgebra (⊥ : Nucleus H)).eval v φ = φ.eval v := by
  induction φ with
  | var _ => rfl
  | bot => simp
  | and a b iha ihb => simp [iha, ihb]
  | or a b iha ihb => simp [iha, ihb]
  | imp a b iha ihb => simp [iha, ihb]

/-- Completeness direction and full equivalence for Dummett algebras (Bezhanishvili–Holliday):
`∅ ⊢_IPC φ` holds if and only if `φ` evaluates to `⊤` in `dummettAlgebra j` for every Heyting
algebra `H` and nucleus `j : Nucleus H`. -/
theorem intProvable_empty_iff_forall_dummettAlgebra {P : Type u} (φ : IntFormula P) :
    IntProvable (∅ : Set (IntFormula P)) φ ↔
      ∀ (H : Type u) [HeytingAlgebra H] (j : Nucleus H) (v : P → H),
        (dummettAlgebra j).eval v φ = ⊤ := by
  refine ⟨fun hφ H _ j v ↦ eval_dummettAlgebra_eq_one_of_intProvable j hφ v, fun h ↦ ?_⟩
  rw [IntProvable.iff_forall_eval_eq_top]
  intro H _ v _
  rw [← eval_dummettAlgebra_bot v φ]
  exact h H (⊥ : Nucleus H) v

private lemma fin3_frame_himp_two_one :
    @HImp.himp (Fin 3) Order.Frame.toHeytingAlgebra.toHImp 2 1 = (1 : Fin 3) := by
  let _ : HeytingAlgebra (Fin 3) := Order.Frame.toHeytingAlgebra
  refine le_antisymm ?_ (le_himp_iff.mpr (by decide))
  by_contra hlt
  have hge : (2 : Fin 3) ≤ (2 : Fin 3) ⇨ 1 := by
    rcases Fin.exists_fin_succ.mp ⟨(2 : Fin 3) ⇨ 1, rfl⟩ with _ | _
    · exact (hlt (by decide)).elim
    · exact (hlt (by decide)).elim
  have hle1 : (2 : Fin 3) ≤ 1 := by
    simpa using (le_himp_iff.mp hge : (2 : Fin 3) ⊓ 2 ≤ 1)
  exact (by decide : ¬ ((2 : Fin 3) ≤ 1)) hle1

private lemma fin3_frame_dummett_le_iff (a b : Fin 3) :
    (@dummettAlgebra (Fin 3) Order.Frame.toHeytingAlgebra
      (Nucleus.closedNucleus (1 : Fin 3))).le a b ↔ a ≤ b := by
  let _ : HeytingAlgebra (Fin 3) := Order.Frame.toHeytingAlgebra
  exact inf_eq_left

/-- On `Fin 3` with the closed nucleus `j := Nucleus.closedNucleus 1`, the Dummett algebra
`dummettAlgebra j` is not a Heyting algebra because `2 ⊓ (2 ⇨ j 0) = 1 ≠ 0 = 2 ⊓ 0`. -/
theorem not_isHeytingAlgebra_dummettAlgebra_fin3 :
    let j := Nucleus.closedNucleus (1 : Fin 3)
    ¬ ∃ inst : HeytingAlgebra (Fin 3),
      @AlgebraicInterpretation.ofHeytingAlgebra (Fin 3) inst =
        @dummettAlgebra (Fin 3) Order.Frame.toHeytingAlgebra j := by
  intro j
  rintro ⟨inst, h⟩
  have hlaw := @inf_himp_self (Fin 3) inst.toGeneralizedHeytingAlgebra (2 : Fin 3) (0 : Fin 3)
  have hand : @Min.min (Fin 3) inst.toMin =
      (@dummettAlgebra (Fin 3) Order.Frame.toHeytingAlgebra j).and :=
    congrArg AlgebraicInterpretation.and h
  have himp : @HImp.himp (Fin 3) inst.toHImp =
      (@dummettAlgebra (Fin 3) Order.Frame.toHeytingAlgebra j).imp :=
    congrArg AlgebraicInterpretation.imp h
  change @Min.min (Fin 3) inst.toMin 2 (@HImp.himp (Fin 3) inst.toHImp 2 0) =
    @Min.min (Fin 3) inst.toMin 2 0 at hlaw
  rw [hand, himp] at hlaw
  have hj0 : j 0 = 1 := by decide
  have himp20 : (@dummettAlgebra (Fin 3) Order.Frame.toHeytingAlgebra j).imp 2 0 = 1 := by
    change @HImp.himp (Fin 3) Order.Frame.toHeytingAlgebra.toHImp 2 (j 0) = 1
    rw [hj0, fin3_frame_himp_two_one]
  have hand21 : (@dummettAlgebra (Fin 3) Order.Frame.toHeytingAlgebra j).and 2 1 = 1 := by
    decide
  have hand20 : (@dummettAlgebra (Fin 3) Order.Frame.toHeytingAlgebra j).and 2 0 = 0 := by
    decide
  rw [himp20, hand21, hand20] at hlaw
  exact (by decide : (1 : Fin 3) ≠ 0) hlaw

/-- On `Fin 3` with the closed nucleus `Nucleus.closedNucleus 1`, `dummettAlgebra j` is not
consistent with `IntProvable` (via `toHeytingAlgebra`). -/
theorem not_consistentWith_dummettAlgebra_fin3 :
    ¬ (@dummettAlgebra (Fin 3) Order.Frame.toHeytingAlgebra
      (Nucleus.closedNucleus (1 : Fin 3))).ConsistentWith (IntProvable (P := ℕ)) := fun h ↦
  not_isHeytingAlgebra_dummettAlgebra_fin3
    ⟨(@dummettAlgebra (Fin 3) Order.Frame.toHeytingAlgebra
      (Nucleus.closedNucleus (1 : Fin 3))).toHeytingAlgebra h, rfl⟩

/-- Direct Modus Ponens countermodel showing that `dummettAlgebra (Nucleus.closedNucleus 1)` on
`Fin 3` is not consistent with `IntProvable`: `p₀, p₀ → p₁ ⊢_IPC p₁` fails for `v 0 = 2`,
`v 1 = 0`, and lower bound `c = 1`. -/
theorem not_consistentWith_dummettAlgebra_fin3_direct :
    ¬ (@dummettAlgebra (Fin 3) Order.Frame.toHeytingAlgebra
      (Nucleus.closedNucleus (1 : Fin 3))).ConsistentWith (IntProvable (P := ℕ)) := by
  intro hcons
  let Γ : Finset (IntFormula ℕ) := {IntFormula.var 0, (IntFormula.var 0).imp (.var 1)}
  have hmp : IntProvable (↑Γ) (.var 1) :=
    IntProvable.mp
      (.hyp (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
      (.hyp (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)))
  let v : ℕ → Fin 3 := fun n ↦ if n = 0 then 2 else 0
  have hj0 : Nucleus.closedNucleus (1 : Fin 3) 0 = 1 := by decide
  have hle := hcons Γ (.var 1) hmp v 1 fun ψ hψ ↦ by
    rcases Finset.mem_insert.mp hψ with rfl | hψ'
    · rw [AlgebraicInterpretation.eval_var, fin3_frame_dummett_le_iff]
      decide
    · rw [Finset.mem_singleton.mp hψ']
      change (@dummettAlgebra (Fin 3) Order.Frame.toHeytingAlgebra
        (Nucleus.closedNucleus (1 : Fin 3))).le 1
        (@HImp.himp (Fin 3) Order.Frame.toHeytingAlgebra.toHImp 2
          (Nucleus.closedNucleus (1 : Fin 3) 0))
      rw [hj0, fin3_frame_himp_two_one, fin3_frame_dummett_le_iff]
  rw [AlgebraicInterpretation.eval_var, fin3_frame_dummett_le_iff] at hle
  exact (by decide : ¬ ((1 : Fin 3) ≤ 0)) hle

/-- Every Heyting algebra yields an algebraic interpretation consistent with `IntProvable`. -/
theorem heytingAlgebra_consistentWith {P H : Type*} [HeytingAlgebra H] :
    (AlgebraicInterpretation.ofHeytingAlgebra H).ConsistentWith (IntProvable (P := P)) := by
  rw [AlgebraicInterpretation.consistentWith_iff_consistentWithSet_intProvable]
  intro Γ φ hΓ v c hc
  rw [AlgebraicInterpretation.le_iff, eval_heytingAlgebra_eq]
  change c ⊓ φ.eval v = c
  rw [inf_eq_left]
  induction hΓ with
  | @hyp ψ hmem =>
    have hψ := hc _ hmem
    rw [AlgebraicInterpretation.le_iff, eval_heytingAlgebra_eq] at hψ
    change c ⊓ ψ.eval v = c at hψ
    exact inf_eq_left.mp hψ
  | mp _ _ ih₁ ih₂ =>
    exact (inf_eq_left.mpr ih₂) ▸ le_himp_iff.mp ih₁
  | axI1 _ _ | axI2 _ _ _ | axC1 _ _ | axC2 _ _ | axC3 _ _
  | axD1 _ _ | axD2 _ _ | axD3 _ _ _ | axEFQ _ =>
    refine le_top.trans (IntProvable.eval_eq_top ?_ (IntFormula.modelsTheory_empty v)).ge
    first
      | exact .axI1 _ _ | exact .axI2 _ _ _ | exact .axC1 _ _ | exact .axC2 _ _
      | exact .axC3 _ _ | exact .axD1 _ _ | exact .axD2 _ _ | exact .axD3 _ _ _ | exact .axEFQ _

/-- Every Boolean algebra yields an algebraic interpretation consistent with
`ClassicIntProvable`. -/
theorem booleanAlgebra_consistentWith {P B : Type*} [BooleanAlgebra B] :
    (AlgebraicInterpretation.ofBooleanAlgebra B).ConsistentWith
      (ClassicIntProvable (P := P)) := by
  rw [AlgebraicInterpretation.consistentWith_iff_consistentWithSet_classicIntProvable]
  intro Γ φ hΓ v c hc
  refine (AlgebraicInterpretation.consistentWith_iff_consistentWithSet_intProvable
    (AlgebraicInterpretation.ofHeytingAlgebra B)).mp heytingAlgebra_consistentWith
    (Γ ∪ ClassicIntProvable.dneSet P) φ hΓ v c fun ψ hψ ↦ ?_
  rcases hψ with hmem | ⟨α, rfl⟩
  · exact hc ψ hmem
  · rw [AlgebraicInterpretation.le_iff, eval_heytingAlgebra_eq]
    change c ⊓ (α.neg.neg.imp α).eval v = c
    simp

/-- Positive non-vacuity witness: `Fin 3` carries a nontrivial algebraic interpretation consistent
with `IntProvable` that is not a Boolean algebra. -/
theorem exists_nontrivial_consistent_algebraicInterpretation :
    ∃ (A : Type) (_ : Nontrivial A) (A_alg : AlgebraicInterpretation A),
      A_alg.ConsistentWith (IntProvable (P := ℕ)) ∧
        ¬ ∃ inst : BooleanAlgebra A,
          @AlgebraicInterpretation.ofBooleanAlgebra A inst = A_alg := by
  refine ⟨Fin 3, inferInstance, AlgebraicInterpretation.ofHeytingAlgebra (Fin 3),
    heytingAlgebra_consistentWith, ?_⟩
  rintro ⟨inst, h⟩
  have h1 : @Max.max (Fin 3) inst.toMax 1 (@Compl.compl (Fin 3) inst.toCompl 1) =
      @Top.top (Fin 3) inst.toTop :=
    @sup_compl_eq_top (Fin 3) (1 : Fin 3) inst
  have hsup : @Max.max (Fin 3) inst.toMax =
      (AlgebraicInterpretation.ofHeytingAlgebra (Fin 3)).or :=
    congrArg AlgebraicInterpretation.or h
  have himp : @HImp.himp (Fin 3) inst.toHImp =
      (AlgebraicInterpretation.ofHeytingAlgebra (Fin 3)).imp :=
    congrArg AlgebraicInterpretation.imp h
  have hbot : @Bot.bot (Fin 3) inst.toBot =
      (AlgebraicInterpretation.ofHeytingAlgebra (Fin 3)).zero :=
    congrArg AlgebraicInterpretation.zero h
  have htop : @Top.top (Fin 3) inst.toTop =
      (AlgebraicInterpretation.ofHeytingAlgebra (Fin 3)).one :=
    congrArg AlgebraicInterpretation.one h
  have hcompl1 : @Compl.compl (Fin 3) inst.toCompl 1 =
      (AlgebraicInterpretation.ofHeytingAlgebra (Fin 3)).imp 1
        (AlgebraicInterpretation.ofHeytingAlgebra (Fin 3)).zero := by
    rw [← @himp_bot (Fin 3) inst.toBiheytingAlgebra.toHeytingAlgebra 1]
    change @HImp.himp (Fin 3) inst.toHImp 1 (@Bot.bot (Fin 3) inst.toBot) = _
    rw [himp, hbot]
  rw [hsup, hcompl1, htop] at h1
  exact (by decide : (AlgebraicInterpretation.ofHeytingAlgebra (Fin 3)).or 1
    ((AlgebraicInterpretation.ofHeytingAlgebra (Fin 3)).imp 1
      (AlgebraicInterpretation.ofHeytingAlgebra (Fin 3)).zero) ≠
    (AlgebraicInterpretation.ofHeytingAlgebra (Fin 3)).one) h1

/-- Positive non-vacuity witness for classical logic: `Bool` carries a nontrivial algebraic
interpretation consistent with `ClassicIntProvable`. -/
theorem exists_nontrivial_consistent_boolean_algebraicInterpretation :
    ∃ (A : Type) (_ : Nontrivial A) (A_alg : AlgebraicInterpretation A),
      A_alg.ConsistentWith (ClassicIntProvable (P := ℕ)) :=
  ⟨Bool, inferInstance, AlgebraicInterpretation.ofBooleanAlgebra Bool,
    booleanAlgebra_consistentWith⟩

/-! ### Primitive-`⊤` Algebraic Syntax and Evaluation (Section 4, Footnote 7) -/

section PrimitiveTopAlgebraicSyntax

/-- Propositional syntax algebra in the Section 4 signature `{0, 1, ∧, ∨, →}` with a primitive
syntactic verum constant `top` (`⊤`), interpreted by `A_alg.one`. -/
inductive AlgIntFormula (P : Type u) : Type u where
  /-- Atomic propositional variable `p : P`. -/
  | var (p : P) : AlgIntFormula P
  /-- Primitive syntactic falsum constant `⊥` (`0`). -/
  | bot : AlgIntFormula P
  /-- Primitive syntactic verum constant `⊤` (`1`). -/
  | top : AlgIntFormula P
  /-- Binary conjunction `φ ∧ ψ`. -/
  | and (φ ψ : AlgIntFormula P) : AlgIntFormula P
  /-- Binary disjunction `φ ∨ ψ`. -/
  | or (φ ψ : AlgIntFormula P) : AlgIntFormula P
  /-- Binary implication `φ → ψ`. -/
  | imp (φ ψ : AlgIntFormula P) : AlgIntFormula P
  deriving DecidableEq

/-- Definitional translation from `AlgIntFormula P` to `IntFormula P` sending `top` to `⊥ → ⊥`. -/
@[expose] def AlgIntFormula.toIntFormula {P : Type*} : AlgIntFormula P → IntFormula P
  | .var p => .var p | .bot => .bot | .top => IntFormula.top
  | .and φ ψ => φ.toIntFormula.and ψ.toIntFormula
  | .or φ ψ => φ.toIntFormula.or ψ.toIntFormula
  | .imp φ ψ => φ.toIntFormula.imp ψ.toIntFormula

/-- Canonical embedding of `IntFormula P` into the primitive-`⊤` syntax `AlgIntFormula P`. -/
@[expose] def AlgIntFormula.ofIntFormula {P : Type*} : IntFormula P → AlgIntFormula P
  | .var p => .var p | .bot => .bot
  | .and φ ψ => .and (ofIntFormula φ) (ofIntFormula ψ)
  | .or φ ψ => .or (ofIntFormula φ) (ofIntFormula ψ)
  | .imp φ ψ => .imp (ofIntFormula φ) (ofIntFormula ψ)

/-- `AlgIntFormula.toIntFormula` is a left inverse to `AlgIntFormula.ofIntFormula`. -/
@[simp]
lemma AlgIntFormula.toIntFormula_ofIntFormula {P : Type*} (φ : IntFormula P) :
    (AlgIntFormula.ofIntFormula φ).toIntFormula = φ := by
  induction φ <;> simp [AlgIntFormula.ofIntFormula, AlgIntFormula.toIntFormula, *]

/-- Intuitionistic provability over `AlgIntFormula P`. -/
@[expose] def AlgIntFormula.IntProvable {P : Type*}
    (Γ : Set (AlgIntFormula P)) (φ : AlgIntFormula P) : Prop :=
  _root_.IntProvable (AlgIntFormula.toIntFormula '' Γ) φ.toIntFormula

/-- Classical provability over `AlgIntFormula P`. -/
@[expose] def AlgIntFormula.ClassicIntProvable {P : Type*}
    (Γ : Set (AlgIntFormula P)) (φ : AlgIntFormula P) : Prop :=
  _root_.ClassicIntProvable (AlgIntFormula.toIntFormula '' Γ) φ.toIntFormula

/-- Syntactic verum `AlgIntFormula.top` is intuitionistically provable from `∅`. -/
theorem AlgIntFormula.intProvable_top {P : Type*} :
    AlgIntFormula.IntProvable (P := P) ∅ .top := by
  simpa [AlgIntFormula.IntProvable, AlgIntFormula.toIntFormula, IntFormula.top_def] using
    _root_.IntProvable.top

/-- Recursive evaluation of `φ : AlgIntFormula P` in `A_alg`, sending `.top` to `A_alg.one`. -/
@[expose] def AlgebraicInterpretation.evalAlg {P A : Type*} (A_alg : AlgebraicInterpretation A)
    (v : P → A) : AlgIntFormula P → A
  | .var p => v p | .bot => A_alg.zero | .top => A_alg.one
  | .and φ ψ => A_alg.and (A_alg.evalAlg v φ) (A_alg.evalAlg v ψ)
  | .or φ ψ => A_alg.or (A_alg.evalAlg v φ) (A_alg.evalAlg v ψ)
  | .imp φ ψ => A_alg.imp (A_alg.evalAlg v φ) (A_alg.evalAlg v ψ)

/-- Evaluation of `AlgIntFormula.ofIntFormula φ` under `evalAlg` agrees with `eval`. -/
@[simp]
lemma AlgebraicInterpretation.evalAlg_ofIntFormula {P A : Type*}
    (A_alg : AlgebraicInterpretation A) (v : P → A) (φ : IntFormula P) :
    A_alg.evalAlg v (AlgIntFormula.ofIntFormula φ) = A_alg.eval v φ := by
  induction φ <;> simp [AlgIntFormula.ofIntFormula, AlgebraicInterpretation.evalAlg, *]

/-- Whenever `A_alg.imp A_alg.zero A_alg.zero = A_alg.one`, `evalAlg` agrees with `eval` along
`AlgIntFormula.toIntFormula`. -/
lemma AlgebraicInterpretation.evalAlg_eq_eval_toIntFormula {P A : Type*}
    {A_alg : AlgebraicInterpretation A} (h_top : A_alg.imp A_alg.zero A_alg.zero = A_alg.one)
    (v : P → A) (φ : AlgIntFormula P) :
    A_alg.evalAlg v φ = A_alg.eval v φ.toIntFormula := by
  induction φ with
  | var _ | bot => rfl
  | top => simp [AlgebraicInterpretation.evalAlg, AlgIntFormula.toIntFormula,
      IntFormula.top_def, h_top]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp [AlgebraicInterpretation.evalAlg, AlgIntFormula.toIntFormula, ih₁, ih₂]

/-- Inequality-based consistency of `A_alg` with a consequence relation on `AlgIntFormula P`. -/
@[expose] def AlgebraicInterpretation.ConsistentWithAlg {P A : Type*}
    (A_alg : AlgebraicInterpretation A)
    (entails : Set (AlgIntFormula P) → AlgIntFormula P → Prop) : Prop :=
  ∀ (Γ : Finset (AlgIntFormula P)) (φ : AlgIntFormula P), entails (↑Γ) φ →
    ∀ (v : P → A) (c : A),
      (∀ ψ ∈ Γ, A_alg.le c (A_alg.evalAlg v ψ)) → A_alg.le c (A_alg.evalAlg v φ)

/-- Consistency with `AlgIntFormula.IntProvable` is equivalent to consistency with `IntProvable`. -/
theorem AlgebraicInterpretation.consistentWithAlg_iff_consistentWith_intProvable
    {P A : Type*} (A_alg : AlgebraicInterpretation A) :
    A_alg.ConsistentWithAlg (AlgIntFormula.IntProvable (P := P)) ↔
      A_alg.ConsistentWith (IntProvable (P := P)) := by
  classical
  refine ⟨fun h Γ φ hΓ v c hc ↦ ?_, fun h Γ φ hΓ v c hc ↦ ?_⟩
  · have hΓ' : AlgIntFormula.IntProvable (↑(Γ.image AlgIntFormula.ofIntFormula))
        (AlgIntFormula.ofIntFormula φ) := by
      simpa [AlgIntFormula.IntProvable, Finset.coe_image, Set.image_image] using hΓ
    have hle := h (Γ.image AlgIntFormula.ofIntFormula) (AlgIntFormula.ofIntFormula φ) hΓ' v c
      fun ψ hψ ↦ by
        rcases Finset.mem_image.mp hψ with ⟨α, hα, rfl⟩
        simpa using hc α hα
    simpa using hle
  · have htop : A_alg.imp A_alg.zero A_alg.zero = A_alg.one := by
      have h0 := A_alg.eval_eq_one_of_entails_empty h IntProvable.top (fun _ ↦ A_alg.zero)
      simpa [IntFormula.top_def] using h0
    rw [A_alg.evalAlg_eq_eval_toIntFormula htop v φ]
    exact h (Γ.image AlgIntFormula.toIntFormula) φ.toIntFormula
      (by simpa [AlgIntFormula.IntProvable, Finset.coe_image] using hΓ) v c fun ψ hψ ↦ by
        rcases Finset.mem_image.mp hψ with ⟨α, hα, rfl⟩
        rw [← A_alg.evalAlg_eq_eval_toIntFormula htop v α]
        exact hc α hα

/-- Consistency with `AlgIntFormula.ClassicIntProvable` is equivalent to consistency with
`ClassicIntProvable`. -/
theorem AlgebraicInterpretation.consistentWithAlg_iff_consistentWith_classicIntProvable
    {P A : Type*} (A_alg : AlgebraicInterpretation A) :
    A_alg.ConsistentWithAlg (AlgIntFormula.ClassicIntProvable (P := P)) ↔
      A_alg.ConsistentWith (ClassicIntProvable (P := P)) := by
  classical
  refine ⟨fun h Γ φ hΓ v c hc ↦ ?_, fun h Γ φ hΓ v c hc ↦ ?_⟩
  · have hΓ' : AlgIntFormula.ClassicIntProvable (↑(Γ.image AlgIntFormula.ofIntFormula))
        (AlgIntFormula.ofIntFormula φ) := by
      simpa [AlgIntFormula.ClassicIntProvable, Finset.coe_image, Set.image_image] using hΓ
    have hle := h (Γ.image AlgIntFormula.ofIntFormula) (AlgIntFormula.ofIntFormula φ) hΓ' v c
      fun ψ hψ ↦ by
        rcases Finset.mem_image.mp hψ with ⟨α, hα, rfl⟩
        simpa using hc α hα
    simpa using hle
  · have htop : A_alg.imp A_alg.zero A_alg.zero = A_alg.one := by
      have h0 := A_alg.eval_eq_one_of_entails_empty h IntProvable.top.toClassic (fun _ ↦ A_alg.zero)
      simpa [IntFormula.top_def] using h0
    rw [A_alg.evalAlg_eq_eval_toIntFormula htop v φ]
    exact h (Γ.image AlgIntFormula.toIntFormula) φ.toIntFormula
      (by simpa [AlgIntFormula.ClassicIntProvable, Finset.coe_image] using hΓ) v c fun ψ hψ ↦ by
        rcases Finset.mem_image.mp hψ with ⟨α, hα, rfl⟩
        rw [← A_alg.evalAlg_eq_eval_toIntFormula htop v α]
        exact hc α hα

/-- Biconditional algebraic categoricity for `IntProvable` (Theorem 4.3(1)). -/
theorem algebraicCategoricity_ipc_iff {P A : Type*} [Infinite P]
    (A_alg : AlgebraicInterpretation A) :
    A_alg.ConsistentWith (IntProvable (P := P)) ↔
      ∃ inst : HeytingAlgebra A, @AlgebraicInterpretation.ofHeytingAlgebra A inst = A_alg :=
  ⟨algebraicCategoricity_ipc_of_infinite A_alg, fun ⟨_, h⟩ ↦
    h ▸ heytingAlgebra_consistentWith⟩

/-- Biconditional algebraic categoricity for `ClassicIntProvable` (Theorem 4.3(2)). -/
theorem algebraicCategoricity_cpc_iff {P A : Type*} [Infinite P]
    (A_alg : AlgebraicInterpretation A) :
    A_alg.ConsistentWith (ClassicIntProvable (P := P)) ↔
      ∃ inst : BooleanAlgebra A, @AlgebraicInterpretation.ofBooleanAlgebra A inst = A_alg :=
  ⟨algebraicCategoricity_cpc_of_infinite A_alg, fun ⟨_, h⟩ ↦
    h ▸ booleanAlgebra_consistentWith⟩

/-- Biconditional algebraic categoricity for primitive-`⊤` `AlgIntFormula.IntProvable`. -/
theorem algebraicCategoricity_alg_ipc_iff {P A : Type*} [Infinite P]
    (A_alg : AlgebraicInterpretation A) :
    A_alg.ConsistentWithAlg (AlgIntFormula.IntProvable (P := P)) ↔
      ∃ inst : HeytingAlgebra A, @AlgebraicInterpretation.ofHeytingAlgebra A inst = A_alg :=
  A_alg.consistentWithAlg_iff_consistentWith_intProvable.trans
    (algebraicCategoricity_ipc_iff A_alg)

/-- Biconditional algebraic categoricity for primitive-`⊤` `AlgIntFormula.ClassicIntProvable`. -/
theorem algebraicCategoricity_alg_cpc_iff {P A : Type*} [Infinite P]
    (A_alg : AlgebraicInterpretation A) :
    A_alg.ConsistentWithAlg (AlgIntFormula.ClassicIntProvable (P := P)) ↔
      ∃ inst : BooleanAlgebra A, @AlgebraicInterpretation.ofBooleanAlgebra A inst = A_alg :=
  A_alg.consistentWithAlg_iff_consistentWith_classicIntProvable.trans
    (algebraicCategoricity_cpc_iff A_alg)

/-- Every intuitionistically provable primitive-`⊤` formula evaluates to `⊤` in
`dummettAlgebra j`. -/
theorem evalAlg_dummettAlgebra_eq_one_of_intProvable {P H : Type*} [HeytingAlgebra H]
    (j : Nucleus H) {φ : AlgIntFormula P}
    (hφ : AlgIntFormula.IntProvable ∅ φ) (v : P → H) :
    (dummettAlgebra j).evalAlg v φ = ⊤ := by
  have htop : (dummettAlgebra j).imp (dummettAlgebra j).zero (dummettAlgebra j).zero =
      (dummettAlgebra j).one := by
    simp [dummettAlgebra, j.idempotent]
  rw [(dummettAlgebra j).evalAlg_eq_eval_toIntFormula htop v φ]
  exact eval_dummettAlgebra_eq_one_of_intProvable j
    (by simpa [AlgIntFormula.IntProvable] using hφ) v

/-- On `Fin 3` with `Nucleus.closedNucleus 1`, `dummettAlgebra` is not consistent with
`AlgIntFormula.IntProvable`. -/
theorem not_consistentWithAlg_dummettAlgebra_fin3 :
    ¬ (@dummettAlgebra (Fin 3) Order.Frame.toHeytingAlgebra
      (Nucleus.closedNucleus (1 : Fin 3))).ConsistentWithAlg
      (AlgIntFormula.IntProvable (P := ℕ)) := by
  rw [AlgebraicInterpretation.consistentWithAlg_iff_consistentWith_intProvable]
  exact not_consistentWith_dummettAlgebra_fin3

end PrimitiveTopAlgebraicSyntax

end Papers.arxiv_2207_14705
