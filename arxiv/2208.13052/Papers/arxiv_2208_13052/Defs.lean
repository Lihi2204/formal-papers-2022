module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tapani Hyttinen, Jouko Väänänen, "On highly
   equivalent non-isomorphic countable models of arithmetic and set theory", arXiv:2208.13052,
   https://arxiv.org/abs/2208.13052. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.BackAndForth.PartialIsomorphism
public import PaperLib.ModelTheory.LinearOrder.StrictOrder
public import PaperLib.ModelTheory.Arithmetic.PeanoTheory
public import Mathlib.ModelTheory.Substructures
public import Mathlib.ModelTheory.ElementarySubstructures
public import Mathlib.SetTheory.Cardinal.Aleph

import PaperLib.ModelTheory.BackAndForth.RelationalBridge
import Mathlib.ModelTheory.Encoding
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Infinitary Equivalence, Scott Height, Shelah Theories (`A1`–`A3`), and Definable Skolem Hulls

This module establishes the shared definitions and canonical APIs for the formalization of
Tapani Hyttinen and Jouko Väänänen, *"On highly equivalent non-isomorphic countable models of
arithmetic and set theory"* (`arXiv:2208.13052`), strictly under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_13052.InfEquivLt`, `Papers.arxiv_2208_13052.InfEquivLe`,
  `Papers.arxiv_2208_13052.InfEquivWLt`, `Papers.arxiv_2208_13052.InfEquivWLe`,
  `Papers.arxiv_2208_13052.TupleInfEquivLe`, `Papers.arxiv_2208_13052.TupleInfEquivLt`,
  `Papers.arxiv_2208_13052.SelfStabilizesInfLe`,
  `Papers.arxiv_2208_13052.scottHeightGeneral`: infinitary equivalence at quantifier rank `< α`
  and `≤ α`, full `L_{∞ω}` equivalence across branching carriers, tuple equivalence, internal
  stabilization, and the general Scott height.
- `Papers.arxiv_2208_13052.ltRel`, `Papers.arxiv_2208_13052.arithLtFormula`,
  `Papers.arxiv_2208_13052.strictLinearOrderSent`,
  `Papers.arxiv_2208_13052.a1LeastSent`, `Papers.arxiv_2208_13052.a2PredSent`,
  `Papers.arxiv_2208_13052.a3NoMaxSent`, `Papers.arxiv_2208_13052.IsShelahTheory`:
  first-order formulation of the strict linear order axioms and Shelah's conditions `A1`–`A3`
  with respect to a definable strict order formula `ltF`.
- `Papers.arxiv_2208_13052.skolemGraphFormula`, `Papers.arxiv_2208_13052.skolemLanguage`,
  `Papers.arxiv_2208_13052.definableSkolemFn`,
  `Papers.arxiv_2208_13052.definableSkolemStructure`, `Papers.arxiv_2208_13052.skolemHull`,
  `Papers.arxiv_2208_13052.skolemTermGraphFormula`: canonical parameter-free definable Skolem
  functions, Skolem hulls as elementary substructures, and first-order graph formulas for all
  Skolem terms.
- `Papers.arxiv_2208_13052.peanoTheory_isShelahTheory`: verification that
  `FirstOrder.Arithmetic.peanoTheory` satisfies `IsShelahTheory`.

## Source correspondence & notes

- `main.tex` (`arXiv:2208.13052v1`), lines 75–81 (`\equiv^\alpha`, `InfEquivWLt` / `InfEquivLt`),
  lines 104–115 (`A1`–`A3`, `SH(A)`), lines 204–206 (`scottHeightGeneral`).
- The `qrank < α` vs `qrank ≤ α` discrepancy in Proposition 1 and Scott height is documented under
  `## Formalization Notes` in `README.md`.
-/

public section

namespace Papers.arxiv_2208_13052

open FirstOrder FirstOrder.Language
open scoped Ordinal

section InfinitaryEquivalence

universe u v uκ uμ o w w' w''

variable (L : Language.{u, v}) (κ : Type uκ)

/-- Strict-rank `L_{∞ω}` sentence equivalence `M ≡^{< α}_{κ} N`: `M` and `N` satisfy the same
`L_{∞ω}` sentences over branching carrier `κ` of quantifier rank strictly below `α`. -/
@[expose] def InfEquivLt (α : Ordinal.{o}) (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] : Prop :=
  ∀ φ : L.SentenceInf κ, Ordinal.lift.{o} φ.qrank < Ordinal.lift.{uκ} α →
    (φ.Realize M ↔ φ.Realize N)

/-- Exact-rank `L_{∞ω}` sentence equivalence `M ≡^{≤ α}_{κ} N`: `M` and `N` satisfy the same
`L_{∞ω}` sentences over branching carrier `κ` of quantifier rank at most `α`. -/
@[expose] def InfEquivLe (α : Ordinal.{o}) (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] : Prop :=
  ∀ φ : L.SentenceInf κ, Ordinal.lift.{o} φ.qrank ≤ Ordinal.lift.{uκ} α →
    (φ.Realize M ↔ φ.Realize N)

/-- Full strict-rank `L_{∞ω}` sentence equivalence `M ≡^{< α}_{∞ω} N`: `M` and `N` satisfy the same
`L_{∞ω}` sentences over every branching carrier `κ : Type (max w w')` of quantifier rank strictly
below `α`. -/
@[expose] def InfEquivWLt (α : Ordinal.{o}) (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] : Prop :=
  ∀ κ : Type (max w w'), InfEquivLt L κ α M N

/-- Full exact-rank `L_{∞ω}` sentence equivalence `M ≡^{≤ α}_{∞ω} N`: `M` and `N` satisfy the same
`L_{∞ω}` sentences over every branching carrier `κ : Type (max w w')` of quantifier rank at most
`α`. -/
@[expose] def InfEquivWLe (α : Ordinal.{o}) (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] : Prop :=
  ∀ κ : Type (max w w'), InfEquivLe L κ α M N

/-- Exact-rank `L_{∞ω}` formula equivalence on `n`-tuples `a : Fin n → M` and `b : Fin n → N`. -/
@[expose] def TupleInfEquivLe (α : Ordinal.{o}) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {n : ℕ} (a : Fin n → M) (b : Fin n → N) : Prop :=
  ∀ φ : L.BoundedFormulaInf κ Empty n,
    Ordinal.lift.{o} φ.qrank ≤ Ordinal.lift.{uκ} α →
      (φ.Realize Empty.elim a ↔ φ.Realize Empty.elim b)

/-- Strict-rank `L_{∞ω}` formula equivalence on `n`-tuples `a : Fin n → M` and `b : Fin n → N`. -/
@[expose] def TupleInfEquivLt (α : Ordinal.{o}) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {n : ℕ} (a : Fin n → M) (b : Fin n → N) : Prop :=
  ∀ φ : L.BoundedFormulaInf κ Empty n,
    Ordinal.lift.{o} φ.qrank < Ordinal.lift.{uκ} α →
      (φ.Realize Empty.elim a ↔ φ.Realize Empty.elim b)

variable {L κ}

/-- Definitional unfolding of `InfEquivLt`. -/
theorem infEquivLt_def (α : Ordinal.{o}) (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] :
    InfEquivLt L κ α M N =
      (∀ φ : L.SentenceInf κ, Ordinal.lift.{o} φ.qrank < Ordinal.lift.{uκ} α →
        (φ.Realize M ↔ φ.Realize N)) := rfl

/-- Characterization of `InfEquivLt`. -/
@[simp, grind =]
theorem infEquivLt_iff {α : Ordinal.{o}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] :
    InfEquivLt L κ α M N ↔
      ∀ φ : L.SentenceInf κ, Ordinal.lift.{o} φ.qrank < Ordinal.lift.{uκ} α →
        (φ.Realize M ↔ φ.Realize N) := Iff.rfl

/-- Definitional unfolding of `InfEquivLe`. -/
theorem infEquivLe_def (α : Ordinal.{o}) (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] :
    InfEquivLe L κ α M N =
      (∀ φ : L.SentenceInf κ, Ordinal.lift.{o} φ.qrank ≤ Ordinal.lift.{uκ} α →
        (φ.Realize M ↔ φ.Realize N)) := rfl

/-- Characterization of `InfEquivLe`. -/
@[simp, grind =]
theorem infEquivLe_iff {α : Ordinal.{o}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] :
    InfEquivLe L κ α M N ↔
      ∀ φ : L.SentenceInf κ, Ordinal.lift.{o} φ.qrank ≤ Ordinal.lift.{uκ} α →
        (φ.Realize M ↔ φ.Realize N) := Iff.rfl

/-- Definitional unfolding of `TupleInfEquivLe`. -/
theorem tupleInfEquivLe_def (α : Ordinal.{o}) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {n : ℕ} (a : Fin n → M) (b : Fin n → N) :
    TupleInfEquivLe L κ α a b =
      (∀ φ : L.BoundedFormulaInf κ Empty n,
        Ordinal.lift.{o} φ.qrank ≤ Ordinal.lift.{uκ} α →
          (φ.Realize Empty.elim a ↔ φ.Realize Empty.elim b)) := rfl

/-- Characterization of `TupleInfEquivLe`. -/
@[simp, grind =]
theorem tupleInfEquivLe_iff {α : Ordinal.{o}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {n : ℕ} {a : Fin n → M} {b : Fin n → N} :
    TupleInfEquivLe L κ α a b ↔
      ∀ φ : L.BoundedFormulaInf κ Empty n,
        Ordinal.lift.{o} φ.qrank ≤ Ordinal.lift.{uκ} α →
          (φ.Realize Empty.elim a ↔ φ.Realize Empty.elim b) := Iff.rfl

/-- Definitional unfolding of `TupleInfEquivLt`. -/
theorem tupleInfEquivLt_def (α : Ordinal.{o}) {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {n : ℕ} (a : Fin n → M) (b : Fin n → N) :
    TupleInfEquivLt L κ α a b =
      (∀ φ : L.BoundedFormulaInf κ Empty n,
        Ordinal.lift.{o} φ.qrank < Ordinal.lift.{uκ} α →
          (φ.Realize Empty.elim a ↔ φ.Realize Empty.elim b)) := rfl

/-- Characterization of `TupleInfEquivLt`. -/
@[simp, grind =]
theorem tupleInfEquivLt_iff {α : Ordinal.{o}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {n : ℕ} {a : Fin n → M} {b : Fin n → N} :
    TupleInfEquivLt L κ α a b ↔
      ∀ φ : L.BoundedFormulaInf κ Empty n,
        Ordinal.lift.{o} φ.qrank < Ordinal.lift.{uκ} α →
          (φ.Realize Empty.elim a ↔ φ.Realize Empty.elim b) := Iff.rfl

/-- `InfEquivLt` is reflexive. -/
theorem InfEquivLt.refl (α : Ordinal.{o}) (M : Type w) [L.Structure M] :
    InfEquivLt L κ α M M := fun _ _ ↦ Iff.rfl

/-- `InfEquivLt` is symmetric. -/
theorem InfEquivLt.symm {α : Ordinal.{o}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (h : InfEquivLt L κ α M N) : InfEquivLt L κ α N M :=
  fun φ hφ ↦ (h φ hφ).symm

/-- `InfEquivLt` is transitive across arbitrary universes. -/
theorem InfEquivLt.trans {α : Ordinal.{o}} {M : Type w} {N : Type w'} {P : Type w''}
    [L.Structure M] [L.Structure N] [L.Structure P]
    (h₁ : InfEquivLt L κ α M N) (h₂ : InfEquivLt L κ α N P) : InfEquivLt L κ α M P :=
  fun φ hφ ↦ (h₁ φ hφ).trans (h₂ φ hφ)

/-- Downward monotonicity of `InfEquivLt`. -/
theorem InfEquivLt.mono {α β : Ordinal.{o}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (hβα : β ≤ α) (h : InfEquivLt L κ α M N) :
    InfEquivLt L κ β M N :=
  fun φ hφ ↦ h φ (hφ.trans_le (Ordinal.lift_le.mpr hβα))

/-- `InfEquivLe` is reflexive. -/
theorem InfEquivLe.refl (α : Ordinal.{o}) (M : Type w) [L.Structure M] :
    InfEquivLe L κ α M M := fun _ _ ↦ Iff.rfl

/-- `InfEquivLe` is symmetric. -/
theorem InfEquivLe.symm {α : Ordinal.{o}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (h : InfEquivLe L κ α M N) : InfEquivLe L κ α N M :=
  fun φ hφ ↦ (h φ hφ).symm

/-- `InfEquivLe` is transitive across arbitrary universes. -/
theorem InfEquivLe.trans {α : Ordinal.{o}} {M : Type w} {N : Type w'} {P : Type w''}
    [L.Structure M] [L.Structure N] [L.Structure P]
    (h₁ : InfEquivLe L κ α M N) (h₂ : InfEquivLe L κ α N P) : InfEquivLe L κ α M P :=
  fun φ hφ ↦ (h₁ φ hφ).trans (h₂ φ hφ)

/-- Downward monotonicity of `InfEquivLe`. -/
theorem InfEquivLe.mono {α β : Ordinal.{o}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (hβα : β ≤ α) (h : InfEquivLe L κ α M N) :
    InfEquivLe L κ β M N :=
  fun φ hφ ↦ h φ (hφ.trans (Ordinal.lift_le.mpr hβα))

/-- Exact-rank equivalence `InfEquivLe` implies strict-rank equivalence `InfEquivLt` at the same
ordinal. -/
theorem InfEquivLe.toInfEquivLt {α : Ordinal.{o}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (h : InfEquivLe L κ α M N) : InfEquivLt L κ α M N :=
  fun φ hφ ↦ h φ hφ.le

/-- `TupleInfEquivLe` is reflexive. -/
theorem TupleInfEquivLe.refl (α : Ordinal.{o}) {M : Type w} [L.Structure M]
    {n : ℕ} (a : Fin n → M) : TupleInfEquivLe L κ α a a :=
  fun _ _ ↦ Iff.rfl

/-- `TupleInfEquivLe` is symmetric. -/
theorem TupleInfEquivLe.symm {α : Ordinal.{o}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (h : TupleInfEquivLe L κ α a b) : TupleInfEquivLe L κ α b a :=
  fun φ hφ ↦ (h φ hφ).symm

/-- `TupleInfEquivLe` is transitive across arbitrary universes. -/
theorem TupleInfEquivLe.trans {α : Ordinal.{o}} {M : Type w} {N : Type w'} {P : Type w''}
    [L.Structure M] [L.Structure N] [L.Structure P] {n : ℕ}
    {a : Fin n → M} {b : Fin n → N} {c : Fin n → P}
    (h₁ : TupleInfEquivLe L κ α a b) (h₂ : TupleInfEquivLe L κ α b c) :
    TupleInfEquivLe L κ α a c :=
  fun φ hφ ↦ (h₁ φ hφ).trans (h₂ φ hφ)

/-- Downward monotonicity of `TupleInfEquivLe`. -/
theorem TupleInfEquivLe.mono {α β : Ordinal.{o}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {n : ℕ} {a : Fin n → M} {b : Fin n → N}
    (hβα : β ≤ α) (h : TupleInfEquivLe L κ α a b) : TupleInfEquivLe L κ β a b :=
  fun φ hφ ↦ h φ (hφ.trans (Ordinal.lift_le.mpr hβα))

/-- On empty `0`-tuples, `TupleInfEquivLe` reduces to `InfEquivLe`. -/
theorem tupleInfEquivLe_zero_iff {α : Ordinal.{o}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] :
    TupleInfEquivLe L κ α (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) ↔
      InfEquivLe L κ α M N := by
  simp only [tupleInfEquivLe_iff, infEquivLe_iff, SentenceInf.realize_def, FormulaInf.realize_def,
    Subsingleton.elim (default : Fin 0 → M) Fin.elim0,
    Subsingleton.elim (default : Fin 0 → N) Fin.elim0]

/-- Exact-rank equivalence `InfEquivLe` transfers contravariantly along an `IndexCoding`. -/
theorem InfEquivLe.of_reindex {ι : Type uμ} {α : Ordinal.{o}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (c : TauCeti.IndexCoding ι κ)
    (h : InfEquivLe L κ α M N) : InfEquivLe L ι α M N := by
  intro φ hφ
  have hq : Ordinal.lift.{o} (BoundedFormulaInf.reindex c φ).qrank ≤ Ordinal.lift.{uκ} α := by
    have hreq := congrArg Ordinal.lift.{o} (BoundedFormulaInf.qrank_reindex c φ)
    rw [Ordinal.lift_lift, Ordinal.lift_lift] at hreq
    rw [← Ordinal.lift_le.{uμ}, Ordinal.lift_lift, Ordinal.lift_lift, hreq]
    have hφ' := Ordinal.lift_le.{uκ}.mpr hφ
    rwa [Ordinal.lift_lift, Ordinal.lift_lift] at hφ'
  simpa only [SentenceInf.realize_def, FormulaInf.realize_def,
    BoundedFormulaInf.realize_reindex] using h (BoundedFormulaInf.reindex c φ) hq

/-- At any limit ordinal `α`, strict-rank tuple equivalence `TupleInfEquivLt L κ α` coincides with
exact-rank tuple equivalence `TupleInfEquivLe L κ α`. -/
theorem tupleInfEquivLt_limit_iff_tupleInfEquivLe {α : Ordinal.{o}} (hα : Order.IsSuccLimit α)
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
    {n : ℕ} {a : Fin n → M} {b : Fin n → N} :
    TupleInfEquivLt L κ α a b ↔ TupleInfEquivLe L κ α a b := by
  refine ⟨fun h φ hφ ↦ ?_, fun h φ hφ ↦ h φ hφ.le⟩
  have hpos : (0 : Ordinal.{max o uκ}) < Ordinal.lift.{uκ} α := by
    have hp := Ordinal.lift_lt.{uκ}.mpr hα.pos
    rwa [Ordinal.lift_zero] at hp
  induction φ with
  | falsum => simp only [BoundedFormulaInf.realize_falsum]
  | equal t₁ t₂ =>
    exact h (.equal t₁ t₂) (by
      simpa only [BoundedFormulaInf.qrank_equal, Ordinal.lift_zero] using hpos)
  | rel R ts =>
    exact h (.rel R ts) (by simpa only [BoundedFormulaInf.qrank_rel, Ordinal.lift_zero] using hpos)
  | imp φ ψ ih₁ ih₂ =>
    rw [BoundedFormulaInf.qrank_imp] at hφ
    simp only [BoundedFormulaInf.realize_imp,
      ih₁ h ((Ordinal.lift_le.mpr (le_max_left _ _)).trans hφ),
      ih₂ h ((Ordinal.lift_le.mpr (le_max_right _ _)).trans hφ)]
  | all ψ =>
    rw [BoundedFormulaInf.qrank_all] at hφ
    have hlt : Ordinal.lift.{o} ψ.qrank < Ordinal.lift.{uκ} α :=
      (Ordinal.lift_lt.mpr (Order.lt_succ ψ.qrank)).trans_le hφ
    obtain ⟨γ, hγ⟩ := Ordinal.mem_range_lift_of_le hlt.le
    have hγlt : γ < α := by rwa [← hγ, Ordinal.lift_lt] at hlt
    have hsucc : Order.succ γ < α := by
      rw [Order.succ_eq_add_one]
      exact hα.add_one_lt hγlt
    have hqlt : Ordinal.lift.{o} ψ.all.qrank < Ordinal.lift.{uκ} α := by
      rw [BoundedFormulaInf.qrank_all, Order.succ_eq_add_one, Ordinal.lift_add_one, ← hγ,
        ← Ordinal.lift_add_one, ← Order.succ_eq_add_one, Ordinal.lift_lt]
      exact hsucc
    exact h ψ.all hqlt
  | iSup φs ih =>
    simp only [BoundedFormulaInf.realize_iSup]
    refine exists_congr fun i ↦ ih i h ((Ordinal.lift_le.mpr ?_).trans hφ)
    rw [BoundedFormulaInf.qrank_iSup]
    exact Ordinal.le_iSup _ i
  | iInf φs ih =>
    simp only [BoundedFormulaInf.realize_iInf]
    refine forall_congr' fun i ↦ ih i h ((Ordinal.lift_le.mpr ?_).trans hφ)
    rw [BoundedFormulaInf.qrank_iInf]
    exact Ordinal.le_iSup _ i

/-- At any limit ordinal `α`, strict-rank sentence equivalence `InfEquivLt L κ α M N` coincides with
exact-rank sentence equivalence `InfEquivLe L κ α M N`. -/
theorem infEquivLt_limit_iff_infEquivLe {α : Ordinal.{o}} (hα : Order.IsSuccLimit α)
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] :
    InfEquivLt L κ α M N ↔ InfEquivLe L κ α M N := by
  refine ⟨fun h ↦ tupleInfEquivLe_zero_iff.mp <|
    (tupleInfEquivLt_limit_iff_tupleInfEquivLe hα).mp ?_, fun h ↦ h.toInfEquivLt⟩
  simpa only [tupleInfEquivLt_iff, infEquivLt_iff, SentenceInf.realize_def, FormulaInf.realize_def,
    Subsingleton.elim (default : Fin 0 → M) Fin.elim0,
    Subsingleton.elim (default : Fin 0 → N) Fin.elim0] using h

/-- Definitional unfolding of `InfEquivWLt`. -/
theorem infEquivWLt_def (α : Ordinal.{o}) (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] :
    InfEquivWLt L α M N = (∀ κ : Type (max w w'), InfEquivLt L κ α M N) := rfl

/-- Characterization of `InfEquivWLt`. -/
theorem infEquivWLt_iff {α : Ordinal.{o}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] :
    InfEquivWLt L α M N ↔ ∀ κ : Type (max w w'), InfEquivLt L κ α M N := Iff.rfl

/-- Definitional unfolding of `InfEquivWLe`. -/
theorem infEquivWLe_def (α : Ordinal.{o}) (M : Type w) (N : Type w')
    [L.Structure M] [L.Structure N] :
    InfEquivWLe L α M N = (∀ κ : Type (max w w'), InfEquivLe L κ α M N) := rfl

/-- Characterization of `InfEquivWLe`. -/
theorem infEquivWLe_iff {α : Ordinal.{o}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] :
    InfEquivWLe L α M N ↔ ∀ κ : Type (max w w'), InfEquivLe L κ α M N := Iff.rfl

/-- `InfEquivWLt` is reflexive. -/
theorem InfEquivWLt.refl (α : Ordinal.{o}) (M : Type w) [L.Structure M] :
    InfEquivWLt L α M M := fun _ ↦ InfEquivLt.refl α M

/-- `InfEquivWLe` is reflexive. -/
theorem InfEquivWLe.refl (α : Ordinal.{o}) (M : Type w) [L.Structure M] :
    InfEquivWLe L α M M := fun _ ↦ InfEquivLe.refl α M

/-- Exact-rank `L_{∞ω}` equivalence implies strict-rank `L_{∞ω}` equivalence at the same
ordinal. -/
theorem InfEquivWLe.toInfEquivWLt {α : Ordinal.{o}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (h : InfEquivWLe L α M N) : InfEquivWLt L α M N :=
  fun κ ↦ (h κ).toInfEquivLt

/-- Downward monotonicity of `InfEquivWLt`. -/
theorem InfEquivWLt.mono {α β : Ordinal.{o}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (hβα : β ≤ α) (h : InfEquivWLt L α M N) :
    InfEquivWLt L β M N :=
  fun κ ↦ (h κ).mono hβα

/-- Downward monotonicity of `InfEquivWLe`. -/
theorem InfEquivWLe.mono {α β : Ordinal.{o}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (hβα : β ≤ α) (h : InfEquivWLe L α M N) :
    InfEquivWLe L β M N :=
  fun κ ↦ (h κ).mono hβα

/-- At any limit ordinal `α`, strict-rank `L_{∞ω}` equivalence coincides with exact-rank
`L_{∞ω}` equivalence. -/
theorem infEquivWLt_limit_iff_infEquivWLe {α : Ordinal.{o}} (hα : Order.IsSuccLimit α)
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] :
    InfEquivWLt L α M N ↔ InfEquivWLe L α M N :=
  ⟨fun h κ ↦ (infEquivLt_limit_iff_infEquivLe hα).mp (h κ), fun h ↦ h.toInfEquivWLt⟩

/-- Exact-rank `L_{∞ω}` equivalence yields agreement at any branching carrier `μ` in any
universe. -/
theorem InfEquivWLe.infEquivLe {α : Ordinal.{o}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (h : InfEquivWLe L α M N) (μ : Type uμ) :
    InfEquivLe L μ α M N := by
  obtain ⟨_, hP⟩ := exists_isFiniteBackAndForthSeq_of_infEquiv_qrank_le
    (TauCeti.IndexCoding.sumInr M N) (h (M ⊕ N))
  exact fun φ hφ ↦ hP.realize_sentenceInf_iff_of_qrank_le φ hφ

/-- Strict-rank `L_{∞ω}` equivalence yields agreement at any branching carrier `μ` in any
universe. -/
theorem InfEquivWLt.infEquivLt {α : Ordinal.{o}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (h : InfEquivWLt L α M N) (μ : Type uμ) :
    InfEquivLt L μ α M N := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    intro φ hφ
    rw [Ordinal.lift_zero] at hφ
    exact False.elim (not_lt_of_ge zero_le hφ)
  | add_one β _ =>
    have hle : InfEquivWLe L β M N := fun κ φ hφ ↦ h κ φ <| by
      rw [Ordinal.lift_add_one, Order.lt_add_one_iff]
      exact hφ
    intro φ hφ
    rw [Ordinal.lift_add_one, Order.lt_add_one_iff] at hφ
    exact hle.infEquivLe μ φ hφ
  | limit α hlim _ =>
    obtain ⟨_, hP⟩ := exists_isFiniteBackAndForthSeq_of_infEquiv_qrank_lt
      (TauCeti.IndexCoding.sumInr M N) hlim (h (M ⊕ N))
    exact fun φ hφ ↦ hP.realize_sentenceInf_iff_of_qrank_lt φ hφ

/-- `InfEquivWLe` is symmetric. -/
theorem InfEquivWLe.symm {α : Ordinal.{o}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (h : InfEquivWLe L α M N) : InfEquivWLe L α N M :=
  fun κ ↦ (h.infEquivLe κ).symm

/-- `InfEquivWLe` is transitive across arbitrary universes. -/
theorem InfEquivWLe.trans {α : Ordinal.{o}} {M : Type w} {N : Type w'} {P : Type w''}
    [L.Structure M] [L.Structure N] [L.Structure P]
    (h₁ : InfEquivWLe L α M N) (h₂ : InfEquivWLe L α N P) : InfEquivWLe L α M P :=
  fun κ ↦ (h₁.infEquivLe κ).trans (h₂.infEquivLe κ)

/-- `InfEquivWLt` is symmetric. -/
theorem InfEquivWLt.symm {α : Ordinal.{o}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (h : InfEquivWLt L α M N) : InfEquivWLt L α N M :=
  fun κ ↦ (h.infEquivLt κ).symm

/-- `InfEquivWLt` is transitive across arbitrary universes. -/
theorem InfEquivWLt.trans {α : Ordinal.{o}} {M : Type w} {N : Type w'} {P : Type w''}
    [L.Structure M] [L.Structure N] [L.Structure P]
    (h₁ : InfEquivWLt L α M N) (h₂ : InfEquivWLt L α N P) : InfEquivWLt L α M P :=
  fun κ ↦ (h₁.infEquivLt κ).trans (h₂.infEquivLt κ)

/-- `M` stabilizes internally at `α : Ordinal.{0}` with respect to `L_{ω₁ω}` formulas of
quantifier rank `≤ α` when agreement at rank `≤ α` on finite tuples implies agreement at rank
`≤ α + 1`. -/
@[expose] def SelfStabilizesInfLe (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (α : Ordinal.{0}) : Prop :=
  ∀ (n : ℕ) (a b : Fin n → M),
    TupleInfEquivLe L ℕ α a b → TupleInfEquivLe L ℕ (α + 1) a b

/-- Characterization of `SelfStabilizesInfLe`. -/
@[simp, grind =]
theorem selfStabilizesInfLe_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {α : Ordinal.{0}} :
    SelfStabilizesInfLe L M α ↔
      ∀ (n : ℕ) (a b : Fin n → M),
        TupleInfEquivLe L ℕ α a b → TupleInfEquivLe L ℕ (α + 1) a b := Iff.rfl

/-- Every countable structure stabilizes internally below `ω₁` with respect to `L_{ω₁ω}`
quantifier rank. -/
theorem exists_countable_selfStabilizesInfLe (L : Language.{u, v}) (M : Type w) [L.Structure M]
    [Countable M] :
    ∃ α : Ordinal.{0}, α < ω₁ ∧ SelfStabilizesInfLe L M α := by
  classical
  let P (p : Σ n, (Fin n → M) × (Fin n → M)) (β : Ordinal.{0}) : Prop :=
    TupleInfEquivLe L ℕ β p.2.1 p.2.2
  have hw : ∀ p, ∃ β : Ordinal.{0}, β < ω₁ ∧ ((∃ γ < ω₁, ¬ P p γ) → ¬ P p β) := by
    intro p
    by_cases hp : ∃ γ < ω₁, ¬ P p γ
    · obtain ⟨γ, hγ, hpγ⟩ := hp
      exact ⟨γ, hγ, fun _ ↦ hpγ⟩
    · exact ⟨0, (Cardinal.isSuccLimit_omega 1).pos, fun h ↦ (hp h).elim⟩
  choose f hf hfail using hw
  have hα : (⨆ p, f p) < ω₁ := Ordinal.iSup_lt_omega_one hf
  refine ⟨⨆ p, f p, hα, fun n a b hab ↦ ?_⟩
  by_contra hnext
  have hp : ∃ γ < ω₁, ¬ P ⟨n, a, b⟩ γ :=
    ⟨(⨆ p, f p) + 1, (Cardinal.isSuccLimit_omega 1).add_one_lt hα, hnext⟩
  exact hfail ⟨n, a, b⟩ hp (hab.mono (Ordinal.le_iSup f ⟨n, a, b⟩))

/-- The **Scott height** `SH(M)` of a countable `L`-structure `M`: the least ordinal `α` such
that for all finite tuples `a, b : Fin n → M`, agreement on `L_{ω₁ω}` formulas of quantifier rank
`≤ α` implies agreement at rank `≤ α + 1`. -/
@[expose] noncomputable def scottHeightGeneral (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    Ordinal.{0} :=
  sInf {α : Ordinal.{0} | SelfStabilizesInfLe L M α}

/-- Definitional equation unfolding `scottHeightGeneral`. -/
theorem scottHeightGeneral_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    scottHeightGeneral L M = sInf {α : Ordinal.{0} | SelfStabilizesInfLe L M α} := rfl

/-- The Scott height of any countable `L`-structure is strictly below `ω₁`. -/
theorem scottHeightGeneral_lt_omega_one (L : Language.{u, v}) (M : Type w) [L.Structure M]
    [Countable M] :
    scottHeightGeneral L M < ω₁ := by
  obtain ⟨α, hα, hs⟩ := exists_countable_selfStabilizesInfLe L M
  exact (csInf_le' hs).trans_lt hα

/-- Any countable `L`-structure stabilizes internally at `scottHeightGeneral L M`. -/
theorem selfStabilizesInfLe_scottHeightGeneral (L : Language.{u, v}) (M : Type w) [L.Structure M]
    [Countable M] :
    SelfStabilizesInfLe L M (scottHeightGeneral L M) :=
  let ⟨α, _, hs⟩ := exists_countable_selfStabilizesInfLe L M
  csInf_mem (s := {α : Ordinal.{0} | SelfStabilizesInfLe L M α}) ⟨α, hs⟩

/-- `scottHeightGeneral L M ≤ α` whenever `SelfStabilizesInfLe L M α`. -/
theorem scottHeightGeneral_le {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {α : Ordinal.{0}} (h : SelfStabilizesInfLe L M α) :
    scottHeightGeneral L M ≤ α :=
  csInf_le' h

end InfinitaryEquivalence

section ShelahTheory

universe u v w

/-- Canonical atomic strict-order binary formula `v₀ < v₁` in any strict-ordered language `L`. -/
@[expose] def ltRel (L : Language.{u, v}) [L.IsStrictOrdered] : L.BoundedFormula Empty 2 :=
  (&0).bdLt &1

/-- Definitional unfolding of `ltRel`. -/
theorem ltRel_def (L : Language.{u, v}) [L.IsStrictOrdered] :
    ltRel L = (&0).bdLt &1 := rfl

/-- Realization of `ltRel L` in a `StrictOrderedStructure`. -/
@[simp, grind =]
theorem realize_ltRel {L : Language.{u, v}} [L.IsStrictOrdered] {M : Type w}
    [LT M] [L.Structure M] [L.StrictOrderedStructure M] (v : Empty → M) (xs : Fin 2 → M) :
    (ltRel L).Realize v xs ↔ xs 0 < xs 1 := by
  simp [ltRel_def]

/-- Binary formula `v₀ < v₁` in `Language.arithmetic` (`v₀ ≤ v₁ ∧ ¬ (v₁ ≤ v₀)`). -/
@[expose] def arithLtFormula : Language.arithmetic.BoundedFormula Empty 2 :=
  Term.lt (L := Language.arithmetic) (&0) (&1)

/-- Definitional unfolding of `arithLtFormula`. -/
theorem arithLtFormula_def :
    arithLtFormula = Term.lt (L := Language.arithmetic) (&0) (&1) := rfl

/-- Realization of `arithLtFormula` in an ordered `Language.arithmetic`-structure. -/
@[simp, grind =]
theorem realize_arithLtFormula {M : Type w} [Preorder M] [Language.arithmetic.Structure M]
    [Language.arithmetic.OrderedStructure M] (v : Empty → M) (xs : Fin 2 → M) :
    arithLtFormula.Realize v xs ↔ xs 0 < xs 1 := by
  simp [arithLtFormula_def]

variable {L : Language.{u, v}}

/-- Substitutes terms `t₁, t₂ : L.Term (Empty ⊕ Fin n)` into a binary formula
`ltF : L.BoundedFormula Empty 2`. -/
@[expose] def ltApply (ltF : L.BoundedFormula Empty 2) {n : ℕ} (t₁ t₂ : L.Term (Empty ⊕ Fin n)) :
    L.BoundedFormula Empty n :=
  ltF.substBound ![t₁, t₂]

/-- Realization of `ltApply ltF t₁ t₂`. -/
@[simp, grind =]
theorem realize_ltApply (ltF : L.BoundedFormula Empty 2) {M : Type w} [L.Structure M]
    {n : ℕ} (t₁ t₂ : L.Term (Empty ⊕ Fin n)) (v : Empty → M) (xs : Fin n → M) :
    (ltApply ltF t₁ t₂).Realize v xs ↔
      ltF.Realize Empty.elim ![t₁.realize (Sum.elim v xs), t₂.realize (Sum.elim v xs)] := by
  rw [ltApply, BoundedFormula.realize_substBound]
  refine iff_of_eq (congr_arg₂ ltF.Realize (Subsingleton.elim v Empty.elim) ?_)
  ext i; fin_cases i <;> rfl

/-- The strict-order relation on `M` defined by `ltF : L.BoundedFormula Empty 2`. -/
@[expose] def ltOfFormula (ltF : L.BoundedFormula Empty 2) (M : Type w) [L.Structure M] (a b : M) :
    Prop :=
  ltF.Realize Empty.elim ![a, b]

/-- Realization characterization of `ltOfFormula`. -/
@[simp, grind =]
theorem ltOfFormula_iff (ltF : L.BoundedFormula Empty 2) (M : Type w) [L.Structure M] (a b : M) :
    ltOfFormula ltF M a b ↔ ltF.Realize Empty.elim ![a, b] := Iff.rfl

/-- First-order sentence asserting that `ltF` defines a strict linear order (asymmetric,
transitive, and trichotomous). -/
def strictLinearOrderSent (ltF : L.BoundedFormula Empty 2) : L.Sentence :=
  (∀' ∀' (ltApply ltF &0 &1 ⟹ ∼(ltApply ltF &1 &0))) ⊓
    ((∀' ∀' ∀' ((ltApply ltF &0 &1 ⊓ ltApply ltF &1 &2) ⟹ ltApply ltF &0 &2)) ⊓
      (∀' ∀' ((ltApply ltF &0 &1 ⊔ (&0 =' &1)) ⊔ ltApply ltF &1 &0)))

private lemma snoc2_0 {α : Type*} (x : Fin 0 → α) (a b : α) :
    Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) x a) b 0 = a := by
  rw [show (0 : Fin 2) = Fin.castSucc (Fin.last 0) from rfl, Fin.snoc_castSucc, Fin.snoc_last]

private lemma snoc2_1 {α : Type*} (x : Fin 0 → α) (a b : α) :
    Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) x a) b 1 = b := by
  rw [show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]

private lemma snoc3_0 {α : Type*} (x : Fin 0 → α) (a b c : α) :
    Fin.snoc (α := fun _ ↦ α)
      (Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) x a) b) c 0 = a := by
  rw [show (0 : Fin 3) = Fin.castSucc (Fin.castSucc (Fin.last 0)) from rfl,
    Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

private lemma snoc3_1 {α : Type*} (x : Fin 0 → α) (a b c : α) :
    Fin.snoc (α := fun _ ↦ α)
      (Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) x a) b) c 1 = b := by
  rw [show (1 : Fin 3) = Fin.castSucc (Fin.last 1) from rfl, Fin.snoc_castSucc, Fin.snoc_last]

private lemma snoc3_2 {α : Type*} (x : Fin 0 → α) (a b c : α) :
    Fin.snoc (α := fun _ ↦ α)
      (Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) x a) b) c 2 = c := by
  rw [show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last]

/-- Semantic characterization of `strictLinearOrderSent ltF`. -/
@[simp, grind =]
theorem realize_strictLinearOrderSent (ltF : L.BoundedFormula Empty 2) {M : Type w}
    [L.Structure M] :
    M ⊨ strictLinearOrderSent ltF ↔ IsStrictTotalOrder M (ltOfFormula ltF M) := by
  simp only [strictLinearOrderSent, Sentence.Realize, Formula.Realize, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_not,
    BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, realize_ltApply,
    Function.comp_apply, Term.realize_var, Sum.elim_inr, snoc2_0, snoc2_1, snoc3_0, snoc3_1,
    snoc3_2]
  constructor
  · rintro ⟨hasym, htrans, htri⟩
    refine
      { irrefl := fun x hx ↦ hasym x x hx hx
        trans := fun x y z h1 h2 ↦ htrans x y z ⟨h1, h2⟩
        trichotomous := fun x y hxy hyx ↦ ?_ }
    rcases htri x y with (h | h) | h
    · exact False.elim (hxy h)
    · exact h
    · exact False.elim (hyx h)
  · intro h
    refine ⟨fun x y hxy hyx ↦ h.irrefl x (h.trans x y x hxy hyx),
      fun x y z ⟨h1, h2⟩ ↦ h.trans x y z h1 h2, fun x y ↦ ?_⟩
    by_cases hxy : ltF.Realize Empty.elim ![x, y]
    · exact Or.inl (Or.inl hxy)
    · by_cases hyx : ltF.Realize Empty.elim ![y, x]
      · exact Or.inr hyx
      · exact Or.inl (Or.inr (h.trichotomous x y hxy hyx))

/-- First-order instance of Shelah's well-ordering axiom `A1` for formula
`φ : L.BoundedFormula Empty (k + 1)` relative to strict order `ltF`:
`∀ y⃗, (∃ x, φ(y⃗, x)) → ∃ x₀, φ(y⃗, x₀) ∧ ∀ x, ltF(x, x₀) → ¬ φ(y⃗, x)`. -/
def a1LeastSent (ltF : L.BoundedFormula Empty 2) {k : ℕ}
    (φ : L.BoundedFormula Empty (k + 1)) : L.Sentence :=
  let φAtX : L.BoundedFormula Empty (k + 2) :=
    φ.substBound (Fin.snoc (fun i : Fin k ↦ &(i.castSucc.castSucc)) &(Fin.last (k + 1)))
  let xLtX0 : L.BoundedFormula Empty (k + 2) :=
    ltApply ltF &(Fin.last (k + 1)) &(Fin.castSucc (Fin.last k))
  (φ.ex ⟹ (φ ⊓ ∀' (xLtX0 ⟹ ∼φAtX)).ex).alls

/-- Semantic characterization of `a1LeastSent ltF φ`. -/
@[simp, grind =]
theorem realize_a1LeastSent (ltF : L.BoundedFormula Empty 2) {k : ℕ}
    (φ : L.BoundedFormula Empty (k + 1)) {M : Type w} [L.Structure M] :
    M ⊨ a1LeastSent ltF φ ↔
      ∀ y : Fin k → M, (∃ x : M, φ.Realize Empty.elim (Fin.snoc y x)) →
        ∃ x₀ : M, φ.Realize Empty.elim (Fin.snoc y x₀) ∧
          ∀ x : M, ltOfFormula ltF M x x₀ → ¬ φ.Realize Empty.elim (Fin.snoc y x) := by
  rw [a1LeastSent, Sentence.Realize, BoundedFormula.realize_alls]
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_not, BoundedFormula.realize_substBound,
    realize_ltApply, Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_last,
    Fin.snoc_castSucc, ltOfFormula_iff]
  have hemp : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
  simp only [hemp]
  refine forall_congr' fun y ↦ imp_congr Iff.rfl (exists_congr fun x₀ ↦ and_congr Iff.rfl ?_)
  refine forall_congr' fun x ↦ imp_congr Iff.rfl (not_congr (iff_of_eq (congrArg _ ?_)))
  ext i
  induction i using Fin.lastCases <;> simp

/-- First-order sentence expressing Shelah's axiom `A2` relative to `ltF`: every non-minimal
element has an immediate predecessor. -/
def a2PredSent (ltF : L.BoundedFormula Empty 2) : L.Sentence :=
  ∀' ((∃' ltApply ltF &1 &0) ⟹
    ∃' (ltApply ltF &1 &0 ⊓ ∀' (ltApply ltF &2 &0 ⟹ ∼(ltApply ltF &1 &2))))

/-- Semantic characterization of `a2PredSent ltF`. -/
@[simp, grind =]
theorem realize_a2PredSent (ltF : L.BoundedFormula Empty 2) {M : Type w} [L.Structure M] :
    M ⊨ a2PredSent ltF ↔
      ∀ x₀ : M, (∃ z : M, ltOfFormula ltF M z x₀) →
        ∃ z₀ : M, ltOfFormula ltF M z₀ x₀ ∧
          ∀ w : M, ltOfFormula ltF M w x₀ → ¬ ltOfFormula ltF M z₀ w := by
  simp only [a2PredSent, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, realize_ltApply, Function.comp_apply, Term.realize_var,
    Sum.elim_inr, snoc2_0, snoc2_1, snoc3_0, snoc3_1, snoc3_2, ltOfFormula_iff]

/-- First-order sentence expressing Shelah's axiom `A3` relative to `ltF`: there is no largest
element. -/
def a3NoMaxSent (ltF : L.BoundedFormula Empty 2) : L.Sentence :=
  ∀' ∃' ltApply ltF &0 &1

/-- Semantic characterization of `a3NoMaxSent ltF`. -/
@[simp, grind =]
theorem realize_a3NoMaxSent (ltF : L.BoundedFormula Empty 2) {M : Type w} [L.Structure M] :
    M ⊨ a3NoMaxSent ltF ↔ ∀ x : M, ∃ y : M, ltOfFormula ltF M x y := by
  simp only [a3NoMaxSent, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, realize_ltApply, Function.comp_apply, Term.realize_var,
    Sum.elim_inr, snoc2_0, snoc2_1, ltOfFormula_iff]

/-- A consistent first-order theory `T` satisfies Shelah's assumptions `A1`–`A3` relative to a
definable strict linear order formula `ltF : L.BoundedFormula Empty 2`. -/
structure IsShelahTheory {L : Language.{u, v}} (T : L.Theory)
    (ltF : L.BoundedFormula Empty 2) : Prop where
  /-- Consistency / satisfiability of `T`. -/
  isSatisfiable : T.IsSatisfiable
  /-- `T` implies that `ltF` is a strict linear order. -/
  models_strictLinearOrder : T ⊨ᵇ strictLinearOrderSent ltF
  /-- `A1`: first-order well-ordering / least-element schema relative to `ltF`. -/
  models_a1 : ∀ {k : ℕ} (φ : L.BoundedFormula Empty (k + 1)), T ⊨ᵇ a1LeastSent ltF φ
  /-- `A2`: every non-minimal element has an immediate predecessor. -/
  models_a2 : T ⊨ᵇ a2PredSent ltF
  /-- `A3`: there is no largest element. -/
  models_a3 : T ⊨ᵇ a3NoMaxSent ltF

/-- Every nonempty model `M ⊨ T` of an `IsShelahTheory T ltF` satisfies `strictLinearOrderSent`,
`a1LeastSent`, `a2PredSent`, and `a3NoMaxSent`. -/
theorem IsShelahTheory.realize_axioms {T : L.Theory} {ltF : L.BoundedFormula Empty 2}
    (hT : IsShelahTheory T ltF) (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T] :
    M ⊨ strictLinearOrderSent ltF ∧
      (∀ {k : ℕ} (φ : L.BoundedFormula Empty (k + 1)), M ⊨ a1LeastSent ltF φ) ∧
      M ⊨ a2PredSent ltF ∧ M ⊨ a3NoMaxSent ltF :=
  ⟨hT.models_strictLinearOrder.realize_sentence M,
    fun φ ↦ (hT.models_a1 φ).realize_sentence M,
    hT.models_a2.realize_sentence M,
    hT.models_a3.realize_sentence M⟩

end ShelahTheory

section DefinableSkolem

universe u v w

variable {L : Language.{u, v}}

/-- First-order graph formula `skolemGraphFormula ltF φ` of bound arity `n + 1`: asserts that `vₙ`
is the `ltF`-least witness `x` satisfying `φ(v₀, …, v_{n-1}, x)` if one exists, and otherwise the
global `ltF`-least element of the model. -/
def skolemGraphFormula (ltF : L.BoundedFormula Empty 2) {n : ℕ}
    (φ : L.BoundedFormula Empty (n + 1)) : L.BoundedFormula Empty (n + 1) :=
  let φAtX : L.BoundedFormula Empty (n + 2) :=
    φ.substBound (Fin.snoc (fun i : Fin n ↦ &(i.castSucc.castSucc)) &(Fin.last (n + 1)))
  let xLtX0 : L.BoundedFormula Empty (n + 2) :=
    ltApply ltF &(Fin.last (n + 1)) &(Fin.castSucc (Fin.last n))
  let isLeastWit : L.BoundedFormula Empty (n + 1) := φ ⊓ ∀' (xLtX0 ⟹ ∼φAtX)
  let isGlobalMin : L.BoundedFormula Empty (n + 1) := ∀' ∼xLtX0
  let hasWit : L.BoundedFormula Empty (n + 1) :=
    φ.ex.substBound (fun i : Fin n ↦ &(i.castSucc))
  (hasWit ⊓ isLeastWit) ⊔ (∼hasWit ⊓ isGlobalMin)

/-- Semantic characterization of `skolemGraphFormula ltF φ`. -/
@[simp, grind =]
theorem realize_skolemGraphFormula (ltF : L.BoundedFormula Empty 2) {n : ℕ}
    (φ : L.BoundedFormula Empty (n + 1)) {M : Type w} [L.Structure M]
    (v : Empty → M) (y : Fin n → M) (x₀ : M) :
    (skolemGraphFormula ltF φ).Realize v (Fin.snoc y x₀) ↔
      ((∃ x : M, φ.Realize Empty.elim (Fin.snoc y x)) ∧
        φ.Realize Empty.elim (Fin.snoc y x₀) ∧
        ∀ x : M, ltOfFormula ltF M x x₀ → ¬ φ.Realize Empty.elim (Fin.snoc y x)) ∨
      ((¬ ∃ x : M, φ.Realize Empty.elim (Fin.snoc y x)) ∧
        ∀ x : M, ¬ ltOfFormula ltF M x x₀) := by
  simp only [skolemGraphFormula, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, BoundedFormula.realize_substBound, BoundedFormula.realize_ex,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_ltApply, Function.comp_apply,
    Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc, ltOfFormula_iff]
  obtain rfl : v = Empty.elim := Subsingleton.elim _ _
  refine or_congr (and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun a ↦
    imp_congr Iff.rfl (not_congr (iff_of_eq (congrArg (φ.Realize Empty.elim) ?_)))))) Iff.rfl
  ext i
  induction i using Fin.lastCases <;> simp

/-- In any nonempty model satisfying `strictLinearOrderSent ltF` and `a1LeastSent ltF`,
`skolemGraphFormula ltF φ` defines a unique output `x₀` for every parameter tuple `y`. -/
theorem existsUnique_skolemGraphFormula (ltF : L.BoundedFormula Empty 2) {M : Type w}
    [L.Structure M] [Nonempty M]
    (hord : M ⊨ strictLinearOrderSent ltF)
    (ha1 : ∀ {k : ℕ} (ψ : L.BoundedFormula Empty (k + 1)), M ⊨ a1LeastSent ltF ψ)
    {n : ℕ} (φ : L.BoundedFormula Empty (n + 1)) (y : Fin n → M) :
    ∃! x₀ : M, (skolemGraphFormula ltF φ).Realize Empty.elim (Fin.snoc y x₀) := by
  have hsto := (realize_strictLinearOrderSent ltF).mp hord
  by_cases hex : ∃ x : M, φ.Realize Empty.elim (Fin.snoc y x)
  · obtain ⟨x₀, hx₀, hmin⟩ := (realize_a1LeastSent ltF φ).mp (ha1 φ) y hex
    refine ⟨x₀, (realize_skolemGraphFormula ltF φ _ y x₀).mpr (.inl ⟨hex, hx₀, hmin⟩), ?_⟩
    rintro x₁ hx₁
    rcases (realize_skolemGraphFormula ltF φ _ y x₁).mp hx₁ with
      ⟨_, hx₁φ, hmin₁⟩ | ⟨hno, _⟩
    · by_contra hne
      by_cases h1 : ltOfFormula ltF M x₀ x₁
      · exact hmin₁ x₀ h1 hx₀
      · by_cases h2 : ltOfFormula ltF M x₁ x₀
        · exact hmin x₁ h2 hx₁φ
        · exact hne (hsto.trichotomous x₀ x₁ h1 h2).symm
    · exact False.elim (hno hex)
  · have htop : M ⊨ a1LeastSent ltF (⊤ : L.BoundedFormula Empty 1) := ha1 ⊤
    have hex0 : ∃ x : M, (⊤ : L.BoundedFormula Empty 1).Realize Empty.elim (Fin.snoc Fin.elim0 x) :=
      let ⟨a⟩ := ‹Nonempty M›; ⟨a, BoundedFormula.realize_top.mpr trivial⟩
    obtain ⟨m₀, _, hm₀⟩ := (realize_a1LeastSent ltF (⊤ : L.BoundedFormula Empty 1)).mp htop
      Fin.elim0 hex0
    have hm₀_min : ∀ x : M, ¬ ltOfFormula ltF M x m₀ :=
      fun x hx ↦ hm₀ x hx (BoundedFormula.realize_top.mpr trivial)
    refine ⟨m₀, (realize_skolemGraphFormula ltF φ _ y m₀).mpr (.inr ⟨hex, hm₀_min⟩), ?_⟩
    rintro x₁ hx₁
    rcases (realize_skolemGraphFormula ltF φ _ y x₁).mp hx₁ with
      ⟨hex', _⟩ | ⟨_, hm₁⟩
    · exact False.elim (hex hex')
    · by_contra hne
      by_cases h1 : ltOfFormula ltF M m₀ x₁
      · exact hm₁ m₀ h1
      · by_cases h2 : ltOfFormula ltF M x₁ m₀
        · exact hm₀_min x₁ h2
        · exact hne (hsto.trichotomous m₀ x₁ h1 h2).symm

/-- Canonical parameter-free definable Skolem function for `φ : L.BoundedFormula Empty (n + 1)`
in a model satisfying `strictLinearOrderSent ltF` and `a1LeastSent ltF`. -/
noncomputable def definableSkolemFn (ltF : L.BoundedFormula Empty 2) (M : Type w) [L.Structure M]
    [Nonempty M] (hord : M ⊨ strictLinearOrderSent ltF)
    (ha1 : ∀ {k : ℕ} (ψ : L.BoundedFormula Empty (k + 1)), M ⊨ a1LeastSent ltF ψ)
    {n : ℕ} (φ : L.BoundedFormula Empty (n + 1)) (y : Fin n → M) : M :=
  (existsUnique_skolemGraphFormula ltF hord ha1 φ y).choose

/-- Graph characterization of `definableSkolemFn`: `definableSkolemFn ... φ y = x₀` iff
`skolemGraphFormula ltF φ` holds of `(y, x₀)`. -/
theorem definableSkolemFn_eq_iff (ltF : L.BoundedFormula Empty 2) {M : Type w} [L.Structure M]
    [Nonempty M] (hord : M ⊨ strictLinearOrderSent ltF)
    (ha1 : ∀ {k : ℕ} (ψ : L.BoundedFormula Empty (k + 1)), M ⊨ a1LeastSent ltF ψ)
    {n : ℕ} (φ : L.BoundedFormula Empty (n + 1)) (y : Fin n → M) (x₀ : M) :
    definableSkolemFn ltF M hord ha1 φ y = x₀ ↔
      (skolemGraphFormula ltF φ).Realize Empty.elim (Fin.snoc y x₀) := by
  have hspec := (existsUnique_skolemGraphFormula ltF hord ha1 φ y).choose_spec
  refine ⟨fun h ↦ h ▸ hspec.1, fun hx₀ ↦ hspec.2 x₀ hx₀ |>.symm⟩

/-- `definableSkolemFn` selects a witness whenever one exists. -/
theorem definableSkolemFn_spec (ltF : L.BoundedFormula Empty 2) {M : Type w} [L.Structure M]
    [Nonempty M] (hord : M ⊨ strictLinearOrderSent ltF)
    (ha1 : ∀ {k : ℕ} (ψ : L.BoundedFormula Empty (k + 1)), M ⊨ a1LeastSent ltF ψ)
    {n : ℕ} (φ : L.BoundedFormula Empty (n + 1)) (y : Fin n → M)
    (hex : ∃ x : M, φ.Realize Empty.elim (Fin.snoc y x)) :
    φ.Realize Empty.elim (Fin.snoc y (definableSkolemFn ltF M hord ha1 φ y)) ∧
      ∀ x : M, ltOfFormula ltF M x (definableSkolemFn ltF M hord ha1 φ y) →
        ¬ φ.Realize Empty.elim (Fin.snoc y x) := by
  have h := (realize_skolemGraphFormula ltF φ Empty.elim y _).mp
    ((definableSkolemFn_eq_iff ltF hord ha1 φ y _).mp rfl)
  rcases h with ⟨_, h1, h2⟩ | ⟨hno, _⟩
  · exact ⟨h1, h2⟩
  · exact False.elim (hno hex)

/-- The expanded Skolem language `skolemLanguage L` obtained by adjoining a function symbol for
every `L`-formula `φ : L.BoundedFormula Empty (n + 1)` to `L`. -/
@[expose] def skolemLanguage (L : Language.{u, v}) : Language.{max u v, v} where
  Functions n := L.Functions n ⊕ L.BoundedFormula Empty (n + 1)
  Relations := L.Relations

/-- Countability of `(skolemLanguage L).Functions` whenever `L.Symbols` is countable. -/
instance instCountableSkolemLanguageFunctions [Countable L.Symbols] :
    Countable (Σ n, (skolemLanguage L).Functions n) := by
  have h1 : Countable (Σ n, L.Functions n) := by
    refine Function.Injective.countable (f := fun p : Σ n, L.Functions n ↦
      (Sum.inl p : L.Symbols)) ?_
    intro ⟨n₁, f₁⟩ ⟨n₂, f₂⟩ h
    injection h
  have h2 : Countable (Σ n, L.BoundedFormula Empty (n + 1)) := by
    refine Function.Injective.countable (f := fun p : Σ n, L.BoundedFormula Empty (n + 1) ↦
      (⟨p.1 + 1, p.2⟩ : Σ n, L.BoundedFormula Empty n)) ?_
    rintro ⟨n₁, φ₁⟩ ⟨n₂, φ₂⟩ h
    injection h with hn hφ
    have hn' : n₁ = n₂ := Nat.succ.inj hn
    subst hn'
    cases hφ
    rfl
  let e : (Σ n, (skolemLanguage L).Functions n) ≃
      (Σ n, L.Functions n) ⊕ (Σ n, L.BoundedFormula Empty (n + 1)) :=
    { toFun := fun ⟨n, x⟩ ↦ x.elim (fun f ↦ .inl ⟨n, f⟩) (fun φ ↦ .inr ⟨n, φ⟩)
      invFun := Sum.elim (fun ⟨n, f⟩ ↦ ⟨n, .inl f⟩) (fun ⟨n, φ⟩ ↦ ⟨n, .inr φ⟩)
      left_inv := fun ⟨n, x⟩ ↦ by cases x <;> rfl
      right_inv := fun x ↦ by rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl }
  exact Countable.of_equiv _ e.symm

/-- Definable `skolemLanguage L`-structure on `M` interpreting `L.Functions` via the ambient
`L.Structure M` and Skolem function symbols via `definableSkolemFn`. -/
@[instance_reducible]
noncomputable def definableSkolemStructure (ltF : L.BoundedFormula Empty 2) (M : Type w)
    [L.Structure M] [Nonempty M] (hord : M ⊨ strictLinearOrderSent ltF)
    (ha1 : ∀ {k : ℕ} (ψ : L.BoundedFormula Empty (k + 1)), M ⊨ a1LeastSent ltF ψ) :
    (skolemLanguage L).Structure M where
  funMap {_} f xs := f.elim (fun f₀ ↦ Structure.funMap (L := L) f₀ xs)
    (fun φ ↦ definableSkolemFn ltF M hord ha1 φ xs)
  RelMap {_} R xs := Structure.RelMap (L := L) R xs

/-- The canonical definable Skolem hull `SH(A)` of a subset `A : Set M` as an `L`-elementary
substructure of `M`. -/
noncomputable def skolemHull (ltF : L.BoundedFormula Empty 2) (M : Type w) [L.Structure M]
    [Nonempty M] (hord : M ⊨ strictLinearOrderSent ltF)
    (ha1 : ∀ {k : ℕ} (ψ : L.BoundedFormula Empty (k + 1)), M ⊨ a1LeastSent ltF ψ)
    (A : Set M) : L.ElementarySubstructure M :=
  let _ : (skolemLanguage L).Structure M := definableSkolemStructure ltF M hord ha1
  let cl := Substructure.closure (skolemLanguage L) A
  let S : L.Substructure M :=
    { carrier := (cl : Set M)
      fun_mem := fun {_} f xs hxs ↦ cl.fun_mem (Sum.inl f) xs hxs }
  S.toElementarySubstructure fun n φ x a ha ↦ by
    have hxs : ∀ i : Fin n, (x i : M) ∈ cl := fun i ↦ (x i).2
    have hmem : definableSkolemFn ltF M hord ha1 φ (Subtype.val ∘ x) ∈ cl :=
      cl.fun_mem (Sum.inr φ) (Subtype.val ∘ x) hxs
    refine ⟨⟨definableSkolemFn ltF M hord ha1 φ (Subtype.val ∘ x), hmem⟩, ?_⟩
    have hspec := definableSkolemFn_spec ltF hord ha1 φ (Subtype.val ∘ x) ⟨a, ?_⟩
    · simpa [Subsingleton.elim (Empty.elim : Empty → M) default] using hspec.1
    · simpa [Subsingleton.elim (default : Empty → M) Empty.elim] using ha

/-- Every element of `A` belongs to `skolemHull ltF M hord ha1 A`. -/
theorem subset_skolemHull (ltF : L.BoundedFormula Empty 2) {M : Type w} [L.Structure M]
    [Nonempty M] (hord : M ⊨ strictLinearOrderSent ltF)
    (ha1 : ∀ {k : ℕ} (ψ : L.BoundedFormula Empty (k + 1)), M ⊨ a1LeastSent ltF ψ)
    (A : Set M) : A ⊆ (skolemHull ltF M hord ha1 A : Set M) := by
  let _ : (skolemLanguage L).Structure M := definableSkolemStructure ltF M hord ha1
  exact Substructure.subset_closure

/-- Monotonicity of `skolemHull` in the generating set `A`. -/
theorem skolemHull_mono (ltF : L.BoundedFormula Empty 2) {M : Type w} [L.Structure M]
    [Nonempty M] (hord : M ⊨ strictLinearOrderSent ltF)
    (ha1 : ∀ {k : ℕ} (ψ : L.BoundedFormula Empty (k + 1)), M ⊨ a1LeastSent ltF ψ)
    {A B : Set M} (hAB : A ⊆ B) :
    (skolemHull ltF M hord ha1 A : Set M) ⊆ (skolemHull ltF M hord ha1 B : Set M) := by
  let _ : (skolemLanguage L).Structure M := definableSkolemStructure ltF M hord ha1
  exact Substructure.closure_mono hAB

/-- Countability of `skolemHull` when `L.Symbols` and `A` are countable. -/
theorem skolemHull_countable [Countable L.Symbols] (ltF : L.BoundedFormula Empty 2) {M : Type w}
    [L.Structure M] [Nonempty M] (hord : M ⊨ strictLinearOrderSent ltF)
    (ha1 : ∀ {k : ℕ} (ψ : L.BoundedFormula Empty (k + 1)), M ⊨ a1LeastSent ltF ψ)
    {A : Set M} (hA : A.Countable) :
    Countable (skolemHull ltF M hord ha1 A) := by
  let _ : (skolemLanguage L).Structure M := definableSkolemStructure ltF M hord ha1
  have hc : Countable (Substructure.closure (skolemLanguage L) A) :=
    Set.Countable.substructure_closure (L := skolemLanguage L) hA
  exact hc

/-- Every elementary substructure `S` containing `A` contains `skolemHull ltF M hord ha1 A`. -/
theorem skolemHull_subset_of_elementary (ltF : L.BoundedFormula Empty 2) {M : Type w}
    [L.Structure M] [Nonempty M] (hord : M ⊨ strictLinearOrderSent ltF)
    (ha1 : ∀ {k : ℕ} (ψ : L.BoundedFormula Empty (k + 1)), M ⊨ a1LeastSent ltF ψ)
    {A : Set M} {S : L.ElementarySubstructure M} (hAS : A ⊆ S) :
    (skolemHull ltF M hord ha1 A : Set M) ⊆ S := by
  let _ : (skolemLanguage L).Structure M := definableSkolemStructure ltF M hord ha1
  let S' : (skolemLanguage L).Substructure M :=
    { carrier := (S : Set M)
      fun_mem := fun {k} f xs hxs ↦ by
        cases f with
        | inl f₀ => exact (S : L.Substructure M).fun_mem f₀ xs hxs
        | inr φ =>
          have hmem : ∀ i : Fin k, xs i ∈ S := hxs
          let xsS : Fin k → S := fun i ↦ ⟨xs i, hmem i⟩
          have hexM : ((skolemGraphFormula ltF φ).ex).Realize
              (S.subtype ∘ Empty.elim) (S.subtype ∘ xsS) := by
            rw [BoundedFormula.realize_ex]
            refine ⟨definableSkolemFn ltF M hord ha1 φ xs, ?_⟩
            have heq := (definableSkolemFn_eq_iff ltF hord ha1 φ xs _).mp rfl
            have hxs_eq : S.subtype ∘ xsS = xs := by
              ext i; simp [ElementarySubstructure.coe_subtype, xsS]
            simpa only [Subsingleton.elim (S.subtype ∘ Empty.elim) Empty.elim, hxs_eq] using heq
          have hexS := (S.subtype.map_boundedFormula (skolemGraphFormula ltF φ).ex
            Empty.elim xsS).mp hexM
          rw [BoundedFormula.realize_ex] at hexS
          obtain ⟨b, hb⟩ := hexS
          have hbM := (S.subtype.map_boundedFormula (skolemGraphFormula ltF φ)
            Empty.elim (Fin.snoc xsS b)).mpr hb
          have hsnoc : S.subtype ∘ Fin.snoc xsS b = Fin.snoc xs b.1 := by
            ext i
            simp only [Function.comp_apply, ElementarySubstructure.coe_subtype]
            induction i using Fin.lastCases <;> simp [xsS]
          have hsub : S.subtype ∘ Empty.elim = Empty.elim := Subsingleton.elim _ _
          rw [hsub, hsnoc] at hbM
          have hbeq : definableSkolemFn ltF M hord ha1 φ xs = b.1 :=
            (definableSkolemFn_eq_iff ltF hord ha1 φ xs b.1).mpr hbM
          change definableSkolemFn ltF M hord ha1 φ xs ∈ (S : Set M)
          rw [hbeq]
          exact b.2 }
  have hcl : Substructure.closure (skolemLanguage L) A ≤ S' := Substructure.closure_le.mpr hAS
  exact hcl

/-- Every element of `skolemHull ltF M hord ha1 A` is realized by a finite-arity `skolemLanguage L`
term applied to a tuple in `A`. -/
theorem mem_skolemHull_iff_exists_term (ltF : L.BoundedFormula Empty 2) {M : Type w}
    [L.Structure M] [Nonempty M] (hord : M ⊨ strictLinearOrderSent ltF)
    (ha1 : ∀ {k : ℕ} (ψ : L.BoundedFormula Empty (k + 1)), M ⊨ a1LeastSent ltF ψ)
    (A : Set M) (x : M) :
    x ∈ skolemHull ltF M hord ha1 A ↔
      ∃ (m : ℕ) (t : (skolemLanguage L).Term (Fin m)) (v : Fin m → M),
        (∀ i, v i ∈ A) ∧
          @Term.realize (skolemLanguage L) M (definableSkolemStructure ltF M hord ha1)
            (Fin m) v t = x := by
  classical
  let _ : (skolemLanguage L).Structure M := definableSkolemStructure ltF M hord ha1
  change x ∈ Substructure.closure (skolemLanguage L) A ↔ _
  rw [Substructure.mem_closure_iff_exists_term]
  constructor
  · rintro ⟨t, rfl⟩
    let m := t.varFinset.card
    let e : t.varFinset ≃ Fin m := t.varFinset.equivFin
    refine ⟨m, t.restrictVar e, fun i ↦ ((e.symm i).1 : M), fun i ↦ (e.symm i).1.2, ?_⟩
    exact Term.realize_restrictVar (Subtype.val : A → M) fun a ↦ by simp
  · rintro ⟨m, t, v, hv, rfl⟩
    refine ⟨t.relabel fun i ↦ ⟨v i, hv i⟩, ?_⟩
    simp only [Term.realize_relabel]; rfl

private def conjList {L : Language.{u, v}} {n : ℕ} :
    List (L.BoundedFormula Empty n) → L.BoundedFormula Empty n
  | [] => ⊤
  | φ :: l => φ ⊓ conjList l

private theorem realize_conjList {L : Language.{u, v}} {M : Type w} [L.Structure M] {n : ℕ}
    (v : Empty → M) (xs : Fin n → M) :
    ∀ l : List (L.BoundedFormula Empty n),
      (conjList l).Realize v xs ↔ ∀ φ ∈ l, φ.Realize v xs
  | [] => by simp [conjList]
  | φ :: l => by
    simp only [conjList, BoundedFormula.realize_inf, realize_conjList v xs l, List.mem_cons,
      forall_eq_or_imp]

private def exN {L : Language.{u, v}} :
    ∀ {m : ℕ} (k : ℕ), L.BoundedFormula Empty (m + k) → L.BoundedFormula Empty m
  | _, 0, φ => φ
  | m, k + 1, φ => (exN (m := m) k φ.ex)

private theorem realize_exN {L : Language.{u, v}} {M : Type w} [L.Structure M] :
    ∀ {m k : ℕ} (φ : L.BoundedFormula Empty (m + k)) (v : Empty → M) (xs : Fin m → M),
      (exN k φ).Realize v xs ↔ ∃ zs : Fin k → M, φ.Realize v (Fin.append xs zs)
  | _, 0, φ, v, xs => by
    simp only [exN]
    constructor
    · intro h
      refine ⟨Fin.elim0, ?_⟩
      rwa [show Fin.append xs Fin.elim0 = xs from funext fun i ↦ Fin.append_left xs Fin.elim0 i]
    · rintro ⟨zs, h⟩
      rwa [show Fin.append xs zs = xs from funext fun i ↦ Fin.append_left xs zs i] at h
  | m, k + 1, φ, v, xs => by
    have hstep := realize_exN (m := m) (k := k) φ.ex v xs
    rw [exN, hstep]
    constructor
    · rintro ⟨zs, hzs⟩
      rw [BoundedFormula.realize_ex] at hzs
      obtain ⟨z, hz⟩ := hzs
      refine ⟨Fin.snoc zs z, ?_⟩
      simpa only [Fin.append_snoc] using hz
    · rintro ⟨zs, hz⟩
      refine ⟨Fin.init zs, ?_⟩
      rw [BoundedFormula.realize_ex]
      refine ⟨zs (Fin.last k), ?_⟩
      simpa only [← Fin.append_snoc, Fin.snoc_init_self] using hz

private def bindTermGraphs {L : Language.{u, v}} {m k : ℕ}
    (gs : Fin k → L.BoundedFormula Empty (m + 1))
    (body : L.BoundedFormula Empty ((m + 1) + k)) : L.BoundedFormula Empty (m + 1) :=
  let liftArg (j : Fin k) : L.BoundedFormula Empty ((m + 1) + k) :=
    (gs j).substBound (Fin.snoc (fun i : Fin m ↦ &(Fin.castAdd k i.castSucc))
      &(Fin.natAdd (m + 1) j))
  exN k (conjList (List.ofFn liftArg) ⊓ body)

private theorem realize_bindTermGraphs {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {m k : ℕ} (gs : Fin k → L.BoundedFormula Empty (m + 1))
    (body : L.BoundedFormula Empty ((m + 1) + k)) (v : Fin m → M) (x : M) :
    (bindTermGraphs gs body).Realize Empty.elim (Fin.snoc v x) ↔
      ∃ zs : Fin k → M,
        (∀ j : Fin k, (gs j).Realize Empty.elim (Fin.snoc v (zs j))) ∧
          body.Realize Empty.elim (Fin.append (Fin.snoc v x) zs) := by
  rw [bindTermGraphs, realize_exN]
  refine exists_congr fun zs ↦ ?_
  simp only [BoundedFormula.realize_inf, realize_conjList, List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff, BoundedFormula.realize_substBound]
  refine and_congr (forall_congr' fun j ↦ iff_of_eq (congrArg _ ?_)) Iff.rfl
  ext i
  induction i using Fin.lastCases <;>
    simp [Term.realize_var, Fin.append_left, Fin.append_right]

/-- First-order `L`-formula `skolemTermGraphFormula ltF t` of bound arity `m + 1` defining the graph
`t(v₀, …, v_{m-1}) = x` of any finite-arity `skolemLanguage L` term `t`. -/
def skolemTermGraphFormula (ltF : L.BoundedFormula Empty 2) {m : ℕ} :
    (skolemLanguage L).Term (Fin m) → L.BoundedFormula Empty (m + 1)
  | .var i => &(Fin.castSucc i) =' &(Fin.last m)
  | .func (.inl f) ts =>
    let gs := fun j ↦ skolemTermGraphFormula ltF (ts j)
    let fTerm : L.Term (Empty ⊕ Fin ((m + 1) + _)) :=
      Term.func f fun j ↦ &(Fin.natAdd (m + 1) j)
    bindTermGraphs gs (fTerm =' &(Fin.castAdd _ (Fin.last m)))
  | .func (.inr φ) ts =>
    let gs := fun j ↦ skolemTermGraphFormula ltF (ts j)
    let body := (skolemGraphFormula ltF φ).substBound
      (Fin.snoc (fun j ↦ &(Fin.natAdd (m + 1) j)) &(Fin.castAdd _ (Fin.last m)))
    bindTermGraphs gs body

/-- Semantic correctness of `skolemTermGraphFormula`: across every nonempty model satisfying
`strictLinearOrderSent ltF` and `a1LeastSent ltF`, `skolemTermGraphFormula ltF t` holds of `(v, x)`
iff `t` evaluates to `x` at `v`. -/
theorem realize_skolemTermGraphFormula (ltF : L.BoundedFormula Empty 2) {M : Type w}
    [L.Structure M] [Nonempty M] (hord : M ⊨ strictLinearOrderSent ltF)
    (ha1 : ∀ {k : ℕ} (ψ : L.BoundedFormula Empty (k + 1)), M ⊨ a1LeastSent ltF ψ)
    {m : ℕ} (t : (skolemLanguage L).Term (Fin m)) (v : Fin m → M) (x : M) :
    (skolemTermGraphFormula ltF t).Realize Empty.elim (Fin.snoc v x) ↔
      @Term.realize (skolemLanguage L) M (definableSkolemStructure ltF M hord ha1)
        (Fin m) v t = x := by
  induction t generalizing x with
  | var i =>
    simp [skolemTermGraphFormula]
  | func f ts ih =>
    let _ : (skolemLanguage L).Structure M := definableSkolemStructure ltF M hord ha1
    rw [Term.realize_func]
    cases f with
    | inl f₀ =>
      change (skolemTermGraphFormula ltF (.func (.inl f₀) ts)).Realize Empty.elim
          (Fin.snoc v x) ↔
        Structure.funMap (L := L) f₀ (fun j ↦ Term.realize v (ts j)) = x
      dsimp only [skolemTermGraphFormula]
      rw [realize_bindTermGraphs]
      simp only [ih]
      constructor
      · rintro ⟨zs, hzs, heq⟩
        simp only [BoundedFormula.realize_bdEqual, Term.realize_func, Function.comp_apply,
          Term.realize_var, Sum.elim_inr, Fin.append_right, Fin.append_left, Fin.snoc_last] at heq
        rw [← heq]
        congr 1; ext j; exact hzs j
      · intro heq
        refine ⟨fun j ↦ Term.realize v (ts j), fun _ ↦ rfl, ?_⟩
        simpa only [BoundedFormula.realize_bdEqual, Term.realize_func, Function.comp_apply,
          Term.realize_var, Sum.elim_inr, Fin.append_right, Fin.append_left, Fin.snoc_last] using
          heq
    | inr φ =>
      change (skolemTermGraphFormula ltF (.func (.inr φ) ts)).Realize Empty.elim
          (Fin.snoc v x) ↔
        definableSkolemFn ltF M hord ha1 φ (fun j ↦ Term.realize v (ts j)) = x
      dsimp only [skolemTermGraphFormula]
      rw [realize_bindTermGraphs]
      simp only [ih]
      constructor
      · rintro ⟨zs, hzs, hbody⟩
        have hzs' : zs = fun j ↦ Term.realize v (ts j) := funext fun j ↦ (hzs j).symm
        subst hzs'
        rw [BoundedFormula.realize_substBound] at hbody
        have harg :
            (fun j ↦ Term.realize (Sum.elim Empty.elim
                (Fin.append (Fin.snoc v x) (fun j ↦ Term.realize v (ts j))))
              ((Fin.snoc (α := fun _ ↦ L.Term (Empty ⊕ Fin _))
                (fun j ↦ &(Fin.natAdd (m + 1) j)) &(Fin.castAdd _ (Fin.last m))) j)) =
              Fin.snoc (fun j ↦ Term.realize v (ts j)) x := by
          ext i; induction i using Fin.lastCases <;>
            simp [Term.realize_var, Fin.append_left, Fin.append_right]
        rw [harg] at hbody
        exact (definableSkolemFn_eq_iff ltF hord ha1 φ _ x).mpr hbody
      · intro heq
        refine ⟨fun j ↦ Term.realize v (ts j), fun _ ↦ rfl, ?_⟩
        rw [BoundedFormula.realize_substBound]
        have harg :
            (fun j ↦ Term.realize (Sum.elim Empty.elim
                (Fin.append (Fin.snoc v x) (fun j ↦ Term.realize v (ts j))))
              ((Fin.snoc (α := fun _ ↦ L.Term (Empty ⊕ Fin _))
                (fun j ↦ &(Fin.natAdd (m + 1) j)) &(Fin.castAdd _ (Fin.last m))) j)) =
              Fin.snoc (fun j ↦ Term.realize v (ts j)) x := by
          ext i; induction i using Fin.lastCases <;>
            simp [Term.realize_var, Fin.append_left, Fin.append_right]
        rw [harg]
        exact (definableSkolemFn_eq_iff ltF hord ha1 φ _ x).mp heq

/-- Any elementary substructure of `M` contains the definable Skolem hull of itself. -/
theorem skolemHull_self_eq (ltF : L.BoundedFormula Empty 2) {M : Type w} [L.Structure M]
    [Nonempty M] (hord : M ⊨ strictLinearOrderSent ltF)
    (ha1 : ∀ {k : ℕ} (ψ : L.BoundedFormula Empty (k + 1)), M ⊨ a1LeastSent ltF ψ)
    (S : L.ElementarySubstructure M) :
    (skolemHull ltF M hord ha1 (S : Set M) : Set M) = (S : Set M) :=
  Set.Subset.antisymm (skolemHull_subset_of_elementary ltF hord ha1 Set.Subset.rfl)
    (subset_skolemHull ltF hord ha1 (S : Set M))

/-- Any directed union of elementary substructures of `M` is closed under definable Skolem
functions and equals its own `skolemHull`. -/
theorem skolemHull_directed_iUnion_eq (ltF : L.BoundedFormula Empty 2) {M : Type w}
    [L.Structure M] [Nonempty M] (hord : M ⊨ strictLinearOrderSent ltF)
    (ha1 : ∀ {k : ℕ} (ψ : L.BoundedFormula Empty (k + 1)), M ⊨ a1LeastSent ltF ψ)
    {ι : Type*} [Nonempty ι] (S : ι → L.ElementarySubstructure M)
    (hdir : ∀ i j : ι, ∃ k : ι, (S i : Set M) ⊆ S k ∧ (S j : Set M) ⊆ S k) :
    (skolemHull ltF M hord ha1 (⋃ i, (S i : Set M)) : Set M) = ⋃ i, (S i : Set M) := by
  classical
  refine Set.Subset.antisymm ?_ (subset_skolemHull ltF hord ha1 _)
  intro x hx
  obtain ⟨m, t, v, hv, rfl⟩ := (mem_skolemHull_iff_exists_term ltF hord ha1 _ x).mp hx
  have hex : ∀ s : Finset (Fin m), ∃ i : ι, ∀ j ∈ s, v j ∈ (S i : Set M) := by
    intro s
    induction s using Finset.induction with
    | empty => exact let ⟨i₀⟩ := ‹Nonempty ι›; ⟨i₀, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
    | @insert a s _ ih =>
      obtain ⟨i₁, hi₁⟩ := ih
      obtain ⟨i₂, hi₂⟩ := Set.mem_iUnion.mp (hv a)
      obtain ⟨k, hk₁, hk₂⟩ := hdir i₁ i₂
      refine ⟨k, fun j hj ↦ ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · exact hk₂ hi₂
      · exact hk₁ (hi₁ j hjs)
  obtain ⟨i, hi⟩ := hex Finset.univ
  have hvS : ∀ j : Fin m, v j ∈ (S i : Set M) := fun j ↦ hi j (Finset.mem_univ j)
  have hmemHull : @Term.realize (skolemLanguage L) M
      (definableSkolemStructure ltF M hord ha1) (Fin m) v t ∈
      (skolemHull ltF M hord ha1 (S i : Set M) : Set M) :=
    (mem_skolemHull_iff_exists_term ltF hord ha1 (S i : Set M) _).mpr ⟨m, t, v, hvS, rfl⟩
  rw [skolemHull_self_eq ltF hord ha1 (S i)] at hmemHull
  exact Set.mem_iUnion.mpr ⟨i, hmemHull⟩

end DefinableSkolem

section PeanoIsShelah

open FirstOrder.Arithmetic

/-- First-order Peano arithmetic `FirstOrder.Arithmetic.peanoTheory` satisfies Shelah's conditions
`A1`–`A3` relative to `arithLtFormula` (`x < y`). -/
theorem peanoTheory_isShelahTheory : IsShelahTheory peanoTheory arithLtFormula where
  isSatisfiable := Theory.Model.isSatisfiable ℕ
  models_strictLinearOrder := by
    rw [Theory.models_sentence_iff]
    intro M
    let _ : CommSemiring M := commSemiringOfPaMinus M
    let _ : LinearOrder M := linearOrderOfPaMinus M
    let _ : CompatibleArithmetic M := compatibleArithmeticOfPaMinus M
    rw [realize_strictLinearOrderSent]
    have hrel : ltOfFormula arithLtFormula M = (· < ·) := by
      ext a b
      simp only [ltOfFormula_iff, realize_arithLtFormula, Matrix.cons_val_zero,
        Matrix.cons_val_one]
    rw [hrel]
    exact inferInstance
  models_a1 {k} φ := by
    rw [Theory.models_sentence_iff]
    intro M
    let _ : CommSemiring M := commSemiringOfPaMinus M
    let _ : LinearOrder M := linearOrderOfPaMinus M
    let _ : CompatibleArithmetic M := compatibleArithmeticOfPaMinus M
    rw [realize_a1LeastSent]
    intro y ⟨x, hx⟩
    let S : Set M := {z : M | φ.Realize Empty.elim (Fin.snoc y z)}
    have hSdef : (Set.range y).Definable₁ Language.arithmetic S := by
      rw [Set.Definable₁, Set.definable_iff_exists_formula_sum]
      let g : Empty → ((Set.range y : Set M) ⊕ Fin 1) ⊕ Fin 0 := Empty.elim
      let σ : Fin (0 + (k + 1)) →
          Language.arithmetic.Term (((Set.range y : Set M) ⊕ Fin 1) ⊕ Fin 0) :=
        Fin.snoc (fun i : Fin k ↦ Term.var (.inl (.inl ⟨y i, Set.mem_range_self i⟩)))
          (Term.var (.inl (.inr 0))) ∘ Fin.cast (Nat.zero_add (k + 1))
      refine ⟨(φ.relabel g).substBound σ, ?_⟩
      ext w
      have hreal : ∀ z : M,
          ((φ.relabel g).substBound σ).Realize (Sum.elim Subtype.val ![z]) Fin.elim0 ↔
            φ.Realize Empty.elim (Fin.snoc y z) := by
        intro z
        rw [BoundedFormula.realize_substBound, BoundedFormula.realize_relabel]
        refine iff_of_eq (congr_arg₂ (BoundedFormula.Realize φ)
          (Subsingleton.elim _ _) ?_)
        ext i
        dsimp only [σ, Function.comp_apply]
        have hidx : Fin.cast (Nat.zero_add (k + 1)) (Fin.natAdd 0 i) = i :=
          Fin.ext (Nat.zero_add i.val)
        rw [hidx]
        induction i using Fin.lastCases <;> simp
      have hw : Sum.elim (Subtype.val : Set.range y → M) ![w 0] = Sum.elim Subtype.val w := by
        congr 1; ext j; rw [Fin.eq_zero j]; rfl
      simpa only [Set.mem_ofPred_eq, Formula.Realize, S,
        Subsingleton.elim (default : Fin 0 → M) Fin.elim0, hw] using (hreal (w 0)).symm
    obtain ⟨x₀, hx₀, hmin⟩ := definable₁_exists_least hSdef ⟨x, hx⟩
    refine ⟨x₀, hx₀, fun z hz hzx ↦ ?_⟩
    simp only [ltOfFormula_iff, realize_arithLtFormula, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hz
    exact not_lt_of_ge (hmin z hzx) hz
  models_a2 := by
    rw [Theory.models_sentence_iff]
    intro M
    let _ : CommSemiring M := commSemiringOfPaMinus M
    let _ : LinearOrder M := linearOrderOfPaMinus M
    let _ : CompatibleArithmetic M := compatibleArithmeticOfPaMinus M
    obtain ⟨hstrict, hcan, ⟨hsucc⟩⟩ :=
      models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
    rw [realize_a2PredSent]
    intro x₀ ⟨z, hz⟩
    simp only [ltOfFormula_iff, realize_arithLtFormula, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hz
    have h1x : 1 ≤ x₀ := by
      simpa only [zero_add] using Order.add_one_le_iff.mpr (zero_le.trans_lt hz)
    obtain ⟨z₀, hz₀⟩ := exists_add_of_le h1x
    have hz₀_eq : z₀ + 1 = x₀ := (add_comm z₀ 1).trans hz₀.symm
    refine ⟨z₀, ?_, fun w hw hlt ↦ ?_⟩
    · simp only [ltOfFormula_iff, realize_arithLtFormula, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      exact hz₀_eq ▸ lt_add_of_pos_right z₀ zero_lt_one
    · simp only [ltOfFormula_iff, realize_arithLtFormula, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hw hlt
      have h1 : z₀ + 1 ≤ w := Order.add_one_le_iff.mpr hlt
      rw [hz₀_eq] at h1
      exact not_lt_of_ge h1 hw
  models_a3 := by
    rw [Theory.models_sentence_iff]
    intro M
    let _ : CommSemiring M := commSemiringOfPaMinus M
    let _ : LinearOrder M := linearOrderOfPaMinus M
    let _ : CompatibleArithmetic M := compatibleArithmeticOfPaMinus M
    obtain ⟨hstrict, _, _⟩ :=
      models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
    rw [realize_a3NoMaxSent]
    intro x
    refine ⟨x + 1, ?_⟩
    simp only [ltOfFormula_iff, realize_arithLtFormula, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact lt_add_of_pos_right x zero_lt_one

end PeanoIsShelah

end Papers.arxiv_2208_13052
