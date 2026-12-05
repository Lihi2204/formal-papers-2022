module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Rauch, Markus Holzer, "On the
   Accepting State Complexity of Operations on Permutation Automata", arXiv:2208.14731,
   https://arxiv.org/abs/2208.14731, DOI: https://doi.org/10.4204/EPTCS.367.12. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.DFA
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Computability.MyhillNerode
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic

/-!
# Core Definitions for Accepting State Complexity of Permutation Automata

Core definitions formalizing Section 2 (`sec:defs`) and the concrete automaton constructions of
Section 3 (`sec:results`) from Christian Rauch and Markus Holzer,
"On the Accepting State Complexity of Operations on Permutation Automata" (`arXiv:2208.14731`,
DOI: `10.4204/EPTCS.367.12`).

## Main definitions

* `IsPermutationDFA`, `IsPRegular`: permutation automata (PFAs) and p-regular languages on
  Mathlib's `DFA` and `Language`.
* `stateCount`, `acceptCount`, `stateComplexity`, `acceptingStateComplexity`: state and accepting
  state complexity measures (`sc` and `asc`).
* `IsMinimalDFA`, `IsAMinimalDFA`: state-minimal and a-minimal DFAs.
* `kleenePlus`, `rightQuotient`, `leftQuotientLang`: Kleene plus and language quotients alongside
  Mathlib's complement, Kleene star, union, difference, intersection, and reversal.
* `unaryOpRange*`, `binaryOpRange*` and the paper's named range sets `gCompl*`, `gStar*`, `gPlus*`,
  `gUnion*`, `gDiff*`, `gInter*`, `gRev*`, `gQuot*`.
* `cyclicPFA`, `wordPFA`, `revPFA`, `quotDFA`: cyclic unary PFAs, binary-word unary PFAs,
  reversal PFAs `A_R`, and quotient DFAs `Ã`.
-/

public section

namespace Papers.arxiv_2208_14731

open scoped Computability

universe u v

/-! ### Positive integers and intervals (Section 2, `main.tex:211-218`) -/

/-- The set of positive integers `{1, 2, 3, ...}`, matching the paper's convention for `ℕ`. -/
public abbrev posNat : Set ℕ := Set.Ici 1

/-- The set of positive integers greater than or equal to `x`, matching `ℕ_{≥ x}` in the paper. -/
public abbrev posNatGe (x : ℕ) : Set ℕ := Set.Ici (max 1 x)

/-- For `1 ≤ x`, `posNatGe x` simplifies to `Set.Ici x`. -/
@[simp]
theorem posNatGe_of_one_le {x : ℕ} (hx : 1 ≤ x) : posNatGe x = Set.Ici x := by
  simp [posNatGe, max_eq_right hx]

/-! ### Permutation automata, complexity measures, and minimality (`main.tex:219-255`) -/

/-- A DFA is a *permutation automaton* (PFA) if every input symbol induces a bijection on its
state set. -/
public def IsPermutationDFA {α : Type u} {σ : Type v} (M : DFA α σ) : Prop :=
  ∀ a : α, Function.Bijective (fun q ↦ M.step q a)

/-- Characterization of `IsPermutationDFA`. -/
theorem isPermutationDFA_iff {α : Type u} {σ : Type v} {M : DFA α σ} :
    IsPermutationDFA M ↔ ∀ a : α, Function.Bijective (fun q ↦ M.step q a) := by
  rfl

/-- A language is *p-regular* (accepted by a permutation automaton) if there exists a finite-state
permutation DFA accepting it. -/
public def IsPRegular {α : Type u} (L : Language α) : Prop :=
  ∃ (σ : Type) (_ : Finite σ) (M : DFA α σ), IsPermutationDFA M ∧ M.accepts = L

/-- Characterization of `IsPRegular`. -/
theorem isPRegular_iff {α : Type u} {L : Language α} :
    IsPRegular L ↔
      ∃ (σ : Type) (_ : Finite σ) (M : DFA α σ), IsPermutationDFA M ∧ M.accepts = L := by
  rfl

/-- Every p-regular language is regular. -/
theorem IsPRegular.isRegular {α : Type u} {L : Language α} (h : IsPRegular L) : L.IsRegular := by
  obtain ⟨σ, hfin, M, _, hacc⟩ := h
  have := Fintype.ofFinite σ
  exact Language.isRegular_iff.mpr ⟨σ, this, M, hacc⟩

/-- Transporting `IsPermutationDFA` along a state-space equivalence. -/
theorem IsPermutationDFA.reindex {α : Type u} {σ : Type v} {τ : Type*}
    {M : DFA α σ} (hM : IsPermutationDFA M) (e : σ ≃ τ) :
    IsPermutationDFA (DFA.reindex e M) := by
  intro a
  have hstep : (fun q ↦ (DFA.reindex e M).step q a) = e ∘ (fun q ↦ M.step q a) ∘ e.symm := rfl
  rw [hstep]
  exact e.bijective.comp ((hM a).comp e.symm.bijective)

/-- Universe-polymorphic characterization of `IsPRegular`. -/
theorem isPRegular_iff_exists {α : Type u} {L : Language α} :
    IsPRegular L ↔
      ∃ (σ : Type v) (_ : Finite σ) (M : DFA α σ), IsPermutationDFA M ∧ M.accepts = L := by
  constructor
  · rintro ⟨σ, hfin, M, hperm, hacc⟩
    have := Fintype.ofFinite σ
    let e' : σ ≃ ULift.{v} (Fin (Fintype.card σ)) := (Fintype.equivFin σ).trans Equiv.ulift.symm
    refine ⟨ULift.{v} (Fin (Fintype.card σ)), inferInstance, DFA.reindex e' M,
      hperm.reindex e', ?_⟩
    simpa using hacc
  · rintro ⟨σ, hfin, M, hperm, hacc⟩
    have := Fintype.ofFinite σ
    let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
    refine ⟨Fin (Fintype.card σ), inferInstance, DFA.reindex e M, hperm.reindex e, ?_⟩
    simpa using hacc

/-- The number of states `sc(A)` of a DFA `A`. -/
public noncomputable def stateCount {α : Type u} {σ : Type v} (_ : DFA α σ) : ℕ :=
  Nat.card σ

/-- The number of accepting states `asc(A)` of a DFA `A`. -/
public noncomputable def acceptCount {α : Type u} {σ : Type v} (M : DFA α σ) : ℕ :=
  Nat.card M.accept

/-- `stateCount` equals `Nat.card σ`. -/
theorem stateCount_eq {α : Type u} {σ : Type v} (M : DFA α σ) : stateCount M = Nat.card σ := by
  rfl

/-- `acceptCount` equals `Nat.card M.accept`. -/
theorem acceptCount_eq {α : Type u} {σ : Type v} (M : DFA α σ) :
    acceptCount M = Nat.card M.accept := by
  rfl

/-- The *state complexity* `sc(L)` of a language `L`: the minimum number of states of a
finite-state DFA accepting `L`. -/
public noncomputable def stateComplexity {α : Type u} (L : Language α) : ℕ :=
  sInf { n : ℕ | ∃ (σ : Type) (_ : Finite σ) (M : DFA α σ), M.accepts = L ∧ stateCount M = n }

/-- The *accepting state complexity* `asc(L)` of a language `L`: the minimum number of accepting
states of a finite-state DFA accepting `L`. -/
public noncomputable def acceptingStateComplexity {α : Type u} (L : Language α) : ℕ :=
  sInf { n : ℕ | ∃ (σ : Type) (_ : Finite σ) (M : DFA α σ), M.accepts = L ∧ acceptCount M = n }

/-- A finite-state DFA `M` is *minimal* if no equivalent finite-state DFA has fewer states. -/
public def IsMinimalDFA {α : Type u} {σ : Type v} (M : DFA α σ) : Prop :=
  Finite σ ∧
    ∀ (τ : Type) [Finite τ] (N : DFA α τ), N.accepts = M.accepts → stateCount M ≤ stateCount N

/-- A finite-state DFA `M` is *a-minimal* if no equivalent finite-state DFA has fewer accepting
states. -/
public def IsAMinimalDFA {α : Type u} {σ : Type v} (M : DFA α σ) : Prop :=
  Finite σ ∧
    ∀ (τ : Type) [Finite τ] (N : DFA α τ), N.accepts = M.accepts → acceptCount M ≤ acceptCount N

/-- Characterization of `IsMinimalDFA`. -/
theorem isMinimalDFA_iff {α : Type u} {σ : Type v} {M : DFA α σ} :
    IsMinimalDFA M ↔
      Finite σ ∧
        ∀ (τ : Type) [Finite τ] (N : DFA α τ), N.accepts = M.accepts →
          stateCount M ≤ stateCount N := by
  rfl

/-- Characterization of `IsAMinimalDFA`. -/
theorem isAMinimalDFA_iff {α : Type u} {σ : Type v} {M : DFA α σ} :
    IsAMinimalDFA M ↔
      Finite σ ∧
        ∀ (τ : Type) [Finite τ] (N : DFA α τ), N.accepts = M.accepts →
          acceptCount M ≤ acceptCount N := by
  rfl

/-- Universe-polymorphic `stateCount` invariance under `DFA.reindex`. -/
@[simp]
theorem stateCount_reindex {α : Type u} {σ : Type v} {τ : Type*} (e : σ ≃ τ) (M : DFA α σ) :
    stateCount (DFA.reindex e M) = stateCount M := by
  simp only [stateCount_eq]
  exact Nat.card_congr e.symm

/-- Universe-polymorphic `acceptCount` invariance under `DFA.reindex`. -/
@[simp]
theorem acceptCount_reindex {α : Type u} {σ : Type v} {τ : Type*} (e : σ ≃ τ) (M : DFA α σ) :
    acceptCount (DFA.reindex e M) = acceptCount M := by
  simp only [acceptCount_eq]
  refine Nat.card_congr ?_
  exact
    { toFun := fun ⟨q, hq⟩ ↦ ⟨e.symm q, hq⟩
      invFun := fun ⟨q, hq⟩ ↦ ⟨e q, by simpa [DFA.reindex] using hq⟩
      left_inv := fun ⟨q, _⟩ ↦ Subtype.ext (e.apply_symm_apply q)
      right_inv := fun ⟨q, _⟩ ↦ Subtype.ext (e.symm_apply_apply q) }

/-- `stateComplexity` is bounded above by the state count of any finite DFA accepting `L`. -/
theorem stateComplexity_le {α : Type u} {σ : Type v} [Finite σ]
    (M : DFA α σ) : stateComplexity M.accepts ≤ stateCount M := by
  have := Fintype.ofFinite σ
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  refine Nat.sInf_le ?_
  exact ⟨Fin (Fintype.card σ), inferInstance, DFA.reindex e M, by simp, by simp⟩

/-- `acceptingStateComplexity` is bounded above by `acceptCount M` of any finite DFA accepting `L`.
-/
theorem acceptingStateComplexity_le {α : Type u} {σ : Type v} [Finite σ]
    (M : DFA α σ) : acceptingStateComplexity M.accepts ≤ acceptCount M := by
  have := Fintype.ofFinite σ
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  refine Nat.sInf_le ?_
  exact ⟨Fin (Fintype.card σ), inferInstance, DFA.reindex e M,
    DFA.accepts_reindex M e, acceptCount_reindex e M⟩

/-- Lower bound on `stateComplexity`: if every finite DFA accepting `L` has at least `n` states,
then `n ≤ stateComplexity L`. -/
theorem le_stateComplexity {α : Type u} {L : Language α} {n : ℕ} (hL : L.IsRegular)
    (h : ∀ (τ : Type) [Finite τ] (N : DFA α τ), N.accepts = L → n ≤ stateCount N) :
    n ≤ stateComplexity L := by
  refine le_csInf ?_ ?_
  · obtain ⟨σ, hfin, M, hacc⟩ := hL
    exact ⟨stateCount M, σ, Fintype.finite hfin, M, hacc, rfl⟩
  · rintro k ⟨τ, hfin, N, hacc, rfl⟩
    exact h τ N hacc

/-- Lower bound on `acceptingStateComplexity`: if every finite DFA accepting `L` has at least `n`
accepting states, then `n ≤ acceptingStateComplexity L`. -/
theorem le_acceptingStateComplexity {α : Type u} {L : Language α} {n : ℕ} (hL : L.IsRegular)
    (h : ∀ (τ : Type) [Finite τ] (N : DFA α τ), N.accepts = L → n ≤ acceptCount N) :
    n ≤ acceptingStateComplexity L := by
  refine le_csInf ?_ ?_
  · obtain ⟨σ, hfin, M, hacc⟩ := hL
    exact ⟨acceptCount M, σ, Fintype.finite hfin, M, hacc, rfl⟩
  · rintro k ⟨τ, hfin, N, hacc, rfl⟩
    exact h τ N hacc

/-- `IsMinimalDFA` is equivalent to attaining `stateComplexity` (for finite-state DFAs). -/
theorem isMinimalDFA_iff_stateCount_eq {α : Type u} {σ : Type v} [Finite σ] (M : DFA α σ) :
    IsMinimalDFA M ↔ stateCount M = stateComplexity M.accepts := by
  have := Fintype.ofFinite σ
  constructor
  · intro hmin
    refine le_antisymm ?_ (stateComplexity_le M)
    refine le_csInf ?_ ?_
    · exact ⟨stateCount M, Fin (Fintype.card σ), inferInstance,
        DFA.reindex (Fintype.equivFin σ) M, by simp, by simp⟩
    · rintro n ⟨τ, hfin, N, hacc, rfl⟩
      exact hmin.2 τ N hacc
  · intro heq
    refine ⟨inferInstance, fun τ _ N hacc ↦ ?_⟩
    rw [heq, ← hacc]
    exact stateComplexity_le N

/-- `IsAMinimalDFA` is equivalent to attaining `acceptingStateComplexity` (for finite-state DFAs).
-/
theorem isAMinimalDFA_iff_acceptCount_eq {α : Type u} {σ : Type v} [Finite σ] (M : DFA α σ) :
    IsAMinimalDFA M ↔ acceptCount M = acceptingStateComplexity M.accepts := by
  have := Fintype.ofFinite σ
  constructor
  · intro hmin
    refine le_antisymm ?_ (acceptingStateComplexity_le M)
    refine le_csInf ?_ ?_
    · exact ⟨acceptCount M, Fin (Fintype.card σ), inferInstance,
        DFA.reindex (Fintype.equivFin σ) M,
        DFA.accepts_reindex M (Fintype.equivFin σ),
        acceptCount_reindex (Fintype.equivFin σ) M⟩
    · rintro n ⟨τ, hfin, N, hacc, rfl⟩
      exact hmin.2 τ N hacc
  · intro heq
    refine ⟨inferInstance, fun τ _ N hacc ↦ ?_⟩
    rw [heq, ← hacc]
    exact acceptingStateComplexity_le N

/-! ### Language operations (`main.tex:257-295, 425-438, 885-895`) -/

/-- The Kleene plus `L⁺ = L · L∗` of a language `L`. -/
public def kleenePlus {α : Type u} (L : Language α) : Language α :=
  L * L∗

/-- Equation lemma for `kleenePlus`. -/
theorem kleenePlus_eq {α : Type u} (L : Language α) : kleenePlus L = L * L∗ := by
  rfl

/-- Membership characterization for `kleenePlus`. -/
theorem mem_kleenePlus {α : Type u} {L : Language α} {x : List α} :
    x ∈ kleenePlus L ↔ ∃ a ∈ L, ∃ b ∈ L∗, a ++ b = x := by
  exact Language.mem_mul

/-- The empty word belongs to `L⁺` iff it belongs to `L`. -/
theorem nil_mem_kleenePlus_iff {α : Type u} {L : Language α} :
    [] ∈ kleenePlus L ↔ [] ∈ L := by
  constructor
  · rintro ⟨a, ha, b, _, hab⟩
    rw [List.append_eq_nil_iff] at hab
    rcases hab with ⟨rfl, _⟩
    exact ha
  · intro h
    exact mem_kleenePlus.mpr ⟨[], h, [], Language.nil_mem_kstar L, rfl⟩

/-- `kleenePlus` of the empty language is empty. -/
@[simp]
theorem kleenePlus_zero {α : Type u} : kleenePlus (0 : Language α) = 0 := by
  simp [kleenePlus]

/-- Every word in `L⁺` belongs to `L∗`. -/
theorem kleenePlus_le_kstar {α : Type u} (L : Language α) : kleenePlus L ≤ L∗ := by
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_kleenePlus.mp hx
  obtain ⟨S, rfl, hS⟩ := Language.mem_kstar.mp hb
  refine Language.mem_kstar.mpr ⟨a :: S, rfl, ?_⟩
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy'
  · exact ha
  · exact hS y hy'

/-- Any nonempty word in `L∗` belongs to `L⁺`. -/
theorem mem_kleenePlus_of_mem_kstar_ne_nil {α : Type u} {L : Language α} {x : List α}
    (hx : x ∈ L∗) (hne : x ≠ []) : x ∈ kleenePlus L := by
  obtain ⟨S, rfl, hS⟩ := Language.mem_kstar_iff_exists_nonempty.mp hx
  cases S with
  | nil => simp at hne
  | cons a rest =>
    refine mem_kleenePlus.mpr ⟨a, (hS a (by simp)).1, rest.flatten, ?_, rfl⟩
    exact Language.mem_kstar.mpr ⟨rest, rfl, fun y hy ↦ (hS y (by simp [hy])).1⟩

/-- The right quotient `L₁ L₂⁻¹ = { u | ∃ v ∈ L₂, u ++ v ∈ L₁ }`. -/
public def rightQuotient {α : Type u} (L₁ L₂ : Language α) : Language α :=
  { u : List α | ∃ v ∈ L₂, u ++ v ∈ L₁ }

/-- Membership characterization for `rightQuotient`. -/
theorem mem_rightQuotient {α : Type u} {L₁ L₂ : Language α} {u : List α} :
    u ∈ rightQuotient L₁ L₂ ↔ ∃ v ∈ L₂, u ++ v ∈ L₁ := by
  rfl

/-- Right quotient with `0` on the left is `0`. -/
@[simp]
theorem rightQuotient_zero_left {α : Type u} (L₂ : Language α) :
    rightQuotient (0 : Language α) L₂ = 0 := by
  ext u
  simp [mem_rightQuotient]

/-- Right quotient with `0` on the right is `0`. -/
@[simp]
theorem rightQuotient_zero_right {α : Type u} (L₁ : Language α) :
    rightQuotient L₁ (0 : Language α) = 0 := by
  ext u
  simp [mem_rightQuotient]

/-- The left quotient `L₂⁻¹ L₁ = { u | ∃ v ∈ L₂, v ++ u ∈ L₁ }`. -/
public def leftQuotientLang {α : Type u} (L₂ L₁ : Language α) : Language α :=
  { u : List α | ∃ v ∈ L₂, v ++ u ∈ L₁ }

/-- Membership characterization for `leftQuotientLang`. -/
theorem mem_leftQuotientLang {α : Type u} {L₂ L₁ : Language α} {u : List α} :
    u ∈ leftQuotientLang L₂ L₁ ↔ ∃ v ∈ L₂, v ++ u ∈ L₁ := by
  rfl

/-- Every word over `Unit` equals `List.replicate w.length ()`. -/
theorem list_unit_eq_replicate (w : List Unit) : w = List.replicate w.length () := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    cases a
    simp only [List.length_cons, List.replicate_succ]
    exact congrArg (List.cons ()) ih

/-- For unary languages, left and right quotients coincide (`main.tex:892-894`). -/
theorem leftQuotientLang_eq_rightQuotient_unary (L₁ L₂ : Language Unit) :
    leftQuotientLang L₂ L₁ = rightQuotient L₁ L₂ := by
  ext u
  simp only [mem_leftQuotientLang, mem_rightQuotient]
  constructor <;> rintro ⟨v, hv, huv⟩
  · refine ⟨v, hv, ?_⟩
    have hcomm : u ++ v = v ++ u := by
      rw [list_unit_eq_replicate u, list_unit_eq_replicate v,
        ← List.replicate_add, ← List.replicate_add, Nat.add_comm]
    rwa [hcomm]
  · refine ⟨v, hv, ?_⟩
    have hcomm : v ++ u = u ++ v := by
      rw [list_unit_eq_replicate u, list_unit_eq_replicate v,
        ← List.replicate_add, ← List.replicate_add, Nat.add_comm]
    rwa [hcomm]

/-! ### Operational complexity range sets (`main.tex:257-268`) -/

/-- General range `g^c_op(m)` for a unary language operation over arbitrary finite nonempty
alphabets. -/
public def unaryOpRange (c : ∀ {α : Type}, Language α → ℕ)
    (op : ∀ {α : Type}, Language α → Language α) (m : ℕ) : Set ℕ :=
  { r : ℕ | ∃ (α : Type) (_ : Fintype α) (_ : Nonempty α) (L : Language α),
      L.IsRegular ∧ c L = m ∧ c (op L) = r }

/-- Unary-alphabet range `g^{c,u}_op(m)` for a unary language operation. -/
public def unaryOpRangeUnary (c : Language Unit → ℕ)
    (op : Language Unit → Language Unit) (m : ℕ) : Set ℕ :=
  { r : ℕ | ∃ L : Language Unit, L.IsRegular ∧ c L = m ∧ c (op L) = r }

/-- General PFA range `g^c_{op,PFA}(m)` for a unary language operation over arbitrary finite
nonempty alphabets. -/
public def unaryOpRangePFA (c : ∀ {α : Type}, Language α → ℕ)
    (op : ∀ {α : Type}, Language α → Language α) (m : ℕ) : Set ℕ :=
  { r : ℕ | ∃ (α : Type) (_ : Fintype α) (_ : Nonempty α) (L : Language α),
      IsPRegular L ∧ c L = m ∧ c (op L) = r }

/-- Unary-alphabet PFA range `g^{c,u}_{op,PFA}(m)` for a unary language operation. -/
public def unaryOpRangePFAUnary (c : Language Unit → ℕ)
    (op : Language Unit → Language Unit) (m : ℕ) : Set ℕ :=
  { r : ℕ | ∃ L : Language Unit, IsPRegular L ∧ c L = m ∧ c (op L) = r }

/-- Unary-alphabet range `g^{c,u}_op(m, n)` for a binary language operation. -/
public def binaryOpRangeUnary (c : Language Unit → ℕ)
    (op : Language Unit → Language Unit → Language Unit) (m n : ℕ) : Set ℕ :=
  { r : ℕ | ∃ L₁ L₂ : Language Unit,
      L₁.IsRegular ∧ L₂.IsRegular ∧ c L₁ = m ∧ c L₂ = n ∧ c (op L₁ L₂) = r }

/-- Unary-alphabet PFA range `g^{c,u}_{op,PFA}(m, n)` for a binary language operation. -/
public def binaryOpRangePFAUnary (c : Language Unit → ℕ)
    (op : Language Unit → Language Unit → Language Unit) (m n : ℕ) : Set ℕ :=
  { r : ℕ | ∃ L₁ L₂ : Language Unit,
      IsPRegular L₁ ∧ IsPRegular L₂ ∧ c L₁ = m ∧ c L₂ = n ∧ c (op L₁ L₂) = r }

/-- Membership characterization for `unaryOpRange`. -/
theorem mem_unaryOpRange {c : ∀ {α : Type}, Language α → ℕ}
    {op : ∀ {α : Type}, Language α → Language α} {m r : ℕ} :
    r ∈ unaryOpRange c op m ↔
      ∃ (α : Type) (_ : Fintype α) (_ : Nonempty α) (L : Language α),
        L.IsRegular ∧ c L = m ∧ c (op L) = r := by
  rfl

/-- Membership characterization for `unaryOpRangeUnary`. -/
theorem mem_unaryOpRangeUnary {c : Language Unit → ℕ}
    {op : Language Unit → Language Unit} {m r : ℕ} :
    r ∈ unaryOpRangeUnary c op m ↔
      ∃ L : Language Unit, L.IsRegular ∧ c L = m ∧ c (op L) = r := by
  rfl

/-- Membership characterization for `unaryOpRangePFA`. -/
theorem mem_unaryOpRangePFA {c : ∀ {α : Type}, Language α → ℕ}
    {op : ∀ {α : Type}, Language α → Language α} {m r : ℕ} :
    r ∈ unaryOpRangePFA c op m ↔
      ∃ (α : Type) (_ : Fintype α) (_ : Nonempty α) (L : Language α),
        IsPRegular L ∧ c L = m ∧ c (op L) = r := by
  rfl

/-- Membership characterization for `unaryOpRangePFAUnary`. -/
theorem mem_unaryOpRangePFAUnary {c : Language Unit → ℕ}
    {op : Language Unit → Language Unit} {m r : ℕ} :
    r ∈ unaryOpRangePFAUnary c op m ↔
      ∃ L : Language Unit, IsPRegular L ∧ c L = m ∧ c (op L) = r := by
  rfl

/-- Membership characterization for `binaryOpRangeUnary`. -/
theorem mem_binaryOpRangeUnary {c : Language Unit → ℕ}
    {op : Language Unit → Language Unit → Language Unit} {m n r : ℕ} :
    r ∈ binaryOpRangeUnary c op m n ↔
      ∃ L₁ L₂ : Language Unit,
        L₁.IsRegular ∧ L₂.IsRegular ∧ c L₁ = m ∧ c L₂ = n ∧ c (op L₁ L₂) = r := by
  rfl

/-- Membership characterization for `binaryOpRangePFAUnary`. -/
theorem mem_binaryOpRangePFAUnary {c : Language Unit → ℕ}
    {op : Language Unit → Language Unit → Language Unit} {m n r : ℕ} :
    r ∈ binaryOpRangePFAUnary c op m n ↔
      ∃ L₁ L₂ : Language Unit,
        IsPRegular L₁ ∧ IsPRegular L₂ ∧ c L₁ = m ∧ c L₂ = n ∧ c (op L₁ L₂) = r := by
  rfl

/-- Inclusion of unary PFA ranges into general PFA ranges. -/
theorem unaryOpRangePFAUnary_subset_unaryOpRangePFA
    (c : ∀ {α : Type}, Language α → ℕ) (op : ∀ {α : Type}, Language α → Language α) (m : ℕ) :
    unaryOpRangePFAUnary c op m ⊆ unaryOpRangePFA c op m := by
  rintro r ⟨L, hreg, hm, hr⟩
  exact ⟨Unit, inferInstance, inferInstance, L, hreg, hm, hr⟩

/-- Inclusion of general PFA ranges into general DFA ranges. -/
theorem unaryOpRangePFA_subset_unaryOpRange
    (c : ∀ {α : Type}, Language α → ℕ) (op : ∀ {α : Type}, Language α → Language α) (m : ℕ) :
    unaryOpRangePFA c op m ⊆ unaryOpRange c op m := by
  rintro r ⟨α, hfin, hne, L, hpfa, hm, hr⟩
  exact ⟨α, hfin, hne, L, hpfa.isRegular, hm, hr⟩

/-- Inclusion of unary DFA ranges into general DFA ranges. -/
theorem unaryOpRangeUnary_subset_unaryOpRange
    (c : ∀ {α : Type}, Language α → ℕ) (op : ∀ {α : Type}, Language α → Language α) (m : ℕ) :
    unaryOpRangeUnary c op m ⊆ unaryOpRange c op m := by
  rintro r ⟨L, hreg, hm, hr⟩
  exact ⟨Unit, inferInstance, inferInstance, L, hreg, hm, hr⟩

/-- Inclusion of unary PFA ranges into unary DFA ranges. -/
theorem unaryOpRangePFAUnary_subset_unaryOpRangeUnary
    (c : Language Unit → ℕ) (op : Language Unit → Language Unit) (m : ℕ) :
    unaryOpRangePFAUnary c op m ⊆ unaryOpRangeUnary c op m := by
  rintro r ⟨L, hpfa, hm, hr⟩
  exact ⟨L, hpfa.isRegular, hm, hr⟩

/-- Inclusion of unary binary-op PFA ranges into unary DFA ranges. -/
theorem binaryOpRangePFAUnary_subset_binaryOpRangeUnary
    (c : Language Unit → ℕ) (op : Language Unit → Language Unit → Language Unit) (m n : ℕ) :
    binaryOpRangePFAUnary c op m n ⊆ binaryOpRangeUnary c op m n := by
  rintro r ⟨L₁, L₂, h₁, h₂, hm, hn, hr⟩
  exact ⟨L₁, L₂, h₁.isRegular, h₂.isRegular, hm, hn, hr⟩

/-! ### Named operational complexity range sets used in the paper -/

noncomputable section

/-- State complexity range `g^{sc}_C(m)` for complementation. -/
public abbrev gScCompl (m : ℕ) : Set ℕ :=
  unaryOpRange stateComplexity (fun L ↦ Lᶜ) m

/-- Unary state complexity range `g^{sc,u}_C(m)` for complementation. -/
public abbrev gScComplUnary (m : ℕ) : Set ℕ :=
  unaryOpRangeUnary stateComplexity (fun L ↦ Lᶜ) m

/-- Accepting state complexity range `g^{asc}_C(m)` for complementation. -/
public abbrev gCompl (m : ℕ) : Set ℕ :=
  unaryOpRange acceptingStateComplexity (fun L ↦ Lᶜ) m

/-- Unary accepting state complexity range `g^{asc,u}_C(m)` for complementation. -/
public abbrev gComplUnary (m : ℕ) : Set ℕ :=
  unaryOpRangeUnary acceptingStateComplexity (fun L ↦ Lᶜ) m

/-- PFA accepting state complexity range `g^{asc}_{C,PFA}(m)` for complementation. -/
public abbrev gComplPFA (m : ℕ) : Set ℕ :=
  unaryOpRangePFA acceptingStateComplexity (fun L ↦ Lᶜ) m

/-- Unary PFA accepting state complexity range `g^{asc,u}_{C,PFA}(m)` for complementation. -/
public abbrev gComplPFAUnary (m : ℕ) : Set ℕ :=
  unaryOpRangePFAUnary acceptingStateComplexity (fun L ↦ Lᶜ) m

/-- Unary accepting state complexity range `g^{asc,u}_*(m)` for Kleene star. -/
public abbrev gStarUnary (m : ℕ) : Set ℕ :=
  unaryOpRangeUnary acceptingStateComplexity (fun L ↦ L∗) m

/-- Unary PFA accepting state complexity range `g^{asc,u}_{*,PFA}(m)` for Kleene star. -/
public abbrev gStarPFAUnary (m : ℕ) : Set ℕ :=
  unaryOpRangePFAUnary acceptingStateComplexity (fun L ↦ L∗) m

/-- Unary accepting state complexity range `g^{asc,u}_+(m)` for Kleene plus. -/
public abbrev gPlusUnary (m : ℕ) : Set ℕ :=
  unaryOpRangeUnary acceptingStateComplexity kleenePlus m

/-- Unary PFA accepting state complexity range `g^{asc,u}_{+,PFA}(m)` for Kleene plus. -/
public abbrev gPlusPFAUnary (m : ℕ) : Set ℕ :=
  unaryOpRangePFAUnary acceptingStateComplexity kleenePlus m

/-- Unary accepting state complexity range `g^{asc,u}_∪(m, n)` for union. -/
public abbrev gUnionUnary (m n : ℕ) : Set ℕ :=
  binaryOpRangeUnary acceptingStateComplexity (fun L₁ L₂ ↦ L₁ + L₂) m n

/-- Unary PFA accepting state complexity range `g^{asc,u}_{∪,PFA}(m, n)` for union. -/
public abbrev gUnionPFAUnary (m n : ℕ) : Set ℕ :=
  binaryOpRangePFAUnary acceptingStateComplexity (fun L₁ L₂ ↦ L₁ + L₂) m n

/-- Unary accepting state complexity range `g^{asc,u}_\(m, n)` for set difference. -/
public abbrev gDiffUnary (m n : ℕ) : Set ℕ :=
  binaryOpRangeUnary acceptingStateComplexity (fun L₁ L₂ ↦ L₁ - L₂) m n

/-- Unary PFA accepting state complexity range `g^{asc,u}_{\,PFA}(m, n)` for set difference. -/
public abbrev gDiffPFAUnary (m n : ℕ) : Set ℕ :=
  binaryOpRangePFAUnary acceptingStateComplexity (fun L₁ L₂ ↦ L₁ - L₂) m n

/-- Unary accepting state complexity range `g^{asc,u}_∩(m, n)` for intersection. -/
public abbrev gInterUnary (m n : ℕ) : Set ℕ :=
  binaryOpRangeUnary acceptingStateComplexity (fun L₁ L₂ ↦ L₁ ⊓ L₂) m n

/-- Unary PFA accepting state complexity range `g^{asc,u}_{∩,PFA}(m, n)` for intersection. -/
public abbrev gInterPFAUnary (m n : ℕ) : Set ℕ :=
  binaryOpRangePFAUnary acceptingStateComplexity (fun L₁ L₂ ↦ L₁ ⊓ L₂) m n

/-- Accepting state complexity range `g^{asc}_R(m)` for reversal. -/
public abbrev gRev (m : ℕ) : Set ℕ :=
  unaryOpRange acceptingStateComplexity (fun L ↦ L.reverse) m

/-- PFA accepting state complexity range `g^{asc}_{R,PFA}(m)` for reversal. -/
public abbrev gRevPFA (m : ℕ) : Set ℕ :=
  unaryOpRangePFA acceptingStateComplexity (fun L ↦ L.reverse) m

/-- Unary accepting state complexity range `g^{asc,u}_{⁻¹}(m, n)` for right quotient. -/
public abbrev gQuotUnary (m n : ℕ) : Set ℕ :=
  binaryOpRangeUnary acceptingStateComplexity rightQuotient m n

/-- Unary PFA accepting state complexity range `g^{asc,u}_{⁻¹,PFA}(m, n)` for right quotient. -/
public abbrev gQuotPFAUnary (m n : ℕ) : Set ℕ :=
  binaryOpRangePFAUnary acceptingStateComplexity rightQuotient m n

end

/-! ### Concrete automaton constructions (`main.tex:304-320, 349-358, 777-792, 885-895`) -/

/-- The cyclic unary PFA of length `j > 0` with accepting states `I ⊆ Fin j`, transitioning via
`q ↦ (q + 1) mod j` from start state `0`. -/
public def cyclicPFA (j : ℕ) (hj : 0 < j) (I : Finset (Fin j)) : DFA Unit (Fin j) where
  step q _ := ⟨(q.val + 1) % j, Nat.mod_lt _ hj⟩
  start := ⟨0, hj⟩
  accept := (I : Set (Fin j))

/-- The transition function of `cyclicPFA`. -/
@[simp]
theorem cyclicPFA_step (j : ℕ) (hj : 0 < j) (I : Finset (Fin j)) (q : Fin j) (a : Unit) :
    (cyclicPFA j hj I).step q a = ⟨(q.val + 1) % j, Nat.mod_lt _ hj⟩ := by
  rfl

/-- The start state of `cyclicPFA`. -/
@[simp]
theorem cyclicPFA_start (j : ℕ) (hj : 0 < j) (I : Finset (Fin j)) :
    (cyclicPFA j hj I).start = ⟨0, hj⟩ := by
  rfl

/-- Acceptance membership in `cyclicPFA`. -/
@[simp]
theorem mem_cyclicPFA_accept (j : ℕ) (hj : 0 < j) (I : Finset (Fin j)) (q : Fin j) :
    q ∈ (cyclicPFA j hj I).accept ↔ q ∈ I := by
  rfl

/-- `evalFrom` on `cyclicPFA` advances the state index by the word length modulo `j`. -/
theorem cyclicPFA_evalFrom (j : ℕ) (hj : 0 < j) (I : Finset (Fin j)) (q : Fin j)
    (w : List Unit) :
    (cyclicPFA j hj I).evalFrom q w = ⟨(q.val + w.length) % j, Nat.mod_lt _ hj⟩ := by
  induction w generalizing q with
  | nil =>
    ext
    simp [Nat.mod_eq_of_lt q.isLt]
  | cons a t ih =>
    rw [DFA.evalFrom_cons, ih]
    ext
    simp only [cyclicPFA_step, List.length_cons, Nat.mod_add_mod]
    exact congrArg (· % j) (by omega)

/-- `eval` on `cyclicPFA` reaches `w.length mod j`. -/
theorem cyclicPFA_eval (j : ℕ) (hj : 0 < j) (I : Finset (Fin j)) (w : List Unit) :
    (cyclicPFA j hj I).eval w = ⟨w.length % j, Nat.mod_lt _ hj⟩ := by
  simpa [DFA.eval] using cyclicPFA_evalFrom j hj I ⟨0, hj⟩ w

/-- Acceptance of a word by `cyclicPFA`. -/
theorem mem_cyclicPFA_accepts (j : ℕ) (hj : 0 < j) (I : Finset (Fin j)) (w : List Unit) :
    w ∈ (cyclicPFA j hj I).accepts ↔ (⟨w.length % j, Nat.mod_lt _ hj⟩ : Fin j) ∈ I := by
  rw [DFA.mem_accepts, cyclicPFA_eval, mem_cyclicPFA_accept]

/-- Every `cyclicPFA` is a permutation automaton. -/
theorem cyclicPFA_isPermutation (j : ℕ) (hj : 0 < j) (I : Finset (Fin j)) :
    IsPermutationDFA (cyclicPFA j hj I) := by
  intro a
  refine (Finite.injective_iff_bijective).mp ?_
  intro x y hxy
  have hval : (x.val + 1) % j = (y.val + 1) % j := congrArg Fin.val hxy
  ext
  by_cases hx : x.val + 1 < j <;> by_cases hy : y.val + 1 < j
  · rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hval
    omega
  · have hy' : y.val + 1 = j := by omega
    rw [Nat.mod_eq_of_lt hx, hy', Nat.mod_self] at hval
    omega
  · have hx' : x.val + 1 = j := by omega
    rw [hx', Nat.mod_self, Nat.mod_eq_of_lt hy] at hval
    omega
  · omega

/-- The language accepted by `cyclicPFA` is p-regular. -/
theorem cyclicPFA_accepts_isPRegular (j : ℕ) (hj : 0 < j) (I : Finset (Fin j)) :
    IsPRegular (cyclicPFA j hj I).accepts :=
  ⟨Fin j, inferInstance, cyclicPFA j hj I, cyclicPFA_isPermutation j hj I, rfl⟩

/-- The accepting state count of `cyclicPFA j hj I` is `I.card`. -/
@[simp]
theorem cyclicPFA_acceptCount (j : ℕ) (hj : 0 < j) (I : Finset (Fin j)) :
    acceptCount (cyclicPFA j hj I) = I.card := by
  rw [acceptCount_eq]
  change Nat.card (I : Set (Fin j)) = I.card
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_coe I

/-- The unary PFA `A_w` encoded by a nonempty binary word `w ∈ {false, true}⁺`
(`main.tex:307-317`). -/
public def wordPFA (w : List Bool) (hw : w ≠ []) : DFA Unit (Fin w.length) :=
  cyclicPFA w.length (List.length_pos_of_ne_nil hw)
    (Finset.univ.filter fun i : Fin w.length ↦ w[i] = true)

/-- The state type of the reversal PFA `A_R`: all subsets of `σ` of cardinality `acceptCount A`
(`main.tex:777-784`). -/
public abbrev RevPFAState {α : Type u} {σ : Type v} (A : DFA α σ) : Type v :=
  { R : Finset σ // R.card = acceptCount A }

/-- The reversal permutation automaton `A_R` associated to a finite-state PFA `A`
(`main.tex:779-784`). -/
public noncomputable def revPFA {α : Type u} {σ : Type v} [Finite σ]
    (A : DFA α σ) (hA : IsPermutationDFA A) : DFA α (RevPFAState A) := by
  classical
  have := Fintype.ofFinite σ
  refine
    { step := fun R a ↦
        ⟨R.1.map (Equiv.ofBijective (fun q ↦ A.step q a) (hA a)).symm.toEmbedding, by
          simp [R.2]⟩
      start := ⟨A.accept.toFinset, by
        rw [acceptCount_eq, Nat.card_eq_fintype_card]
        exact Set.toFinset_card A.accept⟩
      accept := { R : RevPFAState A | A.start ∈ R.1 } }

/-- Membership in `(revPFA A hA).step R a` is characterized by forward stepping in `A`. -/
@[simp]
theorem mem_revPFA_step {α : Type u} {σ : Type v} [Finite σ]
    (A : DFA α σ) (hA : IsPermutationDFA A) (R : RevPFAState A) (a : α) (q : σ) :
    q ∈ ((revPFA A hA).step R a).1 ↔ A.step q a ∈ R.1 := by
  classical
  change q ∈ R.1.map (Equiv.ofBijective (fun s ↦ A.step s a) (hA a)).symm.toEmbedding ↔ _
  rw [Finset.mem_map_equiv]
  simp [Equiv.ofBijective]

/-- The start state of `revPFA A hA` contains exactly the accepting states of `A`. -/
@[simp]
theorem mem_revPFA_start {α : Type u} {σ : Type v} [Finite σ]
    (A : DFA α σ) (hA : IsPermutationDFA A) (q : σ) :
    q ∈ (revPFA A hA).start.1 ↔ q ∈ A.accept := by
  unfold revPFA
  simp only [Set.mem_toFinset]

/-- Acceptance in `revPFA A hA`. -/
@[simp]
theorem mem_revPFA_accept {α : Type u} {σ : Type v} [Finite σ]
    (A : DFA α σ) (hA : IsPermutationDFA A) (R : RevPFAState A) :
    R ∈ (revPFA A hA).accept ↔ A.start ∈ R.1 := by
  rfl

/-- Evaluating a word `w` from state `R` in `revPFA A hA`: `q ∈ R ·_{A_R} w ↔ q ·_A w^R ∈ R`. -/
theorem mem_revPFA_evalFrom {α : Type u} {σ : Type v} [Finite σ]
    (A : DFA α σ) (hA : IsPermutationDFA A) (R : RevPFAState A) (w : List α) (q : σ) :
    q ∈ ((revPFA A hA).evalFrom R w).1 ↔ A.evalFrom q w.reverse ∈ R.1 := by
  induction w generalizing R with
  | nil => simp
  | cons a t ih =>
    rw [DFA.evalFrom_cons, ih, mem_revPFA_step, List.reverse_cons, DFA.evalFrom_append_singleton]

/-- `revPFA A hA` accepts the reversed language `A.accepts.reverse` (`main.tex:786-789`). -/
theorem revPFA_accepts {α : Type u} {σ : Type v} [Finite σ]
    (A : DFA α σ) (hA : IsPermutationDFA A) :
    (revPFA A hA).accepts = A.accepts.reverse := by
  ext w
  rw [DFA.mem_accepts, DFA.eval, mem_revPFA_accept, mem_revPFA_evalFrom, mem_revPFA_start,
    Language.mem_reverse, DFA.mem_accepts, DFA.eval]

/-- The quotient automaton `Ã` obtained from `A` by replacing accepting states with
`{ q | ∃ w ∈ L₂, q · w ∈ F_A }` (`main.tex:885-889`). -/
public def quotDFA {α : Type u} {σ : Type v} (A : DFA α σ) (L₂ : Language α) : DFA α σ where
  step := A.step
  start := A.start
  accept := { q : σ | ∃ w ∈ L₂, A.evalFrom q w ∈ A.accept }

/-- `quotDFA` has the same transition function as `A`. -/
@[simp]
theorem quotDFA_step {α : Type u} {σ : Type v} (A : DFA α σ) (L₂ : Language α) (q : σ) (a : α) :
    (quotDFA A L₂).step q a = A.step q a := by
  rfl

/-- `quotDFA` has the same start state as `A`. -/
@[simp]
theorem quotDFA_start {α : Type u} {σ : Type v} (A : DFA α σ) (L₂ : Language α) :
    (quotDFA A L₂).start = A.start := by
  rfl

/-- Acceptance in `quotDFA`. -/
theorem mem_quotDFA_accept {α : Type u} {σ : Type v} (A : DFA α σ) (L₂ : Language α) (q : σ) :
    q ∈ (quotDFA A L₂).accept ↔ ∃ w ∈ L₂, A.evalFrom q w ∈ A.accept := by
  rfl

/-- `evalFrom` in `quotDFA` agrees with `evalFrom` in `A`. -/
@[simp]
theorem quotDFA_evalFrom {α : Type u} {σ : Type v} (A : DFA α σ) (L₂ : Language α)
    (q : σ) (w : List α) : (quotDFA A L₂).evalFrom q w = A.evalFrom q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a t ih => exact ih (A.step q a)

/-- `eval` in `quotDFA` agrees with `eval` in `A`. -/
@[simp]
theorem quotDFA_eval {α : Type u} {σ : Type v} (A : DFA α σ) (L₂ : Language α) (w : List α) :
    (quotDFA A L₂).eval w = A.eval w :=
  quotDFA_evalFrom A L₂ A.start w

/-- `quotDFA A L₂` accepts the right quotient `rightQuotient A.accepts L₂`. -/
theorem quotDFA_accepts {α : Type u} {σ : Type v} (A : DFA α σ) (L₂ : Language α) :
    (quotDFA A L₂).accepts = rightQuotient A.accepts L₂ := by
  ext u
  rw [DFA.mem_accepts, quotDFA_eval, mem_quotDFA_accept, mem_rightQuotient]
  simp only [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append]

/-- If `A` is a PFA then `quotDFA A L₂` is also a PFA (`main.tex:889-890`). -/
theorem IsPermutationDFA.quotDFA {α : Type u} {σ : Type v} {A : DFA α σ}
    (hA : IsPermutationDFA A) (L₂ : Language α) : IsPermutationDFA (quotDFA A L₂) :=
  hA

end Papers.arxiv_2208_14731
