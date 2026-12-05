module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Flaminio, Angelo Gilio, Lluis Godo,
   Giuseppe Sanfilippo, "Compound conditionals as random quantities and Boolean algebras",
   arXiv:2204.14131, https://arxiv.org/abs/2204.14131. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_14131.Prevision

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# Atom Permutations, Chain Weights, and Lexicographic Evaluations

This module introduces finite atom orderings, permutations, chain probability weights, and
lexicographic truth evaluations of compound conditional terms from
Tommaso Flaminio, Angelo Gilio, Lluis Godo, and Giuseppe Sanfilippo,
*"Compound conditionals as random quantities and Boolean algebras"* (`arXiv:2204.14131`):

1. **Atom orderings and permutations (`AtomOrder`, `AtomPerm`, `remEvent`, `permWeight`)**:
   linear orderings `Fin m ≃ {w : Atom A // w ∈ S}`, remainder events `remEvent σ i` (`\alpha_i
   \lor \dots \lor \alpha_m`), and chain weights `permWeight P σ = \prod_i P(\alpha_i \mid
   \alpha_i \lor \dots \lor \alpha_m)` summing to `1` (`sum_permWeight`).
2. **Lexicographic evaluation (`firstModelsBool`, `evalLexOn`, `evalLex`)**: evaluating each basic
   conditional `(a \mid b)` at the first atom in an ordering satisfying `b`, unconditionally
   invariant under passing to a leading atom's `w`-reduct (`evalLexOn_tailOrder_reduct`).

## Main declarations

- `Papers.«arxiv-2204.14131».AtomOrder`, `Papers.«arxiv-2204.14131».AtomPerm`,
  `Papers.«arxiv-2204.14131».firstAtom`, `Papers.«arxiv-2204.14131».eraseAtom`,
  `Papers.«arxiv-2204.14131».tailOrder`, `Papers.«arxiv-2204.14131».consOrder`,
  `Papers.«arxiv-2204.14131».atomOrderSplitEquiv`
- `Papers.«arxiv-2204.14131».remVal`, `Papers.«arxiv-2204.14131».remEvent`,
  `Papers.«arxiv-2204.14131».permWeight`, `Papers.«arxiv-2204.14131».sum_permWeight`
- `Papers.«arxiv-2204.14131».firstModelsBool`, `Papers.«arxiv-2204.14131».evalLexOn`,
  `Papers.«arxiv-2204.14131».evalLex`, `Papers.«arxiv-2204.14131».evalLexOn_tailOrder_reduct`

## Source correspondence

- `main.tex` (`arXiv:2204.14131`):
  - Combinatorial atom-chain infrastructure supporting Sections 4–6 and Appendix A3.
-/

public section

namespace Papers.arxiv_2204_14131

/-! ### First satisfying index in a finite linear order -/

section FirstIndex

private def firstIndex : ∀ {m : ℕ}, (Fin m → Bool) → Option (Fin m)
  | 0, _ => none
  | _ + 1, f => if f 0 = true then some 0 else Option.map Fin.succ (firstIndex (fun j ↦ f j.succ))

private lemma firstIndex_zero (f : Fin 0 → Bool) : firstIndex f = none := by rfl

private lemma firstIndex_succ_true {m : ℕ} {f : Fin (m + 1) → Bool} (h0 : f 0 = true) :
    firstIndex f = some 0 := by
  simp [firstIndex, h0]

private lemma firstIndex_succ_false {m : ℕ} {f : Fin (m + 1) → Bool} (h0 : f 0 = false) :
    firstIndex f = Option.map Fin.succ (firstIndex (fun j ↦ f j.succ)) := by
  simp [firstIndex, h0]

private theorem firstIndex_eq_some_iff :
    ∀ {m : ℕ} {f : Fin m → Bool} {i : Fin m},
      firstIndex f = some i ↔ f i = true ∧ ∀ j < i, f j = false
  | 0, _, i => Fin.elim0 i
  | m + 1, f, i => by
    cases i using Fin.cases with
    | zero =>
      constructor
      · intro h
        by_cases h0 : f 0 = true
        · exact ⟨h0, fun j hj ↦ absurd hj (Fin.not_lt_zero j)⟩
        · have h0f : f 0 = false := Bool.eq_false_iff.mpr h0
          rw [firstIndex_succ_false h0f] at h
          cases hrec : firstIndex (fun j : Fin m ↦ f j.succ) with
          | none => simp [hrec] at h
          | some k =>
            simp only [hrec, Option.map_some, Option.some.injEq] at h
            exact absurd h (Fin.succ_ne_zero k)
      · rintro ⟨h0, _⟩
        exact firstIndex_succ_true h0
    | succ k =>
      constructor
      · intro h
        by_cases h0 : f 0 = true
        · rw [firstIndex_succ_true h0] at h
          simp only [Option.some.injEq] at h
          exact absurd h.symm (Fin.succ_ne_zero k)
        · have h0f : f 0 = false := Bool.eq_false_iff.mpr h0
          rw [firstIndex_succ_false h0f] at h
          cases hrec : firstIndex (fun j : Fin m ↦ f j.succ) with
          | none => simp [hrec] at h
          | some r =>
            simp only [hrec, Option.map_some, Option.some.injEq, Fin.succ_inj] at h
            subst h
            obtain ⟨hr, hmin⟩ := (firstIndex_eq_some_iff (f := fun j ↦ f j.succ)).mp hrec
            refine ⟨hr, fun j hj ↦ ?_⟩
            cases j using Fin.cases with
            | zero => exact h0f
            | succ j' => exact hmin j' (Fin.succ_lt_succ_iff.mp hj)
      · rintro ⟨hk, hmin⟩
        have h0f : f 0 = false := hmin 0 (Fin.succ_pos k)
        rw [firstIndex_succ_false h0f]
        have hrec : firstIndex (fun j : Fin m ↦ f j.succ) = some k :=
          (firstIndex_eq_some_iff (f := fun j ↦ f j.succ)).mpr
            ⟨hk, fun j' hj' ↦ hmin j'.succ (Fin.succ_lt_succ_iff.mpr hj')⟩
        simp [hrec]

private theorem firstIndex_eq_none_iff :
    ∀ {m : ℕ} {f : Fin m → Bool}, firstIndex f = none ↔ ∀ i : Fin m, f i = false
  | 0, _ => ⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ rfl⟩
  | m + 1, f => by
    by_cases h0 : f 0 = true
    · simp only [firstIndex_succ_true h0, reduceCtorEq, false_iff]
      intro h; have := h 0; simp_all
    · have h0f : f 0 = false := Bool.eq_false_iff.mpr h0
      rw [firstIndex_succ_false h0f, Option.map_eq_none_iff, firstIndex_eq_none_iff]
      refine ⟨fun h i ↦ Fin.cases h0f h i, fun h j ↦ h j.succ⟩

private theorem firstIndex_ne_none_of_exists {m : ℕ} {f : Fin m → Bool}
    (h : ∃ i : Fin m, f i = true) : firstIndex f ≠ none := by
  intro hnone
  rw [firstIndex_eq_none_iff] at hnone
  obtain ⟨i, hi⟩ := h
  have := hnone i
  simp_all

end FirstIndex

/-! ### Atom orderings, permutations, remainder events, and chain weights -/

section AtomOrderings

/-- Linear ordering of an `m`-element subset `S` of atoms of `A`. -/
abbrev AtomOrder {A : Type*} [BooleanAlgebra A] (S : Finset (Atom A)) (m : ℕ) :=
  Fin m ≃ {w : Atom A // w ∈ S}

/-- Full linear ordering (permutation) of the atoms of a Boolean algebra `A`. -/
abbrev AtomPerm (A : Type*) [BooleanAlgebra A] := Fin (Nat.card (Atom A)) ≃ Atom A

theorem natCard_atom_pos (A : Type*) [BooleanAlgebra A] [Finite A] [Nontrivial A] :
    0 < Nat.card (Atom A) := by
  have hne : (BooleanAlgebra.atomsBelow (⊤ : A)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have htop : (⊤ : A) = ⊥ := by
      rw [← BooleanAlgebra.sup_atomsBelow (⊤ : A), hempty, Finset.sup_empty]
    exact top_ne_bot htop
  obtain ⟨w, _⟩ := hne
  have : Nonempty (Atom A) := ⟨w⟩
  exact Nat.card_pos

variable {A : Type*} [BooleanAlgebra A]

/-- Leading atom `\pi(0)` of a permutation `\pi : AtomPerm A`. -/
def firstAtom [Finite A] [Nontrivial A] (π : AtomPerm A) : Atom A :=
  π ⟨0, natCard_atom_pos A⟩

/-- Canonical atom removal from a `Finset (Atom A)` fixing one `DecidableEq` instance. -/
noncomputable def eraseAtom (S : Finset (Atom A)) (w : Atom A) : Finset (Atom A) :=
  let _ := Classical.decEq (Atom A)
  S.erase w

private lemma eraseAtom_def (S : Finset (Atom A)) (w : Atom A) :
    eraseAtom S w = (let _ := Classical.decEq (Atom A); S.erase w) := by
  rfl

@[simp]
theorem mem_eraseAtom {S : Finset (Atom A)} {w u : Atom A} :
    u ∈ eraseAtom S w ↔ u ≠ w ∧ u ∈ S := by
  let _ := Classical.decEq (Atom A)
  rw [eraseAtom_def]
  exact Finset.mem_erase

theorem card_eraseAtom_of_mem {S : Finset (Atom A)} {w : Atom A} (hw : w ∈ S) :
    (eraseAtom S w).card = S.card - 1 := by
  let _ := Classical.decEq (Atom A)
  rw [eraseAtom_def]
  exact Finset.card_erase_of_mem hw

theorem eraseAtom_congr {S : Finset (Atom A)} {w₁ w₂ : Atom A} (h : w₁ = w₂) :
    eraseAtom S w₁ = eraseAtom S w₂ := by
  rw [h]

/-- Remove the leading atom `(σ 0).1` from an ordering `σ : AtomOrder S (m + 1)`. -/
noncomputable def tailOrder {m : ℕ} {S : Finset (Atom A)} (σ : AtomOrder S (m + 1)) :
    AtomOrder (eraseAtom S (σ 0).1) m where
  toFun j :=
    ⟨(σ j.succ).1,
      mem_eraseAtom.mpr
        ⟨fun h ↦ Fin.succ_ne_zero j (σ.injective (Subtype.ext h)), (σ j.succ).2⟩⟩
  invFun x :=
    let k := σ.symm ⟨x.1, (mem_eraseAtom.mp x.2).2⟩
    have hk0 : k ≠ 0 := fun h ↦ by
      have hx : (σ k).1 = x.1 := by simp [k]
      rw [h] at hx
      exact (mem_eraseAtom.mp x.2).1 hx.symm
    k.pred hk0
  left_inv j := by simp
  right_inv x := by apply Subtype.ext; simp [Fin.succ_pred]

@[simp]
theorem tailOrder_apply_val {m : ℕ} {S : Finset (Atom A)} (σ : AtomOrder S (m + 1)) (j : Fin m) :
    (tailOrder σ j).1 = (σ j.succ).1 := by
  rfl

/-- Prepend a leading atom `w ∈ S` to an ordering on `eraseAtom S w.1`. -/
noncomputable def consOrder {m : ℕ} {S : Finset (Atom A)} (w : {x : Atom A // x ∈ S})
    (τ : AtomOrder (eraseAtom S w.1) m) : AtomOrder S (m + 1) where
  toFun := Fin.cases w fun j ↦ ⟨(τ j).1, (mem_eraseAtom.mp (τ j).2).2⟩
  invFun x :=
    let _ := Classical.propDecidable (x.1 = w.1)
    if hx : x.1 = w.1 then 0 else (τ.symm ⟨x.1, mem_eraseAtom.mpr ⟨hx, x.2⟩⟩).succ
  left_inv j := by
    cases j using Fin.cases with
    | zero => simp
    | succ j =>
      have hne : (τ j).1 ≠ w.1 := (mem_eraseAtom.mp (τ j).2).1
      simp [hne]
  right_inv x := by
    by_cases hx : x.1 = w.1
    · apply Subtype.ext; simp [hx]
    · apply Subtype.ext; simp [hx]

@[simp]
theorem consOrder_zero_val {m : ℕ} {S : Finset (Atom A)} (w : {x : Atom A // x ∈ S})
    (τ : AtomOrder (eraseAtom S w.1) m) : (consOrder w τ 0).1 = w.1 := by
  rfl

@[simp]
theorem consOrder_succ_val {m : ℕ} {S : Finset (Atom A)} (w : {x : Atom A // x ∈ S})
    (τ : AtomOrder (eraseAtom S w.1) m) (j : Fin m) : (consOrder w τ j.succ).1 = (τ j).1 := by
  rfl

/-- Bijective decomposition of `AtomOrder S (m + 1)` into choosing the first atom `w ∈ S` and an
ordering on `eraseAtom S w.1`. -/
noncomputable def atomOrderSplitEquiv {m : ℕ} (S : Finset (Atom A)) :
    AtomOrder S (m + 1) ≃ Σ w : {x : Atom A // x ∈ S}, AtomOrder (eraseAtom S w.1) m where
  toFun σ := ⟨σ 0, tailOrder σ⟩
  invFun p := consOrder p.1 p.2
  left_inv σ := by
    ext j
    cases j using Fin.cases with
    | zero => simp
    | succ j => simp
  right_inv p := by
    rcases p with ⟨w, τ⟩
    have h0 : consOrder w τ 0 = w := rfl
    refine Sigma.ext h0 (heq_of_eq ?_)
    ext j
    rfl

lemma atomOrderSplitEquiv_apply {m : ℕ} (S : Finset (Atom A)) (σ : AtomOrder S (m + 1)) :
    atomOrderSplitEquiv S σ = ⟨σ 0, tailOrder σ⟩ := by
  rfl

theorem tailOrder_eq_of_head_eq {m : ℕ} {S : Finset (Atom A)}
    {σ₁ σ₂ : AtomOrder S (m + 1)} (h0 : (σ₁ 0).1 = (σ₂ 0).1)
    (htail : ∀ j : Fin m, (tailOrder σ₁ j).1 = (tailOrder σ₂ j).1) : σ₁ = σ₂ := by
  ext j
  cases j using Fin.cases with
  | zero => exact congrArg Subtype.val h0
  | succ j => exact congrArg Subtype.val (htail j)

lemma firstAtom_def [Finite A] [Nontrivial A] (π : AtomPerm A) :
    firstAtom π = π ⟨0, natCard_atom_pos A⟩ := by
  rfl

/-- Convert a full permutation `π : AtomPerm A` to an `AtomOrder` on `atomsBelow ⊤`. -/
noncomputable def AtomPerm.toAtomOrder [Finite A] (π : AtomPerm A) :
    AtomOrder (BooleanAlgebra.atomsBelow (⊤ : A)) (Nat.card (Atom A)) where
  toFun i := ⟨π i, BooleanAlgebra.mem_atomsBelow.mpr le_top⟩
  invFun w := π.symm w.1
  left_inv i := π.symm_apply_apply i
  right_inv w := Subtype.ext (π.apply_symm_apply w.1)

@[simp]
theorem AtomPerm.toAtomOrder_apply_val [Finite A] (π : AtomPerm A)
    (i : Fin (Nat.card (Atom A))) : (π.toAtomOrder i).1 = π i := by
  rfl

/-- Convert an `AtomOrder` on `atomsBelow ⊤` back to an `AtomPerm A`. -/
noncomputable def AtomOrder.toAtomPerm [Finite A]
    (σ : AtomOrder (BooleanAlgebra.atomsBelow (⊤ : A)) (Nat.card (Atom A))) : AtomPerm A where
  toFun i := (σ i).1
  invFun w := σ.symm ⟨w, BooleanAlgebra.mem_atomsBelow.mpr le_top⟩
  left_inv i := σ.symm_apply_apply i
  right_inv w :=
    congrArg Subtype.val (σ.apply_symm_apply ⟨w, BooleanAlgebra.mem_atomsBelow.mpr le_top⟩)

@[simp]
theorem AtomOrder.toAtomPerm_apply [Finite A]
    (σ : AtomOrder (BooleanAlgebra.atomsBelow (⊤ : A)) (Nat.card (Atom A)))
    (i : Fin (Nat.card (Atom A))) : σ.toAtomPerm i = (σ i).1 := by
  rfl

@[simp]
theorem AtomOrder.toAtomPerm_toAtomOrder [Finite A]
    (σ : AtomOrder (BooleanAlgebra.atomsBelow (⊤ : A)) (Nat.card (Atom A))) :
    σ.toAtomPerm.toAtomOrder = σ := by
  ext i; rfl

/-- Equivalence between `AtomPerm A` and `AtomOrder (atomsBelow ⊤) (Nat.card (Atom A))`. -/
noncomputable def atomPermEquivAtomOrder [Finite A] :
    AtomPerm A ≃ AtomOrder (BooleanAlgebra.atomsBelow (⊤ : A)) (Nat.card (Atom A)) where
  toFun := AtomPerm.toAtomOrder
  invFun := AtomOrder.toAtomPerm
  left_inv _ := by ext i; rfl
  right_inv _ := by ext i; rfl

@[simp]
theorem atomPermEquivAtomOrder_apply [Finite A] (π : AtomPerm A) :
    atomPermEquivAtomOrder π = π.toAtomOrder := by
  rfl

/-- The remaining event `\alpha_i \lor \dots \lor \alpha_m` from position `i` onwards in an
ordering `σ : AtomOrder S m`. -/
noncomputable def remVal {m : ℕ} {S : Finset (Atom A)} (σ : AtomOrder S m) (i : Fin m) : A :=
  (Finset.univ.filter (i ≤ ·)).sup (fun j ↦ (σ j).1.1)

lemma remVal_def {m : ℕ} {S : Finset (Atom A)} (σ : AtomOrder S m) (i : Fin m) :
    remVal σ i = (Finset.univ.filter (i ≤ ·)).sup (fun j ↦ (σ j).1.1) := by
  rfl

theorem remVal_ne_bot {m : ℕ} {S : Finset (Atom A)} (σ : AtomOrder S m) (i : Fin m) :
    remVal σ i ≠ ⊥ := by
  have hi : i ∈ Finset.univ.filter (i ≤ ·) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩
  have hle : (σ i).1.1 ≤ remVal σ i := Finset.le_sup (f := fun j ↦ (σ j).1.1) hi
  exact fun hbot ↦ (σ i).1.2.ne_bot (le_bot_iff.mp (hle.trans hbot.le))

/-- The remaining event `\alpha_i \lor \dots \lor \alpha_m` bundled as `NonBot A`. -/
noncomputable def remEvent {m : ℕ} {S : Finset (Atom A)} (σ : AtomOrder S m) (i : Fin m) :
    NonBot A :=
  ⟨remVal σ i, remVal_ne_bot σ i⟩

@[simp]
theorem coe_remEvent {m : ℕ} {S : Finset (Atom A)} (σ : AtomOrder S m) (i : Fin m) :
    (remEvent σ i).1 = remVal σ i := by
  rfl

theorem models_remVal_iff {m : ℕ} {S : Finset (Atom A)} (σ : AtomOrder S m) (i : Fin m)
    (w : Atom A) : Models w (remVal σ i) ↔ ∃ j : Fin m, i ≤ j ∧ w = (σ j).1 := by
  rw [models_iff, remVal_def, BooleanAlgebra.isAtom_le_finset_sup_iff w.2]
  constructor
  · rintro ⟨j, hj, hwj⟩
    refine ⟨j, (Finset.mem_filter.mp hj).2, ?_⟩
    exact Subtype.ext (((σ j).1.2.le_iff_eq w.2.ne_bot).mp hwj)
  · rintro ⟨j, hij, rfl⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩, le_rfl⟩

theorem models_remEvent_iff {m : ℕ} {S : Finset (Atom A)} (σ : AtomOrder S m) (i : Fin m)
    (w : Atom A) : Models w (remEvent σ i).1 ↔ ∃ j : Fin m, i ≤ j ∧ w = (σ j).1 := by
  rw [coe_remEvent, models_remVal_iff]

theorem remVal_zero_eq_sup {k : ℕ} {S : Finset (Atom A)} (σ : AtomOrder S (k + 1)) :
    remVal σ 0 = S.sup Subtype.val := by
  refine le_antisymm ?_ ?_
  · rw [remVal_def]
    refine Finset.sup_le fun j _ ↦ Finset.le_sup (f := Subtype.val) (σ j).2
  · refine Finset.sup_le fun w hw ↦ ?_
    have hm : Models w (remVal σ 0) :=
      (models_remVal_iff σ 0 w).mpr ⟨σ.symm ⟨w, hw⟩, Fin.zero_le _, by simp⟩
    exact models_iff.mp hm

theorem remVal_tailOrder {k : ℕ} {S : Finset (Atom A)} (σ : AtomOrder S (k + 1)) (j : Fin k) :
    remVal (tailOrder σ) j = remVal σ j.succ := by
  refine le_antisymm ?_ ?_
  · rw [remVal_def]
    refine Finset.sup_le fun r hr ↦ ?_
    have hjr : j.succ ≤ r.succ := Fin.succ_le_succ_iff.mpr (Finset.mem_filter.mp hr).2
    exact models_iff.mp ((models_remVal_iff σ j.succ (σ r.succ).1).mpr ⟨r.succ, hjr, rfl⟩)
  · rw [remVal_def]
    refine Finset.sup_le fun r hr ↦ ?_
    have hjr : j.succ ≤ r := (Finset.mem_filter.mp hr).2
    cases r using Fin.cases with
    | zero => exact absurd hjr (Fin.succ_pos j).not_ge
    | succ r' =>
      exact models_iff.mp
        ((models_remVal_iff (tailOrder σ) j (σ r'.succ).1).mpr
          ⟨r', Fin.succ_le_succ_iff.mp hjr, rfl⟩)

theorem remEvent_tailOrder {k : ℕ} {S : Finset (Atom A)} (σ : AtomOrder S (k + 1)) (j : Fin k) :
    remEvent (tailOrder σ) j = remEvent σ j.succ :=
  Subtype.ext (remVal_tailOrder σ j)

theorem remVal_toAtomOrder_zero [Finite A] [Nontrivial A] (π : AtomPerm A) :
    remVal π.toAtomOrder ⟨0, natCard_atom_pos A⟩ = ⊤ := by
  have htop : (BooleanAlgebra.atomsBelow (⊤ : A)).sup Subtype.val = ⊤ :=
    BooleanAlgebra.sup_atomsBelow ⊤
  refine le_antisymm le_top ?_
  conv_lhs => rw [← htop]
  refine Finset.sup_le fun w _ ↦ models_iff.mp
    ((models_remVal_iff π.toAtomOrder ⟨0, natCard_atom_pos A⟩ w).mpr
      ⟨π.symm w, Fin.le_iff_val_le_val.mpr (Nat.zero_le _), by simp⟩)

theorem remVal_toAtomOrder_one [Finite A] (hgt : 1 < Nat.card (Atom A)) (π : AtomPerm A) :
    remVal π.toAtomOrder ⟨1, hgt⟩ = (π ⟨0, Nat.zero_lt_of_lt hgt⟩).1ᶜ := by
  have h1 : remVal π.toAtomOrder ⟨1, hgt⟩ ≤ (π ⟨0, Nat.zero_lt_of_lt hgt⟩).1ᶜ := by
    rw [remVal_def]
    refine Finset.sup_le fun j hj ↦ ?_
    have hj1 : (1 : ℕ) ≤ j.1 := (Finset.mem_filter.mp hj).2
    have hne : π j ≠ π ⟨0, Nat.zero_lt_of_lt hgt⟩ := fun heq ↦ by
      have : j.1 = 0 := congrArg Fin.val (π.injective heq)
      omega
    exact (BooleanAlgebra.isAtom_iff_le_or_le_compl.mp (π j).2).2 _ |>.resolve_left
      (fun hle ↦ hne (Subtype.ext (((π ⟨0, _⟩).2.le_iff_eq (π j).2.ne_bot).mp hle)))
  have h2 : (π ⟨0, Nat.zero_lt_of_lt hgt⟩).1ᶜ ≤ remVal π.toAtomOrder ⟨1, hgt⟩ := by
    rw [← BooleanAlgebra.sup_atomsBelow (π ⟨0, Nat.zero_lt_of_lt hgt⟩).1ᶜ]
    refine Finset.sup_le fun w hw ↦ ?_
    rw [BooleanAlgebra.mem_atomsBelow] at hw
    have hne : w ≠ π ⟨0, Nat.zero_lt_of_lt hgt⟩ := fun heq ↦ by
      rw [heq] at hw
      have hw0 := (π ⟨0, Nat.zero_lt_of_lt hgt⟩).2
      exact hw0.ne_bot (le_bot_iff.mp (le_inf le_rfl hw |>.trans inf_compl_eq_bot.le))
    have h0ne : π.symm w ≠ ⟨0, Nat.zero_lt_of_lt hgt⟩ := fun heq ↦ hne (by
      have := congrArg π heq
      simpa using this)
    have h1le : (⟨1, hgt⟩ : Fin (Nat.card (Atom A))) ≤ π.symm w := by
      change 1 ≤ (π.symm w).1
      have hne0 : (π.symm w).1 ≠ 0 := fun h0 ↦ h0ne (Fin.ext h0)
      omega
    exact models_iff.mp ((models_remVal_iff π.toAtomOrder ⟨1, hgt⟩ w).mpr
      ⟨π.symm w, h1le, by simp⟩)
  exact le_antisymm h1 h2

/-- The chain probability weight `\prod_{i} P(\alpha_i \mid \alpha_i \lor \dots \lor \alpha_m)`
of an ordering `σ : AtomOrder S m`. -/
noncomputable def permWeight (P : CondProb A) {m : ℕ} {S : Finset (Atom A)}
    (σ : AtomOrder S m) : ℝ :=
  ∏ i : Fin m, P.eval (σ i).1.1 (remEvent σ i)

lemma permWeight_def (P : CondProb A) {m : ℕ} {S : Finset (Atom A)} (σ : AtomOrder S m) :
    permWeight P σ = ∏ i : Fin m, P.eval (σ i).1.1 (remEvent σ i) := by
  rfl

theorem permWeight_nonneg (P : CondProb A) {m : ℕ} {S : Finset (Atom A)} (σ : AtomOrder S m) :
    0 ≤ permWeight P σ :=
  Finset.prod_nonneg fun _ _ ↦ P.eval_nonneg _ _

theorem permWeight_zero (P : CondProb A) {S : Finset (Atom A)} (σ : AtomOrder S 0) :
    permWeight P σ = 1 := by
  rw [permWeight_def]; simp

theorem permWeight_succ (P : CondProb A) {k : ℕ} {S : Finset (Atom A)}
    (σ : AtomOrder S (k + 1)) :
    permWeight P σ = P.eval (σ 0).1.1 (remEvent σ 0) * permWeight P (tailOrder σ) := by
  rw [permWeight_def, Fin.prod_univ_succ, permWeight_def]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [tailOrder_apply_val, remEvent_tailOrder]

theorem permWeight_one (P : CondProb A) {S : Finset (Atom A)} (hS : S.card = 1)
    (σ : AtomOrder S 1) : permWeight P σ = 1 := by
  rw [permWeight_succ, permWeight_zero, mul_one]
  obtain ⟨w, hwS⟩ := Finset.card_eq_one.mp hS
  have hm : (σ 0).1 = w := by
    have hmem : (σ 0).1 ∈ ({w} : Finset (Atom A)) := hwS ▸ (σ 0).2
    rwa [Finset.mem_singleton] at hmem
  have hsup : S.sup Subtype.val = w.1 := by rw [hwS, Finset.sup_singleton]
  have hsub : remEvent σ 0 = ⟨(σ 0).1.1, (σ 0).1.2.ne_bot⟩ := by
    apply Subtype.ext
    rw [coe_remEvent, remVal_zero_eq_sup, hsup, hm]
  rw [hsub]
  exact P.eval_self ⟨(σ 0).1.1, (σ 0).1.2.ne_bot⟩

/-- For any `S` of cardinality `m`, the chain weights `\mathrm{permWeight}\;P\;\sigma` sum to `1`
over all `σ : AtomOrder S m`. -/
theorem sum_permWeight [Finite A] (P : CondProb A) :
    ∀ {m : ℕ} {S : Finset (Atom A)}, S.card = m →
      let _ : Fintype (AtomOrder S m) := Fintype.ofFinite (AtomOrder S m)
      ∑ σ : AtomOrder S m, permWeight P σ = 1 := by
  intro m
  induction m with
  | zero =>
    intro S hS
    dsimp only
    let _ : Fintype (AtomOrder S 0) := Fintype.ofFinite (AtomOrder S 0)
    have h0 : S = ∅ := Finset.card_eq_zero.mp hS
    subst h0
    let σ₀ : AtomOrder (∅ : Finset (Atom A)) 0 :=
      { toFun := fun i ↦ Fin.elim0 i
        invFun := fun x ↦ absurd x.2 (Finset.notMem_empty x.1)
        left_inv := fun i ↦ Fin.elim0 i
        right_inv := fun x ↦ absurd x.2 (Finset.notMem_empty x.1) }
    have huniq : ∀ σ : AtomOrder (∅ : Finset (Atom A)) 0, σ = σ₀ := by
      intro σ; ext i; exact Fin.elim0 i
    rw [Finset.sum_eq_single σ₀ (fun σ _ hne ↦ absurd (huniq σ) hne)
      (fun hnot ↦ absurd (Finset.mem_univ σ₀) hnot), permWeight_zero]
  | succ m ih =>
    intro S hS
    dsimp only
    classical
    let _ : Fintype (AtomOrder S (m + 1)) := Fintype.ofFinite (AtomOrder S (m + 1))
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hevS : S.sup Subtype.val ≠ ⊥ := by
      obtain ⟨w, hw⟩ := hne
      exact fun hbot ↦
        w.2.ne_bot (le_bot_iff.mp ((Finset.le_sup (f := Subtype.val) hw).trans hbot.le))
    let evS : NonBot A := ⟨S.sup Subtype.val, hevS⟩
    let _ : ∀ w : {x : Atom A // x ∈ S}, Fintype (AtomOrder (eraseAtom S w.1) m) :=
      fun w ↦ Fintype.ofFinite (AtomOrder (eraseAtom S w.1) m)
    have hsplit := Fintype.sum_equiv (atomOrderSplitEquiv (m := m) S)
      (fun σ ↦ permWeight P σ)
      (fun p ↦ P.eval p.1.1.1 evS * permWeight P p.2)
      (fun σ ↦ by
        rw [permWeight_succ]
        have h0 : remEvent σ 0 = evS := Subtype.ext (remVal_zero_eq_sup σ)
        rw [h0]
        rfl)
    rw [hsplit]
    rw [Fintype.sum_sigma]
    have hinner : ∀ w : {x : Atom A // x ∈ S},
        ∑ τ : AtomOrder (eraseAtom S w.1) m, P.eval w.1.1 evS * permWeight P τ =
          P.eval w.1.1 evS := fun w ↦ by
      rw [← Finset.mul_sum]
      have hcard : (eraseAtom S w.1).card = m := by
        rw [card_eraseAtom_of_mem w.2, hS]; omega
      have hcongr : ∑ τ : AtomOrder (eraseAtom S w.1) m, permWeight P τ = 1 := by
        convert ih hcard
      rw [hcongr, mul_one]
    simp_rw [hinner]
    have hsum_atoms : ∑ w : {x : Atom A // x ∈ S}, P.eval w.1.1 evS =
        ∑ w ∈ S, P.eval w.1 evS :=
      (Finset.sum_subtype (p := fun w ↦ w ∈ S) S (fun _ ↦ Iff.rfl) (fun w ↦ P.eval w.1 evS)).symm
    rw [hsum_atoms]
    have heval : P.eval evS.1 evS = 1 := P.eval_self evS
    rw [P.eval_eq_sum_atoms evS.1 evS] at heval
    let _ : Fintype (Atom A) := Fintype.ofFinite (Atom A)
    have hsub : ∑ u : Atom A, (if Models u evS.1 then P.eval u.1 evS else 0) =
        ∑ w ∈ S, P.eval w.1 evS := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, models_iff]
      change u.1 ≤ S.sup Subtype.val ↔ u ∈ S
      rw [← BooleanAlgebra.mem_atomsBelow, BooleanAlgebra.atomsBelow_sup_coe]
    rw [← hsub, ← heval]

end AtomOrderings

/-! ### Lexicographic evaluation and invariance under reducts -/

section LexEval

variable {A : Type*} [BooleanAlgebra A]

/-- Evaluate a basic conditional `(a \mid b)` along an atom ordering `σ : AtomOrder S m` by
checking whether `a` holds at the first atom in `σ` satisfying `b` (or `false` if none). -/
noncomputable def firstModelsBool {m : ℕ} {S : Finset (Atom A)} (σ : AtomOrder S m)
    (c : BasicCond A) : Bool :=
  let _ := Classical.propDecidable
  match firstIndex (fun i ↦ decide (Models (σ i).1 c.2.1)) with
  | some i => decide (Models (σ i).1 c.1)
  | none => false

private lemma firstModelsBool_def {m : ℕ} {S : Finset (Atom A)} (σ : AtomOrder S m)
    (c : BasicCond A) :
    let _ := Classical.propDecidable
    firstModelsBool σ c =
      match firstIndex (fun i ↦ decide (Models (σ i).1 c.2.1)) with
      | some i => decide (Models (σ i).1 c.1)
      | none => false := by
  rfl

theorem firstModelsBool_zero {S : Finset (Atom A)} (σ : AtomOrder S 0) (c : BasicCond A) :
    firstModelsBool σ c = false := by
  rw [firstModelsBool_def, firstIndex_zero]

theorem firstModelsBool_of_head_models {k : ℕ} {S : Finset (Atom A)} (σ : AtomOrder S (k + 1))
    {c : BasicCond A} (hb : Models (σ 0).1 c.2.1) :
    let _ := Classical.propDecidable
    firstModelsBool σ c = decide (Models (σ 0).1 c.1) := by
  let _ := Classical.propDecidable
  rw [firstModelsBool_def]
  have h0 : (fun i : Fin (k + 1) ↦ decide (Models (σ i).1 c.2.1)) 0 = true :=
    decide_eq_true hb
  rw [firstIndex_succ_true h0]

theorem firstModelsBool_of_head_not_models {k : ℕ} {S : Finset (Atom A)}
    (σ : AtomOrder S (k + 1)) {c : BasicCond A} (hb : ¬ Models (σ 0).1 c.2.1) :
    firstModelsBool σ c = firstModelsBool (tailOrder σ) c := by
  let _ := Classical.propDecidable
  rw [firstModelsBool_def, firstModelsBool_def]
  have h0 : (fun i : Fin (k + 1) ↦ decide (Models (σ i).1 c.2.1)) 0 = false :=
    decide_eq_false hb
  rw [firstIndex_succ_false h0]
  have hfun : (fun j : Fin k ↦ decide (Models ((tailOrder σ) j).1 c.2.1)) =
      fun j : Fin k ↦ decide (Models (σ j.succ).1 c.2.1) := by
    ext j; rw [tailOrder_apply_val]
  rw [hfun]
  cases firstIndex (fun j : Fin k ↦ decide (Models (σ j.succ).1 c.2.1)) with
  | none => rfl
  | some j => simp [tailOrder_apply_val]

theorem firstModelsBool_congr_order {m : ℕ} {S₁ S₂ : Finset (Atom A)}
    (σ₁ : AtomOrder S₁ m) (σ₂ : AtomOrder S₂ m) (hσ : ∀ i, (σ₁ i).1 = (σ₂ i).1)
    (c : BasicCond A) : firstModelsBool σ₁ c = firstModelsBool σ₂ c := by
  let _ := Classical.propDecidable
  rw [firstModelsBool_def, firstModelsBool_def]
  have hfn : (fun i : Fin m ↦ decide (Models (σ₁ i).1 c.2.1)) =
      fun i : Fin m ↦ decide (Models (σ₂ i).1 c.2.1) := by
    funext i; rw [hσ i]
  rw [hfn]
  cases firstIndex (fun i : Fin m ↦ decide (Models (σ₂ i).1 c.2.1)) with
  | none => rfl
  | some i => simp only [hσ i]

/-- Lexicographic truth value of `t : CondTerm A` along an atom ordering `σ : AtomOrder S m`. -/
noncomputable def evalLexOn {m : ℕ} {S : Finset (Atom A)} (σ : AtomOrder S m)
    (t : CondTerm A) : Bool :=
  t.eval (firstModelsBool σ)

lemma evalLexOn_def {m : ℕ} {S : Finset (Atom A)} (σ : AtomOrder S m) (t : CondTerm A) :
    evalLexOn σ t = t.eval (firstModelsBool σ) := by
  rfl

@[simp] theorem evalLexOn_bot {m : ℕ} {S : Finset (Atom A)} (σ : AtomOrder S m) :
    evalLexOn σ (.bot : CondTerm A) = false := by
  rw [evalLexOn_def, FreeBooleanAlgebra.Term.eval_bot]

@[simp] theorem evalLexOn_top {m : ℕ} {S : Finset (Atom A)} (σ : AtomOrder S m) :
    evalLexOn σ (.top : CondTerm A) = true := by
  rw [evalLexOn_def, FreeBooleanAlgebra.Term.eval_top]

@[simp] theorem evalLexOn_var {m : ℕ} {S : Finset (Atom A)} (σ : AtomOrder S m)
    (c : BasicCond A) : evalLexOn σ (.var c) = firstModelsBool σ c := by
  rw [evalLexOn_def, FreeBooleanAlgebra.Term.eval_var]

@[simp] theorem evalLexOn_compl {m : ℕ} {S : Finset (Atom A)} (σ : AtomOrder S m)
    (t : CondTerm A) : evalLexOn σ (.compl t) = !(evalLexOn σ t) := by
  rw [evalLexOn_def, FreeBooleanAlgebra.Term.eval_compl, evalLexOn_def]

@[simp] theorem evalLexOn_inf {m : ℕ} {S : Finset (Atom A)} (σ : AtomOrder S m)
    (t₁ t₂ : CondTerm A) : evalLexOn σ (.inf t₁ t₂) = (evalLexOn σ t₁ && evalLexOn σ t₂) := by
  rw [evalLexOn_def, FreeBooleanAlgebra.Term.eval_inf, evalLexOn_def, evalLexOn_def]

@[simp] theorem evalLexOn_sup {m : ℕ} {S : Finset (Atom A)} (σ : AtomOrder S m)
    (t₁ t₂ : CondTerm A) : evalLexOn σ (.sup t₁ t₂) = (evalLexOn σ t₁ || evalLexOn σ t₂) := by
  rw [evalLexOn_def, FreeBooleanAlgebra.Term.eval_sup, evalLexOn_def, evalLexOn_def]

theorem evalLexOn_normCompl {m : ℕ} {S : Finset (Atom A)} (σ : AtomOrder S m)
    (t : CondTerm A) : evalLexOn σ (normCompl t) = !(evalLexOn σ t) := by
  rw [evalLexOn_def, eval_normCompl, evalLexOn_def]

theorem evalLexOn_normInf {m : ℕ} {S : Finset (Atom A)} (σ : AtomOrder S m)
    (t₁ t₂ : CondTerm A) :
    evalLexOn σ (normInf t₁ t₂) = (evalLexOn σ t₁ && evalLexOn σ t₂) := by
  rw [evalLexOn_def, eval_normInf, evalLexOn_def, evalLexOn_def]

theorem evalLexOn_normSup {m : ℕ} {S : Finset (Atom A)} (σ : AtomOrder S m)
    (t₁ t₂ : CondTerm A) :
    evalLexOn σ (normSup t₁ t₂) = (evalLexOn σ t₁ || evalLexOn σ t₂) := by
  rw [evalLexOn_def, eval_normSup, evalLexOn_def, evalLexOn_def]

@[simp] theorem evalLexOn_normTerm {m : ℕ} {S : Finset (Atom A)} (σ : AtomOrder S m)
    (t : CondTerm A) : evalLexOn σ (normTerm t) = evalLexOn σ t := by
  rw [evalLexOn_def, eval_normTerm, evalLexOn_def]

theorem evalLexOn_congr_order {m : ℕ} {S₁ S₂ : Finset (Atom A)}
    (σ₁ : AtomOrder S₁ m) (σ₂ : AtomOrder S₂ m) (hσ : ∀ i, (σ₁ i).1 = (σ₂ i).1)
    (t : CondTerm A) : evalLexOn σ₁ t = evalLexOn σ₂ t := by
  have hfm : firstModelsBool σ₁ = firstModelsBool σ₂ := by
    ext c; exact firstModelsBool_congr_order σ₁ σ₂ hσ c
  rw [evalLexOn_def, evalLexOn_def, hfm]

/-- Unconditional invariance of lexicographic evaluation when replacing `t` by its head reduct
`reduct (σ 0).1 t` and passing to `tailOrder σ`. -/
theorem evalLexOn_tailOrder_reduct {k : ℕ} {S : Finset (Atom A)} (σ : AtomOrder S (k + 1))
    (t : CondTerm A) : evalLexOn (tailOrder σ) (reduct (σ 0).1 t) = evalLexOn σ t := by
  classical
  induction t with
  | var c =>
    by_cases hcb : Models (σ 0).1 c.2.1
    · by_cases hca : Models (σ 0).1 c.1
      · rw [reduct_var_pos_pos hcb hca, evalLexOn_top, evalLexOn_var,
          firstModelsBool_of_head_models σ hcb]
        exact (decide_eq_true hca).symm
      · rw [reduct_var_pos_neg hcb hca, evalLexOn_bot, evalLexOn_var,
          firstModelsBool_of_head_models σ hcb]
        exact (decide_eq_false hca).symm
    · rw [reduct_var_neg hcb, evalLexOn_var, evalLexOn_var,
        firstModelsBool_of_head_not_models σ hcb]
  | bot => simp
  | top => simp
  | compl _ ih => rw [reduct_compl, evalLexOn_normCompl, ih, evalLexOn_compl]
  | inf _ _ ih₁ ih₂ => rw [reduct_inf, evalLexOn_normInf, ih₁, ih₂, evalLexOn_inf]
  | sup _ _ ih₁ ih₂ => rw [reduct_sup, evalLexOn_normSup, ih₁, ih₂, evalLexOn_sup]

/-- Lexicographic truth value of `t : CondTerm A` along a full permutation `π : AtomPerm A`. -/
noncomputable def evalLex [Finite A] (π : AtomPerm A) (t : CondTerm A) : Bool :=
  evalLexOn π.toAtomOrder t

lemma evalLex_def [Finite A] (π : AtomPerm A) (t : CondTerm A) :
    evalLex π t = evalLexOn π.toAtomOrder t := by
  rfl

@[simp] theorem evalLex_bot [Finite A] (π : AtomPerm A) :
    evalLex π (.bot : CondTerm A) = false := evalLexOn_bot _

@[simp] theorem evalLex_top [Finite A] (π : AtomPerm A) :
    evalLex π (.top : CondTerm A) = true := evalLexOn_top _

@[simp] theorem evalLex_compl [Finite A] (π : AtomPerm A) (t : CondTerm A) :
    evalLex π (.compl t) = !(evalLex π t) := evalLexOn_compl _ t

@[simp] theorem evalLex_inf [Finite A] (π : AtomPerm A) (t₁ t₂ : CondTerm A) :
    evalLex π (.inf t₁ t₂) = (evalLex π t₁ && evalLex π t₂) := evalLexOn_inf _ t₁ t₂

@[simp] theorem evalLex_sup [Finite A] (π : AtomPerm A) (t₁ t₂ : CondTerm A) :
    evalLex π (.sup t₁ t₂) = (evalLex π t₁ || evalLex π t₂) := evalLexOn_sup _ t₁ t₂

@[simp] theorem evalLex_normTerm [Finite A] (π : AtomPerm A) (t : CondTerm A) :
    evalLex π (normTerm t) = evalLex π t := evalLexOn_normTerm _ t

theorem evalLexOn_cast {m₁ m₂ : ℕ} (h : m₁ = m₂) {S : Finset (Atom A)}
    (σ : AtomOrder S m₂) (t : CondTerm A) :
    evalLexOn ((Fin.castOrderIso h).toEquiv.trans σ) t = evalLexOn σ t := by
  subst h
  exact evalLexOn_congr_order ((Fin.castOrderIso rfl).toEquiv.trans σ) σ (fun _ ↦ rfl) t

private lemma exists_models_of_nonBot [Finite A] (π : AtomPerm A) (b : NonBot A) :
    ∃ i : Fin (Nat.card (Atom A)), Models (π i) b.1 := by
  by_contra hnone
  push Not at hnone
  have hempty : BooleanAlgebra.atomsBelow b.1 = ∅ := by
    ext w
    simp only [BooleanAlgebra.mem_atomsBelow, Finset.notMem_empty, iff_false]
    exact fun hw ↦ hnone (π.symm w) (by simpa [models_iff] using hw)
  have hbot : b.1 = ⊥ := by
    rw [← BooleanAlgebra.sup_atomsBelow b.1, hempty, Finset.sup_empty]
  exact b.2 hbot

/-- Index of the first atom in `π : AtomPerm A` satisfying a non-bottom event `b : NonBot A`. -/
noncomputable def lexMinIdx [Finite A] (π : AtomPerm A) (b : NonBot A) :
    Fin (Nat.card (Atom A)) :=
  let _ := Classical.propDecidable
  have hne : firstIndex (fun i ↦ decide (Models (π i) b.1)) ≠ none := by
    apply firstIndex_ne_none_of_exists
    obtain ⟨i, hi⟩ := exists_models_of_nonBot π b
    exact ⟨i, decide_eq_true hi⟩
  (firstIndex (fun i ↦ decide (Models (π i) b.1))).get (Option.isSome_iff_ne_none.mpr hne)

theorem models_lexMinIdx [Finite A] (π : AtomPerm A) (b : NonBot A) :
    Models (π (lexMinIdx π b)) b.1 ∧
      ∀ j < lexMinIdx π b, ¬ Models (π j) b.1 := by
  classical
  have hsome : firstIndex (fun i ↦ decide (Models (π i) b.1)) = some (lexMinIdx π b) := by
    simp [lexMinIdx]
  obtain ⟨h1, h2⟩ := (firstIndex_eq_some_iff).mp hsome
  refine ⟨of_decide_eq_true h1, fun j hj ↦ ?_⟩
  exact of_decide_eq_false (h2 j hj)

theorem lexMinIdx_eq_iff [Finite A] (π : AtomPerm A) (b : NonBot A)
    (i : Fin (Nat.card (Atom A))) :
    lexMinIdx π b = i ↔ Models (π i) b.1 ∧ ∀ j < i, ¬ Models (π j) b.1 := by
  classical
  constructor
  · rintro rfl; exact models_lexMinIdx π b
  · rintro ⟨hi, hlt⟩
    have hsome : firstIndex (fun j ↦ decide (Models (π j) b.1)) = some i :=
      (firstIndex_eq_some_iff).mpr ⟨decide_eq_true hi, fun j hj ↦ decide_eq_false (hlt j hj)⟩
    have hget : firstIndex (fun j ↦ decide (Models (π j) b.1)) = some (lexMinIdx π b) := by
      simp [lexMinIdx]
    exact Option.some.inj (hget.symm.trans hsome)

end LexEval

end Papers.arxiv_2204_14131
