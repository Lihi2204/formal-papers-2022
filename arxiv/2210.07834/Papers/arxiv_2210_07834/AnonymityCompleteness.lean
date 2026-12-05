module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jouko Väänänen, "An atom's worth of
   anonymity", arXiv:2210.07834 (v1), https://arxiv.org/abs/2210.07834. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_07834.Atoms
import Mathlib.Tactic.FinCases

/-!
# Soundness and Completeness of the Anonymity Atom Calculus

Formalization under standard Lean axioms of Section 2 (the axiomatic system for anonymity
atoms and its soundness and completeness theorem) of Jouko Väänänen, *"An atom's worth of
anonymity"* (`arXiv:2210.07834v1`):

1. **Literal Sequence Calculus and Incompleteness Counterexamples**: literal formalization
   `LiteralAnonDerives` of axioms `A1`–`A4` over finite variable sequences `List V`, soundness
   `literalAnonDerives_sound`, and three semantic entailments (`semantic_perm_entails`,
   `semantic_contract_left_entails`, `semantic_contract_right_entails`) that are unprovable in
   `LiteralAnonDerives` (`not_literalAnonDerives_perm`, `not_literalAnonDerives_contract_left`,
   `not_literalAnonDerives_contract_right`).
2. **Repaired Sequence Calculus and Completeness**: the sequence calculus `AnonDerives`
   augmenting `A1`–`A4` with arbitrary list permutations (`List.Perm`) and duplication/contraction,
   derived rules `anon_a1_left`, `anon_a1_right`, `anon_a2`, `anon_a3`, `anon_a4`, embedding
   `anonDerives_of_literalAnonDerives`, soundness `anonDerives_sound`, structural monotonicity
   `anonDerives_of_subset`, and completeness `anonDerives_complete` /
   `anonDerives_iff_semantic` via a three-element countermodel over arbitrary variable types
   and universes.
3. **Literal Finite-Set Calculus and Completeness**: literal formalization `SetAnonDerives` of
   axioms `A1`–`A4` over finite variable sets `Finset V` (where sequence concatenation is union),
   soundness `setAnonDerives_sound`, structural monotonicity `setAnonDerives_of_subset`, and
   completeness `setAnonDerives_complete` / `setAnonDerives_iff_semantic`.

## Main declarations

- `LiteralAnonDerives`, `literalAnonDerives_sound`, `not_literalAnonDerives_perm`,
  `semantic_perm_entails`, `not_literalAnonDerives_contract_left`,
  `semantic_contract_left_entails`, `not_literalAnonDerives_contract_right`,
  `semantic_contract_right_entails`.
- `AnonDerives`, `anon_a1_left`, `anon_a1_right`, `anon_a2`, `anon_a3`, `anon_a4`,
  `anonDerives_of_literalAnonDerives`, `anonDerives_sound`, `anonDerives_of_subset`,
  `anonDerives_complete`, `anonDerives_iff_semantic`.
- `SetAnonDerives`, `setAnonDerives_sound`, `setAnonDerives_of_subset`,
  `setAnonDerives_complete`, `setAnonDerives_iff_semantic`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.07834v1`), Section 2:
- Definition 2: `LiteralAnonDerives` (literal sequence formulation), `AnonDerives`
  (repaired sequence formulation), and `SetAnonDerives` (literal finite-set formulation).
- Theorem 3: `anonDerives_sound`, `anonDerives_complete`,
  `anonDerives_iff_semantic`, `setAnonDerives_sound`, `setAnonDerives_complete`, and
  `setAnonDerives_iff_semantic`.
-/

@[expose] public section

universe u v

namespace Papers.arxiv_2210_07834

open FirstOrder (evalTuple)

/-! ### Literal Sequence Calculus and Incompleteness Counterexamples -/

section LiteralSequenceCalculus

variable {V : Type u}

/-- Literal sequence-based anonymity calculus (`A1`–`A4`) over `List V`. -/
inductive LiteralAnonDerives {V : Type u} (S : Set (AnonAtom V)) : AnonAtom V → Prop where
  | hyp {a : AnonAtom V} : a ∈ S → LiteralAnonDerives S a
  | perm_left {x y z u : List V} :
      LiteralAnonDerives S (x ++ y, z ++ u) → LiteralAnonDerives S (y ++ x, z ++ u)
  | perm_right {x y z u : List V} :
      LiteralAnonDerives S (x ++ y, z ++ u) → LiteralAnonDerives S (x ++ y, u ++ z)
  | mono {x y z u : List V} :
      LiteralAnonDerives S (x ++ y, z) → LiteralAnonDerives S (x, z ++ u)
  | cancel {x y z : List V} :
      LiteralAnonDerives S (x ++ y, z ++ y) → LiteralAnonDerives S (x ++ y, z)
  | ex_falso {x w v : List V} :
      LiteralAnonDerives S (x, []) → LiteralAnonDerives S (w, v)

private lemma cycle3_append_comm {α : Type*} {x y : List α} {a b c : α}
    (h : x ++ y = [a, b, c] ∨ x ++ y = [b, c, a] ∨ x ++ y = [c, a, b]) :
    y ++ x = [a, b, c] ∨ y ++ x = [b, c, a] ∨ y ++ x = [c, a, b] := by
  match x with
  | [] => simpa using h
  | [x₁] =>
    rcases h with h | h | h <;> injection h with _ h' <;> subst x₁ h' <;> simp
  | [x₁, x₂] =>
    rcases h with h | h | h <;>
      injection h with _ h' <;> injection h' with _ h'' <;> subst x₁ x₂ h'' <;> simp
  | [x₁, x₂, x₃] =>
    rcases h with h | h | h <;>
      injection h with _ h₁ <;> injection h₁ with _ h₂ <;> injection h₂ with _ h₃ <;>
      subst x₁ x₂ x₃ h₃ <;> simp
  | _ :: _ :: _ :: _ :: _ =>
    rcases h with h | h | h <;> simp at h

private def permInvariant (p : AnonAtom (Fin 4)) : Prop :=
  (3 : Fin 4) ∈ p.2 ∧ (∀ w ∈ p.1, w ≠ 3) ∧
    (p.1.length < 3 ∨ p.1 = [0, 1, 2] ∨ p.1 = [1, 2, 0] ∨ p.1 = [2, 0, 1])

private lemma literalAnonDerives_permInvariant {a : AnonAtom (Fin 4)}
    (hd : LiteralAnonDerives ({([0, 1, 2], [3])} : Set (AnonAtom (Fin 4))) a) :
    permInvariant a := by
  induction hd with
  | hyp h =>
    rw [Set.mem_singleton_iff] at h
    subst h
    refine ⟨by simp, ?_, Or.inr (Or.inl rfl)⟩
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> decide
  | perm_left _ ih =>
    dsimp only [permInvariant] at ih ⊢
    rcases ih with ⟨h3, hw, hcyc⟩
    refine ⟨h3, fun w hmem ↦ hw w (List.mem_append.mpr (List.mem_append.mp hmem).symm), ?_⟩
    rcases hcyc with hlen | hcyc
    · exact Or.inl (by simpa [List.length_append, Nat.add_comm] using hlen)
    · exact Or.inr (cycle3_append_comm hcyc)
  | perm_right _ ih =>
    dsimp only [permInvariant] at ih ⊢
    rcases ih with ⟨h3, hw, hcyc⟩
    exact ⟨List.mem_append.mpr (List.mem_append.mp h3).symm, hw, hcyc⟩
  | @mono x y z u _ ih =>
    dsimp only [permInvariant] at ih ⊢
    rcases ih with ⟨h3, hw, hcyc⟩
    refine ⟨List.mem_append_left u h3, fun w hmem ↦ hw w (List.mem_append_left y hmem), ?_⟩
    cases y with
    | nil => simpa using hcyc
    | cons b ys =>
      left
      have hle : (x ++ b :: ys).length ≤ 3 := by
        rcases hcyc with hlen | h1 | h2 | h3'
        · omega
        · rw [h1]; decide
        · rw [h2]; decide
        · rw [h3']; decide
      simp only [List.length_append, List.length_cons] at hle
      omega
  | @cancel x y z _ ih =>
    dsimp only [permInvariant] at ih ⊢
    rcases ih with ⟨h3, hw, hcyc⟩
    refine ⟨?_, hw, hcyc⟩
    rcases List.mem_append.mp h3 with hz | hy
    · exact hz
    · exact False.elim (hw 3 (List.mem_append_right x hy) rfl)
  | ex_falso _ ih =>
    exact False.elim (List.not_mem_nil ih.1)

/-- In `LiteralAnonDerives`, `([0, 1, 2], [3])` does not derive `([1, 0, 2], [3])` because `A1`
only generates cyclic permutations of length-3 tuples. -/
theorem not_literalAnonDerives_perm :
    ¬ LiteralAnonDerives ({([0, 1, 2], [3])} : Set (AnonAtom (Fin 4))) ([1, 0, 2], [3]) := by
  intro hd
  rcases literalAnonDerives_permInvariant hd with ⟨_, _, hlen | h1 | h2 | h3⟩
  · simp at hlen
  · simp at h1
  · simp at h2
  · simp at h3

/-- Semantically, `([0, 1, 2], [3])` entails `[1, 0, 2] ϒ [3]` on every team. -/
theorem semantic_perm_entails {M : Type v} (X : FirstOrder.Team (Fin 4) M)
    (h : ∀ b ∈ ({([0, 1, 2], [3])} : Set (AnonAtom (Fin 4))), Team.ModelsAnonAtom X b) :
    X.ModelsAnon [1, 0, 2] [3] := by
  have h0 : X.ModelsAnon [0, 1, 2] [3] := h ([0, 1, 2], [3]) rfl
  intro s hs
  rcases h0 s hs with ⟨s', hs', hxeq, hyne⟩
  simp only [FirstOrder.evalTuple_cons, FirstOrder.evalTuple_nil, List.cons.injEq,
    and_true] at hxeq
  refine ⟨s', hs', ?_, hyne⟩
  simp [FirstOrder.evalTuple_cons, FirstOrder.evalTuple_nil, hxeq.1, hxeq.2.1, hxeq.2.2]

private def contractLeftInvariant (p : AnonAtom (Fin 2)) : Prop :=
  (1 : Fin 2) ∈ p.2 ∧ (∀ w ∈ p.1, w ≠ 1) ∧ p.1.length ≤ 1

private lemma literalAnonDerives_contractLeftInvariant {a : AnonAtom (Fin 2)}
    (hd : LiteralAnonDerives ({([0], [1])} : Set (AnonAtom (Fin 2))) a) :
    contractLeftInvariant a := by
  induction hd with
  | hyp h =>
    rw [Set.mem_singleton_iff] at h
    subst h
    refine ⟨by simp, ?_, by simp⟩
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw
    decide
  | perm_left _ ih =>
    dsimp only [contractLeftInvariant] at ih ⊢
    rcases ih with ⟨h1, hw, hlen⟩
    exact ⟨h1, fun w hmem ↦ hw w (List.mem_append.mpr (List.mem_append.mp hmem).symm),
      by simpa [List.length_append, Nat.add_comm] using hlen⟩
  | perm_right _ ih =>
    dsimp only [contractLeftInvariant] at ih ⊢
    rcases ih with ⟨h1, hw, hlen⟩
    exact ⟨List.mem_append.mpr (List.mem_append.mp h1).symm, hw, hlen⟩
  | @mono x y z u _ ih =>
    dsimp only [contractLeftInvariant] at ih ⊢
    rcases ih with ⟨h1, hw, hlen⟩
    refine ⟨List.mem_append_left u h1, fun w hmem ↦ hw w (List.mem_append_left y hmem), ?_⟩
    simp only [List.length_append] at hlen
    omega
  | @cancel x y z _ ih =>
    dsimp only [contractLeftInvariant] at ih ⊢
    rcases ih with ⟨h1, hw, hlen⟩
    refine ⟨?_, hw, hlen⟩
    rcases List.mem_append.mp h1 with hz | hy
    · exact hz
    · exact False.elim (hw 1 (List.mem_append_right x hy) rfl)
  | ex_falso _ ih =>
    exact False.elim (List.not_mem_nil ih.1)

/-- In `LiteralAnonDerives`, `([0], [1])` does not derive `([0, 0], [1])` because `A1`–`A4`
cannot duplicate variables on the left. -/
theorem not_literalAnonDerives_contract_left :
    ¬ LiteralAnonDerives ({([0], [1])} : Set (AnonAtom (Fin 2))) ([0, 0], [1]) := by
  intro hd
  have hlen := (literalAnonDerives_contractLeftInvariant hd).2.2
  simp at hlen

/-- Semantically, `([0], [1])` entails `[0, 0] ϒ [1]` on every team. -/
theorem semantic_contract_left_entails {M : Type v} (X : FirstOrder.Team (Fin 2) M)
    (h : ∀ b ∈ ({([0], [1])} : Set (AnonAtom (Fin 2))), Team.ModelsAnonAtom X b) :
    X.ModelsAnon [0, 0] [1] := by
  have h0 : X.ModelsAnon [0] [1] := h ([0], [1]) rfl
  intro s hs
  rcases h0 s hs with ⟨s', hs', hxeq, hyne⟩
  simp only [FirstOrder.evalTuple_cons, FirstOrder.evalTuple_nil, List.cons.injEq,
    and_true] at hxeq
  refine ⟨s', hs', ?_, hyne⟩
  simp [FirstOrder.evalTuple_cons, FirstOrder.evalTuple_nil, hxeq]

private def contractRightInvariant (p : AnonAtom (Fin 2)) : Prop :=
  (∀ w ∈ p.1, w = 0) ∧ 2 ≤ p.2.count 1

private lemma literalAnonDerives_contractRightInvariant {a : AnonAtom (Fin 2)}
    (hd : LiteralAnonDerives ({([0], [1, 1])} : Set (AnonAtom (Fin 2))) a) :
    contractRightInvariant a := by
  induction hd with
  | hyp h =>
    rw [Set.mem_singleton_iff] at h
    subst h
    refine ⟨?_, by decide⟩
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    exact hw
  | perm_left _ ih =>
    dsimp only [contractRightInvariant] at ih ⊢
    exact ⟨fun w hmem ↦ ih.1 w (List.mem_append.mpr (List.mem_append.mp hmem).symm), ih.2⟩
  | perm_right _ ih =>
    dsimp only [contractRightInvariant] at ih ⊢
    refine ⟨ih.1, ?_⟩
    simpa [List.count_append, Nat.add_comm] using ih.2
  | @mono x y z u _ ih =>
    dsimp only [contractRightInvariant] at ih ⊢
    refine ⟨fun w hmem ↦ ih.1 w (List.mem_append_left y hmem), ?_⟩
    rw [List.count_append]
    omega
  | @cancel x y z _ ih =>
    dsimp only [contractRightInvariant] at ih ⊢
    refine ⟨ih.1, ?_⟩
    have hy0 : y.count 1 = 0 := by
      refine List.count_eq_zero.mpr fun h1 ↦ ?_
      have h0 := ih.1 1 (List.mem_append_right x h1)
      exact absurd h0 (by decide)
    have hcnt := ih.2
    rw [List.count_append, hy0, Nat.add_zero] at hcnt
    exact hcnt
  | ex_falso _ ih =>
    have hcnt := ih.2
    simp at hcnt

/-- In `LiteralAnonDerives`, `([0], [1, 1])` does not derive `([0], [1])` because `A1`–`A4`
cannot contract duplicate variables on the right. -/
theorem not_literalAnonDerives_contract_right :
    ¬ LiteralAnonDerives ({([0], [1, 1])} : Set (AnonAtom (Fin 2))) ([0], [1]) := by
  intro hd
  have hcnt := (literalAnonDerives_contractRightInvariant hd).2
  simp at hcnt

/-- Semantically, `([0], [1, 1])` entails `[0] ϒ [1]` on every team. -/
theorem semantic_contract_right_entails {M : Type v} (X : FirstOrder.Team (Fin 2) M)
    (h : ∀ b ∈ ({([0], [1, 1])} : Set (AnonAtom (Fin 2))), Team.ModelsAnonAtom X b) :
    X.ModelsAnon [0] [1] := by
  have h0 : X.ModelsAnon [0] [1, 1] := h ([0], [1, 1]) rfl
  intro s hs
  rcases h0 s hs with ⟨s', hs', hxeq, hyne⟩
  refine ⟨s', hs', hxeq, fun h1 ↦ hyne ?_⟩
  simp only [FirstOrder.evalTuple_cons, FirstOrder.evalTuple_nil, List.cons.injEq,
    and_true] at h1 ⊢
  exact ⟨h1, h1⟩

end LiteralSequenceCalculus

/-! ### Repaired Sequence Calculus and Completeness -/

section RepairedSequenceCalculus

variable {V : Type u}

/-- Repaired sequence-based anonymity calculus over `List V`, extending `A1`–`A4` with arbitrary
list permutations (`List.Perm`) and duplication/contraction. -/
inductive AnonDerives {V : Type u} (S : Set (AnonAtom V)) : AnonAtom V → Prop where
  | hyp {a : AnonAtom V} : a ∈ S → AnonDerives S a
  | perm_left {x x' y : List V} : x.Perm x' → AnonDerives S (x, y) → AnonDerives S (x', y)
  | perm_right {x y y' : List V} : y.Perm y' → AnonDerives S (x, y) → AnonDerives S (x, y')
  | contract_left {a : V} {x y : List V} :
      AnonDerives S (a :: a :: x, y) → AnonDerives S (a :: x, y)
  | dup_left {a : V} {x y : List V} :
      AnonDerives S (a :: x, y) → AnonDerives S (a :: a :: x, y)
  | contract_right {a : V} {x y : List V} :
      AnonDerives S (x, a :: a :: y) → AnonDerives S (x, a :: y)
  | mono {x y z u : List V} : AnonDerives S (x ++ y, z) → AnonDerives S (x, z ++ u)
  | cancel {x y z : List V} : AnonDerives S (x ++ y, z ++ y) → AnonDerives S (x ++ y, z)
  | ex_falso {x w v : List V} : AnonDerives S (x, []) → AnonDerives S (w, v)

/-- Left permutation rule `A1` derived in `AnonDerives`. -/
theorem anon_a1_left {S : Set (AnonAtom V)} {x y z u : List V}
    (h : AnonDerives S (x ++ y, z ++ u)) : AnonDerives S (y ++ x, z ++ u) :=
  .perm_left List.perm_append_comm h

/-- Right permutation rule `A1` derived in `AnonDerives`. -/
theorem anon_a1_right {S : Set (AnonAtom V)} {x y z u : List V}
    (h : AnonDerives S (x ++ y, z ++ u)) : AnonDerives S (x ++ y, u ++ z) :=
  .perm_right List.perm_append_comm h

/-- Monotonicity rule `A2` in `AnonDerives`. -/
theorem anon_a2 {S : Set (AnonAtom V)} {x y z u : List V}
    (h : AnonDerives S (x ++ y, z)) : AnonDerives S (x, z ++ u) :=
  .mono h

/-- Cancellation rule `A3` in `AnonDerives`. -/
theorem anon_a3 {S : Set (AnonAtom V)} {x y z : List V}
    (h : AnonDerives S (x ++ y, z ++ y)) : AnonDerives S (x ++ y, z) :=
  .cancel h

/-- Ex falso rule `A4` in `AnonDerives`. -/
theorem anon_a4 {S : Set (AnonAtom V)} {x w v : List V}
    (h : AnonDerives S (x, [])) : AnonDerives S (w, v) :=
  .ex_falso h

/-- Every derivation in `LiteralAnonDerives` embeds into `AnonDerives`. -/
theorem anonDerives_of_literalAnonDerives {S : Set (AnonAtom V)} {a : AnonAtom V}
    (h : LiteralAnonDerives S a) : AnonDerives S a := by
  induction h with
  | hyp ha => exact .hyp ha
  | perm_left _ ih => exact anon_a1_left ih
  | perm_right _ ih => exact anon_a1_right ih
  | mono _ ih => exact anon_a2 ih
  | cancel _ ih => exact anon_a3 ih
  | ex_falso _ ih => exact anon_a4 ih

/-- Soundness of `AnonDerives`: every derivable anonymity atom holds in every team satisfying
`S`. -/
theorem anonDerives_sound {S : Set (AnonAtom V)} {a : AnonAtom V} (hd : AnonDerives S a) :
    ∀ {M : Type v} (X : FirstOrder.Team V M),
      (∀ b ∈ S, Team.ModelsAnonAtom X b) → Team.ModelsAnonAtom X a := by
  intro M X hS
  induction hd with
  | hyp ha => exact hS _ ha
  | perm_left hp _ ih =>
    intro s hs
    rcases ih s hs with ⟨s', hs', hxeq, hyne⟩
    exact ⟨s', hs', (FirstOrder.evalTuple_eq_of_perm hp).mp hxeq, hyne⟩
  | perm_right hp _ ih =>
    intro s hs
    rcases ih s hs with ⟨s', hs', hxeq, hyne⟩
    exact ⟨s', hs', hxeq, fun hyeq ↦ hyne ((FirstOrder.evalTuple_eq_of_perm hp).mpr hyeq)⟩
  | contract_left _ ih =>
    intro s hs
    rcases ih s hs with ⟨s', hs', hxeq, hyne⟩
    simp only [FirstOrder.evalTuple_cons, List.cons.injEq] at hxeq ⊢
    exact ⟨s', hs', ⟨hxeq.1, hxeq.2.2⟩, hyne⟩
  | dup_left _ ih =>
    intro s hs
    rcases ih s hs with ⟨s', hs', hxeq, hyne⟩
    simp only [FirstOrder.evalTuple_cons, List.cons.injEq] at hxeq ⊢
    exact ⟨s', hs', ⟨hxeq.1, hxeq.1, hxeq.2⟩, hyne⟩
  | contract_right _ ih =>
    intro s hs
    rcases ih s hs with ⟨s', hs', hxeq, hyne⟩
    refine ⟨s', hs', hxeq, fun hyeq ↦ hyne ?_⟩
    simp only [FirstOrder.evalTuple_cons, List.cons.injEq] at hyeq ⊢
    exact ⟨hyeq.1, hyeq.1, hyeq.2⟩
  | @mono x y z u _ ih =>
    intro s hs
    rcases ih s hs with ⟨s', hs', hxeq, hyne⟩
    simp only [FirstOrder.evalTuple_append] at hxeq hyne ⊢
    have hlen : (evalTuple s x).length = (evalTuple s' x).length := by simp
    refine ⟨s', hs', (List.append_inj hxeq hlen).1, fun hzu ↦ hyne ?_⟩
    have hlenz : (evalTuple s z).length = (evalTuple s' z).length := by simp
    exact (List.append_inj hzu hlenz).1
  | @cancel x y z _ ih =>
    intro s hs
    rcases ih s hs with ⟨s', hs', hxeq, hyne⟩
    have hxeq' : evalTuple s (x ++ y) = evalTuple s' (x ++ y) := hxeq
    simp only [FirstOrder.evalTuple_append] at hxeq hyne
    have hlen : (evalTuple s x).length = (evalTuple s' x).length := by simp
    have hyeq := (List.append_inj hxeq hlen).2
    refine ⟨s', hs', hxeq', fun hzeq ↦ hyne ?_⟩
    simp [hzeq, hyeq]
  | ex_falso _ ih =>
    intro s hs
    rcases ih s hs with ⟨_, _, _, hyne⟩
    exact False.elim (hyne rfl)

/-- Soundness of `LiteralAnonDerives`. -/
theorem literalAnonDerives_sound {S : Set (AnonAtom V)} {a : AnonAtom V}
    (hd : LiteralAnonDerives S a) :
    ∀ {M : Type v} (X : FirstOrder.Team V M),
      (∀ b ∈ S, Team.ModelsAnonAtom X b) → Team.ModelsAnonAtom X a :=
  anonDerives_sound (anonDerives_of_literalAnonDerives hd)

private lemma anonDerives_mono_right {S : Set (AnonAtom V)} {x z u : List V}
    (h : AnonDerives S (x, z)) : AnonDerives S (x, z ++ u) := by
  rw [← List.append_nil x] at h
  exact .mono h

private lemma anonDerives_mono_left {S : Set (AnonAtom V)} {x y z : List V}
    (h : AnonDerives S (x ++ y, z)) : AnonDerives S (x, z) := by
  simpa using AnonDerives.mono (u := []) h

private lemma anonDerives_dup_right {S : Set (AnonAtom V)} {a : V} {x y : List V}
    (h : AnonDerives S (x, a :: y)) : AnonDerives S (x, a :: a :: y) :=
  .perm_right (List.perm_append_singleton a (a :: y)) (anonDerives_mono_right h)

private lemma anonDerives_filter_right_aux {S : Set (AnonAtom V)} {u : List V}
    (p : V → Bool) (hp : ∀ w, p w = true ↔ w ∉ u) :
    ∀ (v acc : List V),
      AnonDerives S (u, acc ++ v) → AnonDerives S (u, acc ++ v.filter p)
  | [], acc, h => by simpa using h
  | w :: vs, acc, h => by
    classical
    by_cases hwu : w ∈ u
    · have hpw : p w = false := by
        cases hval : p w
        · rfl
        · exact False.elim ((hp w).mp hval hwu)
      rw [List.filter_cons_of_neg (by simp [hpw])]
      have hp_u : u.Perm (u.erase w ++ [w]) :=
        (List.perm_cons_erase hwu).trans (List.perm_append_singleton w (u.erase w)).symm
      have hp_v : (acc ++ (w :: vs)).Perm ((acc ++ vs) ++ [w]) := by
        have h1 : (acc ++ (w :: vs)).Perm (w :: (vs ++ acc)) :=
          List.perm_append_comm (l₁ := acc) (l₂ := w :: vs)
        have h2 : (w :: (vs ++ acc)).Perm ((vs ++ acc) ++ [w]) :=
          (List.perm_append_singleton w (vs ++ acc)).symm
        have h3 : ((vs ++ acc) ++ [w]).Perm ((acc ++ vs) ++ [w]) :=
          (List.perm_append_comm (l₁ := vs) (l₂ := acc)).append_right [w]
        exact h1.trans (h2.trans h3)
      have hc : AnonDerives S (u.erase w ++ [w], acc ++ vs) :=
        .cancel (.perm_right hp_v (.perm_left hp_u h))
      exact anonDerives_filter_right_aux p hp vs acc (.perm_left hp_u.symm hc)
    · have hpw : p w = true := (hp w).mpr hwu
      rw [List.filter_cons_of_pos (by simp [hpw])]
      have h' : AnonDerives S (u, (acc ++ [w]) ++ vs) := by
        simpa [List.append_assoc] using h
      simpa [List.append_assoc] using anonDerives_filter_right_aux p hp vs (acc ++ [w]) h'

private lemma anonDerives_filter_right [DecidableEq V] {S : Set (AnonAtom V)} {u v : List V}
    (h : AnonDerives S (u, v)) : AnonDerives S (u, v.filter (· ∉ u)) := by
  have hp : ∀ w, decide (w ∉ u) = true ↔ w ∉ u := fun w ↦ decide_eq_true_iff
  simpa using anonDerives_filter_right_aux (fun w ↦ decide (w ∉ u)) hp v [] (by simpa using h)

private lemma perm_cons_cons_middle {α : Type*} (a : α) (acc xs : List α) :
    (acc ++ (a :: xs)).Perm (a :: (acc ++ xs)) := by
  have h1 : (acc ++ (a :: xs)).Perm ((a :: xs) ++ acc) := List.perm_append_comm
  have h2 : (a :: (xs ++ acc)).Perm (a :: (acc ++ xs)) := List.perm_append_comm.cons a
  exact h1.trans h2

private lemma perm_cons_cons_cons_middle {α : Type*} (a : α) (acc xs : List α) :
    (acc ++ (a :: a :: xs)).Perm (a :: a :: (acc ++ xs)) :=
  (perm_cons_cons_middle a acc (a :: xs)).trans ((perm_cons_cons_middle a acc xs).cons a)

private lemma anonDerives_dedup_left_aux [DecidableEq V] {S : Set (AnonAtom V)} {y : List V} :
    ∀ (l acc : List V),
      AnonDerives S (acc ++ l, y) → AnonDerives S (acc ++ l.dedup, y)
  | [], acc, h => by simpa using h
  | a :: xs, acc, h => by
    by_cases hax : a ∈ xs
    · rw [List.dedup_cons_of_mem hax]
      have hxs : xs.Perm (a :: xs.erase a) := List.perm_cons_erase hax
      have hp₁ : (acc ++ (a :: xs)).Perm (a :: a :: (acc ++ xs.erase a)) :=
        ((hxs.cons a).append_left acc).trans (perm_cons_cons_cons_middle a acc (xs.erase a))
      have hp₂ : (a :: (acc ++ xs.erase a)).Perm (acc ++ xs) :=
        (perm_cons_cons_middle a acc (xs.erase a)).symm.trans (hxs.symm.append_left acc)
      exact anonDerives_dedup_left_aux xs acc
        (.perm_left hp₂ (.contract_left (.perm_left hp₁ h)))
    · rw [List.dedup_cons_of_notMem hax]
      have h' : AnonDerives S ((acc ++ [a]) ++ xs, y) := by
        simpa [List.append_assoc] using h
      simpa [List.append_assoc] using anonDerives_dedup_left_aux xs (acc ++ [a]) h'

private lemma anonDerives_dedup_left [DecidableEq V] {S : Set (AnonAtom V)} {x y : List V}
    (h : AnonDerives S (x, y)) : AnonDerives S (x.dedup, y) := by
  simpa using anonDerives_dedup_left_aux x [] (by simpa using h)

private lemma anonDerives_undup_left_aux [DecidableEq V] {S : Set (AnonAtom V)} {y : List V} :
    ∀ (l acc : List V),
      AnonDerives S (acc ++ l.dedup, y) → AnonDerives S (acc ++ l, y)
  | [], acc, h => by simpa using h
  | a :: xs, acc, h => by
    by_cases hax : a ∈ xs
    · rw [List.dedup_cons_of_mem hax] at h
      have h1 : AnonDerives S (acc ++ xs, y) := anonDerives_undup_left_aux xs acc h
      have hxs : xs.Perm (a :: xs.erase a) := List.perm_cons_erase hax
      have hp₁ : (acc ++ xs).Perm (a :: (acc ++ xs.erase a)) :=
        (hxs.append_left acc).trans (perm_cons_cons_middle a acc (xs.erase a))
      have hp₂ : (a :: a :: (acc ++ xs.erase a)).Perm (acc ++ (a :: xs)) :=
        (perm_cons_cons_cons_middle a acc (xs.erase a)).symm.trans
          ((hxs.symm.cons a).append_left acc)
      exact .perm_left hp₂ (.dup_left (.perm_left hp₁ h1))
    · rw [List.dedup_cons_of_notMem hax] at h
      have h' : AnonDerives S ((acc ++ [a]) ++ xs.dedup, y) := by
        simpa [List.append_assoc] using h
      simpa [List.append_assoc] using anonDerives_undup_left_aux xs (acc ++ [a]) h'

private lemma anonDerives_undup_left [DecidableEq V] {S : Set (AnonAtom V)} {x y : List V}
    (h : AnonDerives S (x.dedup, y)) : AnonDerives S (x, y) := by
  simpa using anonDerives_undup_left_aux x [] (by simpa using h)

private lemma anonDerives_dedup_right_aux [DecidableEq V] {S : Set (AnonAtom V)} {x : List V} :
    ∀ (l acc : List V),
      AnonDerives S (x, acc ++ l) → AnonDerives S (x, acc ++ l.dedup)
  | [], acc, h => by simpa using h
  | a :: xs, acc, h => by
    by_cases hax : a ∈ xs
    · rw [List.dedup_cons_of_mem hax]
      have hxs : xs.Perm (a :: xs.erase a) := List.perm_cons_erase hax
      have hp₁ : (acc ++ (a :: xs)).Perm (a :: a :: (acc ++ xs.erase a)) :=
        ((hxs.cons a).append_left acc).trans (perm_cons_cons_cons_middle a acc (xs.erase a))
      have hp₂ : (a :: (acc ++ xs.erase a)).Perm (acc ++ xs) :=
        (perm_cons_cons_middle a acc (xs.erase a)).symm.trans (hxs.symm.append_left acc)
      exact anonDerives_dedup_right_aux xs acc
        (.perm_right hp₂ (.contract_right (.perm_right hp₁ h)))
    · rw [List.dedup_cons_of_notMem hax]
      have h' : AnonDerives S (x, (acc ++ [a]) ++ xs) := by
        simpa [List.append_assoc] using h
      simpa [List.append_assoc] using anonDerives_dedup_right_aux xs (acc ++ [a]) h'

private lemma anonDerives_dedup_right [DecidableEq V] {S : Set (AnonAtom V)} {x y : List V}
    (h : AnonDerives S (x, y)) : AnonDerives S (x, y.dedup) := by
  simpa using anonDerives_dedup_right_aux y [] (by simpa using h)

private lemma anonDerives_undup_right_aux [DecidableEq V] {S : Set (AnonAtom V)} {x : List V} :
    ∀ (l acc : List V),
      AnonDerives S (x, acc ++ l.dedup) → AnonDerives S (x, acc ++ l)
  | [], acc, h => by simpa using h
  | a :: xs, acc, h => by
    by_cases hax : a ∈ xs
    · rw [List.dedup_cons_of_mem hax] at h
      have h1 : AnonDerives S (x, acc ++ xs) := anonDerives_undup_right_aux xs acc h
      have hxs : xs.Perm (a :: xs.erase a) := List.perm_cons_erase hax
      have hp₁ : (acc ++ xs).Perm (a :: (acc ++ xs.erase a)) :=
        (hxs.append_left acc).trans (perm_cons_cons_middle a acc (xs.erase a))
      have hp₂ : (a :: a :: (acc ++ xs.erase a)).Perm (acc ++ (a :: xs)) :=
        (perm_cons_cons_cons_middle a acc (xs.erase a)).symm.trans
          ((hxs.symm.cons a).append_left acc)
      exact .perm_right hp₂ (anonDerives_dup_right (.perm_right hp₁ h1))
    · rw [List.dedup_cons_of_notMem hax] at h
      have h' : AnonDerives S (x, (acc ++ [a]) ++ xs.dedup) := by
        simpa [List.append_assoc] using h
      simpa [List.append_assoc] using anonDerives_undup_right_aux xs (acc ++ [a]) h'

private lemma anonDerives_undup_right [DecidableEq V] {S : Set (AnonAtom V)} {x y : List V}
    (h : AnonDerives S (x, y.dedup)) : AnonDerives S (x, y) := by
  simpa using anonDerives_undup_right_aux y [] (by simpa using h)

private lemma exists_perm_append_of_nodup_subset :
    ∀ {l₁ l₂ : List V}, l₁.Nodup → (∀ w ∈ l₁, w ∈ l₂) → ∃ l₃, l₂.Perm (l₁ ++ l₃)
  | [], l₂, _, _ => ⟨l₂, List.Perm.refl l₂⟩
  | a :: xs, l₂, hnodup, hsub => by
    classical
    rw [List.nodup_cons] at hnodup
    have ha : a ∈ l₂ := hsub a List.mem_cons_self
    have hsub' : ∀ w ∈ xs, w ∈ l₂.erase a := fun w hw ↦
      (List.mem_erase_of_ne (fun hwa : w = a ↦ hnodup.1 (hwa ▸ hw))).mpr
        (hsub w (List.mem_cons_of_mem a hw))
    rcases exists_perm_append_of_nodup_subset hnodup.2 hsub' with ⟨l₃, hp⟩
    exact ⟨l₃, (List.perm_cons_erase ha).trans (hp.cons a)⟩

/-- Structural monotonicity of `AnonDerives`: if `(u, v)` is derivable, every variable in `x`
occurs in `u`, and every variable in `v` occurs in `u` or `y`, then `(x, y)` is derivable. -/
theorem anonDerives_of_subset {S : Set (AnonAtom V)} {u v x y : List V}
    (hd : AnonDerives S (u, v))
    (hxu : ∀ w ∈ x, w ∈ u) (hvy : ∀ w ∈ v, w ∈ u ∨ w ∈ y) :
    AnonDerives S (x, y) := by
  classical
  let v' := v.filter (· ∉ u)
  have hd₁ : AnonDerives S (u, v') := anonDerives_filter_right hd
  have hv'y : ∀ w ∈ v'.dedup, w ∈ y.dedup := by
    intro w hw
    rw [List.mem_dedup] at hw ⊢
    rcases List.mem_filter.mp hw with ⟨hwv, hwu⟩
    rcases hvy w hwv with h1 | h2
    · exact False.elim (by simp [h1] at hwu)
    · exact h2
  rcases exists_perm_append_of_nodup_subset (List.nodup_dedup v') hv'y with ⟨l_r, hp_r⟩
  have hd₂ : AnonDerives S (u, y) :=
    anonDerives_undup_right
      (.perm_right hp_r.symm (anonDerives_mono_right (anonDerives_dedup_right hd₁)))
  have hxu' : ∀ w ∈ x.dedup, w ∈ u.dedup := by
    intro w hw
    rw [List.mem_dedup] at hw ⊢
    exact hxu w hw
  rcases exists_perm_append_of_nodup_subset (List.nodup_dedup x) hxu' with ⟨l_l, hp_l⟩
  exact anonDerives_undup_left
    (anonDerives_mono_left (.perm_left hp_l (anonDerives_dedup_left hd₂)))

private lemma exists_fin3_ne (a : Fin 3) : ∃ c : Fin 3, c ≠ a := by
  fin_cases a
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩

private lemma exists_fin3_ne_and_ne_zero (a : Fin 3) : ∃ c : Fin 3, c ≠ a ∧ c ≠ 0 := by
  fin_cases a
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩

/-- Completeness of `AnonDerives` over arbitrary variable types `V : Type u` and universes `v`:
if every team over `M : Type v` satisfying `S` satisfies `x ϒ y`, then `(x, y)` is derivable
from `S`. -/
theorem anonDerives_complete (S : Set (AnonAtom V)) (x y : List V) :
    (∀ (M : Type v) (X : FirstOrder.Team V M),
      (∀ b ∈ S, Team.ModelsAnonAtom X b) → X.ModelsAnon x y) →
    AnonDerives S (x, y) := by
  classical
  intro hsem
  by_contra hnd
  let M := ULift.{v} (Fin 3)
  let X : FirstOrder.Team V M :=
    { s | (∃ z ∈ x, (s z).down ≠ 0) ∨ (∀ z ∈ y, (s z).down = 0) }
  have hX : ∀ b ∈ S, Team.ModelsAnonAtom X b := by
    rintro ⟨u, v⟩ hb
    have hd_uv : AnonDerives S (u, v) := .hyp hb
    let v' := v.filter (· ∉ u)
    have hd_uv' : AnonDerives S (u, v') := anonDerives_filter_right hd_uv
    have hv'_ne : v' ≠ [] := fun hemp ↦ hnd (.ex_falso (hemp ▸ hd_uv'))
    rcases List.exists_mem_of_ne_nil v' hv'_ne with ⟨w₀, hw₀⟩
    have hw₀v : w₀ ∈ v := (List.mem_filter.mp hw₀).1
    have hw₀u : w₀ ∉ u := by simpa using (List.mem_filter.mp hw₀).2
    intro s hs
    by_cases hxu : ∀ z ∈ x, z ∈ u
    · rcases hs with ⟨z₀, hz₀x, hz₀ne⟩ | hy0
      · rcases exists_fin3_ne (s w₀).down with ⟨c, hc⟩
        let s' : FirstOrder.Assignment V M := Function.update s w₀ (ULift.up c)
        refine ⟨s', Or.inl ⟨z₀, hz₀x, ?_⟩, ?_, ?_⟩
        · have hzw : z₀ ≠ w₀ := fun h ↦ hw₀u (h ▸ hxu z₀ hz₀x)
          simpa [s', hzw] using hz₀ne
        · refine FirstOrder.evalTuple_congr fun w hw ↦ ?_
          have hww₀ : w ≠ w₀ := fun h ↦ hw₀u (h ▸ hw)
          simp [s', hww₀]
        · refine FirstOrder.evalTuple_ne_iff.mpr ⟨w₀, hw₀v, fun h ↦ ?_⟩
          simp only [s', Function.update_self] at h
          exact hc (congrArg ULift.down h).symm
      · have hnot_sub : ¬ ∀ w ∈ v', w ∈ y := by
          intro hv'y
          exact hnd (anonDerives_of_subset hd_uv' hxu fun w hw ↦ Or.inr (hv'y w hw))
        push Not at hnot_sub
        rcases hnot_sub with ⟨vᵢ, hvᵢ, hvᵢy⟩
        have hvᵢv : vᵢ ∈ v := (List.mem_filter.mp hvᵢ).1
        have hvᵢu : vᵢ ∉ u := by simpa using (List.mem_filter.mp hvᵢ).2
        rcases exists_fin3_ne (s vᵢ).down with ⟨c, hc⟩
        let s' : FirstOrder.Assignment V M := Function.update s vᵢ (ULift.up c)
        refine ⟨s', Or.inr fun z hz ↦ ?_, ?_, ?_⟩
        · have hzv : z ≠ vᵢ := fun h ↦ hvᵢy (h ▸ hz)
          simpa [s', hzv] using hy0 z hz
        · refine FirstOrder.evalTuple_congr fun w hw ↦ ?_
          have hwv : w ≠ vᵢ := fun h ↦ hvᵢu (h ▸ hw)
          simp [s', hwv]
        · refine FirstOrder.evalTuple_ne_iff.mpr ⟨vᵢ, hvᵢv, fun h ↦ ?_⟩
          simp only [s', Function.update_self] at h
          exact hc (congrArg ULift.down h).symm
    · push Not at hxu
      rcases hxu with ⟨xᵢ, hxᵢx, hxᵢu⟩
      by_cases hxᵢv' : xᵢ ∈ v'
      · have hxᵢv : xᵢ ∈ v := (List.mem_filter.mp hxᵢv').1
        rcases exists_fin3_ne_and_ne_zero (s xᵢ).down with ⟨c, hc, hc0⟩
        let s' : FirstOrder.Assignment V M := Function.update s xᵢ (ULift.up c)
        refine ⟨s', Or.inl ⟨xᵢ, hxᵢx, by simpa [s'] using hc0⟩, ?_, ?_⟩
        · refine FirstOrder.evalTuple_congr fun w hw ↦ ?_
          have hwx : w ≠ xᵢ := fun h ↦ hxᵢu (h ▸ hw)
          simp [s', hwx]
        · refine FirstOrder.evalTuple_ne_iff.mpr ⟨xᵢ, hxᵢv, fun h ↦ ?_⟩
          simp only [s', Function.update_self] at h
          exact hc (congrArg ULift.down h).symm
      · rcases exists_fin3_ne (s w₀).down with ⟨c, hc⟩
        let s' : FirstOrder.Assignment V M :=
          Function.update (Function.update s w₀ (ULift.up c)) xᵢ (ULift.up 1)
        have hw₀x : w₀ ≠ xᵢ := fun h ↦ hxᵢv' (h ▸ hw₀)
        refine ⟨s', Or.inl ⟨xᵢ, hxᵢx, by simp [s']⟩, ?_, ?_⟩
        · refine FirstOrder.evalTuple_congr fun w hw ↦ ?_
          have hwx : w ≠ xᵢ := fun h ↦ hxᵢu (h ▸ hw)
          have hww₀ : w ≠ w₀ := fun h ↦ hw₀u (h ▸ hw)
          simp [s', hwx, hww₀]
        · refine FirstOrder.evalTuple_ne_iff.mpr ⟨w₀, hw₀v, fun h ↦ ?_⟩
          simp only [s', Function.update_of_ne hw₀x, Function.update_self] at h
          exact hc (congrArg ULift.down h).symm
  have hxy : X.ModelsAnon x y := hsem M X hX
  let s₀ : FirstOrder.Assignment V M := fun _ ↦ ULift.up 0
  have hs₀ : s₀ ∈ X := Or.inr fun _ _ ↦ rfl
  rcases hxy s₀ hs₀ with ⟨s', hs', hxeq, hyne⟩
  have hxeq' : ∀ z ∈ x, (s' z).down = 0 := by
    intro z hz
    have := FirstOrder.evalTuple_eq_iff.mp hxeq z hz
    exact congrArg ULift.down this.symm
  rcases FirstOrder.evalTuple_ne_iff.mp hyne with ⟨w, hwy, hwne⟩
  rcases hs' with ⟨z, hzx, hzne⟩ | hy0
  · exact hzne (hxeq' z hzx)
  · exact hwne (ULift.down_injective (hy0 w hwy).symm)

/-- Soundness and completeness equivalence for `AnonDerives`. -/
theorem anonDerives_iff_semantic (S : Set (AnonAtom V)) (x y : List V) :
    AnonDerives S (x, y) ↔
      ∀ (M : Type v) (X : FirstOrder.Team V M),
        (∀ b ∈ S, Team.ModelsAnonAtom X b) → X.ModelsAnon x y :=
  ⟨fun hd _ X hS ↦ anonDerives_sound hd X hS, anonDerives_complete S x y⟩

end RepairedSequenceCalculus

/-! ### Literal Finite-Set Calculus and Completeness -/

section SetCalculus

variable {V : Type u}

/-- Literal finite-set anonymity calculus (`A1`–`A4`) over `Finset V`. -/
inductive SetAnonDerives {V : Type u} [DecidableEq V] (S : Set (SetAnonAtom V)) :
    SetAnonAtom V → Prop where
  | hyp {a : SetAnonAtom V} : a ∈ S → SetAnonDerives S a
  | perm_left {x y z u : Finset V} :
      SetAnonDerives S (x ∪ y, z ∪ u) → SetAnonDerives S (y ∪ x, z ∪ u)
  | perm_right {x y z u : Finset V} :
      SetAnonDerives S (x ∪ y, z ∪ u) → SetAnonDerives S (x ∪ y, u ∪ z)
  | mono {x y z u : Finset V} :
      SetAnonDerives S (x ∪ y, z) → SetAnonDerives S (x, z ∪ u)
  | cancel {x y z : Finset V} :
      SetAnonDerives S (x ∪ y, z ∪ y) → SetAnonDerives S (x ∪ y, z)
  | ex_falso {x w v : Finset V} :
      SetAnonDerives S (x, ∅) → SetAnonDerives S (w, v)

private lemma modelsAnonSet_def_iff {M : Type v} {X : FirstOrder.Team V M} {x y : Finset V} :
    X.ModelsAnonSet x y ↔
      ∀ s ∈ X, ∃ s' ∈ X,
        FirstOrder.restrictFinset s x = FirstOrder.restrictFinset s' x ∧
        FirstOrder.restrictFinset s y ≠ FirstOrder.restrictFinset s' y :=
  Iff.rfl

private lemma modelsAnonSet_iff {M : Type v} {X : FirstOrder.Team V M} {x y : Finset V} :
    X.ModelsAnonSet x y ↔
      ∀ s ∈ X, ∃ s' ∈ X, (∀ w ∈ x, s w = s' w) ∧ ¬ (∀ w ∈ y, s w = s' w) := by
  rw [modelsAnonSet_def_iff]
  simp only [ne_eq, FirstOrder.restrictFinset_eq_iff]

/-- Soundness of `SetAnonDerives`: every derivable finite-set anonymity atom holds in every
team satisfying `S`. -/
theorem setAnonDerives_sound [DecidableEq V] {S : Set (SetAnonAtom V)} {a : SetAnonAtom V}
    (hd : SetAnonDerives S a) :
    ∀ {M : Type v} (X : FirstOrder.Team V M),
      (∀ b ∈ S, Team.ModelsSetAnonAtom X b) → Team.ModelsSetAnonAtom X a := by
  intro M X hS
  induction hd with
  | hyp ha => exact hS _ ha
  | perm_left _ ih =>
    simpa [team_modelsSetAnonAtom_iff, Finset.union_comm] using ih
  | perm_right _ ih =>
    simpa [team_modelsSetAnonAtom_iff, Finset.union_comm] using ih
  | mono _ ih =>
    rw [team_modelsSetAnonAtom_iff, modelsAnonSet_iff] at ih ⊢
    intro s hs
    rcases ih s hs with ⟨s', hs', hxeq, hyne⟩
    refine ⟨s', hs', fun w hw ↦ hxeq w (Finset.mem_union_left _ hw), fun hzu ↦ hyne ?_⟩
    exact fun w hw ↦ hzu w (Finset.mem_union_left _ hw)
  | cancel _ ih =>
    rw [team_modelsSetAnonAtom_iff, modelsAnonSet_iff] at ih ⊢
    intro s hs
    rcases ih s hs with ⟨s', hs', hxeq, hyne⟩
    refine ⟨s', hs', hxeq, fun hzeq ↦ hyne fun w hw ↦ ?_⟩
    rcases Finset.mem_union.mp hw with hwz | hwy
    · exact hzeq w hwz
    · exact hxeq w (Finset.mem_union_right _ hwy)
  | ex_falso _ ih =>
    rw [team_modelsSetAnonAtom_iff, modelsAnonSet_iff] at ih ⊢
    intro s hs
    rcases ih s hs with ⟨_, _, _, hyne⟩
    exact False.elim (hyne fun _ hw ↦ False.elim (Finset.notMem_empty _ hw))

/-- Structural monotonicity of `SetAnonDerives`. -/
theorem setAnonDerives_of_subset [DecidableEq V] {S : Set (SetAnonAtom V)} {u v x y : Finset V}
    (hd : SetAnonDerives S (u, v))
    (hxu : ∀ w ∈ x, w ∈ u) (hvy : ∀ w ∈ v, w ∈ u ∨ w ∈ y) :
    SetAnonDerives S (x, y) := by
  have hu_split : (u \ v) ∪ (u ∩ v) = u := Finset.sdiff_union_inter u v
  have hv_split : (v \ u) ∪ (u ∩ v) = v := by
    rw [Finset.inter_comm]
    exact Finset.sdiff_union_inter v u
  have hd₁ : SetAnonDerives S (u, v \ u) := by
    have hd' : SetAnonDerives S ((u \ v) ∪ (u ∩ v), (v \ u) ∪ (u ∩ v)) := by
      simpa [hu_split, hv_split] using hd
    simpa [hu_split] using SetAnonDerives.cancel hd'
  have hvy' : (v \ u) ∪ y = y := by
    refine Finset.union_eq_right.mpr fun w hw ↦ ?_
    rcases Finset.mem_sdiff.mp hw with ⟨hwv, hwu⟩
    rcases hvy w hwv with h1 | h2
    · exact False.elim (hwu h1)
    · exact h2
  have hd₂ : SetAnonDerives S (u, y) := by
    have hd' : SetAnonDerives S (u ∪ ∅, v \ u) := by simpa using hd₁
    simpa [hvy'] using SetAnonDerives.mono (u := y) hd'
  have hxu' : x ∪ (u \ x) = u := Finset.union_sdiff_of_subset fun w hw ↦ hxu w hw
  have hd₃ : SetAnonDerives S (x ∪ (u \ x), y) := by simpa [hxu'] using hd₂
  simpa using SetAnonDerives.mono (u := ∅) hd₃

private lemma setAnonDerives_of_anonDerives [DecidableEq V] {S : Set (SetAnonAtom V)}
    {a : AnonAtom V} (hd : AnonDerives { b | (b.1.toFinset, b.2.toFinset) ∈ S } a) :
    SetAnonDerives S (a.1.toFinset, a.2.toFinset) := by
  induction hd with
  | hyp ha => exact .hyp ha
  | @perm_left x x' y hp _ ih =>
    have heq : x.toFinset = x'.toFinset := by ext w; simp [hp.mem_iff]
    dsimp only at ih ⊢
    rwa [← heq]
  | @perm_right x y y' hp _ ih =>
    have heq : y.toFinset = y'.toFinset := by ext w; simp [hp.mem_iff]
    dsimp only at ih ⊢
    rwa [← heq]
  | contract_left _ ih => simpa using ih
  | dup_left _ ih => simpa using ih
  | contract_right _ ih => simpa using ih
  | @mono x y z u _ ih =>
    dsimp only at ih ⊢
    rw [List.toFinset_append] at ih
    simpa [List.toFinset_append] using SetAnonDerives.mono (u := u.toFinset) ih
  | @cancel x y z _ ih =>
    dsimp only at ih ⊢
    rw [List.toFinset_append, List.toFinset_append] at ih
    simpa [List.toFinset_append] using SetAnonDerives.cancel ih
  | @ex_falso x w v _ ih =>
    dsimp only at ih ⊢
    simpa using SetAnonDerives.ex_falso ih

/-- Completeness of `SetAnonDerives` over arbitrary decidable variable types `V : Type u` and
universes `v`. -/
theorem setAnonDerives_complete [DecidableEq V] (S : Set (SetAnonAtom V)) (x y : Finset V) :
    (∀ (M : Type v) (X : FirstOrder.Team V M),
      (∀ b ∈ S, Team.ModelsSetAnonAtom X b) → X.ModelsAnonSet x y) →
    SetAnonDerives S (x, y) := by
  intro hsem
  let SL : Set (AnonAtom V) := { b | (b.1.toFinset, b.2.toFinset) ∈ S }
  have hdL : AnonDerives SL (x.toList, y.toList) := by
    refine anonDerives_complete SL x.toList y.toList fun M X hSL ↦ ?_
    rw [FirstOrder.Team.modelsAnon_iff_modelsAnonSet, Finset.toList_toFinset,
      Finset.toList_toFinset]
    refine hsem M X fun ⟨u, v⟩ huv ↦ ?_
    rw [team_modelsSetAnonAtom_iff, ← Finset.toList_toFinset u, ← Finset.toList_toFinset v,
      ← FirstOrder.Team.modelsAnon_iff_modelsAnonSet]
    apply hSL (u.toList, v.toList)
    simpa [SL] using huv
  simpa using setAnonDerives_of_anonDerives hdL

/-- Soundness and completeness equivalence for `SetAnonDerives`. -/
theorem setAnonDerives_iff_semantic [DecidableEq V] (S : Set (SetAnonAtom V)) (x y : Finset V) :
    SetAnonDerives S (x, y) ↔
      ∀ (M : Type v) (X : FirstOrder.Team V M),
        (∀ b ∈ S, Team.ModelsSetAnonAtom X b) → X.ModelsAnonSet x y :=
  ⟨fun hd _ X hS ↦ setAnonDerives_sound hd X hS, setAnonDerives_complete S x y⟩

end SetCalculus

end Papers.arxiv_2210_07834
