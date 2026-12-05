module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jānis Buls, "The infinite dihedral group",
   arXiv:2206.08665 (v1), https://arxiv.org/abs/2206.08665. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.GroupTheory.GroupAction.RootedTree.Boundary
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.MetricSpace.Ultra.Basic

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Preliminaries on Finite and Infinite Words, Mealy Machines, and Machine Groups

This module formalizes under standard Lean axioms the foundational definitions and properties of
finite and infinite words, Mealy machines, invertible Mealy machines, sequential machine
composition, machine semigroups, and machine groups from Section 1 (`Preliminaries`) of Jānis Buls,
*The infinite dihedral group* (`arXiv:2206.08665v1`), together with canonical bridges to rooted
tree automorphisms in `PaperLib.GroupTheory.GroupAction.RootedTree.Boundary`:

1. **Finite words, nonempty words, and $A^\infty = A^* \cup A^\omega$ (`NonemptyWords`,
   `omegaPrefixInc`, `WordInf`)**:
   Nonempty finite words $A^+ = A^* \setminus \{\lambda\}$, inclusive prefixes
   $x[0, n] = x_0 x_1 \cdots x_n$ of infinite words $x \in A^\omega$, the disjoint union
   $A^\infty = A^* \cup A^\omega$ (`WordInf A`), prefix prepending, common prefix sets, maximum
   common prefix lengths on distinct elements, and the canonical $2^{-\ell}$ prefix ultrametric
   (`MetricSpace (WordInf A)`, `IsUltrametricDist (WordInf A)`).
2. **Mealy machines, transition arrows, invertibility, and inverse machines (`MealyMachine`,
   `MealyMachine.HasArrow`, `MealyMachine.IsInvertible`, `MealyMachine.invMachine`)**:
   Finite nonempty Mealy machines $\mathcal{M} = \langle Q, A, \circ, * \rangle$, arrow notation
   $q_1 \xrightarrow{a/b} q_2$, output bijectivity at every state, and the arrow-switched inverse
   machine $\mathcal{M}^{-1}$.
3. **Word and infinite-word transduction and topological limit characterization
   (`MealyMachine.stepWord`, `MealyMachine.evalWord`, `MealyMachine.evalInf`,
   `MealyMachine.evalWordInf`, `MealyMachine.tendsto_finite_evalWord_omegaPrefixInc`)**:
   Extensions of $\circ$ and $*$ to $Q \times A^*$ satisfying both left-cons and right-concatenation
   identities, extension of $*$ to $Q \times A^\infty$, and convergence
   $q * x = \lim_{n \to \infty} q * x[0, n]$ in the prefix ultrametric on $A^\infty$.
4. **Sequential composition, machine semigroups, machine groups, and `TreeAut` bridges
   (`MealyMachine.seqComp`, `MealyMachine.machineSemigroup`, `MealyMachine.machineGroup`,
   `MealyMachine.toMealyAutomaton`, `MealyMachine.machineGroupMulEquivTreeAutAutomatonGroupOp`,
   `MealyMachine.machineGroupMulEquivTreeAutAutomatonGroup`)**:
   Postfix sequential composition on $Q_1 \times Q_2$, the machine semigroup
   $\langle \mathcal{M} \rangle_+$, the machine group $\Gamma(\mathcal{M})$ under postfix
   composition, faithfulness of the action of $\Gamma(\mathcal{M})$ on infinite words $A^\omega$,
   and group isomorphisms between $\Gamma(\mathcal{M})$ and the rooted-tree automaton group of
   `M.toMealyAutomaton hM`.

## Main declarations

- `Papers.arxiv_2206_08665.NonemptyWords`, `Papers.arxiv_2206_08665.omegaPrefixInc`,
  `Papers.arxiv_2206_08665.WordInf`, `Papers.arxiv_2206_08665.WordInf.equivSum`,
  `Papers.arxiv_2206_08665.WordInf.prepend`, `Papers.arxiv_2206_08665.WordInf.prefixSet`,
  `Papers.arxiv_2206_08665.WordInf.maxCommonPrefixLen`
- `Papers.arxiv_2206_08665.MealyMachine`, `Papers.arxiv_2206_08665.MealyMachine.HasArrow`,
  `Papers.arxiv_2206_08665.MealyMachine.IsInvertible`,
  `Papers.arxiv_2206_08665.MealyMachine.invMachine`
- `Papers.arxiv_2206_08665.MealyMachine.stepWord`,
  `Papers.arxiv_2206_08665.MealyMachine.evalWord`,
  `Papers.arxiv_2206_08665.MealyMachine.evalInf`,
  `Papers.arxiv_2206_08665.MealyMachine.evalWordInf`,
  `Papers.arxiv_2206_08665.MealyMachine.tendsto_finite_evalWord_omegaPrefixInc`
- `Papers.arxiv_2206_08665.MealyMachine.seqComp`,
  `Papers.arxiv_2206_08665.MealyMachine.stateEnd`,
  `Papers.arxiv_2206_08665.MealyMachine.machineSemigroup`,
  `Papers.arxiv_2206_08665.MealyMachine.statePerm`,
  `Papers.arxiv_2206_08665.MealyMachine.machineGroup`,
  `Papers.arxiv_2206_08665.MealyMachine.genStatePerm`,
  `Papers.arxiv_2206_08665.MealyMachine.ext_infinite_of_mem_machineGroup`,
  `Papers.arxiv_2206_08665.MealyMachine.toMealyAutomaton`,
  `Papers.arxiv_2206_08665.MealyMachine.machineGroupMulEquivTreeAutAutomatonGroupOp`,
  `Papers.arxiv_2206_08665.MealyMachine.machineGroupMulEquivTreeAutAutomatonGroup`

## Source correspondence

- `Diedrala_21.tex`, Section 1 (`Preliminaries`, lines 68–148):
  - Lines 74–79 ($A^*$, empty word $\lambda$, nonempty words $A^+ = A^* \setminus \{\lambda\}$):
    `NonemptyWords`, `mem_nonemptyWords_iff`.
  - Definition 1.1 and lines 82–116 (Mealy machine $\mathcal{M} = \langle Q, A, \circ, * \rangle$,
    arrows  and , invertibility, inverse machine $\mathcal{M}^{-1}$):
    `MealyMachine`, `MealyMachine.HasArrow`, `MealyMachine.IsInvertible`,
    `MealyMachine.invMachine`, `MealyMachine.hasArrow_invMachine_iff`.
  - Lines 118–143 (extensions of $\circ$ and $*$ to $Q \times A^*$ and $Q \times A^\infty$,
    inclusive prefixes $x[0, n]$, limit formula $q * x = \lim_{n \to \infty} q * x[0, n]$):
    `omegaPrefixInc`, `WordInf`, `MealyMachine.stepWord`, `MealyMachine.evalWord`,
    `MealyMachine.stepWord_concat`, `MealyMachine.evalWord_concat`, `MealyMachine.evalInf`,
    `MealyMachine.evalWordInf`, `MealyMachine.tendsto_finite_evalWord_omegaPrefixInc`.
  - Lines 144–148 (postfix state maps $\bar{q} : A^\infty \to A^\infty$, machine semigroup
    $\langle \mathcal{M} \rangle_+$, machine group $\Gamma(\mathcal{M})$):
    `MealyMachine.seqComp`, `MealyMachine.stateEnd`, `MealyMachine.machineSemigroup`,
    `MealyMachine.statePerm`, `MealyMachine.machineGroup`, `MealyMachine.genStatePerm`,
    `MealyMachine.ext_infinite_of_mem_machineGroup`, `MealyMachine.toMealyAutomaton`,
    `MealyMachine.machineGroupMulEquivTreeAutAutomatonGroupOp`,
    `MealyMachine.machineGroupMulEquivTreeAutAutomatonGroup`.

## Formalization Notes

None in Section 1.
-/

@[expose] public section

namespace Papers.arxiv_2206_08665

/-! ### 1. Finite Words, Nonempty Words, and the Ultrametric Space $A^\infty$ -/

section WordsAndBoundary

universe u

/-- Set $A^+ = A^* \setminus \{\lambda\}$ of nonempty finite words over an alphabet $A$. -/
def NonemptyWords (A : Type*) : Set (List A) :=
  {u | u ≠ []}

/-- Definitional unfolding of `NonemptyWords A`. -/
theorem nonemptyWords_def (A : Type*) : NonemptyWords A = {u | u ≠ []} := rfl

/-- A finite word `u` belongs to `NonemptyWords A` iff `u ≠ []`. -/
@[simp, grind =]
theorem mem_nonemptyWords_iff {A : Type*} {u : List A} :
    u ∈ NonemptyWords A ↔ u ≠ [] := Iff.rfl

/-- Over a nonempty alphabet `A`, the set `NonemptyWords A` is nonempty. -/
theorem nonempty_nonemptyWords (A : Type*) [Nonempty A] : (NonemptyWords A).Nonempty :=
  let ⟨a⟩ := ‹Nonempty A›
  ⟨[a], by simp⟩

/-- Inclusive finite prefix $x[0, n] = x_0 x_1 \cdots x_n \in A^*$ of length $n + 1$ of an infinite
word $x : \mathbb{N} \to A$. -/
def omegaPrefixInc {A : Type*} (x : ℕ → A) (n : ℕ) : List A :=
  TreeAut.wordPrefix x (n + 1)

/-- Definitional unfolding of `omegaPrefixInc x n` as `TreeAut.wordPrefix x (n + 1)`. -/
theorem omegaPrefixInc_def {A : Type*} (x : ℕ → A) (n : ℕ) :
    omegaPrefixInc x n = TreeAut.wordPrefix x (n + 1) := rfl

/-- The inclusive prefix `omegaPrefixInc x n` has length `n + 1`. -/
@[simp, grind =]
theorem length_omegaPrefixInc {A : Type*} (x : ℕ → A) (n : ℕ) :
    (omegaPrefixInc x n).length = n + 1 :=
  TreeAut.length_wordPrefix x (n + 1)

/-- At `n = 0`, `omegaPrefixInc x 0` is the singleton word `[x 0]`. -/
@[simp, grind =]
theorem omegaPrefixInc_zero {A : Type*} (x : ℕ → A) :
    omegaPrefixInc x 0 = [x 0] := by
  rw [omegaPrefixInc, TreeAut.wordPrefix_succ, TreeAut.wordPrefix_zero, List.nil_append]

/-- At `n + 1`, `omegaPrefixInc x (n + 1)` appends `[x (n + 1)]` to `omegaPrefixInc x n`. -/
@[simp, grind =]
theorem omegaPrefixInc_succ {A : Type*} (x : ℕ → A) (n : ℕ) :
    omegaPrefixInc x (n + 1) = omegaPrefixInc x n ++ [x (n + 1)] :=
  TreeAut.wordPrefix_succ x (n + 1)

/-- Coordinate `i` of `omegaPrefixInc x n` equals `x i` for `i < (omegaPrefixInc x n).length`. -/
@[simp, grind =]
theorem getElem_omegaPrefixInc {A : Type*} (x : ℕ → A) (n i : ℕ)
    (hi : i < (omegaPrefixInc x n).length) :
    (omegaPrefixInc x n)[i] = x i :=
  TreeAut.getElem_wordPrefix x (n + 1) i hi

/-- Every inclusive prefix `omegaPrefixInc x n` is a nonempty finite word. -/
theorem omegaPrefixInc_mem_nonemptyWords {A : Type*} (x : ℕ → A) (n : ℕ) :
    omegaPrefixInc x n ∈ NonemptyWords A := by
  rw [mem_nonemptyWords_iff]
  intro h
  have hlen := congrArg List.length h
  simp at hlen

/-- Space $A^\infty = A^* \cup A^\omega$ of finite words (`List A`) and $\omega$-words (`ℕ → A`)
over an alphabet $A$. -/
inductive WordInf (A : Type u) : Type u
  | finite (w : List A)
  | infinite (x : ℕ → A)

namespace WordInf

variable {A : Type*}

/-- `WordInf A` is inhabited by the empty finite word `.finite []`. -/
instance : Inhabited (WordInf A) := ⟨.finite []⟩

/-- Canonical equivalence between `WordInf A` and the disjoint sum `List A ⊕ (ℕ → A)`. -/
def equivSum (A : Type*) : WordInf A ≃ List A ⊕ (ℕ → A) where
  toFun
    | .finite w => .inl w
    | .infinite x => .inr x
  invFun
    | .inl w => .finite w
    | .inr x => .infinite x
  left_inv w := by cases w <;> rfl
  right_inv s := by cases s <;> rfl

/-- Evaluating `equivSum A` on `.finite w` yields `Sum.inl w`. -/
@[simp, grind =]
theorem equivSum_finite (w : List A) : equivSum A (.finite w) = .inl w := rfl

/-- Evaluating `equivSum A` on `.infinite x` yields `Sum.inr x`. -/
@[simp, grind =]
theorem equivSum_infinite (x : ℕ → A) : equivSum A (.infinite x) = .inr x := rfl

/-- Evaluating `(equivSum A).symm` on `Sum.inl w` yields `.finite w`. -/
@[simp, grind =]
theorem equivSum_symm_inl (w : List A) : (equivSum A).symm (.inl w) = .finite w := rfl

/-- Evaluating `(equivSum A).symm` on `Sum.inr x` yields `.infinite x`. -/
@[simp, grind =]
theorem equivSum_symm_inr (x : ℕ → A) : (equivSum A).symm (.inr x) = .infinite x := rfl

/-- Prepending a finite word $u \in A^*$ to an element of $A^\infty$, acting by `u ++ ·` on finite
words and `TreeAut.prependWord u` on infinite words. -/
def prepend (u : List A) : WordInf A → WordInf A
  | .finite w => .finite (u ++ w)
  | .infinite x => .infinite (TreeAut.prependWord u x)

/-- Definitional characterization of `WordInf.prepend` on finite words. -/
@[simp, grind =]
theorem prepend_finite (u w : List A) : prepend u (.finite w) = .finite (u ++ w) := rfl

/-- Definitional characterization of `WordInf.prepend` on infinite words. -/
@[simp, grind =]
theorem prepend_infinite (u : List A) (x : ℕ → A) :
    prepend u (.infinite x) = .infinite (TreeAut.prependWord u x) := rfl

/-- Prepending the empty word `[]` acts as the identity on `WordInf A`. -/
@[simp, grind =]
theorem prepend_nil (w : WordInf A) : prepend [] w = w := by
  cases w <;> simp

/-- Prepending a concatenated finite word `u ++ v` equals prepending `v` and then `u`. -/
@[simp, grind =]
theorem prepend_append (u v : List A) (w : WordInf A) :
    prepend (u ++ v) w = prepend u (prepend v w) := by
  cases w <;> simp [List.append_assoc]

/-- Finite-prefix relation on `WordInf A`: a finite word `u : List A` is a prefix of `.finite w` iff
`u <+: w`, and a prefix of `.infinite x` iff `TreeAut.wordPrefix x u.length = u`. -/
def HasPrefix (u : List A) : WordInf A → Prop
  | .finite w => u <+: w
  | .infinite x => TreeAut.wordPrefix x u.length = u

/-- `HasPrefix` on `.finite w` reduces to `u <+: w`. -/
@[simp, grind =]
theorem hasPrefix_finite (u w : List A) : HasPrefix u (.finite w) ↔ u <+: w := Iff.rfl

/-- `HasPrefix` on `.infinite x` reduces to `TreeAut.wordPrefix x u.length = u`. -/
@[simp, grind =]
theorem hasPrefix_infinite (u : List A) (x : ℕ → A) :
    HasPrefix u (.infinite x) ↔ TreeAut.wordPrefix x u.length = u := Iff.rfl

/-- The empty word `[]` is a prefix of every element of `WordInf A`. -/
@[simp]
theorem nil_hasPrefix (w : WordInf A) : HasPrefix [] w := by
  cases w <;> simp

private theorem hasPrefix_of_isPrefix {u v : List A} {w : WordInf A} (huv : u <+: v)
    (hvw : HasPrefix v w) : HasPrefix u w := by
  cases w with
  | finite z => exact huv.trans hvw
  | infinite x =>
    obtain ⟨t, rfl⟩ := huv
    have hvw' : TreeAut.wordPrefix x (u.length + t.length) = u ++ t := by
      simpa [HasPrefix, List.length_append] using hvw
    have hadd := TreeAut.wordPrefix_add x u.length t.length
    rw [hvw'] at hadd
    exact List.append_inj_left' hadd.symm (TreeAut.length_wordPrefix _ t.length)

private theorem eq_of_hasPrefix_of_length_eq {u₁ u₂ : List A} {w : WordInf A}
    (h₁ : HasPrefix u₁ w) (h₂ : HasPrefix u₂ w) (hlen : u₁.length = u₂.length) : u₁ = u₂ := by
  cases w with
  | finite z =>
    obtain ⟨t₁, rfl⟩ := h₁
    obtain ⟨t₂, heq⟩ := h₂
    exact (List.append_inj heq.symm hlen).1
  | infinite x =>
    rw [← h₁, ← h₂, hlen]

/-- Set of lengths of common finite prefixes of `x` and `y` in `WordInf A`. -/
def prefixSet (x y : WordInf A) : Set ℕ :=
  {n : ℕ | ∃ u : List A, u.length = n ∧ HasPrefix u x ∧ HasPrefix u y}

/-- Definitional unfolding of `prefixSet x y`. -/
theorem prefixSet_def (x y : WordInf A) :
    prefixSet x y = {n : ℕ | ∃ u : List A, u.length = n ∧ HasPrefix u x ∧ HasPrefix u y} := rfl

/-- Membership characterization for `prefixSet x y`. -/
@[simp, grind =]
theorem mem_prefixSet_iff {x y : WordInf A} {n : ℕ} :
    n ∈ prefixSet x y ↔ ∃ u : List A, u.length = n ∧ HasPrefix u x ∧ HasPrefix u y := Iff.rfl

/-- Length `0` always belongs to `prefixSet x y` via the empty prefix `[]`. -/
theorem zero_mem_prefixSet (x y : WordInf A) : 0 ∈ prefixSet x y :=
  ⟨[], rfl, nil_hasPrefix x, nil_hasPrefix y⟩

/-- The common prefix length set `prefixSet x y` is always nonempty. -/
theorem nonempty_prefixSet (x y : WordInf A) : (prefixSet x y).Nonempty :=
  ⟨0, zero_mem_prefixSet x y⟩

/-- Symmetry of `prefixSet` in its two arguments. -/
theorem prefixSet_comm (x y : WordInf A) : prefixSet x y = prefixSet y x := by
  ext n
  simp only [mem_prefixSet_iff]
  exact ⟨fun ⟨u, hl, hx, hy⟩ ↦ ⟨u, hl, hy, hx⟩, fun ⟨u, hl, hy, hx⟩ ↦ ⟨u, hl, hx, hy⟩⟩

private theorem mem_prefixSet_of_le {x y : WordInf A} {m n : ℕ} (hmn : m ≤ n)
    (hn : n ∈ prefixSet x y) : m ∈ prefixSet x y := by
  obtain ⟨u, rfl, hux, huy⟩ := hn
  refine ⟨u.take m, List.length_take_of_le hmn, ?_, ?_⟩
  · exact hasPrefix_of_isPrefix (List.take_prefix m u) hux
  · exact hasPrefix_of_isPrefix (List.take_prefix m u) huy

private theorem mem_prefixSet_trans {x y z : WordInf A} {n : ℕ}
    (hxy : n ∈ prefixSet x y) (hyz : n ∈ prefixSet y z) : n ∈ prefixSet x z := by
  obtain ⟨u₁, hl₁, hx₁, hy₁⟩ := hxy
  obtain ⟨u₂, hl₂, hy₂, hz₂⟩ := hyz
  obtain rfl := eq_of_hasPrefix_of_length_eq hy₁ hy₂ (hl₁.trans hl₂.symm)
  exact ⟨u₁, hl₁, hx₁, hz₂⟩

/-- Whenever `x ≠ y`, the set `prefixSet x y` of common prefix lengths is bounded above. -/
theorem bddAbove_prefixSet_of_ne {x y : WordInf A} (h : x ≠ y) : BddAbove (prefixSet x y) := by
  cases x with
  | finite w₁ =>
    exact ⟨w₁.length, fun n ⟨u, hl, hu, _⟩ ↦ hl ▸ hu.length_le⟩
  | infinite f =>
    cases y with
    | finite w₂ =>
      exact ⟨w₂.length, fun n ⟨u, hl, _, hu⟩ ↦ hl ▸ hu.length_le⟩
    | infinite g =>
      have hfg : ¬ ∀ k : ℕ, f k = g k := fun hall ↦ h (congrArg infinite (funext hall))
      push Not at hfg
      obtain ⟨k, hk⟩ := hfg
      refine ⟨k, fun n ⟨u, hl, huf, hug⟩ ↦ ?_⟩
      by_contra hlt
      have hkn : k < u.length := by omega
      have hfg' : TreeAut.wordPrefix f u.length = TreeAut.wordPrefix g u.length :=
        huf.trans hug.symm
      have hk' := congrArg (fun l : List A ↦ l[k]?) hfg'
      rw [List.getElem?_eq_getElem (by simpa using hkn),
        List.getElem?_eq_getElem (by simpa using hkn),
        TreeAut.getElem_wordPrefix, TreeAut.getElem_wordPrefix] at hk'
      exact hk (Option.some.inj hk')

/-- Maximum common finite-prefix length of two distinct elements `x ≠ y` in `WordInf A`. -/
noncomputable def maxCommonPrefixLen (x y : WordInf A) (_h : x ≠ y) : ℕ :=
  sSup (prefixSet x y)

/-- Definitional unfolding of `maxCommonPrefixLen x y h` as `sSup (prefixSet x y)`. -/
theorem maxCommonPrefixLen_def (x y : WordInf A) (h : x ≠ y) :
    maxCommonPrefixLen x y h = sSup (prefixSet x y) := rfl

/-- `maxCommonPrefixLen x y h` is the greatest element of `prefixSet x y`. -/
theorem isGreatest_maxCommonPrefixLen {x y : WordInf A} (h : x ≠ y) :
    IsGreatest (prefixSet x y) (maxCommonPrefixLen x y h) :=
  ⟨Nat.sSup_mem (nonempty_prefixSet x y) (bddAbove_prefixSet_of_ne h),
    fun _ hn ↦ le_csSup (bddAbove_prefixSet_of_ne h) hn⟩

/-- `maxCommonPrefixLen x y h` belongs to `prefixSet x y`. -/
theorem maxCommonPrefixLen_mem_prefixSet {x y : WordInf A} (h : x ≠ y) :
    maxCommonPrefixLen x y h ∈ prefixSet x y :=
  (isGreatest_maxCommonPrefixLen h).1

/-- Any common prefix length `n ∈ prefixSet x y` satisfies `n ≤ maxCommonPrefixLen x y h`. -/
theorem le_maxCommonPrefixLen {x y : WordInf A} (h : x ≠ y) {n : ℕ} (hn : n ∈ prefixSet x y) :
    n ≤ maxCommonPrefixLen x y h :=
  (isGreatest_maxCommonPrefixLen h).2 hn

/-- Symmetry of `maxCommonPrefixLen` in `x` and `y`. -/
theorem maxCommonPrefixLen_comm {x y : WordInf A} (h : x ≠ y) :
    maxCommonPrefixLen x y h = maxCommonPrefixLen y x h.symm := by
  simp only [maxCommonPrefixLen, prefixSet_comm]

private theorem min_maxCommonPrefixLen_le {x y z : WordInf A} (hxy : x ≠ y) (hyz : y ≠ z)
    (hxz : x ≠ z) :
    min (maxCommonPrefixLen x y hxy) (maxCommonPrefixLen y z hyz) ≤
      maxCommonPrefixLen x z hxz := by
  refine le_maxCommonPrefixLen hxz (mem_prefixSet_trans (y := y) ?_ ?_)
  · exact mem_prefixSet_of_le (min_le_left _ _) (maxCommonPrefixLen_mem_prefixSet hxy)
  · exact mem_prefixSet_of_le (min_le_right _ _) (maxCommonPrefixLen_mem_prefixSet hyz)

/-- Prefix ultrametric distance on `WordInf A`, equal to `0` when `x = y` and
`2 ^ (-(maxCommonPrefixLen x y h : ℤ))` when `x ≠ y`. -/
noncomputable instance instDist : Dist (WordInf A) where
  dist x y :=
    @dite ℝ (x = y) (Classical.propDecidable (x = y))
      (fun _ ↦ 0) (fun h ↦ (2 : ℝ) ^ (-(maxCommonPrefixLen x y h : ℤ)))

private theorem dist_self_Aux (x : WordInf A) : dist x x = 0 :=
  @dite_eq_left_iff ℝ (x = x) (Classical.propDecidable _) _ _ |>.mpr fun h ↦ (h rfl).elim

/-- Distance between distinct elements `x ≠ y` in `WordInf A` is
`(2 : ℝ) ^ (-(maxCommonPrefixLen x y h : ℤ))`. -/
theorem dist_eq_of_ne {x y : WordInf A} (h : x ≠ y) :
    dist x y = (2 : ℝ) ^ (-(maxCommonPrefixLen x y h : ℤ)) := by
  change @dite ℝ (x = y) (Classical.propDecidable (x = y))
    (fun _ ↦ 0) (fun h' ↦ (2 : ℝ) ^ (-(maxCommonPrefixLen x y h' : ℤ))) = _
  split_ifs with hxy
  · exact (h hxy).elim
  · rfl

private theorem dist_nonneg_Aux (x y : WordInf A) : 0 ≤ dist x y := by
  classical
  rcases eq_or_ne x y with rfl | h
  · rw [dist_self_Aux]
  · rw [dist_eq_of_ne h]
    exact (zpow_pos (by norm_num : (0 : ℝ) < 2) _).le

private theorem dist_comm_Aux (x y : WordInf A) : dist x y = dist y x := by
  classical
  rcases eq_or_ne x y with rfl | h
  · rfl
  · rw [dist_eq_of_ne h, dist_eq_of_ne h.symm, maxCommonPrefixLen_comm]

private theorem dist_triangle_max_Aux (x y z : WordInf A) :
    dist x z ≤ max (dist x y) (dist y z) := by
  classical
  rcases eq_or_ne x z with rfl | hxz
  · rw [dist_self_Aux]
    exact le_max_of_le_left (dist_nonneg_Aux x y)
  rcases eq_or_ne x y with rfl | hxy
  · exact le_max_right _ _
  rcases eq_or_ne y z with rfl | hyz
  · exact le_max_left _ _
  rw [dist_eq_of_ne hxz, dist_eq_of_ne hxy, dist_eq_of_ne hyz]
  have hmin := min_maxCommonPrefixLen_le hxy hyz hxz
  rcases le_total (maxCommonPrefixLen x y hxy) (maxCommonPrefixLen y z hyz) with hle | hle
  · have hle' : maxCommonPrefixLen x y hxy ≤ maxCommonPrefixLen x z hxz := by
      simpa [min_eq_left hle] using hmin
    exact le_max_of_le_left (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
  · have hle' : maxCommonPrefixLen y z hyz ≤ maxCommonPrefixLen x z hxz := by
      simpa [min_eq_right hle] using hmin
    exact le_max_of_le_right (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))

private theorem eq_of_dist_eq_zero_Aux {x y : WordInf A} (h : dist x y = 0) : x = y := by
  classical
  by_contra hne
  rw [dist_eq_of_ne hne] at h
  exact (zpow_pos (by norm_num : (0 : ℝ) < 2) _).ne' h

/-- Canonical prefix ultrametric `MetricSpace` structure on $A^\infty$ (`WordInf A`). -/
noncomputable instance instMetricSpace : MetricSpace (WordInf A) where
  dist_self := by exact dist_self_Aux
  dist_comm := by exact dist_comm_Aux
  dist_triangle x y z := by
    exact (dist_triangle_max_Aux x y z).trans
      (max_le_add_of_nonneg (dist_nonneg_Aux x y) (dist_nonneg_Aux y z))
  eq_of_dist_eq_zero := by exact eq_of_dist_eq_zero_Aux

/-- The prefix metric on `WordInf A` satisfies the strong ultrametric triangle inequality. -/
instance instIsUltrametricDist : IsUltrametricDist (WordInf A) where
  dist_triangle_max := by exact dist_triangle_max_Aux

/-- Maximum common prefix length between `.finite (omegaPrefixInc x n)` and `.infinite x` is
`n + 1`. -/
@[simp, grind =]
theorem maxCommonPrefixLen_finite_omegaPrefixInc (x : ℕ → A) (n : ℕ) :
    maxCommonPrefixLen (.finite (omegaPrefixInc x n)) (.infinite x) (by simp) = n + 1 := by
  apply le_antisymm
  · refine csSup_le (nonempty_prefixSet _ _) fun m ⟨u, hl, hu, _⟩ ↦ ?_
    simpa [hl] using hu.length_le
  · refine le_maxCommonPrefixLen (by simp) ⟨omegaPrefixInc x n, length_omegaPrefixInc x n, ?_, ?_⟩
    · exact List.prefix_rfl
    · simp [omegaPrefixInc]

/-- Exact distance `(2⁻¹ : ℝ) ^ (n + 1)` between `.finite (omegaPrefixInc x n)` and `.infinite x`
in `WordInf A`. -/
theorem dist_finite_omegaPrefixInc (x : ℕ → A) (n : ℕ) :
    dist (finite (omegaPrefixInc x n)) (infinite x) = (2⁻¹ : ℝ) ^ (n + 1) := by
  rw [dist_eq_of_ne (by simp), maxCommonPrefixLen_finite_omegaPrefixInc, zpow_neg, zpow_natCast,
    inv_pow]

/-- In `WordInf A`, the inclusive finite prefixes `.finite (omegaPrefixInc x n)` converge to
`.infinite x` as `n → ∞`. -/
theorem tendsto_finite_omegaPrefixInc (x : ℕ → A) :
    Filter.Tendsto (fun n : ℕ ↦ finite (omegaPrefixInc x n))
      Filter.atTop (nhds (infinite x)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [dist_finite_omegaPrefixInc]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
    (Filter.tendsto_add_atTop_nat 1)

end WordInf

end WordsAndBoundary

/-! ### 2. Mealy Machines, Arrows, Invertibility, and Inverse Machine $\mathcal{M}^{-1}$ -/

/-- A Mealy machine $\mathcal{M} = \langle Q, A, \circ, * \rangle$ with finite nonempty state set
$Q$, finite nonempty alphabet $A$, state transition function $\circ : Q \to A \to Q$, and output
function $* : Q \to A \to A$. -/
@[ext]
structure MealyMachine (Q A : Type*) [Finite Q] [Nonempty Q] [Finite A] [Nonempty A] where
  /-- Transition function $(q, a) \mapsto q \circ a \in Q$. -/
  step : Q → A → Q
  /-- Output function $(q, a) \mapsto q * a \in A$. -/
  out : Q → A → A

namespace MealyMachine

/-- Identity Mealy machine fixing every state and outputting every input letter unchanged. -/
def idMachine (Q A : Type*) [Finite Q] [Nonempty Q] [Finite A] [Nonempty A] :
    MealyMachine Q A where
  step q _ := q
  out _ a := a

section BasicAndInverse

variable {Q A : Type*} [Finite Q] [Nonempty Q] [Finite A] [Nonempty A]

/-- `MealyMachine Q A` is inhabited by `idMachine Q A`. -/
instance : Inhabited (MealyMachine Q A) := ⟨idMachine Q A⟩

/-- Transition arrow $q_1 \xrightarrow{a/b} q_2$ in a Mealy machine $M$, meaning
`M.step q₁ a = q₂` and `M.out q₁ a = b`. -/
def HasArrow (M : MealyMachine Q A) (q₁ : Q) (a b : A) (q₂ : Q) : Prop :=
  M.step q₁ a = q₂ ∧ M.out q₁ a = b

/-- Definitional unfolding of `M.HasArrow q₁ a b q₂`. -/
theorem hasArrow_def (M : MealyMachine Q A) (q₁ : Q) (a b : A) (q₂ : Q) :
    M.HasArrow q₁ a b q₂ = (M.step q₁ a = q₂ ∧ M.out q₁ a = b) := rfl

/-- Characterization of the arrow relation `M.HasArrow q₁ a b q₂`. -/
@[simp, grind =]
theorem hasArrow_iff {M : MealyMachine Q A} {q₁ : Q} {a b : A} {q₂ : Q} :
    M.HasArrow q₁ a b q₂ ↔ M.step q₁ a = q₂ ∧ M.out q₁ a = b := Iff.rfl

/-- A Mealy machine $M$ is invertible if for every state $q \in Q$, the output map `M.out q` is a
bijection of $A$. -/
def IsInvertible (M : MealyMachine Q A) : Prop :=
  ∀ q : Q, Function.Bijective (M.out q)

/-- Definitional unfolding of `M.IsInvertible`. -/
theorem isInvertible_def (M : MealyMachine Q A) :
    M.IsInvertible = ∀ q : Q, Function.Bijective (M.out q) := rfl

/-- Characterization of `M.IsInvertible` as statewise bijectivity of `M.out`. -/
@[simp, grind =]
theorem isInvertible_iff {M : MealyMachine Q A} :
    M.IsInvertible ↔ ∀ q : Q, Function.Bijective (M.out q) := Iff.rfl

/-- The identity Mealy machine `idMachine Q A` is invertible. -/
theorem isInvertible_idMachine : (idMachine Q A).IsInvertible :=
  fun _ ↦ Function.bijective_id

/-- Output permutation of $A$ at state $q$ of an invertible Mealy machine $M$. -/
noncomputable def outPerm (M : MealyMachine Q A) (hM : M.IsInvertible) (q : Q) :
    Equiv.Perm A :=
  Equiv.ofBijective (M.out q) (hM q)

/-- Evaluating `M.outPerm hM q` at `a` equals `M.out q a`. -/
@[simp, grind =]
theorem outPerm_apply (M : MealyMachine Q A) (hM : M.IsInvertible) (q : Q) (a : A) :
    M.outPerm hM q a = M.out q a := rfl

/-- Inverse Mealy machine $\mathcal{M}^{-1}$ obtained by switching input $a$ and output $b$ on
every arrow $q_1 \xrightarrow{a/b} q_2$ of an invertible Mealy machine $M$. -/
noncomputable def invMachine (M : MealyMachine Q A) (hM : M.IsInvertible) :
    MealyMachine Q A where
  step q b := M.step q ((M.outPerm hM q).symm b)
  out q b := (M.outPerm hM q).symm b

/-- Definitional unfolding of `M.invMachine hM`. -/
theorem invMachine_def (M : MealyMachine Q A) (hM : M.IsInvertible) :
    M.invMachine hM =
      ⟨fun q b ↦ M.step q ((M.outPerm hM q).symm b), fun q b ↦ (M.outPerm hM q).symm b⟩ := rfl

/-- Left inverse law for single-letter outputs of `M.invMachine hM`. -/
@[simp, grind =]
theorem invMachine_out_out (M : MealyMachine Q A) (hM : M.IsInvertible) (q : Q) (a : A) :
    (M.invMachine hM).out q (M.out q a) = a :=
  (M.outPerm hM q).symm_apply_apply a

/-- Right inverse law for single-letter outputs of `M.invMachine hM`. -/
@[simp, grind =]
theorem out_invMachine_out (M : MealyMachine Q A) (hM : M.IsInvertible) (q : Q) (b : A) :
    M.out q ((M.invMachine hM).out q b) = b :=
  (M.outPerm hM q).apply_symm_apply b

/-- Stepping `M.invMachine hM` from `q` on `M.out q a` reaches `M.step q a`. -/
@[simp, grind =]
theorem invMachine_step_out (M : MealyMachine Q A) (hM : M.IsInvertible) (q : Q) (a : A) :
    (M.invMachine hM).step q (M.out q a) = M.step q a :=
  congrArg (M.step q) (M.invMachine_out_out hM q a)

/-- Stepping `M` from `q` on `(M.invMachine hM).out q b` equals `(M.invMachine hM).step q b`. -/
theorem step_invMachine_out (M : MealyMachine Q A) (hM : M.IsInvertible) (q : Q) (b : A) :
    M.step q ((M.invMachine hM).out q b) = (M.invMachine hM).step q b := rfl

/-- Every state output map of `M.invMachine hM` is bijective. -/
@[simp]
theorem bijective_invMachine_out (M : MealyMachine Q A) (hM : M.IsInvertible) (q : Q) :
    Function.Bijective ((M.invMachine hM).out q) :=
  (M.outPerm hM q).symm.bijective

/-- The inverse machine `M.invMachine hM` of an invertible Mealy machine is invertible. -/
theorem isInvertible_invMachine (M : MealyMachine Q A) (hM : M.IsInvertible) :
    (M.invMachine hM).IsInvertible :=
  M.bijective_invMachine_out hM

/-- Inverting an invertible Mealy machine twice recovers the original machine. -/
@[simp, grind =]
theorem invMachine_invMachine (M : MealyMachine Q A) (hM : M.IsInvertible) :
    (M.invMachine hM).invMachine (M.isInvertible_invMachine hM) = M := by
  have hout : ∀ (q : Q) (a : A),
      ((M.invMachine hM).invMachine (M.isInvertible_invMachine hM)).out q a = M.out q a := by
    intro q a
    apply (M.bijective_invMachine_out hM q).1
    rw [out_invMachine_out, invMachine_out_out]
  ext q a
  · rw [← step_invMachine_out (M.invMachine hM) (M.isInvertible_invMachine hM) q a, hout,
      invMachine_step_out]
  · exact hout q a

/-- Arrow-switching equivalence: $\mathcal{M}^{-1}$ has arrow $q_1 \xrightarrow{b/a} q_2$ iff
$\mathcal{M}$ has arrow $q_1 \xrightarrow{a/b} q_2$. -/
@[grind =]
theorem hasArrow_invMachine_iff (M : MealyMachine Q A) (hM : M.IsInvertible)
    (q₁ : Q) (a b : A) (q₂ : Q) :
    (M.invMachine hM).HasArrow q₁ b a q₂ ↔ M.HasArrow q₁ a b q₂ := by
  simp only [hasArrow_iff]
  refine ⟨fun ⟨hs, ho⟩ ↦ ?_, fun ⟨hs, ho⟩ ↦ ?_⟩
  · have hb : M.out q₁ a = b := by rw [← ho, out_invMachine_out]
    exact ⟨by rwa [← hb, invMachine_step_out] at hs, hb⟩
  · subst ho hs
    exact ⟨invMachine_step_out M hM q₁ a, invMachine_out_out M hM q₁ a⟩

/-! ### 3. Extensions of $\circ$ and $*$ to $Q \times A^*$ and $Q \times A^\infty$ -/

/-- Extension of the transition map $\circ$ to $Q \times A^*$. -/
def stepWord (M : MealyMachine Q A) : Q → List A → Q
  | q, [] => q
  | q, a :: u => M.stepWord (M.step q a) u

/-- Transitioning along the empty word `[]` leaves the state unchanged: $q \circ \lambda = q$. -/
@[simp, grind =]
theorem stepWord_nil (M : MealyMachine Q A) (q : Q) : M.stepWord q [] = q := rfl

/-- Transitioning along `a :: u` steps through `a` and continues along `u`. -/
@[simp, grind =]
theorem stepWord_cons (M : MealyMachine Q A) (q : Q) (a : A) (u : List A) :
    M.stepWord q (a :: u) = M.stepWord (M.step q a) u := rfl

/-- Transitioning along a singleton word `[a]` equals `M.step q a`. -/
@[grind =]
theorem stepWord_singleton (M : MealyMachine Q A) (q : Q) (a : A) :
    M.stepWord q [a] = M.step q a := rfl

/-- Transitioning along a concatenated word `u ++ v` steps along `u` and then along `v`. -/
@[simp, grind =]
theorem stepWord_append (M : MealyMachine Q A) (q : Q) (u v : List A) :
    M.stepWord q (u ++ v) = M.stepWord (M.stepWord q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih => exact ih (M.step q a)

/-- Right-concatenation recurrence for `stepWord`: $q \circ (u a) = (q \circ u) \circ a$. -/
@[grind =]
theorem stepWord_concat (M : MealyMachine Q A) (q : Q) (u : List A) (a : A) :
    M.stepWord q (u ++ [a]) = M.step (M.stepWord q u) a := by
  simp

/-- Extension of the output map $*$ to $Q \times A^*$. -/
def evalWord (M : MealyMachine Q A) : Q → List A → List A
  | _, [] => []
  | q, a :: u => M.out q a :: M.evalWord (M.step q a) u

/-- Evaluating $*$ on the empty word yields the empty word: $q * \lambda = \lambda$. -/
@[simp, grind =]
theorem evalWord_nil (M : MealyMachine Q A) (q : Q) : M.evalWord q [] = [] := rfl

/-- Evaluating $*$ on `a :: u` emits `M.out q a` followed by `M.evalWord (M.step q a) u`. -/
@[simp, grind =]
theorem evalWord_cons (M : MealyMachine Q A) (q : Q) (a : A) (u : List A) :
    M.evalWord q (a :: u) = M.out q a :: M.evalWord (M.step q a) u := rfl

/-- Evaluating $*$ on `[a]` yields `[M.out q a]`. -/
@[grind =]
theorem evalWord_singleton (M : MealyMachine Q A) (q : Q) (a : A) :
    M.evalWord q [a] = [M.out q a] := rfl

/-- Evaluating $*$ on `u ++ v` concatenates `M.evalWord q u` with
`M.evalWord (M.stepWord q u) v`. -/
@[simp, grind =]
theorem evalWord_append (M : MealyMachine Q A) (q : Q) (u v : List A) :
    M.evalWord q (u ++ v) = M.evalWord q u ++ M.evalWord (M.stepWord q u) v := by
  induction u generalizing q with
  | nil => simp
  | cons a u ih => simp [ih]

/-- Right-concatenation recurrence for `evalWord`:
$q * (u a) = (q * u) \# ((q \circ u) * a)$. -/
@[grind =]
theorem evalWord_concat (M : MealyMachine Q A) (q : Q) (u : List A) (a : A) :
    M.evalWord q (u ++ [a]) = M.evalWord q u ++ [M.out (M.stepWord q u) a] := by
  simp

/-- Finite-word transduction `M.evalWord q` preserves word length. -/
@[simp, grind =]
theorem length_evalWord (M : MealyMachine Q A) (q : Q) (u : List A) :
    (M.evalWord q u).length = u.length := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih => simp [ih]

/-- `M.evalWord q u` is empty iff `u` is empty. -/
@[simp, grind =]
theorem evalWord_eq_nil_iff (M : MealyMachine Q A) (q : Q) {u : List A} :
    M.evalWord q u = [] ↔ u = [] := by
  rw [← List.length_eq_zero_iff, length_evalWord, List.length_eq_zero_iff]

/-- Running `M.invMachine hM` from `q` along `M.evalWord q u` reaches `M.stepWord q u`. -/
@[simp, grind =]
theorem invMachine_stepWord_evalWord (M : MealyMachine Q A) (hM : M.IsInvertible)
    (q : Q) (u : List A) :
    (M.invMachine hM).stepWord q (M.evalWord q u) = M.stepWord q u := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih => simp [ih]

/-- Left inverse law for finite-word transduction under `M.invMachine hM`. -/
@[simp, grind =]
theorem invMachine_evalWord_evalWord (M : MealyMachine Q A) (hM : M.IsInvertible)
    (q : Q) (u : List A) :
    (M.invMachine hM).evalWord q (M.evalWord q u) = u := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih => simp [ih]

/-- Right inverse law for finite-word transduction under `M.invMachine hM`. -/
@[simp, grind =]
theorem evalWord_invMachine_evalWord (M : MealyMachine Q A) (hM : M.IsInvertible)
    (q : Q) (u : List A) :
    M.evalWord q ((M.invMachine hM).evalWord q u) = u := by
  induction u generalizing q with
  | nil => rfl
  | cons b u ih => simp [step_invMachine_out, ih]

/-- Extension of the output map $*$ to infinite words $Q \times A^\omega$, emitting
`M.out (M.stepWord q (TreeAut.wordPrefix x n)) (x n)` at coordinate `n`. -/
def evalInf (M : MealyMachine Q A) (q : Q) (x : ℕ → A) : ℕ → A :=
  fun n ↦ M.out (M.stepWord q (TreeAut.wordPrefix x n)) (x n)

/-- Definitional unfolding of `M.evalInf q x`. -/
theorem evalInf_def (M : MealyMachine Q A) (q : Q) (x : ℕ → A) :
    M.evalInf q x = fun n ↦ M.out (M.stepWord q (TreeAut.wordPrefix x n)) (x n) := rfl

/-- Coordinatewise evaluation of `M.evalInf q x` at index `n`. -/
@[simp, grind =]
theorem evalInf_apply (M : MealyMachine Q A) (q : Q) (x : ℕ → A) (n : ℕ) :
    M.evalInf q x n = M.out (M.stepWord q (TreeAut.wordPrefix x n)) (x n) := rfl

/-- Length-`n` prefix of `M.evalInf q x` equals `M.evalWord q (TreeAut.wordPrefix x n)`. -/
@[simp, grind =]
theorem wordPrefix_evalInf (M : MealyMachine Q A) (q : Q) (x : ℕ → A) (n : ℕ) :
    TreeAut.wordPrefix (M.evalInf q x) n = M.evalWord q (TreeAut.wordPrefix x n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [TreeAut.wordPrefix_succ, TreeAut.wordPrefix_succ, ih, evalWord_append, evalWord_cons,
      evalWord_nil, evalInf_apply]

/-- Inclusive prefix `(q * x)[0, n]` equals `q * (x[0, n])`. -/
@[simp, grind =]
theorem omegaPrefixInc_evalInf (M : MealyMachine Q A) (q : Q) (x : ℕ → A) (n : ℕ) :
    omegaPrefixInc (M.evalInf q x) n = M.evalWord q (omegaPrefixInc x n) :=
  M.wordPrefix_evalInf q x (n + 1)

private theorem wordPrefix_prependWord_singleton {B : Type*} (a : B) (x : ℕ → B) (k : ℕ) :
    TreeAut.wordPrefix (TreeAut.prependWord [a] x) (k + 1) = a :: TreeAut.wordPrefix x k := by
  induction k with
  | zero =>
    rw [TreeAut.wordPrefix_succ, TreeAut.wordPrefix_zero, List.nil_append,
      TreeAut.prependWord_cons_zero, TreeAut.wordPrefix_zero]
  | succ k ih =>
    rw [TreeAut.wordPrefix_succ, ih, TreeAut.prependWord_cons_succ, TreeAut.prependWord_nil,
      TreeAut.wordPrefix_succ, List.cons_append]

/-- Evaluating `M.evalInf q` on a prepended infinite word `TreeAut.prependWord u x` emits
`M.evalWord q u` followed by `M.evalInf (M.stepWord q u) x`. -/
@[simp, grind =]
theorem evalInf_prependWord (M : MealyMachine Q A) (q : Q) (u : List A) (x : ℕ → A) :
    M.evalInf q (TreeAut.prependWord u x) =
      TreeAut.prependWord (M.evalWord q u) (M.evalInf (M.stepWord q u) x) := by
  have hsingle : ∀ (s : Q) (a : A) (y : ℕ → A),
      M.evalInf s (TreeAut.prependWord [a] y) =
        TreeAut.prependWord [M.out s a] (M.evalInf (M.step s a) y) := by
    intro s a y
    funext k
    cases k with
    | zero => rfl
    | succ k =>
      rw [evalInf_apply, wordPrefix_prependWord_singleton, stepWord_cons,
        TreeAut.prependWord_cons_succ, TreeAut.prependWord_cons_succ,
        TreeAut.prependWord_nil, TreeAut.prependWord_nil, evalInf_apply]
  induction u generalizing q with
  | nil => simp
  | cons a u ih =>
    change M.evalInf q (TreeAut.prependWord ([a] ++ u) x) = _
    rw [TreeAut.prependWord_append, hsingle, ih, ← TreeAut.prependWord_append, evalWord_cons,
      stepWord_cons]
    rfl

/-- Single-letter step decomposition of `M.evalInf q` on `TreeAut.prependWord (a :: u) x`. -/
@[grind =]
theorem evalInf_cons (M : MealyMachine Q A) (q : Q) (a : A) (u : List A) (x : ℕ → A) :
    M.evalInf q (TreeAut.prependWord (a :: u) x) =
      TreeAut.prependWord [M.out q a] (M.evalInf (M.step q a) (TreeAut.prependWord u x)) := by
  change M.evalInf q (TreeAut.prependWord ([a] ++ u) x) = _
  rw [TreeAut.prependWord_append, evalInf_prependWord, evalWord_cons, evalWord_nil, stepWord_cons,
    stepWord_nil]

/-- Left inverse law for infinite-word transduction under `M.invMachine hM`. -/
@[simp, grind =]
theorem invMachine_evalInf_evalInf (M : MealyMachine Q A) (hM : M.IsInvertible)
    (q : Q) (x : ℕ → A) :
    (M.invMachine hM).evalInf q (M.evalInf q x) = x :=
  TreeAut.eq_of_forall_wordPrefix_eq fun n ↦ by simp

/-- Right inverse law for infinite-word transduction under `M.invMachine hM`. -/
@[simp, grind =]
theorem evalInf_invMachine_evalInf (M : MealyMachine Q A) (hM : M.IsInvertible)
    (q : Q) (x : ℕ → A) :
    M.evalInf q ((M.invMachine hM).evalInf q x) = x :=
  TreeAut.eq_of_forall_wordPrefix_eq fun n ↦ by simp

/-- Extension of the output map $*$ to $Q \times A^\infty$ (`WordInf A`). -/
def evalWordInf (M : MealyMachine Q A) (q : Q) : WordInf A → WordInf A
  | .finite u => .finite (M.evalWord q u)
  | .infinite x => .infinite (M.evalInf q x)

/-- Evaluation of `M.evalWordInf q` on `.finite u`. -/
@[simp, grind =]
theorem evalWordInf_finite (M : MealyMachine Q A) (q : Q) (u : List A) :
    M.evalWordInf q (.finite u) = .finite (M.evalWord q u) := rfl

/-- Evaluation of `M.evalWordInf q` on `.infinite x`. -/
@[simp, grind =]
theorem evalWordInf_infinite (M : MealyMachine Q A) (q : Q) (x : ℕ → A) :
    M.evalWordInf q (.infinite x) = .infinite (M.evalInf q x) := rfl

/-- Compatibility of `M.evalWordInf q` with `WordInf.prepend`. -/
@[simp, grind =]
theorem evalWordInf_prepend (M : MealyMachine Q A) (q : Q) (u : List A) (w : WordInf A) :
    M.evalWordInf q (WordInf.prepend u w) =
      WordInf.prepend (M.evalWord q u) (M.evalWordInf (M.stepWord q u) w) := by
  cases w <;> simp

/-- Left inverse law for `evalWordInf` under `M.invMachine hM`. -/
@[simp, grind =]
theorem invMachine_evalWordInf_evalWordInf (M : MealyMachine Q A) (hM : M.IsInvertible)
    (q : Q) (w : WordInf A) :
    (M.invMachine hM).evalWordInf q (M.evalWordInf q w) = w := by
  cases w <;> simp

/-- Right inverse law for `evalWordInf` under `M.invMachine hM`. -/
@[simp, grind =]
theorem evalWordInf_invMachine_evalWordInf (M : MealyMachine Q A) (hM : M.IsInvertible)
    (q : Q) (w : WordInf A) :
    M.evalWordInf q ((M.invMachine hM).evalWordInf q w) = w := by
  cases w <;> simp

/-- Topological limit formula $q * x = \lim_{n \to \infty} q * x[0, n]$ in the prefix ultrametric
space $A^\infty$ (`WordInf A`). -/
theorem tendsto_finite_evalWord_omegaPrefixInc (M : MealyMachine Q A) (q : Q) (x : ℕ → A) :
    Filter.Tendsto (fun n : ℕ ↦ WordInf.finite (M.evalWord q (omegaPrefixInc x n)))
      Filter.atTop (nhds (WordInf.infinite (M.evalInf q x))) := by
  simp_rw [← omegaPrefixInc_evalInf]
  exact WordInf.tendsto_finite_omegaPrefixInc (M.evalInf q x)

end BasicAndInverse

/-! ### 4. Sequential Composition, Machine Semigroup, Machine Group, and `TreeAut` Bridges -/

section CompositionAndBisimulation

variable {Q₁ Q₂ A : Type*} [Finite Q₁] [Nonempty Q₁] [Finite Q₂] [Nonempty Q₂]
  [Finite A] [Nonempty A]

/-- Postfix sequential composition $M_1 \leadsto M_2$ of two Mealy machines over $A$ on state set
$Q_1 \times Q_2$, feeding the output of $M_1$ into the input of $M_2$. -/
def seqComp (M₁ : MealyMachine Q₁ A) (M₂ : MealyMachine Q₂ A) :
    MealyMachine (Q₁ × Q₂) A where
  step p a := (M₁.step p.1 a, M₂.step p.2 (M₁.out p.1 a))
  out p a := M₂.out p.2 (M₁.out p.1 a)

/-- Definitional unfolding of `M₁.seqComp M₂`. -/
theorem seqComp_def (M₁ : MealyMachine Q₁ A) (M₂ : MealyMachine Q₂ A) :
    M₁.seqComp M₂ =
      ⟨fun p a ↦ (M₁.step p.1 a, M₂.step p.2 (M₁.out p.1 a)),
        fun p a ↦ M₂.out p.2 (M₁.out p.1 a)⟩ := rfl

/-- Single-letter state transition of `M₁.seqComp M₂` at `(q₁, q₂)` and `a`. -/
@[simp, grind =]
theorem step_seqComp (M₁ : MealyMachine Q₁ A) (M₂ : MealyMachine Q₂ A)
    (q₁ : Q₁) (q₂ : Q₂) (a : A) :
    (M₁.seqComp M₂).step (q₁, q₂) a = (M₁.step q₁ a, M₂.step q₂ (M₁.out q₁ a)) := rfl

/-- Single-letter output of `M₁.seqComp M₂` at `(q₁, q₂)` and `a`. -/
@[simp, grind =]
theorem out_seqComp (M₁ : MealyMachine Q₁ A) (M₂ : MealyMachine Q₂ A)
    (q₁ : Q₁) (q₂ : Q₂) (a : A) :
    (M₁.seqComp M₂).out (q₁, q₂) a = M₂.out q₂ (M₁.out q₁ a) := rfl

/-- Multi-letter transition of `M₁.seqComp M₂` from `(q₁, q₂)` along `u`. -/
@[simp, grind =]
theorem stepWord_seqComp (M₁ : MealyMachine Q₁ A) (M₂ : MealyMachine Q₂ A)
    (q₁ : Q₁) (q₂ : Q₂) (u : List A) :
    (M₁.seqComp M₂).stepWord (q₁, q₂) u =
      (M₁.stepWord q₁ u, M₂.stepWord q₂ (M₁.evalWord q₁ u)) := by
  induction u generalizing q₁ q₂ with
  | nil => rfl
  | cons a u ih => simp [ih]

/-- Finite-word transduction of `M₁.seqComp M₂` from `(q₁, q₂)` equals sequential evaluation
`M₂.evalWord q₂ (M₁.evalWord q₁ u)`. -/
@[simp, grind =]
theorem evalWord_seqComp (M₁ : MealyMachine Q₁ A) (M₂ : MealyMachine Q₂ A)
    (q₁ : Q₁) (q₂ : Q₂) (u : List A) :
    (M₁.seqComp M₂).evalWord (q₁, q₂) u = M₂.evalWord q₂ (M₁.evalWord q₁ u) := by
  induction u generalizing q₁ q₂ with
  | nil => rfl
  | cons a u ih => simp [ih]

/-- Infinite-word transduction of `M₁.seqComp M₂` from `(q₁, q₂)` equals sequential evaluation
`M₂.evalInf q₂ (M₁.evalInf q₁ x)`. -/
@[simp, grind =]
theorem evalInf_seqComp (M₁ : MealyMachine Q₁ A) (M₂ : MealyMachine Q₂ A)
    (q₁ : Q₁) (q₂ : Q₂) (x : ℕ → A) :
    (M₁.seqComp M₂).evalInf (q₁, q₂) x = M₂.evalInf q₂ (M₁.evalInf q₁ x) :=
  TreeAut.eq_of_forall_wordPrefix_eq fun n ↦ by simp

/-- Transduction on $A^\infty$ of `M₁.seqComp M₂` from `(q₁, q₂)` equals sequential evaluation
`M₂.evalWordInf q₂ (M₁.evalWordInf q₁ w)`. -/
@[simp, grind =]
theorem evalWordInf_seqComp (M₁ : MealyMachine Q₁ A) (M₂ : MealyMachine Q₂ A)
    (q₁ : Q₁) (q₂ : Q₂) (w : WordInf A) :
    (M₁.seqComp M₂).evalWordInf (q₁, q₂) w = M₂.evalWordInf q₂ (M₁.evalWordInf q₁ w) := by
  cases w <;> simp

/-- Sequential composition of two invertible Mealy machines is invertible. -/
theorem IsInvertible.seqComp {M₁ : MealyMachine Q₁ A} {M₂ : MealyMachine Q₂ A}
    (h₁ : M₁.IsInvertible) (h₂ : M₂.IsInvertible) :
    (M₁.seqComp M₂).IsInvertible :=
  fun p ↦ (h₂ p.2).comp (h₁ p.1)

/-- Bisimulation principle for finite-word runs: any state relation `R : Q₁ → Q₂ → Prop` preserved
by single-letter transitions and outputs is preserved along `stepWord` and identifies `evalWord`. -/
theorem stepWord_rel_and_evalWord_eq_of_rel {M₁ : MealyMachine Q₁ A} {M₂ : MealyMachine Q₂ A}
    (R : Q₁ → Q₂ → Prop)
    (hstep : ∀ q₁ q₂, R q₁ q₂ → ∀ a : A, R (M₁.step q₁ a) (M₂.step q₂ a))
    (hout : ∀ q₁ q₂, R q₁ q₂ → ∀ a : A, M₁.out q₁ a = M₂.out q₂ a)
    {q₁ : Q₁} {q₂ : Q₂} (hq : R q₁ q₂) (u : List A) :
    R (M₁.stepWord q₁ u) (M₂.stepWord q₂ u) ∧ M₁.evalWord q₁ u = M₂.evalWord q₂ u := by
  induction u generalizing q₁ q₂ with
  | nil => exact ⟨hq, rfl⟩
  | cons a u ih =>
    obtain ⟨hs, he⟩ := ih (hstep q₁ q₂ hq a)
    exact ⟨hs, congrArg₂ List.cons (hout q₁ q₂ hq a) he⟩

/-- Bisimulation equality for infinite-word transduction `evalInf`. -/
theorem evalInf_eq_of_rel {M₁ : MealyMachine Q₁ A} {M₂ : MealyMachine Q₂ A}
    (R : Q₁ → Q₂ → Prop)
    (hstep : ∀ q₁ q₂, R q₁ q₂ → ∀ a : A, R (M₁.step q₁ a) (M₂.step q₂ a))
    (hout : ∀ q₁ q₂, R q₁ q₂ → ∀ a : A, M₁.out q₁ a = M₂.out q₂ a)
    {q₁ : Q₁} {q₂ : Q₂} (hq : R q₁ q₂) (x : ℕ → A) :
    M₁.evalInf q₁ x = M₂.evalInf q₂ x :=
  TreeAut.eq_of_forall_wordPrefix_eq fun n ↦ by
    rw [wordPrefix_evalInf, wordPrefix_evalInf,
      (stepWord_rel_and_evalWord_eq_of_rel R hstep hout hq (TreeAut.wordPrefix x n)).2]

/-- Bisimulation equality for $A^\infty$ transduction `evalWordInf`. -/
theorem evalWordInf_eq_of_rel {M₁ : MealyMachine Q₁ A} {M₂ : MealyMachine Q₂ A}
    (R : Q₁ → Q₂ → Prop)
    (hstep : ∀ q₁ q₂, R q₁ q₂ → ∀ a : A, R (M₁.step q₁ a) (M₂.step q₂ a))
    (hout : ∀ q₁ q₂, R q₁ q₂ → ∀ a : A, M₁.out q₁ a = M₂.out q₂ a)
    {q₁ : Q₁} {q₂ : Q₂} (hq : R q₁ q₂) (w : WordInf A) :
    M₁.evalWordInf q₁ w = M₂.evalWordInf q₂ w := by
  cases w with
  | finite u => simp [(stepWord_rel_and_evalWord_eq_of_rel R hstep hout hq u).2]
  | infinite x => simp [evalInf_eq_of_rel R hstep hout hq x]

end CompositionAndBisimulation

section OppositeEvalHelpers

variable {A : Type*}

/-- Postfix multiplication on `(Function.End (WordInf A))ᵐᵒᵖ` evaluates left-to-right:
`(f₁ * f₂).unop w = f₂.unop (f₁.unop w)`. -/
@[simp, grind =]
theorem unop_mul_end_apply (f₁ f₂ : (Function.End (WordInf A))ᵐᵒᵖ) (w : WordInf A) :
    (f₁ * f₂).unop w = f₂.unop (f₁.unop w) := rfl

/-- Identity element of `(Equiv.Perm (WordInf A))ᵐᵒᵖ` fixes every `w : WordInf A`. -/
@[simp, grind =]
theorem unop_one_apply (w : WordInf A) :
    (1 : (Equiv.Perm (WordInf A))ᵐᵒᵖ).unop w = w := rfl

/-- Postfix product in `(Equiv.Perm (WordInf A))ᵐᵒᵖ` evaluates left-to-right:
`(g₁ * g₂).unop w = g₂.unop (g₁.unop w)`. -/
@[simp, grind =]
theorem unop_mul_apply (g₁ g₂ : (Equiv.Perm (WordInf A))ᵐᵒᵖ) (w : WordInf A) :
    (g₁ * g₂).unop w = g₂.unop (g₁.unop w) := rfl

/-- Zero power in `(Equiv.Perm (WordInf A))ᵐᵒᵖ` fixes every `w : WordInf A`. -/
@[grind =]
theorem unop_pow_zero_apply (g : (Equiv.Perm (WordInf A))ᵐᵒᵖ) (w : WordInf A) :
    (g ^ 0).unop w = w := rfl

/-- Successor power in `(Equiv.Perm (WordInf A))ᵐᵒᵖ` applies `g` after `g ^ n`:
`(g ^ (n + 1)).unop w = g.unop ((g ^ n).unop w)`. -/
@[grind =]
theorem unop_pow_succ_apply (g : (Equiv.Perm (WordInf A))ᵐᵒᵖ) (n : ℕ) (w : WordInf A) :
    (g ^ (n + 1)).unop w = g.unop ((g ^ n).unop w) := by
  rw [pow_succ, unop_mul_apply]

/-- Action of a rooted tree automorphism `t : TreeAut A` on $A^\infty$ (`WordInf A`), acting via
`t` on `.finite u` and via boundary scalar multiplication `t • x` on `.infinite x`. -/
def wordInfPermOfTreeAut (t : TreeAut A) : Equiv.Perm (WordInf A) where
  toFun
    | .finite u => .finite (t u)
    | .infinite x => .infinite (t • x)
  invFun
    | .finite u => .finite (t⁻¹ u)
    | .infinite x => .infinite (t⁻¹ • x)
  left_inv w := by cases w <;> simp
  right_inv w := by cases w <;> simp

/-- Group homomorphism `(TreeAut A)ᵐᵒᵖ →* (Equiv.Perm (WordInf A))ᵐᵒᵖ` embedding opposite tree
automorphisms into opposite permutations of $A^\infty$. -/
def treeAutOpToWordInfPermOp : (TreeAut A)ᵐᵒᵖ →* (Equiv.Perm (WordInf A))ᵐᵒᵖ where
  toFun z := MulOpposite.op (wordInfPermOfTreeAut z.unop)
  map_one' := by
    exact MulOpposite.unop_injective <| Equiv.ext fun w ↦ by
      cases w <;> simp [wordInfPermOfTreeAut]
  map_mul' z₁ z₂ := by
    exact MulOpposite.unop_injective <| Equiv.ext fun w ↦ by
      cases w <;> simp [wordInfPermOfTreeAut, mul_smul]

private theorem treeAutOpToWordInfPermOp_injective :
    Function.Injective (treeAutOpToWordInfPermOp (A := A)) := by
  intro z₁ z₂ h
  apply MulOpposite.unop_injective
  ext1 u
  have hu := Equiv.congr_fun (congrArg MulOpposite.unop h) (.finite u)
  simpa [treeAutOpToWordInfPermOp, wordInfPermOfTreeAut] using hu

end OppositeEvalHelpers

section SemigroupAndGroup

variable {Q Q₁ Q₂ A : Type*} [Finite Q] [Nonempty Q] [Finite Q₁] [Nonempty Q₁]
  [Finite Q₂] [Nonempty Q₂] [Finite A] [Nonempty A]

/-- Postfix state map $\bar{q} \in \mathrm{End}(A^\infty)^{\mathrm{op}}$ induced by state $q$ of a
Mealy machine $M$. -/
def stateEnd (M : MealyMachine Q A) (q : Q) : (Function.End (WordInf A))ᵐᵒᵖ :=
  MulOpposite.op (M.evalWordInf q)

/-- Definitional unfolding of `M.stateEnd q`. -/
theorem stateEnd_def (M : MealyMachine Q A) (q : Q) :
    M.stateEnd q = MulOpposite.op (M.evalWordInf q) := rfl

/-- Evaluating `(M.stateEnd q).unop` at `w` gives `M.evalWordInf q w`. -/
@[simp, grind =]
theorem unop_stateEnd_apply (M : MealyMachine Q A) (q : Q) (w : WordInf A) :
    (M.stateEnd q).unop w = M.evalWordInf q w := rfl

/-- Postfix product of two state maps evaluates sequentially left-to-right. -/
@[grind =]
theorem unop_mul_stateEnd (M₁ : MealyMachine Q₁ A) (M₂ : MealyMachine Q₂ A)
    (q₁ : Q₁) (q₂ : Q₂) (w : WordInf A) :
    (M₁.stateEnd q₁ * M₂.stateEnd q₂).unop w =
      M₂.evalWordInf q₂ (M₁.evalWordInf q₁ w) := rfl

/-- Multiplying `M₁.stateEnd q₁` and `M₂.stateEnd q₂` yields `(M₁.seqComp M₂).stateEnd (q₁, q₂)`. -/
theorem stateEnd_mul_stateEnd_eq_seqComp (M₁ : MealyMachine Q₁ A) (M₂ : MealyMachine Q₂ A)
    (q₁ : Q₁) (q₂ : Q₂) :
    M₁.stateEnd q₁ * M₂.stateEnd q₂ = (M₁.seqComp M₂).stateEnd (q₁, q₂) :=
  MulOpposite.unop_injective <| funext fun w ↦ by simp

/-- Machine semigroup $\langle \mathcal{M} \rangle_+$ generated by $\{\bar{q} \mid q \in Q\}$ inside
`(Function.End (WordInf A))ᵐᵒᵖ`. -/
def machineSemigroup (M : MealyMachine Q A) : Subsemigroup (Function.End (WordInf A))ᵐᵒᵖ :=
  Subsemigroup.closure (Set.range M.stateEnd)

/-- Definitional unfolding of `M.machineSemigroup`. -/
theorem machineSemigroup_def (M : MealyMachine Q A) :
    M.machineSemigroup = Subsemigroup.closure (Set.range M.stateEnd) := rfl

/-- Every state map `M.stateEnd q` belongs to `M.machineSemigroup`. -/
theorem stateEnd_mem_machineSemigroup (M : MealyMachine Q A) (q : Q) :
    M.stateEnd q ∈ M.machineSemigroup :=
  Subsemigroup.subset_closure ⟨q, rfl⟩

/-- Permutation of $A^\infty$ induced by state $q$ of an invertible Mealy machine $M$, with inverse
given by `(M.invMachine hM).evalWordInf q`. -/
noncomputable def evalWordInfPerm (M : MealyMachine Q A) (hM : M.IsInvertible) (q : Q) :
    Equiv.Perm (WordInf A) where
  toFun := M.evalWordInf q
  invFun := (M.invMachine hM).evalWordInf q
  left_inv w := by simp
  right_inv w := by simp

/-- Postfix state permutation $\bar{q} \in \mathrm{Sym}(A^\infty)^{\mathrm{op}}$ induced by state
$q$ of an invertible Mealy machine $M$. -/
noncomputable def statePerm (M : MealyMachine Q A) (hM : M.IsInvertible) (q : Q) :
    (Equiv.Perm (WordInf A))ᵐᵒᵖ :=
  MulOpposite.op (M.evalWordInfPerm hM q)

/-- Definitional unfolding of `M.statePerm hM q`. -/
theorem statePerm_def (M : MealyMachine Q A) (hM : M.IsInvertible) (q : Q) :
    M.statePerm hM q = MulOpposite.op (M.evalWordInfPerm hM q) := rfl

/-- Forward evaluation of `(M.statePerm hM q).unop` equals `M.evalWordInf q`. -/
@[simp, grind =]
theorem unop_statePerm_apply (M : MealyMachine Q A) (hM : M.IsInvertible)
    (q : Q) (w : WordInf A) :
    (M.statePerm hM q).unop w = M.evalWordInf q w := rfl

/-- Inverse evaluation of `(M.statePerm hM q).unop.symm` equals
`(M.invMachine hM).evalWordInf q`. -/
@[simp, grind =]
theorem unop_statePerm_symm_apply (M : MealyMachine Q A) (hM : M.IsInvertible)
    (q : Q) (w : WordInf A) :
    (M.statePerm hM q).unop.symm w = (M.invMachine hM).evalWordInf q w := rfl

/-- Postfix product `M₁.statePerm h₁ q₁ * M₂.statePerm h₂ q₂` equals the state permutation of
`(q₁, q₂)` in `M₁.seqComp M₂`. -/
theorem statePerm_mul_statePerm_eq_seqComp {M₁ : MealyMachine Q₁ A} {M₂ : MealyMachine Q₂ A}
    (h₁ : M₁.IsInvertible) (h₂ : M₂.IsInvertible) (q₁ : Q₁) (q₂ : Q₂) :
    M₁.statePerm h₁ q₁ * M₂.statePerm h₂ q₂ =
      (M₁.seqComp M₂).statePerm (h₁.seqComp h₂) (q₁, q₂) :=
  MulOpposite.unop_injective <| Equiv.ext fun w ↦ by simp

/-- Inverse of `M.statePerm hM q` in `(Equiv.Perm (WordInf A))ᵐᵒᵖ` is the state permutation of `q`
in `M.invMachine hM`. -/
@[simp, grind =]
theorem inv_statePerm (M : MealyMachine Q A) (hM : M.IsInvertible) (q : Q) :
    (M.statePerm hM q)⁻¹ = (M.invMachine hM).statePerm (M.isInvertible_invMachine hM) q :=
  MulOpposite.unop_injective <| Equiv.ext fun _ ↦ rfl

/-- Machine group $\Gamma(\mathcal{M})$ generated by $\{\bar{q} \mid q \in Q\}$ inside
`(Equiv.Perm (WordInf A))ᵐᵒᵖ`. -/
noncomputable def machineGroup (M : MealyMachine Q A) (hM : M.IsInvertible) :
    Subgroup (Equiv.Perm (WordInf A))ᵐᵒᵖ :=
  Subgroup.closure (Set.range (M.statePerm hM))

/-- Definitional unfolding of `M.machineGroup hM`. -/
theorem machineGroup_def (M : MealyMachine Q A) (hM : M.IsInvertible) :
    M.machineGroup hM = Subgroup.closure (Set.range (M.statePerm hM)) := rfl

/-- Every state permutation `M.statePerm hM q` belongs to `M.machineGroup hM`. -/
theorem statePerm_mem_machineGroup (M : MealyMachine Q A) (hM : M.IsInvertible) (q : Q) :
    M.statePerm hM q ∈ M.machineGroup hM :=
  Subgroup.subset_closure ⟨q, rfl⟩

/-- Generator $\bar{q} \in \Gamma(\mathcal{M})$ viewed as an element of the subgroup type
`↥(M.machineGroup hM)`. -/
noncomputable def genStatePerm (M : MealyMachine Q A) (hM : M.IsInvertible) (q : Q) :
    ↥(M.machineGroup hM) :=
  ⟨M.statePerm hM q, M.statePerm_mem_machineGroup hM q⟩

/-- Definitional unfolding of `M.genStatePerm hM q`. -/
theorem genStatePerm_def (M : MealyMachine Q A) (hM : M.IsInvertible) (q : Q) :
    M.genStatePerm hM q = ⟨M.statePerm hM q, M.statePerm_mem_machineGroup hM q⟩ := rfl

/-- Coercing `M.genStatePerm hM q` to `(Equiv.Perm (WordInf A))ᵐᵒᵖ` yields `M.statePerm hM q`. -/
@[simp, grind =]
theorem coe_genStatePerm (M : MealyMachine Q A) (hM : M.IsInvertible) (q : Q) :
    (M.genStatePerm hM q : (Equiv.Perm (WordInf A))ᵐᵒᵖ) = M.statePerm hM q := rfl

/-- `M.genStatePerm hM q` equals `1` in `↥(M.machineGroup hM)` iff `M.evalWordInf q` fixes every
element of `WordInf A`. -/
@[simp, grind =]
theorem genStatePerm_eq_one_iff {M : MealyMachine Q A} {hM : M.IsInvertible} {q : Q} :
    M.genStatePerm hM q = 1 ↔ ∀ w : WordInf A, M.evalWordInf q w = w := by
  rw [Subtype.ext_iff, Subgroup.coe_one, coe_genStatePerm, ← MulOpposite.unop_inj, Equiv.ext_iff]
  rfl

/-- The generators `M.genStatePerm hM q` generate the full machine group `↥(M.machineGroup hM)`. -/
theorem closure_range_genStatePerm (M : MealyMachine Q A) (hM : M.IsInvertible) :
    Subgroup.closure (Set.range (M.genStatePerm hM)) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  rintro ⟨g, hg⟩
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨q, rfl⟩ := hx
    exact Subgroup.subset_closure ⟨q, rfl⟩
  | one => exact Subgroup.one_mem _
  | mul x y _ _ ihx ihy => exact Subgroup.mul_mem _ ihx ihy
  | inv x _ ih => exact Subgroup.inv_mem _ ih

/-! ### 5. Bridges to `TreeAut.MealyAutomaton` and Faithfulness on $A^\omega$ -/

/-- Canonical `TreeAut.MealyAutomaton Q A` associated to an invertible Mealy machine $M$. -/
noncomputable def toMealyAutomaton (M : MealyMachine Q A) (hM : M.IsInvertible) :
    TreeAut.MealyAutomaton Q A where
  output := M.outPerm hM
  step := M.step

/-- Definitional unfolding of `M.toMealyAutomaton hM`. -/
theorem toMealyAutomaton_def (M : MealyMachine Q A) (hM : M.IsInvertible) :
    M.toMealyAutomaton hM = ⟨M.outPerm hM, M.step⟩ := rfl

/-- Single-letter output of `M.toMealyAutomaton hM` agrees with `M.out`. -/
@[simp, grind =]
theorem output_toMealyAutomaton_apply (M : MealyMachine Q A) (hM : M.IsInvertible)
    (q : Q) (a : A) :
    (M.toMealyAutomaton hM).output q a = M.out q a := rfl

/-- Single-letter state transition of `M.toMealyAutomaton hM` agrees with `M.step`. -/
@[simp, grind =]
theorem step_toMealyAutomaton (M : MealyMachine Q A) (hM : M.IsInvertible)
    (q : Q) (a : A) :
    (M.toMealyAutomaton hM).step q a = M.step q a := rfl

/-- Multi-letter state transition of `M.toMealyAutomaton hM` agrees with `M.stepWord`. -/
@[simp, grind =]
theorem stepWord_toMealyAutomaton (M : MealyMachine Q A) (hM : M.IsInvertible)
    (q : Q) (u : List A) :
    (M.toMealyAutomaton hM).stepWord q u = M.stepWord q u := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih => exact ih (M.step q a)

/-- Induced rooted tree automorphism `(M.toMealyAutomaton hM).toTreeAut q` agrees on every finite
word `u : List A` with `M.evalWord q u`. -/
@[simp, grind =]
theorem toTreeAut_toMealyAutomaton (M : MealyMachine Q A) (hM : M.IsInvertible)
    (q : Q) (u : List A) :
    (M.toMealyAutomaton hM).toTreeAut q u = M.evalWord q u := by
  induction u generalizing q with
  | nil => simp
  | cons a u ih => simp [ih]

/-- Infinite-word transduction of `M.toMealyAutomaton hM` agrees with `M.evalInf`. -/
@[simp, grind =]
theorem evalInf_toMealyAutomaton (M : MealyMachine Q A) (hM : M.IsInvertible)
    (q : Q) (x : ℕ → A) :
    (M.toMealyAutomaton hM).evalInf q x = M.evalInf q x := by
  funext n
  rw [TreeAut.MealyAutomaton.evalInf_apply, TreeAut.MealyAutomaton.stepInf_def]
  simp

private theorem treeAutOpToWordInfPermOp_toTreeAut (M : MealyMachine Q A) (hM : M.IsInvertible)
    (q : Q) :
    treeAutOpToWordInfPermOp (MulOpposite.op ((M.toMealyAutomaton hM).toTreeAut q)) =
      M.statePerm hM q :=
  MulOpposite.unop_injective <| Equiv.ext fun w ↦ by
    cases w <;> simp [treeAutOpToWordInfPermOp, wordInfPermOfTreeAut]

/-- Monoid homomorphism embedding `((M.toMealyAutomaton hM).automatonGroup)ᵐᵒᵖ` into
`(Equiv.Perm (WordInf A))ᵐᵒᵖ`. -/
noncomputable def automatonGroupOpToPermOp (M : MealyMachine Q A) (hM : M.IsInvertible) :
    ((M.toMealyAutomaton hM).automatonGroup)ᵐᵒᵖ →* (Equiv.Perm (WordInf A))ᵐᵒᵖ :=
  treeAutOpToWordInfPermOp.comp
    { toFun := fun z ↦ MulOpposite.op (z.unop : TreeAut A)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }

private theorem automatonGroupOpToPermOp_injective (M : MealyMachine Q A) (hM : M.IsInvertible) :
    Function.Injective (M.automatonGroupOpToPermOp hM) := by
  intro z₁ z₂ h
  have h' := treeAutOpToWordInfPermOp_injective h
  exact MulOpposite.unop_injective (Subtype.ext (congrArg MulOpposite.unop h'))

private theorem range_automatonGroupOpToPermOp (M : MealyMachine Q A) (hM : M.IsInvertible) :
    (M.automatonGroupOpToPermOp hM).range = M.machineGroup hM := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    obtain ⟨⟨t, ht⟩⟩ := z
    induction ht using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨q, rfl⟩ := hx
      change treeAutOpToWordInfPermOp
        (MulOpposite.op ((M.toMealyAutomaton hM).toTreeAut q)) ∈ M.machineGroup hM
      rw [treeAutOpToWordInfPermOp_toTreeAut]
      exact M.statePerm_mem_machineGroup hM q
    | one =>
      change treeAutOpToWordInfPermOp 1 ∈ M.machineGroup hM
      rw [map_one]
      exact (M.machineGroup hM).one_mem
    | mul x y _ _ ihx ihy =>
      change treeAutOpToWordInfPermOp
        (MulOpposite.op (y : TreeAut A) * MulOpposite.op (x : TreeAut A)) ∈ M.machineGroup hM
      rw [map_mul]
      exact Subgroup.mul_mem _ ihy ihx
    | inv x _ ih =>
      change treeAutOpToWordInfPermOp (MulOpposite.op (x : TreeAut A))⁻¹ ∈ M.machineGroup hM
      rw [MonoidHom.map_inv]
      exact Subgroup.inv_mem _ ih
  · rw [machineGroup, Subgroup.closure_le]
    rintro _ ⟨q, rfl⟩
    refine ⟨MulOpposite.op ⟨(M.toMealyAutomaton hM).toTreeAut q,
      (M.toMealyAutomaton hM).toTreeAut_mem_automatonGroup q⟩, ?_⟩
    exact M.treeAutOpToWordInfPermOp_toTreeAut hM q

/-- Two elements of `M.machineGroup hM` are equal whenever they agree on all infinite words
`.infinite x` (`x : ℕ → A`). -/
theorem ext_infinite_of_mem_machineGroup {M : MealyMachine Q A} {hM : M.IsInvertible}
    {g₁ g₂ : (Equiv.Perm (WordInf A))ᵐᵒᵖ}
    (hg₁ : g₁ ∈ M.machineGroup hM) (hg₂ : g₂ ∈ M.machineGroup hM)
    (h : ∀ x : ℕ → A, g₁.unop (.infinite x) = g₂.unop (.infinite x)) :
    g₁ = g₂ := by
  rw [← M.range_automatonGroupOpToPermOp hM] at hg₁ hg₂
  obtain ⟨z₁, rfl⟩ := hg₁
  obtain ⟨z₂, rfl⟩ := hg₂
  have hsmul : ∀ x : ℕ → A, (z₁.unop : TreeAut A) • x = (z₂.unop : TreeAut A) • x := by
    intro x
    have hx := h x
    simpa [automatonGroupOpToPermOp, treeAutOpToWordInfPermOp, wordInfPermOfTreeAut] using hx
  have htree : (z₁.unop : TreeAut A) = (z₂.unop : TreeAut A) := eq_of_smul_eq_smul hsmul
  exact congrArg (M.automatonGroupOpToPermOp hM) (MulOpposite.unop_injective (Subtype.ext htree))

/-- Extensionality for `↥(M.machineGroup hM)` via evaluation on infinite words `.infinite x`. -/
theorem machineGroup_ext_infinite {M : MealyMachine Q A} {hM : M.IsInvertible}
    {g₁ g₂ : ↥(M.machineGroup hM)}
    (h : ∀ x : ℕ → A,
      (g₁ : (Equiv.Perm (WordInf A))ᵐᵒᵖ).unop (.infinite x) =
        (g₂ : (Equiv.Perm (WordInf A))ᵐᵒᵖ).unop (.infinite x)) :
    g₁ = g₂ :=
  Subtype.ext (ext_infinite_of_mem_machineGroup g₁.2 g₂.2 h)

/-- Canonical group isomorphism $\Gamma(\mathcal{M}) \simeq \mathrm{Aut}(\mathcal{M})^{\mathrm{op}}$
between the postfix machine group `↥(M.machineGroup hM)` and the opposite group of the rooted-tree
automaton group `(M.toMealyAutomaton hM).automatonGroup`. -/
noncomputable def machineGroupMulEquivTreeAutAutomatonGroupOp
    (M : MealyMachine Q A) (hM : M.IsInvertible) :
    ↥(M.machineGroup hM) ≃* ((M.toMealyAutomaton hM).automatonGroup)ᵐᵒᵖ :=
  ((MulEquiv.ofBijective (M.automatonGroupOpToPermOp hM).rangeRestrict
    (by
      exact ⟨fun z₁ z₂ hz ↦
          M.automatonGroupOpToPermOp_injective hM (Subtype.ext_iff.mp hz),
        (M.automatonGroupOpToPermOp hM).rangeRestrict_surjective⟩)).trans
    (MulEquiv.subgroupCongr (by exact M.range_automatonGroupOpToPermOp hM))).symm

/-- `machineGroupMulEquivTreeAutAutomatonGroupOp` sends each state generator `M.genStatePerm hM q`
to `MulOpposite.op ⟨(M.toMealyAutomaton hM).toTreeAut q, ...⟩`. -/
@[simp, grind =]
theorem machineGroupMulEquivTreeAutAutomatonGroupOp_genStatePerm
    (M : MealyMachine Q A) (hM : M.IsInvertible) (q : Q) :
    M.machineGroupMulEquivTreeAutAutomatonGroupOp hM (M.genStatePerm hM q) =
      MulOpposite.op ⟨(M.toMealyAutomaton hM).toTreeAut q,
        (M.toMealyAutomaton hM).toTreeAut_mem_automatonGroup q⟩ := by
  apply M.automatonGroupOpToPermOp_injective hM
  have hsub :
      (M.automatonGroupOpToPermOp hM).rangeRestrict
          ((M.machineGroupMulEquivTreeAutAutomatonGroupOp hM) (M.genStatePerm hM q)) =
        ⟨M.statePerm hM q, (M.range_automatonGroupOpToPermOp hM).symm ▸
          M.statePerm_mem_machineGroup hM q⟩ := by
    simp [machineGroupMulEquivTreeAutAutomatonGroupOp]
    rfl
  exact (congrArg Subtype.val hsub).trans (M.treeAutOpToWordInfPermOp_toTreeAut hM q).symm

/-- Canonical group isomorphism $\Gamma(\mathcal{M}) \simeq \mathrm{Aut}(\mathcal{M})$ between the
postfix machine group `↥(M.machineGroup hM)` and the rooted-tree automaton group
`(M.toMealyAutomaton hM).automatonGroup`, obtained by composing
`machineGroupMulEquivTreeAutAutomatonGroupOp` with `(MulEquiv.inv' _).symm`. -/
noncomputable def machineGroupMulEquivTreeAutAutomatonGroup
    (M : MealyMachine Q A) (hM : M.IsInvertible) :
    ↥(M.machineGroup hM) ≃* (M.toMealyAutomaton hM).automatonGroup :=
  (M.machineGroupMulEquivTreeAutAutomatonGroupOp hM).trans
    (MulEquiv.inv' (M.toMealyAutomaton hM).automatonGroup).symm

/-- `machineGroupMulEquivTreeAutAutomatonGroup` sends each state generator `M.genStatePerm hM q`
to `⟨((M.toMealyAutomaton hM).toTreeAut q)⁻¹, ...⟩`. -/
@[simp, grind =]
theorem machineGroupMulEquivTreeAutAutomatonGroup_genStatePerm
    (M : MealyMachine Q A) (hM : M.IsInvertible) (q : Q) :
    M.machineGroupMulEquivTreeAutAutomatonGroup hM (M.genStatePerm hM q) =
      ⟨((M.toMealyAutomaton hM).toTreeAut q)⁻¹,
        Subgroup.inv_mem _ ((M.toMealyAutomaton hM).toTreeAut_mem_automatonGroup q)⟩ := by
  simp [machineGroupMulEquivTreeAutAutomatonGroup]
  rfl

/-- Postfix action of `g : ↥(M.machineGroup hM)` directly on infinite words `x : ℕ → A`. -/
noncomputable def actInf (M : MealyMachine Q A) (hM : M.IsInvertible)
    (g : ↥(M.machineGroup hM)) (x : ℕ → A) : ℕ → A :=
  ((M.machineGroupMulEquivTreeAutAutomatonGroupOp hM g).unop : TreeAut A) • x

/-- Evaluating `(g : (Equiv.Perm (WordInf A))ᵐᵒᵖ).unop` on `.infinite x` equals
`.infinite (M.actInf hM g x)`. -/
@[grind =]
theorem unop_coe_machineGroup_infinite (M : MealyMachine Q A) (hM : M.IsInvertible)
    (g : ↥(M.machineGroup hM)) (x : ℕ → A) :
    (g : (Equiv.Perm (WordInf A))ᵐᵒᵖ).unop (.infinite x) = .infinite (M.actInf hM g x) := by
  have hg : M.automatonGroupOpToPermOp hM
      (M.machineGroupMulEquivTreeAutAutomatonGroupOp hM g) = (g : (Equiv.Perm (WordInf A))ᵐᵒᵖ) := by
    have hsub : (M.automatonGroupOpToPermOp hM).rangeRestrict
        (M.machineGroupMulEquivTreeAutAutomatonGroupOp hM g) =
        ⟨g.1, (M.range_automatonGroupOpToPermOp hM).symm ▸ g.2⟩ := by
      simp [machineGroupMulEquivTreeAutAutomatonGroupOp]
      rfl
    exact congrArg Subtype.val hsub
  conv_lhs => rw [← hg]
  rfl

/-- `M.actInf hM` of the identity element `1` fixes `x`. -/
@[simp, grind =]
theorem actInf_one (M : MealyMachine Q A) (hM : M.IsInvertible) (x : ℕ → A) :
    M.actInf hM 1 x = x := by
  simp [actInf]

/-- `M.actInf hM` evaluates products postfix (left-to-right):
`M.actInf hM (g₁ * g₂) x = M.actInf hM g₂ (M.actInf hM g₁ x)`. -/
@[simp, grind =]
theorem actInf_mul (M : MealyMachine Q A) (hM : M.IsInvertible)
    (g₁ g₂ : ↥(M.machineGroup hM)) (x : ℕ → A) :
    M.actInf hM (g₁ * g₂) x = M.actInf hM g₂ (M.actInf hM g₁ x) := by
  simp [actInf, mul_smul]

/-- `M.actInf hM` on `g ^ 0` fixes `x`. -/
@[grind =]
theorem actInf_pow_zero (M : MealyMachine Q A) (hM : M.IsInvertible)
    (g : ↥(M.machineGroup hM)) (x : ℕ → A) :
    M.actInf hM (g ^ 0) x = x := by
  simp

/-- `M.actInf hM` on `g ^ (n + 1)` applies `g` after `g ^ n`. -/
@[simp, grind =]
theorem actInf_pow_succ (M : MealyMachine Q A) (hM : M.IsInvertible)
    (g : ↥(M.machineGroup hM)) (n : ℕ) (x : ℕ → A) :
    M.actInf hM (g ^ (n + 1)) x = M.actInf hM g (M.actInf hM (g ^ n) x) := by
  rw [pow_succ, actInf_mul]

/-- `M.actInf hM` of a state generator `M.genStatePerm hM q` equals `M.evalInf q x`. -/
@[simp, grind =]
theorem actInf_genStatePerm (M : MealyMachine Q A) (hM : M.IsInvertible)
    (q : Q) (x : ℕ → A) :
    M.actInf hM (M.genStatePerm hM q) x = M.evalInf q x := by
  simp [actInf]

/-- Two elements of `↥(M.machineGroup hM)` are equal iff their `actInf` actions on `ℕ → A` agree. -/
theorem machineGroup_ext_actInf {M : MealyMachine Q A} {hM : M.IsInvertible}
    {g₁ g₂ : ↥(M.machineGroup hM)}
    (h : ∀ x : ℕ → A, M.actInf hM g₁ x = M.actInf hM g₂ x) :
    g₁ = g₂ :=
  machineGroup_ext_infinite fun x ↦ by
    rw [unop_coe_machineGroup_infinite, unop_coe_machineGroup_infinite, h x]

end SemigroupAndGroup

end MealyMachine

end Papers.arxiv_2206_08665
