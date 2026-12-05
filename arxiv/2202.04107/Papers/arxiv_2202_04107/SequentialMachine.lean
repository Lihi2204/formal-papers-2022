module

public import PaperLib.GroupTheory.GroupAction.RootedTree.SelfSimilar
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.MetricSpace.Ultra.Basic

/-!
# Mealy Machines, Prefix Ultrametric, and Sequential Functions

Formalization of Sections 1, 2, and 3 (`Lakturi_21.tex`,
lines 67–284) of Jānis Buls, *The Lamplighter Group* (`arXiv:2202.04107v1`), built on
`PaperLib.GroupTheory.GroupAction.RootedTree.SelfSimilar` and `Mathlib`.

## Main declarations

- **Infinite and finite words, and prefix ultrametric (`WordInf`)**:
  - `WordInf.omegaTake`, `WordInf.omegaPrepend`, `WordInf`, `WordInf.equivSum`,
    `WordInf.prepend`, `WordInf.prefixSet`, `WordInf.mem_prefixSet_finite_iff`,
    `WordInf.mem_prefixSet_infinite_iff`, `WordInf.mem_prefixSet_of_append_mem_prefixSet`.
  - `WordInf.commonPrefixLenSet`, `WordInf.nonempty_commonPrefixLenSet`,
    `WordInf.bddAbove_commonPrefixLenSet_of_ne`, `WordInf.maxCommonPrefixLen`,
    `WordInf.isGreatest_maxCommonPrefixLen`, `WordInf.instDist`, `WordInf.instMetricSpace`,
    `WordInf.instIsUltrametricDist`, `WordInf.dist_triangle_max`.
- **Mealy machines, inverse machines, infinite-word limits, and automaton groups (`TreeAut`)**:
  - `TreeAut.MealyMachine`, `TreeAut.MealyMachine.stepWord`, `TreeAut.MealyMachine.evalWord`,
    `TreeAut.MealyMachine.stepWord_concat`, `TreeAut.MealyMachine.evalWord_concat`,
    `TreeAut.MealyMachine.length_evalWord`.
  - `TreeAut.MealyMachine.IsInvertible`, `TreeAut.MealyMachine.invMachine`,
    `TreeAut.MealyMachine.toMealyAutomaton`.
  - `TreeAut.MealyMachine.evalInf`, `TreeAut.MealyMachine.evalWordInf`,
    `TreeAut.MealyMachine.omegaTake_evalInf`,
    `TreeAut.MealyMachine.tendsto_finite_evalWord_evalInf`.
  - `TreeAut.MealyMachine.statePerm`, `TreeAut.MealyMachine.automatonGroup`,
    `TreeAut.MealyMachine.automatonGroupMulEquivTreeAutOpp`,
    `TreeAut.MealyMachine.automatonGroupMulEquivTreeAut`.
- **Sequential functions, remainders, and initial Mealy machines (`TreeAut`)**:
  - `TreeAut.IsSequential`, `TreeAut.IsSequential.mem_prefixSet_inter`,
    `TreeAut.sequentialRemainder`, `TreeAut.IsSequential.apply_append`,
    `TreeAut.IsSequential.sequentialRemainder`,
    `TreeAut.IsSequential.sequentialRemainder_apply_append`,
    `TreeAut.IsSequential.sequentialRemainder_append_eq_of_eq`,
    `TreeAut.IsSequential.sequentialRemainder_append`,
    `TreeAut.IsSequential.sequentialRemainder_comp`,
    `TreeAut.exists_counterexample_sequentialRemainder_rev_comp`.
  - `TreeAut.sequentialStateSet`, `TreeAut.IsRestrictedSequential`,
    `TreeAut.InitialMealyMachine`, `TreeAut.isRestrictedSequential_iff_exists_initialMealyMachine`.

## Source correspondence

Correspondence with `Lakturi_21.tex` (`arXiv:2202.04107v1`,
lines 67–284):

- **Section 1 (Preliminaries, lines 67–130)**:
  - Definition 1.1: `TreeAut.MealyMachine`.
  - Invertibility and inverse machine (`\label{for1}`, `\label{for2}`):
    `TreeAut.MealyMachine.IsInvertible`, `TreeAut.MealyMachine.invMachine`.
  - Extensions of transition and output to `A^*`:
    `TreeAut.MealyMachine.stepWord`, `TreeAut.MealyMachine.evalWord`,
    `TreeAut.MealyMachine.stepWord_concat`, `TreeAut.MealyMachine.evalWord_concat`.
- **Section 2 (An Ultrametric, lines 131–186)**:
  - Finite/infinite words and prefixes: `WordInf.omegaTake`, `WordInf.omegaPrepend`, `WordInf`,
    `WordInf.equivSum`, `WordInf.prepend`, `WordInf.prefixSet`.
  - Definition 2.1 (prefix metric): `WordInf.commonPrefixLenSet`,
    `WordInf.nonempty_commonPrefixLenSet`, `WordInf.bddAbove_commonPrefixLenSet_of_ne`,
    `WordInf.maxCommonPrefixLen`, `WordInf.isGreatest_maxCommonPrefixLen`, `WordInf.instDist`.
  - Proposition 2.2 (ultrametric): `WordInf.instMetricSpace`,
    `WordInf.instIsUltrametricDist`, `WordInf.dist_triangle_max`.
  - Infinite-word action and limit (`q * x = lim_{n → ∞} q * x[0, n]`):
    `TreeAut.MealyMachine.evalInf`, `TreeAut.MealyMachine.evalWordInf`,
    `TreeAut.MealyMachine.omegaTake_evalInf`,
    `TreeAut.MealyMachine.tendsto_finite_evalWord_evalInf`.
  - Automaton group `Γ(M)` under postfix composition: `TreeAut.MealyMachine.statePerm`,
    `TreeAut.MealyMachine.automatonGroup`,
    `TreeAut.MealyMachine.automatonGroupMulEquivTreeAutOpp`,
    `TreeAut.MealyMachine.automatonGroupMulEquivTreeAut`.
- **Section 3 (Sequential functions, lines 187–284)**:
  - Definition 3.1: `TreeAut.IsSequential`.
  - Corollary 3.2: `TreeAut.IsSequential.mem_prefixSet_inter`.
  - Definition 3.3: `TreeAut.sequentialRemainder`.
  - Corollary 3.4: `TreeAut.IsSequential.apply_append`.
  - Lemma 3.5: `WordInf.mem_prefixSet_of_append_mem_prefixSet`.
  - Proposition 3.6 (`\label{P3.6}`): `TreeAut.IsSequential.sequentialRemainder`.
  - Lemma 3.7: `TreeAut.IsSequential.sequentialRemainder_apply_append`.
  - Proposition 3.8: `TreeAut.IsSequential.sequentialRemainder_append_eq_of_eq`.
  - Lemma 3.9: `TreeAut.IsSequential.sequentialRemainder_append`.
  - Proposition 3.10: `TreeAut.IsSequential.sequentialRemainder_comp`,
    `TreeAut.exists_counterexample_sequentialRemainder_rev_comp`.
  - Definition 3.11: `TreeAut.sequentialStateSet`, `TreeAut.IsRestrictedSequential`.
  - Definition 3.12: `TreeAut.InitialMealyMachine`.
  - Theorem 3.13 (`\label{teor3.13}`):
    `TreeAut.isRestrictedSequential_iff_exists_initialMealyMachine`.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2202_04107

/-! ### 1. Infinite and Finite Words, and the Prefix Ultrametric -/

section WordsAndUltrametric

/-- The space $A^\infty = A^* \cup A^\omega$ of finite and infinite words over an alphabet $A$. -/
inductive WordInf (A : Type u) : Type u
  | /-- A finite word $w \in A^*$. -/
    finite (w : List A)
  | /-- An infinite word $x \in A^\omega$. -/
    infinite (x : ℕ → A)

namespace WordInf

/-- Canonical `Inhabited` instance on `WordInf A`, witnessed by the empty finite word. -/
instance instInhabited {A : Type*} : Inhabited (WordInf A) := ⟨.finite []⟩

section Operations

variable {A : Type*}

/-- Finite prefix `x[0, n)` of length `n` extracted from an infinite word `x : ℕ → A`. -/
def omegaTake (x : ℕ → A) (n : ℕ) : List A :=
  List.ofFn (fun i : Fin n ↦ x i)

/-- Definitional unfolding of `WordInf.omegaTake`. -/
theorem omegaTake_def (x : ℕ → A) (n : ℕ) :
    omegaTake x n = List.ofFn (fun i : Fin n ↦ x i) := rfl

/-- The length-zero prefix of any infinite word is the empty list. -/
@[simp, grind =]
theorem omegaTake_zero (x : ℕ → A) : omegaTake x 0 = [] := by
  simp [omegaTake]

/-- The length of `omegaTake x n` equals `n`. -/
@[simp, grind =]
theorem length_omegaTake (x : ℕ → A) (n : ℕ) : (omegaTake x n).length = n := by
  simp [omegaTake]

/-- Indexing into `omegaTake x n` at `i < (omegaTake x n).length` yields `x i`. -/
@[simp, grind =]
theorem getElem_omegaTake (x : ℕ → A) (n i : ℕ) (hi : i < (omegaTake x n).length) :
    (omegaTake x n)[i] = x i := by
  simp [omegaTake]

/-- Extending the prefix length by one appends `x n` at the right end. -/
@[simp, grind =]
theorem omegaTake_succ (x : ℕ → A) (n : ℕ) :
    omegaTake x (n + 1) = omegaTake x n ++ [x n] := by
  rw [omegaTake, List.ofFn_succ_last]
  rfl

/-- Taking the first `m` letters of `omegaTake x n` when `m ≤ n` gives `omegaTake x m`. -/
theorem omegaTake_take_of_le (x : ℕ → A) {m n : ℕ} (h : m ≤ n) :
    (omegaTake x n).take m = omegaTake x m := by
  apply List.ext_getElem <;> simp [Nat.min_eq_left h]

/-- For `m ≤ n`, `omegaTake x m` is a prefix of `omegaTake x n`. -/
theorem omegaTake_isPrefix_of_le (x : ℕ → A) {m n : ℕ} (h : m ≤ n) :
    omegaTake x m <+: omegaTake x n := by
  rw [List.prefix_iff_eq_take, length_omegaTake, omegaTake_take_of_le x h]

/-- Prepending a finite prefix `u : List A` to an infinite word `x : ℕ → A`. -/
def omegaPrepend (u : List A) (x : ℕ → A) : ℕ → A :=
  fun i ↦ if h : i < u.length then u[i] else x (i - u.length)

/-- Definitional unfolding of `WordInf.omegaPrepend`. -/
theorem omegaPrepend_def (u : List A) (x : ℕ → A) :
    omegaPrepend u x = fun i ↦ if h : i < u.length then u[i] else x (i - u.length) := rfl

/-- Prepending the empty word to an infinite word leaves it unchanged. -/
@[simp, grind =]
theorem omegaPrepend_nil (x : ℕ → A) : omegaPrepend [] x = x := by
  funext i
  simp [omegaPrepend]

/-- Prepending `a :: u` places `a` at index `0` and `omegaPrepend u x` at positive indices. -/
@[simp, grind =]
theorem omegaPrepend_cons (a : A) (u : List A) (x : ℕ → A) :
    omegaPrepend (a :: u) x = fun i ↦ if i = 0 then a else omegaPrepend u x (i - 1) := by
  funext i
  cases i with
  | zero => simp [omegaPrepend]
  | succ k => simp [omegaPrepend]

/-- Prepending a concatenated finite word associates with nested `omegaPrepend`. -/
@[simp, grind =]
theorem omegaPrepend_append (u v : List A) (x : ℕ → A) :
    omegaPrepend (u ++ v) x = omegaPrepend u (omegaPrepend v x) := by
  funext i
  dsimp [omegaPrepend]
  by_cases hi : i < u.length
  · have hiv : i < u.length + v.length := by omega
    simp [hi, hiv, List.getElem_append_left]
  · have hle : u.length ≤ i := Nat.le_of_not_lt hi
    by_cases hiv : i < u.length + v.length
    · have hsub : i - u.length < v.length := by omega
      simp [hi, hiv, hsub, List.getElem_append_right hle]
    · have hsub : ¬ i - u.length < v.length := by omega
      simp [hi, hiv, hsub, Nat.sub_sub]

/-- Taking the length-`|u|` prefix of `omegaPrepend u x` recovers `u`. -/
@[simp, grind =]
theorem omegaTake_omegaPrepend (u : List A) (x : ℕ → A) :
    omegaTake (omegaPrepend u x) u.length = u := by
  apply List.ext_getElem <;> simp only [length_omegaTake]
  intro i hi₁ hi₂
  simp [omegaPrepend, hi₂]

/-- Re-attaching the length-`n` prefix of `x` and its shifted tail recovers `x`. -/
@[simp, grind =]
theorem omegaPrepend_omegaTake_drop (x : ℕ → A) (n : ℕ) :
    omegaPrepend (omegaTake x n) (fun k ↦ x (k + n)) = x := by
  funext i
  dsimp [omegaPrepend]
  by_cases hi : i < n
  · simp [hi]
  · simp [hi, Nat.sub_add_cancel (Nat.le_of_not_lt hi)]

/-- Canonical equivalence identifying $A^\infty$ with $A^* \sqcup A^\omega$. -/
def equivSum : WordInf A ≃ List A ⊕ (ℕ → A) where
  toFun
    | .finite w => Sum.inl w
    | .infinite x => Sum.inr x
  invFun
    | Sum.inl w => .finite w
    | Sum.inr x => .infinite x
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- `WordInf.equivSum` maps a finite word to `Sum.inl`. -/
@[simp, grind =]
theorem equivSum_finite (w : List A) : equivSum (.finite w) = Sum.inl w := rfl

/-- `WordInf.equivSum` maps an infinite word to `Sum.inr`. -/
@[simp, grind =]
theorem equivSum_infinite (x : ℕ → A) : equivSum (.infinite x) = Sum.inr x := rfl

/-- The inverse of `WordInf.equivSum` maps `Sum.inl` to `WordInf.finite`. -/
@[simp, grind =]
theorem equivSum_symm_inl (w : List A) : equivSum.symm (Sum.inl w) = .finite w := rfl

/-- The inverse of `WordInf.equivSum` maps `Sum.inr` to `WordInf.infinite`. -/
@[simp, grind =]
theorem equivSum_symm_inr (x : ℕ → A) : equivSum.symm (Sum.inr x) = .infinite x := rfl

/-- Prepending a finite word `u : List A` to any finite or infinite word `x : WordInf A`. -/
def prepend (u : List A) : WordInf A → WordInf A
  | .finite v => .finite (u ++ v)
  | .infinite x => .infinite (omegaPrepend u x)

/-- `WordInf.prepend` on a finite word concatenates lists. -/
@[simp, grind =]
theorem prepend_finite (u v : List A) :
    prepend u (.finite v) = .finite (u ++ v) := rfl

/-- `WordInf.prepend` on an infinite word uses `omegaPrepend`. -/
@[simp, grind =]
theorem prepend_infinite (u : List A) (x : ℕ → A) :
    prepend u (.infinite x) = .infinite (omegaPrepend u x) := rfl

/-- Prepending the empty word to any element of `WordInf A` leaves it unchanged. -/
@[simp, grind =]
theorem prepend_nil (x : WordInf A) : prepend [] x = x := by
  cases x <;> simp

/-- Prepending `u ++ v` associates with iterated `WordInf.prepend`. -/
@[simp, grind =]
theorem prepend_append (u v : List A) (x : WordInf A) :
    prepend (u ++ v) x = prepend u (prepend v x) := by
  cases x <;> simp [List.append_assoc]

/-- The set $\mathcal{P}(x) \subseteq A^*$ of finite prefixes of $x \in A^\infty$. -/
def prefixSet (x : WordInf A) : Set (List A) :=
  {u : List A | ∃ y : WordInf A, prepend u y = x}

/-- Definitional unfolding of `WordInf.prefixSet`. -/
theorem prefixSet_def (x : WordInf A) :
    x.prefixSet = {u : List A | ∃ y : WordInf A, prepend u y = x} := rfl

/-- Membership in `(WordInf.finite w).prefixSet` is equivalent to `u <+: w`. -/
@[simp, grind =]
theorem mem_prefixSet_finite_iff {u w : List A} :
    u ∈ (WordInf.finite w).prefixSet ↔ u <+: w := by
  constructor
  · rintro ⟨y, hy⟩
    cases y with
    | finite v => exact ⟨v, by simpa using hy⟩
    | infinite z => simp at hy
  · rintro ⟨v, rfl⟩
    exact ⟨.finite v, rfl⟩

/-- Membership in `(WordInf.infinite x).prefixSet` is equivalent to `omegaTake x u.length = u`. -/
@[simp, grind =]
theorem mem_prefixSet_infinite_iff {u : List A} {x : ℕ → A} :
    u ∈ (WordInf.infinite x).prefixSet ↔ omegaTake x u.length = u := by
  constructor
  · rintro ⟨y, hy⟩
    cases y with
    | finite v => simp at hy
    | infinite z =>
      have hz : omegaPrepend u z = x := by simpa using hy
      rw [← hz, omegaTake_omegaPrepend]
  · intro hu
    refine ⟨.infinite (fun k ↦ x (k + u.length)), ?_⟩
    rw [prepend_infinite]
    congr 1
    have hdrop := omegaPrepend_omegaTake_drop x u.length
    rwa [hu] at hdrop

/-- The empty word belongs to `x.prefixSet` for every `x : WordInf A`. -/
@[simp]
theorem nil_mem_prefixSet (x : WordInf A) : [] ∈ x.prefixSet :=
  ⟨x, prepend_nil x⟩

/-- Any prefix of an element of `x.prefixSet` also belongs to `x.prefixSet`. -/
theorem mem_prefixSet_of_isPrefix {u v : List A} {x : WordInf A} (huv : u <+: v)
    (hv : v ∈ x.prefixSet) : u ∈ x.prefixSet := by
  obtain ⟨w, rfl⟩ := huv
  obtain ⟨y, rfl⟩ := hv
  exact ⟨prepend w y, (prepend_append u w y).symm⟩

/-- Left cancellation of prefixes in `WordInf.prefixSet`. -/
theorem mem_prefixSet_of_append_mem_prefixSet {u v w : List A}
    (h : u ++ w ∈ (WordInf.finite (u ++ v)).prefixSet) :
    w ∈ (WordInf.finite v).prefixSet := by
  rw [mem_prefixSet_finite_iff] at h ⊢
  exact (List.prefix_append_right_inj u).mp h

/-- Any two prefixes of `x : WordInf A` of equal length are equal. -/
theorem eq_of_mem_prefixSet_of_length_eq {x : WordInf A} {u v : List A}
    (hu : u ∈ x.prefixSet) (hv : v ∈ x.prefixSet) (hlen : u.length = v.length) : u = v := by
  cases x with
  | finite w =>
    rw [mem_prefixSet_finite_iff, List.prefix_iff_eq_take] at hu hv
    rw [hu, hv, hlen]
  | infinite f =>
    rw [mem_prefixSet_infinite_iff] at hu hv
    rw [← hu, ← hv, hlen]

end Operations

section Metric

variable {A : Type*}

/-- The set of lengths of common finite prefixes of `x` and `y`. -/
def commonPrefixLenSet (x y : WordInf A) : Set ℕ :=
  List.length '' (x.prefixSet ∩ y.prefixSet)

/-- Definitional unfolding of `WordInf.commonPrefixLenSet`. -/
theorem commonPrefixLenSet_def (x y : WordInf A) :
    commonPrefixLenSet x y = List.length '' (x.prefixSet ∩ y.prefixSet) := rfl

/-- `WordInf.commonPrefixLenSet x y` always contains `0` and is therefore nonempty. -/
theorem nonempty_commonPrefixLenSet (x y : WordInf A) :
    (commonPrefixLenSet x y).Nonempty :=
  ⟨0, [], ⟨nil_mem_prefixSet x, nil_mem_prefixSet y⟩, rfl⟩

/-- Whenever `x ≠ y`, `WordInf.commonPrefixLenSet x y` is bounded above. -/
theorem bddAbove_commonPrefixLenSet_of_ne {x y : WordInf A} (hxy : x ≠ y) :
    BddAbove (commonPrefixLenSet x y) := by
  cases x with
  | finite w =>
    refine ⟨w.length, ?_⟩
    rintro n ⟨u, ⟨hux, _⟩, rfl⟩
    exact (mem_prefixSet_finite_iff.mp hux).length_le
  | infinite fx =>
    cases y with
    | finite w =>
      refine ⟨w.length, ?_⟩
      rintro n ⟨u, ⟨_, huy⟩, rfl⟩
      exact (mem_prefixSet_finite_iff.mp huy).length_le
    | infinite fy =>
      have hne : fx ≠ fy := fun h ↦ hxy (congrArg infinite h)
      have hex : ∃ k : ℕ, fx k ≠ fy k := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      obtain ⟨k, hk⟩ := hex
      refine ⟨k, ?_⟩
      rintro n ⟨u, ⟨hux, huy⟩, rfl⟩
      by_contra hlt
      have hklt : k < u.length := Nat.lt_of_not_le hlt
      have hx := mem_prefixSet_infinite_iff.mp hux
      have hy := mem_prefixSet_infinite_iff.mp huy
      have hfx : fx k = u[k] := by
        have h1 : (omegaTake fx u.length)[k]'(by simp [hklt]) = u[k] := by simp [hx]
        simpa [omegaTake] using h1
      have hfy : fy k = u[k] := by
        have h2 : (omegaTake fy u.length)[k]'(by simp [hklt]) = u[k] := by simp [hy]
        simpa [omegaTake] using h2
      exact hk (hfx.trans hfy.symm)

/-- Maximum length of a common prefix of two distinct words `x ≠ y` in `WordInf A`. -/
noncomputable def maxCommonPrefixLen (x y : WordInf A) (_hxy : x ≠ y) : ℕ :=
  sSup (commonPrefixLenSet x y)

/-- Definitional unfolding of `WordInf.maxCommonPrefixLen`. -/
theorem maxCommonPrefixLen_def (x y : WordInf A) (hxy : x ≠ y) :
    maxCommonPrefixLen x y hxy = sSup (commonPrefixLenSet x y) := rfl

/-- `WordInf.maxCommonPrefixLen x y hxy` is the greatest element of
`WordInf.commonPrefixLenSet x y` whenever `x ≠ y`. -/
theorem isGreatest_maxCommonPrefixLen {x y : WordInf A} (hxy : x ≠ y) :
    IsGreatest (commonPrefixLenSet x y) (maxCommonPrefixLen x y hxy) :=
  ⟨Nat.sSup_mem (nonempty_commonPrefixLenSet x y) (bddAbove_commonPrefixLenSet_of_ne hxy),
    fun _ hn ↦ le_csSup (bddAbove_commonPrefixLenSet_of_ne hxy) hn⟩

private theorem mem_commonPrefixLenSet_of_le {x y : WordInf A} {m n : ℕ} (hmn : m ≤ n)
    (hn : n ∈ commonPrefixLenSet x y) : m ∈ commonPrefixLenSet x y := by
  obtain ⟨v, ⟨hvx, hvy⟩, rfl⟩ := hn
  refine ⟨v.take m, ⟨mem_prefixSet_of_isPrefix (List.take_prefix m v) hvx,
    mem_prefixSet_of_isPrefix (List.take_prefix m v) hvy⟩, List.length_take_of_le hmn⟩

private theorem maxCommonPrefixLen_comm {x y : WordInf A} (hxy : x ≠ y) :
    maxCommonPrefixLen x y hxy = maxCommonPrefixLen y x hxy.symm := by
  have hset : commonPrefixLenSet x y = commonPrefixLenSet y x := by
    simp only [commonPrefixLenSet, Set.inter_comm]
  simp only [maxCommonPrefixLen, hset]

/-- The prefix distance `d(x, y) = 2^{-n}` (or `0` when `x = y`) on `WordInf A`. -/
noncomputable instance instDist : Dist (WordInf A) where
  dist x y := by
    classical
    exact if h : x = y then 0 else (2 : ℝ) ^ (-(maxCommonPrefixLen x y h : ℤ))

/-- Definitional unfolding of `dist` on `WordInf A`. -/
theorem dist_def (x y : WordInf A) :
    dist x y = @dite _ (x = y) (Classical.propDecidable _) (fun _ ↦ 0)
      (fun h ↦ (2 : ℝ) ^ (-(maxCommonPrefixLen x y h : ℤ))) := rfl

/-- Formula for `dist x y` on `WordInf A` when `x = y`. -/
theorem dist_self_eq (x : WordInf A) : dist x x = 0 :=
  dite_eq_left rfl

/-- Formula for `dist x y` on `WordInf A` when `x ≠ y`. -/
theorem dist_of_ne {x y : WordInf A} (hxy : x ≠ y) :
    dist x y = (2 : ℝ) ^ (-(maxCommonPrefixLen x y hxy : ℤ)) :=
  dite_eq_right hxy

/-- Distances on `WordInf A` are nonnegative. -/
theorem dist_nonneg (x y : WordInf A) : 0 ≤ dist x y := by
  by_cases h : x = y
  · subst h; rw [dist_self_eq]
  · rw [dist_of_ne h]
    exact zpow_nonneg (by norm_num) _

/-- The ultrametric triangle inequality $d(x, z) \le \max(d(x, y), d(y, z))$ on `WordInf A`. -/
theorem dist_triangle_max (x y z : WordInf A) :
    dist x z ≤ max (dist x y) (dist y z) := by
  by_cases hxz : x = z
  · subst hxz
    rw [dist_self_eq, le_max_iff]
    exact Or.inl (dist_nonneg x y)
  · by_contra hlt
    rw [not_le, max_lt_iff] at hlt
    rcases hlt with ⟨hltxy, hltyz⟩
    by_cases hxy : x = y
    · subst hxy
      exact hltyz.not_ge le_rfl
    · by_cases hyz : y = z
      · subst hyz
        exact hltxy.not_ge le_rfl
      · rw [dist_of_ne hxy, dist_of_ne hxz] at hltxy
        rw [dist_of_ne hyz, dist_of_ne hxz] at hltyz
        have h1 : maxCommonPrefixLen x z hxz < maxCommonPrefixLen x y hxy := by
          have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hltxy
          omega
        have h2 : maxCommonPrefixLen x z hxz < maxCommonPrefixLen y z hyz := by
          have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hltyz
          omega
        have hm1 : maxCommonPrefixLen x z hxz + 1 ∈ commonPrefixLenSet x y :=
          mem_commonPrefixLenSet_of_le h1 (isGreatest_maxCommonPrefixLen hxy).1
        have hm2 : maxCommonPrefixLen x z hxz + 1 ∈ commonPrefixLenSet y z :=
          mem_commonPrefixLenSet_of_le h2 (isGreatest_maxCommonPrefixLen hyz).1
        obtain ⟨u₁, ⟨hu₁x, hu₁y⟩, hlen₁⟩ := hm1
        obtain ⟨u₂, ⟨hu₂y, hu₂z⟩, hlen₂⟩ := hm2
        have hu_eq : u₁ = u₂ :=
          eq_of_mem_prefixSet_of_length_eq hu₁y hu₂y (hlen₁.trans hlen₂.symm)
        have hm_xz : maxCommonPrefixLen x z hxz + 1 ∈ commonPrefixLenSet x z :=
          ⟨u₁, ⟨hu₁x, hu_eq ▸ hu₂z⟩, hlen₁⟩
        have hle := (isGreatest_maxCommonPrefixLen hxz).2 hm_xz
        omega

/-- `WordInf A` equipped with the prefix distance is a metric space. -/
noncomputable instance instMetricSpace : MetricSpace (WordInf A) where
  dist := instDist.dist
  dist_self x := dist_self_eq x
  dist_comm x y := by
    by_cases h : x = y
    · subst h; simp only [dist_self_eq]
    · rw [dist_of_ne h, dist_of_ne (Ne.symm h), maxCommonPrefixLen_comm h]
  dist_triangle x y z :=
    (dist_triangle_max x y z).trans
      (max_le (le_add_of_nonneg_right (dist_nonneg y z))
        (le_add_of_nonneg_left (dist_nonneg x y)))
  eq_of_dist_eq_zero {x y} h := by
    by_contra hne
    have hpos : 0 < dist x y := by
      rw [dist_of_ne hne]
      exact zpow_pos (by norm_num) _
    exact hpos.ne' h

/-- The prefix metric on `WordInf A` satisfies the ultrametric inequality. -/
instance instIsUltrametricDist : IsUltrametricDist (WordInf A) :=
  ⟨dist_triangle_max⟩

end Metric

end WordInf

end WordsAndUltrametric

/-! ### 2. Mealy Machines, Inverse Machine, Infinite-Word Limit, and Automaton Group -/

namespace TreeAut

open _root_.TreeAut (MealyAutomaton)

section MealyMachines

/-- A Mealy machine $\mathcal{M} = \langle Q, A, \circ, * \rangle$ with finite nonempty state
set $Q$, finite nonempty alphabet $A$, transition function `step`, and output function `out`. -/
@[ext]
structure MealyMachine (Q A : Type*) [Finite Q] [Nonempty Q] [Finite A] [Nonempty A] where
  /-- State transition function. -/
  step : Q → A → Q
  /-- Letter output function. -/
  out : Q → A → A

namespace MealyMachine

variable {Q A : Type*} [Finite Q] [Nonempty Q] [Finite A] [Nonempty A]

/-- Multi-letter state transition $q \circ u$ along a finite word $u \in A^*$. -/
def stepWord (M : MealyMachine Q A) : Q → List A → Q
  | q, [] => q
  | q, a :: u => M.stepWord (M.step q a) u

/-- Transitioning along the empty word leaves the state unchanged. -/
@[simp, grind =]
theorem stepWord_nil (M : MealyMachine Q A) (q : Q) : M.stepWord q [] = q := rfl

/-- Transitioning along `a :: u` steps through `a` and continues with `u`. -/
@[simp, grind =]
theorem stepWord_cons (M : MealyMachine Q A) (q : Q) (a : A) (u : List A) :
    M.stepWord q (a :: u) = M.stepWord (M.step q a) u := rfl

/-- Transitioning along a singleton word `[a]` equals `M.step q a`. -/
@[simp high, grind =]
theorem stepWord_singleton (M : MealyMachine Q A) (q : Q) (a : A) :
    M.stepWord q [a] = M.step q a := rfl

/-- Transitioning along `u ++ v` composes word transitions. -/
@[simp, grind =]
theorem stepWord_append (M : MealyMachine Q A) (q : Q) (u v : List A) :
    M.stepWord q (u ++ v) = M.stepWord (M.stepWord q u) v := by
  induction u generalizing q with
  | nil => simp
  | cons a u ih => simp [ih]

/-- Transitioning along `u ++ [a]` agrees with the right-recursive formula `(q ∘ u) ∘ a`. -/
@[simp high, grind =]
theorem stepWord_concat (M : MealyMachine Q A) (q : Q) (u : List A) (a : A) :
    M.stepWord q (u ++ [a]) = M.step (M.stepWord q u) a := by
  simp

/-- Word output $q * u$ of a Mealy machine `M` starting at state `q` on `u : List A`. -/
def evalWord (M : MealyMachine Q A) : Q → List A → List A
  | _, [] => []
  | q, a :: u => M.out q a :: M.evalWord (M.step q a) u

/-- Word output on the empty word is the empty word. -/
@[simp, grind =]
theorem evalWord_nil (M : MealyMachine Q A) (q : Q) : M.evalWord q [] = [] := rfl

/-- Word output on `a :: u` outputs `M.out q a` and continues from `M.step q a`. -/
@[simp, grind =]
theorem evalWord_cons (M : MealyMachine Q A) (q : Q) (a : A) (u : List A) :
    M.evalWord q (a :: u) = M.out q a :: M.evalWord (M.step q a) u := rfl

/-- Word output on a singleton word `[a]` equals `[M.out q a]`. -/
@[simp high, grind =]
theorem evalWord_singleton (M : MealyMachine Q A) (q : Q) (a : A) :
    M.evalWord q [a] = [M.out q a] := rfl

/-- Word output on a concatenated word `u ++ v` decomposes via `stepWord`. -/
@[simp, grind =]
theorem evalWord_append (M : MealyMachine Q A) (q : Q) (u v : List A) :
    M.evalWord q (u ++ v) = M.evalWord q u ++ M.evalWord (M.stepWord q u) v := by
  induction u generalizing q with
  | nil => simp
  | cons a u ih => simp [ih]

/-- Word output on `u ++ [a]` agrees with the right-recursive formula
`(q * u) ++ [(q ∘ u) * a]`. -/
@[simp high, grind =]
theorem evalWord_concat (M : MealyMachine Q A) (q : Q) (u : List A) (a : A) :
    M.evalWord q (u ++ [a]) = M.evalWord q u ++ [M.out (M.stepWord q u) a] := by
  simp

/-- Word output preserves word length. -/
@[simp, grind =]
theorem length_evalWord (M : MealyMachine Q A) (q : Q) (u : List A) :
    (M.evalWord q u).length = u.length := by
  induction u generalizing q with
  | nil => simp
  | cons a u ih => simp [ih]

/-- A Mealy machine is invertible if the letter output map `M.out q` is a bijection for every
state `q : Q`. -/
def IsInvertible (M : MealyMachine Q A) : Prop :=
  ∀ q : Q, Function.Bijective (M.out q)

/-- Definitional unfolding of `MealyMachine.IsInvertible`. -/
theorem isInvertible_def (M : MealyMachine Q A) :
    M.IsInvertible = ∀ q : Q, Function.Bijective (M.out q) := rfl

/-- `M.IsInvertible` holds iff `M.out q` is bijective for every state `q`. -/
@[simp, grind =]
theorem isInvertible_iff {M : MealyMachine Q A} :
    M.IsInvertible ↔ ∀ q : Q, Function.Bijective (M.out q) := Iff.rfl

/-- Inverse Mealy machine $\mathcal{M}^{-1}$ obtained by switching input and output letters on
every transition arrow of an invertible Mealy machine $\mathcal{M}$. -/
noncomputable def invMachine (M : MealyMachine Q A) (hM : M.IsInvertible) :
    MealyMachine Q A where
  step q b := M.step q ((Equiv.ofBijective (M.out q) (hM q)).symm b)
  out q b := (Equiv.ofBijective (M.out q) (hM q)).symm b

/-- Switching input and output recovers the original input letter in `invMachine`. -/
@[simp, grind =]
theorem invMachine_out_out (M : MealyMachine Q A) (hM : M.IsInvertible) (q : Q) (a : A) :
    (M.invMachine hM).out q (M.out q a) = a :=
  (Equiv.ofBijective (M.out q) (hM q)).symm_apply_apply a

/-- Switching input and output recovers the original target state in `invMachine`. -/
@[simp, grind =]
theorem invMachine_step_out (M : MealyMachine Q A) (hM : M.IsInvertible) (q : Q) (a : A) :
    (M.invMachine hM).step q (M.out q a) = M.step q a :=
  congrArg (M.step q) (M.invMachine_out_out hM q a)

/-- Applying `M.out q` to `(M.invMachine hM).out q b` recovers `b`. -/
@[simp, grind =]
theorem out_invMachine_out (M : MealyMachine Q A) (hM : M.IsInvertible) (q : Q) (b : A) :
    M.out q ((M.invMachine hM).out q b) = b :=
  (Equiv.ofBijective (M.out q) (hM q)).apply_symm_apply b

/-- The inverse machine `M.invMachine hM` is itself invertible. -/
theorem isInvertible_invMachine (M : MealyMachine Q A) (hM : M.IsInvertible) :
    (M.invMachine hM).IsInvertible := fun q ↦
  (Equiv.ofBijective (M.out q) (hM q)).symm.bijective

/-- Evaluating `M.invMachine hM` after `M` on any finite word recovers the input word. -/
@[simp, grind =]
theorem invMachine_evalWord_evalWord (M : MealyMachine Q A) (hM : M.IsInvertible)
    (q : Q) (u : List A) :
    (M.invMachine hM).evalWord q (M.evalWord q u) = u := by
  induction u generalizing q with
  | nil => simp
  | cons a u ih => simp [ih]

/-- Evaluating `M` after `M.invMachine hM` on any finite word recovers the input word. -/
@[simp, grind =]
theorem evalWord_invMachine_evalWord (M : MealyMachine Q A) (hM : M.IsInvertible)
    (q : Q) (u : List A) :
    M.evalWord q ((M.invMachine hM).evalWord q u) = u := by
  induction u generalizing q with
  | nil => simp
  | cons a u ih =>
    simp only [evalWord_cons, out_invMachine_out, List.cons.injEq, true_and]
    have hstep : M.step q ((M.invMachine hM).out q a) = (M.invMachine hM).step q a := rfl
    rw [hstep]
    exact ih _

/-- Bridge converting an invertible `TreeAut.MealyMachine` into a `TreeAut.MealyAutomaton`. -/
noncomputable def toMealyAutomaton (M : MealyMachine Q A) (hM : M.IsInvertible) :
    MealyAutomaton Q A where
  output q := Equiv.ofBijective (M.out q) (hM q)
  step := M.step

/-- Evaluation of `M.toMealyAutomaton hM` agrees with `M.evalWord`. -/
@[simp]
theorem toMealyAutomaton_evalFun (M : MealyMachine Q A) (hM : M.IsInvertible)
    (q : Q) (u : List A) :
    (M.toMealyAutomaton hM).evalFun q u = M.evalWord q u := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih =>
    change (M.toMealyAutomaton hM).output q a ::
      (M.toMealyAutomaton hM).evalFun ((M.toMealyAutomaton hM).step q a) u =
      M.out q a :: M.evalWord (M.step q a) u
    exact congrArg (M.out q a :: ·) (ih (M.step q a))

/-- Word transition of `M.toMealyAutomaton hM` agrees with `M.stepWord`. -/
@[simp]
theorem toMealyAutomaton_stepWord (M : MealyMachine Q A) (hM : M.IsInvertible)
    (q : Q) (u : List A) :
    (M.toMealyAutomaton hM).stepWord q u = M.stepWord q u := by
  induction u generalizing q with
  | nil => simp
  | cons a u ih =>
    rw [MealyAutomaton.stepWord_cons, stepWord_cons]
    exact ih (M.step q a)

/-- Action of state `q` of `M` on an infinite word `x : ℕ → A`. -/
def evalInf (M : MealyMachine Q A) (q : Q) (x : ℕ → A) : ℕ → A :=
  fun n ↦ M.out (M.stepWord q (WordInf.omegaTake x n)) (x n)

/-- Extended action of state `q` of `M` on `WordInf A`. -/
def evalWordInf (M : MealyMachine Q A) (q : Q) : WordInf A → WordInf A
  | .finite u => .finite (M.evalWord q u)
  | .infinite x => .infinite (M.evalInf q x)

/-- `M.evalWordInf q` on a finite word equals `WordInf.finite (M.evalWord q u)`. -/
@[simp, grind =]
theorem evalWordInf_finite (M : MealyMachine Q A) (q : Q) (u : List A) :
    M.evalWordInf q (.finite u) = .finite (M.evalWord q u) := rfl

/-- `M.evalWordInf q` on an infinite word equals `WordInf.infinite (M.evalInf q x)`. -/
@[simp, grind =]
theorem evalWordInf_infinite (M : MealyMachine Q A) (q : Q) (x : ℕ → A) :
    M.evalWordInf q (.infinite x) = .infinite (M.evalInf q x) := rfl

/-- Finite prefixes of `M.evalInf q x` agree with `M.evalWord q` on finite prefixes of `x`. -/
theorem omegaTake_evalInf (M : MealyMachine Q A) (q : Q) (x : ℕ → A) (n : ℕ) :
    WordInf.omegaTake (M.evalInf q x) n = M.evalWord q (WordInf.omegaTake x n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [WordInf.omegaTake_succ, WordInf.omegaTake_succ, evalWord_concat, ih]
    rfl

/-- The finite approximations `q * x[0, n]` converge to `q * x` in the prefix ultrametric on
`WordInf A`. -/
theorem tendsto_finite_evalWord_evalInf (M : MealyMachine Q A) (q : Q) (x : ℕ → A) :
    Filter.Tendsto
      (fun n : ℕ ↦ WordInf.finite (M.evalWord q (WordInf.omegaTake x (n + 1))))
      Filter.atTop
      (nhds (WordInf.infinite (M.evalInf q x))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hne : WordInf.finite (M.evalWord q (WordInf.omegaTake x (n + 1))) ≠
      WordInf.infinite (M.evalInf q x) := by simp
  have hu : WordInf.omegaTake (M.evalInf q x) (n + 1) ∈
      (WordInf.finite (M.evalWord q (WordInf.omegaTake x (n + 1)))).prefixSet ∩
        (WordInf.infinite (M.evalInf q x)).prefixSet := by
    refine ⟨?_, ?_⟩
    · rw [WordInf.mem_prefixSet_finite_iff, omegaTake_evalInf]
    · rw [WordInf.mem_prefixSet_infinite_iff, WordInf.length_omegaTake]
  have hlen_le : n + 1 ≤ WordInf.maxCommonPrefixLen _ _ hne := by
    have hmem : n + 1 ∈ WordInf.commonPrefixLenSet
        (WordInf.finite (M.evalWord q (WordInf.omegaTake x (n + 1))))
        (WordInf.infinite (M.evalInf q x)) :=
      ⟨WordInf.omegaTake (M.evalInf q x) (n + 1), hu, WordInf.length_omegaTake _ _⟩
    exact (WordInf.isGreatest_maxCommonPrefixLen hne).2 hmem
  have hdist_le : dist (WordInf.finite (M.evalWord q (WordInf.omegaTake x (n + 1))))
      (WordInf.infinite (M.evalInf q x)) ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    rw [WordInf.dist_of_ne hne]
    have hpow : (2 : ℝ) ^ (-(WordInf.maxCommonPrefixLen _ _ hne : ℤ)) ≤
        (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    refine hpow.trans_eq ?_
    rw [zpow_neg, zpow_natCast, inv_eq_one_div, one_div_pow]
  have hpow_le : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ N :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  exact hdist_le.trans_lt (hpow_le.trans_lt hN)

/-- Permutation of `List A` induced by state `q : Q` of an invertible Mealy machine `M`. -/
noncomputable def statePerm (M : MealyMachine Q A) (hM : M.IsInvertible) (q : Q) :
    Equiv.Perm (List A) :=
  (M.toMealyAutomaton hM).toPerm q

/-- Evaluation of `M.statePerm hM q` on a finite word `u` equals `M.evalWord q u`. -/
@[simp]
theorem statePerm_apply (M : MealyMachine Q A) (hM : M.IsInvertible) (q : Q) (u : List A) :
    M.statePerm hM q u = M.evalWord q u :=
  M.toMealyAutomaton_evalFun hM q u

/-- Automaton group $\Gamma(\mathcal{M})$ generated by the state permutations under postfix
composition, realized as a subgroup of `(Equiv.Perm (List A))ᵐᵒᵖ`. -/
noncomputable def automatonGroup (M : MealyMachine Q A) (hM : M.IsInvertible) :
    Subgroup (Equiv.Perm (List A))ᵐᵒᵖ :=
  Subgroup.closure (Set.range fun q : Q ↦ MulOpposite.op (M.statePerm hM q))

/-- Definitional unfolding of `MealyMachine.automatonGroup`. -/
theorem automatonGroup_def (M : MealyMachine Q A) (hM : M.IsInvertible) :
    M.automatonGroup hM =
      Subgroup.closure (Set.range fun q : Q ↦ MulOpposite.op (M.statePerm hM q)) := rfl

/-- The image of `((M.toMealyAutomaton hM).automatonGroup)ᵐᵒᵖ` under `x ↦ op (toPerm x.unop)`
equals the underlying set of `M.automatonGroup hM`. -/
theorem range_op_toPerm_eq_automatonGroup (M : MealyMachine Q A) (hM : M.IsInvertible) :
    Set.range (fun x : ((M.toMealyAutomaton hM).automatonGroup)ᵐᵒᵖ ↦
        MulOpposite.op (_root_.TreeAut.toPerm x.unop.1)) =
      (M.automatonGroup hM : Set (Equiv.Perm (List A))ᵐᵒᵖ) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨⟨g, hg⟩⟩, rfl⟩
    change MulOpposite.op (_root_.TreeAut.toPerm g) ∈ M.automatonGroup hM
    rw [MealyAutomaton.automatonGroup_def, MealyAutomaton.stateSet_def] at hg
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨q, rfl⟩ := hg
      exact Subgroup.subset_closure ⟨q, rfl⟩
    | one =>
      simp
    | mul g₁ g₂ _ _ ih₁ ih₂ =>
      have heq : MulOpposite.op (_root_.TreeAut.toPerm (g₁ * g₂)) =
          MulOpposite.op (_root_.TreeAut.toPerm g₂) *
            MulOpposite.op (_root_.TreeAut.toPerm g₁) := by
        simp
      rw [heq]
      exact (M.automatonGroup hM).mul_mem ih₂ ih₁
    | inv g _ ih =>
      have heq : MulOpposite.op (_root_.TreeAut.toPerm g⁻¹) =
          (MulOpposite.op (_root_.TreeAut.toPerm g))⁻¹ := by
        simp
      rw [heq]
      exact (M.automatonGroup hM).inv_mem ih
  · intro x hx
    change x ∈ M.automatonGroup hM at hx
    rw [automatonGroup_def] at hx
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨q, rfl⟩ := hy
      exact ⟨MulOpposite.op ⟨(M.toMealyAutomaton hM).toTreeAut q,
        (M.toMealyAutomaton hM).toTreeAut_mem_automatonGroup q⟩, rfl⟩
    | one =>
      exact ⟨1, by simp⟩
    | mul x₁ x₂ _ _ ih₁ ih₂ =>
      obtain ⟨y₁, rfl⟩ := ih₁
      obtain ⟨y₂, rfl⟩ := ih₂
      exact ⟨y₁ * y₂, by simp⟩
    | inv x _ ih =>
      obtain ⟨y, rfl⟩ := ih
      exact ⟨y⁻¹, by simp⟩

/-- Canonical group isomorphism between the postfix-composition automaton group
`M.automatonGroup hM` and the opposite group `((M.toMealyAutomaton hM).automatonGroup)ᵐᵒᵖ`. -/
noncomputable def automatonGroupMulEquivTreeAutOpp (M : MealyMachine Q A) (hM : M.IsInvertible) :
    M.automatonGroup hM ≃* ((M.toMealyAutomaton hM).automatonGroup)ᵐᵒᵖ :=
  let toPermOpp : ((M.toMealyAutomaton hM).automatonGroup)ᵐᵒᵖ →* M.automatonGroup hM :=
    { toFun := fun x ↦ ⟨MulOpposite.op (_root_.TreeAut.toPerm x.unop.1), by
        have hmem : MulOpposite.op (_root_.TreeAut.toPerm x.unop.1) ∈
            (M.automatonGroup hM : Set (Equiv.Perm (List A))ᵐᵒᵖ) := by
          rw [← range_op_toPerm_eq_automatonGroup M hM]
          exact ⟨x, rfl⟩
        exact hmem⟩
      map_one' := by ext1; simp
      map_mul' := fun x y ↦ by ext1; simp }
  have hbij : Function.Bijective toPermOpp := by
    refine ⟨fun x y h ↦ ?_, fun y ↦ ?_⟩
    · have h1 : _root_.TreeAut.toPerm x.unop.1 = _root_.TreeAut.toPerm y.unop.1 :=
        MulOpposite.op_injective (congrArg Subtype.val h)
      exact MulOpposite.unop_injective (Subtype.ext (_root_.TreeAut.toPerm_injective h1))
    · have hy : y.1 ∈ (M.automatonGroup hM : Set (Equiv.Perm (List A))ᵐᵒᵖ) := y.2
      rw [← range_op_toPerm_eq_automatonGroup M hM] at hy
      obtain ⟨x, hx⟩ := hy
      exact ⟨x, Subtype.ext hx⟩
  (MulEquiv.ofBijective toPermOpp hbij).symm

/-- Applying the inverse of `M.automatonGroupMulEquivTreeAutOpp hM` recovers the opposite of
`TreeAut.toPerm`. -/
@[simp]
theorem automatonGroupMulEquivTreeAutOpp_symm_coe (M : MealyMachine Q A) (hM : M.IsInvertible)
    (x : ((M.toMealyAutomaton hM).automatonGroup)ᵐᵒᵖ) :
    ((M.automatonGroupMulEquivTreeAutOpp hM).symm x).1 =
      MulOpposite.op (_root_.TreeAut.toPerm x.unop.1) := rfl

/-- Evaluating `M.automatonGroupMulEquivTreeAutOpp hM` on a state generator `op (M.statePerm hM q)`
yields `op ((M.toMealyAutomaton hM).toTreeAut q)`. -/
@[simp]
theorem automatonGroupMulEquivTreeAutOpp_gen (M : MealyMachine Q A) (hM : M.IsInvertible)
    (q : Q) :
    M.automatonGroupMulEquivTreeAutOpp hM
        ⟨MulOpposite.op (M.statePerm hM q), Subgroup.subset_closure ⟨q, rfl⟩⟩ =
      MulOpposite.op ⟨(M.toMealyAutomaton hM).toTreeAut q,
        (M.toMealyAutomaton hM).toTreeAut_mem_automatonGroup q⟩ := by
  apply (M.automatonGroupMulEquivTreeAutOpp hM).symm.injective
  ext1
  rw [MulEquiv.symm_apply_apply, automatonGroupMulEquivTreeAutOpp_symm_coe]
  rfl

/-- Applying `M.automatonGroupMulEquivTreeAutOpp hM` preserves the underlying word permutation
up to `MulOpposite.unop`. -/
@[simp]
theorem automatonGroupMulEquivTreeAutOpp_apply_toPerm (M : MealyMachine Q A)
    (hM : M.IsInvertible) (x : M.automatonGroup hM) :
    _root_.TreeAut.toPerm ((M.automatonGroupMulEquivTreeAutOpp hM x).unop.1) = x.1.unop := by
  have h := congrArg (fun y : M.automatonGroup hM ↦ y.1)
    ((M.automatonGroupMulEquivTreeAutOpp hM).symm_apply_apply x)
  rw [automatonGroupMulEquivTreeAutOpp_symm_coe] at h
  exact congrArg MulOpposite.unop h

/-- Canonical group isomorphism between the postfix-composition automaton group
`M.automatonGroup hM` and `(M.toMealyAutomaton hM).automatonGroup`. -/
noncomputable def automatonGroupMulEquivTreeAut (M : MealyMachine Q A) (hM : M.IsInvertible) :
    M.automatonGroup hM ≃* (M.toMealyAutomaton hM).automatonGroup :=
  (M.automatonGroupMulEquivTreeAutOpp hM).trans
    (MulEquiv.inv' ((M.toMealyAutomaton hM).automatonGroup)).symm

/-- Evaluating the inverse of `M.automatonGroupMulEquivTreeAut hM` on `g` yields
`MulOpposite.op (TreeAut.toPerm g.1)⁻¹`. -/
@[simp]
theorem automatonGroupMulEquivTreeAut_symm_coe (M : MealyMachine Q A) (hM : M.IsInvertible)
    (g : (M.toMealyAutomaton hM).automatonGroup) :
    ((M.automatonGroupMulEquivTreeAut hM).symm g).1 =
      MulOpposite.op (_root_.TreeAut.toPerm g.1)⁻¹ := by
  simp [automatonGroupMulEquivTreeAut]

/-- Evaluating `M.automatonGroupMulEquivTreeAut hM` on a state generator
`op (M.statePerm hM q)` yields `((M.toMealyAutomaton hM).toTreeAut q)⁻¹`. -/
@[simp]
theorem automatonGroupMulEquivTreeAut_gen (M : MealyMachine Q A) (hM : M.IsInvertible) (q : Q) :
    M.automatonGroupMulEquivTreeAut hM
        ⟨MulOpposite.op (M.statePerm hM q), Subgroup.subset_closure ⟨q, rfl⟩⟩ =
      ⟨((M.toMealyAutomaton hM).toTreeAut q)⁻¹,
        ((M.toMealyAutomaton hM).automatonGroup).inv_mem
          ((M.toMealyAutomaton hM).toTreeAut_mem_automatonGroup q)⟩ := by
  rw [automatonGroupMulEquivTreeAut, MulEquiv.trans_apply, automatonGroupMulEquivTreeAutOpp_gen]
  rfl

/-- Applying `M.automatonGroupMulEquivTreeAut hM` sends `x` to an automorphism whose underlying
permutation is `(x.1.unop)⁻¹`. -/
@[simp]
theorem automatonGroupMulEquivTreeAut_apply_toPerm (M : MealyMachine Q A)
    (hM : M.IsInvertible) (x : M.automatonGroup hM) :
    _root_.TreeAut.toPerm (M.automatonGroupMulEquivTreeAut hM x).1 = (x.1.unop)⁻¹ := by
  have h := congrArg (fun y : M.automatonGroup hM ↦ y.1)
    ((M.automatonGroupMulEquivTreeAut hM).symm_apply_apply x)
  rw [automatonGroupMulEquivTreeAut_symm_coe] at h
  have h1 := congrArg MulOpposite.unop h
  rw [MulOpposite.unop_op] at h1
  exact inv_eq_iff_eq_inv.mp h1

end MealyMachine

end MealyMachines

/-! ### 3. Sequential Functions, Remainders, and Initial Mealy Machines -/

section SequentialFunctions

/-- A word map `f : List A → List B` is sequential if it preserves word lengths and the prefix
relation `List.IsPrefix`. -/
def IsSequential {A B : Type*} (f : List A → List B) : Prop :=
  (∀ u : List A, u.length = (f u).length) ∧ ∀ ⦃u v : List A⦄, u <+: v → f u <+: f v

/-- Definitional unfolding of `TreeAut.IsSequential`. -/
theorem isSequential_def {A B : Type*} (f : List A → List B) :
    IsSequential f =
      ((∀ u : List A, u.length = (f u).length) ∧ ∀ ⦃u v : List A⦄, u <+: v → f u <+: f v) :=
  rfl

/-- `IsSequential f` holds iff `f` preserves word lengths and prefixes. -/
@[grind =]
theorem isSequential_iff {A B : Type*} {f : List A → List B} :
    IsSequential f ↔
      (∀ u : List A, u.length = (f u).length) ∧ ∀ ⦃u v : List A⦄, u <+: v → f u <+: f v :=
  Iff.rfl

namespace IsSequential

/-- A sequential function preserves word lengths. -/
theorem length_apply {A B : Type*} {f : List A → List B} (hf : IsSequential f) (u : List A) :
    (f u).length = u.length :=
  (hf.1 u).symm

/-- A sequential function maps the empty word to the empty word. -/
theorem apply_nil {A B : Type*} {f : List A → List B} (hf : IsSequential f) :
    f [] = [] := by
  rw [← List.length_eq_zero_iff, hf.length_apply, List.length_nil]

/-- A sequential function preserves the prefix relation on finite words. -/
theorem isPrefix {A B : Type*} {f : List A → List B} (hf : IsSequential f)
    {u v : List A} (h : u <+: v) : f u <+: f v :=
  hf.2 h

/-- The identity map on `List A` is sequential. -/
theorem id {A : Type*} : IsSequential (fun u : List A ↦ u) :=
  ⟨fun _ ↦ rfl, fun _ _ h ↦ h⟩

/-- The composition of two sequential functions is sequential. -/
theorem comp {A B C : Type*} {f : List A → List B} {g : List B → List C}
    (hg : IsSequential g) (hf : IsSequential f) : IsSequential (g ∘ f) :=
  ⟨fun u ↦ (hf.1 u).trans (hg.1 (f u)), fun _ _ h ↦ hg.2 (hf.2 h)⟩

/-- A sequential function maps common prefixes of two finite words into common prefixes of
their images. -/
theorem mem_prefixSet_inter {A B : Type*} {f : List A → List B} (hf : IsSequential f)
    {u v w : List A} (h : u ∈ (WordInf.finite v).prefixSet ∩ (WordInf.finite w).prefixSet) :
    f u ∈ (WordInf.finite (f v)).prefixSet ∩ (WordInf.finite (f w)).prefixSet := by
  simp only [Set.mem_inter_iff, WordInf.mem_prefixSet_finite_iff] at h ⊢
  exact ⟨hf.isPrefix h.1, hf.isPrefix h.2⟩

end IsSequential

/-- Every state evaluation `M.evalWord q` of a Mealy machine is a sequential function. -/
theorem MealyMachine.isSequential_evalWord {Q A : Type*} [Finite Q] [Nonempty Q]
    [Finite A] [Nonempty A] (M : MealyMachine Q A) (q : Q) :
    IsSequential (M.evalWord q) := by
  refine ⟨fun u ↦ (M.length_evalWord q u).symm, fun u v h ↦ ?_⟩
  obtain ⟨w, rfl⟩ := h
  rw [M.evalWord_append]
  exact List.prefix_append _ _

/-- Remainder `f_u(v)` of a word function `f : List A → List B` after reading prefix `u`,
defined by dropping `u.length` letters from `f (u ++ v)`. -/
def sequentialRemainder {A B : Type*} (f : List A → List B) (u v : List A) : List B :=
  (f (u ++ v)).drop u.length

/-- Definitional unfolding of `TreeAut.sequentialRemainder`. -/
theorem sequentialRemainder_def {A B : Type*} (f : List A → List B) (u v : List A) :
    sequentialRemainder f u v = (f (u ++ v)).drop u.length := rfl

/-- The remainder of any word function at the empty prefix `[]` is the function itself. -/
@[simp, grind =]
theorem sequentialRemainder_nil {A B : Type*} (f : List A → List B) :
    sequentialRemainder f [] = f := by
  funext v
  simp [sequentialRemainder]

/-- The remainder `sequentialRemainder f u` of a sequential function maps `[]` to `[]`. -/
@[simp, grind =]
theorem IsSequential.sequentialRemainder_apply_nil {A B : Type*} {f : List A → List B}
    (hf : IsSequential f) (u : List A) :
    sequentialRemainder f u [] = [] := by
  simp [sequentialRemainder, hf.length_apply u]

/-- The remainder of a sequential function preserves word lengths. -/
@[simp, grind =]
theorem IsSequential.length_sequentialRemainder {A B : Type*} {f : List A → List B}
    (hf : IsSequential f) (u v : List A) :
    (sequentialRemainder f u v).length = v.length := by
  rw [sequentialRemainder, List.length_drop, hf.length_apply, List.length_append,
    Nat.add_sub_cancel_left]

namespace IsSequential

/-- Concatenation splitting formula $f(u v) = f(u) f_u(v)$ for a sequential function $f$. -/
theorem apply_append {A B : Type*} {f : List A → List B} (hf : IsSequential f)
    (u v : List A) : f (u ++ v) = f u ++ sequentialRemainder f u v := by
  have hpref : f u <+: f (u ++ v) := hf.isPrefix (List.prefix_append u v)
  rw [List.prefix_iff_eq_take, hf.length_apply] at hpref
  conv_lhs => rw [← List.take_append_drop u.length (f (u ++ v)), ← hpref]
  rfl

/-- Every remainder `sequentialRemainder f u` of a sequential function `f` is sequential. -/
theorem sequentialRemainder {A B : Type*} {f : List A → List B} (hf : IsSequential f)
    (u : List A) : IsSequential (TreeAut.sequentialRemainder f u) := by
  refine ⟨fun v ↦ (hf.length_sequentialRemainder u v).symm, fun v w h ↦ ?_⟩
  have hpref : f (u ++ v) <+: f (u ++ w) := hf.isPrefix ((List.prefix_append_right_inj u).mpr h)
  rw [hf.apply_append u v, hf.apply_append u w] at hpref
  exact (List.prefix_append_right_inj (f u)).mp hpref

/-- Splitting law $f_u(v w) = f_u(v) f_{u v}(w)$ for remainders of a sequential function. -/
theorem sequentialRemainder_apply_append {A B : Type*} {f : List A → List B}
    (hf : IsSequential f) (u v w : List A) :
    TreeAut.sequentialRemainder f u (v ++ w) =
      TreeAut.sequentialRemainder f u v ++ TreeAut.sequentialRemainder f (u ++ v) w := by
  apply List.append_cancel_left (as := f u)
  rw [← hf.apply_append u (v ++ w), ← List.append_assoc, hf.apply_append (u ++ v) w,
    hf.apply_append u v, List.append_assoc]

/-- Equal remainders remain equal after extending both prefixes by the same suffix `v`. -/
theorem sequentialRemainder_append_eq_of_eq {A B : Type*} {f : List A → List B}
    (hf : IsSequential f) {u u' : List A}
    (h : TreeAut.sequentialRemainder f u = TreeAut.sequentialRemainder f u') :
    ∀ v : List A,
      TreeAut.sequentialRemainder f (u ++ v) = TreeAut.sequentialRemainder f (u' ++ v) := by
  intro v
  funext w
  apply List.append_cancel_left (as := TreeAut.sequentialRemainder f u v)
  have h1 := hf.sequentialRemainder_apply_append u v w
  have h2 := hf.sequentialRemainder_apply_append u' v w
  rw [← h] at h2
  exact h1.symm.trans h2

/-- Cocycle identity $f_{u v} = (f_u)_v$ for remainders of a sequential function. -/
theorem sequentialRemainder_append {A B : Type*} {f : List A → List B}
    (hf : IsSequential f) (u v : List A) :
    TreeAut.sequentialRemainder f (u ++ v) =
      TreeAut.sequentialRemainder (TreeAut.sequentialRemainder f u) v := by
  funext w
  apply List.append_cancel_left (as := TreeAut.sequentialRemainder f u v)
  rw [← hf.sequentialRemainder_apply_append, ← (hf.sequentialRemainder u).apply_append]

/-- Composition remainder formula `(g ∘ f)_u = g_{f u} ∘ f_u` for sequential functions
`f : List A → List B` and `g : List B → List C`. -/
theorem sequentialRemainder_comp {A B C : Type*} {f : List A → List B} {g : List B → List C}
    (hf : IsSequential f) (hg : IsSequential g) (u : List A) :
    TreeAut.sequentialRemainder (g ∘ f) u =
      TreeAut.sequentialRemainder g (f u) ∘ TreeAut.sequentialRemainder f u := by
  funext v
  apply List.append_cancel_left (as := g (f u))
  have happ : (g ∘ f) (u ++ v) = g (f u) ++ TreeAut.sequentialRemainder (g ∘ f) u v :=
    (hg.comp hf).apply_append u v
  rw [← happ, Function.comp_apply, hf.apply_append u v,
    hg.apply_append (f u) (TreeAut.sequentialRemainder f u v)]
  rfl

end IsSequential

/-- Concrete witness on `Fin 2` showing that under literal postfix composition
`fun x ↦ f (g x)`, the remainder of the composite does not equal
`sequentialRemainder g (f u) ∘ sequentialRemainder f u` or
`sequentialRemainder f u ∘ sequentialRemainder g (f u)`. -/
theorem exists_counterexample_sequentialRemainder_rev_comp :
    ∃ (f g : List (Fin 2) → List (Fin 2)) (u : List (Fin 2)),
      IsSequential f ∧ IsSequential g ∧
        sequentialRemainder (fun x ↦ f (g x)) u ≠
          sequentialRemainder g (f u) ∘ sequentialRemainder f u ∧
        sequentialRemainder (fun x ↦ f (g x)) u ≠
          sequentialRemainder f u ∘ sequentialRemainder g (f u) := by
  let f : List (Fin 2) → List (Fin 2)
    | [] => []
    | a :: v => 0 :: List.replicate v.length a
  let g : List (Fin 2) → List (Fin 2)
    | [] => []
    | _ :: v => 1 :: v
  have hf : IsSequential f := by
    refine ⟨fun u ↦ ?_, fun u v huv ↦ ?_⟩
    · cases u with
      | nil => rfl
      | cons a v => simp [f]
    · cases u with
      | nil => exact List.nil_prefix
      | cons a u' =>
        cases v with
        | nil => simp at huv
        | cons b v' =>
          obtain ⟨rfl, hu'v'⟩ := List.cons_prefix_cons.mp huv
          refine List.cons_prefix_cons.mpr ⟨rfl, ?_⟩
          rw [List.prefix_iff_eq_take]
          simp [List.take_replicate, hu'v'.length_le]
  have hg : IsSequential g := by
    refine ⟨fun u ↦ ?_, fun u v huv ↦ ?_⟩
    · cases u with
      | nil => rfl
      | cons a v => simp [g]
    · cases u with
      | nil => exact List.nil_prefix
      | cons a u' =>
        cases v with
        | nil => simp at huv
        | cons b v' =>
          obtain ⟨rfl, hu'v'⟩ := List.cons_prefix_cons.mp huv
          exact List.cons_prefix_cons.mpr ⟨rfl, hu'v'⟩
  refine ⟨f, g, [0], hf, hg, ?_, ?_⟩
  · intro h
    have h0 := congrFun h [0]
    simp [sequentialRemainder, f, g] at h0
  · intro h
    have h0 := congrFun h [0]
    simp [sequentialRemainder, f, g] at h0

/-- The set $Q_f = \{f_u \mid u \in A^*\}$ of all remainders of `f`. -/
def sequentialStateSet {A B : Type*} (f : List A → List B) : Set (List A → List B) :=
  Set.range (sequentialRemainder f)

/-- Definitional unfolding of `TreeAut.sequentialStateSet`. -/
theorem sequentialStateSet_def {A B : Type*} (f : List A → List B) :
    sequentialStateSet f = Set.range (sequentialRemainder f) := rfl

/-- Membership in `TreeAut.sequentialStateSet f`. -/
@[simp, grind =]
theorem mem_sequentialStateSet_iff {A B : Type*} (f : List A → List B) (g : List A → List B) :
    g ∈ sequentialStateSet f ↔ ∃ u : List A, sequentialRemainder f u = g := Iff.rfl

/-- A word map `f : List A → List B` is a restricted sequential function (finite-state
sequential function) if it is sequential and its state set `sequentialStateSet f` is finite. -/
def IsRestrictedSequential {A B : Type*} (f : List A → List B) : Prop :=
  IsSequential f ∧ (sequentialStateSet f).Finite

/-- Definitional unfolding of `TreeAut.IsRestrictedSequential`. -/
theorem isRestrictedSequential_def {A B : Type*} (f : List A → List B) :
    IsRestrictedSequential f = (IsSequential f ∧ (sequentialStateSet f).Finite) := rfl

/-- `IsRestrictedSequential f` holds iff `f` is sequential and `sequentialStateSet f` is
finite. -/
@[grind =]
theorem isRestrictedSequential_iff {A B : Type*} {f : List A → List B} :
    IsRestrictedSequential f ↔ IsSequential f ∧ (sequentialStateSet f).Finite := Iff.rfl

/-- Underlying sequentiality property of a restricted sequential function. -/
theorem IsRestrictedSequential.isSequential {A B : Type*} {f : List A → List B}
    (hf : IsRestrictedSequential f) : IsSequential f := hf.1

/-- Finiteness of the remainder set of a restricted sequential function. -/
theorem IsRestrictedSequential.finite_sequentialStateSet {A B : Type*} {f : List A → List B}
    (hf : IsRestrictedSequential f) : (sequentialStateSet f).Finite := hf.2

/-- An initial Mealy machine $\mathcal{M} = \langle Q, A, q_0, \circ, * \rangle$ equipping a
Mealy machine with a distinguished initial state `q₀ : Q`. -/
@[ext]
structure InitialMealyMachine (Q A : Type*) [Finite Q] [Nonempty Q] [Finite A] [Nonempty A]
    extends MealyMachine Q A where
  /-- Initial state of the machine. -/
  q₀ : Q

/-- A word map `f : List A → List A` over a finite nonempty alphabet `A` is a restricted
sequential function if and only if it is realized as the initial-state word evaluation of some
initial Mealy machine. -/
theorem isRestrictedSequential_iff_exists_initialMealyMachine {A : Type u}
    [Finite A] [Nonempty A] (f : List A → List A) :
    IsRestrictedSequential f ↔
      ∃ (Q : Type u) (_ : Finite Q) (_ : Nonempty Q) (M : InitialMealyMachine Q A),
        ∀ v : List A, f v = M.evalWord M.q₀ v := by
  constructor
  · intro hf
    let Q : Type u := ↥(sequentialStateSet f)
    have hFinQ : Finite Q := hf.finite_sequentialStateSet.to_subtype
    have hNonQ : Nonempty Q := ⟨⟨sequentialRemainder f [], ⟨[], rfl⟩⟩⟩
    have hseq : ∀ q : Q, IsSequential q.1 := fun q ↦ by
      obtain ⟨u, hu⟩ := q.2
      rw [← hu]
      exact hf.isSequential.sequentialRemainder u
    let M : InitialMealyMachine Q A :=
      { step := fun q a ↦ ⟨sequentialRemainder q.1 [a], by
          obtain ⟨u, hu⟩ := q.2
          exact ⟨u ++ [a], by rw [hf.isSequential.sequentialRemainder_append, hu]⟩⟩
        out := fun q a ↦ (q.1 [a]).head (by
          intro hnil
          have hlen := (hseq q).length_apply [a]
          rw [hnil, List.length_nil, List.length_singleton] at hlen
          exact Nat.zero_ne_one hlen)
        q₀ := ⟨sequentialRemainder f [], ⟨[], rfl⟩⟩ }
    have heval : ∀ (q : Q) (v : List A), M.evalWord q v = q.1 v := by
      intro q v
      induction v generalizing q with
      | nil => rw [MealyMachine.evalWord_nil, (hseq q).apply_nil]
      | cons a v ih =>
        have hlen1 : (q.1 [a]).length = 1 := (hseq q).length_apply [a]
        obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hlen1
        have hout : M.out q a = b := by
          have hhead : M.out q a = (q.1 [a]).head (by
            intro hnil
            rw [hnil, List.length_nil] at hlen1
            exact Nat.zero_ne_one hlen1) := rfl
          simp only [hhead, hb, List.head_cons]
        have hstep : (M.step q a).1 = sequentialRemainder q.1 [a] := rfl
        rw [MealyMachine.evalWord_cons, ih (M.step q a), hstep, hout]
        have happ := (hseq q).apply_append [a] v
        rw [List.singleton_append, hb, List.singleton_append] at happ
        exact happ.symm
    refine ⟨Q, hFinQ, hNonQ, M, fun v ↦ ?_⟩
    rw [heval M.q₀ v]
    change f v = sequentialRemainder f [] v
    rw [sequentialRemainder_nil]
  · rintro ⟨Q, hFinQ, hNonQ, M, hf⟩
    have hfeq : f = M.evalWord M.q₀ := funext hf
    rw [hfeq]
    refine ⟨M.isSequential_evalWord M.q₀, ?_⟩
    have hrem : ∀ u : List A,
        sequentialRemainder (M.evalWord M.q₀) u = M.evalWord (M.stepWord M.q₀ u) := by
      intro u
      funext v
      rw [sequentialRemainder_def, MealyMachine.evalWord_append, List.drop_left' (by simp)]
    have hsub : sequentialStateSet (M.evalWord M.q₀) ⊆ Set.range M.evalWord := by
      rintro _ ⟨u, rfl⟩
      exact ⟨M.stepWord M.q₀ u, (hrem u).symm⟩
    exact (Set.finite_range M.evalWord).subset hsub

end SequentialFunctions

end TreeAut

end Papers.arxiv_2202_04107
