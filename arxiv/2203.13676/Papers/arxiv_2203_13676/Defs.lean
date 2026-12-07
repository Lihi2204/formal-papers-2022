module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Imai, "Differential and Integral
   Calculus of Sequence", arXiv:2203.13676 (v4), https://arxiv.org/abs/2203.13676. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Sequence Calculus Foundations (`Defs`)

Fundamental sequence operations, finite differences and sums, constant sequences, and power
sequences for Yusuke Imai, *Differential and Integral Calculus of Sequence* (`arXiv:2203.13676v4`).

## Main declarations

* `Papers.arxiv_2203_13676.shift`: shift operator $\mathcal{S}_k$.
* `Papers.arxiv_2203_13676.insertSeq`, `Papers.arxiv_2203_13676.insertZero`: insertion
  operators $I_\alpha$ and $I_0$.
* `Papers.arxiv_2203_13676.rightDiff`, `Papers.arxiv_2203_13676.leftDiff`: right and left
  sequence differentials $\mathcal{D}_R$ and $\mathcal{D}_L$.
* `Papers.arxiv_2203_13676.rightIntegral`, `Papers.arxiv_2203_13676.leftIntegral`: right and
  left sequence integrals $\mathcal{I}_R^\alpha$ and $\mathcal{I}_L^\alpha$.
* `Papers.arxiv_2203_13676.seqZero`, `Papers.arxiv_2203_13676.seqOne`,
  `Papers.arxiv_2203_13676.seqConst`, `Papers.arxiv_2203_13676.seqAddConst`: constant and
  scalar-offset sequences.
* `Papers.arxiv_2203_13676.seqX`, `Papers.arxiv_2203_13676.seqRpow`,
  `Papers.arxiv_2203_13676.seqPowNat`: power sequences $\{n\}$, $\{n^a\}$, and $\{n^k\}$.
* `Papers.arxiv_2203_13676.seq_binomial`: sequence version of the binomial theorem.

## Source correspondence

* Section 2 (`main.tex:380-564`): Definitions of equivalence, `shift`, pointwise arithmetic,
  `insertSeq`, `rightDiff`, `leftDiff`, `rightIntegral`, `leftIntegral`, and the fundamental
  calculus relations (`main.tex:531-554`, Figure 4).
* Section 3 (`main.tex:584-642`): `seqZero`, `seqOne`, `seqConst`, and identity/constant-sequence
  algebra.
* Section 4 (`main.tex:697-753`): `seqX`, `seqRpow`, exponent laws (Proposition 1), and
  `seq_binomial` (Theorem 1); Introduction binomial theorem.

## Formalization notes

* `main.tex:553` states $\mathcal{S}_1 \mathcal{I}_L^\alpha \mathcal{D}_L \{a_n\} = \{a_n\} - a_0
  + \alpha$, omitting the boundary term $a_{-1}$; the true identity is $\{a_n\} - a_{-1} + \alpha$
  (`shift_one_leftIntegral_leftDiff`, disproved at `main.tex:553` by
  `shift_one_leftIntegral_leftDiff_counterexample`).
* `main.tex:712-725` (Proposition 1) states the additive, subtractive, and multiplicative exponent
  laws for $\{n^a\}$ for all real $a, b$ and all $n \ge 0$. At $n = 0$, negative exponents yield
  singular powers $0^c$ ($c < 0$), causing `0^(1+(-1)) = 1 ≠ 0` (`seqRpow_add_counterexample_zero`)
  and `0^(1-1) = 1 ≠ 0/0` (`seqRpow_sub_counterexample_zero`). Sharp non-singular conditions at
  $n = 0$ and unconditional laws for $1 \le n$ are proved below.
-/

namespace Papers.arxiv_2203_13676

public section

/-! ### Section 2: Sequence Equivalence and Fundamental Operations -/

/-- Equivalence of two sequences `ℕ → α` holds iff they agree at every index `n : ℕ`. -/
theorem seq_eq_iff {α : Type*} (a b : ℕ → α) : a = b ↔ ∀ n : ℕ, a n = b n :=
  funext_iff

/-- Shift operator $\mathcal{S}_k$: `(shift k a) n = a (n + k)`. -/
def shift {α : Type*} (k : ℕ) (a : ℕ → α) (n : ℕ) : α :=
  a (n + k)

lemma shift_def {α : Type*} (k : ℕ) (a : ℕ → α) : shift k a = fun n ↦ a (n + k) := by
  rfl

@[simp]
lemma shift_apply {α : Type*} (k : ℕ) (a : ℕ → α) (n : ℕ) : shift k a n = a (n + k) := by
  rfl

@[simp]
lemma shift_zero {α : Type*} (a : ℕ → α) : shift 0 a = a := by
  ext n
  simp

lemma shift_add {α : Type*} (j k : ℕ) (a : ℕ → α) : shift j (shift k a) = shift (j + k) a := by
  ext n
  simp [Nat.add_assoc]

lemma shift_iterate {α : Type*} (k : ℕ) (a : ℕ → α) : (shift (α := α) 1)^[k] a = shift k a := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, shift_add, Nat.add_comm 1 k]

lemma shift_add_seq {R : Type*} [Add R] (k : ℕ) (a b : ℕ → R) :
    shift k (a + b) = shift k a + shift k b := by
  rfl

lemma shift_sub_seq {R : Type*} [Sub R] (k : ℕ) (a b : ℕ → R) :
    shift k (a - b) = shift k a - shift k b := by
  rfl

lemma shift_mul_seq {R : Type*} [Mul R] (k : ℕ) (a b : ℕ → R) :
    shift k (a * b) = shift k a * shift k b := by
  rfl

lemma shift_smul_seq {R M : Type*} [SMul R M] (k : ℕ) (c : R) (a : ℕ → M) :
    shift k (c • a) = c • shift k a := by
  rfl

lemma shift_sum {ι R : Type*} [AddCommMonoid R] (k : ℕ) (s : Finset ι) (f : ι → ℕ → R) :
    shift k (∑ i ∈ s, f i) = ∑ i ∈ s, shift k (f i) := by
  ext n
  simp

/-- Scalar addition `{a_n + α}` of a constant `c` to every term of a sequence `a`. -/
def seqAddConst {R : Type*} [Add R] (c : R) (a : ℕ → R) (n : ℕ) : R :=
  a n + c

lemma seqAddConst_def {R : Type*} [Add R] (c : R) (a : ℕ → R) :
    seqAddConst c a = fun n ↦ a n + c := by
  rfl

@[simp]
lemma seqAddConst_apply {R : Type*} [Add R] (c : R) (a : ℕ → R) (n : ℕ) :
    seqAddConst c a n = a n + c := by
  rfl

/-- Inverse of a nonvanishing sequence `a`, multiplying termwise to `1`. -/
theorem seq_mul_inv_self {R : Type*} [DivisionRing R] {a : ℕ → R} (ha : ∀ n, a n ≠ 0) :
    a * a⁻¹ = 1 := by
  ext n
  exact mul_inv_cancel₀ (ha n)

/-- Insertion operator $I_\alpha$: prepends `α` at index `0` and shifts `a` by one position. -/
def insertSeq {α : Type*} (x : α) (a : ℕ → α) : ℕ → α
  | 0 => x
  | n + 1 => a n

lemma insertSeq_def {α : Type*} (x : α) (a : ℕ → α) :
    insertSeq x a = fun n ↦ match n with | 0 => x | k + 1 => a k := by
  ext n
  cases n <;> rfl

@[simp]
lemma insertSeq_zero {α : Type*} (x : α) (a : ℕ → α) : insertSeq x a 0 = x := by
  rfl

@[simp]
lemma insertSeq_succ {α : Type*} (x : α) (a : ℕ → α) (n : ℕ) : insertSeq x a (n + 1) = a n := by
  rfl

/-- Zero insertion operator $I_0$. -/
def insertZero {R : Type*} [Zero R] (a : ℕ → R) : ℕ → R :=
  insertSeq 0 a

lemma insertZero_def {R : Type*} [Zero R] (a : ℕ → R) : insertZero a = insertSeq 0 a := by
  rfl

@[simp]
lemma insertZero_zero {R : Type*} [Zero R] (a : ℕ → R) : insertZero a 0 = 0 := by
  rfl

@[simp]
lemma insertZero_succ {R : Type*} [Zero R] (a : ℕ → R) (n : ℕ) : insertZero a (n + 1) = a n := by
  rfl

/-- Relation $\mathcal{S}_1 I_\alpha \{a_n\} = \{a_n\}$. -/
@[simp]
theorem shift_one_insertSeq {α : Type*} (x : α) (a : ℕ → α) :
    shift 1 (insertSeq x a) = a := by
  ext n
  simp

@[simp]
theorem shift_one_insertZero {R : Type*} [Zero R] (a : ℕ → R) :
    shift 1 (insertZero a) = a :=
  shift_one_insertSeq 0 a

/-- Iterated zero insertion $I_0^k \{a_n\}$ equals `0` for `n < k` and `a (n - k)` for `k ≤ n`. -/
theorem insertZero_iterate_apply {R : Type*} [Zero R] (k : ℕ) (a : ℕ → R) (n : ℕ) :
    insertZero^[k] a n = if n < k then 0 else a (n - k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    cases n with
    | zero => simp
    | succ n =>
      rw [insertZero_succ, ih]
      simp [Nat.succ_sub_succ]

lemma insertZero_add {R : Type*} [AddMonoid R] (a b : ℕ → R) :
    insertZero (a + b) = insertZero a + insertZero b := by
  ext n
  cases n <;> simp

lemma insertZero_smul {R M : Type*} [Zero M] [SMulZeroClass R M] (c : R) (a : ℕ → M) :
    insertZero (c • a) = c • insertZero a := by
  ext n
  cases n <;> simp

lemma insertZero_iterate_add {R : Type*} [AddMonoid R] (k : ℕ) (a b : ℕ → R) :
    insertZero^[k] (a + b) = insertZero^[k] a + insertZero^[k] b := by
  ext n
  simp [insertZero_iterate_apply]
  split_ifs <;> simp

lemma insertZero_iterate_smul {R M : Type*} [Zero M] [SMulZeroClass R M]
    (k : ℕ) (c : R) (a : ℕ → M) :
    insertZero^[k] (c • a) = c • insertZero^[k] a := by
  ext n
  simp [insertZero_iterate_apply]

lemma shift_insertZero_iterate_of_zero {R : Type*} [Zero R] {k n : ℕ} {a : ℕ → R}
    (hk : k ≤ n) (ha : ∀ i < n, a i = 0) :
    insertZero^[n - k] (shift n a) = shift k a := by
  ext m
  rw [insertZero_iterate_apply, shift_apply, shift_apply]
  split_ifs with hm
  · exact (ha _ (by omega)).symm
  · congr 1
    omega

/-! ### Section 2.4: Sequence Differentials and Integrals -/

/-- Right differential $\mathcal{D}_R \{a_n\} = \{a_{n+1} - a_n\}$. -/
def rightDiff {R : Type*} [Sub R] (a : ℕ → R) (n : ℕ) : R :=
  a (n + 1) - a n

lemma rightDiff_def {R : Type*} [Sub R] (a : ℕ → R) :
    rightDiff a = fun n ↦ a (n + 1) - a n := by
  rfl

@[simp]
lemma rightDiff_apply {R : Type*} [Sub R] (a : ℕ → R) (n : ℕ) :
    rightDiff a n = a (n + 1) - a n := by
  rfl

/-- Bridge to Mathlib's forward difference operator `fwdDiff 1`. -/
theorem rightDiff_eq_fwdDiff {R : Type*} [AddCommGroup R] (a : ℕ → R) :
    rightDiff a = fwdDiff (1 : ℕ) a := by
  ext n
  rw [rightDiff_apply]
  rfl

/-- Left differential $\mathcal{D}_L \{a_n\} = \{a_n - a_{n-1}\}$ with explicit boundary term
$a_{-1}$. -/
def leftDiff {R : Type*} [Sub R] (aNeg1 : R) (a : ℕ → R) : ℕ → R
  | 0 => a 0 - aNeg1
  | n + 1 => a (n + 1) - a n

lemma leftDiff_def {R : Type*} [Sub R] (aNeg1 : R) (a : ℕ → R) :
    leftDiff aNeg1 a = fun n ↦ match n with | 0 => a 0 - aNeg1 | k + 1 => a (k + 1) - a k := by
  ext n
  cases n <;> rfl

@[simp]
lemma leftDiff_zero {R : Type*} [Sub R] (aNeg1 : R) (a : ℕ → R) :
    leftDiff aNeg1 a 0 = a 0 - aNeg1 := by
  rfl

@[simp]
lemma leftDiff_succ {R : Type*} [Sub R] (aNeg1 : R) (a : ℕ → R) (n : ℕ) :
    leftDiff aNeg1 a (n + 1) = a (n + 1) - a n := by
  rfl

/-- Relation $\mathcal{D}_R = \mathcal{S}_1 \mathcal{D}_L$ (independent of $a_{-1}$). -/
theorem shift_one_leftDiff {R : Type*} [Sub R] (aNeg1 : R) (a : ℕ → R) :
    shift 1 (leftDiff aNeg1 a) = rightDiff a := by
  ext n
  simp

/-- Right integral $\mathcal{I}_R^\alpha \{a_n\} = \{\sum_{k=0}^n a_k\} + \alpha$. -/
def rightIntegral {R : Type*} [AddCommMonoid R] (α : R) (a : ℕ → R) (n : ℕ) : R :=
  (∑ k ∈ Finset.range (n + 1), a k) + α

lemma rightIntegral_def {R : Type*} [AddCommMonoid R] (α : R) (a : ℕ → R) :
    rightIntegral α a = fun n ↦ (∑ k ∈ Finset.range (n + 1), a k) + α := by
  rfl

@[simp]
lemma rightIntegral_apply {R : Type*} [AddCommMonoid R] (α : R) (a : ℕ → R) (n : ℕ) :
    rightIntegral α a n = (∑ k ∈ Finset.range (n + 1), a k) + α := by
  rfl

/-- Left integral $\mathcal{I}_L^\alpha \{a_n\} = \{\sum_{k=0}^{n-1} a_k\} + \alpha$, where
the empty sum at `n = 0` is `0`. -/
def leftIntegral {R : Type*} [AddCommMonoid R] (α : R) (a : ℕ → R) (n : ℕ) : R :=
  (∑ k ∈ Finset.range n, a k) + α

lemma leftIntegral_def {R : Type*} [AddCommMonoid R] (α : R) (a : ℕ → R) :
    leftIntegral α a = fun n ↦ (∑ k ∈ Finset.range n, a k) + α := by
  rfl

@[simp]
lemma leftIntegral_apply {R : Type*} [AddCommMonoid R] (α : R) (a : ℕ → R) (n : ℕ) :
    leftIntegral α a n = (∑ k ∈ Finset.range n, a k) + α := by
  rfl

lemma insertZero_leftIntegral_zero {R : Type*} [AddCommMonoid R] (a : ℕ → R) :
    insertZero (leftIntegral (0 : R) a) = leftIntegral (0 : R) (insertZero a) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp only [insertZero_succ, leftIntegral_apply, add_zero, Finset.sum_range_succ']
    simp

/-- Relation $\mathcal{I}_R^\alpha = \mathcal{S}_1 \mathcal{I}_L^\alpha$. -/
theorem shift_one_leftIntegral {R : Type*} [AddCommMonoid R] (α : R) (a : ℕ → R) :
    shift 1 (leftIntegral α a) = rightIntegral α a := by
  ext n
  simp

/-- $\mathcal{D}_L \mathcal{I}_R^\alpha \{a_n\} = \{a_n\}$ when the boundary term of
$\mathcal{I}_R^\alpha \{a_n\}$ at $-1$ is $\alpha$. -/
theorem leftDiff_rightIntegral {R : Type*} [AddCommGroup R] (α : R) (a : ℕ → R) :
    leftDiff α (rightIntegral α a) = a := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp only [leftDiff_succ, rightIntegral_apply, Finset.sum_range_succ]
    abel

/-- $\mathcal{I}_R^\alpha \mathcal{D}_L \{a_n\} = \{a_n\} - a_{-1} + \alpha$. -/
theorem rightIntegral_leftDiff {R : Type*} [AddCommGroup R] (α aNeg1 : R) (a : ℕ → R) (n : ℕ) :
    rightIntegral α (leftDiff aNeg1 a) n = a n - aNeg1 + α := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [rightIntegral_apply, Finset.sum_range_succ]
    have hprev : (∑ k ∈ Finset.range (n + 1), leftDiff aNeg1 a k) + α = a n - aNeg1 + α := by
      simpa [rightIntegral_apply] using ih
    have hsum : ∑ k ∈ Finset.range (n + 1), leftDiff aNeg1 a k = a n - aNeg1 := by
      have := congrArg (· - α) hprev
      simpa using this
    rw [hsum, leftDiff_succ]
    abel

/-- $\mathcal{D}_R \mathcal{I}_L^\alpha \{a_n\} = \{a_n\}$. -/
theorem rightDiff_leftIntegral {R : Type*} [AddCommGroup R] (α : R) (a : ℕ → R) :
    rightDiff (leftIntegral α a) = a := by
  ext n
  simp only [rightDiff_apply, leftIntegral_apply, Finset.sum_range_succ]
  abel

/-- $\mathcal{I}_L^\alpha \mathcal{D}_R \{a_n\} = \{a_n\} - a_0 + \alpha$. -/
theorem leftIntegral_rightDiff {R : Type*} [AddCommGroup R] (α : R) (a : ℕ → R) (n : ℕ) :
    leftIntegral α (rightDiff a) n = a n - a 0 + α := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [leftIntegral_apply, Finset.sum_range_succ]
    have hprev : (∑ k ∈ Finset.range n, rightDiff a k) + α = a n - a 0 + α := by
      simpa [leftIntegral_apply] using ih
    have hsum : ∑ k ∈ Finset.range n, rightDiff a k = a n - a 0 := by
      have := congrArg (· - α) hprev
      simpa using this
    rw [hsum, rightDiff_apply]
    abel

/-- $\mathcal{D}_R \mathcal{I}_R^\alpha \{a_n\} = \mathcal{S}_1 \{a_n\}$. -/
theorem rightDiff_rightIntegral {R : Type*} [AddCommGroup R] (α : R) (a : ℕ → R) :
    rightDiff (rightIntegral α a) = shift 1 a := by
  ext n
  simp only [rightDiff_apply, rightIntegral_apply, Finset.sum_range_succ, shift_apply]
  abel

/-- $\mathcal{I}_R^\alpha \mathcal{D}_R \{a_n\} = \mathcal{S}_1 \{a_n\} - a_0 + \alpha$. -/
theorem rightIntegral_rightDiff {R : Type*} [AddCommGroup R] (α : R) (a : ℕ → R) (n : ℕ) :
    rightIntegral α (rightDiff a) n = shift 1 a n - a 0 + α := by
  rw [← shift_one_leftIntegral, shift_apply, leftIntegral_rightDiff, shift_apply]

/-- $\mathcal{S}_1 \mathcal{D}_L \mathcal{I}_L^\alpha \{a_n\} = \{a_n\}$. -/
theorem shift_one_leftDiff_leftIntegral {R : Type*} [AddCommGroup R] (α b : R) (a : ℕ → R) :
    shift 1 (leftDiff b (leftIntegral α a)) = a := by
  rw [shift_one_leftDiff, rightDiff_leftIntegral]

/-- Repaired form of `main.tex:553`:
$\mathcal{S}_1 \mathcal{I}_L^\alpha \mathcal{D}_L \{a_n\} = \{a_n\} - a_{-1} + \alpha$. -/
theorem shift_one_leftIntegral_leftDiff {R : Type*} [AddCommGroup R]
    (α aNeg1 : R) (a : ℕ → R) (n : ℕ) :
    shift 1 (leftIntegral α (leftDiff aNeg1 a)) n = a n - aNeg1 + α := by
  rw [shift_one_leftIntegral, rightIntegral_leftDiff]

/-- Disproof of the formula printed at `main.tex:553` ($\{a_n\} - a_0 + \alpha$) on the paper's
own example from Figure 4: $\{a_n\} = 1, 3, 2, 5, 6, 4, \dots$, $a_{-1} = 0$,
$\alpha = 0$, evaluated at $n = 0$. -/
theorem shift_one_leftIntegral_leftDiff_counterexample :
    let a : ℕ → ℤ := fun n ↦ match n with
      | 0 => 1 | 1 => 3 | 2 => 2 | 3 => 5 | 4 => 6 | _ => 4
    shift 1 (leftIntegral (0 : ℤ) (leftDiff (0 : ℤ) a)) 0 ≠ a 0 - a 0 + 0 := by
  decide

/-- Verification of Figure 4 values on $\{a_n\} = 1, 3, 2, 5, 6, 4, \dots$,
$a_{-1} = 0$, and $\alpha = 0$. -/
theorem fig_dif_int_ex_values :
    let a : ℕ → ℤ := fun n ↦ match n with
      | 0 => 1 | 1 => 3 | 2 => 2 | 3 => 5 | 4 => 6 | _ => 4
    (List.ofFn fun i : Fin 5 ↦ rightDiff a i.1) = [2, -1, 3, 1, -2] ∧
    (List.ofFn fun i : Fin 6 ↦ leftDiff 0 a i.1) = [1, 2, -1, 3, 1, -2] ∧
    (List.ofFn fun i : Fin 6 ↦ rightIntegral 0 a i.1) = [1, 4, 6, 11, 17, 21] ∧
    (List.ofFn fun i : Fin 7 ↦ leftIntegral 0 a i.1) = [0, 1, 4, 6, 11, 17, 21] := by
  decide

/-! ### Section 3: Fundamental Constant Sequences -/

/-- Sequence version of `0`: `{a_n[0]} = 0, 0, 0, ...`. -/
def seqZero {R : Type*} [Zero R] (_ : ℕ) : R :=
  0

lemma seqZero_def {R : Type*} [Zero R] : seqZero (R := R) = fun _ ↦ 0 := by
  rfl

@[simp]
lemma seqZero_apply {R : Type*} [Zero R] (n : ℕ) : seqZero (R := R) n = 0 := by
  rfl

lemma seqZero_eq_zero {R : Type*} [Zero R] : seqZero (R := R) = 0 := by
  rfl

/-- Sequence version of `1`: `{a_n[1]} = 1, 1, 1, ...`. -/
def seqOne {R : Type*} [One R] (_ : ℕ) : R :=
  1

lemma seqOne_def {R : Type*} [One R] : seqOne (R := R) = fun _ ↦ 1 := by
  rfl

@[simp]
lemma seqOne_apply {R : Type*} [One R] (n : ℕ) : seqOne (R := R) n = 1 := by
  rfl

lemma seqOne_eq_one {R : Type*} [One R] : seqOne (R := R) = 1 := by
  rfl

/-- Sequence version of a constant `a`: `{a_n[a]} = a, a, a, ...`. -/
def seqConst {R : Type*} (a : R) (_ : ℕ) : R :=
  a

lemma seqConst_def {R : Type*} (a : R) : seqConst a = fun _ ↦ a := by
  rfl

@[simp]
lemma seqConst_apply {R : Type*} (a : R) (n : ℕ) : seqConst a n = a := by
  rfl

lemma seqConst_zero {R : Type*} [Zero R] : seqConst (0 : R) = seqZero := by
  rfl

lemma seqConst_one {R : Type*} [One R] : seqConst (1 : R) = seqOne := by
  rfl

theorem seq_add_seqZero {R : Type*} [AddMonoid R] (a : ℕ → R) : a + seqZero = a := by
  ext n; simp

theorem seqZero_add_seq {R : Type*} [AddMonoid R] (a : ℕ → R) : seqZero + a = a := by
  ext n; simp

theorem seq_sub_seqZero {R : Type*} [AddGroup R] (a : ℕ → R) : a - seqZero = a := by
  ext n; simp

theorem seqZero_sub_seq {R : Type*} [AddGroup R] (a : ℕ → R) : seqZero - a = -a := by
  ext n; simp

theorem seq_mul_seqOne {R : Type*} [MulOneClass R] (a : ℕ → R) : a * seqOne = a := by
  ext n; simp

theorem seqOne_mul_seq {R : Type*} [MulOneClass R] (a : ℕ → R) : seqOne * a = a := by
  ext n; simp

theorem seq_div_seqOne {R : Type*} [DivisionMonoid R] (a : ℕ → R) : a / seqOne = a := by
  ext n; simp

theorem seqOne_div_seq {R : Type*} [DivisionMonoid R] (a : ℕ → R) : seqOne / a = a⁻¹ := by
  ext n; simp

theorem seq_add_seqConst {R : Type*} [Add R] (c : R) (a : ℕ → R) :
    a + seqConst c = seqAddConst c a := by
  rfl

theorem seqConst_add_seq {R : Type*} [AddCommSemigroup R] (c : R) (a : ℕ → R) :
    seqConst c + a = seqAddConst c a := by
  ext n; simp [add_comm]

theorem seq_sub_seqConst {R : Type*} [Sub R] (c : R) (a : ℕ → R) :
    a - seqConst c = fun n ↦ a n - c := by
  rfl

theorem seqConst_sub_seq {R : Type*} [Sub R] (c : R) (a : ℕ → R) :
    seqConst c - a = fun n ↦ c - a n := by
  rfl

theorem seq_mul_seqConst {R : Type*} [CommMonoid R] (c : R) (a : ℕ → R) :
    a * seqConst c = c • a := by
  ext n; simp [mul_comm]

theorem seqConst_mul_seq {R : Type*} [Monoid R] (c : R) (a : ℕ → R) :
    seqConst c * a = c • a := by
  rfl

theorem seq_div_seqConst {R : Type*} [Field R] (c : R) (a : ℕ → R) :
    a / seqConst c = c⁻¹ • a := by
  ext n; simp [div_eq_mul_inv, mul_comm]

theorem seqConst_div_seq {R : Type*} [DivisionRing R] (c : R) (a : ℕ → R) :
    seqConst c / a = c • a⁻¹ := by
  ext n; simp [div_eq_mul_inv]

/-! ### Section 4: Power Sequences and Binomial Theorem -/

/-- Sequence version of the identity function `x`: `{a_n[x]} = 0, 1, 2, ...`. -/
def seqX {R : Type*} [NatCast R] (n : ℕ) : R :=
  (n : R)

lemma seqX_def {R : Type*} [NatCast R] : seqX (R := R) = fun n : ℕ ↦ (n : R) := by
  rfl

@[simp]
lemma seqX_apply {R : Type*} [NatCast R] (n : ℕ) : seqX (R := R) n = (n : R) := by
  rfl

/-- Sequence version of the real power function `x^a`: `{a_n[x^a]} = {n^a}`. -/
noncomputable def seqRpow (a : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ a

lemma seqRpow_def (a : ℝ) : seqRpow a = fun n : ℕ ↦ (n : ℝ) ^ a := by
  rfl

@[simp]
lemma seqRpow_apply (a : ℝ) (n : ℕ) : seqRpow a n = (n : ℝ) ^ a := by
  rfl

/-- Sequence version of the natural-power function `x^k`: `{a_n[x^k]} = {n^k}`. -/
def seqPowNat {R : Type*} [Semiring R] (k n : ℕ) : R :=
  (n : R) ^ k

lemma seqPowNat_def {R : Type*} [Semiring R] (k : ℕ) :
    seqPowNat (R := R) k = fun n : ℕ ↦ (n : R) ^ k := by
  rfl

@[simp]
lemma seqPowNat_apply {R : Type*} [Semiring R] (k n : ℕ) :
    seqPowNat (R := R) k n = (n : R) ^ k := by
  rfl

/-- Additive law of exponents for `{n^a}` at all positive indices `1 ≤ n`. -/
theorem seqRpow_add_of_pos (a b : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    seqRpow (a + b) n = seqRpow a n * seqRpow b n := by
  have hn0 : (0 : ℝ) < n := by positivity
  simp [seqRpow_apply, Real.rpow_add hn0]

/-- Additive law of exponents at `n = 0` when both exponents are nonnegative (avoiding `0^neg`). -/
theorem seqRpow_add_zero_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    seqRpow (a + b) 0 = seqRpow a 0 * seqRpow b 0 := by
  rcases eq_or_lt_of_le ha with rfl | ha0
  · simp [seqRpow_apply]
  · rcases eq_or_lt_of_le hb with rfl | hb0
    · simp [seqRpow_apply]
    · have hab : a + b ≠ 0 := by linarith
      simp [seqRpow_apply, Real.zero_rpow hab, Real.zero_rpow ha0.ne', Real.zero_rpow hb0.ne']

/-- Counterexample at `n = 0` (`a = 1, b = -1`) showing `{n^{a+b}} = {n^a} * {n^b}` fails at
`n = 0` (`0^{1 + (-1)} = 0^0 = 1 ≠ 0 = 0^1 * 0^{-1}`). -/
theorem seqRpow_add_counterexample_zero :
    seqRpow (1 + (-1 : ℝ)) 0 ≠ seqRpow 1 0 * seqRpow (-1 : ℝ) 0 := by
  simp [seqRpow_apply]

/-- Subtractive law of exponents for `{n^a}` at all positive indices `1 ≤ n`. -/
theorem seqRpow_sub_of_pos (a b : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    seqRpow (a - b) n = seqRpow a n / seqRpow b n := by
  have hn0 : (0 : ℝ) < n := by positivity
  simp [seqRpow_apply, Real.rpow_sub hn0]

/-- Subtractive law of exponents at `n = 0` when `0 ≤ a` and `b = 0` (avoiding `0^neg`). -/
theorem seqRpow_sub_zero_of_eq_zero {a : ℝ} (ha : 0 ≤ a) :
    seqRpow (a - 0) 0 = seqRpow a 0 / seqRpow 0 0 := by
  rcases eq_or_lt_of_le ha with rfl | ha0
  · simp [seqRpow_apply]
  · simp [seqRpow_apply, Real.zero_rpow ha0.ne']

/-- Counterexample at `n = 0` (`a = b = 1`) showing `{n^{a-b}} = {n^a}/{n^b}` fails at `n = 0`
(where the denominator `0^1 = 0` vanishes and `0^{1-1} = 0^0 = 1 ≠ 0`). -/
theorem seqRpow_sub_counterexample_zero :
    seqRpow (1 - 1) 0 ≠ seqRpow 1 0 / seqRpow 1 0 := by
  simp [seqRpow_apply]

/-- Multiplicative law of exponents for `{n^a}` at all positive indices `1 ≤ n`. -/
theorem seqRpow_mul_of_pos (a b : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    seqRpow (a * b) n = (seqRpow a n) ^ b := by
  have hn0 : (0 : ℝ) ≤ n := by positivity
  simp [seqRpow_apply, Real.rpow_mul hn0]

/-- Multiplicative law of exponents at `n = 0` under non-singular exponents (avoiding `0^neg`). -/
theorem seqRpow_mul_zero {a b : ℝ} (h : (0 ≤ a ∧ 0 ≤ b) ∨ a = 0) :
    seqRpow (a * b) 0 = (seqRpow a 0) ^ b := by
  rcases h with ⟨ha, hb⟩ | rfl
  · rcases eq_or_lt_of_le ha with rfl | ha0
    · simp [seqRpow_apply]
    · rcases eq_or_lt_of_le hb with rfl | hb0
      · simp [seqRpow_apply]
      · have hab : a * b ≠ 0 := mul_ne_zero ha0.ne' hb0.ne'
        simp [seqRpow_apply, Real.zero_rpow hab, Real.zero_rpow ha0.ne', Real.zero_rpow hb0.ne']
  · simp [seqRpow_apply]

/-- Introduction binomial theorem: $(1 + x)^n = \sum_{k=0}^n \binom{n}{k} x^k$. -/
theorem binomial_intro {R : Type*} [CommSemiring R] (x : R) (n : ℕ) :
    (1 + x) ^ n = ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * x ^ k := by
  rw [add_comm, add_pow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [mul_comm]

/-- Theorem 1 (Sequence version of the binomial theorem, `main.tex:737-746`):
$(\{a_n[1]\} + \{a_n[x]\})^n = \sum_{k=0}^n \binom{n}{k} \{a_n[1]\}^{n-k} \{a_n[x]\}^k$. -/
theorem seq_binomial {R : Type*} [CommSemiring R] (n : ℕ) :
    (seqOne (R := R) + seqX (R := R)) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) • (seqOne (R := R) ^ (n - k) * seqX (R := R) ^ k) := by
  ext m
  simp only [Finset.sum_apply, Pi.pow_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply,
    seqOne_apply, seqX_apply, smul_eq_mul, one_pow, one_mul]
  rw [add_comm (1 : R) (m : R), add_pow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [mul_comm]

end

end Papers.arxiv_2203_13676
