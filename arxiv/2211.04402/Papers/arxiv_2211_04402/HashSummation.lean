module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaclav Skala, "Summation Problem Revisited
   -- More Robust Computation", arXiv:2211.04402, https://arxiv.org/abs/2211.04402. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Papers.arxiv_2211_04402.CompensatedSum
public import Papers.arxiv_2211_04402.IEEE754BitOps

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Hash-Based Exponent-Bucketed Summation and Amortized `O(N)` Complexity

Formalizes Section 4 (Hashing techniques) and Section 5 (Hash-Based Sign of Sum: Algorithm 2
recursive `Hash_Summation` / `ADD`, Algorithm 3 non-recursive `Hash_Summation`, and Algorithm 4
re-bucketing, `paper.md:336-492`) of Vaclav Skala, *Summation Problem Revisited -- More Robust
Computation* (`arXiv:2211.04402`).

## Main definitions

- `Papers.«arxiv-2211.04402».supportCard`: Number of occupied (nonzero) hash-table buckets,
  serving as both the termination measure and amortized potential function.
- `Papers.«arxiv-2211.04402».hashAdd`, `hashSummationRec`: Repaired recursive exponent-bucketed
  summation (Algorithm 2, `paper.md:350-425`) tracking total recursive `ADD` invocations.
- `Papers.«arxiv-2211.04402».doubleBucket`: Canonical IEEE 754 double-precision bucket address
  function `ℝ → Fin 2048`.
- `Papers.«arxiv-2211.04402».hashSummationNonRec`: Repaired non-recursive bucketed summation
  (Algorithm 3, `paper.md:429-464`).
- `Papers.«arxiv-2211.04402».rebucketStep`: Repaired single-bucket relocation step
  (Algorithm 4, `paper.md:473-489`).

## Main results

- `same_exp_add_not_in_bracket` and `same_exp_opposite_sign_exact`: Same-Exponent Dichotomy
  for binary floating-point magnitudes and zero-rounding-error opposite-sign cancellation via
  Sterbenz's lemma.
- `hashAdd_sum`, `hashAdd_bucketInv`, `hashAdd_calls_potential`: Exact sum preservation,
  bucket-address invariance, and amortized potential bound `calls + Φ(tab') ≤ Φ(tab) + 2`.
- `hashSummationRec_sum`, `hashSummationRec_bucketInv`, `hashSummationRec_totalCalls_le`:
  Full recursive hash summation preserves the exact real sum, maintains the bucket invariant,
  and executes at most `2 * xs.length` total `ADD` calls (deterministic worst-case `O(N)`).
- `doubleBucket_eq_extractExp`: Exact agreement between `doubleBucket x.toReal` and Section 3.2's
  bit-level `extractExp ieeeDouble x.topWord` on all normal IEEE 754 doubles.
- `algo2_normal_literal_agrees`: Under the bucket invariant on normal non-overflowing doubles,
  `exp_q = exp_val` occurs only when `val_old = 0`, whereas
  `algo2_literal_subnormal_counterexample`, `algo3_literal_overwrite_counterexample`,
  `algo4_literal_overwrite_counterexample`, and `final_sum_parity_obstruction` document and
  verify the Section 5 pseudocode discrepancies.
-/

public section

namespace Papers.arxiv_2211_04402

open Finset

/-! ### Same-Exponent Dichotomy and Opposite-Sign Exactness -/

/-- **Same-Exponent Dichotomy**: if `x` and `y` both have binary exponent `e` (meaning
`2^e ≤ |x| < 2^(e + 1)` and `2^e ≤ |y| < 2^(e + 1)`), then `x + y` never has binary exponent `e`:
same-sign sums satisfy `2^(e + 1) ≤ |x + y| < 2^(e + 2)`, while opposite-sign sums satisfy
`|x + y| < 2^e`. -/
theorem same_exp_add_dichotomy {e : ℤ} {x y : ℝ}
    (hx_lo : (2 : ℝ) ^ e ≤ |x|) (hx_hi : |x| < (2 : ℝ) ^ (e + 1))
    (hy_lo : (2 : ℝ) ^ e ≤ |y|) (hy_hi : |y| < (2 : ℝ) ^ (e + 1)) :
    ((0 < x * y → (2 : ℝ) ^ (e + 1) ≤ |x + y| ∧ |x + y| < (2 : ℝ) ^ (e + 2)) ∧
     (x * y < 0 → |x + y| < (2 : ℝ) ^ e)) := by
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have hpow1 : (2 : ℝ) ^ (e + 1) = 2 * (2 : ℝ) ^ e := by
    rw [zpow_add_one₀ h2ne, mul_comm]
  have hpow2 : (2 : ℝ) ^ (e + 2) = 4 * (2 : ℝ) ^ e := by
    rw [show e + 2 = (e + 1) + 1 by ring, zpow_add_one₀ h2ne, hpow1]; ring
  constructor
  · intro hsame
    have habs_add : |x + y| = |x| + |y| := by
      rcases lt_or_gt_of_ne (left_ne_zero_of_mul (ne_of_gt hsame)) with hx | hx
      · have hy : y < 0 := by nlinarith
        rw [abs_of_neg hx, abs_of_neg hy, abs_of_neg (by linarith)]; ring
      · have hy : 0 < y := by nlinarith
        rw [abs_of_pos hx, abs_of_pos hy, abs_of_pos (by linarith)]
    rw [habs_add, hpow1, hpow2]
    constructor <;> linarith
  · intro hopp
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul (ne_of_lt hopp)) with hx | hx
    · have hy : 0 < y := by nlinarith
      rw [abs_of_neg hx] at hx_lo hx_hi
      rw [abs_of_pos hy] at hy_lo hy_hi
      rw [abs_lt]
      constructor <;> linarith
    · have hy : y < 0 := by nlinarith
      rw [abs_of_pos hx] at hx_lo hx_hi
      rw [abs_of_neg hy] at hy_lo hy_hi
      rw [abs_lt]
      constructor <;> linarith

/-- Corollary of the Same-Exponent Dichotomy: the sum of two reals sharing binary exponent `e`
never lies in the same exponent bracket `[2^e, 2^(e + 1))`. -/
theorem same_exp_add_not_in_bracket {e : ℤ} {x y : ℝ}
    (hx_lo : (2 : ℝ) ^ e ≤ |x|) (hx_hi : |x| < (2 : ℝ) ^ (e + 1))
    (hy_lo : (2 : ℝ) ^ e ≤ |y|) (hy_hi : |y| < (2 : ℝ) ^ (e + 1)) :
    ¬ ((2 : ℝ) ^ e ≤ |x + y| ∧ |x + y| < (2 : ℝ) ^ (e + 1)) := by
  have hx0 : x ≠ 0 := by
    intro h; subst h; rw [abs_zero] at hx_lo
    have : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
    linarith
  have hy0 : y ≠ 0 := by
    intro h; subst h; rw [abs_zero] at hy_lo
    have : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
    linarith
  have hdich := same_exp_add_dichotomy hx_lo hx_hi hy_lo hy_hi
  rcases lt_or_gt_of_ne (mul_ne_zero hx0 hy0) with hopp | hsame
  · intro hmem
    have := hdich.2 hopp
    linarith [hmem.1]
  · intro hmem
    have := (hdich.1 hsame).1
    linarith [hmem.2]

/-- Adding two precision-`p` binary floats with the same binary exponent `e` and opposite signs
is completely exact (zero rounding error) by Sterbenz's Lemma. -/
theorem same_exp_opposite_sign_exact {p : ℕ} {e : ℤ} {x y : ℝ}
    (hx : IsBinaryFloat p x) (hy : IsBinaryFloat p y)
    (hx_lo : (2 : ℝ) ^ e ≤ |x|) (hx_hi : |x| < (2 : ℝ) ^ (e + 1))
    (hy_lo : (2 : ℝ) ^ e ≤ |y|) (hy_hi : |y| < (2 : ℝ) ^ (e + 1))
    (hopp : x * y < 0) :
    IsBinaryFloat p (x + y) := by
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have hpow1 : (2 : ℝ) ^ (e + 1) = 2 * (2 : ℝ) ^ e := by rw [zpow_add_one₀ h2ne, mul_comm]
  rw [hpow1] at hx_hi hy_hi
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul (ne_of_lt hopp)) with hx_neg | hx_pos
  · have hy_pos : 0 < y := by nlinarith
    rw [abs_of_neg hx_neg] at hx_lo hx_hi
    rw [abs_of_pos hy_pos] at hy_lo hy_hi
    have hst : IsBinaryFloat p (y - (-x)) :=
      sterbenz_lemma hy hx.neg (by linarith) (by linarith) (by linarith)
    simpa [sub_neg_eq_add, add_comm] using hst
  · have hy_neg : y < 0 := by nlinarith
    rw [abs_of_pos hx_pos] at hx_lo hx_hi
    rw [abs_of_neg hy_neg] at hy_lo hy_hi
    have hst : IsBinaryFloat p (x - (-y)) :=
      sterbenz_lemma hx hy.neg (by linarith) (by linarith) (by linarith)
    simpa [sub_neg_eq_add] using hst

/-! ### Support-Size Potential Function -/

/-- Number of nonzero buckets in a hash table `tab : Fin B → ℝ`. Serves both as the
termination measure and as the amortized potential function `Φ(tab)`. -/
noncomputable def supportCard {B : ℕ} (tab : Fin B → ℝ) : ℕ := by
  classical exact (Finset.univ.filter (fun i : Fin B ↦ tab i ≠ 0)).card

/-- The all-zero table has support cardinality `0`. -/
@[simp] theorem supportCard_zero (B : ℕ) : supportCard (fun _ : Fin B ↦ (0 : ℝ)) = 0 := by
  classical
  unfold supportCard
  simp

/-- Clearing a nonzero bucket decreases `supportCard` by exactly `1`. -/
theorem supportCard_update_zero_add_one {B : ℕ} (tab : Fin B → ℝ) {e : Fin B}
    (he : tab e ≠ 0) :
    supportCard (Function.update tab e 0) + 1 = supportCard tab := by
  classical
  unfold supportCard
  have hsub : Finset.univ.filter (fun i : Fin B ↦ Function.update tab e 0 i ≠ 0) =
      (Finset.univ.filter (fun i : Fin B ↦ tab i ≠ 0)).erase e := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Function.update]
    by_cases hie : i = e
    · subst hie; simp
    · simp [hie]
  rw [hsub]
  exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩)

/-- Updating any single entry increases `supportCard` by at most `1`. -/
theorem supportCard_update_le {B : ℕ} (tab : Fin B → ℝ) (e : Fin B) (v : ℝ) :
    supportCard (Function.update tab e v) ≤ supportCard tab + 1 := by
  classical
  unfold supportCard
  have hsub : Finset.univ.filter (fun i : Fin B ↦ Function.update tab e v i ≠ 0) ⊆
      insert e (Finset.univ.filter (fun i : Fin B ↦ tab i ≠ 0)) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.update] at hi
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hie : i = e
    · exact Or.inl hie
    · simp only [hie, ↓reduceDIte] at hi
      exact Or.inr hi
  exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)

/-- Updating an already-occupied bucket never increases `supportCard`. -/
theorem supportCard_update_le_of_ne_zero {B : ℕ} (tab : Fin B → ℝ) {e : Fin B}
    (he : tab e ≠ 0) (v : ℝ) :
    supportCard (Function.update tab e v) ≤ supportCard tab := by
  classical
  unfold supportCard
  have hsub : Finset.univ.filter (fun i : Fin B ↦ Function.update tab e v i ≠ 0) ⊆
      Finset.univ.filter (fun i : Fin B ↦ tab i ≠ 0) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.update] at hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hie : i = e
    · subst hie; exact he
    · simpa [hie] using hi
  exact Finset.card_le_card hsub

private lemma sum_update_real {B : ℕ} (tab : Fin B → ℝ) (e : Fin B) (v : ℝ) :
    ∑ i : Fin B, Function.update tab e v i = (∑ i : Fin B, tab i) - tab e + v := by
  classical
  have h1 : ∑ i : Fin B, Function.update tab e v i =
      v + ∑ i ∈ Finset.univ.erase e, Function.update tab e v i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e), Function.update_self]
  have h2 : ∑ i : Fin B, tab i = tab e + ∑ i ∈ Finset.univ.erase e, tab i := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
  have hcongr : ∑ i ∈ Finset.univ.erase e, Function.update tab e v i =
      ∑ i ∈ Finset.univ.erase e, tab i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact Function.update_of_ne (Finset.ne_of_mem_erase hi) v tab
  rw [h1, hcongr, h2]
  ring

/-! ### Section 5 Algorithm 2: Recursive `Hash_Summation` (`ADD`) and Amortized `O(N)` Bound -/

/-- Repaired recursive `ADD` procedure from Section 5 Algorithm 2 (`paper.md:384-402`, storing
`q` rather than `val` when `exp_q = exp_val`), returning `(updatedTable, callCount)`.
Terminates unconditionally for every bucket map `addr : ℝ → Fin B` because every recursive call
clears an occupied bucket, strictly decreasing `supportCard tab`. -/
noncomputable def hashAdd {B : ℕ} (addr : ℝ → Fin B) (tab : Fin B → ℝ) (val : ℝ) (e : Fin B) :
    (Fin B → ℝ) × ℕ := by
  classical
  exact
    let valOld := tab e
    if h0 : valOld = 0 then
      (Function.update tab e val, 1)
    else
      let tabCleared := Function.update tab e 0
      let q := val + valOld
      let expQ := addr q
      if expQ = e then
        (Function.update tabCleared e q, 1)
      else
        let res := hashAdd addr tabCleared q expQ
        (res.1, res.2 + 1)
termination_by supportCard tab
decreasing_by
  have hdrop := supportCard_update_zero_add_one tab h0
  omega

/-- **Exact Sum Invariant for `hashAdd`**: inserting `val` at bucket `e` increases the sum of
all table entries by exactly `val`. -/
theorem hashAdd_sum {B : ℕ} (addr : ℝ → Fin B) (tab : Fin B → ℝ) (val : ℝ) (e : Fin B) :
    ∑ i : Fin B, (hashAdd addr tab val e).1 i = (∑ i : Fin B, tab i) + val := by
  classical
  rw [hashAdd]
  dsimp only
  split_ifs with h0 heq
  · dsimp only
    rw [sum_update_real, h0]; ring
  · dsimp only
    rw [sum_update_real, Function.update_self, sum_update_real]; ring
  · dsimp only
    have ih := hashAdd_sum addr (Function.update tab e 0) (val + tab e) (addr (val + tab e))
    rw [ih, sum_update_real]; ring
termination_by supportCard tab
decreasing_by
  have hdrop := supportCard_update_zero_add_one tab h0
  omega

/-- **Bucket-Address Invariant for `hashAdd`**: if every nonzero entry of `tab` sits at its
own `addr` bucket and `val ≠ 0 → addr val = e`, then the updated table preserves the invariant. -/
theorem hashAdd_bucketInv {B : ℕ} (addr : ℝ → Fin B) (tab : Fin B → ℝ) (val : ℝ) (e : Fin B)
    (htab : ∀ i : Fin B, tab i ≠ 0 → addr (tab i) = i)
    (hval : val ≠ 0 → addr val = e) :
    ∀ i : Fin B, (hashAdd addr tab val e).1 i ≠ 0 →
      addr ((hashAdd addr tab val e).1 i) = i := by
  classical
  rw [hashAdd]
  dsimp only
  split_ifs with h0 heq
  · intro i hi
    dsimp only at hi ⊢
    by_cases hie : i = e
    · subst hie
      rw [Function.update_self] at hi ⊢
      exact hval hi
    · rw [Function.update_of_ne hie] at hi ⊢
      exact htab i hi
  · intro i hi
    dsimp only at hi ⊢
    by_cases hie : i = e
    · subst hie
      rw [Function.update_self]
      exact heq
    · rw [Function.update_of_ne hie, Function.update_of_ne hie] at hi ⊢
      exact htab i hi
  · dsimp only
    refine hashAdd_bucketInv addr (Function.update tab e 0) (val + tab e)
      (addr (val + tab e)) ?_ (fun _ ↦ rfl)
    intro i hi
    by_cases hie : i = e
    · subst hie
      rw [Function.update_self] at hi
      exact absurd rfl hi
    · rw [Function.update_of_ne hie] at hi ⊢
      exact htab i hi
termination_by supportCard tab
decreasing_by
  have hdrop := supportCard_update_zero_add_one tab h0
  omega

/-- **Amortized Potential Inequality for `hashAdd`**: every call satisfies
`callCount + supportCard tab' ≤ supportCard tab + 2` (amortized cost at most `2` per insert). -/
theorem hashAdd_calls_potential {B : ℕ} (addr : ℝ → Fin B) (tab : Fin B → ℝ) (val : ℝ)
    (e : Fin B) :
    (hashAdd addr tab val e).2 + supportCard (hashAdd addr tab val e).1 ≤
      supportCard tab + 2 := by
  classical
  rw [hashAdd]
  dsimp only
  split_ifs with h0 heq
  · dsimp only
    have h := supportCard_update_le tab e val
    omega
  · dsimp only
    have hupd : Function.update (Function.update tab e 0) e (val + tab e) =
        Function.update tab e (val + tab e) := Function.update_idem ..
    rw [hupd]
    have h := supportCard_update_le_of_ne_zero tab h0 (val + tab e)
    omega
  · dsimp only
    have ih := hashAdd_calls_potential addr (Function.update tab e 0) (val + tab e)
      (addr (val + tab e))
    have hdrop := supportCard_update_zero_add_one tab h0
    omega
termination_by supportCard tab
decreasing_by
  have hdrop := supportCard_update_zero_add_one tab h0
  omega

private noncomputable def hashRecStep {B : ℕ} (addr : ℝ → Fin B) (state : (Fin B → ℝ) × ℕ)
    (x : ℝ) : (Fin B → ℝ) × ℕ :=
  let res := hashAdd addr state.1 x (addr x)
  (res.1, state.2 + res.2)

/-- Full recursive `Hash_Summation` (Algorithm 2, `paper.md:350-425`) processing an input list
`xs : List ℝ`, returning `(finalTable, totalAddCalls)`. -/
noncomputable def hashSummationRec {B : ℕ} (addr : ℝ → Fin B) (xs : List ℝ) :
    (Fin B → ℝ) × ℕ :=
  xs.foldl (hashRecStep addr) (fun _ ↦ 0, 0)

/-- **Exact Sum Correctness of Recursive `Hash_Summation`**: summing all table entries after
processing `xs` recovers `xs.sum` identically. -/
theorem hashSummationRec_sum {B : ℕ} (addr : ℝ → Fin B) (xs : List ℝ) :
    ∑ i : Fin B, (hashSummationRec addr xs).1 i = xs.sum := by
  have hfold : ∀ (ys : List ℝ) (tab : Fin B → ℝ) (c : ℕ),
      ∑ i : Fin B, (ys.foldl (hashRecStep addr) (tab, c)).1 i =
        (∑ i : Fin B, tab i) + ys.sum := by
    intro ys
    induction ys with
    | nil => intro tab c; simp
    | cons x rest ih =>
      intro tab c
      simp only [List.foldl_cons, List.sum_cons, hashRecStep]
      rw [ih, hashAdd_sum]
      ring
  have h := hfold xs (fun _ ↦ 0) 0
  simpa [hashSummationRec] using h

/-- **Exact Bucket Invariant of Recursive `Hash_Summation`**: every nonzero entry of the final
hash table resides in the bucket given by `addr`. -/
theorem hashSummationRec_bucketInv {B : ℕ} (addr : ℝ → Fin B) (xs : List ℝ) :
    ∀ i : Fin B, (hashSummationRec addr xs).1 i ≠ 0 →
      addr ((hashSummationRec addr xs).1 i) = i := by
  have hfold : ∀ (ys : List ℝ) (tab : Fin B → ℝ) (c : ℕ),
      (∀ i : Fin B, tab i ≠ 0 → addr (tab i) = i) →
      ∀ i : Fin B, (ys.foldl (hashRecStep addr) (tab, c)).1 i ≠ 0 →
        addr ((ys.foldl (hashRecStep addr) (tab, c)).1 i) = i := by
    intro ys
    induction ys with
    | nil => intro tab c htab; exact htab
    | cons x rest ih =>
      intro tab c htab
      simp only [List.foldl_cons, hashRecStep]
      exact ih _ _ (hashAdd_bucketInv addr tab x (addr x) htab (fun _ ↦ rfl))
  exact hfold xs (fun _ ↦ 0) 0 (by intro i hi; exact absurd rfl hi)

/-- **Deterministic Worst-Case `O(N)` Amortized Complexity of Recursive `Hash_Summation`**:
across any `N = xs.length` input elements, the total number of `ADD` calls (top-level plus all
recursive calls) plus the final occupied-bucket count is at most `2 * N`; in particular,
`totalAddCalls ≤ 2 * xs.length`. -/
theorem hashSummationRec_totalCalls_le {B : ℕ} (addr : ℝ → Fin B) (xs : List ℝ) :
    (hashSummationRec addr xs).2 + supportCard (hashSummationRec addr xs).1 ≤ 2 * xs.length ∧
      (hashSummationRec addr xs).2 ≤ 2 * xs.length := by
  have hfold : ∀ (ys : List ℝ) (tab : Fin B → ℝ) (c : ℕ),
      (ys.foldl (hashRecStep addr) (tab, c)).2 +
        supportCard (ys.foldl (hashRecStep addr) (tab, c)).1 ≤
        c + supportCard tab + 2 * ys.length := by
    intro ys
    induction ys with
    | nil => intro tab c; simp
    | cons x rest ih =>
      intro tab c
      simp only [List.foldl_cons, List.length_cons, hashRecStep]
      have h1 := ih (hashAdd addr tab x (addr x)).1 (c + (hashAdd addr tab x (addr x)).2)
      have h2 := hashAdd_calls_potential addr tab x (addr x)
      omega
  have h := hfold xs (fun _ ↦ 0) 0
  rw [supportCard_zero] at h
  have hmain : (hashSummationRec addr xs).2 + supportCard (hashSummationRec addr xs).1 ≤
      2 * xs.length := by
    simpa [hashSummationRec] using h
  exact ⟨hmain, by omega⟩

/-! ### Canonical IEEE 754 Double-Precision Bucket Map (`Fin 2048`) -/

/-- Canonical IEEE 754 binary64 bucket-address map `ℝ → Fin 2048`:
- `0` for zero and subnormals (`|x| < 2^(-1022)`),
- `⟨e, _⟩` (`1 ≤ e ≤ 2046`) for normal magnitudes `2^(e - 1023) ≤ |x| < 2^(e - 1022)`,
- `2047` for overflow magnitudes (`2^1024 ≤ |x|`). -/
noncomputable def doubleBucket (x : ℝ) : Fin 2048 := by
  classical
  exact
    if h : ∃ e : ℕ, 1 ≤ e ∧ e < 2047 ∧
        (2 : ℝ) ^ ((e : ℤ) - 1023) ≤ |x| ∧ |x| < (2 : ℝ) ^ ((e : ℤ) - 1022) then
      ⟨Nat.find h, by have := (Nat.find_spec h).2.1; omega⟩
    else if (2 : ℝ) ^ (1024 : ℤ) ≤ |x| then
      ⟨2047, by omega⟩
    else
      ⟨0, by omega⟩

/-- Characterization of `doubleBucket` in the normal double-precision range:
if `1 ≤ e < 2047` and `2^(e - 1023) ≤ |x| < 2^(e - 1022)`, then `doubleBucket x = ⟨e, _⟩`. -/
theorem doubleBucket_of_normal_bounds {x : ℝ} {e : ℕ} (he1 : 1 ≤ e) (he2 : e < 2047)
    (hlo : (2 : ℝ) ^ ((e : ℤ) - 1023) ≤ |x|) (hhi : |x| < (2 : ℝ) ^ ((e : ℤ) - 1022)) :
    doubleBucket x = ⟨e, by omega⟩ := by
  classical
  unfold doubleBucket
  have hex : ∃ k : ℕ, 1 ≤ k ∧ k < 2047 ∧
      (2 : ℝ) ^ ((k : ℤ) - 1023) ≤ |x| ∧ |x| < (2 : ℝ) ^ ((k : ℤ) - 1022) :=
    ⟨e, he1, he2, hlo, hhi⟩
  simp only [hex, ↓reduceDIte]
  apply Fin.ext
  dsimp only
  have hspec := Nat.find_spec hex
  set k := Nat.find hex
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : ((k : ℤ) - 1022) ≤ ((e : ℤ) - 1023) := by omega
    have hpow : (2 : ℝ) ^ ((k : ℤ) - 1022) ≤ (2 : ℝ) ^ ((e : ℤ) - 1023) :=
      zpow_le_zpow_right₀ (by norm_num) hle
    linarith [hspec.2.2.2]
  · have hle : ((e : ℤ) - 1022) ≤ ((k : ℤ) - 1023) := by omega
    have hpow : (2 : ℝ) ^ ((e : ℤ) - 1022) ≤ (2 : ℝ) ^ ((k : ℤ) - 1023) :=
      zpow_le_zpow_right₀ (by norm_num) hle
    linarith [hspec.2.2.1]

/-- **Bridge between Section 3.2 and Section 5**: for every normal IEEE 754 double-precision
encoding `x : IEEE754Bits ieeeDouble`, the bucket index `(doubleBucket x.toReal).val` agrees
identically with the bit-level exponent extraction `extractExp ieeeDouble x.topWord`. -/
theorem doubleBucket_eq_extractExp {x : IEEE754Bits ieeeDouble} (hx : x.isNormal) :
    (doubleBucket x.toReal).val = extractExp ieeeDouble x.topWord := by
  have hb := x.isNormal_abs_bounds hx
  have hnorm := IEEE754Bits.isNormal_iff.mp hx
  have he1 : 1 ≤ x.biasedExp := hnorm.1
  have he2 : x.biasedExp < 2047 := by rw [← ieeeDouble_expMaxVal]; exact hnorm.2
  rw [ieeeDouble_bias] at hb
  have hhi : |x.toReal| < (2 : ℝ) ^ ((x.biasedExp : ℤ) - 1022) := by
    have hexp : ((x.biasedExp : ℤ) - 1023 + 1) = ((x.biasedExp : ℤ) - 1022) := by omega
    rw [← hexp]
    simpa using hb.2
  have hlo : (2 : ℝ) ^ ((x.biasedExp : ℤ) - 1023) ≤ |x.toReal| := by
    simpa using hb.1
  rw [doubleBucket_of_normal_bounds he1 he2 hlo hhi, extractExp_topWord]

/-- When `x` and `y` both lie in the same normal double-precision bucket `e` (`1 ≤ e < 2047`),
`doubleBucket (x + y) ≠ e`. Consequently, in Section 5 Algorithm 2 (`paper.md:393-397`), on
normal non-overflowing inputs `exp_q = exp_val` occurs only when `val_old = 0` (so `q = val`). -/
theorem algo2_normal_literal_agrees {x y : ℝ} {e : Fin 2048}
    (he1 : 1 ≤ e.val) (he2 : e.val < 2047)
    (hx : doubleBucket x = e) (hy : doubleBucket y = e) :
    doubleBucket (x + y) ≠ e := by
  classical
  have hbracket : ∀ z : ℝ, doubleBucket z = e →
      (2 : ℝ) ^ ((e.val : ℤ) - 1023) ≤ |z| ∧ |z| < (2 : ℝ) ^ ((e.val : ℤ) - 1023 + 1) := by
    intro z hz
    unfold doubleBucket at hz
    split_ifs at hz with hex hov
    · have hspec := Nat.find_spec hex
      have heq : Nat.find hex = e.val := congrArg Fin.val hz
      rw [heq] at hspec
      refine ⟨hspec.2.2.1, ?_⟩
      simpa [show ((e.val : ℤ) - 1023 + 1) = ((e.val : ℤ) - 1022) by ring] using hspec.2.2.2
    · have : 2047 = e.val := congrArg Fin.val hz
      omega
    · have : 0 = e.val := congrArg Fin.val hz
      omega
  have hxb := hbracket x hx
  have hyb := hbracket y hy
  intro hsum
  have hsb := hbracket (x + y) hsum
  exact same_exp_add_not_in_bracket hxb.1 hxb.2 hyb.1 hyb.2 hsb

/-! ### Section 5 Algorithms 3–4 and Verified Pseudocode Discrepancies -/

/-- Counterexample showing that Algorithm 2's literal assignment `TAB[exp_q] := val`
(`paper.md:394`) fails to preserve the sum on subnormal/bucket-`0` inputs: if `valOld = 2^(-1074)`
and `val = 2^(-1074)`, both `val`, `valOld`, and `q = val + valOld = 2^(-1073)` map to bucket `0`,
yet storing `val` instead of `q` loses `valOld`. -/
theorem algo2_literal_subnormal_counterexample :
    let valOld : ℝ := (2 : ℝ) ^ (-1074 : ℤ)
    let val : ℝ := (2 : ℝ) ^ (-1074 : ℤ)
    doubleBucket valOld = ⟨0, by omega⟩ ∧
    doubleBucket val = ⟨0, by omega⟩ ∧
    doubleBucket (val + valOld) = ⟨0, by omega⟩ ∧
    val ≠ val + valOld := by
  have hsub : ∀ z : ℝ, 0 ≤ z → z < (2 : ℝ) ^ (-1022 : ℤ) → doubleBucket z = ⟨0, by omega⟩ := by
    intro z hz0 hz
    classical
    unfold doubleBucket
    have hnotex : ¬ ∃ e : ℕ, 1 ≤ e ∧ e < 2047 ∧
        (2 : ℝ) ^ ((e : ℤ) - 1023) ≤ |z| ∧ |z| < (2 : ℝ) ^ ((e : ℤ) - 1022) := by
      rintro ⟨e, he1, _, hlo, _⟩
      have hge : (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ ((e : ℤ) - 1023) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [abs_of_nonneg hz0] at hlo
      linarith
    have hnotov : ¬ (2 : ℝ) ^ (1024 : ℤ) ≤ |z| := by
      rw [abs_of_nonneg hz0]
      have hge : (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ (1024 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      linarith
    simp only [hnotex, hnotov, ↓reduceDIte, ↓reduceIte]
  have h1 : (2 : ℝ) ^ (-1074 : ℤ) < (2 : ℝ) ^ (-1022 : ℤ) :=
    zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
  have h2 : (2 : ℝ) ^ (-1074 : ℤ) + (2 : ℝ) ^ (-1074 : ℤ) < (2 : ℝ) ^ (-1022 : ℤ) := by
    have hsum : (2 : ℝ) ^ (-1074 : ℤ) + (2 : ℝ) ^ (-1074 : ℤ) = (2 : ℝ) ^ (-1073 : ℤ) := by
      rw [show (-1073 : ℤ) = (-1074 : ℤ) + 1 by norm_num,
        zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
      ring
    rw [hsum]
    exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
  refine ⟨hsub _ (by positivity) h1, hsub _ (by positivity) h1,
    hsub _ (by positivity) h2, ?_⟩
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-1074 : ℤ) := by positivity
  linarith

/-- Repaired non-recursive `Hash_Summation` (Section 5 Algorithm 3, `paper.md:439-450`):
accumulates `TAB[addr x] := TAB[addr x] + x` in exactly `xs.length` bucket updates. -/
noncomputable def hashSummationNonRec {B : ℕ} (addr : ℝ → Fin B) (xs : List ℝ) : Fin B → ℝ :=
  xs.foldl (fun tab x ↦ Function.update tab (addr x) (tab (addr x) + x)) (fun _ ↦ 0)

/-- **Exact Sum Correctness of Non-Recursive `Hash_Summation` (Algorithm 3)**:
summing all buckets equals `xs.sum` identically. -/
theorem hashSummationNonRec_sum {B : ℕ} (addr : ℝ → Fin B) (xs : List ℝ) :
    ∑ i : Fin B, hashSummationNonRec addr xs i = xs.sum := by
  have hfold : ∀ (ys : List ℝ) (tab : Fin B → ℝ),
      ∑ i : Fin B,
        ys.foldl (fun t x ↦ Function.update t (addr x) (t (addr x) + x)) tab i =
        (∑ i : Fin B, tab i) + ys.sum := by
    intro ys
    induction ys with
    | nil => intro tab; simp
    | cons x rest ih =>
      intro tab
      simp only [List.foldl_cons, List.sum_cons]
      rw [ih, sum_update_real]
      ring
  simpa [hashSummationNonRec] using hfold xs (fun _ ↦ 0)

/-- Counterexample showing that Algorithm 3's literal loop body (`paper.md:444-447`:
`q_old := TAB[addr]; TAB[addr] := 0; q_new := q.d + TAB[addr]; TAB[addr] := q_new`) overwrites
the bucket with `q.d` instead of adding `q_old`: summing `[1, 1]` produces `1 ≠ 2`. -/
theorem algo3_literal_overwrite_counterexample :
    let stepLiteral : (Fin 2048 → ℝ) → ℝ → (Fin 2048 → ℝ) := fun tab x ↦
      let a := doubleBucket x
      let tabZeroed := Function.update tab a 0
      Function.update tabZeroed a (x + tabZeroed a)
    let finalTab := ([1, 1] : List ℝ).foldl stepLiteral (fun _ ↦ 0)
    (∑ i : Fin 2048, finalTab i) ≠ ([1, 1] : List ℝ).sum := by
  intro stepLiteral finalTab
  have h1 : stepLiteral (fun _ ↦ 0) 1 = Function.update (fun _ ↦ 0) (doubleBucket 1) 1 := by
    simp only [stepLiteral, Function.update_self, add_zero, Function.update_idem]
  have h2 : finalTab = Function.update (fun _ ↦ 0) (doubleBucket 1) 1 := by
    simp only [finalTab, List.foldl_cons, List.foldl_nil, h1]
    simp only [stepLiteral, Function.update_self, add_zero, Function.update_idem]
  rw [h2, sum_update_real]
  simp

/-- Repaired Algorithm 4 re-bucketing step (`paper.md:473-486`): when the entry at bucket `i`
has migrated to a new bucket `j = addr (tab i) ≠ i` in the interior range `0 < j < B - 1`,
clears `tab i` and **adds** `tab i` into `tab j` (rather than overwriting `tab j`). -/
noncomputable def rebucketStep {B : ℕ} (addr : ℝ → Fin B) (tab : Fin B → ℝ) (i : Fin B) :
    Fin B → ℝ :=
  let v := tab i
  let j := addr v
  if j ≠ i ∧ 0 < j.val ∧ j.val < B - 1 then
    let tabCleared := Function.update tab i 0
    Function.update tabCleared j (tabCleared j + v)
  else
    tab

/-- **Exact Sum Preservation of Repaired Algorithm 4**: `rebucketStep` preserves the total sum
across all buckets. -/
theorem rebucketStep_sum {B : ℕ} (addr : ℝ → Fin B) (tab : Fin B → ℝ) (i : Fin B) :
    ∑ k : Fin B, rebucketStep addr tab i k = ∑ k : Fin B, tab k := by
  unfold rebucketStep
  dsimp only
  split_ifs with h
  · rw [sum_update_real, sum_update_real]
    ring
  · rfl

/-- Counterexample showing that Algorithm 4's literal assignment `TAB[addr_new] := q.d`
(`paper.md:482-483`) loses an existing value stored in `TAB[addr_new]`. -/
theorem algo4_literal_overwrite_counterexample :
    let e₁ : Fin 2048 := ⟨1023, by omega⟩
    let e₂ : Fin 2048 := ⟨1024, by omega⟩
    let tab : Fin 2048 → ℝ := Function.update (Function.update (fun _ ↦ 0) e₁ 2) e₂ 3
    let literalMoved : Fin 2048 → ℝ :=
      Function.update (Function.update tab e₁ 0) e₂ (tab e₁)
    (∑ k : Fin 2048, literalMoved k) ≠ ∑ k : Fin 2048, tab k := by
  intro e₁ e₂ tab literalMoved
  have hne : e₂ ≠ e₁ := by decide
  have htab1 : tab e₁ = 2 := by
    simp only [tab, Function.update_of_ne hne.symm, Function.update_self]
  have htab2 : tab e₂ = 3 := by
    simp only [tab, Function.update_self]
  have hsum_tab : ∑ k : Fin 2048, tab k = 5 := by
    simp only [tab]
    rw [sum_update_real, sum_update_real]
    have h0 : Function.update (fun _ : Fin 2048 ↦ (0 : ℝ)) e₁ 2 e₂ = 0 :=
      Function.update_of_ne hne 2 _
    rw [h0, Finset.sum_const_zero]
    norm_num
  have hsum_lit : ∑ k : Fin 2048, literalMoved k = 2 := by
    simp only [literalMoved]
    rw [sum_update_real, sum_update_real, hsum_tab, htab1,
      Function.update_of_ne hne 0 tab, htab2]
    norm_num
  rw [hsum_lit, hsum_tab]
  norm_num

/-- **Parity Obstruction for Section 5's Final Summation Loop** (`paper.md:414-418, 454-459`):
a symmetric summation `TAB[c] + ∑_{i=1}^k (TAB[c + i] + TAB[c - i])` accesses `2 * k + 1` (odd)
table entries and therefore can never visit every entry of an even-sized table (`Fin 2048`)
exactly once. -/
theorem final_sum_parity_obstruction (k : ℕ) : 2 * k + 1 ≠ 2048 := by omega

/-- Non-degenerate multi-scale witness for `hashSummationRec`: summing `[2^50, 1, -2^50, 2^(-50)]`
with `doubleBucket` recovers the exact sum `1 + 2^(-50)` in at most `8` total `ADD` calls. -/
theorem hashSummation_nonvacuity :
    let xs : List ℝ := [(2 : ℝ) ^ (50 : ℤ), 1, -((2 : ℝ) ^ (50 : ℤ)), (2 : ℝ) ^ (-50 : ℤ)]
    let res := hashSummationRec doubleBucket xs
    (∑ i : Fin 2048, res.1 i) = 1 + (2 : ℝ) ^ (-50 : ℤ) ∧ res.2 ≤ 8 := by
  intro xs res
  have hsum : ∑ i : Fin 2048, res.1 i = xs.sum := hashSummationRec_sum doubleBucket xs
  have hcalls : res.2 ≤ 2 * xs.length := (hashSummationRec_totalCalls_le doubleBucket xs).2
  refine ⟨?_, ?_⟩
  · rw [hsum]
    simp only [xs, List.sum_cons, List.sum_nil]
    ring
  · simpa [xs] using hcalls

end Papers.arxiv_2211_04402
