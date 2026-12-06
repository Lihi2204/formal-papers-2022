module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Konan, "The arithmetical
   combinatorics of k,l-regular partitions", arXiv:2207.12366, https://arxiv.org/abs/2207.12366,
   DOI: https://doi.org/10.1016/j.disc.2022.113278. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12366.Basic
public import Papers.arxiv_2207_12366.GlaisherBijection
public import Papers.arxiv_2207_12366.OverpartitionBridge
import TauCeti.Combinatorics.Enumerative.Partition.Basic

/-!
# The Case `k = 2` of the Little Glaisher Theorem

Section 3 (`\label{sec:k2}`, lines 202–278) of Isaac Konan, *The arithmetical combinatorics of
$k,l$-regular partitions*, `arXiv:2207.12366`. Builds `caseKTwoBijection` (`stepOneEquiv`,
`stepTwoEquiv` via `glaisherOddCoprimeEquiv`, `stepThreeEquiv`) between `(2, l)`- and
`(l, 2)`-regular partitions of `n`, and verifies all Section 3 examples, the 8-row `(10, 6)`
table, and the `o = 1` remark under standard Lean axioms.

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2207_12366
open Nat (Partition)
open Nat.Partition

private theorem count_sum_ms {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → Multiset β)
    (b : β) : (∑ x ∈ s, f x).count b = ∑ x ∈ s, (f x).count b :=
  map_sum (Multiset.countAddMonoidHom b) f s
private theorem sum_sum_ms {α : Type*} (s : Finset α) (f : α → Multiset ℕ) :
    (∑ x ∈ s, f x).sum = ∑ x ∈ s, (f x).sum := map_sum Multiset.sumAddMonoidHom f s
private theorem mem_sum_ms {α β : Type*} (s : Finset α) (f : α → Multiset β) (b : β) :
    b ∈ ∑ x ∈ s, f x ↔ ∃ x ∈ s, b ∈ f x := by
  classical simp_rw [← Multiset.count_pos, count_sum_ms, Finset.sum_pos_iff]
private theorem count_zero_gt {n a : ℕ} (p : Partition n) (ha : n < a) : p.parts.count a = 0 :=
  Multiset.count_eq_zero.mpr fun hm ↦ Nat.not_le_of_gt ha (le_of_mem_parts hm)
private theorem part_ext_cnt {m n : ℕ} {p : Partition m} {q : Partition n}
    (h : ∀ a, 0 < a → p.parts.count a = q.parts.count a) : p.parts = q.parts :=
  parts_eq_of_count_succ fun k ↦ h (k + 1) (Nat.succ_pos k)
private theorem two_pow_dvd_iff {i u r : ℕ} (hi : ¬ 2 ∣ i) : 2 ^ r ∣ i * 2 ^ u ↔ r ≤ u :=
  ⟨fun hd ↦ (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
      (((Nat.prime_two.coprime_iff_not_dvd.mpr hi).pow_left r).dvd_of_dvd_mul_left hd),
   fun h ↦ dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 h) i⟩

/-- The odd part `o` in the 2-adic factorization `l = o * 2 ^ p`. -/
@[expose] def oddPartTwo (l : ℕ) : ℕ := (factorBasePow 2 l).1
/-- Definitional unfolding for `Papers.arxiv_2207_12366.oddPartTwo`. -/
theorem oddPartTwo_def (l : ℕ) : oddPartTwo l = (factorBasePow 2 l).1 := rfl
/-- The 2-adic valuation exponent `p` in the factorization `l = o * 2 ^ p`. -/
@[expose] def twoValExp (l : ℕ) : ℕ := (factorBasePow 2 l).2
/-- Definitional unfolding for `Papers.arxiv_2207_12366.twoValExp`. -/
theorem twoValExp_def (l : ℕ) : twoValExp l = (factorBasePow 2 l).2 := rfl
@[simp] theorem oddPartTwo_zero : oddPartTwo 0 = 0 := by simp [oddPartTwo_def]
@[simp] theorem twoValExp_zero : twoValExp 0 = 0 := by simp [twoValExp_def]
@[simp] theorem oddPartTwo_mul_two_pow (l : ℕ) : oddPartTwo l * 2 ^ twoValExp l = l :=
  factorBasePow_fst_mul_pow 2 l
/-- For `0 < l`, `oddPartTwo l` is strictly positive. -/
theorem oddPartTwo_pos {l : ℕ} (hl : 0 < l) : 0 < oddPartTwo l := factorBasePow_fst_pos hl
/-- For `0 < l`, `2` does not divide `oddPartTwo l`. -/
theorem not_two_dvd_oddPartTwo {l : ℕ} (hl : 0 < l) : ¬ 2 ∣ oddPartTwo l :=
  not_dvd_factorBasePow_fst (by decide) hl
/-- For `0 < l`, `oddPartTwo l` is odd. -/
theorem oddPartTwo_odd {l : ℕ} (hl : 0 < l) : Odd (oddPartTwo l) :=
  Nat.not_even_iff_odd.mp fun he ↦ not_two_dvd_oddPartTwo hl (even_iff_two_dvd.mp he)
/-- Evaluation of `oddPartTwo` on `i * 2 ^ u` when `¬ 2 ∣ i`. -/
theorem oddPartTwo_mul_two_pow_of_not_dvd {i : ℕ} (hi : ¬ 2 ∣ i) (u : ℕ) :
    oddPartTwo (i * 2 ^ u) = i := by rw [oddPartTwo_def, factorBasePow_mul_pow (by decide) hi u]
/-- Evaluation of `twoValExp` on `i * 2 ^ u` when `¬ 2 ∣ i`. -/
theorem twoValExp_mul_two_pow_of_not_dvd {i : ℕ} (hi : ¬ 2 ∣ i) (u : ℕ) :
    twoValExp (i * 2 ^ u) = u := by rw [twoValExp_def, factorBasePow_mul_pow (by decide) hi u]
/-- Evaluations of `twoValExp` and `oddPartTwo` on `l = 5, 6, 8`. -/
theorem example_l_five_six_eight :
    (twoValExp 5 = 0 ∧ oddPartTwo 5 = 5) ∧ (twoValExp 6 = 1 ∧ oddPartTwo 6 = 3) ∧
      (twoValExp 8 = 3 ∧ oddPartTwo 8 = 1) :=
  have ex : ∀ i u, ¬ 2 ∣ i → twoValExp (i * 2 ^ u) = u ∧ oddPartTwo (i * 2 ^ u) = i :=
    fun i u hi ↦ ⟨twoValExp_mul_two_pow_of_not_dvd hi u, oddPartTwo_mul_two_pow_of_not_dvd hi u⟩
  ⟨ex 5 0 (by decide), ex 3 1 (by decide), ex 1 3 (by decide)⟩

/-- The `j`-th digit `\beta_{j+1}` of frequency `f` relative to `l = o * 2 ^ p`. -/
@[expose] def betaDigit (l f : ℕ) (j : Fin (twoValExp l + 1)) : ℕ :=
  if j.1 < twoValExp l then (f / 2 ^ j.1) % 2 else f / 2 ^ twoValExp l
/-- Definitional unfolding for `Papers.arxiv_2207_12366.betaDigit`. -/
theorem betaDigit_def (l f : ℕ) (j : Fin (twoValExp l + 1)) :
    betaDigit l f j = if j.1 < twoValExp l then (f / 2 ^ j.1) % 2 else f / 2 ^ twoValExp l := rfl
@[simp] theorem betaDigit_zero (l : ℕ) (j : Fin (twoValExp l + 1)) : betaDigit l 0 j = 0 := by
  simp [betaDigit_def]
/-- For `j.1 < twoValExp l`, `betaDigit l f j = (f / 2 ^ j.1) % 2`. -/
theorem betaDigit_of_lt (l f : ℕ) {j : Fin (twoValExp l + 1)} (hj : j.1 < twoValExp l) :
    betaDigit l f j = (f / 2 ^ j.1) % 2 := ite_eq_left_iff.mpr fun h ↦ absurd hj h
@[simp] theorem betaDigit_last (l f : ℕ) :
    betaDigit l f (Fin.last (twoValExp l)) = f / 2 ^ twoValExp l := by simp [betaDigit_def]
/-- Lower digits (`j.1 < twoValExp l`) are strictly less than `2`. -/
theorem betaDigit_lt_two (l f : ℕ) {j : Fin (twoValExp l + 1)} (hj : j.1 < twoValExp l) :
    betaDigit l f j < 2 := by rw [betaDigit_of_lt l f hj]; exact Nat.mod_lt _ (by decide)
/-- When `f < l`, the top digit `betaDigit l f (Fin.last _)` is `< oddPartTwo l`. -/
theorem betaDigit_last_lt_oddPartTwo {l f : ℕ} (hf : f < l) :
    betaDigit l f (Fin.last (twoValExp l)) < oddPartTwo l := by
  rw [betaDigit_last]; exact Nat.div_lt_of_lt_mul (by rwa [mul_comm, oddPartTwo_mul_two_pow])

private theorem sum_mixed_digits (p f : ℕ) :
    (∑ j : Fin (p + 1), (if j.1 < p then (f / 2 ^ j.1) % 2 else f / 2 ^ p) * 2 ^ j.1) = f := by
  induction p generalizing f with
  | zero => simp
  | succ p ih =>
    rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte, Nat.div_one,
      pow_zero, mul_one, Fin.val_succ, Nat.succ_lt_succ_iff, pow_succ', ← Nat.div_div_eq_div_mul]
    have h := congrArg (2 * ·) (ih (f / 2)); rw [Finset.mul_sum] at h
    rw [show (∑ x : Fin (p + 1), (if x.1 < p then (f / 2 / 2 ^ x.1) % 2 else f / 2 / 2 ^ p) *
        (2 * 2 ^ x.1)) = 2 * (f / 2) from
      (Finset.sum_congr rfl fun _ _ ↦ by ring).trans h, add_comm, Nat.div_add_mod]

private theorem mixed_digit_unique {p : ℕ} (d : Fin (p + 1) → ℕ)
    (hd : ∀ j : Fin (p + 1), j.1 < p → d j < 2) (j : Fin (p + 1)) :
    (if j.1 < p then ((∑ k : Fin (p + 1), d k * 2 ^ k.1) / 2 ^ j.1) % 2
      else (∑ k : Fin (p + 1), d k * 2 ^ k.1) / 2 ^ p) = d j := by
  induction p with
  | zero => fin_cases j; simp
  | succ p ih =>
    set T := ∑ k : Fin (p + 1), d k.succ * 2 ^ k.1
    have hS : (∑ k : Fin (p + 2), d k * 2 ^ k.1) = d 0 + 2 * T := by
      rw [Fin.sum_univ_succ, Finset.mul_sum, Fin.val_zero, pow_zero, mul_one]
      exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by rw [Fin.val_succ, pow_succ']; ring)
    have hd0 := hd 0 (Nat.zero_lt_succ p); refine Fin.cases (by simp [hS]; omega) (fun j' ↦ ?_) j
    simp only [Fin.val_succ, Nat.succ_lt_succ_iff, pow_succ', ← Nat.div_div_eq_div_mul, hS,
      show (d 0 + 2 * T) / 2 = T by omega]
    exact ih (fun k ↦ d k.succ) (fun k hk ↦ hd k.succ (Nat.succ_lt_succ hk)) j'

/-- Reconstruction `∑ j : Fin (twoValExp l + 1), betaDigit l f j * 2 ^ j.1 = f`. -/
theorem sum_betaDigit_mul_pow (l f : ℕ) :
    ∑ j : Fin (twoValExp l + 1), betaDigit l f j * 2 ^ j.1 = f := sum_mixed_digits (twoValExp l) f

private theorem sum_fin_lt_two_pow {p : ℕ} (d : Fin p → ℕ) (hd : ∀ j, d j < 2) :
    ∑ j : Fin p, d j * 2 ^ j.1 < 2 ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last, pow_succ]
    have h1 : ∑ j : Fin p, d j.castSucc * 2 ^ (j.castSucc : ℕ) < 2 ^ p := by
      simpa using ih (fun j ↦ d j.castSucc) (fun j ↦ hd j.castSucc)
    have h2 : d (Fin.last p) * 2 ^ p ≤ 2 ^ p := by
      simpa using Nat.mul_le_mul_right (2 ^ p) (Nat.le_of_lt_succ (hd (Fin.last p)))
    omega

/-- Uniqueness of the Step-1 mixed-radix digit representation. -/
theorem betaDigit_unique (l : ℕ) (d : Fin (twoValExp l + 1) → ℕ)
    (hd : ∀ j : Fin (twoValExp l + 1), j.1 < twoValExp l → d j < 2) (j : Fin (twoValExp l + 1)) :
    betaDigit l (∑ k : Fin (twoValExp l + 1), d k * 2 ^ k.1) j = d j := mixed_digit_unique d hd j

/-- A Step-1 `(p + 1)`-tuple `(λ_{1,1}, ..., λ_{1,p+1})` of weighted partitions summing to `n`. -/
structure StepOneTuple (n l : ℕ) where
  /-- Component weights `w_j` of the `p + 1` partitions. -/
  weights : Fin (twoValExp l + 1) → ℕ
  /-- Total weight conservation `∑ j, w_j = n`. -/
  sum_weights : ∑ j : Fin (twoValExp l + 1), weights j = n
  /-- Component partitions `λ_{1, j}` of weight `w_j`. -/
  partsTuple : ∀ j : Fin (twoValExp l + 1), Partition (weights j)
  /-- Every part of `λ_{1, j}` has 2-adic valuation `j`. -/
  twoVal_eq : ∀ (j : Fin (twoValExp l + 1)) (x : ℕ), x ∈ (partsTuple j).parts → twoValExp x = j.1
  /-- Frequency bound: `< 2` for `j < p` and `< oddPartTwo l` for `j = p`. -/
  count_lt : ∀ (j : Fin (twoValExp l + 1)) (x : ℕ),
    (partsTuple j).parts.count x < if j.1 < twoValExp l then 2 else oddPartTwo l

/-- Extensionality for `StepOneTuple` via component part multisets. -/
theorem StepOneTuple.ext_parts {n l : ℕ} {t₁ t₂ : StepOneTuple n l}
    (h : ∀ j, (t₁.partsTuple j).parts = (t₂.partsTuple j).parts) : t₁ = t₂ := by
  cases t₁ with | mk w₁ _ p₁ _ _ => cases t₂ with | mk w₂ _ p₂ _ _ =>
  have hw : w₁ = w₂ := funext fun j ↦ by rw [← (p₁ j).parts_sum, ← (p₂ j).parts_sum, h j]
  subst hw; congr 1; funext j; exact Partition.ext (h j)

private theorem stepOne_weight_le {n l : ℕ} (t : StepOneTuple n l) (j : Fin (twoValExp l + 1)) :
    t.weights j ≤ n :=
  (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans_eq t.sum_weights

private def stepOneParts (l : ℕ) (s : Multiset ℕ) (j : Fin (twoValExp l + 1)) : Multiset ℕ :=
  ∑ i ∈ s.toFinset, Multiset.replicate (betaDigit l (s.count i) j) (i * 2 ^ j.1)

private theorem count_stepOneParts {n l : ℕ} {p : Partition n}
    (hp : p ∈ regularPartitions n 2 l) (j : Fin (twoValExp l + 1)) (a : ℕ) :
    (stepOneParts l p.parts j).count a =
      if 0 < a ∧ twoValExp a = j.1 then betaDigit l (p.parts.count (oddPartTwo a)) j else 0 := by
  dsimp [stepOneParts]; rw [count_sum_ms]
  have hz : ∀ i ∈ p.parts.toFinset, i * 2 ^ j.1 ≠ a →
      (Multiset.replicate (betaDigit l (p.parts.count i) j) (i * 2 ^ j.1)).count a = 0 :=
    fun _ _ hne ↦ by rw [Multiset.count_replicate, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  have hodd : ∀ {i}, i ∈ p.parts.toFinset → oddPartTwo (i * 2 ^ j.1) = i := fun hi ↦
    oddPartTwo_mul_two_pow_of_not_dvd (((mem_regularPartitions.mp hp) _
      (Multiset.mem_toFinset.mp hi)).1) j.1
  split_ifs with hc
  · by_cases hm : oddPartTwo a ∈ p.parts.toFinset
    · rw [Finset.sum_eq_single (oddPartTwo a), Multiset.count_replicate,
        ite_eq_left_iff.mpr fun h ↦ absurd (hc.2 ▸ oddPartTwo_mul_two_pow a) h]
      exacts [fun i hi hne ↦ hz i hi fun he ↦ hne (he ▸ hodd hi).symm, fun h ↦ absurd hm h]
    · rw [Finset.sum_eq_zero fun i hi ↦ hz i hi fun he ↦ hm (by rw [← he, hodd hi]; exact hi),
        Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hm), betaDigit_zero]
  · refine Finset.sum_eq_zero fun i hi ↦ hz i hi fun he ↦ hc ?_
    have m := Multiset.mem_toFinset.mp hi
    exact he ▸ ⟨Nat.mul_pos (p.parts_pos m) (Nat.pow_pos (by decide)),
      twoValExp_mul_two_pow_of_not_dvd (((mem_regularPartitions.mp hp) i m).1) j.1⟩

private def stepOneBackParts {n l : ℕ} (t : StepOneTuple n l) : Multiset ℕ :=
  ∑ j : Fin (twoValExp l + 1),
    (t.partsTuple j).parts.bind fun x ↦ Multiset.replicate (2 ^ j.1) (oddPartTwo x)

private theorem count_stepOneBackParts {n l : ℕ} (t : StepOneTuple n l) {i : ℕ} (hi : ¬ 2 ∣ i) :
    (stepOneBackParts t).count i =
      ∑ j : Fin (twoValExp l + 1), (t.partsTuple j).parts.count (i * 2 ^ j.1) * 2 ^ j.1 := by
  dsimp [stepOneBackParts]; rw [count_sum_ms]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hiff : ∀ x ∈ (t.partsTuple j).parts, oddPartTwo x = i ↔ x = i * 2 ^ j.1 := fun x hx ↦
    ⟨fun h ↦ by rw [← oddPartTwo_mul_two_pow x, h, t.twoVal_eq j x hx],
     fun h ↦ by rw [h, oddPartTwo_mul_two_pow_of_not_dvd hi j.1]⟩
  revert hiff; generalize (t.partsTuple j).parts = s; intro hiff
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.cons_bind, Multiset.count_add, Multiset.count_replicate, Multiset.count_cons,
      ih fun y hy ↦ hiff y (Multiset.mem_cons_of_mem hy)]; have hfx := hiff x (by simp)
    by_cases hx : x = i * 2 ^ j.1 <;>
      [simp [hfx.mpr hx, hx.symm, add_mul, add_comm]; simp [mt hfx.mp hx, Ne.symm hx]]

private def stepOneBackward (n l : ℕ) (t : StepOneTuple n l) :
    {p : Partition n // p ∈ regularPartitions n 2 l} :=
  ⟨{ parts := stepOneBackParts t
     parts_pos hy := by
       obtain ⟨j, _, hj⟩ := (mem_sum_ms _ _ _).mp hy
       obtain ⟨x, hx, hyx⟩ := Multiset.mem_bind.mp hj
       exact Multiset.eq_of_mem_replicate hyx ▸ oddPartTwo_pos ((t.partsTuple j).parts_pos hx)
     parts_sum := by
       rw [stepOneBackParts, sum_sum_ms]
       refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans t.sum_weights
       rw [Multiset.sum_bind, show (t.partsTuple j).parts.map (fun x ↦
           (Multiset.replicate (2 ^ j.1) (oddPartTwo x)).sum) = (t.partsTuple j).parts from by
         conv_rhs => rw [← Multiset.map_id' (t.partsTuple j).parts]
         exact Multiset.map_congr rfl fun x hx ↦ by
           rw [Multiset.sum_replicate, smul_eq_mul, mul_comm, ← t.twoVal_eq j x hx,
             oddPartTwo_mul_two_pow], (t.partsTuple j).parts_sum] },
   by
    rw [mem_regularPartitions, isRegularPartition_iff]; intro i hi; dsimp [stepOneBackParts] at hi
    obtain ⟨j₀, _, hj₀⟩ := (mem_sum_ms _ _ _).mp hi
    obtain ⟨x₀, hx₀, hix₀⟩ := Multiset.mem_bind.mp hj₀
    have h2i := Multiset.eq_of_mem_replicate hix₀ ▸
      not_two_dvd_oddPartTwo ((t.partsTuple j₀).parts_pos hx₀)
    refine ⟨h2i, ?_⟩; dsimp only; rw [count_stepOneBackParts t h2i, Fin.sum_univ_castSucc]
    have hlt := sum_fin_lt_two_pow
      (fun j : Fin (twoValExp l) ↦ (t.partsTuple j.castSucc).parts.count (i * 2 ^ j.1))
      (fun j ↦ by simpa [j.isLt] using t.count_lt j.castSucc (i * 2 ^ j.1))
    have hle := Nat.mul_le_mul_right (2 ^ twoValExp l)
      (show (t.partsTuple (Fin.last _)).parts.count (i * 2 ^ twoValExp l) < oddPartTwo l by
        simpa using t.count_lt (Fin.last _) _)
    have hl := oddPartTwo_mul_two_pow l; simp only [Fin.val_castSucc, Fin.val_last] at *
    rw [Nat.succ_mul] at hle; omega⟩

/-- **Step 1 bijection**: equivalence between `(2, l)`-regular partitions of `n` and
`StepOneTuple n l` (`0 < l`). -/
def stepOneEquiv (n l : ℕ) (hl : 0 < l) :
    {p : Partition n // p ∈ regularPartitions n 2 l} ≃ StepOneTuple n l where
  toFun p :=
    { weights j := (stepOneParts l p.1.parts j).sum
      sum_weights := by
        simp_rw [stepOneParts, sum_sum_ms, Multiset.sum_replicate, smul_eq_mul]
        rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ ↦ by
          rw [show (∑ j : Fin (twoValExp l + 1),
              betaDigit l (p.1.parts.count i) j * (i * 2 ^ j.1)) =
            (∑ j : Fin (twoValExp l + 1), betaDigit l (p.1.parts.count i) j * 2 ^ j.1) * i by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
            sum_betaDigit_mul_pow]]
        simpa [smul_eq_mul, p.1.parts_sum] using (Finset.sum_multiset_count p.1.parts).symm
      partsTuple j :=
        { parts := stepOneParts l p.1.parts j, parts_sum := rfl
          parts_pos hx := by
            obtain ⟨i, hi, hxi⟩ := (mem_sum_ms _ _ _).mp hx; rw [Multiset.eq_of_mem_replicate hxi]
            exact Nat.mul_pos (p.1.parts_pos (Multiset.mem_toFinset.mp hi))
              (Nat.pow_pos (by decide)) }
      twoVal_eq j x hx := by
        obtain ⟨i, hi, hxi⟩ := (mem_sum_ms _ _ _).mp hx; rw [Multiset.eq_of_mem_replicate hxi]
        exact twoValExp_mul_two_pow_of_not_dvd
          (((mem_regularPartitions.mp p.2) i (Multiset.mem_toFinset.mp hi)).1) j.1
      count_lt j x := by
        dsimp only; rw [count_stepOneParts p.2 j x]; split_ifs with h0 h1 h2
        · exact betaDigit_lt_two l _ h1
        · obtain rfl : j = Fin.last (twoValExp l) := Fin.ext (by have := j.isLt; simp; omega)
          exact betaDigit_last_lt_oddPartTwo (((mem_regularPartitions_iff_count hl).mp p.2).2 _)
        · decide
        · exact oddPartTwo_pos hl }
  invFun := stepOneBackward n l
  left_inv p := Subtype.ext <| Partition.ext <| part_ext_cnt fun a ha ↦ by
    by_cases h2 : 2 ∣ a
    · rw [((mem_regularPartitions_iff_count hl).mp (stepOneBackward n l _).2).1 a h2,
        ((mem_regularPartitions_iff_count hl).mp p.2).1 a h2]
    · change (stepOneBackParts _).count a = p.1.parts.count a; rw [count_stepOneBackParts _ h2]
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (sum_betaDigit_mul_pow l _)
      dsimp only; rw [count_stepOneParts p.2 j (a * 2 ^ j.1),
        twoValExp_mul_two_pow_of_not_dvd h2 j.1, oddPartTwo_mul_two_pow_of_not_dvd h2 j.1,
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨Nat.mul_pos ha (Nat.pow_pos (by decide)), rfl⟩ h]
  right_inv t := StepOneTuple.ext_parts fun j ↦ part_ext_cnt fun a ha ↦ by
    change (stepOneParts l (stepOneBackward n l t).1.parts j).count a = _
    rw [count_stepOneParts (stepOneBackward n l t).2 j a]; by_cases hval : twoValExp a = j.1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨ha, hval⟩ h]
      change betaDigit l ((stepOneBackParts t).count (oddPartTwo a)) j = _
      rw [count_stepOneBackParts t (not_two_dvd_oddPartTwo ha),
        betaDigit_unique l (fun k ↦ (t.partsTuple k).parts.count (oddPartTwo a * 2 ^ k.1))
          (fun k hk ↦ by simpa [hk] using t.count_lt k (oddPartTwo a * 2 ^ k.1)) j,
        ← hval, oddPartTwo_mul_two_pow]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hval]
      exact (Multiset.count_eq_zero.mpr fun hm ↦ hval (t.twoVal_eq j a hm)).symm

/-- Closed-form frequency of `a > 0` in the `j`-th component of `stepOneEquiv n l hl p`. -/
theorem count_stepOneEquiv {n l : ℕ} (hl : 0 < l)
    (p : {p : Partition n // p ∈ regularPartitions n 2 l})
    (j : Fin (twoValExp l + 1)) {a : ℕ} (ha : 0 < a) :
    ((stepOneEquiv n l hl p).partsTuple j).parts.count a =
      if twoValExp a = j.1 then betaDigit l (p.1.parts.count (oddPartTwo a)) j else 0 := by
  change (stepOneParts l p.1.parts j).count a = _; rw [count_stepOneParts p.2 j a]; simp [ha]

/-- Closed-form frequency of `i * 2 ^ j` (`¬ 2 ∣ i`) in the `j`-th component of `stepOneEquiv`. -/
theorem count_stepOneEquiv_mul_pow {n l : ℕ} (hl : 0 < l)
    (p : {p : Partition n // p ∈ regularPartitions n 2 l})
    (j : Fin (twoValExp l + 1)) {i : ℕ} (hi : ¬ 2 ∣ i) :
    ((stepOneEquiv n l hl p).partsTuple j).parts.count (i * 2 ^ j.1) =
      betaDigit l (p.1.parts.count i) j := by
  have hipos : 0 < i := Nat.pos_of_ne_zero fun h0 ↦ hi (h0 ▸ dvd_zero 2)
  rw [count_stepOneEquiv hl p j (Nat.mul_pos hipos (Nat.pow_pos (by decide))),
    twoValExp_mul_two_pow_of_not_dvd hi j.1, oddPartTwo_mul_two_pow_of_not_dvd hi j.1]; simp

/-- Scaling equivalence between partitions of `m * w` into multiples of `m` (`0 < m`) and
partitions of `w`, dividing/multiplying every part by `m`. -/
def scaleDivEquiv (w m : ℕ) (hm : 0 < m) :
    {p : Partition (m * w) // ∀ x ∈ p.parts, m ∣ x} ≃ Partition w where
  toFun p :=
    { parts := p.1.parts.map (· / m)
      parts_pos ha := by
        obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp ha
        exact Nat.div_pos (Nat.le_of_dvd (p.1.parts_pos hx) (p.2 x hx)) hm
      parts_sum := Nat.mul_left_cancel hm <| by
        rw [← Multiset.sum_map_mul_left, show p.1.parts.map (fun x ↦ m * (x / m)) = p.1.parts by
          conv_rhs => rw [← Multiset.map_id' p.1.parts]
          exact Multiset.map_congr rfl fun x hx ↦ Nat.mul_div_cancel' (p.2 x hx), p.1.parts_sum] }
  invFun q :=
    ⟨{ parts := q.parts.map (m * ·)
       parts_pos ha := by
         obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp ha; exact Nat.mul_pos hm (q.parts_pos hx)
       parts_sum := by
         simpa [q.parts_sum] using Multiset.sum_map_mul_left (s := q.parts) (f := id) (a := m) },
     fun x hx ↦ by obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx; exact dvd_mul_right m y⟩
  left_inv p := Subtype.ext <| Partition.ext <| by
    dsimp only; rw [Multiset.map_map]; conv_rhs => rw [← Multiset.map_id' p.1.parts]
    exact Multiset.map_congr rfl fun x hx ↦ Nat.mul_div_cancel' (p.2 x hx)
  right_inv q := Partition.ext <| by
    dsimp only; rw [Multiset.map_map]; conv_rhs => rw [← Multiset.map_id' q.parts]
    exact Multiset.map_congr rfl fun x _ ↦ Nat.mul_div_cancel_left x hm

private theorem count_map_mul {m : ℕ} (hm : 0 < m) (s : Multiset ℕ) (y : ℕ) :
    (s.map (m * ·)).count (m * y) = s.count y := by
  by_cases hy : y ∈ s
  · exact Multiset.count_map_eq_count (m * ·) s (fun _ _ _ _ h ↦ Nat.mul_left_cancel hm h) y hy
  · rw [Multiset.count_eq_zero.mpr hy, Multiset.count_eq_zero]; rintro hm'
    obtain ⟨a, ha, heq⟩ := Multiset.mem_map.mp hm'; exact hy (Nat.mul_left_cancel hm heq ▸ ha)

/-- Part frequency under `scaleDivEquiv w m hm`. -/
theorem count_scaleDivEquiv {w m : ℕ} (hm : 0 < m)
    (p : {p : Partition (m * w) // ∀ x ∈ p.parts, m ∣ x}) (y : ℕ) :
    (scaleDivEquiv w m hm p).parts.count y = p.1.parts.count (m * y) := by
  conv_rhs => rw [(congrArg (fun r ↦ r.1.parts) ((scaleDivEquiv w m hm).left_inv p)).symm]
  exact (count_map_mul hm _ y).symm
/-- Part frequency under `(scaleDivEquiv w m hm).symm`. -/
theorem count_scaleDivEquiv_symm_mul {w m : ℕ} (hm : 0 < m) (q : Partition w) (y : ℕ) :
    ((scaleDivEquiv w m hm).symm q).1.parts.count (m * y) = q.parts.count y :=
  count_map_mul hm q.parts y
/-- Non-multiples of `m` have frequency `0` under `(scaleDivEquiv w m hm).symm`. -/
theorem count_scaleDivEquiv_symm_of_not_dvd {w m : ℕ} (hm : 0 < m) (q : Partition w)
    {x : ℕ} (hx : ¬ m ∣ x) : ((scaleDivEquiv w m hm).symm q).1.parts.count x = 0 :=
  Multiset.count_eq_zero.mpr fun hm' ↦ hx (((scaleDivEquiv w m hm).symm q).2 x hm')

private theorem glaisherInv_not_dvd {w b₁ b₂ : ℕ} (hb₁ : 0 < b₁)
    (q : {q : Partition w // q ∈ regularPartitions w b₂ b₁}) :
    ((glaisherBijection w b₁ hb₁).symm ⟨q.1, (Finset.mem_inter.mp q.2).2⟩).1 ∈
      restricted w (fun x ↦ ¬ b₂ ∣ x ∧ ¬ b₁ ∣ x) := by
  let μ : {μ : Partition w // μ ∈ countRestricted w b₁} := ⟨q.1, (Finset.mem_inter.mp q.2).2⟩
  simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and]; intro i hi
  have hnd : ¬ b₁ ∣ i := (Finset.mem_filter.mp ((glaisherBijection w b₁ hb₁).symm μ).2).2 i hi
  refine ⟨?_, hnd⟩; by_cases hb : 2 ≤ b₁
  · have hp : 0 < ((glaisherBijection w b₁ hb₁).symm μ).1.parts.count i :=
      Multiset.count_pos.mpr hi
    rw [count_glaisherBijection_symm_of_not_dvd hb₁ hb μ hnd, glaisherBasisSum_def] at hp
    obtain ⟨h, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp.ne'
    exact fun hd ↦ ((mem_regularPartitions.mp q.2) _ (Multiset.count_pos.mp
      (Nat.pos_of_ne_zero (left_ne_zero_of_mul ht)))).1 (dvd_mul_of_dvd_left hd _)
  · exact absurd ((by omega : b₁ = 1) ▸ one_dvd i) hnd

private theorem glaisherMap_mem_reg {w b₁ b₂ : ℕ} (hb₁ : 0 < b₁) (hcop : Nat.Coprime b₁ b₂)
    (r : {r : Partition w // r ∈ restricted w (fun x ↦ ¬ b₂ ∣ x ∧ ¬ b₁ ∣ x)})
    (hr : r.1 ∈ restricted w (¬ b₁ ∣ ·)) :
    (glaisherBijection w b₁ hb₁ ⟨r.1, hr⟩).1 ∈ regularPartitions w b₂ b₁ := by
  set q := glaisherBijection w b₁ hb₁ ⟨r.1, hr⟩
  rw [mem_regularPartitions, isRegularPartition_iff]; intro j hj
  refine ⟨?_, (Finset.mem_filter.mp q.2).2 j hj⟩; by_cases hb : 2 ≤ b₁
  · have hpos : 0 < q.1.parts.count ((factorBasePow b₁ j).1 * b₁ ^ (factorBasePow b₁ j).2) :=
      (factorBasePow_fst_mul_pow b₁ j).symm ▸ Multiset.count_pos.mpr hj
    rw [count_glaisherBijection_apply hb₁ hb ⟨r.1, hr⟩
      (not_dvd_factorBasePow_fst hb (q.1.parts_pos hj))] at hpos
    have hm : (factorBasePow b₁ j).1 ∈ r.1.parts := Multiset.count_pos.mp (Nat.pos_of_ne_zero
      fun hz ↦ by dsimp only at hpos; rw [hz, Nat.zero_div, Nat.zero_mod] at hpos; omega)
    rw [← factorBasePow_fst_mul_pow b₁ j]
    exact fun hd ↦ ((Finset.mem_filter.mp r.2).2 _ hm).1
      ((hcop.symm.pow_right _).dvd_of_dvd_mul_right hd)
  · have := Multiset.count_pos.mpr hj; have := (Finset.mem_filter.mp q.2).2 j hj; omega

/-- For odd `o > 0`, `\Phi_o^{-1}` maps `(2, o)`-regular partitions into partitions with parts
divisible by neither `2` nor `o`. -/
theorem glaisherInv_mem_not_two_not_odd {w o : ℕ} (ho : 0 < o)
    (q : {q : Partition w // q ∈ regularPartitions w 2 o}) :
    ((glaisherBijection w o ho).symm ⟨q.1, (Finset.mem_inter.mp q.2).2⟩).1 ∈
      restricted w (fun x ↦ ¬ 2 ∣ x ∧ ¬ o ∣ x) := glaisherInv_not_dvd ho q

/-- For odd `o > 0`, `\Phi_o` maps partitions with parts divisible by neither `2` nor `o` into
`(2, o)`-regular partitions. -/
theorem glaisherMap_mem_regular_two_odd {w o : ℕ} (ho : 0 < o) (hodd : ¬ 2 ∣ o)
    (r : {r : Partition w // r ∈ restricted w (fun x ↦ ¬ 2 ∣ x ∧ ¬ o ∣ x)}) :
    (glaisherBijection w o ho ⟨r.1, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun x hx ↦ ((Finset.mem_filter.mp r.2).2 x hx).2⟩⟩).1 ∈
      regularPartitions w 2 o :=
  glaisherMap_mem_reg ho (Nat.prime_two.coprime_iff_not_dvd.mpr hodd).symm r _

/-- For odd `o`, `\Phi_2` maps partitions with parts divisible by neither `2` nor `o` into
`(o, 2)`-regular partitions. -/
theorem glaisherMap_two_mem_regular_odd_two {w o : ℕ} (hodd : ¬ 2 ∣ o)
    (r : {r : Partition w // r ∈ restricted w (fun x ↦ ¬ 2 ∣ x ∧ ¬ o ∣ x)}) :
    (glaisherBijection w 2 (by decide) ⟨r.1, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun x hx ↦ ((Finset.mem_filter.mp r.2).2 x hx).1⟩⟩).1 ∈
      regularPartitions w o 2 :=
  glaisherMap_mem_reg (by decide) (Nat.prime_two.coprime_iff_not_dvd.mpr hodd)
    ⟨r.1, by simpa [restricted, and_comm] using r.2⟩ _

/-- `\Phi_2^{-1}` maps `(o, 2)`-regular partitions into partitions with parts divisible by neither
`2` nor `o`. -/
theorem glaisherInv_two_mem_not_two_not_odd {w o : ℕ}
    (s : {s : Partition w // s ∈ regularPartitions w o 2}) :
    ((glaisherBijection w 2 (by decide)).symm ⟨s.1, (Finset.mem_inter.mp s.2).2⟩).1 ∈
      restricted w (fun x ↦ ¬ 2 ∣ x ∧ ¬ o ∣ x) := by
  simpa [restricted, and_comm] using glaisherInv_not_dvd (b₂ := o) (by decide) s

private theorem glaisher_rt {w b₁ b₂ : ℕ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (q : {q : Partition w // q ∈ countRestricted w b₁})
    (h1 : ((glaisherBijection w b₁ hb₁).symm q).1 ∈ restricted w (¬ b₂ ∣ ·))
    (h2 : ((glaisherBijection w b₂ hb₂).symm ⟨(glaisherBijection w b₂ hb₂
        ⟨((glaisherBijection w b₁ hb₁).symm q).1, h1⟩).1,
        (glaisherBijection w b₂ hb₂ _).2⟩).1 ∈ restricted w (¬ b₁ ∣ ·)) :
    (glaisherBijection w b₁ hb₁ ⟨_, h2⟩).1 = q.1 := by
  set r₀ := (glaisherBijection w b₁ hb₁).symm q
  have hs := congrArg Subtype.val ((glaisherBijection w b₂ hb₂).symm_apply_apply ⟨r₀.1, h1⟩)
  rw [show (⟨_, h2⟩ : {r : Partition w // r ∈ restricted w (¬ b₁ ∣ ·)}) = r₀ from Subtype.ext hs]
  exact congrArg Subtype.val ((glaisherBijection w b₁ hb₁).apply_symm_apply q)

/-- The Step-2 core bijection `\Phi_2 \circ \Phi_o^{-1}` between `(2, o)`-regular and
`(o, 2)`-regular partitions of `w`, for odd `o` (`0 < o`, `¬ 2 ∣ o`). -/
noncomputable def glaisherOddCoprimeEquiv (w o : ℕ) (ho : 0 < o) (hodd : ¬ 2 ∣ o) :
    {q : Partition w // q ∈ regularPartitions w 2 o} ≃
      {s : Partition w // s ∈ regularPartitions w o 2} where
  toFun q :=
    ⟨_, glaisherMap_two_mem_regular_odd_two hodd ⟨_, glaisherInv_mem_not_two_not_odd ho q⟩⟩
  invFun s :=
    ⟨_, glaisherMap_mem_regular_two_odd ho hodd ⟨_, glaisherInv_two_mem_not_two_not_odd s⟩⟩
  left_inv q := Subtype.ext <| glaisher_rt ho (by decide) ⟨q.1, (Finset.mem_inter.mp q.2).2⟩ _ _
  right_inv s := Subtype.ext <| glaisher_rt (by decide) ho ⟨s.1, (Finset.mem_inter.mp s.2).2⟩ _ _

/-- Closed-form frequency of `i * 2 ^ u` (`¬ 2 ∣ i`, `¬ o ∣ i`) under `glaisherOddCoprimeEquiv`
when `2 ≤ o`. -/
theorem count_glaisherOddCoprimeEquiv {w o : ℕ} (ho : 0 < o) (ho2 : 2 ≤ o) (hodd : ¬ 2 ∣ o)
    (q : {q : Partition w // q ∈ regularPartitions w 2 o}) {i : ℕ} (h2i : ¬ 2 ∣ i)
    (hoi : ¬ o ∣ i) (u : ℕ) :
    (glaisherOddCoprimeEquiv w o ho hodd q).1.parts.count (i * 2 ^ u) =
      (glaisherBasisSum o q.1 i / 2 ^ u) % 2 := by
  change (glaisherBijection w 2 (by decide) _).1.parts.count (i * 2 ^ u) = _
  rw [count_glaisherBijection_apply (by decide) (by decide) _ h2i u,
    count_glaisherBijection_symm_of_not_dvd ho ho2 _ hoi]

/-- A Step-2 `(p + 1)`-tuple `(μ_{1,1}, ..., μ_{1,p+1})` of `(l, 2)`-regular partitions. -/
structure StepTwoTuple (n l : ℕ) where
  /-- Component weights `w_j` summing to `n`. -/
  weights : Fin (twoValExp l + 1) → ℕ
  /-- Total weight conservation `∑ j, w_j = n`. -/
  sum_weights : ∑ j : Fin (twoValExp l + 1), weights j = n
  /-- Component partitions `μ_{1, j}` of weight `w_j`. -/
  partsTuple : ∀ j : Fin (twoValExp l + 1), Partition (weights j)
  /-- 2-adic valuation layer: `min (twoValExp l) (twoValExp x) = j.1`. -/
  twoVal_spec : ∀ (j : Fin (twoValExp l + 1)) (x : ℕ),
    x ∈ (partsTuple j).parts → min (twoValExp l) (twoValExp x) = j.1
  /-- Every component `μ_{1, j}` is `(l, 2)`-regular. -/
  regular : ∀ j : Fin (twoValExp l + 1), partsTuple j ∈ regularPartitions (weights j) l 2

/-- Extensionality for `StepTwoTuple` via component part multisets. -/
theorem StepTwoTuple.ext_parts {n l : ℕ} {t₁ t₂ : StepTwoTuple n l}
    (h : ∀ j, (t₁.partsTuple j).parts = (t₂.partsTuple j).parts) : t₁ = t₂ := by
  cases t₁ with | mk w₁ _ p₁ _ _ => cases t₂ with | mk w₂ _ p₂ _ _ =>
  have hw : w₁ = w₂ := funext fun j ↦ by rw [← (p₁ j).parts_sum, ← (p₂ j).parts_sum, h j]
  subst hw; congr 1; funext j; exact Partition.ext (h j)

private def scaleDivDvd {w m : ℕ} (hm : 0 < m) (hwd : m ∣ w) :
    {p : Partition w // ∀ x ∈ p.parts, m ∣ x} ≃ Partition (w / m) where
  toFun p := scaleDivEquiv (w / m) m hm
    ⟨⟨p.1.parts, p.1.parts_pos, p.1.parts_sum.trans (Nat.mul_div_cancel' hwd).symm⟩, p.2⟩
  invFun q := let r := (scaleDivEquiv (w / m) m hm).symm q
    ⟨⟨r.1.parts, r.1.parts_pos, r.1.parts_sum.trans (Nat.mul_div_cancel' hwd)⟩, r.2⟩
  left_inv p := Subtype.ext <| Partition.ext <| congrArg (fun r ↦ r.1.parts)
    ((scaleDivEquiv (w / m) m hm).left_inv ⟨⟨p.1.parts, p.1.parts_pos, _⟩, p.2⟩)
  right_inv q := (scaleDivEquiv (w / m) m hm).right_inv q

private theorem count_scaleDivDvd {w m : ℕ} (hm : 0 < m) (hwd : m ∣ w)
    (p : {p : Partition w // ∀ x ∈ p.parts, m ∣ x}) (y : ℕ) :
    (scaleDivDvd hm hwd p).parts.count y = p.1.parts.count (m * y) :=
  count_scaleDivEquiv hm ⟨⟨p.1.parts, p.1.parts_pos, _⟩, p.2⟩ y

private theorem count_scaleDivDvd_symm_mul {w m : ℕ} (hm : 0 < m) (hwd : m ∣ w)
    (q : Partition (w / m)) (y : ℕ) :
    ((scaleDivDvd hm hwd).symm q).1.parts.count (m * y) = q.parts.count y :=
  count_scaleDivEquiv_symm_mul hm q y

private theorem two_pow_dvd_ge {p x : ℕ} (hge : p ≤ twoValExp x) : 2 ^ p ∣ x :=
  oddPartTwo_mul_two_pow x ▸ dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 hge) _

private theorem scale_top_odd_iff {w l : ℕ} (hl : 0 < l) (hwd : 2 ^ twoValExp l ∣ w)
    (p : {p : Partition w // ∀ x ∈ p.parts, 2 ^ twoValExp l ∣ x}) :
    ((∀ x ∈ p.1.parts, twoValExp x = twoValExp l) ∧ ∀ x, p.1.parts.count x < oddPartTwo l) ↔
      scaleDivDvd (Nat.pow_pos (by decide)) hwd p ∈
        regularPartitions (w / 2 ^ twoValExp l) 2 (oddPartTwo l) := by
  have hm : 0 < 2 ^ twoValExp l := Nat.pow_pos (by decide)
  rw [mem_regularPartitions_iff_count (oddPartTwo_pos hl)]
  refine ⟨fun ⟨htv, hc⟩ ↦
      ⟨fun i ⟨r, hrfl⟩ ↦ ?_, fun y ↦ (count_scaleDivDvd hm hwd p y).symm ▸ hc _⟩,
    fun ⟨h2, hlt⟩ ↦ ⟨fun x hx ↦ ?_, fun x ↦ ?_⟩⟩
  · subst hrfl; rw [count_scaleDivDvd hm hwd p]; refine Multiset.count_eq_zero.mpr fun hmem ↦ ?_
    have hr : 0 < r := Nat.pos_of_ne_zero fun h0 ↦ by
      have := p.1.parts_pos hmem; simp [h0] at this
    have htv' := htv _ hmem
    rw [show 2 ^ twoValExp l * (2 * r) = oddPartTwo r * 2 ^ (twoValExp r + (twoValExp l + 1)) from
      by conv_rhs => rw [pow_add, pow_succ]
         conv_lhs => rw [← oddPartTwo_mul_two_pow r]
         ring,
      twoValExp_mul_two_pow_of_not_dvd (not_two_dvd_oddPartTwo hr)] at htv'; omega
  · obtain ⟨y, rfl⟩ := p.2 x hx; rw [mul_comm]
    exact twoValExp_mul_two_pow_of_not_dvd (fun h2' ↦ (Multiset.count_pos.mpr hx).ne'
      (by have := h2 y h2'; rwa [count_scaleDivDvd hm hwd p] at this)) _
  · by_cases hmx : 2 ^ twoValExp l ∣ x
    · obtain ⟨y, rfl⟩ := hmx; have h := hlt y; rwa [count_scaleDivDvd hm hwd p] at h
    · rw [Multiset.count_eq_zero.mpr fun hm' ↦ hmx (p.2 x hm')]; exact oddPartTwo_pos hl

private theorem scale_top_dist_iff {w l : ℕ} (hwd : 2 ^ twoValExp l ∣ w)
    (q : {q : Partition w // ∀ x ∈ q.parts, 2 ^ twoValExp l ∣ x}) :
    q.1 ∈ regularPartitions w l 2 ↔
      scaleDivDvd (Nat.pow_pos (by decide)) hwd q ∈
        regularPartitions (w / 2 ^ twoValExp l) (oddPartTwo l) 2 := by
  have hm : 0 < 2 ^ twoValExp l := Nat.pow_pos (by decide)
  have hl_eq : 2 ^ twoValExp l * oddPartTwo l = l :=
    (mul_comm _ _).trans (oddPartTwo_mul_two_pow l)
  rw [mem_regularPartitions_iff_count (by decide), mem_regularPartitions_iff_count (by decide)]
  refine ⟨fun ⟨hl0, hc⟩ ↦ ⟨fun i hi ↦ ?_, fun y ↦ (count_scaleDivDvd hm hwd q y).symm ▸ hc _⟩,
    fun ⟨ho0, hlt⟩ ↦ ⟨fun x hx ↦ ?_, fun x ↦ ?_⟩⟩
  · rw [count_scaleDivDvd hm hwd q]
    exact hl0 _ (by have h := mul_dvd_mul_left (2 ^ twoValExp l) hi; rwa [hl_eq] at h)
  · obtain ⟨y, rfl⟩ := Dvd.dvd.trans ⟨oddPartTwo l, hl_eq.symm⟩ hx
    have h0 := ho0 y ((mul_dvd_mul_iff_left hm.ne').mp (by rwa [hl_eq]))
    rwa [count_scaleDivDvd hm hwd q] at h0
  · by_cases hmx : 2 ^ twoValExp l ∣ x
    · obtain ⟨y, rfl⟩ := hmx; have h := hlt y; rwa [count_scaleDivDvd hm hwd q] at h
    · rw [Multiset.count_eq_zero.mpr fun hm' ↦ hmx (q.2 x hm')]; decide

private noncomputable def stepTwoTopDvd (w l : ℕ) (hl : 0 < l) (hwd : 2 ^ twoValExp l ∣ w) :
    {p : Partition w // (∀ x ∈ p.parts, twoValExp x = twoValExp l) ∧
        ∀ x, p.parts.count x < oddPartTwo l} ≃
    {q : Partition w // (∀ x ∈ q.parts, twoValExp l ≤ twoValExp x) ∧
        q ∈ regularPartitions w l 2} :=
  let eS := scaleDivDvd (Nat.pow_pos (by decide)) hwd
  ((Equiv.subtypeEquivRight fun p : Partition w ↦
      ⟨fun ⟨h1, h2⟩ ↦ ⟨fun _ hx ↦ two_pow_dvd_ge (h1 _ hx).ge, h1, h2⟩, fun h ↦ h.2⟩).trans <|
    (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans <|
    (eS.subtypeEquiv fun p ↦ scale_top_odd_iff hl hwd p).trans <|
    (glaisherOddCoprimeEquiv (w / 2 ^ twoValExp l) (oddPartTwo l)
      (oddPartTwo_pos hl) (not_two_dvd_oddPartTwo hl)).trans <|
    (eS.subtypeEquiv fun q ↦ scale_top_dist_iff hwd q).symm.trans <|
    (Equiv.subtypeSubtypeEquivSubtypeInter _ _).trans <|
    Equiv.subtypeEquivRight fun q ↦ and_congr_left' ⟨fun hd x hx ↦
      (two_pow_dvd_iff (not_two_dvd_oddPartTwo (q.parts_pos hx))).mp
        (show 2 ^ twoValExp l ∣ oddPartTwo x * 2 ^ twoValExp x by
          rw [oddPartTwo_mul_two_pow]; exact hd x hx), fun hge x hx ↦ two_pow_dvd_ge (hge x hx)⟩)

private theorem stepOne_top_dvd {n l : ℕ} (t : StepOneTuple n l) {j : Fin (twoValExp l + 1)}
    (hj : ¬ j.1 < twoValExp l) : 2 ^ twoValExp l ∣ t.weights j :=
  (t.partsTuple j).parts_sum ▸
    Multiset.dvd_sum fun x hx ↦ two_pow_dvd_ge (by have := t.twoVal_eq j x hx; omega)

private theorem stepTwo_top_ge {n l : ℕ} (t : StepTwoTuple n l) {j : Fin (twoValExp l + 1)}
    (hj : ¬ j.1 < twoValExp l) {x : ℕ} (hx : x ∈ (t.partsTuple j).parts) :
    twoValExp l ≤ twoValExp x := by
  have hmin := t.twoVal_spec j x hx; rw [show j.1 = twoValExp l by omega] at hmin
  exact le_of_eq_of_le hmin.symm (min_le_right _ _)

/-- **Step 2 bijection**: equivalence between `StepOneTuple n l` and `StepTwoTuple n l` (`0 < l`),
leaving lower layers fixed and transforming the top layer via
`2 ^ p ∘ \Phi_2 ∘ \Phi_o^{-1} ∘ (· / 2 ^ p)`. -/
noncomputable def stepTwoEquiv (n l : ℕ) (hl : 0 < l) :
    StepOneTuple n l ≃ StepTwoTuple n l where
  toFun t :=
    let top (j : Fin (twoValExp l + 1)) (hj : ¬ j.1 < twoValExp l) :=
      stepTwoTopDvd (t.weights j) l hl (stepOne_top_dvd t hj) ⟨t.partsTuple j,
        fun x hx ↦ (t.twoVal_eq j x hx).trans (by omega),
        fun x ↦ by simpa [hj] using t.count_lt j x⟩
    { weights := t.weights, sum_weights := t.sum_weights
      partsTuple j := if hj : j.1 < twoValExp l then t.partsTuple j else (top j hj).1
      twoVal_spec j x hx := by
        split_ifs at hx with hj
        · rw [t.twoVal_eq j x hx]; exact min_eq_right hj.le
        · rw [min_eq_left ((top j hj).2.1 x hx)]; omega
      regular j := by
        split_ifs with hj
        · rw [mem_regularPartitions, isRegularPartition_iff]; intro x hx
          refine ⟨fun hld ↦ ?_, by simpa [hj] using t.count_lt j x⟩
          have hdvd : 2 ^ twoValExp l ∣ l :=
            ⟨oddPartTwo l, (oddPartTwo_mul_two_pow l).symm.trans (mul_comm _ _)⟩
          have := (two_pow_dvd_iff (not_two_dvd_oddPartTwo ((t.partsTuple j).parts_pos hx))).mp
            (oddPartTwo_mul_two_pow x ▸ hdvd.trans hld)
          have := t.twoVal_eq j x hx; omega
        · exact (top j hj).2.2 }
  invFun t :=
    let top (j : Fin (twoValExp l + 1)) (hj : ¬ j.1 < twoValExp l) :=
      (stepTwoTopDvd (t.weights j) l hl ((t.partsTuple j).parts_sum ▸
        Multiset.dvd_sum fun _ hx ↦ two_pow_dvd_ge (stepTwo_top_ge t hj hx))).symm
        ⟨t.partsTuple j, fun _ hx ↦ stepTwo_top_ge t hj hx, t.regular j⟩
    { weights := t.weights, sum_weights := t.sum_weights
      partsTuple j := if hj : j.1 < twoValExp l then t.partsTuple j else (top j hj).1
      twoVal_eq j x hx := by
        split_ifs at hx with hj
        · have hmin := t.twoVal_spec j x hx; by_cases hle : twoValExp x < twoValExp l
          · rwa [min_eq_right hle.le] at hmin
          · rw [min_eq_left (Nat.le_of_not_lt hle)] at hmin; omega
        · have := (top j hj).2.1 x hx; omega
      count_lt j x := by
        split_ifs with hj
        · exact ((mem_regularPartitions_iff_count (by decide)).mp (t.regular j)).2 x
        · exact (top j hj).2.2 x }
  left_inv t := StepOneTuple.ext_parts fun j ↦ by
    dsimp only; split_ifs with hj; · rfl
    · exact congrArg (fun r ↦ r.1.parts)
        ((stepTwoTopDvd (t.weights j) l hl (stepOne_top_dvd t hj)).symm_apply_apply _)
  right_inv t := StepTwoTuple.ext_parts fun j ↦ by
    dsimp only; split_ifs with hj; · rfl
    · exact congrArg (fun r ↦ r.1.parts) ((stepTwoTopDvd (t.weights j) l hl _).apply_symm_apply _)

@[simp] theorem stepTwoEquiv_weights {n l : ℕ} (hl : 0 < l) (t : StepOneTuple n l) :
    (stepTwoEquiv n l hl t).weights = t.weights := by dsimp [stepTwoEquiv]

/-- For `j < twoValExp l`, `stepTwoEquiv` leaves the `j`-th component unchanged. -/
theorem stepTwoEquiv_partsTuple_of_lt {n l : ℕ} (hl : 0 < l) (t : StepOneTuple n l)
    {j : Fin (twoValExp l + 1)} (hj : j.1 < twoValExp l) :
    ((stepTwoEquiv n l hl t).partsTuple j).parts = (t.partsTuple j).parts := by
  dsimp [stepTwoEquiv]; exact congrArg Partition.parts (dite_eq_left_iff.mpr fun h ↦ absurd hj h)

/-- Closed-form frequency of `2 ^ p * (i * 2 ^ u)` (`¬ 2 ∣ i`, `¬ o ∣ i`) in the top component of
`stepTwoEquiv n l hl t` when `2 ≤ oddPartTwo l`. -/
theorem count_stepTwoEquiv_last {n l : ℕ} (hl : 0 < l) (ho2 : 2 ≤ oddPartTwo l)
    (t : StepOneTuple n l) {i : ℕ} (h2i : ¬ 2 ∣ i) (hoi : ¬ oddPartTwo l ∣ i) (u : ℕ) :
    ((stepTwoEquiv n l hl t).partsTuple (Fin.last (twoValExp l))).parts.count
        (2 ^ twoValExp l * (i * 2 ^ u)) =
      ((∑ h ∈ Finset.range (t.weights (Fin.last (twoValExp l)) / 2 ^ twoValExp l + 1),
          (t.partsTuple (Fin.last (twoValExp l))).parts.count
            (2 ^ twoValExp l * (i * oddPartTwo l ^ h)) * oddPartTwo l ^ h) / 2 ^ u) % 2 := by
  have hm : 0 < 2 ^ twoValExp l := Nat.pow_pos (by decide)
  let p' : {p : Partition _ // ∀ x ∈ p.parts, 2 ^ twoValExp l ∣ x} :=
    ⟨t.partsTuple (Fin.last (twoValExp l)),
      fun _ hx ↦ two_pow_dvd_ge ((t.twoVal_eq _ _ hx).trans (by simp)).ge⟩
  rw [show (stepTwoEquiv n l hl t).partsTuple (Fin.last (twoValExp l)) =
      (stepTwoTopDvd (t.weights (Fin.last (twoValExp l))) l hl (stepOne_top_dvd t (by simp))
        ⟨t.partsTuple (Fin.last (twoValExp l)), fun x hx ↦ (t.twoVal_eq _ x hx).trans (by simp),
          fun x ↦ by simpa using t.count_lt (Fin.last (twoValExp l)) x⟩).1 from by
      dsimp [stepTwoEquiv]; simp only [lt_self_iff_false, ↓reduceDIte]]
  change ((scaleDivDvd hm (stepOne_top_dvd t (by simp))).symm
    (glaisherOddCoprimeEquiv _ _ (oddPartTwo_pos hl) (not_two_dvd_oddPartTwo hl)
      ⟨scaleDivDvd hm (stepOne_top_dvd t (by simp)) p', (scale_top_odd_iff hl _ p').mp
        ⟨fun x hx ↦ (t.twoVal_eq _ x hx).trans (by simp),
         fun x ↦ by simpa using t.count_lt (Fin.last (twoValExp l)) x⟩⟩).1).1.parts.count
    (2 ^ twoValExp l * (i * 2 ^ u)) = _
  rw [count_scaleDivDvd_symm_mul hm _ _ (i * 2 ^ u),
    count_glaisherOddCoprimeEquiv (oddPartTwo_pos hl) ho2 (not_two_dvd_oddPartTwo hl) _ h2i hoi u,
    glaisherBasisSum_def]
  congr 2; exact Finset.sum_congr rfl fun h _ ↦ by rw [Subtype.coe_mk, count_scaleDivDvd]

private theorem sum_filter_min_twoValExp (l : ℕ) (s : Multiset ℕ) :
    (∑ j : Fin (twoValExp l + 1),
      s.filter fun x ↦ min (twoValExp l) (twoValExp x) = j.1) = s := by
  ext x; rw [count_sum_ms, Finset.sum_eq_single
    ⟨min (twoValExp l) (twoValExp x), Nat.lt_succ_of_le (min_le_left _ _)⟩]
  exacts [by simp, fun k _ hkj ↦ by
    rw [Multiset.count_filter, ite_eq_right_iff.mpr fun heq ↦ absurd (Fin.ext heq.symm) hkj],
    fun h ↦ absurd (Finset.mem_univ _) h]

/-- **Step 3 bijection**: merging a `StepTwoTuple n l` into an `(l, 2)`-regular partition of `n`,
inversely splitting by `min (twoValExp l) (twoValExp x)`. -/
def stepThreeEquiv (n l : ℕ) :
    StepTwoTuple n l ≃ {q : Partition n // q ∈ regularPartitions n l 2} where
  toFun t :=
    ⟨{ parts := ∑ j : Fin (twoValExp l + 1), (t.partsTuple j).parts
       parts_pos ha := by
         obtain ⟨j, _, hj⟩ := (mem_sum_ms _ _ _).mp ha; exact (t.partsTuple j).parts_pos hj
       parts_sum := by
         rw [sum_sum_ms]; simp_rw [(t.partsTuple _).parts_sum]; exact t.sum_weights },
     by
      rw [mem_regularPartitions, isRegularPartition_iff]; intro x hx
      obtain ⟨j, _, hjx⟩ := (mem_sum_ms Finset.univ (fun k ↦ (t.partsTuple k).parts) x).mp hx
      refine ⟨((mem_regularPartitions.mp (t.regular j)) x hjx).1, ?_⟩
      change (∑ k : Fin (twoValExp l + 1), (t.partsTuple k).parts).count x < 2
      rw [count_sum_ms, Finset.sum_eq_single j]
      exacts [((mem_regularPartitions.mp (t.regular j)) x hjx).2,
        fun k _ hkj ↦ Multiset.count_eq_zero.mpr fun hkx ↦
          hkj (Fin.ext ((t.twoVal_spec k x hkx).symm.trans (t.twoVal_spec j x hjx))),
        fun h ↦ absurd (Finset.mem_univ j) h]⟩
  invFun q :=
    { weights j := (q.1.parts.filter fun x ↦ min (twoValExp l) (twoValExp x) = j.1).sum
      sum_weights := by rw [← sum_sum_ms, sum_filter_min_twoValExp, q.1.parts_sum]
      partsTuple j :=
        { parts := q.1.parts.filter fun x ↦ min (twoValExp l) (twoValExp x) = j.1
          parts_pos hx := q.1.parts_pos (Multiset.mem_of_mem_filter hx), parts_sum := rfl }
      twoVal_spec j x hx := (Multiset.mem_filter.mp hx).2
      regular j := by
        rw [mem_regularPartitions, isRegularPartition_iff]; intro x hx
        have hxq := Multiset.mem_of_mem_filter hx
        exact ⟨((mem_regularPartitions.mp q.2) x hxq).1, (Multiset.count_le_of_le x
          (Multiset.filter_le _ _)).trans_lt ((mem_regularPartitions.mp q.2) x hxq).2⟩ }
  left_inv t := StepTwoTuple.ext_parts fun j ↦ by
    dsimp only; ext x; rw [Multiset.count_filter, count_sum_ms]; split_ifs with hmin
    · rw [Finset.sum_eq_single j]
      exacts [fun k _ hkj ↦ Multiset.count_eq_zero.mpr fun hkx ↦
          hkj (Fin.ext ((t.twoVal_spec k x hkx).symm.trans hmin)),
        fun h ↦ absurd (Finset.mem_univ j) h]
    · exact (Multiset.count_eq_zero.mpr fun hxj ↦ hmin (t.twoVal_spec j x hxj)).symm
  right_inv q := Subtype.ext (Partition.ext (sum_filter_min_twoValExp l q.1.parts))

/-- Frequency of `x` in `stepThreeEquiv n l t` equals its frequency in layer
`min (twoValExp l) (twoValExp x)`. -/
theorem count_stepThreeEquiv (n l : ℕ) (t : StepTwoTuple n l) (x : ℕ) :
    (stepThreeEquiv n l t).1.parts.count x =
      (t.partsTuple ⟨min (twoValExp l) (twoValExp x),
        Nat.lt_succ_of_le (min_le_left _ _)⟩).parts.count x := by
  dsimp [stepThreeEquiv]; rw [count_sum_ms, Finset.sum_eq_single
    ⟨min (twoValExp l) (twoValExp x), Nat.lt_succ_of_le (min_le_left _ _)⟩]
  exacts [fun k _ hkj ↦ Multiset.count_eq_zero.mpr fun hkx ↦
    hkj (Fin.ext (t.twoVal_spec k x hkx).symm), fun h ↦ absurd (Finset.mem_univ _) h]

/-- **Full `k = 2` Little Glaisher bijection**: explicit weight-preserving bijection between
`(2, l)`-regular partitions and `(l, 2)`-regular partitions of `n` (`0 < l`). -/
noncomputable def caseKTwoBijection (n l : ℕ) (hl : 0 < l) :
    {p : Partition n // p ∈ regularPartitions n 2 l} ≃
      {q : Partition n // q ∈ regularPartitions n l 2} :=
  ((stepOneEquiv n l hl).trans (stepTwoEquiv n l hl)).trans (stepThreeEquiv n l)

/-- Bijective equinumerosity for `k = 2`: `#(regularPartitions n 2 l)` equals
`#(regularPartitions n l 2)` for every `0 < l`. -/
theorem card_regularPartitions_two_eq (n l : ℕ) (hl : 0 < l) :
    (regularPartitions n 2 l).card = (regularPartitions n l 2).card := by
  rw [← Fintype.card_coe (regularPartitions n 2 l), ← Fintype.card_coe (regularPartitions n l 2)]
  exact Fintype.card_congr (caseKTwoBijection n l hl)

/-- Closed-form frequency in `caseKTwoBijection n l hl p` for `a > 0` with
`twoValExp a < twoValExp l`. -/
theorem count_caseKTwoBijection_of_lt {n l : ℕ} (hl : 0 < l)
    (p : {p : Partition n // p ∈ regularPartitions n 2 l}) {a : ℕ} (ha : 0 < a)
    (hlt : twoValExp a < twoValExp l) :
    (caseKTwoBijection n l hl p).1.parts.count a =
      (p.1.parts.count (oddPartTwo a) / 2 ^ twoValExp a) % 2 := by
  dsimp [caseKTwoBijection]; rw [count_stepThreeEquiv]
  set j : Fin (twoValExp l + 1) :=
    ⟨min (twoValExp l) (twoValExp a), Nat.lt_succ_of_le (min_le_left _ _)⟩
  have hj_eq : j.1 = twoValExp a := min_eq_right hlt.le
  rw [stepTwoEquiv_partsTuple_of_lt hl _ (hj_eq.symm ▸ hlt), count_stepOneEquiv hl p j ha,
    ite_eq_left_iff.mpr fun h ↦ absurd hj_eq.symm h,
    betaDigit_of_lt l _ (hj_eq.symm ▸ hlt), hj_eq]

/-- Closed-form frequency in `caseKTwoBijection n l hl p` for `2 ^ p * (i * 2 ^ u)` with
`¬ 2 ∣ i`, `¬ oddPartTwo l ∣ i`, and `2 ≤ oddPartTwo l`. -/
theorem count_caseKTwoBijection_of_le {n l : ℕ} (hl : 0 < l) (ho2 : 2 ≤ oddPartTwo l)
    (p : {p : Partition n // p ∈ regularPartitions n 2 l}) {i : ℕ} (h2i : ¬ 2 ∣ i)
    (hoi : ¬ oddPartTwo l ∣ i) (u : ℕ) :
    (caseKTwoBijection n l hl p).1.parts.count (2 ^ twoValExp l * (i * 2 ^ u)) =
      ((∑ h ∈ Finset.range (n + 1),
          (p.1.parts.count (i * oddPartTwo l ^ h) / 2 ^ twoValExp l) * oddPartTwo l ^ h) /
        2 ^ u) % 2 := by
  dsimp only [caseKTwoBijection, Equiv.trans_apply]; rw [count_stepThreeEquiv]
  have hval : twoValExp (2 ^ twoValExp l * (i * 2 ^ u)) = twoValExp l + u := by
    rw [show 2 ^ twoValExp l * (i * 2 ^ u) = i * 2 ^ (twoValExp l + u) by rw [pow_add]; ring,
      twoValExp_mul_two_pow_of_not_dvd h2i]
  rw [show (⟨min (twoValExp l) (twoValExp (2 ^ twoValExp l * (i * 2 ^ u))),
      Nat.lt_succ_of_le (min_le_left _ _)⟩ : Fin (twoValExp l + 1)) = Fin.last (twoValExp l) from
      Fin.ext (by simp only [Fin.val_last, hval, min_eq_left (Nat.le_add_right _ _)]),
    count_stepTwoEquiv_last hl ho2 (stepOneEquiv n l hl p) h2i hoi u]; congr 2
  set s1 := stepOneEquiv n l hl p; set w := s1.weights (Fin.last (twoValExp l)) / 2 ^ twoValExp l
  have hterm : ∀ h : ℕ, (s1.partsTuple (Fin.last (twoValExp l))).parts.count
      (2 ^ twoValExp l * (i * oddPartTwo l ^ h)) =
      p.1.parts.count (i * oddPartTwo l ^ h) / 2 ^ twoValExp l := fun h ↦ by
    have h2io : ¬ 2 ∣ (i * oddPartTwo l ^ h) := fun h2 ↦ (Nat.prime_two.dvd_mul.mp h2).elim h2i
      fun h2p ↦ not_two_dvd_oddPartTwo hl (Nat.prime_two.dvd_of_dvd_pow h2p)
    simpa [mul_comm (2 ^ twoValExp l), Fin.val_last] using
      count_stepOneEquiv_mul_pow hl p (Fin.last (twoValExp l)) h2io
  simp_rw [hterm]; refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ
    ((Nat.div_le_self _ _).trans (stepOne_weight_le s1 _)))) fun h _ hnot ↦ ?_
  have hge : w + 1 ≤ h := by simpa [Finset.mem_range] using hnot
  have hlt_io : w < i * oddPartTwo l ^ h := (Nat.lt_succ_self w).trans_le (hge.trans
    (Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left ho2 h).trans
      (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero fun h0 ↦ h2i (h0 ▸ dvd_zero 2))))))
  have hgt : s1.weights (Fin.last (twoValExp l)) < 2 ^ twoValExp l * (i * oddPartTwo l ^ h) := by
    rw [← Nat.mul_div_cancel' (stepOne_top_dvd s1 (j := Fin.last _) (by simp))]
    exact Nat.mul_lt_mul_of_pos_left hlt_io (Nat.pow_pos (by decide))
  rw [← hterm h, count_zero_gt _ hgt, zero_mul]

/-- Membership of `ofNatList n L hp hs` in `regularPartitions n k l` from list-level checks. -/
theorem mem_regularPartitions_ofNatList {n k l : ℕ} (L : List ℕ) (hp : ∀ a ∈ L, 0 < a)
    (hs : L.sum = n) (hreg : ∀ a ∈ L, ¬ k ∣ a ∧ L.count a < l) :
    ofNatList n L hp hs ∈ regularPartitions n k l := by
  rw [mem_regularPartitions, isRegularPartition_iff, ofNatList_parts]
  intro i hi; simpa [Multiset.coe_count] using hreg i (Multiset.mem_coe.mp hi)

private def splitTwoAux : ℕ → ℕ → ℕ × ℕ
  | 0, a => (a, 0)
  | fuel + 1, a => if a = 0 then (0, 0) else if a % 2 = 0 then
    let r := splitTwoAux fuel (a / 2); (r.1, r.2 + 1) else (a, 0)

private theorem splitTwoAux_eq (fuel a : ℕ) (h : a ≤ fuel) :
    splitTwoAux fuel a = factorBasePow 2 a := by
  induction fuel generalizing a with
  | zero => obtain rfl : a = 0 := Nat.eq_zero_of_le_zero h; simp [splitTwoAux]
  | succ fuel ih =>
    by_cases ha : a = 0; · subst ha; simp [splitTwoAux]
    · by_cases h2 : 2 ∣ a
      · simp only [splitTwoAux, ha, ↓reduceIte, Nat.mod_eq_zero_of_dvd h2]
        rw [factorBasePow_of_dvd (by decide) (Nat.pos_of_ne_zero ha) h2, ih (a / 2) (by omega)]
      · simp only [splitTwoAux, ha, ↓reduceIte, show a % 2 ≠ 0 from fun m ↦
          h2 (Nat.dvd_of_mod_eq_zero m), factorBasePow_of_not_dvd h2]

private theorem list_sum_range_map (N : ℕ) (f : ℕ → ℕ) :
    ((List.range N).map f).sum = ∑ h ∈ Finset.range N, f h := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

private def checkRowSixBool (n : ℕ) (L L1 L2 M2 M : List ℕ) : Bool :=
  decide ((∀ a ∈ L1, 0 < a ∧ a ≤ n) ∧ (∀ a ∈ L2, 0 < a ∧ a ≤ n) ∧
    (∀ a ∈ M2, 0 < a ∧ a ≤ n) ∧ (∀ a ∈ M, 0 < a ∧ a ≤ n)) &&
  (List.range n).all fun k ↦
    let a := k + 1; let sp := splitTwoAux n a
    let cL1 := if sp.2 = 0 then L.count sp.1 % 2 else 0
    let cL2 := if sp.2 = 1 then L.count sp.1 / 2 else 0
    let cM2 := if 1 ≤ sp.2 ∧ ¬ 6 ∣ a then
      (((List.range (n + 1)).map fun h ↦ (L.count (sp.1 * 3 ^ h) / 2) * 3 ^ h).sum /
        2 ^ (sp.2 - 1)) % 2 else 0
    decide (cL1 = L1.count a ∧ cL2 = L2.count a ∧ M.count a = cL1 + cM2 ∧
      M.count a = L1.count a + M2.count a)

/-- Predicate asserting that for `l = 6`, the `(2, 6)`-regular partition `L` of `n` maps through
Step 1 to `(L1, L2)`, through Step 2 to `(L1, M2)`, and through Step 3 to `M`. -/
@[expose] def CaseKTwoSixRow (n : ℕ) (L L1 L2 M2 M : List ℕ) (hpL : ∀ a ∈ L, 0 < a := by decide)
    (hsL : L.sum = n := by decide) (hregL : ∀ a ∈ L, ¬ 2 ∣ a ∧ L.count a < 6 := by decide)
    (hpM : ∀ a ∈ M, 0 < a := by decide) (hsM : M.sum = n := by decide) : Prop :=
  let p : {p : Partition n // p ∈ regularPartitions n 2 6} :=
    ⟨ofNatList n L hpL hsL, mem_regularPartitions_ofNatList L hpL hsL hregL⟩
  let s1 := stepOneEquiv n 6 (by decide) p; let s2 := stepTwoEquiv n 6 (by decide) s1
  (s1.partsTuple ⟨0, Nat.succ_pos _⟩).parts = (L1 : Multiset ℕ) ∧
    (s1.partsTuple (Fin.last (twoValExp 6))).parts = (L2 : Multiset ℕ) ∧
    (s2.partsTuple ⟨0, Nat.succ_pos _⟩).parts = (L1 : Multiset ℕ) ∧
    (s2.partsTuple (Fin.last (twoValExp 6))).parts = (M2 : Multiset ℕ) ∧
    (caseKTwoBijection n 6 (by decide) p).1 = ofNatList n M hpM hsM

private theorem parts_eq_list_Icc {m n : ℕ} (p : Partition m) (hm : m ≤ n) (L : List ℕ)
    (hb : ∀ a ∈ L, 0 < a ∧ a ≤ n)
    (hcnt : ∀ a ∈ Finset.Icc 1 n, p.parts.count a = L.count a) : p.parts = (L : Multiset ℕ) := by
  refine Multiset.ext.mpr fun a ↦ ?_; by_cases ha : a ∈ Finset.Icc 1 n
  · rw [hcnt a ha, Multiset.coe_count]
  · rw [Finset.mem_Icc] at ha; rcases Nat.eq_zero_or_pos a with rfl | ha0
    · rw [Partition.count_parts_zero, Multiset.coe_count]
      exact (List.count_eq_zero.mpr fun hm' ↦ Nat.lt_irrefl 0 (hb 0 hm').1).symm
    · rw [count_zero_gt p (hm.trans_lt (by omega)), Multiset.coe_count]
      exact (List.count_eq_zero.mpr fun hm' ↦ Nat.not_le_of_gt (by omega) (hb a hm').2).symm

private theorem prove_caseKTwoSixRow {n : ℕ} (L L1 L2 M2 M : List ℕ)
    (hpL : ∀ a ∈ L, 0 < a := by decide) (hsL : L.sum = n := by decide)
    (hregL : ∀ a ∈ L, ¬ 2 ∣ a ∧ L.count a < 6 := by decide)
    (hpM : ∀ a ∈ M, 0 < a := by decide) (hsM : M.sum = n := by decide)
    (hchk : checkRowSixBool n L L1 L2 M2 M = true := by decide) :
    CaseKTwoSixRow n L L1 L2 M2 M hpL hsL hregL hpM hsM := by
  have hv6 : twoValExp 6 = 1 := example_l_five_six_eight.2.1.1
  have ho6 : oddPartTwo 6 = 3 := example_l_five_six_eight.2.1.2
  obtain ⟨hbds, hall_raw⟩ := Bool.and_eq_true_iff.mp hchk
  obtain ⟨hbL1, hbL2, hbM2, hbM⟩ := of_decide_eq_true hbds; dsimp only [CaseKTwoSixRow]
  set p : {p : Partition n // p ∈ regularPartitions n 2 6} :=
    ⟨ofNatList n L hpL hsL, mem_regularPartitions_ofNatList L hpL hsL hregL⟩
  set s1 := stepOneEquiv n 6 (by decide) p; set s2 := stepTwoEquiv n 6 (by decide) s1
  set μ := caseKTwoBijection n 6 (by decide) p
  set j0 : Fin (twoValExp 6 + 1) := ⟨0, Nat.succ_pos _⟩
  set j1 : Fin (twoValExp 6 + 1) := Fin.last (twoValExp 6)
  have hcnt_p : ∀ x, p.1.parts.count x = L.count x := fun x ↦ Multiset.coe_count x L
  have hall : ∀ a ∈ Finset.Icc 1 n,
      (if twoValExp a = 0 then L.count (oddPartTwo a) % 2 else 0) = L1.count a ∧
      (if twoValExp a = 1 then L.count (oddPartTwo a) / 2 else 0) = L2.count a ∧
      M.count a = (if twoValExp a = 0 then L.count (oddPartTwo a) % 2 else 0) +
        (if 1 ≤ twoValExp a ∧ ¬ 6 ∣ a then ((∑ h ∈ Finset.range (n + 1),
          (L.count (oddPartTwo a * 3 ^ h) / 2) * 3 ^ h) / 2 ^ (twoValExp a - 1)) % 2 else 0) ∧
      M.count a = L1.count a + M2.count a := fun a ha ↦ by
    obtain ⟨ha1, han⟩ := Finset.mem_Icc.mp ha
    have hs := List.all_eq_true.mp hall_raw (a - 1) (List.mem_range.mpr (by omega))
    simp only [Nat.sub_add_cancel ha1, splitTwoAux_eq n a han, decide_eq_true_eq] at hs
    rwa [list_sum_range_map] at hs
  have h1 : (s1.partsTuple j0).parts = (L1 : Multiset ℕ) :=
    parts_eq_list_Icc _ (stepOne_weight_le s1 _) L1 hbL1 fun a ha ↦ by
      rw [count_stepOneEquiv (by decide) p j0 (Finset.mem_Icc.mp ha).1, ← (hall a ha).1]
      simp [j0, hcnt_p, betaDigit_def, hv6]
  have h2 : (s1.partsTuple j1).parts = (L2 : Multiset ℕ) :=
    parts_eq_list_Icc _ (stepOne_weight_le s1 _) L2 hbL2 fun a ha ↦ by
      rw [count_stepOneEquiv (by decide) p j1 (Finset.mem_Icc.mp ha).1, ← (hall a ha).2.1]
      simp [j1, hcnt_p, betaDigit_last, hv6]
  have h3 : (s2.partsTuple j0).parts = (L1 : Multiset ℕ) := by
    rw [stepTwoEquiv_partsTuple_of_lt (by decide) s1 (by simp [j0, hv6]), h1]
  have h5 : μ.1.parts = (M : Multiset ℕ) :=
    parts_eq_list_Icc μ.1 (le_refl n) M hbM fun a ha ↦ by
      rw [(hall a ha).2.2.1]; obtain ⟨ha1, _⟩ := Finset.mem_Icc.mp ha
      by_cases hv : twoValExp a = 0
      · rw [count_caseKTwoBijection_of_lt (by decide) p ha1 (by simp [hv, hv6]), hv]
        simp [hcnt_p]
      · have hge := Nat.pos_of_ne_zero hv
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv, zero_add]; by_cases h6 : 6 ∣ a
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h6 h.2,
            ((mem_regularPartitions_iff_count (by decide)).mp μ.2).1 a h6]
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hge, h6⟩ h]
          have h3i : ¬ oddPartTwo 6 ∣ oddPartTwo a := fun h3d ↦ h6 (oddPartTwo_mul_two_pow a ▸
            mul_dvd_mul (ho6 ▸ h3d) (dvd_pow_self 2 (by omega)))
          have hcnt := count_caseKTwoBijection_of_le (n := n) (l := 6) (by decide)
            (by rw [ho6]; decide) p (not_two_dvd_oddPartTwo ha1) h3i (twoValExp a - 1)
          rw [show 2 ^ twoValExp 6 * (oddPartTwo a * 2 ^ (twoValExp a - 1)) = a by
            rw [hv6, pow_one, mul_left_comm, ← pow_succ', Nat.sub_add_cancel hge,
              oddPartTwo_mul_two_pow]] at hcnt
          rw [hcnt]; simp only [hv6, ho6, pow_one, hcnt_p]
  have h4 : (s2.partsTuple j1).parts = (M2 : Multiset ℕ) :=
    parts_eq_list_Icc _ (by rw [stepTwoEquiv_weights]; exact stepOne_weight_le s1 _)
      M2 hbM2 fun a ha ↦ Nat.add_left_cancel (n := L1.count a) <| by
      have hμ_sum : μ.1.parts.count a =
          (s2.partsTuple j0).parts.count a + (s2.partsTuple j1).parts.count a := by
        dsimp [μ, caseKTwoBijection, stepThreeEquiv]; rw [count_sum_ms]
        have hfin : (Finset.univ : Finset (Fin (twoValExp 6 + 1))) = {j0, j1} := by
          ext ⟨k, hk⟩; simp only [j0, j1, Finset.mem_univ, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff, Fin.val_last, true_iff]; rw [hv6] at hk ⊢; omega
        rw [hfin, Finset.sum_pair fun heq ↦ by
          have h := congrArg Fin.val heq; simp [j0, j1, hv6] at h]
      rw [← (hall a ha).2.2.2, ← Multiset.coe_count a M, ← h5, hμ_sum, h3, Multiset.coe_count]
  exact ⟨h1, h2, h3, h4, Partition.ext (by rwa [ofNatList_parts])⟩

/-- For `l = 6` and `λ = 1^2 3^5 5^3` (`n = 32`), Step 1 gives `(3^1 5^1, 2^1 6^2 10^1)`,
Step 2 gives `(3^1 5^1, 2^1 4^1 8^1 10^1)`, and Step 3 gives `μ = 2^1 3^1 4^1 5^1 8^1 10^1`. -/
theorem example_caseKTwo_32_6 :
    CaseKTwoSixRow 32 [1, 1, 3, 3, 3, 3, 3, 5, 5, 5] [3, 5] [2, 6, 6, 10] [2, 4, 8, 10]
      [2, 3, 4, 5, 8, 10] := prove_caseKTwoSixRow _ _ _ _ _

/-- Step 1 image of `λ = 1^2 3^5 5^3` for `(n, l) = (32, 6)`. -/
theorem example_stepOne_32_6 :
    let p : {p : Partition 32 // p ∈ regularPartitions 32 2 6} :=
      ⟨ofNatList 32 [1, 1, 3, 3, 3, 3, 3, 5, 5, 5] (by decide) (by decide),
        mem_regularPartitions_ofNatList _ (by decide) (by decide) (by decide)⟩
    let s1 := stepOneEquiv 32 6 (by decide) p
    (s1.partsTuple ⟨0, Nat.succ_pos _⟩).parts = ([3, 5] : List ℕ) ∧
      (s1.partsTuple (Fin.last (twoValExp 6))).parts = ([2, 6, 6, 10] : List ℕ) :=
  ⟨example_caseKTwo_32_6.1, example_caseKTwo_32_6.2.1⟩

/-- Step 2 image of `λ = 1^2 3^5 5^3` for `(n, l) = (32, 6)`. -/
theorem example_stepTwo_32_6 :
    let p : {p : Partition 32 // p ∈ regularPartitions 32 2 6} :=
      ⟨ofNatList 32 [1, 1, 3, 3, 3, 3, 3, 5, 5, 5] (by decide) (by decide),
        mem_regularPartitions_ofNatList _ (by decide) (by decide) (by decide)⟩
    let s2 := stepTwoEquiv 32 6 (by decide) (stepOneEquiv 32 6 (by decide) p)
    (s2.partsTuple ⟨0, Nat.succ_pos _⟩).parts = ([3, 5] : List ℕ) ∧
      (s2.partsTuple (Fin.last (twoValExp 6))).parts = ([2, 4, 8, 10] : List ℕ) :=
  ⟨example_caseKTwo_32_6.2.2.1, example_caseKTwo_32_6.2.2.2.1⟩

/-- Complete 8-row table at `(n, l) = (10, 6)`, verifying `λ_{1,1}`, `λ_{1,2}`, `μ_{1,1}`,
`μ_{1,2}`, and `μ` for all eight `(2, 6)`-regular partitions of `10`. -/
theorem example_table_ten_six :
    CaseKTwoSixRow 10 [1, 9] [1, 9] [] [] [1, 9] ∧
      CaseKTwoSixRow 10 [3, 7] [3, 7] [] [] [3, 7] ∧
      CaseKTwoSixRow 10 [1, 1, 1, 7] [1, 7] [2] [2] [1, 2, 7] ∧
      CaseKTwoSixRow 10 [5, 5] [] [10] [10] [10] ∧
      CaseKTwoSixRow 10 [1, 1, 3, 5] [3, 5] [2] [2] [2, 3, 5] ∧
      CaseKTwoSixRow 10 [1, 1, 1, 1, 1, 5] [1, 5] [2, 2] [4] [1, 4, 5] ∧
      CaseKTwoSixRow 10 [1, 3, 3, 3] [1, 3] [6] [2, 4] [1, 2, 3, 4] ∧
      CaseKTwoSixRow 10 [1, 1, 1, 1, 3, 3] [] [2, 2, 6] [2, 8] [2, 8] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact prove_caseKTwoSixRow _ _ _ _ _

/-- When `oddPartTwo l = 1` (i.e. `l = 2 ^ p`), for every `(2, l)`-regular partition `λ` of `n`,
both top components `λ_{1, p+1}` and `μ_{1, p+1}` have weight `0` and empty parts `0`. -/
theorem remark_oddPartTwo_eq_one {n l : ℕ} (hl : 0 < l) (ho : oddPartTwo l = 1)
    (p : {p : Partition n // p ∈ regularPartitions n 2 l}) :
    let s1 := stepOneEquiv n l hl p; let s2 := stepTwoEquiv n l hl s1
    s1.weights (Fin.last (twoValExp l)) = 0 ∧ (s1.partsTuple (Fin.last (twoValExp l))).parts = 0 ∧
      s2.weights (Fin.last (twoValExp l)) = 0 ∧
      (s2.partsTuple (Fin.last (twoValExp l))).parts = 0 := by
  intro s1 s2
  have hp1 : (s1.partsTuple (Fin.last (twoValExp l))).parts = 0 :=
    Multiset.eq_zero_iff_forall_notMem.mpr fun x hx ↦ by
      have hlt := s1.count_lt (Fin.last (twoValExp l)) x
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceIte, ho] at hlt
      have := Multiset.count_pos.mpr hx; omega
  have hw1 : s1.weights (Fin.last (twoValExp l)) = 0 := by
    rw [← (s1.partsTuple (Fin.last (twoValExp l))).parts_sum, hp1, Multiset.sum_zero]
  have hw2 : s2.weights (Fin.last (twoValExp l)) = 0 := by rw [stepTwoEquiv_weights]; exact hw1
  refine ⟨hw1, hp1, hw2, Multiset.eq_zero_iff_forall_notMem.mpr fun x hx ↦ ?_⟩
  have := le_of_mem_parts hx; have := (s2.partsTuple (Fin.last (twoValExp l))).parts_pos hx; omega

end Papers.arxiv_2207_12366
