module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Tan, "An attack on Zarankiewicz's
   problem through SAT solving", arXiv:2203.02283, https://arxiv.org/abs/2203.02283. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2203_02283.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial Arguments, Čulik's Corollary, Roman's Bound, and Packing Bounds

This module formalizes Section 2 of Jeremy Tan, *An attack on Zarankiewicz's problem through SAT
solving* (`arXiv:2203.02283`), covering Arguments A, B, D, and I, Čulik's Corollary 2.1, Roman's
Theorem 2.2 (`thm:packlimit`: upper bound, equality regime, and imperfect-covering shift),
Theorem 2.3 (`thm:tbound`: incidence-counting upper bound on `T_{a,b}(m)`), and counterexample
witnesses `T_{2,5}(4) = 8` and `T_{2,3}(5) = 6` to the quoted formula for `T_{2,b}(m)`. All
results use standard Lean axioms.
-/

public section

open Finset Matrix

namespace Papers.arxiv_2203_02283

/-! ### 1. Argument A -/

/-- Argument A (column form): for any `(a, b)`-admissible `m × n` binary matrix `A`, the sum of
`C(colSum A j, a)` over all columns is at most `(b - 1) * C(m, a)`. -/
theorem argumentA_col {a b m n : ℕ} {A : Matrix (Fin m) (Fin n) Bool} (hA : IsAdmissible a b A) :
    ∑ j : Fin n, (colSum A j).choose a ≤ (b - 1) * m.choose a := by
  let colOnes : Fin n → Finset (Fin m) := fun j ↦ Finset.univ.filter fun i ↦ A i j = true
  have hcard : ∀ j : Fin n, (colSum A j).choose a = ((colOnes j).powersetCard a).card := fun j ↦ by
    rw [Finset.card_powersetCard, colSum_def]
  simp_rw [hcard]
  have hswap : ∑ j : Fin n, ((colOnes j).powersetCard a).card =
      ∑ R ∈ (Finset.univ : Finset (Fin m)).powersetCard a,
        (Finset.univ.filter fun j : Fin n ↦ R ⊆ colOnes j).card := by
    trans ∑ j : Fin n, ∑ R ∈ (Finset.univ : Finset (Fin m)).powersetCard a,
        if R ⊆ colOnes j then 1 else 0
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.card_filter]; congr 1; ext R
      simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_univ, true_and]; tauto
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.card_filter]
  rw [hswap]
  calc
    _ ≤ ∑ _R ∈ (Finset.univ : Finset (Fin m)).powersetCard a, (b - 1) := by
      refine Finset.sum_le_sum fun R hR ↦ ?_
      have hlt : (Finset.univ.filter fun j : Fin n ↦ R ⊆ colOnes j).card < b := by
        by_contra hge; push Not at hge
        rcases Finset.exists_subset_card_eq hge with ⟨C, hCsub, hCcard⟩
        rw [isAdmissible_def] at hA; apply hA; rw [hasAllOneMinor_iff]
        exact ⟨R, C, (Finset.mem_powersetCard.mp hR).2, hCcard, fun i hi j hj ↦
          (Finset.mem_filter.mp ((Finset.mem_filter.mp (hCsub hj)).2 hi)).2⟩
      omega
    _ = (b - 1) * m.choose a := by
      rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, smul_eq_mul, mul_comm]

/-- Argument A (transposed row form): for any `(a, b)`-admissible `m × n` binary matrix `A`, the
sum of `C(rowSum A i, b)` over all rows is at most `(a - 1) * C(n, b)`. -/
theorem argumentA_row {a b m n : ℕ} {A : Matrix (Fin m) (Fin n) Bool} (hA : IsAdmissible a b A) :
    ∑ i : Fin m, (rowSum A i).choose b ≤ (a - 1) * n.choose b := by
  simpa only [colSum_transpose] using argumentA_col ((isAdmissible_transpose_iff A a b).mpr hA)

/-! ### 2. Argument B and Balanced Maximality -/

/-- Counterexample showing that the literal strict inequality of Argument B fails when `k > m`,
witnessed by `m = 2, n = 0, k = 3`. -/
theorem argumentB_literal_counterexample :
    ∃ m n k : ℕ, m - n > 1 ∧ k ≥ 2 ∧
      ¬ ((m - 1).choose k + (n + 1).choose k < m.choose k + n.choose k) :=
  ⟨2, 0, 3, by decide⟩

/-- Non-strict Argument B inequality: moving two nonnegative integers at distance at least `2` one
step closer never increases the sum of their `k`-binomial coefficients. -/
theorem argumentB_le {m n k : ℕ} (h : m - n > 1) :
    (m - 1).choose k + (n + 1).choose k ≤ m.choose k + n.choose k := by
  cases k with
  | zero => simp
  | succ k' =>
    have hm : m = (m - 1) + 1 := by omega
    conv_rhs => rw [hm]
    rw [Nat.choose_succ_succ (m - 1) k', Nat.choose_succ_succ n k']
    simp only [Nat.succ_eq_add_one]
    have hle : n.choose k' ≤ (m - 1).choose k' := Nat.choose_le_choose k' (by omega)
    omega

/-- Sharp strict Argument B inequality: under `k ≤ m` (in addition to `m - n > 1` and `2 ≤ k`),
moving `m` and `n` one step closer strictly decreases the binomial sum. -/
theorem argumentB_strict {m n k : ℕ} (h : m - n > 1) (hk : 2 ≤ k) (hkm : k ≤ m) :
    (m - 1).choose k + (n + 1).choose k < m.choose k + n.choose k := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hm : m = (m - 1) + 1 := by omega
  conv_rhs => rw [hm]
  rw [Nat.choose_succ_succ (m - 1) k', Nat.choose_succ_succ n k']
  simp only [Nat.succ_eq_add_one]
  have hlt : n.choose k' < (m - 1).choose k' := by
    by_cases hnk : n < k'
    · rw [Nat.choose_eq_zero_of_lt hnk]; exact Nat.choose_pos (by omega)
    · push Not at hnk
      have hsucc_le : (n + 1).choose k' ≤ (m - 1).choose k' := Nat.choose_le_choose k' (by omega)
      obtain ⟨k'', rfl⟩ : ∃ k'', k' = k'' + 1 := ⟨k' - 1, by omega⟩
      rw [Nat.choose_succ_succ n k''] at hsucc_le
      simp only [Nat.succ_eq_add_one] at hsucc_le
      have hpos : 0 < n.choose k'' := Nat.choose_pos (by omega)
      omega
  omega

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x ↦ ¬ p x).card = s.card := by
  simpa [Finset.sum_const, smul_eq_mul] using
    Finset.sum_filter_add_sum_filter_not s p (fun _ ↦ (1 : ℕ))

private lemma balanced_choose_sum_formula {n a : ℕ} (hn : 0 < n) {c : Fin n → ℕ}
    (hbal : ∀ i j, c i ≤ c j + 1) :
    ∑ i : Fin n, (c i).choose a =
      ((∑ i, c i) % n) * ((∑ i, c i) / n + 1).choose a +
        (n - (∑ i, c i) % n) * ((∑ i, c i) / n).choose a := by
  set S := ∑ i : Fin n, c i; set q := S / n; set r := S % n
  have hS : n * q + r = S := Nat.div_add_mod S n
  have hr : r < n := Nat.mod_lt S hn
  have hrange : ∀ i : Fin n, c i = q ∨ c i = q + 1 := fun i ↦ by
    by_contra hnot; push Not at hnot
    by_cases hlt : c i < q
    · have hsum_lt : ∑ j : Fin n, c j < ∑ _j : Fin n, q :=
        Finset.sum_lt_sum (fun j _ ↦ by have := hbal j i; omega) ⟨i, Finset.mem_univ i, hlt⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_lt
      omega
    · have hsum_ge : ∑ _j : Fin n, (q + 1) ≤ ∑ j : Fin n, c j :=
        Finset.sum_le_sum fun j _ ↦ by have := hbal i j; omega
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_ge
      have : n * (q + 1) = n * q + n := by ring
      omega
  set K := Finset.univ.filter fun i : Fin n ↦ c i = q + 1
  set Kc := Finset.univ.filter fun i : Fin n ↦ ¬ c i = q + 1
  have hKadd : K.card + Kc.card = n := by
    simpa [K, Kc] using card_filter_add_not (Finset.univ : Finset (Fin n)) (fun i ↦ c i = q + 1)
  have hKeq : K.card = r := by
    have h1 : S = K.card * (q + 1) + Kc.card * q := by
      change ∑ i : Fin n, c i = _
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ c i = q + 1)]
      congr 1
      · rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2]; simp [K]
      · rw [Finset.sum_congr rfl fun i hi ↦ (hrange i).resolve_right (Finset.mem_filter.mp hi).2]
        simp [Kc]
    have h2 : K.card * q + Kc.card * q = n * q := by rw [← Nat.add_mul, hKadd]
    linarith
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ c i = q + 1)]
  congr 1
  · have hA : ∑ i ∈ K, (c i).choose a = ∑ _i ∈ K, (q + 1).choose a :=
      Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    simpa [K, hKeq] using hA
  · have hB : ∑ i ∈ Kc, (c i).choose a = ∑ _i ∈ Kc, q.choose a :=
      Finset.sum_congr rfl fun i hi ↦ by rw [(hrange i).resolve_right (Finset.mem_filter.mp hi).2]
    have hKceq : Kc.card = n - r := by omega
    simpa [Kc, hKceq] using hB

/-- A balanced distribution of a fixed total sum minimizes the sum of `a`-binomial coefficients. -/
theorem balanced_minimizes_choose_sum {n a : ℕ} {c₀ c : Fin n → ℕ}
    (hbal : ∀ i j, c₀ i ≤ c₀ j + 1) (hsum : ∑ i, c₀ i = ∑ i, c i) :
    ∑ i, (c₀ i).choose a ≤ ∑ i, (c i).choose a := by
  suffices h : ∀ E : ℕ, ∀ c : Fin n → ℕ, (∑ i, c i * c i) = E →
      ∑ i, c₀ i = ∑ i, c i → ∑ i, (c₀ i).choose a ≤ ∑ i, (c i).choose a from h _ c rfl hsum
  intro E
  induction E using Nat.strong_induction_on with
  | ind E ih =>
    intro c hE hsum_c
    by_cases hcbal : ∀ i j : Fin n, c i ≤ c j + 1
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · rw [balanced_choose_sum_formula hn hbal, balanced_choose_sum_formula hn hcbal, hsum_c]
    · push Not at hcbal
      rcases hcbal with ⟨i, j, hij⟩
      have hne : i ≠ j := fun heq ↦ by subst heq; omega
      let c' : Fin n → ℕ := Function.update (Function.update c i (c i - 1)) j (c j + 1)
      have hpair : ∀ (f : ℕ → ℕ),
          ∑ k : Fin n, f (c' k) + (f (c i) + f (c j)) =
            ∑ k : Fin n, f (c k) + (f (c i - 1) + f (c j + 1)) := fun f ↦ by
        have hiS : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩
        have hsplit : ∀ g : Fin n → ℕ,
            ∑ k : Fin n, g k = g j + g i + ∑ k ∈ (Finset.univ.erase j).erase i, g k := fun g ↦ by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
            ← Finset.add_sum_erase _ _ hiS, add_assoc]
        rw [hsplit (fun k ↦ f (c' k)), hsplit (fun k ↦ f (c k))]
        have hc'i : c' i = c i - 1 := by simp [c', hne]
        have hc'j : c' j = c j + 1 := by simp [c']
        have hrest : ∑ k ∈ (Finset.univ.erase j).erase i, f (c' k) =
            ∑ k ∈ (Finset.univ.erase j).erase i, f (c k) :=
          Finset.sum_congr rfl fun k hk ↦ by
            have hki := (Finset.mem_erase.mp hk).1
            have hkj := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [c', hki, hkj]
        rw [hc'i, hc'j, hrest]; ring
      have hsum' : ∑ k : Fin n, c' k = ∑ k : Fin n, c k := by
        have h1 := hpair id; dsimp only [id_eq] at h1; omega
      have hE' : ∑ k : Fin n, c' k * c' k < E := by
        have h1 := hpair (fun x ↦ x * x)
        have hsq : (c i - 1) * (c i - 1) + (c j + 1) * (c j + 1) < c i * c i + c j * c j := by
          obtain ⟨d, hd⟩ : ∃ d, c i = c j + d + 2 := ⟨c i - c j - 2, by omega⟩
          rw [hd]
          have hsub : c j + d + 2 - 1 = c j + d + 1 := by omega
          rw [hsub]; nlinarith
        omega
      have hchoose_le : ∑ k : Fin n, (c' k).choose a ≤ ∑ k : Fin n, (c k).choose a := by
        have h1 := hpair (fun x ↦ x.choose a)
        have hargB := argumentB_le (k := a) (by omega : c i - c j > 1)
        omega
      exact (ih _ hE' c' rfl (hsum_c.trans hsum'.symm)).trans hchoose_le

private lemma exists_le_sum_eq {n : ℕ} (c : Fin n → ℕ) {T : ℕ} (hT : T ≤ ∑ i, c i) :
    ∃ c' : Fin n → ℕ, (∀ i, c' i ≤ c i) ∧ ∑ i, c' i = T := by
  induction n generalizing T with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hT ⊢
    exact ⟨c, fun i ↦ i.elim0, by omega⟩
  | succ n ih =>
    rw [Fin.sum_univ_succ] at hT
    by_cases h0 : T ≤ c 0
    · exact ⟨Fin.cons T (fun _ ↦ 0), fun i ↦ Fin.cases (by simpa using h0) (fun _ ↦ by simp) i,
        by rw [Fin.sum_univ_succ]; simp⟩
    · rcases ih (fun k ↦ c k.succ) (by omega : T - c 0 ≤ ∑ k : Fin n, c k.succ) with
        ⟨d, hdle, hdsum⟩
      exact ⟨Fin.cons (c 0) d, fun i ↦ Fin.cases (by simp) (fun k ↦ by simpa using hdle k) i,
        by rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, hdsum]; omega⟩

/-- Maximality criterion from Argument B: an `(a, b)`-admissible matrix with balanced column sums
whose column-binomial sum attains the Argument A ceiling `(b - 1) * C(m, a)` is maximal. -/
theorem isMaximal_of_balanced_argumentA_eq {a b m n : ℕ} (ha : 1 ≤ a) (ham : a ≤ m) (hb : 2 ≤ b)
    {A : Matrix (Fin m) (Fin n) Bool} (hA : IsAdmissible a b A)
    (hbal : ∀ j₁ j₂, colSum A j₁ ≤ colSum A j₂ + 1)
    (heq : ∑ j : Fin n, (colSum A j).choose a = (b - 1) * m.choose a) :
    IsMaximal a b A := by
  rw [isMaximal_iff]
  refine ⟨hA, le_antisymm (onesCount_le_zarankiewiczMatrix hA) ?_⟩
  rw [zarankiewiczMatrix_le_iff]
  intro B hB; by_contra hlt; push Not at hlt
  have hpos_rhs : 0 < (b - 1) * m.choose a := Nat.mul_pos (by omega) (Nat.choose_pos ham)
  have hex_j0 : ∃ j₀ : Fin n, 0 < (colSum A j₀).choose a := by
    by_contra hall; push Not at hall
    have : ∑ j : Fin n, (colSum A j).choose a = 0 :=
      Finset.sum_eq_zero fun j _ ↦ Nat.eq_zero_of_le_zero (hall j)
    omega
  rcases hex_j0 with ⟨j₀, hj₀⟩
  rcases Finset.exists_min_image Finset.univ (colSum A) ⟨j₀, Finset.mem_univ j₀⟩ with
    ⟨jmin, _, hjmin⟩
  have haj0 : a ≤ colSum A j₀ := by
    by_contra hlt'; push Not at hlt'; rw [Nat.choose_eq_zero_of_lt hlt'] at hj₀; omega
  have hajmin : a - 1 ≤ colSum A jmin := by have := hbal j₀ jmin; omega
  let c₁ : Fin n → ℕ := Function.update (colSum A) jmin (colSum A jmin + 1)
  have hc₁_bal : ∀ x y : Fin n, c₁ x ≤ c₁ y + 1 := fun x y ↦ by
    have := hjmin x (Finset.mem_univ x); have := hjmin y (Finset.mem_univ y)
    have := hbal x jmin; have := hbal y jmin
    by_cases hx : x = jmin <;> by_cases hy : y = jmin <;> simp [c₁, hx, hy] <;> omega
  have hc₁_sum : ∑ j : Fin n, c₁ j = onesCount A + 1 := by
    rw [onesCount_eq_sum_colSum, ← Finset.add_sum_erase _ c₁ (Finset.mem_univ jmin),
      ← Finset.add_sum_erase _ (colSum A) (Finset.mem_univ jmin)]
    simp only [c₁, Function.update_self]
    have hrest : ∑ j ∈ Finset.univ.erase jmin,
        Function.update (colSum A) jmin (colSum A jmin + 1) j =
        ∑ j ∈ Finset.univ.erase jmin, colSum A j :=
      Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
    rw [hrest]; omega
  have hc₁_choose_gt : (b - 1) * m.choose a < ∑ j : Fin n, (c₁ j).choose a := by
    rw [← heq, ← Finset.add_sum_erase _ (fun j ↦ (colSum A j).choose a) (Finset.mem_univ jmin),
      ← Finset.add_sum_erase _ (fun j ↦ (c₁ j).choose a) (Finset.mem_univ jmin)]
    simp only [c₁, Function.update_self]
    have hrest : ∑ j ∈ Finset.univ.erase jmin,
        (Function.update (colSum A) jmin (colSum A jmin + 1) j).choose a =
        ∑ j ∈ Finset.univ.erase jmin, (colSum A j).choose a :=
      Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [hrest]
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    rw [Nat.choose_succ_succ (colSum A jmin) a']; simp only [Nat.succ_eq_add_one]
    have hpos : 0 < (colSum A jmin).choose a' := Nat.choose_pos (by omega)
    omega
  rcases exists_le_sum_eq (colSum B) (by rw [← onesCount_eq_sum_colSum]; omega :
    onesCount A + 1 ≤ ∑ j : Fin n, colSum B j) with ⟨c₂, hc₂le, hc₂sum⟩
  have h1 := balanced_minimizes_choose_sum (a := a) hc₁_bal (hc₁_sum.trans hc₂sum.symm)
  have h2 : ∑ j : Fin n, (c₂ j).choose a ≤ ∑ j : Fin n, (colSum B j).choose a :=
    Finset.sum_le_sum fun j _ ↦ Nat.choose_le_choose a (hc₂le j)
  have h3 := argumentA_col hB
  omega

/-! ### 3. Čulik's Corollary (Corollary 2.1) -/

private lemma le_pred_add_choose {a c : ℕ} (ha : 1 ≤ a) :
    c ≤ (a - 1) + c.choose a := by
  induction c with
  | zero => omega
  | succ c ih =>
    by_cases hca : c + 1 ≤ a
    · by_cases heq : c + 1 = a
      · rw [heq, Nat.choose_self]; omega
      · omega
    · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      rw [Nat.choose_succ_succ c a']; simp only [Nat.succ_eq_add_one]
      have hpos : 0 < c.choose a' := Nat.choose_pos (by omega)
      omega

private lemma card_filter_lt_fin {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun j : Fin n ↦ j.1 < k).card = k := by
  have hcard : (Finset.univ.filter fun j : Fin n ↦ j.1 < k).card = (Finset.range k).card := by
    refine Finset.card_bij (fun j _ ↦ j.1)
      (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun x hx ↦ ⟨⟨x, by have := Finset.mem_range.mp hx; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hx⟩, rfl⟩)
  rw [hcard, Finset.card_range]

/-- **Corollary 2.1** (Čulik, `main.tex:77-79`): whenever `1 ≤ a ≤ m`, `1 ≤ b`, and
`n ≥ (b - 1) * C(m, a)`, the Zarankiewicz function attains `(a - 1) * n + (b - 1) * C(m, a)`. -/
theorem culik_corollary {a b m n : ℕ} (ha : 1 ≤ a) (ham : a ≤ m) (hb : 1 ≤ b)
    (hn : (b - 1) * m.choose a ≤ n) :
    zarankiewiczMatrix a b m n = (a - 1) * n + (b - 1) * m.choose a := by
  apply le_antisymm
  · rw [zarankiewiczMatrix_le_iff]
    intro A hA
    calc
      onesCount A = ∑ j : Fin n, colSum A j := onesCount_eq_sum_colSum A
      _ ≤ ∑ j : Fin n, ((a - 1) + (colSum A j).choose a) :=
        Finset.sum_le_sum fun _ _ ↦ le_pred_add_choose ha
      _ = (a - 1) * n + ∑ j : Fin n, (colSum A j).choose a := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_comm]
      _ ≤ (a - 1) * n + (b - 1) * m.choose a := Nat.add_le_add_left (argumentA_col hA) _
  · set M := m.choose a
    have hMpos : 0 < M := Nat.choose_pos ham
    let e : Fin M ≃ ((Finset.univ : Finset (Fin m)).powersetCard a) :=
      (Fintype.equivFinOfCardEq (by simp [M])).symm
    let colSet : Fin n → Finset (Fin m) := fun j ↦
      if j.1 < (b - 1) * M then (e ⟨j.1 % M, Nat.mod_lt j.1 hMpos⟩).1
      else Finset.univ.filter fun i : Fin m ↦ i.1 < a - 1
    let A : Matrix (Fin m) (Fin n) Bool := Matrix.of fun i j ↦ decide (i ∈ colSet j)
    have hcolSum : ∀ j : Fin n, colSum A j = (colSet j).card := fun j ↦ by
      rw [colSum_def]; congr 1; ext i; simp [A]
    have hcard_lt : ∀ j : Fin n, j.1 < (b - 1) * M → (colSet j).card = a := fun j hj ↦ by
      simp only [colSet, hj, ↓reduceIte]
      exact (Finset.mem_powersetCard.mp (e ⟨j.1 % M, Nat.mod_lt j.1 hMpos⟩).2).2
    have hcard_ge : ∀ j : Fin n, ¬ j.1 < (b - 1) * M → (colSet j).card = a - 1 := fun j hj ↦ by
      simp only [colSet, hj, ↓reduceIte]; exact card_filter_lt_fin (by omega)
    have hAdm : IsAdmissible a b A := by
      rw [isAdmissible_def, hasAllOneMinor_iff]
      rintro ⟨R, C, hRcard, hCcard, hall⟩
      have hsub : ∀ j ∈ C, R ⊆ colSet j := fun j hj i hi ↦ by simpa [A] using hall i hi j hj
      have hlt_all : ∀ j ∈ C, j.1 < (b - 1) * M := fun j hj ↦ by
        by_contra hge
        have hle := Finset.card_le_card (hsub j hj)
        rw [hRcard, hcard_ge j hge] at hle; omega
      have hRmem : R ∈ (Finset.univ : Finset (Fin m)).powersetCard a :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ R, hRcard⟩
      let rIdx : Fin M := e.symm ⟨R, hRmem⟩
      have hmod : ∀ j ∈ C, j.1 % M = rIdx.1 := fun j hj ↦ by
        have hjlt := hlt_all j hj
        have heq_set : colSet j = R :=
          (Finset.eq_of_subset_of_card_le (hsub j hj) (by rw [hcard_lt j hjlt, hRcard])).symm
        simp only [colSet, hjlt, ↓reduceIte] at heq_set
        have := congrArg (fun x ↦ (e.symm x).1) (Subtype.ext heq_set :
          e ⟨j.1 % M, Nat.mod_lt j.1 hMpos⟩ = ⟨R, hRmem⟩)
        simpa [rIdx] using this
      have hC_le : C.card ≤ b - 1 := by
        let q : Fin n → ℕ := fun j ↦ j.1 / M
        have hq_inj : Set.InjOn q C := fun j₁ hj₁ j₂ hj₂ hq ↦ by
          apply Fin.ext
          have h1 := Nat.div_add_mod j₁.1 M; have h2 := Nat.div_add_mod j₂.1 M
          have hm1 := hmod j₁ hj₁; have hm2 := hmod j₂ hj₂
          dsimp only [q] at hq; rw [hq, hm1] at h1; rw [hm2] at h2; omega
        have hq_sub : C.image q ⊆ Finset.range (b - 1) := fun k hk ↦ by
          rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
          exact Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by
            have := hlt_all j hj; rwa [mul_comm]))
        calc
          C.card = (C.image q).card := (Finset.card_image_of_injOn hq_inj).symm
          _ ≤ (Finset.range (b - 1)).card := Finset.card_le_card hq_sub
          _ = b - 1 := Finset.card_range (b - 1)
      omega
    have hones : onesCount A = (a - 1) * n + (b - 1) * M := by
      rw [onesCount_eq_sum_colSum]; simp_rw [hcolSum]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.1 < (b - 1) * M)]
      have hfilt_card := card_filter_lt_fin hn
      have hnot_card : (Finset.univ.filter fun j : Fin n ↦ ¬ j.1 < (b - 1) * M).card =
          n - (b - 1) * M := by
        have hadd := card_filter_add_not (Finset.univ : Finset (Fin n))
          (fun j : Fin n ↦ j.1 < (b - 1) * M)
        simp only [Finset.card_univ, Fintype.card_fin] at hadd; omega
      rw [Finset.sum_congr rfl fun j hj ↦ hcard_lt j (Finset.mem_filter.mp hj).2,
        Finset.sum_congr rfl fun j hj ↦ hcard_ge j (Finset.mem_filter.mp hj).2,
        Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, hfilt_card, hnot_card]
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have hsplit_n : (b - 1) * M * a' + (n - (b - 1) * M) * a' = n * a' := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hn]
      linarith
    rw [← hones]; exact onesCount_le_zarankiewiczMatrix hAdm

/-! ### 4. Argument D and Partition-Pair Pruning -/

/-- Argument D (row form): for any row `i` of an `(a, b)`-admissible matrix with `1 ≤ a`, the sum
of `C(colSum A j - 1, a - 1)` over columns `j` with `A i j = true` is at most
`(b - 1) * C(m - 1, a - 1)`. -/
theorem argumentD_row {a b m n : ℕ} (ha : 1 ≤ a) {A : Matrix (Fin m) (Fin n) Bool}
    (hA : IsAdmissible a b A) (i : Fin m) :
    ∑ j ∈ Finset.univ.filter (fun j ↦ A i j = true), (colSum A j - 1).choose (a - 1) ≤
      (b - 1) * (m - 1).choose (a - 1) := by
  let J := Finset.univ.filter fun j : Fin n ↦ A i j = true
  let I' := (Finset.univ : Finset (Fin m)).erase i
  have hI'card : I'.card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  let eR : Fin (m - 1) ≃ I' := (Fintype.equivFinOfCardEq (by simpa using hI'card)).symm
  let eC : Fin J.card ≃ J := (Fintype.equivFinOfCardEq (by simp)).symm
  let A' : Matrix (Fin (m - 1)) (Fin J.card) Bool :=
    A.submatrix (fun x ↦ (eR x).1) (fun y ↦ (eC y).1)
  have hA' : IsAdmissible (a - 1) b A' := by
    rw [isAdmissible_def, hasAllOneMinor_iff]
    rintro ⟨R', C', hR'card, hC'card, hall'⟩
    have hi_not : i ∉ R'.image (fun x ↦ (eR x).1) := fun hmem ↦ by
      rcases Finset.mem_image.mp hmem with ⟨x, _, hx⟩
      exact (Finset.mem_erase.mp (eR x).2).1 hx
    rw [isAdmissible_def] at hA; apply hA; rw [hasAllOneMinor_iff]
    refine ⟨insert i (R'.image fun x ↦ (eR x).1), C'.image fun y ↦ (eC y).1, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hi_not,
        Finset.card_image_of_injective _ (fun _ _ h ↦ eR.injective (Subtype.ext h)), hR'card]; omega
    · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ eC.injective (Subtype.ext h)), hC'card]
    · intro r hr c hc
      rcases Finset.mem_image.mp hc with ⟨y, hy, rfl⟩
      rcases Finset.mem_insert.mp hr with rfl | hr'
      · exact (Finset.mem_filter.mp (eC y).2).2
      · rcases Finset.mem_image.mp hr' with ⟨x, hx, rfl⟩; exact hall' x hx y hy
  have hcol : ∀ y : Fin J.card, colSum A' y = colSum A (eC y).1 - 1 := fun y ↦ by
    rw [colSum_def, colSum_def]
    have hbij : (Finset.univ.filter fun x : Fin (m - 1) ↦ A' x y = true).card =
        ((Finset.univ.filter fun r : Fin m ↦ A r (eC y).1 = true).erase i).card := by
      refine Finset.card_bij (fun x _ ↦ (eR x).1) (fun x hx ↦
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (eR x).2).1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩⟩)
        (fun _ _ _ _ h ↦ eR.injective (Subtype.ext h)) (fun r hr ↦ ?_)
      have hrI' : r ∈ I' := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hr).1, Finset.mem_univ r⟩
      refine ⟨eR.symm ⟨r, hrI'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      change A (eR (eR.symm ⟨r, hrI'⟩)).1 (eC y).1 = true
      simpa using (Finset.mem_filter.mp (Finset.mem_erase.mp hr).2).2
    rw [hbij, Finset.card_erase_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp (eC y).2).2⟩)]
  have hA_col := argumentA_col hA'
  simp_rw [hcol] at hA_col
  have hsum_eq : ∑ y : Fin J.card, (colSum A (eC y).1 - 1).choose (a - 1) =
      ∑ j ∈ J, (colSum A j - 1).choose (a - 1) := by
    rw [← Finset.sum_attach (s := J)]
    exact Equiv.sum_comp eC (fun j : J ↦ (colSum A j.1 - 1).choose (a - 1))
  rwa [hsum_eq] at hA_col

/-- Argument D (transposed column form): for any column `j` of an `(a, b)`-admissible matrix with
`1 ≤ b`, the sum of `C(rowSum A i - 1, b - 1)` over rows `i` with `A i j = true` is at most
`(a - 1) * C(n - 1, b - 1)`. -/
theorem argumentD_col {a b m n : ℕ} (hb : 1 ≤ b) {A : Matrix (Fin m) (Fin n) Bool}
    (hA : IsAdmissible a b A) (j : Fin n) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ A i j = true), (rowSum A i - 1).choose (b - 1) ≤
      (a - 1) * (n - 1).choose (b - 1) := by
  have h := argumentD_row hb ((isAdmissible_transpose_iff A a b).mpr hA) j
  refine (le_of_eq ?_).trans h
  exact Finset.sum_congr rfl fun i _ ↦ by rw [colSum_transpose]

/-- Partition-pair pruning via Argument D: for any row `i₀` with row sum `r = rowSum A i₀` and any
non-increasing sorting `c` of the column sums of `A`, summing `C(c j - 1, a - 1)` over the `r`
smallest columns (`j.1 ≥ n - r`) satisfies the Argument D ceiling `(b - 1) * C(m - 1, a - 1)`. -/
theorem argumentD_partition_pair_prune {a b m n : ℕ} (ha : 1 ≤ a)
    {A : Matrix (Fin m) (Fin n) Bool} (hA : IsAdmissible a b A) (i₀ : Fin m)
    {c : Fin n → ℕ} (hc_anti : Antitone c)
    (hσ : ∃ σ : Equiv.Perm (Fin n), ∀ j, c j = colSum A (σ j)) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ n - rowSum A i₀ ≤ j.1),
        (c j - 1).choose (a - 1) ≤ (b - 1) * (m - 1).choose (a - 1) := by
  rcases hσ with ⟨σ, hσ⟩
  set r := rowSum A i₀
  have hr_le : r ≤ n := rowSum_le A i₀
  set L := Finset.univ.filter fun j : Fin n ↦ n - r ≤ j.1
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · have hLempty : L = ∅ := by
      ext j; simp only [L, hr0, Nat.sub_zero, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_le]; exact j.2
    rw [hLempty, Finset.sum_empty]; exact Nat.zero_le _
  · set J := Finset.univ.filter fun j : Fin n ↦ A i₀ j = true
    set K := J.map σ.symm.toEmbedding
    have hKcard : K.card = r := by rw [Finset.card_map, ← rowSum_def]
    have hLcard : L.card = r := by
      have hadd := card_filter_add_not (Finset.univ : Finset (Fin n)) (fun j : Fin n ↦ j.1 < n - r)
      have hlt_card := card_filter_lt_fin (Nat.sub_le n r)
      have hLeq : L = Finset.univ.filter fun j : Fin n ↦ ¬ j.1 < n - r := by ext j; simp [L]
      simp only [Finset.card_univ, Fintype.card_fin] at hadd; rw [hLeq]; omega
    let f : Fin n → ℕ := fun j ↦ (c j - 1).choose (a - 1)
    have hf_anti : Antitone f := fun _ _ hxy ↦
      Nat.choose_le_choose (a - 1) (Nat.sub_le_sub_right (hc_anti hxy) 1)
    let p : Fin n := ⟨n - r, by omega⟩
    have hcard_sdiff : (L \ K).card = (K \ L).card := by
      have h1 := Finset.card_sdiff_add_card_inter L K
      have h2 := Finset.card_sdiff_add_card_inter K L
      rw [Finset.inter_comm] at h2; omega
    have hsum_le : ∑ j ∈ L, f j ≤ ∑ k ∈ K, f k := by
      have hLsplit : ∑ j ∈ L \ K, f j + ∑ j ∈ L ∩ K, f j = ∑ j ∈ L, f j := by
        simpa [Finset.sdiff_inter_self_left] using
          Finset.sum_sdiff (f := f) (Finset.inter_subset_left (s₁ := L) (s₂ := K))
      have hKsplit : ∑ k ∈ K \ L, f k + ∑ k ∈ L ∩ K, f k = ∑ k ∈ K, f k := by
        simpa [Finset.sdiff_inter_self_right] using
          Finset.sum_sdiff (f := f) (Finset.inter_subset_right (s₁ := L) (s₂ := K))
      rw [← hLsplit, ← hKsplit]
      refine Nat.add_le_add_right ?_ _
      calc
        ∑ j ∈ L \ K, f j ≤ (L \ K).card • f p :=
          Finset.sum_le_card_nsmul (L \ K) f (f p) fun j hj ↦
            hf_anti (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2
        _ = (K \ L).card • f p := by rw [hcard_sdiff]
        _ ≤ ∑ k ∈ K \ L, f k :=
          Finset.card_nsmul_le_sum (K \ L) f (f p) fun k hk ↦ by
            have hlt : k.1 < n - r := by
              by_contra hge; push Not at hge
              exact (Finset.mem_sdiff.mp hk).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hge⟩)
            exact hf_anti (le_of_lt hlt)
    have hK_eq : ∑ k ∈ K, f k = ∑ j ∈ J, (colSum A j - 1).choose (a - 1) := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun j _ ↦ by
        change (c (σ.symm j) - 1).choose (a - 1) = _; rw [hσ (σ.symm j), Equiv.apply_symm_apply]
    exact hsum_le.trans (hK_eq.le.trans (argumentD_row ha hA i₀))

/-! ### 5. Argument I (Minor Monotonicity and Row-Deletion Bound) -/

/-- Argument I: every `m' × n'` minor of an `(a, b)`-admissible `m × n` matrix is admissible and
therefore has at most `z_{a,b}(m', n')` ones. -/
theorem argumentI_minor {a b m n m' n' : ℕ} {A : Matrix (Fin m) (Fin n) Bool}
    (f : Fin m' ↪ Fin m) (g : Fin n' ↪ Fin n) (hA : IsAdmissible a b A) :
    onesCount (A.submatrix f g) ≤ zarankiewiczMatrix a b m' n' :=
  onesCount_le_zarankiewiczMatrix (isAdmissible_submatrix A f.injective g.injective hA)

/-- Monotonicity of `z_{a,b}(m, n)` in the matrix dimensions `m` and `n` for `1 ≤ a`, `1 ≤ b`. -/
theorem zarankiewiczMatrix_mono {a b m' n' m n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hm : m' ≤ m) (hn : n' ≤ n) :
    zarankiewiczMatrix a b m' n' ≤ zarankiewiczMatrix a b m n := by
  rw [zarankiewiczMatrix_le_iff]
  intro A hA
  let B : Matrix (Fin m) (Fin n) Bool := Matrix.of fun i j ↦
    if hi : i.1 < m' then if hj : j.1 < n' then A ⟨i.1, hi⟩ ⟨j.1, hj⟩ else false else false
  have hB : IsAdmissible a b B := by
    rw [isAdmissible_def, hasAllOneMinor_iff]
    rintro ⟨R, C, hRcard, hCcard, hall⟩
    rcases Finset.card_pos.mp (by omega : 0 < R.card) with ⟨i₀, hi₀⟩
    rcases Finset.card_pos.mp (by omega : 0 < C.card) with ⟨j₀, hj₀⟩
    have hRlt : ∀ i ∈ R, i.1 < m' := fun i hi ↦ by
      have h := hall i hi j₀ hj₀; by_contra hge; simp [B, hge] at h
    have hClt : ∀ j ∈ C, j.1 < n' := fun j hj ↦ by
      have h := hall i₀ hi₀ j hj; by_contra hge; simp [B, hRlt i₀ hi₀, hge] at h
    rw [isAdmissible_def] at hA; apply hA; rw [hasAllOneMinor_iff]
    refine ⟨R.attach.image fun i ↦ ⟨i.1.1, hRlt i.1 i.2⟩,
      C.attach.image fun j ↦ ⟨j.1.1, hClt j.1 j.2⟩, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (Fin.ext (by
        simpa using congrArg Fin.val h))), Finset.card_attach, hRcard]
    · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (Fin.ext (by
        simpa using congrArg Fin.val h))), Finset.card_attach, hCcard]
    · intro i' hi' j' hj'
      rcases Finset.mem_image.mp hi' with ⟨⟨i, hi⟩, _, rfl⟩
      rcases Finset.mem_image.mp hj' with ⟨⟨j, hj⟩, _, rfl⟩
      simpa [B, hRlt i hi, hClt j hj] using hall i hi j hj
  have hones : onesCount B = onesCount A := by
    rw [onesCount_eq_card_filter, onesCount_eq_card_filter]
    refine Finset.card_bij (fun p hp ↦ (⟨p.1.1, by
      have h := (Finset.mem_filter.mp hp).2; by_contra hge; simp [B, hge] at h⟩, ⟨p.2.1, by
      have h := (Finset.mem_filter.mp hp).2; by_contra hge; simp [B, hge] at h⟩))
      (fun p hp ↦ by
        have hBp := (Finset.mem_filter.mp hp).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_cases hi : p.1.1 < m'
        · by_cases hj : p.2.1 < n'
          · simpa [B, hi, hj] using hBp
          · simp [B, hi, hj] at hBp
        · simp [B, hi] at hBp)
      (fun _ _ _ _ heq ↦ Prod.ext (Fin.ext (congrArg (fun x : Fin m' × Fin n' ↦ x.1.1) heq))
        (Fin.ext (congrArg (fun x : Fin m' × Fin n' ↦ x.2.1) heq)))
      (fun q hq ↦ ⟨(⟨q.1.1, lt_of_lt_of_le q.1.2 hm⟩, ⟨q.2.1, lt_of_lt_of_le q.2.2 hn⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [B, q.1.2, q.2.2] using (Finset.mem_filter.mp hq).2⟩,
        Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩)
  rw [← hones]; exact onesCount_le_zarankiewiczMatrix hB

/-- Row-deletion averaging bound from Argument I: for `1 ≤ a`, `1 ≤ b`, and `2 ≤ m`,
`(m - 1) * z_{a,b}(m, n) ≤ m * z_{a,b}(m - 1, n)`. -/
theorem zarankiewiczMatrix_row_delete_bound {a b m n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hm : 2 ≤ m) :
    (m - 1) * zarankiewiczMatrix a b m n ≤ m * zarankiewiczMatrix a b (m - 1) n := by
  rcases exists_maximal_matrix (a := a) (b := b) (m := m) (n := n) ha hb with ⟨A, hAmax⟩
  rw [isMaximal_iff] at hAmax; rcases hAmax with ⟨hAdm, hmax⟩; rw [← hmax]
  have hdel : ∀ i : Fin m, onesCount A - rowSum A i ≤ zarankiewiczMatrix a b (m - 1) n := fun i ↦ by
    set I' := (Finset.univ : Finset (Fin m)).erase i
    have hI'card : I'.card = m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    let eR : Fin (m - 1) ≃ I' := (Fintype.equivFinOfCardEq (by simpa using hI'card)).symm
    let f : Fin (m - 1) ↪ Fin m := ⟨fun x ↦ (eR x).1, fun _ _ h ↦ eR.injective (Subtype.ext h)⟩
    have hsub_ones : onesCount (A.submatrix f (Function.Embedding.refl (Fin n))) =
        onesCount A - rowSum A i := by
      have hrow : ∀ x : Fin (m - 1),
          rowSum (A.submatrix f (Function.Embedding.refl (Fin n))) x = rowSum A (eR x).1 :=
        fun _ ↦ by rw [rowSum_def, rowSum_def]; rfl
      rw [onesCount_def]; simp_rw [hrow]
      have hsum_er :
          ∑ x : Fin (m - 1), rowSum A (eR x).1 = ∑ r ∈ Finset.univ.erase i, rowSum A r := by
        rw [← Finset.sum_attach (s := I')]; exact Equiv.sum_comp eR (fun r : I' ↦ rowSum A r.1)
      rw [hsum_er, onesCount_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; omega
    rw [← hsub_ones]; exact argumentI_minor f (Function.Embedding.refl (Fin n)) hAdm
  have hsum_le : ∑ i : Fin m, (onesCount A - rowSum A i) ≤ m * zarankiewiczMatrix a b (m - 1) n :=
    (Finset.sum_le_sum fun i _ ↦ hdel i).trans (by simp)
  have hsum_eq : ∑ i : Fin m, (onesCount A - rowSum A i) + onesCount A = m * onesCount A := by
    conv_lhs => arg 2; rw [onesCount_def]
    rw [← Finset.sum_add_distrib]
    have hconst : ∑ i : Fin m, (onesCount A - rowSum A i + rowSum A i) =
        ∑ _i : Fin m, onesCount A := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hle : rowSum A i ≤ onesCount A := by
        rw [onesCount_def]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    rw [hconst]; simp
  have hm_eq : (m - 1) * onesCount A + onesCount A = m * onesCount A := by
    have : (m - 1) + 1 = m := by omega
    calc (m - 1) * onesCount A + onesCount A = ((m - 1) + 1) * onesCount A := by ring
      _ = m * onesCount A := by rw [this]
  omega

/-- Application of the row-deletion bound: `z_4(10, 14) ≤ 97` implies `z_4(11, 14) ≤ 106`. -/
theorem zarankiewicz_4_11_14_le_of_10_14 (h : zarankiewiczMatrix 4 4 10 14 ≤ 97) :
    zarankiewiczMatrix 4 4 11 14 ≤ 106 := by
  have hdel := zarankiewiczMatrix_row_delete_bound (a := 4) (b := 4) (m := 11) (n := 14)
    (by decide) (by decide) (by decide)
  change 10 * zarankiewiczMatrix 4 4 11 14 ≤ 11 * zarankiewiczMatrix 4 4 10 14 at hdel
  omega

/-! ### 6. Roman's Bound and Equality Theorems (Theorem 2.2, `thm:packlimit`) -/

private lemma natFloor_div_rat_eq (x y : ℕ) : ⌊(x : ℚ) / (y : ℚ)⌋₊ = x / y := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp
  · rw [Nat.floor_eq_iff (by positivity)]
    have hyq : (0 : ℚ) < (y : ℚ) := Nat.cast_pos.mpr hy
    refine ⟨(le_div_iff₀ hyq).mpr ?_, (div_lt_iff₀ hyq).mpr ?_⟩
    · exact_mod_cast Nat.div_mul_le_self x y
    · have hlt : x < (x / y + 1) * y := by nlinarith [Nat.div_add_mod x y, Nat.mod_lt x hy]
      exact_mod_cast hlt

/-- Roman's explicit upper bound expression for parameter `p ≥ a - 1`. -/
def romanBound (a b m n p : ℕ) : ℕ :=
  ⌊((b - 1 : ℚ) / (p.choose (a - 1) : ℚ)) * (m.choose a : ℚ) +
    ((p + 1 : ℚ) * (a - 1 : ℚ) / (a : ℚ)) * (n : ℚ)⌋₊

lemma romanBound_def (a b m n p : ℕ) :
    romanBound a b m n p =
      ⌊((b - 1 : ℚ) / (p.choose (a - 1) : ℚ)) * (m.choose a : ℚ) +
        ((p + 1 : ℚ) * (a - 1 : ℚ) / (a : ℚ)) * (n : ℚ)⌋₊ := by
  unfold romanBound; rfl

/-- Integer-division form of `romanBound` for `1 ≤ a`, `1 ≤ b`, `a - 1 ≤ p`. -/
theorem romanBound_eq_div {a b m n p : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hp : a - 1 ≤ p) :
    romanBound a b m n p =
      ((b - 1) * m.choose a + (a - 1) * (p + 1).choose a * n) / p.choose (a - 1) := by
  rw [romanBound_def]
  have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch_pos : 0 < p.choose (a - 1) := Nat.choose_pos hp
  have hch0 : (p.choose (a - 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsucc_mul : (p + 1) * p.choose (a - 1) = (p + 1).choose a * a := by
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have h1 := Nat.choose_succ_right_eq p a'
    have h2 : (p + 1).choose (a' + 1) = p.choose a' + p.choose (a' + 1) := Nat.choose_succ_succ p a'
    have h4 : p.choose a' * (p - a') + p.choose a' * a' = p * p.choose a' := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega), mul_comm]
    rw [h2]; linarith
  have hsucc_mul_q : ((p : ℚ) + 1) * (p.choose (a - 1) : ℚ) = ((p + 1).choose a : ℚ) * (a : ℚ) := by
    exact_mod_cast hsucc_mul
  have hrat :
      ((b - 1 : ℚ) / (p.choose (a - 1) : ℚ)) * (m.choose a : ℚ) +
        ((p + 1 : ℚ) * (a - 1 : ℚ) / (a : ℚ)) * (n : ℚ) =
      (((b - 1) * m.choose a + (a - 1) * (p + 1).choose a * n : ℕ) : ℚ) /
        (p.choose (a - 1) : ℚ) := by
    push_cast; rw [Nat.cast_sub hb, Nat.cast_sub ha]; field_simp [ha0, hch0]
    linear_combination ((a : ℚ) - 1) * (n : ℚ) * hsucc_mul_q
  rw [hrat, natFloor_div_rat_eq]

/-- At `p = a - 1`, `romanBound` reduces to Čulik's bound `(a - 1) * n + (b - 1) * C(m, a)`. -/
theorem romanBound_pred {a b m n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    romanBound a b m n (a - 1) = (a - 1) * n + (b - 1) * m.choose a := by
  rw [romanBound_eq_div ha hb le_rfl, Nat.choose_self, Nat.div_one]
  have h1 : a - 1 + 1 = a := by omega
  rw [h1, Nat.choose_self, mul_one, add_comm]

/-- At `p = a`, `romanBound` equals `((b - 1) * C(m, a) + (a - 1) * (a + 1) * n) / a`. -/
theorem romanBound_self {a b m n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    romanBound a b m n a = ((b - 1) * m.choose a + (a - 1) * (a + 1) * n) / a := by
  rw [romanBound_eq_div ha hb (by omega)]
  have h1 : a.choose (a - 1) = a := by
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    exact Nat.choose_succ_self_right a'
  rw [h1, Nat.choose_succ_self_right a]

private lemma mul_choose_pred_le_choose_add {a p c : ℕ} (ha : 1 ≤ a) (hp : a - 1 ≤ p) :
    c * p.choose (a - 1) ≤ c.choose a + (a - 1) * (p + 1).choose a := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hp ⊢
  have hat_p : p * p.choose a' = p.choose (a' + 1) + a' * (p + 1).choose (a' + 1) := by
    have h1 := Nat.choose_succ_right_eq p a'
    have h2 : (p + 1).choose (a' + 1) = p.choose a' + p.choose (a' + 1) := Nat.choose_succ_succ p a'
    have h4 : p.choose a' * (p - a') + p.choose a' * a' = p * p.choose a' := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hp, mul_comm]
    rw [h2]; linarith
  by_cases hcp : c ≤ p
  · obtain ⟨d, hd⟩ : ∃ d, c + d = p := ⟨p - c, Nat.add_sub_of_le hcp⟩
    induction d generalizing c with
    | zero =>
      have hceqp : c = p := by omega
      rw [hceqp, hat_p]
    | succ d ih =>
      have hstep := ih (c := c + 1) (by omega) (by omega)
      rw [Nat.choose_succ_succ c a'] at hstep; simp only [Nat.succ_eq_add_one] at hstep
      have hle : c.choose a' ≤ p.choose a' := Nat.choose_le_choose a' hcp
      linarith
  · push Not at hcp
    obtain ⟨d, hd⟩ : ∃ d, p + d = c := ⟨c - p, Nat.add_sub_of_le (le_of_lt hcp)⟩
    induction d generalizing c with
    | zero => omega
    | succ d ih =>
      rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hdpos
      · have hc : c = p + 1 := by omega
        have hch : (p + 1).choose (a' + 1) = p.choose a' + p.choose (a' + 1) :=
          Nat.choose_succ_succ p a'
        rw [hc]; linarith
      · have hprev := ih (c := p + d) (by omega) rfl
        have hc : c = (p + d) + 1 := by omega
        have hch : ((p + d) + 1).choose (a' + 1) = (p + d).choose a' + (p + d).choose (a' + 1) :=
          Nat.choose_succ_succ (p + d) a'
        have hle : p.choose a' ≤ (p + d).choose a' := Nat.choose_le_choose a' (by omega)
        rw [hc]; linarith

/-- **Theorem 2.2** (Roman, `thm:packlimit`, `main.tex:90-96`, upper bound): for all `1 ≤ a`,
`1 ≤ b`, and `p ≥ a - 1`, `z_{a,b}(m, n)` is at most `romanBound a b m n p`. -/
theorem roman_upper_bound {a b m n p : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hp : a - 1 ≤ p) :
    zarankiewiczMatrix a b m n ≤ romanBound a b m n p := by
  rw [romanBound_eq_div ha hb hp, zarankiewiczMatrix_le_iff]
  intro A hA
  rw [Nat.le_div_iff_mul_le (Nat.choose_pos hp)]
  calc
    onesCount A * p.choose (a - 1) = ∑ j : Fin n, colSum A j * p.choose (a - 1) := by
      rw [onesCount_eq_sum_colSum, Finset.sum_mul]
    _ ≤ ∑ j : Fin n, ((colSum A j).choose a + (a - 1) * (p + 1).choose a) :=
      Finset.sum_le_sum fun _ _ ↦ mul_choose_pred_le_choose_add ha hp
    _ = (∑ j : Fin n, (colSum A j).choose a) + (a - 1) * (p + 1).choose a * n := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_comm n]
    _ ≤ (b - 1) * m.choose a + (a - 1) * (p + 1).choose a * n :=
      Nat.add_le_add_right (argumentA_col hA) _

private lemma exists_submultiset_card {α : Type*} (M : Multiset α) {k : ℕ} (hk : k ≤ M.card) :
    ∃ N : Multiset α, N ≤ M ∧ N.card = k := by
  induction M using Multiset.induction_on generalizing k with
  | empty => simp only [Multiset.card_zero, Nat.le_zero] at hk; exact ⟨0, le_rfl, by simp [hk]⟩
  | cons x M ih =>
    rcases k with _ | k
    · exact ⟨0, Multiset.zero_le _, rfl⟩
    · simp only [Multiset.card_cons] at hk
      rcases ih (by omega : k ≤ M.card) with ⟨N, hNle, hNcard⟩
      exact ⟨x ::ₘ N, Multiset.cons_le_cons x hNle, by simp [hNcard]⟩

private lemma sum_coverCount_eq_mul_card {a b m : ℕ} {C : Multiset (Finset (Fin m))}
    (hC : IsPacking a b m C) :
    ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard a, coverCount C S = (a + 1) * C.card := by
  rw [isPacking_iff] at hC
  have hlhs : (a + 1) * C.card = (C.map fun E ↦ (E.powersetCard a).card).sum := by
    rw [Multiset.map_congr rfl fun E hE ↦ by
      rw [Finset.card_powersetCard, hC.1 E hE, Nat.choose_succ_self_right],
      Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_comm]
  rw [hlhs]; clear hlhs hC
  induction C using Multiset.induction_on with
  | empty => simp [coverCount_def]
  | cons E M ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ← ih]
    have hstep : ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard a, coverCount (E ::ₘ M) S =
        (∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard a, if S ⊆ E then 1 else 0) +
        ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard a, coverCount M S := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun S _ ↦ by
        rw [coverCount_def, coverCount_def, Multiset.filter_cons]; split_ifs <;> simp [Nat.add_comm]
    rw [hstep]; congr 1; rw [← Finset.card_filter]; congr 1; ext S
    simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_univ, true_and]; tauto

private lemma card_filter_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (p : α → Prop)
    [DecidablePred p] :
    ((Multiset.ofList (List.ofFn f)).filter p).card =
      (Finset.univ.filter fun j : Fin n ↦ p (f j)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ]
    change (Multiset.filter p (f 0 ::ₘ Multiset.ofList (List.ofFn (fun i ↦ f i.succ)))).card = _
    rw [Multiset.filter_cons, Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter,
      ← ih (fun i ↦ f i.succ)]
    split_ifs <;> simp [Nat.add_comm]

private lemma sum_map_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (g : α → ℕ) :
    ((Multiset.ofList (List.ofFn f)).map g).sum = ∑ j : Fin n, g (f j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ]
    change (Multiset.map g (f 0 ::ₘ Multiset.ofList (List.ofFn (fun i ↦ f i.succ)))).sum = _
    rw [Multiset.map_cons, Multiset.sum_cons, ih]

private lemma exists_admissible_of_packing {a b m n t : ℕ} (hb : 1 ≤ b)
    (htT : t ≤ packingNumber a b m) (htn : t ≤ n)
    (hslot : a * t + n ≤ (b - 1) * m.choose a) :
    ∃ A : Matrix (Fin m) (Fin n) Bool, IsAdmissible a b A ∧ onesCount A = a * n + t := by
  rcases exists_optimal_packing a b m with ⟨C, hC, hCcard⟩
  rcases exists_submultiset_card C (by omega : t ≤ C.card) with ⟨C', hC'le, hC'card⟩
  have hC'pack : IsPacking a b m C' := by
    rw [isPacking_iff] at hC ⊢
    refine ⟨fun E hE ↦ hC.1 E (Multiset.mem_of_le hC'le hE), fun S hS ↦ ?_⟩
    rw [coverCount_def]
    exact (Multiset.card_le_card (Multiset.filter_le_filter _ hC'le)).trans
      (by simpa [coverCount_def] using hC.2 S hS)
  let rem : Finset (Fin m) → ℕ := fun S ↦ (b - 1) - coverCount C' S
  let D : Multiset (Finset (Fin m)) :=
    ((Finset.univ : Finset (Fin m)).powersetCard a).val.bind fun S ↦ Multiset.replicate (rem S) S
  have hDcard : D.card = (b - 1) * m.choose a - (a + 1) * t := by
    have hbind : D.card = ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard a, rem S := by
      rw [Finset.sum_eq_multiset_sum]; simp [D]
    rw [hbind]
    have hadd : (∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard a, rem S) +
        (∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard a, coverCount C' S) =
        (b - 1) * m.choose a := by
      rw [← Finset.sum_add_distrib]
      have hconst : ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard a,
          (rem S + coverCount C' S) =
          ∑ _S ∈ (Finset.univ : Finset (Fin m)).powersetCard a, (b - 1) := by
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        have := coverCount_le_of_isPacking hC'pack (Finset.mem_powersetCard.mp hS).2
        dsimp only [rem]; omega
      rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, smul_eq_mul,
        mul_comm]
    rw [sum_coverCount_eq_mul_card hC'pack, hC'card] at hadd; omega
  have hnt_le : n - t ≤ D.card := by
    rw [hDcard]
    have : (a + 1) * t = a * t + t := by ring
    omega
  rcases exists_submultiset_card D hnt_le with ⟨D', hD'le, hD'card⟩
  have hD'mem : ∀ E ∈ D', E.card = a := fun E hE ↦ by
    rcases Multiset.mem_bind.mp (Multiset.mem_of_le hD'le hE) with ⟨S, hS, hES⟩
    rw [Multiset.eq_of_mem_replicate hES]
    exact (Finset.mem_powersetCard.mp (Finset.mem_def.mpr hS)).2
  have hD'count : ∀ S : Finset (Fin m), S.card = a → D'.count S ≤ rem S := fun S hS ↦ by
    calc
      D'.count S ≤ D.count S := Multiset.count_le_of_le S hD'le
      _ = ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard a,
            (Multiset.replicate (rem T) T).count S := by
        rw [Finset.sum_eq_multiset_sum]; simp [D, Multiset.count_bind]
      _ = rem S := by
        rw [Finset.sum_eq_single S (fun _ _ hTS ↦ by simp [Multiset.count_replicate, hTS])
          (fun hnot ↦ False.elim (hnot (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩)))]
        simp
  let L : Multiset (Finset (Fin m)) := C' + D'
  have hLcard : L.card = n := by simp only [L, Multiset.card_add, hC'card, hD'card]; omega
  rcases Quotient.exists_rep L with ⟨l, hl⟩
  have hllen : l.length = n := by
    simpa [hLcard] using congrArg Multiset.card hl
  let col : Fin n → Finset (Fin m) := fun j ↦ l.get ⟨j.1, hllen.symm ▸ j.2⟩
  let A : Matrix (Fin m) (Fin n) Bool := Matrix.of fun i j ↦ decide (i ∈ col j)
  have hL_ofFn : Multiset.ofList (List.ofFn col) = L := by
    rw [← hl]; congr 1; exact List.ext_get (by simp [hllen]) fun _ _ _ ↦ by simp [col]
  have hAdm : IsAdmissible a b A := by
    rw [isAdmissible_def, hasAllOneMinor_iff]
    rintro ⟨R, J, hRcard, hJcard, hall⟩
    have hsub : J ⊆ Finset.univ.filter fun j : Fin n ↦ R ⊆ col j := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun i hi ↦ by simpa [A] using hall i hi j hj⟩
    have hJle : J.card ≤ coverCount C' R + coverCount D' R := by
      have h1 : J.card ≤ coverCount L R := by
        rw [coverCount_def, ← hL_ofFn, card_filter_ofFn]; exact Finset.card_le_card hsub
      simpa [coverCount_def, L, Multiset.filter_add] using h1
    have hcovD' : coverCount D' R ≤ D'.count R := by
      rw [coverCount_def, Multiset.count_eq_card_filter_eq]
      refine Multiset.card_le_card (Multiset.le_iff_count.mpr fun E ↦ ?_)
      by_cases hER : R = E
      · subst hER; simp
      · by_cases hED' : E ∈ D'
        · have hnot : ¬ (R ⊆ E) := fun hsub ↦
            hER (Finset.eq_of_subset_of_card_le hsub (by rw [hD'mem E hED', hRcard]))
          simp [Multiset.count_filter, hnot]
        · simp [Multiset.count_filter, Multiset.count_eq_zero.mpr hED']
    have hC'le_b := coverCount_le_of_isPacking hC'pack hRcard
    have hD'le_rem := hD'count R hRcard; dsimp only [rem] at hD'le_rem; omega
  have hones : onesCount A = a * n + t := by
    have hcolSum : ∀ j : Fin n, colSum A j = (col j).card := fun j ↦ by
      rw [colSum_def]; congr 1; ext i; simp [A]
    rw [onesCount_eq_sum_colSum]; simp_rw [hcolSum]
    rw [← sum_map_ofFn col Finset.card, hL_ofFn]
    simp only [L, Multiset.map_add, Multiset.sum_add]
    rw [isPacking_iff] at hC'pack
    rw [Multiset.map_congr rfl hC'pack.1, Multiset.map_congr rfl hD'mem,
      Multiset.map_const', Multiset.map_const', Multiset.sum_replicate, Multiset.sum_replicate,
      smul_eq_mul, smul_eq_mul, hC'card, hD'card]
    have hsplit : t * a + (n - t) * a = n * a := by rw [← Nat.add_mul, Nat.add_sub_of_le htn]
    linarith
  exact ⟨A, hAdm, hones⟩

private lemma roman_equality_of_bounds {a b m n : ℕ} (ha : 1 ≤ a) (ham : a ≤ m) (hb : 1 ≤ b)
    (hTn : packingNumber a b m ≤ n)
    (hdiv : (b - 1) * m.choose a - n ≤ a * packingNumber a b m + (a - 1)) :
    zarankiewiczMatrix a b m n = romanBound a b m n a ∨
      zarankiewiczMatrix a b m n = romanBound a b m n (a - 1) := by
  set M := (b - 1) * m.choose a
  by_cases hMn : M ≤ n
  · right; rw [culik_corollary ha ham hb hMn, romanBound_pred ha hb]
  · left; push Not at hMn
    set t := (M - n) / a
    have htT : t ≤ packingNumber a b m := by
      have ha_pos : 0 < a := by omega
      have h1 : (M - n) / a ≤ (a * packingNumber a b m + (a - 1)) / a := Nat.div_le_div_right hdiv
      have h2 : (a * packingNumber a b m + (a - 1)) / a = packingNumber a b m := by
        rw [Nat.mul_add_div ha_pos, Nat.div_eq_of_lt (by omega : a - 1 < a), Nat.add_zero]
      omega
    have hslot : a * t + n ≤ M := by
      have h := Nat.mul_div_le (M - n) a; change a * t ≤ M - n at h; omega
    rcases exists_admissible_of_packing hb htT (htT.trans hTn) hslot with ⟨A, hAdm, hones⟩
    have hrb : romanBound a b m n a = a * n + t := by
      rw [romanBound_self ha hb]
      have hnum : M + (a - 1) * (a + 1) * n = (M - n) + a * (a * n) := by
        obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        have : M - n + n = M := Nat.sub_add_cancel (le_of_lt hMn)
        nlinarith
      rw [hnum, Nat.add_mul_div_left _ _ (by omega : 0 < a), add_comm]
    exact le_antisymm (roman_upper_bound ha hb (by omega))
      (by rw [hrb, ← hones]; exact onesCount_le_zarankiewiczMatrix hAdm)

/-- **Theorem 2.2** (Roman, `thm:packlimit`, `main.tex:90-96`, equality regime): whenever
`1 ≤ a ≤ m`, `1 ≤ b`, and `(b - 1) * C(m, a) - a * T_{a,b}(m) ≤ n`, `z_{a,b}(m, n)` equals
`romanBound` at `p = a` or `p = a - 1`. -/
theorem roman_equality {a b m n : ℕ} (ha : 1 ≤ a) (ham : a ≤ m) (hb : 1 ≤ b)
    (hn : (b - 1) * m.choose a - a * packingNumber a b m ≤ n) :
    zarankiewiczMatrix a b m n = romanBound a b m n a ∨
      zarankiewiczMatrix a b m n = romanBound a b m n (a - 1) := by
  have hpack := mul_packingNumber_le a b m
  have hTn : packingNumber a b m ≤ n := by
    have : (a + 1) * packingNumber a b m = a * packingNumber a b m + packingNumber a b m := by ring
    omega
  exact roman_equality_of_bounds ha ham hb hTn (by omega)

/-! ### 7. Incidence Counting, Imperfect Roman Equality, and Packing Bounds (`thm:tbound`) -/

private lemma card_powersetCard_filter_mem {m a : ℕ} (ha : 1 ≤ a) (E : Finset (Fin m))
    {v : Fin m} (hv : v ∈ E) :
    ((E.powersetCard a).filter fun S ↦ v ∈ S).card = (E.card - 1).choose (a - 1) := by
  have hbij : ((E.powersetCard a).filter fun S ↦ v ∈ S).card =
      ((E.erase v).powersetCard (a - 1)).card := by
    refine Finset.card_bij (fun S _ ↦ S.erase v) (fun S hS ↦ ?_) (fun S₁ hS₁ S₂ hS₂ h ↦ ?_)
      (fun T hT ↦ ?_)
    · rcases Finset.mem_filter.mp hS with ⟨hSp, hvS⟩
      rcases Finset.mem_powersetCard.mp hSp with ⟨hSE, hScard⟩
      exact Finset.mem_powersetCard.mpr
        ⟨Finset.erase_subset_erase v hSE, by rw [Finset.card_erase_of_mem hvS, hScard]⟩
    · rw [← Finset.insert_erase (Finset.mem_filter.mp hS₁).2,
        ← Finset.insert_erase (Finset.mem_filter.mp hS₂).2, h]
    · rcases Finset.mem_powersetCard.mp hT with ⟨hTE, hTcard⟩
      have hvT : v ∉ T := fun h ↦ (Finset.notMem_erase v E) (hTE h)
      refine ⟨insert v T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.insert_subset_iff.mpr ⟨hv, hTE.trans (Finset.erase_subset v E)⟩,
          by rw [Finset.card_insert_of_notMem hvT, hTcard]; omega⟩,
        Finset.mem_insert_self v T⟩, Finset.erase_insert hvT⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hv]

private lemma sum_coverCount_mem_eq {a b m : ℕ} (ha : 1 ≤ a)
    {C : Multiset (Finset (Fin m))} (hC : IsPacking a b m C) (v : Fin m) :
    ∑ S ∈ ((Finset.univ : Finset (Fin m)).powersetCard a).filter (fun S ↦ v ∈ S),
        coverCount C S = a * (C.filter fun E ↦ v ∈ E).card := by
  have hswap : ∀ M : Multiset (Finset (Fin m)),
      ∑ S ∈ ((Finset.univ : Finset (Fin m)).powersetCard a).filter (fun S ↦ v ∈ S),
        coverCount M S = (M.map fun E ↦ ((E.powersetCard a).filter fun S ↦ v ∈ S).card).sum := by
    intro M
    induction M using Multiset.induction_on with
    | empty => simp [coverCount_def]
    | cons E M ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ← ih]
      have hstep :
          ∑ S ∈ ((Finset.univ : Finset (Fin m)).powersetCard a).filter (fun S ↦ v ∈ S),
            coverCount (E ::ₘ M) S =
          (∑ S ∈ ((Finset.univ : Finset (Fin m)).powersetCard a).filter (fun S ↦ v ∈ S),
            if S ⊆ E then 1 else 0) +
          ∑ S ∈ ((Finset.univ : Finset (Fin m)).powersetCard a).filter (fun S ↦ v ∈ S),
            coverCount M S := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [coverCount_def, coverCount_def, Multiset.filter_cons]
          split_ifs <;> simp [Nat.add_comm]
      rw [hstep]; congr 1; rw [← Finset.card_filter]; congr 1; ext S
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]; tauto
  rw [hswap C]; rw [isPacking_iff] at hC
  have hmap : C.map (fun E ↦ ((E.powersetCard a).filter fun S ↦ v ∈ S).card) =
      C.map (fun E ↦ if v ∈ E then a else 0) := by
    refine Multiset.map_congr rfl fun E hE ↦ ?_
    by_cases hv : v ∈ E
    · simp only [hv, ↓reduceIte, card_powersetCard_filter_mem ha E hv, hC.1 E hE,
        Nat.add_sub_cancel]
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      exact Nat.choose_succ_self_right a'
    · simp only [hv, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun S hS hvS ↦ hv ((Finset.mem_powersetCard.mp hS).1 hvS)
  rw [hmap]; clear hmap hswap hC
  induction C using Multiset.induction_on with
  | empty => simp
  | cons E M ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons, ih]
    split_ifs <;> simp; ring

private lemma card_powersetCard_filter_mem_pair {m a : ℕ} (ha : 2 ≤ a) (E : Finset (Fin m))
    {u v : Fin m} (hu : u ∈ E) (hv : v ∈ E) (huv : u ≠ v) :
    ((E.powersetCard a).filter fun S ↦ u ∈ S ∧ v ∈ S).card = (E.card - 2).choose (a - 2) := by
  have hbij : ((E.powersetCard a).filter fun S ↦ u ∈ S ∧ v ∈ S).card =
      (((E.erase u).erase v).powersetCard (a - 2)).card := by
    refine Finset.card_bij (fun S _ ↦ (S.erase u).erase v)
      (fun S hS ↦ ?_) (fun S₁ hS₁ S₂ hS₂ h ↦ ?_) (fun T hT ↦ ?_)
    · rcases Finset.mem_filter.mp hS with ⟨hSp, huS, hvS⟩
      rcases Finset.mem_powersetCard.mp hSp with ⟨hSE, hScard⟩
      have hvSu : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hvS⟩
      refine Finset.mem_powersetCard.mpr
        ⟨Finset.erase_subset_erase v (Finset.erase_subset_erase u hSE), ?_⟩
      rw [Finset.card_erase_of_mem hvSu, Finset.card_erase_of_mem huS, hScard]; omega
    · rcases Finset.mem_filter.mp hS₁ with ⟨_, hu₁, hv₁⟩
      rcases Finset.mem_filter.mp hS₂ with ⟨_, hu₂, hv₂⟩
      have h1 : S₁.erase u = S₂.erase u := by
        rw [← Finset.insert_erase (Finset.mem_erase.mpr ⟨huv.symm, hv₁⟩),
          ← Finset.insert_erase (Finset.mem_erase.mpr ⟨huv.symm, hv₂⟩), h]
      rw [← Finset.insert_erase hu₁, ← Finset.insert_erase hu₂, h1]
    · rcases Finset.mem_powersetCard.mp hT with ⟨hTE, hTcard⟩
      have hvT : v ∉ T := fun h ↦ (Finset.notMem_erase v (E.erase u)) (hTE h)
      have huT : u ∉ T := fun h ↦ (Finset.notMem_erase u E) ((Finset.erase_subset v _) (hTE h))
      have hu_ins : u ∉ insert v T := fun h ↦
        (Finset.mem_insert.mp h).elim huv huT
      have hsub : insert u (insert v T) ⊆ E := Finset.insert_subset_iff.mpr
        ⟨hu, Finset.insert_subset_iff.mpr
          ⟨hv, hTE.trans ((Finset.erase_subset v _).trans (Finset.erase_subset u E))⟩⟩
      have hcard : (insert u (insert v T)).card = a := by
        rw [Finset.card_insert_of_notMem hu_ins, Finset.card_insert_of_notMem hvT, hTcard]; omega
      refine ⟨insert u (insert v T), Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩,
          Finset.mem_insert_self u _, Finset.mem_insert_of_mem (Finset.mem_insert_self v T)⟩, ?_⟩
      rw [Finset.erase_insert hu_ins, Finset.erase_insert hvT]
  rw [hbij, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hv⟩),
    Finset.card_erase_of_mem hu, Nat.sub_sub]

private lemma sum_coverCount_mem_pair_eq {a b m : ℕ} (ha : 2 ≤ a)
    {C : Multiset (Finset (Fin m))} (hC : IsPacking a b m C) {u v : Fin m} (huv : u ≠ v) :
    ∑ S ∈ ((univ : Finset (Fin m)).powersetCard a).filter (fun S ↦ u ∈ S ∧ v ∈ S),
        coverCount C S = (a - 1) * (C.filter fun E ↦ u ∈ E ∧ v ∈ E).card := by
  have hswap : ∀ M : Multiset (Finset (Fin m)),
      ∑ S ∈ ((univ : Finset (Fin m)).powersetCard a).filter (fun S ↦ u ∈ S ∧ v ∈ S),
        coverCount M S =
      (M.map fun E ↦ ((E.powersetCard a).filter fun S ↦ u ∈ S ∧ v ∈ S).card).sum := by
    intro M
    induction M using Multiset.induction_on with
    | empty => simp [coverCount_def]
    | cons E M ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ← ih]
      have hstep :
          ∑ S ∈ ((univ : Finset (Fin m)).powersetCard a).filter (fun S ↦ u ∈ S ∧ v ∈ S),
            coverCount (E ::ₘ M) S =
          (∑ S ∈ ((univ : Finset (Fin m)).powersetCard a).filter
              (fun S ↦ u ∈ S ∧ v ∈ S), if S ⊆ E then 1 else 0) +
          ∑ S ∈ ((univ : Finset (Fin m)).powersetCard a).filter (fun S ↦ u ∈ S ∧ v ∈ S),
            coverCount M S := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [coverCount_def, coverCount_def,
            Multiset.filter_cons]; split_ifs <;> simp [Nat.add_comm]
      rw [hstep]; congr 1; rw [← Finset.card_filter]; congr 1; ext S
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]; tauto
  rw [hswap C]; rw [isPacking_iff] at hC
  have hmap : C.map (fun E ↦ ((E.powersetCard a).filter fun S ↦ u ∈ S ∧ v ∈ S).card) =
      C.map (fun E ↦ if u ∈ E ∧ v ∈ E then a - 1 else 0) := by
    refine Multiset.map_congr rfl fun E hE ↦ ?_
    by_cases huvE : u ∈ E ∧ v ∈ E
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd huvE h),
        card_powersetCard_filter_mem_pair ha E huvE.1 huvE.2 huv, hC.1 E hE]
      have hsub : a + 1 - 2 = (a - 2) + 1 := by omega
      rw [hsub, Nat.choose_succ_self_right]; omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h huvE),
        Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun S hS hmem ↦ huvE
        ⟨(Finset.mem_powersetCard.mp hS).1 hmem.1, (Finset.mem_powersetCard.mp hS).1 hmem.2⟩
  rw [hmap]; clear hmap hswap hC
  induction C using Multiset.induction_on with
  | empty => simp
  | cons E M ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons, ih]; split_ifs <;> simp; ring

private lemma sum_sq_eq_sum_sq_add_offdiag {α : Type*} [DecidableEq α]
    (S : Finset α) (x : α → ℚ) :
    (∑ v ∈ S, x v) ^ 2 = (∑ u ∈ S, x u ^ 2) + ∑ u ∈ S, ∑ v ∈ S.erase u, x u * x v := by
  rw [sq, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ hu, sq]

private lemma quadratic_form_contradiction {a m : ℕ} (ha3 : 3 ≤ a) (hmgt : a + 1 ≤ m)
    (rem : Finset (Fin m) → ℕ) {R c₁ c₂ : ℕ} (hRlt : R < a - 1)
    (hsum_rem : ∑ S ∈ (univ : Finset (Fin m)).powersetCard a, rem S ≤ R)
    (hc_lt : c₂ < c₁)
    (hd₁ : ∀ u : Fin m,
      ∑ S ∈ ((univ : Finset (Fin m)).powersetCard a).filter (fun S ↦ u ∈ S), rem S = c₁)
    (hd₂ : ∀ u v : Fin m, u ≠ v →
      ∑ S ∈ ((univ : Finset (Fin m)).powersetCard a).filter (fun S ↦ u ∈ S ∧ v ∈ S),
        rem S = c₂) : False := by
  let U : Finset (Finset (Fin m)) :=
    ((univ : Finset (Fin m)).powersetCard a).filter fun S ↦ 0 < rem S
  have hU_card : U.card ≤ R := by
    calc U.card = ∑ _S ∈ U, 1 := by simp
      _ ≤ ∑ S ∈ U, rem S := Finset.sum_le_sum fun S hS ↦ (Finset.mem_filter.mp hS).2
      _ ≤ ∑ S ∈ (univ : Finset (Fin m)).powersetCard a, rem S :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ R := hsum_rem
  let L : (Fin m → ℚ) →ₗ[ℚ] (Fin 1 ⊕ U → ℚ) :=
    { toFun := fun x ↦ Sum.elim (fun _ ↦ ∑ v : Fin m, x v) (fun S ↦ ∑ v ∈ S.1, x v)
      map_add' := fun x y ↦ by ext p; rcases p with _ | S <;> simp [Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by ext p; rcases p with _ | S <;> simp [Finset.mul_sum] }
  have hfinrank : Module.finrank ℚ (Fin 1 ⊕ U → ℚ) < Module.finrank ℚ (Fin m → ℚ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe]; omega
  obtain ⟨x, hxker, hx0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt hfinrank)
  have hLx : L x = 0 := LinearMap.mem_ker.mp hxker
  have hsum_x : ∑ v : Fin m, x v = 0 := congr_fun hLx (Sum.inl 0)
  have hS_x : ∀ S ∈ U, ∑ v ∈ S, x v = 0 := fun S hS ↦ congr_fun hLx (Sum.inr ⟨S, hS⟩)
  let P := (univ : Finset (Fin m)).powersetCard a
  have hQ0 : ∑ S ∈ P, (rem S : ℚ) * (∑ v ∈ S, x v) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    by_cases hpos : 0 < rem S
    · rw [hS_x S (Finset.mem_filter.mpr ⟨hS, hpos⟩)]; ring
    · have h0 : rem S = 0 := by omega
      rw [h0]; simp
  have hQ_split : ∑ S ∈ P, (rem S : ℚ) * (∑ v ∈ S, x v) ^ 2 =
      (∑ S ∈ P, ∑ u ∈ S, (rem S : ℚ) * x u ^ 2) +
        ∑ S ∈ P, ∑ u ∈ S, ∑ v ∈ S.erase u, (rem S : ℚ) * (x u * x v) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [sum_sq_eq_sum_sq_add_offdiag S x, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun u _ ↦ Finset.mul_sum _ _ _
  have hQ1 : ∑ S ∈ P, ∑ u ∈ S, (rem S : ℚ) * x u ^ 2 = (c₁ : ℚ) * ∑ u : Fin m, x u ^ 2 := by
    have hstep : ∑ S ∈ P, ∑ u ∈ S, (rem S : ℚ) * x u ^ 2 =
        ∑ S ∈ P, ∑ u : Fin m, if u ∈ S then (rem S : ℚ) * x u ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [← Finset.sum_filter, show univ.filter (fun u : Fin m ↦ u ∈ S) = S by ext u; simp]
    rw [hstep, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hfilt : ∑ S ∈ P, (if u ∈ S then (rem S : ℚ) * x u ^ 2 else 0) =
        (∑ S ∈ P.filter (fun S ↦ u ∈ S), (rem S : ℚ)) * x u ^ 2 := by
      rw [Finset.sum_filter, Finset.sum_mul]
      exact Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> ring
    rw [hfilt, ← Nat.cast_sum, hd₁ u]
  have hQ2 : ∑ S ∈ P, ∑ u ∈ S, ∑ v ∈ S.erase u, (rem S : ℚ) * (x u * x v) =
      (c₂ : ℚ) * ∑ u : Fin m, ∑ v ∈ univ.erase u, x u * x v := by
    have hstep : ∑ S ∈ P, ∑ u ∈ S, ∑ v ∈ S.erase u, (rem S : ℚ) * (x u * x v) =
        ∑ S ∈ P, ∑ u : Fin m, ∑ v ∈ univ.erase u,
          if u ∈ S ∧ v ∈ S then (rem S : ℚ) * (x u * x v) else 0 := by
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      trans ∑ u : Fin m, if u ∈ S then ∑ v ∈ S.erase u, (rem S : ℚ) * (x u * x v) else 0
      · rw [← Finset.sum_filter, show univ.filter (fun u : Fin m ↦ u ∈ S) = S by ext u; simp]
      · refine Finset.sum_congr rfl fun u _ ↦ ?_
        by_cases hu : u ∈ S
        · simp only [hu, true_and, ↓reduceIte, ← Finset.sum_filter]
          rw [show (univ.erase u).filter (fun v : Fin m ↦ v ∈ S) = S.erase u by
            ext v; simp [and_comm]]
        · simp [hu]
    rw [hstep, Finset.sum_comm]
    trans ∑ u : Fin m, ∑ v ∈ univ.erase u,
        (∑ S ∈ P.filter (fun S ↦ u ∈ S ∧ v ∈ S), (rem S : ℚ)) * (x u * x v)
    · refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_; rw [Finset.sum_filter, Finset.sum_mul]
      exact Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> ring
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [← Nat.cast_sum, hd₂ u v (Finset.mem_erase.mp hv).1.symm]
  have hoff : ∑ u : Fin m, ∑ v ∈ univ.erase u, x u * x v = - ∑ u : Fin m, x u ^ 2 := by
    have hsq := sum_sq_eq_sum_sq_add_offdiag (univ : Finset (Fin m)) x
    rw [hsum_x] at hsq; linarith
  have hsum_sq_pos : 0 < ∑ u : Fin m, x u ^ 2 := by
    obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hx0
    have hpos : 0 < x u₀ ^ 2 := sq_pos_of_ne_zero hu₀
    have hle : x u₀ ^ 2 ≤ ∑ u : Fin m, x u ^ 2 :=
      Finset.single_le_sum (fun u _ ↦ sq_nonneg (x u)) (Finset.mem_univ u₀)
    linarith
  have hprod_pos : 0 < ((c₁ : ℚ) - (c₂ : ℚ)) * ∑ u : Fin m, x u ^ 2 :=
    mul_pos (by have : (c₂ : ℚ) < c₁ := Nat.cast_lt.mpr hc_lt; linarith) hsum_sq_pos
  rw [hQ1, hQ2, hoff] at hQ_split; linarith

/-- **Theorem 2.2** (Roman, `thm:packlimit`, `main.tex:90-96`, imperfect-packing `(a - 1)` shift):
whenever `1 ≤ a ≤ m`, `1 ≤ b`, `(a + 1) * T_{a,b}(m) < (b - 1) * C(m, a)`, and
`(b - 1) * C(m, a) - a * T_{a,b}(m) - (a - 1) ≤ n`, `z_{a,b}(m, n)` equals `romanBound` at
`p = a` or `p = a - 1`. -/
theorem roman_equality_imperfect {a b m n : ℕ} (ha : 1 ≤ a) (ham : a ≤ m) (hb : 1 ≤ b)
    (himp : (a + 1) * packingNumber a b m < (b - 1) * m.choose a)
    (hn : (b - 1) * m.choose a - a * packingNumber a b m - (a - 1) ≤ n) :
    zarankiewiczMatrix a b m n = romanBound a b m n a ∨
      zarankiewiczMatrix a b m n = romanBound a b m n (a - 1) := by
  have hTn : packingNumber a b m ≤ n := by
    set T := packingNumber a b m; set M := (b - 1) * m.choose a; set R := M - (a + 1) * T
    have hRpos : 1 ≤ R := by omega
    by_cases hRge : a - 1 ≤ R
    · have : (a + 1) * T = a * T + T := by ring
      omega
    have ha3 : 3 ≤ a := by omega
    by_cases hmeq : m = a
    · have hT0 : T = 0 := by
        rcases exists_optimal_packing a b m with ⟨C, hC, hCcard⟩
        change C.card = T at hCcard; rw [isPacking_iff] at hC
        have hC0 : C = 0 := Multiset.eq_zero_of_forall_notMem fun E hE ↦ by
          have hle := Finset.card_le_univ E; rw [Fintype.card_fin, hC.1 E hE] at hle; omega
        rw [← hCcard, hC0, Multiset.card_zero]
      omega
    have hmgt : a + 1 ≤ m := by omega
    exfalso
    rcases exists_optimal_packing a b m with ⟨C, hC, hCcard⟩
    change C.card = T at hCcard
    let rem : Finset (Fin m) → ℕ := fun S ↦ (b - 1) - coverCount C S
    have hsum_rem : ∑ S ∈ (univ : Finset (Fin m)).powersetCard a, rem S = R := by
      have hadd : (∑ S ∈ (univ : Finset (Fin m)).powersetCard a, rem S) +
          (∑ S ∈ (univ : Finset (Fin m)).powersetCard a, coverCount C S) = M := by
        rw [← Finset.sum_add_distrib]
        have hconst : ∑ S ∈ (univ : Finset (Fin m)).powersetCard a, (rem S + coverCount C S) =
            ∑ _S ∈ (univ : Finset (Fin m)).powersetCard a, (b - 1) := by
          refine Finset.sum_congr rfl fun S hS ↦ ?_
          have := coverCount_le_of_isPacking hC (Finset.mem_powersetCard.mp hS).2
          dsimp only [rem]; omega
        rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, smul_eq_mul,
          mul_comm]
      rw [sum_coverCount_eq_mul_card hC, hCcard] at hadd; omega
    let d₁ : Fin m → ℕ := fun v ↦
      ∑ S ∈ ((univ : Finset (Fin m)).powersetCard a).filter (fun S ↦ v ∈ S), rem S
    have hd₁_le : ∀ v : Fin m, d₁ v ≤ R := fun v ↦
      (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans hsum_rem.le
    have hd₁_mod : ∀ v : Fin m,
        d₁ v + a * (C.filter fun E ↦ v ∈ E).card = (b - 1) * (m - 1).choose (a - 1) := fun v ↦ by
      rw [← sum_coverCount_mem_eq ha hC v, ← Finset.sum_add_distrib]
      have hconst :
          ∑ S ∈ ((univ : Finset (Fin m)).powersetCard a).filter (fun S ↦ v ∈ S),
            (rem S + coverCount C S) =
          ∑ _S ∈ ((univ : Finset (Fin m)).powersetCard a).filter (fun S ↦ v ∈ S), (b - 1) := by
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        have hScard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
        have := coverCount_le_of_isPacking hC hScard; dsimp only [rem]; omega
      rw [hconst, Finset.sum_const, card_powersetCard_filter_mem ha univ (Finset.mem_univ v),
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    have hd₁_eq : ∀ v₁ v₂ : Fin m, d₁ v₁ = d₁ v₂ := fun v₁ v₂ ↦ by
      have h1 := hd₁_mod v₁; have h2 := hd₁_mod v₂
      have h1lt : d₁ v₁ < a := by have := hd₁_le v₁; omega
      have h2lt : d₁ v₂ < a := by have := hd₁_le v₂; omega
      have hm1 : (d₁ v₁ + a * (C.filter fun E ↦ v₁ ∈ E).card) % a = d₁ v₁ := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1lt]
      have hm2 : (d₁ v₂ + a * (C.filter fun E ↦ v₂ ∈ E).card) % a = d₁ v₂ := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2lt]
      rw [← hm1, ← hm2, h1, h2]
    have hsum_d₁ : ∑ v : Fin m, d₁ v = a * R := by
      rw [← hsum_rem, Finset.mul_sum]
      trans ∑ v : Fin m, ∑ S ∈ (univ : Finset (Fin m)).powersetCard a,
          if v ∈ S then rem S else 0
      · exact Finset.sum_congr rfl fun v _ ↦ by dsimp only [d₁]; rw [Finset.sum_filter]
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun S hS ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
          show univ.filter (fun v : Fin m ↦ v ∈ S) = S by ext v; simp,
          (Finset.mem_powersetCard.mp hS).2]
    let v₀ : Fin m := ⟨0, by omega⟩
    let c₁ := d₁ v₀
    have hmc₁ : m * c₁ = a * R := by
      have : ∑ v : Fin m, d₁ v = m * c₁ := by
        rw [Finset.sum_congr rfl fun v _ ↦ hd₁_eq v v₀, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]
      omega
    have hc₁_pos : 1 ≤ c₁ := by
      have hmul_pos : 0 < m * c₁ := by have := Nat.mul_pos (by omega : 0 < a) hRpos; omega
      exact Nat.pos_iff_ne_zero.mpr fun h0 ↦ by rw [h0, mul_zero] at hmul_pos; omega
    let d₂ : Fin m → Fin m → ℕ := fun u v ↦
      ∑ S ∈ ((univ : Finset (Fin m)).powersetCard a).filter (fun S ↦ u ∈ S ∧ v ∈ S), rem S
    have hd₂_le : ∀ u v : Fin m, d₂ u v ≤ R := fun u v ↦
      (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans hsum_rem.le
    have hd₂_mod : ∀ {u v : Fin m}, u ≠ v →
        d₂ u v + (a - 1) * (C.filter fun E ↦ u ∈ E ∧ v ∈ E).card =
          (b - 1) * (m - 2).choose (a - 2) := fun {u v} huv ↦ by
      rw [← sum_coverCount_mem_pair_eq (by omega) hC huv, ← Finset.sum_add_distrib]
      have hconst :
          ∑ S ∈ ((univ : Finset (Fin m)).powersetCard a).filter (fun S ↦ u ∈ S ∧ v ∈ S),
            (rem S + coverCount C S) =
          ∑ _S ∈ ((univ : Finset (Fin m)).powersetCard a).filter (fun S ↦ u ∈ S ∧ v ∈ S),
            (b - 1) := by
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        have hScard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
        have := coverCount_le_of_isPacking hC hScard; dsimp only [rem]; omega
      rw [hconst, Finset.sum_const, card_powersetCard_filter_mem_pair (by omega) univ
        (Finset.mem_univ u) (Finset.mem_univ v) huv, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_comm]
    have hd₂_eq : ∀ {u₁ v₁ u₂ v₂ : Fin m}, u₁ ≠ v₁ → u₂ ≠ v₂ → d₂ u₁ v₁ = d₂ u₂ v₂ :=
      fun {u₁ v₁ u₂ v₂} h12 h34 ↦ by
        have h1 := hd₂_mod h12; have h2 := hd₂_mod h34
        have h1lt : d₂ u₁ v₁ < a - 1 := by have := hd₂_le u₁ v₁; omega
        have h2lt : d₂ u₂ v₂ < a - 1 := by have := hd₂_le u₂ v₂; omega
        have hm1 : (d₂ u₁ v₁ + (a - 1) * (C.filter fun E ↦ u₁ ∈ E ∧ v₁ ∈ E).card) % (a - 1) =
            d₂ u₁ v₁ := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1lt]
        have hm2 : (d₂ u₂ v₂ + (a - 1) * (C.filter fun E ↦ u₂ ∈ E ∧ v₂ ∈ E).card) % (a - 1) =
            d₂ u₂ v₂ := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2lt]
        rw [← hm1, ← hm2, h1, h2]
    let v₁ : Fin m := ⟨1, by omega⟩
    have hv₀₁ : v₀ ≠ v₁ := fun h ↦ by have := congr_arg Fin.val h; simp [v₀, v₁] at this
    let c₂ := d₂ v₀ v₁
    have hd₂_const : ∀ u v : Fin m, u ≠ v → d₂ u v = c₂ := fun u v huv ↦ hd₂_eq huv hv₀₁
    have hdc_eq : (m - 1) * c₂ = (a - 1) * c₁ := by
      have hdouble : ∑ v ∈ univ.erase v₀, d₂ v₀ v = (a - 1) * d₁ v₀ := by
        have hrewrite : ∑ v ∈ univ.erase v₀, d₂ v₀ v =
            ∑ v ∈ univ.erase v₀,
              ∑ S ∈ ((univ : Finset (Fin m)).powersetCard a).filter (fun S ↦ v₀ ∈ S),
                if v ∈ S then rem S else 0 := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          dsimp only [d₂]; rw [← Finset.sum_filter, Finset.filter_filter]
        rw [hrewrite, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        have hSmem := Finset.mem_filter.mp hS
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
          show (univ.erase v₀).filter (fun v : Fin m ↦ v ∈ S) = S.erase v₀ by
            ext v; simp [and_comm],
          Finset.card_erase_of_mem hSmem.2, (Finset.mem_powersetCard.mp hSmem.1).2]
      have hlhs : ∑ v ∈ univ.erase v₀, d₂ v₀ v = (m - 1) * c₂ := by
        rw [Finset.sum_congr rfl fun v hv ↦ hd₂_const v₀ v (Finset.mem_erase.mp hv).1.symm,
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v₀),
          Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      dsimp only [c₁]; omega
    have hc_lt : c₂ < c₁ := by
      by_contra hge; push Not at hge
      have h1 : (m - 1) * c₁ ≤ (m - 1) * c₂ := Nat.mul_le_mul_left _ hge
      have h2 : (a - 1) * c₁ < (m - 1) * c₁ := Nat.mul_lt_mul_of_pos_right (by omega) hc₁_pos
      omega
    exact quadratic_form_contradiction ha3 hmgt rem (by omega) hsum_rem.le hc_lt
      (fun u ↦ hd₁_eq u v₀) hd₂_const
  exact roman_equality_of_bounds ha ham hb hTn (by omega)

/-- **Theorem 2.3** (`thm:tbound`, `main.tex:154-158`): incidence-counting upper bound on the
subset packing number `T_{a,b}(m)`. -/
theorem packingNumber_upper_bound {a b m : ℕ} (ha : 1 ≤ a) :
    packingNumber a b m ≤ (m * (((b - 1) * (m - 1).choose (a - 1)) / a)) / (a + 1) := by
  rw [packingNumber_le_iff]
  intro C hC
  have hdeg_le : ∀ v : Fin m, (C.filter fun E ↦ v ∈ E).card ≤
      ((b - 1) * (m - 1).choose (a - 1)) / a := fun v ↦ by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < a), mul_comm, ← sum_coverCount_mem_eq ha hC v]
    calc
      _ ≤ ∑ _S ∈ ((Finset.univ : Finset (Fin m)).powersetCard a).filter (fun S ↦ v ∈ S), (b - 1) :=
        Finset.sum_le_sum fun S hS ↦
          coverCount_le_of_isPacking hC (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
      _ = (b - 1) * (m - 1).choose (a - 1) := by
        rw [Finset.sum_const, card_powersetCard_filter_mem ha Finset.univ (Finset.mem_univ v),
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  have hinc : ∑ v : Fin m, (C.filter fun E ↦ v ∈ E).card = (a + 1) * C.card := by
    have hswap : ∀ M : Multiset (Finset (Fin m)),
        ∑ v : Fin m, (M.filter fun E ↦ v ∈ E).card = (M.map Finset.card).sum := fun M ↦ by
      induction M using Multiset.induction_on with
      | empty => simp
      | cons E M ih =>
        rw [Multiset.map_cons, Multiset.sum_cons, ← ih]
        have hstep : ∑ v : Fin m, ((E ::ₘ M).filter fun F ↦ v ∈ F).card =
            (∑ v : Fin m, if v ∈ E then 1 else 0) + ∑ v : Fin m, (M.filter fun F ↦ v ∈ F).card := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by
            rw [Multiset.filter_cons]; split_ifs <;> simp [Nat.add_comm]
        rw [hstep]; congr 1; rw [← Finset.card_filter]
        have : Finset.univ.filter (fun v : Fin m ↦ v ∈ E) = E := by ext v; simp
        rw [this]
    rw [hswap C]; rw [isPacking_iff] at hC
    rw [Multiset.map_congr rfl hC.1, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul,
      mul_comm]
  rw [Nat.le_div_iff_mul_le (Nat.succ_pos a), mul_comm, ← hinc]
  exact (Finset.sum_le_sum fun v _ ↦ hdeg_le v).trans (by simp)

/-- **Theorem 2.3** (`thm:tbound`, `main.tex:154-158`, rational-floor form): incidence-counting
upper bound on `T_{a,b}(m)`. -/
theorem packingNumber_upper_bound_rat {a b m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    packingNumber a b m ≤
      ⌊((m : ℚ) / (a + 1 : ℚ)) *
        (⌊((b - 1 : ℚ) / (a : ℚ)) * ((m - 1).choose (a - 1) : ℚ)⌋₊ : ℚ)⌋₊ := by
  set k := ((b - 1) * (m - 1).choose (a - 1)) / a
  have hinner : ⌊((b - 1 : ℚ) / (a : ℚ)) * ((m - 1).choose (a - 1) : ℚ)⌋₊ = k := by
    change ⌊((b - 1 : ℚ) / (a : ℚ)) * ((m - 1).choose (a - 1) : ℚ)⌋₊ =
      ((b - 1) * (m - 1).choose (a - 1)) / a
    rw [← natFloor_div_rat_eq ((b - 1) * (m - 1).choose (a - 1)) a]
    congr 1; push_cast; rw [Nat.cast_sub hb]; ring
  rw [hinner]
  have houter : ⌊((m : ℚ) / (a + 1 : ℚ)) * (k : ℚ)⌋₊ = (m * k) / (a + 1) := by
    rw [← natFloor_div_rat_eq (m * k) (a + 1)]
    congr 1; push_cast; ring
  rw [houter]
  exact packingNumber_upper_bound ha

/-! ### 8. Counterexample Witnesses for the Quoted Formula for `T_{2,b}(m)` -/

/-- Exact packing number `T_{2,5}(4) = 8`, witnessing that the quoted formula
`⌊((b - 1) / 3) * C(m, 2)⌋ - [m ≡ 5 mod 6 ∨ b ≡ 5 mod 6]` (which yields `7`) fails at
`(m, b) = (4, 5)`. -/
theorem packingNumber_2_5_4_eq_8 : packingNumber 2 5 4 = 8 := by
  apply le_antisymm
  · have h := mul_packingNumber_le 2 5 4
    have hch : (4 : ℕ).choose 2 = 6 := by decide
    rw [hch] at h; omega
  · let C : Multiset (Finset (Fin 4)) :=
      ((Finset.univ : Finset (Fin 4)).powersetCard 3).val +
        ((Finset.univ : Finset (Fin 4)).powersetCard 3).val
    have hCpack : IsPacking 2 5 4 C := by
      rw [isPacking_iff]
      refine ⟨fun E hE ↦ ?_, fun S hS ↦ ?_⟩
      · rcases Multiset.mem_add.mp hE with h | h <;>
          exact (Finset.mem_powersetCard.mp (Finset.mem_def.mpr h)).2
      · rw [coverCount_def]
        have hdec : ∀ S : Finset (Fin 4), S.card = 2 →
            (((Finset.univ : Finset (Fin 4)).powersetCard 3).filter fun E ↦ S ⊆ E).card ≤ 2 := by
          decide
        have hle := hdec S hS
        have hfilt : (C.filter fun E ↦ S ⊆ E).card =
            2 * (((Finset.univ : Finset (Fin 4)).powersetCard 3).filter fun E ↦ S ⊆ E).card := by
          simp only [C, Multiset.filter_add, Multiset.card_add]
          rw [← Finset.card_val, Finset.filter_val]; ring
        omega
    have hcard : C.card = 8 := by
      simp only [C, Multiset.card_add, Finset.card_val, Finset.card_powersetCard, Finset.card_fin]
      decide
    rw [← hcard]; exact card_le_packingNumber_of_isPacking hCpack

/-- Exact packing number `T_{2,3}(5) = 6`, witnessing that the quoted formula
`⌊((b - 1) / 3) * C(m, 2)⌋ - [m ≡ 5 mod 6 ∨ b ≡ 5 mod 6]` (which yields `5`) fails at
`(m, b) = (5, 3)`. -/
theorem packingNumber_2_3_5_eq_6 : packingNumber 2 3 5 = 6 := by
  apply le_antisymm
  · have h := mul_packingNumber_le 2 3 5
    have hch : (5 : ℕ).choose 2 = 10 := by decide
    rw [hch] at h; omega
  · let blocks : List (Finset (Fin 5)) :=
      [{0, 1, 3}, {1, 2, 3}, {0, 2, 3}, {0, 1, 4}, {1, 2, 4}, {0, 2, 4}]
    let C : Multiset (Finset (Fin 5)) := Multiset.ofList blocks
    have hCpack : IsPacking 2 3 5 C := by
      rw [isPacking_iff]
      refine ⟨fun E hE ↦ ?_, fun S hS ↦ ?_⟩
      · have hE' : E ∈ blocks := hE; revert E hE'; decide
      · rw [coverCount_def]
        have hdec : ∀ S : Finset (Fin 5), S.card = 2 →
            (blocks.filter fun E ↦ decide (S ⊆ E)).length ≤ 2 := by decide
        have hfilt : (C.filter fun E ↦ S ⊆ E).card =
            (blocks.filter fun E ↦ decide (S ⊆ E)).length := by simp [C]
        rw [hfilt]; exact hdec S hS
    have hcard : C.card = 6 := by decide
    rw [← hcard]; exact card_le_packingNumber_of_isPacking hCpack

end Papers.arxiv_2203_02283
