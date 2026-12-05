module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jungtaek Oh, "Run and Frequency quotas for
   q-binary trials", arXiv:2206.13053, https://arxiv.org/abs/2206.13053v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_13053.CompositionSums

/-!
# Section 6 Weak-Composition Cell Sums `U_q` and `V_q`

Cell-weighted $q$-sums over bounded weak compositions and exact `List Bool` longest-run bridges
under standard Lean axioms for Section 6 of Jungtaek Oh, *"Run and Frequency quotas for $q$-binary
trials"* (`arXiv:2206.13053v1`).

## Main declarations

* `weakCellExp`, `U_q`, `V_q`: cell-weighted $q$-sums over weak compositions into $r$ parts $\le k$.
* `U_q_rec`, `V_q_rec`, `U_q_counterexample_printed_lemma_6_1`: exact step recurrences and
  boundary-condition counterexample.
* `sum_words_longestRun_eq_U_q`, `sum_words_longestRun_le_V_q`: `List Bool` longest-run bridges.

## Source correspondence

* `q-sooner_and_laterf_combine_2022-12-03.tex`
  (`arXiv:2206.13053v1`): Section 6.1 (`U_q`, lines 7037–7117) and
  Section 6.2 (`V_q`, lines 7305–7367).

## Formalization Notes

* `\label{lemma3.1-n}` (line 7087 of `arXiv:2206.13053v1`) imposes $r < s$ on the recursive branch
  of $U_q^k(r, s, t)$, omitting valid weak compositions with zero cells (`0 ≤ s` suffices);
  witnessed by `U_q_counterexample_printed_lemma_6_1`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2206_13053

open Combinatorics

/-- Cell-weighted `(0, 1)`-pair exponent `∑ j < x.length, j * x[j]` on weak compositions. -/
def weakCellExp (x : List ℕ) : ℕ :=
  ∑ j ∈ Finset.range x.length, j * x.getD j 0

theorem weakCellExp_def (x : List ℕ) :
    weakCellExp x = ∑ j ∈ Finset.range x.length, j * x.getD j 0 := rfl

@[simp] theorem weakCellExp_nil : weakCellExp [] = 0 := by simp [weakCellExp]
@[simp] theorem weakCellExp_singleton (a : ℕ) : weakCellExp [a] = 0 := by simp [weakCellExp]

theorem weakCellExp_concat (x : List ℕ) (a : ℕ) :
    weakCellExp (x.concat a) = weakCellExp x + x.length * a := by
  rw [weakCellExp, List.length_concat, Finset.sum_range_succ,
    show (x.concat a).getD x.length 0 = a by
      simp [List.concat_eq_append, List.getD_eq_getElem?_getD]]
  congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjlt := Finset.mem_range.mp hj
  simp [List.concat_eq_append, List.getD_eq_getElem?_getD, List.getElem?_append_left hjlt]

/-- Cell-weighted `q`-sum `U_q^k(r, s, t)` over weak compositions of `s` into `r` parts `≤ k`
having exactly `t` parts equal to `k`. -/
noncomputable def U_q (q : ℝ) (k r : ℕ) (s t : ℤ) : ℝ :=
  if 1 ≤ r ∧ 0 ≤ s ∧ 0 ≤ t then
    ∑ x ∈ (weakCompositions r s.toNat).filter
        (fun x ↦ (∀ v ∈ x, v ≤ k) ∧ x.count k = t.toNat),
      q ^ weakCellExp x
  else 0

/-- Cell-weighted `q`-sum `V_q(r, s, k)` over weak compositions of `s` into `r` parts `≤ k`. -/
noncomputable def V_q (q : ℝ) (r : ℕ) (s : ℤ) (k : ℕ) : ℝ :=
  if 1 ≤ r ∧ 0 ≤ s then
    ∑ x ∈ (weakCompositions r s.toNat).filter (fun x ↦ ∀ v ∈ x, v ≤ k),
      q ^ weakCellExp x
  else 0

@[simp] theorem U_q_zero_r (q : ℝ) (k : ℕ) (s t : ℤ) : U_q q k 0 s t = 0 := by simp [U_q]
@[simp] theorem V_q_zero_r (q : ℝ) (s : ℤ) (k : ℕ) : V_q q 0 s k = 0 := by simp [V_q]

theorem U_q_of_neg (q : ℝ) (k r : ℕ) {s t : ℤ} (h : s < 0 ∨ t < 0) : U_q q k r s t = 0 := by
  rw [U_q, ite_eq_right (by omega)]

theorem V_q_of_neg (q : ℝ) (r : ℕ) {s : ℤ} (h : s < 0) (k : ℕ) : V_q q r s k = 0 := by
  rw [V_q, ite_eq_right (by omega)]

theorem U_q_one_r (q : ℝ) (k : ℕ) (s t : ℤ) :
    U_q q k 1 s t = if (s = k ∧ t = 1) ∨ (0 ≤ s ∧ s < k ∧ t = 0) then 1 else 0 := by
  by_cases hst : (s = k ∧ t = 1) ∨ (0 ≤ s ∧ s < k ∧ t = 0)
  · rw [ite_eq_left hst, U_q, ite_eq_left (by rcases hst with ⟨rfl, rfl⟩ | ⟨hs, _, rfl⟩ <;> omega),
      weakCompositions_one_left]
    have hfilt : (Finset.filter (fun x ↦ (∀ v ∈ x, v ≤ k) ∧ x.count k = t.toNat) {[s.toNat]}) =
        {[s.toNat]} := by
      rw [Finset.filter_singleton, ite_eq_left]
      rcases hst with ⟨rfl, rfl⟩ | ⟨hs, hsk, rfl⟩
      · simp
      · refine ⟨fun v hv ↦ by rw [List.mem_singleton.mp hv]; omega, ?_⟩
        simp only [List.count_singleton, beq_eq_false_iff_ne.mpr (by omega : s.toNat ≠ k),
          Int.toNat_zero]
        rfl
    rw [hfilt, Finset.sum_singleton, weakCellExp_singleton, pow_zero]
  · rw [ite_eq_right hst, U_q]
    split_ifs with hcond
    · rw [weakCompositions_one_left, Finset.filter_singleton, ite_eq_right, Finset.sum_empty]
      rintro ⟨hle, hcnt⟩
      have hmem := hle s.toNat (List.mem_singleton_self _)
      simp only [List.count_singleton] at hcnt
      split_ifs at hcnt with heq
      · rw [beq_iff_eq] at heq; exact hst (Or.inl ⟨by omega, by omega⟩)
      · rw [beq_iff_eq] at heq; exact hst (Or.inr ⟨hcond.2.1, by omega, by omega⟩)
    · rfl

theorem V_q_one_r (q : ℝ) (s : ℤ) (k : ℕ) :
    V_q q 1 s k = if 0 ≤ s ∧ s ≤ k then 1 else 0 := by
  by_cases hsk : 0 ≤ s ∧ s ≤ k
  · rw [ite_eq_left hsk, V_q, ite_eq_left ⟨le_rfl, hsk.1⟩, weakCompositions_one_left,
      Finset.filter_singleton, ite_eq_left (fun v hv ↦ by rw [List.mem_singleton.mp hv]; omega),
      Finset.sum_singleton, weakCellExp_singleton, pow_zero]
  · rw [ite_eq_right hsk, V_q]
    split_ifs with hcond
    · rw [weakCompositions_one_left, Finset.filter_singleton, ite_eq_right, Finset.sum_empty]
      intro hle; have := hle s.toNat (List.mem_singleton_self _); omega
    · rfl

private lemma sum_weak_concat {M : Type*} [AddCommMonoid M]
    (r s : ℕ) (P : List ℕ → Prop) [DecidablePred P]
    (A : Finset ℕ) (P' : ℕ → List ℕ → Prop) [∀ a, DecidablePred (P' a)]
    (hmem : ∀ a x', x'.concat a ∈ (weakCompositions (r + 1) s).filter P ↔
      a ∈ A ∧ x' ∈ (weakCompositions r (s - a)).filter (P' a))
    (f : List ℕ → M) :
    ∑ x ∈ (weakCompositions (r + 1) s).filter P, f x =
      ∑ a ∈ A, ∑ x' ∈ (weakCompositions r (s - a)).filter (P' a), f (x'.concat a) := by
  rw [← Finset.sum_sigma (s := A)
    (t := fun a ↦ (weakCompositions r (s - a)).filter (P' a)) (f := fun p ↦ f (p.2.concat p.1))]
  refine Finset.sum_bij' (fun x _ ↦ (⟨x.getLastD 0, x.dropLast⟩ : Σ _ : ℕ, List ℕ))
    (fun p _ ↦ p.2.concat p.1)
    (fun x hx ↦ ?_) (fun p hp ↦ (hmem p.1 p.2).mpr (Finset.mem_sigma.mp hp))
    (fun x hx ↦ ?_) (fun ⟨a, x'⟩ _ ↦ by simp [List.concat_eq_append]) (fun x hx ↦ ?_)
  · have hlen := (mem_weakCompositions_iff.mp (Finset.mem_filter.mp hx).1).1
    rcases List.eq_nil_or_concat x with rfl | ⟨x', a, rfl⟩
    · simp at hlen
    · have hlast : (x' ++ [a]).getLastD 0 = a := by simp
      simp only [Finset.mem_sigma, List.concat_eq_append, hlast,
        List.dropLast_append_of_ne_nil (List.cons_ne_nil a []), List.dropLast_singleton,
        List.append_nil]
      exact (hmem a x').mp (by simpa [List.concat_eq_append] using hx)
  · have hlen := (mem_weakCompositions_iff.mp (Finset.mem_filter.mp hx).1).1
    rcases List.eq_nil_or_concat x with rfl | ⟨x', a, rfl⟩
    · simp at hlen
    · simp [List.concat_eq_append]
  · have hlen := (mem_weakCompositions_iff.mp (Finset.mem_filter.mp hx).1).1
    rcases List.eq_nil_or_concat x with rfl | ⟨x', a, rfl⟩
    · simp at hlen
    · simp [List.concat_eq_append]

private lemma count_mul_le_sum (x : List ℕ) (k : ℕ) : x.count k * k ≤ x.sum := by
  induction x with
  | nil => simp
  | cons a u ih =>
    simp only [List.count_cons, List.sum_cons]
    split_ifs with ha
    · rw [beq_iff_eq] at ha; subst ha; nlinarith
    · simp; omega

private lemma sum_le_length_mul_of_le {x : List ℕ} {k : ℕ} (hle : ∀ v ∈ x, v ≤ k) :
    x.sum ≤ x.length * k := by
  induction x with
  | nil => simp
  | cons a u ih =>
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have ha := hle a List.mem_cons_self
    have hu := ih (fun v hv ↦ hle v (List.mem_cons_of_mem a hv))
    omega

private lemma weakCompositions_filter_empty_of_count_gt {r s k t : ℕ} (hk : r < t) :
    (weakCompositions r s).filter (fun x ↦ (∀ v ∈ x, v ≤ k) ∧ x.count k = t) = ∅ := by
  ext x; simp only [Finset.mem_filter, mem_weakCompositions_iff, Finset.notMem_empty, iff_false]
  rintro ⟨⟨hlen, _⟩, _, hcnt⟩
  have := List.count_le_length (a := k) (l := x)
  omega

private lemma weakCompositions_filter_empty_of_sum_lt_mul {r s k t : ℕ} (hk : s < t * k) :
    (weakCompositions r s).filter (fun x ↦ (∀ v ∈ x, v ≤ k) ∧ x.count k = t) = ∅ := by
  ext x; simp only [Finset.mem_filter, mem_weakCompositions_iff, Finset.notMem_empty, iff_false]
  rintro ⟨⟨_, hsum⟩, _, hcnt⟩
  have := count_mul_le_sum x k
  rw [hcnt] at this; omega

private lemma weakCompositions_filter_empty_of_mul_lt_sum {r s k : ℕ} (hk : r * k < s) :
    (weakCompositions r s).filter (fun x ↦ ∀ v ∈ x, v ≤ k) = ∅ := by
  ext x; simp only [Finset.mem_filter, mem_weakCompositions_iff, Finset.notMem_empty, iff_false]
  rintro ⟨⟨hlen, hsum⟩, hle⟩
  have := sum_le_length_mul_of_le hle
  rw [hlen] at this; omega

private lemma U_q_eq_zero_of_outside (q : ℝ) {k r : ℕ} {s t : ℤ}
    (h : ¬ (0 ≤ s ∧ 0 ≤ t ∧ t ≤ r ∧ t * k ≤ s ∧ s ≤ r * k)) : U_q q k r s t = 0 := by
  rw [U_q]
  split_ifs with hcond
  · have hbad : r < t.toNat ∨ s.toNat < t.toNat * k ∨ r * k < s.toNat := by
      rcases hcond with ⟨_, hs0, ht0⟩
      by_contra hnot
      push Not at hnot
      refine h ⟨hs0, ht0, by omega, ?_, ?_⟩
      · have hmul : ((t.toNat * k : ℕ) : ℤ) ≤ s.toNat := by exact_mod_cast hnot.2.1
        rw [Nat.cast_mul, Int.toNat_of_nonneg ht0, Int.toNat_of_nonneg hs0] at hmul
        exact hmul
      · have hmul : (s.toNat : ℤ) ≤ (r * k : ℕ) := by exact_mod_cast hnot.2.2
        rw [Int.toNat_of_nonneg hs0, Nat.cast_mul] at hmul
        exact hmul
    rcases hbad with h1 | h2 | h3
    · rw [weakCompositions_filter_empty_of_count_gt h1, Finset.sum_empty]
    · rw [weakCompositions_filter_empty_of_sum_lt_mul h2, Finset.sum_empty]
    · have hem : (weakCompositions r s.toNat).filter
          (fun x ↦ (∀ v ∈ x, v ≤ k) ∧ x.count k = t.toNat) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hxw, hle, _⟩
        have hmem : x ∈ (weakCompositions r s.toNat).filter (fun x ↦ ∀ v ∈ x, v ≤ k) :=
          Finset.mem_filter.mpr ⟨hxw, hle⟩
        rw [weakCompositions_filter_empty_of_mul_lt_sum h3] at hmem
        simp at hmem
      rw [hem, Finset.sum_empty]
  · rfl

private lemma V_q_eq_zero_of_outside (q : ℝ) {r : ℕ} {s : ℤ} {k : ℕ}
    (h : ¬ (0 ≤ s ∧ s ≤ r * k)) : V_q q r s k = 0 := by
  rw [V_q]
  split_ifs with hcond
  · have hk : r * k < s.toNat := by
      by_contra hle; push Not at hle
      have hmul : (s.toNat : ℤ) ≤ (r * k : ℕ) := by exact_mod_cast hle
      rw [Int.toNat_of_nonneg hcond.2, Nat.cast_mul] at hmul
      exact h ⟨hcond.2, hmul⟩
    rw [weakCompositions_filter_empty_of_mul_lt_sum hk, Finset.sum_empty]
  · rfl

/-- Repaired Lemma 6.1 (`\label{lemma3.1-n}`, dropping the extraneous condition `r < s`):
recurrence relation for `U_q`. -/
theorem U_q_rec (q : ℝ) (k r : ℕ) (s t : ℤ) :
    U_q q k r s t =
      if 1 < r ∧ t ≤ r ∧ t * k ≤ s ∧ s ≤ r * k then
        (∑ a ∈ Finset.range k, q ^ (a * (r - 1)) * U_q q k (r - 1) (s - a) t) +
          q ^ (k * (r - 1)) * U_q q k (r - 1) (s - k) (t - 1)
      else if r = 1 ∧ ((s = k ∧ t = 1) ∨ (0 ≤ s ∧ s < k ∧ t = 0)) then 1
      else 0 := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · rcases eq_or_ne r 1 with rfl | hr1
    · rw [ite_eq_right (by omega), U_q_one_r]
      split_ifs with h <;> simp_all
    · obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ r)
      have hnot1 : ¬ (r' + 2 = 1 ∧ ((s = k ∧ t = 1) ∨ (0 ≤ s ∧ s < k ∧ t = 0))) := by omega
      rw [ite_eq_right hnot1]
      by_cases hcond : 1 < r' + 2 ∧ t ≤ (r' + 2 : ℕ) ∧ t * k ≤ s ∧ s ≤ (r' + 2 : ℕ) * k
      · rw [ite_eq_left hcond]
        by_cases ht0 : 0 ≤ t
        · have hs0 : 0 ≤ s := le_trans (mul_nonneg ht0 (Int.natCast_nonneg k)) hcond.2.2.1
          rw [U_q, ite_eq_left ⟨by omega, hs0, ht0⟩]
          let A := (Finset.range (k + 1)).filter
            (fun a ↦ a ≤ s.toNat ∧ (a = k → 1 ≤ t.toNat))
          have hsplit :
              ∑ x ∈ (weakCompositions (r' + 2) s.toNat).filter
                  (fun x ↦ (∀ v ∈ x, v ≤ k) ∧ x.count k = t.toNat), q ^ weakCellExp x =
                ∑ a ∈ A,
                  ∑ x' ∈ (weakCompositions (r' + 1) (s.toNat - a)).filter
                    (fun x' ↦ (∀ v ∈ x', v ≤ k) ∧
                      x'.count k = (if a = k then t.toNat - 1 else t.toNat)),
                    q ^ weakCellExp (x'.concat a) := by
            refine sum_weak_concat (r' + 1) s.toNat _ A _ (fun a x' ↦ ?_) _
            simp only [A, Finset.mem_filter, mem_weakCompositions_iff, Finset.mem_range,
              List.concat_eq_append, List.length_append, List.length_singleton,
              Nat.add_right_cancel_iff, List.sum_append, List.sum_singleton, List.mem_append,
              List.mem_singleton, List.count_append, List.count_singleton]
            refine ⟨fun ⟨⟨hlen, hsum⟩, hle, hcnt⟩ ↦ ?_,
              fun ⟨⟨ha, has, hat⟩, ⟨hlen, hsum⟩, hle, hcnt⟩ ↦ ?_⟩
            · have hak : a ≤ k := hle a (Or.inr rfl)
              refine ⟨⟨by omega, by omega, fun heq ↦ ?_⟩,
                ⟨hlen, by omega⟩, fun v hv ↦ hle v (Or.inl hv), ?_⟩
              · subst heq; simp only [beq_self_eq_true, ↓reduceIte] at hcnt; omega
              · split_ifs with h
                · subst h; simp only [beq_self_eq_true, ↓reduceIte] at hcnt; omega
                · have hne : (a == k) = false := beq_false_of_ne h
                  simp only [hne, Bool.false_eq_true, ↓reduceIte, add_zero] at hcnt
                  exact hcnt
            · refine ⟨⟨hlen, by omega⟩, fun v hv ↦ hv.elim (hle v) (fun h ↦ h ▸ by omega), ?_⟩
              split_ifs at hcnt with hak'
              · have := hat hak'; simp only [hak', beq_self_eq_true, ↓reduceIte]; omega
              · have hne : (a == k) = false := beq_false_of_ne hak'
                simp only [hne, Bool.false_eq_true, ↓reduceIte, add_zero]
                exact hcnt
          have hrhs_eq :
              (∑ a ∈ Finset.range k, q ^ (a * (r' + 2 - 1)) * U_q q k (r' + 2 - 1) (s - a) t) +
                q ^ (k * (r' + 2 - 1)) * U_q q k (r' + 2 - 1) (s - k) (t - 1) =
              ∑ a ∈ A, q ^ (a * (r' + 1)) *
                U_q q k (r' + 1) (s - a) (if a = k then t - 1 else t) := by
            have hterm : ∀ a ∈ Finset.range (k + 1),
                q ^ (a * (r' + 1)) * U_q q k (r' + 1) (s - a) (if a = k then t - 1 else t) =
                  if a ∈ A then q ^ (a * (r' + 1)) *
                    U_q q k (r' + 1) (s - a) (if a = k then t - 1 else t) else 0 := by
              intro a ha
              by_cases haA : a ∈ A
              · rw [ite_eq_left haA]
              · rw [ite_eq_right haA]
                simp only [A, Finset.mem_filter, ha, true_and, not_and] at haA
                by_cases has : a ≤ s.toNat
                · have hk_eq : a = k ∧ t.toNat < 1 := by
                    by_contra hc; push Not at hc
                    exact haA has (fun h ↦ by have := hc h; omega)
                  rw [ite_eq_left hk_eq.1, U_q_of_neg _ _ _ (Or.inr (by omega)), mul_zero]
                · by_cases hak : a = k
                  · rw [ite_eq_left hak, U_q_of_neg _ _ _ (Or.inl (by omega)), mul_zero]
                  · rw [ite_eq_right hak, U_q_of_neg _ _ _ (Or.inl (by omega)), mul_zero]
            have hsum_A :
                ∑ a ∈ Finset.range (k + 1),
                  q ^ (a * (r' + 1)) * U_q q k (r' + 1) (s - a) (if a = k then t - 1 else t) =
                ∑ a ∈ A,
                  q ^ (a * (r' + 1)) * U_q q k (r' + 1) (s - a) (if a = k then t - 1 else t) := by
              calc
                ∑ a ∈ Finset.range (k + 1),
                    q ^ (a * (r' + 1)) * U_q q k (r' + 1) (s - a) (if a = k then t - 1 else t)
                  = ∑ a ∈ Finset.range (k + 1),
                      if a ∈ A then q ^ (a * (r' + 1)) *
                        U_q q k (r' + 1) (s - a) (if a = k then t - 1 else t) else 0 :=
                    Finset.sum_congr rfl hterm
                _ = ∑ a ∈ (Finset.range (k + 1)).filter (· ∈ A),
                      q ^ (a * (r' + 1)) * U_q q k (r' + 1) (s - a) (if a = k then t - 1 else t) :=
                    (Finset.sum_filter _ _).symm
                _ = ∑ a ∈ A,
                      q ^ (a * (r' + 1)) *
                        U_q q k (r' + 1) (s - a) (if a = k then t - 1 else t) := by
                    congr 1; ext a; simp [A]
            rw [← hsum_A, Finset.sum_range_succ,
              show r' + 2 - 1 = r' + 1 by omega]
            congr 1
            · refine Finset.sum_congr rfl fun a ha ↦ ?_
              rw [ite_eq_right (Nat.ne_of_lt (Finset.mem_range.mp ha))]
            · rw [ite_eq_left rfl]
          rw [hsplit, hrhs_eq]
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          simp only [A, Finset.mem_filter, Finset.mem_range] at ha
          rcases ha with ⟨_, has, hat⟩
          split_ifs with hak
          · have ht1 : 1 ≤ t := by have := hat hak; omega
            rw [U_q, ite_eq_left ⟨by omega, by omega, by omega⟩, Finset.mul_sum,
              show (s - a).toNat = s.toNat - a by omega,
              show (t - 1).toNat = t.toNat - 1 by omega]
            refine Finset.sum_congr rfl fun x' hx' ↦ ?_
            have hlen := (mem_weakCompositions_iff.mp (Finset.mem_filter.mp hx').1).1
            rw [weakCellExp_concat, hlen, pow_add, mul_comm, Nat.mul_comm a]
          · rw [U_q, ite_eq_left ⟨by omega, by omega, ht0⟩, Finset.mul_sum,
              show (s - a).toNat = s.toNat - a by omega]
            refine Finset.sum_congr rfl fun x' hx' ↦ ?_
            have hlen := (mem_weakCompositions_iff.mp (Finset.mem_filter.mp hx').1).1
            rw [weakCellExp_concat, hlen, pow_add, mul_comm, Nat.mul_comm a]
        · rw [U_q_of_neg _ _ _ (Or.inr (lt_of_not_ge ht0))]
          symm
          have h1 : ∑ a ∈ Finset.range k,
              q ^ (a * (r' + 2 - 1)) * U_q q k (r' + 2 - 1) (s - a) t = 0 :=
            Finset.sum_eq_zero fun a _ ↦ by
              rw [U_q_of_neg _ _ _ (Or.inr (lt_of_not_ge ht0)), mul_zero]
          have h2 : q ^ (k * (r' + 2 - 1)) * U_q q k (r' + 2 - 1) (s - k) (t - 1) = 0 := by
            rw [U_q_of_neg _ _ _ (Or.inr (by omega)), mul_zero]
          rw [h1, h2, zero_add]
      · rw [ite_eq_right hcond, U_q_eq_zero_of_outside q]
        intro ⟨_, ht0, ht_le, htk, hs_le⟩; exact hcond ⟨by omega, ht_le, htk, hs_le⟩

/-- Lemma 6.2: recurrence relation for `V_q`. -/
theorem V_q_rec (q : ℝ) (r : ℕ) (s : ℤ) (k : ℕ) :
    V_q q r s k =
      if 1 < r ∧ 0 ≤ s ∧ s ≤ r * k then
        ∑ a ∈ Finset.range (k + 1), q ^ (a * (r - 1)) * V_q q (r - 1) (s - a) k
      else if r = 1 ∧ 0 ≤ s ∧ s ≤ k then 1
      else 0 := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · rcases eq_or_ne r 1 with rfl | hr1
    · rw [ite_eq_right (by omega), V_q_one_r]
      split_ifs with h <;> simp_all
    · obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ r)
      have hnot1 : ¬ (r' + 2 = 1 ∧ 0 ≤ s ∧ s ≤ k) := by omega
      rw [ite_eq_right hnot1]
      by_cases hcond : 1 < r' + 2 ∧ 0 ≤ s ∧ s ≤ (r' + 2 : ℕ) * k
      · rw [ite_eq_left hcond, V_q, ite_eq_left ⟨by omega, hcond.2.1⟩]
        let A := (Finset.range (k + 1)).filter (· ≤ s.toNat)
        have hsplit :
            ∑ x ∈ (weakCompositions (r' + 2) s.toNat).filter (fun x ↦ ∀ v ∈ x, v ≤ k),
                q ^ weakCellExp x =
              ∑ a ∈ A,
                ∑ x' ∈ (weakCompositions (r' + 1) (s.toNat - a)).filter (fun x' ↦ ∀ v ∈ x', v ≤ k),
                  q ^ weakCellExp (x'.concat a) := by
          refine sum_weak_concat (r' + 1) s.toNat _ A _ (fun a x' ↦ ?_) _
          simp only [A, Finset.mem_filter, mem_weakCompositions_iff, Finset.mem_range,
            List.concat_eq_append, List.length_append, List.length_singleton,
            Nat.add_right_cancel_iff, List.sum_append, List.sum_singleton, List.mem_append,
            List.mem_singleton]
          refine ⟨fun ⟨⟨hlen, hsum⟩, hle⟩ ↦
              ⟨⟨by have := hle a (Or.inr rfl); omega, by omega⟩,
                ⟨hlen, by omega⟩, fun v hv ↦ hle v (Or.inl hv)⟩,
            fun ⟨⟨ha, has⟩, ⟨hlen, hsum⟩, hle⟩ ↦
              ⟨⟨hlen, by omega⟩, fun v hv ↦ hv.elim (hle v) (fun h ↦ h ▸ by omega)⟩⟩
        rw [hsplit]
        have hfull :
            ∑ a ∈ Finset.range (k + 1), q ^ (a * (r' + 2 - 1)) * V_q q (r' + 2 - 1) (s - a) k =
              ∑ a ∈ A, q ^ (a * (r' + 2 - 1)) * V_q q (r' + 2 - 1) (s - a) k := by
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (k + 1)) (· ≤ s.toNat)]
          have hzero :
              ∑ a ∈ (Finset.range (k + 1)).filter (fun a ↦ ¬ a ≤ s.toNat),
                q ^ (a * (r' + 2 - 1)) * V_q q (r' + 2 - 1) (s - a) k = 0 := by
            refine Finset.sum_eq_zero fun a ha ↦ ?_
            have hgt := (Finset.mem_filter.mp ha).2
            rw [V_q_of_neg _ _ (by omega), mul_zero]
          rw [hzero, add_zero]
        rw [hfull]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have has := (Finset.mem_filter.mp ha).2
        rw [show r' + 2 - 1 = r' + 1 by omega, V_q, ite_eq_left ⟨by omega, by omega⟩,
          Finset.mul_sum, show (s - a).toNat = s.toNat - a by omega]
        refine Finset.sum_congr rfl fun x' hx' ↦ ?_
        have hlen := (mem_weakCompositions_iff.mp (Finset.mem_filter.mp hx').1).1
        rw [weakCellExp_concat, hlen, pow_add, mul_comm, Nat.mul_comm a]
      · rw [ite_eq_right hcond, V_q_eq_zero_of_outside q (by intro h; exact hcond ⟨by omega, h⟩)]

/-- Witness that the printed condition `r < s` in Lemma 6.1 (`\label{lemma3.1-n}`, line 7087)
is erroneous: for `k = 1`, `r = 2`, `s = 1`, `t = 1`, `q = 1 / 2`, we have `¬ (r < s)` while
`U_q (1 / 2) 1 2 1 1 = 3 / 2 ≠ 0`. -/
theorem U_q_counterexample_printed_lemma_6_1 :
    ¬ ((2 : ℕ) < 1) ∧ U_q (1 / 2) 1 2 1 1 = 3 / 2 := by
  refine ⟨by omega, ?_⟩
  rw [U_q_rec]
  simp only [Nat.reduceLT, Nat.cast_ofNat, Finset.range_one, Finset.sum_singleton,
    zero_mul, pow_zero, one_mul, sub_self]
  rw [ite_eq_left (by decide)]
  norm_num [U_q_one_r]

/-! ### `List Bool` longest-run bridge identities for `U_q` and `V_q` -/

private def interleaveFalse (x : List ℕ) : List Bool :=
  match x with
  | [] => []
  | [a] => List.replicate a true
  | a :: b :: xs => List.replicate a true ++ false :: interleaveFalse (b :: xs)

private lemma interleaveFalse_concat (x : List ℕ) (hx : x ≠ []) (a : ℕ) :
    interleaveFalse (x.concat a) = interleaveFalse x ++ false :: List.replicate a true := by
  induction x with
  | nil => exact absurd rfl hx
  | cons c u ih =>
    rcases u with _ | ⟨d, u'⟩
    · simp [interleaveFalse]
    · have ih' := ih (List.cons_ne_nil d u')
      simp only [List.concat_eq_append, List.cons_append] at ih' ⊢
      have h1 : interleaveFalse (c :: d :: (u' ++ [a])) =
          List.replicate c true ++ false :: interleaveFalse (d :: (u' ++ [a])) := rfl
      have h2 : interleaveFalse (c :: d :: u') =
          List.replicate c true ++ false :: interleaveFalse (d :: u') := rfl
      rw [h1, h2, ih', List.append_assoc, List.cons_append]

private lemma count_interleaveFalse {x : List ℕ} (hx : 1 ≤ x.length) :
    (interleaveFalse x).count true = x.sum ∧
      (interleaveFalse x).count false = x.length - 1 ∧
      (interleaveFalse x).length = x.sum + (x.length - 1) := by
  induction x with
  | nil => simp at hx
  | cons a u ih =>
    rcases u with _ | ⟨b, u'⟩
    · simp [interleaveFalse, List.count_replicate]
    · rcases ih (by simp) with ⟨ht, hf, hl⟩
      simp only [interleaveFalse, List.count_append, List.count_cons, List.count_replicate,
        List.length_append, List.length_cons, List.length_replicate, ht, hf, hl, List.sum_cons,
        beq_self_eq_true, ↓reduceIte]
      have hft : (false == true) = false := rfl
      have htf : (true == false) = false := rfl
      simp [hft, htf]; omega

private lemma zeroOnePairs_interleaveFalse {x : List ℕ} (hx : 1 ≤ x.length) :
    zeroOnePairs (interleaveFalse x) = weakCellExp x := by
  induction x using List.reverseRecOn with
  | nil => simp at hx
  | append_singleton x' a ih =>
    rcases eq_or_ne x' [] with rfl | hne
    · simp [interleaveFalse]
    · have hx1 : 1 ≤ x'.length := List.length_pos_of_ne_nil hne
      have hif := interleaveFalse_concat x' hne a
      have hwc := weakCellExp_concat x' a
      simp only [List.concat_eq_append] at hif hwc
      rw [hif, hwc, zeroOnePairs_append, ih hx1, (count_interleaveFalse hx1).2.1]
      have hcf : (false :: List.replicate a true).count true = a := by simp
      rw [zeroOnePairs_cons_false, zeroOnePairs_replicate, hcf, add_zero]
      have hcnt_t : (List.replicate a true).count true = a := by simp
      rw [hcnt_t]
      calc
        weakCellExp x' + a + (x'.length - 1) * a = weakCellExp x' + (1 + (x'.length - 1)) * a := by
          ring
        _ = weakCellExp x' + x'.length * a := by rw [Nat.add_sub_of_le hx1]

private lemma listLongestRun_interleaveFalse {x : List ℕ} (hx : 1 ≤ x.length) :
    listLongestRun true (interleaveFalse x) = x.foldr max 0 := by
  induction x with
  | nil => simp at hx
  | cons a u ih =>
    rcases u with _ | ⟨b, u'⟩
    · simp [interleaveFalse]
    · have hsep := listLongestRun_append_not_cons true (List.replicate a true)
        (interleaveFalse (b :: u'))
      change listLongestRun true (List.replicate a true ++ false :: interleaveFalse (b :: u')) = _
        at hsep
      simp only [interleaveFalse, hsep, listLongestRun_replicate_self, ih (by simp),
        List.foldr_cons]

private def splitFalse : List Bool → List ℕ
  | [] => [0]
  | true :: w =>
    match splitFalse w with
    | a :: xs => (a + 1) :: xs
    | [] => [1]
  | false :: w => 0 :: splitFalse w

private lemma splitFalse_ne_nil (w : List Bool) : splitFalse w ≠ [] := by
  induction w with
  | nil => simp [splitFalse]
  | cons b u ih =>
    cases b
    · simp [splitFalse]
    · simp only [splitFalse]
      rcases splitFalse u with _ | ⟨a, xs⟩ <;> simp

private lemma splitFalse_replicate_true_append (k : ℕ) (w : List Bool) :
    splitFalse (List.replicate k true ++ w) =
      match splitFalse w with
      | a :: xs => (a + k) :: xs
      | [] => [k] := by
  induction k with
  | zero =>
    simp only [List.replicate_zero, List.nil_append]
    rcases h : splitFalse w with _ | ⟨a, xs⟩
    · exact absurd h (splitFalse_ne_nil w)
    · simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    conv_lhs => unfold splitFalse
    rw [ih]
    rcases splitFalse w with _ | ⟨a, xs⟩ <;> simp [Nat.add_assoc]

private lemma splitFalse_interleaveFalse {x : List ℕ} (hx : 1 ≤ x.length) :
    splitFalse (interleaveFalse x) = x := by
  induction x with
  | nil => simp at hx
  | cons a u ih =>
    rcases u with _ | ⟨b, u'⟩
    · simp only [interleaveFalse]
      rw [← List.append_nil (List.replicate a true), splitFalse_replicate_true_append]
      simp [splitFalse]
    · have ih' := ih (by simp)
      simp only [interleaveFalse]
      have hsp := splitFalse_replicate_true_append a (false :: interleaveFalse (b :: u'))
      have hfl : splitFalse (false :: interleaveFalse (b :: u')) =
          0 :: splitFalse (interleaveFalse (b :: u')) := rfl
      rw [hsp, hfl, ih']
      simp

private lemma splitFalse_reconstruct (w : List Bool) :
    (splitFalse w).length = w.count false + 1 ∧
      (splitFalse w).sum = w.count true ∧
      interleaveFalse (splitFalse w) = w := by
  induction w with
  | nil => simp [splitFalse, interleaveFalse]
  | cons b u ih =>
    rcases ih with ⟨hlen, hsum, hif⟩
    have hne : splitFalse u ≠ [] := List.ne_nil_of_length_pos (by omega)
    rcases List.exists_cons_of_ne_nil hne with ⟨a, xs, hsp⟩
    cases b
    · simp only [splitFalse, List.length_cons, List.sum_cons, List.count_cons_self,
        List.count_cons_of_ne (by decide : false ≠ true), hlen, hsum, zero_add]
      refine ⟨trivial, trivial, ?_⟩
      rw [hsp]
      simp only [interleaveFalse, List.replicate_zero, List.nil_append]
      exact congrArg (false :: ·) (hsp ▸ hif)
    · rw [splitFalse, hsp]
      simp only [List.length_cons, List.sum_cons, List.count_cons_self,
        List.count_cons_of_ne (by decide : true ≠ false)]
      rw [hsp] at hlen hsum hif
      simp only [List.length_cons, List.sum_cons] at hlen hsum
      refine ⟨hlen, by omega, ?_⟩
      rcases xs with _ | ⟨c, xs'⟩
      · simp only [interleaveFalse] at hif ⊢
        rw [List.replicate_succ, hif]
      · simp only [interleaveFalse, List.replicate_succ, List.cons_append] at hif ⊢
        rw [hif]

/-- Exact `List Bool` longest-run equality bridge to `U_q`. -/
theorem sum_words_longestRun_eq_U_q (q : ℝ) (n y k : ℕ) (hk : 1 ≤ k) (hy : y ≤ n) :
    ∑ w ∈ (allBoolWords n).filter (fun w ↦ w.count false = y ∧ listLongestRun true w = k),
      q ^ zeroOnePairs w =
    ∑ t ∈ Finset.Icc 1 ((n - y) / k), U_q q k (y + 1) (n - y) t := by
  have hrhs :
      (∑ t ∈ Finset.Icc 1 ((n - y) / k), U_q q k (y + 1) (n - y) t) =
      ∑ x ∈ (weakCompositions (y + 1) (n - y)).filter (fun x ↦ x.foldr max 0 = k),
        q ^ weakCellExp x := by
    have hsplit_t :
        (weakCompositions (y + 1) (n - y)).filter (fun x ↦ x.foldr max 0 = k) =
        (Finset.Icc 1 ((n - y) / k)).biUnion (fun t ↦
          (weakCompositions (y + 1) (n - y)).filter
            (fun x ↦ (∀ v ∈ x, v ≤ k) ∧ x.count k = t)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc, mem_weakCompositions_iff]
      constructor
      · rintro ⟨⟨hlen, hsum⟩, hmax⟩
        have hle : ∀ v ∈ x, v ≤ k := fun v hv ↦ by
          have hlt := (foldr_max_lt_iff (k := k + 1) (by omega) x).mp
            (hmax ▸ Nat.lt_succ_self k) v hv
          omega
        have hkmem : k ∈ x := by
          by_contra hnot
          have hlt : ∀ v ∈ x, v < k := fun v hv ↦
            lt_of_le_of_ne (hle v hv) (fun h ↦ hnot (h ▸ hv))
          have := (foldr_max_lt_iff hk x).mpr hlt
          omega
        have hpos_cnt : 1 ≤ x.count k := List.count_pos_iff.mpr hkmem
        have hmul : x.count k * k ≤ n - y := hsum ▸ count_mul_le_sum x k
        have hdiv : x.count k ≤ (n - y) / k := (Nat.le_div_iff_mul_le hk).mpr hmul
        exact ⟨x.count k, ⟨hpos_cnt, hdiv⟩, ⟨hlen, hsum⟩, hle, rfl⟩
      · rintro ⟨t, ⟨ht1, _⟩, ⟨hlen, hsum⟩, hle, hcnt⟩
        refine ⟨⟨hlen, hsum⟩, le_antisymm ?_ ?_⟩
        · rw [← Nat.lt_succ_iff, foldr_max_lt_iff (by omega)]
          intro v hv; exact Nat.lt_succ_of_le (hle v hv)
        · have hkmem : k ∈ x := List.count_pos_iff.mp (by omega)
          exact le_list_foldr_max hkmem
    rw [hsplit_t, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [U_q, ite_eq_left ⟨by omega, by omega, by omega⟩]
      simp
    · intro t₁ _ t₂ _ hne
      refine Finset.disjoint_left.mpr fun x h1 h2 ↦ ?_
      have c1 := (Finset.mem_filter.mp h1).2.2
      have c2 := (Finset.mem_filter.mp h2).2.2
      exact hne (c1.symm.trans c2)
  rw [hrhs]
  refine Finset.sum_bij (fun w _ ↦ splitFalse w) ?_ ?_ ?_ ?_
  · intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwlen, hcf, hrun⟩
    rw [mem_allBoolWords_iff] at hwlen
    rcases splitFalse_reconstruct w with ⟨hlen, hsum, hif⟩
    have hct : w.count true = n - y := by have := count_true_add_count_false w; omega
    refine Finset.mem_filter.mpr ⟨mem_weakCompositions_iff.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [← listLongestRun_interleaveFalse (by omega : 1 ≤ (splitFalse w).length), hif, hrun]
  · intro w₁ _ w₂ _ heq
    have h1 := (splitFalse_reconstruct w₁).2.2
    have h2 := (splitFalse_reconstruct w₂).2.2
    rw [← h1, heq, h2]
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxw, hmax⟩
    rcases mem_weakCompositions_iff.mp hxw with ⟨hlen, hsum⟩
    have hx1 : 1 ≤ x.length := by omega
    rcases count_interleaveFalse hx1 with ⟨hct, hcf, hlen_w⟩
    refine ⟨interleaveFalse x, Finset.mem_filter.mpr ⟨mem_allBoolWords_iff.mpr (by omega),
      by omega, ?_⟩, splitFalse_interleaveFalse hx1⟩
    rw [listLongestRun_interleaveFalse hx1, hmax]
  · intro w _
    rw [← zeroOnePairs_interleaveFalse (by have := (splitFalse_reconstruct w).1; omega),
      (splitFalse_reconstruct w).2.2]
where
  le_list_foldr_max {v : ℕ} {x : List ℕ} (hv : v ∈ x) : v ≤ x.foldr max 0 := by
    induction x with
    | nil => simp at hv
    | cons a u ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hv with rfl | hv
      · exact le_max_left _ _
      · exact le_trans (ih hv) (le_max_right _ _)

/-- Exact `List Bool` longest-run upper-bound bridge to `V_q`. -/
theorem sum_words_longestRun_le_V_q (q : ℝ) (n y k : ℕ) (hy : y ≤ n) :
    ∑ w ∈ (allBoolWords n).filter (fun w ↦ w.count false = y ∧ listLongestRun true w ≤ k),
      q ^ zeroOnePairs w =
    V_q q (y + 1) (n - y) k := by
  rw [V_q, ite_eq_left ⟨by omega, by omega⟩, show ((n : ℤ) - y).toNat = n - y by omega]
  refine Finset.sum_bij (fun w _ ↦ splitFalse w) ?_ ?_ ?_ ?_
  · intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwlen, hcf, hrun⟩
    rw [mem_allBoolWords_iff] at hwlen
    rcases splitFalse_reconstruct w with ⟨hlen, hsum, hif⟩
    have hct : w.count true = n - y := by have := count_true_add_count_false w; omega
    refine Finset.mem_filter.mpr ⟨mem_weakCompositions_iff.mpr ⟨by omega, by omega⟩, ?_⟩
    have hrun' : (splitFalse w).foldr max 0 ≤ k := by
      rw [← listLongestRun_interleaveFalse (by omega : 1 ≤ (splitFalse w).length), hif]
      exact hrun
    intro v hv
    have hlt := (foldr_max_lt_iff (k := k + 1) (by omega) (splitFalse w)).mp (by omega) v hv
    omega
  · intro w₁ _ w₂ _ heq
    have h1 := (splitFalse_reconstruct w₁).2.2
    have h2 := (splitFalse_reconstruct w₂).2.2
    rw [← h1, heq, h2]
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxw, hle⟩
    rcases mem_weakCompositions_iff.mp hxw with ⟨hlen, hsum⟩
    have hx1 : 1 ≤ x.length := by omega
    rcases count_interleaveFalse hx1 with ⟨hct, hcf, hlen_w⟩
    refine ⟨interleaveFalse x, Finset.mem_filter.mpr ⟨mem_allBoolWords_iff.mpr (by omega),
      by omega, ?_⟩, splitFalse_interleaveFalse hx1⟩
    rw [listLongestRun_interleaveFalse hx1, ← Nat.lt_succ_iff, foldr_max_lt_iff (by omega)]
    intro v hv; exact Nat.lt_succ_of_le (hle v hv)
  · intro w _
    rw [← zeroOnePairs_interleaveFalse (by have := (splitFalse_reconstruct w).1; omega),
      (splitFalse_reconstruct w).2.2]

end Papers.arxiv_2206_13053
