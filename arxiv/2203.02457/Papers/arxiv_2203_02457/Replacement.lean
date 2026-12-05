module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Ellis, Thotsaporn Aek Thanatipanonda,
   "The Arithmetic-Periodicity of \textsc{cut} for $\mathcal{C}=\{1,2c\}$", arXiv:2203.02457v1,
   https://arxiv.org/abs/2203.02457. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02457.EnteringExiting

import Batteries.Data.Nat.Bitwise.Lemmas
import Mathlib.Data.Nat.Bitwise

/-!
# Exiting/Entering Partition Replacement and Diagonal Nim-Set Recursion

This module formalizes the second half of Section 4 of normal-play $\mathrm{CUT}$ with cut-set
$\mathcal{C} = \{1, 2c\}$ ($c \ge 2$) under standard Lean axioms: nim-value-preserving replacement
of exiting partitions by non-exiting partitions for $p \ge 4$, persistence of alternating nim-value
subsequences across $n \mapsto n + 1$, the sharp replacement theorem (and boundary counterexample)
for entering partitions without a part of size $1$, and the diagonal nim-set recursion
$\mathcal{N}(n + 1, p + 1, \{1, 2c\}) = \mathcal{N}(n, p, \{1, 2c\})$ for $p \ge 4$.

## Main declarations

- **Exiting partition replacement and persistence**:
  `exists_nonExiting_partition_eq_nimVal_sub_three_le`,
  `exists_nonExiting_partition_eq_nimVal_le`,
  `mem_nimSet_succ_xor_one_sub_two_le`,
  `mem_nimSet_succ_xor_one_le`.
- **Entering partition counterexample and sharp replacement**:
  `not_exists_nonEntering_partition_eq_nimVal_le`,
  `exists_nonEntering_or_mem_one_partition_eq_nimVal_sub_three_le`,
  `exists_nonEntering_or_mem_one_partition_eq_nimVal_le`.
- **Diagonal nim-set recursion**:
  `nimSet_succ_succ_eq_sub_three_le`,
  `nimSet_succ_succ_eq_le`.

## Source correspondence

- `main.tex` (`arXiv:2203.02457v1`), Section 4 (Entering and exiting
  partitions):
  - Lemma 10: `exists_nonExiting_partition_eq_nimVal_sub_three_le`,
    `exists_nonExiting_partition_eq_nimVal_le`.
  - Corollary 11: `mem_nimSet_succ_xor_one_sub_two_le`,
    `mem_nimSet_succ_xor_one_le`.
  - Lemma 12: `not_exists_nonEntering_partition_eq_nimVal_le`,
    `exists_nonEntering_or_mem_one_partition_eq_nimVal_sub_three_le`,
    `exists_nonEntering_or_mem_one_partition_eq_nimVal_le`.
  - Corollary 13: `nimSet_succ_succ_eq_sub_three_le`,
    `nimSet_succ_succ_eq_le`.

## Formalization Notes

- **Statement discrepancy in Lemma 12 (, `arXiv:2203.02457v1`, lines
  440–442)**: As written, Lemma 12 asserts that for $p \ge 4$ and $c \ge 2$, every entering
  partition in $\mathcal{N}(n, p, \{1, 2c\})$ without a part of size $1$ has the same nim-value as
  some non-entering partition in $\mathcal{N}(n, p, \{1, 2c\})$. When four parts are congruent to
  $1 \pmod{12c}$ with distinct power-of-two period quotients — for instance
  $O = (12c + 1, 24c + 1, 48c + 1, 96c + 1)$ at $n = 180c + 4$, $p = 4$ — decrementing two
  remainders across a multiple of $12c$ alters the period quotients from $(1, 2, 4, 8)$ to
  $(1, 2, 3, 7)$ and changes the quotient XOR from $15$ to $7$; in fact every $4$-part partition of
  $180c + 4$ with nim-value $120$ has all four remainders equal to $1$ and is therefore entering
  (`not_exists_nonEntering_partition_eq_nimVal_le`). Rebalancing the quotients to $(0, 15, 0, 0)$
  produces $(1, 180c + 1, 1, 1)$, which preserves the nim-value while exposing a part of size $1$.
  Accordingly, `exists_nonEntering_or_mem_one_partition_eq_nimVal_le` establishes that every
  entering partition $O$ without a part of size $1$ has the same nim-value as a partition $O'$
  (necessarily distinct from $O$) that either is non-entering or contains a part of size $1$; this
  directly suffices for both Corollary 13 (`nimSet_succ_succ_eq_le`) and Section 5 (`p = 4`
  nim-set correspondence).
-/

@[expose] public section

namespace Papers.arxiv_2203_02457

/-! ### 1. Target Option Evaluation, Bitwise Bounds, and List Helpers -/

private def targetOptVal (c : ℕ) (O : List ℕ) : ℕ :=
  (O.map (targetNimSeq c)).foldr (· ^^^ ·) 0

@[simp]
private lemma targetOptVal_nil (c : ℕ) : targetOptVal c [] = 0 := rfl

@[simp]
private lemma targetOptVal_cons (c h : ℕ) (O : List ℕ) :
    targetOptVal c (h :: O) = targetNimSeq c h ^^^ targetOptVal c O := rfl

@[simp]
private lemma targetOptVal_append (c : ℕ) (O₁ O₂ : List ℕ) :
    targetOptVal c (O₁ ++ O₂) = targetOptVal c O₁ ^^^ targetOptVal c O₂ := by
  induction O₁ with
  | nil => simp
  | cons a O₁ ih => simp only [List.cons_append, targetOptVal_cons, ih, Nat.xor_assoc]

private lemma targetOptVal_perm {c : ℕ} {O₁ O₂ : List ℕ} (hp : O₁.Perm O₂) :
    targetOptVal c O₁ = targetOptVal c O₂ := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l =>
    simp only [targetOptVal_cons, ← Nat.xor_assoc, Nat.xor_comm (targetNimSeq c y)]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma optionNimVal_eq_targetOptVal_of_le {c N : ℕ} {O : List ℕ}
    (hG : ∀ m, 1 ≤ m → m ≤ N → cutGrundy {1, 2 * c} m = targetNimSeq c m)
    (h1 : ∀ h ∈ O, 1 ≤ h) (hN : ∀ h ∈ O, h ≤ N) :
    optionNimVal {1, 2 * c} O = targetOptVal c O :=
  optionNimVal_congr_on fun x hx ↦ hG x (h1 x hx) (hN x hx)

private lemma optionNimVal_eq_targetOptVal_of_isPartitionOf_four {c n N p : ℕ} {O : List ℕ}
    (hp : 4 ≤ p) (hG : ∀ m, 1 ≤ m → m ≤ N → cutGrundy {1, 2 * c} m = targetNimSeq c m)
    (hO : IsPartitionOf O n p) (hnN : n - 3 ≤ N) :
    optionNimVal {1, 2 * c} O = targetOptVal c O :=
  optionNimVal_eq_targetOptVal_of_le hG (fun _ hh ↦ hO.one_le hh)
    fun _ hh ↦ by have hle := hO.le_of_mem hh; omega

private lemma optionNimVal_eq_targetOptVal_of_isPartitionOf_five {c n N p : ℕ} {O : List ℕ}
    (hp : 5 ≤ p) (hG : ∀ m, 1 ≤ m → m ≤ N → cutGrundy {1, 2 * c} m = targetNimSeq c m)
    (hO : IsPartitionOf O n p) (hnN : n - 4 ≤ N) :
    optionNimVal {1, 2 * c} O = targetOptVal c O :=
  optionNimVal_eq_targetOptVal_of_le hG (fun _ hh ↦ hO.one_le hh)
    fun _ hh ↦ by have hle := hO.le_of_mem hh; omega

private lemma xor_lt_eight {a b : ℕ} (ha : a < 8) (hb : b < 8) : a ^^^ b < 8 :=
  Nat.xor_lt_two_pow (n := 3) ha hb

private lemma eight_mul_add_xor {k₁ k₂ a b : ℕ} (ha : a < 8) (hb : b < 8) :
    (8 * k₁ + a) ^^^ (8 * k₂ + b) = 8 * (k₁ ^^^ k₂) + (a ^^^ b) := by
  simpa [show (2 ^ 3 : ℕ) = 8 by decide, Nat.mul_comm 8] using
    mul_two_pow_add_xor (k₁ := k₁) (k₂ := k₂) (a := a) (b := b) (t := 3) ha hb

private lemma xor_le_sum_and_parity :
    ∀ a b : ℕ, a ^^^ b ≤ a + b ∧ (a ^^^ b) % 2 = (a + b) % 2
  | 0, b => by simp
  | a + 1, b => by
    obtain ⟨ih_le, _⟩ := xor_le_sum_and_parity ((a + 1) / 2) (b / 2)
    have hdiv : ((a + 1) ^^^ b) / 2 = (a + 1) / 2 ^^^ b / 2 := by
      have h1 : ∀ x : ℕ, x >>> 1 = x / 2 := fun x ↦ by
        rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
      rw [← h1 ((a + 1) ^^^ b), ← h1 (a + 1), ← h1 b, Nat.shiftRight_xor_distrib]
    have hmod : ((a + 1) ^^^ b) % 2 = (a + 1) % 2 ^^^ b % 2 := by
      simpa [Nat.pow_one] using @Nat.xor_mod_two_pow (a + 1) b 1
    have hdm := Nat.div_add_mod ((a + 1) ^^^ b) 2
    have hdm1 := Nat.div_add_mod (a + 1) 2
    have hdm2 := Nat.div_add_mod b 2
    rcases Nat.mod_two_eq_zero_or_one (a + 1) with hm1 | hm1 <;>
      rcases Nat.mod_two_eq_zero_or_one b with hm2 | hm2 <;>
      (rw [hm1] at hmod hdm1; rw [hm2] at hmod hdm2;
        simp only [Nat.zero_xor, Nat.xor_zero, Nat.xor_self] at hmod; omega)
termination_by a _ => a
decreasing_by exact Nat.div_lt_self (Nat.succ_pos a) (by decide)

private lemma four_xor_le_sum_and_parity (k₁ k₂ k₃ k₄ : ℕ) :
    k₁ ^^^ k₂ ^^^ k₃ ^^^ k₄ ≤ k₁ + k₂ + k₃ + k₄ ∧
      (k₁ ^^^ k₂ ^^^ k₃ ^^^ k₄) % 2 = (k₁ + k₂ + k₃ + k₄) % 2 := by
  obtain ⟨h12_le, h12_par⟩ := xor_le_sum_and_parity k₁ k₂
  obtain ⟨h34_le, h34_par⟩ := xor_le_sum_and_parity k₃ k₄
  obtain ⟨h_le, h_par⟩ := xor_le_sum_and_parity (k₁ ^^^ k₂) (k₃ ^^^ k₄)
  have hassoc : k₁ ^^^ k₂ ^^^ k₃ ^^^ k₄ = (k₁ ^^^ k₂) ^^^ (k₃ ^^^ k₄) := by ac_rfl
  rw [hassoc]
  refine ⟨by omega, ?_⟩
  rw [h_par, Nat.add_mod, h12_par, h34_par, ← Nat.add_mod]
  congr 1; omega

private lemma exists_mul_twelve_add {c h : ℕ} (hc : 2 ≤ c) (hh : 1 ≤ h) :
    ∃ k r, 1 ≤ r ∧ r ≤ 12 * c ∧ h = k * (12 * c) + r := by
  let k := (h - 1) / (12 * c)
  let r := (h - 1) % (12 * c) + 1
  have hr_lt : (h - 1) % (12 * c) < 12 * c := Nat.mod_lt _ (by omega)
  have hdiv := Nat.div_add_mod (h - 1) (12 * c)
  change 12 * c * k + (h - 1) % (12 * c) = h - 1 at hdiv
  exact ⟨k, r, by omega, by omega, by rw [Nat.mul_comm] at hdiv; omega⟩

private lemma targetOptVal_four_mul_add {c k₁ k₂ k₃ k₄ r₁ r₂ r₃ r₄ : ℕ} (hc : 2 ≤ c)
    (hr₁ : 1 ≤ r₁ ∧ r₁ ≤ 12 * c) (hr₂ : 1 ≤ r₂ ∧ r₂ ≤ 12 * c)
    (hr₃ : 1 ≤ r₃ ∧ r₃ ≤ 12 * c) (hr₄ : 1 ≤ r₄ ∧ r₄ ≤ 12 * c) :
    targetOptVal c [k₁ * (12 * c) + r₁, k₂ * (12 * c) + r₂,
        k₃ * (12 * c) + r₃, k₄ * (12 * c) + r₄] =
      8 * (k₁ ^^^ k₂ ^^^ k₃ ^^^ k₄) + targetOptVal c [r₁, r₂, r₃, r₄] := by
  have hc1 : 1 ≤ c := by omega
  simp only [targetOptVal_cons, targetOptVal_nil, Nat.xor_zero]
  rw [targetNimSeq_mul_twelve_add hc1 hr₁.1 hr₁.2,
    targetNimSeq_mul_twelve_add hc1 hr₂.1 hr₂.2,
    targetNimSeq_mul_twelve_add hc1 hr₃.1 hr₃.2,
    targetNimSeq_mul_twelve_add hc1 hr₄.1 hr₄.2]
  have hl₁ := targetNimSeq_lt_eight hc1 hr₁.1 hr₁.2
  have hl₂ := targetNimSeq_lt_eight hc1 hr₂.1 hr₂.2
  have hl₃ := targetNimSeq_lt_eight hc1 hr₃.1 hr₃.2
  have hl₄ := targetNimSeq_lt_eight hc1 hr₄.1 hr₄.2
  rw [eight_mul_add_xor hl₃ hl₄, eight_mul_add_xor hl₂ (xor_lt_eight hl₃ hl₄),
    eight_mul_add_xor hl₁ (xor_lt_eight hl₂ (xor_lt_eight hl₃ hl₄))]
  rw [show k₁ ^^^ (k₂ ^^^ (k₃ ^^^ k₄)) = k₁ ^^^ k₂ ^^^ k₃ ^^^ k₄ by ac_rfl]

private lemma targetOptVal_four_lt_eight {c r₁ r₂ r₃ r₄ : ℕ} (hc : 2 ≤ c)
    (hr₁ : 1 ≤ r₁ ∧ r₁ ≤ 12 * c) (hr₂ : 1 ≤ r₂ ∧ r₂ ≤ 12 * c)
    (hr₃ : 1 ≤ r₃ ∧ r₃ ≤ 12 * c) (hr₄ : 1 ≤ r₄ ∧ r₄ ≤ 12 * c) :
    targetOptVal c [r₁, r₂, r₃, r₄] < 8 := by
  have hc1 : 1 ≤ c := by omega
  simp only [targetOptVal_cons, targetOptVal_nil, Nat.xor_zero]
  exact xor_lt_eight (targetNimSeq_lt_eight hc1 hr₁.1 hr₁.2)
    (xor_lt_eight (targetNimSeq_lt_eight hc1 hr₂.1 hr₂.2)
      (xor_lt_eight (targetNimSeq_lt_eight hc1 hr₃.1 hr₃.2)
        (targetNimSeq_lt_eight hc1 hr₄.1 hr₄.2)))

private def ValidRemRepl (c : ℕ) (P : ℕ → Prop) (L L' : List ℕ) : Prop :=
  L'.length = 4 ∧ (∀ w ∈ L', 1 ≤ w ∧ w ≤ 12 * c) ∧ L'.sum = L.sum ∧
    (∃ w ∈ L', ¬ P w) ∧ targetOptVal c L' = targetOptVal c L

private lemma ValidRemRepl.of_perm {c : ℕ} {P : ℕ → Prop} {L M L' : List ℕ}
    (hp : L.Perm M) (h : ValidRemRepl c P M L') : ValidRemRepl c P L L' :=
  ⟨h.1, h.2.1, h.2.2.1.trans hp.sum_eq.symm, h.2.2.2.1,
    h.2.2.2.2.trans (targetOptVal_perm hp.symm)⟩

private lemma length_two_eq {L : List ℕ} (h : L.length = 2) : ∃ u v, L = [u, v] := by
  rcases L with _ | ⟨u, _ | ⟨v, _ | _⟩⟩ <;> simp at h; exact ⟨u, v, rfl⟩

private lemma length_four_split {O : List ℕ} {p : ℕ} (hlen : O.length = p) (hp : 4 ≤ p) :
    ∃ h₁ h₂ h₃ h₄ tail, O = [h₁, h₂, h₃, h₄] ++ tail := by
  rcases O with _ | ⟨h₁, _ | ⟨h₂, _ | ⟨h₃, _ | ⟨h₄, tail⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  exact ⟨h₁, h₂, h₃, h₄, tail, rfl⟩

private lemma perm_two_mem_four {L : List ℕ} {a b : ℕ} (hlen : L.length = 4)
    (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    ∃ u v, L.Perm [a, b, u, v] := by
  have hb' : b ∈ L.erase a := List.mem_erase_of_ne hab.symm |>.mpr hb
  have hp : L.Perm (a :: b :: (L.erase a).erase b) :=
    (List.perm_cons_erase ha).trans (List.Perm.cons a (List.perm_cons_erase hb'))
  have hrl : ((L.erase a).erase b).length = 2 := by
    have h := hp.length_eq; simp only [hlen, List.length_cons] at h; omega
  obtain ⟨u, v, huv⟩ := length_two_eq hrl
  exact ⟨u, v, huv ▸ hp⟩

private lemma perm_of_count_ge_two {L : List ℕ} {a : ℕ} (hc : 2 ≤ L.count a) :
    ∃ rest, L.Perm (a :: a :: rest) := by
  have ha1 : a ∈ L := List.count_pos_iff.mp (by omega)
  have hp1 := List.perm_cons_erase ha1
  have hcnt : 1 ≤ (L.erase a).count a := by
    have h := hp1.count_eq (a := a)
    simp only [List.count_cons_self] at h; omega
  have ha2 : a ∈ L.erase a := List.count_pos_iff.mp hcnt
  exact ⟨(L.erase a).erase a, hp1.trans (List.Perm.cons a (List.perm_cons_erase ha2))⟩

private lemma perm_of_not_nodup :
    ∀ {L : List ℕ}, ¬ L.Nodup → ∃ x rest, L.Perm (x :: x :: rest)
  | [], h => (h List.nodup_nil).elim
  | a :: t, h => by
    rw [List.nodup_cons] at h
    by_cases hat : a ∈ t
    · exact ⟨a, t.erase a, List.Perm.cons a (List.perm_cons_erase hat)⟩
    · obtain ⟨x, rest, hperm⟩ := perm_of_not_nodup fun hnt ↦ h ⟨hat, hnt⟩
      exact ⟨x, a :: rest, (List.Perm.cons a hperm).trans
        ((List.Perm.swap x a (x :: rest)).trans (List.Perm.cons x (List.Perm.swap x a rest)))⟩

private lemma eq_replicate_of_count_eq_length {a : ℕ} :
    ∀ {L : List ℕ}, L.count a = L.length → L = List.replicate L.length a
  | [], _ => rfl
  | x :: t, h => by
    simp only [List.count_cons, List.length_cons, beq_iff_eq] at h
    have hle : t.count a ≤ t.length := List.count_le_length
    split_ifs at h with hxa
    · subst hxa
      simp only [List.length_cons, List.replicate_succ, List.cons.injEq, true_and]
      exact eq_replicate_of_count_eq_length (by omega)
    · omega

private lemma count_le_one_of_nodup : ∀ {L : List ℕ} (a : ℕ), L.Nodup → L.count a ≤ 1
  | [], _, _ => by simp
  | x :: t, a, hnd => by
    obtain ⟨hxt, ht⟩ := List.nodup_cons.mp hnd
    simp only [List.count_cons, beq_iff_eq]
    split_ifs with hxa
    · subst hxa; rw [List.count_eq_zero.mpr hxt]
    · simpa using count_le_one_of_nodup a ht

private lemma sum_map_count_cons_of_nodup {x : ℕ} {t : List ℕ} :
    ∀ {S : List ℕ}, S.Nodup → x ∈ S →
      (S.map (x :: t).count).sum = (S.map t.count).sum + 1
  | [], _, hx => by simp at hx
  | s :: S', hS, hx => by
    obtain ⟨hsS', hS'⟩ := List.nodup_cons.mp hS
    simp only [List.map_cons, List.sum_cons]
    by_cases hsx : s = x
    · subst hsx
      have heq : S'.map (s :: t).count = S'.map t.count := by
        refine List.map_congr_left fun y hy ↦ ?_
        simp only [List.count_cons, beq_iff_eq]
        split_ifs with hys
        · subst hys; exact (hsS' hy).elim
        · rfl
      rw [List.count_cons_self, heq]; omega
    · have hxS' : x ∈ S' := by
        rcases List.mem_cons.mp hx with rfl | h
        · exact (hsx rfl).elim
        · exact h
      have hcnt : (x :: t).count s = t.count s := by
        simp only [List.count_cons, beq_iff_eq]
        split_ifs with hxs
        · exact (hsx hxs.symm).elim
        · rfl
      rw [hcnt, sum_map_count_cons_of_nodup hS' hxS']; omega

private lemma sum_map_count_nil : ∀ S : List ℕ, (S.map ([] : List ℕ).count).sum = 0
  | [] => rfl
  | _ :: S => by rw [List.map_cons, List.sum_cons, List.count_nil, sum_map_count_nil S]

private lemma sum_map_count_eq_length {S : List ℕ} (hS : S.Nodup) :
    ∀ {L : List ℕ}, (∀ x ∈ L, x ∈ S) → (S.map L.count).sum = L.length
  | [], _ => sum_map_count_nil S
  | x :: t, hL => by
    rw [sum_map_count_cons_of_nodup hS (hL x List.mem_cons_self),
      sum_map_count_eq_length hS (fun y hy ↦ hL y (List.mem_cons_of_mem x hy)), List.length_cons]

private lemma perm_three_of_nodup_subset {M : List ℕ} {a b d : ℕ}
    (hlen : M.length = 3) (hnd : M.Nodup) (hab : a < b) (hbd : b < d)
    (hsub : ∀ x ∈ M, x = a ∨ x = b ∨ x = d) :
    M.Perm [a, b, d] := by
  have hSnd : ([a, b, d] : List ℕ).Nodup := by simp; omega
  have hsum := sum_map_count_eq_length hSnd (L := M) fun x hx ↦ by simpa using hsub x hx
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hlen] at hsum
  have hca := count_le_one_of_nodup a hnd
  have hcb := count_le_one_of_nodup b hnd
  have hcd := count_le_one_of_nodup d hnd
  refine List.perm_iff_count.mpr fun x ↦ ?_
  rcases Decidable.em (x = a ∨ x = b ∨ x = d) with h | hnot
  · rcases h with rfl | rfl | rfl <;>
      (rw [show M.count x = 1 by omega];
        simp only [List.count_cons, List.count_nil, beq_iff_eq]; split_ifs <;> omega)
  · rw [List.count_eq_zero.mpr fun hx ↦ hnot (hsub x hx), List.count_eq_zero.mpr (by simp; omega)]

private lemma isPartitionOf_replace_middle {L₁ L₂ : List ℕ} {n m p h h' : ℕ}
    (hO : IsPartitionOf (L₁ ++ h :: L₂) n p) (hh' : 1 ≤ h') (hm : m + h = n + h') :
    IsPartitionOf (L₁ ++ h' :: L₂) m p := by
  refine isPartitionOf_iff.mpr ⟨?_, fun x hx ↦ ?_, ?_⟩
  · have hl := hO.length_eq; simp only [List.length_append, List.length_cons] at hl ⊢; exact hl
  · simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hx1 | rfl | hx2
    · exact hO.one_le (by simp [hx1])
    · exact hh'
    · exact hO.one_le (by simp [hx2])
  · have hs := hO.sum_eq; simp only [List.sum_append, List.sum_cons] at hs ⊢; omega

private lemma validRemRepl_pair_of_erase {c s t : ℕ} {P : ℕ → Prop} {L M₃ : List ℕ}
    (hp1 : L.Perm (s :: M₃)) (hM₃_len : M₃.length = 3)
    (hL_bds : ∀ x ∈ L, 1 ≤ x ∧ x ≤ 12 * c) (ht : t ∈ M₃) (a b : ℕ)
    (ha : 1 ≤ a ∧ a ≤ 12 * c) (hb : 1 ≤ b ∧ b ≤ 12 * c) (hnota : ¬ P a)
    (hsum : a + b = s + t)
    (hxor : targetNimSeq c a ^^^ targetNimSeq c b = targetNimSeq c s ^^^ targetNimSeq c t) :
    ∃ L', ValidRemRepl c P L L' := by
  have hp2 : M₃.Perm (t :: M₃.erase t) := List.perm_cons_erase ht
  have hrl : (M₃.erase t).length = 2 := by
    have h := hp2.length_eq; simp only [hM₃_len, List.length_cons] at h; omega
  obtain ⟨u, v, huv⟩ := length_two_eq hrl
  have hpL : L.Perm [s, t, u, v] := hp1.trans (List.Perm.cons _ (huv ▸ hp2))
  have hu := hL_bds u (hpL.symm.mem_iff.mp (by simp))
  have hv := hL_bds v (hpL.symm.mem_iff.mp (by simp))
  refine ⟨[a, b, u, v], rfl, fun w hw ↦ ?_, ?_, ⟨a, by simp, hnota⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  · rw [hpL.sum_eq]; simp only [List.sum_cons, List.sum_nil]; omega
  · rw [targetOptVal_perm hpL]; simp only [targetOptVal_cons, ← Nat.xor_assoc, hxor]

private lemma swap_pair_to_not_nodup {c : ℕ} {L : List ℕ} (hlen : L.length = 4)
    {p₁ p₂ q₁ q₂ : ℕ} (hpne : p₁ ≠ p₂) (hpq_sum : p₁ + p₂ = q₁ + q₂)
    (hpq_xor : targetNimSeq c p₁ ^^^ targetNimSeq c p₂ = targetNimSeq c q₁ ^^^ targetNimSeq c q₂)
    (hp₁L : p₁ ∈ L) (hp₂L : p₂ ∈ L) (hqL : q₁ ∈ L ∨ q₂ ∈ L)
    (hp₁q₁ : p₁ ≠ q₁) (hp₂q₁ : p₂ ≠ q₁) (hp₁q₂ : p₁ ≠ q₂) (hp₂q₂ : p₂ ≠ q₂) :
    ∃ u v : ℕ, L.Perm [p₁, p₂, u, v] ∧ ¬ ([q₁, q₂, u, v] : List ℕ).Nodup ∧
      ([q₁, q₂, u, v] : List ℕ).sum = L.sum ∧
      targetOptVal c [q₁, q₂, u, v] = targetOptVal c L := by
  obtain ⟨u, v, hperm⟩ := perm_two_mem_four hlen hp₁L hp₂L hpne
  have huv_of : ∀ q, q ∈ L → p₁ ≠ q → p₂ ≠ q → q = u ∨ q = v := by
    intro q hqL h1 h2
    have hmem := hperm.mem_iff.mp hqL
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;>
      first | contradiction | exact .inl rfl | exact .inr rfl
  refine ⟨u, v, hperm, ?_, ?_, ?_⟩
  · rcases hqL with hq₁L | hq₂L
    · rcases huv_of q₁ hq₁L hp₁q₁ hp₂q₁ with rfl | rfl <;> simp
    · rcases huv_of q₂ hq₂L hp₁q₂ hp₂q₂ with rfl | rfl <;> simp
  · rw [hperm.sum_eq]; simp only [List.sum_cons, List.sum_nil]; omega
  · rw [targetOptVal_perm hperm]; simp only [targetOptVal_cons, ← Nat.xor_assoc, hpq_xor]

private lemma replace_four_head {c n p : ℕ}
    (k₁ k₂ k₃ k₄ r₁ r₂ r₃ r₄ q₁ q₂ q₃ q₄ s₁ s₂ s₃ s₄ : ℕ) {tail : List ℕ} (hc : 2 ≤ c)
    (hr₁ : 1 ≤ r₁ ∧ r₁ ≤ 12 * c) (hr₂ : 1 ≤ r₂ ∧ r₂ ≤ 12 * c)
    (hr₃ : 1 ≤ r₃ ∧ r₃ ≤ 12 * c) (hr₄ : 1 ≤ r₄ ∧ r₄ ≤ 12 * c)
    (hs₁ : 1 ≤ s₁ ∧ s₁ ≤ 12 * c) (hs₂ : 1 ≤ s₂ ∧ s₂ ≤ 12 * c)
    (hs₃ : 1 ≤ s₃ ∧ s₃ ≤ 12 * c) (hs₄ : 1 ≤ s₄ ∧ s₄ ≤ 12 * c)
    (hO : IsPartitionOf ([k₁ * (12 * c) + r₁, k₂ * (12 * c) + r₂,
        k₃ * (12 * c) + r₃, k₄ * (12 * c) + r₄] ++ tail) n p)
    (hsum : (q₁ + q₂ + q₃ + q₄) * (12 * c) + (s₁ + s₂ + s₃ + s₄) =
        (k₁ + k₂ + k₃ + k₄) * (12 * c) + (r₁ + r₂ + r₃ + r₄))
    (hxor : q₁ ^^^ q₂ ^^^ q₃ ^^^ q₄ = k₁ ^^^ k₂ ^^^ k₃ ^^^ k₄)
    (hval : targetOptVal c [s₁, s₂, s₃, s₄] = targetOptVal c [r₁, r₂, r₃, r₄]) :
    IsPartitionOf ([q₁ * (12 * c) + s₁, q₂ * (12 * c) + s₂,
        q₃ * (12 * c) + s₃, q₄ * (12 * c) + s₄] ++ tail) n p ∧
      targetOptVal c ([q₁ * (12 * c) + s₁, q₂ * (12 * c) + s₂,
          q₃ * (12 * c) + s₃, q₄ * (12 * c) + s₄] ++ tail) =
        targetOptVal c ([k₁ * (12 * c) + r₁, k₂ * (12 * c) + r₂,
          k₃ * (12 * c) + r₃, k₄ * (12 * c) + r₄] ++ tail) := by
  refine ⟨isPartitionOf_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · have hlen := hO.length_eq
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
  · intro x hx
    rcases List.mem_append.mp hx with hx1 | hx2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1
      rcases hx1 with rfl | rfl | rfl | rfl <;> omega
    · exact hO.one_le (List.mem_append_right _ hx2)
  · have hs := hO.sum_eq
    simp only [List.sum_append, List.sum_cons, List.sum_nil] at hs ⊢; linarith
  · simp only [targetOptVal_append]
    rw [targetOptVal_four_mul_add hc hs₁ hs₂ hs₃ hs₄,
      targetOptVal_four_mul_add hc hr₁ hr₂ hr₃ hr₄, hxor, hval]

private lemma lift_validRemRepl_append {c n p k₁ k₂ k₃ k₄ r₁ r₂ r₃ r₄ : ℕ}
    {P : ℕ → Prop} {tail L' : List ℕ} (hc : 2 ≤ c)
    (hP_per : ∀ k r, 1 ≤ r → (P (k * (12 * c) + r) ↔ P r))
    (hr₁ : 1 ≤ r₁ ∧ r₁ ≤ 12 * c) (hr₂ : 1 ≤ r₂ ∧ r₂ ≤ 12 * c)
    (hr₃ : 1 ≤ r₃ ∧ r₃ ≤ 12 * c) (hr₄ : 1 ≤ r₄ ∧ r₄ ≤ 12 * c)
    (hO : IsPartitionOf ([k₁ * (12 * c) + r₁, k₂ * (12 * c) + r₂,
        k₃ * (12 * c) + r₃, k₄ * (12 * c) + r₄] ++ tail) n p)
    (hrepl : ValidRemRepl c P [r₁, r₂, r₃, r₄] L') :
    ∃ O', IsPartitionOf O' n p ∧ (∃ u ∈ O', ¬ P u) ∧
      targetOptVal c O' = targetOptVal c ([k₁ * (12 * c) + r₁, k₂ * (12 * c) + r₂,
        k₃ * (12 * c) + r₃, k₄ * (12 * c) + r₄] ++ tail) := by
  obtain ⟨hlen', hbds', hsum', ⟨w, hwL', hwnot⟩, hval'⟩ := hrepl
  rcases L' with _ | ⟨s₁, _ | ⟨s₂, _ | ⟨s₃, _ | ⟨s₄, _ | _⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hlen' <;> try omega
  have hs₁ := hbds' s₁ (by simp); have hs₂ := hbds' s₂ (by simp)
  have hs₃ := hbds' s₃ (by simp); have hs₄ := hbds' s₄ (by simp)
  simp only [List.sum_cons, List.sum_nil] at hsum'
  obtain ⟨hO', hval_eq⟩ := replace_four_head k₁ k₂ k₃ k₄ r₁ r₂ r₃ r₄ k₁ k₂ k₃ k₄ s₁ s₂ s₃ s₄
    hc hr₁ hr₂ hr₃ hr₄ hs₁ hs₂ hs₃ hs₄ hO (by linarith) rfl hval'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hwL'
  rcases hwL' with rfl | rfl | rfl | rfl
  · exact ⟨_, hO', ⟨k₁ * (12 * c) + w, by simp, fun h ↦ hwnot ((hP_per k₁ w hs₁.1).mp h)⟩, hval_eq⟩
  · exact ⟨_, hO', ⟨k₂ * (12 * c) + w, by simp, fun h ↦ hwnot ((hP_per k₂ w hs₂.1).mp h)⟩, hval_eq⟩
  · exact ⟨_, hO', ⟨k₃ * (12 * c) + w, by simp, fun h ↦ hwnot ((hP_per k₃ w hs₃.1).mp h)⟩, hval_eq⟩
  · exact ⟨_, hO', ⟨k₄ * (12 * c) + w, by simp, fun h ↦ hwnot ((hP_per k₄ w hs₄.1).mp h)⟩, hval_eq⟩

private lemma not_isOutnumber_of_bounds {c r : ℕ} (hc : 2 ≤ c) (hr1 : 1 ≤ r) (hr2 : r ≤ 12 * c)
    (hne : r ≠ 2 * c ∧ r ≠ 4 * c ∧ r ≠ 4 * c + 1 ∧ r ≠ 6 * c ∧ r ≠ 8 * c ∧
      r ≠ 10 * c ∧ r ≠ 12 * c) : ¬ IsOutnumber c r := by
  intro h
  rcases (isOutnumber_iff_mem_firstPeriod hc hr1 hr2).mp h with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma not_isOutnumber_two_mul_sub_two {c a : ℕ} (hc : 2 ≤ c) (ha1 : 1 ≤ a) (ha6 : a ≤ 6) :
    ¬ IsOutnumber c (2 * a * c - 2) := by
  rcases (by omega : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact not_isOutnumber_of_bounds hc (by omega) (by omega) (by omega)

private lemma not_isInnumber_of_bounds {c r : ℕ} (hc : 2 ≤ c) (hr1 : 1 ≤ r) (hr2 : r ≤ 12 * c)
    (hne : r ≠ 1 ∧ r ≠ 2 * c + 1 ∧ r ≠ 4 * c + 1 ∧ r ≠ 4 * c + 2 ∧ r ≠ 6 * c + 1 ∧
      r ≠ 8 * c + 1 ∧ r ≠ 10 * c + 1) : ¬ IsInnumber c r := by
  intro h
  rcases (isInnumber_iff_mem_firstPeriod hc hr1 hr2).mp h with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma targetNimSeq_two_mul_add_one {c : ℕ} (hc : 2 ≤ c) :
    targetNimSeq c (2 * c + 1) = 2 := by
  simpa using targetNimSeq_row1 (c := c) (j := 0) (by omega) (by omega)

private lemma targetNimSeq_four_mul_add_two {c : ℕ} (hc : 2 ≤ c) :
    targetNimSeq c (4 * c + 2) = 4 := by
  simpa [show 4 * c + 1 + 1 = 4 * c + 2 by omega] using
    targetNimSeq_row2_pos (c := c) (j := 1) (by omega) le_rfl (by omega)

private lemma targetNimSeq_six_mul_add_one {c : ℕ} (hc : 2 ≤ c) :
    targetNimSeq c (6 * c + 1) = 3 := by
  simpa using targetNimSeq_row3 (c := c) (j := 0) (by omega) (by omega)

private lemma targetNimSeq_eight_mul_add_one {c : ℕ} (hc : 2 ≤ c) :
    targetNimSeq c (8 * c + 1) = 4 := by
  simpa using targetNimSeq_row4 (c := c) (j := 0) (by omega) (by omega)

private lemma targetNimSeq_eight_mul_add_two {c : ℕ} (hc : 2 ≤ c) :
    targetNimSeq c (8 * c + 2) = 5 := by
  simpa [show 8 * c + 1 + 1 = 8 * c + 2 by omega] using
    targetNimSeq_row4 (c := c) (j := 1) (by omega) (by omega)

private lemma targetNimSeq_ten_mul_add_one {c : ℕ} (hc : 2 ≤ c) :
    targetNimSeq c (10 * c + 1) = 6 := by
  simpa using targetNimSeq_row5 (c := c) (j := 0) (by omega) (by omega)

/-! ### 2. Exiting Partition Replacement and Persistence -/

private lemma exists_two_mul_of_isOutnumber {c y : ℕ} (hc : 2 ≤ c)
    (hy : IsOutnumber c y) (hy_le : y ≤ 12 * c) (hy_ne : y ≠ 4 * c + 1) :
    ∃ a, 1 ≤ a ∧ a ≤ 6 ∧ y = 2 * a * c := by
  rcases (isOutnumber_iff_mem_firstPeriod hc hy.1 hy_le).mp hy with
    rfl | rfl | hy41 | rfl | rfl | rfl | rfl
  · exact ⟨1, le_rfl, by decide, by ring⟩
  · exact ⟨2, by decide, by decide, by ring⟩
  · exact (hy_ne hy41).elim
  · exact ⟨3, by decide, by decide, by ring⟩
  · exact ⟨4, by decide, by decide, by ring⟩
  · exact ⟨5, by decide, by decide, by ring⟩
  · exact ⟨6, by decide, le_rfl, by ring⟩

private lemma lemma10_repeat_mul {c x y : ℕ} (z : ℕ) (hc : 2 ≤ c)
    (hx1 : 1 ≤ x) (hx_le : x ≤ 10 * c)
    (hy : IsOutnumber c y) (hy_le : y ≤ 12 * c) (hy_ne : y ≠ 4 * c + 1)
    (hz1 : 1 ≤ z) (hz_le : z ≤ 12 * c) :
    ∃ L', ValidRemRepl c (IsOutnumber c) [x, x, y, z] L' := by
  obtain ⟨a, ha1, ha6, rfl⟩ := exists_two_mul_of_isOutnumber hc hy hy_le hy_ne
  have h2lo : 4 ≤ 2 * a * c := by nlinarith
  have h2hi : 2 * a * c ≤ 12 * c := by nlinarith
  refine ⟨[x + 1, x + 1, 2 * a * c - 2, z], rfl, fun w hw ↦ ?_, ?_,
    ⟨2 * a * c - 2, by simp, not_isOutnumber_two_mul_sub_two hc ha1 ha6⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩
  · simp only [List.sum_cons, List.sum_nil]; omega
  · simp only [targetOptVal_cons, targetOptVal_nil, Nat.xor_zero]
    have h := targetNimSeq_ob3_2 hc ha1 x
    simp only [← Nat.xor_assoc] at h ⊢; rw [h.symm]

private lemma lemma10_rem_all_even_not_nodup {c : ℕ} (hc : 2 ≤ c) {L : List ℕ}
    (hlen : L.length = 4)
    (hL : ∀ x ∈ L, IsOutnumber c x ∧ x ≤ 12 * c ∧ x ≠ 4 * c + 1)
    (hcnt : L.count (12 * c) ≤ 1) (hnd : ¬ L.Nodup) :
    ∃ L', ValidRemRepl c (IsOutnumber c) L L' := by
  obtain ⟨x, rest, hperm⟩ := perm_of_not_nodup hnd
  have hrl : rest.length = 2 := by
    have h := hperm.length_eq; simp only [hlen, List.length_cons] at h; omega
  obtain ⟨y, z, rfl⟩ := length_two_eq hrl
  have hx_spec := hL x (hperm.symm.mem_iff.mp (by simp))
  have hy_spec := hL y (hperm.symm.mem_iff.mp (by simp))
  have hz_spec := hL z (hperm.symm.mem_iff.mp (by simp))
  have hx_ne : x ≠ 12 * c := by
    rintro rfl
    have hcnt2 : 2 ≤ (12 * c :: 12 * c :: [y, z]).count (12 * c) := by simp
    rw [← hperm.count_eq] at hcnt2; omega
  obtain ⟨a, _, ha6, hxeq⟩ := exists_two_mul_of_isOutnumber hc hx_spec.1 hx_spec.2.1 hx_spec.2.2
  have ha5 : a ≤ 5 := by
    rcases eq_or_lt_of_le ha6 with rfl | hlt
    · exact (hx_ne (by linarith)).elim
    · omega
  obtain ⟨L', hrepl⟩ := lemma10_repeat_mul z hc hx_spec.1.1 (by nlinarith)
    hy_spec.1 hy_spec.2.1 hy_spec.2.2 hz_spec.1.1 hz_spec.2.1
  exact ⟨L', hrepl.of_perm hperm⟩

private lemma lemma10_rem_all_even {c : ℕ} (hc : 2 ≤ c) {L : List ℕ} (hlen : L.length = 4)
    (hL : ∀ x ∈ L, IsOutnumber c x ∧ x ≤ 12 * c ∧ x ≠ 4 * c + 1)
    (hcnt : L.count (12 * c) ≤ 1) :
    ∃ L', ValidRemRepl c (IsOutnumber c) L L' := by
  by_cases hnd : L.Nodup
  · let S := [2 * c, 4 * c, 6 * c, 8 * c, 10 * c, 12 * c]
    have hSnd : S.Nodup := by simp [S]; omega
    have hS_out : ∀ z ∈ S, IsOutnumber c z ∧ z ≤ 12 * c ∧ z ≠ 4 * c + 1 := by
      intro z hz; simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨(isOutnumber_iff_mem_firstPeriod hc (by omega) (by omega)).mpr (by omega),
          by omega, by omega⟩
    have hsub : ∀ x ∈ L, x ∈ S := by
      intro x hx
      obtain ⟨a, ha1, ha6, rfl⟩ := exists_two_mul_of_isOutnumber hc (hL x hx).1 (hL x hx).2.1
        (hL x hx).2.2
      rcases (by omega : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6) with
        rfl | rfl | rfl | rfl | rfl | rfl <;> simp [S]
    have hsum := sum_map_count_eq_length hSnd hsub
    simp only [S, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hlen] at hsum
    have hc2 := count_le_one_of_nodup (2 * c) hnd
    have hc4 := count_le_one_of_nodup (4 * c) hnd
    have hc6 := count_le_one_of_nodup (6 * c) hnd
    have hc8 := count_le_one_of_nodup (8 * c) hnd
    have hc10 := count_le_one_of_nodup (10 * c) hnd
    have hc12 := count_le_one_of_nodup (12 * c) hnd
    have hpig : (L.count (2 * c) = 1 ∧ L.count (12 * c) = 1 ∧
          ((L.count (4 * c) = 1 ∨ L.count (10 * c) = 1) ∨
            (L.count (6 * c) = 1 ∨ L.count (8 * c) = 1))) ∨
        (L.count (4 * c) = 1 ∧ L.count (10 * c) = 1 ∧
          (L.count (6 * c) = 1 ∨ L.count (8 * c) = 1)) ∨
        (L.count (6 * c) = 1 ∧ L.count (8 * c) = 1 ∧
          (L.count (4 * c) = 1 ∨ L.count (10 * c) = 1)) := by omega
    have hreduce : ∀ p₁ p₂ q₁ q₂ : ℕ,
        q₁ ∈ S → q₂ ∈ S → p₁ ≠ p₂ → q₁ ≠ 12 * c → q₂ ≠ 12 * c →
        p₁ + p₂ = q₁ + q₂ →
        targetNimSeq c p₁ ^^^ targetNimSeq c p₂ = targetNimSeq c q₁ ^^^ targetNimSeq c q₂ →
        p₁ ∈ L → p₂ ∈ L → (q₁ ∈ L ∨ q₂ ∈ L) →
        p₁ ≠ q₁ → p₂ ≠ q₁ → p₁ ≠ q₂ → p₂ ≠ q₂ →
        ∃ L', ValidRemRepl c (IsOutnumber c) L L' := by
      intro p₁ p₂ q₁ q₂ hq₁S hq₂S hpne hq₁12 hq₂12 hpq_sum hpq_xor
        hp₁L hp₂L hqL hp₁q₁ hp₂q₁ hp₁q₂ hp₂q₂
      obtain ⟨u, v, hperm, hM_nnd, hsum_eq, hval_eq⟩ := swap_pair_to_not_nodup hlen hpne
        hpq_sum hpq_xor hp₁L hp₂L hqL hp₁q₁ hp₂q₁ hp₁q₂ hp₂q₂
      let M := [q₁, q₂, u, v]
      have hM_out : ∀ x ∈ M, IsOutnumber c x ∧ x ≤ 12 * c ∧ x ≠ 4 * c + 1 := by
        intro x hx; simp only [M, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact hS_out x hq₁S
        · exact hS_out x hq₂S
        · exact hL x (hperm.symm.mem_iff.mp (by simp))
        · exact hL x (hperm.symm.mem_iff.mp (by simp))
      have hM_cnt : M.count (12 * c) ≤ 1 := by
        have hperm_cnt := hperm.count_eq (a := 12 * c); dsimp only [M]
        simp only [List.count_cons, List.count_nil, beq_iff_eq] at hperm_cnt ⊢
        split_ifs at hperm_cnt ⊢ <;> omega
      obtain ⟨L', h1, h2, h3, h4, h5⟩ :=
        lemma10_rem_all_even_not_nodup hc rfl hM_out hM_cnt hM_nnd
      exact ⟨L', h1, h2, h3.trans hsum_eq, h4, h5.trans hval_eq⟩
    have hm : ∀ x, L.count x = 1 → x ∈ L := fun x hx ↦ List.count_pos_iff.mp (by omega)
    have hx2_4 := (targetNimSeq_two_mul_xor_twelve_mul hc).trans
      (targetNimSeq_four_mul_xor_ten_mul hc).symm
    have hx2_6 := (targetNimSeq_two_mul_xor_twelve_mul hc).trans
      (targetNimSeq_six_mul_xor_eight_mul hc).symm
    have hx4_6 := (targetNimSeq_four_mul_xor_ten_mul hc).trans
      (targetNimSeq_six_mul_xor_eight_mul hc).symm
    rcases hpig with ⟨h2, h12, h410 | h68⟩ | ⟨h4, h10, h68⟩ | ⟨h6, h8, h410⟩
    · exact hreduce (2 * c) (12 * c) (4 * c) (10 * c) (by simp [S]) (by simp [S]) (by omega)
        (by omega) (by omega) (by omega) hx2_4 (hm _ h2) (hm _ h12) (h410.imp (hm _) (hm _))
        (by omega) (by omega) (by omega) (by omega)
    · exact hreduce (2 * c) (12 * c) (6 * c) (8 * c) (by simp [S]) (by simp [S]) (by omega)
        (by omega) (by omega) (by omega) hx2_6 (hm _ h2) (hm _ h12) (h68.imp (hm _) (hm _))
        (by omega) (by omega) (by omega) (by omega)
    · exact hreduce (4 * c) (10 * c) (6 * c) (8 * c) (by simp [S]) (by simp [S]) (by omega)
        (by omega) (by omega) (by omega) hx4_6 (hm _ h4) (hm _ h10) (h68.imp (hm _) (hm _))
        (by omega) (by omega) (by omega) (by omega)
    · exact hreduce (6 * c) (8 * c) (4 * c) (10 * c) (by simp [S]) (by simp [S]) (by omega)
        (by omega) (by omega) (by omega) hx4_6.symm (hm _ h6) (hm _ h8) (h410.imp (hm _) (hm _))
        (by omega) (by omega) (by omega) (by omega)
  · exact lemma10_rem_all_even_not_nodup hc hlen hL hcnt hnd

private lemma lemma10_rem_one_odd {c : ℕ} (hc : 2 ≤ c) {L : List ℕ} (hlen : L.length = 4)
    (hL : ∀ x ∈ L, IsOutnumber c x ∧ x ≤ 12 * c)
    (hcnt12 : L.count (12 * c) ≤ 1) (hcnt41 : L.count (4 * c + 1) = 1) :
    ∃ L', ValidRemRepl c (IsOutnumber c) L L' := by
  have hc1 : 1 ≤ c := by omega
  have hL_bds : ∀ x ∈ L, 1 ≤ x ∧ x ≤ 12 * c := fun x hx ↦ ⟨(hL x hx).1.1, (hL x hx).2⟩
  let M₃ := L.erase (4 * c + 1)
  have hp1 : L.Perm ((4 * c + 1) :: M₃) :=
    List.perm_cons_erase (List.count_pos_iff.mp (by omega))
  have hM₃_len : M₃.length = 3 := by
    have h := hp1.length_eq; simp only [hlen, List.length_cons] at h; omega
  have hM₃_no41 : 4 * c + 1 ∉ M₃ := by
    have h := hp1.count_eq (a := 4 * c + 1)
    simp only [List.count_cons_self] at h; exact List.count_eq_zero.mp (by omega)
  have hM₃_spec : ∀ x ∈ M₃, IsOutnumber c x ∧ x ≤ 12 * c ∧ x ≠ 4 * c + 1 := by
    intro x hx
    have hxL := hp1.symm.mem_iff.mp (List.mem_cons_of_mem _ hx)
    exact ⟨(hL x hxL).1, (hL x hxL).2, fun heq ↦ hM₃_no41 (heq ▸ hx)⟩
  have hnot61 := not_isOutnumber_of_bounds (c := c) (r := 6 * c + 1) hc
    (by omega) (by omega) (by omega)
  by_cases hnd : M₃.Nodup
  · by_cases h4 : 4 * c ∈ M₃
    · exact validRemRepl_pair_of_erase hp1 hM₃_len hL_bds h4 (6 * c + 1) (2 * c)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hnot61 (by omega) (by
          rw [targetNimSeq_six_mul_add_one hc, targetNimSeq_two_mul hc1,
            targetNimSeq_four_mul_add_one hc1, targetNimSeq_four_mul hc1]; rfl)
    · by_cases h6 : 6 * c ∈ M₃
      · exact validRemRepl_pair_of_erase hp1 hM₃_len hL_bds h6 (8 * c + 1) (2 * c)
          ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          (not_isOutnumber_of_bounds hc (by omega) (by omega) (by omega)) (by omega) (by
            rw [targetNimSeq_eight_mul_add_one hc, targetNimSeq_two_mul hc1,
              targetNimSeq_four_mul_add_one hc1, targetNimSeq_six_mul hc1]; rfl)
      · by_cases h12 : 12 * c ∈ M₃
        · exact validRemRepl_pair_of_erase hp1 hM₃_len hL_bds h12 (6 * c + 1) (10 * c)
            ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hnot61 (by omega) (by
              rw [targetNimSeq_six_mul_add_one hc, targetNimSeq_ten_mul hc1,
                targetNimSeq_four_mul_add_one hc1, targetNimSeq_twelve_mul hc1]; rfl)
        · have hsub : ∀ x ∈ M₃, x = 2 * c ∨ x = 8 * c ∨ x = 10 * c := by
            intro x hx
            obtain ⟨a, ha1, ha6, hxeq⟩ := exists_two_mul_of_isOutnumber hc (hM₃_spec x hx).1
              (hM₃_spec x hx).2.1 (hM₃_spec x hx).2.2
            rcases (by omega : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6) with
              rfl | rfl | rfl | rfl | rfl | rfl
            · exact .inl (by linarith)
            · exact (h4 ((by linarith : x = 4 * c) ▸ hx)).elim
            · exact (h6 ((by linarith : x = 6 * c) ▸ hx)).elim
            · exact .inr (.inl (by linarith))
            · exact .inr (.inr (by linarith))
            · exact (h12 ((by linarith : x = 12 * c) ▸ hx)).elim
          have hpM := perm_three_of_nodup_subset hM₃_len hnd (by omega) (by omega) hsub
          have hpL : L.Perm [4 * c + 1, 2 * c, 8 * c, 10 * c] :=
            hp1.trans (List.Perm.cons _ hpM)
          refine ⟨[6 * c + 1, 6 * c, 6 * c, 6 * c], rfl, fun w hw ↦ ?_, ?_,
            ⟨6 * c + 1, by simp, hnot61⟩, ?_⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩
          · rw [hpL.sum_eq]; simp only [List.sum_cons, List.sum_nil]; omega
          · rw [targetOptVal_perm hpL]
            simp only [targetOptVal_cons, targetOptVal_nil, Nat.xor_zero]
            rw [targetNimSeq_six_mul_add_one hc, targetNimSeq_six_mul hc1,
              targetNimSeq_four_mul_add_one hc1, targetNimSeq_two_mul hc1,
              targetNimSeq_eight_mul hc1, targetNimSeq_ten_mul hc1]; decide
  · obtain ⟨x, rest, hp2⟩ := perm_of_not_nodup hnd
    have hrl : rest.length = 1 := by
      have h := hp2.length_eq; simp only [hM₃_len, List.length_cons] at h; omega
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp hrl
    have hpL : L.Perm [x, x, y, 4 * c + 1] :=
      hp1.trans ((List.Perm.cons _ hp2).trans
        ((List.Perm.swap x (4 * c + 1) (x :: [y])).trans
          (List.Perm.cons x ((List.Perm.swap x (4 * c + 1) [y]).trans
            (List.Perm.cons x (List.Perm.swap y (4 * c + 1) []))))))
    have hx_spec := hM₃_spec x (hp2.symm.mem_iff.mp (by simp))
    have hy_spec := hM₃_spec y (hp2.symm.mem_iff.mp (by simp))
    have hx_ne : x ≠ 12 * c := by
      rintro rfl
      have hcnt2 : 2 ≤ ([12 * c, 12 * c, y, 4 * c + 1] : List ℕ).count (12 * c) := by simp
      rw [← hpL.count_eq] at hcnt2; omega
    obtain ⟨a, _, ha6, hxeq⟩ := exists_two_mul_of_isOutnumber hc hx_spec.1 hx_spec.2.1 hx_spec.2.2
    have ha5 : a ≤ 5 := by
      rcases eq_or_lt_of_le ha6 with rfl | hlt
      · exact (hx_ne (by linarith)).elim
      · omega
    obtain ⟨L', hrepl⟩ := lemma10_repeat_mul (4 * c + 1) hc hx_spec.1.1 (by nlinarith)
      hy_spec.1 hy_spec.2.1 hy_spec.2.2 (by omega) (by omega)
    exact ⟨L', hrepl.of_perm hpL⟩

private lemma lemma10_rem_low_twelve {c : ℕ} (hc : 2 ≤ c) {L : List ℕ} (hlen : L.length = 4)
    (hL : ∀ x ∈ L, IsOutnumber c x ∧ x ≤ 12 * c) (hcnt12 : L.count (12 * c) ≤ 1) :
    ∃ L', ValidRemRepl c (IsOutnumber c) L L' := by
  have hc41_le : L.count (4 * c + 1) ≤ 4 := hlen ▸ List.count_le_length
  rcases (by omega : L.count (4 * c + 1) = 0 ∨ L.count (4 * c + 1) = 1 ∨
      (2 ≤ L.count (4 * c + 1) ∧ L.count (4 * c + 1) ≤ 3) ∨ L.count (4 * c + 1) = 4) with
    h0 | h1 | ⟨h2, h3⟩ | h4
  · exact lemma10_rem_all_even hc hlen
      (fun x hx ↦ ⟨(hL x hx).1, (hL x hx).2,
        fun heq ↦ List.count_eq_zero.mp h0 (heq ▸ hx)⟩) hcnt12
  · exact lemma10_rem_one_odd hc hlen hL hcnt12 h1
  · obtain ⟨rest, hperm⟩ := perm_of_count_ge_two h2
    have hrl : rest.length = 2 := by
      have h := hperm.length_eq; simp only [hlen, List.length_cons] at h; omega
    obtain ⟨u, v, rfl⟩ := length_two_eq hrl
    have hnot_both : ¬ (u = 4 * c + 1 ∧ v = 4 * c + 1) := by
      rintro ⟨rfl, rfl⟩
      have hcnt4 := hperm.count_eq (a := 4 * c + 1)
      simp only [List.count_cons_self, List.count_nil] at hcnt4; omega
    have hu_spec := hL u (hperm.symm.mem_iff.mp (by simp))
    have hv_spec := hL v (hperm.symm.mem_iff.mp (by simp))
    by_cases hu : u = 4 * c + 1
    · have hv : v ≠ 4 * c + 1 := fun hv ↦ hnot_both ⟨hu, hv⟩
      have hp' : L.Perm [4 * c + 1, 4 * c + 1, v, u] :=
        hperm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap v u [])))
      obtain ⟨L', hrepl⟩ := lemma10_repeat_mul (x := 4 * c + 1) u hc
        (by omega) (by omega) hv_spec.1 hv_spec.2 hv hu_spec.1.1 hu_spec.2
      exact ⟨L', hrepl.of_perm hp'⟩
    · obtain ⟨L', hrepl⟩ := lemma10_repeat_mul (x := 4 * c + 1) v hc
        (by omega) (by omega) hu_spec.1 hu_spec.2 hu hv_spec.1.1 hv_spec.2
      exact ⟨L', hrepl.of_perm hperm⟩
  · have hrep := eq_replicate_of_count_eq_length (h4.trans hlen.symm)
    rw [hlen] at hrep; subst hrep
    refine ⟨[4 * c + 2, 4 * c + 2, 4 * c, 4 * c], rfl, fun w hw ↦ ?_, ?_,
      ⟨4 * c + 2, by simp, not_isOutnumber_of_bounds hc (by omega) (by omega) (by omega)⟩,
      by simp [List.replicate]⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩
    · simp only [List.replicate, List.sum_cons, List.sum_nil]; omega

private lemma lemma10_high_twelve {c n p r₁ r₂ r₃ r₄ : ℕ} (k₁ k₂ k₃ k₄ : ℕ) {tail : List ℕ}
    (hc : 2 ≤ c)
    (hO : IsPartitionOf ([k₁ * (12 * c) + r₁, k₂ * (12 * c) + r₂,
        k₃ * (12 * c) + r₃, k₄ * (12 * c) + r₄] ++ tail) n p)
    (hr : ∀ x ∈ ([r₁, r₂, r₃, r₄] : List ℕ), IsOutnumber c x ∧ x ≤ 12 * c)
    (hcnt : 2 ≤ ([r₁, r₂, r₃, r₄] : List ℕ).count (12 * c)) :
    ∃ O', IsPartitionOf O' n p ∧ ¬ IsExitingPartition c O' ∧
      targetOptVal c O' = targetOptVal c ([k₁ * (12 * c) + r₁, k₂ * (12 * c) + r₂,
        k₃ * (12 * c) + r₃, k₄ * (12 * c) + r₄] ++ tail) := by
  obtain ⟨rest, hperm⟩ := perm_of_count_ge_two hcnt
  have hrl : rest.length = 2 := by
    have h := hperm.length_eq; simp only [List.length_cons, List.length_nil] at h; omega
  obtain ⟨y, z, rfl⟩ := length_two_eq hrl
  have hy := hr y (hperm.symm.mem_iff.mp (by simp))
  have hz := hr z (hperm.symm.mem_iff.mp (by simp))
  have hrem_choice : ∃ s₁ s₂ : ℕ, (1 ≤ s₁ ∧ s₁ ≤ 12 * c) ∧ (1 ≤ s₂ ∧ s₂ ≤ 12 * c) ∧
      s₁ + s₂ + 1 + 1 = y + z ∧
      targetOptVal c [s₁, s₂, 1, 1] = targetOptVal c [12 * c, 12 * c, y, z] := by
    by_cases hy41 : y = 4 * c + 1
    · by_cases hz41 : z = 4 * c + 1
      · subst hy41 hz41
        exact ⟨4 * c, 4 * c, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, by simp⟩
      · obtain ⟨a, ha1, _, rfl⟩ := exists_two_mul_of_isOutnumber hc hz.1 hz.2 hz41
        have h2lo : 4 ≤ 2 * a * c := by nlinarith
        refine ⟨y, 2 * a * c - 2, ⟨hy.1.1, hy.2⟩, ⟨by omega, by omega⟩, by omega, ?_⟩
        simp only [targetOptVal_cons, targetOptVal_nil, ← Nat.xor_assoc, Nat.xor_self,
          Nat.zero_xor, Nat.xor_zero]
        rw [← targetNimSeq_two_mul_eq_sub_two hc ha1]
    · obtain ⟨a, ha1, _, rfl⟩ := exists_two_mul_of_isOutnumber hc hy.1 hy.2 hy41
      have h2lo : 4 ≤ 2 * a * c := by nlinarith
      refine ⟨2 * a * c - 2, z, ⟨by omega, by omega⟩, ⟨hz.1.1, hz.2⟩, by omega, ?_⟩
      simp only [targetOptVal_cons, targetOptVal_nil, ← Nat.xor_assoc, Nat.xor_self,
        Nat.zero_xor, Nat.xor_zero]
      rw [← targetNimSeq_two_mul_eq_sub_two hc ha1]
  obtain ⟨s₁, s₂, hs₁, hs₂, hs_sum, hs_val⟩ := hrem_choice
  let K := k₁ + k₂ + k₃ + k₄
  let X := k₁ ^^^ k₂ ^^^ k₃ ^^^ k₄
  obtain ⟨hXK_le, hXK_par⟩ := four_xor_le_sum_and_parity k₁ k₂ k₃ k₄
  let m := (K + 2 - X) / 2
  have hm_sum : X + m + m + 0 = K + 2 := by dsimp only [m]; omega
  have hm_xor : X ^^^ m ^^^ m ^^^ 0 = X := by
    rw [Nat.xor_zero, show X ^^^ m ^^^ m = X ^^^ (m ^^^ m) by ac_rfl, Nat.xor_self, Nat.xor_zero]
  have hlsum := hperm.sum_eq; simp only [List.sum_cons, List.sum_nil] at hlsum
  have hr_bds : ∀ x ∈ ([r₁, r₂, r₃, r₄] : List ℕ), 1 ≤ x ∧ x ≤ 12 * c :=
    fun x hx ↦ ⟨(hr x hx).1.1, (hr x hx).2⟩
  obtain ⟨hO', hval'⟩ := replace_four_head k₁ k₂ k₃ k₄ r₁ r₂ r₃ r₄ X m m 0 s₁ s₂ 1 1 hc
    (hr_bds r₁ (by simp)) (hr_bds r₂ (by simp)) (hr_bds r₃ (by simp)) (hr_bds r₄ (by simp))
    hs₁ hs₂ ⟨le_rfl, by omega⟩ ⟨le_rfl, by omega⟩ hO
    (by rw [hm_sum, hs_sum]; dsimp only [K]; linarith) hm_xor
    (hs_val.trans (targetOptVal_perm hperm.symm))
  refine ⟨_, hO', fun hall ↦ ?_, hval'⟩
  exact not_isOutnumber_of_bounds hc le_rfl (by omega) (by omega)
    (isExitingPartition_iff.mp hall 1 (by simp))

private lemma exists_nonExiting_targetOptVal_eq {c n p : ℕ} {O : List ℕ}
    (hc : 2 ≤ c) (hp : 4 ≤ p) (hO : IsPartitionOf O n p) (hext : IsExitingPartition c O) :
    ∃ O', IsPartitionOf O' n p ∧ ¬ IsExitingPartition c O' ∧
      targetOptVal c O' = targetOptVal c O := by
  obtain ⟨h₁, h₂, h₃, h₄, tail, rfl⟩ := length_four_split hO.length_eq hp
  have hh₁ := isExitingPartition_iff.mp hext h₁ (by simp)
  have hh₂ := isExitingPartition_iff.mp hext h₂ (by simp)
  have hh₃ := isExitingPartition_iff.mp hext h₃ (by simp)
  have hh₄ := isExitingPartition_iff.mp hext h₄ (by simp)
  obtain ⟨k₁, r₁, hr₁1, hr₁2, rfl⟩ := exists_mul_twelve_add hc hh₁.1
  obtain ⟨k₂, r₂, hr₂1, hr₂2, rfl⟩ := exists_mul_twelve_add hc hh₂.1
  obtain ⟨k₃, r₃, hr₃1, hr₃2, rfl⟩ := exists_mul_twelve_add hc hh₃.1
  obtain ⟨k₄, r₄, hr₄1, hr₄2, rfl⟩ := exists_mul_twelve_add hc hh₄.1
  have hr_all : ∀ x ∈ ([r₁, r₂, r₃, r₄] : List ℕ), IsOutnumber c x ∧ x ≤ 12 * c := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨(isOutnumber_mul_twelve_add hr₁1).mp hh₁, hr₁2⟩
    · exact ⟨(isOutnumber_mul_twelve_add hr₂1).mp hh₂, hr₂2⟩
    · exact ⟨(isOutnumber_mul_twelve_add hr₃1).mp hh₃, hr₃2⟩
    · exact ⟨(isOutnumber_mul_twelve_add hr₄1).mp hh₄, hr₄2⟩
  by_cases hcnt : 2 ≤ ([r₁, r₂, r₃, r₄] : List ℕ).count (12 * c)
  · exact lemma10_high_twelve k₁ k₂ k₃ k₄ hc hO hr_all hcnt
  · obtain ⟨L', hrepl⟩ := lemma10_rem_low_twelve hc rfl hr_all (by omega)
    obtain ⟨O', hO', ⟨u, hu, hunot⟩, hval'⟩ := lift_validRemRepl_append hc
      (fun _ _ hr ↦ isOutnumber_mul_twelve_add hr)
      ⟨hr₁1, hr₁2⟩ ⟨hr₂1, hr₂2⟩ ⟨hr₃1, hr₃2⟩ ⟨hr₄1, hr₄2⟩ hO hrepl
    exact ⟨O', hO', fun hall ↦ hunot (isExitingPartition_iff.mp hall u hu), hval'⟩

/-- For `2 ≤ c` and `4 ≤ p`, assuming `cutGrundy {1, 2 * c}` agrees with `targetNimSeq c` up to
`n - 3`, every exiting `p`-part partition `O` of `n` has the same nim-value as some non-exiting
`p`-part partition `O'` of `n`. -/
theorem exists_nonExiting_partition_eq_nimVal_sub_three_le {c n p : ℕ} {O : List ℕ}
    (hc : 2 ≤ c) (hp : 4 ≤ p)
    (hG : ∀ m, 1 ≤ m → m ≤ n - 3 → cutGrundy {1, 2 * c} m = targetNimSeq c m)
    (hO : IsPartitionOf O n p) (hext : IsExitingPartition c O) :
    ∃ O', IsPartitionOf O' n p ∧ ¬ IsExitingPartition c O' ∧
      optionNimVal {1, 2 * c} O' = optionNimVal {1, 2 * c} O := by
  obtain ⟨O', hO', hnot, heq⟩ := exists_nonExiting_targetOptVal_eq hc hp hO hext
  refine ⟨O', hO', hnot, ?_⟩
  rw [optionNimVal_eq_targetOptVal_of_isPartitionOf_four hp hG hO' le_rfl,
    optionNimVal_eq_targetOptVal_of_isPartitionOf_four hp hG hO le_rfl, heq]

/-- For `2 ≤ c` and `4 ≤ p`, assuming `cutGrundy {1, 2 * c}` agrees with `targetNimSeq c` up to
`n`, every exiting `p`-part partition `O` of `n` has the same nim-value as some non-exiting
`p`-part partition `O'` of `n`. -/
theorem exists_nonExiting_partition_eq_nimVal_le {c n p : ℕ} {O : List ℕ}
    (hc : 2 ≤ c) (hp : 4 ≤ p)
    (hG : ∀ m, 1 ≤ m → m ≤ n → cutGrundy {1, 2 * c} m = targetNimSeq c m)
    (hO : IsPartitionOf O n p) (hext : IsExitingPartition c O) :
    ∃ O', IsPartitionOf O' n p ∧ ¬ IsExitingPartition c O' ∧
      optionNimVal {1, 2 * c} O' = optionNimVal {1, 2 * c} O :=
  exists_nonExiting_partition_eq_nimVal_sub_three_le hc hp
    (fun m hm1 hm2 ↦ hG m hm1 (by omega)) hO hext

private lemma exists_partition_targetOptVal_xor_one_of_not_exiting {c n p : ℕ} {O : List ℕ}
    (hc : 2 ≤ c) (hO : IsPartitionOf O n p) (hnot : ¬ IsExitingPartition c O) :
    ∃ O', IsPartitionOf O' (n + 1) p ∧ targetOptVal c O' = targetOptVal c O ^^^ 1 := by
  rw [isExitingPartition_iff] at hnot; push Not at hnot
  obtain ⟨h, hhO, hh_not⟩ := hnot
  obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hhO
  obtain ⟨_, hseq⟩ := not_isInnumber_add_one_of_not_isOutnumber hc (hO.one_le (by simp)) hh_not
  exact ⟨L₁ ++ (h + 1) :: L₂, isPartitionOf_replace_middle hO (by omega) (by omega),
    by simp only [targetOptVal_append, targetOptVal_cons, hseq]; ac_rfl⟩

/-- For `2 ≤ c` and `4 ≤ p`, assuming `cutGrundy {1, 2 * c}` agrees with `targetNimSeq c` up to
`n - 2`, if `v ∈ nimSet n p {1, 2 * c}`, then `v ^^^ 1 ∈ nimSet (n + 1) p {1, 2 * c}`. -/
theorem mem_nimSet_succ_xor_one_sub_two_le {c n p v : ℕ}
    (hc : 2 ≤ c) (hp : 4 ≤ p)
    (hG : ∀ m, 1 ≤ m → m ≤ n - 2 → cutGrundy {1, 2 * c} m = targetNimSeq c m)
    (hv : v ∈ nimSet n p {1, 2 * c}) :
    v ^^^ 1 ∈ nimSet (n + 1) p {1, 2 * c} := by
  obtain ⟨O, hO, rfl⟩ := mem_nimSet_iff.mp hv
  have hex_non : ∃ O₁, IsPartitionOf O₁ n p ∧ ¬ IsExitingPartition c O₁ ∧
      targetOptVal c O₁ = targetOptVal c O := by
    by_cases hext : IsExitingPartition c O
    · exact exists_nonExiting_targetOptVal_eq hc hp hO hext
    · exact ⟨O, hO, hext, rfl⟩
  obtain ⟨O₁, hO₁, hnot₁, heq₁⟩ := hex_non
  obtain ⟨O₂, hO₂, heq₂⟩ := exists_partition_targetOptVal_xor_one_of_not_exiting hc hO₁ hnot₁
  refine mem_nimSet_iff.mpr ⟨O₂, hO₂, ?_⟩
  rw [optionNimVal_eq_targetOptVal_of_isPartitionOf_four hp hG hO₂ (by omega),
    optionNimVal_eq_targetOptVal_of_isPartitionOf_four hp hG hO (by omega), heq₂, heq₁]

/-- For `2 ≤ c` and `4 ≤ p`, assuming `cutGrundy {1, 2 * c}` agrees with `targetNimSeq c` up to
`n`, if `v ∈ nimSet n p {1, 2 * c}`, then `v ^^^ 1 ∈ nimSet (n + 1) p {1, 2 * c}`. -/
theorem mem_nimSet_succ_xor_one_le {c n p v : ℕ}
    (hc : 2 ≤ c) (hp : 4 ≤ p)
    (hG : ∀ m, 1 ≤ m → m ≤ n → cutGrundy {1, 2 * c} m = targetNimSeq c m)
    (hv : v ∈ nimSet n p {1, 2 * c}) :
    v ^^^ 1 ∈ nimSet (n + 1) p {1, 2 * c} :=
  mem_nimSet_succ_xor_one_sub_two_le hc hp (fun m hm1 hm2 ↦ hG m hm1 (by omega)) hv

/-! ### 3. Entering Partition Counterexample and Sharp Replacement -/

/-- For every `c ≥ 2`, the `4`-part partition `O = [12 * c + 1, 24 * c + 1, 48 * c + 1, 96 * c + 1]`
of `n = 15 * (12 * c) + 4` is an entering partition with `1 ∉ O`, yet whenever
`cutGrundy {1, 2 * c}` agrees with `targetNimSeq c` up to `15 * (12 * c) + 4`, no non-entering
`4`-part partition of `15 * (12 * c) + 4` has the same nim-value as `O`. -/
theorem not_exists_nonEntering_partition_eq_nimVal_le {c : ℕ} (hc : 2 ≤ c)
    (hG : ∀ m, 1 ≤ m → m ≤ 15 * (12 * c) + 4 → cutGrundy {1, 2 * c} m = targetNimSeq c m) :
    let O := [12 * c + 1, 24 * c + 1, 48 * c + 1, 96 * c + 1]
    IsPartitionOf O (15 * (12 * c) + 4) 4 ∧
      IsEnteringPartition c O ∧
      1 ∉ O ∧
      ¬ ∃ O', IsPartitionOf O' (15 * (12 * c) + 4) 4 ∧ ¬ IsEnteringPartition c O' ∧
        optionNimVal {1, 2 * c} O' = optionNimVal {1, 2 * c} O := by
  intro O
  have hc1 : 1 ≤ c := by omega
  have hO_eq : O = [1 * (12 * c) + 1, 2 * (12 * c) + 1, 4 * (12 * c) + 1, 8 * (12 * c) + 1] := by
    dsimp only [O]
    rw [Nat.one_mul, show 24 * c = 2 * (12 * c) by ring,
      show 48 * c = 4 * (12 * c) by ring, show 96 * c = 8 * (12 * c) by ring]
  have hO_part : IsPartitionOf O (15 * (12 * c) + 4) 4 := by
    refine isPartitionOf_iff.mpr ⟨rfl, fun x hx ↦ ?_, ?_⟩
    · simp only [O, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> omega
    · simp only [O, List.sum_cons, List.sum_nil]; omega
  have hO_ent : IsEnteringPartition c O := by
    rw [hO_eq, isEnteringPartition_iff]; intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      exact (isInnumber_mul_twelve_add le_rfl).mpr (isInnumber_one hc)
  refine ⟨hO_part, hO_ent, by simp [O]; omega, ?_⟩
  rintro ⟨O', hO', hnot_ent, hval⟩
  rw [optionNimVal_eq_targetOptVal_of_isPartitionOf_four le_rfl hG hO' (by omega),
    optionNimVal_eq_targetOptVal_of_isPartitionOf_four le_rfl hG hO_part (by omega)] at hval
  have hO_val : targetOptVal c O = 120 := by
    rw [hO_eq, targetOptVal_four_mul_add hc ⟨le_rfl, by omega⟩ ⟨le_rfl, by omega⟩
      ⟨le_rfl, by omega⟩ ⟨le_rfl, by omega⟩]; simp [targetNimSeq_one hc1]
  rw [hO_val] at hval
  obtain ⟨x₁, x₂, x₃, x₄, tail, rfl⟩ := length_four_split hO'.length_eq le_rfl
  have htail : tail = [] := by
    have h := hO'.length_eq; simp only [List.length_append, List.length_cons, List.length_nil] at h
    exact List.length_eq_zero_iff.mp (by omega)
  subst htail; simp only [List.append_nil] at hO' hnot_ent hval
  obtain ⟨q₁, s₁, hs₁1, hs₁2, rfl⟩ := exists_mul_twelve_add hc (hO'.one_le (h := x₁) (by simp))
  obtain ⟨q₂, s₂, hs₂1, hs₂2, rfl⟩ := exists_mul_twelve_add hc (hO'.one_le (h := x₂) (by simp))
  obtain ⟨q₃, s₃, hs₃1, hs₃2, rfl⟩ := exists_mul_twelve_add hc (hO'.one_le (h := x₃) (by simp))
  obtain ⟨q₄, s₄, hs₄1, hs₄2, rfl⟩ := exists_mul_twelve_add hc (hO'.one_le (h := x₄) (by simp))
  rw [targetOptVal_four_mul_add hc ⟨hs₁1, hs₁2⟩ ⟨hs₂1, hs₂2⟩ ⟨hs₃1, hs₃2⟩ ⟨hs₄1, hs₄2⟩] at hval
  have hlt8 := targetOptVal_four_lt_eight hc ⟨hs₁1, hs₁2⟩ ⟨hs₂1, hs₂2⟩ ⟨hs₃1, hs₃2⟩ ⟨hs₄1, hs₄2⟩
  have hq_ge : 15 ≤ q₁ + q₂ + q₃ + q₄ :=
    le_trans (by omega : 15 ≤ q₁ ^^^ q₂ ^^^ q₃ ^^^ q₄)
      (four_xor_le_sum_and_parity q₁ q₂ q₃ q₄).1
  have hsum_eq := hO'.sum_eq; simp only [List.sum_cons, List.sum_nil] at hsum_eq
  have hsum_split : (q₁ + q₂ + q₃ + q₄) * (12 * c) + (s₁ + s₂ + s₃ + s₄) = 15 * (12 * c) + 4 := by
    linarith
  have hq15 : q₁ + q₂ + q₃ + q₄ = 15 := by nlinarith
  rw [hq15] at hsum_split
  rcases (by omega : s₁ = 1 ∧ s₂ = 1 ∧ s₃ = 1 ∧ s₄ = 1) with ⟨rfl, rfl, rfl, rfl⟩
  apply hnot_ent; rw [isEnteringPartition_iff]; intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    exact (isInnumber_mul_twelve_add le_rfl).mpr (isInnumber_one hc)

private lemma exists_two_mul_add_one_of_isInnumber {c y : ℕ} (hc : 2 ≤ c)
    (hy : IsInnumber c y) (hy_le : y ≤ 12 * c) (hy1 : y ≠ 1)
    (hy41 : y ≠ 4 * c + 1) (hy42 : y ≠ 4 * c + 2) :
    ∃ a, 1 ≤ a ∧ a ≤ 5 ∧ a % 6 ≠ 2 ∧ y = 2 * a * c + 1 := by
  rcases (isInnumber_iff_mem_firstPeriod hc hy.1 hy_le).mp hy with
    h | rfl | h | h | rfl | rfl | rfl
  · exact (hy1 h).elim
  · exact ⟨1, le_rfl, by decide, by decide, by ring⟩
  · exact (hy41 h).elim
  · exact (hy42 h).elim
  · exact ⟨3, by decide, by decide, by decide, by ring⟩
  · exact ⟨4, by decide, by decide, by decide, by ring⟩
  · exact ⟨5, by decide, le_rfl, by decide, by ring⟩

private lemma innumber_gt_one_bounds {c x : ℕ} (hc : 2 ≤ c) (hx : IsInnumber c x)
    (hx_le : x ≤ 12 * c) (hx1 : x ≠ 1) : 2 * c + 1 ≤ x ∧ x ≤ 10 * c + 1 := by
  rcases (isInnumber_iff_mem_firstPeriod hc hx.1 hx_le).mp hx with
    h | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hx1 h).elim
  all_goals omega

private lemma not_isInnumber_succ_of_innumber_ne {c y : ℕ} (hc : 2 ≤ c)
    (hy : IsInnumber c y) (hy_le : y ≤ 12 * c) (hy1 : y ≠ 1) (hy41 : y ≠ 4 * c + 1) :
    ¬ IsInnumber c (y + 1) := by
  intro h
  rcases (isInnumber_iff_mem_firstPeriod hc hy.1 hy_le).mp hy with
    h0 | rfl | h0 | rfl | rfl | rfl | rfl <;>
    first
    | exact hy1 h0
    | exact hy41 h0
    | (rcases (isInnumber_iff_mem_firstPeriod hc (by omega) (by omega)).mp h with
        h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> omega)

private lemma not_isInnumber_two_mul_add_three {c a : ℕ} (hc : 2 ≤ c)
    (ha1 : 1 ≤ a) (ha5 : a ≤ 5) : ¬ IsInnumber c (2 * a * c + 3) := by
  rcases (by omega : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5) with
    rfl | rfl | rfl | rfl | rfl <;>
    exact not_isInnumber_of_bounds hc (by omega) (by omega) (by omega)

private lemma lemma12_repeat_distinct_step {c x u : ℕ} (v : ℕ) (hc : 2 ≤ c)
    (hx : 2 * c + 1 ≤ x ∧ x ≤ 10 * c + 1)
    (hu : IsInnumber c u) (hu_le : u ≤ 12 * c) (hu1 : u ≠ 1) (hu41 : u ≠ 4 * c + 1)
    (hv : 1 ≤ v ∧ v ≤ 12 * c) :
    ∃ L', ValidRemRepl c (IsInnumber c) [x, x, u, v] L' := by
  by_cases hu42 : u = 4 * c + 2
  · subst hu42
    refine ⟨[x - 1, x - 1, 4 * c + 4, v], rfl, fun w hw ↦ ?_, ?_,
      ⟨4 * c + 4, by simp, not_isInnumber_of_bounds hc (by omega) (by omega) (by omega)⟩, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩
    · simp only [List.sum_cons, List.sum_nil]; omega
    · simp only [targetOptVal_cons, targetOptVal_nil, Nat.xor_zero]
      have h := targetNimSeq_ob3_4 hc (a := 2) rfl (x - 1)
      rw [show x - 1 + 1 = x by omega, show 2 * 2 * c + 2 = 4 * c + 2 by ring,
        show 2 * 2 * c + 4 = 4 * c + 4 by ring] at h
      simp only [← Nat.xor_assoc] at h ⊢; rw [h.symm]
  · obtain ⟨a, ha1, ha5, ha_mod, rfl⟩ :=
      exists_two_mul_add_one_of_isInnumber hc hu hu_le hu1 hu41 hu42
    have h2hi : 2 * a * c ≤ 10 * c := by nlinarith
    refine ⟨[x - 1, x - 1, 2 * a * c + 3, v], rfl, fun w hw ↦ ?_, ?_,
      ⟨2 * a * c + 3, by simp, not_isInnumber_two_mul_add_three hc ha1 ha5⟩, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩
    · simp only [List.sum_cons, List.sum_nil]; omega
    · simp only [targetOptVal_cons, targetOptVal_nil, Nat.xor_zero]
      have h := targetNimSeq_ob3_3 hc ha_mod (x - 1)
      rw [show x - 1 + 1 = x by omega] at h
      simp only [← Nat.xor_assoc] at h ⊢; rw [h.symm]

private lemma lemma12_repeat_in {c : ℕ} (hc : 2 ≤ c) {L : List ℕ} (hlen : L.length = 4)
    (hL : ∀ x ∈ L, IsInnumber c x ∧ x ≤ 12 * c ∧ x ≠ 1) (hnd : ¬ L.Nodup) :
    ∃ L', ValidRemRepl c (IsInnumber c) L L' := by
  obtain ⟨x, rest, hperm⟩ := perm_of_not_nodup hnd
  have hrl : rest.length = 2 := by
    have h := hperm.length_eq; simp only [hlen, List.length_cons] at h; omega
  obtain ⟨y, z, rfl⟩ := length_two_eq hrl
  have hx_sp := hL x (hperm.symm.mem_iff.mp (by simp))
  have hy_sp := hL y (hperm.symm.mem_iff.mp (by simp))
  have hz_sp := hL z (hperm.symm.mem_iff.mp (by simp))
  have hx_bd := innumber_gt_one_bounds hc hx_sp.1 hx_sp.2.1 hx_sp.2.2
  have hy_bd := innumber_gt_one_bounds hc hy_sp.1 hy_sp.2.1 hy_sp.2.2
  by_cases hyz : y = z
  · subst hyz
    by_cases hy41 : y = 4 * c + 1
    · subst hy41
      refine ⟨[x + 1, x + 1, 4 * c, 4 * c], rfl, fun w hw ↦ ?_, ?_,
        ⟨4 * c, by simp, not_isInnumber_of_bounds hc (by omega) (by omega) (by omega)⟩,
        by rw [targetOptVal_perm hperm]; simp⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩
      · rw [hperm.sum_eq]; simp only [List.sum_cons, List.sum_nil]; omega
    · refine ⟨[y + 1, y + 1, x - 1, x - 1], rfl, fun w hw ↦ ?_, ?_,
        ⟨y + 1, by simp, not_isInnumber_succ_of_innumber_ne hc hy_sp.1 hy_sp.2.1 hy_sp.2.2 hy41⟩,
        by rw [targetOptVal_perm hperm]; simp⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩
      · rw [hperm.sum_eq]; simp only [List.sum_cons, List.sum_nil]; omega
  · by_cases hy41 : y = 4 * c + 1
    · have hz41 : z ≠ 4 * c + 1 := fun hz ↦ hyz (hy41.trans hz.symm)
      have hp' : L.Perm [x, x, z, y] :=
        hperm.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap z y [])))
      obtain ⟨L', hrepl⟩ := lemma12_repeat_distinct_step y hc hx_bd
        hz_sp.1 hz_sp.2.1 hz_sp.2.2 hz41 ⟨hy_sp.1.1, hy_sp.2.1⟩
      exact ⟨L', hrepl.of_perm hp'⟩
    · obtain ⟨L', hrepl⟩ := lemma12_repeat_distinct_step z hc hx_bd
        hy_sp.1 hy_sp.2.1 hy_sp.2.2 hy41 ⟨hz_sp.1.1, hz_sp.2.1⟩
      exact ⟨L', hrepl.of_perm hperm⟩

private lemma lemma12_nodup_with_42 {c : ℕ} (hc : 2 ≤ c) {L : List ℕ} (hlen : L.length = 4)
    (hL : ∀ x ∈ L, IsInnumber c x ∧ x ≤ 12 * c ∧ x ≠ 1) (hnd : L.Nodup) (h42 : 4 * c + 2 ∈ L) :
    ∃ L', ValidRemRepl c (IsInnumber c) L L' := by
  have hc1 : 1 ≤ c := by omega
  have hL_bds : ∀ x ∈ L, 1 ≤ x ∧ x ≤ 12 * c := fun x hx ↦ ⟨(hL x hx).1.1, (hL x hx).2.1⟩
  let M₃ := L.erase (4 * c + 2)
  have hp1 : L.Perm ((4 * c + 2) :: M₃) := List.perm_cons_erase h42
  have hM₃_len : M₃.length = 3 := by
    have h := hp1.length_eq; simp only [hlen, List.length_cons] at h; omega
  have hM₃_nd : M₃.Nodup := (List.nodup_cons.mp (hp1.nodup_iff.mp hnd)).2
  have hM₃_no42 : 4 * c + 2 ∉ M₃ := (List.nodup_cons.mp (hp1.nodup_iff.mp hnd)).1
  have hnot82 := not_isInnumber_of_bounds (c := c) (r := 8 * c + 2) hc
    (by omega) (by omega) (by omega)
  by_cases h41 : 4 * c + 1 ∈ M₃
  · exact validRemRepl_pair_of_erase hp1 hM₃_len hL_bds h41 (8 * c + 2) 1
      ⟨by omega, by omega⟩ ⟨le_rfl, by omega⟩ hnot82 (by omega) (by
        rw [targetNimSeq_eight_mul_add_two hc, targetNimSeq_one hc1,
          targetNimSeq_four_mul_add_two hc, targetNimSeq_four_mul_add_one hc1]; rfl)
  · by_cases h61 : 6 * c + 1 ∈ M₃
    · exact validRemRepl_pair_of_erase hp1 hM₃_len hL_bds h61 (8 * c + 2) (2 * c + 1)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hnot82 (by omega) (by
          rw [targetNimSeq_eight_mul_add_two hc, targetNimSeq_two_mul_add_one hc,
            targetNimSeq_four_mul_add_two hc, targetNimSeq_six_mul_add_one hc]; rfl)
    · have hsub : ∀ x ∈ M₃, x = 2 * c + 1 ∨ x = 8 * c + 1 ∨ x = 10 * c + 1 := by
        intro x hx
        have hxL := hp1.symm.mem_iff.mp (List.mem_cons_of_mem _ hx)
        rcases (isInnumber_iff_mem_firstPeriod hc (hL x hxL).1.1 (hL x hxL).2.1).mp
            (hL x hxL).1 with h1 | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ((hL x hxL).2.2 h1).elim
        · exact .inl rfl
        · exact (h41 hx).elim
        · exact (hM₃_no42 hx).elim
        · exact (h61 hx).elim
        · exact .inr (.inl rfl)
        · exact .inr (.inr rfl)
      have hpM := perm_three_of_nodup_subset hM₃_len hM₃_nd (by omega) (by omega) hsub
      have hpL : L.Perm [4 * c + 2, 2 * c + 1, 8 * c + 1, 10 * c + 1] :=
        hp1.trans (List.Perm.cons _ hpM)
      refine ⟨[4 * c + 4, 1, 10 * c, 10 * c], rfl, fun w hw ↦ ?_, ?_,
        ⟨10 * c, by simp, not_isInnumber_of_bounds hc (by omega) (by omega) (by omega)⟩, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩
      · rw [hpL.sum_eq]; simp only [List.sum_cons, List.sum_nil]; omega
      · rw [targetOptVal_perm hpL]
        simp only [targetOptVal_cons, targetOptVal_nil, Nat.xor_zero]
        have h44 : targetNimSeq c (4 * c + 4) = targetNimSeq c (4 * c + 2) := by
          simpa [show 2 * 2 * c + 2 = 4 * c + 2 by ring,
            show 2 * 2 * c + 4 = 4 * c + 4 by ring] using
            (targetNimSeq_two_mul_add_two_eq_add_four hc (a := 2) rfl).symm
        rw [h44, targetNimSeq_four_mul_add_two hc, targetNimSeq_one hc1,
          targetNimSeq_ten_mul hc1, targetNimSeq_two_mul_add_one hc,
          targetNimSeq_eight_mul_add_one hc, targetNimSeq_ten_mul_add_one hc]; decide

private lemma lemma12_no_one_in_rem {c : ℕ} (hc : 2 ≤ c) {L : List ℕ} (hlen : L.length = 4)
    (hL : ∀ x ∈ L, IsInnumber c x ∧ x ≤ 12 * c ∧ x ≠ 1) :
    ∃ L', ValidRemRepl c (IsInnumber c) L L' := by
  have hc1 : 1 ≤ c := by omega
  by_cases hnd : L.Nodup
  · by_cases h42 : 4 * c + 2 ∈ L
    · exact lemma12_nodup_with_42 hc hlen hL hnd h42
    · let S := [2 * c + 1, 4 * c + 1, 6 * c + 1, 8 * c + 1, 10 * c + 1]
      have hSnd : S.Nodup := by simp [S]; omega
      have hS_in : ∀ z ∈ S, IsInnumber c z ∧ z ≤ 12 * c ∧ z ≠ 1 := by
        intro z hz; simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨(isInnumber_iff_mem_firstPeriod hc (by omega) (by omega)).mpr (by omega),
            by omega, by omega⟩
      have hsub : ∀ x ∈ L, x ∈ S := by
        intro x hx
        rcases (isInnumber_iff_mem_firstPeriod hc (hL x hx).1.1 (hL x hx).2.1).mp (hL x hx).1 with
          h1 | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ((hL x hx).2.2 h1).elim
        · simp [S]
        · simp [S]
        · exact (h42 hx).elim
        · simp [S]
        · simp [S]
        · simp [S]
      have hsum := sum_map_count_eq_length hSnd hsub
      simp only [S, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hlen] at hsum
      have hc2 := count_le_one_of_nodup (2 * c + 1) hnd
      have hc4 := count_le_one_of_nodup (4 * c + 1) hnd
      have hc6 := count_le_one_of_nodup (6 * c + 1) hnd
      have hc8 := count_le_one_of_nodup (8 * c + 1) hnd
      have hc10 := count_le_one_of_nodup (10 * c + 1) hnd
      have hpig : (L.count (4 * c + 1) = 1 ∧ L.count (10 * c + 1) = 1 ∧
            (L.count (6 * c + 1) = 1 ∨ L.count (8 * c + 1) = 1)) ∨
          (L.count (6 * c + 1) = 1 ∧ L.count (8 * c + 1) = 1 ∧
            (L.count (4 * c + 1) = 1 ∨ L.count (10 * c + 1) = 1)) := by omega
      have hswap : ∀ p₁ p₂ q₁ q₂ : ℕ,
          q₁ ∈ S → q₂ ∈ S → p₁ ≠ p₂ → p₁ + p₂ = q₁ + q₂ →
          targetNimSeq c p₁ ^^^ targetNimSeq c p₂ = targetNimSeq c q₁ ^^^ targetNimSeq c q₂ →
          p₁ ∈ L → p₂ ∈ L → (q₁ ∈ L ∨ q₂ ∈ L) →
          p₁ ≠ q₁ → p₂ ≠ q₁ → p₁ ≠ q₂ → p₂ ≠ q₂ →
          ∃ L', ValidRemRepl c (IsInnumber c) L L' := by
        intro p₁ p₂ q₁ q₂ hq₁S hq₂S hpne hpq_sum hpq_xor
          hp₁L hp₂L hqL hp₁q₁ hp₂q₁ hp₁q₂ hp₂q₂
        obtain ⟨u, v, hperm, hM_nnd, hsum_eq, hval_eq⟩ := swap_pair_to_not_nodup hlen hpne
          hpq_sum hpq_xor hp₁L hp₂L hqL hp₁q₁ hp₂q₁ hp₁q₂ hp₂q₂
        let M := [q₁, q₂, u, v]
        have hM_in : ∀ x ∈ M, IsInnumber c x ∧ x ≤ 12 * c ∧ x ≠ 1 := by
          intro x hx; simp only [M, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact hS_in x hq₁S
          · exact hS_in x hq₂S
          · exact hL x (hperm.symm.mem_iff.mp (by simp))
          · exact hL x (hperm.symm.mem_iff.mp (by simp))
        obtain ⟨L', g1, g2, g3, g4, g5⟩ := lemma12_repeat_in hc rfl hM_in hM_nnd
        exact ⟨L', g1, g2, g3.trans hsum_eq, g4, g5.trans hval_eq⟩
      have hm : ∀ x, L.count x = 1 → x ∈ L := fun x hx ↦ List.count_pos_iff.mp (by omega)
      have hxor_7 : targetNimSeq c (4 * c + 1) ^^^ targetNimSeq c (10 * c + 1) =
          targetNimSeq c (6 * c + 1) ^^^ targetNimSeq c (8 * c + 1) := by
        rw [targetNimSeq_four_mul_add_one hc1, targetNimSeq_ten_mul_add_one hc,
          targetNimSeq_six_mul_add_one hc, targetNimSeq_eight_mul_add_one hc]; rfl
      rcases hpig with ⟨h4, h10, h68⟩ | ⟨h6, h8, h410⟩
      · exact hswap (4 * c + 1) (10 * c + 1) (6 * c + 1) (8 * c + 1) (by simp [S]) (by simp [S])
          (by omega) (by omega) hxor_7 (hm _ h4) (hm _ h10) (h68.imp (hm _) (hm _))
          (by omega) (by omega) (by omega) (by omega)
      · exact hswap (6 * c + 1) (8 * c + 1) (4 * c + 1) (10 * c + 1) (by simp [S]) (by simp [S])
          (by omega) (by omega) hxor_7.symm (hm _ h6) (hm _ h8) (h410.imp (hm _) (hm _))
          (by omega) (by omega) (by omega) (by omega)
  · exact lemma12_repeat_in hc hlen hL hnd

private lemma exists_nonEntering_or_mem_one_targetOptVal_eq {c n p : ℕ} {O : List ℕ}
    (hc : 2 ≤ c) (hp : 4 ≤ p) (hO : IsPartitionOf O n p) (hent : IsEnteringPartition c O) :
    ∃ O', IsPartitionOf O' n p ∧ (¬ IsEnteringPartition c O' ∨ 1 ∈ O') ∧
      targetOptVal c O' = targetOptVal c O := by
  obtain ⟨h₁, h₂, h₃, h₄, tail, rfl⟩ := length_four_split hO.length_eq hp
  have hh₁ := isEnteringPartition_iff.mp hent h₁ (by simp)
  have hh₂ := isEnteringPartition_iff.mp hent h₂ (by simp)
  have hh₃ := isEnteringPartition_iff.mp hent h₃ (by simp)
  have hh₄ := isEnteringPartition_iff.mp hent h₄ (by simp)
  obtain ⟨k₁, r₁, hr₁1, hr₁2, rfl⟩ := exists_mul_twelve_add hc hh₁.1
  obtain ⟨k₂, r₂, hr₂1, hr₂2, rfl⟩ := exists_mul_twelve_add hc hh₂.1
  obtain ⟨k₃, r₃, hr₃1, hr₃2, rfl⟩ := exists_mul_twelve_add hc hh₃.1
  obtain ⟨k₄, r₄, hr₄1, hr₄2, rfl⟩ := exists_mul_twelve_add hc hh₄.1
  let L := [r₁, r₂, r₃, r₄]
  have hr_bds : ∀ x ∈ L, 1 ≤ x ∧ x ≤ 12 * c := by
    intro x hx; simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨hr₁1, hr₁2⟩
    · exact ⟨hr₂1, hr₂2⟩
    · exact ⟨hr₃1, hr₃2⟩
    · exact ⟨hr₄1, hr₄2⟩
  by_cases h1L : 1 ∈ L
  · have hp1 : L.Perm (1 :: L.erase 1) := List.perm_cons_erase h1L
    have hrl : (L.erase 1).length = 3 := by
      have hLlen : L.length = 4 := rfl
      have h := hp1.length_eq; rw [hLlen, List.length_cons] at h; omega
    rcases heq_er : L.erase 1 with _ | ⟨s₂, _ | ⟨s₃, _ | ⟨s₄, _ | _⟩⟩⟩ <;>
      rw [heq_er] at hrl <;> simp only [List.length_cons, List.length_nil] at hrl <;> try omega
    rw [heq_er] at hp1
    have hs₂ := hr_bds s₂ (hp1.symm.mem_iff.mp (by simp))
    have hs₃ := hr_bds s₃ (hp1.symm.mem_iff.mp (by simp))
    have hs₄ := hr_bds s₄ (hp1.symm.mem_iff.mp (by simp))
    let K := k₁ + k₂ + k₃ + k₄
    let X := k₁ ^^^ k₂ ^^^ k₃ ^^^ k₄
    obtain ⟨hXK_le, hXK_par⟩ := four_xor_le_sum_and_parity k₁ k₂ k₃ k₄
    let m := (K - X) / 2
    have hm_sum : 0 + X + m + m = K := by dsimp only [m]; omega
    have hm_xor : 0 ^^^ X ^^^ m ^^^ m = X := by
      rw [Nat.zero_xor, show X ^^^ m ^^^ m = X ^^^ (m ^^^ m) by ac_rfl, Nat.xor_self, Nat.xor_zero]
    have hlsum := hp1.sum_eq; dsimp only [L] at hlsum
    simp only [List.sum_cons, List.sum_nil] at hlsum
    obtain ⟨hO', hval'⟩ := replace_four_head k₁ k₂ k₃ k₄ r₁ r₂ r₃ r₄ 0 X m m 1 s₂ s₃ s₄ hc
      ⟨hr₁1, hr₁2⟩ ⟨hr₂1, hr₂2⟩ ⟨hr₃1, hr₃2⟩ ⟨hr₄1, hr₄2⟩ ⟨le_rfl, by omega⟩ hs₂ hs₃ hs₄ hO
      (by rw [hm_sum]; dsimp only [K]; linarith) hm_xor (targetOptVal_perm hp1.symm)
    exact ⟨_, hO', .inr (by simp), hval'⟩
  · have hL_in : ∀ x ∈ L, IsInnumber c x ∧ x ≤ 12 * c ∧ x ≠ 1 := by
      intro x hx
      have hne : x ≠ 1 := fun heq ↦ h1L (heq ▸ hx)
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨(isInnumber_mul_twelve_add hr₁1).mp hh₁, hr₁2, hne⟩
      · exact ⟨(isInnumber_mul_twelve_add hr₂1).mp hh₂, hr₂2, hne⟩
      · exact ⟨(isInnumber_mul_twelve_add hr₃1).mp hh₃, hr₃2, hne⟩
      · exact ⟨(isInnumber_mul_twelve_add hr₄1).mp hh₄, hr₄2, hne⟩
    obtain ⟨L', hrepl⟩ := lemma12_no_one_in_rem hc rfl hL_in
    obtain ⟨O', hO', ⟨u, hu, hunot⟩, hval'⟩ := lift_validRemRepl_append hc
      (fun _ _ hr ↦ isInnumber_mul_twelve_add hr)
      ⟨hr₁1, hr₁2⟩ ⟨hr₂1, hr₂2⟩ ⟨hr₃1, hr₃2⟩ ⟨hr₄1, hr₄2⟩ hO hrepl
    exact ⟨O', hO', .inl fun hall ↦ hunot (isEnteringPartition_iff.mp hall u hu), hval'⟩

/-- For `2 ≤ c` and `4 ≤ p`, assuming `cutGrundy {1, 2 * c}` agrees with `targetNimSeq c` up to
`n - 3`, every entering `p`-part partition `O` of `n` with `1 ∉ O` has the same nim-value as a
distinct `p`-part partition `O' ≠ O` of `n` that either is non-entering or contains `1`. -/
theorem exists_nonEntering_or_mem_one_partition_eq_nimVal_sub_three_le {c n p : ℕ} {O : List ℕ}
    (hc : 2 ≤ c) (hp : 4 ≤ p)
    (hG : ∀ m, 1 ≤ m → m ≤ n - 3 → cutGrundy {1, 2 * c} m = targetNimSeq c m)
    (hO : IsPartitionOf O n p) (hent : IsEnteringPartition c O) (hno1 : 1 ∉ O) :
    ∃ O', IsPartitionOf O' n p ∧ O' ≠ O ∧ (¬ IsEnteringPartition c O' ∨ 1 ∈ O') ∧
      optionNimVal {1, 2 * c} O' = optionNimVal {1, 2 * c} O := by
  obtain ⟨O', hO', hchoice, heq⟩ := exists_nonEntering_or_mem_one_targetOptVal_eq hc hp hO hent
  have hne : O' ≠ O := by
    rintro rfl
    rcases hchoice with hnot | h1
    · exact hnot hent
    · exact hno1 h1
  refine ⟨O', hO', hne, hchoice, ?_⟩
  rw [optionNimVal_eq_targetOptVal_of_isPartitionOf_four hp hG hO' le_rfl,
    optionNimVal_eq_targetOptVal_of_isPartitionOf_four hp hG hO le_rfl, heq]

/-- For `2 ≤ c` and `4 ≤ p`, assuming `cutGrundy {1, 2 * c}` agrees with `targetNimSeq c` up to
`n`, every entering `p`-part partition `O` of `n` with `1 ∉ O` has the same nim-value as a
distinct `p`-part partition `O' ≠ O` of `n` that either is non-entering or contains `1`. -/
theorem exists_nonEntering_or_mem_one_partition_eq_nimVal_le {c n p : ℕ} {O : List ℕ}
    (hc : 2 ≤ c) (hp : 4 ≤ p)
    (hG : ∀ m, 1 ≤ m → m ≤ n → cutGrundy {1, 2 * c} m = targetNimSeq c m)
    (hO : IsPartitionOf O n p) (hent : IsEnteringPartition c O) (hno1 : 1 ∉ O) :
    ∃ O', IsPartitionOf O' n p ∧ O' ≠ O ∧ (¬ IsEnteringPartition c O' ∨ 1 ∈ O') ∧
      optionNimVal {1, 2 * c} O' = optionNimVal {1, 2 * c} O :=
  exists_nonEntering_or_mem_one_partition_eq_nimVal_sub_three_le hc hp
    (fun m hm1 hm2 ↦ hG m hm1 (by omega)) hO hent hno1

/-! ### 4. Diagonal Nim-Set Recursion -/

private lemma exists_partition_targetOptVal_xor_one_of_not_entering {c n p : ℕ} {O : List ℕ}
    (hc : 2 ≤ c) (hO : IsPartitionOf O (n + 1) p) (hnot : ¬ IsEnteringPartition c O) :
    ∃ O', IsPartitionOf O' n p ∧ targetOptVal c O = targetOptVal c O' ^^^ 1 := by
  rw [isEnteringPartition_iff] at hnot; push Not at hnot
  obtain ⟨h, hhO, hh_not⟩ := hnot
  obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hhO
  obtain ⟨hh2, _, hseq⟩ := not_isOutnumber_sub_one_of_not_isInnumber hc (hO.one_le (by simp)) hh_not
  exact ⟨L₁ ++ (h - 1) :: L₂, isPartitionOf_replace_middle hO (by omega) (by omega),
    by simp only [targetOptVal_append, targetOptVal_cons, hseq]; ac_rfl⟩

private lemma targetOptVal_eq_zero_of_all_one {c : ℕ} (hc : 2 ≤ c) :
    ∀ {O : List ℕ}, (∀ h ∈ O, h = 1) → targetOptVal c O = 0
  | [], _ => rfl
  | h :: t, hall => by
    rw [targetOptVal_cons, hall h List.mem_cons_self, targetNimSeq_one (by omega), Nat.zero_xor,
      targetOptVal_eq_zero_of_all_one hc (fun x hx ↦ hall x (List.mem_cons_of_mem h hx))]

private lemma targetOptVal_eq_zero_of_isPartitionOf_self {c q : ℕ} (hc : 2 ≤ c) {O : List ℕ}
    (hO : IsPartitionOf O q q) : targetOptVal c O = 0 :=
  targetOptVal_eq_zero_of_all_one hc fun h hh ↦ by
    have h1 := hO.one_le hh; have hle := hO.le_of_mem hh; omega

private lemma targetNimSet_succ_succ_eq {c p : ℕ} (hc : 2 ≤ c) (hp : 4 ≤ p) :
    ∀ n, {v | ∃ O, IsPartitionOf O (n + 1) (p + 1) ∧ targetOptVal c O = v} =
      {v | ∃ O, IsPartitionOf O n p ∧ targetOptVal c O = v}
  | n => by
    by_cases hlt : n < p
    · ext v; simp only [Set.mem_ofPred_eq]
      exact ⟨fun ⟨O, hO, _⟩ ↦ by have := hO.le_sum; omega,
        fun ⟨O, hO, _⟩ ↦ by have := hO.le_sum; omega⟩
    · rcases eq_or_lt_of_le (Nat.le_of_not_lt hlt) with rfl | hgt
      · ext v; simp only [Set.mem_ofPred_eq]
        refine ⟨fun ⟨O, hO, hv⟩ ↦ ⟨List.replicate n 1, isPartitionOf_replicate_one n, ?_⟩,
          fun ⟨O, hO, hv⟩ ↦ ⟨List.replicate (n + 1) 1, isPartitionOf_replicate_one (n + 1), ?_⟩⟩ <;>
          rw [targetOptVal_eq_zero_of_isPartitionOf_self hc (isPartitionOf_replicate_one _),
            ← hv, targetOptVal_eq_zero_of_isPartitionOf_self hc hO]
      · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        have ih := targetNimSet_succ_succ_eq hc hp k
        ext v; simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨O, hO, rfl⟩
          have hex : ∃ O', IsPartitionOf O' (k + 2) (p + 1) ∧
              (¬ IsEnteringPartition c O' ∨ 1 ∈ O') ∧ targetOptVal c O' = targetOptVal c O := by
            by_cases hent : IsEnteringPartition c O
            · exact exists_nonEntering_or_mem_one_targetOptVal_eq hc (by omega) hO hent
            · exact ⟨O, hO, .inl hent, rfl⟩
          obtain ⟨O', hO', hnot_ent | h1_mem, heq⟩ := hex
          · obtain ⟨O₁, hO₁, heq₁⟩ :=
              exists_partition_targetOptVal_xor_one_of_not_entering hc hO' hnot_ent
            have hmem_ih : targetOptVal c O₁ ∈
                {w | ∃ Q, IsPartitionOf Q (k + 1) (p + 1) ∧ targetOptVal c Q = w} := ⟨O₁, hO₁, rfl⟩
            rw [ih] at hmem_ih; obtain ⟨O₂, hO₂, heq₂⟩ := hmem_ih
            have hex₂ : ∃ O₃, IsPartitionOf O₃ k p ∧ ¬ IsExitingPartition c O₃ ∧
                targetOptVal c O₃ = targetOptVal c O₂ := by
              by_cases hext : IsExitingPartition c O₂
              · exact exists_nonExiting_targetOptVal_eq hc hp hO₂ hext
              · exact ⟨O₂, hO₂, hext, rfl⟩
            obtain ⟨O₃, hO₃, hnot_ext, heq₃⟩ := hex₂
            obtain ⟨O₄, hO₄, heq₄⟩ :=
              exists_partition_targetOptVal_xor_one_of_not_exiting hc hO₃ hnot_ext
            exact ⟨O₄, hO₄, by rw [heq₄, heq₃, heq₂, ← heq₁, heq]⟩
          · obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem h1_mem
            refine ⟨L₁ ++ L₂, isPartitionOf_iff.mpr ⟨?_, fun x hx ↦ ?_, ?_⟩,
              by rw [← heq]; simp [targetNimSeq_one (by omega : 1 ≤ c)]⟩
            · have hl := hO'.length_eq; simp only [List.length_append, List.length_cons] at hl ⊢
              omega
            · rcases List.mem_append.mp hx with hx1 | hx2 <;>
                [exact hO'.one_le (by simp [hx1]); exact hO'.one_le (by simp [hx2])]
            · have hs := hO'.sum_eq; simp only [List.sum_append, List.sum_cons] at hs ⊢; omega
        · rintro ⟨O, hO, rfl⟩
          have hcons : IsPartitionOf (1 :: O) (k + 2) (p + 1) := by
            simpa [Nat.add_comm 1 (k + 1)] using isPartitionOf_cons le_rfl hO
          exact ⟨1 :: O, hcons, by simp [targetNimSeq_one (by omega : 1 ≤ c)]⟩

/-- For `2 ≤ c` and `4 ≤ p`, assuming `cutGrundy {1, 2 * c}` agrees with `targetNimSeq c` up to
`n - 3`, `nimSet (n + 1) (p + 1) {1, 2 * c} = nimSet n p {1, 2 * c}`. -/
theorem nimSet_succ_succ_eq_sub_three_le {c n p : ℕ}
    (hc : 2 ≤ c) (hp : 4 ≤ p)
    (hG : ∀ m, 1 ≤ m → m ≤ n - 3 → cutGrundy {1, 2 * c} m = targetNimSeq c m) :
    nimSet (n + 1) (p + 1) {1, 2 * c} = nimSet n p {1, 2 * c} := by
  have hlhs : nimSet (n + 1) (p + 1) {1, 2 * c} =
      {v | ∃ O, IsPartitionOf O (n + 1) (p + 1) ∧ targetOptVal c O = v} := by
    ext v; simp only [mem_nimSet_iff, Set.mem_ofPred_eq]
    exact exists_congr fun O ↦ and_congr_right fun hO ↦ by
      rw [optionNimVal_eq_targetOptVal_of_isPartitionOf_five (by omega) hG hO (by omega)]
  have hrhs : nimSet n p {1, 2 * c} =
      {v | ∃ O, IsPartitionOf O n p ∧ targetOptVal c O = v} := by
    ext v; simp only [mem_nimSet_iff, Set.mem_ofPred_eq]
    exact exists_congr fun O ↦ and_congr_right fun hO ↦ by
      rw [optionNimVal_eq_targetOptVal_of_isPartitionOf_four hp hG hO le_rfl]
  rw [hlhs, hrhs, targetNimSet_succ_succ_eq hc hp n]

/-- For `2 ≤ c` and `4 ≤ p`, assuming `cutGrundy {1, 2 * c}` agrees with `targetNimSeq c` up to
`n`, `nimSet (n + 1) (p + 1) {1, 2 * c} = nimSet n p {1, 2 * c}`. -/
theorem nimSet_succ_succ_eq_le {c n p : ℕ}
    (hc : 2 ≤ c) (hp : 4 ≤ p)
    (hG : ∀ m, 1 ≤ m → m ≤ n → cutGrundy {1, 2 * c} m = targetNimSeq c m) :
    nimSet (n + 1) (p + 1) {1, 2 * c} = nimSet n p {1, 2 * c} :=
  nimSet_succ_succ_eq_sub_three_le hc hp fun m hm1 hm2 ↦ hG m hm1 (by omega)

end Papers.arxiv_2203_02457
