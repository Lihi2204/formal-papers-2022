module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tomislav Došlić and Luka Podrug, "Identities for full-history Horadam sequences", arXiv:2212.06734
(2022-12-13 preprint), https://arxiv.org/abs/2212.06734. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2212_06734.MasterIdentity

/-!
# Full-History Linear-Weight (`a_k = k`) Applications of the Master Identity

Formalization of the full-history linear-weight application (`a_k = k` for `k ≥ 0`) from Section 4
of Tomislav Došlić and Luka Podrug, *Identities for full-history Horadam sequences*
(`main.tex`, lines 654–695), deriving `S_n = F_{2n}`, the sum of
even-indexed Fibonacci numbers, the addition formula for `S_{n+k}` from `master_identity_finite`,
the even-index Fibonacci addition formula `F_{2n+2k}`, and the quadruple-index factorizations of
`F_{4n}`.

## Main declarations

- **Linear-weight sequence `S_n` (`a_k = k`)**:
  - `Papers.arxiv_2212_06734.linearWeightSeq`,
    `Papers.arxiv_2212_06734.linearWeightSeq_def`,
    `Papers.arxiv_2212_06734.linearWeightSeq_zero`,
    `Papers.arxiv_2212_06734.linearWeightSeq_eq_sum_range`,
    `Papers.arxiv_2212_06734.linearWeightSeq_eq_fib_two_mul`,
    `Papers.arxiv_2212_06734.linearWeightSeq_add`.
- **Even- and quadruple-index Fibonacci identities**:
  - `Papers.arxiv_2212_06734.sum_Icc_fib_two_mul`,
    `Papers.arxiv_2212_06734.fib_two_mul_add`,
    `Papers.arxiv_2212_06734.fib_four_mul`.
- **Concrete non-vacuous check**:
  - `Papers.arxiv_2212_06734.linear_weights_identities_check`.
-/

@[expose] public section

namespace Papers.arxiv_2212_06734

open Finset

/-- Full-history colored tiling sequence for linear weights `a k = k`:
`S_0 = 1`, `S_m = 0` for `m < 0`, and `S_n = ∑_{i=0}^{n-1} (n - i) S_i` for `1 ≤ n`. -/
noncomputable def linearWeightSeq (n : ℤ) : ℕ :=
  fullHistorySeq id n

/-- Definitional unfolding of `Papers.arxiv_2212_06734.linearWeightSeq`. -/
theorem linearWeightSeq_def (n : ℤ) : linearWeightSeq n = fullHistorySeq id n := rfl

/-- Initial value `linearWeightSeq 0 = 1`. -/
@[simp]
theorem linearWeightSeq_zero : linearWeightSeq 0 = 1 :=
  fullHistorySeq_zero id

/-- Full-history recurrence for `linearWeightSeq`: for `1 ≤ n`,
`S_n = ∑_{i=0}^{n-1} (n - i) S_i`. -/
theorem linearWeightSeq_eq_sum_range {n : ℕ} (hn : 1 ≤ n) :
    linearWeightSeq n = ∑ i ∈ Finset.range n, (n - i) * linearWeightSeq i := by
  simpa only [linearWeightSeq_def, id_eq] using fullHistorySeq_eq_sum_range id hn

private lemma linearWeightSeq_eq_sum_Icc {n : ℕ} (hn : 1 ≤ n) :
    linearWeightSeq n = ∑ j ∈ Finset.Icc 1 n, j * linearWeightSeq ((n : ℤ) - j) := by
  simpa only [linearWeightSeq_def, id_eq] using fullHistorySeq_eq_sum_Icc id hn

/-- Sum of even-indexed Fibonacci numbers:
`∑_{j=1}^n F_{2j} = F_{2n+1} - 1` for all `n : ℕ`. -/
theorem sum_Icc_fib_two_mul (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, Nat.fib (2 * j) = Nat.fib (2 * n + 1) - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hpos : 1 ≤ Nat.fib (2 * n + 1) := Nat.fib_pos.mpr (by omega)
    rw [hIcc, Finset.sum_insert (by simp), ih,
      show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, Nat.fib_add_two,
      show 2 * n + 1 + 1 = 2 * (n + 1) by omega]
    omega

private lemma sum_range_eq_zero_add_sum_Icc (f : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ r ∈ Finset.range n, f r = f 0 + ∑ j ∈ Finset.Icc 1 (n - 1), f j := by
  have hset : Finset.range n = insert 0 (Finset.Icc 1 (n - 1)) := by
    ext r
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hset, Finset.sum_insert (by simp)]

private lemma linearWeightSeq_succ_eq {n : ℕ} (hn : 1 ≤ n) :
    linearWeightSeq (n + 1) =
      2 * linearWeightSeq n + ∑ i ∈ Finset.range n, linearWeightSeq i := by
  rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega,
    linearWeightSeq_eq_sum_range (by omega : 1 ≤ n + 1), Finset.sum_range_succ,
    Nat.add_sub_cancel_left, one_mul]
  have hsplit : ∑ i ∈ Finset.range n, (n + 1 - i) * linearWeightSeq i =
      ∑ i ∈ Finset.range n, ((n - i) * linearWeightSeq i + linearWeightSeq i) :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hin : i < n := Finset.mem_range.mp hi
      rw [show n + 1 - i = (n - i) + 1 by omega, add_mul, one_mul]
  rw [hsplit, Finset.sum_add_distrib, ← linearWeightSeq_eq_sum_range hn]
  omega

/-- Identification with even-indexed Fibonacci numbers: for every `1 ≤ n`,
`linearWeightSeq n = Nat.fib (2 * n)`. -/
theorem linearWeightSeq_eq_fib_two_mul {n : ℕ} (hn : 1 ≤ n) :
    linearWeightSeq n = Nat.fib (2 * n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 =>
      rw [linearWeightSeq_eq_sum_range le_rfl, Finset.sum_range_one]
      simp
    | m + 2 =>
      have hm1 : 1 ≤ m + 1 := by omega
      have hsucc := linearWeightSeq_succ_eq hm1
      rw [show ((m + 2 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) + 1 by omega, hsucc,
        ih (m + 1) (by omega) hm1,
        sum_range_eq_zero_add_sum_Icc (fun i ↦ linearWeightSeq i) hm1]
      have hsum : ∑ j ∈ Finset.Icc 1 m, linearWeightSeq j =
          ∑ j ∈ Finset.Icc 1 m, Nat.fib (2 * j) :=
        Finset.sum_congr rfl fun j hj ↦
          ih j (by have := (Finset.mem_Icc.mp hj).2; omega) (Finset.mem_Icc.mp hj).1
      rw [Nat.add_sub_cancel, hsum, sum_Icc_fib_two_mul, Nat.cast_zero, linearWeightSeq_zero]
      have hpos : 1 ≤ Nat.fib (2 * m + 1) := Nat.fib_pos.mpr (by omega)
      have hfib3 : Nat.fib (2 * m + 3) = Nat.fib (2 * m + 1) + Nat.fib (2 * m + 2) :=
        Nat.fib_add_two
      have hfib4 : Nat.fib (2 * (m + 2)) = Nat.fib (2 * m + 2) + Nat.fib (2 * m + 3) := by
        rw [show 2 * (m + 2) = (2 * m + 2) + 2 by omega, Nat.fib_add_two,
          show 2 * m + 2 + 1 = 2 * m + 3 by omega]
      rw [show 2 * (m + 1) = 2 * m + 2 by omega]
      omega

private lemma sum_Icc_sub_eq_sum_range (f : ℤ → ℕ) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, f ((n : ℤ) - j) = ∑ r ∈ Finset.range n, f r := by
  refine Finset.sum_nbij' (fun j ↦ n - j) (fun r ↦ n - r) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega)
  · intro r hr
    exact Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hr; omega, by omega⟩
  · intro j hj
    have := Finset.mem_Icc.mp hj
    omega
  · intro r hr
    have := Finset.mem_range.mp hr
    omega
  · intro j hj
    have := Finset.mem_Icc.mp hj
    rw [show (n : ℤ) - j = ((n - j : ℕ) : ℤ) by omega]

private lemma linearWeightSeq_straddle_sum (n k : ℕ) :
    ∑ i ∈ Finset.Icc 2 (n + k),
        i * ∑ j ∈ Finset.Icc 1 (i - 1),
          linearWeightSeq ((n : ℤ) - j) * linearWeightSeq ((k : ℤ) - i + j) =
      ∑ j ∈ Finset.Icc 1 n,
        linearWeightSeq ((n : ℤ) - j) *
          ∑ m ∈ Finset.Icc 1 k, (j + m) * linearWeightSeq ((k : ℤ) - m) := by
  have hLHS :
      ∑ i ∈ Finset.Icc 2 (n + k),
          i * ∑ j ∈ Finset.Icc 1 (i - 1),
            linearWeightSeq ((n : ℤ) - j) * linearWeightSeq ((k : ℤ) - i + j) =
        ∑ x ∈ (Finset.Icc 2 (n + k)).sigma (fun i ↦ Finset.Icc 1 (i - 1)),
          x.1 * (linearWeightSeq ((n : ℤ) - x.2) * linearWeightSeq ((k : ℤ) - x.1 + x.2)) := by
    simp_rw [Finset.mul_sum, Finset.sum_sigma']
  have hRHS :
      ∑ j ∈ Finset.Icc 1 n, linearWeightSeq ((n : ℤ) - j) *
          ∑ m ∈ Finset.Icc 1 k, (j + m) * linearWeightSeq ((k : ℤ) - m) =
        ∑ p ∈ Finset.Icc 1 n ×ˢ Finset.Icc 1 k,
          (p.1 + p.2) * (linearWeightSeq ((n : ℤ) - p.1) * linearWeightSeq ((k : ℤ) - p.2)) := by
    rw [Finset.sum_product]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hLHS, hRHS]
  set S := (Finset.Icc 2 (n + k)).sigma (fun i ↦ Finset.Icc 1 (i - 1))
  set Sf := S.filter (fun x ↦ x.2 ≤ n ∧ x.1 ≤ x.2 + k)
  have hfilt :
      ∑ x ∈ S, x.1 * (linearWeightSeq ((n : ℤ) - x.2) * linearWeightSeq ((k : ℤ) - x.1 + x.2)) =
        ∑ x ∈ Sf,
          x.1 * (linearWeightSeq ((n : ℤ) - x.2) * linearWeightSeq ((k : ℤ) - x.1 + x.2)) := by
    rw [Finset.sum_filter_of_ne]
    intro x _ hne
    by_contra hbad
    simp only [not_and, not_le] at hbad
    rcases le_or_gt x.2 n with hjn | hnj
    · have hz : linearWeightSeq ((k : ℤ) - x.1 + x.2) = 0 :=
        linearWeightSeq_def _ ▸ fullHistorySeq_of_neg id (by have := hbad hjn; omega)
      rw [hz, mul_zero, mul_zero] at hne
      exact hne rfl
    · have hz : linearWeightSeq ((n : ℤ) - x.2) = 0 :=
        linearWeightSeq_def _ ▸ fullHistorySeq_of_neg id (by omega)
      rw [hz, zero_mul, mul_zero] at hne
      exact hne rfl
  rw [hfilt]
  symm
  refine Finset.sum_nbij' (fun p ↦ ⟨p.1 + p.2, p.1⟩) (fun x ↦ (x.2, x.1 - x.2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rcases Finset.mem_Icc.mp hp1 with ⟨_, _⟩
    rcases Finset.mem_Icc.mp hp2 with ⟨_, _⟩
    simp only [Sf, S, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc]
    refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, by omega, by omega⟩
  · rintro ⟨i, j⟩ hx
    simp only [Sf, S, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc] at hx
    rcases hx with ⟨⟨⟨_, _⟩, hj1, _⟩, hjn, _⟩
    dsimp
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hjn⟩,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  · rintro ⟨a, b⟩ _
    exact Prod.ext rfl (by dsimp; omega)
  · rintro ⟨i, j⟩ hx
    simp only [Sf, S, Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc] at hx
    rcases hx with ⟨⟨⟨_, _⟩, _, _⟩, _, _⟩
    exact Sigma.ext (by dsimp; omega) (by simp)
  · intro p _
    dsimp
    rw [show (k : ℤ) - ((p.1 : ℤ) + (p.2 : ℤ)) + (p.1 : ℤ) = (k : ℤ) - (p.2 : ℤ) by omega]

/-- Convolution identity for `linearWeightSeq`, derived directly from `master_identity_finite`:
for `1 ≤ n` and `1 ≤ k`,
`S_{n+k} = S_n S_k + S_n ∑_{j=1}^{k-1} S_j + S_k ∑_{j=1}^{n-1} S_j + S_n + S_k`. -/
theorem linearWeightSeq_add {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    linearWeightSeq (n + k) =
      linearWeightSeq n * linearWeightSeq k +
        linearWeightSeq n * ∑ j ∈ Finset.Icc 1 (k - 1), linearWeightSeq j +
        linearWeightSeq k * ∑ j ∈ Finset.Icc 1 (n - 1), linearWeightSeq j +
        linearWeightSeq n + linearWeightSeq k := by
  have hm := master_identity_finite id n k
  have hfilt : (Finset.Icc 2 (n + k)).filter (fun i ↦ 0 < id i) = Finset.Icc 2 (n + k) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, id_eq]
    omega
  rw [hfilt] at hm
  change linearWeightSeq (n + k) = linearWeightSeq n * linearWeightSeq k +
    ∑ i ∈ Finset.Icc 2 (n + k), i * ∑ j ∈ Finset.Icc 1 (i - 1),
      linearWeightSeq ((n : ℤ) - j) * linearWeightSeq ((k : ℤ) - i + j) at hm
  rw [hm, linearWeightSeq_straddle_sum n k]
  have hinner : ∀ j : ℕ, ∑ m ∈ Finset.Icc 1 k, (j + m) * linearWeightSeq ((k : ℤ) - m) =
      j * (∑ r ∈ Finset.range k, linearWeightSeq r) + linearWeightSeq k := fun j ↦ by
    have hexp : ∑ m ∈ Finset.Icc 1 k, (j + m) * linearWeightSeq ((k : ℤ) - m) =
        ∑ m ∈ Finset.Icc 1 k,
          (j * linearWeightSeq ((k : ℤ) - m) + m * linearWeightSeq ((k : ℤ) - m)) :=
      Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_Icc_sub_eq_sum_range (fun t ↦ linearWeightSeq t) k, ← linearWeightSeq_eq_sum_Icc hk]
  simp_rw [hinner]
  have houter : ∑ j ∈ Finset.Icc 1 n, linearWeightSeq ((n : ℤ) - j) *
        (j * (∑ r ∈ Finset.range k, linearWeightSeq r) + linearWeightSeq k) =
      (∑ j ∈ Finset.Icc 1 n, j * linearWeightSeq ((n : ℤ) - j)) *
          (∑ r ∈ Finset.range k, linearWeightSeq r) +
        (∑ j ∈ Finset.Icc 1 n, linearWeightSeq ((n : ℤ) - j)) * linearWeightSeq k := by
    simp_rw [mul_add, ← mul_assoc]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    exact congrArg₂ (· + ·) (congrArg (· * _) (Finset.sum_congr rfl fun j _ ↦ by ring)) rfl
  rw [houter, ← linearWeightSeq_eq_sum_Icc hn,
    sum_Icc_sub_eq_sum_range (fun t ↦ linearWeightSeq t) n]
  change linearWeightSeq n * linearWeightSeq k +
      (linearWeightSeq n * (∑ r ∈ Finset.range k, linearWeightSeq r) +
        (∑ r ∈ Finset.range n, linearWeightSeq r) * linearWeightSeq k) = _
  rw [sum_range_eq_zero_add_sum_Icc (fun r ↦ linearWeightSeq r) hk,
    sum_range_eq_zero_add_sum_Icc (fun r ↦ linearWeightSeq r) hn,
    Nat.cast_zero, linearWeightSeq_zero]
  ring

/-- Even-index Fibonacci addition formula derived from `linearWeightSeq_add`: for `1 ≤ n` and
`1 ≤ k`, `F_{2n+2k} = F_{2n} F_{2k+1} + F_{2k} F_{2n-1}`. -/
theorem fib_two_mul_add {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    Nat.fib (2 * n + 2 * k) =
      Nat.fib (2 * n) * Nat.fib (2 * k + 1) + Nat.fib (2 * k) * Nat.fib (2 * n - 1) := by
  have h := linearWeightSeq_add hn hk
  have hsum : ∀ m : ℕ, ∑ j ∈ Finset.Icc 1 (m - 1), linearWeightSeq j =
      ∑ j ∈ Finset.Icc 1 (m - 1), Nat.fib (2 * j) := fun m ↦
    Finset.sum_congr rfl fun j hj ↦ linearWeightSeq_eq_fib_two_mul (Finset.mem_Icc.mp hj).1
  rw [show (n : ℤ) + k = ((n + k : ℕ) : ℤ) by omega,
    linearWeightSeq_eq_fib_two_mul (by omega : 1 ≤ n + k), linearWeightSeq_eq_fib_two_mul hn,
    linearWeightSeq_eq_fib_two_mul hk, hsum k, hsum n, sum_Icc_fib_two_mul, sum_Icc_fib_two_mul,
    show 2 * (n + k) = 2 * n + 2 * k by omega, show 2 * (k - 1) + 1 = 2 * k - 1 by omega,
    show 2 * (n - 1) + 1 = 2 * n - 1 by omega] at h
  have hposK : 1 ≤ Nat.fib (2 * k - 1) := Nat.fib_pos.mpr (by omega)
  have hposN : 1 ≤ Nat.fib (2 * n - 1) := Nat.fib_pos.mpr (by omega)
  have hfibK : Nat.fib (2 * k + 1) = Nat.fib (2 * k - 1) + Nat.fib (2 * k) := by
    rw [show 2 * k + 1 = (2 * k - 1) + 2 by omega, Nat.fib_add_two,
      show 2 * k - 1 + 1 = 2 * k by omega]
  rw [hfibK]
  zify [hposK, hposN] at h
  zify
  rw [h]
  ring

/-- Quadruple-index Fibonacci factorizations: for all `n : ℕ`,
`F_{4n} = F_{2n}(F_{2n+1} + F_{2n-1}) =
F_n (F_{n+1} + F_{n-1})(F_{n+1}^2 + 2 F_n^2 + F_{n-1}^2)`. -/
theorem fib_four_mul (n : ℕ) :
    Nat.fib (4 * n) = Nat.fib (2 * n) * (Nat.fib (2 * n + 1) + Nat.fib (2 * n - 1)) ∧
      Nat.fib (4 * n) =
        Nat.fib n * (Nat.fib (n + 1) + Nat.fib (n - 1)) *
          (Nat.fib (n + 1) ^ 2 + 2 * Nat.fib n ^ 2 + Nat.fib (n - 1) ^ 2) := by
  rcases n with _ | m
  · simp
  · have hm : 1 ≤ m + 1 := by omega
    have h1 : Nat.fib (4 * (m + 1)) =
        Nat.fib (2 * (m + 1)) * (Nat.fib (2 * (m + 1) + 1) + Nat.fib (2 * (m + 1) - 1)) := by
      rw [show 4 * (m + 1) = 2 * (m + 1) + 2 * (m + 1) by omega, fib_two_mul_add hm hm]
      ring
    refine ⟨h1, ?_⟩
    have h2n : Nat.fib (2 * (m + 1)) = Nat.fib (m + 1) * (Nat.fib (m + 2) + Nat.fib m) := by
      rw [Nat.fib_two_mul (m + 1)]
      congr 1
      have hrec : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
      rw [show m + 1 + 1 = m + 2 by omega]
      omega
    rw [h1, h2n, Nat.fib_two_mul_add_one (m + 1), show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
      Nat.fib_two_mul_add_one m, Nat.add_sub_cancel]
    ring

/-- Concrete non-vacuous check for linear weights `a_k = k` (`S_1 = 1`, `S_2 = 3`, `S_3 = 8`,
`S_{2+3} = 55`) and the derived Fibonacci identities `F_{2·2 + 2·3}` and `F_{4·2} = 21`. -/
theorem linear_weights_identities_check :
    linearWeightSeq 1 = 1 ∧
      linearWeightSeq 2 = 3 ∧
      linearWeightSeq 3 = 8 ∧
      linearWeightSeq (2 + 3) = 55 ∧
      Nat.fib (2 * 2 + 2 * 3) =
        Nat.fib (2 * 2) * Nat.fib (2 * 3 + 1) + Nat.fib (2 * 3) * Nat.fib (2 * 2 - 1) ∧
      Nat.fib (4 * 2) = 21 := by
  have h1 : linearWeightSeq 1 = 1 := by
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, linearWeightSeq_eq_fib_two_mul (by decide)]
    decide
  have h2 : linearWeightSeq 2 = 3 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, linearWeightSeq_eq_fib_two_mul (by decide)]
    decide
  have h3 : linearWeightSeq 3 = 8 := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, linearWeightSeq_eq_fib_two_mul (by decide)]
    decide
  have hsum1 : ∑ j ∈ Finset.Icc (1 : ℕ) 2, linearWeightSeq j = 4 := by
    rw [show Finset.Icc (1 : ℕ) 2 = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by decide)]
    norm_num [h1, h2]
  have h5 : linearWeightSeq (2 + 3) = 55 := by
    have hadd := linearWeightSeq_add (n := 2) (k := 3) (by decide) (by decide)
    norm_num [h1, h2, h3, hsum1] at hadd ⊢
    exact hadd
  have hfib_add : Nat.fib (2 * 2 + 2 * 3) =
      Nat.fib (2 * 2) * Nat.fib (2 * 3 + 1) + Nat.fib (2 * 3) * Nat.fib (2 * 2 - 1) :=
    fib_two_mul_add (by decide) (by decide)
  have hfib4 : Nat.fib (4 * 2) = 21 := by
    rw [(fib_four_mul 2).1]
    decide
  exact ⟨h1, h2, h3, h5, hfib_add, hfib4⟩

end Papers.arxiv_2212_06734
