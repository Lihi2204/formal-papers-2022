module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rob Burns, "The appearance function for
   paper-folding words", arXiv:2210.14719 (v1, 2022-10-22), https://arxiv.org/abs/2210.14719.
   Original paper copyright (c) 2022 Rob Burns, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2210_14719.UpperBounds

/-!
# Main Characterization of $S_f(n)$ and $A_f(n)$ for $n \ge 7$

This module formalizes the central theorems of Section 3 (together with `\eqref{sfmin}` from
Section 2) of Rob Burns, *The appearance function for paper-folding words* (`arXiv:2210.14719v1`,
dated `2022-10-22`):

1. **Last-appearing factor (Lemma `\ref{last}`)**: for $n \ge 7$, the factor
   $P_f[6\phi(n) : 6\phi(n) + n - 1]$ is always the last length-$n$ factor to appear in $P_f$.
2. **Dyadic block invariance (Lemma `\ref{same}`)**: for $n \ge 7$ with $2^{k-1} < n \le 2^k$,
   the factors $P_f[6 \cdot 2^k : 6 \cdot 2^k + n - 1]$ and
   $P_f[6 \cdot 2^k : 6 \cdot 2^k + 2^k - 1]$ first appear at the same starting index.
3. **Exact formulas for $S_f(n)$ and $A_f(n)$ (Theorem `\ref{sf}`, Corollary `\ref{af}`, and
   `\eqref{sfmin}`)**: for all $n \ge 7$ with $\phi(n) = 2^k$, $S_f(n) = 4\phi(n)$ when
   $f_{k+1} \ne f_{k+2}$ and $S_f(n) = 6\phi(n)$ when $f_{k+1} = f_{k+2}$, hence
   $A_f(n) = 4 \cdot 2^k + n - 1$ or $6 \cdot 2^k + n - 1$ respectively, and
   $\min_f S_f(n) = 4 \phi(n)$.
4. **Tail characterizations (unlabelled corollary following Corollary `\ref{af}`)**:
   characterizing folding instructions for which $A_f(n) = 4\phi(n) + n - 1$ for all $n \ge 7$
   (alternating from index $4$) and those for which $A_f(n) = 6\phi(n) + n - 1$ for all $n \ge 7$
   (constant from index $4$).

## Main declarations

* `Papers.«arxiv-2210.14719».paperfoldingFactor_six_mul_pfPhi_isLastFactorAt`,
  `Papers.«arxiv-2210.14719».pfStartApp_eq_firstOccurrence_six_mul_pfPhi_add_one`.
* `Papers.«arxiv-2210.14719».firstOccurrence_six_mul_eq_two_pow`.
* `Papers.«arxiv-2210.14719».pfStartApp_eq_of_seven_le`,
  `Papers.«arxiv-2210.14719».pfStartApp_eq_of_pfPhi_eq`,
  `Papers.«arxiv-2210.14719».pfStartApp_eq_of_pow_lt_le`,
  `Papers.«arxiv-2210.14719».pfStartApp_eq_four_mul_pfPhi_of_ne`,
  `Papers.«arxiv-2210.14719».pfStartApp_eq_six_mul_pfPhi_of_eq`.
* `Papers.«arxiv-2210.14719».pfApp_eq_of_seven_le`,
  `Papers.«arxiv-2210.14719».pfApp_eq_of_pow_lt_le`.
* `Papers.«arxiv-2210.14719».four_mul_pfPhi_le_pfStartApp`,
  `Papers.«arxiv-2210.14719».isLeast_pfStartApp_of_seven_le`,
  `Papers.«arxiv-2210.14719».isGreatest_pfStartApp_of_seven_le`.
* `Papers.«arxiv-2210.14719».pfApp_forall_seven_le_eq_four_mul_iff`,
  `Papers.«arxiv-2210.14719».pfApp_forall_seven_le_eq_six_mul_iff`.

## Source correspondence

* Section 2 (`\label{sfmin}`): `Papers.«arxiv-2210.14719».four_mul_pfPhi_le_pfStartApp`,
  `Papers.«arxiv-2210.14719».isLeast_pfStartApp_of_seven_le`.
* Section 3, Lemma `\label{last}`:
  `Papers.«arxiv-2210.14719».paperfoldingFactor_six_mul_pfPhi_isLastFactorAt`,
  `Papers.«arxiv-2210.14719».pfStartApp_eq_firstOccurrence_six_mul_pfPhi_add_one`.
* Section 3, Lemma `\label{same}`:
  `Papers.«arxiv-2210.14719».firstOccurrence_six_mul_eq_two_pow`.
* Section 3, Theorem `\label{sf}`: `Papers.«arxiv-2210.14719».pfStartApp_eq_of_seven_le`,
  `Papers.«arxiv-2210.14719».pfStartApp_eq_of_pfPhi_eq`,
  `Papers.«arxiv-2210.14719».pfStartApp_eq_of_pow_lt_le`.
* Section 3, Corollary `\label{af}`: `Papers.«arxiv-2210.14719».pfApp_eq_of_seven_le`,
  `Papers.«arxiv-2210.14719».pfApp_eq_of_pow_lt_le`.
* Section 3, unlabelled corollary:
  `Papers.«arxiv-2210.14719».pfApp_forall_seven_le_eq_four_mul_iff`,
  `Papers.«arxiv-2210.14719».pfApp_forall_seven_le_eq_six_mul_iff`.
-/

public section

namespace Papers.arxiv_2210_14719

/-! ### 1. Last-Appearing Factor (Lemma `\ref{last}`) and Block Coincidence (Lemma `\ref{same}`) -/

section PreliminaryLemmas

/-- Last-factor property: when `n ≥ 7`, `P_f[6 * pfPhi n : 6 * pfPhi n + n - 1]` is always a
last length-`n` factor to appear in `P_f`. -/
theorem paperfoldingFactor_six_mul_pfPhi_isLastFactorAt {f : ℕ → ℤ}
    (hf : ∀ s, f s = 1 ∨ f s = -1) {n : ℕ} (hn : 7 ≤ n) :
    InfiniteWord.IsLastFactorAt (paperfoldingWord f) n
      (paperfoldingFactor f (6 * pfPhi n) n) := by
  have hk_pos : 1 ≤ 6 * pfPhi n := by have := pfPhi_pos n; omega
  have hmem : paperfoldingFactor f (6 * pfPhi n) n ∈
      InfiniteWord.oneSidedLanguageOfLength (paperfoldingWord f) n := by
    rw [paperfoldingFactor_eq_infSlice f hk_pos n]
    exact ⟨6 * pfPhi n - 1, rfl⟩
  rw [InfiniteWord.isLastFactorAt_iff]
  refine ⟨hmem, fun v ⟨i₀, hv⟩ ↦ ?_⟩
  have hlen : v.length = n := by
    rw [← hv]
    simp
  have hocc := paperfoldingFactor_six_mul_pfPhi_first_occ hf hn
  split_ifs at hocc with hne
  · obtain ⟨j, hj1, hj4, heq⟩ :=
      exists_le_four_mul_pfPhi_paperfoldingFactor_eq hf (n := n) (by omega) (Nat.succ_pos i₀) hne
    have hslice : InfiniteWord.infSlice (paperfoldingWord f) (j - 1) v.length = v := by
      rw [hlen, ← paperfoldingFactor_eq_infSlice f hj1 n, heq,
        paperfoldingFactor_eq_infSlice f (Nat.succ_pos i₀) n, Nat.succ_sub_one, hv]
    have hle := InfiniteWord.firstOccurrence_le hslice
    omega
  · obtain ⟨j, hj1, hj6, heq⟩ :=
      exists_le_six_mul_pfPhi_paperfoldingFactor_eq hf (n := n) (by omega) (Nat.succ_pos i₀)
    have hslice : InfiniteWord.infSlice (paperfoldingWord f) (j - 1) v.length = v := by
      rw [hlen, ← paperfoldingFactor_eq_infSlice f hj1 n, heq,
        paperfoldingFactor_eq_infSlice f (Nat.succ_pos i₀) n, Nat.succ_sub_one, hv]
    have hle := InfiniteWord.firstOccurrence_le hslice
    omega

/-- For `n ≥ 7`, `S_f(n)` equals the `1`-based first occurrence index of
`P_f[6 * pfPhi n : 6 * pfPhi n + n - 1]`. -/
theorem pfStartApp_eq_firstOccurrence_six_mul_pfPhi_add_one {f : ℕ → ℤ}
    (hf : ∀ s, f s = 1 ∨ f s = -1) {n : ℕ} (hn : 7 ≤ n) :
    pfStartApp f n =
      InfiniteWord.firstOccurrence (paperfoldingWord f)
        (paperfoldingFactor f (6 * pfPhi n) n) + 1 := by
  rw [pfStartApp_def]
  exact InfiniteWord.startAppearance_eq_firstOccurrence_add_one_of_isLastFactorAt
    (InfiniteWord.startAppearanceENat_ne_top_of_finite_range (finite_range_paperfoldingWord hf) n)
    (paperfoldingFactor_six_mul_pfPhi_isLastFactorAt hf hn)

/-- Dyadic block invariance: for `n ≥ 7` and `2 ^ (k - 1) < n ≤ 2 ^ k` (so `pfPhi n = 2 ^ k`),
the factors `P_f[6 * 2 ^ k : 6 * 2 ^ k + n - 1]` and `P_f[6 * 2 ^ k : 6 * 2 ^ k + 2 ^ k - 1]`
first appear in `P_f` at the same starting index. -/
theorem firstOccurrence_six_mul_eq_two_pow {f : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1)
    {n k : ℕ} (hn : 7 ≤ n) (hlo : 2 ^ (k - 1) < n) (hle : n ≤ 2 ^ k) :
    InfiniteWord.firstOccurrence (paperfoldingWord f) (paperfoldingFactor f (6 * 2 ^ k) n) =
      InfiniteWord.firstOccurrence (paperfoldingWord f)
        (paperfoldingFactor f (6 * 2 ^ k) (2 ^ k)) := by
  have hclog_n : Nat.clog 2 n = k := clog_two_eq_of_pow_lt_le hlo hle
  have hphi_n : pfPhi n = 2 ^ k := pfPhi_eq_of_pow_lt_le hlo hle
  have hclog_2k : Nat.clog 2 (2 ^ k) = k := Nat.clog_pow 2 k one_lt_two
  have hphi_2k : pfPhi (2 ^ k) = 2 ^ k := by rw [pfPhi_def, hclog_2k]
  have h2k_7 : 7 ≤ 2 ^ k := hn.trans hle
  have h1 := paperfoldingFactor_six_mul_pfPhi_first_occ hf hn
  have h2 := paperfoldingFactor_six_mul_pfPhi_first_occ hf h2k_7
  rw [hclog_n, hphi_n] at h1
  rw [hclog_2k, hphi_2k] at h2
  omega

end PreliminaryLemmas

/-! ### 2. Main Exact Formulas for $S_f(n)$ and $A_f(n)$ (Theorem `\ref{sf}`, Corollary `\ref{af}`)
-/

section MainFormulas

/-- Exact start-appearance formula: for every `n ≥ 7` and folding sequence `f`,
`S_f(n) = 4 * pfPhi n` if `f (k + 1) ≠ f (k + 2)` and `6 * pfPhi n` if `f (k + 1) = f (k + 2)`,
where `k = Nat.clog 2 n` (`pfPhi n = 2 ^ k`). -/
theorem pfStartApp_eq_of_seven_le {f : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1) {n : ℕ}
    (hn : 7 ≤ n) :
    pfStartApp f n =
      if f (Nat.clog 2 n + 1) ≠ f (Nat.clog 2 n + 2) then 4 * pfPhi n else 6 * pfPhi n := by
  rw [pfStartApp_eq_firstOccurrence_six_mul_pfPhi_add_one hf hn,
    paperfoldingFactor_six_mul_pfPhi_first_occ hf hn]

/-- Explicit `pfPhi n = 2 ^ k` form of Theorem `\ref{sf}` for `n ≥ 7`. -/
theorem pfStartApp_eq_of_pfPhi_eq {f : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1) {n k : ℕ}
    (hn : 7 ≤ n) (hphi : pfPhi n = 2 ^ k) :
    pfStartApp f n = if f (k + 1) ≠ f (k + 2) then 4 * pfPhi n else 6 * pfPhi n := by
  have hk : Nat.clog 2 n = k :=
    Nat.pow_right_injective (by decide : 2 ≤ 2) ((pfPhi_def n).symm.trans hphi)
  rw [pfStartApp_eq_of_seven_le hf hn, hk]

/-- Explicit `(k, 2 ^ (k - 1) < n ≤ 2 ^ k)` form of the start-appearance formula for `n ≥ 7`. -/
theorem pfStartApp_eq_of_pow_lt_le {f : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1) {n k : ℕ}
    (hn : 7 ≤ n) (hlo : 2 ^ (k - 1) < n) (hle : n ≤ 2 ^ k) :
    pfStartApp f n = if f (k + 1) ≠ f (k + 2) then 4 * 2 ^ k else 6 * 2 ^ k := by
  rw [pfStartApp_eq_of_seven_le hf hn, clog_two_eq_of_pow_lt_le hlo hle,
    pfPhi_eq_of_pow_lt_le hlo hle]

/-- Start-appearance formula on the `f (k + 1) ≠ f (k + 2)` branch for `n ≥ 7`. -/
theorem pfStartApp_eq_four_mul_pfPhi_of_ne {f : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1) {n : ℕ}
    (hn : 7 ≤ n) (hne : f (Nat.clog 2 n + 1) ≠ f (Nat.clog 2 n + 2)) :
    pfStartApp f n = 4 * pfPhi n := by
  rw [pfStartApp_eq_of_seven_le hf hn]
  simp [hne]

/-- Start-appearance formula on the `f (k + 1) = f (k + 2)` branch for `n ≥ 7`. -/
theorem pfStartApp_eq_six_mul_pfPhi_of_eq {f : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1) {n : ℕ}
    (hn : 7 ≤ n) (heq : f (Nat.clog 2 n + 1) = f (Nat.clog 2 n + 2)) :
    pfStartApp f n = 6 * pfPhi n := by
  rw [pfStartApp_eq_of_seven_le hf hn]
  simp [heq]

/-- Exact appearance formula: for every `n ≥ 7` and folding sequence `f`,
`A_f(n) = 4 * pfPhi n + n - 1` if `f (k + 1) ≠ f (k + 2)` and `6 * pfPhi n + n - 1` if
`f (k + 1) = f (k + 2)`. -/
theorem pfApp_eq_of_seven_le {f : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1) {n : ℕ}
    (hn : 7 ≤ n) :
    pfApp f n =
      if f (Nat.clog 2 n + 1) ≠ f (Nat.clog 2 n + 2) then 4 * pfPhi n + n - 1
      else 6 * pfPhi n + n - 1 := by
  rw [pfApp_eq_pfStartApp_add_sub_one hf n, pfStartApp_eq_of_seven_le hf hn]
  split_ifs <;> rfl

/-- Explicit `2 ^ (k - 1) < n ≤ 2 ^ k` form of the appearance formula for `n ≥ 7`. -/
theorem pfApp_eq_of_pow_lt_le {f : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1) {n k : ℕ}
    (hn : 7 ≤ n) (hlo : 2 ^ (k - 1) < n) (hle : n ≤ 2 ^ k) :
    pfApp f n =
      if f (k + 1) ≠ f (k + 2) then 4 * 2 ^ k + n - 1 else 6 * 2 ^ k + n - 1 := by
  rw [pfApp_eq_pfStartApp_add_sub_one hf n, pfStartApp_eq_of_pow_lt_le hf hn hlo hle]
  split_ifs <;> rfl

/-- Uniform lower bound: for all `n ≥ 7` and all folding sequences `f`,
`4 * pfPhi n ≤ pfStartApp f n`. -/
theorem four_mul_pfPhi_le_pfStartApp {f : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1) {n : ℕ}
    (hn : 7 ≤ n) : 4 * pfPhi n ≤ pfStartApp f n := by
  rw [pfStartApp_eq_of_seven_le hf hn]
  split_ifs
  · exact le_rfl
  · omega

/-- Exact minimum start-appearance for `n ≥ 7`: `min_f S_f(n) = 4 * pfPhi n`. -/
theorem isLeast_pfStartApp_of_seven_le {n : ℕ} (hn : 7 ≤ n) :
    IsLeast {m : ℕ | ∃ f : ℕ → ℤ, (∀ s, f s = 1 ∨ f s = -1) ∧ pfStartApp f n = m}
      (4 * pfPhi n) := by
  have halt_mem : ∀ s : ℕ,
      (if s % 2 = 0 then (1 : ℤ) else -1) = 1 ∨
        (if s % 2 = 0 then (1 : ℤ) else -1) = -1 := fun s ↦ by
    split_ifs <;> simp
  refine ⟨⟨fun s ↦ if s % 2 = 0 then 1 else -1, halt_mem, ?_⟩, ?_⟩
  · refine pfStartApp_eq_four_mul_pfPhi_of_ne halt_mem hn ?_
    rcases Nat.mod_two_eq_zero_or_one (Nat.clog 2 n + 1) with hm | hm <;>
      have hm2 : (Nat.clog 2 n + 2) % 2 = 1 - (Nat.clog 2 n + 1) % 2 := by omega
    · simp [hm, hm2]
    · simp [hm, hm2]
  · rintro _ ⟨f, hf, rfl⟩
    exact four_mul_pfPhi_le_pfStartApp hf hn

/-- Exact maximum start-appearance on `n ≥ 7`: `max_f S_f(n) = 6 * pfPhi n`. -/
theorem isGreatest_pfStartApp_of_seven_le {n : ℕ} (hn : 7 ≤ n) :
    IsGreatest {m : ℕ | ∃ f : ℕ → ℤ, (∀ s, f s = 1 ∨ f s = -1) ∧ pfStartApp f n = m}
      (6 * pfPhi n) := by
  refine ⟨⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl,
    pfStartApp_eq_six_mul_pfPhi_of_eq (fun _ ↦ Or.inl rfl) hn rfl⟩, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  exact pfStartApp_le_six_mul_pfPhi hf (by omega)

/-- Exact formula at `n = 7`: `S_f(7) = 32` if `f 4 ≠ f 5` and `48` if `f 4 = f 5`. -/
theorem pfStartApp_seven {f : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1) :
    pfStartApp f 7 = if f 4 ≠ f 5 then 32 else 48 := by
  have h := pfStartApp_eq_of_pow_lt_le hf (n := 7) (k := 3) le_rfl (by decide) (by decide)
  simpa using h

/-- Universal bound at `n = 7`: `S_f(7) ≤ 48` for every folding sequence `f`. -/
theorem pfStartApp_seven_le_forty_eight {f : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1) :
    pfStartApp f 7 ≤ 48 := by
  rw [pfStartApp_seven hf]
  split_ifs <;> omega

end MainFormulas

/-! ### 3. Global Tail Characterizations (Unlabelled Corollary after Corollary `\ref{af}`) -/

section TailCharacterizations

/-- Alternating-tail characterization: `A_f(n) = 4 * pfPhi n + n - 1` for all `n ≥ 7` iff
`f` alternates `(1, -1, 1, -1, ...)` or `(-1, 1, -1, 1, ...)` from index `4` onwards (with
arbitrary `f 0, f 1, f 2, f 3 ∈ {-1, 1}`). -/
theorem pfApp_forall_seven_le_eq_four_mul_iff {f : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1) :
    (∀ n : ℕ, 7 ≤ n → pfApp f n = 4 * pfPhi n + n - 1) ↔
      (∀ m : ℕ, 4 ≤ m → f m = if m % 2 = 0 then 1 else -1) ∨
        (∀ m : ℕ, 4 ≤ m → f m = if m % 2 = 0 then -1 else 1) := by
  constructor
  · intro hall
    have hstep : ∀ k : ℕ, 3 ≤ k → f (k + 1) ≠ f (k + 2) := by
      intro k hk
      have h2k : 7 ≤ 2 ^ k := by
        have h8 : 2 ^ 3 ≤ 2 ^ k := pow_le_pow_right₀ one_le_two hk
        omega
      have hApp := hall (2 ^ k) h2k
      rw [pfApp_eq_of_seven_le hf h2k, pfPhi_def, Nat.clog_pow 2 k one_lt_two] at hApp
      by_contra heq
      simp only [heq, ne_eq, not_true_eq_false, ↓reduceIte] at hApp
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      omega
    have halt : ∀ m : ℕ, 4 ≤ m → f (m + 1) = -f m := by
      intro m hm
      have hne := hstep (m - 1) (by omega)
      rw [show m - 1 + 1 = m by omega, show m - 1 + 2 = m + 1 by omega] at hne
      rcases hf m with hm1 | hm1 <;> rcases hf (m + 1) with hm2 | hm2 <;> omega
    have hformula : ∀ t : ℕ, f (4 + t) = if t % 2 = 0 then f 4 else -f 4 := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [show 4 + (t + 1) = (4 + t) + 1 by ring, halt (4 + t) (by omega), ih]
        rcases Nat.mod_two_eq_zero_or_one t with ht | ht <;>
          have ht1 : (t + 1) % 2 = 1 - t % 2 := by omega
        · simp [ht, ht1]
        · simp [ht, ht1]
    rcases hf 4 with hf4 | hf4
    · left
      intro m hm
      have hm_eq := hformula (m - 4)
      rw [show 4 + (m - 4) = m by omega, hf4] at hm_eq
      have hpar : (m - 4) % 2 = m % 2 := by omega
      rwa [hpar] at hm_eq
    · right
      intro m hm
      have hm_eq := hformula (m - 4)
      rw [show 4 + (m - 4) = m by omega, hf4] at hm_eq
      have hpar : (m - 4) % 2 = m % 2 := by omega
      rw [hpar] at hm_eq
      simpa using hm_eq
  · rintro (halt | halt) n hn
    · have hk3 := three_le_clog_two_of_seven_le hn
      have hne : f (Nat.clog 2 n + 1) ≠ f (Nat.clog 2 n + 2) := by
        rw [halt _ (by omega), halt _ (by omega)]
        rcases Nat.mod_two_eq_zero_or_one (Nat.clog 2 n + 1) with hm | hm <;>
          have hm2 : (Nat.clog 2 n + 2) % 2 = 1 - (Nat.clog 2 n + 1) % 2 := by omega
        · simp [hm, hm2]
        · simp [hm, hm2]
      rw [pfApp_eq_of_seven_le hf hn]
      simp [hne]
    · have hk3 := three_le_clog_two_of_seven_le hn
      have hne : f (Nat.clog 2 n + 1) ≠ f (Nat.clog 2 n + 2) := by
        rw [halt _ (by omega), halt _ (by omega)]
        rcases Nat.mod_two_eq_zero_or_one (Nat.clog 2 n + 1) with hm | hm <;>
          have hm2 : (Nat.clog 2 n + 2) % 2 = 1 - (Nat.clog 2 n + 1) % 2 := by omega
        · simp [hm, hm2]
        · simp [hm, hm2]
      rw [pfApp_eq_of_seven_le hf hn]
      simp [hne]

/-- Constant-tail characterization: `A_f(n) = 6 * pfPhi n + n - 1` for all `n ≥ 7` iff `f` is
constant `1` or constant `-1` from index `4` onwards (with arbitrary `f 0, f 1, f 2, f 3 ∈
{-1, 1}`). -/
theorem pfApp_forall_seven_le_eq_six_mul_iff {f : ℕ → ℤ} (hf : ∀ s, f s = 1 ∨ f s = -1) :
    (∀ n : ℕ, 7 ≤ n → pfApp f n = 6 * pfPhi n + n - 1) ↔
      (∀ m : ℕ, 4 ≤ m → f m = 1) ∨ (∀ m : ℕ, 4 ≤ m → f m = -1) := by
  constructor
  · intro hall
    have hstep : ∀ k : ℕ, 3 ≤ k → f (k + 1) = f (k + 2) := by
      intro k hk
      have h2k : 7 ≤ 2 ^ k := by
        have h8 : 2 ^ 3 ≤ 2 ^ k := pow_le_pow_right₀ one_le_two hk
        omega
      have hApp := hall (2 ^ k) h2k
      rw [pfApp_eq_of_seven_le hf h2k, Nat.clog_pow 2 k one_lt_two] at hApp
      by_contra hne
      simp [hne] at hApp
      have hpos := pfPhi_pos (2 ^ k)
      omega
    have hconst : ∀ t : ℕ, f (4 + t) = f 4 := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        have hst := (hstep (3 + t) (by omega)).symm
        rw [show 3 + t + 1 = 4 + t by omega, show 3 + t + 2 = 4 + (t + 1) by omega] at hst
        exact hst.trans ih
    rcases hf 4 with hf4 | hf4
    · left
      intro m hm
      have hm_eq := hconst (m - 4)
      rwa [show 4 + (m - 4) = m by omega, hf4] at hm_eq
    · right
      intro m hm
      have hm_eq := hconst (m - 4)
      rwa [show 4 + (m - 4) = m by omega, hf4] at hm_eq
  · rintro (hconst | hconst) n hn
    · have hk3 := three_le_clog_two_of_seven_le hn
      have heq : f (Nat.clog 2 n + 1) = f (Nat.clog 2 n + 2) := by
        rw [hconst _ (by omega), hconst _ (by omega)]
      rw [pfApp_eq_of_seven_le hf hn]
      simp [heq]
    · have hk3 := three_le_clog_two_of_seven_le hn
      have heq : f (Nat.clog 2 n + 1) = f (Nat.clog 2 n + 2) := by
        rw [hconst _ (by omega), hconst _ (by omega)]
      rw [pfApp_eq_of_seven_le hf hn]
      simp [heq]

end TailCharacterizations

end Papers.arxiv_2210_14719
