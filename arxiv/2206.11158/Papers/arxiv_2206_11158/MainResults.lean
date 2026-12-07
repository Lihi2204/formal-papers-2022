module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Andres Rivero, Pierluigi Vellucci, "A
   Solution for the Greedy Approximation of a Step Function with a Waveform Dictionary",
   arXiv:2206.11158, https://arxiv.org/abs/2206.11158, DOI:
   https://doi.org/10.1016/j.cnsns.2022.106890. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11158.Lemmas

/-!
# Closed-Form Dictionary Maximization for Step Functions

This module formalizes the closed-form inner-product maximization theorems for step functions
against rectangular wavelet dictionaries (for arbitrary real sequences) and full time-frequency
rectangular waveform dictionaries (for constant-sign real sequences) in $L^2(\mathbb{R})$, under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_11158.waveletBraceTerm`, `Papers.arxiv_2206_11158.waveletMaxFormula`,
  `Papers.arxiv_2206_11158.positiveBraceTerm`, `Papers.arxiv_2206_11158.positiveMaxFormula`:
  the discrete three-term brace maximization expressions from the paper.
* `Papers.arxiv_2206_11158.blockScore`, `Papers.arxiv_2206_11158.consecutiveBlockMax`,
  `Papers.arxiv_2206_11158.blockMidpoint`,
  `Papers.arxiv_2206_11158.waveletMaxFormula_eq_consecutiveBlockMax`,
  `Papers.arxiv_2206_11158.positiveMaxFormula_eq_waveletMaxFormula_of_nonneg`: canonical
  positive-denominator consecutive-subarray maximization and its exact equivalence to the
  three-term brace formulas.
* `Papers.arxiv_2206_11158.inner_stepFunLp_waveletAtomLp_blockMidpoint`,
  `Papers.arxiv_2206_11158.norm_inner_waveformAtomLp_blockMidpoint`: exact evaluation of the
  rectangular wavelet/waveform inner product at integer scale `t ≥ 1` and block midpoint
  `blockMidpoint n t = n + (t - 1) / 2`.
* `Papers.arxiv_2206_11158.norm_inner_wavelet_le_waveletMaxFormula`,
  `Papers.arxiv_2206_11158.exists_block_attains_waveletMaxFormula`,
  `Papers.arxiv_2206_11158.theorem_gen_wavelet`,
  `Papers.arxiv_2206_11158.sSup_abs_inner_waveletAtomLp_eq`,
  `Papers.arxiv_2206_11158.dictSupInner_waveletDictLp_eq`: global maximization over the
  rectangular wavelet dictionary for arbitrary real sequences.
* `Papers.arxiv_2206_11158.norm_inner_waveform_le_waveletMaxFormula_of_const_sign`,
  `Papers.arxiv_2206_11158.theorem_positive_const_sign`,
  `Papers.arxiv_2206_11158.theorem_positive_nonneg`: global maximization over the full
  rectangular time-frequency waveform dictionary for constant-sign and non-negative sequences.
* `Papers.arxiv_2206_11158.errataSeqEvenBlock`,
  `Papers.arxiv_2206_11158.errata_even_block_sSup`,
  `Papers.arxiv_2206_11158.errata_even_block_attained_half_int`,
  `Papers.arxiv_2206_11158.errata_even_block_strict_lt_at_int_translation`,
  `Papers.arxiv_2206_11158.errataSeqNeg`, `Papers.arxiv_2206_11158.errata_neg_seq_sSup`,
  `Papers.arxiv_2206_11158.errata_neg_seq_unbarred_mismatch`: concrete genuine-carrier
  counterexamples documenting the two statement discrepancies in the source text.

## Source correspondence

* Formalized version: `arXiv:2206.11158v2` (`0templateArxiv.tex`).
* Constant-sign waveform maximization (Theorem 1.1, Eq. (3), lines 208–216, 562–635):
  `positiveBraceTerm`, `positiveMaxFormula`,
  `norm_inner_waveform_le_waveletMaxFormula_of_const_sign`, `theorem_positive_const_sign`,
  `theorem_positive_nonneg`.
* Arbitrary-sequence rectangular wavelet maximization (Theorem 1.2, Eq. (4),
  lines 229–237, 639–659): `waveletBraceTerm`, `waveletMaxFormula`,
  `norm_inner_wavelet_le_waveletMaxFormula`, `exists_block_attains_waveletMaxFormula`,
  `theorem_gen_wavelet`, `sSup_abs_inner_waveletAtomLp_eq`.

## Formalization notes

Two minor statement discrepancies in `arXiv:2206.11158v2` are recorded and resolved here:

1. **Half-integer translation midpoint for even block lengths (Theorems 1.1–1.2,
   lines 209–210, 230–231, 634)**: The theorem statements write that the
   maximum is attained when `u` and `t ≥ 1` are integers. A consecutive block of `t` unit cells
   `[n - 1/2, n + t - 1/2]` has midpoint `u = n + (t - 1) / 2` (`blockMidpoint n t`), which is an
   integer when `t` is odd (`exists_int_eq_blockMidpoint_of_odd`) and a half-integer (`2 * u ∈ ℤ`)
   when `t` is even. For `errataSeqEvenBlock = ![1, 1]`, the global supremum `√2` is attained at
   `(t, ξ, u) = (2, 0, 3/2)` (`errata_even_block_sSup`, `errata_even_block_attained_half_int`),
   whereas restricting `t ≥ 1` and `u` both to `ℤ` bounds `‖⟪f, G_γ⟫_ℂ‖` by `2 / √3 < √2`
   (`errata_even_block_strict_lt_at_int_translation`).
2. **Absolute value bars in Eq. (3) for non-positive sequences (Theorem 1.1,
   line 212)**: Display Eq. (3) omits the absolute value bars around the partial sums
   that appear in Eq. (4). For non-negative sequences both expressions agree
   (`positiveMaxFormula_eq_waveletMaxFormula_of_nonneg`, `theorem_positive_nonneg`). For negative
   sequences such as `errataSeqNeg = ![-1, -2]`, every non-empty partial sum is negative so the
   un-barred formula evaluates to `0` via boundary zero terms while the true inner-product modulus
   supremum is `3 / √2` (`errata_neg_seq_sSup`, `errata_neg_seq_unbarred_mismatch`). Using
   `waveletMaxFormula` (`theorem_positive_const_sign`) covers both non-negative and non-positive
   sequences uniformly.
-/

public section

namespace Papers.arxiv_2206_11158

open MeasureTheory Set
open scoped ENNReal NNReal Topology ComplexConjugate InnerProductSpace

/-! ### 1. Discrete Maximization Formulas and Consecutive-Subarray Equivalence -/

/-- Three-term inner brace expression with absolute value bars at offset `k` and index `n`. -/
noncomputable def waveletBraceTerm {N : ℕ} (a : Fin N → ℝ) (k : ℕ) (n : ℤ) : ℝ :=
  max (|∑ j ∈ Finset.Icc n (n + (k : ℤ)), extCoeff a j| / Real.sqrt ((k : ℝ) + 1))
    (max (|∑ j ∈ Finset.Ico n (n + (k : ℤ)), extCoeff a j| / Real.sqrt (k : ℝ))
      (|∑ j ∈ Finset.Icc (n - 1) (n + (k : ℤ) - 1), extCoeff a j| / Real.sqrt ((k : ℝ) + 1)))

theorem waveletBraceTerm_def {N : ℕ} (a : Fin N → ℝ) (k : ℕ) (n : ℤ) :
    waveletBraceTerm a k n =
      max (|∑ j ∈ Finset.Icc n (n + (k : ℤ)), extCoeff a j| / Real.sqrt ((k : ℝ) + 1))
        (max (|∑ j ∈ Finset.Ico n (n + (k : ℤ)), extCoeff a j| / Real.sqrt (k : ℝ))
          (|∑ j ∈ Finset.Icc (n - 1) (n + (k : ℤ) - 1), extCoeff a j| /
            Real.sqrt ((k : ℝ) + 1))) := by
  rfl

/-- Discrete closed-form maximum with absolute value bars over `0 ≤ k ≤ N - 1` and
`1 ≤ n ≤ N - k`. -/
noncomputable def waveletMaxFormula {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) : ℝ :=
  (Finset.Icc 0 (N - 1)).attach.sup' (by simp) fun k ↦
    (Finset.Icc (1 : ℤ) ((N : ℤ) - (k.1 : ℤ))).sup'
      (by have := Finset.mem_Icc.mp k.2; simp; omega) fun n ↦
        waveletBraceTerm a k.1 n

theorem waveletMaxFormula_def {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) :
    waveletMaxFormula a hN =
      (Finset.Icc 0 (N - 1)).attach.sup' (by simp) fun k ↦
        (Finset.Icc (1 : ℤ) ((N : ℤ) - (k.1 : ℤ))).sup'
          (by have := Finset.mem_Icc.mp k.2; simp; omega) fun n ↦
            waveletBraceTerm a k.1 n := by
  rfl

/-- Three-term inner brace expression without absolute value bars at offset `k` and index `n`. -/
noncomputable def positiveBraceTerm {N : ℕ} (a : Fin N → ℝ) (k : ℕ) (n : ℤ) : ℝ :=
  max ((∑ j ∈ Finset.Icc n (n + (k : ℤ)), extCoeff a j) / Real.sqrt ((k : ℝ) + 1))
    (max ((∑ j ∈ Finset.Ico n (n + (k : ℤ)), extCoeff a j) / Real.sqrt (k : ℝ))
      ((∑ j ∈ Finset.Icc (n - 1) (n + (k : ℤ) - 1), extCoeff a j) / Real.sqrt ((k : ℝ) + 1)))

theorem positiveBraceTerm_def {N : ℕ} (a : Fin N → ℝ) (k : ℕ) (n : ℤ) :
    positiveBraceTerm a k n =
      max ((∑ j ∈ Finset.Icc n (n + (k : ℤ)), extCoeff a j) / Real.sqrt ((k : ℝ) + 1))
        (max ((∑ j ∈ Finset.Ico n (n + (k : ℤ)), extCoeff a j) / Real.sqrt (k : ℝ))
          ((∑ j ∈ Finset.Icc (n - 1) (n + (k : ℤ) - 1), extCoeff a j) /
            Real.sqrt ((k : ℝ) + 1))) := by
  rfl

/-- Discrete closed-form maximum without absolute value bars over `0 ≤ k ≤ N - 1` and
`1 ≤ n ≤ N - k`. -/
noncomputable def positiveMaxFormula {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) : ℝ :=
  (Finset.Icc 0 (N - 1)).attach.sup' (by simp) fun k ↦
    (Finset.Icc (1 : ℤ) ((N : ℤ) - (k.1 : ℤ))).sup'
      (by have := Finset.mem_Icc.mp k.2; simp; omega) fun n ↦
        positiveBraceTerm a k.1 n

theorem positiveMaxFormula_def {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) :
    positiveMaxFormula a hN =
      (Finset.Icc 0 (N - 1)).attach.sup' (by simp) fun k ↦
        (Finset.Icc (1 : ℤ) ((N : ℤ) - (k.1 : ℤ))).sup'
          (by have := Finset.mem_Icc.mp k.2; simp; omega) fun n ↦
            positiveBraceTerm a k.1 n := by
  rfl

/-- Scaled block-sum magnitude `|∑_{j=n}^{n+t-1} a_j| / √t` for starting index `n` and length
`t`. -/
noncomputable def blockScore {N : ℕ} (a : Fin N → ℝ) (n t : ℕ) : ℝ :=
  |∑ j ∈ Finset.Ico (n : ℤ) ((n : ℤ) + (t : ℤ)), extCoeff a j| / Real.sqrt (t : ℝ)

theorem blockScore_def {N : ℕ} (a : Fin N → ℝ) (n t : ℕ) :
    blockScore a n t =
      |∑ j ∈ Finset.Ico (n : ℤ) ((n : ℤ) + (t : ℤ)), extCoeff a j| / Real.sqrt (t : ℝ) := by
  rfl

/-- Maximum of `blockScore a n t` over all non-empty consecutive subarrays `1 ≤ t ≤ N` and
`1 ≤ n ≤ N + 1 - t`. -/
noncomputable def consecutiveBlockMax {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) : ℝ :=
  (Finset.Icc 1 N).attach.sup' (by simp; omega) fun t ↦
    (Finset.Icc 1 (N + 1 - t.1)).sup'
      (by have := Finset.mem_Icc.mp t.2; simp; omega) fun n ↦
        blockScore a n t.1

theorem consecutiveBlockMax_def {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) :
    consecutiveBlockMax a hN =
      (Finset.Icc 1 N).attach.sup' (by simp; omega) fun t ↦
        (Finset.Icc 1 (N + 1 - t.1)).sup'
          (by have := Finset.mem_Icc.mp t.2; simp; omega) fun n ↦
            blockScore a n t.1 := by
  rfl

/-- Center `n + (t - 1) / 2` of the union `[n - 1/2, n + t - 1/2]` of `t` consecutive unit cells
starting at cell `n`. -/
noncomputable def blockMidpoint (n t : ℕ) : ℝ :=
  (n : ℝ) + ((t : ℝ) - 1) / 2

theorem blockMidpoint_def (n t : ℕ) :
    blockMidpoint n t = (n : ℝ) + ((t : ℝ) - 1) / 2 := by
  rfl

/-- Pointwise evaluation of `blockMidpoint`. -/
@[simp, grind =]
theorem blockMidpoint_apply (n t : ℕ) :
    blockMidpoint n t = (n : ℝ) + ((t : ℝ) - 1) / 2 := by
  rfl

/-- Twice `blockMidpoint n t` is always the integer `2 * n + t - 1`. -/
theorem two_mul_blockMidpoint_eq_intCast (n t : ℕ) :
    2 * blockMidpoint n t = ((2 * (n : ℤ) + (t : ℤ) - 1 : ℤ) : ℝ) := by
  rw [blockMidpoint_def]
  push_cast
  ring

/-- Whenever the block length `t` is odd, `blockMidpoint n t` is an integer. -/
theorem exists_int_eq_blockMidpoint_of_odd (n : ℕ) {t : ℕ} (ht : Odd t) :
    ∃ u : ℤ, (u : ℝ) = blockMidpoint n t := by
  rcases ht with ⟨m, rfl⟩
  refine ⟨(n : ℤ) + (m : ℤ), ?_⟩
  rw [blockMidpoint_def]
  push_cast
  ring

/-- Upper-bound characterization of `waveletMaxFormula`. -/
theorem waveletMaxFormula_le_iff {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) {M : ℝ} :
    waveletMaxFormula a hN ≤ M ↔
      ∀ k ∈ Finset.Icc 0 (N - 1), ∀ n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - (k : ℤ)),
        waveletBraceTerm a k n ≤ M := by
  rw [waveletMaxFormula_def, Finset.sup'_le_iff]
  constructor
  · intro h k hk n hn
    exact (Finset.sup'_le_iff _ _).mp (h ⟨k, hk⟩ (Finset.mem_attach _ _)) n hn
  · intro h ⟨k, hk⟩ _
    exact (Finset.sup'_le_iff _ _).mpr (h k hk)

/-- Membership bound `waveletBraceTerm a k n ≤ waveletMaxFormula a hN`. -/
theorem le_waveletMaxFormula_of_mem {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) {k : ℕ} {n : ℤ}
    (hk : k ∈ Finset.Icc 0 (N - 1)) (hn : n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - (k : ℤ))) :
    waveletBraceTerm a k n ≤ waveletMaxFormula a hN :=
  (waveletMaxFormula_le_iff a hN).mp le_rfl k hk n hn

/-- Upper-bound characterization of `positiveMaxFormula`. -/
theorem positiveMaxFormula_le_iff {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) {M : ℝ} :
    positiveMaxFormula a hN ≤ M ↔
      ∀ k ∈ Finset.Icc 0 (N - 1), ∀ n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - (k : ℤ)),
        positiveBraceTerm a k n ≤ M := by
  rw [positiveMaxFormula_def, Finset.sup'_le_iff]
  constructor
  · intro h k hk n hn
    exact (Finset.sup'_le_iff _ _).mp (h ⟨k, hk⟩ (Finset.mem_attach _ _)) n hn
  · intro h ⟨k, hk⟩ _
    exact (Finset.sup'_le_iff _ _).mpr (h k hk)

/-- Membership bound `positiveBraceTerm a k n ≤ positiveMaxFormula a hN`. -/
theorem le_positiveMaxFormula_of_mem {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) {k : ℕ} {n : ℤ}
    (hk : k ∈ Finset.Icc 0 (N - 1)) (hn : n ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - (k : ℤ))) :
    positiveBraceTerm a k n ≤ positiveMaxFormula a hN :=
  (positiveMaxFormula_le_iff a hN).mp le_rfl k hk n hn

/-- Upper-bound characterization of `consecutiveBlockMax`. -/
theorem consecutiveBlockMax_le_iff {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) {M : ℝ} :
    consecutiveBlockMax a hN ≤ M ↔
      ∀ t ∈ Finset.Icc 1 N, ∀ n ∈ Finset.Icc 1 (N + 1 - t), blockScore a n t ≤ M := by
  rw [consecutiveBlockMax_def, Finset.sup'_le_iff]
  constructor
  · intro h t ht n hn
    exact (Finset.sup'_le_iff _ _).mp (h ⟨t, ht⟩ (Finset.mem_attach _ _)) n hn
  · intro h ⟨t, ht⟩ _
    exact (Finset.sup'_le_iff _ _).mpr (h t ht)

/-- Membership bound `blockScore a n t ≤ consecutiveBlockMax a hN`. -/
theorem le_consecutiveBlockMax_of_mem {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) {t n : ℕ}
    (ht : t ∈ Finset.Icc 1 N) (hn : n ∈ Finset.Icc 1 (N + 1 - t)) :
    blockScore a n t ≤ consecutiveBlockMax a hN :=
  (consecutiveBlockMax_le_iff a hN).mp le_rfl t ht n hn

/-- Attainment of `consecutiveBlockMax` at some valid block `(t, n)`. -/
theorem exists_eq_consecutiveBlockMax {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) :
    ∃ t ∈ Finset.Icc 1 N, ∃ n ∈ Finset.Icc 1 (N + 1 - t),
      blockScore a n t = consecutiveBlockMax a hN := by
  rw [consecutiveBlockMax_def]
  have hne : (Finset.Icc 1 N).attach.Nonempty := by simp; omega
  obtain ⟨⟨t, ht⟩, -, ht_eq⟩ := Finset.exists_mem_eq_sup' hne
    (fun t ↦ (Finset.Icc 1 (N + 1 - t.1)).sup'
      (by have := Finset.mem_Icc.mp t.2; simp; omega) fun n ↦ blockScore a n t.1)
  have hne2 : (Finset.Icc 1 (N + 1 - t)).Nonempty := by
    have := Finset.mem_Icc.mp ht; simp; omega
  obtain ⟨n, hn, hn_eq⟩ := Finset.exists_mem_eq_sup' hne2 (fun m ↦ blockScore a m t)
  exact ⟨t, ht, n, hn, hn_eq.symm.trans ht_eq.symm⟩

/-- `consecutiveBlockMax a hN` is always non-negative. -/
theorem consecutiveBlockMax_nonneg {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) :
    0 ≤ consecutiveBlockMax a hN := by
  have hb : 0 ≤ blockScore a 1 1 := by
    rw [blockScore_def]
    positivity
  exact hb.trans (le_consecutiveBlockMax_of_mem a hN
    (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))

/-- Any scaled integer-interval sum `|∑_{j ∈ [p, p + L)} extCoeff a j| / √L` (for arbitrary
`p : ℤ` and `L : ℕ`) is bounded above by `consecutiveBlockMax a hN`. -/
theorem abs_sum_extCoeff_div_sqrt_le_consecutiveBlockMax {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N)
    (p : ℤ) (L : ℕ) :
    |∑ j ∈ Finset.Ico p (p + (L : ℤ)), extCoeff a j| / Real.sqrt (L : ℝ) ≤
      consecutiveBlockMax a hN := by
  rcases eq_or_ne L 0 with rfl | hL_ne
  · simp only [Nat.cast_zero, Real.sqrt_zero, div_zero]
    exact consecutiveBlockMax_nonneg a hN
  · set p' : ℤ := max p 1
    set q' : ℤ := min (p + (L : ℤ)) ((N : ℤ) + 1)
    by_cases hpq : p' < q'
    · set n' : ℕ := p'.toNat
      set t' : ℕ := (q' - p').toNat
      have hp'_ge : 1 ≤ p' := le_max_right p 1
      have hq'_le : q' ≤ (N : ℤ) + 1 := min_le_right _ _
      have hn'_cast : (n' : ℤ) = p' := Int.toNat_of_nonneg (by omega)
      have ht'_cast : (t' : ℤ) = q' - p' := Int.toNat_of_nonneg (by omega)
      have ht'_mem : t' ∈ Finset.Icc 1 N := by
        simp only [Finset.mem_Icc]; omega
      have hn'_mem : n' ∈ Finset.Icc 1 (N + 1 - t') := by
        simp only [Finset.mem_Icc]; omega
      have ht'_le_L : (t' : ℝ) ≤ (L : ℝ) := by
        have : (t' : ℤ) ≤ (L : ℤ) := by
          have : q' ≤ p + (L : ℤ) := min_le_left _ _
          have : p ≤ p' := le_max_left _ _
          omega
        exact_mod_cast this
      have ht'_pos : 0 < (t' : ℝ) := by
        have : 1 ≤ t' := (Finset.mem_Icc.mp ht'_mem).1
        positivity
      have hsum_eq : (∑ j ∈ Finset.Ico p (p + (L : ℤ)), extCoeff a j) =
          ∑ j ∈ Finset.Ico (n' : ℤ) ((n' : ℤ) + (t' : ℤ)), extCoeff a j := by
        have hsub : Finset.Ico (n' : ℤ) ((n' : ℤ) + (t' : ℤ)) ⊆
            Finset.Ico p (p + (L : ℤ)) := by
          intro j hj
          simp only [Finset.mem_Ico] at hj ⊢
          have : p ≤ p' := le_max_left _ _
          have : q' ≤ p + (L : ℤ) := min_le_left _ _
          omega
        refine (Finset.sum_subset hsub fun j hj hjnot ↦ ?_).symm
        simp only [Finset.mem_Ico] at hj hjnot
        by_cases hj1 : j < 1
        · exact extCoeff_of_lt_one a hj1
        · have hjN : (N : ℤ) < j := by
            have : p' ≤ j := by simp only [p']; omega
            have : q' ≤ j := by omega
            simp only [q'] at this
            omega
          exact extCoeff_of_gt a hjN
      rw [hsum_eq]
      calc |∑ j ∈ Finset.Ico (n' : ℤ) ((n' : ℤ) + (t' : ℤ)), extCoeff a j| / Real.sqrt (L : ℝ)
          ≤ |∑ j ∈ Finset.Ico (n' : ℤ) ((n' : ℤ) + (t' : ℤ)), extCoeff a j| /
              Real.sqrt (t' : ℝ) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (Real.sqrt_pos.mpr ht'_pos)
              (Real.sqrt_le_sqrt ht'_le_L)
        _ = blockScore a n' t' := rfl
        _ ≤ consecutiveBlockMax a hN := le_consecutiveBlockMax_of_mem a hN ht'_mem hn'_mem
    · have hzero : (∑ j ∈ Finset.Ico p (p + (L : ℤ)), extCoeff a j) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        simp only [Finset.mem_Ico] at hj
        by_cases hj1 : j < 1
        · exact extCoeff_of_lt_one a hj1
        · have hjN : (N : ℤ) < j := by
            simp only [p', q'] at hpq
            omega
          exact extCoeff_of_gt a hjN
      rw [hzero, abs_zero, zero_div]
      exact consecutiveBlockMax_nonneg a hN

/-- Exact equality between the paper's three-term `waveletMaxFormula` and the single-term
positive-denominator `consecutiveBlockMax`. -/
theorem waveletMaxFormula_eq_consecutiveBlockMax {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) :
    waveletMaxFormula a hN = consecutiveBlockMax a hN := by
  refine le_antisymm ?_ ?_
  · rw [waveletMaxFormula_le_iff]
    intro k _ n _
    rw [waveletBraceTerm_def]
    refine max_le ?_ (max_le ?_ ?_)
    · have hset : Finset.Icc n (n + (k : ℤ)) = Finset.Ico n (n + ((k + 1 : ℕ) : ℤ)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; push_cast; omega
      have hsqrt : ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hset, hsqrt]
      exact abs_sum_extCoeff_div_sqrt_le_consecutiveBlockMax a hN n (k + 1)
    · exact abs_sum_extCoeff_div_sqrt_le_consecutiveBlockMax a hN n k
    · have hset : Finset.Icc (n - 1) (n + (k : ℤ) - 1) =
          Finset.Ico (n - 1) ((n - 1) + ((k + 1 : ℕ) : ℤ)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; push_cast; omega
      have hsqrt : ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hset, hsqrt]
      exact abs_sum_extCoeff_div_sqrt_le_consecutiveBlockMax a hN (n - 1) (k + 1)
  · rw [consecutiveBlockMax_le_iff]
    intro t ht n hn
    simp only [Finset.mem_Icc] at ht hn
    set k : ℕ := t - 1
    have hk_mem : k ∈ Finset.Icc 0 (N - 1) := by simp only [Finset.mem_Icc, k]; omega
    have hn_mem : (n : ℤ) ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - (k : ℤ)) := by
      simp only [Finset.mem_Icc, k]; omega
    have hset : Finset.Ico (n : ℤ) ((n : ℤ) + (t : ℤ)) =
        Finset.Icc (n : ℤ) ((n : ℤ) + (k : ℤ)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_Icc, k]; omega
    have hsqrt : (t : ℝ) = (k : ℝ) + 1 := by
      have htk : k + 1 = t := by omega
      exact_mod_cast htk.symm
    have hle : blockScore a n t ≤ waveletBraceTerm a k (n : ℤ) := by
      rw [blockScore_def, waveletBraceTerm_def, hset, hsqrt]
      exact le_max_left _ _
    exact hle.trans (le_waveletMaxFormula_of_mem a hN hk_mem hn_mem)

private theorem extCoeff_nonneg_of_nonneg {N : ℕ} {a : Fin N → ℝ} (ha : ∀ i : Fin N, 0 ≤ a i)
    (j : ℤ) : 0 ≤ extCoeff a j := by
  rw [congr_fun (extCoeff_def a) j]
  split_ifs with h
  · exact ha _
  · exact le_rfl

private theorem extCoeff_nonpos_of_nonpos {N : ℕ} {a : Fin N → ℝ} (ha : ∀ i : Fin N, a i ≤ 0)
    (j : ℤ) : extCoeff a j ≤ 0 := by
  rw [congr_fun (extCoeff_def a) j]
  split_ifs with h
  · exact ha _
  · exact le_rfl

/-- For non-negative sequences `a ≥ 0`, the un-barred `positiveMaxFormula` coincides with
`waveletMaxFormula`. -/
theorem positiveMaxFormula_eq_waveletMaxFormula_of_nonneg {N : ℕ} {a : Fin N → ℝ} (hN : 0 < N)
    (ha : ∀ i : Fin N, 0 ≤ a i) :
    positiveMaxFormula a hN = waveletMaxFormula a hN := by
  have hbrace (k : ℕ) (n : ℤ) : positiveBraceTerm a k n = waveletBraceTerm a k n := by
    have hnn (S : Finset ℤ) : |∑ j ∈ S, extCoeff a j| = ∑ j ∈ S, extCoeff a j :=
      abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ extCoeff_nonneg_of_nonneg ha j)
    rw [positiveBraceTerm_def, waveletBraceTerm_def, hnn, hnn, hnn]
  rw [positiveMaxFormula_def, waveletMaxFormula_def]
  simp_rw [hbrace]

/-- Exact evaluation of `⟪stepFunLp a, waveletAtomLp t _ (blockMidpoint n t)⟫_ℝ` for integer
scale `t ≥ 1`. -/
theorem inner_stepFunLp_waveletAtomLp_blockMidpoint {N : ℕ} (a : Fin N → ℝ) (n : ℕ) {t : ℕ}
    (ht : 1 ≤ t) :
    ⟪stepFunLp a, waveletAtomLp (t : ℝ) (by positivity) (blockMidpoint n t)⟫_ℝ =
      (∑ j ∈ Finset.Ico (n : ℤ) ((n : ℤ) + (t : ℤ)), extCoeff a j) / Real.sqrt (t : ℝ) := by
  have ht0 : 0 < (t : ℝ) := by positivity
  apply Complex.ofReal_injective
  rw [← inner_stepFunLpℂ_waveformAtomLp_zero a ht0 (blockMidpoint n t)]
  let L_idx : ℤ := min 1 (n : ℤ)
  let R_idx : ℤ := max (N : ℤ) ((n : ℤ) + (t : ℤ))
  rw [inner_stepFunLpℂ_eq_sum_Icc_cellAtomIntegral a (L := L_idx) (R := R_idx)
    (min_le_left _ _) (le_max_left _ _) ht0 0 (blockMidpoint n t)]
  have hsub : Finset.Ico (n : ℤ) ((n : ℤ) + (t : ℤ)) ⊆ Finset.Icc L_idx R_idx := by
    intro j hj
    simp only [Finset.mem_Ico, Finset.mem_Icc, L_idx, R_idx] at hj ⊢
    omega
  have hu_left : blockMidpoint n t - (t : ℝ) / 2 = (n : ℝ) - 1 / 2 := by
    rw [blockMidpoint_def]; ring
  have hu_right : blockMidpoint n t + (t : ℝ) / 2 = (n : ℝ) + (t : ℝ) - 1 / 2 := by
    rw [blockMidpoint_def]; ring
  rw [← Finset.sum_subset hsub]
  · have hmid : ∀ j ∈ Finset.Ico (n : ℤ) ((n : ℤ) + (t : ℤ)),
        cellAtomIntegral j (t : ℝ) 0 (blockMidpoint n t) = 1 := by
      intro j hj
      simp only [Finset.mem_Ico] at hj
      have hjn : (n : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
      have hjt : (j : ℝ) + 1 ≤ (n : ℝ) + (t : ℝ) := by
        have : j + 1 ≤ (n : ℤ) + (t : ℤ) := by omega
        exact_mod_cast this
      rw [cellAtomIntegral_zero_freq ht0, hu_left, hu_right]
      have hL : max ((j : ℝ) - 1 / 2) ((n : ℝ) - 1 / 2) = (j : ℝ) - 1 / 2 :=
        max_eq_left (by linarith)
      have hR : min ((j : ℝ) + 1 / 2) ((n : ℝ) + (t : ℝ) - 1 / 2) = (j : ℝ) + 1 / 2 :=
        min_eq_left (by linarith)
      rw [hL, hR]
      norm_num
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [hmid j hj, mul_one]]
    push_cast
    ring
  · intro j _ hjnot
    simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hjnot
    have hdisj : min ((j : ℝ) + 1 / 2) (blockMidpoint n t + (t : ℝ) / 2) ≤
        max ((j : ℝ) - 1 / 2) (blockMidpoint n t - (t : ℝ) / 2) := by
      rw [hu_left, hu_right]
      rcases hjnot with hjlt | hjge
      · have hjle : (j : ℝ) + 1 ≤ (n : ℝ) := by
          have : j + 1 ≤ (n : ℤ) := by omega
          exact_mod_cast this
        exact le_trans (min_le_left _ _) (le_trans (by linarith) (le_max_right _ _))
      · have hjge' : (n : ℝ) + (t : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjge
        exact le_trans (min_le_right _ _) (le_trans (by linarith) (le_max_left _ _))
    rw [cellAtomIntegral_eq_zero_of_disjoint ht0 0 (blockMidpoint n t) hdisj, mul_zero]

/-- At integer scale `t ≥ 1`, zero frequency, and translation `blockMidpoint n t`, the complex
waveform inner-product modulus equals `blockScore a n t`. -/
theorem norm_inner_waveformAtomLp_blockMidpoint {N : ℕ} (a : Fin N → ℝ) (n : ℕ) {t : ℕ}
    (ht : 1 ≤ t) :
    ‖⟪stepFunLpℂ a, waveformAtomLp (t : ℝ) (by positivity) 0 (blockMidpoint n t)⟫_ℂ‖ =
      blockScore a n t := by
  rw [norm_inner_stepFunLpℂ_waveformAtomLp_zero a (by positivity) (blockMidpoint n t),
    inner_stepFunLp_waveletAtomLp_blockMidpoint a n ht, abs_div,
    abs_of_nonneg (Real.sqrt_nonneg _), blockScore_def]

/-! ### 2. Rectangular Wavelet Maximization for Arbitrary Sequences -/

private theorem psi_vertices_le_waveletMaxFormula {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) (n : ℤ)
    (k : ℕ) :
    psi a n k 0 (k : ℝ) ≤ waveletMaxFormula a hN ∧
      psi a n k 0 ((k : ℝ) + 1) ≤ waveletMaxFormula a hN ∧
      psi a n k 1 ((k : ℝ) + 1) ≤ waveletMaxFormula a hN := by
  rw [waveletMaxFormula_eq_consecutiveBlockMax a hN]
  refine ⟨?_, ?_, ?_⟩
  · rw [psi_vertex_zero_natCast]
    exact abs_sum_extCoeff_div_sqrt_le_consecutiveBlockMax a hN n k
  · rw [psi_vertex_zero_succ]
    have hset : Finset.Icc n (n + (k : ℤ)) = Finset.Ico n (n + ((k + 1 : ℕ) : ℤ)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; push_cast; omega
    have hsqrt : (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hset, hsqrt]
    exact abs_sum_extCoeff_div_sqrt_le_consecutiveBlockMax a hN n (k + 1)
  · rw [psi_vertex_one_succ]
    have hset : Finset.Icc (n - 1) (n + (k : ℤ) - 1) =
        Finset.Ico (n - 1) ((n - 1) + ((k + 1 : ℕ) : ℤ)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; push_cast; omega
    have hsqrt : (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hset, hsqrt]
    exact abs_sum_extCoeff_div_sqrt_le_consecutiveBlockMax a hN (n - 1) (k + 1)

private theorem psi_grid_le_waveletMaxFormula {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) {t : ℝ}
    (ht1 : 1 ≤ t) (u : ℝ) :
    let n : ℤ := ⌈u - t / 2 + 1 / 2⌉
    let s : ℝ := ((n : ℝ) - 1 / 2) - (u - t / 2)
    let m : ℕ := ⌊t - s⌋₊
    psi a n m s t ≤ waveletMaxFormula a hN := by
  intro n s m
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hn_ge : u - t / 2 + 1 / 2 ≤ (n : ℝ) := Int.le_ceil _
  have hn_lt : (n : ℝ) < u - t / 2 + 1 / 2 + 1 := Int.ceil_lt_add_one _
  have hs0 : 0 ≤ s := by simp only [s]; linarith
  have hs1 : s ≤ 1 := by simp only [s]; linarith
  have hts_nn : 0 ≤ t - s := by linarith
  have hm_le : (m : ℝ) ≤ t - s := Nat.floor_le hts_nn
  have hm_lt : t - s < (m : ℝ) + 1 := Nat.lt_floor_add_one (t - s)
  set r : ℝ := (t - s) - (m : ℝ)
  have hr0 : 0 ≤ r := sub_nonneg.mpr hm_le
  have hr1 : r ≤ 1 := by simp only [r]; linarith
  have ht_eq : t = (m : ℝ) + s + r := by simp only [r]; ring
  have hcorners : psi a n m s t ≤
      max (max (psi a n m 0 (m : ℝ)) (psi a n m 0 ((m : ℝ) + 1)))
        (max (psi a n m 1 ((m : ℝ) + 1)) (psi a n (m + 1) 1 ((m : ℝ) + 2))) := by
    rw [ht_eq]
    exact psi_le_four_corners a n m hs0 hs1 hr0 hr1 (ht_eq ▸ ht0)
  have hv_m := psi_vertices_le_waveletMaxFormula a hN n m
  have hv_m1 := psi_vertices_le_waveletMaxFormula a hN n (m + 1)
  have hm2 : (m : ℝ) + 2 = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [hm2] at hcorners
  exact hcorners.trans (max_le (max_le hv_m.1 hv_m.2.1) (max_le hv_m.2.2 hv_m1.2.2))

private theorem norm_inner_le_waveletMaxFormula_of_le_one {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (ξ u : ℝ) :
    ‖⟪stepFunLpℂ a, waveformAtomLp t ht0 ξ u⟫_ℂ‖ ≤ waveletMaxFormula a hN := by
  obtain ⟨n₀, -, hn₀_max⟩ :=
    (Finset.Icc (0 : ℤ) N).exists_mem_eq_sup' (by simp) (fun j ↦ |extCoeff a j|)
  have hdom : ∀ j ∈ Finset.Icc (0 : ℤ) N, |extCoeff a j| ≤ |extCoeff a n₀| := by
    intro j hj
    rw [← hn₀_max]
    exact Finset.le_sup' (fun k ↦ |extCoeff a k|) hj
  have hle1 := lemma_model_case_le a hdom ht0 ht1 ξ u
  have hle2 : |extCoeff a n₀| ≤ consecutiveBlockMax a hN := by
    have heq : |extCoeff a n₀| =
        |∑ j ∈ Finset.Ico n₀ (n₀ + ((1 : ℕ) : ℤ)), extCoeff a j| / Real.sqrt ((1 : ℕ) : ℝ) := by
      have hset : Finset.Ico n₀ (n₀ + 1) = {n₀} := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      simp [hset]
    rw [heq]
    exact abs_sum_extCoeff_div_sqrt_le_consecutiveBlockMax a hN n₀ 1
  rw [waveletMaxFormula_eq_consecutiveBlockMax a hN]
  exact hle1.trans hle2

/-- Universal upper bound for any step function against the rectangular wavelet dictionary in
$L^2(\mathbb{R}; \mathbb{C})$. -/
theorem norm_inner_wavelet_le_waveletMaxFormula {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) {t : ℝ}
    (ht : 0 < t) (u : ℝ) :
    ‖⟪stepFunLpℂ a, waveformAtomLp t ht 0 u⟫_ℂ‖ ≤ waveletMaxFormula a hN := by
  rcases le_total t 1 with ht1 | ht1
  · exact norm_inner_le_waveletMaxFormula_of_le_one a hN ht ht1 0 u
  · rw [norm_inner_zero_freq_eq_psi_of_one_le a ht1 u]
    exact psi_grid_le_waveletMaxFormula a hN ht1 u

/-- Universal upper bound for any step function against the real rectangular wavelet dictionary
in $L^2(\mathbb{R})$. -/
theorem abs_inner_waveletAtomLp_le_waveletMaxFormula {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N)
    {t : ℝ} (ht : 0 < t) (u : ℝ) :
    |⟪stepFunLp a, waveletAtomLp t ht u⟫_ℝ| ≤ waveletMaxFormula a hN := by
  rw [← norm_inner_stepFunLpℂ_waveformAtomLp_zero a ht u]
  exact norm_inner_wavelet_le_waveletMaxFormula a hN ht u

/-- Existence of an integer scale `t ∈ [1, N]` and block start `n` with `n + t - 1 ≤ N` attaining
`waveletMaxFormula a hN` at `(t, 0, blockMidpoint n t)`. -/
theorem exists_block_attains_waveletMaxFormula {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) :
    ∃ (t n : ℕ) (ht : 0 < (t : ℝ)),
      1 ≤ t ∧ t ≤ N ∧ 1 ≤ n ∧ n + t - 1 ≤ N ∧
      ‖⟪stepFunLpℂ a, waveformAtomLp (t : ℝ) ht 0 (blockMidpoint n t)⟫_ℂ‖ =
        waveletMaxFormula a hN := by
  obtain ⟨t, ht_mem, n, hn_mem, heq⟩ := exists_eq_consecutiveBlockMax a hN
  simp only [Finset.mem_Icc] at ht_mem hn_mem
  have ht_pos : 0 < (t : ℝ) := by
    have : 1 ≤ t := ht_mem.1
    positivity
  refine ⟨t, n, ht_pos, ht_mem.1, ht_mem.2, hn_mem.1, by omega, ?_⟩
  rw [norm_inner_waveformAtomLp_blockMidpoint a n ht_mem.1, heq,
    waveletMaxFormula_eq_consecutiveBlockMax a hN]

/-- Closed-form maximization over the rectangular wavelet dictionary (`ξ = 0`) for an arbitrary
real sequence `a : Fin N → ℝ`. -/
theorem theorem_gen_wavelet {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) :
    (∀ (t : ℝ) (ht : 0 < t) (u : ℝ),
      ‖⟪stepFunLpℂ a, waveformAtomLp t ht 0 u⟫_ℂ‖ ≤ waveletMaxFormula a hN) ∧
    (∃ (t n : ℕ) (ht : 0 < (t : ℝ)),
      1 ≤ t ∧ t ≤ N ∧ 1 ≤ n ∧ n + t - 1 ≤ N ∧
      ‖⟪stepFunLpℂ a, waveformAtomLp (t : ℝ) ht 0 (blockMidpoint n t)⟫_ℂ‖ =
        waveletMaxFormula a hN) ∧
    sSup {v : ℝ | ∃ (t : ℝ) (ht : 0 < t) (u : ℝ),
      v = ‖⟪stepFunLpℂ a, waveformAtomLp t ht 0 u⟫_ℂ‖} = waveletMaxFormula a hN := by
  have hbound : ∀ (t : ℝ) (ht : 0 < t) (u : ℝ),
      ‖⟪stepFunLpℂ a, waveformAtomLp t ht 0 u⟫_ℂ‖ ≤ waveletMaxFormula a hN :=
    fun t ht u ↦ norm_inner_wavelet_le_waveletMaxFormula a hN ht u
  have hatt := exists_block_attains_waveletMaxFormula a hN
  refine ⟨hbound, hatt, IsGreatest.csSup_eq ⟨?_, ?_⟩⟩
  · obtain ⟨t, n, ht, -, -, -, -, heq⟩ := hatt
    exact ⟨(t : ℝ), ht, blockMidpoint n t, heq.symm⟩
  · rintro v ⟨t, ht, u, rfl⟩
    exact hbound t ht u

/-- Closed-form supremum of `|⟪g, stepFunLp a⟫_ℝ|` over the real dictionary `waveletDictLp`. -/
theorem sSup_abs_inner_waveletAtomLp_eq {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) :
    sSup ((fun g ↦ |⟪g, stepFunLp a⟫_ℝ|) '' waveletDictLp) = waveletMaxFormula a hN := by
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · obtain ⟨t, n, ht, -, -, -, -, heq⟩ := exists_block_attains_waveletMaxFormula a hN
    refine ⟨waveletAtomLp (t : ℝ) ht (blockMidpoint n t),
      mem_waveletDictLp_iff.mpr ⟨(t : ℝ), ht, blockMidpoint n t, rfl⟩, ?_⟩
    dsimp only
    rw [real_inner_comm, ← norm_inner_stepFunLpℂ_waveformAtomLp_zero a ht (blockMidpoint n t),
      heq]
  · rintro v ⟨g, hg, rfl⟩
    obtain ⟨t, ht, u, rfl⟩ := mem_waveletDictLp_iff.mp hg
    dsimp only
    rw [real_inner_comm]
    exact abs_inner_waveletAtomLp_le_waveletMaxFormula a hN ht u

/-- `dictSupInner` of `stepFunLp a` over `waveletDictLp` equals `waveletMaxFormula a hN`. -/
theorem dictSupInner_waveletDictLp_eq {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) :
    dictSupInner waveletDictLp (stepFunLp a) = waveletMaxFormula a hN := by
  rw [dictSupInner_def]
  simp_rw [Real.norm_eq_abs]
  exact sSup_abs_inner_waveletAtomLp_eq a hN

/-- `dictSupInner` of `stepFunLpℂ a` over `waveletDictLpℂ` equals `waveletMaxFormula a hN`. -/
theorem dictSupInner_waveletDictLpℂ_eq {N : ℕ} (a : Fin N → ℝ) (hN : 0 < N) :
    dictSupInner waveletDictLpℂ (stepFunLpℂ a) = waveletMaxFormula a hN := by
  rw [dictSupInner_def, ← (theorem_gen_wavelet a hN).2.2]
  congr 1
  ext v
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨t, ht, u, rfl⟩ := mem_waveletDictLpℂ_iff.mp hg
    exact ⟨t, ht, u, norm_inner_comm_waveformAtomLp a ht 0 u⟩
  · rintro ⟨t, ht, u, rfl⟩
    exact ⟨waveformAtomLp t ht 0 u, mem_waveletDictLpℂ_iff.mpr ⟨t, ht, u, rfl⟩,
      norm_inner_comm_waveformAtomLp a ht 0 u⟩

/-! ### 3. Full Waveform Maximization for Constant-Sign Sequences -/

/-- Universal upper bound over the full time-frequency rectangular waveform dictionary for any
constant-sign sequence (`a ≥ 0` or `a ≤ 0`). -/
theorem norm_inner_waveform_le_waveletMaxFormula_of_const_sign {N : ℕ} {a : Fin N → ℝ}
    (hN : 0 < N) (hsign : (∀ i : Fin N, 0 ≤ a i) ∨ (∀ i : Fin N, a i ≤ 0)) {t : ℝ}
    (ht : 0 < t) (ξ u : ℝ) :
    ‖⟪stepFunLpℂ a, waveformAtomLp t ht ξ u⟫_ℂ‖ ≤ waveletMaxFormula a hN := by
  rcases le_total t 1 with ht1 | ht1
  · exact norm_inner_le_waveletMaxFormula_of_le_one a hN ht ht1 ξ u
  · exact (norm_inner_le_psi_of_one_le_of_const_sign hsign ht1 ξ u).trans
      (psi_grid_le_waveletMaxFormula a hN ht1 u)

/-- Closed-form maximization over the full rectangular time-frequency waveform dictionary for
any constant-sign sequence (`a ≥ 0` or `a ≤ 0`). -/
theorem theorem_positive_const_sign {N : ℕ} {a : Fin N → ℝ} (hN : 0 < N)
    (hsign : (∀ i : Fin N, 0 ≤ a i) ∨ (∀ i : Fin N, a i ≤ 0)) :
    (∀ (t : ℝ) (ht : 0 < t) (ξ u : ℝ),
      ‖⟪stepFunLpℂ a, waveformAtomLp t ht ξ u⟫_ℂ‖ ≤ waveletMaxFormula a hN) ∧
    (∃ (t n : ℕ) (ht : 0 < (t : ℝ)),
      1 ≤ t ∧ t ≤ N ∧ 1 ≤ n ∧ n + t - 1 ≤ N ∧
      ‖⟪stepFunLpℂ a, waveformAtomLp (t : ℝ) ht 0 (blockMidpoint n t)⟫_ℂ‖ =
        waveletMaxFormula a hN) ∧
    sSup {v : ℝ | ∃ (t : ℝ) (ht : 0 < t) (ξ u : ℝ),
      v = ‖⟪stepFunLpℂ a, waveformAtomLp t ht ξ u⟫_ℂ‖} = waveletMaxFormula a hN := by
  have hbound : ∀ (t : ℝ) (ht : 0 < t) (ξ u : ℝ),
      ‖⟪stepFunLpℂ a, waveformAtomLp t ht ξ u⟫_ℂ‖ ≤ waveletMaxFormula a hN :=
    fun t ht ξ u ↦ norm_inner_waveform_le_waveletMaxFormula_of_const_sign hN hsign ht ξ u
  have hatt := exists_block_attains_waveletMaxFormula a hN
  refine ⟨hbound, hatt, IsGreatest.csSup_eq ⟨?_, ?_⟩⟩
  · obtain ⟨t, n, ht, -, -, -, -, heq⟩ := hatt
    exact ⟨(t : ℝ), ht, 0, blockMidpoint n t, heq.symm⟩
  · rintro v ⟨t, ht, ξ, u, rfl⟩
    exact hbound t ht ξ u

/-- `dictSupInner` of `stepFunLpℂ a` over `waveformDictLp` equals `waveletMaxFormula a hN` for
any constant-sign sequence. -/
theorem dictSupInner_waveformDictLp_eq_of_const_sign {N : ℕ} {a : Fin N → ℝ} (hN : 0 < N)
    (hsign : (∀ i : Fin N, 0 ≤ a i) ∨ (∀ i : Fin N, a i ≤ 0)) :
    dictSupInner waveformDictLp (stepFunLpℂ a) = waveletMaxFormula a hN := by
  rw [dictSupInner_def, ← (theorem_positive_const_sign hN hsign).2.2]
  congr 1
  ext v
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨t, ht, ξ, u, rfl⟩ := mem_waveformDictLp_iff.mp hg
    exact ⟨t, ht, ξ, u, norm_inner_comm_waveformAtomLp a ht ξ u⟩
  · rintro ⟨t, ht, ξ, u, rfl⟩
    exact ⟨waveformAtomLp t ht ξ u, mem_waveformDictLp_iff.mpr ⟨t, ht, ξ, u, rfl⟩,
      norm_inner_comm_waveformAtomLp a ht ξ u⟩

/-- Closed-form maximization over the full rectangular time-frequency waveform dictionary for
non-negative sequences (`a ≥ 0`), matching the un-barred formula `positiveMaxFormula a hN`. -/
theorem theorem_positive_nonneg {N : ℕ} {a : Fin N → ℝ} (hN : 0 < N)
    (ha : ∀ i : Fin N, 0 ≤ a i) :
    (∀ (t : ℝ) (ht : 0 < t) (ξ u : ℝ),
      ‖⟪stepFunLpℂ a, waveformAtomLp t ht ξ u⟫_ℂ‖ ≤ positiveMaxFormula a hN) ∧
    (∃ (t n : ℕ) (ht : 0 < (t : ℝ)),
      1 ≤ t ∧ t ≤ N ∧ 1 ≤ n ∧ n + t - 1 ≤ N ∧
      ‖⟪stepFunLpℂ a, waveformAtomLp (t : ℝ) ht 0 (blockMidpoint n t)⟫_ℂ‖ =
        positiveMaxFormula a hN) ∧
    sSup {v : ℝ | ∃ (t : ℝ) (ht : 0 < t) (ξ u : ℝ),
      v = ‖⟪stepFunLpℂ a, waveformAtomLp t ht ξ u⟫_ℂ‖} = positiveMaxFormula a hN := by
  rw [positiveMaxFormula_eq_waveletMaxFormula_of_nonneg hN ha]
  exact theorem_positive_const_sign hN (Or.inl ha)

/-! ### 4. Concrete Counterexamples for Source Statement Discrepancies -/

/-- Two-element non-negative sequence `![1, 1]` witnessing half-integer optimal translation at
even block length `t = 2`. -/
def errataSeqEvenBlock : Fin 2 → ℝ := ![1, 1]

theorem errataSeqEvenBlock_def : errataSeqEvenBlock = ![1, 1] := by
  rfl

/-- First entry of `errataSeqEvenBlock`. -/
@[simp, grind =]
theorem errataSeqEvenBlock_zero : errataSeqEvenBlock 0 = 1 := by
  rfl

/-- Second entry of `errataSeqEvenBlock`. -/
@[simp, grind =]
theorem errataSeqEvenBlock_one : errataSeqEvenBlock 1 = 1 := by
  rfl

/-- Every entry of `errataSeqEvenBlock` is non-negative. -/
theorem errataSeqEvenBlock_nonneg : ∀ i : Fin 2, 0 ≤ errataSeqEvenBlock i :=
  Fin.forall_fin_two.mpr ⟨by simp, by simp⟩

private theorem extCoeff_errataSeqEvenBlock_one : extCoeff errataSeqEvenBlock 1 = 1 := by
  simpa using extCoeff_coe_succ errataSeqEvenBlock 0

private theorem extCoeff_errataSeqEvenBlock_two : extCoeff errataSeqEvenBlock 2 = 1 := by
  simpa using extCoeff_coe_succ errataSeqEvenBlock 1

private theorem blockScore_one_one {N : ℕ} (a : Fin N → ℝ) :
    blockScore a 1 1 = |extCoeff a 1| := by
  have hset : Finset.Ico (1 : ℤ) 2 = {1} := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
  rw [blockScore_def]
  push_cast
  rw [hset, Finset.sum_singleton, Real.sqrt_one, div_one]

private theorem blockScore_two_one {N : ℕ} (a : Fin N → ℝ) :
    blockScore a 2 1 = |extCoeff a 2| := by
  have hset : Finset.Ico (2 : ℤ) 3 = {2} := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
  rw [blockScore_def]
  push_cast
  rw [hset, Finset.sum_singleton, Real.sqrt_one, div_one]

private theorem blockScore_one_two {N : ℕ} (a : Fin N → ℝ) :
    blockScore a 1 2 = |extCoeff a 1 + extCoeff a 2| / Real.sqrt 2 := by
  have hset : Finset.Ico (1 : ℤ) 3 = {1, 2} := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [blockScore_def]
  push_cast
  rw [hset, Finset.sum_pair (by decide)]

private theorem waveletMaxFormula_errataSeqEvenBlock :
    waveletMaxFormula errataSeqEvenBlock (by decide) = Real.sqrt 2 := by
  rw [waveletMaxFormula_eq_consecutiveBlockMax]
  have hb12 : blockScore errataSeqEvenBlock 1 2 = Real.sqrt 2 := by
    rw [blockScore_one_two, extCoeff_errataSeqEvenBlock_one, extCoeff_errataSeqEvenBlock_two]
    have h2 : |(1 : ℝ) + 1| = 2 := by norm_num
    rw [h2, Real.div_sqrt]
  refine le_antisymm ?_ ?_
  · rw [consecutiveBlockMax_le_iff]
    intro t ht n hn
    simp only [Finset.mem_Icc] at ht hn
    have h1_le_sqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    have ht_cases : t = 1 ∨ t = 2 := by omega
    rcases ht_cases with rfl | rfl
    · have hn_cases : n = 1 ∨ n = 2 := by omega
      rcases hn_cases with rfl | rfl
      · rw [blockScore_one_one, extCoeff_errataSeqEvenBlock_one, abs_one]
        exact h1_le_sqrt2
      · rw [blockScore_two_one, extCoeff_errataSeqEvenBlock_two, abs_one]
        exact h1_le_sqrt2
    · have hn1 : n = 1 := by omega
      subst hn1
      exact hb12.le
  · rw [← hb12]
    exact le_consecutiveBlockMax_of_mem errataSeqEvenBlock (by decide) (by decide) (by decide)

/-- The waveform inner-product modulus supremum for `errataSeqEvenBlock = ![1, 1]` equals `√2`. -/
theorem errata_even_block_sSup :
    sSup {v : ℝ | ∃ (t : ℝ) (ht : 0 < t) (ξ u : ℝ),
      v = ‖⟪stepFunLpℂ errataSeqEvenBlock, waveformAtomLp t ht ξ u⟫_ℂ‖} = Real.sqrt 2 := by
  rw [(theorem_positive_const_sign (by decide) (Or.inl errataSeqEvenBlock_nonneg)).2.2,
    waveletMaxFormula_errataSeqEvenBlock]

/-- The supremum `√2` for `errataSeqEvenBlock` is attained at `(t, ξ, u) = (2, 0, 3/2)`. -/
theorem errata_even_block_attained_half_int :
    ‖⟪stepFunLpℂ errataSeqEvenBlock, waveformAtomLp 2 two_pos 0 (3 / 2 : ℝ)⟫_ℂ‖ =
      Real.sqrt 2 := by
  have hmid : (3 / 2 : ℝ) = blockMidpoint 1 2 := by rw [blockMidpoint_def]; norm_num
  have h := norm_inner_waveformAtomLp_blockMidpoint errataSeqEvenBlock 1 (t := 2) (by decide)
  rw [← hmid, blockScore_one_two, extCoeff_errataSeqEvenBlock_one,
    extCoeff_errataSeqEvenBlock_two] at h
  push_cast at h
  have h2 : |(1 : ℝ) + 1| / Real.sqrt 2 = Real.sqrt 2 := by
    have hnum : |(1 : ℝ) + 1| = 2 := by norm_num
    rw [hnum, Real.div_sqrt]
  exact h.trans h2

/-- Whenever `t ≥ 1` and `u` are both restricted to integers, the waveform inner-product modulus
for `errataSeqEvenBlock = ![1, 1]` is at most `2 / √3 < √2`. -/
theorem errata_even_block_strict_lt_at_int_translation (t : ℕ) (ht : 1 ≤ t) (u : ℤ) (ξ : ℝ) :
    ‖⟪stepFunLpℂ errataSeqEvenBlock,
      waveformAtomLp (t : ℝ) (by positivity) ξ (u : ℝ)⟫_ℂ‖ ≤ 2 / Real.sqrt 3 ∧
    2 / Real.sqrt 3 < Real.sqrt 2 := by
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hstrict : 2 / Real.sqrt 3 < Real.sqrt 2 := by
    rw [div_lt_iff₀ hsqrt3_pos]
    have hsq : (2 : ℝ) ^ 2 < (Real.sqrt 2 * Real.sqrt 3) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [mul_pos hsqrt2_pos hsqrt3_pos]
  refine ⟨?_, hstrict⟩
  have ht0 : 0 < (t : ℝ) := by positivity
  have hexpand : ‖⟪stepFunLpℂ errataSeqEvenBlock, waveformAtomLp (t : ℝ) ht0 ξ (u : ℝ)⟫_ℂ‖ ≤
      (‖cellAtomIntegral 1 (t : ℝ) ξ (u : ℝ)‖ + ‖cellAtomIntegral 2 (t : ℝ) ξ (u : ℝ)‖) /
        Real.sqrt (t : ℝ) := by
    rw [inner_stepFunLpℂ_eq_sum_Icc_cellAtomIntegral errataSeqEvenBlock (L := 1) (R := 2)
      le_rfl le_rfl ht0 ξ (u : ℝ)]
    have hset : Finset.Icc (1 : ℤ) 2 = {1, 2} := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [hset, Finset.sum_pair (by decide), extCoeff_errataSeqEvenBlock_one,
      extCoeff_errataSeqEvenBlock_two, Complex.ofReal_one, one_mul, one_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (norm_add_le _ _) (Real.sqrt_nonneg _)
  have hcell_le_one (j : ℤ) : ‖cellAtomIntegral j (t : ℝ) ξ (u : ℝ)‖ ≤ 1 := by
    refine (norm_cellAtomIntegral_le ht0 ξ (u : ℝ)).trans (max_le zero_le_one ?_)
    have h1 := min_le_left ((j : ℝ) + 1 / 2) ((u : ℝ) + (t : ℝ) / 2)
    have h2 := le_max_left ((j : ℝ) - 1 / 2) ((u : ℝ) - (t : ℝ) / 2)
    linarith
  by_cases ht1 : t = 1
  · subst ht1
    have hdom : ∀ j ∈ Finset.Icc (0 : ℤ) 2,
        |extCoeff errataSeqEvenBlock j| ≤ |extCoeff errataSeqEvenBlock 1| := by
      intro j hj
      simp only [Finset.mem_Icc] at hj
      have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hj_cases with rfl | rfl | rfl
      · simp [extCoeff_errataSeqEvenBlock_one]
      · exact le_rfl
      · simp [extCoeff_errataSeqEvenBlock_one, extCoeff_errataSeqEvenBlock_two]
    have h1 := lemma_model_case_le errataSeqEvenBlock hdom ht0 (by norm_num) ξ (u : ℝ)
    rw [extCoeff_errataSeqEvenBlock_one, abs_one] at h1
    have hsqrt3_le : Real.sqrt 3 ≤ 2 := by
      have hsq : (Real.sqrt 3) ^ 2 ≤ (2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [hsqrt3_pos]
    exact h1.trans ((le_div_iff₀ hsqrt3_pos).mpr (by linarith))
  · by_cases ht2 : t = 2
    · subst ht2
      have hoverlap : ‖cellAtomIntegral 1 (2 : ℝ) ξ (u : ℝ)‖ +
          ‖cellAtomIntegral 2 (2 : ℝ) ξ (u : ℝ)‖ ≤ 3 / 2 := by
        have hb1 := norm_cellAtomIntegral_le (j := 1) (t := 2) (by norm_num) ξ (u : ℝ)
        have hb2 := norm_cellAtomIntegral_le (j := 2) (t := 2) (by norm_num) ξ (u : ℝ)
        have hu_cases : u ≤ 0 ∨ u = 1 ∨ u = 2 ∨ 3 ≤ u := by omega
        rcases hu_cases with hu0 | rfl | rfl | hu3
        · have hu0' : (u : ℝ) ≤ 0 := by exact_mod_cast hu0
          have hc1 : ‖cellAtomIntegral 1 (2 : ℝ) ξ (u : ℝ)‖ ≤ 1 / 2 := by
            refine hb1.trans (max_le (by norm_num) ?_)
            have := min_le_right ((1 : ℝ) + 1 / 2) ((u : ℝ) + 2 / 2)
            have := le_max_left ((1 : ℝ) - 1 / 2) ((u : ℝ) - 2 / 2)
            linarith
          have hc2 : ‖cellAtomIntegral 2 (2 : ℝ) ξ (u : ℝ)‖ ≤ 0 := by
            refine hb2.trans (max_le le_rfl ?_)
            have := min_le_right ((2 : ℝ) + 1 / 2) ((u : ℝ) + 2 / 2)
            have := le_max_left ((2 : ℝ) - 1 / 2) ((u : ℝ) - 2 / 2)
            linarith
          linarith
        · norm_num at hb1 hb2
          linarith
        · norm_num at hb1 hb2
          linarith
        · have hu3' : (3 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu3
          have hc1 : ‖cellAtomIntegral 1 (2 : ℝ) ξ (u : ℝ)‖ ≤ 0 := by
            refine hb1.trans (max_le le_rfl ?_)
            have := min_le_left ((1 : ℝ) + 1 / 2) ((u : ℝ) + 2 / 2)
            have := le_max_right ((1 : ℝ) - 1 / 2) ((u : ℝ) - 2 / 2)
            linarith
          have hc2 : ‖cellAtomIntegral 2 (2 : ℝ) ξ (u : ℝ)‖ ≤ 1 / 2 := by
            refine hb2.trans (max_le (by norm_num) ?_)
            have := min_le_left ((2 : ℝ) + 1 / 2) ((u : ℝ) + 2 / 2)
            have := le_max_right ((2 : ℝ) - 1 / 2) ((u : ℝ) - 2 / 2)
            linarith
          linarith
      have hdiv : (3 / 2 : ℝ) / Real.sqrt 2 ≤ 2 / Real.sqrt 3 := by
        rw [div_le_div_iff₀ hsqrt2_pos hsqrt3_pos]
        have hsq : ((3 / 2 : ℝ) * Real.sqrt 3) ^ 2 ≤ (2 * Real.sqrt 2) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
          norm_num
        nlinarith [hsqrt2_pos, hsqrt3_pos]
      exact hexpand.trans ((div_le_div_of_nonneg_right hoverlap hsqrt2_pos.le).trans hdiv)
    · have ht3 : 3 ≤ t := by omega
      have ht3' : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht3
      have hsum2 : ‖cellAtomIntegral 1 (t : ℝ) ξ (u : ℝ)‖ +
          ‖cellAtomIntegral 2 (t : ℝ) ξ (u : ℝ)‖ ≤ 2 := by
        linarith [hcell_le_one 1, hcell_le_one 2]
      exact hexpand.trans
        ((div_le_div_of_nonneg_right hsum2 (Real.sqrt_nonneg _)).trans
          (div_le_div_of_nonneg_left (by norm_num) hsqrt3_pos (Real.sqrt_le_sqrt ht3')))

/-- Two-element negative sequence `![-1, -2]` witnessing the missing absolute value bars in the
un-barred maximization formula. -/
def errataSeqNeg : Fin 2 → ℝ := ![-1, -2]

theorem errataSeqNeg_def : errataSeqNeg = ![-1, -2] := by
  rfl

/-- First entry of `errataSeqNeg`. -/
@[simp, grind =]
theorem errataSeqNeg_zero : errataSeqNeg 0 = -1 := by
  rfl

/-- Second entry of `errataSeqNeg`. -/
@[simp, grind =]
theorem errataSeqNeg_one : errataSeqNeg 1 = -2 := by
  rfl

/-- Every entry of `errataSeqNeg` is non-positive. -/
theorem errataSeqNeg_nonpos : ∀ i : Fin 2, errataSeqNeg i ≤ 0 :=
  Fin.forall_fin_two.mpr ⟨by simp, by simp⟩

private theorem extCoeff_errataSeqNeg_one : extCoeff errataSeqNeg 1 = -1 := by
  simpa using extCoeff_coe_succ errataSeqNeg 0

private theorem extCoeff_errataSeqNeg_two : extCoeff errataSeqNeg 2 = -2 := by
  simpa using extCoeff_coe_succ errataSeqNeg 1

private theorem waveletMaxFormula_errataSeqNeg :
    waveletMaxFormula errataSeqNeg (by decide) = 3 / Real.sqrt 2 := by
  rw [waveletMaxFormula_eq_consecutiveBlockMax]
  have hb12 : blockScore errataSeqNeg 1 2 = 3 / Real.sqrt 2 := by
    rw [blockScore_one_two, extCoeff_errataSeqNeg_one, extCoeff_errataSeqNeg_two]
    norm_num
  refine le_antisymm ?_ ?_
  · rw [consecutiveBlockMax_le_iff]
    intro t ht n hn
    simp only [Finset.mem_Icc] at ht hn
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h2_le : (2 : ℝ) ≤ 3 / Real.sqrt 2 := by
      rw [le_div_iff₀ hsqrt2_pos]
      have hsq : (2 * Real.sqrt 2) ^ 2 ≤ (3 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [hsqrt2_pos]
    have ht_cases : t = 1 ∨ t = 2 := by omega
    rcases ht_cases with rfl | rfl
    · have hn_cases : n = 1 ∨ n = 2 := by omega
      rcases hn_cases with rfl | rfl
      · rw [blockScore_one_one, extCoeff_errataSeqNeg_one]
        norm_num
        linarith
      · rw [blockScore_two_one, extCoeff_errataSeqNeg_two]
        norm_num
        exact h2_le
    · have hn1 : n = 1 := by omega
      subst hn1
      exact hb12.le
  · rw [← hb12]
    exact le_consecutiveBlockMax_of_mem errataSeqNeg (by decide) (by decide) (by decide)

/-- The waveform inner-product modulus supremum for `errataSeqNeg = ![-1, -2]` equals
`3 / √2`. -/
theorem errata_neg_seq_sSup :
    sSup {v : ℝ | ∃ (t : ℝ) (ht : 0 < t) (ξ u : ℝ),
      v = ‖⟪stepFunLpℂ errataSeqNeg, waveformAtomLp t ht ξ u⟫_ℂ‖} = 3 / Real.sqrt 2 := by
  rw [(theorem_positive_const_sign (by decide) (Or.inr errataSeqNeg_nonpos)).2.2,
    waveletMaxFormula_errataSeqNeg]

/-- For `errataSeqNeg = ![-1, -2]`, the un-barred formula `positiveMaxFormula` evaluates to `0`,
strictly below the true inner-product modulus supremum `3 / √2`. -/
theorem errata_neg_seq_unbarred_mismatch :
    positiveMaxFormula errataSeqNeg (by decide) = 0 ∧
      positiveMaxFormula errataSeqNeg (by decide) < 3 / Real.sqrt 2 := by
  have heq : positiveMaxFormula errataSeqNeg (by decide) = 0 := by
    refine le_antisymm ?_ ?_
    · rw [positiveMaxFormula_le_iff]
      intro k _ n _
      have hnp (S : Finset ℤ) (d : ℝ) :
          (∑ j ∈ S, extCoeff errataSeqNeg j) / Real.sqrt d ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg
          (Finset.sum_nonpos fun j _ ↦ extCoeff_nonpos_of_nonpos errataSeqNeg_nonpos j)
          (Real.sqrt_nonneg d)
      rw [positiveBraceTerm_def]
      exact max_le (hnp _ _) (max_le (hnp _ _) (hnp _ _))
    · have h0 : 0 ≤ positiveBraceTerm errataSeqNeg 0 1 := by
        rw [positiveBraceTerm_def]
        refine le_trans ?_ (le_max_of_le_right (le_max_right _ _))
        have hset : Finset.Icc ((1 : ℤ) - 1) ((1 : ℤ) + ((0 : ℕ) : ℤ) - 1) = {0} := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
        rw [hset, Finset.sum_singleton, extCoeff_zero, zero_div]
      exact h0.trans (le_positiveMaxFormula_of_mem errataSeqNeg (by decide)
        (by decide) (by decide))
  refine ⟨heq, ?_⟩
  rw [heq]
  positivity

end Papers.arxiv_2206_11158
