module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stefano Della Fiore, Marco Dalai, Ugo Vaccaro, "Achievable Rates and Algorithms for Group Testing
with Runlength Constraints", arXiv:2208.14066 (v1), https://arxiv.org/abs/2208.14066. Original
paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2208_14066.BinomialBounds

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Cheng's $q$-ary Block-Expansion Construction and Explicit Length Bounds

This module formalizes Cheng's `q`-ary-to-binary block-expansion construction for `(k, n, d)`-
superimposed codes, the maximum rate `B_k = max_{q ≥ 2} B_{k, q}` and its attainment, the
asymptotic linearity in `k` of maximizing alphabet sizes `q`, the resulting explicit length upper
bound, and leading-coefficient comparisons against the direct Lovász-Local-Lemma and union-bound
estimates from Section II of Della Fiore, Dalai, and Vaccaro, *Achievable Rates and Algorithms for
Group Testing with Runlength Constraints* (`arXiv:2208.14066v1`).

## Main declarations

- `Papers.arxiv_2208_14066.chengRate`, `Papers.arxiv_2208_14066.chengMaxRate`,
  `Papers.arxiv_2208_14066.chengRate_pos`, `Papers.arxiv_2208_14066.chengRate_le_logb_div`,
  `Papers.arxiv_2208_14066.chengRate_le_chengMaxRate`, and
  `Papers.arxiv_2208_14066.exists_chengRate_eq_chengMaxRate`: rate `B_{k, q}`, maximum rate
  `B_k = max_{q ≥ 2} B_{k, q}`, positivity, asymptotic decay upper bound, and attainment.
- `Papers.arxiv_2208_14066.chengBlockIdx`, `Papers.arxiv_2208_14066.chengExpandMatrix`,
  `Papers.arxiv_2208_14066.trimmed_le_full`,
  `Papers.arxiv_2208_14066.chengExpandMatrixTrimmed`,
  `Papers.arxiv_2208_14066.isRunlengthVector_colVec_chengExpandMatrix`,
  `Papers.arxiv_2208_14066.isRunlengthVector_colVec_chengExpandMatrixTrimmed`,
  `Papers.arxiv_2208_14066.hammingWeight_colVec_chengExpandMatrix`,
  `Papers.arxiv_2208_14066.hammingWeight_colVec_chengExpandMatrixTrimmed`,
  `Papers.arxiv_2208_14066.isRunlengthSuperimposedCode_chengExpandMatrix`, and
  `Papers.arxiv_2208_14066.isRunlengthSuperimposedCode_chengExpandMatrixTrimmed`: full and
  trimmed block-expansion encodings of a `q`-ary matrix into a `d`-runlength binary superimposed
  code.
- `Papers.arxiv_2208_14066.exists_isRunlengthSuperimposedCode_of_cheng_union_bound`,
  `Papers.arxiv_2208_14066.exists_isRunlengthSuperimposedCode_of_cheng_union_bound_trimmed`,
  `Papers.arxiv_2208_14066.exists_isRunlengthSuperimposedCode_cheng`,
  `Papers.arxiv_2208_14066.exists_isRunlengthSuperimposedCode_cheng_trimmed`,
  `Papers.arxiv_2208_14066.exists_isRunlengthSuperimposedCode_chengMaxRate`,
  `Papers.arxiv_2208_14066.exists_isRunlengthSuperimposedCode_chengMaxRate_trimmed`, and
  `Papers.arxiv_2208_14066.chengMaximizer_linear_in_k`: probabilistic existence of
  `(k, n, d)`-superimposed codes via Cheng's construction (with full and trimmed final blocks),
  the `B_k`-parameterized length bounds, and linear growth of optimal alphabet sizes `q` in `k`.
- `Papers.arxiv_2208_14066.chengExplicitBound`, `Papers.arxiv_2208_14066.inv_chengRate_ceil_le`,
  `Papers.arxiv_2208_14066.exists_isRunlengthSuperimposedCode_chengCeilRate`,
  `Papers.arxiv_2208_14066.exists_isRunlengthSuperimposedCode_chengExplicit`,
  `Papers.arxiv_2208_14066.exists_isRunlengthSuperimposedCode_chengExplicit_trimmed`,
  `Papers.arxiv_2208_14066.cheng_quad_coeff_lt_corImpBound2`,
  `Papers.arxiv_2208_14066.cheng_quad_coeff_lt_olgica`,
  `Papers.arxiv_2208_14066.cheng_quad_coeff_lt_olgica_limit`,
  `Papers.arxiv_2208_14066.cheng_dk_coeff_lt_olgica`, and
  `Papers.arxiv_2208_14066.corImpBound2_dk_coeff_lt_cheng`: explicit length bounds from the
  ceiling choice of `q` and leading-coefficient comparisons.

## Source correspondence

- Section II, Theorem 2.13 (`\label{th:ChengExtension}`, Equation `\label{eq:Bk}`,
  `main.tex` lines 285–296):
  `Papers.arxiv_2208_14066.chengRate`,
  `Papers.arxiv_2208_14066.chengMaxRate`,
  `Papers.arxiv_2208_14066.exists_chengRate_eq_chengMaxRate`,
  `Papers.arxiv_2208_14066.chengExpandMatrix`,
  `Papers.arxiv_2208_14066.chengExpandMatrixTrimmed`,
  `Papers.arxiv_2208_14066.isRunlengthSuperimposedCode_chengExpandMatrix`,
  `Papers.arxiv_2208_14066.isRunlengthSuperimposedCode_chengExpandMatrixTrimmed`,
  `Papers.arxiv_2208_14066.exists_isRunlengthSuperimposedCode_of_cheng_union_bound`,
  `Papers.arxiv_2208_14066.exists_isRunlengthSuperimposedCode_of_cheng_union_bound_trimmed`,
  `Papers.arxiv_2208_14066.exists_isRunlengthSuperimposedCode_cheng`,
  `Papers.arxiv_2208_14066.exists_isRunlengthSuperimposedCode_cheng_trimmed`,
  `Papers.arxiv_2208_14066.exists_isRunlengthSuperimposedCode_chengMaxRate`,
  `Papers.arxiv_2208_14066.exists_isRunlengthSuperimposedCode_chengMaxRate_trimmed`,
  `Papers.arxiv_2208_14066.chengMaximizer_linear_in_k`.
- Section II, Equation (15) (`\label{eq:ChengExplicit}`, `main.tex` lines 297–301):
  `Papers.arxiv_2208_14066.chengExplicitBound`,
  `Papers.arxiv_2208_14066.inv_chengRate_ceil_le`,
  `Papers.arxiv_2208_14066.exists_isRunlengthSuperimposedCode_chengCeilRate`,
  `Papers.arxiv_2208_14066.exists_isRunlengthSuperimposedCode_chengExplicit`,
  `Papers.arxiv_2208_14066.exists_isRunlengthSuperimposedCode_chengExplicit_trimmed`,
  `Papers.arxiv_2208_14066.cheng_quad_coeff_lt_corImpBound2`,
  `Papers.arxiv_2208_14066.cheng_quad_coeff_lt_olgica`,
  `Papers.arxiv_2208_14066.cheng_quad_coeff_lt_olgica_limit`,
  `Papers.arxiv_2208_14066.cheng_dk_coeff_lt_olgica`,
  `Papers.arxiv_2208_14066.corImpBound2_dk_coeff_lt_cheng`.
-/

public section

namespace Papers.arxiv_2208_14066

/-! ### Rate definitions and block-expansion construction -/

/-- The Cheng block-expansion rate
`-Real.logb 2 (1 - (1 - 1 / q) ^ (k - 1)) / (q + d)`. -/
noncomputable def chengRate (k q d : ℕ) : ℝ :=
  -Real.logb 2 (1 - (1 - 1 / (q : ℝ)) ^ (k - 1)) / ((q : ℝ) + (d : ℝ))

/-- Definitional unfolding of `chengRate`. -/
theorem chengRate_def (k q d : ℕ) :
    chengRate k q d =
      -Real.logb 2 (1 - (1 - 1 / (q : ℝ)) ^ (k - 1)) / ((q : ℝ) + (d : ℝ)) := by
  rfl

/-- The maximum Cheng rate `⨆ q ≥ 2, chengRate k q d`. -/
noncomputable def chengMaxRate (k d : ℕ) : ℝ :=
  ⨆ q : {q : ℕ // 2 ≤ q}, chengRate k q.1 d

/-- Definitional unfolding of `chengMaxRate`. -/
theorem chengMaxRate_def (k d : ℕ) :
    chengMaxRate k d = ⨆ q : {q : ℕ // 2 ≤ q}, chengRate k q.1 d := by
  rfl

/-- The explicit Cheng length bound
`d * k * log_2(n / k) + (1 / ln 2) * k * (k - 1) * log_2(n / k) +
  ((1 / ln 2) * (k - 1) + d) * log_2(k * e ^ k)`. -/
noncomputable def chengExplicitBound (k n d : ℕ) : ℝ :=
  (d : ℝ) * (k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) +
    (1 / Real.log 2) * (k : ℝ) * ((k : ℝ) - 1) * Real.logb 2 ((n : ℝ) / (k : ℝ)) +
    ((1 / Real.log 2) * ((k : ℝ) - 1) + (d : ℝ)) * Real.logb 2 ((k : ℝ) * Real.exp (k : ℝ))

/-- Definitional unfolding of `chengExplicitBound`. -/
theorem chengExplicitBound_def (k n d : ℕ) :
    chengExplicitBound k n d =
      (d : ℝ) * (k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) +
        (1 / Real.log 2) * (k : ℝ) * ((k : ℝ) - 1) * Real.logb 2 ((n : ℝ) / (k : ℝ)) +
        ((1 / Real.log 2) * ((k : ℝ) - 1) + (d : ℝ)) *
          Real.logb 2 ((k : ℝ) * Real.exp (k : ℝ)) := by
  rfl

/-- The block index `r.1 / (q + d) : Fin m` of a row `r : Fin (m * (q + d))`. -/
def chengBlockIdx {m q d : ℕ} (r : Fin (m * (q + d))) : Fin m :=
  ⟨r.1 / (q + d), Nat.div_lt_of_lt_mul (Nat.mul_comm m (q + d) ▸ r.2)⟩

/-- Value projection of `chengBlockIdx`. -/
@[simp, grind =]
theorem chengBlockIdx_val {m q d : ℕ} (r : Fin (m * (q + d))) :
    (chengBlockIdx r).1 = r.1 / (q + d) := by
  rfl

/-- Cheng's `q`-ary-to-binary block expansion: each `q`-ary symbol `s : Fin q` is mapped to a binary
block of length `q + d` with a single `true` at position `s.1 < q`, leaving the last `d` positions
of every block `false`. -/
def chengExpandMatrix {m n q : ℕ} (d : ℕ)
    (Q : Matrix (Fin m) (Fin n) (Fin q)) : Matrix (Fin (m * (q + d))) (Fin n) Bool :=
  fun r j ↦ decide (r.1 % (q + d) = (Q (chengBlockIdx r) j).1)

/-- Definitional unfolding of `chengExpandMatrix`. -/
theorem chengExpandMatrix_def {m n q : ℕ} (d : ℕ)
    (Q : Matrix (Fin m) (Fin n) (Fin q)) :
    chengExpandMatrix d Q = fun r j ↦ decide (r.1 % (q + d) = (Q (chengBlockIdx r) j).1) := by
  rfl

/-- Entry evaluation of `chengExpandMatrix`. -/
@[simp, grind =]
theorem chengExpandMatrix_apply {m n q : ℕ} (d : ℕ)
    (Q : Matrix (Fin m) (Fin n) (Fin q)) (r : Fin (m * (q + d))) (j : Fin n) :
    chengExpandMatrix d Q r j = decide (r.1 % (q + d) = (Q (chengBlockIdx r) j).1) := by
  rfl

private lemma chengRow_spec {m q d : ℕ} (hq : 1 ≤ q) (b : Fin m) (s : Fin q) :
    ∃ r : Fin (m * (q + d)), chengBlockIdx r = b ∧ r.1 % (q + d) = s.1 := by
  have hqd : 0 < q + d := by omega
  have hlt : b.1 * (q + d) + s.1 < m * (q + d) := by
    have h1 : (b.1 + 1) * (q + d) ≤ m * (q + d) := Nat.mul_le_mul_right (q + d) b.2
    have h2 : s.1 < q := s.2
    nlinarith
  have hmod : (b.1 * (q + d) + s.1) % (q + d) = s.1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt (s.2.trans_le (Nat.le_add_right q d))
  have hdiv : (b.1 * (q + d) + s.1) / (q + d) = b.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hqd,
      Nat.div_eq_zero_iff.mpr (Or.inr (s.2.trans_le (Nat.le_add_right q d))), zero_add]
  exact ⟨⟨b.1 * (q + d) + s.1, hlt⟩, Fin.ext hdiv, hmod⟩

/-- Every column of `chengExpandMatrix d Q` is a `d`-runlength binary vector. -/
theorem isRunlengthVector_colVec_chengExpandMatrix {m n q : ℕ} (d : ℕ)
    (Q : Matrix (Fin m) (Fin n) (Fin q)) (j : Fin n) :
    IsRunlengthVector d (colVec (chengExpandMatrix d Q) j) := by
  rw [isRunlengthVector_iff]
  intro i₁ i₂ hlt h1 h2
  simp only [colVec_apply, chengExpandMatrix_apply, decide_eq_true_eq] at h1 h2
  have hr₁_lt : i₁.1 % (q + d) < q := h1 ▸ (Q (chengBlockIdx i₁) j).2
  have hr₂_lt : i₂.1 % (q + d) < q := h2 ▸ (Q (chengBlockIdx i₂) j).2
  have hdiv₁ := (Nat.div_add_mod i₁.1 (q + d)).symm
  have hdiv₂ := (Nat.div_add_mod i₂.1 (q + d)).symm
  have hb_lt : i₁.1 / (q + d) < i₂.1 / (q + d) := by
    by_contra hge
    have hdiv_eq : i₁.1 / (q + d) = i₂.1 / (q + d) :=
      le_antisymm (Nat.div_le_div_right hlt.le) (not_lt.mp hge)
    have hb_eq : chengBlockIdx i₁ = chengBlockIdx i₂ := Fin.ext hdiv_eq
    have hmod_eq : i₁.1 % (q + d) = i₂.1 % (q + d) := by rw [h1, h2, hb_eq]
    exact hlt.ne (Fin.ext (by
      rw [← Nat.div_add_mod i₁.1 (q + d), ← Nat.div_add_mod i₂.1 (q + d), hdiv_eq, hmod_eq]))
  have hmul_le : (i₁.1 / (q + d) + 1) * (q + d) ≤ (i₂.1 / (q + d)) * (q + d) :=
    Nat.mul_le_mul_right (q + d) hb_lt
  nlinarith

/-- For `1 ≤ q`, every column of `chengExpandMatrix d Q` has Hamming weight `m`. -/
theorem hammingWeight_colVec_chengExpandMatrix {m n q : ℕ} (hq : 1 ≤ q) (d : ℕ)
    (Q : Matrix (Fin m) (Fin n) (Fin q)) (j : Fin n) :
    hammingWeight (colVec (chengExpandMatrix d Q) j) = m := by
  rw [hammingWeight_def]
  refine (Finset.card_bij
    (fun (r : Fin (m * (q + d))) _ ↦ chengBlockIdx r)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun r₁ hr₁ r₂ hr₂ hEq ↦ ?_)
    (fun b _ ↦ ?_)).trans (Finset.card_fin m)
  · simp only [mem_supportFinset, colVec_apply, chengExpandMatrix_apply,
      decide_eq_true_eq] at hr₁ hr₂
    have hdiv : r₁.1 / (q + d) = r₂.1 / (q + d) := congrArg Fin.val hEq
    have hmod : r₁.1 % (q + d) = r₂.1 % (q + d) := by rw [hr₁, hr₂, hEq]
    ext
    rw [← Nat.div_add_mod r₁.1 (q + d), ← Nat.div_add_mod r₂.1 (q + d), hdiv, hmod]
  · obtain ⟨r, hr_blk, hr_mod⟩ := chengRow_spec (d := d) hq b (Q b j)
    refine ⟨r, ?_, hr_blk⟩
    simp [mem_supportFinset, colVec_apply, chengExpandMatrix_apply, hr_mod, hr_blk]

/-- If `Q : Matrix (Fin m) (Fin n) (Fin q)` satisfies the `q`-ary superimposed property that for
every `k`-subset `S ⊆ Fin n` and every `i ∈ S`, there exists a row `b : Fin m` with
`∀ j ∈ S, j ≠ i → Q b j ≠ Q b i`, then `chengExpandMatrix d Q` is a `(k, n, d)`-superimposed
code of length `m * (q + d)`. -/
theorem isRunlengthSuperimposedCode_chengExpandMatrix {m n q k d : ℕ} (hq : 1 ≤ q)
    (Q : Matrix (Fin m) (Fin n) (Fin q))
    (hQ : ∀ S : Finset (Fin n), S.card = k → ∀ i ∈ S,
      ∃ b : Fin m, ∀ j ∈ S, j ≠ i → Q b j ≠ Q b i) :
    IsRunlengthSuperimposedCode k d (chengExpandMatrix d Q) := by
  rw [isRunlengthSuperimposedCode_iff]
  refine ⟨isRunlengthVector_colVec_chengExpandMatrix d Q, fun S hS i hiS ↦ ?_⟩
  obtain ⟨b, hb⟩ := hQ S hS i hiS
  obtain ⟨r, hr_blk, hr_mod⟩ := chengRow_spec (d := d) hq b (Q b i)
  rw [isColIsolatedIn_iff]
  refine ⟨r, ?_, fun j hjS hjne ↦ ?_⟩
  · simp only [chengExpandMatrix_apply, decide_eq_true_eq, hr_mod, hr_blk]
  · simp only [chengExpandMatrix_apply, decide_eq_false_iff_not, hr_mod, hr_blk]
    exact fun hEq ↦ hb j hjS hjne (Fin.ext hEq.symm)

/-- For `1 ≤ m`, the trimmed block-expansion length `(m - 1) * (q + d) + q` is at most
`m * (q + d)`. -/
theorem trimmed_le_full {m q d : ℕ} (hm : 1 ≤ m) :
    (m - 1) * (q + d) + q ≤ m * (q + d) := by
  have hm1 : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
  conv_rhs => rw [hm1, Nat.add_mul, one_mul]
  omega

private lemma lt_trimmed_of_chengExpandMatrix_eq_true {m n q d : ℕ}
    {Q : Matrix (Fin m) (Fin n) (Fin q)} {r : Fin (m * (q + d))} {j : Fin n}
    (hr : chengExpandMatrix d Q r j = true) :
    r.1 < (m - 1) * (q + d) + q := by
  simp only [chengExpandMatrix_apply, decide_eq_true_eq] at hr
  have hmod_lt : r.1 % (q + d) < q := hr ▸ (Q (chengBlockIdx r) j).2
  have hdiv_le : r.1 / (q + d) ≤ m - 1 := Nat.le_sub_one_of_lt (chengBlockIdx r).2
  have hmul_le : (r.1 / (q + d)) * (q + d) ≤ (m - 1) * (q + d) :=
    Nat.mul_le_mul_right (q + d) hdiv_le
  have hdecomp := Nat.div_add_mod r.1 (q + d)
  rw [Nat.mul_comm] at hdecomp
  omega

/-- Trimmed version of Cheng's `q`-ary-to-binary block expansion for `1 ≤ m`: drops the trailing `d`
all-`false` rows of the `m`-th block, reducing length from `m * (q + d)` to
`(m - 1) * (q + d) + q`. -/
def chengExpandMatrixTrimmed {m n q : ℕ} (hm : 1 ≤ m) (d : ℕ)
    (Q : Matrix (Fin m) (Fin n) (Fin q)) :
    Matrix (Fin ((m - 1) * (q + d) + q)) (Fin n) Bool :=
  fun r j ↦ chengExpandMatrix d Q ⟨r.1, lt_of_lt_of_le r.2 (trimmed_le_full hm)⟩ j

/-- Definitional unfolding of `chengExpandMatrixTrimmed`. -/
theorem chengExpandMatrixTrimmed_def {m n q : ℕ} (hm : 1 ≤ m) (d : ℕ)
    (Q : Matrix (Fin m) (Fin n) (Fin q)) :
    chengExpandMatrixTrimmed hm d Q =
      fun r j ↦ chengExpandMatrix d Q ⟨r.1, lt_of_lt_of_le r.2 (trimmed_le_full hm)⟩ j := by
  rfl

/-- Entry evaluation of `chengExpandMatrixTrimmed`. -/
@[simp, grind =]
theorem chengExpandMatrixTrimmed_apply {m n q : ℕ} (hm : 1 ≤ m) (d : ℕ)
    (Q : Matrix (Fin m) (Fin n) (Fin q))
    (r : Fin ((m - 1) * (q + d) + q)) (j : Fin n) :
    chengExpandMatrixTrimmed hm d Q r j =
      chengExpandMatrix d Q ⟨r.1, lt_of_lt_of_le r.2 (trimmed_le_full hm)⟩ j := by
  rfl

/-- Every column of `chengExpandMatrixTrimmed hm d Q` is a `d`-runlength binary vector. -/
theorem isRunlengthVector_colVec_chengExpandMatrixTrimmed {m n q : ℕ} (hm : 1 ≤ m) (d : ℕ)
    (Q : Matrix (Fin m) (Fin n) (Fin q)) (j : Fin n) :
    IsRunlengthVector d (colVec (chengExpandMatrixTrimmed hm d Q) j) := by
  rw [isRunlengthVector_iff]
  intro i₁ i₂ hlt h1 h2
  exact isRunlengthVector_iff.mp (isRunlengthVector_colVec_chengExpandMatrix d Q j)
    ⟨i₁.1, lt_of_lt_of_le i₁.2 (trimmed_le_full hm)⟩
    ⟨i₂.1, lt_of_lt_of_le i₂.2 (trimmed_le_full hm)⟩ hlt h1 h2

/-- For `1 ≤ m` and `1 ≤ q`, every column of `chengExpandMatrixTrimmed hm d Q` has Hamming
weight `m`. -/
theorem hammingWeight_colVec_chengExpandMatrixTrimmed {m n q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q)
    (d : ℕ) (Q : Matrix (Fin m) (Fin n) (Fin q)) (j : Fin n) :
    hammingWeight (colVec (chengExpandMatrixTrimmed hm d Q) j) = m := by
  refine Eq.trans ?_ (hammingWeight_colVec_chengExpandMatrix hq d Q j)
  rw [hammingWeight_def, hammingWeight_def]
  refine Finset.card_bij
    (fun (r : Fin ((m - 1) * (q + d) + q)) _ ↦
      (⟨r.1, lt_of_lt_of_le r.2 (trimmed_le_full hm)⟩ : Fin (m * (q + d))))
    (fun r hr ↦ by simpa [mem_supportFinset, colVec_apply] using hr)
    (fun r₁ _ r₂ _ hEq ↦ Fin.ext (Fin.mk.inj hEq))
    (fun r hr ↦ ?_)
  have hr' : chengExpandMatrix d Q r j = true := by
    simpa [mem_supportFinset, colVec_apply] using hr
  refine ⟨⟨r.1, lt_trimmed_of_chengExpandMatrix_eq_true hr'⟩, ?_, Fin.ext rfl⟩
  simpa [mem_supportFinset, colVec_apply] using hr'

/-- If `Q : Matrix (Fin m) (Fin n) (Fin q)` satisfies the `q`-ary superimposed property and
`1 ≤ m`, `1 ≤ q`, then `chengExpandMatrixTrimmed hm d Q` is a `(k, n, d)`-superimposed code of
length `(m - 1) * (q + d) + q`. -/
theorem isRunlengthSuperimposedCode_chengExpandMatrixTrimmed {m n q k d : ℕ}
    (hm : 1 ≤ m) (hq : 1 ≤ q) (Q : Matrix (Fin m) (Fin n) (Fin q))
    (hQ : ∀ S : Finset (Fin n), S.card = k → ∀ i ∈ S,
      ∃ b : Fin m, ∀ j ∈ S, j ≠ i → Q b j ≠ Q b i) :
    IsRunlengthSuperimposedCode k d (chengExpandMatrixTrimmed hm d Q) := by
  rw [isRunlengthSuperimposedCode_iff]
  refine ⟨isRunlengthVector_colVec_chengExpandMatrixTrimmed hm d Q, fun S hS i hiS ↦ ?_⟩
  obtain ⟨r, hr_i, hr_other⟩ := isColIsolatedIn_iff.mp
    ((isRunlengthSuperimposedCode_iff.mp
      (isRunlengthSuperimposedCode_chengExpandMatrix hq Q hQ)).2 S hS i hiS)
  refine isColIsolatedIn_iff.mpr
    ⟨⟨r.1, lt_trimmed_of_chengExpandMatrix_eq_true hr_i⟩, hr_i, hr_other⟩

/-! ### Probabilistic existence via Cheng's `q`-ary union bound -/

private def goodQaryRowAt (q n : ℕ) (i : Fin n) (B : Finset (Fin n)) (s : Fin q) :
    Finset (Fin n → Fin q) :=
  Fintype.piFinset fun j : Fin n ↦
    if j = i then ({s} : Finset (Fin q))
    else if j ∈ B then Finset.univ.erase s
    else Finset.univ

private def goodQaryRowFinset (q n : ℕ) (i : Fin n) (B : Finset (Fin n)) :
    Finset (Fin n → Fin q) :=
  Finset.univ.filter fun v : Fin n → Fin q ↦ ∀ j ∈ B, v j ≠ v i

private def badQaryRowFinset (q n : ℕ) (i : Fin n) (B : Finset (Fin n)) :
    Finset (Fin n → Fin q) :=
  Finset.univ.filter fun v : Fin n → Fin q ↦ ¬ ∀ j ∈ B, v j ≠ v i

private lemma card_badQaryRowFinset_real {q n : ℕ} (hq : 1 ≤ q)
    {i : Fin n} {B : Finset (Fin n)} (hiB : i ∉ B) :
    ((badQaryRowFinset q n i B).card : ℝ) =
      (q : ℝ) ^ n * (1 - (1 - 1 / (q : ℝ)) ^ B.card) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hmem_at : ∀ (s : Fin q) (v : Fin n → Fin q),
      v ∈ goodQaryRowAt q n i B s ↔ v i = s ∧ ∀ j ∈ B, v j ≠ s := by
    intro s v
    rw [goodQaryRowAt, Fintype.mem_piFinset]
    constructor
    · intro h
      refine ⟨by simpa using h i, fun j hjB ↦ ?_⟩
      have hji : j ≠ i := fun hEq ↦ hiB (hEq ▸ hjB)
      have hj := h j
      simp only [hji, ↓reduceIte, hjB, Finset.mem_erase, Finset.mem_univ, and_true] at hj
      exact hj
    · rintro ⟨rfl, hB⟩ j
      by_cases hji : j = i
      · subst hji; simp
      · by_cases hjB : j ∈ B <;> simp [hji, hjB, hB]
  have hgood_eq :
      goodQaryRowFinset q n i B =
        (Finset.univ : Finset (Fin q)).biUnion (goodQaryRowAt q n i B) := by
    ext v
    simp only [goodQaryRowFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, hmem_at]
    exact ⟨fun h ↦ ⟨v i, rfl, h⟩, fun ⟨s, hs, h⟩ ↦ hs.symm ▸ h⟩
  have hdisj :
      (↑(Finset.univ : Finset (Fin q)) : Set (Fin q)).PairwiseDisjoint
        (goodQaryRowAt q n i B) := by
    intro s₁ _ s₂ _ hne
    change Disjoint (goodQaryRowAt q n i B s₁) (goodQaryRowAt q n i B s₂)
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    exact hne (((hmem_at s₁ v).mp hv₁).1.symm.trans ((hmem_at s₂ v).mp hv₂).1)
  have hcard_at : ∀ s : Fin q,
      ((goodQaryRowAt q n i B s).card : ℝ) =
        (q : ℝ) ^ (n - 1) * (1 - 1 / (q : ℝ)) ^ B.card := by
    intro s
    rw [goodQaryRowAt, Fintype.card_piFinset, Nat.cast_prod]
    have hfactor : ∀ j : Fin n,
        (((if j = i then ({s} : Finset (Fin q))
          else if j ∈ B then Finset.univ.erase s
          else Finset.univ).card : ℕ) : ℝ) =
        (if j = i then (1 : ℝ) else (q : ℝ)) *
          (if j ∈ B then 1 - 1 / (q : ℝ) else 1) := by
      intro j
      by_cases hji : j = i
      · subst hji; simp [hiB]
      · by_cases hjB : j ∈ B
        · simp only [hji, ↓reduceIte, hjB, Finset.card_erase_of_mem (Finset.mem_univ s),
            Finset.card_univ, Fintype.card_fin, Nat.cast_sub hq, Nat.cast_one]
          field_simp [hq_pos.ne']
        · simp [hji, hjB]
    simp_rw [hfactor]
    rw [Finset.prod_mul_distrib]
    have hprod1 :
        (∏ j : Fin n, if j = i then (1 : ℝ) else (q : ℝ)) = (q : ℝ) ^ (n - 1) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, one_mul]
      have hcongr :
          (∏ j ∈ Finset.univ.erase i, if j = i then (1 : ℝ) else (q : ℝ)) =
            ∏ _j ∈ Finset.univ.erase i, (q : ℝ) :=
        Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
      rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
    have hprod2 :
        (∏ j : Fin n, if j ∈ B then 1 - 1 / (q : ℝ) else 1) =
          (1 - 1 / (q : ℝ)) ^ B.card := by
      rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    rw [hprod1, hprod2]
  have hcard_good :
      ((goodQaryRowFinset q n i B).card : ℝ) =
        (q : ℝ) ^ n * (1 - 1 / (q : ℝ)) ^ B.card := by
    rw [hgood_eq, Finset.card_biUnion hdisj, Nat.cast_sum]
    simp_rw [hcard_at]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpow : (q : ℝ) * (q : ℝ) ^ (n - 1) = (q : ℝ) ^ n := by
      have hn : 1 ≤ n := lt_of_le_of_lt (Nat.zero_le i.1) i.2
      conv_rhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    rw [← mul_assoc, hpow]
  have hpart :
      (goodQaryRowFinset q n i B).card + (badQaryRowFinset q n i B).card = q ^ n := by
    have h1 :=
      Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n → Fin q)))
        (fun v : Fin n → Fin q ↦ ∀ j ∈ B, v j ≠ v i)
    exact h1.trans (by simp)
  have hpart_r :
      ((goodQaryRowFinset q n i B).card : ℝ) + ((badQaryRowFinset q n i B).card : ℝ) =
        (q : ℝ) ^ n := by exact_mod_cast hpart
  linarith

private lemma exists_good_qary_matrix_of_cheng_union_bound {m n q k : ℕ}
    (hq : 1 ≤ q)
    (hunion :
      (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) *
        (1 - (1 - 1 / (q : ℝ)) ^ (k - 1)) ^ m < 1) :
    ∃ Q : Matrix (Fin m) (Fin n) (Fin q),
      ∀ S : Finset (Fin n), S.card = k → ∀ i ∈ S,
        ∃ b : Fin m, ∀ j ∈ S, j ≠ i → Q b j ≠ Q b i := by
  let badMat : (Σ _ : Fin n, Finset (Fin n)) → Finset (Fin m → Fin n → Fin q) :=
    fun p ↦ Fintype.piFinset fun _ : Fin m ↦ badQaryRowFinset q n p.1 p.2
  let pairs : Finset (Σ _ : Fin n, Finset (Fin n)) :=
    Finset.univ.sigma fun i : Fin n ↦ (Finset.univ.erase i).powersetCard (k - 1)
  have hpairs_card : pairs.card = n * (n - 1).choose (k - 1) := by simp [pairs]
  let allBad : Finset (Fin m → Fin n → Fin q) := pairs.biUnion badMat
  have hbadMat_card : ∀ p ∈ pairs,
      ((badMat p).card : ℝ) =
        ((q : ℝ) ^ n) ^ m * (1 - (1 - 1 / (q : ℝ)) ^ (k - 1)) ^ m := by
    intro p hp
    have hp2 := (Finset.mem_sigma.mp hp).2
    rw [Finset.mem_powersetCard, Finset.subset_erase] at hp2
    dsimp [badMat]
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow,
      card_badQaryRowFinset_real (by omega) hp2.1.2, hp2.2, mul_pow]
  have hallBad_le :
      (allBad.card : ℝ) ≤
        (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) *
          (((q : ℝ) ^ n) ^ m * (1 - (1 - 1 / (q : ℝ)) ^ (k - 1)) ^ m) := by
    have h1 : (allBad.card : ℝ) ≤ ∑ p ∈ pairs, ((badMat p).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine h1.trans (le_of_eq ?_)
    rw [Finset.sum_congr rfl hbadMat_card, Finset.sum_const, hpairs_card, nsmul_eq_mul]
    push_cast; ring
  have hq_pos : (0 : ℝ) < ((q : ℝ) ^ n) ^ m := by positivity
  have hallBad_lt :
      allBad.card < (Finset.univ : Finset (Fin m → Fin n → Fin q)).card := by
    have huniv :
        ((Finset.univ : Finset (Fin m → Fin n → Fin q)).card : ℝ) = ((q : ℝ) ^ n) ^ m := by
      simp
    have hlt_r : (allBad.card : ℝ) < ((q : ℝ) ^ n) ^ m := by
      have hmul := mul_lt_mul_of_pos_right hunion hq_pos
      linarith
    exact Nat.cast_lt.mp (hlt_r.trans_eq huniv.symm)
  obtain ⟨Q, _, hQ_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hallBad_lt
  refine ⟨Q, fun S hS i hiS ↦ ?_⟩
  by_contra hno
  push Not at hno
  refine hQ_not_bad (Finset.mem_biUnion.mpr ⟨⟨i, S.erase i⟩, ?_, ?_⟩)
  · rw [Finset.mem_sigma]
    exact ⟨Finset.mem_univ i, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_erase.mpr ⟨Finset.subset_univ _, Finset.notMem_erase i S⟩,
        by rw [Finset.card_erase_of_mem hiS, hS]⟩⟩
  · dsimp [badMat]
    rw [Fintype.mem_piFinset]
    intro b
    rw [badQaryRowFinset, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun hall ↦ ?_⟩
    obtain ⟨j, hjS, hjne, hEq⟩ := hno b
    exact hall j (Finset.mem_erase.mpr ⟨hjne, hjS⟩) hEq

/-- Union-bound existence of `(k, n, d)`-superimposed codes via Cheng's `q`-ary block expansion:
if `1 ≤ q` and
`(n : ℝ) * ((n - 1).choose (k - 1) : ℝ) * (1 - (1 - 1 / (q : ℝ)) ^ (k - 1)) ^ m < 1`,
then there exists a `(k, n, d)`-superimposed code of length `m * (q + d)`. -/
theorem exists_isRunlengthSuperimposedCode_of_cheng_union_bound {m n q k d : ℕ}
    (hq : 1 ≤ q)
    (hunion :
      (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) *
        (1 - (1 - 1 / (q : ℝ)) ^ (k - 1)) ^ m < 1) :
    ∃ M : Matrix (Fin (m * (q + d))) (Fin n) Bool, IsRunlengthSuperimposedCode k d M := by
  obtain ⟨Q, hQ⟩ := exists_good_qary_matrix_of_cheng_union_bound hq hunion
  exact ⟨chengExpandMatrix d Q, isRunlengthSuperimposedCode_chengExpandMatrix hq Q hQ⟩

/-- Trimmed union-bound existence of `(k, n, d)`-superimposed codes via Cheng's `q`-ary block
expansion: if `1 ≤ m`, `1 ≤ q`, and
`(n : ℝ) * ((n - 1).choose (k - 1) : ℝ) * (1 - (1 - 1 / (q : ℝ)) ^ (k - 1)) ^ m < 1`,
then there exists a `(k, n, d)`-superimposed code of length `(m - 1) * (q + d) + q`. -/
theorem exists_isRunlengthSuperimposedCode_of_cheng_union_bound_trimmed {m n q k d : ℕ}
    (hm : 1 ≤ m) (hq : 1 ≤ q)
    (hunion :
      (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) *
        (1 - (1 - 1 / (q : ℝ)) ^ (k - 1)) ^ m < 1) :
    ∃ M : Matrix (Fin ((m - 1) * (q + d) + q)) (Fin n) Bool,
      IsRunlengthSuperimposedCode k d M := by
  obtain ⟨Q, hQ⟩ := exists_good_qary_matrix_of_cheng_union_bound hq hunion
  exact ⟨chengExpandMatrixTrimmed hm d Q,
    isRunlengthSuperimposedCode_chengExpandMatrixTrimmed hm hq Q hQ⟩

/-- Positivity of `chengRate k q d` for `2 ≤ k` and `2 ≤ q`. -/
theorem chengRate_pos {k q d : ℕ} (hk : 2 ≤ k) (hq : 2 ≤ q) :
    0 < chengRate k q d := by
  have hq_r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqd_pos : (0 : ℝ) < (q : ℝ) + (d : ℝ) := by positivity
  have h1q_pos : 0 < 1 - 1 / (q : ℝ) := by
    linarith [one_div_le_one_div_of_le zero_lt_two hq_r]
  have h1q_lt : 1 - 1 / (q : ℝ) < 1 := sub_lt_self 1 (by positivity)
  have hpgood_pos : 0 < (1 - 1 / (q : ℝ)) ^ (k - 1) := pow_pos h1q_pos (k - 1)
  have hpgood_lt : (1 - 1 / (q : ℝ)) ^ (k - 1) < 1 := pow_lt_one₀ h1q_pos.le h1q_lt (by omega)
  have hlog_neg : Real.logb 2 (1 - (1 - 1 / (q : ℝ)) ^ (k - 1)) < 0 :=
    Real.logb_neg one_lt_two (sub_pos.mpr hpgood_lt) (sub_lt_self 1 hpgood_pos)
  rw [chengRate_def]
  exact div_pos (neg_pos.mpr hlog_neg) hqd_pos

private lemma cheng_union_bound_of_rate_lt {m n q k d : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ n) (hq : 2 ≤ q)
    (hm :
      ((k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) +
        Real.logb 2 ((k : ℝ) * Real.exp (k : ℝ))) /
          chengRate k q d < (m : ℝ) * ((q : ℝ) + (d : ℝ))) :
    (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) *
      (1 - (1 - 1 / (q : ℝ)) ^ (k - 1)) ^ m < 1 := by
  have hq_r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkn_r : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hqd_pos : (0 : ℝ) < (q : ℝ) + (d : ℝ) := by positivity
  let p_good : ℝ := (1 - 1 / (q : ℝ)) ^ (k - 1)
  have h1q_pos : 0 < 1 - 1 / (q : ℝ) := by
    linarith [one_div_le_one_div_of_le zero_lt_two hq_r]
  have hpbad_pos : 0 < 1 - p_good :=
    sub_pos.mpr (pow_lt_one₀ h1q_pos.le (sub_lt_self 1 (by positivity)) (by omega))
  have hlog_ineq :
      (k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) +
        Real.logb 2 ((k : ℝ) * Real.exp (k : ℝ)) <
          (m : ℝ) * (-Real.logb 2 (1 - p_good)) := by
    have h1 := (div_lt_iff₀ (chengRate_pos hk hq)).mp hm
    rw [chengRate_def] at h1
    have h2 :
        (m : ℝ) * ((q : ℝ) + (d : ℝ)) *
          (-Real.logb 2 (1 - p_good) / ((q : ℝ) + (d : ℝ))) =
        (m : ℝ) * (-Real.logb 2 (1 - p_good)) := by field_simp [hqd_pos.ne']
    linarith
  have hlog_lhs :
      (k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) +
        Real.logb 2 ((k : ℝ) * Real.exp (k : ℝ)) =
          Real.logb 2 ((k : ℝ) * ((Real.exp 1 * (n : ℝ)) / (k : ℝ)) ^ k) := by
    have hpow_eq :
        (k : ℝ) * ((Real.exp 1 * (n : ℝ)) / (k : ℝ)) ^ k =
          ((n : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) * Real.exp (k : ℝ)) := by
      rw [mul_div_assoc, mul_pow, ← Real.exp_nat_mul, mul_one]; ring
    rw [hpow_eq, Real.logb_mul (pow_pos (div_pos hn_pos hk_pos) k).ne' (by positivity),
      Real.logb_pow]
  have hlog_rhs :
      (m : ℝ) * (-Real.logb 2 (1 - p_good)) = Real.logb 2 (((1 - p_good) ^ m)⁻¹) := by
    rw [Real.logb_inv, Real.logb_pow]; ring
  rw [hlog_lhs, hlog_rhs] at hlog_ineq
  have hlt_inv :
      (k : ℝ) * ((Real.exp 1 * (n : ℝ)) / (k : ℝ)) ^ k < ((1 - p_good) ^ m)⁻¹ := by
    have h2log := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlog_ineq
    rwa [Real.rpow_logb zero_lt_two (by norm_num) (by positivity),
      Real.rpow_logb zero_lt_two (by norm_num) (inv_pos.mpr (pow_pos hpbad_pos m))] at h2log
  have h1 := mul_lt_mul_of_pos_right
    (lt_of_le_of_lt (mul_choose_sub_one_le_mul_exp_div_pow n k (by omega)) hlt_inv)
    (pow_pos hpbad_pos m)
  rwa [inv_mul_cancel₀ (pow_pos hpbad_pos m).ne'] at h1

/-- For `2 ≤ k ≤ n`, `2 ≤ q`, and any block count `m` satisfying
`((k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) + Real.logb 2 ((k : ℝ) * Real.exp (k : ℝ))) /
  chengRate k q d < (m : ℝ) * ((q : ℝ) + (d : ℝ))`,
there exists a `(k, n, d)`-superimposed code of length `t = m * (q + d)`. -/
theorem exists_isRunlengthSuperimposedCode_cheng {m n q k d : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ n) (hq : 2 ≤ q)
    (hm :
      ((k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) +
        Real.logb 2 ((k : ℝ) * Real.exp (k : ℝ))) /
          chengRate k q d < (m : ℝ) * ((q : ℝ) + (d : ℝ))) :
    ∃ M : Matrix (Fin (m * (q + d))) (Fin n) Bool, IsRunlengthSuperimposedCode k d M :=
  exists_isRunlengthSuperimposedCode_of_cheng_union_bound (by omega)
    (cheng_union_bound_of_rate_lt hk hkn hq hm)

/-- Trimmed-block version of `exists_isRunlengthSuperimposedCode_cheng`: for `1 ≤ m`,
`2 ≤ k ≤ n`, `2 ≤ q`, and
`((k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) + Real.logb 2 ((k : ℝ) * Real.exp (k : ℝ))) /
  chengRate k q d < (m : ℝ) * ((q : ℝ) + (d : ℝ))`,
there exists a `(k, n, d)`-superimposed code of length `t = (m - 1) * (q + d) + q`. -/
theorem exists_isRunlengthSuperimposedCode_cheng_trimmed {m n q k d : ℕ}
    (hm1 : 1 ≤ m) (hk : 2 ≤ k) (hkn : k ≤ n) (hq : 2 ≤ q)
    (hm :
      ((k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) +
        Real.logb 2 ((k : ℝ) * Real.exp (k : ℝ))) /
          chengRate k q d < (m : ℝ) * ((q : ℝ) + (d : ℝ))) :
    ∃ M : Matrix (Fin ((m - 1) * (q + d) + q)) (Fin n) Bool,
      IsRunlengthSuperimposedCode k d M :=
  exists_isRunlengthSuperimposedCode_of_cheng_union_bound_trimmed hm1 (by omega)
    (cheng_union_bound_of_rate_lt hk hkn hq hm)

/-! ### Attainment of `chengMaxRate` and optimal-rate code existence -/

/-- For `2 ≤ k` and `2 ≤ q`, `chengRate k q d ≤ Real.logb 2 q / (q + d)`. -/
theorem chengRate_le_logb_div {k q d : ℕ} (hk : 2 ≤ k) (hq : 2 ≤ q) :
    chengRate k q d ≤ Real.logb 2 (q : ℝ) / ((q : ℝ) + (d : ℝ)) := by
  have hq_r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hqd_pos : (0 : ℝ) < (q : ℝ) + (d : ℝ) := by positivity
  have h1q_pos : 0 < 1 - 1 / (q : ℝ) := by linarith [one_div_le_one_div_of_le zero_lt_two hq_r]
  have hpow_le : (1 - 1 / (q : ℝ)) ^ (k - 1) ≤ 1 - 1 / (q : ℝ) :=
    (pow_le_pow_of_le_one h1q_pos.le (by linarith [one_div_pos.mpr hq_pos]) (by omega)).trans_eq
      (pow_one _)
  have hlog_ge := Real.logb_le_logb_of_le one_lt_two (one_div_pos.mpr hq_pos)
    (show 1 / (q : ℝ) ≤ 1 - (1 - 1 / (q : ℝ)) ^ (k - 1) by linarith)
  have hlog_inv : Real.logb 2 (1 / (q : ℝ)) = -Real.logb 2 (q : ℝ) := by
    rw [one_div, Real.logb_inv]
  rw [chengRate_def]
  exact div_le_div_of_nonneg_right (by linarith) hqd_pos.le

private lemma bddAbove_chengRate {k d : ℕ} (hk : 2 ≤ k) :
    BddAbove (Set.range fun q : {q : ℕ // 2 ≤ q} ↦ chengRate k q.1 d) := by
  refine ⟨1 / Real.log 2, ?_⟩
  rintro _ ⟨⟨q, hq⟩, rfl⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogq_le : Real.log (q : ℝ) ≤ (q : ℝ) := by linarith [Real.log_le_sub_one_of_pos hq_pos]
  refine (chengRate_le_logb_div (d := d) hk hq).trans ?_
  rw [Real.logb, div_div, div_le_div_iff₀ (mul_pos hlog2_pos (by positivity)) hlog2_pos]
  nlinarith [Nat.cast_nonneg (α := ℝ) d]

/-- Every rate `chengRate k q d` with `2 ≤ q` is bounded above by `chengMaxRate k d`. -/
theorem chengRate_le_chengMaxRate {k q d : ℕ} (hk : 2 ≤ k) (hq : 2 ≤ q) :
    chengRate k q d ≤ chengMaxRate k d := by
  rw [chengMaxRate_def]
  exact le_ciSup (bddAbove_chengRate hk) ⟨q, hq⟩

/-- Attainment of the maximum Cheng rate: for every `2 ≤ k` and `d`, there exists `q ≥ 2` such that
`chengRate k q d = chengMaxRate k d`. -/
theorem exists_chengRate_eq_chengMaxRate {k d : ℕ} (hk : 2 ≤ k) :
    ∃ q : ℕ, 2 ≤ q ∧ chengRate k q d = chengMaxRate k d := by
  set c : ℝ := chengRate k 2 d
  have hc_pos : 0 < c := chengRate_pos hk le_rfl
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set Q₀ : ℕ := max 2 (Nat.ceil ((2 / (Real.log 2 * c)) ^ 2))
  have h2_le_Q₀ : 2 ≤ Q₀ := le_max_left _ _
  obtain ⟨q_star, hq_star_mem, hq_star_max⟩ :=
    Finset.exists_max_image (Finset.Icc 2 Q₀) (fun q ↦ chengRate k q d)
      ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, h2_le_Q₀⟩⟩
  have hq_star_ge2 : 2 ≤ q_star := (Finset.mem_Icc.mp hq_star_mem).1
  have hc_le_star : c ≤ chengRate k q_star d :=
    hq_star_max 2 (Finset.mem_Icc.mpr ⟨le_rfl, h2_le_Q₀⟩)
  have htail : ∀ q : ℕ, Q₀ ≤ q → chengRate k q d ≤ c := by
    intro q hq_ge
    have hq_ge2 : 2 ≤ q := h2_le_Q₀.trans hq_ge
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hsqrt_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hq_pos
    have hlogq : Real.log (q : ℝ) ≤ 2 * Real.sqrt (q : ℝ) := by
      have hsq : Real.log (q : ℝ) = 2 * Real.log (Real.sqrt (q : ℝ)) := by
        conv_lhs => rw [← Real.sq_sqrt hq_pos.le]
        rw [Real.log_pow]
        norm_num
      linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
    have hq_r_ge : (2 / (Real.log 2 * c)) ^ 2 ≤ (q : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 2 _).trans hq_ge)
    have hsqrt_ge : 2 / (Real.log 2 * c) ≤ Real.sqrt (q : ℝ) :=
      (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hq_r_ge)
    refine (chengRate_le_logb_div (d := d) hk hq_ge2).trans ?_
    rw [Real.logb, div_div, div_le_iff₀ (mul_pos hlog2_pos (by positivity))]
    have hmul_c : 2 ≤ Real.log 2 * c * Real.sqrt (q : ℝ) := by
      linarith [(div_le_iff₀ (mul_pos hlog2_pos hc_pos)).mp hsqrt_ge]
    have hmul_sqrt : 2 * Real.sqrt (q : ℝ) ≤ c * (Real.log 2 * (q : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hmul_c hsqrt_pos.le
      nlinarith [Real.mul_self_sqrt hq_pos.le]
    nlinarith [mul_pos hc_pos hlog2_pos, Nat.cast_nonneg (α := ℝ) d]
  refine ⟨q_star, hq_star_ge2, le_antisymm (chengRate_le_chengMaxRate hk hq_star_ge2) ?_⟩
  rw [chengMaxRate_def]
  refine ciSup_le fun ⟨q, hq⟩ ↦ ?_
  by_cases hle : q ≤ Q₀
  · exact hq_star_max q (Finset.mem_Icc.mpr ⟨hq, hle⟩)
  · exact (htail q (by omega)).trans hc_le_star

private lemma chengNumerator_nonneg {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    0 ≤ (k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) +
      Real.logb 2 ((k : ℝ) * Real.exp (k : ℝ)) := by
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkn_r : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
  have hlog1 : 0 ≤ Real.logb 2 ((n : ℝ) / (k : ℝ)) :=
    Real.logb_nonneg one_lt_two ((one_le_div (by linarith)).mpr hkn_r)
  have hlog2 : 0 ≤ Real.logb 2 ((k : ℝ) * Real.exp (k : ℝ)) :=
    Real.logb_nonneg one_lt_two (by nlinarith [Real.one_le_exp (Nat.cast_nonneg (α := ℝ) k)])
  exact add_nonneg (mul_nonneg (by linarith) hlog1) hlog2

/-- Existence of a `(k, n, d)`-superimposed code parameterized directly by the optimal rate
`chengMaxRate k d`: for `2 ≤ k ≤ n`, there exist a length `t` and a maximizing alphabet size
`q ≥ 2` attaining `chengMaxRate k d` such that
`(t : ℝ) ≤ (k * log_2(n / k) + log_2(k * e ^ k)) / chengMaxRate k d + (q + d)`
and a `(k, n, d)`-superimposed code of length `t` exists. -/
theorem exists_isRunlengthSuperimposedCode_chengMaxRate {k n d : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ n) :
    ∃ t : ℕ, ∃ q : ℕ, 2 ≤ q ∧ chengRate k q d = chengMaxRate k d ∧
      (t : ℝ) ≤
        ((k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) +
          Real.logb 2 ((k : ℝ) * Real.exp (k : ℝ))) /
            chengMaxRate k d + ((q : ℝ) + (d : ℝ)) ∧
      ∃ M : Matrix (Fin t) (Fin n) Bool, IsRunlengthSuperimposedCode k d M := by
  obtain ⟨q, hq, hq_max⟩ := exists_chengRate_eq_chengMaxRate (d := d) hk
  have hrate_pos : 0 < chengRate k q d := chengRate_pos hk hq
  have hqd_pos : (0 : ℝ) < (q : ℝ) + (d : ℝ) := by positivity
  set L : ℝ :=
    (k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) + Real.logb 2 ((k : ℝ) * Real.exp (k : ℝ))
  have hL_nonneg : 0 ≤ L := chengNumerator_nonneg hk hkn
  set x : ℝ := (L / chengRate k q d) / ((q : ℝ) + (d : ℝ))
  have hx_nonneg : 0 ≤ x := by positivity
  set m : ℕ := Nat.floor x + 1
  have hm_gt : L / chengRate k q d < (m : ℝ) * ((q : ℝ) + (d : ℝ)) := by
    have hlt : x < (m : ℝ) := by
      simpa [m, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one x
    have hmul := mul_lt_mul_of_pos_right hlt hqd_pos
    rwa [div_mul_cancel₀ _ hqd_pos.ne'] at hmul
  have hm_le : ((m * (q + d) : ℕ) : ℝ) ≤ L / chengMaxRate k d + ((q : ℝ) + (d : ℝ)) := by
    have hle : (m : ℝ) ≤ x + 1 := by
      simp only [m, Nat.cast_add, Nat.cast_one]; linarith [Nat.floor_le hx_nonneg]
    have hmul := mul_le_mul_of_nonneg_right hle hqd_pos.le
    rw [add_mul, one_mul, div_mul_cancel₀ _ hqd_pos.ne', hq_max] at hmul
    simpa [Nat.cast_mul, Nat.cast_add] using hmul
  exact ⟨m * (q + d), q, hq, hq_max, hm_le,
    exists_isRunlengthSuperimposedCode_cheng hk hkn hq hm_gt⟩

/-- Trimmed-block version of `exists_isRunlengthSuperimposedCode_chengMaxRate`: dropping the
trailing `d` all-`false` rows of the final block eliminates `+ d` from the remainder, giving
`(t : ℝ) ≤ (k * log_2(n / k) + log_2(k * e ^ k)) / chengMaxRate k d + q`. -/
theorem exists_isRunlengthSuperimposedCode_chengMaxRate_trimmed {k n d : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ n) :
    ∃ t : ℕ, ∃ q : ℕ, 2 ≤ q ∧ chengRate k q d = chengMaxRate k d ∧
      (t : ℝ) ≤
        ((k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) +
          Real.logb 2 ((k : ℝ) * Real.exp (k : ℝ))) /
            chengMaxRate k d + (q : ℝ) ∧
      ∃ M : Matrix (Fin t) (Fin n) Bool, IsRunlengthSuperimposedCode k d M := by
  obtain ⟨q, hq, hq_max⟩ := exists_chengRate_eq_chengMaxRate (d := d) hk
  have hrate_pos : 0 < chengRate k q d := chengRate_pos hk hq
  have hqd_pos : (0 : ℝ) < (q : ℝ) + (d : ℝ) := by positivity
  set L : ℝ :=
    (k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) + Real.logb 2 ((k : ℝ) * Real.exp (k : ℝ))
  have hL_nonneg : 0 ≤ L := chengNumerator_nonneg hk hkn
  set x : ℝ := (L / chengRate k q d) / ((q : ℝ) + (d : ℝ))
  have hx_nonneg : 0 ≤ x := by positivity
  set m : ℕ := Nat.floor x + 1
  have hm1 : 1 ≤ m := by omega
  have hm_gt : L / chengRate k q d < (m : ℝ) * ((q : ℝ) + (d : ℝ)) := by
    have hlt : x < (m : ℝ) := by
      simpa [m, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one x
    have hmul := mul_lt_mul_of_pos_right hlt hqd_pos
    rwa [div_mul_cancel₀ _ hqd_pos.ne'] at hmul
  have hm_le : (((m - 1) * (q + d) + q : ℕ) : ℝ) ≤ L / chengMaxRate k d + (q : ℝ) := by
    have hsub_le : ((m - 1 : ℕ) : ℝ) ≤ x := by
      simp only [m, Nat.add_sub_cancel]; exact Nat.floor_le hx_nonneg
    have hmul := mul_le_mul_of_nonneg_right hsub_le hqd_pos.le
    rw [div_mul_cancel₀ _ hqd_pos.ne', hq_max] at hmul
    push_cast
    linarith
  exact ⟨(m - 1) * (q + d) + q, q, hq, hq_max, hm_le,
    exists_isRunlengthSuperimposedCode_cheng_trimmed hm1 hk hkn hq hm_gt⟩

/-! ### Explicit rate lower bound, explicit length bound, and linearity of the maximizer -/

/-- Lower bound on `chengRate` at the ceiling choice `q₀ = ⌈(k - 1) / ln 2⌉ + 1`:
for every `2 ≤ k` and `d`, `2 ≤ q₀` and `1 / (q₀ + d) ≤ chengRate k q₀ d`. -/
theorem inv_chengRate_ceil_le {k d : ℕ} (hk : 2 ≤ k) :
    let q₀ : ℕ := Nat.ceil (((k : ℝ) - 1) / Real.log 2) + 1
    2 ≤ q₀ ∧ 1 / ((q₀ : ℝ) + (d : ℝ)) ≤ chengRate k q₀ d := by
  intro q₀
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hceil_pos : 1 ≤ Nat.ceil (((k : ℝ) - 1) / Real.log 2) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos (by linarith) hlog2_pos)).ne'
  have hq₀_ge2 : 2 ≤ q₀ := by omega
  refine ⟨hq₀_ge2, ?_⟩
  have hq₀_r : (2 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀_ge2
  have hq₀_sub_pos : 0 < (q₀ : ℝ) - 1 := by linarith
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := by linarith
  have hqd_pos : (0 : ℝ) < (q₀ : ℝ) + (d : ℝ) := by positivity
  have h1q_eq : 1 - 1 / (q₀ : ℝ) = ((q₀ : ℝ) - 1) / (q₀ : ℝ) := by field_simp [hq₀_pos.ne']
  have h1q_pos : 0 < 1 - 1 / (q₀ : ℝ) := by rw [h1q_eq]; exact div_pos hq₀_sub_pos hq₀_pos
  have hlog_ge : -(1 / ((q₀ : ℝ) - 1)) ≤ Real.log (1 - 1 / (q₀ : ℝ)) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hq₀_pos hq₀_sub_pos)
    have h2 : (q₀ : ℝ) / ((q₀ : ℝ) - 1) - 1 = 1 / ((q₀ : ℝ) - 1) := by
      field_simp [hq₀_sub_pos.ne']; ring
    have hneg : Real.log (1 - 1 / (q₀ : ℝ)) = -Real.log ((q₀ : ℝ) / ((q₀ : ℝ) - 1)) := by
      rw [h1q_eq, Real.log_div hq₀_sub_pos.ne' hq₀_pos.ne',
        Real.log_div hq₀_pos.ne' hq₀_sub_pos.ne']; ring
    linarith
  have hk_sub_div : ((k : ℝ) - 1) / ((q₀ : ℝ) - 1) ≤ Real.log 2 := by
    have hq₀_sub_ge : ((k : ℝ) - 1) / Real.log 2 ≤ (q₀ : ℝ) - 1 := by
      have : (q₀ : ℝ) - 1 = (Nat.ceil (((k : ℝ) - 1) / Real.log 2) : ℝ) := by simp [q₀]
      linarith [Nat.le_ceil (((k : ℝ) - 1) / Real.log 2)]
    rw [div_le_iff₀ hq₀_sub_pos]
    linarith [(div_le_iff₀ hlog2_pos).mp hq₀_sub_ge]
  have hpow_ge : (1 / 2 : ℝ) ≤ (1 - 1 / (q₀ : ℝ)) ^ (k - 1) := by
    have hmul_log : -Real.log 2 ≤ ((k - 1 : ℕ) : ℝ) * Real.log (1 - 1 / (q₀ : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hlog_ge (show (0 : ℝ) ≤ (k : ℝ) - 1 by linarith)
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      have h2 : ((k : ℝ) - 1) * -(1 / ((q₀ : ℝ) - 1)) = -(((k : ℝ) - 1) / ((q₀ : ℝ) - 1)) := by
        ring
      linarith
    have hexp := Real.exp_le_exp.mpr hmul_log
    rw [Real.exp_neg, Real.exp_log zero_lt_two, Real.exp_nat_mul, Real.exp_log h1q_pos] at hexp
    simpa [one_div] using hexp
  have hsub_pos : 0 < 1 - (1 - 1 / (q₀ : ℝ)) ^ (k - 1) :=
    sub_pos.mpr (pow_lt_one₀ h1q_pos.le (sub_lt_self 1 (by positivity)) (by omega))
  have hlogb_le : Real.logb 2 (1 - (1 - 1 / (q₀ : ℝ)) ^ (k - 1)) ≤ -1 := by
    have h1 := Real.logb_le_logb_of_le one_lt_two hsub_pos (by linarith : _ ≤ (1 / 2 : ℝ))
    have h2 : Real.logb 2 (1 / 2 : ℝ) = -1 := by
      rw [one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
    linarith
  rw [chengRate_def]
  exact div_le_div_of_nonneg_right (by linarith) hqd_pos.le

/-- Rate-ratio length bound for `(k, n, d)`-superimposed codes at `q₀ = ⌈(k - 1) / ln 2⌉ + 1`
using the optimal block count `m = ⌊L / D⌋ + 1`:
`(t : ℝ) ≤ (k * log_2(n / k) + log_2(k * e ^ k)) / chengRate k q₀ d + (q₀ + d)`. -/
theorem exists_isRunlengthSuperimposedCode_chengCeilRate {k n d : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ n) :
    let q₀ : ℕ := Nat.ceil (((k : ℝ) - 1) / Real.log 2) + 1
    ∃ t : ℕ,
      (t : ℝ) ≤
        ((k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) +
          Real.logb 2 ((k : ℝ) * Real.exp (k : ℝ))) /
            chengRate k q₀ d + ((q₀ : ℝ) + (d : ℝ)) ∧
      ∃ M : Matrix (Fin t) (Fin n) Bool, IsRunlengthSuperimposedCode k d M := by
  intro q₀
  obtain ⟨hq₀_ge2, hrate_ge⟩ := inv_chengRate_ceil_le (d := d) hk
  have hqd_pos : (0 : ℝ) < (q₀ : ℝ) + (d : ℝ) := by positivity
  set L : ℝ :=
    (k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) + Real.logb 2 ((k : ℝ) * Real.exp (k : ℝ))
  have hL_nonneg : 0 ≤ L := chengNumerator_nonneg hk hkn
  set D : ℝ := -Real.logb 2 (1 - (1 - 1 / (q₀ : ℝ)) ^ (k - 1))
  have hD_ge1 : 1 ≤ D := by
    have h1 := mul_le_mul_of_nonneg_right hrate_ge hqd_pos.le
    rw [chengRate_def, one_div_mul_cancel hqd_pos.ne', div_mul_cancel₀ _ hqd_pos.ne'] at h1
    exact h1
  have hD_pos : 0 < D := by linarith
  have hLD_nonneg : 0 ≤ L / D := div_nonneg hL_nonneg hD_pos.le
  set m : ℕ := Nat.floor (L / D) + 1
  have hdiv_eq : L / chengRate k q₀ d = (L / D) * ((q₀ : ℝ) + (d : ℝ)) := by
    rw [chengRate_def]; dsimp only [D]; field_simp [hD_pos.ne', hqd_pos.ne']
  have hm_gt : L / chengRate k q₀ d < (m : ℝ) * ((q₀ : ℝ) + (d : ℝ)) := by
    have hlt : L / D < (m : ℝ) := by
      simpa [m, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (L / D)
    rw [hdiv_eq]
    exact mul_lt_mul_of_pos_right hlt hqd_pos
  have ht_le : ((m * (q₀ + d) : ℕ) : ℝ) ≤ L / chengRate k q₀ d + ((q₀ : ℝ) + (d : ℝ)) := by
    have hsub_le : ((m - 1 : ℕ) : ℝ) ≤ L / D := by
      simp only [m, Nat.add_sub_cancel]; exact Nat.floor_le hLD_nonneg
    have hm_eq : ((m * (q₀ + d) : ℕ) : ℝ) =
        ((m - 1 : ℕ) : ℝ) * ((q₀ : ℝ) + (d : ℝ)) + ((q₀ : ℝ) + (d : ℝ)) := by
      have hm1 : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm1]
      push_cast
      ring
    rw [hm_eq, hdiv_eq]
    nlinarith [mul_le_mul_of_nonneg_right hsub_le hqd_pos.le]
  exact ⟨m * (q₀ + d), ht_le, exists_isRunlengthSuperimposedCode_cheng hk hkn hq₀_ge2 hm_gt⟩

/-- Explicit length bound for `(k, n, d)`-superimposed codes obtained by evaluating Cheng's
construction at `q₀ = ⌈(k - 1) / ln 2⌉ + 1` with `m = ⌊L / D⌋ + 1`. -/
theorem exists_isRunlengthSuperimposedCode_chengExplicit {k n d : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ n) :
    ∃ t : ℕ,
      (t : ℝ) ≤ chengExplicitBound k n d +
        2 * ((k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) +
          Real.logb 2 ((k : ℝ) * Real.exp (k : ℝ))) +
        ((k : ℝ) - 1) / Real.log 2 + (d : ℝ) + 2 ∧
      ∃ M : Matrix (Fin t) (Fin n) Bool, IsRunlengthSuperimposedCode k d M := by
  set q₀ : ℕ := Nat.ceil (((k : ℝ) - 1) / Real.log 2) + 1
  obtain ⟨hq₀_ge2, hrate_ge⟩ := inv_chengRate_ceil_le (d := d) hk
  obtain ⟨t, ht_rate, M, hM⟩ := exists_isRunlengthSuperimposedCode_chengCeilRate (d := d) hk hkn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hqd_pos : (0 : ℝ) < (q₀ : ℝ) + (d : ℝ) := by positivity
  set L : ℝ :=
    (k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) + Real.logb 2 ((k : ℝ) * Real.exp (k : ℝ))
  have hL_nonneg : 0 ≤ L := chengNumerator_nonneg hk hkn
  have hL_div_le : L / chengRate k q₀ d ≤ L * ((q₀ : ℝ) + (d : ℝ)) := by
    rw [div_le_iff₀ (chengRate_pos hk hq₀_ge2)]
    have h1 := mul_le_mul_of_nonneg_left hrate_ge (mul_nonneg hL_nonneg hqd_pos.le)
    have h2 : L * ((q₀ : ℝ) + (d : ℝ)) * (1 / ((q₀ : ℝ) + (d : ℝ))) = L := by
      field_simp [hqd_pos.ne']
    linarith
  have hq₀_le : (q₀ : ℝ) ≤ ((k : ℝ) - 1) / Real.log 2 + 2 := by
    simp only [q₀, Nat.cast_add, Nat.cast_one]
    have hceil := Nat.ceil_lt_add_one
      (div_nonneg (show (0 : ℝ) ≤ (k : ℝ) - 1 by linarith) hlog2_pos.le)
    linarith
  have hid :
      (L + 1) * (((k : ℝ) - 1) / Real.log 2 + 2 + (d : ℝ)) =
        chengExplicitBound k n d + 2 * L + ((k : ℝ) - 1) / Real.log 2 + (d : ℝ) + 2 := by
    rw [chengExplicitBound_def]; dsimp only [L]; ring
  have hmul_le :
      L * ((q₀ : ℝ) + (d : ℝ)) + ((q₀ : ℝ) + (d : ℝ)) ≤
        (L + 1) * (((k : ℝ) - 1) / Real.log 2 + 2 + (d : ℝ)) := by
    nlinarith [mul_le_mul_of_nonneg_left (show (q₀ : ℝ) + (d : ℝ) ≤
      ((k : ℝ) - 1) / Real.log 2 + 2 + (d : ℝ) by linarith) hL_nonneg]
  exact ⟨t, ht_rate.trans (by linarith), M, hM⟩

/-- Trimmed-block explicit length bound for `(k, n, d)`-superimposed codes at
`q₀ = ⌈(k - 1) / ln 2⌉ + 1` with `m = ⌊L / D⌋ + 1`: dropping the last `d` all-`false` rows of
the final block eliminates `+ d` from the remainder. -/
theorem exists_isRunlengthSuperimposedCode_chengExplicit_trimmed {k n d : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ n) :
    ∃ t : ℕ,
      (t : ℝ) ≤ chengExplicitBound k n d +
        2 * ((k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) +
          Real.logb 2 ((k : ℝ) * Real.exp (k : ℝ))) +
        ((k : ℝ) - 1) / Real.log 2 + 2 ∧
      ∃ M : Matrix (Fin t) (Fin n) Bool, IsRunlengthSuperimposedCode k d M := by
  set q₀ : ℕ := Nat.ceil (((k : ℝ) - 1) / Real.log 2) + 1
  obtain ⟨hq₀_ge2, hrate_ge⟩ := inv_chengRate_ceil_le (d := d) hk
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hqd_pos : (0 : ℝ) < (q₀ : ℝ) + (d : ℝ) := by positivity
  set L : ℝ :=
    (k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) + Real.logb 2 ((k : ℝ) * Real.exp (k : ℝ))
  have hL_nonneg : 0 ≤ L := chengNumerator_nonneg hk hkn
  set D : ℝ := -Real.logb 2 (1 - (1 - 1 / (q₀ : ℝ)) ^ (k - 1))
  have hD_ge1 : 1 ≤ D := by
    have h1 := mul_le_mul_of_nonneg_right hrate_ge hqd_pos.le
    rw [chengRate_def, one_div_mul_cancel hqd_pos.ne', div_mul_cancel₀ _ hqd_pos.ne'] at h1
    exact h1
  have hD_pos : 0 < D := by linarith
  have hLD_nonneg : 0 ≤ L / D := div_nonneg hL_nonneg hD_pos.le
  set m : ℕ := Nat.floor (L / D) + 1
  have hm1 : 1 ≤ m := by omega
  have hdiv_eq : L / chengRate k q₀ d = (L / D) * ((q₀ : ℝ) + (d : ℝ)) := by
    rw [chengRate_def]; dsimp only [D]; field_simp [hD_pos.ne', hqd_pos.ne']
  have hm_gt : L / chengRate k q₀ d < (m : ℝ) * ((q₀ : ℝ) + (d : ℝ)) := by
    have hlt : L / D < (m : ℝ) := by
      simpa [m, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (L / D)
    rw [hdiv_eq]
    exact mul_lt_mul_of_pos_right hlt hqd_pos
  have hL_div_le : L / chengRate k q₀ d ≤ L * ((q₀ : ℝ) + (d : ℝ)) := by
    rw [div_le_iff₀ (chengRate_pos hk hq₀_ge2)]
    have h1 := mul_le_mul_of_nonneg_left hrate_ge (mul_nonneg hL_nonneg hqd_pos.le)
    have h2 : L * ((q₀ : ℝ) + (d : ℝ)) * (1 / ((q₀ : ℝ) + (d : ℝ))) = L := by
      field_simp [hqd_pos.ne']
    linarith
  have hq₀_le : (q₀ : ℝ) ≤ ((k : ℝ) - 1) / Real.log 2 + 2 := by
    simp only [q₀, Nat.cast_add, Nat.cast_one]
    have hceil := Nat.ceil_lt_add_one
      (div_nonneg (show (0 : ℝ) ≤ (k : ℝ) - 1 by linarith) hlog2_pos.le)
    linarith
  have ht_rate :
      (((m - 1) * (q₀ + d) + q₀ : ℕ) : ℝ) ≤ L / chengRate k q₀ d + (q₀ : ℝ) := by
    have hsub_le : ((m - 1 : ℕ) : ℝ) ≤ L / D := by
      simp only [m, Nat.add_sub_cancel]; exact Nat.floor_le hLD_nonneg
    push_cast
    rw [hdiv_eq]
    nlinarith [mul_le_mul_of_nonneg_right hsub_le hqd_pos.le]
  have hid :
      L * (((k : ℝ) - 1) / Real.log 2 + 2 + (d : ℝ)) + (((k : ℝ) - 1) / Real.log 2 + 2) =
        chengExplicitBound k n d + 2 * L + ((k : ℝ) - 1) / Real.log 2 + 2 := by
    rw [chengExplicitBound_def]; dsimp only [L]; ring
  have hmul_le :
      L * ((q₀ : ℝ) + (d : ℝ)) ≤ L * (((k : ℝ) - 1) / Real.log 2 + 2 + (d : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) hL_nonneg
  exact ⟨(m - 1) * (q₀ + d) + q₀, by linarith,
    exists_isRunlengthSuperimposedCode_cheng_trimmed hm1 hk hkn hq₀_ge2 hm_gt⟩

private lemma pow_one_sub_inv_le_exp {k q : ℕ} (hk : 2 ≤ k) (hq : 2 ≤ q) :
    (1 - 1 / (q : ℝ)) ^ (k - 1) ≤ Real.exp (-(((k : ℝ) - 1) / (q : ℝ))) := by
  have hq_r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h1q_nonneg : 0 ≤ 1 - 1 / (q : ℝ) := by linarith [one_div_le_one_div_of_le zero_lt_two hq_r]
  have h1 : 1 - 1 / (q : ℝ) ≤ Real.exp (-(1 / (q : ℝ))) := by
    linarith [Real.add_one_le_exp (-(1 / (q : ℝ)))]
  have h2 := pow_le_pow_left₀ h1q_nonneg h1 (k - 1)
  rw [← Real.exp_nat_mul] at h2
  have hexp_eq : ((k - 1 : ℕ) : ℝ) * -(1 / (q : ℝ)) = -(((k : ℝ) - 1) / (q : ℝ)) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
  rwa [hexp_eq] at h2

private lemma k_mul_chengMaxRate_gt {k d : ℕ} (hk : 30 ≤ k) (hd : 10 * d ≤ k) :
    (3 / 5 : ℝ) < (k : ℝ) * chengMaxRate k d := by
  have hk2 : 2 ≤ k := by omega
  set q₀ : ℕ := Nat.ceil (((k : ℝ) - 1) / Real.log 2) + 1
  obtain ⟨hq₀_ge2, hrate_ge⟩ := inv_chengRate_ceil_le (d := d) hk2
  have hlog2_gt : (11 / 16 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hk_r : (30 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hd_r : 10 * (d : ℝ) ≤ (k : ℝ) := by exact_mod_cast hd
  have hq₀_le : (q₀ : ℝ) ≤ ((k : ℝ) - 1) / Real.log 2 + 2 := by
    simp only [q₀, Nat.cast_add, Nat.cast_one]
    have hceil := Nat.ceil_lt_add_one
      (div_nonneg (show (0 : ℝ) ≤ (k : ℝ) - 1 by linarith) hlog2_pos.le)
    linarith
  have hdiv_lt : ((k : ℝ) - 1) / Real.log 2 < (16 / 11 : ℝ) * (k : ℝ) := by
    calc
      ((k : ℝ) - 1) / Real.log 2 < (k : ℝ) / Real.log 2 :=
        div_lt_div_of_pos_right (by linarith) hlog2_pos
      _ < (k : ℝ) / (11 / 16 : ℝ) :=
        div_lt_div_of_pos_left (by linarith) (by norm_num) hlog2_gt
      _ = (16 / 11 : ℝ) * (k : ℝ) := by ring
  have hqd_pos : (0 : ℝ) < (q₀ : ℝ) + (d : ℝ) := by positivity
  have hlow : (3 / 5 : ℝ) < (k : ℝ) * (1 / ((q₀ : ℝ) + (d : ℝ))) := by
    rw [mul_one_div, lt_div_iff₀ hqd_pos]; linarith
  have hmul : (k : ℝ) * (1 / ((q₀ : ℝ) + (d : ℝ))) ≤ (k : ℝ) * chengMaxRate k d :=
    mul_le_mul_of_nonneg_left (hrate_ge.trans (chengRate_le_chengMaxRate hk2 hq₀_ge2)) (by linarith)
  linarith

private lemma k_mul_chengRate_lt_of_large_q {k q d : ℕ} (hk : 30 ≤ k)
    (hq_large : 16 * (k : ℝ) < (q : ℝ)) :
    (k : ℝ) * chengRate k q d < (3 / 5 : ℝ) := by
  have hk_r : (30 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hq_ge2 : 2 ≤ q := by
    have : (2 : ℝ) ≤ (q : ℝ) := by linarith
    exact_mod_cast this
  have hqd_pos : (0 : ℝ) < (q : ℝ) + (d : ℝ) := by positivity
  have hlog2_gt : (11 / 16 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_pos : 0 < Real.log 2 := by linarith
  set x : ℝ := ((k : ℝ) - 1) / (q : ℝ)
  have hx_pos : 0 < x := div_pos (by linarith) hq_pos
  have hx_le1 : x ≤ 1 := (div_le_one hq_pos).mpr (by linarith)
  have hpow_le_exp : (1 - 1 / (q : ℝ)) ^ (k - 1) ≤ Real.exp (-x) :=
    pow_one_sub_inv_le_exp (by omega) hq_ge2
  have hexp_le : Real.exp (-x) ≤ 1 / (1 + x) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp x])
  have hsub_ge : x / 2 ≤ 1 - (1 - 1 / (q : ℝ)) ^ (k - 1) := by
    have h1 : 1 - 1 / (1 + x) = x / (1 + x) := by
      field_simp [(show 0 < 1 + x by linarith).ne']; ring
    have h2 : x / 2 ≤ x / (1 + x) :=
      div_le_div_of_nonneg_left hx_pos.le (by linarith) (by linarith)
    linarith
  have hneg_logb_le :
      -Real.logb 2 (1 - (1 - 1 / (q : ℝ)) ^ (k - 1)) ≤ Real.logb 2 (2 / x) := by
    have h1 := Real.logb_le_logb_of_le one_lt_two (by positivity) hsub_ge
    rw [show Real.logb 2 (x / 2) = -Real.logb 2 (2 / x) by rw [← inv_div, Real.logb_inv]] at h1
    linarith
  set u : ℝ := (q : ℝ) / (k : ℝ)
  have hu_gt : 16 < u := (lt_div_iff₀ (by linarith)).mpr (by linarith)
  have hu_pos : 0 < u := by linarith
  have h2x_le : 2 / x ≤ 3 * u := by
    rw [show 2 / x = 2 * (q : ℝ) / ((k : ℝ) - 1) by
      dsimp only [x]; field_simp [(show (k : ℝ) - 1 ≠ 0 by linarith), hq_pos.ne']]
    dsimp only [u]
    rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hlogb_3u : Real.logb 2 (3 * u) ≤ 6 + u / (16 * Real.log 2) := by
    have hlog_le : Real.log (3 * u) ≤ Real.log ((2 : ℝ) ^ 6 * (u / 16)) :=
      Real.log_le_log (by positivity) (by linarith)
    conv_rhs at hlog_le => rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hlog_u16 : Real.log (u / 16) ≤ u / 16 := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < u / 16 by positivity)]
    rw [Real.logb, div_le_iff₀ hlog2_pos]
    have hmul : (6 + u / (16 * Real.log 2)) * Real.log 2 = 6 * Real.log 2 + u / 16 := by
      field_simp [hlog2_pos.ne']
    push_cast at hlog_le
    linarith
  have hneg_logb_le' :
      -Real.logb 2 (1 - (1 - 1 / (q : ℝ)) ^ (k - 1)) ≤ 6 + u / (16 * Real.log 2) :=
    hneg_logb_le.trans
      ((Real.logb_le_logb_of_le one_lt_two (by positivity) h2x_le).trans hlogb_3u)
  have hrate_le : (k : ℝ) * chengRate k q d ≤ (6 + u / (16 * Real.log 2)) / u := by
    rw [chengRate_def]
    have hstep :
        -Real.logb 2 (1 - (1 - 1 / (q : ℝ)) ^ (k - 1)) / ((q : ℝ) + (d : ℝ)) ≤
          (6 + u / (16 * Real.log 2)) / (q : ℝ) :=
      (div_le_div_of_nonneg_right hneg_logb_le' hqd_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) hq_pos
          (by linarith [Nat.cast_nonneg (α := ℝ) d]))
    have h2 :
        (k : ℝ) * ((6 + u / (16 * Real.log 2)) / (q : ℝ)) =
          (6 + u / (16 * Real.log 2)) / u := by
      dsimp only [u]; field_simp [(show (k : ℝ) ≠ 0 by linarith), hq_pos.ne']
    linarith [mul_le_mul_of_nonneg_left hstep (show (0 : ℝ) ≤ (k : ℝ) by linarith)]
  have hnum_lt : (6 + u / (16 * Real.log 2)) / u < (3 / 5 : ℝ) := by
    rw [div_lt_iff₀ hu_pos]
    have hu_div_lt : u / (16 * Real.log 2) < u / 11 :=
      div_lt_div_of_pos_left hu_pos (by norm_num) (by linarith)
    linarith
  linarith

private lemma k_mul_chengRate_lt_of_small_q {k q d : ℕ} (hk : 30 ≤ k) (hq : 2 ≤ q)
    (hq_small : (q : ℝ) < (1 / 6 : ℝ) * (k : ℝ)) :
    (k : ℝ) * chengRate k q d < (3 / 5 : ℝ) := by
  have hk_r : (30 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hq_r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hqd_pos : (0 : ℝ) < (q : ℝ) + (d : ℝ) := by positivity
  have hlog2_gt : (11 / 16 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_pos : 0 < Real.log 2 := by linarith
  set y : ℝ := ((k : ℝ) - 1) / (q : ℝ)
  have hy_ge5 : 5 ≤ y := (le_div_iff₀ hq_pos).mpr (by linarith)
  have hy_pos : 0 < y := by linarith
  set p : ℝ := (1 - 1 / (q : ℝ)) ^ (k - 1)
  have hp_nonneg : 0 ≤ p :=
    pow_nonneg (by linarith [one_div_le_one_div_of_le zero_lt_two hq_r]) (k - 1)
  have hp_le_exp : p ≤ Real.exp (-y) := pow_one_sub_inv_le_exp (by omega) hq
  have hexp_ge_poly : 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 ≤ Real.exp y := by
    have hsum := Real.sum_le_exp_of_nonneg hy_pos.le 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, Nat.cast_mul, pow_zero, pow_one, div_one, zero_add] at hsum
    linarith
  have hp_le_half : p ≤ 1 / 2 := by
    refine hp_le_exp.trans ?_
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ zero_lt_two (by nlinarith [sq_nonneg y, sq_nonneg (y ^ 2)])
  have hp_le_24 : p ≤ 24 / y ^ 4 := by
    refine hp_le_exp.trans ?_
    rw [Real.exp_neg]
    have hinv := inv_anti₀ (by positivity : (0 : ℝ) < y ^ 4 / 24)
      (by nlinarith [sq_nonneg y, sq_nonneg (y ^ 2)] : y ^ 4 / 24 ≤ Real.exp y)
    rwa [inv_div] at hinv
  have hneg_log_le : -Real.log (1 - p) ≤ 2 * p := by
    have h1mp_pos : 0 < 1 - p := by linarith
    have hinv_le : (1 - p)⁻¹ ≤ Real.exp (2 * p) := by
      have h1 : (1 - p)⁻¹ ≤ 1 + 2 * p := by
        rw [inv_le_comm₀ h1mp_pos (by linarith), inv_eq_one_div, div_le_iff₀ (by linarith)]
        nlinarith
      exact h1.trans (by linarith [Real.add_one_le_exp (2 * p)])
    have hlog := Real.log_le_log (inv_pos.mpr h1mp_pos) hinv_le
    rwa [Real.log_inv, Real.log_exp] at hlog
  have hneg_logb_le : -Real.logb 2 (1 - p) ≤ 48 / (Real.log 2 * y ^ 4) := by
    rw [Real.logb, ← neg_div, div_le_iff₀ hlog2_pos]
    have h1 : 48 / (Real.log 2 * y ^ 4) * Real.log 2 = 48 / y ^ 4 := by
      field_simp [hlog2_pos.ne']
    have h2 : 2 * p ≤ 48 / y ^ 4 := by
      calc
        2 * p ≤ 2 * (24 / y ^ 4) := by linarith
        _ = 48 / y ^ 4 := by ring
    linarith
  have hk_div_q : (k : ℝ) / (q : ℝ) ≤ (30 / 29 : ℝ) * y := by
    dsimp only [y]
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hq_pos]
    linarith
  have hrate_le : (k : ℝ) * chengRate k q d ≤ (30 / 29 : ℝ) * 48 / (Real.log 2 * y ^ 3) := by
    rw [chengRate_def]
    have hstep :
        -Real.logb 2 (1 - p) / ((q : ℝ) + (d : ℝ)) ≤ (48 / (Real.log 2 * y ^ 4)) / (q : ℝ) :=
      (div_le_div_of_nonneg_right hneg_logb_le hqd_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) hq_pos
          (by linarith [Nat.cast_nonneg (α := ℝ) d]))
    have h1 :
        (k : ℝ) * (-Real.logb 2 (1 - p) / ((q : ℝ) + (d : ℝ))) ≤
          ((k : ℝ) / (q : ℝ)) * (48 / (Real.log 2 * y ^ 4)) := by
      have hmul := mul_le_mul_of_nonneg_left hstep (show (0 : ℝ) ≤ (k : ℝ) by linarith)
      have heq :
          (k : ℝ) * ((48 / (Real.log 2 * y ^ 4)) / (q : ℝ)) =
            ((k : ℝ) / (q : ℝ)) * (48 / (Real.log 2 * y ^ 4)) := by ring
      linarith
    have h2 := mul_le_mul_of_nonneg_right hk_div_q (by positivity : 0 ≤ 48 / (Real.log 2 * y ^ 4))
    have h3 :
        ((30 / 29 : ℝ) * y) * (48 / (Real.log 2 * y ^ 4)) =
          (30 / 29 : ℝ) * 48 / (Real.log 2 * y ^ 3) := by
      field_simp [hlog2_pos.ne', hy_pos.ne']
    linarith
  have hfinal : (30 / 29 : ℝ) * 48 / (Real.log 2 * y ^ 3) < (3 / 5 : ℝ) := by
    have hy3_ge : (125 : ℝ) ≤ y ^ 3 := by nlinarith
    rw [div_lt_iff₀ (mul_pos hlog2_pos (by positivity))]
    nlinarith
  linarith

/-- Linearity in `k` of the alphabet size `q` maximizing `chengRate k q d`: for every `d`, there
exists `K₀` such that for all `k ≥ K₀` and every `q ≥ 2` attaining `chengMaxRate k d`,
`(1 / 6) * k ≤ q ≤ 16 * k`. -/
theorem chengMaximizer_linear_in_k (d : ℕ) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → ∀ q : ℕ, 2 ≤ q →
      chengRate k q d = chengMaxRate k d →
      (1 / 6 : ℝ) * (k : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 16 * (k : ℝ) := by
  refine ⟨max 30 (10 * d), fun k hk q hq hmax ↦ ?_⟩
  have hk30 : 30 ≤ k := (le_max_left _ _).trans hk
  have hd_le : 10 * d ≤ k := (le_max_right _ _).trans hk
  have hgt : (3 / 5 : ℝ) < (k : ℝ) * chengRate k q d := by
    rw [hmax]; exact k_mul_chengMaxRate_gt hk30 hd_le
  refine ⟨?_, ?_⟩
  · by_contra h
    push Not at h
    exact absurd (k_mul_chengRate_lt_of_small_q hk30 hq h) (not_lt.mpr hgt.le)
  · by_contra h
    push Not at h
    exact absurd (k_mul_chengRate_lt_of_large_q hk30 h) (not_lt.mpr hgt.le)

/-! ### Leading-coefficient comparisons -/

/-- Cheng's quadratic leading coefficient `1 / ln 2` is strictly smaller than `e ^ 2`. -/
theorem cheng_quad_coeff_lt_corImpBound2 :
    1 / Real.log 2 < Real.exp 1 ^ 2 := by
  have hlog2 : (11 / 16 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hexp1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- Cheng's quadratic leading coefficient `1 / ln 2` is strictly smaller than `e ^ 2 * ln 2`. -/
theorem cheng_quad_coeff_lt_olgica :
    1 / Real.log 2 < Real.exp 1 ^ 2 * Real.log 2 := by
  have hlog2 : (11 / 16 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hexp1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hprod : (1 : ℝ) < Real.exp 1 * Real.log 2 := by nlinarith
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- Cheng's quadratic leading coefficient `1 / ln 2` is strictly smaller than Theorem 2.11's
asymptotic `k ^ 2 * log_2(n / k)` leading coefficient `e * ln 2` (as `n / k → ∞`). -/
theorem cheng_quad_coeff_lt_olgica_limit :
    1 / Real.log 2 < Real.exp 1 * Real.log 2 := by
  have hlog2 : (11 / 16 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hexp1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hprod : (3 / 2 : ℝ) < Real.exp 1 * Real.log 2 := by nlinarith
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- Cheng's linear-in-`d` leading coefficient `1` is strictly smaller than `2 * ln 2`. -/
theorem cheng_dk_coeff_lt_olgica :
    (1 : ℝ) < 2 * Real.log 2 := by
  linarith [Real.log_two_gt_d9]

/-- The direct Lovász-Local-Lemma `d * k * log_2(n / k)` leading coefficient `ln 2` is strictly
smaller than Cheng's coefficient `1`. -/
theorem corImpBound2_dk_coeff_lt_cheng :
    Real.log 2 < 1 := by
  linarith [Real.log_two_lt_d9]

end Papers.arxiv_2208_14066

end
