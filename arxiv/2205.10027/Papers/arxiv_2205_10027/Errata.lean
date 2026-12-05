module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gal Shalom, Eran Treister, Irad Yavneh,
   "pISTA: Preconditioned Iterative Soft Thresholding Algorithm for Graphical Lasso",
   arXiv:2205.10027, https://arxiv.org/abs/2205.10027, DOI: https://doi.org/10.1137/22m1496128.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Papers.arxiv_2205_10027.PreconditionedSubproblem

/-!
# Source Counterexamples and Sharp Repairs

Formalizes explicit, verified counterexamples under all standing assumptions of Shalom, Treister,
and Yavneh (`arXiv:2205.10027v2`) for compiled claims in `ex_article.tex`, together with the
sharp repaired 1D soft-thresholding solution:

1. **Counterexamples and sharp repair for `\ref{appendix:sol_1d_all}`** (`ex_article.tex` lines
   1195–1246, `arXiv:2205.10027v2`):
   - `counterexample_sol_1d_boundary`: at `a = 0`, `b = 1`, `c = 1`, `x = 0` with `g = -1 ∈ [-1, 1]`
     solves `x + b + c * g = 0` with `x + a = 0`, yet none of the three strict branch conditions
     `c < b - a`, `c > |b - a|`, or `-c > b - a` in the piecewise display (lines 1202–1207) holds.
   - `counterexample_sol_1d_proof_reversal`: `a = 0`, `b = 1`, `c = 2` satisfies `0 < c` and
     `a - b ∈ [-c, c]`, refuting the reversed implication `a - b ∈ [-c, c] ⇒ c ≤ |b - a|` at
     line 1243.
   - `sol_1d_subdiff_iff` and piecewise lemmas: sharp characterization via `Real.softThreshold`.
2. **Unconstrained decrease outside the positive-definite cone for `\ref{coro:dec_positive}`**
   (`ex_article.tex` lines 392–394, `arXiv:2205.10027v2`):
   - `counterexample_dec_positive_unconstrained`: exhibits `Fin 2` matrices `S = 1`, `A₀ = 1`,
     `A = -1`, and `α = 1` satisfying `S.PosDef`, `A₀.PosDef`, `A.IsSymm`, `0 < A.det`, and
     `glassoObj S α A < glassoObj S α A₀` (`0 < 4`), yet `¬ A.PosDef`. This shows why
     `\ref{coro:dec_positive}` requires remaining inside the positive-definite cone / along a
     continuous path from $A_0 \succ 0$ (as formalized in `FixedPoint.lean`), because the totalized
     extension of `glassoObj` to all matrices permits negative-definite even-dimensional matrices
     with $\det(A) > 0$ to achieve lower values of `glassoObj`.

## Main declarations

- `Papers.arxiv_2205_10027.counterexample_sol_1d_boundary`,
  `Papers.arxiv_2205_10027.counterexample_sol_1d_proof_reversal`,
  `Papers.arxiv_2205_10027.sol_1d_subdiff_iff`,
  `Papers.arxiv_2205_10027.neg_add_softThreshold_eq_of_lt`,
  `Papers.arxiv_2205_10027.neg_add_softThreshold_eq_of_abs_le`,
  `Papers.arxiv_2205_10027.neg_add_softThreshold_eq_of_lt_neg`.
- `Papers.arxiv_2205_10027.counterexample_dec_positive_unconstrained`.

## Source correspondence

- `ex_article.tex` (`arXiv:2205.10027v2`):
  - Section 5.1, `\ref{coro:dec_positive}` (lines 392–394):
    `counterexample_dec_positive_unconstrained` (showing why `\ref{coro:dec_positive}` requires
    remaining inside the positive-definite cone / along a continuous path from $A_0 \succ 0$, as
    formalized in `FixedPoint.lean`, since the totalized extension of `glassoObj` permits
    negative-definite even-dimensional matrices with $\det(A) > 0$ to achieve lower values of
    `glassoObj`).
  - Appendix, `\ref{appendix:sol_1d_all}` (lines 1195–1246; piecewise display at lines 1202–1207;
    proof inequality reversal at line 1243): `counterexample_sol_1d_boundary`,
    `counterexample_sol_1d_proof_reversal`, `sol_1d_subdiff_iff`,
    `neg_add_softThreshold_eq_of_lt`, `neg_add_softThreshold_eq_of_abs_le`,
    `neg_add_softThreshold_eq_of_lt_neg`.
- Standard Lean axioms only.
-/

public section

noncomputable section

open Matrix Set

namespace Papers.arxiv_2205_10027

/-! ### 1. Counterexamples and Sharp Repair for `appendix:sol_1d_all` (`arXiv:2205.10027v2`) -/

section AppendixSol1D

/-- Boundary counterexample for the strict-inequality piecewise scalar soft-thresholding branches
in `\ref{appendix:sol_1d_all}` (`ex_article.tex` lines 1195–1246, piecewise display at lines
1202–1207, `arXiv:2205.10027v2`): at `a = 0`, `b = 1`, `c = 1`, the pair `(x, g) = (0, -1)`
satisfies `0 < c`, `g ∈ [-1, 1]`, `x + a = 0`, and `x + b + c * g = 0`, yet none of the three
strict branch conditions `c < b - a`, `|b - a| < c`, or `b - a < -c` holds. -/
theorem counterexample_sol_1d_boundary :
    ∃ a b c x g : ℝ,
      0 < c ∧
      g ∈ Set.Icc (-1 : ℝ) 1 ∧
      x + a = 0 ∧
      x + b + c * g = 0 ∧
      ¬ (c < b - a) ∧ ¬ (|b - a| < c) ∧ ¬ (b - a < -c) := by
  refine ⟨0, 1, 1, 0, -1, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, ?_⟩
  norm_num

/-- Counterexample refuting the reversed implication `a - b ∈ [-c, c] ⇒ c ≤ |b - a|` in the
proof of `\ref{appendix:sol_1d_all}` (`ex_article.tex` line 1243, `arXiv:2205.10027v2`):
`a = 0`, `b = 1`, `c = 2` satisfies `0 < c` and `a - b ∈ [-c, c]`, yet `¬ (c ≤ |b - a|)`. -/
theorem counterexample_sol_1d_proof_reversal :
    ∃ a b c : ℝ, 0 < c ∧ a - b ∈ Set.Icc (-c) c ∧ ¬ (c ≤ |b - a|) := by
  refine ⟨0, 1, 2, by norm_num, ⟨by norm_num, by norm_num⟩, ?_⟩
  norm_num

/-- Complete characterization of the scalar sign-subdifferential equation: for `0 < c`, a real
number `x` admits an $\ell_1$ subgradient `g ∈ ∂|·|(x + a)` solving `x + b + c * g = 0` if and
only if `x = -a + Real.softThreshold c (a - b)`. -/
theorem sol_1d_subdiff_iff {a b c x : ℝ} (hc : 0 < c) :
    (∃ g : ℝ,
        (x + a ≠ 0 → g = Real.sign (x + a)) ∧
        (x + a = 0 → g ∈ Set.Icc (-1 : ℝ) 1) ∧
        x + b + c * g = 0) ↔
      x = -a + Real.softThreshold c (a - b) := by
  constructor
  · rintro ⟨g, hne, hzero, heq⟩
    rcases lt_trichotomy (x + a) 0 with hlt | h0 | hgt
    · have hg : g = -1 := by rw [hne hlt.ne, Real.sign_of_neg hlt]
      rw [hg] at heq
      have hst : Real.softThreshold c (a - b) = a - b + c :=
        Real.softThreshold_of_le_neg hc.le (by linarith)
      rw [hst]
      linarith
    · have hg : g ∈ Set.Icc (-1 : ℝ) 1 := hzero h0
      have hsub : a - b = c * g := by linarith
      have habs : |a - b| ≤ c := by
        rw [hsub, abs_mul, abs_of_pos hc]
        have hg_abs : |g| ≤ 1 := abs_le.mpr hg
        nlinarith
      rw [Real.softThreshold_of_abs_le habs]
      linarith
    · have hg : g = 1 := by rw [hne hgt.ne', Real.sign_of_pos hgt]
      rw [hg] at heq
      have hst : Real.softThreshold c (a - b) = a - b - c :=
        Real.softThreshold_of_ge hc.le (by linarith)
      rw [hst]
      linarith
  · rintro rfl
    rcases le_or_gt |a - b| c with habs | habs
    · refine ⟨(a - b) / c, fun hne ↦ ?_, fun _ ↦ ?_, ?_⟩
      · have hx : -a + Real.softThreshold c (a - b) + a = 0 := by
          rw [Real.softThreshold_of_abs_le habs]
          ring
        exact False.elim (hne hx)
      · obtain ⟨h1, h2⟩ := abs_le.mp habs
        exact ⟨(le_div_iff₀ hc).mpr (by linarith), (div_le_one hc).mpr h2⟩
      · rw [Real.softThreshold_of_abs_le habs]
        have hmul : c * ((a - b) / c) = a - b := mul_div_cancel₀ _ hc.ne'
        linarith
    · rcases lt_abs.mp habs with hgt | hneg
      · refine ⟨1, fun _ ↦ ?_, fun h0 ↦ ?_, ?_⟩
        · have hst : Real.softThreshold c (a - b) = a - b - c :=
            Real.softThreshold_of_ge hc.le hgt.le
          have hpos : 0 < -a + Real.softThreshold c (a - b) + a := by rw [hst]; linarith
          exact (Real.sign_of_pos hpos).symm
        · have hst : Real.softThreshold c (a - b) = a - b - c :=
            Real.softThreshold_of_ge hc.le hgt.le
          rw [hst] at h0
          linarith
        · rw [Real.softThreshold_of_ge hc.le hgt.le]
          ring
      · refine ⟨-1, fun _ ↦ ?_, fun h0 ↦ ?_, ?_⟩
        · have hle : a - b ≤ -c := by linarith
          have hst : Real.softThreshold c (a - b) = a - b + c :=
            Real.softThreshold_of_le_neg hc.le hle
          have hneg' : -a + Real.softThreshold c (a - b) + a < 0 := by rw [hst]; linarith
          exact (Real.sign_of_neg hneg').symm
        · have hle : a - b ≤ -c := by linarith
          have hst : Real.softThreshold c (a - b) = a - b + c :=
            Real.softThreshold_of_le_neg hc.le hle
          rw [hst] at h0
          linarith
        · have hle : a - b ≤ -c := by linarith
          rw [Real.softThreshold_of_le_neg hc.le hle]
          ring

/-- Corrected lower active branch of `-a + Real.softThreshold c (a - b)` when `c < b - a`. -/
theorem neg_add_softThreshold_eq_of_lt {a b c : ℝ} (hc : 0 < c) (h : c < b - a) :
    -a + Real.softThreshold c (a - b) = -b + c := by
  rw [Real.softThreshold_of_le_neg hc.le (by linarith)]
  ring

/-- Corrected closed deadzone branch of `-a + Real.softThreshold c (a - b)` when `|b - a| ≤ c`. -/
theorem neg_add_softThreshold_eq_of_abs_le {a b c : ℝ} (h : |b - a| ≤ c) :
    -a + Real.softThreshold c (a - b) = -a := by
  rw [Real.softThreshold_of_abs_le (by rwa [abs_sub_comm])]
  ring

/-- Corrected upper active branch of `-a + Real.softThreshold c (a - b)` when `-c > b - a`. -/
theorem neg_add_softThreshold_eq_of_lt_neg {a b c : ℝ} (hc : 0 < c) (h : b - a < -c) :
    -a + Real.softThreshold c (a - b) = -b - c := by
  rw [Real.softThreshold_of_ge hc.le (by linarith)]
  ring

end AppendixSol1D

/-! ### 2. Unconstrained Decrease Outside the Positive-Definite Cone (`coro:dec_positive`) -/

section DecPositiveCounterexample

/-- Counterexample to unconstrained discrete decrease for `\ref{coro:dec_positive}`
(`ex_article.tex` lines 392–394, `arXiv:2205.10027v2`): for `n = Fin 2`, `S = 1`, `α = 1`,
`A₀ = 1`, and `A = -1`, both `S` and `A₀` are positive definite, `A` is symmetric with
`det A = (-1)^2 = 1 > 0`, and `glassoObj S α A = 0 < 4 = glassoObj S α A₀`, yet `¬ A.PosDef`.
This shows why `\ref{coro:dec_positive}` requires remaining inside the positive-definite cone /
along a continuous path from $A_0 \succ 0$ (as formalized in `FixedPoint.lean`), because the
totalized extension of `glassoObj` to all matrices permits negative-definite even-dimensional
matrices with $\det(A) > 0$ to achieve lower values of `glassoObj`. -/
theorem counterexample_dec_positive_unconstrained :
    ∃ (S : Matrix (Fin 2) (Fin 2) ℝ) (α : ℝ) (A₀ A : Matrix (Fin 2) (Fin 2) ℝ),
      0 < α ∧
      S.PosDef ∧
      A₀.PosDef ∧
      A.IsSymm ∧
      0 < A.det ∧
      glassoObj S α A < glassoObj S α A₀ ∧
      ¬ A.PosDef := by
  refine ⟨1, 1, 1, -1, zero_lt_one, PosDef.one, PosDef.one, ?_, ?_, ?_, ?_⟩
  · rw [IsSymm, transpose_neg, isSymm_one.eq]
  · rw [Matrix.det_neg, Matrix.det_one, Fintype.card_fin]
    norm_num
  · have hl1_one : (1 : Matrix (Fin 2) (Fin 2) ℝ).entryL1Norm = 2 := by
      rw [Matrix.entryL1Norm_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Matrix.one_apply, Fin.isValue, zero_ne_one, ↓reduceIte, one_ne_zero, abs_one,
        abs_zero, add_zero, zero_add]
      norm_num
    have hl1_neg_one : (-1 : Matrix (Fin 2) (Fin 2) ℝ).entryL1Norm = 2 := by
      rw [Matrix.entryL1Norm_neg, hl1_one]
    have hdet_neg_one : (-1 : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
      rw [Matrix.det_neg, Matrix.det_one, Fintype.card_fin]
      norm_num
    have htr_one : (1 : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 := by
      rw [Matrix.trace_one, Fintype.card_fin]
      norm_num
    have htr_neg_one : (-1 : Matrix (Fin 2) (Fin 2) ℝ).trace = -2 := by
      rw [Matrix.trace_neg, htr_one]
    rw [glassoObj_def, glassoSmooth_def, glassoObj_def, glassoSmooth_def,
      Matrix.one_mul, Matrix.one_mul, Matrix.det_one, hdet_neg_one, Real.log_one, neg_zero,
      zero_add, zero_add, htr_one, htr_neg_one, hl1_one, hl1_neg_one]
    norm_num
  · intro hpd
    have hdiag := hpd.diag_pos (i := (0 : Fin 2))
    simp only [Matrix.neg_apply, Matrix.one_apply_eq] at hdiag
    norm_num at hdiag

end DecPositiveCounterexample

end Papers.arxiv_2205_10027
