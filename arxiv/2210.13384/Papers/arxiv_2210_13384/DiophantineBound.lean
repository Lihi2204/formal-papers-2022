module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sally Zhu, Zhenhao Li, "On the Smoothness
   and Regularity of the Chess Billiard Flow and the Poincar'e Problem", arXiv:2210.13384,
   https://arxiv.org/abs/2210.13384. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Torus.SkewShift
public import PaperLib.NumberTheory.DiophantineApproximation.IrrationalityType
public import TauCeti.NumberTheory.DiophantineApproximation.BadlyApproximable

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.NumberTheory.DiophantineApproximation.Dirichlet

/-!
# $\beta$-Diophantine Bounds, the Poincaré Symbol, and Devil's Staircase Dimension

This module formalizes the square-domain rotation number, $\beta$-Diophantine irrationality
conditions, small-divisor bounds for the Poincaré symbol, and Devil's staircase dimensional
formulas from `paper.tex` (`arXiv:2210.13384v1`).

## Main declarations

- `Papers.arxiv_2210_13384.squareRotNumber`: explicit rotation number
  $r(\lambda) = \lambda / (\sqrt{1 - \lambda^2} + \lambda)$ for the square chess billiard flow,
  positivity and $(0, 1)$ bounds (`squareRotNumber_pos`, `squareRotNumber_lt_one`,
  `squareRotNumber_mem_Ioo`), and evaluation `squareRotNumber (1 / √3) = √2 - 1`.
- `Papers.arxiv_2210_13384.IsBetaDiophantineWith`, `Papers.arxiv_2210_13384.IsBetaDiophantine`:
  quantitative and existential $\beta$-Diophantine conditions, automatic nonnegativity
  `IsBetaDiophantine.nonneg_beta` via Dirichlet's approximation theorem, exact bridges
  `isBetaDiophantineWith_iff_realIsDiophantineWith` and
  `isBetaDiophantine_iff_exists_realIsDiophantineWith` to `Real.IsDiophantineWith C (1 + β) r`,
  equivalence `isBetaDiophantine_zero_iff_badlyApproximable` with `TauCeti.BadlyApproximable`,
  full Lebesgue measure `ae_isBetaDiophantine` and `ae_isBetaDiophantine_squareRotNumber` for
  every $\beta > 0$, positive witnesses (`isBetaDiophantineWith_sqrt_two_sub_one`,
  `exists_lambda_isBetaDiophantine`), and negative witnesses (`not_isBetaDiophantine_ratCast`,
  `not_isBetaDiophantine_liouvilleNumber`).
- `Papers.arxiv_2210_13384.poincareSymbol`: symbol $-k_2^2 + k_1^2 \lambda^2 + k_2^2 \lambda^2$,
  factorization `poincareSymbol_factor`, explicit-constant and existential small-divisor bounds
  (`inv_poincareSymbol_lt_of_isBetaDiophantineWith`, `exists_const_inv_poincareSymbol_lt`), the
  sharper exponent-$\beta$ bound (`exists_const_inv_poincareSymbol_sharp_lt`), axis-mode bounds
  (`poincareSymbol_axis_fst`, `poincareSymbol_axis_snd`), and the constant-reuse counterexample
  (`counterexample_lemma32_same_constant`).
- `Papers.arxiv_2210_13384.devilsStaircaseLength`, `Papers.arxiv_2210_13384.devilsStaircaseDim`:
  Devil's staircase tile-length and dimension formulas, zero-plateau identity
  `devilsStaircaseDim_zero_plateau`, behavior for $q > 1$ (`one_lt_devilsStaircaseDim`,
  `counterexample_devilsStaircaseDim_gt_one`), and the repaired sub-unit bound, threshold
  characterization, and monotonicity for $0 < q < 1$ (`devilsStaircaseDim_lt_one`,
  `devilsStaircaseDim_eq_zero`, `devilsStaircaseDim_nonneg`, `devilsStaircaseDim_nonneg_iff`,
  `devilsStaircaseDim_strictAntiOn`).

## Source correspondence

- `paper.tex`:
  `Papers.arxiv_2210_13384.squareRotNumber` and its range lemmas.
- `paper.tex` (`\label{def:diophantine}`, lines 147–154):
  `Papers.arxiv_2210_13384.IsBetaDiophantineWith`, `Papers.arxiv_2210_13384.IsBetaDiophantine`,
  `Papers.arxiv_2210_13384.IsBetaDiophantine.nonneg_beta`,
  `Papers.arxiv_2210_13384.isBetaDiophantineWith_iff_realIsDiophantineWith`,
  `Papers.arxiv_2210_13384.isBetaDiophantine_iff_exists_realIsDiophantineWith`,
  `Papers.arxiv_2210_13384.ae_isBetaDiophantine`,
  `Papers.arxiv_2210_13384.ae_isBetaDiophantine_squareRotNumber`.
- `paper.tex` (`\label{lemma:biglemma}`, lines 269–334):
  `Papers.arxiv_2210_13384.poincareSymbol`, `Papers.arxiv_2210_13384.poincareSymbol_factor`,
  `Papers.arxiv_2210_13384.inv_poincareSymbol_lt_of_isBetaDiophantineWith`,
  `Papers.arxiv_2210_13384.exists_const_inv_poincareSymbol_lt`,
  `Papers.arxiv_2210_13384.exists_const_inv_poincareSymbol_sharp_lt`,
  `Papers.arxiv_2210_13384.poincareSymbol_axis_fst`,
  `Papers.arxiv_2210_13384.poincareSymbol_axis_snd`,
  `Papers.arxiv_2210_13384.counterexample_lemma32_same_constant`.
- `paper.tex` (Section 4.1, lines 471–482):
  `Papers.arxiv_2210_13384.devilsStaircaseLength`, `Papers.arxiv_2210_13384.devilsStaircaseDim`,
  `Papers.arxiv_2210_13384.devilsStaircaseDim_zero_plateau`,
  `Papers.arxiv_2210_13384.one_lt_devilsStaircaseDim`,
  `Papers.arxiv_2210_13384.devilsStaircaseDim_lt_one`,
  `Papers.arxiv_2210_13384.devilsStaircaseDim_eq_zero`,
  `Papers.arxiv_2210_13384.devilsStaircaseDim_nonneg_iff`,
  `Papers.arxiv_2210_13384.counterexample_devilsStaircaseDim_gt_one`.

## Formalization Notes

1. In the proof of Lemma 3.2 (`paper.tex` line 280), the denominator is written
   `k_1^2 \lambda^2 - k_2^2 (1 - \lambda)^2`, a typographical slip for
   `k_1^2 \lambda^2 - k_2^2 (1 - \lambda^2)`. `poincareSymbol_factor` uses the exact identity
   `1 - \lambda^2`.
2. In the statement of Lemma 3.2 (`paper.tex` lines 270–274), the same symbol `C` from the
   $\beta$-Diophantine hypothesis is reused as the upper-bound constant in the conclusion, while
   the proof (line 287) notes that `C` varies during the argument. Reusing the original `C`
   literally is false (`counterexample_lemma32_same_constant`); replacing `C` in the conclusion
   by `2 ^ ((1 + \beta) / 2) / C` (`inv_poincareSymbol_lt_of_isBetaDiophantineWith`) or an
   existential constant `C' > 0` (`exists_const_inv_poincareSymbol_lt`) repairs the statement.
3. In Section 4.1 (`paper.tex` lines 471–482), `q(\epsilon)` is described as the number of tiles
   (so `q > 1`) while defining `N(\epsilon) = (1 - S) / q(\epsilon)` and
   `D(\epsilon) = \log N(\epsilon) / \log(1 / q(\epsilon))` and expecting `D < 1` and decrease
   toward `0` as `S` increases. When `q > 1` and `0 < S < 1`, `\log(1 / q) < 0` flips the sign,
   giving `D > 1` (`one_lt_devilsStaircaseDim`, `counterexample_devilsStaircaseDim_gt_one`); the
   sub-unit and decreasing behavior holds when `0 < q < 1` (`devilsStaircaseDim_lt_one`), matching
   the tile-size variable in the cited circle-map formula.
-/

@[expose] public section

namespace Papers.arxiv_2210_13384

open Filter MeasureTheory

/-! ### Square chess billiard rotation number -/

/-- Explicit rotation number $\lambda / (\sqrt{1 - \lambda^2} + \lambda)$ of the chess billiard
flow on the square for frequency parameter $\lambda \in (0, 1)$. -/
noncomputable def squareRotNumber (lam : ℝ) : ℝ :=
  lam / (Real.sqrt (1 - lam ^ 2) + lam)

/-- Definitional formula for `Papers.arxiv_2210_13384.squareRotNumber`. -/
lemma squareRotNumber_def (lam : ℝ) :
    squareRotNumber lam = lam / (Real.sqrt (1 - lam ^ 2) + lam) := rfl

private lemma one_sub_sq_pos {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) : 0 < 1 - lam ^ 2 := by
  nlinarith

private lemma sqrt_one_sub_sq_add_pos {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) :
    0 < Real.sqrt (1 - lam ^ 2) + lam :=
  add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (one_sub_sq_pos h0 h1)) h0

/-- For $0 \le \lambda \le 1$, $\sqrt{1 - \lambda^2} + \lambda \ge 1$. -/
lemma one_le_sqrt_one_sub_sq_add {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    1 ≤ Real.sqrt (1 - lam ^ 2) + lam := by
  have hsq_nonneg : 0 ≤ 1 - lam ^ 2 := by nlinarith
  have hsqrt : 0 ≤ Real.sqrt (1 - lam ^ 2) := Real.sqrt_nonneg _
  have hsq : 1 ≤ (Real.sqrt (1 - lam ^ 2) + lam) ^ 2 := by
    calc (1 : ℝ) ≤ 1 + 2 * lam * Real.sqrt (1 - lam ^ 2) := by
          linarith [mul_nonneg (mul_nonneg zero_le_two h0) hsqrt]
      _ = (Real.sqrt (1 - lam ^ 2)) ^ 2 + lam ^ 2 + 2 * lam * Real.sqrt (1 - lam ^ 2) := by
          rw [Real.sq_sqrt hsq_nonneg]; ring
      _ = (Real.sqrt (1 - lam ^ 2) + lam) ^ 2 := by ring
  nlinarith

/-- For $0 < \lambda < 1$, $\sqrt{1 - \lambda^2} + \lambda > 1$. -/
lemma one_lt_sqrt_one_sub_sq_add {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    1 < Real.sqrt (1 - lam ^ 2) + lam := by
  have hsqrt_pos : 0 < Real.sqrt (1 - lam ^ 2) := Real.sqrt_pos.mpr (one_sub_sq_pos h0.le h1)
  have hsq_nonneg : 0 ≤ 1 - lam ^ 2 := (one_sub_sq_pos h0.le h1).le
  have hsq : 1 < (Real.sqrt (1 - lam ^ 2) + lam) ^ 2 := by
    calc (1 : ℝ) < 1 + 2 * lam * Real.sqrt (1 - lam ^ 2) := by
          linarith [mul_pos (mul_pos zero_lt_two h0) hsqrt_pos]
      _ = (Real.sqrt (1 - lam ^ 2)) ^ 2 + lam ^ 2 + 2 * lam * Real.sqrt (1 - lam ^ 2) := by
          rw [Real.sq_sqrt hsq_nonneg]; ring
      _ = (Real.sqrt (1 - lam ^ 2) + lam) ^ 2 := by ring
  nlinarith [add_pos hsqrt_pos h0]

/-- Positivity of `Papers.arxiv_2210_13384.squareRotNumber` for $0 < \lambda < 1$. -/
lemma squareRotNumber_pos {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    0 < squareRotNumber lam := by
  rw [squareRotNumber_def]
  exact div_pos h0 (sqrt_one_sub_sq_add_pos h0.le h1)

/-- Strict upper bound `squareRotNumber lam < 1` for $0 \le \lambda < 1$. -/
lemma squareRotNumber_lt_one {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) :
    squareRotNumber lam < 1 := by
  rw [squareRotNumber_def, div_lt_one (sqrt_one_sub_sq_add_pos h0 h1)]
  linarith [Real.sqrt_pos.mpr (one_sub_sq_pos h0 h1)]

/-- For $0 < \lambda < 1$, `squareRotNumber lam` lies in the open unit interval `(0, 1)`. -/
lemma squareRotNumber_mem_Ioo {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    squareRotNumber lam ∈ Set.Ioo 0 1 :=
  ⟨squareRotNumber_pos h0 h1, squareRotNumber_lt_one h0.le h1⟩

/-- Explicit evaluation $r(1 / \sqrt{3}) = \sqrt{2} - 1$. -/
theorem squareRotNumber_one_div_sqrt_three :
    squareRotNumber (1 / Real.sqrt 3) = Real.sqrt 2 - 1 := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1sub : 1 - (1 / Real.sqrt 3) ^ 2 = 2 / 3 := by
    rw [one_div, inv_pow, hs3_sq]; norm_num
  have hsqrt : Real.sqrt (1 - (1 / Real.sqrt 3) ^ 2) = Real.sqrt 2 / Real.sqrt 3 := by
    rw [h1sub, Real.sqrt_div (by norm_num)]
  have hden_ne : Real.sqrt 2 / Real.sqrt 3 + 1 / Real.sqrt 3 ≠ 0 := by positivity
  rw [squareRotNumber_def, hsqrt, eq_comm]
  rw [eq_div_iff hden_ne]
  calc (Real.sqrt 2 - 1) * (Real.sqrt 2 / Real.sqrt 3 + 1 / Real.sqrt 3)
      = ((Real.sqrt 2) ^ 2 - 1) / Real.sqrt 3 := by ring
    _ = 1 / Real.sqrt 3 := by rw [hs2_sq]; norm_num

/-! ### $\beta$-Diophantine irrationals -/

/-- A real number $r$ is $\beta$-Diophantine with constant $C > 0$ if $r$ is irrational and every
rational $p / q$ with $q \in \mathbb{N}$, $0 < q$, satisfies $|r - p / q| \ge C / q^{2 + \beta}$. -/
def IsBetaDiophantineWith (C β r : ℝ) : Prop :=
  Irrational r ∧ 0 < C ∧ ∀ (p : ℤ) (q : ℕ), 0 < q → C / (q : ℝ) ^ (2 + β) ≤ |r - (p : ℝ) / q|

/-- Definitional equality for `Papers.arxiv_2210_13384.IsBetaDiophantineWith`. -/
lemma isBetaDiophantineWith_def (C β r : ℝ) :
    IsBetaDiophantineWith C β r =
      (Irrational r ∧ 0 < C ∧
        ∀ (p : ℤ) (q : ℕ), 0 < q → C / (q : ℝ) ^ (2 + β) ≤ |r - (p : ℝ) / q|) := rfl

/-- Unfolding characterization of `Papers.arxiv_2210_13384.IsBetaDiophantineWith`. -/
@[simp, grind =]
lemma isBetaDiophantineWith_iff {C β r : ℝ} :
    IsBetaDiophantineWith C β r ↔
      Irrational r ∧ 0 < C ∧
        ∀ (p : ℤ) (q : ℕ), 0 < q → C / (q : ℝ) ^ (2 + β) ≤ |r - (p : ℝ) / q| := Iff.rfl

/-- A real number $r$ is $\beta$-Diophantine if there exists $C > 0$ such that
`IsBetaDiophantineWith C β r`. -/
def IsBetaDiophantine (β r : ℝ) : Prop :=
  ∃ C, IsBetaDiophantineWith C β r

/-- Definitional equality for `Papers.arxiv_2210_13384.IsBetaDiophantine`. -/
lemma isBetaDiophantine_def (β r : ℝ) :
    IsBetaDiophantine β r = ∃ C, IsBetaDiophantineWith C β r := rfl

/-- Unfolding characterization of `Papers.arxiv_2210_13384.IsBetaDiophantine`. -/
@[simp, grind =]
lemma isBetaDiophantine_iff {β r : ℝ} :
    IsBetaDiophantine β r ↔ ∃ C, IsBetaDiophantineWith C β r := Iff.rfl

/-- Any real number satisfying `IsBetaDiophantineWith C β r` is irrational. -/
lemma IsBetaDiophantineWith.irrational {C β r : ℝ} (h : IsBetaDiophantineWith C β r) :
    Irrational r := h.1

/-- The constant $C$ in `IsBetaDiophantineWith C β r` is positive. -/
lemma IsBetaDiophantineWith.pos {C β r : ℝ} (h : IsBetaDiophantineWith C β r) : 0 < C := h.2.1

/-- Any real number satisfying `IsBetaDiophantine β r` is irrational. -/
lemma IsBetaDiophantine.irrational {β r : ℝ} (h : IsBetaDiophantine β r) : Irrational r :=
  h.elim fun _ hC ↦ hC.irrational

/-- Decreasing the constant $C$ preserves `IsBetaDiophantineWith C β r`. -/
lemma IsBetaDiophantineWith.mono_const {C₁ C₂ β r : ℝ} (h : IsBetaDiophantineWith C₂ β r)
    (hC₁ : 0 < C₁) (hC : C₁ ≤ C₂) : IsBetaDiophantineWith C₁ β r := by
  refine ⟨h.1, hC₁, fun p q hq ↦ ?_⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  exact (div_le_div_of_nonneg_right hC (Real.rpow_pos_of_pos hq_pos _).le).trans (h.2.2 p q hq)

/-- Increasing the exponent $\beta$ preserves `IsBetaDiophantineWith C β r`. -/
lemma IsBetaDiophantineWith.mono_exponent {C β₁ β₂ r : ℝ} (h : IsBetaDiophantineWith C β₁ r)
    (hβ : β₁ ≤ β₂) : IsBetaDiophantineWith C β₂ r := by
  refine ⟨h.1, h.2.1, fun p q hq ↦ ?_⟩
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hpow : (q : ℝ) ^ (2 + β₁) ≤ (q : ℝ) ^ (2 + β₂) :=
    Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
  exact (div_le_div_of_nonneg_left h.2.1.le (Real.rpow_pos_of_pos hq_pos _) hpow).trans
    (h.2.2 p q hq)

/-- Increasing the exponent $\beta$ preserves `IsBetaDiophantine β r`. -/
lemma IsBetaDiophantine.mono {β₁ β₂ r : ℝ} (h : IsBetaDiophantine β₁ r) (hβ : β₁ ≤ β₂) :
    IsBetaDiophantine β₂ r :=
  h.elim fun C hC ↦ ⟨C, hC.mono_exponent hβ⟩

/-- By Dirichlet's approximation theorem, every real number satisfying `IsBetaDiophantineWith C β r`
automatically satisfies $0 \le \beta$. -/
theorem IsBetaDiophantineWith.nonneg_beta {C β r : ℝ} (h : IsBetaDiophantineWith C β r) :
    0 ≤ β := by
  by_contra! hβ
  have hneg : 0 < -β := neg_pos.mpr hβ
  have hfreq : ∃ᶠ q : ℕ in atTop, 0 < q ∧ (q : ℝ) * |(q : ℝ) * r - round ((q : ℝ) * r)| ≤ 1 :=
    Nat.frequently_atTop_iff_infinite.mpr (Real.infinite_setOf_mul_abs_mul_sub_round_le_one r)
  have hev : ∀ᶠ q : ℕ in atTop, (q : ℝ) ^ β < C := by
    have hlim : Tendsto (fun q : ℕ ↦ (q : ℝ) ^ β) atTop (nhds 0) := by
      simpa [Function.comp_def, neg_neg] using
        (tendsto_rpow_neg_atTop hneg).comp tendsto_natCast_atTop_atTop
    exact hlim.eventually (gt_mem_nhds h.pos)
  obtain ⟨q, hqC, hq_pos, hq_dir⟩ := (hev.and_frequently hfreq).exists
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  set p : ℤ := round ((q : ℝ) * r)
  have happrox : |r - (p : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
    have heq : |(q : ℝ) * r - (p : ℝ)| = (q : ℝ) * |r - (p : ℝ) / q| := by
      calc |(q : ℝ) * r - (p : ℝ)|
          = |(q : ℝ) * (r - (p : ℝ) / q)| := by congr 1; field_simp [hqR.ne']
        _ = |(q : ℝ)| * |r - (p : ℝ) / q| := abs_mul _ _
        _ = (q : ℝ) * |r - (p : ℝ) / q| := by rw [abs_of_pos hqR]
    rw [heq, ← mul_assoc, ← sq] at hq_dir
    rw [le_div_iff₀ (sq_pos_of_pos hqR)]
    linarith
  have hlow := h.2.2 p q hq_pos
  have hle : C / (q : ℝ) ^ (2 + β) ≤ 1 / (q : ℝ) ^ 2 := hlow.trans happrox
  have hmul : C ≤ (q : ℝ) ^ β := by
    have hpow_pos : 0 < (q : ℝ) ^ (2 + β) := Real.rpow_pos_of_pos hqR _
    rw [div_le_div_iff₀ hpow_pos (sq_pos_of_pos hqR), one_mul] at hle
    have hsplit : (q : ℝ) ^ (2 + β) = (q : ℝ) ^ (2 : ℝ) * (q : ℝ) ^ β :=
      Real.rpow_add hqR 2 β
    rw [hsplit, Real.rpow_two, mul_comm C] at hle
    exact le_of_mul_le_mul_left hle (sq_pos_of_pos hqR)
  linarith

/-- By Dirichlet's approximation theorem, every $\beta$-Diophantine number automatically satisfies
$0 \le \beta$. -/
theorem IsBetaDiophantine.nonneg_beta {β r : ℝ} (h : IsBetaDiophantine β r) : 0 ≤ β :=
  h.elim fun _ hC ↦ hC.nonneg_beta

/-- Exact bridge between `IsBetaDiophantineWith C β r` and `Real.IsDiophantineWith C (1 + β) r`.
Both predicates automatically force $0 \le \beta$ (equivalently $1 \le 1 + \beta$). -/
theorem isBetaDiophantineWith_iff_realIsDiophantineWith (C β r : ℝ) :
    IsBetaDiophantineWith C β r ↔ Real.IsDiophantineWith C (1 + β) r := by
  constructor
  · intro h
    have hβ : 0 ≤ β := h.nonneg_beta
    refine Real.isDiophantineWith_iff_natCast.mpr ⟨h.pos, by linarith, fun q hq ↦ ?_⟩
    have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    obtain ⟨p, hp⟩ := Real.exists_int_distInt_eq ((q : ℝ) * r)
    have hlow := h.2.2 p q hq
    have hmul : (q : ℝ) * (C / (q : ℝ) ^ (2 + β)) = C / (q : ℝ) ^ (1 + β) := by
      rw [show (2 + β : ℝ) = (1 + β) + 1 by ring, Real.rpow_add_one hqR.ne']
      field_simp [hqR.ne']
    have hdist : (q : ℝ) * |r - (p : ℝ) / q| = Real.distInt ((q : ℝ) * r) := by
      rw [hp]
      calc (q : ℝ) * |r - (p : ℝ) / q|
          = |(q : ℝ)| * |r - (p : ℝ) / q| := by rw [abs_of_pos hqR]
        _ = |(q : ℝ) * (r - (p : ℝ) / q)| := (abs_mul _ _).symm
        _ = |(q : ℝ) * r - (p : ℝ)| := by congr 1; field_simp [hqR.ne']
    rw [← hmul, ← hdist]
    exact mul_le_mul_of_nonneg_left hlow hqR.le
  · intro h
    have hirr : Irrational r := h.irrational
    obtain ⟨hC, hτ, hnat⟩ := Real.isDiophantineWith_iff_natCast.mp h
    refine ⟨hirr, hC, fun p q hq ↦ ?_⟩
    have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have hlow : C / (q : ℝ) ^ (1 + β) ≤ |(q : ℝ) * r - (p : ℝ)| :=
      (hnat q hq).trans (Real.distInt_le_abs_sub_int _ p)
    have heq : |(q : ℝ) * r - (p : ℝ)| = (q : ℝ) * |r - (p : ℝ) / q| := by
      calc |(q : ℝ) * r - (p : ℝ)|
          = |(q : ℝ) * (r - (p : ℝ) / q)| := by congr 1; field_simp [hqR.ne']
        _ = |(q : ℝ)| * |r - (p : ℝ) / q| := abs_mul _ _
        _ = (q : ℝ) * |r - (p : ℝ) / q| := by rw [abs_of_pos hqR]
    rw [heq, ← div_le_iff₀' hqR, div_div, ← Real.rpow_add_one hqR.ne',
      show (1 + β : ℝ) + 1 = 2 + β by ring] at hlow
    exact hlow

/-- Existential bridge between `IsBetaDiophantine β r` and
`Real.IsDiophantineWith C (1 + β) r`. -/
theorem isBetaDiophantine_iff_exists_realIsDiophantineWith (β r : ℝ) :
    IsBetaDiophantine β r ↔ ∃ C, Real.IsDiophantineWith C (1 + β) r := by
  simp only [isBetaDiophantine_iff, isBetaDiophantineWith_iff_realIsDiophantineWith]

/-- Equivalence between $0$-Diophantine irrationals and badly approximable numbers. -/
theorem isBetaDiophantine_zero_iff_badlyApproximable {r : ℝ} :
    IsBetaDiophantine 0 r ↔ TauCeti.BadlyApproximable r := by
  rw [isBetaDiophantine_iff, TauCeti.badlyApproximable_iff_forall_ratCast]
  constructor
  · rintro ⟨C, _, hC, h⟩
    refine ⟨C, hC, fun x ↦ ?_⟩
    simpa [Rat.cast_def] using h x.num x.den x.den_pos
  · rintro ⟨C, hC, h⟩
    have hirr : Irrational r := by
      rintro ⟨x, rfl⟩
      have hx := h x
      simp only [sub_self, abs_zero] at hx
      linarith [show 0 < C / (x.den : ℝ) ^ 2 by positivity]
    refine ⟨C, hirr, hC, fun p q hq ↦ ?_⟩
    set x : ℚ := (p : ℚ) / (q : ℚ)
    have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have hden_le : x.den ≤ q := by
      have hdvd := Rat.den_dvd p q
      rw [Rat.divInt_eq_div] at hdvd
      exact Nat.le_of_dvd hq (Int.natCast_dvd_natCast.mp hdvd)
    have hden_pos : (0 : ℝ) < (x.den : ℝ) := Nat.cast_pos.mpr x.den_pos
    have hpow : (x.den : ℝ) ^ 2 ≤ (q : ℝ) ^ (2 + (0 : ℝ)) := by
      rw [add_zero, Real.rpow_two]
      exact pow_le_pow_left₀ hden_pos.le (by exact_mod_cast hden_le) 2
    calc C / (q : ℝ) ^ (2 + (0 : ℝ))
        ≤ C / (x.den : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left hC.le (sq_pos_of_pos hden_pos) hpow
      _ ≤ |r - (x : ℝ)| := h x
      _ = |r - (p : ℝ) / q| := by push_cast [x]; rfl

/-- Every irrational of type $1$ is $\beta$-Diophantine for every $\beta > 0$. -/
theorem isBetaDiophantine_of_isIrrationalOfType_one {β r : ℝ} (hβ : 0 < β)
    (hr : Real.IsIrrationalOfType r 1) : IsBetaDiophantine β r := by
  have hirr : Irrational r := hr.irrational
  have hbound : Real.HasIrrationalityExponentBound r 2 := by
    simpa [one_add_one_eq_two] using hr.hasIrrationalityExponentBound
  obtain ⟨Q₀, _, hQ₀⟩ := (Real.hasIrrationalityExponentBound_iff r 2).mp hbound β hβ
  let S : Finset ℕ := Finset.Icc 1 ⌊Q₀⌋₊
  let a : ℕ → ℝ := fun q ↦ min 1 ((q : ℝ) ^ (1 + β) * Real.distInt ((q : ℝ) * r))
  have ha_pos : ∀ q ∈ S, 0 < a q := fun q hq ↦ by
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hdist_pos : 0 < Real.distInt ((q : ℝ) * r) := by
      refine (Real.distInt_nonneg _).lt_of_ne' fun h0 ↦ ?_
      obtain ⟨m, hm⟩ := Real.distInt_eq_zero_iff.mp h0
      exact hirr.ne_rat ((m : ℚ) / (q : ℚ)) <| by
        push_cast; exact (eq_div_iff hqR.ne').mpr (by linarith)
    exact lt_min zero_lt_one (mul_pos (Real.rpow_pos_of_pos hqR _) hdist_pos)
  have ha_le_one : ∀ q ∈ S, a q ≤ 1 := fun q _ ↦ min_le_left _ _
  let C : ℝ := ∏ q ∈ S, a q
  have hC_pos : 0 < C := Finset.prod_pos ha_pos
  have hC_le_one : C ≤ 1 := Finset.prod_le_one₀ (fun q hq ↦ (ha_pos q hq).le) ha_le_one
  refine ⟨C, hirr, hC_pos, fun p q hq ↦ ?_⟩
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  by_cases hqQ : Q₀ ≤ (q : ℝ)
  · have hne : (p : ℝ) / (q : ℤ) ≠ r := fun heq ↦
      hirr.ne_rat ((p : ℚ) / (q : ℚ)) (by push_cast; exact heq.symm)
    have hlt := hQ₀ p (q : ℤ) (by exact_mod_cast hqQ) hne
    rw [Int.cast_natCast, show -(2 : ℝ) - β = -(2 + β) by ring, Real.rpow_neg hqR.le,
      ← one_div] at hlt
    exact (div_le_div_of_nonneg_right hC_le_one (Real.rpow_pos_of_pos hqR _).le).trans hlt.le
  · push Not at hqQ
    have hq_mem : q ∈ S := Finset.mem_Icc.mpr ⟨hq, Nat.le_floor hqQ.le⟩
    have hC_le_aq : C ≤ a q := by
      dsimp [C]
      rw [← Finset.mul_prod_erase S a hq_mem]
      exact mul_le_of_le_one_right (ha_pos q hq_mem).le
        (Finset.prod_le_one₀ (fun k hk ↦ (ha_pos k (Finset.mem_of_mem_erase hk)).le)
          (fun k hk ↦ ha_le_one k (Finset.mem_of_mem_erase hk)))
    have hC_le_dist : C ≤ (q : ℝ) ^ (1 + β) * Real.distInt ((q : ℝ) * r) :=
      hC_le_aq.trans (min_le_right _ _)
    have hdist_le : Real.distInt ((q : ℝ) * r) ≤ (q : ℝ) * |r - (p : ℝ) / q| := by
      calc Real.distInt ((q : ℝ) * r)
          ≤ |(q : ℝ) * r - (p : ℝ)| := Real.distInt_le_abs_sub_int _ p
        _ = |(q : ℝ) * (r - (p : ℝ) / q)| := by congr 1; field_simp [hqR.ne']
        _ = |(q : ℝ)| * |r - (p : ℝ) / q| := abs_mul _ _
        _ = (q : ℝ) * |r - (p : ℝ) / q| := by rw [abs_of_pos hqR]
    have hpow_split : (q : ℝ) ^ (2 + β) = (q : ℝ) ^ (1 + β) * (q : ℝ) := by
      rw [show (2 + β : ℝ) = (1 + β) + 1 by ring, Real.rpow_add_one hqR.ne']
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hqR _), hpow_split, mul_comm (|r - (p : ℝ) / q|),
      mul_assoc]
    exact hC_le_dist.trans (mul_le_mul_of_nonneg_left hdist_le (Real.rpow_nonneg hqR.le _))

/-- For every $\beta > 0$, Lebesgue-almost every real number is $\beta$-Diophantine. -/
theorem ae_isBetaDiophantine {β : ℝ} (hβ : 0 < β) : ∀ᵐ r : ℝ, IsBetaDiophantine β r := by
  filter_upwards [Real.ae_isIrrationalOfType_one] with r hr
  exact isBetaDiophantine_of_isIrrationalOfType_one hβ hr

private noncomputable def invSquareRotNumber (r : ℝ) : ℝ :=
  r / Real.sqrt (r ^ 2 + (1 - r) ^ 2)

private lemma invSquareRotNumber_den_sq_pos (r : ℝ) : 0 < r ^ 2 + (1 - r) ^ 2 := by
  by_cases hr : r = 0
  · subst hr; norm_num
  · positivity

private lemma invSquareRotNumber_squareRotNumber {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    invSquareRotNumber (squareRotNumber lam) = lam := by
  have h0 : 0 < lam := hlam.1
  have h1 : lam < 1 := hlam.2
  set S : ℝ := Real.sqrt (1 - lam ^ 2)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (one_sub_sq_pos h0.le h1)
  have hSlam_pos : 0 < S + lam := add_pos hS_pos h0
  have hS_sq : S ^ 2 = 1 - lam ^ 2 := Real.sq_sqrt (one_sub_sq_pos h0.le h1).le
  have hr : squareRotNumber lam = lam / (S + lam) := rfl
  have h1r : 1 - squareRotNumber lam = S / (S + lam) := by
    rw [hr, one_sub_div hSlam_pos.ne', add_sub_cancel_right]
  have hsum_sq :
      (squareRotNumber lam) ^ 2 + (1 - squareRotNumber lam) ^ 2 = (1 / (S + lam)) ^ 2 := by
    rw [h1r, hr, div_pow, div_pow, ← add_div, hS_sq, add_sub_cancel, one_div_pow]
  rw [invSquareRotNumber, hsum_sq, Real.sqrt_sq (one_div_pos.mpr hSlam_pos).le, hr,
    div_div_div_cancel_right₀ hSlam_pos.ne', div_one]

private lemma differentiableOn_invSquareRotNumber :
    DifferentiableOn ℝ invSquareRotNumber (Set.Ioo 0 1) := by
  intro r _
  have hpoly : DifferentiableAt ℝ (fun x : ℝ ↦ x ^ 2 + (1 - x) ^ 2) r :=
    (differentiableAt_id.pow 2).add ((differentiableAt_const 1 |>.sub differentiableAt_id).pow 2)
  have hden_ne : r ^ 2 + (1 - r) ^ 2 ≠ 0 := (invSquareRotNumber_den_sq_pos r).ne'
  have hsqrt : DifferentiableAt ℝ (fun x : ℝ ↦ Real.sqrt (x ^ 2 + (1 - x) ^ 2)) r :=
    DifferentiableAt.sqrt hpoly hden_ne
  have hsqrt_ne : Real.sqrt (r ^ 2 + (1 - r) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (invSquareRotNumber_den_sq_pos r)).ne'
  exact (differentiableAt_id.div hsqrt hsqrt_ne).differentiableWithinAt

/-- For every $\beta > 0$, for Lebesgue-almost every frequency parameter $\lambda \in (0, 1)$,
the square rotation number $r(\lambda)$ is $\beta$-Diophantine. -/
theorem ae_isBetaDiophantine_squareRotNumber {β : ℝ} (hβ : 0 < β) :
    ∀ᵐ lam : ℝ ∂(MeasureTheory.volume.restrict (Set.Ioo 0 1)),
      IsBetaDiophantine β (squareRotNumber lam) := by
  rw [ae_restrict_iff' measurableSet_Ioo, ae_iff]
  set S : Set ℝ := {r : ℝ | ¬ IsBetaDiophantine β r}
  have hS_null : volume S = 0 := ae_iff.mp (ae_isBetaDiophantine hβ)
  have himg_null : volume (invSquareRotNumber '' (S ∩ Set.Ioo 0 1)) = 0 :=
    MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (differentiableOn_invSquareRotNumber.mono Set.inter_subset_right)
      (measure_mono_null Set.inter_subset_left hS_null)
  have hsub :
      {lam : ℝ | ¬ (lam ∈ Set.Ioo 0 1 → IsBetaDiophantine β (squareRotNumber lam))} ⊆
        invSquareRotNumber '' (S ∩ Set.Ioo 0 1) := by
    intro lam hlam
    simp only [Set.mem_ofPred_eq, Classical.not_imp] at hlam
    exact ⟨squareRotNumber lam, ⟨hlam.2, squareRotNumber_mem_Ioo hlam.1.1 hlam.1.2⟩,
      invSquareRotNumber_squareRotNumber hlam.1⟩
  exact measure_mono_null hsub himg_null

/-- Concrete positive witness with explicit constant: $\sqrt{2} - 1$ is $\beta$-Diophantine with
constant $2 / 7$ for every $\beta \ge 0$. -/
theorem isBetaDiophantineWith_sqrt_two_sub_one {β : ℝ} (hβ : 0 ≤ β) :
    IsBetaDiophantineWith (2 / 7) β (Real.sqrt 2 - 1) :=
  (isBetaDiophantineWith_iff_realIsDiophantineWith (2 / 7) β (Real.sqrt 2 - 1)).mpr
    (Real.isDiophantineWith_sqrt_two_sub_one (by linarith))

/-- Concrete positive witness via bad approximability: $\sqrt{2} - 1$ is $\beta$-Diophantine for
every $\beta \ge 0$. -/
theorem isBetaDiophantine_sqrt_two_sub_one {β : ℝ} (hβ : 0 ≤ β) :
    IsBetaDiophantine β (Real.sqrt 2 - 1) := by
  have hbad : TauCeti.BadlyApproximable (Real.sqrt 2 - 1) := by
    simpa [sub_eq_add_neg] using TauCeti.badlyApproximable_sqrt_two.add_ratCast (-1)
  exact (isBetaDiophantine_zero_iff_badlyApproximable.mpr hbad).mono hβ

/-- Existence of a frequency parameter $\lambda \in (0, 1)$ whose square rotation number
$r(\lambda)$ is $\beta$-Diophantine for any given $\beta \ge 0$. -/
theorem exists_lambda_isBetaDiophantine {β : ℝ} (hβ : 0 ≤ β) :
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ IsBetaDiophantine β (squareRotNumber lam) := by
  have hs3_gt : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  refine ⟨1 / Real.sqrt 3, by positivity, (div_lt_one (by positivity)).mpr hs3_gt, ?_⟩
  rw [squareRotNumber_one_div_sqrt_three]
  exact isBetaDiophantine_sqrt_two_sub_one hβ

/-- No $\beta$-Diophantine number is a Liouville number. -/
theorem IsBetaDiophantine.not_liouville {β r : ℝ} (h : IsBetaDiophantine β r) :
    ¬ Liouville r := by
  rintro hL
  obtain ⟨C, hC⟩ := h
  have hC_pos : 0 < C := hC.pos
  have hβ : 0 ≤ β := hC.nonneg_beta
  obtain ⟨m, hm⟩ := exists_nat_ge (2 + β)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / C) one_lt_two
  obtain ⟨a, b, hb1, _, happrox⟩ := hL (m + k)
  lift b to ℕ using (by omega)
  have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
  have hpow_m : (b : ℝ) ^ (2 + β) ≤ (b : ℝ) ^ m := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hm
  have hpow_k : 1 / C < (b : ℝ) ^ k :=
    hk.trans_le (pow_le_pow_left₀ zero_le_two hb2 k)
  have hprod : (b : ℝ) ^ (2 + β) * (1 / C) < (b : ℝ) ^ (m + k) := by
    rw [pow_add]
    calc (b : ℝ) ^ (2 + β) * (1 / C)
        < (b : ℝ) ^ (2 + β) * (b : ℝ) ^ k :=
          mul_lt_mul_of_pos_left hpow_k (Real.rpow_pos_of_pos hb_pos _)
      _ ≤ (b : ℝ) ^ m * (b : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hpow_m (by positivity)
  have hlt : 1 / (b : ℝ) ^ (m + k) < C / (b : ℝ) ^ (2 + β) := by
    rw [div_lt_div_iff₀ (pow_pos hb_pos _) (Real.rpow_pos_of_pos hb_pos _), one_mul]
    calc (b : ℝ) ^ (2 + β)
        = (b : ℝ) ^ (2 + β) * (1 / C) * C := by field_simp [hC_pos.ne']
      _ < (b : ℝ) ^ (m + k) * C := mul_lt_mul_of_pos_right hprod hC_pos
      _ = C * (b : ℝ) ^ (m + k) := mul_comm _ _
  have hlow := hC.2.2 a b (by omega)
  push_cast at happrox
  linarith

/-- Negative witness on rationals: no rational number is $\beta$-Diophantine. -/
theorem not_isBetaDiophantine_ratCast (q : ℚ) (β : ℝ) : ¬ IsBetaDiophantine β (q : ℝ) :=
  fun h ↦ q.not_irrational h.irrational

/-- Negative witness on Liouville numbers: `liouvilleNumber 2` is not $\beta$-Diophantine. -/
theorem not_isBetaDiophantine_liouvilleNumber (β : ℝ) :
    ¬ IsBetaDiophantine β (liouvilleNumber 2) :=
  fun h ↦ h.not_liouville (by simpa using liouville_liouvilleNumber (m := 2) le_rfl)

/-- Negative witness for negative exponents: no real number is $\beta$-Diophantine when
$\beta < 0$. -/
theorem not_isBetaDiophantine_of_lt_zero {β : ℝ} (hβ : β < 0) (r : ℝ) :
    ¬ IsBetaDiophantine β r :=
  fun h ↦ not_lt_of_ge h.nonneg_beta hβ

/-! ### Poincaré symbol and small-divisor bounds -/

/-- The Poincaré symbol $-k_2^2 + k_1^2 \lambda^2 + k_2^2 \lambda^2$ in Fourier variables
$(k_1, k_2) \in \mathbb{Z}^2$. -/
def poincareSymbol (lam : ℝ) (k₁ k₂ : ℤ) : ℝ :=
  -(k₂ : ℝ) ^ 2 + (k₁ : ℝ) ^ 2 * lam ^ 2 + (k₂ : ℝ) ^ 2 * lam ^ 2

/-- Definitional formula for `Papers.arxiv_2210_13384.poincareSymbol`. -/
lemma poincareSymbol_def (lam : ℝ) (k₁ k₂ : ℤ) :
    poincareSymbol lam k₁ k₂ = -(k₂ : ℝ) ^ 2 + (k₁ : ℝ) ^ 2 * lam ^ 2 + (k₂ : ℝ) ^ 2 * lam ^ 2 :=
  rfl

/-- Symmetry under negation of the first mode $k_1$. -/
@[simp, grind =]
lemma poincareSymbol_neg_left (lam : ℝ) (k₁ k₂ : ℤ) :
    poincareSymbol lam (-k₁) k₂ = poincareSymbol lam k₁ k₂ := by
  simp [poincareSymbol]

/-- Symmetry under negation of the second mode $k_2$. -/
@[simp, grind =]
lemma poincareSymbol_neg_right (lam : ℝ) (k₁ k₂ : ℤ) :
    poincareSymbol lam k₁ (-k₂) = poincareSymbol lam k₁ k₂ := by
  simp [poincareSymbol]

/-- Evaluation of `poincareSymbol` along the axis $k_2 = 0$. -/
@[simp, grind =]
lemma poincareSymbol_zero_right (lam : ℝ) (k₁ : ℤ) :
    poincareSymbol lam k₁ 0 = lam ^ 2 * (k₁ : ℝ) ^ 2 := by
  simp [poincareSymbol]; ring

/-- Evaluation of `poincareSymbol` along the axis $k_1 = 0$. -/
@[simp, grind =]
lemma poincareSymbol_zero_left (lam : ℝ) (k₂ : ℤ) :
    poincareSymbol lam 0 k₂ = -((1 - lam ^ 2) * (k₂ : ℝ) ^ 2) := by
  simp [poincareSymbol]; ring

/-- Difference-of-squares factorization of `Papers.arxiv_2210_13384.poincareSymbol` for
$0 \le \lambda \le 1$. -/
theorem poincareSymbol_factor {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (k₁ k₂ : ℤ) :
    poincareSymbol lam k₁ k₂ =
      ((|k₁| : ℝ) * lam - (|k₂| : ℝ) * Real.sqrt (1 - lam ^ 2)) *
        ((|k₁| : ℝ) * lam + (|k₂| : ℝ) * Real.sqrt (1 - lam ^ 2)) := by
  have hsq_nonneg : 0 ≤ 1 - lam ^ 2 := by nlinarith
  have hk₁ : |(k₁ : ℝ)| ^ 2 = (k₁ : ℝ) ^ 2 := sq_abs (k₁ : ℝ)
  have hk₂ : |(k₂ : ℝ)| ^ 2 = (k₂ : ℝ) ^ 2 := sq_abs (k₂ : ℝ)
  rw [poincareSymbol_def]
  calc -(k₂ : ℝ) ^ 2 + (k₁ : ℝ) ^ 2 * lam ^ 2 + (k₂ : ℝ) ^ 2 * lam ^ 2
      = (k₁ : ℝ) ^ 2 * lam ^ 2 - (k₂ : ℝ) ^ 2 * (1 - lam ^ 2) := by ring
    _ = ((|k₁| : ℝ) * lam) ^ 2 - ((|k₂| : ℝ) * Real.sqrt (1 - lam ^ 2)) ^ 2 := by
        rw [mul_pow, mul_pow, hk₁, hk₂, Real.sq_sqrt hsq_nonneg]
    _ = ((|k₁| : ℝ) * lam - (|k₂| : ℝ) * Real.sqrt (1 - lam ^ 2)) *
          ((|k₁| : ℝ) * lam + (|k₂| : ℝ) * Real.sqrt (1 - lam ^ 2)) := by ring

private lemma poincareSymbol_diff_lower_bound {lam C β : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (hD : IsBetaDiophantineWith C β (squareRotNumber lam)) {k₁ k₂ : ℤ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    C * (Real.sqrt (1 - lam ^ 2) + lam) / ((|k₁| : ℝ) + (|k₂| : ℝ)) ^ (1 + β) ≤
      |(|k₁| : ℝ) * lam - (|k₂| : ℝ) * Real.sqrt (1 - lam ^ 2)| := by
  set n₁ : ℕ := k₁.natAbs
  set n₂ : ℕ := k₂.natAbs
  have hn₁ : 1 ≤ n₁ := Int.natAbs_pos.mpr hk₁
  have hn₂ : 1 ≤ n₂ := Int.natAbs_pos.mpr hk₂
  have hsum_pos : 0 < n₁ + n₂ := by omega
  have hsumR : (0 : ℝ) < ((n₁ + n₂ : ℕ) : ℝ) := Nat.cast_pos.mpr hsum_pos
  have hk₁R : |(k₁ : ℝ)| = (n₁ : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hk₂R : |(k₂ : ℝ)| = (n₂ : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  set S : ℝ := Real.sqrt (1 - lam ^ 2)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (one_sub_sq_pos h0.le h1)
  have hSlam_pos : 0 < S + lam := add_pos hS_pos h0
  have hlow := hD.2.2 (n₂ : ℤ) (n₁ + n₂) hsum_pos
  have hdiff : squareRotNumber lam - ((n₂ : ℤ) : ℝ) / ((n₁ + n₂ : ℕ) : ℝ) =
      ((n₁ : ℝ) * lam - (n₂ : ℝ) * S) / (((n₁ + n₂ : ℕ) : ℝ) * (S + lam)) := by
    rw [squareRotNumber_def]
    push_cast
    field_simp [hsumR.ne', hSlam_pos.ne']
    ring
  rw [hdiff, abs_div, abs_of_pos (mul_pos hsumR hSlam_pos)] at hlow
  have hmul := mul_le_mul_of_nonneg_right hlow (mul_pos hsumR hSlam_pos).le
  rw [div_mul_cancel₀ _ (mul_pos hsumR hSlam_pos).ne'] at hmul
  rw [hk₁R, hk₂R, ← Nat.cast_add]
  have hpow_split : ((n₁ + n₂ : ℕ) : ℝ) ^ (2 + β) =
      ((n₁ + n₂ : ℕ) : ℝ) ^ (1 + β) * ((n₁ + n₂ : ℕ) : ℝ) := by
    rw [show (2 + β : ℝ) = (1 + β) + 1 by ring, Real.rpow_add_one hsumR.ne']
  calc C * (S + lam) / ((n₁ + n₂ : ℕ) : ℝ) ^ (1 + β)
      = C / ((n₁ + n₂ : ℕ) : ℝ) ^ (2 + β) * (((n₁ + n₂ : ℕ) : ℝ) * (S + lam)) := by
        rw [hpow_split]; field_simp [hsumR.ne']
    _ ≤ |(n₁ : ℝ) * lam - (n₂ : ℝ) * S| := hmul

private lemma abs_add_abs_le_sqrt_two_mul_norm {k₁ k₂ : ℤ} :
    (|k₁| : ℝ) + (|k₂| : ℝ) ≤ Real.sqrt 2 * Real.sqrt (1 + (k₁ : ℝ) ^ 2 + (k₂ : ℝ) ^ 2) := by
  have hk₁sq : |(k₁ : ℝ)| ^ 2 = (k₁ : ℝ) ^ 2 := sq_abs (k₁ : ℝ)
  have hk₂sq : |(k₂ : ℝ)| ^ 2 = (k₂ : ℝ) ^ 2 := sq_abs (k₂ : ℝ)
  have hle : ((|k₁| : ℝ) + (|k₂| : ℝ)) ^ 2 ≤ 2 * (1 + (k₁ : ℝ) ^ 2 + (k₂ : ℝ) ^ 2) := by
    have hdiff : 0 ≤ ((|k₁| : ℝ) - (|k₂| : ℝ)) ^ 2 := sq_nonneg _
    nlinarith [hk₁sq, hk₂sq]
  calc (|k₁| : ℝ) + (|k₂| : ℝ)
      = Real.sqrt (((|k₁| : ℝ) + (|k₂| : ℝ)) ^ 2) :=
        (Real.sqrt_sq (by positivity)).symm
    _ ≤ Real.sqrt (2 * (1 + (k₁ : ℝ) ^ 2 + (k₂ : ℝ) ^ 2)) :=
        Real.sqrt_le_sqrt hle
    _ = Real.sqrt 2 * Real.sqrt (1 + (k₁ : ℝ) ^ 2 + (k₂ : ℝ) ^ 2) :=
        Real.sqrt_mul zero_le_two _

private lemma sqrt_two_rpow (x : ℝ) : (Real.sqrt 2) ^ x = (2 : ℝ) ^ (x / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two]
  ring_nf

private lemma abs_inv_poincareSymbol_lt_of_lower_bound {lam C_eff p : ℝ} (hC : 0 < C_eff)
    (hp : 0 ≤ p) {k₁ k₂ : ℤ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hlow : C_eff / (|(k₁ : ℝ)| + |(k₂ : ℝ)|) ^ p < |poincareSymbol lam k₁ k₂|) :
    poincareSymbol lam k₁ k₂ ≠ 0 ∧
      |(poincareSymbol lam k₁ k₂)⁻¹| <
        (2 ^ (p / 2) / C_eff) * (Real.sqrt (1 + (k₁ : ℝ) ^ 2 + (k₂ : ℝ) ^ 2)) ^ p := by
  have hk₁1 : (1 : ℝ) ≤ |(k₁ : ℝ)| := by exact_mod_cast Int.one_le_abs hk₁
  have hk₂1 : (1 : ℝ) ≤ |(k₂ : ℝ)| := by exact_mod_cast Int.one_le_abs hk₂
  have hsum_pos : 0 < |(k₁ : ℝ)| + |(k₂ : ℝ)| := by linarith
  have hsym_pos : 0 < |poincareSymbol lam k₁ k₂| := lt_trans (by positivity) hlow
  refine ⟨abs_pos.mp hsym_pos, ?_⟩
  rw [abs_inv]
  have hinv : |poincareSymbol lam k₁ k₂|⁻¹ < (|(k₁ : ℝ)| + |(k₂ : ℝ)|) ^ p / C_eff := by
    rw [inv_lt_comm₀ hsym_pos (by positivity), inv_div]
    exact hlow
  have hnorm_pow : (|(k₁ : ℝ)| + |(k₂ : ℝ)|) ^ p ≤
      2 ^ (p / 2) * (Real.sqrt (1 + (k₁ : ℝ) ^ 2 + (k₂ : ℝ) ^ 2)) ^ p := by
    calc (|(k₁ : ℝ)| + |(k₂ : ℝ)|) ^ p
        ≤ (Real.sqrt 2 * Real.sqrt (1 + (k₁ : ℝ) ^ 2 + (k₂ : ℝ) ^ 2)) ^ p :=
          Real.rpow_le_rpow hsum_pos.le abs_add_abs_le_sqrt_two_mul_norm hp
      _ = (Real.sqrt 2) ^ p * (Real.sqrt (1 + (k₁ : ℝ) ^ 2 + (k₂ : ℝ) ^ 2)) ^ p :=
          Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = 2 ^ (p / 2) * (Real.sqrt (1 + (k₁ : ℝ) ^ 2 + (k₂ : ℝ) ^ 2)) ^ p := by
          rw [sqrt_two_rpow]
  calc |poincareSymbol lam k₁ k₂|⁻¹
      < (|(k₁ : ℝ)| + |(k₂ : ℝ)|) ^ p / C_eff := hinv
    _ ≤ (2 ^ (p / 2) * (Real.sqrt (1 + (k₁ : ℝ) ^ 2 + (k₂ : ℝ) ^ 2)) ^ p) / C_eff :=
        div_le_div_of_nonneg_right hnorm_pow hC.le
    _ = (2 ^ (p / 2) / C_eff) * (Real.sqrt (1 + (k₁ : ℝ) ^ 2 + (k₂ : ℝ) ^ 2)) ^ p := by ring

/-- Explicit small-divisor bound on `(poincareSymbol lam k₁ k₂)⁻¹` when `squareRotNumber lam` is
$\beta$-Diophantine with constant $C > 0$ and $k_1, k_2 \ne 0$. -/
theorem inv_poincareSymbol_lt_of_isBetaDiophantineWith {lam C β : ℝ} (h0 : 0 < lam)
    (h1 : lam < 1) (hD : IsBetaDiophantineWith C β (squareRotNumber lam)) {k₁ k₂ : ℤ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    poincareSymbol lam k₁ k₂ ≠ 0 ∧
      |(poincareSymbol lam k₁ k₂)⁻¹| <
        (2 ^ ((1 + β) / 2) / C) * (Real.sqrt (1 + (k₁ : ℝ) ^ 2 + (k₂ : ℝ) ^ 2)) ^ (1 + β) := by
  have hC : 0 < C := hD.pos
  have hβ : 0 ≤ β := hD.nonneg_beta
  set S : ℝ := Real.sqrt (1 - lam ^ 2)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (one_sub_sq_pos h0.le h1)
  have h1lt : 1 < S + lam := one_lt_sqrt_one_sub_sq_add h0 h1
  have hk₁1 : (1 : ℝ) ≤ |(k₁ : ℝ)| := by exact_mod_cast Int.one_le_abs hk₁
  have hk₂1 : (1 : ℝ) ≤ |(k₂ : ℝ)| := by exact_mod_cast Int.one_le_abs hk₂
  have hdiff_lb := poincareSymbol_diff_lower_bound h0 h1 hD hk₁ hk₂
  have hplus_lb : S + lam ≤ |(k₁ : ℝ)| * lam + |(k₂ : ℝ)| * S := by
    have h1' : lam ≤ |(k₁ : ℝ)| * lam := le_mul_of_one_le_left h0.le hk₁1
    have h2' : S ≤ |(k₂ : ℝ)| * S := le_mul_of_one_le_left hS_pos.le hk₂1
    linarith
  have hplus_pos : 0 < |(k₁ : ℝ)| * lam + |(k₂ : ℝ)| * S := by linarith
  have hlow_strict :
      C / (|(k₁ : ℝ)| + |(k₂ : ℝ)|) ^ (1 + β) < |poincareSymbol lam k₁ k₂| := by
    rw [poincareSymbol_factor h0.le h1.le, abs_mul, abs_of_pos hplus_pos]
    have h1lt_sq : 1 < (S + lam) ^ 2 := by nlinarith
    have hC_lt : C / (|(k₁ : ℝ)| + |(k₂ : ℝ)|) ^ (1 + β) <
        C * (S + lam) ^ 2 / (|(k₁ : ℝ)| + |(k₂ : ℝ)|) ^ (1 + β) := by
      gcongr
      exact lt_mul_of_one_lt_right hC h1lt_sq
    refine hC_lt.trans_le ?_
    calc C * (S + lam) ^ 2 / (|(k₁ : ℝ)| + |(k₂ : ℝ)|) ^ (1 + β)
        = (C * (S + lam) / (|(k₁ : ℝ)| + |(k₂ : ℝ)|) ^ (1 + β)) * (S + lam) := by ring
      _ ≤ abs (|(k₁ : ℝ)| * lam - |(k₂ : ℝ)| * S) * (|(k₁ : ℝ)| * lam + |(k₂ : ℝ)| * S) :=
          mul_le_mul hdiff_lb hplus_lb (by linarith) (abs_nonneg _)
  exact abs_inv_poincareSymbol_lt_of_lower_bound hC (by linarith) hk₁ hk₂ hlow_strict

/-- Nonvanishing of `poincareSymbol lam k₁ k₂` for $0 < \lambda < 1$ and $k_1, k_2 \ne 0$ when
`squareRotNumber lam` is $\beta$-Diophantine. -/
theorem poincareSymbol_ne_zero_of_isBetaDiophantine {lam β : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (hD : IsBetaDiophantine β (squareRotNumber lam)) {k₁ k₂ : ℤ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) : poincareSymbol lam k₁ k₂ ≠ 0 := by
  obtain ⟨C, hDC⟩ := hD
  exact (inv_poincareSymbol_lt_of_isBetaDiophantineWith h0 h1 hDC hk₁ hk₂).1

/-- Existential-constant form of the small-divisor bound for
`Papers.arxiv_2210_13384.poincareSymbol`
when `squareRotNumber lam` is $\beta$-Diophantine. -/
theorem exists_const_inv_poincareSymbol_lt {lam β : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (hD : IsBetaDiophantine β (squareRotNumber lam)) :
    ∃ C' > 0, ∀ k₁ k₂ : ℤ, k₁ ≠ 0 → k₂ ≠ 0 →
      |(poincareSymbol lam k₁ k₂)⁻¹| <
        C' * (Real.sqrt (1 + (k₁ : ℝ) ^ 2 + (k₂ : ℝ) ^ 2)) ^ (1 + β) := by
  obtain ⟨C, hDC⟩ := hD
  refine ⟨2 ^ ((1 + β) / 2) / C, div_pos (Real.rpow_pos_of_pos zero_lt_two _) hDC.pos,
    fun k₁ k₂ hk₁ hk₂ ↦ (inv_poincareSymbol_lt_of_isBetaDiophantineWith h0 h1 hDC hk₁ hk₂).2⟩

/-- Sharper explicit exponent-$\beta$ bound on `(poincareSymbol lam k₁ k₂)⁻¹` obtained by
retaining the linear lower bound on `|k₁| * lam + |k₂| * √(1 - lam ^ 2)`. -/
theorem inv_poincareSymbol_sharp_lt_of_isBetaDiophantineWith {lam C β : ℝ} (h0 : 0 < lam)
    (h1 : lam < 1) (hD : IsBetaDiophantineWith C β (squareRotNumber lam)) {k₁ k₂ : ℤ}
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    poincareSymbol lam k₁ k₂ ≠ 0 ∧
      |(poincareSymbol lam k₁ k₂)⁻¹| <
        (2 ^ (β / 2) / (C * min lam (Real.sqrt (1 - lam ^ 2)))) *
          (Real.sqrt (1 + (k₁ : ℝ) ^ 2 + (k₂ : ℝ) ^ 2)) ^ β := by
  have hC : 0 < C := hD.pos
  have hβ : 0 ≤ β := hD.nonneg_beta
  set S : ℝ := Real.sqrt (1 - lam ^ 2)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (one_sub_sq_pos h0.le h1)
  have h1lt : 1 < S + lam := one_lt_sqrt_one_sub_sq_add h0 h1
  set m : ℝ := min lam S
  have hm_pos : 0 < m := lt_min h0 hS_pos
  have hsum_pos : 0 < |(k₁ : ℝ)| + |(k₂ : ℝ)| := by
    have hk₁1 : (1 : ℝ) ≤ |(k₁ : ℝ)| := by exact_mod_cast Int.one_le_abs hk₁
    have hk₂1 : (1 : ℝ) ≤ |(k₂ : ℝ)| := by exact_mod_cast Int.one_le_abs hk₂
    linarith
  have hdiff_lb := poincareSymbol_diff_lower_bound h0 h1 hD hk₁ hk₂
  have hplus_lb : m * (|(k₁ : ℝ)| + |(k₂ : ℝ)|) ≤ |(k₁ : ℝ)| * lam + |(k₂ : ℝ)| * S := by
    have h1' : |(k₁ : ℝ)| * m ≤ |(k₁ : ℝ)| * lam :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
    have h2' : |(k₂ : ℝ)| * m ≤ |(k₂ : ℝ)| * S :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    linarith
  have hplus_pos : 0 < |(k₁ : ℝ)| * lam + |(k₂ : ℝ)| * S :=
    lt_of_lt_of_le (mul_pos hm_pos hsum_pos) hplus_lb
  have hpow_split : (|(k₁ : ℝ)| + |(k₂ : ℝ)|) ^ (1 + β) =
      (|(k₁ : ℝ)| + |(k₂ : ℝ)|) ^ β * (|(k₁ : ℝ)| + |(k₂ : ℝ)|) := by
    rw [add_comm 1 β, Real.rpow_add_one hsum_pos.ne']
  have hlow_strict :
      (C * m) / (|(k₁ : ℝ)| + |(k₂ : ℝ)|) ^ β < |poincareSymbol lam k₁ k₂| := by
    rw [poincareSymbol_factor h0.le h1.le, abs_mul, abs_of_pos hplus_pos]
    have hCm_lt : (C * m) / (|(k₁ : ℝ)| + |(k₂ : ℝ)|) ^ β <
        (C * (S + lam) * m) / (|(k₁ : ℝ)| + |(k₂ : ℝ)|) ^ β := by
      gcongr
      exact lt_mul_of_one_lt_right hC h1lt
    refine hCm_lt.trans_le ?_
    calc (C * (S + lam) * m) / (|(k₁ : ℝ)| + |(k₂ : ℝ)|) ^ β
        = (C * (S + lam) / (|(k₁ : ℝ)| + |(k₂ : ℝ)|) ^ (1 + β)) *
            (m * (|(k₁ : ℝ)| + |(k₂ : ℝ)|)) := by
          rw [hpow_split]; field_simp [hsum_pos.ne']
      _ ≤ abs (|(k₁ : ℝ)| * lam - |(k₂ : ℝ)| * S) * (|(k₁ : ℝ)| * lam + |(k₂ : ℝ)| * S) :=
          mul_le_mul hdiff_lb hplus_lb (mul_pos hm_pos hsum_pos).le (abs_nonneg _)
  exact abs_inv_poincareSymbol_lt_of_lower_bound (mul_pos hC hm_pos) hβ hk₁ hk₂ hlow_strict

/-- Sharper existential-constant bound on `(poincareSymbol lam k₁ k₂)⁻¹` with exponent $\beta$
rather than $1 + \beta$. -/
theorem exists_const_inv_poincareSymbol_sharp_lt {lam β : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (hD : IsBetaDiophantine β (squareRotNumber lam)) :
    ∃ C'' > 0, ∀ k₁ k₂ : ℤ, k₁ ≠ 0 → k₂ ≠ 0 →
      |(poincareSymbol lam k₁ k₂)⁻¹| <
        C'' * (Real.sqrt (1 + (k₁ : ℝ) ^ 2 + (k₂ : ℝ) ^ 2)) ^ β := by
  obtain ⟨C, hDC⟩ := hD
  have hS_pos : 0 < Real.sqrt (1 - lam ^ 2) := Real.sqrt_pos.mpr (one_sub_sq_pos h0.le h1)
  have hm_pos : 0 < min lam (Real.sqrt (1 - lam ^ 2)) := lt_min h0 hS_pos
  refine ⟨2 ^ (β / 2) / (C * min lam (Real.sqrt (1 - lam ^ 2))),
    div_pos (Real.rpow_pos_of_pos zero_lt_two _) (mul_pos hDC.pos hm_pos),
    fun k₁ k₂ hk₁ hk₂ ↦ (inv_poincareSymbol_sharp_lt_of_isBetaDiophantineWith h0 h1 hDC hk₁ hk₂).2⟩

/-- Axis-mode bound for $k_2 = 0$, $k_1 \ne 0$: exact reciprocal evaluation and Sobolev-weight
upper bound. -/
theorem poincareSymbol_axis_fst {lam β : ℝ} (h0 : 0 < lam) (hβ : 0 ≤ β) {k₁ : ℤ}
    (hk₁ : k₁ ≠ 0) :
    |(poincareSymbol lam k₁ 0)⁻¹| = (lam ^ 2 * (k₁ : ℝ) ^ 2)⁻¹ ∧
      |(poincareSymbol lam k₁ 0)⁻¹| ≤
        (lam ^ 2)⁻¹ * (1 + (k₁ : ℝ) ^ 2 + (0 : ℝ) ^ 2) ^ ((1 + β) / 2) := by
  have heq : |(poincareSymbol lam k₁ 0)⁻¹| = (lam ^ 2 * (k₁ : ℝ) ^ 2)⁻¹ := by
    rw [poincareSymbol_zero_right, abs_inv, abs_of_nonneg (by positivity)]
  refine ⟨heq, ?_⟩
  rw [heq]
  have hk₁sq : (1 : ℝ) ≤ (k₁ : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ |(k₁ : ℝ)| := by exact_mod_cast Int.one_le_abs hk₁
    nlinarith [sq_abs (k₁ : ℝ)]
  have hinv_le : (lam ^ 2 * (k₁ : ℝ) ^ 2)⁻¹ ≤ (lam ^ 2)⁻¹ := by
    rw [inv_le_inv₀ (mul_pos (sq_pos_of_pos h0) (by linarith)) (sq_pos_of_pos h0)]
    exact le_mul_of_one_le_right (sq_nonneg _) hk₁sq
  have hweight : (1 : ℝ) ≤ (1 + (k₁ : ℝ) ^ 2 + (0 : ℝ) ^ 2) ^ ((1 + β) / 2) :=
    Real.one_le_rpow (by linarith) (by linarith)
  exact hinv_le.trans (le_mul_of_one_le_right (by positivity) hweight)

/-- Axis-mode bound for $k_1 = 0$, $k_2 \ne 0$: exact reciprocal evaluation and Sobolev-weight
upper bound. -/
theorem poincareSymbol_axis_snd {lam β : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) (hβ : 0 ≤ β)
    {k₂ : ℤ} (hk₂ : k₂ ≠ 0) :
    |(poincareSymbol lam 0 k₂)⁻¹| = ((1 - lam ^ 2) * (k₂ : ℝ) ^ 2)⁻¹ ∧
      |(poincareSymbol lam 0 k₂)⁻¹| ≤
        (1 - lam ^ 2)⁻¹ * (1 + (0 : ℝ) ^ 2 + (k₂ : ℝ) ^ 2) ^ ((1 + β) / 2) := by
  have h1lam : 0 < 1 - lam ^ 2 := one_sub_sq_pos h0 h1
  have heq : |(poincareSymbol lam 0 k₂)⁻¹| = ((1 - lam ^ 2) * (k₂ : ℝ) ^ 2)⁻¹ := by
    rw [poincareSymbol_zero_left, inv_neg, abs_neg, abs_inv,
      abs_of_nonneg (mul_nonneg h1lam.le (sq_nonneg _))]
  refine ⟨heq, ?_⟩
  rw [heq]
  have hk₂sq : (1 : ℝ) ≤ (k₂ : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ |(k₂ : ℝ)| := by exact_mod_cast Int.one_le_abs hk₂
    nlinarith [sq_abs (k₂ : ℝ)]
  have hinv_le : ((1 - lam ^ 2) * (k₂ : ℝ) ^ 2)⁻¹ ≤ (1 - lam ^ 2)⁻¹ := by
    rw [inv_le_inv₀ (mul_pos h1lam (by linarith)) h1lam]
    exact le_mul_of_one_le_right h1lam.le hk₂sq
  have hweight : (1 : ℝ) ≤ (1 + (0 : ℝ) ^ 2 + (k₂ : ℝ) ^ 2) ^ ((1 + β) / 2) :=
    Real.one_le_rpow (by linarith) (by linarith)
  exact hinv_le.trans (le_mul_of_one_le_right (by positivity) hweight)

/-- Counterexample showing that reusing the Diophantine constant $C$ verbatim as the upper-bound
constant in the small-divisor estimate is false: for $\lambda = 1/\sqrt{3}$, $\beta = 1$, and
$C = 1/100$, $r(\lambda) = \sqrt{2} - 1$ is $(C, \beta)$-Diophantine, yet at $(k_1, k_2) = (1, 1)$
the left-hand side equals $3$ while the right-hand side equals $3/100$. -/
theorem counterexample_lemma32_same_constant :
    let lam : ℝ := 1 / Real.sqrt 3
    let β : ℝ := 1
    let C : ℝ := 1 / 100
    0 < lam ∧ lam < 1 ∧ 0 < β ∧ 0 < C ∧
      IsBetaDiophantineWith C β (squareRotNumber lam) ∧
      |(poincareSymbol lam 1 1)⁻¹| = 3 ∧
      C * (Real.sqrt (1 + (1 : ℝ) ^ 2 + (1 : ℝ) ^ 2)) ^ (1 + β) = 3 / 100 ∧
      C * (Real.sqrt (1 + (1 : ℝ) ^ 2 + (1 : ℝ) ^ 2)) ^ (1 + β) ≤
        |(poincareSymbol lam 1 1)⁻¹| := by
  intro lam β C
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_gt : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have h0 : 0 < lam := by dsimp [lam]; positivity
  have h1 : lam < 1 := by dsimp [lam]; exact (div_lt_one hs3_pos).mpr hs3_gt
  have hD : IsBetaDiophantineWith C β (squareRotNumber lam) := by
    dsimp [lam, β, C]
    rw [squareRotNumber_one_div_sqrt_three]
    exact (isBetaDiophantineWith_sqrt_two_sub_one zero_le_one).mono_const (by norm_num)
      (by norm_num)
  have hs3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlam_sq : lam ^ 2 = 1 / 3 := by
    dsimp [lam]; rw [one_div, inv_pow, hs3_sq, one_div]
  have hlhs : |(poincareSymbol lam 1 1)⁻¹| = 3 := by
    rw [poincareSymbol_def, hlam_sq]
    norm_num
  have hrhs : C * (Real.sqrt (1 + (1 : ℝ) ^ 2 + (1 : ℝ) ^ 2)) ^ (1 + β) = 3 / 100 := by
    dsimp [C, β]
    rw [show (1 + (1 : ℝ) ^ 2 + (1 : ℝ) ^ 2 : ℝ) = 3 by norm_num,
      show (1 + 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hs3_sq]
    norm_num
  refine ⟨h0, h1, by norm_num, by norm_num, hD, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  norm_num

/-- Negation of the universal literal same-constant small-divisor inequality. -/
theorem not_forall_lemma32_same_constant :
    ¬ ∀ (lam β C : ℝ) (k₁ k₂ : ℤ),
      0 < lam → lam < 1 → 0 < β → k₁ ≠ 0 → k₂ ≠ 0 →
      IsBetaDiophantineWith C β (squareRotNumber lam) →
      |(poincareSymbol lam k₁ k₂)⁻¹| <
        C * (Real.sqrt (1 + (k₁ : ℝ) ^ 2 + (k₂ : ℝ) ^ 2)) ^ (1 + β) := by
  intro h
  obtain ⟨h0, h1, hβ, _, hD, _, _, hge⟩ := counterexample_lemma32_same_constant
  have hbad := h (1 / Real.sqrt 3) 1 (1 / 100) 1 1 h0 h1 hβ one_ne_zero one_ne_zero hD
  simp only [Int.cast_one] at hbad
  exact not_lt_of_ge hge hbad

/-! ### Devil's staircase dimension -/

/-- The remaining uncovered tile length $N = (1 - S) / q$, where $S$ is the plateau fraction and
$q$ is the tile parameter. -/
noncomputable def devilsStaircaseLength (S q : ℝ) : ℝ :=
  (1 - S) / q

/-- Definitional formula for `Papers.arxiv_2210_13384.devilsStaircaseLength`. -/
lemma devilsStaircaseLength_def (S q : ℝ) :
    devilsStaircaseLength S q = (1 - S) / q := rfl

/-- Evaluation of `Papers.arxiv_2210_13384.devilsStaircaseLength` at zero plateau fraction. -/
@[simp, grind =]
lemma devilsStaircaseLength_zero (q : ℝ) : devilsStaircaseLength 0 q = 1 / q := by
  simp [devilsStaircaseLength]

/-- Positivity of `Papers.arxiv_2210_13384.devilsStaircaseLength` for $S < 1$ and $q > 0$. -/
lemma devilsStaircaseLength_pos {S q : ℝ} (hS : S < 1) (hq : 0 < q) :
    0 < devilsStaircaseLength S q :=
  div_pos (sub_pos.mpr hS) hq

/-- Devil's staircase dimension $D = \log((1 - S) / q) / \log(1 / q)$. -/
noncomputable def devilsStaircaseDim (S q : ℝ) : ℝ :=
  Real.log (devilsStaircaseLength S q) / Real.log (1 / q)

/-- Definitional formula for `Papers.arxiv_2210_13384.devilsStaircaseDim`. -/
lemma devilsStaircaseDim_def (S q : ℝ) :
    devilsStaircaseDim S q = Real.log (devilsStaircaseLength S q) / Real.log (1 / q) := rfl

/-- Decomposition $D(S, q) = 1 + \log(1 - S) / \log(1 / q)$ for $S < 1$, $q > 0$, and
$q \ne 1$. -/
lemma devilsStaircaseDim_eq_one_add {S q : ℝ} (hS : S < 1) (hq0 : 0 < q) (hq1 : q ≠ 1) :
    devilsStaircaseDim S q = 1 + Real.log (1 - S) / Real.log (1 / q) := by
  have h1S : 0 < 1 - S := sub_pos.mpr hS
  have hlog_ne : Real.log (1 / q) ≠ 0 := by
    rw [one_div, Real.log_inv, neg_ne_zero]
    exact Real.log_ne_zero_of_pos_of_ne_one hq0 hq1
  rw [devilsStaircaseDim_def, devilsStaircaseLength_def, div_eq_mul_one_div (1 - S) q,
    Real.log_mul h1S.ne' (one_div_pos.mpr hq0).ne', add_div, div_self hlog_ne]
  ring

/-- Zero-plateau identity: when $S = 0$ and $1 < q$, the Devil's staircase dimension equals $1$. -/
theorem devilsStaircaseDim_zero_plateau {q : ℝ} (hq : 1 < q) :
    devilsStaircaseDim 0 q = 1 := by
  rw [devilsStaircaseDim_eq_one_add zero_lt_one (zero_lt_one.trans hq) hq.ne']
  simp

/-- Zero-plateau identity for any positive $q \ne 1$. -/
theorem devilsStaircaseDim_zero_plateau_of_ne_one {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) :
    devilsStaircaseDim 0 q = 1 := by
  rw [devilsStaircaseDim_eq_one_add zero_lt_one hq0 hq1]
  simp

/-- For $q > 1$ and $0 < S < 1$, `Real.log (1 / q) < 0` flips the sign of the correction term,
giving `1 < devilsStaircaseDim S q`. -/
theorem one_lt_devilsStaircaseDim {S q : ℝ} (hS0 : 0 < S) (hS1 : S < 1) (hq : 1 < q) :
    1 < devilsStaircaseDim S q := by
  rw [devilsStaircaseDim_eq_one_add hS1 (zero_lt_one.trans hq) hq.ne']
  have hlog_num : Real.log (1 - S) < 0 := Real.log_neg (sub_pos.mpr hS1) (by linarith)
  have hlog_den : Real.log (1 / q) < 0 := by
    rw [one_div, Real.log_inv, neg_lt_zero]
    exact Real.log_pos hq
  linarith [div_pos_of_neg_of_neg hlog_num hlog_den]

/-- Explicit counterexample showing that for $q > 1$ and $0 < S < 1$, `devilsStaircaseDim S q`
exceeds $1$ (`devilsStaircaseDim (1 / 2) 2 = 2`). -/
theorem counterexample_devilsStaircaseDim_gt_one :
    0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧
      devilsStaircaseDim (1 / 2) 2 = 2 ∧ ¬ devilsStaircaseDim (1 / 2) 2 < 1 := by
  have hlog_ne : Real.log (1 / 2 : ℝ) ≠ 0 := by
    rw [one_div, Real.log_inv, neg_ne_zero]
    exact (Real.log_pos one_lt_two).ne'
  have hval : devilsStaircaseDim (1 / 2) 2 = 2 := by
    rw [devilsStaircaseDim_def, devilsStaircaseLength_def,
      show (1 - (1 / 2 : ℝ)) / 2 = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_num,
      Real.log_pow, Nat.cast_ofNat, mul_div_cancel_right₀ _ hlog_ne]
  refine ⟨by norm_num, by norm_num, by norm_num, hval, ?_⟩
  rw [hval]
  norm_num

/-- Repaired sub-unit dimension theorem for tile-size parameters $0 < q < 1$: when $0 < S < 1$,
the Devil's staircase dimension satisfies `devilsStaircaseDim S q < 1`. -/
theorem devilsStaircaseDim_lt_one {S q : ℝ} (hS0 : 0 < S) (hS1 : S < 1)
    (hq0 : 0 < q) (hq1 : q < 1) : devilsStaircaseDim S q < 1 := by
  rw [devilsStaircaseDim_eq_one_add hS1 hq0 hq1.ne]
  have hlog_num : Real.log (1 - S) < 0 := Real.log_neg (sub_pos.mpr hS1) (by linarith)
  have hlog_den : 0 < Real.log (1 / q) := Real.log_pos ((one_lt_div hq0).mpr hq1)
  linarith [div_neg_of_neg_of_pos hlog_num hlog_den]

/-- Zero-dimension boundary identity: when $S = 1 - q$ with $0 < q < 1$, the Devil's staircase
dimension equals $0$. -/
theorem devilsStaircaseDim_eq_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    devilsStaircaseDim (1 - q) q = 0 := by
  rw [devilsStaircaseDim_eq_one_add (by linarith) hq0 hq1.ne, sub_sub_cancel, one_div,
    Real.log_inv, div_neg, div_self (Real.log_ne_zero_of_pos_of_ne_one hq0 hq1.ne)]
  ring

/-- Nonnegativity of `Papers.arxiv_2210_13384.devilsStaircaseDim` for $0 < q < 1$ when $S \le 1 -
q$
(equivalently, tile count $(1 - S) / q \ge 1$). -/
theorem devilsStaircaseDim_nonneg {S q : ℝ} (hS : S ≤ 1 - q) (hq0 : 0 < q) (hq1 : q < 1) :
    0 ≤ devilsStaircaseDim S q := by
  rw [devilsStaircaseDim_def, devilsStaircaseLength_def]
  have hlen : 1 ≤ (1 - S) / q := (one_le_div hq0).mpr (by linarith)
  exact div_nonneg (Real.log_nonneg hlen) (Real.log_pos ((one_lt_div hq0).mpr hq1)).le

/-- For $0 < q < 1$, `devilsStaircaseDim · q` is strictly decreasing in the plateau fraction $S$
on $(-\infty, 1)$. -/
theorem devilsStaircaseDim_strictAntiOn {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    StrictAntiOn (fun S ↦ devilsStaircaseDim S q) (Set.Iio 1) := by
  intro S₁ hS₁ S₂ hS₂ hlt
  dsimp only
  rw [devilsStaircaseDim_eq_one_add hS₁ hq0 hq1.ne,
    devilsStaircaseDim_eq_one_add hS₂ hq0 hq1.ne]
  have hlog_den : 0 < Real.log (1 / q) := Real.log_pos ((one_lt_div hq0).mpr hq1)
  have hlog_lt : Real.log (1 - S₂) < Real.log (1 - S₁) :=
    Real.log_lt_log (sub_pos.mpr hS₂) (by linarith)
  linarith [div_lt_div_of_pos_right hlog_lt hlog_den]

/-- Exact threshold characterization of nonnegativity for `devilsStaircaseDim`: for $S < 1$ and
$0 < q < 1$, `0 ≤ devilsStaircaseDim S q ↔ S ≤ 1 - q`. -/
theorem devilsStaircaseDim_nonneg_iff {S q : ℝ} (hS : S < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    0 ≤ devilsStaircaseDim S q ↔ S ≤ 1 - q := by
  constructor
  · intro hnonneg
    by_contra! hgt
    have hlt : devilsStaircaseDim S q < devilsStaircaseDim (1 - q) q :=
      devilsStaircaseDim_strictAntiOn hq0 hq1 (show 1 - q < 1 by linarith) hS hgt
    rw [devilsStaircaseDim_eq_zero hq0 hq1] at hlt
    linarith
  · intro hle
    exact devilsStaircaseDim_nonneg hle hq0 hq1

/-- For $1 < q$, `devilsStaircaseDim · q` is strictly increasing in $S$ on $(-\infty, 1)$. -/
theorem devilsStaircaseDim_strictMonoOn_of_one_lt {q : ℝ} (hq : 1 < q) :
    StrictMonoOn (fun S ↦ devilsStaircaseDim S q) (Set.Iio 1) := by
  intro S₁ hS₁ S₂ hS₂ hlt
  dsimp only
  rw [devilsStaircaseDim_eq_one_add hS₁ (zero_lt_one.trans hq) hq.ne',
    devilsStaircaseDim_eq_one_add hS₂ (zero_lt_one.trans hq) hq.ne']
  have hlog_den : Real.log (1 / q) < 0 := by
    rw [one_div, Real.log_inv, neg_lt_zero]
    exact Real.log_pos hq
  have hlog_lt : Real.log (1 - S₂) < Real.log (1 - S₁) :=
    Real.log_lt_log (sub_pos.mpr hS₂) (by linarith)
  have hdiv : Real.log (1 - S₁) / Real.log (1 / q) < Real.log (1 - S₂) / Real.log (1 / q) := by
    rw [div_eq_mul_inv _ (Real.log (1 / q)), div_eq_mul_inv _ (Real.log (1 / q))]
    exact mul_lt_mul_of_neg_right hlog_lt (inv_lt_zero.mpr hlog_den)
  linarith

end Papers.arxiv_2210_13384
