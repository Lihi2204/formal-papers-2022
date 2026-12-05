module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Quantum vs classical birth and
   death processes; exactly solvable examples", arXiv:2212.10710,
   https://arxiv.org/abs/2212.10710v1, DOI: https://doi.org/10.1063/5.0161779. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.Basic
public import PaperLib.Analysis.QCalculus.QBinomial
public import PaperLib.Analysis.QCalculus.QGauss
public import Papers.arxiv_2212_10710.Defs

/-!
# The `q`-Hahn Finite Birth and Death Process and Orthogonal Polynomials

Complete formalization of the finite `q`-Hahn birth and death process on `Fin (N + 1)` for
`arXiv:2212.10710` (`arXiv:2212.10710v1`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_10710.qHahnB`, `Papers.arxiv_2212_10710.qHahnD`,
  `Papers.arxiv_2212_10710.qHahn_isFinBirthDeathRates`: quadratic-in-`q^x` birth and death
  rates on `Fin (N + 1)` and verification of `IsFinBirthDeathRates` for `0 < q, a, b < 1`.
* `Papers.arxiv_2212_10710.qHahn_finPhi0_sq`,
  `Papers.arxiv_2212_10710.qHahn_sum_finPhi0_sq`,
  `Papers.arxiv_2212_10710.qHahn_finNormConst0_sq`,
  `Papers.arxiv_2212_10710.qHahn_finStationaryDist`: closed-form ground-state square `φ₀(x)²`,
  total normalization sum via terminating `q`-Chu–Vandermonde summation, `d₀²`, and stationary
  distribution `π(x)`.
* `Papers.arxiv_2212_10710.qHahnEta`, `Papers.arxiv_2212_10710.qHahnEigenvalue`,
  `Papers.arxiv_2212_10710.qHahnEigenvalue_strictMono`: sinusoidal coordinate `η(x) = q⁻ˣ - 1`
  and strictly increasing spectrum `ℰ(n) = (q⁻ⁿ - 1)(1 - a b qⁿ⁻¹)`.
* `Papers.arxiv_2212_10710.qHahnCoreFactor`, `Papers.arxiv_2212_10710.qHahnNormSq`,
  `Papers.arxiv_2212_10710.qHahnNormSq_pos`, `Papers.arxiv_2212_10710.qHahnNormSq_eq_div`:
  pole-free normalization constant `d_n² > 0` across all `0 < q, a, b < 1` (including `a b = q`)
  together with its literal quotient identity for `a b ≠ q`.
* `Papers.arxiv_2212_10710.qHahnPoly`, `Papers.arxiv_2212_10710.qHahnPoly_zero_right`,
  `Papers.arxiv_2212_10710.qHahnPoly_last_eq_phi21`, `Papers.arxiv_2212_10710.qHahnPoly_last`,
  `Papers.arxiv_2212_10710.qHahnPoly_finDiffOp`,
  `Papers.arxiv_2212_10710.qHahnPoly_orthogonality`: dual `q`-Hahn polynomials `P̌_n(x)` as
  terminating `₃φ₂` basic hypergeometric series, boundary evaluations at `0` and `N`, difference
  eigenvalue equation, and `φ₀²`-weighted orthogonality and norm-square identity.

## Source correspondence

* `main.tex` (`arXiv:2212.10710v1`):
  - Section 5.4.3 (`\label{qHn}`, lines 1124–1154): `\eqref{qHBD}`, `\eqref{difeq}`,
    `\eqref{orth}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_10710

open Finset
open scoped BigOperators

/-! ### Section 1: Birth and Death Rates and Ground-State Measure -/

/-- Birth rate `B(x) = (1 - a q^x)(q^{x - N} - 1)` of the finite `q`-Hahn process. -/
def qHahnB (N : ℕ) (q a : ℝ) (x : Fin (N + 1)) : ℝ :=
  (1 - a * q ^ x.1) * (q ^ ((x.1 : ℤ) - (N : ℤ)) - 1)

theorem qHahnB_def (N : ℕ) (q a : ℝ) :
    qHahnB N q a = fun x ↦ (1 - a * q ^ x.1) * (q ^ ((x.1 : ℤ) - (N : ℤ)) - 1) := by rfl

@[simp]
theorem qHahnB_apply (N : ℕ) (q a : ℝ) (x : Fin (N + 1)) :
    qHahnB N q a x = (1 - a * q ^ x.1) * (q ^ ((x.1 : ℤ) - (N : ℤ)) - 1) := by rfl

/-- Death rate `D(x) = a q⁻¹ (1 - q^x)(q^{x - N} - b)` of the finite `q`-Hahn process. -/
def qHahnD (N : ℕ) (q a b : ℝ) (x : Fin (N + 1)) : ℝ :=
  a * q⁻¹ * (1 - q ^ x.1) * (q ^ ((x.1 : ℤ) - (N : ℤ)) - b)

theorem qHahnD_def (N : ℕ) (q a b : ℝ) :
    qHahnD N q a b = fun x ↦ a * q⁻¹ * (1 - q ^ x.1) * (q ^ ((x.1 : ℤ) - (N : ℤ)) - b) := by rfl

@[simp]
theorem qHahnD_apply (N : ℕ) (q a b : ℝ) (x : Fin (N + 1)) :
    qHahnD N q a b x = a * q⁻¹ * (1 - q ^ x.1) * (q ^ ((x.1 : ℤ) - (N : ℤ)) - b) := by rfl

private lemma one_lt_zpow_of_neg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {m : ℤ} (hm : m < 0) :
    1 < q ^ m := by simpa using zpow_lt_zpow_right_of_lt_one₀ hq0 hq1 hm

private lemma one_le_zpow_of_nonpos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {m : ℤ} (hm : m ≤ 0) :
    1 ≤ q ^ m := by
  rcases lt_or_eq_of_le hm with hlt | rfl
  · exact (one_lt_zpow_of_neg hq0 hq1 hlt).le
  · simp

/-- Reflecting boundary and interior positivity conditions for the `q`-Hahn rates when
`0 < q < 1`, `0 < a < 1`, and `0 < b < 1`. -/
theorem qHahn_isFinBirthDeathRates (N : ℕ) {q a b : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (ha1 : a < 1) (_hb0 : 0 < b) (hb1 : b < 1) :
    IsFinBirthDeathRates (qHahnB N q a) (qHahnD N q a b) := by
  rw [isFinBirthDeathRates_iff]
  refine ⟨fun x hx ↦ ?_, by simp [qHahnB_apply], by simp [qHahnD_apply], fun x hx ↦ ?_⟩
  · have hqx : a * q ^ x.1 ≤ a := mul_le_of_le_one_right ha0.le (pow_le_one₀ hq0.le hq1.le)
    exact mul_pos (by linarith) (sub_pos.mpr (one_lt_zpow_of_neg hq0 hq1 (by omega)))
  · have hle : (x.1 : ℤ) - (N : ℤ) ≤ 0 := by have := x.2; omega
    exact mul_pos (mul_pos (mul_pos ha0 (inv_pos.mpr hq0))
      (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 hx.ne')))
      (sub_pos.mpr (hb1.trans_le (one_le_zpow_of_nonpos hq0 hq1 hle)))

/-- Nonvanishing of all denominators appearing in the `q`-Hahn ground-state square formula. -/
theorem qHahn_finPhi0_sq_denoms_ne_zero (N : ℕ) {q a b : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (hb1 : b < 1) (x : Fin (N + 1)) :
    TauCeti.qPochhammer q q x.1 ≠ 0 ∧ TauCeti.qPochhammer q q (N - x.1) ≠ 0 ∧
      TauCeti.qPochhammer b q N ≠ 0 ∧ a ^ x.1 ≠ 0 :=
  ⟨(TauCeti.qPochhammer_pos hq1 hq0.le hq1.le x.1).ne',
    (TauCeti.qPochhammer_pos hq1 hq0.le hq1.le (N - x.1)).ne',
    (TauCeti.qPochhammer_pos hb1 hq0.le hq1.le N).ne', pow_ne_zero x.1 ha0.ne'⟩

/-- Explicit closed form of the unnormalized stationary weight `φ₀(x)²` for the `q`-Hahn
birth and death process. -/
theorem qHahn_finPhi0_sq (N : ℕ) {q a b : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (x : Fin (N + 1)) :
    finPhi0 (qHahnB N q a) (qHahnD N q a b) x ^ 2 =
      (TauCeti.qPochhammer q q N /
        (TauCeti.qPochhammer q q x.1 * TauCeti.qPochhammer q q (N - x.1))) *
      ((TauCeti.qPochhammer a q x.1 * TauCeti.qPochhammer b q (N - x.1)) /
        (TauCeti.qPochhammer b q N * a ^ x.1)) := by
  rw [finPhi0_sq (qHahn_isFinBirthDeathRates N hq0 hq1 ha0 ha1 hb0 hb1) x]
  rcases x with ⟨k, hk⟩; dsimp only
  induction k with
  | zero =>
    simp [(TauCeti.qPochhammer_pos hq1 hq0.le hq1.le N).ne',
      (TauCeti.qPochhammer_pos hb1 hq0.le hq1.le N).ne']
  | succ m ih =>
    have hmN : m < N := Nat.lt_of_succ_lt_succ hk
    rw [Finset.prod_range_succ, ih (Nat.lt_of_succ_lt hk), finRateRatio_of_lt _ _ hmN]
    simp only [qHahnB_apply, qHahnD_apply]
    have hsub : N - m = (N - (m + 1)) + 1 := by omega
    have hqpow : q ^ (N - m) = q * q ^ (N - (m + 1)) := by rw [hsub, pow_succ']
    have hqqm1 : TauCeti.qPochhammer q q (m + 1) =
        TauCeti.qPochhammer q q m * (1 - q ^ (m + 1)) := by
      rw [TauCeti.qPochhammer_succ, ← pow_succ']
    have hqqsub : TauCeti.qPochhammer q q (N - m) =
        TauCeti.qPochhammer q q (N - (m + 1)) * (1 - q ^ (N - m)) := by
      conv_lhs => rw [hsub, TauCeti.qPochhammer_succ, ← pow_succ', ← hsub]
    have hbsub : TauCeti.qPochhammer b q (N - m) =
        TauCeti.qPochhammer b q (N - (m + 1)) * (1 - b * q ^ (N - (m + 1))) := by
      conv_lhs => rw [hsub, TauCeti.qPochhammer_succ]
    have hz1 : q ^ ((m : ℤ) - (N : ℤ)) - 1 = (q ^ (N - m))⁻¹ * (1 - q ^ (N - m)) := by
      rw [show (m : ℤ) - (N : ℤ) = -((N - m : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
      field_simp [pow_ne_zero (N - m) hq0.ne']
    have hz2 : q ^ (((m + 1 : ℕ) : ℤ) - (N : ℤ)) - b =
        (q ^ (N - (m + 1)))⁻¹ * (1 - b * q ^ (N - (m + 1))) := by
      rw [show ((m + 1 : ℕ) : ℤ) - (N : ℤ) = -((N - (m + 1) : ℕ) : ℤ) by omega,
        zpow_neg, zpow_natCast]
      field_simp [pow_ne_zero (N - (m + 1)) hq0.ne']
    have h1qNm' : 1 - q * q ^ (N - (m + 1)) ≠ 0 := by
      rw [← hqpow]; exact sub_ne_zero.mpr (pow_lt_one₀ hq0.le hq1 (Nat.sub_ne_zero_of_lt hmN)).ne'
    have h1bNm : 1 - b * q ^ (N - (m + 1)) ≠ 0 := sub_ne_zero.mpr
      ((mul_le_of_le_one_right hb0.le (pow_le_one₀ hq0.le hq1.le)).trans_lt hb1).ne'
    have h1bNm' : 1 - q ^ (N - (m + 1)) * b ≠ 0 := by rwa [mul_comm]
    rw [hqqm1, hqqsub, hbsub, TauCeti.qPochhammer_succ a q m, pow_succ a m, hz1, hz2, hqpow]
    field_simp [hq0.ne', ha0.ne', pow_ne_zero m ha0.ne', pow_ne_zero (N - (m + 1)) hq0.ne',
      (TauCeti.qPochhammer_pos hq1 hq0.le hq1.le m).ne',
      (TauCeti.qPochhammer_pos hq1 hq0.le hq1.le (N - (m + 1))).ne',
      sub_ne_zero.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero m)).ne',
      h1qNm', h1bNm, h1bNm', (TauCeti.qPochhammer_pos hb1 hq0.le hq1.le N).ne']

private lemma qPochhammer_inv_mul_pow_rev {q c : ℝ} (hq : q ≠ 0) (hc : c ≠ 0)
    {m k : ℕ} (hk : k ≤ m + 1) :
    TauCeti.qPochhammer (c⁻¹ * (q ^ m)⁻¹) q k * TauCeti.qPochhammer c q (m + 1 - k) =
      (-1 : ℝ) ^ k * (c ^ k)⁻¹ * (q ^ (m * k))⁻¹ * q ^ (k.choose 2) *
        TauCeti.qPochhammer c q (m + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsub : m + 1 - k = (m + 1 - (k + 1)) + 1 := by omega
    have hch : (k + 1).choose 2 = k.choose 2 + k := by
      rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]
    have hqpow : q ^ m = q ^ k * q ^ (m + 1 - (k + 1)) := by
      rw [← pow_add, show k + (m + 1 - (k + 1)) = m by omega]
    have hstep : 1 - c⁻¹ * (q ^ m)⁻¹ * q ^ k =
        -(1 - c * q ^ (m + 1 - (k + 1))) * q ^ k * c⁻¹ * (q ^ m)⁻¹ := by
      apply mul_right_cancel₀ (mul_ne_zero hc (pow_ne_zero m hq))
      calc (1 - c⁻¹ * (q ^ m)⁻¹ * q ^ k) * (c * q ^ m)
          = c * (q ^ k * q ^ (m + 1 - (k + 1))) -
              (c⁻¹ * c) * ((q ^ m)⁻¹ * q ^ m) * q ^ k := by rw [← hqpow]; ring
        _ = -(1 - c * q ^ (m + 1 - (k + 1))) * q ^ k *
              (c⁻¹ * c) * ((q ^ m)⁻¹ * q ^ m) := by
            rw [inv_mul_cancel₀ hc, inv_mul_cancel₀ (pow_ne_zero m hq)]; ring
        _ = _ := by ring
    calc TauCeti.qPochhammer (c⁻¹ * (q ^ m)⁻¹) q (k + 1) *
          TauCeti.qPochhammer c q (m + 1 - (k + 1))
        = -(TauCeti.qPochhammer (c⁻¹ * (q ^ m)⁻¹) q k *
            (TauCeti.qPochhammer c q (m + 1 - (k + 1)) * (1 - c * q ^ (m + 1 - (k + 1))))) *
            c⁻¹ * (q ^ m)⁻¹ * q ^ k := by rw [TauCeti.qPochhammer_succ, hstep]; ring
      _ = _ := by
          rw [← TauCeti.qPochhammer_succ, ← hsub, ih (Nat.le_of_succ_le hk),
            pow_succ (-1 : ℝ) k, pow_succ c k, Nat.mul_succ, pow_add q (m * k) m,
            hch, pow_add q (k.choose 2) k, mul_inv, mul_inv]; ring

/-- Total ground-state normalization sum `∑_x φ₀(x)² = (a b; q)_N / ((b; q)_N a^N)` for the
`q`-Hahn process, proved via terminating `q`-Chu–Vandermonde summation. -/
theorem qHahn_sum_finPhi0_sq (N : ℕ) {q a b : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    (∑ x : Fin (N + 1), finPhi0 (qHahnB N q a) (qHahnD N q a b) x ^ 2) =
      TauCeti.qPochhammer (a * b) q N / (TauCeti.qPochhammer b q N * a ^ N) := by
  let term : ℕ → ℝ := fun k ↦
    (TauCeti.qPochhammer q q N /
      (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q (N - k))) *
    ((TauCeti.qPochhammer a q k * TauCeti.qPochhammer b q (N - k)) /
      (TauCeti.qPochhammer b q N * a ^ k))
  rw [(Finset.sum_congr rfl fun x _ ↦ qHahn_finPhi0_sq N hq0 hq1 ha0 ha1 hb0 hb1 x).trans
    (Fin.sum_univ_eq_sum_range term (N + 1))]
  dsimp only [term]
  rcases N with _ | m; · simp
  set c := b⁻¹ * (q ^ m)⁻¹
  have hqq := (TauCeti.qPochhammer_pos hq1 hq0.le hq1.le (m + 1)).ne'
  have hb_ne := (TauCeti.qPochhammer_pos hb1 hq0.le hq1.le (m + 1)).ne'
  have hrev2 := qPochhammer_inv_mul_pow_rev hq0.ne' hb0.ne' (le_refl (m + 1))
  rw [Nat.sub_self, TauCeti.qPochhammer_zero, mul_one] at hrev2
  have hc_ne : TauCeti.qPochhammer c q (m + 1) ≠ 0 := by
    rw [show c = b⁻¹ * (q ^ m)⁻¹ from rfl, hrev2]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (inv_ne_zero (pow_ne_zero _ hb0.ne'))) (inv_ne_zero (pow_ne_zero _ hq0.ne')))
      (pow_ne_zero _ hq0.ne')) hb_ne
  have hterm : ∀ k ∈ Finset.range (m + 2),
      (TauCeti.qPochhammer q q (m + 1) /
        (TauCeti.qPochhammer q q k * TauCeti.qPochhammer q q (m + 1 - k))) *
      ((TauCeti.qPochhammer a q k * TauCeti.qPochhammer b q (m + 1 - k)) /
        (TauCeti.qPochhammer b q (m + 1) * a ^ k)) =
      TauCeti.qPochhammer ((q ^ (m + 1))⁻¹) q k * TauCeti.qPochhammer a q k /
        (TauCeti.qPochhammer q q k * TauCeti.qPochhammer c q k) *
        (c * q ^ (m + 1) / a) ^ k := fun k hk ↦ by
    have hkm := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hqqk := (TauCeti.qPochhammer_pos hq1 hq0.le hq1.le k).ne'
    have hqqsub := (TauCeti.qPochhammer_pos hq1 hq0.le hq1.le (m + 1 - k)).ne'
    have hbsub := (TauCeti.qPochhammer_pos hb1 hq0.le hq1.le (m + 1 - k)).ne'
    rw [QCalculus.qPochhammer_inv_pow_eq hq0.ne' hkm hqqsub,
      show c * q ^ (m + 1) / a = q / (a * b) by
        dsimp only [c]; rw [pow_succ q m]; field_simp [ha0.ne', hb0.ne', pow_ne_zero m hq0.ne'],
      div_pow, mul_pow, show (m + 1) * k = m * k + k by ring, pow_add q (m * k) k,
      eq_div_of_mul_eq hbsub (qPochhammer_inv_mul_pow_rev hq0.ne' hb0.ne' hkm)]
    field_simp [hqqk, hqqsub, hb_ne, hbsub, pow_ne_zero k ha0.ne', pow_ne_zero k hb0.ne',
      pow_ne_zero (m * k) hq0.ne', pow_ne_zero k hq0.ne', pow_ne_zero (k.choose 2) hq0.ne',
      pow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0)]
  rw [Finset.sum_congr rfl hterm, QCalculus.sum_qChuVandermonde hq0.ne' ha0.ne' hqq hc_ne]
  have hrev1 := qPochhammer_inv_mul_pow_rev hq0.ne' (mul_pos ha0 hb0).ne' (le_refl (m + 1))
  rw [Nat.sub_self, TauCeti.qPochhammer_zero, mul_one] at hrev1
  rw [show c / a = (a * b)⁻¹ * (q ^ m)⁻¹ by
      dsimp only [c]; field_simp [ha0.ne', hb0.ne', pow_ne_zero m hq0.ne'],
    hrev1, show TauCeti.qPochhammer c q (m + 1) =
      TauCeti.qPochhammer (b⁻¹ * (q ^ m)⁻¹) q (m + 1) from rfl, hrev2, mul_pow a b (m + 1)]
  field_simp [hb_ne, pow_ne_zero (m + 1) ha0.ne', pow_ne_zero (m + 1) hb0.ne',
    pow_ne_zero (m * (m + 1)) hq0.ne', pow_ne_zero ((m + 1).choose 2) hq0.ne',
    pow_ne_zero (m + 1) (by norm_num : (-1 : ℝ) ≠ 0)]

/-- Ground-state normalization constant square `d₀² = (b; q)_N a^N / (a b; q)_N` for the
`q`-Hahn process. -/
theorem qHahn_finNormConst0_sq (N : ℕ) {q a b : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    finNormConst0 (qHahnB N q a) (qHahnD N q a b) ^ 2 =
      (TauCeti.qPochhammer b q N * a ^ N) / TauCeti.qPochhammer (a * b) q N := by
  rw [finNormConst0_def, div_pow, one_pow,
    Real.sq_sqrt (Finset.sum_nonneg fun x _ ↦ sq_nonneg _),
    qHahn_sum_finPhi0_sq N hq0 hq1 ha0 ha1 hb0 hb1, one_div_div]

/-- Stationary probability distribution `π(x) = d₀² φ₀(x)²` of the `q`-Hahn process. -/
theorem qHahn_finStationaryDist (N : ℕ) {q a b : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (x : Fin (N + 1)) :
    finStationaryDist (qHahnB N q a) (qHahnD N q a b) x =
      (TauCeti.qPochhammer q q N /
        (TauCeti.qPochhammer q q x.1 * TauCeti.qPochhammer q q (N - x.1))) *
      ((TauCeti.qPochhammer a q x.1 * TauCeti.qPochhammer b q (N - x.1) * a ^ (N - x.1)) /
        TauCeti.qPochhammer (a * b) q N) := by
  rw [finStationaryDist_apply, qHahn_finNormConst0_sq N hq0 hq1 ha0 ha1 hb0 hb1,
    qHahn_finPhi0_sq N hq0 hq1 ha0 ha1 hb0 hb1 x]
  have ha_pow : a ^ N = a ^ x.1 * a ^ (N - x.1) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ x.2)]
  have hbN := (TauCeti.qPochhammer_pos hb1 hq0.le hq1.le N).ne'
  rw [ha_pow]
  field_simp [hbN, pow_ne_zero x.1 ha0.ne',
    (TauCeti.qPochhammer_pos (by nlinarith : a * b < 1) hq0.le hq1.le N).ne',
    (TauCeti.qPochhammer_pos hq1 hq0.le hq1.le x.1).ne',
    (TauCeti.qPochhammer_pos hq1 hq0.le hq1.le (N - x.1)).ne']

/-! ### Section 2: Sinusoidal Coordinate, Eigenvalues, and Normalization Constant `d_n²` -/

/-- Sinusoidal coordinate `η(x) = q⁻ˣ - 1` of the `q`-Hahn and quantum `q`-Krawtchouk families. -/
def qHahnEta (q : ℝ) (x : ℕ) : ℝ := (q ^ x)⁻¹ - 1

theorem qHahnEta_def (q : ℝ) : qHahnEta q = fun x ↦ (q ^ x)⁻¹ - 1 := by rfl

@[simp]
theorem qHahnEta_apply (q : ℝ) (x : ℕ) : qHahnEta q x = (q ^ x)⁻¹ - 1 := by rfl

theorem qHahnEta_zero (q : ℝ) : qHahnEta q 0 = 0 := by simp [qHahnEta]

/-- Eigenvalue `ℰ(n) = (q⁻ⁿ - 1)(1 - a b qⁿ⁻¹)` of the `q`-Hahn process on `Fin (N + 1)`. -/
def qHahnEigenvalue {N : ℕ} (q a b : ℝ) (n : Fin (N + 1)) : ℝ :=
  ((q ^ n.1)⁻¹ - 1) * (1 - a * b * q ^ ((n.1 : ℤ) - 1))

theorem qHahnEigenvalue_def {N : ℕ} (q a b : ℝ) :
    qHahnEigenvalue (N := N) q a b =
      fun n ↦ ((q ^ n.1)⁻¹ - 1) * (1 - a * b * q ^ ((n.1 : ℤ) - 1)) := by rfl

@[simp]
theorem qHahnEigenvalue_apply {N : ℕ} (q a b : ℝ) (n : Fin (N + 1)) :
    qHahnEigenvalue q a b n = ((q ^ n.1)⁻¹ - 1) * (1 - a * b * q ^ ((n.1 : ℤ) - 1)) := by rfl

theorem qHahnEigenvalue_zero {N : ℕ} (q a b : ℝ) :
    qHahnEigenvalue (N := N) q a b 0 = 0 := by simp [qHahnEigenvalue]

/-- Strict monotonicity of the `q`-Hahn eigenvalues on `Fin (N + 1)` for `0 < q, a, b < 1`. -/
theorem qHahnEigenvalue_strictMono {N : ℕ} {q a b : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    StrictMono (qHahnEigenvalue (N := N) q a b) := by
  intro m n hmn
  have hlt : m.1 < n.1 := hmn
  simp only [qHahnEigenvalue_apply]
  have hdiff : ((q ^ n.1)⁻¹ - 1) * (1 - a * b * q ^ ((n.1 : ℤ) - 1)) -
      ((q ^ m.1)⁻¹ - 1) * (1 - a * b * q ^ ((m.1 : ℤ) - 1)) =
      ((q ^ n.1)⁻¹ - (q ^ m.1)⁻¹) * (1 - a * b * q ^ (n.1 + m.1 - 1)) := by
    have hqn : q ^ ((n.1 : ℤ) - 1) = q ^ n.1 * q⁻¹ := by
      rw [sub_eq_add_neg, zpow_add₀ hq0.ne', zpow_natCast, zpow_neg_one]
    have hqm : q ^ ((m.1 : ℤ) - 1) = q ^ m.1 * q⁻¹ := by
      rw [sub_eq_add_neg, zpow_add₀ hq0.ne', zpow_natCast, zpow_neg_one]
    have hqnm : q ^ (n.1 + m.1 - 1) = q ^ n.1 * q ^ m.1 * q⁻¹ := by
      have h1 : q ^ (n.1 + m.1) = q ^ (n.1 + m.1 - 1) * q := by
        conv_lhs => rw [show n.1 + m.1 = (n.1 + m.1 - 1) + 1 by omega, pow_succ]
      rw [← pow_add, h1, mul_assoc, mul_inv_cancel₀ hq0.ne', mul_one]
    rw [hqn, hqm, hqnm]
    field_simp [hq0.ne', pow_ne_zero n.1 hq0.ne', pow_ne_zero m.1 hq0.ne']; ring
  have hinv_lt : (q ^ m.1)⁻¹ < (q ^ n.1)⁻¹ :=
    inv_strictAnti₀ (pow_pos hq0 n.1) (pow_lt_pow_right_of_lt_one₀ hq0 hq1 hlt)
  have hle : a * b * q ^ (n.1 + m.1 - 1) ≤ a * b :=
    mul_le_of_le_one_right (mul_pos ha0 hb0).le (pow_le_one₀ hq0.le hq1.le)
  linarith [mul_pos (sub_pos.mpr hinv_lt) (by nlinarith : 0 < 1 - a * b * q ^ (n.1 + m.1 - 1))]

/-- Strict positivity of nonzero `q`-Hahn eigenvalues `ℰ(n) > 0` for `n ≠ 0`. -/
theorem qHahnEigenvalue_pos {N : ℕ} {q a b : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    {n : Fin (N + 1)} (hn : n ≠ 0) :
    0 < qHahnEigenvalue q a b n := by
  rw [← qHahnEigenvalue_zero q a b]
  exact qHahnEigenvalue_strictMono hq0 hq1 ha0 ha1 hb0 hb1 (Fin.pos_iff_ne_zero.mpr hn)

/-- Pole-free core factor `(a b q⁻¹; q)_n (1 - a b q^{2n - 1}) / (1 - a b q⁻¹)` equal to `1` at
`n = 0` and `(a b; q)_{n - 1} (1 - a b q^{2n - 1})` for `n ≥ 1`. -/
def qHahnCoreFactor (q a b : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 1 else TauCeti.qPochhammer (a * b) q (n - 1) * (1 - a * b * q ^ (2 * n - 1))

theorem qHahnCoreFactor_def (q a b : ℝ) :
    qHahnCoreFactor q a b = fun n ↦
      if n = 0 then 1
      else TauCeti.qPochhammer (a * b) q (n - 1) * (1 - a * b * q ^ (2 * n - 1)) := by rfl

@[simp]
theorem qHahnCoreFactor_zero (q a b : ℝ) : qHahnCoreFactor q a b 0 = 1 := by
  simp [qHahnCoreFactor]

theorem qHahnCoreFactor_succ (q a b : ℝ) (n : ℕ) :
    qHahnCoreFactor q a b (n + 1) =
      TauCeti.qPochhammer (a * b) q n * (1 - a * b * q ^ (2 * n + 1)) := by
  simp [qHahnCoreFactor, show 2 * (n + 1) - 1 = 2 * n + 1 by omega]

/-- Strict positivity of `qHahnCoreFactor` across all `0 < q, a, b < 1`
(including `a * b = q`). -/
theorem qHahnCoreFactor_pos {q a b : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (n : ℕ) : 0 < qHahnCoreFactor q a b n := by
  rcases n with _ | m; · simp
  rw [qHahnCoreFactor_succ]
  have hab : a * b < 1 := by nlinarith
  have hle : a * b * q ^ (2 * m + 1) ≤ a * b :=
    mul_le_of_le_one_right (mul_pos ha0 hb0).le (pow_le_one₀ hq0.le hq1.le)
  exact mul_pos (TauCeti.qPochhammer_pos hab hq0.le hq1.le m) (by linarith)

/-- Away from `a * b = q`, `qHahnCoreFactor` equals the literal quotient
`(a b q⁻¹; q)_n (1 - a b q^{2n - 1}) / (1 - a b q⁻¹)`. -/
theorem qHahnCoreFactor_eq_div {q a b : ℝ} (hq0 : q ≠ 0) (habq : a * b ≠ q) (n : ℕ) :
    qHahnCoreFactor q a b n =
      TauCeti.qPochhammer (a * b * q⁻¹) q n * (1 - a * b * q ^ ((2 * n : ℤ) - 1)) /
        (1 - a * b * q⁻¹) := by
  have hden : 1 - a * b * q⁻¹ ≠ 0 := fun h ↦ habq <| by
    calc a * b = a * b * q⁻¹ * q := by rw [mul_assoc, inv_mul_cancel₀ hq0, mul_one]
      _ = q := by rw [show a * b * q⁻¹ = 1 by linarith, one_mul]
  rcases n with _ | m; · simp [hden]
  rw [qHahnCoreFactor_succ, TauCeti.qPochhammer_succ_left (a * b * q⁻¹) q m,
    show a * b * q⁻¹ * q = a * b by rw [mul_assoc, inv_mul_cancel₀ hq0, mul_one],
    show (2 * ((m + 1 : ℕ) : ℤ) - 1) = ((2 * m + 1 : ℕ) : ℤ) by omega, zpow_natCast]
  field_simp [hden]

/-- Pole-free normalization constant `d_n²` of the `q`-Hahn polynomial family on `Fin (N + 1)`. -/
def qHahnNormSq (N : ℕ) (q a b : ℝ) (n : Fin (N + 1)) : ℝ :=
  (TauCeti.qPochhammer q q N /
    (TauCeti.qPochhammer q q n.1 * TauCeti.qPochhammer q q (N - n.1))) *
  ((TauCeti.qPochhammer a q n.1 * qHahnCoreFactor q a b n.1) /
    (TauCeti.qPochhammer (a * b * q ^ N) q n.1 * TauCeti.qPochhammer b q n.1 * a ^ n.1)) *
  ((TauCeti.qPochhammer b q N * a ^ N) / TauCeti.qPochhammer (a * b) q N)

theorem qHahnNormSq_def (N : ℕ) (q a b : ℝ) :
    qHahnNormSq N q a b = fun n ↦
      (TauCeti.qPochhammer q q N /
        (TauCeti.qPochhammer q q n.1 * TauCeti.qPochhammer q q (N - n.1))) *
      ((TauCeti.qPochhammer a q n.1 * qHahnCoreFactor q a b n.1) /
        (TauCeti.qPochhammer (a * b * q ^ N) q n.1 * TauCeti.qPochhammer b q n.1 * a ^ n.1)) *
      ((TauCeti.qPochhammer b q N * a ^ N) / TauCeti.qPochhammer (a * b) q N) := by rfl

@[simp]
theorem qHahnNormSq_apply (N : ℕ) (q a b : ℝ) (n : Fin (N + 1)) :
    qHahnNormSq N q a b n =
      (TauCeti.qPochhammer q q N /
        (TauCeti.qPochhammer q q n.1 * TauCeti.qPochhammer q q (N - n.1))) *
      ((TauCeti.qPochhammer a q n.1 * qHahnCoreFactor q a b n.1) /
        (TauCeti.qPochhammer (a * b * q ^ N) q n.1 * TauCeti.qPochhammer b q n.1 * a ^ n.1)) *
      ((TauCeti.qPochhammer b q N * a ^ N) / TauCeti.qPochhammer (a * b) q N) := by rfl

/-- Strict positivity `0 < d_n²` of the `q`-Hahn normalization constants across all
`0 < q < 1`, `0 < a < 1`, `0 < b < 1` (including `a * b = q`). -/
theorem qHahnNormSq_pos (N : ℕ) {q a b : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (n : Fin (N + 1)) : 0 < qHahnNormSq N q a b n := by
  rw [qHahnNormSq_apply]
  have hab : a * b < 1 := by nlinarith
  have habqN : a * b * q ^ N < 1 :=
    (mul_le_of_le_one_right (mul_pos ha0 hb0).le (pow_le_one₀ hq0.le hq1.le)).trans_lt hab
  exact mul_pos (mul_pos
    (div_pos (TauCeti.qPochhammer_pos hq1 hq0.le hq1.le N)
      (mul_pos (TauCeti.qPochhammer_pos hq1 hq0.le hq1.le n.1)
        (TauCeti.qPochhammer_pos hq1 hq0.le hq1.le (N - n.1))))
    (div_pos (mul_pos (TauCeti.qPochhammer_pos ha1 hq0.le hq1.le n.1)
        (qHahnCoreFactor_pos hq0 hq1 ha0 ha1 hb0 hb1 n.1))
      (mul_pos (mul_pos (TauCeti.qPochhammer_pos habqN hq0.le hq1.le n.1)
          (TauCeti.qPochhammer_pos hb1 hq0.le hq1.le n.1)) (pow_pos ha0 n.1))))
    (div_pos (mul_pos (TauCeti.qPochhammer_pos hb1 hq0.le hq1.le N) (pow_pos ha0 N))
      (TauCeti.qPochhammer_pos hab hq0.le hq1.le N))

/-- Literal fraction form of `d_n²` matching the displayed formula when `a * b ≠ q`. -/
theorem qHahnNormSq_eq_div (N : ℕ) {q a b : ℝ} (hq0 : q ≠ 0) (habq : a * b ≠ q)
    (n : Fin (N + 1)) :
    qHahnNormSq N q a b n =
      (TauCeti.qPochhammer q q N /
        (TauCeti.qPochhammer q q n.1 * TauCeti.qPochhammer q q (N - n.1))) *
      ((TauCeti.qPochhammer a q n.1 * TauCeti.qPochhammer (a * b * q⁻¹) q n.1) /
        (TauCeti.qPochhammer (a * b * q ^ N) q n.1 * TauCeti.qPochhammer b q n.1 * a ^ n.1)) *
      ((1 - a * b * q ^ ((2 * n.1 : ℤ) - 1)) / (1 - a * b * q⁻¹)) *
      ((TauCeti.qPochhammer b q N * a ^ N) / TauCeti.qPochhammer (a * b) q N) := by
  rw [qHahnNormSq_apply, qHahnCoreFactor_eq_div hq0 habq n.1]; ring

theorem qHahnNormSq_zero (N : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (a b : ℝ) :
    qHahnNormSq N q a b 0 =
      (TauCeti.qPochhammer b q N * a ^ N) / TauCeti.qPochhammer (a * b) q N := by
  simp [qHahnNormSq_apply, (TauCeti.qPochhammer_pos hq1 hq0.le hq1.le N).ne']

/-! ### Section 3: Dual `q`-Hahn Polynomials and Boundary Evaluations -/

/-- Dual `q`-Hahn polynomial `P̌_n(x) = ₃φ₂(q⁻ⁿ, a b qⁿ⁻¹, q⁻ˣ; a, q⁻ᴺ | q; q)`
on `Fin (N + 1)`. -/
def qHahnPoly (N : ℕ) (q a b : ℝ) (n x : Fin (N + 1)) : ℝ :=
  QCalculus.phi32 ((q ^ n.1)⁻¹) (a * b * q ^ ((n.1 : ℤ) - 1)) ((q ^ x.1)⁻¹) a ((q ^ N)⁻¹) q q

theorem qHahnPoly_def (N : ℕ) (q a b : ℝ) :
    qHahnPoly N q a b = fun n x ↦
      QCalculus.phi32 ((q ^ n.1)⁻¹) (a * b * q ^ ((n.1 : ℤ) - 1)) ((q ^ x.1)⁻¹)
        a ((q ^ N)⁻¹) q q := by rfl

@[simp]
theorem qHahnPoly_apply (N : ℕ) (q a b : ℝ) (n x : Fin (N + 1)) :
    qHahnPoly N q a b n x =
      QCalculus.phi32 ((q ^ n.1)⁻¹) (a * b * q ^ ((n.1 : ℤ) - 1)) ((q ^ x.1)⁻¹)
        a ((q ^ N)⁻¹) q q := by rfl

/-- Universal boundary normalization `P̌_n(0) = 1` for the `q`-Hahn polynomials. -/
theorem qHahnPoly_zero_right (N : ℕ) {q : ℝ} (hq0 : q ≠ 0) (a b : ℝ) (n : Fin (N + 1)) :
    qHahnPoly N q a b n 0 = 1 := by
  rw [qHahnPoly_apply, QCalculus.phi32_inv_pow_eq_sum_range hq0, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0; obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0; simp
  · simp

/-- Ground-mode constancy `P̌_0(x) = 1` for the `q`-Hahn polynomials. -/
theorem qHahnPoly_zero_left (N : ℕ) {q : ℝ} (hq0 : q ≠ 0) (a b : ℝ) (x : Fin (N + 1)) :
    qHahnPoly N q a b 0 x = 1 := by
  rw [qHahnPoly_apply, QCalculus.phi32_inv_pow_eq_sum_range hq0]; simp

private lemma qPochhammer_inv_pow_ne_zero_of_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {N k : ℕ} (hkN : k ≤ N) : TauCeti.qPochhammer ((q ^ N)⁻¹) q k ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro j hj h
  refine (pow_lt_pow_right_of_lt_one₀ hq0 hq1 (Nat.lt_of_lt_of_le hj hkN)).ne ?_
  calc q ^ N = q ^ N * ((q ^ N)⁻¹ * q ^ j) := by rw [h, mul_one]
    _ = q ^ j := by rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero N hq0.ne'), one_mul]

/-- Right-endpoint reduction `P̌_n(N) = ₂φ₁(q⁻ⁿ, a b qⁿ⁻¹; a | q; q)` independent of `N`. -/
theorem qHahnPoly_last_eq_phi21 (N : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (a b : ℝ)
    (n : Fin (N + 1)) :
    qHahnPoly N q a b n (Fin.last N) =
      QCalculus.phi21 ((q ^ n.1)⁻¹) (a * b * q ^ ((n.1 : ℤ) - 1)) a q q := by
  rw [qHahnPoly_apply, QCalculus.phi32_inv_pow_eq_sum_range hq0.ne',
    QCalculus.phi21_inv_pow_eq_sum_range hq0.ne']
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hqNk := qPochhammer_inv_pow_ne_zero_of_le hq0 hq1
    (Nat.le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) (Nat.le_of_lt_succ n.2))
  simp only [Fin.val_last]
  rw [show TauCeti.qPochhammer q q k *
      (TauCeti.qPochhammer a q k * TauCeti.qPochhammer ((q ^ N)⁻¹) q k) =
    (TauCeti.qPochhammer q q k * TauCeti.qPochhammer a q k) *
      TauCeti.qPochhammer ((q ^ N)⁻¹) q k by ring, mul_div_mul_right _ _ hqNk]

/-- Closed-form right-endpoint value `P̌_n(N) = (-a)^n q^{n(n - 1)/2} (b; q)_n / (a; q)_n`. -/
theorem qHahnPoly_last (N : ℕ) {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha1 : a < 1) (b : ℝ)
    (n : Fin (N + 1)) :
    qHahnPoly N q a b n (Fin.last N) =
      (-a) ^ n.1 * q ^ (n.1.choose 2) *
        (TauCeti.qPochhammer b q n.1 / TauCeti.qPochhammer a q n.1) := by
  rw [qHahnPoly_last_eq_phi21 N hq0 hq1 a b n, QCalculus.phi21_inv_pow_eq_sum_range hq0.ne',
    QCalculus.sum_qChuVandermonde_right hq0.ne' (a * b * q ^ ((n.1 : ℤ) - 1)) a
      (TauCeti.qPochhammer_pos hq1 hq0.le hq1.le n.1).ne'
      (TauCeti.qPochhammer_pos ha1 hq0.le hq1.le n.1).ne']
  rcases n with ⟨_ | m, _⟩; · simp
  dsimp only
  rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega, zpow_natCast]
  have hfac : ∀ j ∈ Finset.range (m + 1),
      a * b * q ^ m - a * q ^ j = (-a) * q ^ j * (1 - b * q ^ (m - j)) := fun j hj ↦ by
    rw [show q ^ m = q ^ j * q ^ (m - j) by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]]; ring
  have hrefl : (∏ j ∈ Finset.range (m + 1), (1 - b * q ^ (m - j))) =
      TauCeti.qPochhammer b q (m + 1) := by
    rw [TauCeti.qPochhammer_def, ← Finset.prod_range_reflect (fun i ↦ 1 - b * q ^ i) (m + 1)]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [show m + 1 - 1 - j = m - j by omega]
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_range, Finset.prod_pow_eq_pow_sum, Finset.sum_range_id,
    ← Nat.choose_two_right (m + 1), hrefl, mul_div_assoc]

/-! ### Section 4: Second-Order Difference Equation and Orthogonality -/

private lemma finDiffOp_sum {N : ℕ} (B D : Fin (N + 1) → ℝ) {ι : Type*} (s : Finset ι)
    (f : ι → Fin (N + 1) → ℝ) (x : Fin (N + 1)) :
    finDiffOp B D (fun y ↦ ∑ k ∈ s, f k y) x = ∑ k ∈ s, finDiffOp B D (f k) x := by
  simp only [finDiffOp_apply]
  split_ifs
  · rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum,
      Finset.sum_add_distrib]
  · rw [← Finset.sum_sub_distrib, Finset.mul_sum]; simp
  · rw [← Finset.sum_sub_distrib, Finset.mul_sum]; simp
  · simp

private lemma finDiffOp_const_mul {N : ℕ} (B D : Fin (N + 1) → ℝ) (c : ℝ)
    (u : Fin (N + 1) → ℝ) (x : Fin (N + 1)) :
    finDiffOp B D (fun y ↦ c * u y) x = c * finDiffOp B D u x := by
  simp only [finDiffOp_apply]; split_ifs <;> ring

private lemma sum_finPhi0_sq_mul_finDiffOp {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (u v : Fin (N + 1) → ℝ) :
    (∑ x : Fin (N + 1), finPhi0 B D x ^ 2 * finDiffOp B D u x * v x) =
      ∑ i : Fin N, finPhi0 B D i.castSucc ^ 2 * B i.castSucc *
        (u i.castSucc - u i.succ) * (v i.castSucc - v i.succ) := by
  have hBD' := (isFinBirthDeathRates_iff B D).mp hBD
  have hstep : ∀ i : Fin N,
      finPhi0 B D i.succ ^ 2 * D i.succ = finPhi0 B D i.castSucc ^ 2 * B i.castSucc := fun i ↦ by
    rw [finPhi0_sq hBD i.succ, finPhi0_sq hBD i.castSucc]
    simp only [Fin.val_succ, Fin.val_castSucc, Finset.prod_range_succ, finRateRatio_of_lt B D i.2]
    change (_ * (B i.castSucc / D i.succ)) * D i.succ = _ * B i.castSucc
    rw [mul_assoc, div_mul_cancel₀ _ (hBD'.2.2.2 i.succ (Nat.succ_pos i.1)).ne']
  have hsplit : (∑ x : Fin (N + 1), finPhi0 B D x ^ 2 * finDiffOp B D u x * v x) =
      (∑ x : Fin (N + 1), finPhi0 B D x ^ 2 *
        (if hx : x.1 < N then B x * (u x - u ⟨x.1 + 1, Nat.succ_lt_succ hx⟩) else 0) * v x) +
      (∑ x : Fin (N + 1), finPhi0 B D x ^ 2 *
        (if 0 < x.1 then D x * (u x - u ⟨x.1 - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) x.2⟩)
          else 0) * v x) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [finDiffOp_apply]; ring
  rw [hsplit, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, mul_zero, zero_mul, add_zero,
    Fin.val_zero, ↓reduceIte, zero_add]
  have h1 : (∑ i : Fin N, finPhi0 B D i.castSucc ^ 2 *
      (if hx : i.castSucc.1 < N then
        B i.castSucc * (u i.castSucc - u ⟨i.castSucc.1 + 1, Nat.succ_lt_succ hx⟩) else 0) *
      v i.castSucc) =
      ∑ i : Fin N, finPhi0 B D i.castSucc ^ 2 * B i.castSucc *
        (u i.castSucc - u i.succ) * v i.castSucc :=
    Finset.sum_congr rfl fun i _ ↦ by
      simp only [Fin.val_castSucc, i.2, ↓reduceDIte]
      change finPhi0 B D i.castSucc ^ 2 * (B i.castSucc * (u i.castSucc - u i.succ)) *
        v i.castSucc = _; ring
  have h2 : (∑ i : Fin N, finPhi0 B D i.succ ^ 2 *
      (if 0 < i.succ.1 then
        D i.succ *
          (u i.succ - u ⟨i.succ.1 - 1, Nat.lt_of_le_of_lt (Nat.pred_le i.succ.1) i.succ.2⟩)
      else 0) * v i.succ) =
      ∑ i : Fin N, finPhi0 B D i.castSucc ^ 2 * B i.castSucc *
        (u i.succ - u i.castSucc) * v i.succ :=
    Finset.sum_congr rfl fun i _ ↦ by
      simp only [Fin.val_succ, Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel]
      rw [show (⟨i.1, Nat.lt_of_le_of_lt (Nat.pred_le (i.1 + 1)) i.succ.2⟩ : Fin (N + 1)) =
        i.castSucc from rfl, ← mul_assoc, hstep i]
  rw [h1, h2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma finDiffOp_selfAdjoint {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (u v : Fin (N + 1) → ℝ) :
    (∑ x : Fin (N + 1), finPhi0 B D x ^ 2 * finDiffOp B D u x * v x) =
      ∑ x : Fin (N + 1), finPhi0 B D x ^ 2 * u x * finDiffOp B D v x := by
  rw [sum_finPhi0_sq_mul_finDiffOp hBD u v,
    show (∑ x : Fin (N + 1), finPhi0 B D x ^ 2 * u x * finDiffOp B D v x) =
      ∑ x : Fin (N + 1), finPhi0 B D x ^ 2 * finDiffOp B D v x * u x from
      Finset.sum_congr rfl fun _ _ ↦ by ring,
    sum_finPhi0_sq_mul_finDiffOp hBD v u]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma qPochhammer_basis_diff_succ {N : ℕ} {q : ℝ} (hq0 : q ≠ 0) (k : ℕ)
    {x : Fin (N + 1)} (hx : x.1 < N) :
    TauCeti.qPochhammer ((q ^ x.1)⁻¹) q (k + 1) -
        TauCeti.qPochhammer ((q ^ (⟨x.1 + 1, Nat.succ_lt_succ hx⟩ : Fin (N + 1)).1)⁻¹) q (k + 1) =
      (q ^ x.1)⁻¹ * (q⁻¹ - q ^ k) * TauCeti.qPochhammer ((q ^ x.1)⁻¹) q k := by
  simp only
  rw [TauCeti.qPochhammer_succ ((q ^ x.1)⁻¹) q k,
    TauCeti.qPochhammer_succ_left ((q ^ (x.1 + 1))⁻¹) q k,
    show (q ^ (x.1 + 1))⁻¹ * q = (q ^ x.1)⁻¹ by
      rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ hq0, mul_one],
    show (q ^ (x.1 + 1))⁻¹ = q⁻¹ * (q ^ x.1)⁻¹ by rw [pow_succ, mul_inv, mul_comm]]
  ring

private lemma qPochhammer_basis_diff_pred {N : ℕ} {q : ℝ} (hq0 : q ≠ 0) (k : ℕ)
    {x : Fin (N + 1)} (hx : 0 < x.1) :
    (1 - q ^ x.1) * (TauCeti.qPochhammer ((q ^ x.1)⁻¹) q (k + 1) -
        TauCeti.qPochhammer
          ((q ^ (⟨x.1 - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) x.2⟩ : Fin (N + 1)).1)⁻¹)
          q (k + 1)) =
      -(q ^ (k + 1) - 1) * TauCeti.qPochhammer ((q ^ x.1)⁻¹) q (k + 1) := by
  simp only
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
  rw [hm, Nat.succ_eq_add_one, Nat.add_sub_cancel,
    TauCeti.qPochhammer_succ_left ((q ^ (m + 1))⁻¹) q k,
    show (q ^ (m + 1))⁻¹ * q = (q ^ m)⁻¹ by
      rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ hq0, mul_one],
    TauCeti.qPochhammer_succ ((q ^ m)⁻¹) q k, pow_succ q m, pow_succ q k, mul_inv]
  field_simp [hq0, pow_ne_zero m hq0]; ring

private lemma qHahn_finDiffOp_basis (N : ℕ) {q : ℝ} (hq0 : q ≠ 0) (a b : ℝ) (k : ℕ)
    (x : Fin (N + 1)) :
    finDiffOp (qHahnB N q a) (qHahnD N q a b)
        (fun y ↦ TauCeti.qPochhammer ((q ^ y.1)⁻¹) q (k + 1)) x =
      ((q ^ (k + 1))⁻¹ - 1) * (1 - a * b * q ^ k) *
        TauCeti.qPochhammer ((q ^ x.1)⁻¹) q (k + 1) +
      (1 - (q ^ (k + 1))⁻¹) * (1 - a * q ^ k) * (1 - (q ^ N)⁻¹ * q ^ k) *
        TauCeti.qPochhammer ((q ^ x.1)⁻¹) q k := by
  rw [finDiffOp_apply]
  have hB : (if hx : x.1 < N then
      qHahnB N q a x * (TauCeti.qPochhammer ((q ^ x.1)⁻¹) q (k + 1) -
        TauCeti.qPochhammer ((q ^ (⟨x.1 + 1, Nat.succ_lt_succ hx⟩ : Fin (N + 1)).1)⁻¹) q (k + 1))
      else 0) =
      qHahnB N q a x * ((q ^ x.1)⁻¹ * (q⁻¹ - q ^ k) *
        TauCeti.qPochhammer ((q ^ x.1)⁻¹) q k) := by
    split_ifs with hx
    · rw [qPochhammer_basis_diff_succ hq0 k hx]
    · rw [show x = Fin.last N from Fin.ext (by simp only [Fin.val_last]; have := x.2; omega)]
      simp [qHahnB_apply]
  have hD : (if 0 < x.1 then
      qHahnD N q a b x * (TauCeti.qPochhammer ((q ^ x.1)⁻¹) q (k + 1) -
        TauCeti.qPochhammer
          ((q ^ (⟨x.1 - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) x.2⟩ : Fin (N + 1)).1)⁻¹) q (k + 1))
      else 0) =
      -(a * q⁻¹ * (q ^ ((x.1 : ℤ) - (N : ℤ)) - b)) * (q ^ (k + 1) - 1) *
        TauCeti.qPochhammer ((q ^ x.1)⁻¹) q (k + 1) := by
    split_ifs with hx0
    · calc qHahnD N q a b x * (TauCeti.qPochhammer ((q ^ x.1)⁻¹) q (k + 1) -
              TauCeti.qPochhammer
                ((q ^ (⟨x.1 - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) x.2⟩ : Fin (N + 1)).1)⁻¹)
                q (k + 1))
          = a * q⁻¹ * (q ^ ((x.1 : ℤ) - (N : ℤ)) - b) *
              ((1 - q ^ x.1) * (TauCeti.qPochhammer ((q ^ x.1)⁻¹) q (k + 1) -
                TauCeti.qPochhammer
                  ((q ^ (⟨x.1 - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) x.2⟩ : Fin (N + 1)).1)⁻¹)
                  q (k + 1))) := by rw [qHahnD_apply]; ring
        _ = _ := by rw [qPochhammer_basis_diff_pred hq0 k hx0]; ring
    · rw [show x.1 = 0 by omega]; simp
  rw [hB, hD, qHahnB_apply, TauCeti.qPochhammer_succ ((q ^ x.1)⁻¹) q k,
    sub_eq_add_neg (x.1 : ℤ) (N : ℤ), zpow_add₀ hq0, zpow_natCast, zpow_neg, zpow_natCast,
    pow_succ q k, mul_inv]
  field_simp [hq0, pow_ne_zero x.1 hq0, pow_ne_zero N hq0, pow_ne_zero k hq0]; ring

private def qHahnCoeff (N : ℕ) (q a b : ℝ) (n k : ℕ) : ℝ :=
  (TauCeti.qPochhammer ((q ^ n)⁻¹) q k *
      TauCeti.qPochhammer (a * b * q ^ ((n : ℤ) - 1)) q k /
    (TauCeti.qPochhammer q q k *
      (TauCeti.qPochhammer a q k * TauCeti.qPochhammer ((q ^ N)⁻¹) q k))) * q ^ k

private lemma qHahnDen_ne_zero (N : ℕ) {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha1 : a < 1)
    {k : ℕ} (hkN : k ≤ N) :
    TauCeti.qPochhammer q q k *
      (TauCeti.qPochhammer a q k * TauCeti.qPochhammer ((q ^ N)⁻¹) q k) ≠ 0 :=
  mul_ne_zero (TauCeti.qPochhammer_pos hq1 hq0.le hq1.le k).ne'
    (mul_ne_zero (TauCeti.qPochhammer_pos ha1 hq0.le hq1.le k).ne'
      (qPochhammer_inv_pow_ne_zero_of_le hq0 hq1 hkN))

private lemma mul_div_mul_cancel_aux {u d w : ℝ} (hd : d ≠ 0) : u / d * w * d = u * w := by
  rw [mul_right_comm, div_mul_cancel₀ _ hd]

/-- Second-order difference eigenvalue equation `(ℋ̃ P̌_n)(x) = ℰ(n) P̌_n(x)` for the `q`-Hahn
polynomials on `Fin (N + 1)`. -/
theorem qHahnPoly_finDiffOp (N : ℕ) {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha1 : a < 1)
    (b : ℝ) (n x : Fin (N + 1)) :
    finDiffOp (qHahnB N q a) (qHahnD N q a b) (qHahnPoly N q a b n) x =
      qHahnEigenvalue q a b n * qHahnPoly N q a b n x := by
  have hpoly : ∀ y : Fin (N + 1), qHahnPoly N q a b n y = ∑ k ∈ Finset.range (n.1 + 1),
      qHahnCoeff N q a b n.1 k * TauCeti.qPochhammer ((q ^ y.1)⁻¹) q k := fun y ↦ by
    rw [qHahnPoly_apply, QCalculus.phi32_inv_pow_eq_sum_range hq0.ne']
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [qHahnCoeff]; ring
  rw [show qHahnPoly N q a b n = fun y ↦ ∑ k ∈ Finset.range (n.1 + 1),
      qHahnCoeff N q a b n.1 k * TauCeti.qPochhammer ((q ^ y.1)⁻¹) q k from funext hpoly,
    finDiffOp_sum]
  dsimp only
  simp_rw [finDiffOp_const_mul]
  rw [Finset.sum_range_succ' _ n.1,
    show finDiffOp (qHahnB N q a) (qHahnD N q a b)
      (fun y ↦ TauCeti.qPochhammer ((q ^ y.1)⁻¹) q 0) x = 0 by simp [finDiffOp_apply],
    mul_zero, add_zero]
  have hstep : ∀ k ∈ Finset.range n.1,
      qHahnCoeff N q a b n.1 (k + 1) *
          ((1 - (q ^ (k + 1))⁻¹) * (1 - a * q ^ k) * (1 - (q ^ N)⁻¹ * q ^ k)) =
        (qHahnEigenvalue q a b n -
          ((q ^ k)⁻¹ - 1) * (1 - a * b * q ^ ((k : ℤ) - 1))) * qHahnCoeff N q a b n.1 k := by
    intro k hk
    have hkN : k + 1 ≤ N := Nat.le_trans (Finset.mem_range.mp hk) (Nat.le_of_lt_succ n.2)
    have hden1 := qHahnDen_ne_zero N hq0 hq1 ha1 hkN
    have hden0 := qHahnDen_ne_zero N hq0 hq1 ha1 (Nat.le_of_succ_le hkN)
    apply mul_right_cancel₀ hden1
    have hl : qHahnCoeff N q a b n.1 (k + 1) *
        ((1 - (q ^ (k + 1))⁻¹) * (1 - a * q ^ k) * (1 - (q ^ N)⁻¹ * q ^ k)) *
        (TauCeti.qPochhammer q q (k + 1) *
          (TauCeti.qPochhammer a q (k + 1) * TauCeti.qPochhammer ((q ^ N)⁻¹) q (k + 1))) =
      TauCeti.qPochhammer ((q ^ n.1)⁻¹) q (k + 1) *
        TauCeti.qPochhammer (a * b * q ^ ((n.1 : ℤ) - 1)) q (k + 1) * q ^ (k + 1) *
        ((1 - (q ^ (k + 1))⁻¹) * (1 - a * q ^ k) * (1 - (q ^ N)⁻¹ * q ^ k)) := by
      dsimp only [qHahnCoeff]
      rw [mul_right_comm _ ((1 - (q ^ (k + 1))⁻¹) * (1 - a * q ^ k) * (1 - (q ^ N)⁻¹ * q ^ k)) _,
        mul_div_mul_cancel_aux hden1]
    have hr : (qHahnEigenvalue q a b n - ((q ^ k)⁻¹ - 1) * (1 - a * b * q ^ ((k : ℤ) - 1))) *
        qHahnCoeff N q a b n.1 k *
        (TauCeti.qPochhammer q q (k + 1) *
          (TauCeti.qPochhammer a q (k + 1) * TauCeti.qPochhammer ((q ^ N)⁻¹) q (k + 1))) =
      (qHahnEigenvalue q a b n - ((q ^ k)⁻¹ - 1) * (1 - a * b * q ^ ((k : ℤ) - 1))) *
        (TauCeti.qPochhammer ((q ^ n.1)⁻¹) q k *
          TauCeti.qPochhammer (a * b * q ^ ((n.1 : ℤ) - 1)) q k * q ^ k) *
        ((1 - q * q ^ k) * (1 - a * q ^ k) * (1 - (q ^ N)⁻¹ * q ^ k)) := by
      rw [TauCeti.qPochhammer_succ q q k, TauCeti.qPochhammer_succ a q k,
        TauCeti.qPochhammer_succ ((q ^ N)⁻¹) q k]
      calc _ = (qHahnEigenvalue q a b n - ((q ^ k)⁻¹ - 1) * (1 - a * b * q ^ ((k : ℤ) - 1))) *
            (qHahnCoeff N q a b n.1 k * (TauCeti.qPochhammer q q k *
              (TauCeti.qPochhammer a q k * TauCeti.qPochhammer ((q ^ N)⁻¹) q k))) *
            ((1 - q * q ^ k) * (1 - a * q ^ k) * (1 - (q ^ N)⁻¹ * q ^ k)) := by ring
        _ = _ := by dsimp only [qHahnCoeff]; rw [mul_div_mul_cancel_aux hden0]
    rw [hl, hr, qHahnEigenvalue_apply, TauCeti.qPochhammer_succ ((q ^ n.1)⁻¹) q k,
      TauCeti.qPochhammer_succ (a * b * q ^ ((n.1 : ℤ) - 1)) q k, pow_succ q k, mul_inv,
      sub_eq_add_neg (n.1 : ℤ) 1, zpow_add₀ hq0.ne', zpow_natCast, zpow_neg_one,
      sub_eq_add_neg (k : ℤ) 1, zpow_add₀ hq0.ne', zpow_natCast, zpow_neg_one]
    field_simp [hq0.ne', pow_ne_zero k hq0.ne', pow_ne_zero n.1 hq0.ne', pow_ne_zero N hq0.ne']
    ring
  have hexpand : (∑ k ∈ Finset.range n.1,
      qHahnCoeff N q a b n.1 (k + 1) * finDiffOp (qHahnB N q a) (qHahnD N q a b)
        (fun y ↦ TauCeti.qPochhammer ((q ^ y.1)⁻¹) q (k + 1)) x) =
      (∑ k ∈ Finset.range n.1,
        ((q ^ (k + 1))⁻¹ - 1) * (1 - a * b * q ^ k) * qHahnCoeff N q a b n.1 (k + 1) *
          TauCeti.qPochhammer ((q ^ x.1)⁻¹) q (k + 1)) +
      (∑ k ∈ Finset.range n.1,
        (qHahnEigenvalue q a b n - ((q ^ k)⁻¹ - 1) * (1 - a * b * q ^ ((k : ℤ) - 1))) *
          qHahnCoeff N q a b n.1 k * TauCeti.qPochhammer ((q ^ x.1)⁻¹) q k) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [qHahn_finDiffOp_basis N hq0.ne' a b k x, mul_add, ← hstep k hk]; ring
  have h1 : (∑ k ∈ Finset.range n.1,
      ((q ^ (k + 1))⁻¹ - 1) * (1 - a * b * q ^ k) * qHahnCoeff N q a b n.1 (k + 1) *
        TauCeti.qPochhammer ((q ^ x.1)⁻¹) q (k + 1)) =
      ∑ k ∈ Finset.range (n.1 + 1),
        ((q ^ k)⁻¹ - 1) * (1 - a * b * q ^ ((k : ℤ) - 1)) * qHahnCoeff N q a b n.1 k *
          TauCeti.qPochhammer ((q ^ x.1)⁻¹) q k := by
    rw [Finset.sum_range_succ' _ n.1]
    simp only [pow_zero, inv_one, sub_self, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, zpow_natCast]
  have h2 : (∑ k ∈ Finset.range n.1,
      (qHahnEigenvalue q a b n - ((q ^ k)⁻¹ - 1) * (1 - a * b * q ^ ((k : ℤ) - 1))) *
        qHahnCoeff N q a b n.1 k * TauCeti.qPochhammer ((q ^ x.1)⁻¹) q k) =
      ∑ k ∈ Finset.range (n.1 + 1),
        (qHahnEigenvalue q a b n - ((q ^ k)⁻¹ - 1) * (1 - a * b * q ^ ((k : ℤ) - 1))) *
          qHahnCoeff N q a b n.1 k * TauCeti.qPochhammer ((q ^ x.1)⁻¹) q k := by
    rw [Finset.sum_range_succ _ n.1, qHahnEigenvalue_apply, sub_self, zero_mul, zero_mul,
      add_zero]
  rw [hexpand, h1, h2, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma qHahnPoly_orthogonal_of_ne (N : ℕ) {q a b : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    {n m : Fin (N + 1)} (hnm : n ≠ m) :
    (∑ x : Fin (N + 1), finPhi0 (qHahnB N q a) (qHahnD N q a b) x ^ 2 *
      qHahnPoly N q a b n x * qHahnPoly N q a b m x) = 0 := by
  have hsa := finDiffOp_selfAdjoint (qHahn_isFinBirthDeathRates N hq0 hq1 ha0 ha1 hb0 hb1)
    (qHahnPoly N q a b n) (qHahnPoly N q a b m)
  have hl : (∑ x : Fin (N + 1), finPhi0 (qHahnB N q a) (qHahnD N q a b) x ^ 2 *
      finDiffOp (qHahnB N q a) (qHahnD N q a b) (qHahnPoly N q a b n) x *
        qHahnPoly N q a b m x) =
      qHahnEigenvalue q a b n * ∑ x : Fin (N + 1),
        finPhi0 (qHahnB N q a) (qHahnD N q a b) x ^ 2 *
          qHahnPoly N q a b n x * qHahnPoly N q a b m x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by
      rw [qHahnPoly_finDiffOp N hq0 hq1 ha1 b n x]; ring
  have hr : (∑ x : Fin (N + 1), finPhi0 (qHahnB N q a) (qHahnD N q a b) x ^ 2 *
      qHahnPoly N q a b n x *
        finDiffOp (qHahnB N q a) (qHahnD N q a b) (qHahnPoly N q a b m) x) =
      qHahnEigenvalue q a b m * ∑ x : Fin (N + 1),
        finPhi0 (qHahnB N q a) (qHahnD N q a b) x ^ 2 *
          qHahnPoly N q a b n x * qHahnPoly N q a b m x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by
      rw [qHahnPoly_finDiffOp N hq0 hq1 ha1 b m x]; ring
  rw [hl, hr] at hsa
  have hne := (qHahnEigenvalue_strictMono hq0 hq1 ha0 ha1 hb0 hb1).injective.ne hnm
  exact (mul_eq_zero.mp (by linear_combination hsa :
    (qHahnEigenvalue q a b n - qHahnEigenvalue q a b m) * _ = 0)).resolve_left
      (sub_ne_zero.mpr hne)

private def qHahnRecA (N : ℕ) (q a b : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then (1 - a) * (1 - (q ^ N)⁻¹) / (1 - a * b)
  else (1 - a * b * q ^ (n - 1)) * (1 - a * q ^ n) * (1 - (q ^ N)⁻¹ * q ^ n) /
    ((1 - a * b * q ^ (2 * n - 1)) * (1 - a * b * q ^ (2 * n)))

private def qHahnRecC (N : ℕ) (q a b : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0
  else -a * (q ^ N)⁻¹ * q ^ (n - 1) * (1 - q ^ n) * (1 - b * q ^ (n - 1)) *
      (1 - a * b * q ^ (n + N - 1)) /
    ((1 - a * b * q ^ (2 * n - 2)) * (1 - a * b * q ^ (2 * n - 1)))

private lemma qHahnRecA_zero (N : ℕ) (q a b : ℝ) :
    qHahnRecA N q a b 0 = (1 - a) * (1 - (q ^ N)⁻¹) / (1 - a * b) := rfl

private lemma qHahnRecA_succ (N : ℕ) (q a b : ℝ) (m : ℕ) :
    qHahnRecA N q a b (m + 1) =
      (1 - a * b * q ^ m) * (1 - a * q ^ (m + 1)) * (1 - (q ^ N)⁻¹ * q ^ (m + 1)) /
        ((1 - a * b * q ^ (2 * m + 1)) * (1 - a * b * q ^ (2 * m + 2))) := by
  simp only [qHahnRecA, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 1) = 2 * m + 2 by omega]

private lemma qHahnRecC_zero (N : ℕ) (q a b : ℝ) : qHahnRecC N q a b 0 = 0 := rfl

private lemma qHahnRecC_succ (N : ℕ) (q a b : ℝ) (m : ℕ) :
    qHahnRecC N q a b (m + 1) =
      -a * (q ^ N)⁻¹ * q ^ m * (1 - q ^ (m + 1)) * (1 - b * q ^ m) *
        (1 - a * b * q ^ (m + N)) /
        ((1 - a * b * q ^ (2 * m)) * (1 - a * b * q ^ (2 * m + 1))) := by
  simp only [qHahnRecC, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
    show m + 1 + N - 1 = m + N by omega, show 2 * (m + 1) - 2 = 2 * m by omega,
    show 2 * (m + 1) - 1 = 2 * m + 1 by omega]

private lemma one_sub_ab_pow_ne_zero {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (m : ℕ) :
    1 - a * b * q ^ m ≠ 0 := by
  have hab : a * b < 1 := by nlinarith
  exact sub_ne_zero.mpr
    ((mul_le_of_le_one_right (mul_pos ha0 hb0).le (pow_le_one₀ hq0.le hq1.le)).trans_lt hab).ne'

private lemma qHahnPoly_eq_sum_range_N (N : ℕ) {q : ℝ} (hq0 : q ≠ 0) (a b : ℝ)
    (n x : Fin (N + 1)) :
    qHahnPoly N q a b n x = ∑ k ∈ Finset.range (N + 1),
      qHahnCoeff N q a b n.1 k * TauCeti.qPochhammer ((q ^ x.1)⁻¹) q k := by
  rw [qHahnPoly_apply, QCalculus.phi32_inv_pow_eq_sum_range hq0,
    ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.le_of_lt_succ n.2)))]
  · exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [qHahnCoeff]; ring
  · intro k _ hkn; rw [Finset.mem_range, not_lt] at hkn
    simp [qHahnCoeff, QCalculus.qPochhammer_inv_pow_eq_zero_of_lt hq0 hkn]

private lemma qHahnCoeff_three_term (N : ℕ) {q a b : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    {n k : ℕ} (hk : k ≤ N) :
    ((q ^ k)⁻¹ - 1) * qHahnCoeff N q a b n k -
        (if k = 0 then 0 else (q ^ (k - 1))⁻¹ * qHahnCoeff N q a b n (k - 1)) =
      qHahnRecA N q a b n * qHahnCoeff N q a b (n + 1) k -
        (qHahnRecA N q a b n + qHahnRecC N q a b n) * qHahnCoeff N q a b n k +
        qHahnRecC N q a b n * qHahnCoeff N q a b (n - 1) k := by
  rcases k with _ | j
  · simp only [↓reduceIte, qHahnCoeff, TauCeti.qPochhammer_zero, pow_zero, inv_one, sub_self,
      mul_one, div_one]; ring
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hD1 := qHahnDen_ne_zero N hq0 hq1 ha1 hk
    have hD0 := qHahnDen_ne_zero N hq0 hq1 ha1 (Nat.le_of_succ_le hk)
    rcases n with _ | m
    · rcases j with _ | i
      · rw [Nat.zero_add, qHahnRecA_zero, qHahnRecC_zero]
        simp only [qHahnCoeff, TauCeti.qPochhammer_zero, TauCeti.qPochhammer_one, pow_zero,
          pow_one, inv_one, sub_self, zero_mul, zero_div, add_zero, mul_one, div_one,
          Int.ofNat_one, zpow_zero]
        have h1ab : 1 - a * b ≠ 0 := sub_ne_zero.mpr (by nlinarith : a * b < 1).ne'
        have hd1 : (1 - q) * ((1 - a) * (1 - (q ^ N)⁻¹)) ≠ 0 := by simpa using hD1
        apply mul_right_cancel₀ (mul_ne_zero h1ab hd1)
        calc ((q⁻¹ - 1) * 0 - 1) * ((1 - a * b) * ((1 - q) * ((1 - a) * (1 - (q ^ N)⁻¹))))
            = -((1 - a * b) * ((1 - q) * ((1 - a) * (1 - (q ^ N)⁻¹)))) := by ring
          _ = ((1 - a) * (1 - (q ^ N)⁻¹) / (1 - a * b) * (1 - a * b)) *
                ((1 - q⁻¹) * (1 - a * b) / ((1 - q) * ((1 - a) * (1 - (q ^ N)⁻¹))) *
                  ((1 - q) * ((1 - a) * (1 - (q ^ N)⁻¹))) * q) := by
              rw [div_mul_cancel₀ _ h1ab, div_mul_cancel₀ _ hd1]; field_simp [hq0.ne']; ring
          _ = _ := by ring
      · rw [qHahnRecC_zero]
        have hz0 : qHahnCoeff N q a b 0 (i + 2) = 0 := by simp [qHahnCoeff]
        have hz1 : qHahnCoeff N q a b 0 (i + 1) = 0 := by simp [qHahnCoeff]
        have hz2 : qHahnCoeff N q a b 1 (i + 2) = 0 := by
          dsimp only [qHahnCoeff]
          rw [QCalculus.qPochhammer_inv_pow_eq_zero_of_lt hq0.ne' (by omega : 1 < i + 2)]; simp
        rw [hz0, hz1, hz2]; ring
    · have hd0 := one_sub_ab_pow_ne_zero hq0 hq1 ha0 ha1 hb0 hb1 (2 * m)
      have hd1 := one_sub_ab_pow_ne_zero hq0 hq1 ha0 ha1 hb0 hb1 (2 * m + 1)
      have hd2 := one_sub_ab_pow_ne_zero hq0 hq1 ha0 ha1 hb0 hb1 (2 * m + 2)
      set P1 := TauCeti.qPochhammer ((q ^ (m + 1))⁻¹) q j
      set P2 := TauCeti.qPochhammer (a * b * q ^ m) q j
      set D1 := TauCeti.qPochhammer q q (j + 1) *
        (TauCeti.qPochhammer a q (j + 1) * TauCeti.qPochhammer ((q ^ N)⁻¹) q (j + 1))
      have hexp1 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
      have hexp2 : ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) := by omega
      have hc_prev : qHahnCoeff N q a b (m + 1) j * D1 =
          P1 * P2 * ((1 - q * q ^ j) * (1 - a * q ^ j) * (1 - (q ^ N)⁻¹ * q ^ j)) * q ^ j := by
        dsimp only [qHahnCoeff, D1]
        rw [hexp1, zpow_natCast, TauCeti.qPochhammer_succ q q j, TauCeti.qPochhammer_succ a q j,
          TauCeti.qPochhammer_succ ((q ^ N)⁻¹) q j]
        calc _ = (P1 * P2 / (TauCeti.qPochhammer q q j * (TauCeti.qPochhammer a q j *
                TauCeti.qPochhammer ((q ^ N)⁻¹) q j)) * q ^ j *
              (TauCeti.qPochhammer q q j * (TauCeti.qPochhammer a q j *
                TauCeti.qPochhammer ((q ^ N)⁻¹) q j))) *
              ((1 - q * q ^ j) * (1 - a * q ^ j) * (1 - (q ^ N)⁻¹ * q ^ j)) := by ring
          _ = _ := by rw [mul_div_mul_cancel_aux hD0]; ring
      have hc_curr : qHahnCoeff N q a b (m + 1) (j + 1) * D1 =
          P1 * (1 - (q ^ (m + 1))⁻¹ * q ^ j) * (P2 * (1 - a * b * q ^ m * q ^ j)) *
            q ^ (j + 1) := by
        dsimp only [qHahnCoeff]
        rw [hexp1, zpow_natCast, TauCeti.qPochhammer_succ ((q ^ (m + 1))⁻¹) q j,
          TauCeti.qPochhammer_succ (a * b * q ^ m) q j, mul_div_mul_cancel_aux hD1]
      have hc_next : (1 - a * b * q ^ m) * qHahnCoeff N q a b (m + 2) (j + 1) * D1 =
          (1 - (q ^ (m + 2))⁻¹) * P1 *
            (P2 * (1 - a * b * q ^ m * q ^ j) * (1 - a * b * q ^ m * q ^ (j + 1))) *
            q ^ (j + 1) := by
        dsimp only [qHahnCoeff]
        have hp : TauCeti.qPochhammer ((q ^ (m + 2))⁻¹) q (j + 1) =
            (1 - (q ^ (m + 2))⁻¹) * P1 := by
          rw [TauCeti.qPochhammer_succ_left,
            show (q ^ (m + 2))⁻¹ * q = (q ^ (m + 1))⁻¹ by
              rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ hq0.ne', mul_one]]
        have hq_up : (1 - a * b * q ^ m) *
            TauCeti.qPochhammer (a * b * q ^ (m + 1)) q (j + 1) =
            P2 * (1 - a * b * q ^ m * q ^ j) * (1 - a * b * q ^ m * q ^ (j + 1)) := by
          rw [show a * b * q ^ (m + 1) = a * b * q ^ m * q by rw [pow_succ]; ring,
            ← TauCeti.qPochhammer_succ_left (a * b * q ^ m) q (j + 1),
            TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ]
        rw [hexp2, zpow_natCast, hp, mul_assoc (1 - a * b * q ^ m),
          mul_div_mul_cancel_aux hD1, ← mul_assoc,
          show (1 - a * b * q ^ m) * ((1 - (q ^ (m + 2))⁻¹) * P1 *
            TauCeti.qPochhammer (a * b * q ^ (m + 1)) q (j + 1)) =
            (1 - (q ^ (m + 2))⁻¹) * P1 *
              ((1 - a * b * q ^ m) * TauCeti.qPochhammer (a * b * q ^ (m + 1)) q (j + 1)) by ring,
          hq_up]
      have hc_down : (1 - q ^ (m + 1)) * qHahnCoeff N q a b m (j + 1) * D1 =
          -q ^ (m + 1) * (P1 * (1 - (q ^ (m + 1))⁻¹ * q ^ j) *
            (1 - (q ^ (m + 1))⁻¹ * q ^ (j + 1))) *
            ((1 - a * b * q ^ m * q⁻¹) * P2) * q ^ (j + 1) := by
        dsimp only [qHahnCoeff]
        have hp : (1 - q ^ (m + 1)) * TauCeti.qPochhammer ((q ^ m)⁻¹) q (j + 1) =
            -q ^ (m + 1) * (P1 * (1 - (q ^ (m + 1))⁻¹ * q ^ j) *
              (1 - (q ^ (m + 1))⁻¹ * q ^ (j + 1))) := by
          have h1 : 1 - q ^ (m + 1) = -q ^ (m + 1) * (1 - (q ^ (m + 1))⁻¹) := by
            field_simp [pow_ne_zero (m + 1) hq0.ne']; ring
          rw [h1, mul_assoc, show (q ^ m)⁻¹ = (q ^ (m + 1))⁻¹ * q by
              rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ hq0.ne', mul_one],
            ← TauCeti.qPochhammer_succ_left ((q ^ (m + 1))⁻¹) q (j + 1),
            TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ]
        have hq_dn : TauCeti.qPochhammer (a * b * q ^ ((m : ℤ) - 1)) q (j + 1) =
            (1 - a * b * q ^ m * q⁻¹) * P2 := by
          rw [sub_eq_add_neg (m : ℤ) 1, zpow_add₀ hq0.ne', zpow_natCast, zpow_neg_one,
            ← mul_assoc, TauCeti.qPochhammer_succ_left,
            show a * b * q ^ m * q⁻¹ * q = a * b * q ^ m by
              rw [mul_assoc, inv_mul_cancel₀ hq0.ne', mul_one]]
        rw [hq_dn, mul_assoc (1 - q ^ (m + 1)), mul_div_mul_cancel_aux hD1, ← mul_assoc,
          ← mul_assoc, hp]
      rw [Nat.add_sub_cancel, qHahnRecA_succ, qHahnRecC_succ]
      set E0 := 1 - a * b * q ^ (2 * m)
      set E1 := 1 - a * b * q ^ (2 * m + 1)
      set E2 := 1 - a * b * q ^ (2 * m + 2)
      apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero hd0 hd1) hd2) hD1)
      have hA_cl : ∀ u : ℝ,
          (1 - a * b * q ^ m) * (1 - a * q ^ (m + 1)) * (1 - (q ^ N)⁻¹ * q ^ (m + 1)) /
            (E1 * E2) * u * (E0 * E1 * E2 * D1) =
          (1 - a * q ^ (m + 1)) * (1 - (q ^ N)⁻¹ * q ^ (m + 1)) * E0 *
            ((1 - a * b * q ^ m) * u * D1) := fun u ↦ by
        calc _ = ((1 - a * b * q ^ m) * (1 - a * q ^ (m + 1)) * (1 - (q ^ N)⁻¹ * q ^ (m + 1)) /
              (E1 * E2) * (E1 * E2)) * (E0 * u * D1) := by ring
          _ = _ := by rw [div_mul_cancel₀ _ (mul_ne_zero hd1 hd2)]; ring
      have hC_cl : ∀ u : ℝ,
          -a * (q ^ N)⁻¹ * q ^ m * (1 - q ^ (m + 1)) * (1 - b * q ^ m) *
            (1 - a * b * q ^ (m + N)) / (E0 * E1) * u * (E0 * E1 * E2 * D1) =
          -a * (q ^ N)⁻¹ * q ^ m * (1 - b * q ^ m) * (1 - a * b * q ^ (m + N)) * E2 *
            ((1 - q ^ (m + 1)) * u * D1) := fun u ↦ by
        calc _ = (-a * (q ^ N)⁻¹ * q ^ m * (1 - q ^ (m + 1)) * (1 - b * q ^ m) *
              (1 - a * b * q ^ (m + N)) / (E0 * E1) * (E0 * E1)) * (E2 * u * D1) := by ring
          _ = _ := by rw [div_mul_cancel₀ _ (mul_ne_zero hd0 hd1)]; ring
      calc (((q ^ (j + 1))⁻¹ - 1) * qHahnCoeff N q a b (m + 1) (j + 1) -
              (q ^ j)⁻¹ * qHahnCoeff N q a b (m + 1) j) * (E0 * E1 * E2 * D1)
          = (((q ^ (j + 1))⁻¹ - 1) * (qHahnCoeff N q a b (m + 1) (j + 1) * D1) -
              (q ^ j)⁻¹ * (qHahnCoeff N q a b (m + 1) j * D1)) * (E0 * E1 * E2) := by ring
        _ = (1 - a * q ^ (m + 1)) * (1 - (q ^ N)⁻¹ * q ^ (m + 1)) * E0 *
              ((1 - a * b * q ^ m) * qHahnCoeff N q a b (m + 2) (j + 1) * D1) -
            ((1 - a * q ^ (m + 1)) * (1 - (q ^ N)⁻¹ * q ^ (m + 1)) * E0 * (1 - a * b * q ^ m) +
              (-a * (q ^ N)⁻¹ * q ^ m * (1 - b * q ^ m) * (1 - a * b * q ^ (m + N)) * E2 *
                (1 - q ^ (m + 1)))) * (qHahnCoeff N q a b (m + 1) (j + 1) * D1) +
            (-a * (q ^ N)⁻¹ * q ^ m * (1 - b * q ^ m) * (1 - a * b * q ^ (m + N)) * E2 *
              ((1 - q ^ (m + 1)) * qHahnCoeff N q a b m (j + 1) * D1)) := by
            rw [hc_prev, hc_curr, hc_next, hc_down]
            dsimp only [E0, E1, E2]
            rw [pow_succ q (2 * m + 1), pow_succ q (2 * m), show 2 * m = m + m by omega,
              pow_add q m m, pow_succ q (m + 1), pow_succ q m, pow_succ q j, pow_add q m N,
              mul_inv, mul_inv, mul_inv]
            field_simp [hq0.ne', pow_ne_zero m hq0.ne', pow_ne_zero j hq0.ne',
              pow_ne_zero N hq0.ne']
            ring
        _ = _ := by
            symm
            rw [add_mul, sub_mul, add_mul, add_mul, hA_cl, hA_cl, hC_cl, hC_cl]
            ring

private lemma qHahnPoly_three_term (N : ℕ) {q a b : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (n x : Fin (N + 1)) :
    ((q ^ x.1)⁻¹ - 1) * qHahnPoly N q a b n x =
      (if hn : n.1 < N then
        qHahnRecA N q a b n.1 * qHahnPoly N q a b ⟨n.1 + 1, Nat.succ_lt_succ hn⟩ x else 0) -
      (qHahnRecA N q a b n.1 + qHahnRecC N q a b n.1) * qHahnPoly N q a b n x +
      (if 0 < n.1 then
        qHahnRecC N q a b n.1 *
          qHahnPoly N q a b ⟨n.1 - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) n.2⟩ x else 0) := by
  have hlhs : ((q ^ x.1)⁻¹ - 1) * qHahnPoly N q a b n x =
      ∑ k ∈ Finset.range (N + 1),
        (((q ^ k)⁻¹ - 1) * qHahnCoeff N q a b n.1 k -
          if k = 0 then 0 else (q ^ (k - 1))⁻¹ * qHahnCoeff N q a b n.1 (k - 1)) *
          TauCeti.qPochhammer ((q ^ x.1)⁻¹) q k := by
    rw [qHahnPoly_eq_sum_range_N N hq0.ne' a b n x, Finset.mul_sum]
    have hbasis : ∀ k : ℕ, ((q ^ x.1)⁻¹ - 1) * (qHahnCoeff N q a b n.1 k *
          TauCeti.qPochhammer ((q ^ x.1)⁻¹) q k) =
        ((q ^ k)⁻¹ - 1) * qHahnCoeff N q a b n.1 k * TauCeti.qPochhammer ((q ^ x.1)⁻¹) q k -
        (q ^ k)⁻¹ * qHahnCoeff N q a b n.1 k * TauCeti.qPochhammer ((q ^ x.1)⁻¹) q (k + 1) := by
      intro k; rw [TauCeti.qPochhammer_succ ((q ^ x.1)⁻¹) q k]
      field_simp [pow_ne_zero k hq0.ne']; ring
    simp_rw [hbasis, Finset.sum_sub_distrib]
    have hshift : (∑ k ∈ Finset.range (N + 1),
        (q ^ k)⁻¹ * qHahnCoeff N q a b n.1 k * TauCeti.qPochhammer ((q ^ x.1)⁻¹) q (k + 1)) =
        ∑ k ∈ Finset.range (N + 1),
          (if k = 0 then 0 else (q ^ (k - 1))⁻¹ * qHahnCoeff N q a b n.1 (k - 1)) *
            TauCeti.qPochhammer ((q ^ x.1)⁻¹) q k := by
      rw [Finset.sum_range_succ _ N,
        QCalculus.qPochhammer_inv_pow_eq_zero_of_lt hq0.ne' x.2, mul_zero, add_zero]
      conv_rhs => rw [Finset.sum_range_succ' _ N]
      simp
    rw [hshift, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have htermA : (if hn : n.1 < N then
      qHahnRecA N q a b n.1 * qHahnPoly N q a b ⟨n.1 + 1, Nat.succ_lt_succ hn⟩ x else 0) =
      ∑ k ∈ Finset.range (N + 1),
        qHahnRecA N q a b n.1 * qHahnCoeff N q a b (n.1 + 1) k *
          TauCeti.qPochhammer ((q ^ x.1)⁻¹) q k := by
    split_ifs with hn
    · rw [qHahnPoly_eq_sum_range_N N hq0.ne' a b ⟨n.1 + 1, Nat.succ_lt_succ hn⟩ x, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only; ring
    · have hAN : qHahnRecA N q a b N = 0 := by
        rcases N with _ | m; · simp [qHahnRecA_zero]
        rw [qHahnRecA_succ, inv_mul_cancel₀ (pow_ne_zero (m + 1) hq0.ne'), sub_self, mul_zero,
          zero_div]
      rw [show n.1 = N by omega, hAN]; simp
  have htermC : (if 0 < n.1 then qHahnRecC N q a b n.1 *
        qHahnPoly N q a b ⟨n.1 - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) n.2⟩ x else 0) =
      ∑ k ∈ Finset.range (N + 1),
        qHahnRecC N q a b n.1 * qHahnCoeff N q a b (n.1 - 1) k *
          TauCeti.qPochhammer ((q ^ x.1)⁻¹) q k := by
    split_ifs with hn0
    · rw [qHahnPoly_eq_sum_range_N N hq0.ne' a b
        ⟨n.1 - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) n.2⟩ x, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only; ring
    · rw [show n.1 = 0 by omega, qHahnRecC_zero]; simp
  rw [hlhs, htermA, htermC, qHahnPoly_eq_sum_range_N N hq0.ne' a b n x, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [qHahnCoeff_three_term N hq0 hq1 ha0 ha1 hb0 hb1
    (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
  ring

private lemma qHahnRecA_ne_zero (N : ℕ) {q a b : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    {n : ℕ} (hn : n < N) : qHahnRecA N q a b n ≠ 0 := by
  rcases n with _ | m
  · rw [qHahnRecA_zero]
    exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr ha1.ne')
      (by simpa using qPochhammer_inv_pow_ne_zero_of_le hq0 hq1 (Nat.succ_le_of_lt hn)))
      (sub_ne_zero.mpr (by nlinarith : a * b < 1).ne')
  · rw [qHahnRecA_succ]
    have h2 : 1 - a * q ^ (m + 1) ≠ 0 := sub_ne_zero.mpr
      ((mul_le_of_le_one_right ha0.le (pow_le_one₀ hq0.le hq1.le)).trans_lt ha1).ne'
    have h3 : 1 - (q ^ N)⁻¹ * q ^ (m + 1) ≠ 0 := right_ne_zero_of_mul
      (TauCeti.qPochhammer_succ ((q ^ N)⁻¹) q (m + 1) ▸
        qPochhammer_inv_pow_ne_zero_of_le hq0 hq1 (Nat.succ_le_of_lt hn))
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero (one_sub_ab_pow_ne_zero hq0 hq1 ha0 ha1 hb0 hb1 m) h2) h3)
      (mul_ne_zero (one_sub_ab_pow_ne_zero hq0 hq1 ha0 ha1 hb0 hb1 (2 * m + 1))
        (one_sub_ab_pow_ne_zero hq0 hq1 ha0 ha1 hb0 hb1 (2 * m + 2)))

private lemma qHahnRecA_mul_normSq (N : ℕ) {q a b : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    {n : ℕ} (hn : n < N) :
    qHahnRecA N q a b n * qHahnNormSq N q a b ⟨n, Nat.lt_succ_of_lt hn⟩ =
      qHahnRecC N q a b (n + 1) * qHahnNormSq N q a b ⟨n + 1, Nat.succ_lt_succ hn⟩ := by
  have hab : a * b < 1 := by nlinarith
  have habqN : a * b * q ^ N < 1 :=
    (mul_le_of_le_one_right (mul_pos ha0 hb0).le (pow_le_one₀ hq0.le hq1.le)).trans_lt hab
  have habN_ne := (TauCeti.qPochhammer_pos hab hq0.le hq1.le N).ne'
  have hsub : N - n = (N - (n + 1)) + 1 := by omega
  have hqq_sub : TauCeti.qPochhammer q q (N - n) =
      TauCeti.qPochhammer q q (N - (n + 1)) * (1 - q ^ (N - n)) := by
    conv_lhs => rw [hsub, TauCeti.qPochhammer_succ, ← pow_succ', ← hsub]
  have hqqn := (TauCeti.qPochhammer_pos hq1 hq0.le hq1.le n).ne'
  have hqqsub := (TauCeti.qPochhammer_pos hq1 hq0.le hq1.le (N - (n + 1))).ne'
  have h1qn1 : 1 - q * q ^ n ≠ 0 := by
    rw [← pow_succ']; exact sub_ne_zero.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero n)).ne'
  have h1qNn : 1 - q ^ (N - n) ≠ 0 :=
    sub_ne_zero.mpr (pow_lt_one₀ hq0.le hq1 (Nat.sub_ne_zero_of_lt hn)).ne'
  have habqN_n := (TauCeti.qPochhammer_pos habqN hq0.le hq1.le n).ne'
  have h1abqN_n : 1 - a * b * q ^ N * q ^ n ≠ 0 := right_ne_zero_of_mul
    (TauCeti.qPochhammer_succ (a * b * q ^ N) q n ▸
      (TauCeti.qPochhammer_pos habqN hq0.le hq1.le (n + 1)).ne')
  have hbn := (TauCeti.qPochhammer_pos hb1 hq0.le hq1.le n).ne'
  have h1bn : 1 - b * q ^ n ≠ 0 := right_ne_zero_of_mul
    (TauCeti.qPochhammer_succ b q n ▸ (TauCeti.qPochhammer_pos hb1 hq0.le hq1.le (n + 1)).ne')
  have hqpow : q ^ N = q ^ n * q ^ (N - n) := by rw [← pow_add, Nat.add_sub_of_le hn.le]
  have hdiv4 : ∀ x1 y1 x2 y2 x3 y3 x4 y4 : ℝ,
      (x1 / y1) * ((x2 / y2) * (x3 / y3) * (x4 / y4)) =
        (x1 * x2 * x3 * x4) / (y1 * y2 * y3 * y4) := fun _ _ _ _ _ _ _ _ ↦ by
    simp only [div_eq_mul_inv]; ring
  rcases n with _ | m
  · rw [qHahnRecA_zero, qHahnRecC_succ, qHahnNormSq_apply, qHahnNormSq_apply]
    simp only [mul_zero, zero_add, pow_zero, pow_one, mul_one, TauCeti.qPochhammer_zero,
      TauCeti.qPochhammer_one, qHahnCoreFactor_zero, qHahnCoreFactor_succ, Nat.sub_zero, one_mul]
    have hqqN_split : TauCeti.qPochhammer q q N = TauCeti.qPochhammer q q (N - 1) * (1 - q ^ N) :=
      by simpa using hqq_sub
    have hqqN_ne := (TauCeti.qPochhammer_pos hq1 hq0.le hq1.le N).ne'
    have h1ab : 1 - a * b ≠ 0 := sub_ne_zero.mpr hab.ne'
    have hd1 : 1 - a * b * q ≠ 0 :=
      by simpa using one_sub_ab_pow_ne_zero hq0 hq1 ha0 ha1 hb0 hb1 1
    have h1abqN : 1 - a * b * q ^ N ≠ 0 := by simpa using h1abqN_n
    rw [hdiv4, hdiv4]
    conv_rhs => rw [hqqN_split]
    have hDL : (1 - a * b) * TauCeti.qPochhammer q q N * 1 *
        TauCeti.qPochhammer (a * b) q N ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero h1ab hqqN_ne) one_ne_zero) habN_ne
    have hDR : ((1 - a * b) * (1 - a * b * q)) * ((1 - q) * TauCeti.qPochhammer q q (N - 1)) *
        ((1 - a * b * q ^ N) * (1 - b) * a) * TauCeti.qPochhammer (a * b) q N ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1ab hd1)
        (mul_ne_zero (sub_ne_zero.mpr hq1.ne') hqqsub))
        (mul_ne_zero (mul_ne_zero h1abqN (sub_ne_zero.mpr hb1.ne')) ha0.ne')) habN_ne
    rw [div_eq_div_iff hDL hDR]; field_simp [pow_ne_zero N hq0.ne']; ring
  · rw [qHahnRecA_succ, qHahnRecC_succ, qHahnNormSq_apply, qHahnNormSq_apply]
    simp only [qHahnCoreFactor_succ]
    rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega, show 2 * (m + 1) = 2 * m + 2 by omega,
      hqq_sub, TauCeti.qPochhammer_succ q q (m + 1), TauCeti.qPochhammer_succ a q (m + 1),
      TauCeti.qPochhammer_succ (a * b) q m, TauCeti.qPochhammer_succ (a * b * q ^ N) q (m + 1),
      TauCeti.qPochhammer_succ b q (m + 1), pow_succ a (m + 1), pow_add q (m + 1) N, hdiv4, hdiv4]
    have hd1 := one_sub_ab_pow_ne_zero hq0 hq1 ha0 ha1 hb0 hb1 (2 * m + 1)
    have hd2 := one_sub_ab_pow_ne_zero hq0 hq1 ha0 ha1 hb0 hb1 (2 * m + 2)
    have hd3 := one_sub_ab_pow_ne_zero hq0 hq1 ha0 ha1 hb0 hb1 (2 * m + 3)
    have hDL : ((1 - a * b * q ^ (2 * m + 1)) * (1 - a * b * q ^ (2 * m + 2))) *
        (TauCeti.qPochhammer q q (m + 1) *
          (TauCeti.qPochhammer q q (N - (m + 1 + 1)) * (1 - q ^ (N - (m + 1))))) *
        (TauCeti.qPochhammer (a * b * q ^ N) q (m + 1) *
          TauCeti.qPochhammer b q (m + 1) * a ^ (m + 1)) *
        TauCeti.qPochhammer (a * b) q N ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hd1 hd2)
        (mul_ne_zero hqqn (mul_ne_zero hqqsub h1qNn)))
        (mul_ne_zero (mul_ne_zero habqN_n hbn) (pow_ne_zero (m + 1) ha0.ne'))) habN_ne
    have hDR : ((1 - a * b * q ^ (2 * m + 2)) * (1 - a * b * q ^ (2 * m + 3))) *
        ((TauCeti.qPochhammer q q (m + 1) * (1 - q * q ^ (m + 1))) *
          TauCeti.qPochhammer q q (N - (m + 1 + 1))) *
        ((TauCeti.qPochhammer (a * b * q ^ N) q (m + 1) * (1 - a * b * q ^ N * q ^ (m + 1))) *
          (TauCeti.qPochhammer b q (m + 1) * (1 - b * q ^ (m + 1))) * (a ^ (m + 1) * a)) *
        TauCeti.qPochhammer (a * b) q N ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hd2 hd3)
        (mul_ne_zero (mul_ne_zero hqqn h1qn1) hqqsub))
        (mul_ne_zero (mul_ne_zero (mul_ne_zero habqN_n h1abqN_n) (mul_ne_zero hbn h1bn))
          (mul_ne_zero (pow_ne_zero (m + 1) ha0.ne') ha0.ne'))) habN_ne
    rw [div_eq_div_iff hDL hDR, pow_succ q (m + 1)]
    field_simp [pow_ne_zero N hq0.ne']
    rw [← pow_succ q (m + 1), hqpow]; ring

private lemma sum_eta_mul_qHahnPoly (N : ℕ) {q a b : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (n m : Fin (N + 1)) :
    (∑ x : Fin (N + 1), finPhi0 (qHahnB N q a) (qHahnD N q a b) x ^ 2 *
      (((q ^ x.1)⁻¹ - 1) * qHahnPoly N q a b n x) * qHahnPoly N q a b m x) =
      (if hn : n.1 < N then qHahnRecA N q a b n.1 *
        ∑ x : Fin (N + 1), finPhi0 (qHahnB N q a) (qHahnD N q a b) x ^ 2 *
          qHahnPoly N q a b ⟨n.1 + 1, Nat.succ_lt_succ hn⟩ x * qHahnPoly N q a b m x else 0) -
      (qHahnRecA N q a b n.1 + qHahnRecC N q a b n.1) *
        (∑ x : Fin (N + 1), finPhi0 (qHahnB N q a) (qHahnD N q a b) x ^ 2 *
          qHahnPoly N q a b n x * qHahnPoly N q a b m x) +
      (if 0 < n.1 then qHahnRecC N q a b n.1 *
        ∑ x : Fin (N + 1), finPhi0 (qHahnB N q a) (qHahnD N q a b) x ^ 2 *
          qHahnPoly N q a b ⟨n.1 - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) n.2⟩ x *
          qHahnPoly N q a b m x else 0) := by
  have hstep : ∀ x : Fin (N + 1),
      finPhi0 (qHahnB N q a) (qHahnD N q a b) x ^ 2 *
        (((q ^ x.1)⁻¹ - 1) * qHahnPoly N q a b n x) * qHahnPoly N q a b m x =
      (if hn : n.1 < N then qHahnRecA N q a b n.1 *
        (finPhi0 (qHahnB N q a) (qHahnD N q a b) x ^ 2 *
          qHahnPoly N q a b ⟨n.1 + 1, Nat.succ_lt_succ hn⟩ x * qHahnPoly N q a b m x) else 0) -
      (qHahnRecA N q a b n.1 + qHahnRecC N q a b n.1) *
        (finPhi0 (qHahnB N q a) (qHahnD N q a b) x ^ 2 *
          qHahnPoly N q a b n x * qHahnPoly N q a b m x) +
      (if 0 < n.1 then qHahnRecC N q a b n.1 *
        (finPhi0 (qHahnB N q a) (qHahnD N q a b) x ^ 2 *
          qHahnPoly N q a b ⟨n.1 - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) n.2⟩ x *
          qHahnPoly N q a b m x) else 0) := fun x ↦ by
    rw [qHahnPoly_three_term N hq0 hq1 ha0 ha1 hb0 hb1 n x]
    by_cases hn : n.1 < N <;> by_cases hn0 : 0 < n.1 <;>
      simp only [hn, hn0, ↓reduceDIte, ↓reduceIte] <;> ring
  simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  by_cases hn : n.1 < N <;> by_cases hn0 : 0 < n.1 <;>
    simp [hn, hn0, ← Finset.mul_sum]

/-- Weighted orthogonality and exact norm-square evaluation
`∑_x φ₀(x)² P̌_n(x) P̌_m(x) = δ_{n, m} / d_n²` for the `q`-Hahn polynomials on `Fin (N + 1)`
across all `0 < q < 1`, `0 < a < 1`, `0 < b < 1`. -/
theorem qHahnPoly_orthogonality (N : ℕ) {q a b : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (n m : Fin (N + 1)) :
    (∑ x : Fin (N + 1), finPhi0 (qHahnB N q a) (qHahnD N q a b) x ^ 2 *
      qHahnPoly N q a b n x * qHahnPoly N q a b m x) =
      if n = m then (qHahnNormSq N q a b n)⁻¹ else 0 := by
  by_cases hnm : n = m
  · subst hnm; simp only [↓reduceIte]
    rcases n with ⟨k, hk⟩
    induction k with
    | zero =>
      change (∑ x : Fin (N + 1), finPhi0 (qHahnB N q a) (qHahnD N q a b) x ^ 2 *
        qHahnPoly N q a b 0 x * qHahnPoly N q a b 0 x) = (qHahnNormSq N q a b 0)⁻¹
      simp only [qHahnPoly_zero_left N hq0.ne' a b, mul_one, qHahnNormSq_zero N hq0 hq1 a b,
        inv_div, qHahn_sum_finPhi0_sq N hq0 hq1 ha0 ha1 hb0 hb1]
    | succ j ih =>
      have hjN : j < N := Nat.lt_of_succ_lt_succ hk
      set nj : Fin (N + 1) := ⟨j, Nat.lt_of_succ_lt hk⟩
      set nj1 : Fin (N + 1) := ⟨j + 1, hk⟩
      have hlhs := sum_eta_mul_qHahnPoly N hq0 hq1 ha0 ha1 hb0 hb1 nj nj1
      simp only [nj, hjN, ↓reduceDIte] at hlhs
      rw [qHahnPoly_orthogonal_of_ne (n := nj) (m := nj1) N hq0 hq1 ha0 ha1 hb0 hb1
          (by intro h; have := congrArg Fin.val h; dsimp [nj, nj1] at this; omega),
        mul_zero, sub_zero] at hlhs
      have hprev0 : (if 0 < j then qHahnRecC N q a b j *
          ∑ x : Fin (N + 1), finPhi0 (qHahnB N q a) (qHahnD N q a b) x ^ 2 *
            qHahnPoly N q a b ⟨j - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) nj.2⟩ x *
            qHahnPoly N q a b nj1 x else 0) = 0 := by
        split_ifs with hj0
        · rw [qHahnPoly_orthogonal_of_ne N hq0 hq1 ha0 ha1 hb0 hb1
            (by intro h; have := congrArg Fin.val h; dsimp [nj1] at this; omega), mul_zero]
        · rfl
      rw [hprev0, add_zero] at hlhs
      have hrhs := sum_eta_mul_qHahnPoly N hq0 hq1 ha0 ha1 hb0 hb1 nj1 nj
      simp only [nj1, Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel] at hrhs
      rw [qHahnPoly_orthogonal_of_ne (n := nj1) (m := nj) N hq0 hq1 ha0 ha1 hb0 hb1
          (by intro h; have := congrArg Fin.val h; dsimp [nj, nj1] at this; omega),
        mul_zero, sub_zero] at hrhs
      have hnext0 : (if hn : j + 1 < N then qHahnRecA N q a b (j + 1) *
          ∑ x : Fin (N + 1), finPhi0 (qHahnB N q a) (qHahnD N q a b) x ^ 2 *
            qHahnPoly N q a b ⟨j + 2, Nat.succ_lt_succ hn⟩ x *
            qHahnPoly N q a b nj x else 0) = 0 := by
        split_ifs with hj1N
        · rw [qHahnPoly_orthogonal_of_ne N hq0 hq1 ha0 ha1 hb0 hb1
            (by intro h; have := congrArg Fin.val h; dsimp [nj] at this; omega), mul_zero]
        · rfl
      rw [hnext0, zero_add] at hrhs
      have hsymm : (∑ x : Fin (N + 1), finPhi0 (qHahnB N q a) (qHahnD N q a b) x ^ 2 *
          (((q ^ x.1)⁻¹ - 1) * qHahnPoly N q a b nj x) * qHahnPoly N q a b nj1 x) =
        ∑ x : Fin (N + 1), finPhi0 (qHahnB N q a) (qHahnD N q a b) x ^ 2 *
          (((q ^ x.1)⁻¹ - 1) * qHahnPoly N q a b nj1 x) * qHahnPoly N q a b nj x :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      have heq : qHahnRecA N q a b j *
          (∑ x : Fin (N + 1), finPhi0 (qHahnB N q a) (qHahnD N q a b) x ^ 2 *
            qHahnPoly N q a b nj1 x * qHahnPoly N q a b nj1 x) =
          qHahnRecC N q a b (j + 1) * (qHahnNormSq N q a b nj)⁻¹ := by
        rw [← hlhs, hsymm, hrhs, ih (Nat.lt_of_succ_lt hk)]
      have hdn0 := (qHahnNormSq_pos N hq0 hq1 ha0 ha1 hb0 hb1 nj).ne'
      have hdn1 := (qHahnNormSq_pos N hq0 hq1 ha0 ha1 hb0 hb1 nj1).ne'
      apply mul_left_cancel₀ (qHahnRecA_ne_zero N hq0 hq1 ha0 ha1 hb0 hb1 hjN)
      rw [heq]; field_simp [hdn0, hdn1]
      linear_combination -(qHahnRecA_mul_normSq N hq0 hq1 ha0 ha1 hb0 hb1 hjN)
  · simp only [hnm, ↓reduceIte]
    exact qHahnPoly_orthogonal_of_ne N hq0 hq1 ha0 ha1 hb0 hb1 hnm

end Papers.arxiv_2212_10710
