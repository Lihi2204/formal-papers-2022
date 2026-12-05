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
# The Quantum `q`-Krawtchouk Finite Birth and Death Process and Orthogonal Polynomials

Complete formalization of the finite quantum `q`-Krawtchouk birth and death process on
`Fin (N + 1)` with bounded spectrum `ℰ(n) = 1 - q^n < 1` for `arXiv:2212.10710`
(`arXiv:2212.10710v1`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_10710.quantumQKrawtchoukB`,
  `Papers.arxiv_2212_10710.quantumQKrawtchoukD`,
  `Papers.arxiv_2212_10710.quantumQKrawtchouk_isFinBirthDeathRates`: quadratic-in-`q^x` birth
  and death rates on `Fin (N + 1)` and verification of `IsFinBirthDeathRates` for `0 < q < 1` and
  `q⁻ᴺ < p`.
* `Papers.arxiv_2212_10710.quantumQKrawtchouk_finPhi0_sq`,
  `Papers.arxiv_2212_10710.quantumQKrawtchouk_sum_finPhi0_sq`,
  `Papers.arxiv_2212_10710.quantumQKrawtchouk_finNormConst0_sq`,
  `Papers.arxiv_2212_10710.quantumQKrawtchouk_finStationaryDist`: closed-form ground-state
  square `φ₀(x)²`, total sum `((p⁻¹ q⁻ᴺ; q)_N)⁻¹`, normalization `d₀²`, and stationary
  distribution `π(x)`.
* `Papers.arxiv_2212_10710.quantumQKrawtchoukEigenvalue`,
  `Papers.arxiv_2212_10710.quantumQKrawtchoukEigenvalue_strictMono`,
  `Papers.arxiv_2212_10710.quantumQKrawtchoukEigenvalue_lt_one`,
  `Papers.arxiv_2212_10710.quantumQKrawtchoukNormSq`,
  `Papers.arxiv_2212_10710.quantumQKrawtchoukNormSq_pos`,
  `Papers.arxiv_2212_10710.quantumQKrawtchouk_qPochhammer_rev`: bounded strictly increasing
  eigenvalues `ℰ(n) = 1 - q^n < 1`, strictly positive normalization constants `d_n² > 0`, and the
  `(p⁻¹ q⁻ⁿ; q)_n` reversal identity.
* `Papers.arxiv_2212_10710.quantumQKrawtchoukPoly`,
  `Papers.arxiv_2212_10710.quantumQKrawtchoukPoly_zero_right`,
  `Papers.arxiv_2212_10710.quantumQKrawtchoukPoly_last_eq_basicHypergeom`,
  `Papers.arxiv_2212_10710.quantumQKrawtchoukPoly_last`,
  `Papers.arxiv_2212_10710.quantumQKrawtchoukPoly_finDiffOp`,
  `Papers.arxiv_2212_10710.quantumQKrawtchoukPoly_orthogonality`: dual quantum `q`-Krawtchouk
  polynomials `P̌_n(x)` as terminating `₂φ₁` basic hypergeometric series, boundary evaluations at
  `0` and `N`, difference eigenvalue equation, and `φ₀²`-weighted orthogonality and norm-square
  evaluation.

## Source correspondence

* `main.tex` (`arXiv:2212.10710v1`):
  - Section 5.4.4 (lines 1176–1213): `\eqref{qKBD}`, `\eqref{difeq}`, `\eqref{orth}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_10710

open Finset
open scoped BigOperators

/-! ### Section 1: Birth and Death Rates and Ground-State Measure -/

/-- Birth rate `B(x) = p⁻¹ q^x (q^{x - N} - 1)` of the quantum `q`-Krawtchouk process. -/
def quantumQKrawtchoukB (N : ℕ) (q p : ℝ) (x : Fin (N + 1)) : ℝ :=
  p⁻¹ * q ^ x.1 * (q ^ ((x.1 : ℤ) - (N : ℤ)) - 1)

theorem quantumQKrawtchoukB_def (N : ℕ) (q p : ℝ) :
    quantumQKrawtchoukB N q p = fun x ↦ p⁻¹ * q ^ x.1 * (q ^ ((x.1 : ℤ) - (N : ℤ)) - 1) := by rfl

@[simp]
theorem quantumQKrawtchoukB_apply (N : ℕ) (q p : ℝ) (x : Fin (N + 1)) :
    quantumQKrawtchoukB N q p x = p⁻¹ * q ^ x.1 * (q ^ ((x.1 : ℤ) - (N : ℤ)) - 1) := by rfl

/-- Death rate `D(x) = (1 - q^x)(1 - p⁻¹ q^{x - N - 1})` of the quantum `q`-Krawtchouk process. -/
def quantumQKrawtchoukD (N : ℕ) (q p : ℝ) (x : Fin (N + 1)) : ℝ :=
  (1 - q ^ x.1) * (1 - p⁻¹ * q ^ ((x.1 : ℤ) - (N : ℤ) - 1))

theorem quantumQKrawtchoukD_def (N : ℕ) (q p : ℝ) :
    quantumQKrawtchoukD N q p =
      fun x ↦ (1 - q ^ x.1) * (1 - p⁻¹ * q ^ ((x.1 : ℤ) - (N : ℤ) - 1)) := by rfl

@[simp]
theorem quantumQKrawtchoukD_apply (N : ℕ) (q p : ℝ) (x : Fin (N + 1)) :
    quantumQKrawtchoukD N q p x =
      (1 - q ^ x.1) * (1 - p⁻¹ * q ^ ((x.1 : ℤ) - (N : ℤ) - 1)) := by rfl

private lemma pos_of_inv_pow_lt {N : ℕ} {q p : ℝ} (hq0 : 0 < q) (hp : (q ^ N)⁻¹ < p) :
    0 < p := (inv_pos.mpr (pow_pos hq0 N)).trans hp

private lemma inv_mul_inv_pow_lt_one {N n : ℕ} {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp : (q ^ N)⁻¹ < p) (hn : n ≤ N) :
    p⁻¹ * (q ^ n)⁻¹ < 1 := by
  have hp0 := pos_of_inv_pow_lt hq0 hp
  have hle : (q ^ n)⁻¹ ≤ (q ^ N)⁻¹ := by
    simpa using zpow_le_zpow_right_of_le_one₀ hq0 hq1.le (by omega : -(N : ℤ) ≤ -(n : ℤ))
  calc p⁻¹ * (q ^ n)⁻¹ ≤ p⁻¹ * (q ^ N)⁻¹ :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hp0.le)
    _ < p⁻¹ * p := mul_lt_mul_of_pos_left hp (inv_pos.mpr hp0)
    _ = 1 := inv_mul_cancel₀ hp0.ne'

/-- Reflecting boundary and interior positivity conditions for the quantum `q`-Krawtchouk rates
when `0 < q < 1` and `q⁻ᴺ < p`. -/
theorem quantumQKrawtchouk_isFinBirthDeathRates (N : ℕ) {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp : (q ^ N)⁻¹ < p) :
    IsFinBirthDeathRates (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p) := by
  have hp0 := pos_of_inv_pow_lt hq0 hp
  rw [isFinBirthDeathRates_iff]
  refine ⟨fun x hx ↦ ?_, by simp [quantumQKrawtchoukB_apply],
    by simp [quantumQKrawtchoukD_apply], fun x hx ↦ ?_⟩
  · have hlt : 1 < q ^ ((x.1 : ℤ) - (N : ℤ)) := by
      simpa using zpow_lt_zpow_right_of_lt_one₀ hq0 hq1 (by omega : (x.1 : ℤ) - (N : ℤ) < 0)
    exact mul_pos (mul_pos (inv_pos.mpr hp0) (pow_pos hq0 x.1)) (sub_pos.mpr hlt)
  · have hle : q ^ ((x.1 : ℤ) - (N : ℤ) - 1) ≤ (q ^ N)⁻¹ := by
      rw [← zpow_natCast, ← zpow_neg]
      exact zpow_le_zpow_right_of_le_one₀ hq0 hq1.le (by omega)
    have hlt : p⁻¹ * q ^ ((x.1 : ℤ) - (N : ℤ) - 1) < 1 := calc
      p⁻¹ * q ^ ((x.1 : ℤ) - (N : ℤ) - 1) ≤ p⁻¹ * (q ^ N)⁻¹ :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hp0.le)
      _ < p⁻¹ * p := mul_lt_mul_of_pos_left hp (inv_pos.mpr hp0)
      _ = 1 := inv_mul_cancel₀ hp0.ne'
    exact mul_pos (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 hx.ne')) (sub_pos.mpr hlt)

/-- Nonvanishing of all denominators in the quantum `q`-Krawtchouk ground-state formula. -/
theorem quantumQKrawtchouk_finPhi0_sq_denoms_ne_zero (N : ℕ) {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp : (q ^ N)⁻¹ < p) (x : Fin (N + 1)) :
    TauCeti.qPochhammer q q x.1 ≠ 0 ∧ TauCeti.qPochhammer q q (N - x.1) ≠ 0 ∧
      TauCeti.qPochhammer (p⁻¹ * (q ^ N)⁻¹) q x.1 ≠ 0 :=
  ⟨(TauCeti.qPochhammer_pos hq1 hq0.le hq1.le x.1).ne',
    (TauCeti.qPochhammer_pos hq1 hq0.le hq1.le (N - x.1)).ne',
    (TauCeti.qPochhammer_pos (inv_mul_inv_pow_lt_one hq0 hq1 hp (le_refl N))
      hq0.le hq1.le x.1).ne'⟩

/-- Explicit closed form of the unnormalized stationary weight `φ₀(x)²` for the quantum
`q`-Krawtchouk birth and death process. -/
theorem quantumQKrawtchouk_finPhi0_sq (N : ℕ) {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp : (q ^ N)⁻¹ < p) (x : Fin (N + 1)) :
    finPhi0 (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p) x ^ 2 =
      (TauCeti.qPochhammer q q N /
        (TauCeti.qPochhammer q q x.1 * TauCeti.qPochhammer q q (N - x.1))) *
      (p ^ (-(x.1 : ℤ)) * q ^ ((x.1 : ℤ) * ((x.1 : ℤ) - 1 - (N : ℤ))) /
        TauCeti.qPochhammer (p⁻¹ * (q ^ N)⁻¹) q x.1) := by
  have hp0 := pos_of_inv_pow_lt hq0 hp
  rw [finPhi0_sq (quantumQKrawtchouk_isFinBirthDeathRates N hq0 hq1 hp) x]
  rcases x with ⟨k, hk⟩; dsimp only
  induction k with
  | zero => simp [(TauCeti.qPochhammer_pos hq1 hq0.le hq1.le N).ne']
  | succ m ih =>
    have hmN : m < N := Nat.lt_of_succ_lt_succ hk
    rw [Finset.prod_range_succ, ih (Nat.lt_of_succ_lt hk), finRateRatio_of_lt _ _ hmN]
    simp only [quantumQKrawtchoukB_apply, quantumQKrawtchoukD_apply]
    have hsub : N - m = (N - (m + 1)) + 1 := by omega
    have hqqm1 : TauCeti.qPochhammer q q (m + 1) =
        TauCeti.qPochhammer q q m * (1 - q ^ (m + 1)) := by
      rw [TauCeti.qPochhammer_succ, ← pow_succ']
    have hqqsub : TauCeti.qPochhammer q q (N - m) =
        TauCeti.qPochhammer q q (N - (m + 1)) * (1 - q ^ (N - m)) := by
      conv_lhs => rw [hsub, TauCeti.qPochhammer_succ, ← pow_succ', ← hsub]
    have hz1 : q ^ ((m : ℤ) - (N : ℤ)) - 1 = (q ^ (N - m))⁻¹ * (1 - q ^ (N - m)) := by
      rw [show (m : ℤ) - (N : ℤ) = -((N - m : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
      field_simp [pow_ne_zero (N - m) hq0.ne']
    have hz2 : p⁻¹ * q ^ (((m + 1 : ℕ) : ℤ) - (N : ℤ) - 1) = p⁻¹ * (q ^ N)⁻¹ * q ^ m := by
      rw [show ((m + 1 : ℕ) : ℤ) - (N : ℤ) - 1 = (m : ℤ) - (N : ℤ) by omega,
        sub_eq_add_neg, zpow_add₀ hq0.ne', zpow_natCast, zpow_neg, zpow_natCast]; ring
    have hp_pow : p ^ (-((m + 1 : ℕ) : ℤ)) = p ^ (-(m : ℤ)) * p⁻¹ := by
      rw [show -((m + 1 : ℕ) : ℤ) = -(m : ℤ) + (-1 : ℤ) by omega, zpow_add₀ hp0.ne',
        zpow_neg_one]
    have hq_pow : q ^ (((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) - 1 - (N : ℤ))) =
        q ^ ((m : ℤ) * ((m : ℤ) - 1 - (N : ℤ))) * (q ^ m * (q ^ (N - m))⁻¹) := by
      have hexp : ((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) - 1 - (N : ℤ)) =
          (m : ℤ) * ((m : ℤ) - 1 - (N : ℤ)) + ((m : ℤ) - ((N - m : ℕ) : ℤ)) := by
        rw [Nat.cast_sub hmN.le]; push_cast; ring
      rw [hexp, zpow_add₀ hq0.ne', sub_eq_add_neg (m : ℤ) ((N - m : ℕ) : ℤ),
        zpow_add₀ hq0.ne', zpow_natCast, zpow_neg, zpow_natCast]
    have h1qNm := sub_ne_zero.mpr (pow_lt_one₀ hq0.le hq1 (Nat.sub_ne_zero_of_lt hmN)).ne'
    rw [hqqm1, hqqsub, TauCeti.qPochhammer_succ (p⁻¹ * (q ^ N)⁻¹) q m, hz1, hz2, hp_pow, hq_pow]
    have hL : (TauCeti.qPochhammer q q N /
        (TauCeti.qPochhammer q q m *
          (TauCeti.qPochhammer q q (N - (m + 1)) * (1 - q ^ (N - m))))) *
      (p ^ (-(m : ℤ)) * q ^ ((m : ℤ) * ((m : ℤ) - 1 - (N : ℤ))) /
        TauCeti.qPochhammer (p⁻¹ * (q ^ N)⁻¹) q m) *
      (p⁻¹ * q ^ m * ((q ^ (N - m))⁻¹ * (1 - q ^ (N - m))) /
        ((1 - q ^ (m + 1)) * (1 - p⁻¹ * (q ^ N)⁻¹ * q ^ m))) =
      (TauCeti.qPochhammer q q N * p ^ (-(m : ℤ)) * p⁻¹ *
        q ^ ((m : ℤ) * ((m : ℤ) - 1 - (N : ℤ))) * q ^ m * (q ^ (N - m))⁻¹ * (1 - q ^ (N - m))) /
      (TauCeti.qPochhammer q q m * TauCeti.qPochhammer q q (N - (m + 1)) * (1 - q ^ (m + 1)) *
        TauCeti.qPochhammer (p⁻¹ * (q ^ N)⁻¹) q m * (1 - p⁻¹ * (q ^ N)⁻¹ * q ^ m) *
        (1 - q ^ (N - m))) := by simp only [div_eq_mul_inv, mul_inv]; ring
    rw [hL, mul_div_mul_right _ _ h1qNm]
    simp only [div_eq_mul_inv, mul_inv]; ring

private lemma sum_qBinom_qPochhammer_shift (N : ℕ) (q r : ℝ) :
    (∑ k ∈ Finset.range (N + 1),
      QAnalogue.qBinom q N k * r ^ k * q ^ (k * (k - 1)) *
        TauCeti.qPochhammer (r * q ^ k) q (N - k)) = 1 := by
  induction N generalizing r with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ' _ (m + 1)]
    simp only [QAnalogue.qBinom_zero_right, pow_zero, zero_mul, mul_one, one_mul, Nat.sub_zero,
      Nat.add_sub_cancel]
    have hsplit : (∑ k ∈ Finset.range (m + 1),
        QAnalogue.qBinom q (m + 1) (k + 1) * r ^ (k + 1) * q ^ ((k + 1) * k) *
          TauCeti.qPochhammer (r * q ^ (k + 1)) q (m + 1 - (k + 1))) =
      (∑ k ∈ Finset.range (m + 1),
        q ^ (k + 1) * QAnalogue.qBinom q m (k + 1) * r ^ (k + 1) * q ^ ((k + 1) * k) *
          TauCeti.qPochhammer (r * q ^ (k + 1)) q (m - k)) +
      (∑ k ∈ Finset.range (m + 1),
        QAnalogue.qBinom q m k * r ^ (k + 1) * q ^ ((k + 1) * k) *
          TauCeti.qPochhammer (r * q ^ (k + 1)) q (m - k)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Nat.succ_sub_succ_eq_sub, QAnalogue.qBinom_succ_succ]; ring
    have h1 : (∑ k ∈ Finset.range (m + 1),
        q ^ (k + 1) * QAnalogue.qBinom q m (k + 1) * r ^ (k + 1) * q ^ ((k + 1) * k) *
          TauCeti.qPochhammer (r * q ^ (k + 1)) q (m - k)) +
        TauCeti.qPochhammer r q (m + 1) =
      ∑ j ∈ Finset.range (m + 1), (1 - r * q ^ j) *
        (QAnalogue.qBinom q m j * (r * q) ^ j * q ^ (j * (j - 1)) *
          TauCeti.qPochhammer (r * q * q ^ j) q (m - j)) := by
      rw [Finset.sum_range_succ _ m, QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self m),
        mul_zero, zero_mul, zero_mul, zero_mul, add_zero]
      conv_rhs => rw [Finset.sum_range_succ' _ m]
      simp only [QAnalogue.qBinom_zero_right, pow_zero, zero_mul, mul_one, one_mul, Nat.sub_zero,
        Nat.add_sub_cancel]
      rw [TauCeti.qPochhammer_succ_left r q m]
      refine congrArg (· + (1 - r) * TauCeti.qPochhammer (r * q) q m)
        (Finset.sum_congr rfl fun k hk ↦ ?_)
      have hsub : m - k = (m - (k + 1)) + 1 := by have := Finset.mem_range.mp hk; omega
      rw [hsub, TauCeti.qPochhammer_succ_left (r * q ^ (k + 1)) q (m - (k + 1)), mul_pow,
        show r * q ^ (k + 1) * q = r * q * q ^ (k + 1) by ring]; ring
    have h2 : (∑ k ∈ Finset.range (m + 1),
        QAnalogue.qBinom q m k * r ^ (k + 1) * q ^ ((k + 1) * k) *
          TauCeti.qPochhammer (r * q ^ (k + 1)) q (m - k)) =
      ∑ k ∈ Finset.range (m + 1), (r * q ^ k) *
        (QAnalogue.qBinom q m k * (r * q) ^ k * q ^ (k * (k - 1)) *
          TauCeti.qPochhammer (r * q * q ^ k) q (m - k)) :=
      Finset.sum_congr rfl fun k _ ↦ by
        have hexp : (k + 1) * k = k + k + k * (k - 1) := by
          rcases k with _ | j
          · rfl
          · rw [Nat.add_sub_cancel]; ring
        rw [hexp, pow_add q (k + k) (k * (k - 1)), pow_add q k k, pow_succ r k, mul_pow,
          show r * q ^ (k + 1) = r * q * q ^ k by rw [pow_succ]; ring]; ring
    rw [hsplit, add_right_comm, h1, h2, ← Finset.sum_add_distrib]
    simpa [sub_mul, one_mul] using ih (r * q)

/-- Total ground-state normalization sum `∑_x φ₀(x)² = ((p⁻¹ q⁻ᴺ; q)_N)⁻¹` for the quantum
`q`-Krawtchouk process. -/
theorem quantumQKrawtchouk_sum_finPhi0_sq (N : ℕ) {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp : (q ^ N)⁻¹ < p) :
    (∑ x : Fin (N + 1),
      finPhi0 (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p) x ^ 2) =
      (TauCeti.qPochhammer (p⁻¹ * (q ^ N)⁻¹) q N)⁻¹ := by
  set r := p⁻¹ * (q ^ N)⁻¹
  have hr1 : r < 1 := inv_mul_inv_pow_lt_one hq0 hq1 hp (le_refl N)
  have hrN_ne := (TauCeti.qPochhammer_pos hr1 hq0.le hq1.le N).ne'
  apply mul_right_cancel₀ hrN_ne
  rw [inv_mul_cancel₀ hrN_ne, Finset.sum_mul]
  let term : ℕ → ℝ := fun k ↦
    QAnalogue.qBinom q N k * r ^ k * q ^ (k * (k - 1)) *
      TauCeti.qPochhammer (r * q ^ k) q (N - k)
  refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans
    ((Fin.sum_univ_eq_sum_range term (N + 1)).trans (sum_qBinom_qPochhammer_shift N q r))
  rw [quantumQKrawtchouk_finPhi0_sq N hq0 hq1 hp x]
  have hxN := Nat.le_of_lt_succ x.2
  have hqqx := (TauCeti.qPochhammer_pos hq1 hq0.le hq1.le x.1).ne'
  have hqqsub := (TauCeti.qPochhammer_pos hq1 hq0.le hq1.le (N - x.1)).ne'
  have hrx := (TauCeti.qPochhammer_pos hr1 hq0.le hq1.le x.1).ne'
  have hr_split : TauCeti.qPochhammer r q N =
      TauCeti.qPochhammer r q x.1 * TauCeti.qPochhammer (r * q ^ x.1) q (N - x.1) := by
    have h := TauCeti.qPochhammer_add r q x.1 (N - x.1)
    rwa [Nat.add_sub_of_le hxN] at h
  have hpow : p ^ (-(x.1 : ℤ)) * q ^ ((x.1 : ℤ) * ((x.1 : ℤ) - 1 - (N : ℤ))) =
      r ^ x.1 * q ^ (x.1 * (x.1 - 1)) := by
    have hexp : (x.1 : ℤ) * ((x.1 : ℤ) - 1 - (N : ℤ)) =
        ((x.1 * (x.1 - 1) : ℕ) : ℤ) - ((N * x.1 : ℕ) : ℤ) := by
      rcases x with ⟨_ | j, _⟩
      · simp
      · simp only [Nat.add_sub_cancel]; push_cast; ring
    dsimp only [r]
    rw [hexp, sub_eq_add_neg, zpow_add₀ hq0.ne', zpow_natCast, zpow_neg, zpow_natCast,
      zpow_neg, zpow_natCast, mul_pow, inv_pow, inv_pow, ← pow_mul]; ring
  dsimp only [term]
  rw [← QCalculus.qBinom_eq_qPochhammer_div hxN hqqx hqqsub, hpow,
    show TauCeti.qPochhammer (p⁻¹ * (q ^ N)⁻¹) q N = TauCeti.qPochhammer r q N from rfl,
    show TauCeti.qPochhammer (p⁻¹ * (q ^ N)⁻¹) q x.1 = TauCeti.qPochhammer r q x.1 from rfl,
    hr_split]
  calc QAnalogue.qBinom q N x.1 *
        (r ^ x.1 * q ^ (x.1 * (x.1 - 1)) / TauCeti.qPochhammer r q x.1) *
        (TauCeti.qPochhammer r q x.1 * TauCeti.qPochhammer (r * q ^ x.1) q (N - x.1))
      = QAnalogue.qBinom q N x.1 *
          ((r ^ x.1 * q ^ (x.1 * (x.1 - 1)) / TauCeti.qPochhammer r q x.1) *
            TauCeti.qPochhammer r q x.1) *
          TauCeti.qPochhammer (r * q ^ x.1) q (N - x.1) := by ring
    _ = _ := by rw [div_mul_cancel₀ _ hrx]; ring

/-- Ground-state normalization constant square `d₀² = (p⁻¹ q⁻ᴺ; q)_N` for the quantum
`q`-Krawtchouk process. -/
theorem quantumQKrawtchouk_finNormConst0_sq (N : ℕ) {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp : (q ^ N)⁻¹ < p) :
    finNormConst0 (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p) ^ 2 =
      TauCeti.qPochhammer (p⁻¹ * (q ^ N)⁻¹) q N := by
  rw [finNormConst0_def, div_pow, one_pow,
    Real.sq_sqrt (Finset.sum_nonneg fun x _ ↦ sq_nonneg _),
    quantumQKrawtchouk_sum_finPhi0_sq N hq0 hq1 hp, one_div, inv_inv]

/-- Stationary probability distribution `π(x) = d₀² φ₀(x)²` of the quantum `q`-Krawtchouk
process. -/
theorem quantumQKrawtchouk_finStationaryDist (N : ℕ) {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp : (q ^ N)⁻¹ < p) (x : Fin (N + 1)) :
    finStationaryDist (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p) x =
      (TauCeti.qPochhammer q q N /
        (TauCeti.qPochhammer q q x.1 * TauCeti.qPochhammer q q (N - x.1))) *
      p ^ (-(x.1 : ℤ)) * q ^ ((x.1 : ℤ) * ((x.1 : ℤ) - 1 - (N : ℤ))) *
      TauCeti.qPochhammer (p⁻¹ * (q ^ N)⁻¹ * q ^ x.1) q (N - x.1) := by
  rw [finStationaryDist_apply, quantumQKrawtchouk_finNormConst0_sq N hq0 hq1 hp,
    quantumQKrawtchouk_finPhi0_sq N hq0 hq1 hp x]
  have hr1 := inv_mul_inv_pow_lt_one hq0 hq1 hp (le_refl N)
  have hrx := (TauCeti.qPochhammer_pos hr1 hq0.le hq1.le x.1).ne'
  have hsplit : TauCeti.qPochhammer (p⁻¹ * (q ^ N)⁻¹) q N =
      TauCeti.qPochhammer (p⁻¹ * (q ^ N)⁻¹) q x.1 *
        TauCeti.qPochhammer (p⁻¹ * (q ^ N)⁻¹ * q ^ x.1) q (N - x.1) := by
    have h := TauCeti.qPochhammer_add (p⁻¹ * (q ^ N)⁻¹) q x.1 (N - x.1)
    rwa [Nat.add_sub_of_le (Nat.le_of_lt_succ x.2)] at h
  rw [hsplit]
  calc (TauCeti.qPochhammer (p⁻¹ * (q ^ N)⁻¹) q x.1 *
        TauCeti.qPochhammer (p⁻¹ * (q ^ N)⁻¹ * q ^ x.1) q (N - x.1)) *
        ((TauCeti.qPochhammer q q N /
          (TauCeti.qPochhammer q q x.1 * TauCeti.qPochhammer q q (N - x.1))) *
        (p ^ (-(x.1 : ℤ)) * q ^ ((x.1 : ℤ) * ((x.1 : ℤ) - 1 - (N : ℤ))) /
          TauCeti.qPochhammer (p⁻¹ * (q ^ N)⁻¹) q x.1))
      = (TauCeti.qPochhammer q q N /
          (TauCeti.qPochhammer q q x.1 * TauCeti.qPochhammer q q (N - x.1))) *
        ((p ^ (-(x.1 : ℤ)) * q ^ ((x.1 : ℤ) * ((x.1 : ℤ) - 1 - (N : ℤ))) /
          TauCeti.qPochhammer (p⁻¹ * (q ^ N)⁻¹) q x.1) *
          TauCeti.qPochhammer (p⁻¹ * (q ^ N)⁻¹) q x.1) *
        TauCeti.qPochhammer (p⁻¹ * (q ^ N)⁻¹ * q ^ x.1) q (N - x.1) := by ring
    _ = _ := by rw [div_mul_cancel₀ _ hrx]; ring

/-! ### Section 2: Bounded Spectrum, Normalization `d_n²`, and Reversal Identity -/

/-- Eigenvalue `ℰ(n) = 1 - q^n` of the quantum `q`-Krawtchouk process on `Fin (N + 1)`. -/
def quantumQKrawtchoukEigenvalue {N : ℕ} (q : ℝ) (n : Fin (N + 1)) : ℝ :=
  1 - q ^ n.1

theorem quantumQKrawtchoukEigenvalue_def {N : ℕ} (q : ℝ) :
    quantumQKrawtchoukEigenvalue (N := N) q = fun n ↦ 1 - q ^ n.1 := by rfl

@[simp]
theorem quantumQKrawtchoukEigenvalue_apply {N : ℕ} (q : ℝ) (n : Fin (N + 1)) :
    quantumQKrawtchoukEigenvalue q n = 1 - q ^ n.1 := by rfl

theorem quantumQKrawtchoukEigenvalue_zero {N : ℕ} (q : ℝ) :
    quantumQKrawtchoukEigenvalue (N := N) q 0 = 0 := by simp [quantumQKrawtchoukEigenvalue]

/-- Strict monotonicity of the quantum `q`-Krawtchouk eigenvalues for `0 < q < 1`. -/
theorem quantumQKrawtchoukEigenvalue_strictMono {N : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    StrictMono (quantumQKrawtchoukEigenvalue (N := N) q) := fun m n hmn ↦ by
  simp only [quantumQKrawtchoukEigenvalue_apply]
  linarith [pow_lt_pow_right_of_lt_one₀ hq0 hq1 (show m.1 < n.1 from hmn)]

/-- Strict positivity of nonzero quantum `q`-Krawtchouk eigenvalues `ℰ(n) > 0` for `n ≠ 0`. -/
theorem quantumQKrawtchoukEigenvalue_pos {N : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {n : Fin (N + 1)} (hn : n ≠ 0) :
    0 < quantumQKrawtchoukEigenvalue q n := by
  rw [← quantumQKrawtchoukEigenvalue_zero q]
  exact quantumQKrawtchoukEigenvalue_strictMono hq0 hq1 (Fin.pos_iff_ne_zero.mpr hn)

/-- Universal upper bound `ℰ(n) < 1` on the quantum `q`-Krawtchouk spectrum for `0 < q`. -/
theorem quantumQKrawtchoukEigenvalue_lt_one {N : ℕ} {q : ℝ} (hq0 : 0 < q) (n : Fin (N + 1)) :
    quantumQKrawtchoukEigenvalue q n < 1 := by
  simp only [quantumQKrawtchoukEigenvalue_apply]
  linarith [pow_pos hq0 n.1]

/-- Normalization constant `d_n²` of the quantum `q`-Krawtchouk polynomial family on
`Fin (N + 1)`. -/
def quantumQKrawtchoukNormSq (N : ℕ) (q p : ℝ) (n : Fin (N + 1)) : ℝ :=
  (TauCeti.qPochhammer q q N /
    (TauCeti.qPochhammer q q n.1 * TauCeti.qPochhammer q q (N - n.1))) *
  (p ^ (-(n.1 : ℤ)) * q ^ (-((N * n.1 : ℕ) : ℤ)) /
    TauCeti.qPochhammer (p⁻¹ * (q ^ n.1)⁻¹) q n.1) *
  TauCeti.qPochhammer (p⁻¹ * (q ^ N)⁻¹) q N

theorem quantumQKrawtchoukNormSq_def (N : ℕ) (q p : ℝ) :
    quantumQKrawtchoukNormSq N q p = fun n ↦
      (TauCeti.qPochhammer q q N /
        (TauCeti.qPochhammer q q n.1 * TauCeti.qPochhammer q q (N - n.1))) *
      (p ^ (-(n.1 : ℤ)) * q ^ (-((N * n.1 : ℕ) : ℤ)) /
        TauCeti.qPochhammer (p⁻¹ * (q ^ n.1)⁻¹) q n.1) *
      TauCeti.qPochhammer (p⁻¹ * (q ^ N)⁻¹) q N := by rfl

@[simp]
theorem quantumQKrawtchoukNormSq_apply (N : ℕ) (q p : ℝ) (n : Fin (N + 1)) :
    quantumQKrawtchoukNormSq N q p n =
      (TauCeti.qPochhammer q q N /
        (TauCeti.qPochhammer q q n.1 * TauCeti.qPochhammer q q (N - n.1))) *
      (p ^ (-(n.1 : ℤ)) * q ^ (-((N * n.1 : ℕ) : ℤ)) /
        TauCeti.qPochhammer (p⁻¹ * (q ^ n.1)⁻¹) q n.1) *
      TauCeti.qPochhammer (p⁻¹ * (q ^ N)⁻¹) q N := by rfl

theorem quantumQKrawtchoukNormSq_zero (N : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (p : ℝ) :
    quantumQKrawtchoukNormSq N q p 0 = TauCeti.qPochhammer (p⁻¹ * (q ^ N)⁻¹) q N := by
  simp [quantumQKrawtchoukNormSq_apply, (TauCeti.qPochhammer_pos hq1 hq0.le hq1.le N).ne']

/-- Nonvanishing of `(p⁻¹ q⁻ⁿ; q)_n` for every `n : Fin (N + 1)` when `0 < q < 1` and
`q⁻ᴺ < p`. -/
theorem quantumQKrawtchoukNormSq_denom_ne_zero (N : ℕ) {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp : (q ^ N)⁻¹ < p) (n : Fin (N + 1)) :
    TauCeti.qPochhammer (p⁻¹ * (q ^ n.1)⁻¹) q n.1 ≠ 0 :=
  (TauCeti.qPochhammer_pos
    (inv_mul_inv_pow_lt_one hq0 hq1 hp (Nat.le_of_lt_succ n.2)) hq0.le hq1.le n.1).ne'

/-- Strict positivity `0 < d_n²` of the quantum `q`-Krawtchouk normalization constants. -/
theorem quantumQKrawtchoukNormSq_pos (N : ℕ) {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp : (q ^ N)⁻¹ < p) (n : Fin (N + 1)) :
    0 < quantumQKrawtchoukNormSq N q p n := by
  have hp0 := pos_of_inv_pow_lt hq0 hp
  rw [quantumQKrawtchoukNormSq_apply]
  exact mul_pos
    (mul_pos
      (div_pos (TauCeti.qPochhammer_pos hq1 hq0.le hq1.le N)
        (mul_pos (TauCeti.qPochhammer_pos hq1 hq0.le hq1.le n.1)
          (TauCeti.qPochhammer_pos hq1 hq0.le hq1.le (N - n.1))))
      (div_pos (mul_pos (zpow_pos hp0 _) (zpow_pos hq0 _))
        (TauCeti.qPochhammer_pos
          (inv_mul_inv_pow_lt_one hq0 hq1 hp (Nat.le_of_lt_succ n.2)) hq0.le hq1.le n.1)))
    (TauCeti.qPochhammer_pos (inv_mul_inv_pow_lt_one hq0 hq1 hp (le_refl N)) hq0.le hq1.le N)

/-- Reversal identity `(p⁻¹ q⁻ⁿ; q)_n = (-1)^n p⁻ⁿ q^{-n(n+1)/2} (p q; q)_n`. -/
theorem quantumQKrawtchouk_qPochhammer_rev {N : ℕ} {q p : ℝ}
    (hq0 : q ≠ 0) (hp0 : p ≠ 0) (n : Fin (N + 1)) :
    TauCeti.qPochhammer (p⁻¹ * (q ^ n.1)⁻¹) q n.1 =
      (-1 : ℝ) ^ n.1 * p ^ (-(n.1 : ℤ)) * q ^ (-((n.1 * (n.1 + 1) / 2 : ℕ) : ℤ)) *
        TauCeti.qPochhammer (p * q) q n.1 := by
  rw [QCalculus.qPochhammer_mul_inv_pow_eq hq0 (inv_ne_zero hp0) n.1, inv_pow,
    ← zpow_natCast p n.1, ← zpow_neg, Nat.choose_two_right (n.1 + 1), Nat.add_sub_cancel,
    mul_comm (n.1 + 1) n.1, ← zpow_natCast q (n.1 * (n.1 + 1) / 2), ← zpow_neg,
    div_inv_eq_mul, mul_comm q p]

/-! ### Section 3: Dual Quantum `q`-Krawtchouk Polynomials and Boundary Evaluations -/

/-- Dual quantum `q`-Krawtchouk polynomial `P̌_n(x) = ₂φ₁(q⁻ⁿ, q⁻ˣ; q⁻ᴺ | q; p q^{n + 1})`
on `Fin (N + 1)`. -/
def quantumQKrawtchoukPoly (N : ℕ) (q p : ℝ) (n x : Fin (N + 1)) : ℝ :=
  QCalculus.phi21 ((q ^ n.1)⁻¹) ((q ^ x.1)⁻¹) ((q ^ N)⁻¹) q (p * q ^ (n.1 + 1))

theorem quantumQKrawtchoukPoly_def (N : ℕ) (q p : ℝ) :
    quantumQKrawtchoukPoly N q p = fun n x ↦
      QCalculus.phi21 ((q ^ n.1)⁻¹) ((q ^ x.1)⁻¹) ((q ^ N)⁻¹) q (p * q ^ (n.1 + 1)) := by rfl

@[simp]
theorem quantumQKrawtchoukPoly_apply (N : ℕ) (q p : ℝ) (n x : Fin (N + 1)) :
    quantumQKrawtchoukPoly N q p n x =
      QCalculus.phi21 ((q ^ n.1)⁻¹) ((q ^ x.1)⁻¹) ((q ^ N)⁻¹) q (p * q ^ (n.1 + 1)) := by rfl

/-- Universal boundary normalization `P̌_n(0) = 1` for the quantum `q`-Krawtchouk polynomials. -/
theorem quantumQKrawtchoukPoly_zero_right (N : ℕ) {q : ℝ} (hq0 : q ≠ 0) (p : ℝ)
    (n : Fin (N + 1)) :
    quantumQKrawtchoukPoly N q p n 0 = 1 := by
  rw [quantumQKrawtchoukPoly_apply, QCalculus.phi21_inv_pow_eq_sum_range hq0,
    Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0; obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0; simp
  · simp

/-- Ground-mode constancy `P̌_0(x) = 1` for the quantum `q`-Krawtchouk polynomials. -/
theorem quantumQKrawtchoukPoly_zero_left (N : ℕ) {q : ℝ} (hq0 : q ≠ 0) (p : ℝ)
    (x : Fin (N + 1)) :
    quantumQKrawtchoukPoly N q p 0 x = 1 := by
  rw [quantumQKrawtchoukPoly_apply, QCalculus.phi21_inv_pow_eq_sum_range hq0]; simp

private lemma qPochhammer_inv_pow_ne_zero_of_le' {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {N k : ℕ} (hkN : k ≤ N) : TauCeti.qPochhammer ((q ^ N)⁻¹) q k ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro j hj h
  refine (pow_lt_pow_right_of_lt_one₀ hq0 hq1 (Nat.lt_of_lt_of_le hj hkN)).ne ?_
  calc q ^ N = q ^ N * ((q ^ N)⁻¹ * q ^ j) := by rw [h, mul_one]
    _ = q ^ j := by rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero N hq0.ne'), one_mul]

/-- Right-endpoint reduction `P̌_n(N) = ₁φ₀(q⁻ⁿ; - | q; p q^{n + 1})`. -/
theorem quantumQKrawtchoukPoly_last_eq_basicHypergeom (N : ℕ) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (p : ℝ) (n : Fin (N + 1)) :
    quantumQKrawtchoukPoly N q p n (Fin.last N) =
      QCalculus.basicHypergeom ![((q ^ n.1)⁻¹)] ![] q (p * q ^ (n.1 + 1)) := by
  rw [quantumQKrawtchoukPoly_apply, QCalculus.phi21_inv_pow_eq_sum_range hq0.ne',
    QCalculus.basicHypergeom_eq_sum_range_of_inv_pow ![] hq0.ne' _ n.1 0 rfl]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hqNk := qPochhammer_inv_pow_ne_zero_of_le' hq0 hq1
    (Nat.le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) (Nat.le_of_lt_succ n.2))
  simp only [Fin.val_last, QCalculus.basicHypergeomTerm_def, Fin.prod_univ_one,
    Fin.prod_univ_zero, Matrix.cons_val_zero, mul_one]
  have hexp : ((1 : ℤ) + (0 : ℕ) - (1 : ℕ)) = 0 := rfl
  rw [hexp, zpow_zero, mul_one, mul_div_mul_right _ _ hqNk]

/-- Closed-form right-endpoint value `P̌_n(N) = (p q; q)_n` via Cauchy's finite `q`-binomial
theorem. -/
theorem quantumQKrawtchoukPoly_last (N : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (p : ℝ)
    (n : Fin (N + 1)) :
    quantumQKrawtchoukPoly N q p n (Fin.last N) = TauCeti.qPochhammer (p * q) q n.1 := by
  rw [quantumQKrawtchoukPoly_last_eq_basicHypergeom N hq0 hq1 p n,
    QCalculus.basicHypergeom_eq_sum_range_of_inv_pow ![] hq0.ne' _ n.1 0 rfl,
    QCalculus.qPochhammer_eq_sum_qBinom (p * q) q n.1]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hqqk := (TauCeti.qPochhammer_pos hq1 hq0.le hq1.le k).ne'
  have hqqsub := (TauCeti.qPochhammer_pos hq1 hq0.le hq1.le (n.1 - k)).ne'
  simp only [QCalculus.basicHypergeomTerm_def, Fin.prod_univ_one, Fin.prod_univ_zero,
    Matrix.cons_val_zero, mul_one]
  have hexp : ((1 : ℤ) + (0 : ℕ) - (1 : ℕ)) = 0 := rfl
  rw [hexp, zpow_zero, mul_one, QCalculus.qPochhammer_inv_pow_eq hq0.ne' hkn hqqsub,
    QCalculus.qBinom_eq_qPochhammer_div hkn hqqk hqqsub, pow_succ' q n.1, ← mul_assoc p q,
    mul_pow (p * q) (q ^ n.1) k, ← pow_mul q n.1 k]
  field_simp [hqqk, hqqsub, pow_ne_zero (n.1 * k) hq0.ne']

/-! ### Section 4: Second-Order Difference Equation and Orthogonality -/

private lemma finDiffOp_sum' {N : ℕ} (B D : Fin (N + 1) → ℝ) {ι : Type*} (s : Finset ι)
    (f : ι → Fin (N + 1) → ℝ) (x : Fin (N + 1)) :
    finDiffOp B D (fun y ↦ ∑ k ∈ s, f k y) x = ∑ k ∈ s, finDiffOp B D (f k) x := by
  simp only [finDiffOp_apply]
  split_ifs
  · rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum,
      Finset.sum_add_distrib]
  · rw [← Finset.sum_sub_distrib, Finset.mul_sum]; simp
  · rw [← Finset.sum_sub_distrib, Finset.mul_sum]; simp
  · simp

private lemma finDiffOp_const_mul' {N : ℕ} (B D : Fin (N + 1) → ℝ) (c : ℝ)
    (u : Fin (N + 1) → ℝ) (x : Fin (N + 1)) :
    finDiffOp B D (fun y ↦ c * u y) x = c * finDiffOp B D u x := by
  simp only [finDiffOp_apply]; split_ifs <;> ring

private lemma sum_finPhi0_sq_mul_finDiffOp' {N : ℕ} {B D : Fin (N + 1) → ℝ}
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

private lemma finDiffOp_selfAdjoint' {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (u v : Fin (N + 1) → ℝ) :
    (∑ x : Fin (N + 1), finPhi0 B D x ^ 2 * finDiffOp B D u x * v x) =
      ∑ x : Fin (N + 1), finPhi0 B D x ^ 2 * u x * finDiffOp B D v x := by
  rw [sum_finPhi0_sq_mul_finDiffOp' hBD u v,
    show (∑ x : Fin (N + 1), finPhi0 B D x ^ 2 * u x * finDiffOp B D v x) =
      ∑ x : Fin (N + 1), finPhi0 B D x ^ 2 * finDiffOp B D v x * u x from
      Finset.sum_congr rfl fun _ _ ↦ by ring,
    sum_finPhi0_sq_mul_finDiffOp' hBD v u]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma quantumQKrawtchouk_finDiffOp_basis (N : ℕ) {q p : ℝ} (hq0 : q ≠ 0) (hp0 : p ≠ 0)
    (k : ℕ) (x : Fin (N + 1)) :
    finDiffOp (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p)
        (fun y ↦ TauCeti.qPochhammer ((q ^ y.1)⁻¹) q (k + 1)) x =
      (1 - q ^ (k + 1)) * TauCeti.qPochhammer ((q ^ x.1)⁻¹) q (k + 1) -
      p⁻¹ * q⁻¹ * (1 - q ^ (k + 1)) * (1 - (q ^ N)⁻¹ * q ^ k) *
        TauCeti.qPochhammer ((q ^ x.1)⁻¹) q k := by
  rw [finDiffOp_apply]
  have hB : (if hx : x.1 < N then
      quantumQKrawtchoukB N q p x * (TauCeti.qPochhammer ((q ^ x.1)⁻¹) q (k + 1) -
        TauCeti.qPochhammer ((q ^ (⟨x.1 + 1, Nat.succ_lt_succ hx⟩ : Fin (N + 1)).1)⁻¹) q (k + 1))
      else 0) =
      quantumQKrawtchoukB N q p x * ((q ^ x.1)⁻¹ * (q⁻¹ - q ^ k) *
        TauCeti.qPochhammer ((q ^ x.1)⁻¹) q k) := by
    split_ifs with hx
    · simp only
      rw [TauCeti.qPochhammer_succ ((q ^ x.1)⁻¹) q k,
        TauCeti.qPochhammer_succ_left ((q ^ (x.1 + 1))⁻¹) q k,
        show (q ^ (x.1 + 1))⁻¹ * q = (q ^ x.1)⁻¹ by
          rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ hq0, mul_one],
        show (q ^ (x.1 + 1))⁻¹ = q⁻¹ * (q ^ x.1)⁻¹ by rw [pow_succ, mul_inv, mul_comm]]
      ring
    · rw [show x = Fin.last N from Fin.ext (by simp only [Fin.val_last]; have := x.2; omega)]
      simp [quantumQKrawtchoukB_apply]
  have hD : (if 0 < x.1 then
      quantumQKrawtchoukD N q p x * (TauCeti.qPochhammer ((q ^ x.1)⁻¹) q (k + 1) -
        TauCeti.qPochhammer
          ((q ^ (⟨x.1 - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) x.2⟩ : Fin (N + 1)).1)⁻¹) q (k + 1))
      else 0) =
      -(1 - p⁻¹ * q ^ ((x.1 : ℤ) - (N : ℤ) - 1)) * (q ^ (k + 1) - 1) *
        TauCeti.qPochhammer ((q ^ x.1)⁻¹) q (k + 1) := by
    split_ifs with hx0
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hx0.ne'
      have hpred : (1 - q ^ x.1) * (TauCeti.qPochhammer ((q ^ x.1)⁻¹) q (k + 1) -
          TauCeti.qPochhammer
            ((q ^ (⟨x.1 - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) x.2⟩ : Fin (N + 1)).1)⁻¹)
            q (k + 1)) =
          -(q ^ (k + 1) - 1) * TauCeti.qPochhammer ((q ^ x.1)⁻¹) q (k + 1) := by
        simp only
        rw [hm, Nat.succ_eq_add_one, Nat.add_sub_cancel,
          TauCeti.qPochhammer_succ_left ((q ^ (m + 1))⁻¹) q k,
          show (q ^ (m + 1))⁻¹ * q = (q ^ m)⁻¹ by
            rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ hq0, mul_one],
          TauCeti.qPochhammer_succ ((q ^ m)⁻¹) q k, pow_succ q m, pow_succ q k, mul_inv]
        field_simp [hq0, pow_ne_zero m hq0]; ring
      calc quantumQKrawtchoukD N q p x * (TauCeti.qPochhammer ((q ^ x.1)⁻¹) q (k + 1) -
              TauCeti.qPochhammer
                ((q ^ (⟨x.1 - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) x.2⟩ : Fin (N + 1)).1)⁻¹)
                q (k + 1))
          = (1 - p⁻¹ * q ^ ((x.1 : ℤ) - (N : ℤ) - 1)) *
              ((1 - q ^ x.1) * (TauCeti.qPochhammer ((q ^ x.1)⁻¹) q (k + 1) -
                TauCeti.qPochhammer
                  ((q ^ (⟨x.1 - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) x.2⟩ : Fin (N + 1)).1)⁻¹)
                  q (k + 1))) := by rw [quantumQKrawtchoukD_apply]; ring
        _ = _ := by rw [hpred]; ring
    · rw [show x.1 = 0 by omega]; simp
  rw [hB, hD, quantumQKrawtchoukB_apply, TauCeti.qPochhammer_succ ((q ^ x.1)⁻¹) q k,
    show (x.1 : ℤ) - (N : ℤ) - 1 = ((x.1 : ℤ) - (N : ℤ)) + (-1 : ℤ) by omega,
    zpow_add₀ hq0, zpow_neg_one, sub_eq_add_neg (x.1 : ℤ) (N : ℤ), zpow_add₀ hq0,
    zpow_natCast, zpow_neg, zpow_natCast, pow_succ q k]
  field_simp [hq0, hp0, pow_ne_zero x.1 hq0, pow_ne_zero N hq0]; ring

private def qKrawCoeff (N : ℕ) (q p : ℝ) (n k : ℕ) : ℝ :=
  (TauCeti.qPochhammer ((q ^ n)⁻¹) q k /
    (TauCeti.qPochhammer q q k * TauCeti.qPochhammer ((q ^ N)⁻¹) q k)) *
    (p * q ^ (n + 1)) ^ k

private lemma qKrawDen_ne_zero (N : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {k : ℕ} (hkN : k ≤ N) :
    TauCeti.qPochhammer q q k * TauCeti.qPochhammer ((q ^ N)⁻¹) q k ≠ 0 :=
  mul_ne_zero (TauCeti.qPochhammer_pos hq1 hq0.le hq1.le k).ne'
    (qPochhammer_inv_pow_ne_zero_of_le' hq0 hq1 hkN)

/-- Second-order difference eigenvalue equation `(ℋ̃ P̌_n)(x) = (1 - q^n) P̌_n(x)` for the quantum
`q`-Krawtchouk polynomials on `Fin (N + 1)`. -/
theorem quantumQKrawtchoukPoly_finDiffOp (N : ℕ) {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp0 : p ≠ 0) (n x : Fin (N + 1)) :
    finDiffOp (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p)
        (quantumQKrawtchoukPoly N q p n) x =
      quantumQKrawtchoukEigenvalue q n * quantumQKrawtchoukPoly N q p n x := by
  have hpoly : ∀ y : Fin (N + 1), quantumQKrawtchoukPoly N q p n y =
      ∑ k ∈ Finset.range (n.1 + 1),
        qKrawCoeff N q p n.1 k * TauCeti.qPochhammer ((q ^ y.1)⁻¹) q k := fun y ↦ by
    rw [quantumQKrawtchoukPoly_apply, QCalculus.phi21_inv_pow_eq_sum_range hq0.ne']
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [qKrawCoeff]; ring
  rw [show quantumQKrawtchoukPoly N q p n = fun y ↦ ∑ k ∈ Finset.range (n.1 + 1),
      qKrawCoeff N q p n.1 k * TauCeti.qPochhammer ((q ^ y.1)⁻¹) q k from funext hpoly,
    finDiffOp_sum']
  dsimp only
  simp_rw [finDiffOp_const_mul']
  rw [Finset.sum_range_succ' _ n.1,
    show finDiffOp (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p)
      (fun y ↦ TauCeti.qPochhammer ((q ^ y.1)⁻¹) q 0) x = 0 by simp [finDiffOp_apply],
    mul_zero, add_zero]
  have hstep : ∀ k ∈ Finset.range n.1,
      qKrawCoeff N q p n.1 (k + 1) *
          (-(p⁻¹ * q⁻¹ * (1 - q ^ (k + 1)) * (1 - (q ^ N)⁻¹ * q ^ k))) =
        ((1 - q ^ n.1) - (1 - q ^ k)) * qKrawCoeff N q p n.1 k := by
    intro k hk
    have hkN : k + 1 ≤ N := Nat.le_trans (Finset.mem_range.mp hk) (Nat.le_of_lt_succ n.2)
    have hden1 := qKrawDen_ne_zero N hq0 hq1 hkN
    have hden0 := qKrawDen_ne_zero N hq0 hq1 (Nat.le_of_succ_le hkN)
    apply mul_right_cancel₀ hden1
    have hl : qKrawCoeff N q p n.1 (k + 1) *
        (-(p⁻¹ * q⁻¹ * (1 - q ^ (k + 1)) * (1 - (q ^ N)⁻¹ * q ^ k))) *
        (TauCeti.qPochhammer q q (k + 1) * TauCeti.qPochhammer ((q ^ N)⁻¹) q (k + 1)) =
      TauCeti.qPochhammer ((q ^ n.1)⁻¹) q (k + 1) * (p * q ^ (n.1 + 1)) ^ (k + 1) *
        (-(p⁻¹ * q⁻¹ * (1 - q ^ (k + 1)) * (1 - (q ^ N)⁻¹ * q ^ k))) := by
      dsimp only [qKrawCoeff]
      calc _ = (TauCeti.qPochhammer ((q ^ n.1)⁻¹) q (k + 1) /
            (TauCeti.qPochhammer q q (k + 1) * TauCeti.qPochhammer ((q ^ N)⁻¹) q (k + 1)) *
            (TauCeti.qPochhammer q q (k + 1) * TauCeti.qPochhammer ((q ^ N)⁻¹) q (k + 1))) *
            ((p * q ^ (n.1 + 1)) ^ (k + 1) *
              (-(p⁻¹ * q⁻¹ * (1 - q ^ (k + 1)) * (1 - (q ^ N)⁻¹ * q ^ k)))) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ hden1]; ring
    have hr : ((1 - q ^ n.1) - (1 - q ^ k)) * qKrawCoeff N q p n.1 k *
        (TauCeti.qPochhammer q q (k + 1) * TauCeti.qPochhammer ((q ^ N)⁻¹) q (k + 1)) =
      ((1 - q ^ n.1) - (1 - q ^ k)) *
        (TauCeti.qPochhammer ((q ^ n.1)⁻¹) q k * (p * q ^ (n.1 + 1)) ^ k) *
        ((1 - q * q ^ k) * (1 - (q ^ N)⁻¹ * q ^ k)) := by
      rw [TauCeti.qPochhammer_succ q q k, TauCeti.qPochhammer_succ ((q ^ N)⁻¹) q k]
      dsimp only [qKrawCoeff]
      calc _ = (TauCeti.qPochhammer ((q ^ n.1)⁻¹) q k /
            (TauCeti.qPochhammer q q k * TauCeti.qPochhammer ((q ^ N)⁻¹) q k) *
            (TauCeti.qPochhammer q q k * TauCeti.qPochhammer ((q ^ N)⁻¹) q k)) *
            (((1 - q ^ n.1) - (1 - q ^ k)) * (p * q ^ (n.1 + 1)) ^ k *
              ((1 - q * q ^ k) * (1 - (q ^ N)⁻¹ * q ^ k))) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ hden0]; ring
    rw [hl, hr, TauCeti.qPochhammer_succ ((q ^ n.1)⁻¹) q k, pow_succ (p * q ^ (n.1 + 1)) k,
      pow_succ q n.1, pow_succ' q k]
    field_simp [hq0.ne', hp0, pow_ne_zero n.1 hq0.ne']; ring
  have hexpand : (∑ k ∈ Finset.range n.1,
      qKrawCoeff N q p n.1 (k + 1) *
        finDiffOp (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p)
          (fun y ↦ TauCeti.qPochhammer ((q ^ y.1)⁻¹) q (k + 1)) x) =
      (∑ k ∈ Finset.range n.1,
        (1 - q ^ (k + 1)) * qKrawCoeff N q p n.1 (k + 1) *
          TauCeti.qPochhammer ((q ^ x.1)⁻¹) q (k + 1)) +
      (∑ k ∈ Finset.range n.1,
        ((1 - q ^ n.1) - (1 - q ^ k)) * qKrawCoeff N q p n.1 k *
          TauCeti.qPochhammer ((q ^ x.1)⁻¹) q k) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [quantumQKrawtchouk_finDiffOp_basis N hq0.ne' hp0 k x, sub_eq_add_neg, mul_add,
        ← hstep k hk]; ring
  have h1 : (∑ k ∈ Finset.range n.1,
      (1 - q ^ (k + 1)) * qKrawCoeff N q p n.1 (k + 1) *
        TauCeti.qPochhammer ((q ^ x.1)⁻¹) q (k + 1)) =
      ∑ k ∈ Finset.range (n.1 + 1),
        (1 - q ^ k) * qKrawCoeff N q p n.1 k * TauCeti.qPochhammer ((q ^ x.1)⁻¹) q k := by
    rw [Finset.sum_range_succ' _ n.1]; simp
  have h2 : (∑ k ∈ Finset.range n.1,
      ((1 - q ^ n.1) - (1 - q ^ k)) * qKrawCoeff N q p n.1 k *
        TauCeti.qPochhammer ((q ^ x.1)⁻¹) q k) =
      ∑ k ∈ Finset.range (n.1 + 1),
        ((1 - q ^ n.1) - (1 - q ^ k)) * qKrawCoeff N q p n.1 k *
          TauCeti.qPochhammer ((q ^ x.1)⁻¹) q k := by
    rw [Finset.sum_range_succ _ n.1]; simp
  rw [hexpand, h1, h2, ← Finset.sum_add_distrib, quantumQKrawtchoukEigenvalue_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma quantumQKrawtchoukPoly_orthogonal_of_ne (N : ℕ) {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp : (q ^ N)⁻¹ < p)
    {n m : Fin (N + 1)} (hnm : n ≠ m) :
    (∑ x : Fin (N + 1),
      finPhi0 (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p) x ^ 2 *
        quantumQKrawtchoukPoly N q p n x * quantumQKrawtchoukPoly N q p m x) = 0 := by
  have hp0 := (pos_of_inv_pow_lt hq0 hp).ne'
  have hsa := finDiffOp_selfAdjoint' (quantumQKrawtchouk_isFinBirthDeathRates N hq0 hq1 hp)
    (quantumQKrawtchoukPoly N q p n) (quantumQKrawtchoukPoly N q p m)
  have hl : (∑ x : Fin (N + 1),
      finPhi0 (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p) x ^ 2 *
        finDiffOp (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p)
          (quantumQKrawtchoukPoly N q p n) x * quantumQKrawtchoukPoly N q p m x) =
      quantumQKrawtchoukEigenvalue q n * ∑ x : Fin (N + 1),
        finPhi0 (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p) x ^ 2 *
          quantumQKrawtchoukPoly N q p n x * quantumQKrawtchoukPoly N q p m x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by
      rw [quantumQKrawtchoukPoly_finDiffOp N hq0 hq1 hp0 n x]; ring
  have hr : (∑ x : Fin (N + 1),
      finPhi0 (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p) x ^ 2 *
        quantumQKrawtchoukPoly N q p n x *
        finDiffOp (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p)
          (quantumQKrawtchoukPoly N q p m) x) =
      quantumQKrawtchoukEigenvalue q m * ∑ x : Fin (N + 1),
        finPhi0 (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p) x ^ 2 *
          quantumQKrawtchoukPoly N q p n x * quantumQKrawtchoukPoly N q p m x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by
      rw [quantumQKrawtchoukPoly_finDiffOp N hq0 hq1 hp0 m x]; ring
  rw [hl, hr] at hsa
  have hne := (quantumQKrawtchoukEigenvalue_strictMono hq0 hq1).injective.ne hnm
  exact (mul_eq_zero.mp (by linear_combination hsa :
    (quantumQKrawtchoukEigenvalue q n - quantumQKrawtchoukEigenvalue q m) * _ = 0)).resolve_left
      (sub_ne_zero.mpr hne)

private def qKrawRecA (N : ℕ) (q p : ℝ) (n : ℕ) : ℝ :=
  (1 - (q ^ N)⁻¹ * q ^ n) / (p * q ^ (2 * n + 1))

private def qKrawRecC (q p : ℝ) (n : ℕ) : ℝ :=
  (1 - q ^ n) * (1 - p * q ^ n) / (p * q ^ (2 * n))

private lemma qKrawPoly_eq_sum_range_N (N : ℕ) {q : ℝ} (hq0 : q ≠ 0) (p : ℝ)
    (n x : Fin (N + 1)) :
    quantumQKrawtchoukPoly N q p n x = ∑ k ∈ Finset.range (N + 1),
      qKrawCoeff N q p n.1 k * TauCeti.qPochhammer ((q ^ x.1)⁻¹) q k := by
  rw [quantumQKrawtchoukPoly_apply, QCalculus.phi21_inv_pow_eq_sum_range hq0,
    ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.le_of_lt_succ n.2)))]
  · exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [qKrawCoeff]; ring
  · intro k _ hkn; rw [Finset.mem_range, not_lt] at hkn
    simp [qKrawCoeff, QCalculus.qPochhammer_inv_pow_eq_zero_of_lt hq0 hkn]

private lemma qKrawCoeff_three_term (N : ℕ) {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp0 : p ≠ 0) {n k : ℕ} (hk : k ≤ N) :
    ((q ^ k)⁻¹ - 1) * qKrawCoeff N q p n k -
        (if k = 0 then 0 else (q ^ (k - 1))⁻¹ * qKrawCoeff N q p n (k - 1)) =
      qKrawRecA N q p n * qKrawCoeff N q p (n + 1) k -
        (qKrawRecA N q p n + qKrawRecC q p n) * qKrawCoeff N q p n k +
        qKrawRecC q p n * qKrawCoeff N q p (n - 1) k := by
  rcases k with _ | j
  · simp only [↓reduceIte, qKrawCoeff, TauCeti.qPochhammer_zero, pow_zero, inv_one, sub_self,
      mul_one, div_one]; ring
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hD1 := qKrawDen_ne_zero N hq0 hq1 hk
    have hD0 := qKrawDen_ne_zero N hq0 hq1 (Nat.le_of_succ_le hk)
    rcases n with _ | m
    · have hC0 : qKrawRecC q p 0 = 0 := by simp [qKrawRecC]
      rw [hC0, add_zero, zero_mul, add_zero]
      rcases j with _ | i
      · simp only [qKrawRecA, qKrawCoeff, TauCeti.qPochhammer_zero, TauCeti.qPochhammer_one,
          pow_zero, pow_one, inv_one, sub_self, mul_zero, zero_mul, zero_add, zero_div, mul_one,
          div_one]
        have hd1 : (1 - q) * (1 - (q ^ N)⁻¹) ≠ 0 := by simpa using hD1
        apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hp0 hq0.ne') hd1)
        calc (0 - 1) * (p * q * ((1 - q) * (1 - (q ^ N)⁻¹)))
            = -(p * q * ((1 - q) * (1 - (q ^ N)⁻¹))) := by ring
          _ = ((1 - (q ^ N)⁻¹) / (p * q) * (p * q)) *
                ((1 - q⁻¹) / ((1 - q) * (1 - (q ^ N)⁻¹)) *
                  ((1 - q) * (1 - (q ^ N)⁻¹)) * (p * q ^ 2)) := by
              rw [div_mul_cancel₀ _ (mul_ne_zero hp0 hq0.ne'), div_mul_cancel₀ _ hd1]
              field_simp [hq0.ne']; ring
          _ = _ := by ring
      · have hz0 : qKrawCoeff N q p 0 (i + 2) = 0 := by simp [qKrawCoeff]
        have hz1 : qKrawCoeff N q p 0 (i + 1) = 0 := by simp [qKrawCoeff]
        have hz2 : qKrawCoeff N q p 1 (i + 2) = 0 := by
          dsimp only [qKrawCoeff]
          rw [QCalculus.qPochhammer_inv_pow_eq_zero_of_lt hq0.ne' (by omega : 1 < i + 2)]; simp
        rw [hz0, hz1, hz2]; ring
    · set P1 := TauCeti.qPochhammer ((q ^ (m + 1))⁻¹) q j
      set D1 := TauCeti.qPochhammer q q (j + 1) * TauCeti.qPochhammer ((q ^ N)⁻¹) q (j + 1)
      have hc_prev : qKrawCoeff N q p (m + 1) j * D1 =
          P1 * ((1 - q * q ^ j) * (1 - (q ^ N)⁻¹ * q ^ j)) * (p * q ^ (m + 2)) ^ j := by
        dsimp only [qKrawCoeff, D1]
        rw [TauCeti.qPochhammer_succ q q j, TauCeti.qPochhammer_succ ((q ^ N)⁻¹) q j]
        calc _ = (P1 / (TauCeti.qPochhammer q q j * TauCeti.qPochhammer ((q ^ N)⁻¹) q j) *
              (TauCeti.qPochhammer q q j * TauCeti.qPochhammer ((q ^ N)⁻¹) q j)) *
              ((1 - q * q ^ j) * (1 - (q ^ N)⁻¹ * q ^ j) * (p * q ^ (m + 2)) ^ j) := by ring
          _ = _ := by rw [div_mul_cancel₀ _ hD0]; ring
      have hc_curr : qKrawCoeff N q p (m + 1) (j + 1) * D1 =
          P1 * (1 - (q ^ (m + 1))⁻¹ * q ^ j) * (p * q ^ (m + 2)) ^ (j + 1) := by
        dsimp only [qKrawCoeff]
        rw [TauCeti.qPochhammer_succ ((q ^ (m + 1))⁻¹) q j,
          mul_right_comm _ ((p * q ^ (m + 2)) ^ (j + 1)) D1, div_mul_cancel₀ _ hD1]
      have hc_next : qKrawCoeff N q p (m + 2) (j + 1) * D1 =
          (1 - (q ^ (m + 2))⁻¹) * P1 * (p * q ^ (m + 3)) ^ (j + 1) := by
        dsimp only [qKrawCoeff]
        have hp_sh : TauCeti.qPochhammer ((q ^ (m + 2))⁻¹) q (j + 1) =
            (1 - (q ^ (m + 2))⁻¹) * P1 := by
          rw [TauCeti.qPochhammer_succ_left,
            show (q ^ (m + 2))⁻¹ * q = (q ^ (m + 1))⁻¹ by
              rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ hq0.ne', mul_one]]
        rw [hp_sh, mul_right_comm _ ((p * q ^ (m + 3)) ^ (j + 1)) D1, div_mul_cancel₀ _ hD1]
      have hc_down : (1 - q ^ (m + 1)) * qKrawCoeff N q p m (j + 1) * D1 =
          -q ^ (m + 1) * (P1 * (1 - (q ^ (m + 1))⁻¹ * q ^ j) *
            (1 - (q ^ (m + 1))⁻¹ * q ^ (j + 1))) * (p * q ^ (m + 1)) ^ (j + 1) := by
        dsimp only [qKrawCoeff]
        have hp_dn : (1 - q ^ (m + 1)) * TauCeti.qPochhammer ((q ^ m)⁻¹) q (j + 1) =
            -q ^ (m + 1) * (P1 * (1 - (q ^ (m + 1))⁻¹ * q ^ j) *
              (1 - (q ^ (m + 1))⁻¹ * q ^ (j + 1))) := by
          have h1 : 1 - q ^ (m + 1) = -q ^ (m + 1) * (1 - (q ^ (m + 1))⁻¹) := by
            field_simp [pow_ne_zero (m + 1) hq0.ne']; ring
          rw [h1, mul_assoc, show (q ^ m)⁻¹ = (q ^ (m + 1))⁻¹ * q by
              rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ hq0.ne', mul_one],
            ← TauCeti.qPochhammer_succ_left ((q ^ (m + 1))⁻¹) q (j + 1),
            TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ]
        calc (1 - q ^ (m + 1)) *
              (TauCeti.qPochhammer ((q ^ m)⁻¹) q (j + 1) / D1 * (p * q ^ (m + 1)) ^ (j + 1)) * D1
            = ((1 - q ^ (m + 1)) * TauCeti.qPochhammer ((q ^ m)⁻¹) q (j + 1)) *
                (p * q ^ (m + 1)) ^ (j + 1) / D1 * D1 := by ring
          _ = _ := by rw [div_mul_cancel₀ _ hD1, hp_dn]
      rw [Nat.add_sub_cancel]
      have hdenA : p * q ^ (2 * (m + 1) + 1) ≠ 0 :=
        mul_ne_zero hp0 (pow_ne_zero _ hq0.ne')
      have hdenC : p * q ^ (2 * (m + 1)) ≠ 0 :=
        mul_ne_zero hp0 (pow_ne_zero _ hq0.ne')
      apply mul_right_cancel₀ (mul_ne_zero hdenA hD1)
      have hA_cl : ∀ u : ℝ, qKrawRecA N q p (m + 1) * u * (p * q ^ (2 * (m + 1) + 1) * D1) =
          (1 - (q ^ N)⁻¹ * q ^ (m + 1)) * (u * D1) := fun u ↦ by
        dsimp only [qKrawRecA]
        calc _ = ((1 - (q ^ N)⁻¹ * q ^ (m + 1)) / (p * q ^ (2 * (m + 1) + 1)) *
              (p * q ^ (2 * (m + 1) + 1))) * (u * D1) := by ring
          _ = _ := by rw [div_mul_cancel₀ _ hdenA]
      have hC_cl : ∀ u : ℝ, qKrawRecC q p (m + 1) * u * (p * q ^ (2 * (m + 1) + 1) * D1) =
          q * (1 - p * q ^ (m + 1)) * ((1 - q ^ (m + 1)) * u * D1) := fun u ↦ by
        dsimp only [qKrawRecC]
        rw [show 2 * (m + 1) + 1 = 2 * (m + 1) + 0 + 1 by omega, Nat.add_zero,
          pow_succ q (2 * (m + 1))]
        calc _ = ((1 - q ^ (m + 1)) * (1 - p * q ^ (m + 1)) / (p * q ^ (2 * (m + 1))) *
              (p * q ^ (2 * (m + 1)))) * (q * u * D1) := by ring
          _ = _ := by rw [div_mul_cancel₀ _ hdenC]; ring
      calc (((q ^ (j + 1))⁻¹ - 1) * qKrawCoeff N q p (m + 1) (j + 1) -
              (q ^ j)⁻¹ * qKrawCoeff N q p (m + 1) j) * (p * q ^ (2 * (m + 1) + 1) * D1)
          = (((q ^ (j + 1))⁻¹ - 1) * (qKrawCoeff N q p (m + 1) (j + 1) * D1) -
              (q ^ j)⁻¹ * (qKrawCoeff N q p (m + 1) j * D1)) *
              (p * q ^ (2 * (m + 1) + 1)) := by ring
        _ = (1 - (q ^ N)⁻¹ * q ^ (m + 1)) * (qKrawCoeff N q p (m + 2) (j + 1) * D1) -
            ((1 - (q ^ N)⁻¹ * q ^ (m + 1)) * (qKrawCoeff N q p (m + 1) (j + 1) * D1) +
              q * (1 - p * q ^ (m + 1)) *
                ((1 - q ^ (m + 1)) * qKrawCoeff N q p (m + 1) (j + 1) * D1)) +
            q * (1 - p * q ^ (m + 1)) *
              ((1 - q ^ (m + 1)) * qKrawCoeff N q p m (j + 1) * D1) := by
            have hc_m : (1 - q ^ (m + 1)) * qKrawCoeff N q p (m + 1) (j + 1) * D1 =
                (1 - q ^ (m + 1)) * (qKrawCoeff N q p (m + 1) (j + 1) * D1) := by ring
            rw [hc_m, hc_prev, hc_curr, hc_next, hc_down,
              mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
              show (m + 1) * (j + 1) = m * j + m + j + 1 by ring,
              show (m + 2) * j = m * j + j + j by ring,
              show (m + 2) * (j + 1) = m * j + m + j + j + 2 by ring,
              show (m + 3) * (j + 1) = m * j + m + j + j + j + 3 by ring,
              show 2 * (m + 1) + 1 = m + m + 3 by omega, pow_add q (m + m) 3, pow_add q m m,
              pow_succ q (m + 1), pow_succ q m, pow_succ q j]
            simp only [pow_add, pow_one, mul_inv]
            field_simp [hq0.ne', pow_ne_zero m hq0.ne', pow_ne_zero j hq0.ne',
              pow_ne_zero N hq0.ne']
            ring
        _ = _ := by
            symm
            rw [add_mul, sub_mul, add_mul, add_mul, hA_cl, hA_cl, hC_cl, hC_cl]

private lemma quantumQKrawtchoukPoly_three_term (N : ℕ) {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp0 : p ≠ 0) (n x : Fin (N + 1)) :
    ((q ^ x.1)⁻¹ - 1) * quantumQKrawtchoukPoly N q p n x =
      (if hn : n.1 < N then
        qKrawRecA N q p n.1 *
          quantumQKrawtchoukPoly N q p ⟨n.1 + 1, Nat.succ_lt_succ hn⟩ x else 0) -
      (qKrawRecA N q p n.1 + qKrawRecC q p n.1) * quantumQKrawtchoukPoly N q p n x +
      (if 0 < n.1 then
        qKrawRecC q p n.1 *
          quantumQKrawtchoukPoly N q p ⟨n.1 - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) n.2⟩ x
      else 0) := by
  have hlhs : ((q ^ x.1)⁻¹ - 1) * quantumQKrawtchoukPoly N q p n x =
      ∑ k ∈ Finset.range (N + 1),
        (((q ^ k)⁻¹ - 1) * qKrawCoeff N q p n.1 k -
          if k = 0 then 0 else (q ^ (k - 1))⁻¹ * qKrawCoeff N q p n.1 (k - 1)) *
          TauCeti.qPochhammer ((q ^ x.1)⁻¹) q k := by
    rw [qKrawPoly_eq_sum_range_N N hq0.ne' p n x, Finset.mul_sum]
    have hbasis : ∀ k : ℕ, ((q ^ x.1)⁻¹ - 1) *
          (qKrawCoeff N q p n.1 k * TauCeti.qPochhammer ((q ^ x.1)⁻¹) q k) =
        ((q ^ k)⁻¹ - 1) * qKrawCoeff N q p n.1 k * TauCeti.qPochhammer ((q ^ x.1)⁻¹) q k -
        (q ^ k)⁻¹ * qKrawCoeff N q p n.1 k * TauCeti.qPochhammer ((q ^ x.1)⁻¹) q (k + 1) := by
      intro k; rw [TauCeti.qPochhammer_succ ((q ^ x.1)⁻¹) q k]
      field_simp [pow_ne_zero k hq0.ne']; ring
    simp_rw [hbasis, Finset.sum_sub_distrib]
    have hshift : (∑ k ∈ Finset.range (N + 1),
        (q ^ k)⁻¹ * qKrawCoeff N q p n.1 k * TauCeti.qPochhammer ((q ^ x.1)⁻¹) q (k + 1)) =
        ∑ k ∈ Finset.range (N + 1),
          (if k = 0 then 0 else (q ^ (k - 1))⁻¹ * qKrawCoeff N q p n.1 (k - 1)) *
            TauCeti.qPochhammer ((q ^ x.1)⁻¹) q k := by
      rw [Finset.sum_range_succ _ N,
        QCalculus.qPochhammer_inv_pow_eq_zero_of_lt hq0.ne' x.2, mul_zero, add_zero]
      conv_rhs => rw [Finset.sum_range_succ' _ N]
      simp
    rw [hshift, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have htermA : (if hn : n.1 < N then
      qKrawRecA N q p n.1 *
        quantumQKrawtchoukPoly N q p ⟨n.1 + 1, Nat.succ_lt_succ hn⟩ x else 0) =
      ∑ k ∈ Finset.range (N + 1),
        qKrawRecA N q p n.1 * qKrawCoeff N q p (n.1 + 1) k *
          TauCeti.qPochhammer ((q ^ x.1)⁻¹) q k := by
    split_ifs with hn
    · rw [qKrawPoly_eq_sum_range_N N hq0.ne' p ⟨n.1 + 1, Nat.succ_lt_succ hn⟩ x, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only; ring
    · have hAN : qKrawRecA N q p N = 0 := by
        simp [qKrawRecA, inv_mul_cancel₀ (pow_ne_zero N hq0.ne')]
      rw [show n.1 = N by omega, hAN]; simp
  have htermC : (if 0 < n.1 then qKrawRecC q p n.1 *
        quantumQKrawtchoukPoly N q p ⟨n.1 - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) n.2⟩ x
      else 0) =
      ∑ k ∈ Finset.range (N + 1),
        qKrawRecC q p n.1 * qKrawCoeff N q p (n.1 - 1) k *
          TauCeti.qPochhammer ((q ^ x.1)⁻¹) q k := by
    split_ifs with hn0
    · rw [qKrawPoly_eq_sum_range_N N hq0.ne' p
        ⟨n.1 - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) n.2⟩ x, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only; ring
    · rw [show n.1 = 0 by omega, show qKrawRecC q p 0 = 0 by simp [qKrawRecC]]; simp
  rw [hlhs, htermA, htermC, qKrawPoly_eq_sum_range_N N hq0.ne' p n x, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [qKrawCoeff_three_term N hq0 hq1 hp0 (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]; ring

private lemma qKrawRecA_mul_normSq (N : ℕ) {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp : (q ^ N)⁻¹ < p) {n : ℕ} (hn : n < N) :
    qKrawRecA N q p n * quantumQKrawtchoukNormSq N q p ⟨n, Nat.lt_succ_of_lt hn⟩ =
      qKrawRecC q p (n + 1) * quantumQKrawtchoukNormSq N q p ⟨n + 1, Nat.succ_lt_succ hn⟩ := by
  have hp0 := pos_of_inv_pow_lt hq0 hp
  have hsub : N - n = (N - (n + 1)) + 1 := by omega
  have hqq_sub : TauCeti.qPochhammer q q (N - n) =
      TauCeti.qPochhammer q q (N - (n + 1)) * (1 - q ^ (N - n)) := by
    conv_lhs => rw [hsub, TauCeti.qPochhammer_succ, ← pow_succ', ← hsub]
  have hqq1 : TauCeti.qPochhammer q q (n + 1) =
      TauCeti.qPochhammer q q n * (1 - q ^ (n + 1)) := by
    rw [TauCeti.qPochhammer_succ, ← pow_succ']
  have hr_step : TauCeti.qPochhammer (p⁻¹ * (q ^ (n + 1))⁻¹) q (n + 1) =
      (1 - p⁻¹ * (q ^ (n + 1))⁻¹) * TauCeti.qPochhammer (p⁻¹ * (q ^ n)⁻¹) q n := by
    rw [TauCeti.qPochhammer_succ_left,
      show p⁻¹ * (q ^ (n + 1))⁻¹ * q = p⁻¹ * (q ^ n)⁻¹ by
        rw [pow_succ, mul_inv, mul_assoc, mul_assoc, inv_mul_cancel₀ hq0.ne', mul_one]]
  have hqqn := (TauCeti.qPochhammer_pos hq1 hq0.le hq1.le n).ne'
  have hqqsub := (TauCeti.qPochhammer_pos hq1 hq0.le hq1.le (N - (n + 1))).ne'
  have h1qn1 := sub_ne_zero.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero n)).ne'
  have h1qNn := sub_ne_zero.mpr (pow_lt_one₀ hq0.le hq1 (Nat.sub_ne_zero_of_lt hn)).ne'
  have hrn := (TauCeti.qPochhammer_pos (inv_mul_inv_pow_lt_one hq0 hq1 hp hn.le)
    hq0.le hq1.le n).ne'
  have h1rn1 : 1 - p⁻¹ * (q ^ (n + 1))⁻¹ ≠ 0 := left_ne_zero_of_mul (hr_step ▸
    (TauCeti.qPochhammer_pos (inv_mul_inv_pow_lt_one hq0 hq1 hp (Nat.succ_le_of_lt hn))
      hq0.le hq1.le (n + 1)).ne')
  have hdiv3 : ∀ x1 y1 x2 y2 x3 y3 z : ℝ,
      (x1 / y1) * ((x2 / y2) * (x3 / y3) * z) = (x1 * x2 * x3 * z) / (y1 * y2 * y3) :=
    fun _ _ _ _ _ _ _ ↦ by simp only [div_eq_mul_inv]; ring
  rw [qKrawRecA, qKrawRecC, quantumQKrawtchoukNormSq_apply, quantumQKrawtchoukNormSq_apply]
  simp only
  rw [hqq_sub, hqq1, hr_step, hdiv3, hdiv3]
  have hDL : (p * q ^ (2 * n + 1)) *
      (TauCeti.qPochhammer q q n * (TauCeti.qPochhammer q q (N - (n + 1)) * (1 - q ^ (N - n)))) *
      TauCeti.qPochhammer (p⁻¹ * (q ^ n)⁻¹) q n ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hp0.ne' (pow_ne_zero _ hq0.ne'))
      (mul_ne_zero hqqn (mul_ne_zero hqqsub h1qNn))) hrn
  have hDR : (p * q ^ (2 * (n + 1))) *
      (TauCeti.qPochhammer q q n * (1 - q ^ (n + 1)) * TauCeti.qPochhammer q q (N - (n + 1))) *
      ((1 - p⁻¹ * (q ^ (n + 1))⁻¹) * TauCeti.qPochhammer (p⁻¹ * (q ^ n)⁻¹) q n) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hp0.ne' (pow_ne_zero _ hq0.ne'))
      (mul_ne_zero (mul_ne_zero hqqn h1qn1) hqqsub)) (mul_ne_zero h1rn1 hrn)
  rw [div_eq_div_iff hDL hDR, zpow_neg p, zpow_natCast, zpow_neg p, zpow_natCast,
    zpow_neg q, zpow_natCast, zpow_neg q, zpow_natCast, Nat.mul_succ N n,
    pow_add q (N * n) N, pow_succ p n, show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
    pow_succ q (2 * n + 1), pow_succ q n]
  have hqpow : q ^ N = q ^ n * q ^ (N - n) := by rw [← pow_add, Nat.add_sub_of_le hn.le]
  field_simp [hq0.ne', hp0.ne', pow_ne_zero n hp0.ne', pow_ne_zero n hq0.ne',
    pow_ne_zero N hq0.ne', pow_ne_zero (N * n) hq0.ne']
  rw [hqpow]; ring

private lemma sum_eta_mul_qKrawPoly (N : ℕ) {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp0 : p ≠ 0) (n m : Fin (N + 1)) :
    (∑ x : Fin (N + 1),
      finPhi0 (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p) x ^ 2 *
        (((q ^ x.1)⁻¹ - 1) * quantumQKrawtchoukPoly N q p n x) *
        quantumQKrawtchoukPoly N q p m x) =
      (if hn : n.1 < N then qKrawRecA N q p n.1 *
        ∑ x : Fin (N + 1),
          finPhi0 (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p) x ^ 2 *
            quantumQKrawtchoukPoly N q p ⟨n.1 + 1, Nat.succ_lt_succ hn⟩ x *
            quantumQKrawtchoukPoly N q p m x else 0) -
      (qKrawRecA N q p n.1 + qKrawRecC q p n.1) *
        (∑ x : Fin (N + 1),
          finPhi0 (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p) x ^ 2 *
            quantumQKrawtchoukPoly N q p n x * quantumQKrawtchoukPoly N q p m x) +
      (if 0 < n.1 then qKrawRecC q p n.1 *
        ∑ x : Fin (N + 1),
          finPhi0 (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p) x ^ 2 *
            quantumQKrawtchoukPoly N q p ⟨n.1 - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) n.2⟩ x *
            quantumQKrawtchoukPoly N q p m x else 0) := by
  have hstep : ∀ x : Fin (N + 1),
      finPhi0 (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p) x ^ 2 *
        (((q ^ x.1)⁻¹ - 1) * quantumQKrawtchoukPoly N q p n x) *
        quantumQKrawtchoukPoly N q p m x =
      (if hn : n.1 < N then qKrawRecA N q p n.1 *
        (finPhi0 (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p) x ^ 2 *
          quantumQKrawtchoukPoly N q p ⟨n.1 + 1, Nat.succ_lt_succ hn⟩ x *
          quantumQKrawtchoukPoly N q p m x) else 0) -
      (qKrawRecA N q p n.1 + qKrawRecC q p n.1) *
        (finPhi0 (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p) x ^ 2 *
          quantumQKrawtchoukPoly N q p n x * quantumQKrawtchoukPoly N q p m x) +
      (if 0 < n.1 then qKrawRecC q p n.1 *
        (finPhi0 (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p) x ^ 2 *
          quantumQKrawtchoukPoly N q p ⟨n.1 - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) n.2⟩ x *
          quantumQKrawtchoukPoly N q p m x) else 0) := fun x ↦ by
    rw [quantumQKrawtchoukPoly_three_term N hq0 hq1 hp0 n x]
    by_cases hn : n.1 < N <;> by_cases hn0 : 0 < n.1 <;>
      simp only [hn, hn0, ↓reduceDIte, ↓reduceIte] <;> ring
  simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  by_cases hn : n.1 < N <;> by_cases hn0 : 0 < n.1 <;>
    simp [hn, hn0, ← Finset.mul_sum]

/-- Weighted orthogonality and exact norm-square evaluation
`∑_x φ₀(x)² P̌_n(x) P̌_m(x) = δ_{n, m} / d_n²` for the quantum `q`-Krawtchouk polynomials on
`Fin (N + 1)` when `0 < q < 1` and `q⁻ᴺ < p`. -/
theorem quantumQKrawtchoukPoly_orthogonality (N : ℕ) {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp : (q ^ N)⁻¹ < p) (n m : Fin (N + 1)) :
    (∑ x : Fin (N + 1),
      finPhi0 (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p) x ^ 2 *
        quantumQKrawtchoukPoly N q p n x * quantumQKrawtchoukPoly N q p m x) =
      if n = m then (quantumQKrawtchoukNormSq N q p n)⁻¹ else 0 := by
  by_cases hnm : n = m
  · subst hnm; simp only [↓reduceIte]
    have hp0 := (pos_of_inv_pow_lt hq0 hp).ne'
    rcases n with ⟨k, hk⟩
    induction k with
    | zero =>
      change (∑ x : Fin (N + 1),
        finPhi0 (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p) x ^ 2 *
          quantumQKrawtchoukPoly N q p 0 x * quantumQKrawtchoukPoly N q p 0 x) =
        (quantumQKrawtchoukNormSq N q p 0)⁻¹
      simp only [quantumQKrawtchoukPoly_zero_left N hq0.ne' p, mul_one,
        quantumQKrawtchoukNormSq_zero N hq0 hq1 p,
        quantumQKrawtchouk_sum_finPhi0_sq N hq0 hq1 hp]
    | succ j ih =>
      have hjN : j < N := Nat.lt_of_succ_lt_succ hk
      set nj : Fin (N + 1) := ⟨j, Nat.lt_of_succ_lt hk⟩
      set nj1 : Fin (N + 1) := ⟨j + 1, hk⟩
      have hlhs := sum_eta_mul_qKrawPoly N hq0 hq1 hp0 nj nj1
      simp only [nj, hjN, ↓reduceDIte] at hlhs
      rw [quantumQKrawtchoukPoly_orthogonal_of_ne (n := nj) (m := nj1) N hq0 hq1 hp
          (by intro h; have := congrArg Fin.val h; dsimp [nj, nj1] at this; omega),
        mul_zero, sub_zero] at hlhs
      have hprev0 : (if 0 < j then qKrawRecC q p j *
          ∑ x : Fin (N + 1),
            finPhi0 (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p) x ^ 2 *
              quantumQKrawtchoukPoly N q p ⟨j - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) nj.2⟩ x *
              quantumQKrawtchoukPoly N q p nj1 x else 0) = 0 := by
        split_ifs with hj0
        · rw [quantumQKrawtchoukPoly_orthogonal_of_ne N hq0 hq1 hp
            (by intro h; have := congrArg Fin.val h; dsimp [nj1] at this; omega), mul_zero]
        · rfl
      rw [hprev0, add_zero] at hlhs
      have hrhs := sum_eta_mul_qKrawPoly N hq0 hq1 hp0 nj1 nj
      simp only [nj1, Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel] at hrhs
      rw [quantumQKrawtchoukPoly_orthogonal_of_ne (n := nj1) (m := nj) N hq0 hq1 hp
          (by intro h; have := congrArg Fin.val h; dsimp [nj, nj1] at this; omega),
        mul_zero, sub_zero] at hrhs
      have hnext0 : (if hn : j + 1 < N then qKrawRecA N q p (j + 1) *
          ∑ x : Fin (N + 1),
            finPhi0 (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p) x ^ 2 *
              quantumQKrawtchoukPoly N q p ⟨j + 2, Nat.succ_lt_succ hn⟩ x *
              quantumQKrawtchoukPoly N q p nj x else 0) = 0 := by
        split_ifs with hj1N
        · rw [quantumQKrawtchoukPoly_orthogonal_of_ne N hq0 hq1 hp
            (by intro h; have := congrArg Fin.val h; dsimp [nj] at this; omega), mul_zero]
        · rfl
      rw [hnext0, zero_add] at hrhs
      have hsymm : (∑ x : Fin (N + 1),
          finPhi0 (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p) x ^ 2 *
            (((q ^ x.1)⁻¹ - 1) * quantumQKrawtchoukPoly N q p nj x) *
            quantumQKrawtchoukPoly N q p nj1 x) =
        ∑ x : Fin (N + 1),
          finPhi0 (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p) x ^ 2 *
            (((q ^ x.1)⁻¹ - 1) * quantumQKrawtchoukPoly N q p nj1 x) *
            quantumQKrawtchoukPoly N q p nj x :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      have heq : qKrawRecA N q p j *
          (∑ x : Fin (N + 1),
            finPhi0 (quantumQKrawtchoukB N q p) (quantumQKrawtchoukD N q p) x ^ 2 *
              quantumQKrawtchoukPoly N q p nj1 x * quantumQKrawtchoukPoly N q p nj1 x) =
          qKrawRecC q p (j + 1) * (quantumQKrawtchoukNormSq N q p nj)⁻¹ := by
        rw [← hlhs, hsymm, hrhs, ih (Nat.lt_of_succ_lt hk)]
      have hA_ne : qKrawRecA N q p j ≠ 0 := div_ne_zero
        (right_ne_zero_of_mul (TauCeti.qPochhammer_succ ((q ^ N)⁻¹) q j ▸
          qPochhammer_inv_pow_ne_zero_of_le' hq0 hq1 (Nat.succ_le_of_lt hjN)))
        (mul_ne_zero hp0 (pow_ne_zero _ hq0.ne'))
      have hdn0 := (quantumQKrawtchoukNormSq_pos N hq0 hq1 hp nj).ne'
      have hdn1 := (quantumQKrawtchoukNormSq_pos N hq0 hq1 hp nj1).ne'
      apply mul_left_cancel₀ hA_ne
      rw [heq]; field_simp [hdn0, hdn1]
      linear_combination -(qKrawRecA_mul_normSq N hq0 hq1 hp hjN)
  · simp only [hnm, ↓reduceIte]
    exact quantumQKrawtchoukPoly_orthogonal_of_ne N hq0 hq1 hp hnm

end Papers.arxiv_2212_10710
