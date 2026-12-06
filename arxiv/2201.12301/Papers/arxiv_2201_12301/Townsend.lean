module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Morozov, Nikolai Zamarashkin,
   Eugene Tyrtyshnikov, "On the algorithm of best approximation by low rank matrices in the
   Chebyshev norm", arXiv:2201.12301, https://arxiv.org/abs/2201.12301. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2201_12301.Defs

import PaperLib.Analysis.Matrix.LowRankTangent
import PaperLib.Probability.Concentration.JohnsonLindenstrauss
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Logarithmic Low-Rank Chebyshev Approximation Bound (Udell–Townsend)

Formalizes Section 2, Theorem 1 of `arXiv:2201.12301` (citing
Udell–Townsend 2019): every real `m × n` matrix `X` admits a matrix `Y` of rank at most
`⌈72 * log (2 * n + 1) / ε ^ 2⌉` satisfying `‖X - Y‖ ≤ ε * spectralNorm X` in the Chebyshev
(elementwise max) norm for every `0 < ε < 1`.

## Main declarations

* `Papers.arxiv_2201_12301.townsend_rank_bound_exists`: existential matrix form of
  Theorem 1 using `Matrix.spectralNorm` and `Matrix.Norms.Elementwise`.
* `Papers.arxiv_2201_12301.townsend_theorem`: `lowRankChebError` form of Theorem 1
  for `X : Matrix (Fin m) (Fin n) ℝ` and `0 < ε < 1` (without the paper's `n ≤ m` restriction).

## Source correspondence

* `main.tex` (Theorem 1, lines 225–235):
  `townsend_theorem` and `townsend_rank_bound_exists`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Matrix.Norms.Elementwise RealInnerProductSpace

namespace Papers.arxiv_2201_12301

section TownsendProof

open MeasureTheory ProbabilityTheory

/-- Each row `i` of a real matrix `X : Matrix (Fin m) (Fin n) ℝ` has Euclidean norm at most
`Matrix.spectralNorm X`. -/
private lemma norm_row_toLp_le_spectralNorm {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    ‖WithLp.toLp 2 (fun j : Fin n ↦ X i j)‖ ≤ Matrix.spectralNorm X := by
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j : Fin n ↦ X i j)
  rcases eq_or_ne x 0 with hx0 | hxne
  · rw [show WithLp.toLp 2 (fun j : Fin n ↦ X i j) = x from rfl, hx0, norm_zero]
    exact Matrix.spectralNorm_nonneg X
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hxne
    have hcoord : (X.toEuclideanLin x) i = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      change ∑ j : Fin n, X i j * X i j = ∑ j : Fin n, ‖X i j‖ ^ 2
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, sq]
    have hle_lin : ‖x‖ ^ 2 ≤ ‖X.toEuclideanLin x‖ := by
      have h1 : ‖(X.toEuclideanLin x) i‖ ≤ ‖X.toEuclideanLin x‖ :=
        PiLp.norm_apply_le (X.toEuclideanLin x) i
      rwa [hcoord, Real.norm_of_nonneg (sq_nonneg ‖x‖)] at h1
    have hmul : ‖x‖ * ‖x‖ ≤ Matrix.spectralNorm X * ‖x‖ := by
      rw [← sq]
      exact hle_lin.trans (Matrix.norm_toEuclideanLin_le_spectralNorm X x)
    exact le_of_mul_le_mul_right hmul hx_pos

/-- Sum of squared Euclidean row norms is at most `n * spectralNorm X ^ 2`. -/
private lemma sum_row_norm_sq_le_card_mul_spectralNorm_sq {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) :
    ∑ i : Fin m, ‖WithLp.toLp 2 (fun j : Fin n ↦ X i j)‖ ^ 2 ≤
      (n : ℝ) * Matrix.spectralNorm X ^ 2 := by
  have hrow_sum :
      ∑ i : Fin m, ‖WithLp.toLp 2 (fun j : Fin n ↦ X i j)‖ ^ 2 = Matrix.matrixFrobNorm X ^ 2 := by
    rw [Matrix.matrixFrobNorm_sq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
  rw [hrow_sum]
  have hfrob : Matrix.matrixFrobNorm X ≤ Real.sqrt X.rank * Matrix.spectralNorm X := by
    simpa only [Matrix.spectralNorm_eq_l2OpNorm] using
      Matrix.matrixFrobNorm_le_sqrt_rank_mul_l2_opNorm X
  have hsq : Matrix.matrixFrobNorm X ^ 2 ≤ (Real.sqrt X.rank * Matrix.spectralNorm X) ^ 2 :=
    pow_le_pow_left₀ (Matrix.matrixFrobNorm_nonneg X) hfrob 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg X.rank)] at hsq
  have hrank : (X.rank : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Matrix.rank_le_width X
  exact hsq.trans (mul_le_mul_of_nonneg_right hrank (sq_nonneg _))

/-- Tail bound for a single inner product error via polarization of two Gaussian JL projections. -/
private lemma measureReal_bad_inner_pair_le {r n : ℕ} (hr : 1 ≤ r) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    (jlGaussianMatrixMeasure r n).real
        {G | ε < |@inner ℝ _ _ (gaussianProjectionLinearMap G x)
          (gaussianProjectionLinearMap G y) - @inner ℝ _ _ x y|} ≤
      4 * Real.exp (-(r : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) := by
  let badAdd : Set (Fin r → Fin n → ℝ) :=
    {G | ‖gaussianProjectionLinearMap G (x + y)‖ ^ 2 < (1 - ε) * ‖x + y‖ ^ 2 ∨
      (1 + ε) * ‖x + y‖ ^ 2 < ‖gaussianProjectionLinearMap G (x + y)‖ ^ 2}
  let badSub : Set (Fin r → Fin n → ℝ) :=
    {G | ‖gaussianProjectionLinearMap G (x - y)‖ ^ 2 < (1 - ε) * ‖x - y‖ ^ 2 ∨
      (1 + ε) * ‖x - y‖ ^ 2 < ‖gaussianProjectionLinearMap G (x - y)‖ ^ 2}
  have hsub :
      {G : Fin r → Fin n → ℝ | ε < |@inner ℝ _ _ (gaussianProjectionLinearMap G x)
        (gaussianProjectionLinearMap G y) - @inner ℝ _ _ x y|} ⊆ badAdd ∪ badSub := by
    intro G hG
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    simp only [badAdd, badSub, Set.mem_ofPred_eq, not_or, not_lt] at hnot
    have h1 :
        |‖gaussianProjectionLinearMap G x + gaussianProjectionLinearMap G y‖ ^ 2 -
          ‖x + y‖ ^ 2| ≤ ε * ‖x + y‖ ^ 2 := by
      rw [← map_add]
      exact abs_sub_le_iff.mpr ⟨by linarith [hnot.1.2], by linarith [hnot.1.1]⟩
    have h2 :
        |‖gaussianProjectionLinearMap G x - gaussianProjectionLinearMap G y‖ ^ 2 -
          ‖x - y‖ ^ 2| ≤ ε * ‖x - y‖ ^ 2 := by
      rw [← map_sub]
      exact abs_sub_le_iff.mpr ⟨by linarith [hnot.2.2], by linarith [hnot.2.1]⟩
    have hpol : 4 * @inner ℝ _ _ x y = ‖x + y‖ ^ 2 - ‖x - y‖ ^ 2 := by
      linarith [norm_add_sq_real x y, norm_sub_sq_real x y]
    have hpol_G : 4 * @inner ℝ _ _ (gaussianProjectionLinearMap G x)
        (gaussianProjectionLinearMap G y) =
        ‖gaussianProjectionLinearMap G x + gaussianProjectionLinearMap G y‖ ^ 2 -
          ‖gaussianProjectionLinearMap G x - gaussianProjectionLinearMap G y‖ ^ 2 := by
      linarith [norm_add_sq_real (gaussianProjectionLinearMap G x)
        (gaussianProjectionLinearMap G y),
        norm_sub_sq_real (gaussianProjectionLinearMap G x) (gaussianProjectionLinearMap G y)]
    have hpara : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
      linarith [norm_add_sq_real x y, norm_sub_sq_real x y]
    have hx2 : ‖x‖ ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (norm_nonneg x) hx 2; simpa using this
    have hy2 : ‖y‖ ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (norm_nonneg y) hy 2; simpa using this
    have h4 : 4 * |@inner ℝ _ _ (gaussianProjectionLinearMap G x)
        (gaussianProjectionLinearMap G y) - @inner ℝ _ _ x y| ≤ 4 * ε := by
      calc 4 * |@inner ℝ _ _ (gaussianProjectionLinearMap G x)
              (gaussianProjectionLinearMap G y) - @inner ℝ _ _ x y|
          = |4 * @inner ℝ _ _ (gaussianProjectionLinearMap G x)
              (gaussianProjectionLinearMap G y) - 4 * @inner ℝ _ _ x y| := by
            rw [← abs_of_pos (by norm_num : (0 : ℝ) < 4), ← abs_mul]
            congr 1; ring
        _ = |(‖gaussianProjectionLinearMap G x + gaussianProjectionLinearMap G y‖ ^ 2 -
              ‖x + y‖ ^ 2) -
              (‖gaussianProjectionLinearMap G x - gaussianProjectionLinearMap G y‖ ^ 2 -
                ‖x - y‖ ^ 2)| := by
            rw [hpol_G, hpol]; congr 1; ring
        _ ≤ |‖gaussianProjectionLinearMap G x + gaussianProjectionLinearMap G y‖ ^ 2 -
              ‖x + y‖ ^ 2| +
              |‖gaussianProjectionLinearMap G x - gaussianProjectionLinearMap G y‖ ^ 2 -
                ‖x - y‖ ^ 2| := abs_sub _ _
        _ ≤ ε * ‖x + y‖ ^ 2 + ε * ‖x - y‖ ^ 2 := add_le_add h1 h2
        _ = ε * (2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2) := by rw [← mul_add, hpara]
        _ ≤ ε * (2 * 1 + 2 * 1) := by gcongr
        _ = 4 * ε := by ring
    exact absurd (Set.mem_ofPred_eq.mp hG) (not_lt.mpr (by linarith))
  calc (jlGaussianMatrixMeasure r n).real _
      ≤ (jlGaussianMatrixMeasure r n).real (badAdd ∪ badSub) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ (jlGaussianMatrixMeasure r n).real badAdd +
          (jlGaussianMatrixMeasure r n).real badSub := measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-(r : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) +
          2 * Real.exp (-(r : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) :=
        add_le_add
          (measureReal_norm_sq_gaussianProjectionLinearMap_two_sided_le hr hε0 hε1 (x + y))
          (measureReal_norm_sq_gaussianProjectionLinearMap_two_sided_le hr hε0 hε1 (x - y))
    _ = 4 * Real.exp (-(r : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) := by ring

/-- Existential matrix form of Udell–Townsend's logarithmic low-rank Chebyshev approximation bound
(`arXiv:2201.12301`, Theorem 1): for any `X : Matrix (Fin m) (Fin n) ℝ`
and `0 < ε < 1`, there exists `Y : Matrix (Fin m) (Fin n) ℝ` with
`Y.rank ≤ Nat.ceil (72 * Real.log (2 * n + 1) / ε ^ 2)` and `‖X - Y‖ ≤ ε * Matrix.spectralNorm X`.
-/
theorem townsend_rank_bound_exists {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ Y : Matrix (Fin m) (Fin n) ℝ,
      Y.rank ≤ Nat.ceil (72 * Real.log (2 * (n : ℝ) + 1) / ε ^ 2) ∧
        ‖X - Y‖ ≤ ε * Matrix.spectralNorm X := by
  set r : ℕ := Nat.ceil (72 * Real.log (2 * (n : ℝ) + 1) / ε ^ 2)
  have hσ_nonneg : 0 ≤ Matrix.spectralNorm X := Matrix.spectralNorm_nonneg X
  by_cases hrn : n ≤ r
  · refine ⟨X, (Matrix.rank_le_width X).trans hrn, ?_⟩
    rw [sub_self, norm_zero]
    positivity
  have hnr : r < n := Nat.lt_of_not_ge hrn
  have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le r) hnr
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  by_cases hσ0 : Matrix.spectralNorm X = 0
  · refine ⟨0, by simp, ?_⟩
    have hX0 : X = 0 := (Matrix.spectralNorm_eq_zero_iff X).mp hσ0
    simp [hX0]
  have hσ_pos : 0 < Matrix.spectralNorm X := lt_of_le_of_ne hσ_nonneg (Ne.symm hσ0)
  let σ : ℝ := Matrix.spectralNorm X
  let rowVec : Fin m → EuclideanSpace ℝ (Fin n) :=
    fun i ↦ WithLp.toLp 2 (fun j : Fin n ↦ X i j / σ)
  let H : Finset (Fin m) := Finset.univ.filter fun i ↦ ε < ‖rowVec i‖
  by_cases hH_empty : H = ∅
  · refine ⟨0, by simp, ?_⟩
    rw [sub_zero, Matrix.norm_le_iff (mul_nonneg hε0.le hσ_nonneg)]
    intro i j
    have hi_not : i ∉ H := hH_empty ▸ Finset.notMem_empty i
    simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi_not
    have hij_le : |X i j| / σ ≤ ‖rowVec i‖ := by
      have hcoord : ‖(rowVec i) j‖ ≤ ‖rowVec i‖ := PiLp.norm_apply_le (rowVec i) j
      change |X i j / σ| ≤ ‖rowVec i‖ at hcoord
      rwa [abs_div, abs_of_pos hσ_pos] at hcoord
    rw [Real.norm_eq_abs]
    exact (div_le_iff₀ hσ_pos).mp (hij_le.trans hi_not)
  have hlog_pos : 0 < Real.log (2 * (n : ℝ) + 1) :=
    Real.log_pos (by linarith)
  have hceil_lt : 72 * Real.log (2 * (n : ℝ) + 1) / ε ^ 2 ≤ (r : ℝ) :=
    Nat.le_ceil _
  have hr_ge_one : 1 ≤ r := by
    have hr_pos : 0 < (r : ℝ) := lt_of_lt_of_le (by positivity) hceil_lt
    exact Nat.succ_le_of_lt (Nat.cast_pos.mp hr_pos)
  have hr_lt_n_real : (r : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hnr
  have hH_card_bound : (H.card : ℝ) * ε ^ 2 ≤ (n : ℝ) := by
    have hsum_sq_eq :
        ∑ i : Fin m, ‖rowVec i‖ ^ 2 =
          σ⁻¹ ^ 2 * ∑ i : Fin m, ‖WithLp.toLp 2 (fun j : Fin n ↦ X i j)‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hvec : rowVec i = σ⁻¹ • WithLp.toLp 2 (fun j : Fin n ↦ X i j) := by
        ext j; simp [rowVec, div_eq_inv_mul]
      rw [hvec, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ_pos.le), mul_pow]
    have hsum_le : ∑ i ∈ H, ‖rowVec i‖ ^ 2 ≤ (n : ℝ) := by
      refine (Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg (‖rowVec i‖)).trans ?_
      rw [hsum_sq_eq]
      have hmul := mul_le_mul_of_nonneg_left
        (sum_row_norm_sq_le_card_mul_spectralNorm_sq X) (sq_nonneg σ⁻¹)
      refine hmul.trans_eq ?_
      change σ⁻¹ ^ 2 * ((n : ℝ) * σ ^ 2) = (n : ℝ)
      have hσ_ne : σ ≠ 0 := hσ_pos.ne'
      field_simp [hσ_ne]
    have hH_le : (H.card : ℝ) * ε ^ 2 ≤ ∑ i ∈ H, ‖rowVec i‖ ^ 2 := by
      calc (H.card : ℝ) * ε ^ 2
          = ∑ _i ∈ H, ε ^ 2 := by simp [nsmul_eq_mul]
        _ ≤ ∑ i ∈ H, ‖rowVec i‖ ^ 2 :=
            Finset.sum_le_sum fun i hi ↦ pow_le_pow_left₀ hε0.le
              (Finset.mem_filter.mp hi).2.le 2
    exact hH_le.trans hsum_le
  have hH_le_n_div : (H.card : ℝ) ≤ (n : ℝ) / ε ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hε0)).mpr hH_card_bound
  have hinv_eps_sq : (n : ℝ) / ε ^ 2 < (n : ℝ) ^ 2 / (72 * Real.log (2 * (n : ℝ) + 1)) := by
    have h1 : 72 * Real.log (2 * (n : ℝ) + 1) / (n : ℝ) < ε ^ 2 := by
      have hdiv := hceil_lt.trans_lt hr_lt_n_real
      rw [div_lt_iff₀ (sq_pos_of_pos hε0)] at hdiv
      exact (div_lt_iff₀ hn_real_pos).mpr (by linarith)
    rw [div_lt_div_iff₀ (sq_pos_of_pos hε0) (by positivity)]
    have h1' := (div_lt_iff₀ hn_real_pos).mp h1
    nlinarith
  have hlog3 : 1 < 72 * Real.log (2 * (n : ℝ) + 1) := by
    have hge3 : (3 : ℝ) ≤ 2 * (n : ℝ) + 1 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      linarith
    have hlog_ge : Real.log 3 ≤ Real.log (2 * (n : ℝ) + 1) :=
      Real.log_le_log (by norm_num) hge3
    have hlog3_gt : 1 < Real.log 3 := by
      rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    linarith
  have hH_lt_nsq : (H.card : ℝ) < (n : ℝ) ^ 2 := by
    have hdiv_le : (n : ℝ) ^ 2 / (72 * Real.log (2 * (n : ℝ) + 1)) < (n : ℝ) ^ 2 :=
      div_lt_self (sq_pos_of_pos hn_real_pos) hlog3
    exact (hH_le_n_div.trans_lt hinv_eps_sq).trans hdiv_le
  let eCol : Fin n → EuclideanSpace ℝ (Fin n) :=
    fun j ↦ WithLp.toLp 2 (Pi.single j (1 : ℝ))
  have heCol_norm (j : Fin n) : ‖eCol j‖ ≤ 1 := by
    have hsq : ‖eCol j‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [eCol, Pi.single_apply]
    nlinarith [norm_nonneg (eCol j)]
  have hrow_norm (i : Fin m) : ‖rowVec i‖ ≤ 1 := by
    have hvec : rowVec i = σ⁻¹ • WithLp.toLp 2 (fun j : Fin n ↦ X i j) := by
      ext j; simp [rowVec, div_eq_inv_mul]
    rw [hvec, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ_pos.le)]
    calc σ⁻¹ * ‖WithLp.toLp 2 (fun j : Fin n ↦ X i j)‖
        ≤ σ⁻¹ * σ := mul_le_mul_of_nonneg_left (norm_row_toLp_le_spectralNorm X i)
            (inv_nonneg.mpr hσ_pos.le)
      _ = 1 := inv_mul_cancel₀ hσ_pos.ne'
  let badPair : Fin m × Fin n → Set (Fin r → Fin n → ℝ) := fun p ↦
    {G | ε < |@inner ℝ _ _ (gaussianProjectionLinearMap G (rowVec p.1))
      (gaussianProjectionLinearMap G (eCol p.2)) - @inner ℝ _ _ (rowVec p.1) (eCol p.2)|}
  let badUnion : Set (Fin r → Fin n → ℝ) := ⋃ p ∈ H ×ˢ (Finset.univ : Finset (Fin n)), badPair p
  have hexp_bound :
      Real.exp (-(r : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) ≤ (2 * (n : ℝ) + 1) ^ (-6 : ℝ) := by
    rw [Real.rpow_def_of_pos (by linarith)]
    refine Real.exp_le_exp.mpr ?_
    have hpoly : ε ^ 2 / 6 ≤ ε ^ 2 / 2 - ε ^ 3 / 3 := by
      have : 0 ≤ ε ^ 2 * (1 - ε) := by positivity
      linarith
    have hr_mul : (72 * Real.log (2 * (n : ℝ) + 1)) / ε ^ 2 * (ε ^ 2 / 6) ≤
        (r : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) := by
      exact mul_le_mul hceil_lt hpoly (by positivity) (by positivity)
    have hr_simp : 12 * Real.log (2 * (n : ℝ) + 1) ≤ (r : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) := by
      have heq : (72 * Real.log (2 * (n : ℝ) + 1)) / ε ^ 2 * (ε ^ 2 / 6) =
          12 * Real.log (2 * (n : ℝ) + 1) := by
        field_simp [hε0.ne']
        ring
      exact heq ▸ hr_mul
    linarith
  have hprob_lt_one : (jlGaussianMatrixMeasure r n).real badUnion < 1 := by
    have hsum :
        (jlGaussianMatrixMeasure r n).real badUnion ≤
          ∑ p ∈ H ×ˢ (Finset.univ : Finset (Fin n)),
            4 * Real.exp (-(r : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) := by
      refine (measureReal_biUnion_finset_le _ _).trans ?_
      refine Finset.sum_le_sum fun p _ ↦ ?_
      exact measureReal_bad_inner_pair_le hr_ge_one hε0.le hε1 (hrow_norm p.1) (heCol_norm p.2)
    have hcard_prod : ((H ×ˢ (Finset.univ : Finset (Fin n))).card : ℝ) =
        (H.card : ℝ) * (n : ℝ) := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.cast_mul]
    have hsum_eq :
        ∑ p ∈ H ×ˢ (Finset.univ : Finset (Fin n)),
            4 * Real.exp (-(r : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) =
          4 * ((H.card : ℝ) * (n : ℝ)) * Real.exp (-(r : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) := by
      simp only [Finset.sum_const, nsmul_eq_mul, hcard_prod]
      ring
    have hpow_bound : 4 * ((H.card : ℝ) * (n : ℝ)) * (2 * (n : ℝ) + 1) ^ (-6 : ℝ) < 1 := by
      have h4n3 : 4 * ((H.card : ℝ) * (n : ℝ)) < (2 * (n : ℝ) + 1) ^ 6 := by
        have h3 : 4 * ((H.card : ℝ) * (n : ℝ)) < 4 * (n : ℝ) ^ 3 := by
          have : (H.card : ℝ) * (n : ℝ) < (n : ℝ) ^ 2 * (n : ℝ) :=
            mul_lt_mul_of_pos_right hH_lt_nsq hn_real_pos
          linarith [show (n : ℝ) ^ 2 * (n : ℝ) = (n : ℝ) ^ 3 by ring]
        have hpow6 : 4 * (n : ℝ) ^ 3 < (2 * (n : ℝ) + 1) ^ 6 := by
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
          nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) + 1) 4,
            show (2 * (n : ℝ) + 1) ^ 6 =
              ((2 * (n : ℝ) + 1) ^ 2) ^ 3 by ring,
            show ((2 * (n : ℝ) + 1) ^ 2) ≥ 4 * (n : ℝ) ^ 2 + 4 * (n : ℝ) + 1 by nlinarith]
        exact h3.trans hpow6
      have hpos2n : 0 < (2 * (n : ℝ) + 1) ^ (6 : ℝ) := by positivity
      have hinv : (2 * (n : ℝ) + 1) ^ (-6 : ℝ) = ((2 * (n : ℝ) + 1) ^ 6)⁻¹ := by
        rw [Real.rpow_neg (by linarith)]
        norm_num
      rw [hinv, ← div_eq_mul_inv, div_lt_one (by positivity)]
      exact h4n3
    refine hsum.trans_lt (hsum_eq.symm ▸ ?_)
    have hmono :
        4 * ((H.card : ℝ) * (n : ℝ)) * Real.exp (-(r : ℝ) * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) ≤
          4 * ((H.card : ℝ) * (n : ℝ)) * (2 * (n : ℝ) + 1) ^ (-6 : ℝ) :=
      mul_le_mul_of_nonneg_left hexp_bound (by positivity)
    exact hmono.trans_lt hpow_bound
  have hne_univ : badUnion ≠ Set.univ := by
    intro heq
    rw [heq, probReal_univ] at hprob_lt_one
    exact lt_irrefl 1 hprob_lt_one
  obtain ⟨G, hG⟩ : ∃ G : Fin r → Fin n → ℝ, G ∉ badUnion := by
    by_contra h
    push Not at h
    exact hne_univ (Set.eq_univ_of_forall h)
  let φ := gaussianProjectionLinearMap G
  let U : Matrix (Fin m) (Fin r) ℝ :=
    Matrix.of fun i k ↦ if i ∈ H then σ * (φ (rowVec i)) k else 0
  let V : Matrix (Fin n) (Fin r) ℝ :=
    Matrix.of fun j k ↦ (φ (eCol j)) k
  refine ⟨U * Vᵀ, ?_, ?_⟩
  · exact (Matrix.rank_le_iff_exists_eq_mul (U * Vᵀ) r).mpr ⟨U, Vᵀ, rfl⟩
  · rw [Matrix.norm_le_iff (mul_nonneg hε0.le hσ_nonneg)]
    intro i j
    rw [Matrix.sub_apply, Matrix.mul_apply, Real.norm_eq_abs]
    by_cases hi : i ∈ H
    · have hp_not : G ∉ badPair (i, j) := fun hbad ↦
        hG (Set.mem_biUnion (Finset.mem_product.mpr ⟨hi, Finset.mem_univ j⟩) hbad)
      simp only [badPair, Set.mem_ofPred_eq, not_lt] at hp_not
      have hdot :
          (∑ k : Fin r, U i k * Vᵀ k j) =
            σ * @inner ℝ _ _ (φ (rowVec i)) (φ (eCol j)) := by
        simp only [U, V, Matrix.of_apply, Matrix.transpose_apply, hi, ↓reduceIte,
          PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hXij : X i j = σ * @inner ℝ _ _ (rowVec i) (eCol j) := by
        have hinner : @inner ℝ _ _ (rowVec i) (eCol j) = X i j / σ := by
          simp [rowVec, eCol, PiLp.inner_apply]
        rw [hinner]
        exact (mul_div_cancel₀ (X i j) hσ_pos.ne').symm
      rw [hdot, hXij, ← mul_sub, abs_mul, abs_of_pos hσ_pos, abs_sub_comm]
      rw [mul_comm ε σ]
      exact mul_le_mul_of_nonneg_left hp_not hσ_pos.le
    · simp only [U, Matrix.of_apply, hi, ↓reduceIte, zero_mul, Finset.sum_const_zero, sub_zero]
      simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      have hij_le : |X i j| / σ ≤ ‖rowVec i‖ := by
        have hcoord : ‖(rowVec i) j‖ ≤ ‖rowVec i‖ := PiLp.norm_apply_le (rowVec i) j
        change |X i j / σ| ≤ ‖rowVec i‖ at hcoord
        rwa [abs_div, abs_of_pos hσ_pos] at hcoord
      exact (div_le_iff₀ hσ_pos).mp (hij_le.trans hi)

/-- **Theorem 1** (`arXiv:2201.12301`, Section 2):
For `X : Matrix (Fin m) (Fin n) ℝ` and `0 < ε < 1`, letting
`r = ⌈72 * log (2 * n + 1) / ε ^ 2⌉`, we have `lowRankChebError X r ≤ ε * Matrix.spectralNorm X`.
(Generalized without the paper's `n ≤ m` assumption, since the probabilistic row-norm
bound requires only `n`.) -/
theorem townsend_theorem {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    lowRankChebError X (Nat.ceil (72 * Real.log (2 * (n : ℝ) + 1) / ε ^ 2)) ≤
      ε * Matrix.spectralNorm X := by
  obtain ⟨Y, hYrank, hYnorm⟩ := townsend_rank_bound_exists X hε0 hε1
  exact (lowRankChebError_le_norm_sub X hYrank).trans hYnorm

end TownsendProof

end Papers.arxiv_2201_12301
