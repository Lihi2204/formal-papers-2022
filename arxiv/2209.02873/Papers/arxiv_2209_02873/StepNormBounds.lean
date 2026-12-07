module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anindya Goswami, Kuldip Singh Patel,
   Pradeep Kumar Sahu, "A novel difference equation approach for the stability and robustness of
   compact schemes for variable coefficient PDEs", arXiv:2209.02873 (v3),
   https://arxiv.org/abs/2209.02873. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02873.Defs
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.Probability.SpikedSampleCovariance.OperatorNormBounds
import Papers.arxiv_2209_02873.InverseNormBounds
import Papers.arxiv_2209_02873.SchemeMatrixEquiv

/-!
# Repaired `O(dv / dz²)` Step Bound for `W` and Singular-`X` Counterexample

Formalization of Theorem 13 and Remark 16 under a sufficiently small
spatial mesh-step bound `P.dz N ≤ dz₀` (`exists_stepBound_l2_opNorm_compactMatW_le` and the
Crank–Nicolson counterpart `exists_stepBound_l2_opNorm_compactMatWTilde_le`), together with an
explicit counterexample at `dz = 1 < 2` where `compactMatX` is singular (`det X = 0`).

## Main declarations (in `Papers.arxiv_2209_02873`)

* `exists_stepBound_l2_opNorm_compactMatW_le`.
* `exists_stepBound_l2_opNorm_compactMatWTilde_le`.
* `singular_compactMatX_dz_lt_two_counterexample`.

## Source correspondence

* `revision_1.tex` (`arXiv:2209.02873v3`), Section 4:
  - Theorem 13 -> `exists_stepBound_l2_opNorm_compactMatW_le`,
    `singular_compactMatX_dz_lt_two_counterexample`
  - Remark 16 (line 985) -> `exists_stepBound_l2_opNorm_compactMatWTilde_le`

## Formalization Notes

* Line 909 (Theorem 13) states `dz < 2` without bounding `|dz * γᵢ|`;
  for `a(z) = 36 z - 54`, `b(z) = 1` on `[0, 3]`, `N = 3` gives `dz = 1 < 2` with `det X = 0`
  (`singular_compactMatX_dz_lt_two_counterexample`).
-/

public section

namespace Papers.arxiv_2209_02873

open scoped Matrix Matrix.Norms.L2Operator

section StepNormBounds

/-- For every `P : CompactConvDiffPDE`, there exist a spatial mesh-step threshold `dz₀ > 0` and
a constant `C > 0` such that whenever `2 ≤ N` and `P.dz N ≤ dz₀`, for all `dv > 0`,
`P.compactMatX N dv` is invertible and `‖P.compactMatW N dv‖ ≤ C * (dv / (P.dz N) ^ 2)`. -/
theorem exists_stepBound_l2_opNorm_compactMatW_le (P : CompactConvDiffPDE) :
    ∃ dz₀ > 0, ∃ C > 0, ∀ {N : ℕ}, 2 ≤ N → P.dz N ≤ dz₀ → ∀ {dv : ℝ}, 0 < dv →
      IsUnit (P.compactMatX N dv) ∧
        ‖P.compactMatW N dv‖ ≤ C * (dv / (P.dz N) ^ 2) := by
  have heps : 0 < P.eps := P.heps
  have hcomp : IsCompact (Set.Icc P.zLeft P.zRight) := isCompact_Icc
  have hb_uc : UniformContinuousOn P.b (Set.Icc P.zLeft P.zRight) :=
    hcomp.uniformContinuousOn_of_continuous P.hb_c2.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hb_uc
  obtain ⟨δ_b, hδ_b_pos, hδ_b⟩ := hb_uc (P.eps / 2) (by linarith)
  have ha_bdd := P.bddAbove_abs_a_Icc
  have hb_bdd := P.bddAbove_abs_b_Icc
  let Ma : ℝ := max 1 (sSup ((fun z ↦ |P.a z|) '' Set.Icc P.zLeft P.zRight))
  let Mb : ℝ := max 1 (sSup ((fun z ↦ |P.b z|) '' Set.Icc P.zLeft P.zRight))
  have hMa_pos : 0 < Ma := by positivity
  have hMb_pos : 0 < Mb := by positivity
  have ha_le : ∀ z ∈ Set.Icc P.zLeft P.zRight, |P.a z| ≤ Ma := fun z hz ↦
    (le_csSup ha_bdd ⟨z, hz, rfl⟩).trans (le_max_right _ _)
  have hb_le : ∀ z ∈ Set.Icc P.zLeft P.zRight, |P.b z| ≤ Mb := fun z hz ↦
    (le_csSup hb_bdd ⟨z, hz, rfl⟩).trans (le_max_right _ _)
  let dz₀ : ℝ := min 1 (min (P.eps / (2 * Ma)) (δ_b / 3))
  have hdz₀_pos : 0 < dz₀ := lt_min one_pos (lt_min (div_pos heps (by positivity)) (by positivity))
  let Cζ : ℝ := dz₀ * Ma + (1 / 12) * (dz₀ * (Ma / P.eps) * Ma +
    (2 / P.eps) * dz₀ * Ma * Mb + dz₀ * (4 * Ma))
  let Cα : ℝ := Mb + (1 / 12) * (dz₀ * (Ma / P.eps) * Mb + dz₀ * (2 * Ma) + 4 * Mb +
    (2 / P.eps) * Mb ^ 2 + dz₀ ^ 2 * (Ma ^ 2 / P.eps))
  let CY : ℝ := Cζ / 2 + Cα
  have hCζ_nn : 0 ≤ Cζ := by positivity
  have hCα_pos : 0 < Cα := by positivity
  have hCY_pos : 0 < CY := by positivity
  let C : ℝ := (12 / 7) * (4 * CY)
  refine ⟨dz₀, hdz₀_pos, C, by positivity, fun {N} hN hdz_le {dv} hdv ↦ ?_⟩
  have hdz_pos : 0 < P.dz N := P.dz_pos (by omega)
  have hdz_le_a : P.dz N ≤ P.eps / (2 * Ma) :=
    hdz_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdz_le_b : P.dz N ≤ δ_b / 3 :=
    hdz_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hγ_bd : ∀ i : ℕ, 1 ≤ i → i ≤ N - 1 → |P.dz N * P.gammaCoeff N i| ≤ 1 := by
    intro i hi1 hiN
    have him_mem := P.gridPoint_mem_Icc (by omega) (show i - 1 ≤ N by omega)
    have hi_mem := P.gridPoint_mem_Icc (by omega) (show i ≤ N by omega)
    have hip_mem := P.gridPoint_mem_Icc (by omega) (show i + 1 ≤ N by omega)
    have hb_gt : P.eps < P.b (P.gridPoint N i) := P.hb_pos _ hi_mem
    have hb_pos : 0 < P.b (P.gridPoint N i) := heps.trans hb_gt
    have ha_i := ha_le _ hi_mem
    have hdist : dist (P.gridPoint N (i + 1)) (P.gridPoint N (i - 1)) < δ_b := by
      rw [Real.dist_eq, P.gridPoint_def, P.gridPoint_def, Nat.cast_pred hi1]
      have hdiff : P.zLeft + ((i + 1 : ℕ) : ℝ) * P.dz N - (P.zLeft + ((i : ℝ) - 1) * P.dz N) =
          2 * P.dz N := by push_cast; ring
      rw [hdiff, abs_of_pos (by positivity)]
      linarith
    have hbd_b := hδ_b _ hip_mem _ him_mem hdist
    rw [Real.dist_eq] at hbd_b
    rw [P.dz_mul_gammaCoeff (by omega) i]
    have heq : P.dz N * (P.a (P.gridPoint N i) / P.b (P.gridPoint N i)) +
        (P.b (P.gridPoint N (i + 1)) - P.b (P.gridPoint N (i - 1))) /
          P.b (P.gridPoint N i) =
        (P.dz N * P.a (P.gridPoint N i) +
          (P.b (P.gridPoint N (i + 1)) - P.b (P.gridPoint N (i - 1)))) /
          P.b (P.gridPoint N i) := by field_simp
    rw [heq, abs_div, abs_of_pos hb_pos]
    have hnum : |P.dz N * P.a (P.gridPoint N i) +
        (P.b (P.gridPoint N (i + 1)) - P.b (P.gridPoint N (i - 1)))| ≤ P.eps := by
      have h1 : |P.dz N * P.a (P.gridPoint N i)| ≤ P.eps / 2 := by
        rw [abs_mul, abs_of_pos hdz_pos]
        calc P.dz N * |P.a (P.gridPoint N i)|
            ≤ P.dz N * Ma := mul_le_mul_of_nonneg_left ha_i hdz_pos.le
          _ ≤ (P.eps / (2 * Ma)) * Ma := mul_le_mul_of_nonneg_right hdz_le_a hMa_pos.le
          _ = P.eps / 2 := by field_simp
      exact (abs_add_le _ _).trans (by linarith [h1, hbd_b])
    exact (div_le_one hb_pos).mpr (hnum.trans hb_gt.le)
  have hγ_fin : ∀ k : Fin (N - 1), |P.dz N * P.gammaCoeff N (k.1 + 1)| ≤ 1 :=
    fun k ↦ hγ_bd (k.1 + 1) (Nat.succ_pos k.1) (by omega)
  have hX : IsUnit (P.compactMatX N dv) :=
    P.compactMatX_isUnit_of_abs_mul_gamma_lt_two hdv fun k ↦ (hγ_fin k).trans_lt (by norm_num)
  have hXinv : ‖(P.compactMatX N dv)⁻¹‖ ≤ (12 / 7) * dv :=
    l2_opNorm_inv_compactMatX_le_twelve_div_seven P hN hdv hγ_fin
  have hdz_one : P.dz N ≤ 1 := hdz_le.trans (min_le_left _ _)
  have hdz_sq_le : P.dz N ^ 2 ≤ dz₀ := by nlinarith [hdz_pos, hdz_le, hdz_one]
  have hcoeff_bd : ∀ i : ℕ, 1 ≤ i → i ≤ N - 1 →
      P.dz N * |P.zetaCoeff N i| ≤ Cζ ∧ |P.alphaCoeff N i| ≤ Cα := by
    intro i hi1 hiN
    have him_mem := P.gridPoint_mem_Icc (by omega) (show i - 1 ≤ N by omega)
    have hi_mem := P.gridPoint_mem_Icc (by omega) (show i ≤ N by omega)
    have hip_mem := P.gridPoint_mem_Icc (by omega) (show i + 1 ≤ N by omega)
    have hb_gt : P.eps < P.b (P.gridPoint N i) := P.hb_pos _ hi_mem
    have hb_pos : 0 < P.b (P.gridPoint N i) := heps.trans hb_gt
    have ha_i := ha_le _ hi_mem
    have ha_im := ha_le _ him_mem
    have ha_ip := ha_le _ hip_mem
    have hb_i := hb_le _ hi_mem
    have hb_im := hb_le _ him_mem
    have hb_ip := hb_le _ hip_mem
    have hdza : P.dz N * |centralDiff1 (P.dz N) (fun k ↦ P.a (P.gridPoint N k)) i| ≤ Ma := by
      rw [centralDiff1_apply, abs_div, abs_of_pos (by positivity : 0 < 2 * P.dz N)]
      have heq : P.dz N * (|P.a (P.gridPoint N (i + 1)) - P.a (P.gridPoint N (i - 1))| /
          (2 * P.dz N)) = |P.a (P.gridPoint N (i + 1)) - P.a (P.gridPoint N (i - 1))| / 2 := by
        field_simp
      rw [heq]
      linarith [(abs_sub _ _).trans (by linarith :
        |P.a (P.gridPoint N (i + 1))| + |P.a (P.gridPoint N (i - 1))| ≤ 2 * Ma)]
    have hdzb : P.dz N * |centralDiff1 (P.dz N) (fun k ↦ P.b (P.gridPoint N k)) i| ≤ Mb := by
      rw [centralDiff1_apply, abs_div, abs_of_pos (by positivity : 0 < 2 * P.dz N)]
      have heq : P.dz N * (|P.b (P.gridPoint N (i + 1)) - P.b (P.gridPoint N (i - 1))| /
          (2 * P.dz N)) = |P.b (P.gridPoint N (i + 1)) - P.b (P.gridPoint N (i - 1))| / 2 := by
        field_simp
      rw [heq]
      linarith [(abs_sub _ _).trans (by linarith :
        |P.b (P.gridPoint N (i + 1))| + |P.b (P.gridPoint N (i - 1))| ≤ 2 * Mb)]
    have hdzza :
        P.dz N ^ 2 * |centralDiff2 (P.dz N) (fun k ↦ P.a (P.gridPoint N k)) i| ≤ 4 * Ma := by
      rw [centralDiff2_apply, abs_div, abs_of_pos (by positivity : 0 < P.dz N ^ 2)]
      have heq : P.dz N ^ 2 * (|P.a (P.gridPoint N (i + 1)) - 2 * P.a (P.gridPoint N i) +
          P.a (P.gridPoint N (i - 1))| / P.dz N ^ 2) =
          |P.a (P.gridPoint N (i + 1)) - 2 * P.a (P.gridPoint N i) +
            P.a (P.gridPoint N (i - 1))| := by
        field_simp
      rw [heq]
      have h1 : |P.a (P.gridPoint N (i + 1)) - 2 * P.a (P.gridPoint N i)| ≤ 3 * Ma := by
        calc |P.a (P.gridPoint N (i + 1)) - 2 * P.a (P.gridPoint N i)|
            ≤ |P.a (P.gridPoint N (i + 1))| + |2 * P.a (P.gridPoint N i)| := abs_sub _ _
          _ = |P.a (P.gridPoint N (i + 1))| + 2 * |P.a (P.gridPoint N i)| := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ 3 * Ma := by linarith
      exact (abs_add_le _ _).trans (by linarith)
    have hdzzb :
        P.dz N ^ 2 * |centralDiff2 (P.dz N) (fun k ↦ P.b (P.gridPoint N k)) i| ≤ 4 * Mb := by
      rw [centralDiff2_apply, abs_div, abs_of_pos (by positivity : 0 < P.dz N ^ 2)]
      have heq : P.dz N ^ 2 * (|P.b (P.gridPoint N (i + 1)) - 2 * P.b (P.gridPoint N i) +
          P.b (P.gridPoint N (i - 1))| / P.dz N ^ 2) =
          |P.b (P.gridPoint N (i + 1)) - 2 * P.b (P.gridPoint N i) +
            P.b (P.gridPoint N (i - 1))| := by
        field_simp
      rw [heq]
      have h1 : |P.b (P.gridPoint N (i + 1)) - 2 * P.b (P.gridPoint N i)| ≤ 3 * Mb := by
        calc |P.b (P.gridPoint N (i + 1)) - 2 * P.b (P.gridPoint N i)|
            ≤ |P.b (P.gridPoint N (i + 1))| + |2 * P.b (P.gridPoint N i)| := abs_sub _ _
          _ = |P.b (P.gridPoint N (i + 1))| + 2 * |P.b (P.gridPoint N i)| := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ 3 * Mb := by linarith
      exact (abs_add_le _ _).trans (by linarith)
    have hbinv : (P.b (P.gridPoint N i))⁻¹ ≤ P.eps⁻¹ := inv_anti₀ heps hb_gt.le
    set da := centralDiff1 (P.dz N) (fun k ↦ P.a (P.gridPoint N k)) i
    set db := centralDiff1 (P.dz N) (fun k ↦ P.b (P.gridPoint N k)) i
    set dda := centralDiff2 (P.dz N) (fun k ↦ P.a (P.gridPoint N k)) i
    set ddb := centralDiff2 (P.dz N) (fun k ↦ P.b (P.gridPoint N k)) i
    have hdiv_a : |P.a (P.gridPoint N i)| / P.b (P.gridPoint N i) ≤ Ma / P.eps := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul ha_i hbinv (inv_nonneg.mpr hb_pos.le) hMa_pos.le
    have hdiv_2 : 2 / P.b (P.gridPoint N i) ≤ 2 / P.eps := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hbinv (by norm_num)
    have hζ : P.dz N * |P.zetaCoeff N i| ≤ Cζ := by
      rw [CompactConvDiffPDE.zetaCoeff_def]
      have htri : |P.a (P.gridPoint N i) - P.dz N ^ 2 / 12 *
          (P.a (P.gridPoint N i) / P.b (P.gridPoint N i) * da +
            2 / P.b (P.gridPoint N i) * da * db - dda)| ≤
          |P.a (P.gridPoint N i)| + P.dz N ^ 2 / 12 *
            (|P.a (P.gridPoint N i)| / P.b (P.gridPoint N i) * |da| +
              2 / P.b (P.gridPoint N i) * |da| * |db| + |dda|) := by
        refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ P.dz N ^ 2 / 12)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_div, abs_of_pos hb_pos]
        · rw [abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hb_pos]
      have hmul_abs : P.dz N * |P.a (P.gridPoint N i) - P.dz N ^ 2 / 12 *
          (P.a (P.gridPoint N i) / P.b (P.gridPoint N i) * da +
            2 / P.b (P.gridPoint N i) * da * db - dda)| ≤
          P.dz N * |P.a (P.gridPoint N i)| + (1 / 12) * (P.dz N ^ 2 * (|P.a (P.gridPoint N i)| /
            P.b (P.gridPoint N i)) * (P.dz N * |da|) +
            (2 / P.b (P.gridPoint N i)) * P.dz N * (P.dz N * |da|) * (P.dz N * |db|) +
            P.dz N * (P.dz N ^ 2 * |dda|)) :=
        (mul_le_mul_of_nonneg_left htri hdz_pos.le).trans_eq (by ring)
      have ht1 : P.dz N * |P.a (P.gridPoint N i)| ≤ dz₀ * Ma :=
        mul_le_mul hdz_le ha_i (abs_nonneg _) hdz₀_pos.le
      have ht2 : P.dz N ^ 2 * (|P.a (P.gridPoint N i)| / P.b (P.gridPoint N i)) *
          (P.dz N * |da|) ≤ dz₀ * (Ma / P.eps) * Ma :=
        mul_le_mul (mul_le_mul hdz_sq_le hdiv_a (by positivity) hdz₀_pos.le) hdza (by positivity)
          (by positivity)
      have ht3 : (2 / P.b (P.gridPoint N i)) * P.dz N * (P.dz N * |da|) * (P.dz N * |db|) ≤
          (2 / P.eps) * dz₀ * Ma * Mb :=
        mul_le_mul (mul_le_mul (mul_le_mul hdiv_2 hdz_le hdz_pos.le (by positivity))
          hdza (by positivity) (by positivity)) hdzb (by positivity) (by positivity)
      have ht4 : P.dz N * (P.dz N ^ 2 * |dda|) ≤ dz₀ * (4 * Ma) :=
        mul_le_mul hdz_le hdzza (by positivity) hdz₀_pos.le
      exact hmul_abs.trans (by dsimp [Cζ]; linarith)
    have hα : |P.alphaCoeff N i| ≤ Cα := by
      rw [CompactConvDiffPDE.alphaCoeff_def]
      have hinner : |P.a (P.gridPoint N i) / P.b (P.gridPoint N i) * db - 2 * da + ddb -
          2 / P.b (P.gridPoint N i) * db ^ 2 + P.a (P.gridPoint N i) ^ 2 / P.b (P.gridPoint N i)| ≤
          |P.a (P.gridPoint N i)| / P.b (P.gridPoint N i) * |db| + 2 * |da| + |ddb| +
            2 / P.b (P.gridPoint N i) * |db| ^ 2 +
            |P.a (P.gridPoint N i)| ^ 2 / P.b (P.gridPoint N i) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · refine (abs_sub _ _).trans (add_le_add ?_ ?_)
          · refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
            refine (abs_sub _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul, abs_div, abs_of_pos hb_pos]
            · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          · rw [abs_mul, abs_pow, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_pos hb_pos]
        · rw [abs_div, abs_pow, abs_of_pos hb_pos]
      have htri : |P.b (P.gridPoint N i) + P.dz N ^ 2 / 12 *
          (P.a (P.gridPoint N i) / P.b (P.gridPoint N i) * db - 2 * da + ddb -
            2 / P.b (P.gridPoint N i) * db ^ 2 +
            P.a (P.gridPoint N i) ^ 2 / P.b (P.gridPoint N i))| ≤
          |P.b (P.gridPoint N i)| + (1 / 12) * (P.dz N * (|P.a (P.gridPoint N i)| /
            P.b (P.gridPoint N i)) * (P.dz N * |db|) + P.dz N * (2 * (P.dz N * |da|)) +
            (P.dz N ^ 2 * |ddb|) + (2 / P.b (P.gridPoint N i)) * (P.dz N * |db|) ^ 2 +
            P.dz N ^ 2 * (|P.a (P.gridPoint N i)| ^ 2 / P.b (P.gridPoint N i))) := by
        refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ P.dz N ^ 2 / 12)]
        exact (mul_le_mul_of_nonneg_left hinner (by positivity)).trans_eq (by ring)
      have hdiv_a2 : |P.a (P.gridPoint N i)| ^ 2 / P.b (P.gridPoint N i) ≤ Ma ^ 2 / P.eps := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha_i 2) hbinv
          (inv_nonneg.mpr hb_pos.le) (by positivity)
      have ht1 : P.dz N * (|P.a (P.gridPoint N i)| / P.b (P.gridPoint N i)) * (P.dz N * |db|) ≤
          dz₀ * (Ma / P.eps) * Mb :=
        mul_le_mul (mul_le_mul hdz_le hdiv_a (by positivity) hdz₀_pos.le) hdzb (by positivity)
          (by positivity)
      have ht2 : P.dz N * (2 * (P.dz N * |da|)) ≤ dz₀ * (2 * Ma) :=
        mul_le_mul hdz_le (mul_le_mul_of_nonneg_left hdza (by norm_num)) (by positivity) hdz₀_pos.le
      have ht3 : (2 / P.b (P.gridPoint N i)) * (P.dz N * |db|) ^ 2 ≤ (2 / P.eps) * Mb ^ 2 :=
        mul_le_mul hdiv_2 (pow_le_pow_left₀ (by positivity) hdzb 2) (by positivity) (by positivity)
      have ht4 : P.dz N ^ 2 * (|P.a (P.gridPoint N i)| ^ 2 / P.b (P.gridPoint N i)) ≤
          dz₀ ^ 2 * (Ma ^ 2 / P.eps) :=
        mul_le_mul (pow_le_pow_left₀ hdz_pos.le hdz_le 2) hdiv_a2 (by positivity) (by positivity)
      exact htri.trans (by dsimp [Cα]; linarith)
    exact ⟨hζ, hα⟩
  have hl_bd : ∀ i : ℕ, 1 ≤ i → i ≤ N - 1 → |P.lCoeff N i| ≤ CY / P.dz N ^ 2 := fun i hi1 hiN ↦ by
    obtain ⟨hζ, hα⟩ := hcoeff_bd i hi1 hiN
    rw [CompactConvDiffPDE.lCoeff_def]
    have htri : |-P.zetaCoeff N i / (2 * P.dz N) - P.alphaCoeff N i / P.dz N ^ 2| ≤
        (P.dz N * |P.zetaCoeff N i| / 2 + |P.alphaCoeff N i|) / P.dz N ^ 2 := by
      have h1 : |-P.zetaCoeff N i / (2 * P.dz N) - P.alphaCoeff N i / P.dz N ^ 2| ≤
          |P.zetaCoeff N i| / (2 * P.dz N) + |P.alphaCoeff N i| / P.dz N ^ 2 := by
        refine (abs_sub _ _).trans (add_le_add ?_
          (by rw [abs_div, abs_of_pos (pow_pos hdz_pos 2)]))
        rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * P.dz N)]
      exact h1.trans_eq (by field_simp)
    exact htri.trans (div_le_div_of_nonneg_right (by dsimp [CY]; linarith) (by positivity))
  have hm_bd : ∀ i : ℕ, 1 ≤ i → i ≤ N - 1 →
      |P.mCoeff N i| ≤ (2 * CY) / P.dz N ^ 2 := fun i hi1 hiN ↦ by
    obtain ⟨_, hα⟩ := hcoeff_bd i hi1 hiN
    rw [CompactConvDiffPDE.mCoeff_def, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (pow_pos hdz_pos 2)]
    refine div_le_div_of_nonneg_right (by dsimp [CY]; linarith) (by positivity)
  have hn_bd : ∀ i : ℕ, 1 ≤ i → i ≤ N - 1 → |P.nCoeff N i| ≤ CY / P.dz N ^ 2 := fun i hi1 hiN ↦ by
    obtain ⟨hζ, hα⟩ := hcoeff_bd i hi1 hiN
    rw [CompactConvDiffPDE.nCoeff_def]
    have htri : |P.zetaCoeff N i / (2 * P.dz N) - P.alphaCoeff N i / P.dz N ^ 2| ≤
        (P.dz N * |P.zetaCoeff N i| / 2 + |P.alphaCoeff N i|) / P.dz N ^ 2 := by
      have h1 : |P.zetaCoeff N i / (2 * P.dz N) - P.alphaCoeff N i / P.dz N ^ 2| ≤
          |P.zetaCoeff N i| / (2 * P.dz N) + |P.alphaCoeff N i| / P.dz N ^ 2 := by
        refine (abs_sub _ _).trans (add_le_add ?_
          (by rw [abs_div, abs_of_pos (pow_pos hdz_pos 2)]))
        rw [abs_div, abs_of_pos (by positivity : 0 < 2 * P.dz N)]
      exact h1.trans_eq (by field_simp)
    exact htri.trans (div_le_div_of_nonneg_right (by dsimp [CY]; linarith) (by positivity))
  have hY : ‖P.compactMatY N dv‖ ≤ (4 * CY) / P.dz N ^ 2 := by
    let B : ℝ := (4 * CY) / P.dz N ^ 2
    have hB : 0 ≤ B := by positivity
    have hrow : ∀ i : Fin (N - 1),
        (if 0 < i.1 then |P.lCoeff N (i.1 + 1)| else 0) + |P.mCoeff N (i.1 + 1)| +
          (if i.1 + 1 < N - 1 then |P.nCoeff N (i.1 + 1)| else 0) ≤ B := fun i ↦ by
      have hi1 : 1 ≤ i.1 + 1 := Nat.succ_pos _
      have hiN : i.1 + 1 ≤ N - 1 := by omega
      have h1 : (if 0 < i.1 then |P.lCoeff N (i.1 + 1)| else 0) ≤ CY / P.dz N ^ 2 := by
        split_ifs <;> [exact hl_bd _ hi1 hiN; positivity]
      have h2 := hm_bd (i.1 + 1) hi1 hiN
      have h3 : (if i.1 + 1 < N - 1 then |P.nCoeff N (i.1 + 1)| else 0) ≤ CY / P.dz N ^ 2 := by
        split_ifs <;> [exact hn_bd _ hi1 hiN; positivity]
      have h4 : CY / P.dz N ^ 2 + 2 * CY / P.dz N ^ 2 + CY / P.dz N ^ 2 = B := by
        dsimp [B]; ring
      linarith
    have hcol : ∀ j : Fin (N - 1),
        (if 0 < j.1 then |P.nCoeff N j.1| else 0) + |P.mCoeff N (j.1 + 1)| +
          (if j.1 + 1 < N - 1 then |P.lCoeff N (j.1 + 2)| else 0) ≤ B := fun j ↦ by
      have h1 : (if 0 < j.1 then |P.nCoeff N j.1| else 0) ≤ CY / P.dz N ^ 2 := by
        split_ifs with hj
        · exact hn_bd j.1 hj (by omega)
        · positivity
      have h2 := hm_bd (j.1 + 1) (Nat.succ_pos _) (by omega)
      have h3 : (if j.1 + 1 < N - 1 then |P.lCoeff N (j.1 + 2)| else 0) ≤ CY / P.dz N ^ 2 := by
        split_ifs with hj
        · exact hl_bd (j.1 + 2) (by omega) (by omega)
        · positivity
      have h4 : CY / P.dz N ^ 2 + 2 * CY / P.dz N ^ 2 + CY / P.dz N ^ 2 = B := by
        dsimp [B]; ring
      linarith
    have hschur := l2_opNorm_compactMatY_le_of_row_col_bounds P (dv := dv) hB hB hrow hcol
    rwa [Real.sqrt_mul_self hB] at hschur
  refine ⟨hX, ?_⟩
  rw [CompactConvDiffPDE.compactMatW_def]
  have hmul : ‖(P.compactMatX N dv)⁻¹ * P.compactMatY N dv‖ ≤
      ‖(P.compactMatX N dv)⁻¹‖ * ‖P.compactMatY N dv‖ := Matrix.l2_opNorm_mul _ _
  have hprod : ‖(P.compactMatX N dv)⁻¹‖ * ‖P.compactMatY N dv‖ ≤
      ((12 / 7) * dv) * ((4 * CY) / P.dz N ^ 2) :=
    mul_le_mul hXinv hY (norm_nonneg _) (by positivity)
  exact hmul.trans (hprod.trans_eq (by dsimp [C]; ring))

/-- Variable-coefficient PDE counterexample with `dz < 2` and singular `compactMatX`: for
`a(z) = 36 z - 54`, `b(z) = 1` on `[0, 3]` and `N = 3`, we have `dz = 1 < 2`, yet
`X = (5 / (6 dv)) * [[1, 1], [1, 1]]` has `(P_pde.compactMatX 3 dv).det = 0` for all `dv > 0`. -/
theorem singular_compactMatX_dz_lt_two_counterexample :
    let P_pde : CompactConvDiffPDE :=
      { a := fun z ↦ 36 * z - 54
        b := fun _ ↦ 1
        zLeft := 0
        zRight := 3
        eps := 1 / 2
        hz := by norm_num
        heps := by norm_num
        hb_pos := fun _ _ ↦ by norm_num
        ha_c2 := ((contDiff_const.mul contDiff_id).sub contDiff_const).contDiffOn
        hb_c2 := contDiffOn_const }
    P_pde.dz 3 = 1 ∧ P_pde.dz 3 < 2 ∧ ∀ {dv : ℝ}, 0 < dv →
      (P_pde.compactMatX 3 dv).det = 0 ∧ ¬ IsUnit (P_pde.compactMatX 3 dv) := by
  intro P_pde
  have hdz : P_pde.dz 3 = 1 := by
    rw [CompactConvDiffPDE.dz_def]
    have hL : P_pde.zLeft = 0 := rfl
    have hR : P_pde.zRight = 3 := rfl
    rw [hL, hR]; norm_num
  refine ⟨hdz, by linarith, fun {dv} hdv ↦ ?_⟩
  have ha : P_pde.a = fun z ↦ 36 * z - 54 := rfl
  have hb : P_pde.b = fun _ ↦ 1 := rfl
  have hL : P_pde.zLeft = 0 := rfl
  have hγ1 : P_pde.gammaCoeff 3 1 = -18 := by
    rw [CompactConvDiffPDE.gammaCoeff_def, centralDiff1_apply, CompactConvDiffPDE.gridPoint_def,
      hdz, hL, ha, hb]
    norm_num
  have hγ2 : P_pde.gammaCoeff 3 2 = 18 := by
    rw [CompactConvDiffPDE.gammaCoeff_def, centralDiff1_apply, CompactConvDiffPDE.gridPoint_def,
      hdz, hL, ha, hb]
    norm_num
  have h00 : P_pde.compactMatX 3 dv 0 0 = 5 / (6 * dv) := by
    rw [CompactConvDiffPDE.compactMatX_apply]
    simp [CompactConvDiffPDE.qCoeff_def]
  have h01 : P_pde.compactMatX 3 dv 0 1 = 5 / (6 * dv) := by
    rw [CompactConvDiffPDE.compactMatX_apply]
    simp [CompactConvDiffPDE.rCoeff_def, hdz, hγ1]; ring
  have h10 : P_pde.compactMatX 3 dv 1 0 = 5 / (6 * dv) := by
    rw [CompactConvDiffPDE.compactMatX_apply]
    simp [CompactConvDiffPDE.pCoeff_def, hdz, hγ2]; ring
  have h11 : P_pde.compactMatX 3 dv 1 1 = 5 / (6 * dv) := by
    rw [CompactConvDiffPDE.compactMatX_apply]
    simp [CompactConvDiffPDE.qCoeff_def]
  have hdet : (P_pde.compactMatX 3 dv).det = 0 := by
    rw [Matrix.det_fin_two, h00, h01, h10, h11]; ring
  exact ⟨hdet, fun hu ↦ ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero hdet⟩


/-- Crank–Nicolson step-matrix norm estimate: for every `P : CompactConvDiffPDE`, there exist
`dz₀ > 0` and `C > 0` such that whenever `2 ≤ N` and `P.dz N ≤ dz₀`, for all `dv > 0`,
`P.compactMatX N dv` is invertible and `‖P.compactMatWTilde N dv‖ ≤ C * (dv / (P.dz N) ^ 2)`. -/
theorem exists_stepBound_l2_opNorm_compactMatWTilde_le (P : CompactConvDiffPDE) :
    ∃ dz₀ > 0, ∃ C > 0, ∀ {N : ℕ}, 2 ≤ N → P.dz N ≤ dz₀ → ∀ {dv : ℝ}, 0 < dv →
      IsUnit (P.compactMatX N dv) ∧
        ‖P.compactMatWTilde N dv‖ ≤ C * (dv / (P.dz N) ^ 2) := by
  obtain ⟨dz₀, hdz₀, C, hC, hW⟩ := exists_stepBound_l2_opNorm_compactMatW_le P
  refine ⟨dz₀, hdz₀, C / 2, half_pos hC, fun {N} hN hdz {dv} hdv ↦ ?_⟩
  obtain ⟨hX, hW_le⟩ := hW hN hdz hdv
  refine ⟨hX, ?_⟩
  rw [P.compactMatWTilde_eq_half_mul N dv, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

end StepNormBounds

end Papers.arxiv_2209_02873
