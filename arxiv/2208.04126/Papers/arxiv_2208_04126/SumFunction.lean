module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lai Jiang, Huo-Jun Ruan, "Box dimension of
   generalized affine fractal interpolation functions", arXiv:2208.04126,
   https://arxiv.org/abs/2208.04126, DOI: https://doi.org/10.4171/jfg/136. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2208_04126.VerticalMatrices

import TauCeti.Algebra.BigOperators.Fin

/-!
# Sum Function Convergence and Column-Sum Spectral Radius Bounds

Establishes convergence of the level-$k$ column-sum bounds $\overline{\gamma}_k \to \gamma^*$ and
$\underline{\gamma}_k \to \gamma_*$, column-sum bounds
$\gamma_* \le \rho_S \le \gamma^*$ relating the vertical spectral radius to the sum function
$\gamma(x) = \sum_{i=0}^{N-1} \lvert S(L_i(x)) \rvert$, and constancy of $\gamma$ in the
bilinear setting.

## Main declarations

- `Papers.arxiv_2208_04126.tendsto_upperLevelSum`,
  `Papers.arxiv_2208_04126.tendsto_lowerLevelSum`,
  `Papers.arxiv_2208_04126.perronRoot_upperScalingMatrix_le_upperLevelSum`,
  `Papers.arxiv_2208_04126.lowerLevelSum_le_perronRoot_lowerScalingMatrix`,
  `Papers.arxiv_2208_04126.sumFunctionInf_le_verticalSpectralRadius`,
  `Papers.arxiv_2208_04126.verticalSpectralRadius_le_sumFunctionSup`,
  `Papers.arxiv_2208_04126.verticalSpectralRadius_eq_of_sumFunction_const`,
  `Papers.arxiv_2208_04126.sumFunction_eq_of_piecewiseAffine`.

## Source correspondence

- `FIF-JR.tex` (Section 3.2, lines 647–735):
  Lemma , column-sum spectral radius bounds (lines 698–704), and Remark
  .

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_04126

open Filter Set
open scoped Matrix Topology

private noncomputable def blockScalingMatrix (N k : ℕ) (a : Fin N → Fin (N ^ k) → ℝ) :
    Matrix (Fin (N ^ k)) (Fin (N ^ k)) ℝ :=
  Matrix.of fun r j : Fin (N ^ k) ↦
    if h : 0 < N ∧ j.val / N = r.val % (N ^ (k - 1)) ∧ r.val / (N ^ (k - 1)) < N then
      a ⟨r.val / (N ^ (k - 1)), h.2.2⟩ j
    else
      0


private lemma tendsto_N_zpow_neg_add {N : ℕ} (hN : 2 ≤ N) (c : ℕ) :
    Tendsto (fun k : ℕ ↦ (N : ℝ) ^ (-((k + c : ℕ) : ℤ))) atTop (𝓝 0) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNgt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hrew : (fun k : ℕ ↦ (N : ℝ) ^ (-((k + c : ℕ) : ℤ))) =
      fun k : ℕ ↦ ((N : ℝ)⁻¹) ^ (k + c) := by
    ext k; rw [zpow_neg, zpow_natCast, inv_pow]
  rw [hrew]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hNpos.le)
    (inv_lt_one_of_one_lt₀ hNgt1)).comp (tendsto_add_atTop_nat c)

section SumFunctionAndBilinear

theorem fifSubMap_uniformGrid {N : ℕ} (hN : 1 ≤ N) (i : Fin N) (x : ℝ) :
    Dynamics.fifSubMap (uniformGrid N) i x = (i : ℝ) / (N : ℝ) + x / (N : ℝ) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Dynamics.fifSubMap_apply, Dynamics.fifShiftCoeff_apply, Dynamics.fifScaleCoeff_apply,
    uniformGrid_apply, uniformGrid_apply, uniformGrid_apply, uniformGrid_apply]
  simp only [Fin.val_last, Fin.val_zero, Fin.val_castSucc, Fin.val_succ, Nat.cast_zero, zero_div,
    sub_zero, Nat.cast_add, Nat.cast_one, div_self hN_ne]
  field_simp [hN_ne]
  ring

theorem fifSubMap_uniformGrid_mem_Icc {N : ℕ} (hN : 1 ≤ N) (i : Fin N) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    Dynamics.fifSubMap (uniformGrid N) i x ∈
      Icc ((i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [fifSubMap_uniformGrid hN, mem_Icc]
  refine ⟨?_, ?_⟩
  · linarith [div_nonneg hx.1 hN_pos.le]
  · have : x / (N : ℝ) ≤ 1 / (N : ℝ) := div_le_div_of_nonneg_right hx.2 hN_pos.le
    linarith [show ((i : ℝ) + 1) / (N : ℝ) = (i : ℝ) / (N : ℝ) + 1 / (N : ℝ) by ring]

theorem fifSubMap_uniformGrid_mem_dyadic {N : ℕ} (hN : 1 ≤ N) (k : ℕ) (i : Fin N)
    (j : Fin (N ^ k)) {x : ℝ} (hx : x ∈ unitSubinterval N k j) :
    Dynamics.fifSubMap (uniformGrid N) i x ∈ dyadicSubinterval N k i j := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [unitSubinterval_def, subinterval_def, mem_Icc] at hx
  rw [dyadicSubinterval_def, subinterval_def, mem_Icc, fifSubMap_uniformGrid hN]
  have hdiff : ((i : ℝ) + 1) / (N : ℝ) - (i : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
    field_simp [hN_ne]; ring
  rw [hdiff]
  simp only [sub_zero, zero_add, mul_one] at hx ⊢
  constructor
  · have h1 := div_le_div_of_nonneg_right hx.1 (Nat.cast_nonneg N)
    linarith [show (j : ℝ) / (N : ℝ) ^ k / (N : ℝ) = (j : ℝ) / (N : ℝ) ^ k * (1 / (N : ℝ)) by
      ring]
  · have h2 := div_le_div_of_nonneg_right hx.2 (Nat.cast_nonneg N)
    linarith [show ((j : ℝ) + 1) / (N : ℝ) ^ k / (N : ℝ) =
      ((j : ℝ) + 1) / (N : ℝ) ^ k * (1 / (N : ℝ)) by ring]

theorem exists_mem_unitSubinterval {N : ℕ} (hN : 1 ≤ N) (k : ℕ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : ∃ j : Fin (N ^ k), x ∈ unitSubinterval N k j := by
  have hNk_pos : 0 < N ^ k := pow_pos hN k
  have hNk_r : (0 : ℝ) < (N : ℝ) ^ k := by exact_mod_cast hNk_pos
  rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
  · refine ⟨⟨N ^ k - 1, Nat.sub_lt hNk_pos Nat.zero_lt_one⟩, ?_⟩
    rw [unitSubinterval_def, subinterval_def, mem_Icc]
    have hsub : ((N ^ k - 1 : ℕ) : ℝ) = (N : ℝ) ^ k - 1 := by
      rw [Nat.cast_sub hNk_pos, Nat.cast_one]
      push_cast; rfl
    simp only [zero_add, sub_zero, mul_one, hsub]
    constructor
    · rw [div_le_one hNk_r]; linarith
    · rw [sub_add_cancel, div_self hNk_r.ne']
  · have hprod_nn : 0 ≤ x * (N : ℝ) ^ k := mul_nonneg hx.1 hNk_r.le
    have hprod_lt : x * (N : ℝ) ^ k < (N : ℝ) ^ k := by
      calc x * (N : ℝ) ^ k < 1 * (N : ℝ) ^ k := mul_lt_mul_of_pos_right hx_lt hNk_r
        _ = (N : ℝ) ^ k := one_mul _
    have hfl_lt : Nat.floor (x * (N : ℝ) ^ k) < N ^ k := by
      rw [Nat.floor_lt hprod_nn]
      exact_mod_cast hprod_lt
    refine ⟨⟨Nat.floor (x * (N : ℝ) ^ k), hfl_lt⟩, ?_⟩
    rw [unitSubinterval_def, subinterval_def, mem_Icc]
    simp only [zero_add, sub_zero, mul_one]
    constructor
    · rw [div_le_iff₀ hNk_r]
      exact Nat.floor_le hprod_nn
    · rw [le_div_iff₀ hNk_r]
      exact (Nat.lt_floor_add_one _).le

theorem continuousOn_sumFunction {S : ℝ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hS : ContinuousOn S (Icc 0 1)) : ContinuousOn (sumFunction S N) (Icc (0 : ℝ) 1) := by
  rw [sumFunction_def]
  have hterm : ∀ i : Fin N,
      ContinuousOn (fun x ↦ |S (Dynamics.fifSubMap (uniformGrid N) i x)|) (Icc (0 : ℝ) 1) :=
    fun i ↦
      (hS.comp (Dynamics.continuous_fifSubMap (uniformGrid N) i).continuousOn
        (fun x hx ↦ Icc_subset_Icc (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg N))
          (by rw [div_le_one (Nat.cast_pos.mpr hN)]; exact_mod_cast i.isLt)
          (fifSubMap_uniformGrid_mem_Icc hN i hx))).abs
  induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s _ ih =>
      simp only [Finset.sum_insert ‹a ∉ s›]
      exact (hterm a).add ih

private lemma sumFunction_nonneg (S : ℝ → ℝ) (N : ℕ) (x : ℝ) : 0 ≤ sumFunction S N x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Lemma  (upper column sum convergence):
$\lim_{k \to \infty} \overline{\gamma}_k = \gamma^*$. -/
theorem tendsto_upperLevelSum {S : ℝ → ℝ} {N : ℕ} (hN : 2 ≤ N) {lam : ℝ}
    (hS : IsLipschitzOnIcc S 0 1 lam) :
    Tendsto (fun k : ℕ ↦ upperLevelSum S N (k + 1)) atTop (𝓝 (sumFunctionSup S N)) := by
  have hN1 : 1 ≤ N := by omega
  have hcont := hS.continuousOn
  have hcomp_sum : IsCompact (sumFunction S N '' Icc (0 : ℝ) 1) :=
    isCompact_Icc.image_of_continuousOn (continuousOn_sumFunction hN1 hcont)
  have hne_sum : (sumFunction S N '' Icc (0 : ℝ) 1).Nonempty :=
    ⟨sumFunction S N 0, 0, left_mem_Icc.mpr zero_le_one, rfl⟩
  have h_sup_le : ∀ k : ℕ, sumFunctionSup S N ≤ upperLevelSum S N (k + 1) := fun k ↦ by
    rw [sumFunctionSup_def]
    refine csSup_le hne_sum ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨j, hxj⟩ := exists_mem_unitSubinterval hN1 (k + 1) hx
    have hsum : sumFunction S N x ≤ ∑ i : Fin N, upperScaleBound S N (k + 1) i j := by
      rw [sumFunction_apply]
      exact Finset.sum_le_sum fun i _ ↦
        abs_le_upperScaleBound hN1 hcont (k + 1) i j
          (fifSubMap_uniformGrid_mem_dyadic hN1 (k + 1) i j hxj)
    rw [upperLevelSum_def]
    exact hsum.trans (le_csSup (Set.Finite.bddAbove (Set.finite_range _)) ⟨j, rfl⟩)
  have h_le_add : ∀ k : ℕ,
      upperLevelSum S N (k + 1) ≤ sumFunctionSup S N + lam * (N : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) :=
    fun k ↦ by
      rw [upperLevelSum_def]
      have hne_rng : (Set.range fun j : Fin (N ^ (k + 1)) ↦
          ∑ i : Fin N, upperScaleBound S N (k + 1) i j).Nonempty :=
        ⟨_, ⟨⟨0, pow_pos hN1 (k + 1)⟩, rfl⟩⟩
      refine csSup_le hne_rng ?_
      rintro _ ⟨j, rfl⟩
      obtain ⟨x', hx'⟩ := unitSubinterval_nonempty hN1 (k + 1) j
      have hx'_Icc : x' ∈ Icc (0 : ℝ) 1 := unitSubinterval_subset_Icc hN1 (k + 1) j hx'
      have hterm : ∀ i : Fin N,
          upperScaleBound S N (k + 1) i j -
              |S (Dynamics.fifSubMap (uniformGrid N) i x')| ≤
            lam * (N : ℝ) ^ (-(((k + 1) + 1 : ℕ) : ℤ)) := fun i ↦ by
        have hcomp_d := isCompact_abs_image_dyadic hN1 hcont (k + 1) i j
        have hne_d := abs_image_dyadic_nonempty hN1 (k + 1) i j (S := S)
        obtain ⟨y, hy, hy_eq⟩ := hcomp_d.sSup_mem hne_d
        have hfx := fifSubMap_uniformGrid_mem_dyadic hN1 (k + 1) i j hx'
        have hsub_d := dyadicSubinterval_subset_Icc hN1 (k + 1) i j
        have hbdd : Bornology.IsBounded (dyadicSubinterval N (k + 1) i j) := by
          rw [dyadicSubinterval_def]
          exact (isCompact_subinterval N _ _ (k + 1) j).isBounded
        calc upperScaleBound S N (k + 1) i j - |S (Dynamics.fifSubMap (uniformGrid N) i x')|
            = |S y| - |S (Dynamics.fifSubMap (uniformGrid N) i x')| := by
              rw [upperScaleBound_def, ← hy_eq]
          _ ≤ |S y - S (Dynamics.fifSubMap (uniformGrid N) i x')| := abs_sub_abs_le_abs_sub _ _
          _ ≤ lam * |y - Dynamics.fifSubMap (uniformGrid N) i x'| :=
              hS.2 y (hsub_d hy) _ (hsub_d hfx)
          _ ≤ lam * Metric.diam (dyadicSubinterval N (k + 1) i j) := by
              refine mul_le_mul_of_nonneg_left ?_ hS.1.le
              rw [← Real.dist_eq]
              exact Metric.dist_le_diam_of_mem hbdd hy hfx
          _ = lam * (N : ℝ) ^ (-(((k + 1) + 1 : ℕ) : ℤ)) := by
              rw [diam_dyadicSubinterval hN1 (k + 1) i j]
              congr 2
      have hsum_le : ∑ i : Fin N, upperScaleBound S N (k + 1) i j ≤
          sumFunction S N x' + (N : ℝ) * (lam * (N : ℝ) ^ (-(((k + 1) + 1 : ℕ) : ℤ))) := by
        have hsum_diff :
            ∑ i : Fin N, (upperScaleBound S N (k + 1) i j -
                |S (Dynamics.fifSubMap (uniformGrid N) i x')|) ≤
              (N : ℝ) * (lam * (N : ℝ) ^ (-(((k + 1) + 1 : ℕ) : ℤ))) := by
          calc ∑ i : Fin N, (upperScaleBound S N (k + 1) i j -
                  |S (Dynamics.fifSubMap (uniformGrid N) i x')|)
              ≤ ∑ _i : Fin N, lam * (N : ℝ) ^ (-(((k + 1) + 1 : ℕ) : ℤ)) :=
                Finset.sum_le_sum fun i _ ↦ hterm i
            _ = (N : ℝ) * (lam * (N : ℝ) ^ (-(((k + 1) + 1 : ℕ) : ℤ))) := by
                simp [Finset.sum_const, nsmul_eq_mul]
        rw [Finset.sum_sub_distrib, ← sumFunction_apply] at hsum_diff
        linarith
      have hN_pow : (N : ℝ) * (lam * (N : ℝ) ^ (-(((k + 1) + 1 : ℕ) : ℤ))) =
          lam * (N : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
        have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hz : -(((k + 1) + 1 : ℕ) : ℤ) = (-1 : ℤ) + (-((k + 1 : ℕ) : ℤ)) := by
          push_cast; ring
        rw [hz, zpow_add₀ hN_ne, zpow_neg_one]
        field_simp [hN_ne]
      have hx'_le : sumFunction S N x' ≤ sumFunctionSup S N := by
        rw [sumFunctionSup_def]
        exact le_csSup hcomp_sum.bddAbove ⟨x', hx'_Icc, rfl⟩
      linarith
  have hlim_rhs : Tendsto (fun k : ℕ ↦ sumFunctionSup S N + lam * (N : ℝ) ^ (-((k + 1 : ℕ) : ℤ)))
      atTop (𝓝 (sumFunctionSup S N)) := by
    have h0 := (tendsto_N_zpow_neg_add hN 1).const_mul lam
    rw [mul_zero] at h0
    simpa using tendsto_const_nhds.add h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs h_sup_le h_le_add

/-- Lemma  (lower column sum convergence):
$\lim_{k \to \infty} \underline{\gamma}_k = \gamma_*$. -/
theorem tendsto_lowerLevelSum {S : ℝ → ℝ} {N : ℕ} (hN : 2 ≤ N) {lam : ℝ}
    (hS : IsLipschitzOnIcc S 0 1 lam) :
    Tendsto (fun k : ℕ ↦ lowerLevelSum S N (k + 1)) atTop (𝓝 (sumFunctionInf S N)) := by
  have hN1 : 1 ≤ N := by omega
  have hcont := hS.continuousOn
  have hcomp_sum : IsCompact (sumFunction S N '' Icc (0 : ℝ) 1) :=
    isCompact_Icc.image_of_continuousOn (continuousOn_sumFunction hN1 hcont)
  have hne_sum : (sumFunction S N '' Icc (0 : ℝ) 1).Nonempty :=
    ⟨sumFunction S N 0, 0, left_mem_Icc.mpr zero_le_one, rfl⟩
  have h_le_inf : ∀ k : ℕ, lowerLevelSum S N (k + 1) ≤ sumFunctionInf S N := fun k ↦ by
    rw [sumFunctionInf_def]
    refine le_csInf hne_sum ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨j, hxj⟩ := exists_mem_unitSubinterval hN1 (k + 1) hx
    have hsum : ∑ i : Fin N, lowerScaleBound S N (k + 1) i j ≤ sumFunction S N x := by
      rw [sumFunction_apply]
      exact Finset.sum_le_sum fun i _ ↦
        lowerScaleBound_le_abs S N (k + 1) i j
          (fifSubMap_uniformGrid_mem_dyadic hN1 (k + 1) i j hxj)
    rw [lowerLevelSum_def]
    refine le_trans (csInf_le (Set.Finite.bddBelow (Set.finite_range _)) ⟨j, rfl⟩) hsum
  have h_sub_le : ∀ k : ℕ,
      sumFunctionInf S N - lam * (N : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) ≤ lowerLevelSum S N (k + 1) :=
    fun k ↦ by
      rw [lowerLevelSum_def]
      have hne_rng : (Set.range fun j : Fin (N ^ (k + 1)) ↦
          ∑ i : Fin N, lowerScaleBound S N (k + 1) i j).Nonempty :=
        ⟨_, ⟨⟨0, pow_pos hN1 (k + 1)⟩, rfl⟩⟩
      refine le_csInf hne_rng ?_
      rintro _ ⟨j, rfl⟩
      obtain ⟨x', hx'⟩ := unitSubinterval_nonempty hN1 (k + 1) j
      have hx'_Icc : x' ∈ Icc (0 : ℝ) 1 := unitSubinterval_subset_Icc hN1 (k + 1) j hx'
      have hterm : ∀ i : Fin N,
          |S (Dynamics.fifSubMap (uniformGrid N) i x')| -
              lowerScaleBound S N (k + 1) i j ≤
            lam * (N : ℝ) ^ (-(((k + 1) + 1 : ℕ) : ℤ)) := fun i ↦ by
        have hcomp_d := isCompact_abs_image_dyadic hN1 hcont (k + 1) i j
        have hne_d := abs_image_dyadic_nonempty hN1 (k + 1) i j (S := S)
        obtain ⟨y, hy, hy_eq⟩ := hcomp_d.sInf_mem hne_d
        have hfx := fifSubMap_uniformGrid_mem_dyadic hN1 (k + 1) i j hx'
        have hsub_d := dyadicSubinterval_subset_Icc hN1 (k + 1) i j
        have hbdd : Bornology.IsBounded (dyadicSubinterval N (k + 1) i j) := by
          rw [dyadicSubinterval_def]
          exact (isCompact_subinterval N _ _ (k + 1) j).isBounded
        calc |S (Dynamics.fifSubMap (uniformGrid N) i x')| - lowerScaleBound S N (k + 1) i j
            = |S (Dynamics.fifSubMap (uniformGrid N) i x')| - |S y| := by
              rw [lowerScaleBound_def, ← hy_eq]
          _ ≤ |S (Dynamics.fifSubMap (uniformGrid N) i x') - S y| := abs_sub_abs_le_abs_sub _ _
          _ ≤ lam * |Dynamics.fifSubMap (uniformGrid N) i x' - y| :=
              hS.2 _ (hsub_d hfx) y (hsub_d hy)
          _ ≤ lam * Metric.diam (dyadicSubinterval N (k + 1) i j) := by
              refine mul_le_mul_of_nonneg_left ?_ hS.1.le
              rw [← Real.dist_eq]
              exact Metric.dist_le_diam_of_mem hbdd hfx hy
          _ = lam * (N : ℝ) ^ (-(((k + 1) + 1 : ℕ) : ℤ)) := by
              rw [diam_dyadicSubinterval hN1 (k + 1) i j]
              congr 2
      have hsum_le : sumFunction S N x' - ∑ i : Fin N, lowerScaleBound S N (k + 1) i j ≤
          (N : ℝ) * (lam * (N : ℝ) ^ (-(((k + 1) + 1 : ℕ) : ℤ))) := by
        calc sumFunction S N x' - ∑ i : Fin N, lowerScaleBound S N (k + 1) i j
            = ∑ i : Fin N, (|S (Dynamics.fifSubMap (uniformGrid N) i x')| -
                lowerScaleBound S N (k + 1) i j) := by
              rw [sumFunction_apply, Finset.sum_sub_distrib]
          _ ≤ ∑ _i : Fin N, lam * (N : ℝ) ^ (-(((k + 1) + 1 : ℕ) : ℤ)) :=
              Finset.sum_le_sum fun i _ ↦ hterm i
          _ = (N : ℝ) * (lam * (N : ℝ) ^ (-(((k + 1) + 1 : ℕ) : ℤ))) := by
              simp [Finset.sum_const, nsmul_eq_mul]
      have hN_pow : (N : ℝ) * (lam * (N : ℝ) ^ (-(((k + 1) + 1 : ℕ) : ℤ))) =
          lam * (N : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
        have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hz : -(((k + 1) + 1 : ℕ) : ℤ) = (-1 : ℤ) + (-((k + 1 : ℕ) : ℤ)) := by
          push_cast; ring
        rw [hz, zpow_add₀ hN_ne, zpow_neg_one]
        field_simp [hN_ne]
      have hinf_le : sumFunctionInf S N ≤ sumFunction S N x' := by
        rw [sumFunctionInf_def]
        exact csInf_le hcomp_sum.bddBelow ⟨x', hx'_Icc, rfl⟩
      linarith
  have hlim_lhs : Tendsto (fun k : ℕ ↦ sumFunctionInf S N - lam * (N : ℝ) ^ (-((k + 1 : ℕ) : ℤ)))
      atTop (𝓝 (sumFunctionInf S N)) := by
    have h0 := (tendsto_N_zpow_neg_add hN 1).const_mul lam
    rw [mul_zero] at h0
    simpa using tendsto_const_nhds.sub h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_lhs tendsto_const_nhds h_sub_le h_le_inf

private lemma colSum_blockScalingMatrix {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k)
    (a : Fin N → Fin (N ^ k) → ℝ) (j : Fin (N ^ k)) :
    ∑ r : Fin (N ^ k), blockScalingMatrix N k a r j = ∑ i : Fin N, a i j := by
  have hNk_eq : N ^ k = N ^ (k - 1) * N := by
    have : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    conv_lhs => rw [this, pow_succ]
  have hdiv_lt : j.val / N < N ^ (k - 1) := by
    rw [Nat.div_lt_iff_lt_mul hN]
    exact hNk_eq ▸ j.isLt
  let ℓ₀ : Fin (N ^ (k - 1)) := ⟨j.val / N, hdiv_lt⟩
  let row_of : Fin N → Fin (N ^ k) := fun i ↦
    ⟨i.val * N ^ (k - 1) + ℓ₀.val, by
      calc i.val * N ^ (k - 1) + ℓ₀.val < i.val * N ^ (k - 1) + N ^ (k - 1) :=
            Nat.add_lt_add_left ℓ₀.isLt _
        _ = (i.val + 1) * N ^ (k - 1) := by ring
        _ ≤ N * N ^ (k - 1) := Nat.mul_le_mul_right _ i.isLt
        _ = N ^ k := by rw [mul_comm]; exact hNk_eq.symm⟩
  have h_ent : ∀ r : Fin (N ^ k),
      blockScalingMatrix N k a r j =
        if r.val % N ^ (k - 1) = ℓ₀.val then
          a ⟨r.val / N ^ (k - 1), by
            rw [Nat.div_lt_iff_lt_mul (pow_pos hN (k - 1)), mul_comm]
            exact hNk_eq ▸ r.isLt⟩ j
        else 0 := fun r ↦ by
    have hr_lt : r.val / N ^ (k - 1) < N := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos hN (k - 1)), mul_comm]
      exact hNk_eq ▸ r.isLt
    rw [blockScalingMatrix, Matrix.of_apply]
    split_ifs with h1 h2 h3
    · rfl
    · exfalso; exact h2 h1.2.1.symm
    · exfalso; dsimp [ℓ₀] at h3; exact h1 ⟨hN, h3.symm, hr_lt⟩
    · rfl
  simp_rw [h_ent]
  rw [← Finset.sum_filter]
  have hinj : Function.Injective row_of := fun i₁ i₂ h ↦ Fin.ext <| by
    have hv := congrArg Fin.val h
    dsimp [row_of] at hv
    have heq := Nat.add_right_cancel hv
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hN (k - 1)) heq
  have hfilt : Finset.univ.filter (fun r : Fin (N ^ k) ↦ r.val % N ^ (k - 1) = ℓ₀.val) =
      Finset.univ.image row_of := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hr
      have hr_lt : r.val / N ^ (k - 1) < N := by
        rw [Nat.div_lt_iff_lt_mul (pow_pos hN (k - 1)), mul_comm]
        exact hNk_eq ▸ r.isLt
      refine ⟨⟨r.val / N ^ (k - 1), hr_lt⟩, Fin.ext ?_⟩
      dsimp [row_of]
      have hdiv := Nat.div_add_mod r.val (N ^ (k - 1))
      rw [hr] at hdiv
      nlinarith
    · rintro ⟨i, rfl⟩
      dsimp [row_of]
      rw [Nat.mul_add_mod']
      exact Nat.mod_eq_of_lt ℓ₀.isLt
  rw [hfilt, Finset.sum_image (fun i₁ _ i₂ _ h ↦ hinj h)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdiv : (row_of i).val / N ^ (k - 1) = i.val := by
    dsimp [row_of]
    rw [mul_comm i.val (N ^ (k - 1)), Nat.mul_add_div (pow_pos hN (k - 1)),
      Nat.div_eq_of_lt ℓ₀.isLt, add_zero]
  congr 1
  exact Fin.ext hdiv

/-- Column-sum upper bound on $\rho(M_k)$: $\rho(M_k) \le \overline{\gamma}_k$ for $k \ge 1$.
-/
theorem perronRoot_upperScalingMatrix_le_upperLevelSum {S : ℝ → ℝ} {N k : ℕ} (hN : 1 ≤ N)
    (hk : 1 ≤ k) :
    Matrix.perronRoot (upperScalingMatrix S N k) ≤ upperLevelSum S N k := by
  have _ : Nonempty (Fin (N ^ k)) := ⟨⟨0, pow_pos hN k⟩⟩
  rw [← Matrix.perronRoot_transpose]
  refine le_of_forall_gt_imp_ge_of_dense fun M hM ↦ ?_
  have hnn : ∀ i j : Fin (N ^ k), 0 ≤ (upperScalingMatrix S N k)ᵀ i j := fun i j ↦
    upperScalingMatrix_nonneg S N k j i
  have hrow : ∀ j : Fin (N ^ k), ∑ r : Fin (N ^ k), ((upperScalingMatrix S N k)ᵀ ^ 1) j r < M :=
    fun j ↦ by
      rw [pow_one]
      have hcol : ∑ r : Fin (N ^ k), (upperScalingMatrix S N k)ᵀ j r =
          ∑ i : Fin N, upperScaleBound S N k i j := by
        simp only [Matrix.transpose_apply]
        exact colSum_blockScalingMatrix hN hk (upperScaleBound S N k) j
      rw [hcol]
      have hle : ∑ i : Fin N, upperScaleBound S N k i j ≤ upperLevelSum S N k := by
        rw [upperLevelSum_def]
        exact le_csSup (Set.Finite.bddAbove (Set.finite_range _)) ⟨j, rfl⟩
      exact hle.trans_lt hM
  simpa only [pow_one] using (Matrix.perronRoot_lt_of_pow_rowSum_lt hnn Nat.one_pos hrow).le

/-- Column-sum lower bound on $\rho(M'_k)$: $\underline{\gamma}_k \le \rho(M'_k)$ for $k \ge 1$.
-/
theorem lowerLevelSum_le_perronRoot_lowerScalingMatrix {S : ℝ → ℝ} {N k : ℕ} (hN : 1 ≤ N)
    (hk : 1 ≤ k) :
    lowerLevelSum S N k ≤ Matrix.perronRoot (lowerScalingMatrix S N k) := by
  have _ : Nonempty (Fin (N ^ k)) := ⟨⟨0, pow_pos hN k⟩⟩
  rw [← Matrix.perronRoot_transpose]
  have hnn : ∀ i j : Fin (N ^ k), 0 ≤ (lowerScalingMatrix S N k)ᵀ i j := fun i j ↦
    lowerScalingMatrix_nonneg S N k j i
  have hc : 0 ≤ lowerLevelSum S N k := by
    rw [lowerLevelSum_def]
    refine Real.sInf_nonneg ?_
    rintro _ ⟨j, rfl⟩
    exact Finset.sum_nonneg fun i _ ↦ lowerScaleBound_nonneg S N k i j
  refine Matrix.le_perronRoot_of_le_rowSum hnn hc fun j ↦ ?_
  have hcol : ∑ r : Fin (N ^ k), (lowerScalingMatrix S N k)ᵀ j r =
      ∑ i : Fin N, lowerScaleBound S N k i j := by
    simp only [Matrix.transpose_apply]
    exact colSum_blockScalingMatrix hN hk (lowerScaleBound S N k) j
  rw [hcol, lowerLevelSum_def]
  exact csInf_le (Set.Finite.bddBelow (Set.finite_range _)) ⟨j, rfl⟩

/-- Lower column-sum spectral bound $\gamma_* \le \rho_S$ under `(A5)` and `(A6)`. -/
theorem sumFunctionInf_le_verticalSpectralRadius {S : ℝ → ℝ} {N : ℕ} (hN : 2 ≤ N) {lam : ℝ}
    (hS : IsLipschitzOnIcc S 0 1 lam) (hS_pos : IsPositiveOnIcc S 0 1) :
    sumFunctionInf S N ≤ verticalSpectralRadius S N := by
  have hlim_low := tendsto_perronRoot_lowerScalingMatrix hN hS.continuousOn hS_pos
  have hlim_sum := tendsto_lowerLevelSum hN hS
  have hle_seq : ∀ k : ℕ,
      lowerLevelSum S N (k + 1) ≤ Matrix.perronRoot (lowerScalingMatrix S N (k + 1)) := fun k ↦
    lowerLevelSum_le_perronRoot_lowerScalingMatrix (by omega) (Nat.succ_pos k)
  rw [verticalSpectralRadius_def, ← lowerSpectralLimit_eq_upperSpectralLimit hN hS hS_pos]
  exact le_of_tendsto_of_tendsto' hlim_sum hlim_low hle_seq

/-- Upper column-sum spectral bound $\rho_S \le \gamma^*$ under `(A5)`. -/
theorem verticalSpectralRadius_le_sumFunctionSup {S : ℝ → ℝ} {N : ℕ} (hN : 2 ≤ N) {lam : ℝ}
    (hS : IsLipschitzOnIcc S 0 1 lam) :
    verticalSpectralRadius S N ≤ sumFunctionSup S N := by
  have hlim_sum := tendsto_upperLevelSum hN hS
  refine ge_of_tendsto' hlim_sum fun k ↦ ?_
  exact (verticalSpectralRadius_le_perronRoot_upperScalingMatrix S N (Nat.succ_pos k)).trans
    (perronRoot_upperScalingMatrix_le_upperLevelSum (by omega) (Nat.succ_pos k))

/-- Uniform-sum evaluation: if $\gamma(x) = \gamma_0$ on $[0, 1]$ under `(A5)` and `(A6)`, then
$\rho_S = \gamma_0$. -/
theorem verticalSpectralRadius_eq_of_sumFunction_const {S : ℝ → ℝ} {N : ℕ} (hN : 2 ≤ N) {lam : ℝ}
    (hS : IsLipschitzOnIcc S 0 1 lam) (hS_pos : IsPositiveOnIcc S 0 1) {gamma0 : ℝ}
    (hconst : ∀ x ∈ Icc (0 : ℝ) 1, sumFunction S N x = gamma0) :
    verticalSpectralRadius S N = gamma0 := by
  have h_img : sumFunction S N '' Icc (0 : ℝ) 1 = {gamma0} := by
    ext y
    simp only [mem_image, mem_singleton_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hconst x hx
    · intro hy
      exact ⟨0, left_mem_Icc.mpr zero_le_one,
        (hconst 0 (left_mem_Icc.mpr zero_le_one)).trans hy.symm⟩
  have hsup : sumFunctionSup S N = gamma0 := by
    rw [sumFunctionSup_def, h_img, csSup_singleton]
  have hinf : sumFunctionInf S N = gamma0 := by
    rw [sumFunctionInf_def, h_img, csInf_singleton]
  exact le_antisymm
    ((verticalSpectralRadius_le_sumFunctionSup hN hS).trans_eq hsup)
    (hinf.symm.trans_le (sumFunctionInf_le_verticalSpectralRadius hN hS hS_pos))

/-- Remark : if $S \ge 0$ is piecewise affine on $[i/N, (i+1)/N]$ with
$S(0) = S(1)$, then $\gamma(x) = \sum_{i=0}^{N-1} s_{i+1}$ is constant on $[0, 1]$. -/
theorem sumFunction_eq_of_piecewiseAffine {N : ℕ} (hN : 2 ≤ N) {S : ℝ → ℝ}
    {s : Fin (N + 1) → ℝ} (hs_nonneg : ∀ k, 0 ≤ s k) (hs_per : s 0 = s (Fin.last N))
    (hS_seg : ∀ i : Fin N, ∀ x ∈ Icc ((i : ℝ) / (N : ℝ)) (((i : ℝ) + 1) / (N : ℝ)),
      S x = segmentInterp (uniformGrid N) s i x)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    sumFunction S N x = ∑ i : Fin N, s i.succ := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ i : Fin N,
      |S (Dynamics.fifSubMap (uniformGrid N) i x)| =
        (1 - x) * s i.castSucc + x * s i.succ := fun i ↦ by
    have hmem := fifSubMap_uniformGrid_mem_Icc (by omega) i hx
    rw [hS_seg i _ hmem, segmentInterp_apply, fifSubMap_uniformGrid (by omega),
      uniformGrid_apply, uniformGrid_apply]
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    have hval : s i.castSucc + (s i.succ - s i.castSucc) /
        (((i : ℝ) + 1) / (N : ℝ) - (i : ℝ) / (N : ℝ)) *
        ((i : ℝ) / (N : ℝ) + x / (N : ℝ) - (i : ℝ) / (N : ℝ)) =
        (1 - x) * s i.castSucc + x * s i.succ := by
      field_simp [hN_ne]
      ring
    rw [hval]
    exact abs_of_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hx.2) (hs_nonneg _))
      (mul_nonneg hx.1 (hs_nonneg _)))
  rw [sumFunction_apply]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsum_eq : ∑ i : Fin N, s i.castSucc = ∑ i : Fin N, s i.succ := by
    have hdiff := Fin.sum_univ_succ_sub_castSucc s
    rw [← hs_per, sub_self, Finset.sum_sub_distrib, sub_eq_zero] at hdiff
    exact hdiff.symm
  rw [hsum_eq]
  ring

end SumFunctionAndBilinear

end Papers.arxiv_2208_04126
