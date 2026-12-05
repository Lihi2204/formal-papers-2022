module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng Mei, Tao Yu, Yuan Jiang, "Asymptotic
   Uncertainty of False Discovery Proportion", arXiv:2207.00926,
   https://arxiv.org/abs/2207.00926. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00926.Setup
public import Papers.arxiv_2207_00926.AuxiliaryH
public import Papers.arxiv_2207_00926.Moments
public import Papers.arxiv_2207_00926.BivariateExpansions
public import Papers.arxiv_2207_00926.CovarianceBounds

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Order.LiminfLimsup

/-!
# Linear-Term Variance Lower Bound for Lemma 5 (`lem-7`, `arXiv:2207.00926v1`)

This module formalizes equation `\label{eq-lem7-1}` (`Supp.tex:608-627`), establishing fixed-`p`
and asymptotic variance lower bounds for the linear approximation term $m(\bar{V}, \bar{R})$
under `(Cond-1)`, `(Cond-3)`, $\limsup p_0 t / (p_1 \bar{\xi}) < 1$, $p_1 > 0$, and the
lower-fraction condition $p_0 \ge c_0 p$.

## Main declarations

- `Papers.arxiv_2207_00926.lem7_var_m_lower_pointwise`: fixed-`p` lower bound on
  $\mathrm{Var}(m(\bar{V}, \bar{R}))$.
- `Papers.arxiv_2207_00926.exists_lt_one_of_limsup_ereal_lt_one`: extracts a uniform
  eventual threshold $\theta \in [0, 1)$ from `Filter.limsup ... < 1` on `EReal`.
- `Papers.arxiv_2207_00926.lem7_var_m_lower`: asymptotic variance lower bound
  `\label{eq-lem7-1}` (`Supp.tex:608`).
- `Papers.arxiv_2207_00926.var_mTerm_lower_unscaled_pointwise`,
  `Papers.arxiv_2207_00926.var_mTerm_lower_unscaled`: unscaled variance lower bounds for
  `mTerm` without any lower-fraction assumption on `p0 / p` (used to prove Theorem 1 and
  Corollary 1 without `hp0_frac`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Asymptotics
open scoped Topology Matrix Finset

namespace Papers.arxiv_2207_00926

/-! ### Helper Bounds for `Var[mTerm]` -/

section VarianceLowerBoundHelpers

private lemma lem7_varV_lower_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) {Z : Ω → EuclideanSpace ℝ (Fin p)}
    {μ : EuclideanSpace ℝ (Fin p)} {Sigma : Matrix (Fin p) (Fin p) ℝ}
    (hZ : HasLaw Z (multivariateGaussian μ Sigma) P) (hSigma : Sigma.PosSemidef)
    (hdiag : ∀ k, Sigma k k = 1) :
    (p0 μ : ℝ) * t * (1 - t) +
        (2 * phiPdf (zQuantile t) ^ 2 * zQuantile t ^ 2) *
          (∑ i ∈ H0 μ, ∑ j ∈ H0 μ, if i ≠ j then Sigma i j ^ 2 else 0) -
        bivariateExpandConst *
          (∑ i ∈ H0 μ, ∑ j ∈ H0 μ, if i ≠ j then Sigma i j ^ 4 else 0) ≤
      Var[fun ω => VCount t μ (Z ω); P] := by
  have _instP : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hmem_ind : ∀ j : Fin p, MemLp (fun ω => testInd t (Z ω) j) 2 P :=
    fun j => memLp_testInd hZ.aemeasurable t j 2
  have hvarV_eq : Var[fun ω => VCount t μ (Z ω); P] =
      (p0 μ : ℝ) * t * (1 - t) +
        ∑ i ∈ H0 μ, ∑ j ∈ H0 μ, if i ≠ j then covTest t μ Sigma i j else 0 := by
    have hVfun : (fun ω => VCount t μ (Z ω)) = ∑ j ∈ H0 μ, fun ω => testInd t (Z ω) j := by
      ext ω; simp [VCount_def]
    rw [hVfun, variance_sum' (fun j _ => hmem_ind j)]
    have hcov_eq : ∀ i j : Fin p,
        cov[fun ω => testInd t (Z ω) i, fun ω => testInd t (Z ω) j; P] = covTest t μ Sigma i j :=
      fun i j => cov_testInd_eq_hasLaw Sigma hZ t i j
    simp_rw [hcov_eq]
    have hpt : ∀ i ∈ H0 μ, (∑ j ∈ H0 μ, covTest t μ Sigma i j) =
        covTest t μ Sigma i i + ∑ j ∈ H0 μ, if i ≠ j then covTest t μ Sigma i j else 0 := by
      intro i hi
      have hpt2 : ∀ j ∈ H0 μ, covTest t μ Sigma i j =
          (if j = i then covTest t μ Sigma i i else 0) +
            if i ≠ j then covTest t μ Sigma i j else 0 := fun j _ => by
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      rw [Finset.sum_congr rfl hpt2, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp [hi]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
    congr 1
    have hpt0 : ∀ i ∈ H0 μ, covTest t μ Sigma i i = t * (1 - t) := fun i hi => by
      rw [covTest_def, ← cov_testInd_eq_hasLaw Sigma hZ t i i,
        covariance_self (hmem_ind i).aemeasurable,
        variance_testInd_eq hZ hSigma hdiag ht i, (mem_H0_iff μ i).mp hi, xiFun_zero ht]
    rw [Finset.sum_congr rfl hpt0, Finset.sum_const, nsmul_eq_mul, ← p0_def]
    ring
  rw [hvarV_eq]
  set k0 : ℝ := 2 * phiPdf (zQuantile t) ^ 2 * zQuantile t ^ 2
  have hsum_ge : k0 * (∑ i ∈ H0 μ, ∑ j ∈ H0 μ, if i ≠ j then Sigma i j ^ 2 else 0) -
        bivariateExpandConst *
          (∑ i ∈ H0 μ, ∑ j ∈ H0 μ, if i ≠ j then Sigma i j ^ 4 else 0) ≤
      ∑ i ∈ H0 μ, ∑ j ∈ H0 μ, if i ≠ j then covTest t μ Sigma i j else 0 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    by_cases hij : i = j
    · subst hij; simp
    · split_ifs with h
      · have h1 := (abs_le.mp (lem4_P3 ht hSigma hdiag hi hj hij)).1
        dsimp only [k0]
        linarith
      · exact absurd hij h
  linarith

private lemma lem7_covVS_upper_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) {Z : Ω → EuclideanSpace ℝ (Fin p)}
    {μ : EuclideanSpace ℝ (Fin p)} {Sigma : Matrix (Fin p) (Fin p) ℝ}
    (hZ : HasLaw Z (multivariateGaussian μ Sigma) P) (hSigma : Sigma.PosSemidef)
    (hdiag : ∀ k, Sigma k k = 1) :
    cov[fun ω => VCount t μ (Z ω), fun ω => SCount t μ (Z ω); P] ≤
      phiPdf (zQuantile t) * |zQuantile t| * Cmax t *
          (∑ i ∈ H1 μ, ∑ j ∈ H0 μ,
            if μ i ∈ Set.Icc (-muRoot t) (muRoot t) then Sigma i j ^ 2 else 0) +
        bivariateExpandConst * (∑ i ∈ H1 μ, ∑ j ∈ H0 μ, Sigma i j ^ 4) := by
  have _instP : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hmem_ind : ∀ j : Fin p, MemLp (fun ω => testInd t (Z ω) j) 2 P :=
    fun j => memLp_testInd hZ.aemeasurable t j 2
  have hcovVS_eq : cov[fun ω => VCount t μ (Z ω), fun ω => SCount t μ (Z ω); P] =
      ∑ i ∈ H1 μ, ∑ j ∈ H0 μ, covTest t μ Sigma i j := by
    have hVfun : (fun ω => VCount t μ (Z ω)) = ∑ j ∈ H0 μ, fun ω => testInd t (Z ω) j := by
      ext ω; simp [VCount_def]
    have hSfun : (fun ω => SCount t μ (Z ω)) = ∑ i ∈ H1 μ, fun ω => testInd t (Z ω) i := by
      ext ω; simp [SCount_def]
    rw [hVfun, hSfun, covariance_sum_sum' (fun j _ => hmem_ind j) (fun i _ => hmem_ind i),
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [cov_testInd_eq_hasLaw Sigma hZ t j i, ← covTest_def, covTest_comm]
  rw [hcovVS_eq]
  have h1 : (∑ i ∈ H1 μ, ∑ j ∈ H0 μ, covTest t μ Sigma i j) ≤
      ∑ i ∈ H1 μ, ∑ j ∈ H0 μ,
        ((if μ i ∈ Set.Icc (-muRoot t) (muRoot t) then
            phiPdf (zQuantile t) * |zQuantile t| * Cmax t * Sigma i j ^ 2 else 0) +
          bivariateExpandConst * Sigma i j ^ 4) := by
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
    by_cases hμ : μ i ∈ Set.Icc (-muRoot t) (muRoot t)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hμ)]
      exact (lem4_P2_in_Icc ht hSigma hdiag hi hj hμ).2
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hμ), zero_add]
      have hlt : muRoot t ≤ |μ i| := by
        by_contra hlt
        push Not at hlt
        exact hμ (abs_le.mp hlt.le)
      exact lem4_P2_outside_Ioo ht hSigma hdiag hi hj hlt
  simp_rw [Finset.sum_add_distrib] at h1
  have ha : (∑ i ∈ H1 μ, ∑ j ∈ H0 μ,
      if μ i ∈ Set.Icc (-muRoot t) (muRoot t) then
        phiPdf (zQuantile t) * |zQuantile t| * Cmax t * Sigma i j ^ 2 else 0) =
      phiPdf (zQuantile t) * |zQuantile t| * Cmax t *
        ∑ i ∈ H1 μ, ∑ j ∈ H0 μ,
          if μ i ∈ Set.Icc (-muRoot t) (muRoot t) then Sigma i j ^ 2 else 0 := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have hb : (∑ i ∈ H1 μ, ∑ j ∈ H0 μ, bivariateExpandConst * Sigma i j ^ 4) =
      bivariateExpandConst * ∑ i ∈ H1 μ, ∑ j ∈ H0 μ, Sigma i j ^ 4 := by
    simp_rw [← Finset.mul_sum]
  linarith [ha, hb]

private lemma sum_S4_H0_add_H1H0_le {p : ℕ} (μ : EuclideanSpace ℝ (Fin p))
    (Sigma : Matrix (Fin p) (Fin p) ℝ) :
    (∑ i ∈ H0 μ, ∑ j ∈ H0 μ, if i ≠ j then Sigma i j ^ 4 else 0) +
        (∑ i ∈ H1 μ, ∑ j ∈ H0 μ, Sigma i j ^ 4) ≤
      ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then Sigma i j ^ 4 else 0 := by
  rw [sum_univ_split_H0_H1 μ (fun i j => if i ≠ j then Sigma i j ^ 4 else 0)]
  have h10 : (∑ i ∈ H1 μ, ∑ j ∈ H0 μ, if i ≠ j then Sigma i j ^ 4 else 0) =
      ∑ i ∈ H1 μ, ∑ j ∈ H0 μ, Sigma i j ^ 4 := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    have hne : i ≠ j := fun he => (Finset.disjoint_right.mp (disjoint_H0_H1 μ) hi) (he ▸ hj)
    simp [hne]
  have hn01 : 0 ≤ ∑ i ∈ H0 μ, ∑ j ∈ H1 μ, if i ≠ j then Sigma i j ^ 4 else 0 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hn11 : 0 ≤ ∑ i ∈ H1 μ, ∑ j ∈ H1 μ, if i ≠ j then Sigma i j ^ 4 else 0 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  linarith

end VarianceLowerBoundHelpers

/-! ### Fixed-`p` and Asymptotic Lower Bounds for `Var[mTerm]` -/

section VarianceLowerBounds

/-- Fixed-`p` variance lower bound for `mTerm` (`\label{eq-lem7-1}` of `Supp.tex:608`). -/
theorem lem7_var_m_lower_pointwise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    (hp : 0 < p) {t θ c0 : ℝ} (ht : t ∈ Set.Ioo 0 1) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hc0 : 0 < c0)
    {Z : Ω → EuclideanSpace ℝ (Fin p)} {μ : EuclideanSpace ℝ (Fin p)}
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hZ : HasLaw Z (multivariateGaussian μ Sigma) P)
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1)
    (hp0 : c0 * (p : ℝ) ≤ (p0 μ : ℝ)) (hp1 : 0 < p1 μ)
    (hratio : (p0 μ : ℝ) * t ≤ θ * ((p1 μ : ℝ) * xiBar t μ))
    (hcond1 : (Cmax t / (phiPdf (zQuantile t) * |zQuantile t|)) *
        (∑ i ∈ H1 μ, ∑ j ∈ H0 μ,
          if μ i ∈ Set.Icc (-muRoot t) (muRoot t) then Sigma i j ^ 2 else 0) ≤
      ∑ i ∈ H0 μ, ∑ j ∈ H0 μ, if i ≠ j then Sigma i j ^ 2 else 0)
    (hcond3 : 2 * bivariateExpandConst *
        (∑ i : Fin p, ∑ j : Fin p, if i ≠ j then Sigma i j ^ 4 else 0) ≤
      ((1 / 2 : ℝ) * min (t * (1 - t))
          ((1 - θ) * (2 * phiPdf (zQuantile t) ^ 2 * zQuantile t ^ 2))) *
        ((∑ i ∈ H0 μ, ∑ j ∈ H0 μ, if i ≠ j then Sigma i j ^ 2 else 0) + (p0 μ : ℝ))) :
    min (((1 / 8 : ℝ) * min (t * (1 - t))
        ((1 - θ) * (2 * phiPdf (zQuantile t) ^ 2 * zQuantile t ^ 2))) / (1 + θ) ^ 2)
        (c0 ^ 2 * t ^ 2) *
      (((∑ i ∈ H0 μ, ∑ j ∈ H0 μ, if i ≠ j then Sigma i j ^ 2 else 0) + (p0 μ : ℝ)) +
        Var[fun ω => SCount t μ (Z ω); P]) / (p : ℝ) ^ 2 ≤
      Var[fun ω => mTerm t μ (Z ω); P] := by
  have _instP : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hp0_pos : (0 : ℝ) < p0 μ := lt_of_lt_of_le (mul_pos hc0 hp_pos) hp0
  have hp1_pos : (0 : ℝ) < p1 μ := Nat.cast_pos.mpr hp1
  have hxi_pos : 0 < xiBar t μ := xiBar_pos ht hp1
  have hxi_lt : xiBar t μ < 1 := xiBar_lt_one ht hp1
  set D : ℝ := (p0 μ : ℝ) * t + (p1 μ : ℝ) * xiBar t μ
  have hD_pos : 0 < D := add_pos (mul_pos hp0_pos ht.1) (mul_pos hp1_pos hxi_pos)
  have hD_le_p : D ≤ (p : ℝ) := by
    have hsum : (p0 μ : ℝ) + (p1 μ : ℝ) = (p : ℝ) := by exact_mod_cast p0_add_p1 μ
    calc D = (p0 μ : ℝ) * t + (p1 μ : ℝ) * xiBar t μ := rfl
      _ ≤ (p0 μ : ℝ) * 1 + (p1 μ : ℝ) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left ht.2.le (Nat.cast_nonneg _))
            (mul_le_mul_of_nonneg_left hxi_lt.le (Nat.cast_nonneg _))
      _ = (p : ℝ) := by linarith
  have hD_le_θ : D ≤ (1 + θ) * ((p1 μ : ℝ) * xiBar t μ) := by
    calc D = (p0 μ : ℝ) * t + (p1 μ : ℝ) * xiBar t μ := rfl
      _ ≤ θ * ((p1 μ : ℝ) * xiBar t μ) + (p1 μ : ℝ) * xiBar t μ := add_le_add hratio le_rfl
      _ = (1 + θ) * ((p1 μ : ℝ) * xiBar t μ) := by ring
  set α : ℝ := (p1 μ : ℝ) * xiBar t μ / D ^ 2
  set β : ℝ := (p0 μ : ℝ) * t / D ^ 2
  have hα_pos : 0 < α := div_pos (mul_pos hp1_pos hxi_pos) (sq_pos_of_pos hD_pos)
  have hβ_pos : 0 < β := div_pos (mul_pos hp0_pos ht.1) (sq_pos_of_pos hD_pos)
  have hβ_le_θα : β ≤ θ * α := by
    dsimp only [α, β]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hratio (sq_nonneg D)
  have hm_eq : (fun ω => mTerm t μ (Z ω)) =
      fun ω => α * VCount t μ (Z ω) - β * SCount t μ (Z ω) := by
    ext ω
    rw [mTerm_eq_SBar_VBar, expSBar_def, expVBar_def, expRBar_def, VBar_def, SBar_def]
    dsimp only [α, β]
    rw [show (p0 μ : ℝ) * t + (p1 μ : ℝ) * xiBar t μ = D from rfl]
    field_simp [hp_pos.ne', hD_pos.ne']
  have hmem_ind : ∀ j : Fin p, MemLp (fun ω => testInd t (Z ω) j) 2 P :=
    fun j => memLp_testInd hZ.aemeasurable t j 2
  have hmem_V : MemLp (fun ω => VCount t μ (Z ω)) 2 P := by
    have hV_sum : (fun ω => VCount t μ (Z ω)) = ∑ j ∈ H0 μ, fun ω => testInd t (Z ω) j := by
      ext ω; simp [VCount_def]
    rw [hV_sum]
    exact memLp_finsetSum' (H0 μ) fun j _ => hmem_ind j
  have hmem_S : MemLp (fun ω => SCount t μ (Z ω)) 2 P := by
    have hS_sum : (fun ω => SCount t μ (Z ω)) = ∑ j ∈ H1 μ, fun ω => testInd t (Z ω) j := by
      ext ω; simp [SCount_def]
    rw [hS_sum]
    exact memLp_finsetSum' (H1 μ) fun j _ => hmem_ind j
  have hvar_split : Var[fun ω => mTerm t μ (Z ω); P] =
      α ^ 2 * Var[fun ω => VCount t μ (Z ω); P] +
        β ^ 2 * Var[fun ω => SCount t μ (Z ω); P] -
        2 * α * β * cov[fun ω => VCount t μ (Z ω), fun ω => SCount t μ (Z ω); P] := by
    rw [hm_eq, variance_fun_sub (hmem_V.const_mul α) (hmem_S.const_mul β),
      variance_const_mul α, variance_const_mul β,
      covariance_const_mul_left α, covariance_const_mul_right β]
    ring
  set k0 : ℝ := 2 * phiPdf (zQuantile t) ^ 2 * zQuantile t ^ 2
  set S0 : ℝ := ∑ i ∈ H0 μ, ∑ j ∈ H0 μ, if i ≠ j then Sigma i j ^ 2 else 0
  set S4_0 : ℝ := ∑ i ∈ H0 μ, ∑ j ∈ H0 μ, if i ≠ j then Sigma i j ^ 4 else 0
  set S4_10 : ℝ := ∑ i ∈ H1 μ, ∑ j ∈ H0 μ, Sigma i j ^ 4
  set S4_all : ℝ := ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then Sigma i j ^ 4 else 0
  set varV : ℝ := Var[fun ω => VCount t μ (Z ω); P]
  set varS : ℝ := Var[fun ω => SCount t μ (Z ω); P]
  set covVS : ℝ := cov[fun ω => VCount t μ (Z ω), fun ω => SCount t μ (Z ω); P]
  have hk0_pos : 0 < k0 := by
    have hz_ne : zQuantile t ≠ 0 := (zQuantile_lt_zero ht).ne
    have hφ_pos : 0 < phiPdf (zQuantile t) := phiPdf_pos _
    positivity
  have hvarV_lower : (p0 μ : ℝ) * t * (1 - t) + k0 * S0 - bivariateExpandConst * S4_0 ≤ varV :=
    lem7_varV_lower_bound ht hZ hSigma hdiag
  have hcross_cond1 :
      phiPdf (zQuantile t) * |zQuantile t| * Cmax t *
          (∑ i ∈ H1 μ, ∑ j ∈ H0 μ,
            if μ i ∈ Set.Icc (-muRoot t) (muRoot t) then Sigma i j ^ 2 else 0) ≤
        (1 / 2 : ℝ) * k0 * S0 := by
    have hφz_pos : 0 < phiPdf (zQuantile t) * |zQuantile t| :=
      mul_pos (phiPdf_pos _) (abs_pos.mpr (zQuantile_lt_zero ht).ne)
    have hmul := mul_le_mul_of_nonneg_left hcond1 (sq_nonneg (phiPdf (zQuantile t) * |zQuantile t|))
    have hlhs_eq : (phiPdf (zQuantile t) * |zQuantile t|) ^ 2 *
        (Cmax t / (phiPdf (zQuantile t) * |zQuantile t|)) =
        phiPdf (zQuantile t) * |zQuantile t| * Cmax t := by
      field_simp [hφz_pos.ne']
    have hrhs_eq : (phiPdf (zQuantile t) * |zQuantile t|) ^ 2 = (1 / 2 : ℝ) * k0 := by
      dsimp only [k0]; rw [mul_pow, sq_abs]; ring
    rw [← mul_assoc, hlhs_eq, hrhs_eq] at hmul
    exact hmul
  have hcovVS_upper : covVS ≤ (1 / 2 : ℝ) * k0 * S0 + bivariateExpandConst * S4_10 :=
    (lem7_covVS_upper_bound ht hZ hSigma hdiag).trans (add_le_add hcross_cond1 le_rfl)
  have hS4_split : S4_0 + S4_10 ≤ S4_all := sum_S4_H0_add_H1H0_le μ Sigma
  have hB : 0 ≤ bivariateExpandConst := bivariateExpandConst_pos.le
  have hnn1 : 0 ≤ S4_0 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    split_ifs <;> positivity
  have hnn2 : 0 ≤ S4_10 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have h2αβ : 2 * α * β ≤ 2 * α ^ 2 := by
    have hβα : β ≤ α := hβ_le_θα.trans (mul_le_of_le_one_left hα_pos.le hθ1.le)
    nlinarith [hα_pos]
  have hrem_comb :
      α ^ 2 * (bivariateExpandConst * S4_0) + 2 * α * β * (bivariateExpandConst * S4_10) ≤
        α ^ 2 * (2 * bivariateExpandConst * S4_all) := by
    have h1 : α ^ 2 * (bivariateExpandConst * S4_0) ≤
        α ^ 2 * (2 * bivariateExpandConst * S4_0) := by
      have ha1 : α ^ 2 * (bivariateExpandConst * S4_0) =
          1 * (α ^ 2 * (bivariateExpandConst * S4_0)) := (one_mul _).symm
      have ha2 : α ^ 2 * (2 * bivariateExpandConst * S4_0) =
          2 * (α ^ 2 * (bivariateExpandConst * S4_0)) := by ring
      rw [ha1, ha2]
      exact mul_le_mul_of_nonneg_right (by norm_num)
        (mul_nonneg (sq_nonneg α) (mul_nonneg hB hnn1))
    have h2 : 2 * α * β * (bivariateExpandConst * S4_10) ≤
        (2 * α ^ 2) * (bivariateExpandConst * S4_10) :=
      mul_le_mul_of_nonneg_right h2αβ (mul_nonneg hB hnn2)
    calc α ^ 2 * (bivariateExpandConst * S4_0) +
          2 * α * β * (bivariateExpandConst * S4_10)
        ≤ α ^ 2 * (2 * bivariateExpandConst * S4_0) +
            (2 * α ^ 2) * (bivariateExpandConst * S4_10) := add_le_add h1 h2
      _ = α ^ 2 * (2 * bivariateExpandConst * (S4_0 + S4_10)) := by ring
      _ ≤ α ^ 2 * (2 * bivariateExpandConst * S4_all) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hS4_split (by linarith)) (sq_nonneg α)
  set eps0 : ℝ := min (t * (1 - t)) ((1 - θ) * k0)
  have heps0_pos : 0 < eps0 :=
    lt_min (mul_pos ht.1 (sub_pos.mpr ht.2)) (mul_pos (sub_pos.mpr hθ1) hk0_pos)
  have hS0_nn : 0 ≤ S0 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    split_ifs <;> positivity
  have hmain_V : α ^ 2 * ((1 / 2 : ℝ) * eps0 * (S0 + (p0 μ : ℝ))) ≤
      α ^ 2 * varV - 2 * α * β * covVS := by
    have ha1 := mul_le_mul_of_nonneg_left hvarV_lower (sq_nonneg α)
    have ha2 := mul_le_mul_of_nonneg_left hcovVS_upper (by positivity : 0 ≤ 2 * α * β)
    have h1 : α ^ 2 * ((p0 μ : ℝ) * t * (1 - t) + k0 * S0) -
        2 * α * β * ((1 / 2 : ℝ) * k0 * S0) -
        (α ^ 2 * (bivariateExpandConst * S4_0) + 2 * α * β * (bivariateExpandConst * S4_10)) ≤
        α ^ 2 * varV - 2 * α * β * covVS := by
      linarith
    have hcoef_S0 : α ^ 2 * eps0 * S0 ≤ (α ^ 2 - α * β) * k0 * S0 := by
      have hαβ_θ : (1 - θ) * α ^ 2 ≤ α ^ 2 - α * β := by nlinarith [hα_pos, hβ_le_θα]
      have heps_S0 : eps0 ≤ (1 - θ) * k0 := min_le_right _ _
      calc α ^ 2 * eps0 * S0 ≤ α ^ 2 * ((1 - θ) * k0) * S0 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left heps_S0 (sq_nonneg α)) hS0_nn
        _ = ((1 - θ) * α ^ 2) * k0 * S0 := by ring
        _ ≤ (α ^ 2 - α * β) * k0 * S0 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hαβ_θ hk0_pos.le) hS0_nn
    have hcoef_p0 : α ^ 2 * eps0 * (p0 μ : ℝ) ≤ α ^ 2 * ((p0 μ : ℝ) * t * (1 - t)) := by
      have heps_p0 : eps0 ≤ t * (1 - t) := min_le_left _ _
      calc α ^ 2 * eps0 * (p0 μ : ℝ) ≤ α ^ 2 * (t * (1 - t)) * (p0 μ : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left heps_p0 (sq_nonneg α))
              hp0_pos.le
        _ = α ^ 2 * ((p0 μ : ℝ) * t * (1 - t)) := by ring
    have hlead : α ^ 2 * (eps0 * (S0 + (p0 μ : ℝ))) ≤
        α ^ 2 * ((p0 μ : ℝ) * t * (1 - t) + k0 * S0) - 2 * α * β * ((1 / 2 : ℝ) * k0 * S0) := by
      calc α ^ 2 * (eps0 * (S0 + (p0 μ : ℝ)))
          = α ^ 2 * eps0 * S0 + α ^ 2 * eps0 * (p0 μ : ℝ) := by ring
        _ ≤ (α ^ 2 - α * β) * k0 * S0 + α ^ 2 * ((p0 μ : ℝ) * t * (1 - t)) :=
            add_le_add hcoef_S0 hcoef_p0
        _ = α ^ 2 * ((p0 μ : ℝ) * t * (1 - t) + k0 * S0) - 2 * α * β * ((1 / 2 : ℝ) * k0 * S0) := by
            ring
    have hcond3' : α ^ 2 * (2 * bivariateExpandConst * S4_all) ≤
        α ^ 2 * ((1 / 2 : ℝ) * eps0 * (S0 + (p0 μ : ℝ))) :=
      mul_le_mul_of_nonneg_left hcond3 (sq_nonneg α)
    have hhalf : α ^ 2 * ((1 / 2 : ℝ) * eps0 * (S0 + (p0 μ : ℝ))) =
        α ^ 2 * (eps0 * (S0 + (p0 μ : ℝ))) -
          α ^ 2 * ((1 / 2 : ℝ) * eps0 * (S0 + (p0 μ : ℝ))) := by ring
    rw [hhalf]
    linarith [h1, hlead, hrem_comb, hcond3']
  have hα_lower : 1 / ((1 + θ) * (p : ℝ)) ≤ α := by
    have h1 : 1 / ((1 + θ) * (p : ℝ)) ≤ (p1 μ : ℝ) * xiBar t μ / ((p : ℝ) * D) := by
      have h1pθ : 0 < 1 + θ := by linarith
      rw [div_le_div_iff₀ (mul_pos h1pθ hp_pos) (mul_pos hp_pos hD_pos)]
      calc 1 * ((p : ℝ) * D) = (p : ℝ) * D := one_mul _
        _ ≤ (p : ℝ) * ((1 + θ) * ((p1 μ : ℝ) * xiBar t μ)) :=
            mul_le_mul_of_nonneg_left hD_le_θ hp_pos.le
        _ = (p1 μ : ℝ) * xiBar t μ * ((1 + θ) * (p : ℝ)) := by ring
    refine h1.trans ?_
    dsimp only [α]
    rw [div_le_div_iff₀ (mul_pos hp_pos hD_pos) (sq_pos_of_pos hD_pos)]
    have hD2 : D ^ 2 ≤ (p : ℝ) * D := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hD_le_p hD_pos.le
    exact mul_le_mul_of_nonneg_left hD2 (mul_nonneg hp1_pos.le hxi_pos.le)
  have hα_sq_lower : 1 / ((1 + θ) ^ 2 * (p : ℝ) ^ 2) ≤ α ^ 2 := by
    have hsq := pow_le_pow_left₀ (div_nonneg zero_le_one (mul_nonneg (by linarith) hp_pos.le))
      hα_lower 2
    simpa [div_pow, mul_pow] using hsq
  have hβ_lower : c0 * t / (p : ℝ) ≤ β := by
    have h1 : c0 * t * (p : ℝ) ≤ (p0 μ : ℝ) * t := by
      calc c0 * t * (p : ℝ) = (c0 * (p : ℝ)) * t := by ring
        _ ≤ (p0 μ : ℝ) * t := mul_le_mul_of_nonneg_right hp0 ht.1.le
    have hD_sq : D ^ 2 ≤ (p : ℝ) ^ 2 := pow_le_pow_left₀ hD_pos.le hD_le_p 2
    have hD_sq_pos : 0 < D ^ 2 := sq_pos_of_pos hD_pos
    have hp_sq_pos : 0 < (p : ℝ) ^ 2 := sq_pos_of_pos hp_pos
    calc c0 * t / (p : ℝ) = (c0 * t * (p : ℝ)) / (p : ℝ) ^ 2 := by field_simp [hp_pos.ne']
      _ ≤ ((p0 μ : ℝ) * t) / (p : ℝ) ^ 2 := div_le_div_of_nonneg_right h1 hp_sq_pos.le
      _ ≤ ((p0 μ : ℝ) * t) / D ^ 2 :=
          div_le_div_of_nonneg_left (mul_nonneg hp0_pos.le ht.1.le) hD_sq_pos hD_sq
  have hβ_sq_lower : c0 ^ 2 * t ^ 2 / (p : ℝ) ^ 2 ≤ β ^ 2 := by
    have hsq := pow_le_pow_left₀ (div_nonneg (mul_nonneg hc0.le ht.1.le) hp_pos.le) hβ_lower 2
    simpa [div_pow, mul_pow] using hsq
  have hterm1 : (((1 / 2 : ℝ) * eps0) / (1 + θ) ^ 2) * (S0 + (p0 μ : ℝ)) / (p : ℝ) ^ 2 ≤
      α ^ 2 * ((1 / 2 : ℝ) * eps0 * (S0 + (p0 μ : ℝ))) := by
    have h1pθ_ne : 1 + θ ≠ 0 := by linarith
    calc (((1 / 2 : ℝ) * eps0) / (1 + θ) ^ 2) * (S0 + (p0 μ : ℝ)) / (p : ℝ) ^ 2
        = (1 / ((1 + θ) ^ 2 * (p : ℝ) ^ 2)) * ((1 / 2 : ℝ) * eps0 * (S0 + (p0 μ : ℝ))) := by
            field_simp [h1pθ_ne, hp_pos.ne']
      _ ≤ α ^ 2 * ((1 / 2 : ℝ) * eps0 * (S0 + (p0 μ : ℝ))) :=
          mul_le_mul_of_nonneg_right hα_sq_lower
            (mul_nonneg (mul_nonneg (by norm_num) heps0_pos.le) (add_nonneg hS0_nn hp0_pos.le))
  have hvarS_nn : 0 ≤ varS := variance_nonneg _ P
  have hterm2 : (c0 ^ 2 * t ^ 2) * varS / (p : ℝ) ^ 2 ≤ β ^ 2 * varS := by
    calc (c0 ^ 2 * t ^ 2) * varS / (p : ℝ) ^ 2
        = (c0 ^ 2 * t ^ 2 / (p : ℝ) ^ 2) * varS := by ring
      _ ≤ β ^ 2 * varS := mul_le_mul_of_nonneg_right hβ_sq_lower hvarS_nn
  set c_low : ℝ := min (((1 / 8 : ℝ) * eps0) / (1 + θ) ^ 2) (c0 ^ 2 * t ^ 2)
  have h_le1 : c_low ≤ ((1 / 2 : ℝ) * eps0) / (1 + θ) ^ 2 := by
    have h14 : ((1 / 8 : ℝ) * eps0) / (1 + θ) ^ 2 ≤ ((1 / 2 : ℝ) * eps0) / (1 + θ) ^ 2 := by
      gcongr; norm_num
    exact (min_le_left _ _).trans h14
  have h_le2 : c_low ≤ c0 ^ 2 * t ^ 2 := min_le_right _ _
  have hcomb : c_low * ((S0 + (p0 μ : ℝ)) + varS) / (p : ℝ) ^ 2 ≤
      (((1 / 2 : ℝ) * eps0) / (1 + θ) ^ 2) * (S0 + (p0 μ : ℝ)) / (p : ℝ) ^ 2 +
        (c0 ^ 2 * t ^ 2) * varS / (p : ℝ) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right h_le1 (add_nonneg hS0_nn hp0_pos.le)
    have h2 := mul_le_mul_of_nonneg_right h_le2 hvarS_nn
    have h3 : c_low * ((S0 + (p0 μ : ℝ)) + varS) ≤
        (((1 / 2 : ℝ) * eps0) / (1 + θ) ^ 2) * (S0 + (p0 μ : ℝ)) +
          (c0 ^ 2 * t ^ 2) * varS := by linarith
    calc c_low * ((S0 + (p0 μ : ℝ)) + varS) / (p : ℝ) ^ 2
        ≤ ((((1 / 2 : ℝ) * eps0) / (1 + θ) ^ 2) * (S0 + (p0 μ : ℝ)) +
            (c0 ^ 2 * t ^ 2) * varS) / (p : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right h3 (sq_nonneg _)
      _ = _ := add_div _ _ _
  have hgoal : c_low * ((S0 + (p0 μ : ℝ)) + varS) / (p : ℝ) ^ 2 ≤
      Var[fun ω => mTerm t μ (Z ω); P] := by
    linarith [hcomb, hterm1, hterm2, hmain_V, hvar_split]
  exact hgoal

/-- Helper extracting an explicit constant `θ ∈ [0, 1)` from `limsup (u p : EReal) atTop < 1`
when `u p ≥ 0` eventually. -/
theorem exists_lt_one_of_limsup_ereal_lt_one {u : ℕ → ℝ} (hu_nn : ∀ᶠ p in atTop, 0 ≤ u p)
    (hlim : Filter.limsup (fun p => (u p : EReal)) atTop < 1) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ᶠ p in atTop, u p ≤ θ := by
  obtain ⟨b, hb_gt, hb_lt⟩ := exists_between hlim
  have hb0 : 0 ≤ b := by
    have h0 : (0 : EReal) ≤ Filter.limsup (fun p => (u p : EReal)) atTop :=
      Filter.le_limsup_of_frequently_le (hu_nn.mono fun _ h => by exact_mod_cast h).frequently
    exact h0.trans hb_gt.le
  have hb_top : b ≠ ⊤ := hb_lt.ne_top
  have hb_bot : b ≠ ⊥ := by
    intro hbot
    rw [hbot] at hb0
    exact absurd hb0 (by decide)
  refine ⟨b.toReal, EReal.toReal_nonneg hb0, ?_, ?_⟩
  · have hcoe : (b.toReal : EReal) = b := EReal.coe_toReal hb_top hb_bot
    exact EReal.coe_lt_coe_iff.mp (hcoe.symm ▸ hb_lt)
  · have hev : ∀ᶠ p in atTop, (u p : EReal) < b := eventually_lt_of_limsup_lt hb_gt
    refine hev.mono fun p hp => ?_
    have hcoe : (b.toReal : EReal) = b := EReal.coe_toReal hb_top hb_bot
    exact (EReal.coe_lt_coe_iff.mp (hcoe ▸ hp)).le

/-- Asymptotic variance lower bound for `mTerm` (`\label{eq-lem7-1}` of `Supp.tex:608`) under the
repaired hypotheses of Lemma 5 (`lem-7`). -/
theorem lem7_var_m_lower {Ω : ℕ → Type*} [∀ p, MeasurableSpace (Ω p)] {P : ∀ p, Measure (Ω p)}
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1) {Z : ∀ p, Ω p → EuclideanSpace ℝ (Fin p)}
    {μ : ∀ p, EuclideanSpace ℝ (Fin p)} {Sigma : ∀ p, Matrix (Fin p) (Fin p) ℝ}
    (hZ : ∀ p, HasLaw (Z p) (multivariateGaussian (μ p) (Sigma p)) (P p))
    (hSigma : ∀ p, (Sigma p).PosSemidef) (hdiag : ∀ p k, Sigma p k k = 1)
    (hp0_frac : ∃ c0 > 0, ∀ᶠ (p : ℕ) in atTop, c0 * (p : ℝ) ≤ (p0 (μ p) : ℝ))
    (hp1_pos : ∀ᶠ (p : ℕ) in atTop, 0 < p1 (μ p))
    (h_ratio : Filter.limsup (fun p =>
      ((((p0 (μ p) : ℝ) * t) / ((p1 (μ p) : ℝ) * xiBar t (μ p)) : ℝ) : EReal)) atTop < 1)
    (hcond1 : ∀ᶠ (p : ℕ) in atTop, (Cmax t / (phiPdf (zQuantile t) * |zQuantile t|)) *
        (∑ i ∈ H1 (μ p), ∑ j ∈ H0 (μ p),
          if μ p i ∈ Set.Icc (-muRoot t) (muRoot t) then Sigma p i j ^ 2 else 0) ≤
      ∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0)
    (hcond3 : (fun p : ℕ => ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then Sigma p i j ^ 4 else 0)
      =o[atTop] (fun p : ℕ =>
        (∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0) +
          (p0 (μ p) : ℝ))) :
    ∃ c_low > 0, ∀ᶠ (p : ℕ) in atTop,
      c_low * (((∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0) +
          (p0 (μ p) : ℝ)) + Var[fun ω => SCount t (μ p) (Z p ω); P p]) / (p : ℝ) ^ 2 ≤
        Var[fun ω => mTerm t (μ p) (Z p ω); P p] := by
  obtain ⟨c0, hc0, hp0_ev⟩ := hp0_frac
  have hu_nn : ∀ᶠ (p : ℕ) in atTop,
      0 ≤ ((p0 (μ p) : ℝ) * t) / ((p1 (μ p) : ℝ) * xiBar t (μ p)) :=
    hp1_pos.mono fun p hp1 =>
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) ht.1.le)
        (mul_nonneg (Nat.cast_nonneg _) (xiBar_pos ht hp1).le)
  obtain ⟨θ, hθ0, hθ1, hθ_ev⟩ := exists_lt_one_of_limsup_ereal_lt_one hu_nn h_ratio
  set k0 : ℝ := 2 * phiPdf (zQuantile t) ^ 2 * zQuantile t ^ 2
  have hk0_pos : 0 < k0 := by
    have hz_ne : zQuantile t ≠ 0 := (zQuantile_lt_zero ht).ne
    have hφ_pos : 0 < phiPdf (zQuantile t) := phiPdf_pos _
    positivity
  set eps := (1 / 2 : ℝ) * min (t * (1 - t)) ((1 - θ) * k0)
  have heps_pos : 0 < eps := by
    have ht1 : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.mpr ht.2)
    have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
    positivity
  set η : ℝ := eps / (2 * bivariateExpandConst)
  have hη_pos : 0 < η := div_pos heps_pos (mul_pos (by norm_num) bivariateExpandConst_pos)
  have hcond3_ev : ∀ᶠ (p : ℕ) in atTop,
      2 * bivariateExpandConst *
          (∑ i : Fin p, ∑ j : Fin p, if i ≠ j then Sigma p i j ^ 4 else 0) ≤
        eps * ((∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0) +
          (p0 (μ p) : ℝ)) := by
    have hb := hcond3.bound hη_pos
    refine hb.mono fun p hp => ?_
    have h1 : 0 ≤ ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then Sigma p i j ^ 4 else 0 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    have h2 : 0 ≤ (∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0) +
        (p0 (μ p) : ℝ) :=
      add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
        split_ifs <;> positivity) (Nat.cast_nonneg _)
    rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2] at hp
    have hmul := mul_le_mul_of_nonneg_left hp
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) bivariateExpandConst_pos.le)
    calc 2 * bivariateExpandConst *
          (∑ i : Fin p, ∑ j : Fin p, if i ≠ j then Sigma p i j ^ 4 else 0)
        ≤ 2 * bivariateExpandConst * (η *
            ((∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0) +
              (p0 (μ p) : ℝ))) := hmul
      _ = eps *
            ((∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0) +
              (p0 (μ p) : ℝ)) := by
          dsimp only [η]; field_simp [bivariateExpandConst_pos.ne']
  set c_low := min (((1 / 8 : ℝ) * min (t * (1 - t)) ((1 - θ) * k0)) / (1 + θ) ^ 2)
    (c0 ^ 2 * t ^ 2)
  have hc_low_pos : 0 < c_low := by
    have ht1 : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.mpr ht.2)
    have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
    have h1pθ : 0 < 1 + θ := by linarith
    have ht0 : 0 < t := ht.1
    positivity
  refine ⟨c_low, hc_low_pos, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hp0_ev, hp1_pos, hθ_ev, hcond1, hcond3_ev] with
    p hp hp0 hp1 hθ hc1 hc3
  have hden_pos : 0 < (p1 (μ p) : ℝ) * xiBar t (μ p) :=
    mul_pos (Nat.cast_pos.mpr hp1) (xiBar_pos ht hp1)
  have hrat : (p0 (μ p) : ℝ) * t ≤ θ * ((p1 (μ p) : ℝ) * xiBar t (μ p)) :=
    (div_le_iff₀ hden_pos).mp hθ
  exact lem7_var_m_lower_pointwise hp ht hθ0 hθ1 hc0 (hZ p) (hSigma p) (hdiag p) hp0 hp1
    hrat hc1 hc3

/-- Fixed-`p` variance lower bound for `mTerm` without any lower-fraction assumption on `p0 / p`:
retains `(p0 μ)^2 * Var[SCount] / p^4` from `β^2 = (p0 * t / D^2)^2 ≥ p0^2 * t^2 / p^4`, and
holds trivially when `p0 μ = 0`. -/
theorem var_mTerm_lower_unscaled_pointwise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℕ} (hp : 0 < p) {t θ : ℝ} (ht : t ∈ Set.Ioo 0 1) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    {Z : Ω → EuclideanSpace ℝ (Fin p)} {μ : EuclideanSpace ℝ (Fin p)}
    {Sigma : Matrix (Fin p) (Fin p) ℝ} (hZ : HasLaw Z (multivariateGaussian μ Sigma) P)
    (hSigma : Sigma.PosSemidef) (hdiag : ∀ k, Sigma k k = 1) (hp1 : 0 < p1 μ)
    (hratio : (p0 μ : ℝ) * t ≤ θ * ((p1 μ : ℝ) * xiBar t μ))
    (hcond1 : (Cmax t / (phiPdf (zQuantile t) * |zQuantile t|)) *
        (∑ i ∈ H1 μ, ∑ j ∈ H0 μ,
          if μ i ∈ Set.Icc (-muRoot t) (muRoot t) then Sigma i j ^ 2 else 0) ≤
      ∑ i ∈ H0 μ, ∑ j ∈ H0 μ, if i ≠ j then Sigma i j ^ 2 else 0)
    (hcond3 : 2 * bivariateExpandConst *
        (∑ i : Fin p, ∑ j : Fin p, if i ≠ j then Sigma i j ^ 4 else 0) ≤
      ((1 / 2 : ℝ) * min (t * (1 - t))
          ((1 - θ) * (2 * phiPdf (zQuantile t) ^ 2 * zQuantile t ^ 2))) *
        ((∑ i ∈ H0 μ, ∑ j ∈ H0 μ, if i ≠ j then Sigma i j ^ 2 else 0) + (p0 μ : ℝ))) :
    min (((1 / 2 : ℝ) * min (t * (1 - t))
        ((1 - θ) * (2 * phiPdf (zQuantile t) ^ 2 * zQuantile t ^ 2))) / (1 + θ) ^ 2)
        (t ^ 2) *
      ((((∑ i ∈ H0 μ, ∑ j ∈ H0 μ, if i ≠ j then Sigma i j ^ 2 else 0) + (p0 μ : ℝ)) /
          (p : ℝ) ^ 2) +
        (p0 μ : ℝ) ^ 2 * Var[fun ω => SCount t μ (Z ω); P] / (p : ℝ) ^ 4) ≤
      Var[fun ω => mTerm t μ (Z ω); P] := by
  have _ := hθ0
  by_cases hp0_zero : p0 μ = 0
  · have hH0 : H0 μ = ∅ := Finset.card_eq_zero.mp (p0_def μ ▸ hp0_zero)
    simp only [hp0_zero, hH0, Finset.sum_empty, Nat.cast_zero, add_zero, zero_div,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero]
    exact variance_nonneg _ P
  · have _instP : IsProbabilityMeasure P := hZ.isProbabilityMeasure
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    have hp0_pos : (0 : ℝ) < p0 μ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp0_zero)
    have hp1_pos : (0 : ℝ) < p1 μ := Nat.cast_pos.mpr hp1
    have hxi_pos : 0 < xiBar t μ := xiBar_pos ht hp1
    have hxi_lt : xiBar t μ < 1 := xiBar_lt_one ht hp1
    set D : ℝ := (p0 μ : ℝ) * t + (p1 μ : ℝ) * xiBar t μ
    have hD_pos : 0 < D := add_pos (mul_pos hp0_pos ht.1) (mul_pos hp1_pos hxi_pos)
    have hD_le_p : D ≤ (p : ℝ) := by
      have hsum : (p0 μ : ℝ) + (p1 μ : ℝ) = (p : ℝ) := by exact_mod_cast p0_add_p1 μ
      calc D = (p0 μ : ℝ) * t + (p1 μ : ℝ) * xiBar t μ := rfl
        _ ≤ (p0 μ : ℝ) * 1 + (p1 μ : ℝ) * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left ht.2.le (Nat.cast_nonneg _))
              (mul_le_mul_of_nonneg_left hxi_lt.le (Nat.cast_nonneg _))
        _ = (p : ℝ) := by linarith
    have hD_le_θ : D ≤ (1 + θ) * ((p1 μ : ℝ) * xiBar t μ) := by
      calc D = (p0 μ : ℝ) * t + (p1 μ : ℝ) * xiBar t μ := rfl
        _ ≤ θ * ((p1 μ : ℝ) * xiBar t μ) + (p1 μ : ℝ) * xiBar t μ := add_le_add hratio le_rfl
        _ = (1 + θ) * ((p1 μ : ℝ) * xiBar t μ) := by ring
    set α : ℝ := (p1 μ : ℝ) * xiBar t μ / D ^ 2
    set β : ℝ := (p0 μ : ℝ) * t / D ^ 2
    have hα_pos : 0 < α := div_pos (mul_pos hp1_pos hxi_pos) (sq_pos_of_pos hD_pos)
    have hβ_pos : 0 < β := div_pos (mul_pos hp0_pos ht.1) (sq_pos_of_pos hD_pos)
    have hβ_le_θα : β ≤ θ * α := by
      dsimp only [α, β]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hratio (sq_nonneg D)
    have hm_eq : (fun ω => mTerm t μ (Z ω)) =
        fun ω => α * VCount t μ (Z ω) - β * SCount t μ (Z ω) := by
      ext ω
      rw [mTerm_eq_SBar_VBar, expSBar_def, expVBar_def, expRBar_def, VBar_def, SBar_def]
      dsimp only [α, β]
      rw [show (p0 μ : ℝ) * t + (p1 μ : ℝ) * xiBar t μ = D from rfl]
      field_simp [hp_pos.ne', hD_pos.ne']
    have hmem_ind : ∀ j : Fin p, MemLp (fun ω => testInd t (Z ω) j) 2 P :=
      fun j => memLp_testInd hZ.aemeasurable t j 2
    have hmem_V : MemLp (fun ω => VCount t μ (Z ω)) 2 P := by
      have hV_sum : (fun ω => VCount t μ (Z ω)) = ∑ j ∈ H0 μ, fun ω => testInd t (Z ω) j := by
        ext ω; simp [VCount_def]
      rw [hV_sum]
      exact memLp_finsetSum' (H0 μ) fun j _ => hmem_ind j
    have hmem_S : MemLp (fun ω => SCount t μ (Z ω)) 2 P := by
      have hS_sum : (fun ω => SCount t μ (Z ω)) = ∑ j ∈ H1 μ, fun ω => testInd t (Z ω) j := by
        ext ω; simp [SCount_def]
      rw [hS_sum]
      exact memLp_finsetSum' (H1 μ) fun j _ => hmem_ind j
    have hvar_split : Var[fun ω => mTerm t μ (Z ω); P] =
        α ^ 2 * Var[fun ω => VCount t μ (Z ω); P] +
          β ^ 2 * Var[fun ω => SCount t μ (Z ω); P] -
          2 * α * β * cov[fun ω => VCount t μ (Z ω), fun ω => SCount t μ (Z ω); P] := by
      rw [hm_eq, variance_fun_sub (hmem_V.const_mul α) (hmem_S.const_mul β),
        variance_const_mul α, variance_const_mul β,
        covariance_const_mul_left α, covariance_const_mul_right β]
      ring
    set k0 : ℝ := 2 * phiPdf (zQuantile t) ^ 2 * zQuantile t ^ 2
    set S0 : ℝ := ∑ i ∈ H0 μ, ∑ j ∈ H0 μ, if i ≠ j then Sigma i j ^ 2 else 0
    set S4_0 : ℝ := ∑ i ∈ H0 μ, ∑ j ∈ H0 μ, if i ≠ j then Sigma i j ^ 4 else 0
    set S4_10 : ℝ := ∑ i ∈ H1 μ, ∑ j ∈ H0 μ, Sigma i j ^ 4
    set S4_all : ℝ := ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then Sigma i j ^ 4 else 0
    set varV : ℝ := Var[fun ω => VCount t μ (Z ω); P]
    set varS : ℝ := Var[fun ω => SCount t μ (Z ω); P]
    set covVS : ℝ := cov[fun ω => VCount t μ (Z ω), fun ω => SCount t μ (Z ω); P]
    have hk0_pos : 0 < k0 := by
      have hz_ne : zQuantile t ≠ 0 := (zQuantile_lt_zero ht).ne
      have hφ_pos : 0 < phiPdf (zQuantile t) := phiPdf_pos _
      positivity
    have hvarV_lower : (p0 μ : ℝ) * t * (1 - t) + k0 * S0 - bivariateExpandConst * S4_0 ≤ varV :=
      lem7_varV_lower_bound ht hZ hSigma hdiag
    have hcross_cond1 :
        phiPdf (zQuantile t) * |zQuantile t| * Cmax t *
            (∑ i ∈ H1 μ, ∑ j ∈ H0 μ,
              if μ i ∈ Set.Icc (-muRoot t) (muRoot t) then Sigma i j ^ 2 else 0) ≤
          (1 / 2 : ℝ) * k0 * S0 := by
      have hφz_pos : 0 < phiPdf (zQuantile t) * |zQuantile t| :=
        mul_pos (phiPdf_pos _) (abs_pos.mpr (zQuantile_lt_zero ht).ne)
      have hmul := mul_le_mul_of_nonneg_left hcond1
        (sq_nonneg (phiPdf (zQuantile t) * |zQuantile t|))
      have hlhs_eq : (phiPdf (zQuantile t) * |zQuantile t|) ^ 2 *
          (Cmax t / (phiPdf (zQuantile t) * |zQuantile t|)) =
          phiPdf (zQuantile t) * |zQuantile t| * Cmax t := by
        field_simp [hφz_pos.ne']
      have hrhs_eq : (phiPdf (zQuantile t) * |zQuantile t|) ^ 2 = (1 / 2 : ℝ) * k0 := by
        dsimp only [k0]; rw [mul_pow, sq_abs]; ring
      rw [← mul_assoc, hlhs_eq, hrhs_eq] at hmul
      exact hmul
    have hcovVS_upper : covVS ≤ (1 / 2 : ℝ) * k0 * S0 + bivariateExpandConst * S4_10 :=
      (lem7_covVS_upper_bound ht hZ hSigma hdiag).trans (add_le_add hcross_cond1 le_rfl)
    have hS4_split : S4_0 + S4_10 ≤ S4_all := sum_S4_H0_add_H1H0_le μ Sigma
    have hB : 0 ≤ bivariateExpandConst := bivariateExpandConst_pos.le
    have hnn1 : 0 ≤ S4_0 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs <;> positivity
    have hnn2 : 0 ≤ S4_10 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    have h2αβ : 2 * α * β ≤ 2 * α ^ 2 := by
      have hβα : β ≤ α := hβ_le_θα.trans (mul_le_of_le_one_left hα_pos.le hθ1.le)
      nlinarith [hα_pos]
    have hrem_comb :
        α ^ 2 * (bivariateExpandConst * S4_0) + 2 * α * β * (bivariateExpandConst * S4_10) ≤
          α ^ 2 * (2 * bivariateExpandConst * S4_all) := by
      have h1 : α ^ 2 * (bivariateExpandConst * S4_0) ≤
          α ^ 2 * (2 * bivariateExpandConst * S4_0) := by
        have ha1 : α ^ 2 * (bivariateExpandConst * S4_0) =
            1 * (α ^ 2 * (bivariateExpandConst * S4_0)) := (one_mul _).symm
        have ha2 : α ^ 2 * (2 * bivariateExpandConst * S4_0) =
            2 * (α ^ 2 * (bivariateExpandConst * S4_0)) := by ring
        rw [ha1, ha2]
        exact mul_le_mul_of_nonneg_right (by norm_num)
          (mul_nonneg (sq_nonneg α) (mul_nonneg hB hnn1))
      have h2 : 2 * α * β * (bivariateExpandConst * S4_10) ≤
          (2 * α ^ 2) * (bivariateExpandConst * S4_10) :=
        mul_le_mul_of_nonneg_right h2αβ (mul_nonneg hB hnn2)
      calc α ^ 2 * (bivariateExpandConst * S4_0) +
            2 * α * β * (bivariateExpandConst * S4_10)
          ≤ α ^ 2 * (2 * bivariateExpandConst * S4_0) +
              (2 * α ^ 2) * (bivariateExpandConst * S4_10) := add_le_add h1 h2
        _ = α ^ 2 * (2 * bivariateExpandConst * (S4_0 + S4_10)) := by ring
        _ ≤ α ^ 2 * (2 * bivariateExpandConst * S4_all) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hS4_split (by linarith)) (sq_nonneg α)
    set eps0 : ℝ := min (t * (1 - t)) ((1 - θ) * k0)
    have heps0_pos : 0 < eps0 :=
      lt_min (mul_pos ht.1 (sub_pos.mpr ht.2)) (mul_pos (sub_pos.mpr hθ1) hk0_pos)
    have hS0_nn : 0 ≤ S0 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs <;> positivity
    have hmain_V : α ^ 2 * ((1 / 2 : ℝ) * eps0 * (S0 + (p0 μ : ℝ))) ≤
        α ^ 2 * varV - 2 * α * β * covVS := by
      have ha1 := mul_le_mul_of_nonneg_left hvarV_lower (sq_nonneg α)
      have ha2 := mul_le_mul_of_nonneg_left hcovVS_upper (by positivity : 0 ≤ 2 * α * β)
      have h1 : α ^ 2 * ((p0 μ : ℝ) * t * (1 - t) + k0 * S0) -
          2 * α * β * ((1 / 2 : ℝ) * k0 * S0) -
          (α ^ 2 * (bivariateExpandConst * S4_0) + 2 * α * β * (bivariateExpandConst * S4_10)) ≤
          α ^ 2 * varV - 2 * α * β * covVS := by
        linarith
      have hcoef_S0 : α ^ 2 * eps0 * S0 ≤ (α ^ 2 - α * β) * k0 * S0 := by
        have hαβ_θ : (1 - θ) * α ^ 2 ≤ α ^ 2 - α * β := by nlinarith [hα_pos, hβ_le_θα]
        have heps_S0 : eps0 ≤ (1 - θ) * k0 := min_le_right _ _
        calc α ^ 2 * eps0 * S0 ≤ α ^ 2 * ((1 - θ) * k0) * S0 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left heps_S0 (sq_nonneg α)) hS0_nn
          _ = ((1 - θ) * α ^ 2) * k0 * S0 := by ring
          _ ≤ (α ^ 2 - α * β) * k0 * S0 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hαβ_θ hk0_pos.le) hS0_nn
      have hcoef_p0 : α ^ 2 * eps0 * (p0 μ : ℝ) ≤ α ^ 2 * ((p0 μ : ℝ) * t * (1 - t)) := by
        have heps_p0 : eps0 ≤ t * (1 - t) := min_le_left _ _
        calc α ^ 2 * eps0 * (p0 μ : ℝ) ≤ α ^ 2 * (t * (1 - t)) * (p0 μ : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left heps_p0 (sq_nonneg α))
                hp0_pos.le
          _ = α ^ 2 * ((p0 μ : ℝ) * t * (1 - t)) := by ring
      have hlead : α ^ 2 * (eps0 * (S0 + (p0 μ : ℝ))) ≤
          α ^ 2 * ((p0 μ : ℝ) * t * (1 - t) + k0 * S0) -
            2 * α * β * ((1 / 2 : ℝ) * k0 * S0) := by
        calc α ^ 2 * (eps0 * (S0 + (p0 μ : ℝ)))
            = α ^ 2 * eps0 * S0 + α ^ 2 * eps0 * (p0 μ : ℝ) := by ring
          _ ≤ (α ^ 2 - α * β) * k0 * S0 + α ^ 2 * ((p0 μ : ℝ) * t * (1 - t)) :=
              add_le_add hcoef_S0 hcoef_p0
          _ = α ^ 2 * ((p0 μ : ℝ) * t * (1 - t) + k0 * S0) -
                2 * α * β * ((1 / 2 : ℝ) * k0 * S0) := by ring
      have hcond3' : α ^ 2 * (2 * bivariateExpandConst * S4_all) ≤
          α ^ 2 * ((1 / 2 : ℝ) * eps0 * (S0 + (p0 μ : ℝ))) :=
        mul_le_mul_of_nonneg_left hcond3 (sq_nonneg α)
      have hhalf : α ^ 2 * ((1 / 2 : ℝ) * eps0 * (S0 + (p0 μ : ℝ))) =
          α ^ 2 * (eps0 * (S0 + (p0 μ : ℝ))) -
            α ^ 2 * ((1 / 2 : ℝ) * eps0 * (S0 + (p0 μ : ℝ))) := by ring
      rw [hhalf]
      linarith [h1, hlead, hrem_comb, hcond3']
    have hα_lower : 1 / ((1 + θ) * (p : ℝ)) ≤ α := by
      have h1 : 1 / ((1 + θ) * (p : ℝ)) ≤ (p1 μ : ℝ) * xiBar t μ / ((p : ℝ) * D) := by
        have h1pθ : 0 < 1 + θ := by linarith
        rw [div_le_div_iff₀ (mul_pos h1pθ hp_pos) (mul_pos hp_pos hD_pos)]
        calc 1 * ((p : ℝ) * D) = (p : ℝ) * D := one_mul _
          _ ≤ (p : ℝ) * ((1 + θ) * ((p1 μ : ℝ) * xiBar t μ)) :=
              mul_le_mul_of_nonneg_left hD_le_θ hp_pos.le
          _ = (p1 μ : ℝ) * xiBar t μ * ((1 + θ) * (p : ℝ)) := by ring
      refine h1.trans ?_
      dsimp only [α]
      rw [div_le_div_iff₀ (mul_pos hp_pos hD_pos) (sq_pos_of_pos hD_pos)]
      have hD2 : D ^ 2 ≤ (p : ℝ) * D := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right hD_le_p hD_pos.le
      exact mul_le_mul_of_nonneg_left hD2 (mul_nonneg hp1_pos.le hxi_pos.le)
    have hα_sq_lower : 1 / ((1 + θ) ^ 2 * (p : ℝ) ^ 2) ≤ α ^ 2 := by
      have hsq := pow_le_pow_left₀ (div_nonneg zero_le_one (mul_nonneg (by linarith) hp_pos.le))
        hα_lower 2
      simpa [div_pow, mul_pow] using hsq
    have hβ_lower : (p0 μ : ℝ) * t / (p : ℝ) ^ 2 ≤ β :=
      div_le_div_of_nonneg_left (mul_nonneg hp0_pos.le ht.1.le) (sq_pos_of_pos hD_pos)
        (pow_le_pow_left₀ hD_pos.le hD_le_p 2)
    have hβ_sq_lower : (p0 μ : ℝ) ^ 2 * t ^ 2 / (p : ℝ) ^ 4 ≤ β ^ 2 := by
      have hsq := pow_le_pow_left₀
        (div_nonneg (mul_nonneg hp0_pos.le ht.1.le) (sq_nonneg _)) hβ_lower 2
      refine (le_of_eq ?_).trans hsq
      field_simp [hp_pos.ne']
    have hterm1 : (((1 / 2 : ℝ) * eps0) / (1 + θ) ^ 2) *
        ((S0 + (p0 μ : ℝ)) / (p : ℝ) ^ 2) ≤
        α ^ 2 * ((1 / 2 : ℝ) * eps0 * (S0 + (p0 μ : ℝ))) := by
      have h1pθ_ne : 1 + θ ≠ 0 := by linarith
      calc (((1 / 2 : ℝ) * eps0) / (1 + θ) ^ 2) * ((S0 + (p0 μ : ℝ)) / (p : ℝ) ^ 2)
          = (1 / ((1 + θ) ^ 2 * (p : ℝ) ^ 2)) *
              ((1 / 2 : ℝ) * eps0 * (S0 + (p0 μ : ℝ))) := by field_simp [h1pθ_ne, hp_pos.ne']
        _ ≤ α ^ 2 * ((1 / 2 : ℝ) * eps0 * (S0 + (p0 μ : ℝ))) :=
            mul_le_mul_of_nonneg_right hα_sq_lower
              (mul_nonneg (mul_nonneg (by norm_num) heps0_pos.le) (add_nonneg hS0_nn hp0_pos.le))
    have hvarS_nn : 0 ≤ varS := variance_nonneg _ P
    have hterm2 : t ^ 2 * ((p0 μ : ℝ) ^ 2 * varS / (p : ℝ) ^ 4) ≤ β ^ 2 * varS := by
      calc t ^ 2 * ((p0 μ : ℝ) ^ 2 * varS / (p : ℝ) ^ 4)
          = ((p0 μ : ℝ) ^ 2 * t ^ 2 / (p : ℝ) ^ 4) * varS := by ring
        _ ≤ β ^ 2 * varS := mul_le_mul_of_nonneg_right hβ_sq_lower hvarS_nn
    set c_low : ℝ := min (((1 / 2 : ℝ) * eps0) / (1 + θ) ^ 2) (t ^ 2)
    have h_le1 : c_low ≤ ((1 / 2 : ℝ) * eps0) / (1 + θ) ^ 2 := min_le_left _ _
    have h_le2 : c_low ≤ t ^ 2 := min_le_right _ _
    have hcomb : c_low * (((S0 + (p0 μ : ℝ)) / (p : ℝ) ^ 2) +
          (p0 μ : ℝ) ^ 2 * varS / (p : ℝ) ^ 4) ≤
        (((1 / 2 : ℝ) * eps0) / (1 + θ) ^ 2) * ((S0 + (p0 μ : ℝ)) / (p : ℝ) ^ 2) +
          t ^ 2 * ((p0 μ : ℝ) ^ 2 * varS / (p : ℝ) ^ 4) := by
      have hq0_nn : 0 ≤ (S0 + (p0 μ : ℝ)) / (p : ℝ) ^ 2 :=
        div_nonneg (add_nonneg hS0_nn hp0_pos.le) (sq_nonneg _)
      have hqs_nn : 0 ≤ (p0 μ : ℝ) ^ 2 * varS / (p : ℝ) ^ 4 :=
        div_nonneg (mul_nonneg (sq_nonneg _) hvarS_nn) (by positivity)
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right h_le1 hq0_nn)
        (mul_le_mul_of_nonneg_right h_le2 hqs_nn)
    linarith [hcomb, hterm1, hterm2, hmain_V, hvar_split]

/-- Asymptotic variance lower bound for `mTerm` without any lower-fraction assumption on `p0 / p`.
-/
theorem var_mTerm_lower_unscaled {Ω : ℕ → Type*} [∀ p, MeasurableSpace (Ω p)]
    {P : ∀ p, Measure (Ω p)} {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    {Z : ∀ p, Ω p → EuclideanSpace ℝ (Fin p)} {μ : ∀ p, EuclideanSpace ℝ (Fin p)}
    {Sigma : ∀ p, Matrix (Fin p) (Fin p) ℝ}
    (hZ : ∀ p, HasLaw (Z p) (multivariateGaussian (μ p) (Sigma p)) (P p))
    (hSigma : ∀ p, (Sigma p).PosSemidef) (hdiag : ∀ p k, Sigma p k k = 1)
    (hp1_pos : ∀ᶠ (p : ℕ) in atTop, 0 < p1 (μ p))
    (h_ratio : Filter.limsup (fun p =>
      ((((p0 (μ p) : ℝ) * t) / ((p1 (μ p) : ℝ) * xiBar t (μ p)) : ℝ) : EReal)) atTop < 1)
    (hcond1 : ∀ᶠ (p : ℕ) in atTop, (Cmax t / (phiPdf (zQuantile t) * |zQuantile t|)) *
        (∑ i ∈ H1 (μ p), ∑ j ∈ H0 (μ p),
          if μ p i ∈ Set.Icc (-muRoot t) (muRoot t) then Sigma p i j ^ 2 else 0) ≤
      ∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0)
    (hcond3 : (fun p : ℕ => ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then Sigma p i j ^ 4 else 0)
      =o[atTop] (fun p : ℕ =>
        (∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0) +
          (p0 (μ p) : ℝ))) :
    ∃ c_low > 0, ∀ᶠ (p : ℕ) in atTop,
      c_low * ((((∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0) +
            (p0 (μ p) : ℝ)) / (p : ℝ) ^ 2) +
          (p0 (μ p) : ℝ) ^ 2 * Var[fun ω => SCount t (μ p) (Z p ω); P p] / (p : ℝ) ^ 4) ≤
        Var[fun ω => mTerm t (μ p) (Z p ω); P p] := by
  have hu_nn : ∀ᶠ (p : ℕ) in atTop,
      0 ≤ ((p0 (μ p) : ℝ) * t) / ((p1 (μ p) : ℝ) * xiBar t (μ p)) :=
    hp1_pos.mono fun p hp1 =>
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) ht.1.le)
        (mul_nonneg (Nat.cast_nonneg _) (xiBar_pos ht hp1).le)
  obtain ⟨θ, hθ0, hθ1, hθ_ev⟩ := exists_lt_one_of_limsup_ereal_lt_one hu_nn h_ratio
  set k0 : ℝ := 2 * phiPdf (zQuantile t) ^ 2 * zQuantile t ^ 2
  have hk0_pos : 0 < k0 := by
    have hz_ne : zQuantile t ≠ 0 := (zQuantile_lt_zero ht).ne
    have hφ_pos : 0 < phiPdf (zQuantile t) := phiPdf_pos _
    positivity
  set eps := (1 / 2 : ℝ) * min (t * (1 - t)) ((1 - θ) * k0)
  have heps_pos : 0 < eps := by
    have ht1 : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.mpr ht.2)
    have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
    positivity
  set η : ℝ := eps / (2 * bivariateExpandConst)
  have hη_pos : 0 < η := div_pos heps_pos (mul_pos (by norm_num) bivariateExpandConst_pos)
  have hcond3_ev : ∀ᶠ (p : ℕ) in atTop,
      2 * bivariateExpandConst *
          (∑ i : Fin p, ∑ j : Fin p, if i ≠ j then Sigma p i j ^ 4 else 0) ≤
        eps * ((∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0) +
          (p0 (μ p) : ℝ)) := by
    have hb := hcond3.bound hη_pos
    refine hb.mono fun p hp => ?_
    have h1 : 0 ≤ ∑ i : Fin p, ∑ j : Fin p, if i ≠ j then Sigma p i j ^ 4 else 0 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    have h2 : 0 ≤ (∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0) +
        (p0 (μ p) : ℝ) :=
      add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
        split_ifs <;> positivity) (Nat.cast_nonneg _)
    rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2] at hp
    have hmul := mul_le_mul_of_nonneg_left hp
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) bivariateExpandConst_pos.le)
    calc 2 * bivariateExpandConst *
          (∑ i : Fin p, ∑ j : Fin p, if i ≠ j then Sigma p i j ^ 4 else 0)
        ≤ 2 * bivariateExpandConst * (η *
            ((∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0) +
              (p0 (μ p) : ℝ))) := hmul
      _ = eps *
            ((∑ i ∈ H0 (μ p), ∑ j ∈ H0 (μ p), if i ≠ j then Sigma p i j ^ 2 else 0) +
              (p0 (μ p) : ℝ)) := by
          dsimp only [η]; field_simp [bivariateExpandConst_pos.ne']
  set c_low := min (((1 / 2 : ℝ) * min (t * (1 - t)) ((1 - θ) * k0)) / (1 + θ) ^ 2) (t ^ 2)
  have hc_low_pos : 0 < c_low := by
    have ht1 : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.mpr ht.2)
    have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
    have h1pθ : 0 < 1 + θ := by linarith
    have ht0 : 0 < t := ht.1
    positivity
  refine ⟨c_low, hc_low_pos, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hp1_pos, hθ_ev, hcond1, hcond3_ev] with
    p hp hp1 hθ hc1 hc3
  have hden_pos : 0 < (p1 (μ p) : ℝ) * xiBar t (μ p) :=
    mul_pos (Nat.cast_pos.mpr hp1) (xiBar_pos ht hp1)
  have hrat : (p0 (μ p) : ℝ) * t ≤ θ * ((p1 (μ p) : ℝ) * xiBar t (μ p)) :=
    (div_le_iff₀ hden_pos).mp hθ
  exact var_mTerm_lower_unscaled_pointwise hp ht hθ0 hθ1 (hZ p) (hSigma p) (hdiag p) hp1
    hrat hc1 hc3

end VarianceLowerBounds

end Papers.arxiv_2207_00926

end
