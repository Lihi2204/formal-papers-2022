module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian-Feng Cai, Jae Kyu Choi, Jianbin Yang,
   "Approximation Theory of Wavelet Frame Based Image Restoration", arXiv:2208.10416v1,
   https://arxiv.org/abs/2208.10416, DOI: https://doi.org/10.1016/j.acha.2024.101712. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2208_10416.Defs
public import Papers.arxiv_2208_10416.WaveletTransform
public import Papers.arxiv_2208_10416.ProbabilityBounds
public import Papers.arxiv_2208_10416.SensingOperators
public import Papers.arxiv_2208_10416.BSplineFrame
public import Papers.arxiv_2208_10416.TVQuantizationAndCovering

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Discrete Wavelet Frame Restoration: Existence, Full-Observation Stability, and Rate Bounds

Existence of minimizers to the wavelet frame analysis model,
deterministic full-observation stability and uniqueness ($\rho = 1$, $\eta = 0$), the general
high-probability discrete $\ell_2$ restoration error bound (`Theorem 2.4`), its noise-free dyadic
specialization (`Eq. (2.25)`), and a joint non-vacuity witness
on an intended-domain $2^J \times 2^J$ tensor-product B-spline image restoration problem for
Jian-Feng Cai, Jae Kyu Choi, and Jianbin Yang, *Approximation Theory of Wavelet Frame Based Image
Restoration* (`arXiv:2208.10416v1`), proved under standard Lean axioms.

## Main declarations

* `exists_waveletFrameMinimizer`: existence of a minimizer in `FeasibleSet A Λ g M η` when the
  feasible set is nonempty and $0 \le M$.
* `full_observation_error_le`, `full_observation_eq_of_eta_zero`: deterministic $\rho = 1$
  stability $4 \sigma_{\min}^{-2}(\mathbf{A}) \eta^2$ and uniqueness when $\eta = 0$.
* `theorem2_discrete_error`, `theorem2_discrete_error_exact`: high-probability discrete $\ell_2$
  restoration error bound for tensor-product B-spline wavelet frame restoration (`Theorem 2.4`),
  both parameterized by $a \ge \max\{1, 2 M^{-1} - 1\}$ and with the exact unmodified constant
  existentially quantifying $a \ge 1$ independently of $|\boldsymbol{\Omega}|, L, \rho, \eta$.
* `theorem2_discrete_error_paper_const`: specialization recovering the exact paper constant when
  $1 \le M$ and $1 \le C_{\mathbf{W}} C_{\mathbf{f}}$.
* `theorem2_discrete_error_noiseFree_dyadic`, `theorem2_discrete_error_noiseFree_dyadic_exact`:
  noise-free ($\eta = 0$) dyadic ($N = 2^J$) specializations (`Eq. (2.25)`).
* `theorem2_nonvacuous_witness`: joint satisfiability witness verifying all hypotheses of
  `theorem2_discrete_error` on a concrete non-trivial image, matrix, and B-spline framelet setup.
-/

public section

open Finset
open scoped ENNReal

namespace Papers.arxiv_2208_10416

/-! ### 1. Existence of Variational Minimizers and Full-Observation Stability -/

private lemma continuous_sum_aux {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    rw [funext fun _ ↦ Finset.sum_insert hi]
    exact (hf i (mem_insert_self i s)).add (ih fun j hj ↦ hf j (mem_insert_of_mem hj))

private lemma continuous_weightedWaveletL1Norm {r N : ℕ} (a : BandIdx r → Filter2D) (L : ℕ)
    (lam : ℕ → BandIdx r → Grid N → ℝ) :
    Continuous (weightedWaveletL1Norm a L lam) := by
  simp_rw [funext (weightedWaveletL1Norm_def a L lam)]
  refine continuous_sum_aux Finset.univ fun k _ ↦
    continuous_sum_aux (Finset.range L) fun l _ ↦
      continuous_sum_aux _ fun α _ ↦ continuous_const.mul ?_
  refine Continuous.abs ?_
  simp_rw [funext (waveletAnalysis_def a l α)]
  simp_rw [pconv_def]
  exact continuous_sum_aux Finset.univ fun n _ ↦ continuous_const.mul (continuous_apply n)

private lemma isCompact_feasibleSet {N : ℕ} (A : Matrix (Grid N) (Grid N) ℝ)
    (Λ : Finset (Grid N)) (g : Grid N → ℝ) (M η : ℝ) :
    IsCompact (FeasibleSet A Λ g M η) := by
  have hbox : IsCompact {u : Grid N → ℝ | ∀ k : Grid N, u k ∈ Set.Icc 0 M} := by
    simpa [Set.pi] using isCompact_univ_pi fun _ : Grid N ↦ isCompact_Icc
  have hcont : Continuous fun u : Grid N → ℝ ↦
      (∑ k ∈ Λ, (A.mulVec u k - g k) ^ 2) / (Λ.card : ℝ) := by
    refine (continuous_sum_aux Λ fun k _ ↦ ?_).div_const _
    refine Continuous.pow ?_ 2
    refine Continuous.sub ?_ continuous_const
    simp_rw [Matrix.mulVec, dotProduct]
    exact continuous_sum_aux Finset.univ fun n _ ↦ continuous_const.mul (continuous_apply n)
  have hclosed : IsClosed {u : Grid N → ℝ |
      (∑ k ∈ Λ, (A.mulVec u k - g k) ^ 2) / (Λ.card : ℝ) ≤ η ^ 2} :=
    isClosed_le hcont continuous_const
  rw [show FeasibleSet A Λ g M η =
      {u : Grid N → ℝ | ∀ k : Grid N, u k ∈ Set.Icc 0 M} ∩
      {u : Grid N → ℝ | (∑ k ∈ Λ, (A.mulVec u k - g k) ^ 2) / (Λ.card : ℝ) ≤ η ^ 2} by
    ext u; simp [mem_feasibleSet_iff]]
  exact hbox.inter_right hclosed

/-- Existence of at least one minimizer $\mathbf{u}^{\boldsymbol{\Lambda}}$ to the weighted
$\ell_1$ wavelet frame restoration problem whenever `FeasibleSet A Λ g M η` is nonempty. -/
theorem exists_waveletFrameMinimizer {r N : ℕ} (a : BandIdx r → Filter2D) (L : ℕ)
    (lam : ℕ → BandIdx r → Grid N → ℝ) (A : Matrix (Grid N) (Grid N) ℝ)
    (Λ : Finset (Grid N)) (g : Grid N → ℝ) (M η : ℝ)
    (hne : (FeasibleSet A Λ g M η).Nonempty) :
    ∃ uStar : Grid N → ℝ, IsWaveletFrameMinimizer a L lam A Λ g M η uStar := by
  obtain ⟨uStar, huStar_mem, huStar_min⟩ := (isCompact_feasibleSet A Λ g M η).exists_isMinOn hne
    (continuous_weightedWaveletL1Norm a L lam).continuousOn
  exact ⟨uStar, isWaveletFrameMinimizer_iff.mpr ⟨huStar_mem, fun u hu ↦ huStar_min hu⟩⟩

/-- When $\rho = 1$ (full observation $\boldsymbol{\Lambda} = \boldsymbol{\Omega}$) and
$\mathbf{f}, \mathbf{u} \in \mathrm{FeasibleSet}(\mathbf{A}, \boldsymbol{\Omega}, \mathbf{g}, M,
\eta)$ with $\sigma_{\min} \le \sigma_{\min}(\mathbf{A})$, the discrete $\ell_2$ error
satisfies $\frac{1}{|\boldsymbol{\Omega}|}\|\mathbf{u}-\mathbf{f}\|_{\ell_2(\boldsymbol{\Omega})}^2
\le 4 \sigma_{\min}^{-2} \eta^2$. -/
theorem full_observation_error_le {N : ℕ} (hN : 1 ≤ N) {A : Matrix (Grid N) (Grid N) ℝ}
    {g f u : Grid N → ℝ} {M η σMin : ℝ} (hσ_pos : 0 < σMin)
    (hσ_le : σMin ≤ matMinSingularValue A)
    (hf : f ∈ FeasibleSet A Finset.univ g M η)
    (hu : u ∈ FeasibleSet A Finset.univ g M η) :
    gridL2NormSq (u - f) / (N ^ 2 : ℝ) ≤ 4 * σMin ^ (-2 : ℤ) * η ^ 2 := by
  have hf_mse : (∑ k : Grid N, (A.mulVec f k - g k) ^ 2) / (N ^ 2 : ℝ) ≤ η ^ 2 := by
    have h := (mem_feasibleSet_iff.mp hf).2
    simpa only [Finset.card_univ, card_grid, Nat.cast_pow] using h
  have hu_mse : (∑ k : Grid N, (A.mulVec u k - g k) ^ 2) / (N ^ 2 : ℝ) ≤ η ^ 2 := by
    have h := (mem_feasibleSet_iff.mp hu).2
    simpa only [Finset.card_univ, card_grid, Nat.cast_pow] using h
  have hcoerc : σMin ^ 2 * gridL2NormSq (u - f) ≤ gridL2NormSq (A.mulVec u - A.mulVec f) :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hσ_pos.le hσ_le 2)
      (gridL2NormSq_nonneg _)).trans
      ((sq_matMinSingularValue_mul_gridL2NormSq_le A (u - f)).trans_eq
        (by rw [Matrix.mulVec_sub]))
  have htri : gridL2NormSq (A.mulVec u - A.mulVec f) ≤
      2 * (∑ k : Grid N, (A.mulVec u k - g k) ^ 2) +
        2 * (∑ k : Grid N, (A.mulVec f k - g k) ^ 2) := by
    rw [gridL2NormSq_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hsq : ((A.mulVec u - A.mulVec f) k : ℝ) ^ 2 =
        ((A.mulVec u k - g k) - (A.mulVec f k - g k)) ^ 2 := by
      simp only [Pi.sub_apply]; ring
    rw [hsq]
    nlinarith [sq_nonneg ((A.mulVec u k - g k) + (A.mulVec f k - g k))]
  have hN2 : (0 : ℝ) < (N ^ 2 : ℝ) := by
    have : 0 < N := hN
    positivity
  have hdiv : gridL2NormSq (A.mulVec u - A.mulVec f) / (N ^ 2 : ℝ) ≤ 4 * η ^ 2 := by
    calc gridL2NormSq (A.mulVec u - A.mulVec f) / (N ^ 2 : ℝ)
      _ ≤ (2 * (∑ k : Grid N, (A.mulVec u k - g k) ^ 2) +
            2 * (∑ k : Grid N, (A.mulVec f k - g k) ^ 2)) / (N ^ 2 : ℝ) :=
          div_le_div_of_nonneg_right htri hN2.le
      _ = 2 * ((∑ k : Grid N, (A.mulVec u k - g k) ^ 2) / (N ^ 2 : ℝ)) +
            2 * ((∑ k : Grid N, (A.mulVec f k - g k) ^ 2) / (N ^ 2 : ℝ)) := by ring
      _ ≤ 2 * η ^ 2 + 2 * η ^ 2 := by linarith
      _ = 4 * η ^ 2 := by ring
  calc gridL2NormSq (u - f) / (N ^ 2 : ℝ)
    _ ≤ (gridL2NormSq (A.mulVec u - A.mulVec f) / σMin ^ 2) / (N ^ 2 : ℝ) := by
        refine div_le_div_of_nonneg_right ((le_div_iff₀ (sq_pos_of_pos hσ_pos)).mpr ?_) hN2.le
        linarith
    _ = (gridL2NormSq (A.mulVec u - A.mulVec f) / (N ^ 2 : ℝ)) / σMin ^ 2 := by ring
    _ ≤ (4 * η ^ 2) / σMin ^ 2 := div_le_div_of_nonneg_right hdiv (sq_nonneg σMin)
    _ = 4 * σMin ^ (-2 : ℤ) * η ^ 2 := by
        rw [zpow_neg, zpow_two]; ring

/-- In the noise-free full-observation regime ($\rho = 1$, $\eta = 0$), $\mathbf{f}$ is the
unique feasible element and hence the unique solution to the restoration problem. -/
theorem full_observation_eq_of_eta_zero {N : ℕ} (hN : 1 ≤ N) {A : Matrix (Grid N) (Grid N) ℝ}
    {g f u : Grid N → ℝ} {M σMin : ℝ} (hσ_pos : 0 < σMin)
    (hσ_le : σMin ≤ matMinSingularValue A)
    (hf : f ∈ FeasibleSet A Finset.univ g M 0)
    (hu : u ∈ FeasibleSet A Finset.univ g M 0) : u = f := by
  have herr := full_observation_error_le hN hσ_pos hσ_le hf hu
  rw [zero_pow two_ne_zero, mul_zero] at herr
  have hN2 : (0 : ℝ) < (N ^ 2 : ℝ) := by
    have : 0 < N := hN
    positivity
  have h0 : gridL2NormSq (u - f) = 0 :=
    le_antisymm ((div_le_iff₀ hN2).mp (by simpa using herr) |>.trans_eq (zero_mul _))
      (gridL2NormSq_nonneg _)
  rw [gridL2NormSq_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at h0
  ext k
  have hk := sq_eq_zero_iff.mp (h0 k (Finset.mem_univ k))
  exact sub_eq_zero.mp hk

/-! ### 2. High-Probability Discrete Restoration Error Bound -/

/-- General high-probability discrete $\ell_2$ restoration error bound: for a tensor-product
B-spline wavelet frame transform of order
$r \ge 1$ with $L \ge 1$ decomposition levels under assumptions `A1` and `A2` with $-1 \le \beta$
and $\|\boldsymbol{\lambda} \cdot \mathbf{W}\mathbf{f}\|_1 \le C_{\mathbf{f}}
|\boldsymbol{\Omega}|^{1/2}$, every family of minimizers $\mathbf{u}^{\boldsymbol{\Lambda}}$
satisfies $\frac{1}{|\boldsymbol{\Omega}|}\|\mathbf{u}^{\boldsymbol{\Lambda}} - \mathbf{f}
\|_{\ell_2(\boldsymbol{\Omega})}^2 \le \widetilde{c}\,\rho^{-1/2}
|\boldsymbol{\Omega}|^{-\min\{1+\beta, 1\}/4} (\log_2 |\boldsymbol{\Omega}|)^{3/2} +
\frac{16}{3}\sigma_{\min}^{-2}\eta^2$ with probability at least $1 - |\boldsymbol{\Omega}|^{-1}$
over uniformly chosen $m$-element observation subsets $\boldsymbol{\Lambda} \subseteq
\boldsymbol{\Omega}$, for every fixed $a \ge \max\{1, 2 M^{-1} - 1\}$. -/
theorem theorem2_discrete_error {r_ord N m L : ℕ} (hN : 2 ≤ N) (hm1 : 1 ≤ m) (hm2 : m ≤ N ^ 2)
    (hr_ord : 1 ≤ r_ord) (hL : 1 ≤ L) {a β Cf M σMin CInf η : ℝ}
    (ha : theorem2MinExponent M ≤ a) (hβ : -1 ≤ β) (hM : 0 < M) (hCf : 0 ≤ Cf)
    {A : Matrix (Grid N) (Grid N) ℝ} (hA1 : AssumptionA1 A σMin CInf)
    {lam : ℕ → BandIdx r_ord → Grid N → ℝ} {Υ : ℕ → BandIdx r_ord → Grid N → ℕ}
    (hA2 : AssumptionA2 L β lam Υ) {f : Grid N → ℝ} {g uStar : Finset (Grid N) → Grid N → ℝ}
    (hf_feas : ∀ Λ ∈ (Finset.univ : Finset (Grid N)).powersetCard m,
      f ∈ FeasibleSet A Λ (g Λ) M η)
    (hf_wav : weightedWaveletL1Norm (bsplineMask2D r_ord) L lam f ≤ Cf * (N : ℝ))
    (huStar : ∀ Λ ∈ (Finset.univ : Finset (Grid N)).powersetCard m,
      IsWaveletFrameMinimizer (bsplineMask2D r_ord) L lam A Λ (g Λ) M η (uStar Λ)) :
    1 - (N ^ 2 : ℝ)⁻¹ ≤ uniformSubsetProb N m (fun Λ ↦
      gridL2NormSq (uStar Λ - f) / (N ^ 2 : ℝ) ≤
        theorem2Const a β (bsplineTVConst r_ord) Cf M σMin CInf *
            ((m : ℝ) / (N ^ 2 : ℝ)) ^ (-(1 / 2 : ℝ)) *
          (N ^ 2 : ℝ) ^ (-min (1 + β) 1 / 4) * (Real.logb 2 (N ^ 2 : ℝ)) ^ (3 / 2 : ℝ) +
        (16 / 3 : ℝ) * σMin ^ (-2 : ℤ) * η ^ 2) := by
  obtain ⟨Λ₀, hΛ₀⟩ : ((Finset.univ : Finset (Grid N)).powersetCard m).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa [sq] using hm2)
  have hf_box : ∀ k : Grid N, f k ∈ Set.Icc 0 M := (mem_feasibleSet_iff.mp (hf_feas Λ₀ hΛ₀)).1
  set S : Set (Grid N → ℝ) :=
    {u | weightedWaveletL1Norm (bsplineMask2D r_ord) L lam u ≤
      weightedWaveletL1Norm (bsplineMask2D r_ord) L lam f ∧ ∀ k : Grid N, u k ∈ Set.Icc 0 M}
  obtain ⟨ε, hε_pos, hcov_tail, hε_bound⟩ :=
    exists_coveringNum_mul_exp_le_inv_grid hN hm1 hr_ord hL ha hβ hM hCf hA1 hA2 hf_box hf_wav
      (S := S) rfl
  have hth1 := theorem1_prob_bound_of_mem_set (N := N) (m := m) (by omega) hm1 hm2 hA1 hM hε_pos
    hf_feas (fun Λ hΛ ↦ (isWaveletFrameMinimizer_iff.mp (huStar Λ hΛ)).1)
    (fun _ hu ↦ hu.2) (fun Λ hΛ ↦ ⟨(isWaveletFrameMinimizer_iff.mp (huStar Λ hΛ)).2 f
      (hf_feas Λ hΛ), (mem_feasibleSet_iff.mp
        (isWaveletFrameMinimizer_iff.mp (huStar Λ hΛ)).1).1⟩) (S := S)
  refine le_trans (by linarith) (hth1.trans (uniformSubsetProb_mono fun Λ _ hbound ↦ ?_))
  linarith

/-- Specialization of the high-probability discrete restoration error bound when $1 \le M$ and
$1 \le C_{\mathbf{W}} C_{\mathbf{f}}$, where $a \ge 1$ suffices and the constant matches the paper's
unmodified $\widetilde{c}$. -/
theorem theorem2_discrete_error_paper_const {r_ord N m L : ℕ} (hN : 2 ≤ N) (hm1 : 1 ≤ m)
    (hm2 : m ≤ N ^ 2) (hr_ord : 1 ≤ r_ord) (hL : 1 ≤ L) {a β Cf M σMin CInf η : ℝ}
    (ha : 1 ≤ a) (hβ : -1 ≤ β) (hM : 1 ≤ M) (hCWf : 1 ≤ bsplineTVConst r_ord * Cf)
    {A : Matrix (Grid N) (Grid N) ℝ} (hA1 : AssumptionA1 A σMin CInf)
    {lam : ℕ → BandIdx r_ord → Grid N → ℝ} {Υ : ℕ → BandIdx r_ord → Grid N → ℕ}
    (hA2 : AssumptionA2 L β lam Υ) {f : Grid N → ℝ} {g uStar : Finset (Grid N) → Grid N → ℝ}
    (hf_feas : ∀ Λ ∈ (Finset.univ : Finset (Grid N)).powersetCard m,
      f ∈ FeasibleSet A Λ (g Λ) M η)
    (hf_wav : weightedWaveletL1Norm (bsplineMask2D r_ord) L lam f ≤ Cf * (N : ℝ))
    (huStar : ∀ Λ ∈ (Finset.univ : Finset (Grid N)).powersetCard m,
      IsWaveletFrameMinimizer (bsplineMask2D r_ord) L lam A Λ (g Λ) M η (uStar Λ)) :
    1 - (N ^ 2 : ℝ)⁻¹ ≤ uniformSubsetProb N m (fun Λ ↦
      gridL2NormSq (uStar Λ - f) / (N ^ 2 : ℝ) ≤
        ((64 * CInf ^ 2 * M ^ 2 / (3 * σMin ^ 2)) *
            (4 + 3 * Real.sqrt (5 * (4 * a + max (1 - β) 1) *
              (bsplineTVConst r_ord * Cf) * (1 + bsplineTVConst r_ord * Cf)))) *
            ((m : ℝ) / (N ^ 2 : ℝ)) ^ (-(1 / 2 : ℝ)) *
          (N ^ 2 : ℝ) ^ (-min (1 + β) 1 / 4) * (Real.logb 2 (N ^ 2 : ℝ)) ^ (3 / 2 : ℝ) +
        (16 / 3 : ℝ) * σMin ^ (-2 : ℤ) * η ^ 2) := by
  have ha_min : theorem2MinExponent M ≤ a := by rwa [theorem2MinExponent_eq_one_of_one_le hM]
  have hM_pos : 0 < M := by linarith
  have hCW_pos : 0 < bsplineTVConst r_ord := by linarith [one_le_bsplineTVConst hr_ord]
  have hCf_nn : 0 ≤ Cf := by nlinarith
  have hraw := theorem2_discrete_error hN hm1 hm2 hr_ord hL ha_min hβ hM_pos hCf_nn hA1 hA2
    hf_feas hf_wav huStar
  simp_rw [theorem2Const_eq_paper_of_one_le hCWf, mul_assoc] at hraw ⊢
  exact hraw

private lemma assumptionA1_pos_and_le {N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Grid N) (Grid N) ℝ} {σMin CInf : ℝ} (hA1 : AssumptionA1 A σMin CInf) :
    0 < σMin ∧ 0 < CInf ∧ σMin ≤ CInf := by
  obtain ⟨hσ, hσ_le, hCInf_ge⟩ := (assumptionA1_iff A σMin CInf).mp hA1
  let u₁ : Grid N → ℝ := fun _ ↦ 1
  have hu₁_l2 : gridL2NormSq u₁ = (N ^ 2 : ℝ) := by
    rw [gridL2NormSq_def]; simp [u₁, sq]
  have hu₁_linf : gridLinfNorm u₁ ≤ 1 :=
    (gridLinfNorm_le_iff zero_le_one u₁).mpr fun _ ↦ by norm_num [u₁]
  have hcoerc : σMin ^ 2 * (N ^ 2 : ℝ) ≤ gridL2NormSq (A.mulVec u₁) := by
    rw [← hu₁_l2]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hσ.le hσ_le 2)
      (gridL2NormSq_nonneg _)).trans (sq_matMinSingularValue_mul_gridL2NormSq_le A u₁)
  have hlinf_Au : gridLinfNorm (A.mulVec u₁) ≤ CInf :=
    (gridLinfNorm_mulVec_le A u₁).trans
      ((mul_le_of_le_one_right (matLinfOpNorm_nonneg A) hu₁_linf).trans hCInf_ge)
  have hAu_l2 : gridL2NormSq (A.mulVec u₁) ≤ (N ^ 2 : ℝ) * CInf ^ 2 := by
    rw [gridL2NormSq_def]
    calc (∑ k : Grid N, (A.mulVec u₁) k ^ 2)
        ≤ ∑ _k : Grid N, gridLinfNorm (A.mulVec u₁) ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_gridLinfNorm _ k) 2
      _ = (N ^ 2 : ℝ) * gridLinfNorm (A.mulVec u₁) ^ 2 := by simp [sq]
      _ ≤ (N ^ 2 : ℝ) * CInf ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (gridLinfNorm_nonneg _) hlinf_Au 2)
            (by positivity)
  have hN2_pos : (0 : ℝ) < (N ^ 2 : ℝ) := by
    have : 0 < N := hN
    positivity
  have hCInf_pos : 0 < CInf := by
    by_contra! hle
    have h0 : gridLinfNorm (A.mulVec u₁) = 0 :=
      le_antisymm (hlinf_Au.trans hle) (gridLinfNorm_nonneg _)
    have hAu0 : gridL2NormSq (A.mulVec u₁) ≤ 0 := by
      have hsub : gridL2NormSq (A.mulVec u₁) ≤ (N ^ 2 : ℝ) * gridLinfNorm (A.mulVec u₁) ^ 2 := by
        rw [gridL2NormSq_def]
        calc (∑ k : Grid N, (A.mulVec u₁) k ^ 2)
            ≤ ∑ _k : Grid N, gridLinfNorm (A.mulVec u₁) ^ 2 := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_gridLinfNorm _ k) 2
          _ = (N ^ 2 : ℝ) * gridLinfNorm (A.mulVec u₁) ^ 2 := by simp [sq]
      simpa [h0] using hsub
    have hpos : 0 < σMin ^ 2 * (N ^ 2 : ℝ) := by positivity
    linarith
  have hsq_le : σMin ^ 2 ≤ CInf ^ 2 :=
    le_of_mul_le_mul_left
      ((by ring : (N ^ 2 : ℝ) * σMin ^ 2 = σMin ^ 2 * (N ^ 2 : ℝ)).trans_le
        (hcoerc.trans hAu_l2))
      hN2_pos
  have hle : σMin ≤ CInf := (abs_le_of_sq_le_sq' hsq_le hCInf_pos.le).2
  exact ⟨hσ, hCInf_pos, hle⟩

/-- Exact unmodified `Theorem 2.4` statement (`Eq. (2.22)`): for every $r_{\mathrm{ord}} \ge 1$,
$M > 0$, and $C_{\mathbf{f}} \ge 0$, there exists a fixed $a \ge 1$ independent of
$|\boldsymbol{\Omega}|, L, \rho, \eta, \beta, \mathbf{A}, \mathbf{f}, \mathbf{g},
\mathbf{u}^{\boldsymbol{\Lambda}}$ such that the high-probability discrete $\ell_2$ restoration
bound holds with the exact unmodified prefactor
$\widetilde{c} = \frac{64 C_\infty^2 M^2}{3 \sigma_{\min}^2}
\bigl[4 + 3\sqrt{5(4a + \max\{1-\beta, 1\}) C_{\mathbf{W}} C_{\mathbf{f}}
(1 + C_{\mathbf{W}} C_{\mathbf{f}})}\bigr]$. -/
theorem theorem2_discrete_error_exact {r_ord : ℕ} (hr_ord : 1 ≤ r_ord) {Cf M : ℝ}
    (hM : 0 < M) (hCf : 0 ≤ Cf) :
    ∃ a : ℝ, 1 ≤ a ∧
      ∀ {N m L : ℕ}, 2 ≤ N → 1 ≤ m → m ≤ N ^ 2 → 1 ≤ L →
        ∀ {β σMin CInf η : ℝ}, -1 ≤ β →
        ∀ {A : Matrix (Grid N) (Grid N) ℝ}, AssumptionA1 A σMin CInf →
        ∀ {lam : ℕ → BandIdx r_ord → Grid N → ℝ} {Υ : ℕ → BandIdx r_ord → Grid N → ℕ},
          AssumptionA2 L β lam Υ →
        ∀ {f : Grid N → ℝ} {g uStar : Finset (Grid N) → Grid N → ℝ},
          (∀ Λ ∈ (Finset.univ : Finset (Grid N)).powersetCard m,
            f ∈ FeasibleSet A Λ (g Λ) M η) →
          weightedWaveletL1Norm (bsplineMask2D r_ord) L lam f ≤ Cf * (N : ℝ) →
          (∀ Λ ∈ (Finset.univ : Finset (Grid N)).powersetCard m,
            IsWaveletFrameMinimizer (bsplineMask2D r_ord) L lam A Λ (g Λ) M η (uStar Λ)) →
        1 - (N ^ 2 : ℝ)⁻¹ ≤ uniformSubsetProb N m (fun Λ ↦
          gridL2NormSq (uStar Λ - f) / (N ^ 2 : ℝ) ≤
            ((64 * CInf ^ 2 * M ^ 2 / (3 * σMin ^ 2)) *
                (4 + 3 * Real.sqrt (5 * (4 * a + max (1 - β) 1) *
                  (bsplineTVConst r_ord * Cf) * (1 + bsplineTVConst r_ord * Cf)))) *
                ((m : ℝ) / (N ^ 2 : ℝ)) ^ (-(1 / 2 : ℝ)) *
              (N ^ 2 : ℝ) ^ (-min (1 + β) 1 / 4) * (Real.logb 2 (N ^ 2 : ℝ)) ^ (3 / 2 : ℝ) +
            (16 / 3 : ℝ) * σMin ^ (-2 : ℤ) * η ^ 2) := by
  rcases eq_or_lt_of_le hCf with rfl | hCf_pos
  · refine ⟨1, le_rfl, ?_⟩
    intro N m L hN hm1 hm2 hL β σMin CInf η hβ A hA1 lam Υ hA2 f g uStar hf_feas hf_wav huStar
    obtain ⟨hσ, hCInf, _⟩ := assumptionA1_pos_and_le (by omega) hA1
    have hCW_pos : 0 < bsplineTVConst r_ord :=
      lt_of_lt_of_le zero_lt_one (one_le_bsplineTVConst hr_ord)
    let E : ℝ := ((m : ℝ) / (N ^ 2 : ℝ)) ^ (-(1 / 2 : ℝ)) *
      (N ^ 2 : ℝ) ^ (-min (1 + β) 1 / 4) * (Real.logb 2 (N ^ 2 : ℝ)) ^ (3 / 2 : ℝ)
    have hN2_ge4 : (4 : ℝ) ≤ (N ^ 2 : ℝ) := by exact_mod_cast (show 4 ≤ N ^ 2 by nlinarith)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hlogb_ge2 : 2 ≤ Real.logb 2 (N ^ 2 : ℝ) :=
      (Real.logb_rpow zero_lt_two (by norm_num)).symm.trans_le
        (Real.logb_le_logb_of_le one_lt_two (by positivity) (by norm_num; exact hN2_ge4))
    have hE_pos : 0 < E := by dsimp [E]; positivity
    let ε : ℝ := (256 * CInf ^ 2 * M ^ 2 / (3 * σMin ^ 2)) * E
    have hε_pos : 0 < ε := by dsimp [ε]; positivity
    have hth1 := theorem1_prob_bound (r := r_ord) (N := N) (m := m) (by omega) hm1 hm2 hA1 hM
      hε_pos hf_feas huStar
    let S : Set (Grid N → ℝ) := HypothesisSpaceNoData (bsplineMask2D r_ord) L lam f M
    let r₁ : ℝ := σMin ^ 2 * ε / (12 * CInf ^ 2 * M)
    have hr₁_pos : 0 < r₁ := by dsimp [r₁]; positivity
    have hr₁_eq : r₁ = (64 / 9 : ℝ) * M * E := by
      dsimp [r₁, ε]; field_simp [hσ.ne', hCInf.ne', hM.ne']; ring
    have hexp_eq : 3 * (m : ℝ) * σMin ^ 2 * ε / (256 * CInf ^ 2 * M ^ 2) = (m : ℝ) * E := by
      dsimp [ε]; field_simp [hσ.ne', hCInf.ne', hM.ne']
    have hS_sub : S ⊆ RelaxedHypothesisSpace 0 M := by
      have hsub1 : S ⊆ {u : Grid N → ℝ |
          weightedWaveletL1Norm (bsplineMask2D r_ord) L lam u ≤
            weightedWaveletL1Norm (bsplineMask2D r_ord) L lam f ∧
          ∀ k : Grid N, u k ∈ Set.Icc 0 M} := fun u hu ↦ by
        rw [mem_hypothesisSpaceNoData_iff] at hu; exact hu
      have hsub2 := subset_relaxedHypothesisSpace_of_tv_le (by omega : 1 ≤ N) hM.le hCW_pos.le
        (lemma1_discreteTV_le_waveletL1Norm hr_ord hL) hA2 hf_wav
      simpa using hsub1.trans hsub2
    have hcov_nat := coveringNum_subset_relaxedHypothesisSpace_le_pow (by omega : 1 ≤ N) le_rfl
      hM.le hr₁_pos hS_sub
    have hcov_nat' : coveringNum S r₁ ≤ 2 * ⌈2 * M / r₁⌉₊ + 1 := by
      simpa using hcov_nat
    have hcov_enn : (coveringNum S r₁ : ℝ≥0∞) ≤ ((2 * ⌈2 * M / r₁⌉₊ + 1 : ℕ) : ℝ≥0∞) :=
      (ENat.toENNReal_le.mpr hcov_nat').trans_eq (ENat.toENNReal_coe _)
    have hcov_real : (coveringNum S r₁ : ℝ≥0∞).toReal ≤ 4 * M / r₁ + 3 := by
      have h1 : (coveringNum S r₁ : ℝ≥0∞).toReal ≤ ((2 * ⌈2 * M / r₁⌉₊ + 1 : ℕ) : ℝ) :=
        (ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hcov_enn).trans_eq
          (ENNReal.toReal_natCast _)
      have hceil : (⌈2 * M / r₁⌉₊ : ℝ) < 2 * M / r₁ + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      push_cast at h1
      exact h1.trans
        ((by linarith : 2 * (⌈2 * M / r₁⌉₊ : ℝ) + 1 ≤ 2 * (2 * M / r₁ + 1) + 1).trans_eq
          (by ring))
    let x : ℝ := Real.sqrt (N : ℝ)
    have hx_pos : 0 < x := Real.sqrt_pos.mpr hN_pos
    have hx_sq : x ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
    have hx_pow4 : x ^ 4 = (N ^ 2 : ℝ) := by
      calc x ^ 4 = (x ^ 2) ^ 2 := by ring
        _ = (N ^ 2 : ℝ) := by rw [hx_sq]
    have hx_ge : Real.sqrt 2 ≤ x := Real.sqrt_le_sqrt (by exact_mod_cast hN)
    have hm_le : (m : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hm2
    have hratio : ((m : ℝ) / (N ^ 2 : ℝ)) ^ (-(1 / 2 : ℝ)) = (N : ℝ) / Real.sqrt (m : ℝ) := by
      rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div,
        ← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity), Real.sqrt_sq hN_pos.le]
    have hN2_ge1 : (1 : ℝ) ≤ (N ^ 2 : ℝ) := by linarith
    have hmin_le : - (1 / 4 : ℝ) ≤ -min (1 + β) 1 / 4 := by
      have : min (1 + β) 1 ≤ 1 := min_le_right _ _
      linarith
    have hN2_pow : x⁻¹ ≤ (N ^ 2 : ℝ) ^ (-min (1 + β) 1 / 4) := by
      calc x⁻¹ = x ^ (-1 : ℝ) := (Real.rpow_neg_one x).symm
        _ = (x ^ 4) ^ (-(1 / 4 : ℝ)) := by
            rw [← Real.rpow_natCast x 4, ← Real.rpow_mul hx_pos.le]; norm_num
        _ = (N ^ 2 : ℝ) ^ (-(1 / 4 : ℝ)) := by rw [hx_pow4]
        _ ≤ (N ^ 2 : ℝ) ^ (-min (1 + β) 1 / 4) :=
            Real.rpow_le_rpow_of_exponent_le hN2_ge1 hmin_le
    have hlog_pow : 2 * Real.sqrt 2 ≤ (Real.logb 2 (N ^ 2 : ℝ)) ^ (3 / 2 : ℝ) := by
      calc 2 * Real.sqrt 2
          = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) := by
            rw [Real.rpow_one, Real.sqrt_eq_rpow]
        _ = (2 : ℝ) ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add zero_lt_two]; norm_num
        _ ≤ (Real.logb 2 (N ^ 2 : ℝ)) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow (by norm_num) hlogb_ge2 (by norm_num)
    have hE_ge : 2 * Real.sqrt 2 / x ≤ E := by
      have hratio_ge1 : 1 ≤ (N : ℝ) / Real.sqrt (m : ℝ) := by
        rw [one_le_div (Real.sqrt_pos.mpr hm_pos)]
        exact (Real.sqrt_le_sqrt hm_le).trans_eq (Real.sqrt_sq hN_pos.le)
      have hprod1 : 1 * x⁻¹ ≤ ((m : ℝ) / (N ^ 2 : ℝ)) ^ (-(1 / 2 : ℝ)) *
          (N ^ 2 : ℝ) ^ (-min (1 + β) 1 / 4) := by
        rw [hratio]
        exact mul_le_mul hratio_ge1 hN2_pow (by positivity) (by positivity)
      calc 2 * Real.sqrt 2 / x = (1 * x⁻¹) * (2 * Real.sqrt 2) := by ring
        _ ≤ (((m : ℝ) / (N ^ 2 : ℝ)) ^ (-(1 / 2 : ℝ)) *
              (N ^ 2 : ℝ) ^ (-min (1 + β) 1 / 4)) * (Real.logb 2 (N ^ 2 : ℝ)) ^ (3 / 2 : ℝ) :=
            mul_le_mul hprod1 hlog_pow (by positivity) (by positivity)
        _ = E := rfl
    have hmE_ge : 2 * Real.sqrt 2 * x ≤ (m : ℝ) * E := by
      have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hsqrtm_le : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
        calc Real.sqrt (m : ℝ) ≤ Real.sqrt ((m : ℝ) ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith)
          _ = (m : ℝ) := Real.sqrt_sq hm_pos.le
      have hm_ratio : x ^ 2 ≤ (m : ℝ) * ((m : ℝ) / (N ^ 2 : ℝ)) ^ (-(1 / 2 : ℝ)) := by
        rw [hratio, hx_sq]
        have heq : (m : ℝ) * ((N : ℝ) / Real.sqrt (m : ℝ)) =
            (N : ℝ) * ((m : ℝ) / Real.sqrt (m : ℝ)) := by ring
        rw [heq]
        refine le_mul_of_one_le_right hN_pos.le ?_
        rwa [one_le_div (Real.sqrt_pos.mpr hm_pos)]
      have hm_prod1 : x ≤ (m : ℝ) * ((m : ℝ) / (N ^ 2 : ℝ)) ^ (-(1 / 2 : ℝ)) *
          (N ^ 2 : ℝ) ^ (-min (1 + β) 1 / 4) := by
        calc x = x ^ 2 * x⁻¹ := by field_simp [hx_pos.ne']
          _ ≤ ((m : ℝ) * ((m : ℝ) / (N ^ 2 : ℝ)) ^ (-(1 / 2 : ℝ))) *
                (N ^ 2 : ℝ) ^ (-min (1 + β) 1 / 4) :=
              mul_le_mul hm_ratio hN2_pow (by positivity) (by positivity)
          _ = _ := by ring
      calc 2 * Real.sqrt 2 * x = x * (2 * Real.sqrt 2) := by ring
        _ ≤ _ := mul_le_mul hm_prod1 hlog_pow (by positivity) (by positivity)
        _ = (m : ℝ) * E := by dsimp [E]; ring
    have hcov_x : (coveringNum S r₁ : ℝ≥0∞).toReal ≤ x / 5 + 3 := by
      have h45 : (45 : ℝ) ≤ 32 * Real.sqrt 2 := by
        rw [show (32 : ℝ) * Real.sqrt 2 = Real.sqrt (32 ^ 2 * 2) by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
        exact Real.le_sqrt_of_sq_le (by norm_num)
      have hfrac : 4 * M / r₁ ≤ x / 5 := by
        rw [hr₁_eq]
        have heq : 4 * M / ((64 / 9 : ℝ) * M * E) = (9 / 16 : ℝ) / E := by
          field_simp [hM.ne', hE_pos.ne']; ring
        rw [heq, div_le_iff₀ hE_pos]
        calc (9 / 16 : ℝ) = (45 / (32 * Real.sqrt 2)) * (1 / 5) * (2 * Real.sqrt 2) := by
              field_simp; ring
          _ ≤ 1 * (1 / 5) * (E * x) := by
              have hdiv1 : 45 / (32 * Real.sqrt 2) ≤ 1 :=
                (div_le_one (by positivity)).mpr h45
              have hEx : 2 * Real.sqrt 2 ≤ E * x := (div_le_iff₀ hx_pos).mp hE_ge
              exact mul_le_mul (mul_le_mul_of_nonneg_right hdiv1 (by norm_num)) hEx
                (by positivity) (by positivity)
          _ = x / 5 * E := by ring
      linarith
    set t : ℝ := 2 * Real.sqrt 2 * x
    have ht_nn : 0 ≤ t := by positivity
    have hsum7 := Real.sum_le_exp_of_nonneg ht_nn 7
    have hterms : t ^ 4 / (Nat.factorial 4 : ℝ) + t ^ 5 / (Nat.factorial 5 : ℝ) +
        t ^ 6 / (Nat.factorial 6 : ℝ) ≤ Real.exp t := by
      have hsub : t ^ 4 / (Nat.factorial 4 : ℝ) + t ^ 5 / (Nat.factorial 5 : ℝ) +
          t ^ 6 / (Nat.factorial 6 : ℝ) ≤
          ∑ i ∈ Finset.range 7, t ^ i / (Nat.factorial i : ℝ) := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        have h0 : 0 ≤ t ^ 0 / (Nat.factorial 0 : ℝ) := by positivity
        have h1 : 0 ≤ t ^ 1 / (Nat.factorial 1 : ℝ) := by positivity
        have h2 : 0 ≤ t ^ 2 / (Nat.factorial 2 : ℝ) := by positivity
        have h3 : 0 ≤ t ^ 3 / (Nat.factorial 3 : ℝ) := by positivity
        norm_num [Nat.factorial] at *
        linarith
      exact hsub.trans hsum7
    have hpoly_le_exp : (x / 5 + 3) * (N ^ 2 : ℝ) ≤ Real.exp t := by
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hx2_ge2 : (2 : ℝ) ≤ x ^ 2 := by rw [hx_sq]; exact_mod_cast hN
      have ht4 : t ^ 4 / (Nat.factorial 4 : ℝ) = (8 / 3 : ℝ) * x ^ 4 := by
        have h4 : Real.sqrt 2 ^ 4 = 4 := by
          calc Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
            _ = 4 := by rw [hsq2]; norm_num
        calc t ^ 4 / (Nat.factorial 4 : ℝ)
            = (16 * Real.sqrt 2 ^ 4 * x ^ 4) / 24 := by
              dsimp [t]; norm_num [Nat.factorial]; ring
          _ = (8 / 3 : ℝ) * x ^ 4 := by rw [h4]; ring
      have ht5 : (1 / 5 : ℝ) * x ^ 5 ≤ t ^ 5 / (Nat.factorial 5 : ℝ) := by
        have ht5_eq : t ^ 5 / (Nat.factorial 5 : ℝ) = (16 * Real.sqrt 2 / 15) * x ^ 5 := by
          have h5 : Real.sqrt 2 ^ 5 = 4 * Real.sqrt 2 := by
            calc Real.sqrt 2 ^ 5 = (Real.sqrt 2 ^ 2) ^ 2 * Real.sqrt 2 := by ring
              _ = 4 * Real.sqrt 2 := by rw [hsq2]; ring
          calc t ^ 5 / (Nat.factorial 5 : ℝ)
              = (32 * Real.sqrt 2 ^ 5 * x ^ 5) / 120 := by
                dsimp [t]; norm_num [Nat.factorial]; ring
            _ = (16 * Real.sqrt 2 / 15) * x ^ 5 := by rw [h5]; ring
        rw [ht5_eq]
        have hsqrt2_gt1 : 1 ≤ Real.sqrt 2 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
        exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hx_pos.le 5)
      have ht6 : (64 / 45 : ℝ) * x ^ 4 ≤ t ^ 6 / (Nat.factorial 6 : ℝ) := by
        have ht6_eq : t ^ 6 / (Nat.factorial 6 : ℝ) = (32 / 45 : ℝ) * x ^ 4 * x ^ 2 := by
          have h6 : Real.sqrt 2 ^ 6 = 8 := by
            calc Real.sqrt 2 ^ 6 = (Real.sqrt 2 ^ 2) ^ 3 := by ring
              _ = 8 := by rw [hsq2]; norm_num
          calc t ^ 6 / (Nat.factorial 6 : ℝ)
              = (64 * Real.sqrt 2 ^ 6 * x ^ 6) / 720 := by
                dsimp [t]; norm_num [Nat.factorial]; ring
            _ = (32 / 45 : ℝ) * x ^ 4 * x ^ 2 := by rw [h6]; ring
        rw [ht6_eq]
        have : (64 / 45 : ℝ) * x ^ 4 = (32 / 45 : ℝ) * x ^ 4 * 2 := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left hx2_ge2 (by positivity)
      rw [← hx_pow4]
      calc (x / 5 + 3) * x ^ 4 = (1 / 5 : ℝ) * x ^ 5 + 3 * x ^ 4 := by ring
        _ ≤ t ^ 5 / (Nat.factorial 5 : ℝ) +
              (t ^ 4 / (Nat.factorial 4 : ℝ) + t ^ 6 / (Nat.factorial 6 : ℝ)) := by
            refine add_le_add ht5 ?_; linarith
        _ = t ^ 4 / (Nat.factorial 4 : ℝ) + t ^ 5 / (Nat.factorial 5 : ℝ) +
              t ^ 6 / (Nat.factorial 6 : ℝ) := by ring
        _ ≤ Real.exp t := hterms
    have htail : (coveringNum S r₁ : ℝ≥0∞).toReal *
        Real.exp (-(3 * (m : ℝ) * σMin ^ 2 * ε) / (256 * CInf ^ 2 * M ^ 2)) ≤ (N ^ 2 : ℝ)⁻¹ := by
      have hexp_le : Real.exp (-(3 * (m : ℝ) * σMin ^ 2 * ε) / (256 * CInf ^ 2 * M ^ 2)) ≤
          (Real.exp t)⁻¹ := by
        rw [show -(3 * (m : ℝ) * σMin ^ 2 * ε) / (256 * CInf ^ 2 * M ^ 2) = -((m : ℝ) * E) by
          rw [neg_div, hexp_eq], Real.exp_neg]
        exact inv_anti₀ (Real.exp_pos t) (Real.exp_le_exp.mpr hmE_ge)
      calc (coveringNum S r₁ : ℝ≥0∞).toReal *
            Real.exp (-(3 * (m : ℝ) * σMin ^ 2 * ε) / (256 * CInf ^ 2 * M ^ 2))
          ≤ (x / 5 + 3) * (Real.exp t)⁻¹ :=
            mul_le_mul hcov_x hexp_le (Real.exp_pos _).le (by positivity)
        _ ≤ (Real.exp t / (N ^ 2 : ℝ)) * (Real.exp t)⁻¹ :=
            mul_le_mul_of_nonneg_right
              ((le_div_iff₀ (by positivity : (0 : ℝ) < (N ^ 2 : ℝ))).mpr hpoly_le_exp)
              (by positivity)
        _ = (N ^ 2 : ℝ)⁻¹ := by
            rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ (Real.exp_pos t).ne', one_mul]
    refine (sub_le_sub_left htail 1).trans (hth1.trans (uniformSubsetProb_mono fun Λ _ hΛ ↦ ?_))
    refine hΛ.trans_eq ?_
    dsimp [ε, E]
    simp only [mul_zero, zero_mul, add_zero, Real.sqrt_zero]
    ring
  · let a₀ : ℝ := theorem2MinExponent M
    let D : ℝ := bsplineTVConst r_ord * Cf
    have hCW1 : 1 ≤ bsplineTVConst r_ord := one_le_bsplineTVConst hr_ord
    have hD_pos : 0 < D := mul_pos (lt_of_lt_of_le zero_lt_one hCW1) hCf_pos
    let a : ℝ := max a₀ ((2 * a₀ + 1) / D)
    refine ⟨a, (one_le_theorem2MinExponent M).trans (le_max_left _ _), ?_⟩
    intro N m L hN hm1 hm2 hL β σMin CInf η hβ A hA1 lam Υ hA2 f g uStar hf_feas hf_wav huStar
    obtain ⟨hσ, hCInf, _⟩ := assumptionA1_pos_and_le (by omega) hA1
    have hth := theorem2_discrete_error hN hm1 hm2 hr_ord hL (le_refl a₀) hβ hM hCf_pos.le
      hA1 hA2 hf_feas hf_wav huStar
    have hconst_le : theorem2Const a₀ β (bsplineTVConst r_ord) Cf M σMin CInf ≤
        (64 * CInf ^ 2 * M ^ 2 / (3 * σMin ^ 2)) *
          (4 + 3 * Real.sqrt (5 * (4 * a + max (1 - β) 1) * D * (1 + D))) := by
      rw [theorem2Const_def]
      set b : ℝ := max (1 - β) 1
      have hb1 : 1 ≤ b := le_max_right _ _
      have hb2 : b ≤ 2 := max_le (by linarith) (by norm_num)
      have ha₀1 : 1 ≤ a₀ := one_le_theorem2MinExponent M
      have hrad : 5 * (4 * a₀ + b) * max D 1 * (1 + max D 1) ≤
          5 * (4 * a + b) * D * (1 + D) := by
        rcases le_total 1 D with h1D | hD1
        · rw [max_eq_left h1D]
          have ha_le : a₀ ≤ a := le_max_left _ _
          nlinarith [mul_nonneg hD_pos.le (show 0 ≤ 1 + D by linarith)]
        · rw [max_eq_right hD1]
          have hDa : 2 * a₀ + 1 ≤ D * a := (div_le_iff₀ hD_pos).mp (le_max_right _ _) |>.trans_eq
            (mul_comm a D)
          have h4ab : 2 * (4 * a₀ + b) ≤ (4 * a + b) * D := by nlinarith
          nlinarith [mul_nonneg (show 0 ≤ 4 * a + b by
            have : a₀ ≤ a := le_max_left _ _
            linarith) hD_pos.le]
      dsimp only [D] at hrad ⊢
      gcongr
    refine hth.trans (uniformSubsetProb_mono fun Λ _ hΛ ↦ ?_)
    have hN2_ge1 : (1 : ℝ) ≤ (N ^ 2 : ℝ) := by exact_mod_cast (show 1 ≤ N ^ 2 by nlinarith)
    have hlog_nn : 0 ≤ Real.logb 2 (N ^ 2 : ℝ) := Real.logb_nonneg one_lt_two hN2_ge1
    have hfac_nn : 0 ≤ ((m : ℝ) / (N ^ 2 : ℝ)) ^ (-(1 / 2 : ℝ)) *
        (N ^ 2 : ℝ) ^ (-min (1 + β) 1 / 4) * (Real.logb 2 (N ^ 2 : ℝ)) ^ (3 / 2 : ℝ) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg (by positivity) _)) (Real.rpow_nonneg hlog_nn _)
    dsimp only [D] at hconst_le
    have hmul := mul_le_mul_of_nonneg_right hconst_le hfac_nn
    refine hΛ.trans ?_
    calc theorem2Const a₀ β (bsplineTVConst r_ord) Cf M σMin CInf *
            ((m : ℝ) / (N ^ 2 : ℝ)) ^ (-(1 / 2 : ℝ)) *
            (N ^ 2 : ℝ) ^ (-min (1 + β) 1 / 4) * (Real.logb 2 (N ^ 2 : ℝ)) ^ (3 / 2 : ℝ) +
          (16 / 3 : ℝ) * σMin ^ (-2 : ℤ) * η ^ 2
        = theorem2Const a₀ β (bsplineTVConst r_ord) Cf M σMin CInf *
            (((m : ℝ) / (N ^ 2 : ℝ)) ^ (-(1 / 2 : ℝ)) *
              (N ^ 2 : ℝ) ^ (-min (1 + β) 1 / 4) * (Real.logb 2 (N ^ 2 : ℝ)) ^ (3 / 2 : ℝ)) +
          (16 / 3 : ℝ) * σMin ^ (-2 : ℤ) * η ^ 2 := by ring
      _ ≤ (64 * CInf ^ 2 * M ^ 2 / (3 * σMin ^ 2) *
              (4 + 3 * Real.sqrt (5 * (4 * a + max (1 - β) 1) * (bsplineTVConst r_ord * Cf) *
                (1 + bsplineTVConst r_ord * Cf)))) *
            (((m : ℝ) / (N ^ 2 : ℝ)) ^ (-(1 / 2 : ℝ)) *
              (N ^ 2 : ℝ) ^ (-min (1 + β) 1 / 4) * (Real.logb 2 (N ^ 2 : ℝ)) ^ (3 / 2 : ℝ)) +
          (16 / 3 : ℝ) * σMin ^ (-2 : ℤ) * η ^ 2 := add_le_add hmul le_rfl
      _ = _ := by ring

/-! ### 3. Noise-Free Dyadic Specialization -/

/-- Exact equivalence between the noise-free ($\eta = 0$) `FeasibleSet` constraint and pointwise
measurement equality $(\mathbf{A}\mathbf{u})[\mathbf{k}] = \mathbf{g}[\mathbf{k}]$ on
$\mathbf{k} \in \boldsymbol{\Lambda}$. -/
theorem mem_feasibleSet_eta_zero_iff {N : ℕ} {A : Matrix (Grid N) (Grid N) ℝ}
    {Λ : Finset (Grid N)} (hΛ : Λ.Nonempty) {g : Grid N → ℝ} {M : ℝ} {u : Grid N → ℝ} :
    u ∈ FeasibleSet A Λ g M 0 ↔
      (∀ k : Grid N, u k ∈ Set.Icc 0 M) ∧ (∀ k ∈ Λ, A.mulVec u k = g k) := by
  rw [mem_feasibleSet_iff, zero_pow two_ne_zero]
  have hcard : (0 : ℝ) < (Λ.card : ℝ) := Nat.cast_pos.mpr hΛ.card_pos
  constructor
  · rintro ⟨hbox, hle⟩
    refine ⟨hbox, fun k hk ↦ ?_⟩
    have hsum_le : (∑ n ∈ Λ, (A.mulVec u n - g n) ^ 2) ≤ 0 :=
      (div_le_iff₀ hcard).mp (by simpa using hle) |>.trans_eq (zero_mul _)
    have hsum_eq : ∑ n ∈ Λ, (A.mulVec u n - g n) ^ 2 = 0 :=
      le_antisymm hsum_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_eq k hk
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
  · rintro ⟨hbox, heq⟩
    refine ⟨hbox, ?_⟩
    rw [Finset.sum_eq_zero fun k hk ↦ by rw [heq k hk, sub_self, zero_pow two_ne_zero], zero_div]

/-- Noise-free ($\eta = 0$) dyadic ($N = 2^J$) discrete restoration error bound: with
probability at least $1 - 2^{-2J}$,
$\frac{1}{2^{2J}} \|\mathbf{u}^{\boldsymbol{\Lambda}} - \mathbf{f}\|_{\ell_2(\boldsymbol{\Omega})}^2
\le \widetilde{c}'\,\rho^{-1/2} J^{3/2} 2^{-J \min\{(1+\beta)/2, 1/2\}}$ where
$\widetilde{c}' = 2\sqrt{2}\,\widetilde{c}(a) \le \widetilde{c}(32 a)$ absorbs the conversion
between $\log_2(2^{2J})$ and $J$. -/
theorem theorem2_discrete_error_noiseFree_dyadic {r_ord J m L : ℕ} (hJ : 1 ≤ J) (hm1 : 1 ≤ m)
    (hm2 : m ≤ (2 ^ J) ^ 2) (hr_ord : 1 ≤ r_ord) (hL : 1 ≤ L) {a β Cf M σMin CInf : ℝ}
    (ha : theorem2MinExponent M ≤ a) (hβ : -1 ≤ β) (hM : 0 < M) (hCf : 0 ≤ Cf)
    {A : Matrix (Grid (2 ^ J)) (Grid (2 ^ J)) ℝ} (hA1 : AssumptionA1 A σMin CInf)
    {lam : ℕ → BandIdx r_ord → Grid (2 ^ J) → ℝ}
    {Υ : ℕ → BandIdx r_ord → Grid (2 ^ J) → ℕ}
    (hA2 : AssumptionA2 L β lam Υ) {f : Grid (2 ^ J) → ℝ}
    {g uStar : Finset (Grid (2 ^ J)) → Grid (2 ^ J) → ℝ}
    (hf_feas : ∀ Λ ∈ (Finset.univ : Finset (Grid (2 ^ J))).powersetCard m,
      f ∈ FeasibleSet A Λ (g Λ) M 0)
    (hf_wav : weightedWaveletL1Norm (bsplineMask2D r_ord) L lam f ≤ Cf * ((2 ^ J : ℕ) : ℝ))
    (huStar : ∀ Λ ∈ (Finset.univ : Finset (Grid (2 ^ J))).powersetCard m,
      IsWaveletFrameMinimizer (bsplineMask2D r_ord) L lam A Λ (g Λ) M 0 (uStar Λ)) :
    1 - (2 : ℝ) ^ (-(2 * J : ℤ)) ≤ uniformSubsetProb (2 ^ J) m (fun Λ ↦
      gridL2NormSq (uStar Λ - f) / (2 : ℝ) ^ (2 * J) ≤
        theorem2Const (32 * a) β (bsplineTVConst r_ord) Cf M σMin CInf *
          ((m : ℝ) / (2 : ℝ) ^ (2 * J)) ^ (-(1 / 2 : ℝ)) *
          (J : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(J : ℝ) * min ((1 + β) / 2) (1 / 2))) := by
  have hN : 2 ≤ 2 ^ J := by
    have hpow : 2 ^ 1 ≤ 2 ^ J := Nat.pow_le_pow_right (by decide) hJ
    simpa using hpow
  have hth := theorem2_discrete_error hN hm1 hm2 hr_ord hL ha hβ hM hCf hA1 hA2 hf_feas hf_wav
    huStar
  have hinv_eq : (((2 ^ J : ℕ) : ℝ) ^ 2)⁻¹ = (2 : ℝ) ^ (-(2 * J : ℤ)) := by
    rw [show (-(2 * J : ℤ)) = -((2 * J : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
    push_cast; rw [← pow_mul, mul_comm]
  have hdiv_eq : ∀ u : Grid (2 ^ J) → ℝ,
      gridL2NormSq u / (((2 ^ J : ℕ) ^ 2 : ℝ)) = gridL2NormSq u / (2 : ℝ) ^ (2 * J) := fun u ↦ by
    congr 1; push_cast; rw [← pow_mul, mul_comm]
  have hconst_le := two_sqrt_two_mul_theorem2Const_le (CW := bsplineTVConst r_ord) (Cf := Cf)
    (M := M) (σMin := σMin) (CInf := CInf) ((one_le_theorem2MinExponent M).trans ha) hβ
  have hr_eq : ∀ c : ℝ,
      c * ((m : ℝ) / (((2 ^ J : ℕ) ^ 2 : ℝ))) ^ (-(1 / 2 : ℝ)) *
          (((2 ^ J : ℕ) ^ 2 : ℝ)) ^ (-min (1 + β) 1 / 4) *
          (Real.logb 2 (((2 ^ J : ℕ) ^ 2 : ℝ))) ^ (3 / 2 : ℝ) =
        (2 * Real.sqrt 2 * c) * ((m : ℝ) / (2 : ℝ) ^ (2 * J)) ^ (-(1 / 2 : ℝ)) *
          (J : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(J : ℝ) * min ((1 + β) / 2) (1 / 2)) :=
    fun c ↦ by
      have hrate := dyadic_rate_factor_eq J m β
      calc c * ((m : ℝ) / (((2 ^ J : ℕ) ^ 2 : ℝ))) ^ (-(1 / 2 : ℝ)) *
            (((2 ^ J : ℕ) ^ 2 : ℝ)) ^ (-min (1 + β) 1 / 4) *
            (Real.logb 2 (((2 ^ J : ℕ) ^ 2 : ℝ))) ^ (3 / 2 : ℝ)
        _ = c * (((m : ℝ) / (((2 : ℝ) ^ J) ^ 2)) ^ (-(1 / 2 : ℝ)) *
              (((2 : ℝ) ^ J) ^ 2) ^ (-min (1 + β) 1 / 4) *
              (Real.logb 2 (((2 : ℝ) ^ J) ^ 2)) ^ (3 / 2 : ℝ)) := by
            push_cast; ring
        _ = c * ((2 * Real.sqrt 2) * ((m : ℝ) / (2 : ℝ) ^ (2 * J)) ^ (-(1 / 2 : ℝ)) *
              (J : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(J : ℝ) * min ((1 + β) / 2) (1 / 2))) := by
            rw [hrate]
        _ = _ := by ring
  rw [hinv_eq] at hth
  refine hth.trans (uniformSubsetProb_mono fun Λ _ hbound ↦ ?_)
  rw [← hdiv_eq]
  have hr_eq' := hr_eq (theorem2Const a β (bsplineTVConst r_ord) Cf M σMin CInf)
  push_cast at hr_eq' hbound ⊢
  rw [zero_pow two_ne_zero, mul_zero, add_zero, hr_eq'] at hbound
  have hfac_nn : 0 ≤ ((m : ℝ) / (2 : ℝ) ^ (2 * J)) ^ (-(1 / 2 : ℝ)) *
      (J : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(J : ℝ) * min ((1 + β) / 2) (1 / 2)) := by
    positivity
  refine hbound.trans ?_
  calc (2 * Real.sqrt 2 * theorem2Const a β (bsplineTVConst r_ord) Cf M σMin CInf) *
        ((m : ℝ) / (2 : ℝ) ^ (2 * J)) ^ (-(1 / 2 : ℝ)) *
        (J : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(J : ℝ) * min ((1 + β) / 2) (1 / 2))
    _ = (2 * Real.sqrt 2 * theorem2Const a β (bsplineTVConst r_ord) Cf M σMin CInf) *
        (((m : ℝ) / (2 : ℝ) ^ (2 * J)) ^ (-(1 / 2 : ℝ)) *
          (J : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(J : ℝ) * min ((1 + β) / 2) (1 / 2))) := by ring
    _ ≤ theorem2Const (32 * a) β (bsplineTVConst r_ord) Cf M σMin CInf *
        (((m : ℝ) / (2 : ℝ) ^ (2 * J)) ^ (-(1 / 2 : ℝ)) *
          (J : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(J : ℝ) * min ((1 + β) / 2) (1 / 2))) :=
        mul_le_mul_of_nonneg_right hconst_le hfac_nn
    _ = _ := by ring

/-- Exact unmodified noise-free ($\eta = 0$) dyadic ($N = 2^J$) specialization (`Eq. (2.25)`):
for every $r_{\mathrm{ord}} \ge 1$, $M > 0$, and $C_{\mathbf{f}} \ge 0$, there exists a fixed
$a \ge 1$ independent of $J, m, L, \beta, \mathbf{A}, \mathbf{f}, \mathbf{g},
\mathbf{u}^{\boldsymbol{\Lambda}}$ such that with probability at least $1 - 2^{-2J}$,
$\frac{1}{2^{2J}}\|\mathbf{u}^{\boldsymbol{\Lambda}} - \mathbf{f}\|_{\ell_2(\boldsymbol{\Omega})}^2
\le \widetilde{c}\,\rho^{-1/2} J^{3/2} 2^{-J\min\{(1+\beta)/2, 1/2\}}$ with the exact
unmodified constant $\widetilde{c}$. -/
theorem theorem2_discrete_error_noiseFree_dyadic_exact {r_ord : ℕ} (hr_ord : 1 ≤ r_ord)
    {Cf M : ℝ} (hM : 0 < M) (hCf : 0 ≤ Cf) :
    ∃ a : ℝ, 1 ≤ a ∧
      ∀ {J m L : ℕ}, 1 ≤ J → 1 ≤ m → m ≤ (2 ^ J) ^ 2 → 1 ≤ L →
        ∀ {β σMin CInf : ℝ}, -1 ≤ β →
        ∀ {A : Matrix (Grid (2 ^ J)) (Grid (2 ^ J)) ℝ}, AssumptionA1 A σMin CInf →
        ∀ {lam : ℕ → BandIdx r_ord → Grid (2 ^ J) → ℝ}
          {Υ : ℕ → BandIdx r_ord → Grid (2 ^ J) → ℕ},
          AssumptionA2 L β lam Υ →
        ∀ {f : Grid (2 ^ J) → ℝ} {g uStar : Finset (Grid (2 ^ J)) → Grid (2 ^ J) → ℝ},
          (∀ Λ ∈ (Finset.univ : Finset (Grid (2 ^ J))).powersetCard m,
            f ∈ FeasibleSet A Λ (g Λ) M 0) →
          weightedWaveletL1Norm (bsplineMask2D r_ord) L lam f ≤ Cf * ((2 ^ J : ℕ) : ℝ) →
          (∀ Λ ∈ (Finset.univ : Finset (Grid (2 ^ J))).powersetCard m,
            IsWaveletFrameMinimizer (bsplineMask2D r_ord) L lam A Λ (g Λ) M 0 (uStar Λ)) →
        1 - (2 : ℝ) ^ (-(2 * J : ℤ)) ≤ uniformSubsetProb (2 ^ J) m (fun Λ ↦
          gridL2NormSq (uStar Λ - f) / (2 : ℝ) ^ (2 * J) ≤
            ((64 * CInf ^ 2 * M ^ 2 / (3 * σMin ^ 2)) *
                (4 + 3 * Real.sqrt (5 * (4 * a + max (1 - β) 1) *
                  (bsplineTVConst r_ord * Cf) * (1 + bsplineTVConst r_ord * Cf)))) *
                ((m : ℝ) / (2 : ℝ) ^ (2 * J)) ^ (-(1 / 2 : ℝ)) *
              (J : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(J : ℝ) * min ((1 + β) / 2) (1 / 2))) := by
  classical
  rcases eq_or_lt_of_le hCf with rfl | hCf_pos
  · refine ⟨1, le_rfl, ?_⟩
    intro J m L hJ hm1 hm2 hL β σMin CInf hβ A hA1 lam Υ hA2 f g uStar hf_feas hf_wav huStar
    have hN : 2 ≤ 2 ^ J := by
      have hpow : 2 ^ 1 ≤ 2 ^ J := Nat.pow_le_pow_right (by decide) hJ
      simpa using hpow
    obtain ⟨hσ, hCInf, hσ_le_CInf⟩ := assumptionA1_pos_and_le (by omega) hA1
    have hCW_pos : 0 < bsplineTVConst r_ord :=
      lt_of_lt_of_le zero_lt_one (one_le_bsplineTVConst hr_ord)
    let E : ℝ := ((m : ℝ) / (2 : ℝ) ^ (2 * J)) ^ (-(1 / 2 : ℝ)) *
      (J : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(J : ℝ) * min ((1 + β) / 2) (1 / 2))
    have hJ_pos : (0 : ℝ) < (J : ℝ) := by positivity
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have h2J_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * J) := by positivity
    have hE_pos : 0 < E := by dsimp [E]; positivity
    have hratio_eq : ((m : ℝ) / (2 : ℝ) ^ (2 * J)) ^ (-(1 / 2 : ℝ)) =
        (2 : ℝ) ^ J / Real.sqrt (m : ℝ) := by
      have hpow : (2 : ℝ) ^ (2 * J) = ((2 : ℝ) ^ J) ^ 2 := by rw [← pow_mul, mul_comm]
      rw [hpow, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div,
        ← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
    have hm_le : (m : ℝ) ≤ ((2 : ℝ) ^ J) ^ 2 := by
      have : (m : ℝ) ≤ ((2 ^ J : ℕ) : ℝ) ^ 2 := by exact_mod_cast hm2
      push_cast at this; exact this
    have hratio_ge1 : 1 ≤ (2 : ℝ) ^ J / Real.sqrt (m : ℝ) := by
      rw [one_le_div (Real.sqrt_pos.mpr hm_pos)]
      exact (Real.sqrt_le_sqrt hm_le).trans_eq (Real.sqrt_sq (by positivity))
    have hmin_le : min ((1 + β) / 2) (1 / 2) ≤ (1 / 2 : ℝ) := min_le_right _ _
    have hpow2J : (2 : ℝ) ^ (-(J : ℝ) / 2) ≤
        (2 : ℝ) ^ (-(J : ℝ) * min ((1 + β) / 2) (1 / 2)) := by
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      nlinarith
    by_cases hJ9 : J ≤ 9
    · have hall : ∀ Λ ∈ (Finset.univ : Finset (Grid (2 ^ J))).powersetCard m,
          gridL2NormSq (uStar Λ - f) / (2 : ℝ) ^ (2 * J) ≤
            ((64 * CInf ^ 2 * M ^ 2 / (3 * σMin ^ 2)) *
                (4 + 3 * Real.sqrt (5 * (4 * 1 + max (1 - β) 1) *
                  (bsplineTVConst r_ord * 0) * (1 + bsplineTVConst r_ord * 0)))) * E := by
        intro Λ hΛ
        have hf_box : ∀ k : Grid (2 ^ J), f k ∈ Set.Icc 0 M :=
          (mem_feasibleSet_iff.mp (hf_feas Λ hΛ)).1
        have hu_box : ∀ k : Grid (2 ^ J), uStar Λ k ∈ Set.Icc 0 M :=
          (mem_feasibleSet_iff.mp (isWaveletFrameMinimizer_iff.mp (huStar Λ hΛ)).1).1
        have hgrid_le : gridL2NormSq (uStar Λ - f) / (2 : ℝ) ^ (2 * J) ≤ M ^ 2 := by
          have hsum_le : gridL2NormSq (uStar Λ - f) ≤ (((2 ^ J : ℕ) : ℝ) ^ 2) * M ^ 2 := by
            rw [gridL2NormSq_def]
            calc (∑ k : Grid (2 ^ J), (uStar Λ - f) k ^ 2)
                ≤ ∑ _k : Grid (2 ^ J), M ^ 2 := by
                  refine Finset.sum_le_sum fun k _ ↦ ?_
                  have hk : |(uStar Λ - f) k| ≤ M := by
                    rw [Pi.sub_apply]
                    exact abs_le.mpr ⟨by linarith [(hu_box k).1, (hf_box k).2],
                      by linarith [(hu_box k).2, (hf_box k).1]⟩
                  rw [← sq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _) hk 2
              _ = (((2 ^ J : ℕ) : ℝ) ^ 2) * M ^ 2 := by simp [sq]
          have hpow_eq : (((2 ^ J : ℕ) : ℝ) ^ 2) = (2 : ℝ) ^ (2 * J) := by
            push_cast; rw [← pow_mul, mul_comm]
          rw [div_le_iff₀ h2J_pos, ← hpow_eq]
          exact hsum_le.trans_eq (by ring)
        have hE_ge : (2 : ℝ) ^ (-(9 : ℝ) / 2) ≤ E := by
          have hJ1 : (1 : ℝ) ≤ (J : ℝ) ^ (3 / 2 : ℝ) :=
            Real.one_le_rpow (by exact_mod_cast hJ) (by norm_num)
          have hJ_le9 : (-(9 : ℝ) / 2) ≤ -(J : ℝ) / 2 := by
            have : (J : ℝ) ≤ 9 := by exact_mod_cast hJ9
            linarith
          have hpow9 : (2 : ℝ) ^ (-(9 : ℝ) / 2) ≤ (2 : ℝ) ^ (-(J : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two hJ_le9
          calc (2 : ℝ) ^ (-(9 : ℝ) / 2)
              ≤ 1 * 1 * (2 : ℝ) ^ (-(J : ℝ) / 2) := by linarith
            _ ≤ ((2 : ℝ) ^ J / Real.sqrt (m : ℝ)) * (J : ℝ) ^ (3 / 2 : ℝ) *
                  (2 : ℝ) ^ (-(J : ℝ) * min ((1 + β) / 2) (1 / 2)) :=
                mul_le_mul (mul_le_mul hratio_ge1 hJ1 (by positivity) (by positivity)) hpow2J
                  (by positivity) (by positivity)
            _ = E := by rw [← hratio_eq]
        have hpow9_gt : (1 : ℝ) / 24 ≤ (2 : ℝ) ^ (-(9 : ℝ) / 2) := by
          have heq : (2 : ℝ) ^ (-(9 : ℝ) / 2) = (Real.sqrt ((2 : ℝ) ^ 9))⁻¹ := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity), ← Real.rpow_natCast,
              ← Real.rpow_mul zero_le_two]
            norm_num
          have hsq24 : Real.sqrt ((2 : ℝ) ^ 9) ≤ 24 :=
            Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
          rw [heq, one_div]
          exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hsq24
        have hC_ge1 : 1 ≤ CInf ^ 2 / σMin ^ 2 := by
          rw [one_le_div (sq_pos_of_pos hσ)]
          exact pow_le_pow_left₀ hσ.le hσ_le_CInf 2
        have hcoeff_ge : M ^ 2 ≤ ((64 * CInf ^ 2 * M ^ 2 / (3 * σMin ^ 2)) * 4) * E := by
          have h256 : 1 ≤ (256 / 3 : ℝ) * (CInf ^ 2 / σMin ^ 2) * E := by
            have hE24 : (1 / 24 : ℝ) ≤ E := hpow9_gt.trans hE_ge
            nlinarith
          have hrew : ((64 * CInf ^ 2 * M ^ 2 / (3 * σMin ^ 2)) * 4) * E =
              M ^ 2 * ((256 / 3 : ℝ) * (CInf ^ 2 / σMin ^ 2) * E) := by ring
          rw [hrew]
          exact le_mul_of_one_le_right (sq_nonneg M) h256
        refine hgrid_le.trans ?_
        simpa [mul_zero, add_zero] using hcoeff_ge
      have hprob1 : uniformSubsetProb (2 ^ J) m (fun Λ ↦
          gridL2NormSq (uStar Λ - f) / (2 : ℝ) ^ (2 * J) ≤
            ((64 * CInf ^ 2 * M ^ 2 / (3 * σMin ^ 2)) *
                (4 + 3 * Real.sqrt (5 * (4 * 1 + max (1 - β) 1) *
                  (bsplineTVConst r_ord * 0) * (1 + bsplineTVConst r_ord * 0)))) * E) = 1 := by
        rw [uniformSubsetProb_def]
        have hne : ((Finset.univ : Finset (Grid (2 ^ J))).powersetCard m).Nonempty :=
          Finset.powersetCard_nonempty.mpr (by simpa [sq] using hm2)
        have hcard_ne : ((((Finset.univ : Finset (Grid (2 ^ J))).powersetCard m).card : ℝ)) ≠ 0 :=
          Nat.cast_ne_zero.mpr hne.card_pos.ne'
        rw [Finset.filter_true_of_mem hall, div_self hcard_ne]
      dsimp only [E] at hprob1
      simp_rw [mul_assoc] at hprob1 ⊢
      rw [hprob1]
      linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-(2 * J : ℤ)) by positivity]
    · push Not at hJ9
      have hJ10 : 10 ≤ J := hJ9
      let ε : ℝ := (256 * CInf ^ 2 * M ^ 2 / (3 * σMin ^ 2)) * E
      have hε_pos : 0 < ε := by dsimp [ε]; positivity
      have hth1 := theorem1_prob_bound (r := r_ord) (N := 2 ^ J) (m := m) (by omega) hm1 hm2
        hA1 hM hε_pos hf_feas huStar
      let S : Set (Grid (2 ^ J) → ℝ) := HypothesisSpaceNoData (bsplineMask2D r_ord) L lam f M
      let r₁ : ℝ := σMin ^ 2 * ε / (12 * CInf ^ 2 * M)
      have hr₁_pos : 0 < r₁ := by dsimp [r₁]; positivity
      have hr₁_eq : r₁ = (64 / 9 : ℝ) * M * E := by
        dsimp [r₁, ε]; field_simp [hσ.ne', hCInf.ne', hM.ne']; ring
      have hexp_eq : 3 * (m : ℝ) * σMin ^ 2 * ε / (256 * CInf ^ 2 * M ^ 2) = (m : ℝ) * E := by
        dsimp [ε]; field_simp [hσ.ne', hCInf.ne', hM.ne']
      have hS_sub : S ⊆ RelaxedHypothesisSpace 0 M := by
        have hsub1 : S ⊆ {u : Grid (2 ^ J) → ℝ |
            weightedWaveletL1Norm (bsplineMask2D r_ord) L lam u ≤
              weightedWaveletL1Norm (bsplineMask2D r_ord) L lam f ∧
            ∀ k : Grid (2 ^ J), u k ∈ Set.Icc 0 M} := fun u hu ↦ by
          rw [mem_hypothesisSpaceNoData_iff] at hu; exact hu
        have hsub2 := subset_relaxedHypothesisSpace_of_tv_le (by omega : 1 ≤ 2 ^ J) hM.le
          hCW_pos.le (lemma1_discreteTV_le_waveletL1Norm hr_ord hL) hA2 hf_wav
        simpa using hsub1.trans hsub2
      have hcov_nat := coveringNum_subset_relaxedHypothesisSpace_le_pow (by omega : 1 ≤ 2 ^ J)
        le_rfl hM.le hr₁_pos hS_sub
      have hcov_nat' : coveringNum S r₁ ≤ 2 * ⌈2 * M / r₁⌉₊ + 1 := by simpa using hcov_nat
      have hcov_enn : (coveringNum S r₁ : ℝ≥0∞) ≤ ((2 * ⌈2 * M / r₁⌉₊ + 1 : ℕ) : ℝ≥0∞) :=
        (ENat.toENNReal_le.mpr hcov_nat').trans_eq (ENat.toENNReal_coe _)
      have hcov_real : (coveringNum S r₁ : ℝ≥0∞).toReal ≤ 4 * M / r₁ + 3 := by
        have h1 : (coveringNum S r₁ : ℝ≥0∞).toReal ≤ ((2 * ⌈2 * M / r₁⌉₊ + 1 : ℕ) : ℝ) :=
          (ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hcov_enn).trans_eq
            (ENNReal.toReal_natCast _)
        have hceil : (⌈2 * M / r₁⌉₊ : ℝ) < 2 * M / r₁ + 1 := Nat.ceil_lt_add_one (by positivity)
        push_cast at h1
        exact h1.trans
          ((by linarith : 2 * (⌈2 * M / r₁⌉₊ : ℝ) + 1 ≤ 2 * (2 * M / r₁ + 1) + 1).trans_eq
            (by ring))
      let x : ℝ := (2 : ℝ) ^ ((J : ℝ) / 2)
      have hx_pos : 0 < x := by positivity
      have hx_sq : x ^ 2 = (2 : ℝ) ^ J := by
        dsimp [x]
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
          show ((J : ℝ) / 2) * (2 : ℕ) = (J : ℝ) by push_cast; ring, Real.rpow_natCast]
      have hx_pow4 : x ^ 4 = ((2 ^ J : ℕ) : ℝ) ^ 2 := by
        calc x ^ 4 = (x ^ 2) ^ 2 := by ring
          _ = ((2 ^ J : ℕ) : ℝ) ^ 2 := by rw [hx_sq]; push_cast; rfl
      have hx_ge32 : 32 ≤ x := by
        calc (32 : ℝ) = (2 : ℝ) ^ ((10 : ℝ) / 2) := by
              rw [show ((10 : ℝ) / 2 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
          _ ≤ x := Real.rpow_le_rpow_of_exponent_le one_le_two (by
              have : (10 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ10
              linarith)
      have hx_inv_eq : x⁻¹ = (2 : ℝ) ^ (-(J : ℝ) / 2) := by
        dsimp [x]; rw [← Real.rpow_neg zero_le_two, neg_div]
      have hJ_rpow : (30 : ℝ) ≤ (J : ℝ) ^ (3 / 2 : ℝ) := by
        have h10 : (10 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ10
        have h10_rpow : (30 : ℝ) ≤ (10 : ℝ) ^ (3 / 2 : ℝ) := by
          rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num,
            Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
          have hsqrt10 : 3 ≤ Real.sqrt 10 := Real.le_sqrt_of_sq_le (by norm_num)
          linarith
        exact h10_rpow.trans (Real.rpow_le_rpow (by norm_num) h10 (by norm_num))
      have hE_ge : 30 / x ≤ E := by
        rw [div_eq_mul_inv, hx_inv_eq]
        calc 30 * (2 : ℝ) ^ (-(J : ℝ) / 2)
            = 1 * 30 * (2 : ℝ) ^ (-(J : ℝ) / 2) := by ring
          _ ≤ ((2 : ℝ) ^ J / Real.sqrt (m : ℝ)) * (J : ℝ) ^ (3 / 2 : ℝ) *
                (2 : ℝ) ^ (-(J : ℝ) * min ((1 + β) / 2) (1 / 2)) :=
              mul_le_mul (mul_le_mul hratio_ge1 hJ_rpow (by norm_num) (by positivity)) hpow2J
                (by positivity) (by positivity)
          _ = E := by rw [← hratio_eq]
      have hmE_ge : 30 * x ≤ (m : ℝ) * E := by
        have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have hsqrtm_le : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
          calc Real.sqrt (m : ℝ) ≤ Real.sqrt ((m : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
            _ = (m : ℝ) := Real.sqrt_sq hm_pos.le
        have hm_ratio : x ^ 2 ≤ (m : ℝ) * ((m : ℝ) / (2 : ℝ) ^ (2 * J)) ^ (-(1 / 2 : ℝ)) := by
          rw [hratio_eq, hx_sq]
          have heq : (m : ℝ) * ((2 : ℝ) ^ J / Real.sqrt (m : ℝ)) =
              (2 : ℝ) ^ J * ((m : ℝ) / Real.sqrt (m : ℝ)) := by ring
          rw [heq]
          refine le_mul_of_one_le_right (by positivity) ?_
          rwa [one_le_div (Real.sqrt_pos.mpr hm_pos)]
        calc 30 * x = x * 30 := by ring
          _ ≤ (m : ℝ) * ((m : ℝ) / (2 : ℝ) ^ (2 * J)) ^ (-(1 / 2 : ℝ)) * (J : ℝ) ^ (3 / 2 : ℝ) *
                (2 : ℝ) ^ (-(J : ℝ) / 2) := by
              have h1 : x = x ^ 2 * x⁻¹ := by field_simp [hx_pos.ne']
              rw [h1, hx_inv_eq]
              have : (x ^ 2 * (2 : ℝ) ^ (-(J : ℝ) / 2)) * 30 = (x ^ 2 * 30) *
                  (2 : ℝ) ^ (-(J : ℝ) / 2) := by ring
              calc (x ^ 2 * (2 : ℝ) ^ (-(J : ℝ) / 2)) * 30 = (x ^ 2 * 30) *
                    (2 : ℝ) ^ (-(J : ℝ) / 2) := this
                _ ≤ ((m : ℝ) * ((m : ℝ) / (2 : ℝ) ^ (2 * J)) ^ (-(1 / 2 : ℝ)) *
                      (J : ℝ) ^ (3 / 2 : ℝ)) * (2 : ℝ) ^ (-(J : ℝ) / 2) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul hm_ratio hJ_rpow (by positivity)
                      (by positivity)) (by positivity)
          _ ≤ (m : ℝ) * E := by
              rw [show (m : ℝ) * E = ((m : ℝ) * ((m : ℝ) / (2 : ℝ) ^ (2 * J)) ^ (-(1 / 2 : ℝ)) *
                (J : ℝ) ^ (3 / 2 : ℝ)) * (2 : ℝ) ^ (-(J : ℝ) * min ((1 + β) / 2) (1 / 2)) by
                dsimp [E]; ring]
              exact mul_le_mul_of_nonneg_left hpow2J (by positivity)
      have hcov_x : (coveringNum S r₁ : ℝ≥0∞).toReal ≤ x + 3 := by
        have hfrac : 4 * M / r₁ ≤ x := by
          rw [hr₁_eq]
          have heq : 4 * M / ((64 / 9 : ℝ) * M * E) = (9 / 16 : ℝ) / E := by
            field_simp [hM.ne', hE_pos.ne']; ring
          rw [heq, div_le_iff₀ hE_pos]
          have h30 : 30 ≤ E * x := (div_le_iff₀ hx_pos).mp hE_ge
          linarith
        linarith
      set t : ℝ := 30 * x
      have hpow5 : t ^ 5 / (Nat.factorial 5 : ℝ) ≤ Real.exp t := by
        have h1 : t ^ 5 / (Nat.factorial 5 : ℝ) ≤
            ∑ i ∈ Finset.range 6, t ^ i / (Nat.factorial i : ℝ) :=
          Finset.single_le_sum (f := fun i ↦ t ^ i / (Nat.factorial i : ℝ))
            (fun _ _ ↦ by positivity) (by simp)
        exact h1.trans (Real.sum_le_exp_of_nonneg (by positivity) 6)
      have hpoly_le_exp : (x + 3) * ((2 ^ J : ℕ) : ℝ) ^ 2 ≤ Real.exp t := by
        rw [← hx_pow4]
        have h5_eq : t ^ 5 / (Nat.factorial 5 : ℝ) = 202500 * x ^ 5 := by
          dsimp [t]; norm_num [Nat.factorial]; ring
        have h5 : (4 : ℝ) * x ^ 5 ≤ t ^ 5 / (Nat.factorial 5 : ℝ) := by
          rw [h5_eq]; exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hx_pos.le 5)
        have hlin : (x + 3) * x ^ 4 ≤ 4 * x ^ 5 := by
          calc (x + 3) * x ^ 4 ≤ (4 * x) * x ^ 4 :=
                mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hx_pos.le 4)
            _ = 4 * x ^ 5 := by ring
        exact hlin.trans (h5.trans hpow5)
      have hinv_eq : (((2 ^ J : ℕ) : ℝ) ^ 2)⁻¹ = (2 : ℝ) ^ (-(2 * J : ℤ)) := by
        rw [show (-(2 * J : ℤ)) = -((2 * J : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
        push_cast; rw [← pow_mul, mul_comm]
      have htail : (coveringNum S r₁ : ℝ≥0∞).toReal *
          Real.exp (-(3 * (m : ℝ) * σMin ^ 2 * ε) / (256 * CInf ^ 2 * M ^ 2)) ≤
          (2 : ℝ) ^ (-(2 * J : ℤ)) := by
        rw [← hinv_eq]
        have hexp_le : Real.exp (-(3 * (m : ℝ) * σMin ^ 2 * ε) / (256 * CInf ^ 2 * M ^ 2)) ≤
            (Real.exp t)⁻¹ := by
          rw [show -(3 * (m : ℝ) * σMin ^ 2 * ε) / (256 * CInf ^ 2 * M ^ 2) = -((m : ℝ) * E) by
            rw [neg_div, hexp_eq], Real.exp_neg]
          exact inv_anti₀ (Real.exp_pos t) (Real.exp_le_exp.mpr hmE_ge)
        calc (coveringNum S r₁ : ℝ≥0∞).toReal *
              Real.exp (-(3 * (m : ℝ) * σMin ^ 2 * ε) / (256 * CInf ^ 2 * M ^ 2))
            ≤ (x + 3) * (Real.exp t)⁻¹ :=
              mul_le_mul hcov_x hexp_le (Real.exp_pos _).le (by positivity)
          _ ≤ (Real.exp t / (((2 ^ J : ℕ) : ℝ) ^ 2)) * (Real.exp t)⁻¹ :=
              mul_le_mul_of_nonneg_right
                ((le_div_iff₀ (by positivity : (0 : ℝ) < ((2 ^ J : ℕ) : ℝ) ^ 2)).mpr
                  hpoly_le_exp)
                (by positivity)
          _ = (((2 ^ J : ℕ) : ℝ) ^ 2)⁻¹ := by
              rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ (Real.exp_pos t).ne', one_mul]
      have hdiv_eq : ∀ u : Grid (2 ^ J) → ℝ,
          gridL2NormSq u / (((2 ^ J : ℕ) ^ 2 : ℝ)) =
            gridL2NormSq u / (2 : ℝ) ^ (2 * J) := fun u ↦ by
        congr 1; push_cast; rw [← pow_mul, mul_comm]
      refine (sub_le_sub_left htail 1).trans (hth1.trans (uniformSubsetProb_mono fun Λ _ hΛ ↦ ?_))
      rw [← hdiv_eq]
      push_cast at hΛ ⊢
      refine hΛ.trans_eq ?_
      dsimp [ε, E]
      simp only [mul_zero, zero_mul, zero_pow two_ne_zero, add_zero, Real.sqrt_zero]
      ring
  · let a₀ : ℝ := theorem2MinExponent M
    let D : ℝ := bsplineTVConst r_ord * Cf
    have hCW1 : 1 ≤ bsplineTVConst r_ord := one_le_bsplineTVConst hr_ord
    have hD_pos : 0 < D := mul_pos (lt_of_lt_of_le zero_lt_one hCW1) hCf_pos
    let S₀ : ℝ := 5 * (4 * a₀ + 2) * max D 1 * (1 + max D 1)
    let R : ℝ := 2 * Real.sqrt 2 * (4 + 3 * Real.sqrt S₀)
    let a : ℝ := max 1 (R ^ 2 / (20 * D * (1 + D)))
    refine ⟨a, le_max_left 1 _, ?_⟩
    intro J m L hJ hm1 hm2 hL β σMin CInf hβ A hA1 lam Υ hA2 f g uStar hf_feas hf_wav huStar
    have hN : 2 ≤ 2 ^ J := by
      have hpow : 2 ^ 1 ≤ 2 ^ J := Nat.pow_le_pow_right (by decide) hJ
      simpa using hpow
    obtain ⟨hσ, hCInf, _⟩ := assumptionA1_pos_and_le (by omega) hA1
    have hth := theorem2_discrete_error hN hm1 hm2 hr_ord hL (le_refl a₀) hβ hM hCf_pos.le
      hA1 hA2 hf_feas hf_wav huStar
    have hinv_eq : (((2 ^ J : ℕ) : ℝ) ^ 2)⁻¹ = (2 : ℝ) ^ (-(2 * J : ℤ)) := by
      rw [show (-(2 * J : ℤ)) = -((2 * J : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
      push_cast; rw [← pow_mul, mul_comm]
    have hdiv_eq : ∀ u : Grid (2 ^ J) → ℝ,
        gridL2NormSq u / (((2 ^ J : ℕ) ^ 2 : ℝ)) = gridL2NormSq u / (2 : ℝ) ^ (2 * J) := fun u ↦ by
      congr 1; push_cast; rw [← pow_mul, mul_comm]
    have hconst_le : 2 * Real.sqrt 2 * theorem2Const a₀ β (bsplineTVConst r_ord) Cf M σMin CInf ≤
        (64 * CInf ^ 2 * M ^ 2 / (3 * σMin ^ 2)) *
          (4 + 3 * Real.sqrt (5 * (4 * a + max (1 - β) 1) * D * (1 + D))) := by
      rw [theorem2Const_def]
      have hb_le2 : max (1 - β) 1 ≤ 2 := max_le (by linarith) (by norm_num)
      have hb_ge1 : 1 ≤ max (1 - β) 1 := le_max_right _ _
      have ha₀1 : 1 ≤ a₀ := one_le_theorem2MinExponent M
      have hS_le : 5 * (4 * a₀ + max (1 - β) 1) * max D 1 * (1 + max D 1) ≤ S₀ := by
        dsimp [S₀]
        have h1 : 0 ≤ 5 * max D 1 * (1 + max D 1) := by positivity
        nlinarith
      have hR_ge : 2 * Real.sqrt 2 * (4 + 3 * Real.sqrt (5 * (4 * a₀ + max (1 - β) 1) *
          max D 1 * (1 + max D 1))) ≤ R := by
        dsimp [R]; gcongr
      have hR_nn : 0 ≤ R := by dsimp [R]; positivity
      have h20 : R ^ 2 ≤ 20 * a * D * (1 + D) := by
        have hdiv : R ^ 2 / (20 * D * (1 + D)) ≤ a := le_max_right _ _
        have hden : 0 < 20 * D * (1 + D) := by positivity
        exact (div_le_iff₀ hden).mp hdiv |>.trans_eq (by ring)
      have h5 : R ^ 2 ≤ 5 * (4 * a + max (1 - β) 1) * D * (1 + D) := by
        have : 0 ≤ 5 * max (1 - β) 1 * D * (1 + D) := by positivity
        nlinarith
      have hsqrt_ge : R ≤ Real.sqrt (5 * (4 * a + max (1 - β) 1) * D * (1 + D)) :=
        Real.le_sqrt_of_sq_le h5
      have hbrack : R ≤ 4 + 3 * Real.sqrt (5 * (4 * a + max (1 - β) 1) * D * (1 + D)) := by
        linarith [hR_nn]
      have hbrack' : 2 * Real.sqrt 2 * (4 + 3 * Real.sqrt (5 * (4 * a₀ + max (1 - β) 1) *
          max D 1 * (1 + max D 1))) ≤
          4 + 3 * Real.sqrt (5 * (4 * a + max (1 - β) 1) * D * (1 + D)) :=
        hR_ge.trans hbrack
      calc 2 * Real.sqrt 2 * ((64 * CInf ^ 2 * M ^ 2 / (3 * σMin ^ 2)) *
            (4 + 3 * Real.sqrt (5 * (4 * a₀ + max (1 - β) 1) * max D 1 * (1 + max D 1))))
          = (64 * CInf ^ 2 * M ^ 2 / (3 * σMin ^ 2)) *
              (2 * Real.sqrt 2 * (4 + 3 * Real.sqrt (5 * (4 * a₀ + max (1 - β) 1) *
                max D 1 * (1 + max D 1)))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hbrack' (by positivity)
    rw [hinv_eq] at hth
    refine hth.trans (uniformSubsetProb_mono fun Λ _ hbound ↦ ?_)
    rw [← hdiv_eq]
    have hrate := dyadic_rate_factor_eq J m β
    have hfac_nn : 0 ≤ ((m : ℝ) / (2 : ℝ) ^ (2 * J)) ^ (-(1 / 2 : ℝ)) *
        (J : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(J : ℝ) * min ((1 + β) / 2) (1 / 2)) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (Real.rpow_nonneg (by norm_num) _)
    push_cast at hbound ⊢
    rw [zero_pow two_ne_zero, mul_zero, add_zero] at hbound
    have hrhs_eq : theorem2Const a₀ β (bsplineTVConst r_ord) Cf M σMin CInf *
          ((m : ℝ) / ((2 : ℝ) ^ J) ^ 2) ^ (-(1 / 2 : ℝ)) *
          (((2 : ℝ) ^ J) ^ 2) ^ (-min (1 + β) 1 / 4) *
          Real.logb 2 (((2 : ℝ) ^ J) ^ 2) ^ (3 / 2 : ℝ) =
        (2 * Real.sqrt 2 * theorem2Const a₀ β (bsplineTVConst r_ord) Cf M σMin CInf) *
          (((m : ℝ) / (2 : ℝ) ^ (2 * J)) ^ (-(1 / 2 : ℝ)) *
            (J : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-(J : ℝ) * min ((1 + β) / 2) (1 / 2))) := by
      calc theorem2Const a₀ β (bsplineTVConst r_ord) Cf M σMin CInf *
            ((m : ℝ) / ((2 : ℝ) ^ J) ^ 2) ^ (-(1 / 2 : ℝ)) *
            (((2 : ℝ) ^ J) ^ 2) ^ (-min (1 + β) 1 / 4) *
            Real.logb 2 (((2 : ℝ) ^ J) ^ 2) ^ (3 / 2 : ℝ)
          = theorem2Const a₀ β (bsplineTVConst r_ord) Cf M σMin CInf *
              (((m : ℝ) / ((2 : ℝ) ^ J) ^ 2) ^ (-(1 / 2 : ℝ)) *
                (((2 : ℝ) ^ J) ^ 2) ^ (-min (1 + β) 1 / 4) *
                Real.logb 2 (((2 : ℝ) ^ J) ^ 2) ^ (3 / 2 : ℝ)) := by ring
        _ = _ := by rw [hrate]; ring
    rw [hrhs_eq] at hbound
    refine hbound.trans ?_
    dsimp only [D] at hconst_le
    exact (mul_le_mul_of_nonneg_right hconst_le hfac_nn).trans_eq (by ring)

/-! ### 4. Joint Non-Vacuity Witness on an Intended-Domain Restoration Problem -/

/-- Joint non-vacuity check instantiating all hypotheses of `theorem2_discrete_error` on a concrete
non-degenerate domain instance ($2 \times 2$ grid, order-$2$ piecewise linear B-spline framelet
transform, non-constant image $\mathbf{f}$, and identity sensing operator $\mathbf{A} = \mathbf{I}$)
together with an explicit minimizer family satisfying the high-probability $\ell_2$ bound. -/
theorem theorem2_nonvacuous_witness :
    ∃ (r_ord N m L : ℕ) (a β Cf M σMin CInf η : ℝ)
      (A : Matrix (Grid N) (Grid N) ℝ)
      (lam : ℕ → BandIdx r_ord → Grid N → ℝ) (Υ : ℕ → BandIdx r_ord → Grid N → ℕ)
      (f : Grid N → ℝ) (g uStar : Finset (Grid N) → Grid N → ℝ),
      2 ≤ N ∧ 1 ≤ m ∧ m ≤ N ^ 2 ∧ 1 ≤ r_ord ∧ 1 ≤ L ∧
      theorem2MinExponent M ≤ a ∧ -1 ≤ β ∧ β < 1 ∧ 0 < M ∧ 0 < Cf ∧
      AssumptionA1 A σMin CInf ∧ AssumptionA2 L β lam Υ ∧
      (∀ Λ ∈ (Finset.univ : Finset (Grid N)).powersetCard m, f ∈ FeasibleSet A Λ (g Λ) M η) ∧
      weightedWaveletL1Norm (bsplineMask2D r_ord) L lam f ≤ Cf * (N : ℝ) ∧
      (∀ Λ ∈ (Finset.univ : Finset (Grid N)).powersetCard m,
        IsWaveletFrameMinimizer (bsplineMask2D r_ord) L lam A Λ (g Λ) M η (uStar Λ)) ∧
      (∃ k₁ k₂ : Grid N, f k₁ ≠ f k₂) ∧
      1 - (N ^ 2 : ℝ)⁻¹ ≤ uniformSubsetProb N m (fun Λ ↦
        gridL2NormSq (uStar Λ - f) / (N ^ 2 : ℝ) ≤
          theorem2Const a β (bsplineTVConst r_ord) Cf M σMin CInf *
              ((m : ℝ) / (N ^ 2 : ℝ)) ^ (-(1 / 2 : ℝ)) *
            (N ^ 2 : ℝ) ^ (-min (1 + β) 1 / 4) * (Real.logb 2 (N ^ 2 : ℝ)) ^ (3 / 2 : ℝ) +
          (16 / 3 : ℝ) * σMin ^ (-2 : ℤ) * η ^ 2) := by
  classical
  let f₀ : Grid 2 → ℝ := fun k ↦ if k.1.val = 0 then 0 else 1
  let lam₀ : ℕ → BandIdx 2 → Grid 2 → ℝ := fun _ _ _ ↦ 1
  let Υ₀ : ℕ → BandIdx 2 → Grid 2 → ℕ := fun _ _ _ ↦ 0
  let g₀ : Finset (Grid 2) → Grid 2 → ℝ := fun _ ↦ f₀
  let Cf₀ : ℝ := max (weightedWaveletL1Norm (bsplineMask2D 2) 1 lam₀ f₀) 1
  have hCf₀_pos : 0 < Cf₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hA1 : AssumptionA1 (N := 2) (1 : Matrix (Grid 2) (Grid 2) ℝ) 1 1 :=
    assumptionA1_identity (by omega)
  have hA2 : AssumptionA2 (r := 2) (N := 2) 1 0 lam₀ Υ₀ := by
    rw [assumptionA2_iff]; intro _ _ _ _ _
    refine ⟨by simp [lam₀, Υ₀], ?_⟩
    rw [Nat.cast_zero]
    exact mul_nonneg (by norm_num) (Real.logb_nonneg one_lt_two (by norm_num))
  have hf_feas : ∀ Λ ∈ (Finset.univ : Finset (Grid 2)).powersetCard 2,
      f₀ ∈ FeasibleSet (1 : Matrix (Grid 2) (Grid 2) ℝ) Λ (g₀ Λ) 1 1 := fun Λ _ ↦ by
    rw [mem_feasibleSet_iff]
    refine ⟨fun k ↦ by dsimp [f₀]; split_ifs <;> norm_num, ?_⟩
    simp [g₀, Matrix.one_mulVec]
  have hf_wav : weightedWaveletL1Norm (bsplineMask2D 2) 1 lam₀ f₀ ≤ Cf₀ * (2 : ℝ) := by
    have h1 : weightedWaveletL1Norm (bsplineMask2D 2) 1 lam₀ f₀ ≤ Cf₀ := le_max_left _ _
    nlinarith
  let uStar : Finset (Grid 2) → Grid 2 → ℝ := fun Λ ↦
    if hΛ : Λ ∈ (Finset.univ : Finset (Grid 2)).powersetCard 2 then
      (exists_waveletFrameMinimizer (bsplineMask2D 2) 1 lam₀ 1 Λ (g₀ Λ) 1 1
        ⟨f₀, hf_feas Λ hΛ⟩).choose
    else f₀
  have huStar : ∀ Λ ∈ (Finset.univ : Finset (Grid 2)).powersetCard 2,
      IsWaveletFrameMinimizer (bsplineMask2D 2) 1 lam₀ 1 Λ (g₀ Λ) 1 1 (uStar Λ) := by
    intro Λ hΛ
    dsimp [uStar]
    split_ifs
    exact (exists_waveletFrameMinimizer (bsplineMask2D 2) 1 lam₀ 1 Λ (g₀ Λ) 1 1
      ⟨f₀, hf_feas Λ hΛ⟩).choose_spec
  have hprob := theorem2_discrete_error (r_ord := 2) (N := 2) (m := 2) (L := 1) (by omega)
    (by omega) (by decide) (by omega) (by omega) (a := 1) (β := 0) (Cf := Cf₀) (M := 1)
    (σMin := 1) (CInf := 1) (η := 1) (by rw [theorem2MinExponent_eq_one_of_one_le le_rfl])
    (by norm_num) zero_lt_one hCf₀_pos.le hA1 hA2 hf_feas hf_wav huStar
  refine ⟨2, 2, 2, 1, 1, 0, Cf₀, 1, 1, 1, 1, 1, lam₀, Υ₀, f₀, g₀, uStar,
    by omega, by omega, by decide, by omega, by omega,
    by rw [theorem2MinExponent_eq_one_of_one_le le_rfl], by norm_num, by norm_num, zero_lt_one,
    hCf₀_pos, hA1, hA2, hf_feas, hf_wav, huStar,
    ⟨(⟨0, by decide⟩, ⟨0, by decide⟩), (⟨1, by decide⟩, ⟨0, by decide⟩), by simp [f₀]⟩,
    hprob⟩

end Papers.arxiv_2208_10416
