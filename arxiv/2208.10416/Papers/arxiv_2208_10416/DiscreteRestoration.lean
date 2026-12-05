module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian-Feng Cai, Jae Kyu Choi, Jianbin Yang,
   "Approximation Theory of Wavelet Frame Based Image Restoration", arXiv:2208.10416,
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

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Discrete Wavelet Frame Restoration: Existence, Full-Observation Stability, and Rate Bounds

Existence of minimizers to the wavelet frame analysis model,
deterministic full-observation stability and uniqueness ($\rho = 1$, $\eta = 0$), the general
high-probability discrete $\ell_2$ restoration error bound, its noise-free dyadic
specialization, and a joint non-vacuity witness
on an intended-domain $2^J \times 2^J$ tensor-product B-spline image restoration problem for
Jian-Feng Cai, Jae Kyu Choi, and Jianbin Yang, *Approximation Theory of Wavelet Frame Based Image
Restoration* (`arXiv:2208.10416`), proved under standard Lean axioms.

## Main declarations

* `exists_waveletFrameMinimizer`: existence of a minimizer in `FeasibleSet A Λ g M η` when the
  feasible set is nonempty and $0 \le M$.
* `full_observation_error_le`, `full_observation_eq_of_eta_zero`: deterministic $\rho = 1$
  stability $4 \sigma_{\min}^{-2}(\mathbf{A}) \eta^2$ and uniqueness when $\eta = 0$.
* `theorem2_discrete_error`: high-probability discrete $\ell_2$ restoration error bound for
  tensor-product B-spline wavelet frame restoration.
* `theorem2_discrete_error_paper_const`: specialization recovering the exact paper constant when
  $1 \le M$ and $1 \le C_{\mathbf{W}} C_{\mathbf{f}}$.
* `theorem2_discrete_error_noiseFree_dyadic`: noise-free ($\eta = 0$) dyadic ($N = 2^J$)
  specialization.
* `theorem2_nonvacuous_witness`: joint satisfiability witness verifying all hypotheses of
  `theorem2_discrete_error` on a concrete non-trivial image, matrix, and B-spline framelet setup.
-/

public section

open Finset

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
  change Continuous fun u : Grid N → ℝ ↦
    ∑ n : Grid N, periodize2D N (reflect2D (multilevelFilter a l α))
      ((k.1 : ℤ) - (n.1 : ℤ), (k.2 : ℤ) - (n.2 : ℤ)) * u n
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
