/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -R. Chazottes, P. Collet, S. Méléard,
   "Large population limit of the spectrum of killed birth-and-death processes",
   arXiv:2204.10748, https://arxiv.org/abs/2204.10748, DOI:
   https://doi.org/10.1016/j.jfa.2023.110092. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10748.BranchingOperator
public import Papers.arxiv_2204_10748.Defs
public import Papers.arxiv_2204_10748.DiscreteJacobi
public import Papers.arxiv_2204_10748.DiscreteSpectrum
public import Papers.arxiv_2204_10748.EigenvectorDecay
public import Papers.arxiv_2204_10748.HarmonicDiscretization
public import Papers.arxiv_2204_10748.HarmonicOperator

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2204_10748.BranchingLimit
import Papers.arxiv_2204_10748.HarmonicLimit
import Papers.arxiv_2204_10748.QuasiEigenmodes

/-!
# Spectral Accumulation Set, Quasi-Modes for $S_1$ and $S_2$, and Uniform Eigenvalue Bounds

This module formalizes the spectral accumulation set $G$, the quasi-mode constructions for
$S_2$ and $S_1$, the vanishing of the principal eigenvalue $\rho_0^{(K)} \to 0$, and the uniform
upper bound on each eigenvalue sequence $\rho_j^{(K)}$ from Chazottes–Collet–Méléard
(`arXiv:2204.10748`):

* The spectral accumulation set `BirthDeathRates.accSpectrumSet` ($G$, lines 744–748) and its
  subsequence characterization (`BirthDeathRates.mem_accSpectrumSet_iff_subseq`) together with a
  finite-index accumulation criterion (`BirthDeathRates.mem_accSpectrumSet_of_exists_index_bound`).
* Proposition `\label{prop-quasi-S2}` (lines 1128–1166): normalized eigenvectors of $\mathcal{M}_0$
  are quasi-eigenvectors of $\mathcal{L}_K$ localized on $\{n \le n_\ell(K)\}$
  (`BirthDeathRates.prop_quasi_S2`).
* Proposition `\label{prop-quasi-S1}` (lines 1168–1200): normalized discretized Hermite
  eigenfunctions `BirthDeathRates.quasiModeS1` are quasi-eigenvectors of $\mathcal{L}_K$ localized
  on $\{n \ge n_r(K)\}$ (`BirthDeathRates.prop_quasi_S1`).
* Nearby spectral sequences for every $\rho \in S_1 \cup S_2$
  (`BirthDeathRates.exists_rhoSeq_tendsto_of_mem_setS2`,
  `BirthDeathRates.exists_rhoSeq_tendsto_of_mem_setS1`,
  `BirthDeathRates.exists_rhoSeq_tendsto_of_mem_union`), vanishing of the principal eigenvalue
  $\rho_0^{(K)} \to 0$ (`BirthDeathRates.tendsto_rhoSeq_zero`, line 830), and Corollary
  `\label{cfini}` (lines 759–779) establishing $\limsup_{K \to \infty} \rho_j^{(K)} < +\infty$
  (`BirthDeathRates.bddAbove_rhoSeq`, `BirthDeathRates.isBoundedUnder_rhoSeq`,
  `BirthDeathRates.limsup_rhoSeq_lt_top`).

All results in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2204.10748».BirthDeathRates.accSpectrumSet`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.mem_accSpectrumSet_iff_subseq`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.mem_accSpectrumSet_of_exists_index_bound`:
  spectral accumulation set $G$ and accumulation criteria.
* `Papers.«arxiv-2204.10748».BirthDeathRates.normEigenvectorM0_mem_calLK_domain`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.tendsto_calLK_normEigenvectorM0`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.tendsto_tail_sq_normEigenvectorM0`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.prop_quasi_S2`: quasi-modes for $S_2$.
* `Papers.«arxiv-2204.10748».BirthDeathRates.projP_hoEigenfunLp_mem_calLK_domain`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.quasiModeS1`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.prop_quasi_S1`: quasi-modes for $S_1$.
* `Papers.«arxiv-2204.10748».BirthDeathRates.exists_rhoSeq_tendsto_of_mem_setS2`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.exists_rhoSeq_tendsto_of_mem_setS1`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.tendsto_rhoSeq_zero`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.bddAbove_rhoSeq`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.isBoundedUnder_rhoSeq`,
  `Papers.«arxiv-2204.10748».BirthDeathRates.limsup_rhoSeq_lt_top`: nearby eigenvalues,
  principal eigenvalue convergence, and uniform upper bounds.

## Source correspondence

* Section 3.3, lines 744–748: `BirthDeathRates.accSpectrumSet`,
  `BirthDeathRates.mem_accSpectrumSet_iff_subseq`.
* Section 3.3, Corollary `\label{cfini}` (lines 759–779): `BirthDeathRates.bddAbove_rhoSeq`,
  `BirthDeathRates.isBoundedUnder_rhoSeq`, `BirthDeathRates.limsup_rhoSeq_lt_top`.
* Section 3.3, line 830 ($\rho_0^{(K)} \to 0$): `BirthDeathRates.tendsto_rhoSeq_zero`.
* Section 4, Proposition `\label{prop-quasi-S2}` (lines 1128–1166):
  `BirthDeathRates.prop_quasi_S2`.
* Section 4, Proposition `\label{prop-quasi-S1}` (lines 1168–1200):
  `BirthDeathRates.prop_quasi_S1`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace LinearPMap

namespace Papers.arxiv_2204_10748

section GeneralHelpers

private lemma tendsto_pnat_coe_real : Tendsto (fun K : ℕ+ ↦ (K : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun b ↦
    ⟨⟨max b 1, by omega⟩, fun K hK ↦ (le_max_left b 1).trans hK⟩)

private lemma lp_norm_sq_eq_tsum (u : l2Seq) : ‖u‖ ^ 2 = ∑' n : ℕ+, ‖u n‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) u
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

private lemma summable_norm_sq_of_l2Seq (u : l2Seq) : Summable (fun n : ℕ+ ↦ ‖u n‖ ^ 2) := by
  have h := lp.memℓp u
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)] at h
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

private def natEquivPNatQ : ℕ ≃ ℕ+ where
  toFun k := ⟨k + 1, Nat.succ_pos k⟩
  invFun n := (n : ℕ) - 1
  left_inv _ := by simp
  right_inv n := PNat.eq (by change ((n : ℕ) - 1) + 1 = (n : ℕ); exact Nat.sub_add_cancel n.pos)

private def pnatFinsetLt (N : ℕ) : Finset ℕ+ :=
  (Finset.range N).image natEquivPNatQ

private lemma mem_pnatFinsetLt_of_lt {N : ℕ} {n : ℕ+} (hn : (n : ℕ) < N) :
    n ∈ pnatFinsetLt N := by
  rw [pnatFinsetLt, Finset.mem_image]
  refine ⟨(n : ℕ) - 1, Finset.mem_range.mpr (by have := n.pos; omega), ?_⟩
  exact natEquivPNatQ.apply_symm_apply n

private lemma card_pnatFinsetLt_le (N : ℕ) : (pnatFinsetLt N).card ≤ N :=
  Finset.card_image_le.trans (by rw [Finset.card_range])

private lemma summable_pnat_pow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℕ+ ↦ q ^ (n : ℕ)) := by
  rw [← natEquivPNatQ.summable_iff]
  exact ((summable_geometric_of_lt_one hq0 hq1).mul_right q).congr fun k ↦ (pow_succ q k).symm

private lemma summable_pnat_add_one_pow_four_mul_pow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Summable (fun n : ℕ+ ↦ ((n : ℝ) + 1) ^ 4 * q ^ (n : ℕ)) := by
  let s : ℝ := Real.sqrt q
  have hs0 : 0 < s := Real.sqrt_pos.mpr hq0
  have hs1 : s < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hq0.le hq1
  have hlim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2) ^ 4 * s ^ (k + 1)) atTop (𝓝 0) := by
    have h1 := tendsto_pow_const_div_const_pow_of_one_lt 4 (one_lt_inv_iff₀.mpr ⟨hs0, hs1⟩)
    have h2 := (h1.comp (tendsto_add_atTop_nat 2)).const_mul s⁻¹
    rw [mul_zero] at h2
    refine h2.congr fun k ↦ ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat, inv_pow, div_inv_eq_mul]
    rw [pow_succ s (k + 1)]
    field_simp [hs0.ne']
  obtain ⟨N, hN⟩ := (hlim.eventually (Iio_mem_nhds one_pos)).exists_forall_of_atTop
  let M : ℝ := max 1 (∑ j ∈ Finset.range N, ((j : ℝ) + 2) ^ 4 * s ^ (j + 1))
  have hbd : ∀ k : ℕ, ((k : ℝ) + 2) ^ 4 * s ^ (k + 1) ≤ M := fun k ↦ by
    by_cases hk : N ≤ k
    · exact (hN k hk).le.trans (le_max_left _ _)
    · push Not at hk
      exact (Finset.single_le_sum (f := fun j : ℕ ↦ ((j : ℝ) + 2) ^ 4 * s ^ (j + 1))
        (fun _ _ ↦ by positivity) (Finset.mem_range.mpr hk)).trans (le_max_right _ _)
  rw [← natEquivPNatQ.summable_iff]
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (by positivity) (pow_nonneg hq0.le _))
    (fun k ↦ ?_) (((summable_geometric_of_lt_one hs0.le hs1).mul_right s).mul_left M)
  change (((k + 1 : ℕ) : ℝ) + 1) ^ 4 * q ^ (k + 1) ≤ M * (s ^ k * s)
  have hq_eq : q = s * s := (Real.mul_self_sqrt hq0.le).symm
  rw [hq_eq, mul_pow, show ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 by push_cast; ring,
    ← mul_assoc, ← pow_succ]
  exact mul_le_mul_of_nonneg_right (hbd k) (pow_nonneg hs0.le _)

private lemma tsum_ite_gt_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    (∑' n : ℕ+, if N < (n : ℕ) then q ^ (n : ℕ) else 0) ≤ q ^ N / (1 - q) := by
  have hsum_tail : Summable (fun n : ℕ+ ↦ if N < (n : ℕ) then q ^ (n : ℕ) else 0) :=
    (summable_pnat_pow hq0 hq1).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> [exact le_rfl; exact pow_nonneg hq0 _])
  rw [← natEquivPNatQ.tsum_eq]
  have hsum_nat : Summable (fun k : ℕ ↦ if N < k + 1 then q ^ (k + 1) else 0) :=
    natEquivPNatQ.summable_iff.mpr hsum_tail
  have hshift := (hasSum_nat_add_iff' (f := fun k : ℕ ↦ if N < k + 1 then q ^ (k + 1) else 0)
    N).mpr hsum_nat.hasSum
  have hfin : ∑ i ∈ Finset.range N, (if N < i + 1 then q ^ (i + 1) else 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ by rw [Finset.mem_range] at hi; omega
  rw [hfin, sub_zero] at hshift
  change (∑' k : ℕ, if N < k + 1 then q ^ (k + 1) else 0) ≤ _
  rw [← hshift.tsum_eq]
  have htsum_eq : (∑' j : ℕ, if N < j + N + 1 then q ^ (j + N + 1) else 0) =
      q ^ (N + 1) / (1 - q) := by
    have heq : (fun j : ℕ ↦ if N < j + N + 1 then q ^ (j + N + 1) else 0) =
        fun j : ℕ ↦ q ^ j * q ^ (N + 1) := by
      ext j
      rw [ite_eq_left_iff.mpr fun h ↦ by omega, add_assoc, pow_add]
    rw [heq, tsum_mul_right, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv, mul_comm]
  rw [htsum_eq]
  exact div_le_div_of_nonneg_right
    (by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hq0 _) hq1.le) (sub_pos.mpr hq1).le

private lemma tendsto_pnat_sq_mul_pow_nLeft {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun K : ℕ+ ↦ (K : ℝ) ^ 2 * r ^ BirthDeathRates.nLeft K) atTop (𝓝 0) := by
  have hlogr : Real.log r < 0 := Real.log_neg hr0 hr1
  have hlogK : Tendsto (fun K : ℕ+ ↦ Real.log (K : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_pnat_coe_real
  have hexp_lim : Tendsto (fun K : ℕ+ ↦
      Real.exp (2 * Real.log (K : ℝ) + (BirthDeathRates.nLeft K : ℝ) * Real.log r))
      atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp (tendsto_atBot.mpr fun M ↦ ?_)
    have hK_ev : ∀ᶠ K : ℕ+ in atTop,
        max (3 / (-Real.log r)) (max 1 (-M - Real.log r)) ≤ Real.log (K : ℝ) :=
      hlogK.eventually_ge_atTop _
    filter_upwards [hK_ev] with K hK
    have hneg_pos : 0 < -Real.log r := neg_pos.mpr hlogr
    have h1 : 3 ≤ Real.log (K : ℝ) * (-Real.log r) :=
      (div_le_iff₀ hneg_pos).mp (le_trans (le_max_left _ _) hK)
    have h2 : 1 ≤ Real.log (K : ℝ) :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hK)
    have h3 : -M - Real.log r ≤ Real.log (K : ℝ) :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hK)
    have hfloor : (Real.log (K : ℝ)) ^ 2 - 1 ≤ (BirthDeathRates.nLeft K : ℝ) := by
      rw [BirthDeathRates.nLeft_def]; linarith [Nat.sub_one_lt_floor ((Real.log (K : ℝ)) ^ 2)]
    have hmul : (BirthDeathRates.nLeft K : ℝ) * Real.log r ≤
        ((Real.log (K : ℝ)) ^ 2 - 1) * Real.log r :=
      mul_le_mul_of_nonpos_right hfloor hlogr.le
    have hfact : 2 + Real.log (K : ℝ) * Real.log r ≤ -1 := by linarith
    have hprod : Real.log (K : ℝ) * (2 + Real.log (K : ℝ) * Real.log r) ≤ -Real.log (K : ℝ) := by
      nlinarith
    linarith
  refine hexp_lim.congr fun K ↦ ?_
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr K.pos
  rw [Real.exp_add, show 2 * Real.log (K : ℝ) = ((2 : ℕ) : ℝ) * Real.log (K : ℝ) by norm_num,
    Real.exp_nat_mul, Real.exp_log hKpos, Real.exp_nat_mul, Real.exp_log hr0]

end GeneralHelpers

namespace BirthDeathRates

variable (R : BirthDeathRates)

/-! ### 0. Spectral Accumulation Set $G$ (Section 3.3, lines 744–748) -/

section AccSpectrumSet

/-- The spectral accumulation set $G = \bigcup_{j = 0}^\infty (\rho_j^{(K)})^{\mathrm{acc}}$
of accumulation points of the discrete eigenvalue sequences as $K \to \infty$
(Section 3.3, lines 744–748). -/
def accSpectrumSet : Set ℝ :=
  {ρ : ℝ | ∃ j : ℕ, MapClusterPt ρ atTop (fun K : ℕ+ ↦ R.rhoSeq K j)}

lemma accSpectrumSet_def :
    R.accSpectrumSet = {ρ : ℝ | ∃ j : ℕ, MapClusterPt ρ atTop (fun K : ℕ+ ↦ R.rhoSeq K j)} := by
  rfl

@[simp, grind =]
lemma mem_accSpectrumSet {ρ : ℝ} :
    ρ ∈ R.accSpectrumSet ↔ ∃ j : ℕ, MapClusterPt ρ atTop (fun K : ℕ+ ↦ R.rhoSeq K j) := by
  rfl

/-- Sequential characterization of $G$: $\rho \in G$ if and only if there exist an index $j \in
\mathbb{N}$ and a strictly increasing sequence $K : \mathbb{N} \to \mathbb{Z}_{>0}$ such that
$\rho_j^{(K_p)} \to \rho$ as $p \to \infty$. -/
theorem mem_accSpectrumSet_iff_subseq {ρ : ℝ} :
    ρ ∈ R.accSpectrumSet ↔
      ∃ j : ℕ, ∃ K : ℕ → ℕ+, StrictMono K ∧ Tendsto (fun p ↦ R.rhoSeq (K p) j) atTop (𝓝 ρ) := by
  constructor
  · rintro ⟨j, hcl⟩
    have hfreq : ∀ (ε : ℝ), 0 < ε → ∀ N : ℕ+, ∃ K : ℕ+, N ≤ K ∧ |R.rhoSeq K j - ρ| < ε := by
      intro ε hε N
      rw [mapClusterPt_iff_frequently] at hcl
      have h := (hcl (Metric.ball ρ ε) (Metric.ball_mem_nhds ρ hε)).and_eventually
        (eventually_ge_atTop N)
      obtain ⟨K, hKball, hKN⟩ := h.exists
      exact ⟨K, hKN, by rwa [Metric.mem_ball, Real.dist_eq] at hKball⟩
    have hstep : ∀ (p : ℕ) (N : ℕ+),
        ∃ K : ℕ+, N ≤ K ∧ |R.rhoSeq K j - ρ| < ((p : ℝ) + 1)⁻¹ :=
      fun p N ↦ hfreq ((p : ℝ) + 1)⁻¹ (by positivity) N
    let seq : ℕ → ℕ+ := Nat.rec
      (hstep 0 1).choose
      (fun p prev ↦ (hstep (p + 1) (prev + 1)).choose)
    have hseq_lt : ∀ p : ℕ, seq p < seq (p + 1) := fun p ↦ by
      have h := (hstep (p + 1) (seq p + 1)).choose_spec.1
      change seq p + 1 ≤ seq (p + 1) at h
      exact lt_of_lt_of_le (PNat.lt_add_right (seq p) 1) h
    have hseq_dist : ∀ p : ℕ, |R.rhoSeq (seq p) j - ρ| < ((p : ℝ) + 1)⁻¹ := fun p ↦ by
      cases p with
      | zero => exact (hstep 0 1).choose_spec.2
      | succ q => exact (hstep (q + 1) (seq q + 1)).choose_spec.2
    refine ⟨j, seq, strictMono_nat_of_lt_succ hseq_lt, ?_⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hinv : Tendsto (fun p : ℕ ↦ ((p : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun p ↦ by
      rw [Real.norm_eq_abs]; exact (hseq_dist p).le) hinv
  · rintro ⟨j, K, hmono, htend⟩
    refine ⟨j, ?_⟩
    have hK_ge : ∀ p : ℕ, p + 1 ≤ (K p : ℕ) := by
      intro p
      induction p with
      | zero => exact (K 0).pos
      | succ q ih =>
        have hlt : (K q : ℕ) < (K (q + 1) : ℕ) := hmono (Nat.lt_succ_self q)
        omega
    have hK_top : Tendsto K atTop atTop := tendsto_atTop_atTop.mpr fun b ↦
      ⟨(b : ℕ), fun p hp ↦ by change (b : ℕ) ≤ (K p : ℕ); have := hK_ge p; omega⟩
    have hcl_sub : ClusterPt ρ (map (fun p ↦ R.rhoSeq (K p) j) atTop) := by
      rw [ClusterPt, inf_eq_right.mpr htend]
      exact Filter.map_neBot
    have hle : map (fun p ↦ R.rhoSeq (K p) j) atTop ≤ map (fun M : ℕ+ ↦ R.rhoSeq M j) atTop := by
      rw [show (fun p ↦ R.rhoSeq (K p) j) = (fun M : ℕ+ ↦ R.rhoSeq M j) ∘ K from rfl,
        ← Filter.map_map]
      exact Filter.map_mono hK_top
    exact hcl_sub.mono hle

/-- If for every sufficiently large $K$ there exists an index $j < J$ (with $J$ independent of $K$)
such that $|\rho_j^{(K)} - \rho| \le \varepsilon_K \to 0$, then $\rho \in G$. -/
theorem mem_accSpectrumSet_of_exists_index_bound {ρ : ℝ} {J : ℕ} {ε : ℕ+ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hclose : ∀ᶠ K : ℕ+ in atTop, ∃ j < J, |R.rhoSeq K j - ρ| ≤ ε K) :
    ρ ∈ R.accSpectrumSet := by
  by_cases hJ : J = 0
  · subst hJ; obtain ⟨_, _, hj, _⟩ := hclose.exists; omega
  · by_contra hnot
    rw [R.mem_accSpectrumSet] at hnot
    push Not at hnot
    have hsep : ∀ j : Fin J, ∃ δ > 0, ∀ᶠ K : ℕ+ in atTop, δ ≤ |R.rhoSeq K j.1 - ρ| := by
      intro j
      have hnc := hnot j.1
      rw [mapClusterPt_iff_frequently] at hnc
      push Not at hnc
      obtain ⟨s, hs_nhds, hns⟩ := hnc
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hs_nhds
      refine ⟨δ, hδ, ?_⟩
      filter_upwards [hns] with K hK
      by_contra hlt; push Not at hlt
      exact hK (hball (by rwa [Metric.mem_ball, Real.dist_eq]))
    choose δ hδ_pos hδ_ev using hsep
    have hne : (Finset.univ : Finset (Fin J)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hJ⟩, Finset.mem_univ _⟩
    let δ₀ : ℝ := (Finset.univ : Finset (Fin J)).inf' hne δ
    have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hne).mpr fun j _ ↦ hδ_pos j
    have hall : ∀ᶠ K : ℕ+ in atTop, ∀ j : Fin J, δ₀ ≤ |R.rhoSeq K j.1 - ρ| :=
      eventually_all.mpr fun j ↦ (hδ_ev j).mono fun _ hK ↦
        (Finset.inf'_le δ (Finset.mem_univ j)).trans hK
    obtain ⟨K, ⟨j, hj, hle⟩, hfar, hlt⟩ :=
      (hclose.and (hall.and (hε.eventually (Iio_mem_nhds hδ₀_pos)))).exists
    linarith [hfar ⟨j, hj⟩]

end AccSpectrumSet

/-! ### 1. Quasi-Modes for $S_2$ (Proposition `\label{prop-quasi-S2}`, lines 1128–1166) -/

section QuasiModesS2

private lemma exists_norm_normEigenvectorM0_pow_le (m : ℕ+) :
    ∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1,
      ∀ n : ℕ+, ‖R.normEigenvectorM0 m n‖ ≤ C * r ^ (n : ℕ) := by
  obtain ⟨C, hC, hbd⟩ := R.exists_norm_normEigenvectorM0_le m
  let q : ℝ := derivWithin R.d (Set.Ici 0) 0 / derivWithin R.b (Set.Ici 0) 0
  have hq0 : 0 < q := div_pos R.derivWithin_d_zero_pos R.derivWithin_b_zero_pos
  have hq1 : q < 1 := (div_lt_one R.derivWithin_b_zero_pos).mpr R.d_deriv0_lt_b_deriv0
  refine ⟨C, hC, q ^ ((1 : ℝ) / 4),
    ⟨Real.rpow_pos_of_pos hq0 _, Real.rpow_lt_one hq0.le hq1 (by norm_num)⟩, fun n ↦ ?_⟩
  refine (hbd n).trans_eq ?_
  congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; congr 1; ring

/-- Every normalized eigenvector of $\mathcal{M}_0$ lies in $\mathrm{Dom}(\mathcal{L}_K)$ for
every $K \ge 1$. -/
theorem normEigenvectorM0_mem_calLK_domain (m : ℕ+) (K : ℕ+) :
    R.normEigenvectorM0 m ∈ (R.calLK K).domain :=
  R.mem_calLK_domain_of_exp_decay K (R.exists_norm_normEigenvectorM0_pow_le m)

private lemma exists_formalLK_sub_formalM0_head_bound :
    ∃ C > 0, ∀ (K n : ℕ+) (v : ℕ+ → ℂ), ((n : ℝ) + 1) / (K : ℝ) ≤ 1 →
      ‖R.formalLK K v n - R.formalM0 v n‖ ≤
        C * (((n : ℝ) + 1) ^ 2 / (K : ℝ)) *
          (‖v (n + 1)‖ + (if 1 < n then ‖v (n - 1)‖ else 0) + ‖v n‖) := by
  let b0 : ℝ := derivWithin R.b (Set.Ici 0) 0
  let d0 : ℝ := derivWithin R.d (Set.Ici 0) 0
  have hb0 : 0 < b0 := R.derivWithin_b_zero_pos
  have hd0 : 0 < d0 := R.derivWithin_d_zero_pos
  obtain ⟨Cb, hCb, hslope_b⟩ := R.exists_slope_b_sub_zero_le (M := 1) zero_le_one
  obtain ⟨Cd, hCd, hslope_d⟩ := R.exists_slope_d_sub_zero_le (M := 1) zero_le_one
  have hlam : ∀ (K n : ℕ+), (n : ℝ) / (K : ℝ) ≤ 1 →
      |R.lambdaRate K n - b0 * (n : ℝ)| ≤ Cb * ((n : ℝ) ^ 2 / (K : ℝ)) := fun K n hnK ↦ by
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr K.pos
    have hx : 0 ≤ (n : ℝ) / (K : ℝ) := by positivity
    have hrate : R.lambdaRate K n = (n : ℝ) * slope0 R.b ((n : ℝ) / (K : ℝ)) := by
      rw [R.lambdaRate_def, R.b_eqOn_mul_slope0 hx]; field_simp [hKpos.ne']
    rw [hrate, show (n : ℝ) * slope0 R.b ((n : ℝ) / (K : ℝ)) - b0 * (n : ℝ) =
        (n : ℝ) * (slope0 R.b ((n : ℝ) / (K : ℝ)) - b0) by ring, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (hslope_b _ ⟨hx, hnK⟩) (Nat.cast_nonneg _)).trans_eq (by ring)
  have hmu : ∀ (K n : ℕ+), (n : ℝ) / (K : ℝ) ≤ 1 →
      |R.muRate K n - d0 * (n : ℝ)| ≤ Cd * ((n : ℝ) ^ 2 / (K : ℝ)) := fun K n hnK ↦ by
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr K.pos
    have hx : 0 ≤ (n : ℝ) / (K : ℝ) := by positivity
    have hrate : R.muRate K n = (n : ℝ) * slope0 R.d ((n : ℝ) / (K : ℝ)) := by
      rw [R.muRate_def, R.d_eqOn_mul_slope0 hx]; field_simp [hKpos.ne']
    rw [hrate, show (n : ℝ) * slope0 R.d ((n : ℝ) / (K : ℝ)) - d0 * (n : ℝ) =
        (n : ℝ) * (slope0 R.d ((n : ℝ) / (K : ℝ)) - d0) by ring, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (hslope_d _ ⟨hx, hnK⟩) (Nat.cast_nonneg _)).trans_eq (by ring)
  let C1 : ℝ := (Cb * (d0 + Cd) + b0 * Cd) / Real.sqrt (b0 * d0)
  have hC1_pos : 0 < C1 := by positivity
  have hoff : ∀ (K n : ℕ+), ((n : ℝ) + 1) / (K : ℝ) ≤ 1 →
      |Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) -
          Real.sqrt (b0 * d0 * (n : ℝ) * ((n : ℝ) + 1))| ≤
        C1 * (((n : ℝ) + 1) ^ 2 / (K : ℝ)) := fun K n hnK ↦ by
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr K.pos
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr n.pos
    have hn_le : (n : ℝ) / (K : ℝ) ≤ 1 :=
      (div_le_div_of_nonneg_right (by linarith) hKpos.le).trans hnK
    have hn1_cast : ((n + 1 : ℕ+) : ℝ) = (n : ℝ) + 1 := by simp
    have hlam_n := hlam K n hn_le
    have hmu_n1 := hmu K (n + 1) (by rwa [hn1_cast])
    rw [hn1_cast] at hmu_n1
    have hmu_bd : R.muRate K (n + 1) ≤ (d0 + Cd) * ((n : ℝ) + 1) := by
      have h1 := (abs_sub_le_iff.mp hmu_n1).1
      have h2 : ((n : ℝ) + 1) ^ 2 / (K : ℝ) ≤ (n : ℝ) + 1 := by
        rw [sq, mul_div_assoc]; exact mul_le_of_le_one_right (by positivity) hnK
      nlinarith
    have hA0 : 0 ≤ R.lambdaRate K n * R.muRate K (n + 1) :=
      mul_nonneg (R.lambdaRate_pos K n).le (R.muRate_pos K (n + 1)).le
    have hB0 : 0 < b0 * d0 * (n : ℝ) * ((n : ℝ) + 1) := by positivity
    have hdiff_sq :
        |Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) -
            Real.sqrt (b0 * d0 * (n : ℝ) * ((n : ℝ) + 1))| *
          Real.sqrt (b0 * d0 * (n : ℝ) * ((n : ℝ) + 1)) ≤
        |R.lambdaRate K n * R.muRate K (n + 1) - b0 * d0 * (n : ℝ) * ((n : ℝ) + 1)| := by
      have hprod :
          |Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) -
              Real.sqrt (b0 * d0 * (n : ℝ) * ((n : ℝ) + 1))| *
            (Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) +
              Real.sqrt (b0 * d0 * (n : ℝ) * ((n : ℝ) + 1))) =
          |R.lambdaRate K n * R.muRate K (n + 1) - b0 * d0 * (n : ℝ) * ((n : ℝ) + 1)| := by
        rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), ← abs_mul]
        congr 1; nlinarith [Real.sq_sqrt hA0, Real.sq_sqrt hB0.le]
      rw [← hprod]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg _)) (abs_nonneg _)
    have hAB : |R.lambdaRate K n * R.muRate K (n + 1) - b0 * d0 * (n : ℝ) * ((n : ℝ) + 1)| ≤
        (Cb * (d0 + Cd) + b0 * Cd) * (n : ℝ) * (((n : ℝ) + 1) ^ 2 / (K : ℝ)) := by
      have hdecomp : R.lambdaRate K n * R.muRate K (n + 1) - b0 * d0 * (n : ℝ) * ((n : ℝ) + 1) =
          (R.lambdaRate K n - b0 * (n : ℝ)) * R.muRate K (n + 1) +
            (b0 * (n : ℝ)) * (R.muRate K (n + 1) - d0 * ((n : ℝ) + 1)) := by ring
      rw [hdecomp]
      have hdiv : (n : ℝ) ^ 2 / (K : ℝ) * ((n : ℝ) + 1) ≤
          (n : ℝ) * (((n : ℝ) + 1) ^ 2 / (K : ℝ)) := by
        rw [div_mul_eq_mul_div, mul_div_assoc']
        exact div_le_div_of_nonneg_right (by nlinarith) hKpos.le
      calc _ ≤ |R.lambdaRate K n - b0 * (n : ℝ)| * R.muRate K (n + 1) +
              (b0 * (n : ℝ)) * |R.muRate K (n + 1) - d0 * ((n : ℝ) + 1)| := by
            refine (abs_add_le _ _).trans_eq ?_
            rw [abs_mul, abs_mul, abs_of_pos (R.muRate_pos K (n + 1)),
              abs_of_pos (mul_pos hb0 hn_pos)]
        _ ≤ (Cb * ((n : ℝ) ^ 2 / (K : ℝ))) * ((d0 + Cd) * ((n : ℝ) + 1)) +
              (b0 * (n : ℝ)) * (Cd * (((n : ℝ) + 1) ^ 2 / (K : ℝ))) :=
            add_le_add (mul_le_mul hlam_n hmu_bd (R.muRate_pos K (n + 1)).le (by positivity))
              (mul_le_mul_of_nonneg_left hmu_n1 (by positivity))
        _ ≤ _ := by nlinarith [mul_pos hCb (add_pos hd0 hCd)]
    have hsqrt_ge : Real.sqrt (b0 * d0) * (n : ℝ) ≤
        Real.sqrt (b0 * d0 * (n : ℝ) * ((n : ℝ) + 1)) := by
      rw [show b0 * d0 * (n : ℝ) * ((n : ℝ) + 1) = (b0 * d0) * ((n : ℝ) * ((n : ℝ) + 1)) by ring,
        Real.sqrt_mul (mul_pos hb0 hd0).le]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      calc (n : ℝ) = Real.sqrt ((n : ℝ) ^ 2) := (Real.sqrt_sq hn_pos.le).symm
        _ ≤ Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) := Real.sqrt_le_sqrt (by nlinarith)
    have hdenom_pos : 0 < Real.sqrt (b0 * d0) * (n : ℝ) := by positivity
    have hstep := (le_div_iff₀ hdenom_pos).mpr
      ((mul_le_mul_of_nonneg_left hsqrt_ge (abs_nonneg _)).trans (hdiff_sq.trans hAB))
    exact hstep.trans_eq (by
      dsimp only [C1]; field_simp [hn_pos.ne', (Real.sqrt_pos.mpr (mul_pos hb0 hd0)).ne'])
  refine ⟨max C1 (Cb + Cd), lt_of_lt_of_le hC1_pos (le_max_left _ _), fun K n v hnK ↦ ?_⟩
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr K.pos
  have hn_le : (n : ℝ) / (K : ℝ) ≤ 1 :=
    (div_le_div_of_nonneg_right (by linarith) hKpos.le).trans hnK
  rw [R.formalLK_def, R.formalM0_def]
  set a1 : ℂ := ((Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) -
    Real.sqrt (b0 * d0 * (n : ℝ) * ((n : ℝ) + 1)) : ℝ) : ℂ) * v (n + 1)
  set a2 : ℂ := if 1 < n then
    ((Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n) -
      Real.sqrt (b0 * d0 * (n : ℝ) * ((n : ℝ) - 1)) : ℝ) : ℂ) * v (n - 1) else 0
  set a3 : ℂ := ((R.lambdaRate K n + R.muRate K n - (n : ℝ) * (b0 + d0) : ℝ) : ℂ) * v n
  have hsub_eq :
      ((Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) : ℂ) * v (n + 1) +
        (if 1 < n then (Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n) : ℂ) * v (n - 1)
          else 0) - ((R.lambdaRate K n + R.muRate K n : ℝ) : ℂ) * v n) -
      ((Real.sqrt (b0 * d0 * (n : ℝ) * ((n : ℝ) + 1)) : ℂ) * v (n + 1) +
        (if 1 < n then (Real.sqrt (b0 * d0 * (n : ℝ) * ((n : ℝ) - 1)) : ℂ) * v (n - 1)
          else 0) - (((n : ℝ) * (b0 + d0) : ℝ) : ℂ) * v n) = a1 + a2 - a3 := by
    dsimp only [a1, a2, a3]; split_ifs <;> push_cast <;> ring
  rw [hsub_eq]
  have ha1 : ‖a1‖ ≤ C1 * (((n : ℝ) + 1) ^ 2 / (K : ℝ)) * ‖v (n + 1)‖ := by
    dsimp only [a1]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hoff K n hnK) (norm_nonneg _)
  have ha2 : ‖a2‖ ≤ C1 * (((n : ℝ) + 1) ^ 2 / (K : ℝ)) * (if 1 < n then ‖v (n - 1)‖ else 0) := by
    dsimp only [a2]
    split_ifs with hn1
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hsub1_nat : ((n - 1 : ℕ+) : ℕ) = (n : ℕ) - 1 := by simp [PNat.sub_coe, hn1]
      have hsub1 : ((n - 1 : ℕ+) : ℝ) = (n : ℝ) - 1 := by
        rw [hsub1_nat, Nat.cast_sub (by have : 1 < (n : ℕ) := hn1; omega), Nat.cast_one]
      have hadd1 : (n - 1) + 1 = n := PNat.eq (by
        change ((n - 1 : ℕ+) : ℕ) + 1 = (n : ℕ)
        rw [hsub1_nat]; have : 1 < (n : ℕ) := hn1; omega)
      have hoff_prev := hoff K (n - 1) (by rw [hsub1, sub_add_cancel]; exact hn_le)
      rw [hadd1, hsub1, sub_add_cancel,
        show b0 * d0 * ((n : ℝ) - 1) * (n : ℝ) = b0 * d0 * (n : ℝ) * ((n : ℝ) - 1) by ring]
        at hoff_prev
      refine mul_le_mul_of_nonneg_right (hoff_prev.trans ?_) (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) (n : ℕ)]) hKpos.le)
        hC1_pos.le
    · simp
  have ha3 : ‖a3‖ ≤ (Cb + Cd) * (((n : ℝ) + 1) ^ 2 / (K : ℝ)) * ‖v n‖ := by
    dsimp only [a3]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [show R.lambdaRate K n + R.muRate K n - (n : ℝ) * (b0 + d0) =
        (R.lambdaRate K n - b0 * (n : ℝ)) + (R.muRate K n - d0 * (n : ℝ)) by ring]
    calc _ ≤ Cb * ((n : ℝ) ^ 2 / (K : ℝ)) + Cd * ((n : ℝ) ^ 2 / (K : ℝ)) :=
          (abs_add_le _ _).trans (add_le_add (hlam K n hn_le) (hmu K n hn_le))
      _ ≤ (Cb + Cd) * (((n : ℝ) + 1) ^ 2 / (K : ℝ)) := by
          rw [← add_mul]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) (n : ℕ)]) hKpos.le)
            (by positivity)
  have hfac : 0 ≤ (((n : ℝ) + 1) ^ 2 / (K : ℝ)) := by positivity
  have hif : 0 ≤ (if 1 < n then ‖v (n - 1)‖ else 0) := by split_ifs <;> positivity
  have hM1 : C1 * (((n : ℝ) + 1) ^ 2 / (K : ℝ)) ≤
      max C1 (Cb + Cd) * (((n : ℝ) + 1) ^ 2 / (K : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hfac
  have hM2 : (Cb + Cd) * (((n : ℝ) + 1) ^ 2 / (K : ℝ)) ≤
      max C1 (Cb + Cd) * (((n : ℝ) + 1) ^ 2 / (K : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hfac
  have ha1' := ha1.trans (mul_le_mul_of_nonneg_right hM1 (norm_nonneg _))
  have ha2' := ha2.trans (mul_le_mul_of_nonneg_right hM1 hif)
  have ha3' := ha3.trans (mul_le_mul_of_nonneg_right hM2 (norm_nonneg _))
  calc ‖a1 + a2 - a3‖ ≤ ‖a1‖ + ‖a2‖ + ‖a3‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ max C1 (Cb + Cd) * (((n : ℝ) + 1) ^ 2 / (K : ℝ)) *
          (‖v (n + 1)‖ + (if 1 < n then ‖v (n - 1)‖ else 0) + ‖v n‖) := by linarith

private lemma exists_formalLK_sub_formalM0_tail_bound (m : ℕ+) {C r : ℝ} (hC : 0 < C)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hv : ∀ n : ℕ+, ‖R.normEigenvectorM0 m n‖ ≤ C * r ^ (n : ℕ)) :
    ∃ B > 0, ∀ᶠ K : ℕ+ in atTop, ∀ n : ℕ+,
      ‖R.formalLK K (fun k ↦ R.normEigenvectorM0 m k) n -
          R.formalM0 (fun k ↦ R.normEigenvectorM0 m k) n‖ ≤
        B * (K : ℝ) * (Real.sqrt r) ^ (n : ℕ) := by
  obtain ⟨Ce, hCe, hexp_bd⟩ := R.exists_add_le_mul_exp (ε := 1) one_pos
  have hr0 : 0 < r := hr.1
  have hr1 : r < 1 := hr.2
  have hlogr : Real.log r < 0 := Real.log_neg hr0 hr1
  let B : ℝ := Ce * 2 * C * (2 + r⁻¹) + (m : ℝ) * R.rate2 * C
  refine ⟨B, by have := R.rate2_pos; positivity, ?_⟩
  have hinv_lim : Tendsto (fun K : ℕ+ ↦ ((K : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_pnat_coe_real
  filter_upwards [hinv_lim.eventually
    (Iio_mem_nhds (lt_min (Real.log_pos one_lt_two) (by linarith : 0 < -Real.log r / 2)))]
    with K hK n
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr K.pos
  have hexp_le2 : Real.exp ((K : ℝ))⁻¹ ≤ 2 :=
    (Real.exp_le_exp.mpr (le_trans hK.le (min_le_left _ _))).trans_eq (Real.exp_log two_pos)
  have hstep_le : Real.exp ((K : ℝ))⁻¹ * r ≤ Real.sqrt r := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr0]
    conv_lhs => rw [← Real.exp_log hr0, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [le_trans hK.le (min_le_right _ _)])
  have hsum_bd : ∀ k : ℕ+,
      R.lambdaRate K k + R.muRate K k ≤
        (K : ℝ) * Ce * (Real.exp ((K : ℝ))⁻¹) ^ (k : ℕ) := fun k ↦ by
    rw [R.lambdaRate_def, R.muRate_def, ← mul_add]
    calc (K : ℝ) * (R.b ((k : ℝ) / (K : ℝ)) + R.d ((k : ℝ) / (K : ℝ)))
        ≤ (K : ℝ) * (Ce * Real.exp (1 * ((k : ℝ) / (K : ℝ)))) :=
          mul_le_mul_of_nonneg_left (hexp_bd _ (by positivity)) hKpos.le
      _ = (K : ℝ) * Ce * (Real.exp ((K : ℝ))⁻¹) ^ (k : ℕ) := by
          rw [← mul_assoc, ← Real.exp_nat_mul]; congr 2; ring
  have hdiag_bd : ∀ k : ℕ+,
      (R.lambdaRate K k + R.muRate K k) * r ^ (k : ℕ) ≤
        (K : ℝ) * Ce * 2 * (Real.sqrt r) ^ (k : ℕ) := fun k ↦ by
    calc (R.lambdaRate K k + R.muRate K k) * r ^ (k : ℕ)
        ≤ (K : ℝ) * Ce * (Real.exp ((K : ℝ))⁻¹ * r) ^ (k : ℕ) := by
          rw [mul_pow, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hsum_bd k) (pow_nonneg hr0.le _)
      _ ≤ (K : ℝ) * Ce * (Real.sqrt r) ^ (k : ℕ) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hstep_le _) (by positivity)
      _ ≤ (K : ℝ) * Ce * 2 * (Real.sqrt r) ^ (k : ℕ) :=
          mul_le_mul_of_nonneg_right (by nlinarith [mul_pos hKpos hCe])
            (pow_nonneg (Real.sqrt_nonneg _) _)
  have hoff_bd : ∀ k : ℕ+,
      Real.sqrt (R.lambdaRate K k * R.muRate K (k + 1)) * r ^ (k : ℕ) ≤
        (K : ℝ) * Ce * 2 * (Real.sqrt r) ^ (k : ℕ) := fun k ↦ by
    have hlam : R.lambdaRate K k ≤ (K : ℝ) * Ce * (Real.exp ((K : ℝ))⁻¹) ^ (k : ℕ) := by
      linarith [hsum_bd k, R.muRate_pos K k]
    have hmu : R.muRate K (k + 1) ≤
        (K : ℝ) * Ce * (Real.exp ((K : ℝ))⁻¹) ^ ((k + 1 : ℕ+) : ℕ) := by
      linarith [hsum_bd (k + 1), R.lambdaRate_pos K (k + 1)]
    have hsq : R.lambdaRate K k * R.muRate K (k + 1) ≤
        ((K : ℝ) * Ce * 2 * (Real.exp ((K : ℝ))⁻¹) ^ (k : ℕ)) ^ 2 := by
      have hsucc : (Real.exp ((K : ℝ))⁻¹) ^ ((k + 1 : ℕ+) : ℕ) =
          Real.exp ((K : ℝ))⁻¹ * (Real.exp ((K : ℝ))⁻¹) ^ (k : ℕ) := pow_succ' _ _
      calc R.lambdaRate K k * R.muRate K (k + 1)
          ≤ ((K : ℝ) * Ce * (Real.exp ((K : ℝ))⁻¹) ^ (k : ℕ)) ^ 2 * Real.exp ((K : ℝ))⁻¹ := by
            have := mul_le_mul hlam hmu (R.muRate_pos _ _).le (by positivity)
            rw [hsucc] at this; linarith
        _ ≤ ((K : ℝ) * Ce * 2 * (Real.exp ((K : ℝ))⁻¹) ^ (k : ℕ)) ^ 2 := by
            have := mul_le_mul_of_nonneg_left (by linarith : Real.exp ((K : ℝ))⁻¹ ≤ 4)
              (sq_nonneg ((K : ℝ) * Ce * (Real.exp ((K : ℝ))⁻¹) ^ (k : ℕ)))
            linarith
    have hsqrt_le := (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    calc Real.sqrt (R.lambdaRate K k * R.muRate K (k + 1)) * r ^ (k : ℕ)
        ≤ (K : ℝ) * Ce * 2 * (Real.exp ((K : ℝ))⁻¹ * r) ^ (k : ℕ) := by
          rw [mul_pow, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hsqrt_le (pow_nonneg hr0.le _)
      _ ≤ (K : ℝ) * Ce * 2 * (Real.sqrt r) ^ (k : ℕ) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hstep_le _) (by positivity)
  have hLK_bd : ‖R.formalLK K (fun k ↦ R.normEigenvectorM0 m k) n‖ ≤
      Ce * 2 * C * (2 + r⁻¹) * (K : ℝ) * (Real.sqrt r) ^ (n : ℕ) := by
    have htri : ‖R.formalLK K (fun k ↦ R.normEigenvectorM0 m k) n‖ ≤
        ‖(Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) : ℂ) *
            R.normEigenvectorM0 m (n + 1)‖ +
          ‖if 1 < n then (Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n) : ℂ) *
              R.normEigenvectorM0 m (n - 1) else 0‖ +
          ‖((R.lambdaRate K n + R.muRate K n : ℝ) : ℂ) * R.normEigenvectorM0 m n‖ := by
      rw [R.formalLK_def]
      exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have h1 : ‖(Real.sqrt (R.lambdaRate K n * R.muRate K (n + 1)) : ℂ) *
        R.normEigenvectorM0 m (n + 1)‖ ≤
        (K : ℝ) * Ce * 2 * C * (Real.sqrt r) ^ (n : ℕ) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hvn1 : ‖R.normEigenvectorM0 m (n + 1)‖ ≤ C * r ^ (n : ℕ) :=
        (hv (n + 1)).trans (by
          change C * r ^ ((n : ℕ) + 1) ≤ C * r ^ (n : ℕ)
          rw [pow_succ]; exact mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_right (pow_nonneg hr0.le _) hr1.le) hC.le)
      have := mul_le_mul_of_nonneg_left (hoff_bd n) hC.le
      nlinarith [Real.sqrt_nonneg (R.lambdaRate K n * R.muRate K (n + 1))]
    have h2 : ‖if 1 < n then (Real.sqrt (R.lambdaRate K (n - 1) * R.muRate K n) : ℂ) *
        R.normEigenvectorM0 m (n - 1) else 0‖ ≤
        (K : ℝ) * Ce * 2 * C * r⁻¹ * (Real.sqrt r) ^ (n : ℕ) := by
      split_ifs with hn1
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        have hsub_nat : ((n - 1 : ℕ+) : ℕ) = (n : ℕ) - 1 := by simp [PNat.sub_coe, hn1]
        have hadd1 : (n - 1) + 1 = n := PNat.eq (by
          change ((n - 1 : ℕ+) : ℕ) + 1 = (n : ℕ)
          rw [hsub_nat]; have : 1 < (n : ℕ) := hn1; omega)
        have hpow_sr : (Real.sqrt r) ^ ((n - 1 : ℕ+) : ℕ) ≤ r⁻¹ * (Real.sqrt r) ^ (n : ℕ) := by
          have heq : (Real.sqrt r) ^ (n : ℕ) =
              Real.sqrt r * (Real.sqrt r) ^ ((n - 1 : ℕ+) : ℕ) := by
            conv_lhs => rw [← hadd1]
            exact pow_succ' _ _
          rw [heq, ← mul_assoc]
          have hge1 : (1 : ℝ) ≤ r⁻¹ * Real.sqrt r := (le_inv_mul_iff₀ hr0).mpr (by
            rw [mul_one]
            calc r = Real.sqrt (r ^ 2) := (Real.sqrt_sq hr0.le).symm
              _ ≤ Real.sqrt r := Real.sqrt_le_sqrt (by nlinarith))
          exact le_mul_of_one_le_left (pow_nonneg (Real.sqrt_nonneg _) _) hge1
        have hoff_prev := hoff_bd (n - 1)
        rw [hadd1] at hoff_prev
        have hmul := mul_le_mul_of_nonneg_left
          (hoff_prev.trans (mul_le_mul_of_nonneg_left hpow_sr (by positivity))) hC.le
        nlinarith [Real.sqrt_nonneg (R.lambdaRate K (n - 1) * R.muRate K n), hv (n - 1)]
      · rw [norm_zero]; positivity
    have h3 : ‖((R.lambdaRate K n + R.muRate K n : ℝ) : ℂ) * R.normEigenvectorM0 m n‖ ≤
        (K : ℝ) * Ce * 2 * C * (Real.sqrt r) ^ (n : ℕ) := by
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (add_pos (R.lambdaRate_pos K n) (R.muRate_pos K n)).le]
      have := mul_le_mul_of_nonneg_left (hdiag_bd n) hC.le
      nlinarith [add_pos (R.lambdaRate_pos K n) (R.muRate_pos K n), hv n]
    linarith
  have hM0_bd : ‖R.formalM0 (fun k ↦ R.normEigenvectorM0 m k) n‖ ≤
      (m : ℝ) * R.rate2 * C * (K : ℝ) * (Real.sqrt r) ^ (n : ℕ) := by
    have heig : R.formalM0 (fun k ↦ R.normEigenvectorM0 m k) n =
        ((-((m : ℝ) * R.rate2) : ℝ) : ℂ) * R.normEigenvectorM0 m n := by
      have h1 := R.opM0_apply ⟨R.normEigenvectorM0 m, R.normEigenvectorM0_mem_opM0_domain m⟩ n
      rw [R.opM0_normEigenvectorM0 m, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h1
      simpa only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_natCast] using h1.symm
    rw [heig, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_pos (mul_pos (Nat.cast_pos.mpr m.pos) R.rate2_pos)]
    have hr_le_sr : r ≤ Real.sqrt r :=
      (Real.sqrt_sq hr0.le).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast K.pos
    have hm_pos : 0 < (m : ℝ) * R.rate2 := mul_pos (Nat.cast_pos.mpr m.pos) R.rate2_pos
    calc (m : ℝ) * R.rate2 * ‖R.normEigenvectorM0 m n‖
        ≤ (m : ℝ) * R.rate2 * (C * r ^ (n : ℕ)) :=
          mul_le_mul_of_nonneg_left (hv n) hm_pos.le
      _ ≤ (m : ℝ) * R.rate2 * (C * (Real.sqrt r) ^ (n : ℕ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le hr_le_sr _) hC.le) hm_pos.le
      _ = (m : ℝ) * R.rate2 * C * 1 * (Real.sqrt r) ^ (n : ℕ) := by ring
      _ ≤ (m : ℝ) * R.rate2 * C * (K : ℝ) * (Real.sqrt r) ^ (n : ℕ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hK1 (by positivity)) (pow_nonneg (Real.sqrt_nonneg _) _)
  calc ‖R.formalLK K (fun k ↦ R.normEigenvectorM0 m k) n -
          R.formalM0 (fun k ↦ R.normEigenvectorM0 m k) n‖
      ≤ ‖R.formalLK K (fun k ↦ R.normEigenvectorM0 m k) n‖ +
          ‖R.formalM0 (fun k ↦ R.normEigenvectorM0 m k) n‖ := norm_sub_le _ _
    _ ≤ B * (K : ℝ) * (Real.sqrt r) ^ (n : ℕ) := by dsimp only [B]; linarith

/-- Quasi-eigenmode convergence for the $m$-th normalized eigenvector of $\mathcal{M}_0$:
$\|\mathcal{L}_K \hat{v}_m + m (b'(0) - d'(0)) \hat{v}_m\|_{\ell^2} \to 0$ as $K \to \infty$. -/
theorem tendsto_calLK_normEigenvectorM0 (m : ℕ+) :
    Tendsto (fun K : ℕ+ ↦
        ‖R.calLK K ⟨R.normEigenvectorM0 m, R.normEigenvectorM0_mem_calLK_domain m K⟩ +
          (((m : ℝ) * R.rate2 : ℝ) : ℂ) • R.normEigenvectorM0 m‖)
      atTop (𝓝 0) := by
  obtain ⟨Cv, hCv, r, hr, hv⟩ := R.exists_norm_normEigenvectorM0_pow_le m
  obtain ⟨Ch, hCh, hhead⟩ := R.exists_formalLK_sub_formalM0_head_bound
  obtain ⟨Bt, hBt, htail_ev⟩ := R.exists_formalLK_sub_formalM0_tail_bound m hCv hr hv
  have hr0 : 0 < r := hr.1
  have hr1 : r < 1 := hr.2
  have hsum_head : Summable (fun n : ℕ+ ↦ ((n : ℝ) + 1) ^ 4 * (r ^ 2) ^ (n : ℕ)) :=
    summable_pnat_add_one_pow_four_mul_pow (sq_pos_of_pos hr0) (by nlinarith)
  let S_head : ℝ := ∑' n : ℕ+, ((n : ℝ) + 1) ^ 4 * (r ^ 2) ^ (n : ℕ)
  let A_head : ℝ := Ch * (Cv * (2 + r⁻¹))
  suffices hsq : Tendsto (fun K : ℕ+ ↦
      ‖R.calLK K ⟨R.normEigenvectorM0 m, R.normEigenvectorM0_mem_calLK_domain m K⟩ +
        (((m : ℝ) * R.rate2 : ℝ) : ℂ) • R.normEigenvectorM0 m‖ ^ 2) atTop (𝓝 0) by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun K ↦ by simp only [Function.comp_apply, Real.sqrt_sq (norm_nonneg _)]
  have hhead_lim : Tendsto (fun K : ℕ+ ↦ (A_head / (K : ℝ)) ^ 2 * S_head) atTop (𝓝 0) := by
    have hinv : Tendsto (fun K : ℕ+ ↦ A_head / (K : ℝ)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, Function.comp_def, mul_zero] using
        (tendsto_inv_atTop_zero.comp tendsto_pnat_coe_real).const_mul A_head
    simpa only [sq, zero_mul] using (hinv.mul hinv).mul_const S_head
  have htail_lim : Tendsto (fun K : ℕ+ ↦
      Bt ^ 2 / (1 - r) * ((K : ℝ) ^ 2 * r ^ nLeft K)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pnat_sq_mul_pow_nLeft hr0 hr1).const_mul (Bt ^ 2 / (1 - r))
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
    (by simpa only [add_zero] using hhead_lim.add htail_lim)
  have hcut_ev : ∀ᶠ K : ℕ+ in atTop, ((nLeft K : ℝ) + 1) / (K : ℝ) ≤ 1 := by
    have h2 : Tendsto (fun K : ℕ+ ↦ (1 : ℝ) / (K : ℝ)) atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_def] using
        tendsto_inv_atTop_zero.comp tendsto_pnat_coe_real
    have hsum_lim : Tendsto (fun K : ℕ+ ↦ ((nLeft K : ℝ) + 1) / (K : ℝ)) atTop (𝓝 0) := by
      simpa only [add_zero] using (tendsto_nLeft_div_K.add h2).congr fun K ↦ (add_div _ _ _).symm
    exact (hsum_lim.eventually (Iio_mem_nhds one_pos)).mono fun _ hK ↦ hK.le
  filter_upwards [htail_ev, hcut_ev] with K htail hcut
  set w : l2Seq := R.calLK K ⟨R.normEigenvectorM0 m, R.normEigenvectorM0_mem_calLK_domain m K⟩ +
    (((m : ℝ) * R.rate2 : ℝ) : ℂ) • R.normEigenvectorM0 m
  have hw_apply : ∀ n : ℕ+,
      w n = R.formalLK K (fun k ↦ R.normEigenvectorM0 m k) n -
        R.formalM0 (fun k ↦ R.normEigenvectorM0 m k) n := fun n ↦ by
    have hM0 : R.formalM0 (fun k ↦ R.normEigenvectorM0 m k) n =
        (-((m : ℝ) * R.rate2) : ℂ) * R.normEigenvectorM0 m n := by
      have h1 := R.opM0_apply ⟨R.normEigenvectorM0 m, R.normEigenvectorM0_mem_opM0_domain m⟩ n
      rw [R.opM0_normEigenvectorM0 m, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h1
      exact h1.symm
    dsimp only [w]
    rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      R.calLK_apply K ⟨R.normEigenvectorM0 m, R.normEigenvectorM0_mem_calLK_domain m K⟩ n, hM0]
    push_cast; ring
  have hw_sum : Summable (fun n : ℕ+ ↦ ‖w n‖ ^ 2) := summable_norm_sq_of_l2Seq w
  have hsum_le : Summable (fun n : ℕ+ ↦ if (n : ℕ) ≤ nLeft K then ‖w n‖ ^ 2 else 0) :=
    hw_sum.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _])
  have hsum_gt : Summable (fun n : ℕ+ ↦ if nLeft K < (n : ℕ) then ‖w n‖ ^ 2 else 0) :=
    hw_sum.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _])
  have hsplit : ‖w‖ ^ 2 =
      (∑' n : ℕ+, if (n : ℕ) ≤ nLeft K then ‖w n‖ ^ 2 else 0) +
      (∑' n : ℕ+, if nLeft K < (n : ℕ) then ‖w n‖ ^ 2 else 0) := by
    rw [lp_norm_sq_eq_tsum, ← hsum_le.tsum_add hsum_gt]
    refine tsum_congr fun n ↦ ?_
    by_cases h : (n : ℕ) ≤ nLeft K
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
        ite_eq_right_iff.mpr (fun hn ↦ by omega), add_zero]
    · rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn h),
        ite_eq_left_iff.mpr (fun hn ↦ by omega), zero_add]
  rw [hsplit]
  refine add_le_add ?_ ?_
  · have hhead_pt : ∀ n : ℕ+, (if (n : ℕ) ≤ nLeft K then ‖w n‖ ^ 2 else 0) ≤
        (A_head / (K : ℝ)) ^ 2 * (((n : ℝ) + 1) ^ 4 * (r ^ 2) ^ (n : ℕ)) := fun n ↦ by
      split_ifs with hn
      · have hnK : ((n : ℝ) + 1) / (K : ℝ) ≤ 1 :=
          (div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hn 1)
            (Nat.cast_nonneg _)).trans hcut
        have hvn1 : ‖R.normEigenvectorM0 m (n + 1)‖ ≤ Cv * r ^ (n : ℕ) :=
          (hv (n + 1)).trans (by
            change Cv * r ^ ((n : ℕ) + 1) ≤ Cv * r ^ (n : ℕ)
            rw [pow_succ]; exact mul_le_mul_of_nonneg_left
              (mul_le_of_le_one_right (pow_nonneg hr0.le _) hr1.le) hCv.le)
        have hvnm1 : (if 1 < n then ‖R.normEigenvectorM0 m (n - 1)‖ else 0) ≤
            Cv * r⁻¹ * r ^ (n : ℕ) := by
          split_ifs with hn1
          · refine (hv (n - 1)).trans_eq ?_
            have hsub_nat : ((n - 1 : ℕ+) : ℕ) = (n : ℕ) - 1 := by simp [PNat.sub_coe, hn1]
            have hsub : ((n - 1 : ℕ+) : ℕ) + 1 = (n : ℕ) := by
              rw [hsub_nat]; have : 1 < (n : ℕ) := hn1; omega
            have hpow : r ^ (n : ℕ) = r * r ^ ((n - 1 : ℕ+) : ℕ) := by rw [← hsub, pow_succ']
            rw [hpow]; field_simp [hr0.ne']
          · positivity
        have hw_le : ‖w n‖ ≤ (A_head / (K : ℝ)) * (((n : ℝ) + 1) ^ 2 * r ^ (n : ℕ)) := by
          rw [hw_apply n]
          calc _ ≤ Ch * (((n : ℝ) + 1) ^ 2 / (K : ℝ)) * (Cv * (2 + r⁻¹) * r ^ (n : ℕ)) :=
                (hhead K n _ hnK).trans (mul_le_mul_of_nonneg_left
                  (by linarith [hv n]) (by positivity))
            _ = _ := by dsimp only [A_head]; ring
        calc ‖w n‖ ^ 2 ≤ ((A_head / (K : ℝ)) * (((n : ℝ) + 1) ^ 2 * r ^ (n : ℕ))) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hw_le 2
          _ = (A_head / (K : ℝ)) ^ 2 * (((n : ℝ) + 1) ^ 4 * (r ^ 2) ^ (n : ℕ)) := by
              rw [mul_pow, mul_pow, show (((n : ℝ) + 1) ^ 2) ^ 2 = ((n : ℝ) + 1) ^ 4 by ring,
                ← pow_mul, mul_comm (n : ℕ) 2, pow_mul]
      · positivity
    exact (hsum_le.tsum_le_tsum hhead_pt (hsum_head.mul_left _)).trans_eq tsum_mul_left
  · have htail_pt : ∀ n : ℕ+, (if nLeft K < (n : ℕ) then ‖w n‖ ^ 2 else 0) ≤
        (Bt * (K : ℝ)) ^ 2 * (if nLeft K < (n : ℕ) then r ^ (n : ℕ) else 0) := fun n ↦ by
      split_ifs with hn
      · rw [hw_apply n]
        calc ‖R.formalLK K (fun k ↦ R.normEigenvectorM0 m k) n -
                R.formalM0 (fun k ↦ R.normEigenvectorM0 m k) n‖ ^ 2
            ≤ (Bt * (K : ℝ) * (Real.sqrt r) ^ (n : ℕ)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (htail n) 2
          _ = (Bt * (K : ℝ)) ^ 2 * r ^ (n : ℕ) := by
              rw [mul_pow, ← pow_mul, mul_comm (n : ℕ) 2, pow_mul, Real.sq_sqrt hr0.le]
      · simp
    have hsum_r_tail : Summable (fun n : ℕ+ ↦ if nLeft K < (n : ℕ) then r ^ (n : ℕ) else 0) :=
      (summable_pnat_pow hr0.le hr1).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
        (fun _ ↦ by split_ifs <;> [exact le_rfl; exact pow_nonneg hr0.le _])
    calc (∑' n : ℕ+, if nLeft K < (n : ℕ) then ‖w n‖ ^ 2 else 0)
        ≤ (Bt * (K : ℝ)) ^ 2 * (∑' n : ℕ+, if nLeft K < (n : ℕ) then r ^ (n : ℕ) else 0) :=
          (hsum_gt.tsum_le_tsum htail_pt (hsum_r_tail.mul_left _)).trans_eq tsum_mul_left
      _ ≤ (Bt * (K : ℝ)) ^ 2 * (r ^ nLeft K / (1 - r)) :=
          mul_le_mul_of_nonneg_left (tsum_ite_gt_pow_le hr0.le hr1 (nLeft K)) (sq_nonneg _)
      _ = Bt ^ 2 / (1 - r) * ((K : ℝ) ^ 2 * r ^ nLeft K) := by ring

/-- Localization of the $m$-th normalized eigenvector of $\mathcal{M}_0$ on $\{n \le n_\ell(K)\}$:
the tail mass beyond $n_\ell(K)$ vanishes as $K \to \infty$. -/
theorem tendsto_tail_sq_normEigenvectorM0 (m : ℕ+) :
    Tendsto (fun K : ℕ+ ↦ ∑' n : ℕ+, if nLeft K < (n : ℕ) then ‖R.normEigenvectorM0 m n‖ ^ 2 else 0)
      atTop (𝓝 0) := by
  obtain ⟨Cv, hCv, r, hr, hv⟩ := R.exists_norm_normEigenvectorM0_pow_le m
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr.1
  have hr2_lt : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hlim : Tendsto (fun K : ℕ+ ↦ Cv ^ 2 * ((r ^ 2) ^ nLeft K / (1 - r ^ 2))) atTop (𝓝 0) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hr2_pos.le hr2_lt).comp tendsto_nLeft_atTop
    simpa only [zero_div, mul_zero, Function.comp_def] using
      (hpow.div_const (1 - r ^ 2)).const_mul (Cv ^ 2)
  refine squeeze_zero (fun _ ↦ tsum_nonneg fun _ ↦ by split_ifs <;> positivity) (fun K ↦ ?_) hlim
  have hsum_v : Summable (fun n : ℕ+ ↦ if nLeft K < (n : ℕ) then
      ‖R.normEigenvectorM0 m n‖ ^ 2 else 0) :=
    (summable_norm_sq_of_l2Seq (R.normEigenvectorM0 m)).of_nonneg_of_le
      (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _])
  have hsum_r2 : Summable (fun n : ℕ+ ↦ if nLeft K < (n : ℕ) then (r ^ 2) ^ (n : ℕ) else 0) :=
    (summable_pnat_pow hr2_pos.le hr2_lt).of_nonneg_of_le
      (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> [exact le_rfl; exact pow_nonneg hr2_pos.le _])
  calc (∑' n : ℕ+, if nLeft K < (n : ℕ) then ‖R.normEigenvectorM0 m n‖ ^ 2 else 0)
      ≤ Cv ^ 2 * (∑' n : ℕ+, if nLeft K < (n : ℕ) then (r ^ 2) ^ (n : ℕ) else 0) := by
        refine (hsum_v.tsum_le_tsum (fun n ↦ ?_) (hsum_r2.mul_left _)).trans_eq tsum_mul_left
        split_ifs with hn
        · calc ‖R.normEigenvectorM0 m n‖ ^ 2 ≤ (Cv * r ^ (n : ℕ)) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (hv n) 2
            _ = Cv ^ 2 * (r ^ 2) ^ (n : ℕ) := by
                rw [mul_pow, ← pow_mul, mul_comm (n : ℕ) 2, pow_mul]
        · simp
    _ ≤ Cv ^ 2 * ((r ^ 2) ^ nLeft K / (1 - r ^ 2)) :=
        mul_le_mul_of_nonneg_left (tsum_ite_gt_pow_le hr2_pos.le hr2_lt (nLeft K)) (sq_nonneg _)

/-- Proposition `\label{prop-quasi-S2}` (Section 4, lines 1128–1166): for every $\rho \in S_2$,
there exists a normalized vector $v_\rho \in \bigcap_{K \ge 1} \mathrm{Dom}(\mathcal{L}_K)$
(namely the normalized eigenvector of $\mathcal{M}_0$ for eigenvalue $-\rho$) such that
$\|\mathcal{L}_K v_\rho + \rho v_\rho\|_{\ell^2} \to 0$ and the tail mass
$\sum_{n > n_\ell(K)} |v_\rho(n)|^2 \to 0$ as $K \to \infty$. -/
theorem prop_quasi_S2 {ρ : ℝ} (hρ : ρ ∈ R.setS2) :
    ∃ (v : l2Seq) (hv_dom : ∀ K : ℕ+, v ∈ (R.calLK K).domain),
      ‖v‖ = 1 ∧
      Tendsto (fun K : ℕ+ ↦ ‖R.calLK K ⟨v, hv_dom K⟩ + (ρ : ℂ) • v‖) atTop (𝓝 0) ∧
      Tendsto (fun K : ℕ+ ↦ ∑' n : ℕ+, if nLeft K < (n : ℕ) then ‖v n‖ ^ 2 else 0)
        atTop (𝓝 0) := by
  obtain ⟨m, rfl⟩ := R.mem_setS2.mp hρ
  exact ⟨R.normEigenvectorM0 m, R.normEigenvectorM0_mem_calLK_domain m,
    R.norm_normEigenvectorM0 m, R.tendsto_calLK_normEigenvectorM0 m,
    R.tendsto_tail_sq_normEigenvectorM0 m⟩

end QuasiModesS2

/-! ### 2. Quasi-Modes for $S_1$ (Proposition `\label{prop-quasi-S1}`, lines 1168–1200) -/

section QuasiModesS1

/-- Pointwise agreement between `formalLK` and `discreteOpApply`. -/
lemma formalLK_eq_discreteOpApply (K : ℕ+) (u : ℕ+ → ℂ) (n : ℕ+) :
    R.formalLK K u n = R.discreteOpApply K u n := by
  rw [R.formalLK_def, R.discreteOpApply_def]

private lemma memLp_hoEigenfun_complex (k : ℕ) :
    MemLp (fun x : ℝ ↦ (R.hoEigenfun k x : ℂ)) 2 (volume : Measure ℝ) :=
  (Lp.memLp (R.hoEigenfunLp k)).ae_eq (R.coeFn_hoEigenfunLp_ae k)

private lemma toLp_hoEigenfun_complex_eq (k : ℕ) :
    (R.memLp_hoEigenfun_complex k).toLp (fun x : ℝ ↦ (R.hoEigenfun k x : ℂ)) =
      R.hoEigenfunLp k :=
  Lp.ext ((R.memLp_hoEigenfun_complex k).coeFn_toLp.trans (R.coeFn_hoEigenfunLp_ae k).symm)

/-- For every $k \in \mathbb{N}$ and $K \ge 1$, the discretized Hermite eigenfunction
$P_K \varphi_k$ lies in $\mathrm{Dom}(\mathcal{L}_K)$. -/
theorem projP_hoEigenfunLp_mem_calLK_domain (k : ℕ) (K : ℕ+) :
    R.projP K (R.hoEigenfunLp k) ∈ (R.calLK K).domain := by
  obtain ⟨a, ha, A, hA, hbound⟩ := R.exists_exp_decay_hoEigenfun k
  rw [R.mem_calLK_domain_iff]
  have hmem := R.memℓp_discreteOpApply_projP ha hA hbound (R.memLp_hoEigenfun_complex k) K
  rw [R.toLp_hoEigenfun_complex_eq k] at hmem
  have heq : R.formalLK K (fun n ↦ (R.projP K (R.hoEigenfunLp k)) n) =
      R.discreteOpApply K (R.projP K (R.hoEigenfunLp k)) :=
    funext fun n ↦ R.formalLK_eq_discreteOpApply K _ n
  rwa [heq]

/-- Normalized quasi-mode sequence $(\psi_k^{(K)})_{K \ge 1}$ associated with the $k$-th harmonic
oscillator eigenfunction $\varphi_k$ (Proposition `\label{prop-quasi-S1}`). -/
def quasiModeS1 (k : ℕ) (K : ℕ+) : l2Seq := by
  classical
  exact if R.projP K (R.hoEigenfunLp k) = 0 then
    lp.single (E := fun _ : ℕ+ ↦ ℂ) 2 1 1
  else
    (‖R.projP K (R.hoEigenfunLp k)‖ : ℂ)⁻¹ • R.projP K (R.hoEigenfunLp k)

lemma quasiModeS1_of_eq_zero (k : ℕ) (K : ℕ+) (h : R.projP K (R.hoEigenfunLp k) = 0) :
    R.quasiModeS1 k K = lp.single (E := fun _ : ℕ+ ↦ ℂ) 2 1 1 := by
  classical
  simp [quasiModeS1, h]

lemma quasiModeS1_of_ne_zero (k : ℕ) (K : ℕ+) (h : R.projP K (R.hoEigenfunLp k) ≠ 0) :
    R.quasiModeS1 k K = (‖R.projP K (R.hoEigenfunLp k)‖ : ℂ)⁻¹ • R.projP K (R.hoEigenfunLp k) := by
  classical
  simp [quasiModeS1, h]

@[simp, grind =]
theorem norm_quasiModeS1 (k : ℕ) (K : ℕ+) : ‖R.quasiModeS1 k K‖ = 1 := by
  by_cases h : R.projP K (R.hoEigenfunLp k) = 0
  · rw [R.quasiModeS1_of_eq_zero k K h]; simp [lp.norm_single]
  · rw [R.quasiModeS1_of_ne_zero k K h, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem quasiModeS1_mem_calLK_domain (k : ℕ) (K : ℕ+) :
    R.quasiModeS1 k K ∈ (R.calLK K).domain := by
  by_cases h : R.projP K (R.hoEigenfunLp k) = 0
  · rw [R.quasiModeS1_of_eq_zero k K h]
    have hmem : lp.single (E := fun _ : ℕ+ ↦ ℂ) 2 1 1 ∈ (R.calLKCore K).domain := by
      rw [R.calLKCore_domain, mem_c00Submodule_iff]
      refine (Set.finite_singleton (1 : ℕ+)).subset fun n hn ↦ ?_
      rw [Set.mem_singleton_iff]; by_contra hne
      exact hn (by simp [lp.single_apply, hne])
    exact (R.calLKCore_le_calLK K).1 hmem
  · rw [R.quasiModeS1_of_ne_zero k K h]
    exact (R.calLK K).domain.smul_mem _ (R.projP_hoEigenfunLp_mem_calLK_domain k K)

private theorem tendsto_calLK_projP_hoEigenfunLp (k : ℕ) :
    Tendsto (fun K : ℕ+ ↦
        ‖R.calLK K ⟨R.projP K (R.hoEigenfunLp k), R.projP_hoEigenfunLp_mem_calLK_domain k K⟩ +
          (((k : ℝ) * R.rate1 : ℝ) : ℂ) • R.projP K (R.hoEigenfunLp k)‖)
      atTop (𝓝 0) := by
  let f : ℝ → ℂ := fun x ↦ (R.hoEigenfun k x : ℂ)
  have hf_smooth : ContDiff ℝ ⊤ f :=
    Complex.ofRealCLM.contDiff.comp (R.hoEigenfun_contDiff k)
  have hf3 : ContDiff ℝ 3 f := hf_smooth.of_le le_top
  have hf1 : ContDiff ℝ 1 f := hf_smooth.of_le le_top
  obtain ⟨a, ha, A, hA, hbound⟩ := R.exists_exp_decay_hoEigenfun k
  have hfLp : MemLp f 2 (volume : Measure ℝ) := R.memLp_hoEigenfun_complex k
  have htoLp : hfLp.toLp f = R.hoEigenfunLp k := R.toLp_hoEigenfun_complex_eq k
  have hderivs := exp_decay_derivs_of_sum hbound
  have hbound1 : ∀ x : ℝ, ‖f x‖ + ‖deriv f x‖ ≤ (2 * A) * Real.exp (-a * |x|) := fun x ↦ by
    linarith [hderivs.1 x, hderivs.2.1 x]
  let ρ : ℝ := (k : ℝ) * R.rate1
  have hdiff_toLp : (R.memLp_diffHO_of_exp_decay hf3 ha hA hbound).toLp (R.diffHO f) =
      (-(ρ : ℂ)) • R.hoEigenfunLp k := by
    apply Lp.ext
    filter_upwards [(R.memLp_diffHO_of_exp_decay hf3 ha hA hbound).coeFn_toLp,
      Lp.coeFn_smul (-(ρ : ℂ)) (R.hoEigenfunLp k), R.coeFn_hoEigenfunLp_ae k] with x h1 h2 h3
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, R.diffHO_hoEigenfun k x]
    dsimp only [ρ]; push_cast; ring
  have hlim1 : Tendsto (fun K : ℕ+ ↦
      ‖R.embedQ K (R.calLK K ⟨R.projP K (R.hoEigenfunLp k),
            R.projP_hoEigenfunLp_mem_calLK_domain k K⟩) -
        (R.memLp_diffHO_of_exp_decay hf3 ha hA hbound).toLp (R.diffHO f)‖) atTop (𝓝 0) := by
    refine (R.tendsto_embedQ_discreteOpApply_projP_sub_diffHO hf3 ha hA hbound hfLp).congr
      fun K ↦ ?_
    congr 3; apply lp.ext; ext n
    rw [R.calLK_apply K ⟨R.projP K (R.hoEigenfunLp k), R.projP_hoEigenfunLp_mem_calLK_domain k K⟩ n,
      R.formalLK_eq_discreteOpApply K _ n]
    change R.discreteOpApply K (R.projP K (hfLp.toLp f)) n =
      R.discreteOpApply K (R.projP K (R.hoEigenfunLp k)) n
    rw [htoLp]
  have hlim2 : Tendsto (fun K : ℕ+ ↦
      |ρ| * ‖R.hoEigenfunLp k - R.embedQ K (R.projP K (R.hoEigenfunLp k))‖) atTop (𝓝 0) := by
    have hsub := R.tendsto_sub_embedQ_projP hf1 ha (by positivity) hbound1 hfLp
    rw [htoLp] at hsub
    simpa only [mul_zero] using hsub.const_mul |ρ|
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun K ↦ ?_)
    (by simpa only [add_zero] using hlim1.add hlim2)
  rw [← (R.embedQ K).norm_map, map_add, map_smul]
  have hdecomp :
      R.embedQ K (R.calLK K ⟨R.projP K (R.hoEigenfunLp k),
          R.projP_hoEigenfunLp_mem_calLK_domain k K⟩) +
        (ρ : ℂ) • R.embedQ K (R.projP K (R.hoEigenfunLp k)) =
      (R.embedQ K (R.calLK K ⟨R.projP K (R.hoEigenfunLp k),
          R.projP_hoEigenfunLp_mem_calLK_domain k K⟩) -
        (R.memLp_diffHO_of_exp_decay hf3 ha hA hbound).toLp (R.diffHO f)) -
      (ρ : ℂ) • (R.hoEigenfunLp k - R.embedQ K (R.projP K (R.hoEigenfunLp k))) := by
    rw [hdiff_toLp, smul_sub, neg_smul]; abel
  rw [hdecomp]
  exact (norm_sub_le _ _).trans_eq (by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs])

private lemma tendsto_norm_projP_hoEigenfunLp (k : ℕ) :
    Tendsto (fun K : ℕ+ ↦ ‖R.projP K (R.hoEigenfunLp k)‖) atTop (𝓝 1) := by
  let f : ℝ → ℂ := fun x ↦ (R.hoEigenfun k x : ℂ)
  have hf1 : ContDiff ℝ 1 f :=
    (Complex.ofRealCLM.contDiff.comp (R.hoEigenfun_contDiff k)).of_le le_top
  obtain ⟨a, ha, A, hA, hbound⟩ := R.exists_exp_decay_hoEigenfun k
  have hderivs := exp_decay_derivs_of_sum hbound
  have hbound1 : ∀ x : ℝ, ‖f x‖ + ‖deriv f x‖ ≤ (2 * A) * Real.exp (-a * |x|) := fun x ↦ by
    linarith [hderivs.1 x, hderivs.2.1 x]
  have hlim := R.tendsto_norm_projP hf1 ha (by positivity) hbound1 (R.memLp_hoEigenfun_complex k)
  rw [R.toLp_hoEigenfun_complex_eq k] at hlim
  have hnorm1 : ‖R.hoEigenfunLp k‖ = 1 := by
    rw [R.hoEigenfunLp_def]; exact R.hoHilbertBasis.orthonormal.1 k
  rwa [hnorm1] at hlim

private theorem tendsto_left_tail_sq_projP_hoEigenfunLp (k : ℕ) :
    Tendsto (fun K : ℕ+ ↦
        ∑' n : ℕ+, if (n : ℕ) < R.nRight K then ‖(R.projP K (R.hoEigenfunLp k)) n‖ ^ 2 else 0)
      atTop (𝓝 0) := by
  let f : ℝ → ℂ := fun x ↦ (R.hoEigenfun k x : ℂ)
  obtain ⟨a, ha, A, hA, hbound⟩ := R.exists_exp_decay_hoEigenfun k
  have hf0 : ∀ x : ℝ, ‖f x‖ ≤ A * Real.exp (-a * |x|) := (exp_decay_derivs_of_sum hbound).1
  have hfLp : MemLp f 2 (volume : Measure ℝ) := R.memLp_hoEigenfun_complex k
  have htoLp : hfLp.toLp f = R.hoEigenfunLp k := R.toLp_hoEigenfun_complex_eq k
  have hlim : Tendsto (fun K : ℕ+ ↦ R.xStar * A ^ 2 * (Real.sqrt (K : ℝ))⁻¹) atTop (𝓝 0) := by
    have hinv : Tendsto (fun K : ℕ+ ↦ (Real.sqrt (K : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_pnat_coe_real)
    simpa only [mul_zero] using hinv.const_mul (R.xStar * A ^ 2)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦
    tsum_nonneg fun _ ↦ by split_ifs <;> positivity) ?_ hlim
  have hK_pow : Tendsto (fun K : ℕ+ ↦ (K : ℝ) ^ ((1 : ℝ) / 6)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp tendsto_pnat_coe_real
  have hterm : Tendsto (fun K : ℕ+ ↦ (K : ℝ) ^ ((2 : ℝ) / 3) * Real.log (K : ℝ) / (K : ℝ))
      atTop (𝓝 0) := by
    have hlog : Tendsto (fun x : ℝ ↦ Real.log x / x ^ ((1 : ℝ) / 3)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).tendsto_div_nhds_zero
    have h1 : Tendsto (fun x : ℝ ↦ x ^ ((2 : ℝ) / 3) * Real.log x / x) atTop (𝓝 0) := by
      refine hlog.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [show x ^ ((2 : ℝ) / 3) * Real.log x / x =
          Real.log x / (x / x ^ ((2 : ℝ) / 3)) by field_simp [hx.ne']]
      congr 1
      calc x ^ ((1 : ℝ) / 3) = x ^ ((1 : ℝ) - 2 / 3) := by norm_num
        _ = x ^ (1 : ℝ) / x ^ ((2 : ℝ) / 3) := Real.rpow_sub hx _ _
        _ = x / x ^ ((2 : ℝ) / 3) := by rw [Real.rpow_one]
    exact h1.comp tendsto_pnat_coe_real
  filter_upwards [hK_pow.eventually_ge_atTop ((2 * a)⁻¹),
      hterm.eventually (Iio_mem_nhds R.xStar_pos)] with K hK_sixth hK_term
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr K.pos
  have hlog_nonneg : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast K.pos)
  have hbase_nonneg : 0 ≤ (K : ℝ) * R.xStar - (K : ℝ) ^ ((2 : ℝ) / 3) * Real.log (K : ℝ) := by
    linarith [(div_lt_iff₀ hKpos).mp hK_term]
  have hnR_le : (R.nRight K : ℝ) ≤ (K : ℝ) * R.xStar - (K : ℝ) ^ ((2 : ℝ) / 3) * Real.log (K : ℝ) :=
    by rw [R.nRight_def]; exact Nat.floor_le hbase_nonneg
  have hexp_le_inv : Real.exp (-(2 * a * ((K : ℝ) ^ ((1 : ℝ) / 6) * Real.log (K : ℝ)))) ≤
      ((K : ℝ))⁻¹ := by
    conv_rhs => rw [← Real.exp_log hKpos, ← Real.exp_neg]
    refine Real.exp_le_exp.mpr ?_
    have h2a : (1 : ℝ) ≤ 2 * a * (K : ℝ) ^ ((1 : ℝ) / 6) := by
      have := mul_le_mul_of_nonneg_left hK_sixth (by positivity : (0 : ℝ) ≤ 2 * a)
      rwa [mul_inv_cancel₀ (by positivity)] at this
    have hmul : Real.log (K : ℝ) ≤ 2 * a * (K : ℝ) ^ ((1 : ℝ) / 6) * Real.log (K : ℝ) := by
      nlinarith
    linarith
  have hpt_bd : ∀ n : ℕ+, (n : ℕ) < R.nRight K →
      ‖(R.projP K (R.hoEigenfunLp k)) n‖ ^ 2 ≤ A ^ 2 * ((K : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
    intro n hn
    rw [← htoLp, R.projP_toLp_apply_eq_setIntegral K hfLp n]
    have hcell_bd : ∀ x ∈ R.cellInterval K n,
        ‖f x‖ ≤ A * Real.exp (-a * ((K : ℝ) ^ ((1 : ℝ) / 6) * Real.log (K : ℝ))) := by
      intro x hx
      rw [R.cellInterval_mem_iff] at hx
      have hn1 : (n : ℝ) + 1 / 2 ≤ (R.nRight K : ℝ) := by
        have : (n : ℝ) + 1 ≤ (R.nRight K : ℝ) := by exact_mod_cast (hn : (n : ℕ) + 1 ≤ R.nRight K)
        linarith
      have hsqrt_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hKpos
      have hdiv_rpow : (K : ℝ) ^ ((2 : ℝ) / 3) / Real.sqrt (K : ℝ) = (K : ℝ) ^ ((1 : ℝ) / 6) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hKpos]; norm_num
      have hKx : (K : ℝ) / Real.sqrt (K : ℝ) = Real.sqrt (K : ℝ) := by
        rw [div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hKpos.le]
      have hx_upper : x ≤ -((K : ℝ) ^ ((1 : ℝ) / 6) * Real.log (K : ℝ)) := by
        have h1 : ((n : ℝ) + 1 / 2) / Real.sqrt (K : ℝ) ≤
            ((K : ℝ) * R.xStar - (K : ℝ) ^ ((2 : ℝ) / 3) * Real.log (K : ℝ)) /
              Real.sqrt (K : ℝ) :=
          div_le_div_of_nonneg_right (hn1.trans hnR_le) hsqrt_pos.le
        have h2 : ((K : ℝ) * R.xStar - (K : ℝ) ^ ((2 : ℝ) / 3) * Real.log (K : ℝ)) /
            Real.sqrt (K : ℝ) - R.xStar * Real.sqrt (K : ℝ) =
            -((K : ℝ) ^ ((1 : ℝ) / 6) * Real.log (K : ℝ)) := by
          rw [sub_div, mul_div_right_comm, hKx, mul_div_right_comm, hdiv_rpow]; ring
        linarith [hx.2]
      have habs_ge : (K : ℝ) ^ ((1 : ℝ) / 6) * Real.log (K : ℝ) ≤ |x| := by
        rw [le_abs]; right; linarith
      exact (hf0 x).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith)) hA.le)
    have hint_bd := norm_setIntegral_le_of_norm_le_const
      (by rw [R.volume_cellInterval]; exact ENNReal.ofReal_lt_top) hcell_bd
    rw [R.volume_real_cellInterval] at hint_bd
    have hnorm_u : ‖Complex.ofReal ((K : ℝ) ^ (1 / 4 : ℝ)) *
        ∫ x in R.cellInterval K n, f x‖ ≤
        A * (K : ℝ) ^ (-(1 / 4 : ℝ)) *
          Real.exp (-a * ((K : ℝ) ^ ((1 : ℝ) / 6) * Real.log (K : ℝ))) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hKpos.le _)]
      calc (K : ℝ) ^ (1 / 4 : ℝ) * ‖∫ x in R.cellInterval K n, f x‖
          ≤ (K : ℝ) ^ (1 / 4 : ℝ) *
              (A * Real.exp (-a * ((K : ℝ) ^ ((1 : ℝ) / 6) * Real.log (K : ℝ))) *
                (Real.sqrt (K : ℝ))⁻¹) :=
            mul_le_mul_of_nonneg_left hint_bd (Real.rpow_nonneg hKpos.le _)
        _ = A * ((K : ℝ) ^ (1 / 4 : ℝ) * (Real.sqrt (K : ℝ))⁻¹) *
              Real.exp (-a * ((K : ℝ) ^ ((1 : ℝ) / 6) * Real.log (K : ℝ))) := by ring
        _ = A * (K : ℝ) ^ (-(1 / 4 : ℝ)) *
              Real.exp (-a * ((K : ℝ) ^ ((1 : ℝ) / 6) * Real.log (K : ℝ))) := by
            congr 2; rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hKpos.le, ← Real.rpow_add hKpos]
            norm_num
    calc ‖Complex.ofReal ((K : ℝ) ^ (1 / 4 : ℝ)) * ∫ x in R.cellInterval K n, f x‖ ^ 2
        ≤ (A * (K : ℝ) ^ (-(1 / 4 : ℝ)) *
            Real.exp (-a * ((K : ℝ) ^ ((1 : ℝ) / 6) * Real.log (K : ℝ)))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_u 2
      _ = A ^ 2 * ((K : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 *
            Real.exp (-(2 * a * ((K : ℝ) ^ ((1 : ℝ) / 6) * Real.log (K : ℝ)))) := by
          rw [mul_pow, mul_pow, ← Real.exp_nat_mul]; congr 2; ring
      _ ≤ A ^ 2 * ((K : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 * ((K : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left hexp_le_inv (by positivity)
      _ = A ^ 2 * ((K : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
          rw [mul_assoc]; congr 1
          rw [← Real.rpow_natCast ((K : ℝ) ^ (-(1 / 4 : ℝ))) 2, ← Real.rpow_mul hKpos.le,
            ← Real.rpow_neg_one (K : ℝ), ← Real.rpow_add hKpos, ← Real.rpow_neg hKpos.le]
          norm_num
  have htsum_eq :
      (∑' n : ℕ+, if (n : ℕ) < R.nRight K then ‖(R.projP K (R.hoEigenfunLp k)) n‖ ^ 2 else 0) =
      ∑ n ∈ pnatFinsetLt (R.nRight K),
        if (n : ℕ) < R.nRight K then ‖(R.projP K (R.hoEigenfunLp k)) n‖ ^ 2 else 0 :=
    tsum_eq_sum fun n hn ↦
      ite_eq_right_iff.mpr fun hlt ↦ False.elim (hn (mem_pnatFinsetLt_of_lt hlt))
  rw [htsum_eq]
  have hcard : ((pnatFinsetLt (R.nRight K)).card : ℝ) ≤ (K : ℝ) * R.xStar := by
    have hcr : ((pnatFinsetLt (R.nRight K)).card : ℝ) ≤ (R.nRight K : ℝ) := by
      exact_mod_cast card_pnatFinsetLt_le (R.nRight K)
    have hterm_nonneg : 0 ≤ (K : ℝ) ^ ((2 : ℝ) / 3) * Real.log (K : ℝ) := by positivity
    linarith
  calc _ ≤ ∑ _n ∈ pnatFinsetLt (R.nRight K), A ^ 2 * ((K : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
        Finset.sum_le_sum fun n _ ↦ by split_ifs with hn <;> [exact hpt_bd n hn; positivity]
    _ = ((pnatFinsetLt (R.nRight K)).card : ℝ) * (A ^ 2 * ((K : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by simp
    _ ≤ ((K : ℝ) * R.xStar) * (A ^ 2 * ((K : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = R.xStar * A ^ 2 * (Real.sqrt (K : ℝ))⁻¹ := by
        rw [show (K : ℝ) * R.xStar * (A ^ 2 * ((K : ℝ) ^ (3 / 2 : ℝ))⁻¹) =
            R.xStar * A ^ 2 * ((K : ℝ) * ((K : ℝ) ^ (3 / 2 : ℝ))⁻¹) by ring]
        congr 1
        calc (K : ℝ) * ((K : ℝ) ^ (3 / 2 : ℝ))⁻¹
            = (K : ℝ) ^ (1 : ℝ) * (K : ℝ) ^ (-(3 / 2 : ℝ)) := by
              rw [Real.rpow_one, Real.rpow_neg hKpos.le]
          _ = (K : ℝ) ^ ((1 : ℝ) + -(3 / 2 : ℝ)) := (Real.rpow_add hKpos _ _).symm
          _ = (Real.sqrt (K : ℝ))⁻¹ := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hKpos.le]; congr 1; norm_num

/-- Proposition `\label{prop-quasi-S1}` (Section 4, lines 1168–1200): for every $\rho \in S_1$,
there exists a sequence of normalized vectors $(\psi_\rho^{(K)})_{K \ge 1}$ with
$\psi_\rho^{(K)} \in \mathrm{Dom}(\mathcal{L}_K)$ such that
$\|\mathcal{L}_K \psi_\rho^{(K)} + \rho \psi_\rho^{(K)}\|_{\ell^2} \to 0$ and the left-tail
mass $\sum_{n < n_r(K)} |\psi_\rho^{(K)}(n)|^2 \to 0$ as $K \to \infty$. -/
theorem prop_quasi_S1 {ρ : ℝ} (hρ : ρ ∈ R.setS1) :
    ∃ (ψ : ℕ+ → l2Seq) (hψ_dom : ∀ K : ℕ+, ψ K ∈ (R.calLK K).domain),
      (∀ K : ℕ+, ‖ψ K‖ = 1) ∧
      Tendsto (fun K : ℕ+ ↦ ‖R.calLK K ⟨ψ K, hψ_dom K⟩ + (ρ : ℂ) • ψ K‖) atTop (𝓝 0) ∧
      Tendsto (fun K : ℕ+ ↦ ∑' n : ℕ+, if (n : ℕ) < R.nRight K then ‖ψ K n‖ ^ 2 else 0)
        atTop (𝓝 0) := by
  obtain ⟨k, rfl⟩ := R.mem_setS1.mp hρ
  refine ⟨R.quasiModeS1 k, R.quasiModeS1_mem_calLK_domain k, R.norm_quasiModeS1 k, ?_, ?_⟩
  · have hnorm_lim := R.tendsto_norm_projP_hoEigenfunLp k
    have hinv_lim : Tendsto (fun K : ℕ+ ↦ ‖R.projP K (R.hoEigenfunLp k)‖⁻¹) atTop (𝓝 1) := by
      simpa only [inv_one] using hnorm_lim.inv₀ one_ne_zero
    have hprod_lim : Tendsto (fun K : ℕ+ ↦ ‖R.projP K (R.hoEigenfunLp k)‖⁻¹ *
        ‖R.calLK K ⟨R.projP K (R.hoEigenfunLp k), R.projP_hoEigenfunLp_mem_calLK_domain k K⟩ +
          (((k : ℝ) * R.rate1 : ℝ) : ℂ) • R.projP K (R.hoEigenfunLp k)‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using hinv_lim.mul (R.tendsto_calLK_projP_hoEigenfunLp k)
    refine hprod_lim.congr' ?_
    filter_upwards [hnorm_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with K hK
    have hne : R.projP K (R.hoEigenfunLp k) ≠ 0 := norm_pos_iff.mp (lt_trans (by norm_num) hK)
    have hq_eq : R.quasiModeS1 k K =
        (‖R.projP K (R.hoEigenfunLp k)‖ : ℂ)⁻¹ • R.projP K (R.hoEigenfunLp k) :=
      R.quasiModeS1_of_ne_zero k K hne
    have hsub : (⟨R.quasiModeS1 k K, R.quasiModeS1_mem_calLK_domain k K⟩ : (R.calLK K).domain) =
        (‖R.projP K (R.hoEigenfunLp k)‖ : ℂ)⁻¹ •
          ⟨R.projP K (R.hoEigenfunLp k), R.projP_hoEigenfunLp_mem_calLK_domain k K⟩ :=
      Subtype.ext hq_eq
    rw [hsub, LinearPMap.map_smul, hq_eq, smul_comm (((k : ℝ) * R.rate1 : ℝ) : ℂ),
      ← smul_add, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)]
  · have hnorm_lim := R.tendsto_norm_projP_hoEigenfunLp k
    have hinv_lim : Tendsto (fun K : ℕ+ ↦ ‖R.projP K (R.hoEigenfunLp k)‖⁻¹) atTop (𝓝 1) := by
      simpa only [inv_one] using hnorm_lim.inv₀ one_ne_zero
    have hinv_sq_lim : Tendsto (fun K : ℕ+ ↦ (‖R.projP K (R.hoEigenfunLp k)‖⁻¹) ^ 2)
        atTop (𝓝 1) := by simpa only [sq, mul_one] using hinv_lim.mul hinv_lim
    have hprod_lim : Tendsto (fun K : ℕ+ ↦ (‖R.projP K (R.hoEigenfunLp k)‖⁻¹) ^ 2 *
        ∑' n : ℕ+, if (n : ℕ) < R.nRight K then ‖(R.projP K (R.hoEigenfunLp k)) n‖ ^ 2 else 0)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using hinv_sq_lim.mul (R.tendsto_left_tail_sq_projP_hoEigenfunLp k)
    refine hprod_lim.congr' ?_
    filter_upwards [hnorm_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with K hK
    have hne : R.projP K (R.hoEigenfunLp k) ≠ 0 := norm_pos_iff.mp (lt_trans (by norm_num) hK)
    have hq_eq : R.quasiModeS1 k K =
        (‖R.projP K (R.hoEigenfunLp k)‖ : ℂ)⁻¹ • R.projP K (R.hoEigenfunLp k) :=
      R.quasiModeS1_of_ne_zero k K hne
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    split_ifs with hn
    · rw [hq_eq, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), mul_pow]
    · simp

end QuasiModesS1

/-! ### 3. Nearby Eigenvalues, $\rho_0^{(K)} \to 0$, and Corollary `\label{cfini}` -/

section NearbyEigenvaluesAndCfini

private lemma exists_rhoSeq_abs_sub_le_of_norm_apply_add_le (K : ℕ+) {u : (R.calLK K).domain}
    (hu : ‖(u : l2Seq)‖ = 1) {ρ ε : ℝ} (hε : 0 < ε)
    (hqu : ‖R.calLK K u + (ρ : ℂ) • (u : l2Seq)‖ ≤ ε) :
    ∃ j : ℕ, |R.rhoSeq K j - ρ| ≤ ε := by
  have hqu' : ‖R.calLK K u - ((-ρ : ℝ) : ℂ) • (u : l2Seq)‖ ≤ ε := by
    simpa only [Complex.ofReal_neg, neg_smul, sub_neg_eq_add] using hqu
  obtain ⟨lam, hlam_mem, hlam_sp⟩ :=
    exists_mem_spectrum_Icc_of_norm_apply_sub_le (R.isSelfAdjoint_calLK K) hu hε hqu'
  rw [R.calLK_spectrum_eq K] at hlam_sp
  obtain ⟨j, hj⟩ := hlam_sp
  have hlam_eq : -(R.rhoSeq K j) = lam :=
    Complex.ofReal_injective (by simpa only [Complex.ofReal_neg] using hj)
  refine ⟨j, abs_le.mpr ⟨by linarith [hlam_mem.2], by linarith [hlam_mem.1]⟩⟩

/-- Every $\rho \in S_2$ is approached by some sequence of discrete eigenvalues
$(\rho_{j(K)}^{(K)})_{K \ge 1}$ as $K \to \infty$. -/
theorem exists_rhoSeq_tendsto_of_mem_setS2 {ρ : ℝ} (hρ : ρ ∈ R.setS2) :
    ∃ j : ℕ+ → ℕ, Tendsto (fun K : ℕ+ ↦ R.rhoSeq K (j K)) atTop (𝓝 ρ) := by
  obtain ⟨v, hv_dom, hv_norm, hlim, _⟩ := R.prop_quasi_S2 hρ
  let ε : ℕ+ → ℝ := fun K ↦ ‖R.calLK K ⟨v, hv_dom K⟩ + (ρ : ℂ) • v‖ + ((K : ℝ))⁻¹
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    simpa only [add_zero, Function.comp_def] using
      hlim.add (tendsto_inv_atTop_zero.comp tendsto_pnat_coe_real)
  have hex : ∀ K : ℕ+, ∃ j : ℕ, |R.rhoSeq K j - ρ| ≤ ε K := fun K ↦
    R.exists_rhoSeq_abs_sub_le_of_norm_apply_add_le K hv_norm
      (add_pos_of_nonneg_of_pos (norm_nonneg _) (inv_pos.mpr (Nat.cast_pos.mpr K.pos)))
      (le_add_of_nonneg_right (by positivity))
  choose j hj using hex
  refine ⟨j, tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun K ↦ by rw [Real.norm_eq_abs]; exact hj K) hε_lim⟩

/-- Every $\rho \in S_1$ is approached by some sequence of discrete eigenvalues
$(\rho_{j(K)}^{(K)})_{K \ge 1}$ as $K \to \infty$. -/
theorem exists_rhoSeq_tendsto_of_mem_setS1 {ρ : ℝ} (hρ : ρ ∈ R.setS1) :
    ∃ j : ℕ+ → ℕ, Tendsto (fun K : ℕ+ ↦ R.rhoSeq K (j K)) atTop (𝓝 ρ) := by
  obtain ⟨ψ, hψ_dom, hψ_norm, hlim, _⟩ := R.prop_quasi_S1 hρ
  let ε : ℕ+ → ℝ := fun K ↦ ‖R.calLK K ⟨ψ K, hψ_dom K⟩ + (ρ : ℂ) • ψ K‖ + ((K : ℝ))⁻¹
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    simpa only [add_zero, Function.comp_def] using
      hlim.add (tendsto_inv_atTop_zero.comp tendsto_pnat_coe_real)
  have hex : ∀ K : ℕ+, ∃ j : ℕ, |R.rhoSeq K j - ρ| ≤ ε K := fun K ↦
    R.exists_rhoSeq_abs_sub_le_of_norm_apply_add_le K (hψ_norm K)
      (add_pos_of_nonneg_of_pos (norm_nonneg _) (inv_pos.mpr (Nat.cast_pos.mpr K.pos)))
      (le_add_of_nonneg_right (by positivity))
  choose j hj using hex
  refine ⟨j, tendsto_iff_norm_sub_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun K ↦ by rw [Real.norm_eq_abs]; exact hj K) hε_lim⟩

/-- Every $\rho \in S_1 \cup S_2$ is approached by some sequence of discrete eigenvalues
$(\rho_{j(K)}^{(K)})_{K \ge 1}$ as $K \to \infty$. -/
theorem exists_rhoSeq_tendsto_of_mem_union {ρ : ℝ} (hρ : ρ ∈ R.setS1 ∪ R.setS2) :
    ∃ j : ℕ+ → ℕ, Tendsto (fun K : ℕ+ ↦ R.rhoSeq K (j K)) atTop (𝓝 ρ) :=
  hρ.elim R.exists_rhoSeq_tendsto_of_mem_setS1 R.exists_rhoSeq_tendsto_of_mem_setS2

/-- Convergence of the principal eigenvalue (Section 3.3, line 830):
$\lim_{K \to +\infty} \rho_0^{(K)} = 0$. Proved directly from `prop_quasi_S1` at $0 \in S_1$
and positivity/monotonicity of $(\rho_j^{(K)})_{j \ge 0}$. -/
theorem tendsto_rhoSeq_zero : Tendsto (fun K : ℕ+ ↦ R.rhoSeq K 0) atTop (𝓝 0) := by
  obtain ⟨j, hj⟩ := R.exists_rhoSeq_tendsto_of_mem_setS1 R.zero_mem_setS1
  exact squeeze_zero (fun K ↦ (R.rhoSeq_pos K 0).le)
    (fun K ↦ (R.rhoSeq_strictMono K).monotone (Nat.zero_le (j K))) hj

/-- Corollary `\label{cfini}` (Section 3.3, lines 759–779), uniform upper-bound form:
for every fixed index $j \in \mathbb{N}$, the sequence $(\rho_j^{(K)})_{K \ge 1}$ is bounded
above. -/
theorem bddAbove_rhoSeq (j : ℕ) : ∃ M : ℝ, ∀ K : ℕ+, R.rhoSeq K j ≤ M := by
  induction j with
  | zero =>
    obtain ⟨K₀, hK₀⟩ :=
      (R.tendsto_rhoSeq_zero.eventually (Iio_mem_nhds one_pos)).exists_forall_of_atTop
    refine ⟨max 1 (∑ K ∈ pnatFinsetLt (K₀ : ℕ), R.rhoSeq K 0), fun K ↦ ?_⟩
    by_cases hK : K₀ ≤ K
    · exact (hK₀ K hK).le.trans (le_max_left _ _)
    · have hlt : (K : ℕ) < (K₀ : ℕ) := by change ¬ ((K₀ : ℕ) ≤ (K : ℕ)) at hK; omega
      exact (Finset.single_le_sum (fun m _ ↦ (R.rhoSeq_pos m 0).le)
        (mem_pnatFinsetLt_of_lt hlt)).trans (le_max_right _ _)
  | succ j ih =>
    obtain ⟨M, hM⟩ := ih
    by_contra hunb
    push Not at hunb
    let ρ : ℝ := R.nextInUnion (M + 1)
    have hρ_gt : M + 1 < ρ := R.lt_nextInUnion
    obtain ⟨jfn, hjfn⟩ := R.exists_rhoSeq_tendsto_of_mem_union (R.nextInUnion_mem (M + 1))
    obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hjfn (1 / 2) (by norm_num)
    let B : ℝ := max (ρ + 1) (∑ K ∈ pnatFinsetLt (K₀ : ℕ), R.rhoSeq K (j + 1))
    obtain ⟨K, hKB⟩ := hunb B
    have hK_ge : K₀ ≤ K := by
      by_contra hlt
      have hlt' : (K : ℕ) < (K₀ : ℕ) := by change ¬ ((K₀ : ℕ) ≤ (K : ℕ)) at hlt; omega
      have hle : R.rhoSeq K (j + 1) ≤ B :=
        (Finset.single_le_sum (fun m _ ↦ (R.rhoSeq_pos m (j + 1)).le)
          (mem_pnatFinsetLt_of_lt hlt')).trans (le_max_right _ _)
      linarith
    have hclose : |R.rhoSeq K (jfn K) - ρ| < 1 / 2 := by
      simpa only [Real.dist_eq] using hK₀ K hK_ge
    have hgt : ρ + 1 < R.rhoSeq K (j + 1) := lt_of_le_of_lt (le_max_left _ _) hKB
    rw [abs_lt] at hclose
    by_cases hcmp : jfn K ≤ j
    · linarith [((R.rhoSeq_strictMono K).monotone hcmp).trans (hM K)]
    · linarith [(R.rhoSeq_strictMono K).monotone (by omega : j + 1 ≤ jfn K)]

/-- Filter boundedness form of Corollary `\label{cfini}`. -/
theorem isBoundedUnder_rhoSeq (j : ℕ) :
    IsBoundedUnder (· ≤ ·) atTop (fun K : ℕ+ ↦ R.rhoSeq K j) := by
  obtain ⟨M, hM⟩ := R.bddAbove_rhoSeq j
  exact ⟨M, eventually_map.mpr (Filter.Eventually.of_forall hM)⟩

/-- Corollary `\label{cfini}` (Section 3.3, lines 759–779) in `EReal` limsup form:
$\limsup_{K \to +\infty} \rho_j^{(K)} < +\infty$ for every fixed $j \in \mathbb{N}$. -/
theorem limsup_rhoSeq_lt_top (j : ℕ) :
    limsup (fun K : ℕ+ ↦ (R.rhoSeq K j : EReal)) atTop < ⊤ := by
  obtain ⟨M, hM⟩ := R.bddAbove_rhoSeq j
  refine lt_of_le_of_lt ?_ (EReal.coe_lt_top M)
  refine limsup_le_of_le ⟨⊥, fun _ _ ↦ bot_le⟩ ?_
  exact Filter.Eventually.of_forall fun K ↦ EReal.coe_le_coe_iff.mpr (hM K)

end NearbyEigenvaluesAndCfini

end BirthDeathRates

end Papers.arxiv_2204_10748

end
