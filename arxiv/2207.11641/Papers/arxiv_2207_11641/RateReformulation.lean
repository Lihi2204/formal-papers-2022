module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junyuan Wang, Lin Dai, Lu Yang, Bo Bai,
   "Clustered Cell-Free Networking: A Graph Partitioning Approach", arXiv:2207.11641 (v1),
   https://arxiv.org/abs/2207.11641. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_11641.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rate Reformulation, Cut Equivalence, and Channel Models

This module formalizes the Jensen lower bound on per-user rate, the equivalence between the
rate-lower-bound constraint and the sumcut threshold in $\mathcal{P}2$, feasibility transfer
$\mathcal{P}2 \implies \mathcal{P}1$, and the Section IV channel-gain specializations ($N_l = 1$
and $L = 1$ with DFT beamforming) from `Clustered_cell_free_networking.tex`
(`arXiv:2207.11641v1`).

## Main declarations

- `Papers.arxiv_2207_11641.strictConvexOn_logb_two_one_add_inv`,
  `Papers.arxiv_2207_11641.convexOn_logb_two_one_add_inv`:
  strict convexity of $x \mapsto \log_2(1 + 1/x)$ on $(0, \infty)$.
- `Papers.arxiv_2207_11641.userSINR_eq_inv_normalized`,
  `Papers.arxiv_2207_11641.perUserRateLowerBound_eq_cut`,
  `Papers.arxiv_2207_11641.perUserRateLowerBound_le_perUserRate`:
  normalized inverse-SINR formula, cut form of $R^{lb}(\mathcal{M})$, and Jensen lower bound
  $R^{lb}(\mathcal{M}) \le R(\mathcal{M})$.
- `Papers.arxiv_2207_11641.perUserRateLowerBound_ge_iff_sum_bipartiteCut_le`,
  `Papers.arxiv_2207_11641.isP2Feasible_iff_perUserRateLowerBound_ge`,
  `Papers.arxiv_2207_11641.isP2Feasible_imp_isP1Feasible`,
  `Papers.arxiv_2207_11641.isP1Feasible_of_rate_nonpos`,
  `Papers.arxiv_2207_11641.maxSubnetworksP2_le_maxSubnetworksP1`:
  cut-constraint equivalence for $\mathcal{P}2$ and optimality comparison
  $M_{\mathcal{P}2}^* \le M_{\mathcal{P}1}^*$.
- `Papers.arxiv_2207_11641.channelGainSq`,
  `Papers.arxiv_2207_11641.normalizedWeight_singleBeamPerAP`,
  `Papers.arxiv_2207_11641.minDist_of_isBestBeam_singleBeamPerAP`,
  `Papers.arxiv_2207_11641.normalizedWeight_singleAP`,
  `Papers.arxiv_2207_11641.dftBeamAngle`,
  `Papers.arxiv_2207_11641.dftBeamGain`,
  `Papers.arxiv_2207_11641.dftBeamDirichletKernel`,
  `Papers.arxiv_2207_11641.tendsto_dftBeamGain_of_aligned`:
  path-loss and beamforming specializations ($N_l = 1$ and $L = 1$) and DFT beam gain limit.

## Source correspondence

- `Clustered_cell_free_networking.tex` Section III.A,
  eqs. `\label{AveR-lb}`,
  `\label{const-sumcut}`
- `Clustered_cell_free_networking.tex` Section IV, eq. `\label{w}`,
  Section IV.A, and Section IV.B

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2207_11641

open Finset SimpleGraph Filter PaperLib
open scoped Topology

/-! ### 1. Convexity and Jensen Per-User Rate Lower Bound -/

section JensenLowerBound

private lemma hasDerivAt_logb_two_one_add_inv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ Real.logb 2 (1 + 1 / t)) (-1 / (Real.log 2 * (x * (x + 1)))) x := by
  have hx0 : x ≠ 0 := hx.ne'
  have hx1 : x + 1 ≠ 0 := by linarith
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hpos : 1 + 1 / x ≠ 0 := by positivity
  have hinv : HasDerivAt (fun t : ℝ ↦ 1 + 1 / t) (-1 / x ^ 2) x := by
    simpa [one_div, neg_div] using ((hasDerivAt_inv hx0).const_add (1 : ℝ))
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + 1 / t))
      ((-1 / x ^ 2) / (1 + 1 / x)) x := hinv.log hpos
  have hdiv : HasDerivAt (fun t : ℝ ↦ Real.log (1 + 1 / t) / Real.log 2)
      (((-1 / x ^ 2) / (1 + 1 / x)) / Real.log 2) x := hlog.div_const (Real.log 2)
  have hval : ((-1 / x ^ 2) / (1 + 1 / x)) / Real.log 2 =
      -1 / (Real.log 2 * (x * (x + 1))) := by
    field_simp [hx0, hx1, hlog2]
  simpa only [Real.log_div_log, hval] using hdiv

/-- The spectral efficiency map $x \mapsto \log_2(1 + 1/x)$ is strictly convex on
$(0, \infty)$. -/
theorem strictConvexOn_logb_two_one_add_inv :
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x ↦ Real.logb 2 (1 + 1 / x)) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi (0 : ℝ)) ?_ ?_
  · intro x hx
    exact (hasDerivAt_logb_two_one_add_inv hx).continuousAt.continuousWithinAt
  · rw [isOpen_Ioi.interior_eq]
    intro x hx y hy hxy
    rw [Set.mem_Ioi] at hx hy
    have hdx := (hasDerivAt_logb_two_one_add_inv hx).deriv
    have hdy := (hasDerivAt_logb_two_one_add_inv hy).deriv
    rw [hdx, hdy]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hdenx : 0 < Real.log 2 * (x * (x + 1)) := mul_pos hlog2 (mul_pos hx (by linarith))
    have hdeny : 0 < Real.log 2 * (y * (y + 1)) := mul_pos hlog2 (mul_pos hy (by linarith))
    have hlt_prod : x * (x + 1) < y * (y + 1) := by nlinarith
    have hlt_den : Real.log 2 * (x * (x + 1)) < Real.log 2 * (y * (y + 1)) :=
      mul_lt_mul_of_pos_left hlt_prod hlog2
    rw [neg_div, neg_div, neg_lt_neg_iff]
    exact one_div_lt_one_div_of_lt hdenx hlt_den

/-- The spectral efficiency map $x \mapsto \log_2(1 + 1/x)$ is convex on $(0, \infty)$. -/
theorem convexOn_logb_two_one_add_inv :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x ↦ Real.logb 2 (1 + 1 / x)) :=
  strictConvexOn_logb_two_one_add_inv.convexOn

variable {U B : Type*} {M : ℕ}

/-- Under positive transmit power, positive noise variance, and nonzero best-beam gain, the
normalized noise-plus-interference denominator of user `u` is strictly positive. -/
lemma inv_userSINR_term_pos [Fintype B] {P_t σSq : ℝ} (hP : 0 < P_t) (hσ : 0 < σSq)
    {g : U → B → ℂ} {bestBeam : U → B} (hg : ∀ u : U, g u (bestBeam u) ≠ 0)
    (label : U ⊕ B → Fin M) (u : U) :
    0 < σSq / (P_t * ‖g u (bestBeam u)‖ ^ 2) +
      ∑ b : B with label (.inr b) ≠ label (.inl u), normalizedWeight g bestBeam u b := by
  have hgn : 0 < ‖g u (bestBeam u)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hg u))
  have hnoise : 0 < σSq / (P_t * ‖g u (bestBeam u)‖ ^ 2) := div_pos hσ (mul_pos hP hgn)
  have hinter : 0 ≤ ∑ b : B with label (.inr b) ≠ label (.inl u),
      normalizedWeight g bestBeam u b :=
    Finset.sum_nonneg fun b _ ↦ normalizedWeight_nonneg g bestBeam u b
  linarith

/-- Expresses `userSINR` in normalized reciprocal form $\mu_u = 1 / x_u$, where
$x_u = \frac{\sigma^2}{P_t |g_{u,n_u^*}|^2} + \sum_{b \notin C_m} w_{u,b}$. -/
theorem userSINR_eq_inv_normalized [Fintype B] {P_t σSq : ℝ} (hP : 0 < P_t)
    {g : U → B → ℂ} {bestBeam : U → B} (hg : ∀ u : U, g u (bestBeam u) ≠ 0)
    (label : U ⊕ B → Fin M) (u : U) :
    userSINR P_t σSq g bestBeam label u =
      1 / (σSq / (P_t * ‖g u (bestBeam u)‖ ^ 2) +
        ∑ b : B with label (.inr b) ≠ label (.inl u), normalizedWeight g bestBeam u b) := by
  classical
  rw [userSINR_def, userInterference_def]
  have hgn : ‖g u (bestBeam u)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hg u))
  have hP0 : P_t ≠ 0 := hP.ne'
  have hden :
      σSq / (P_t * ‖g u (bestBeam u)‖ ^ 2) +
          ∑ b : B with label (.inr b) ≠ label (.inl u), normalizedWeight g bestBeam u b =
        ((∑ b : B with label (.inr b) ≠ label (.inl u), P_t * ‖g u b‖ ^ 2) + σSq) /
          (P_t * ‖g u (bestBeam u)‖ ^ 2) := by
    have hsum :
        (∑ b : B with label (.inr b) ≠ label (.inl u), normalizedWeight g bestBeam u b) =
          (∑ b : B with label (.inr b) ≠ label (.inl u), P_t * ‖g u b‖ ^ 2) /
            (P_t * ‖g u (bestBeam u)‖ ^ 2) := by
      simp_rw [normalizedWeight_apply]
      calc
        (∑ b : B with label (.inr b) ≠ label (.inl u),
            ‖g u b‖ ^ 2 / ‖g u (bestBeam u)‖ ^ 2)
            = ∑ b : B with label (.inr b) ≠ label (.inl u),
                (P_t * ‖g u b‖ ^ 2) * (P_t * ‖g u (bestBeam u)‖ ^ 2)⁻¹ := by
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              field_simp [hP0, hgn]
        _ = (∑ b : B with label (.inr b) ≠ label (.inl u), P_t * ‖g u b‖ ^ 2) /
              (P_t * ‖g u (bestBeam u)‖ ^ 2) := by
              rw [← Finset.sum_mul, div_eq_mul_inv]
    rw [hsum]
    ring
  rw [hden, one_div_div]

/-- Cut representation of the per-user rate lower bound:
$R^{lb}(\mathcal{M}) = \log_2\bigl(1 + \frac{K}{\beta + \frac{1}{2}\sum_{m=1}^M
\mathrm{cut}(C_m)}\bigr)$. -/
theorem perUserRateLowerBound_eq_cut [Fintype U] [Fintype B]
    (P_t σSq : ℝ) (g : U → B → ℂ) (bestBeam : U → B) (label : U ⊕ B → Fin M) :
    perUserRateLowerBound P_t σSq g bestBeam label =
      Real.logb 2 (1 + (Fintype.card U : ℝ) /
        (noiseTerm P_t σSq g bestBeam +
          (1 / 2 : ℝ) * ∑ m : Fin M,
            bipartiteCut (normalizedWeight g bestBeam) (SimpleGraph.segment label m))) := by
  classical
  rw [perUserRateLowerBound_def, sum_bipartiteCut_eq_two_mul_inter_sum]
  congr 3
  ring

/-- Jensen lower bound on the average per-user rate:
$R^{lb}(\mathcal{M}) \le R(\mathcal{M})$. -/
theorem perUserRateLowerBound_le_perUserRate [Fintype U] [Nonempty U] [Fintype B]
    {P_t σSq : ℝ} (hP : 0 < P_t) (hσ : 0 < σSq)
    {g : U → B → ℂ} {bestBeam : U → B} (hg : ∀ u : U, g u (bestBeam u) ≠ 0)
    (label : U ⊕ B → Fin M) :
    perUserRateLowerBound P_t σSq g bestBeam label ≤
      perUserRate P_t σSq g bestBeam label := by
  classical
  let K : ℝ := (Fintype.card U : ℝ)
  have hKpos : 0 < K := Nat.cast_pos.mpr Fintype.card_pos
  let x : U → ℝ := fun u ↦
    σSq / (P_t * ‖g u (bestBeam u)‖ ^ 2) +
      ∑ b : B with label (.inr b) ≠ label (.inl u), normalizedWeight g bestBeam u b
  let w : U → ℝ := fun _ ↦ 1 / K
  have hw0 : ∀ u ∈ (Finset.univ : Finset U), 0 ≤ w u := fun _ _ ↦ by positivity
  have hw1 : ∑ u ∈ (Finset.univ : Finset U), w u = 1 := by
    simp [w, K, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hmem : ∀ u ∈ (Finset.univ : Finset U), x u ∈ Set.Ioi (0 : ℝ) :=
    fun u _ ↦ inv_userSINR_term_pos hP hσ hg label u
  have hjensen := convexOn_logb_two_one_add_inv.map_sum_le hw0 hw1 hmem
  have hlhs_sum :
      (∑ u : U, w u • x u) =
        (noiseTerm P_t σSq g bestBeam +
          (1 / 2 : ℝ) * ∑ m : Fin M,
            bipartiteCut (normalizedWeight g bestBeam) (SimpleGraph.segment label m)) / K := by
    have hxsum :
        (∑ u : U, x u) =
          noiseTerm P_t σSq g bestBeam +
            (1 / 2 : ℝ) * ∑ m : Fin M,
              bipartiteCut (normalizedWeight g bestBeam) (SimpleGraph.segment label m) := by
      simp only [x, Finset.sum_add_distrib, ← noiseTerm_def]
      congr 1
      rw [sum_bipartiteCut_eq_two_mul_sum]
      have hne :
          (∑ u : U, ∑ b : B with label (.inr b) ≠ label (.inl u),
              normalizedWeight g bestBeam u b) =
            ∑ u : U, ∑ b : B with label (.inl u) ≠ label (.inr b),
              normalizedWeight g bestBeam u b := by
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr (by ext b; simp [ne_comm])
          fun _ _ ↦ rfl
      rw [hne]
      ring
    calc
      (∑ u : U, w u • x u) = (1 / K) * ∑ u : U, x u := by
        simp only [w, smul_eq_mul, Finset.mul_sum]
      _ = (noiseTerm P_t σSq g bestBeam +
          (1 / 2 : ℝ) * ∑ m : Fin M,
            bipartiteCut (normalizedWeight g bestBeam) (SimpleGraph.segment label m)) / K := by
        rw [hxsum, one_div_mul_eq_div]
  have hlhs :
      Real.logb 2 (1 + 1 / ∑ u : U, w u • x u) =
        perUserRateLowerBound P_t σSq g bestBeam label := by
    rw [hlhs_sum, one_div_div, perUserRateLowerBound_eq_cut]
  have hrhs :
      (∑ u : U, w u • Real.logb 2 (1 + 1 / x u)) =
        perUserRate P_t σSq g bestBeam label := by
    rw [perUserRate_eq_avg]
    simp only [w, smul_eq_mul, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← userSINR_eq_inv_normalized hP hg label u, ← userRate_def]
  rw [hlhs, hrhs] at hjensen
  exact hjensen

end JensenLowerBound

/-! ### 2. Cut Constraint Reformulation ($\mathcal{P}2 \implies \mathcal{P}1$) -/

section CutReformulation

variable {U B : Type*} {M : ℕ}

/-- When $R_{th} > 0$, the rate lower bound constraint $R^{lb}(\mathcal{M}) \ge R_{th}$ is
equivalent to the bipartite sumcut threshold constraint of problem $\mathcal{P}2$. -/
theorem perUserRateLowerBound_ge_iff_sum_bipartiteCut_le [Fintype U] [Nonempty U] [Fintype B]
    {P_t σSq R_th : ℝ} (hP : 0 < P_t) (hσ : 0 < σSq)
    {g : U → B → ℂ} {bestBeam : U → B} (hg : ∀ u : U, g u (bestBeam u) ≠ 0)
    (hR : 0 < R_th) (label : U ⊕ B → Fin M) :
    R_th ≤ perUserRateLowerBound P_t σSq g bestBeam label ↔
      ∑ m : Fin M, bipartiteCut (normalizedWeight g bestBeam)
          (SimpleGraph.segment label m) ≤
        sumcutThreshold (Fintype.card U) (noiseTerm P_t σSq g bestBeam) R_th := by
  classical
  rw [perUserRateLowerBound_eq_cut, sumcutThreshold_def]
  set β : ℝ := noiseTerm P_t σSq g bestBeam
  set C : ℝ :=
    ∑ m : Fin M, bipartiteCut (normalizedWeight g bestBeam) (SimpleGraph.segment label m)
  set K : ℝ := (Fintype.card U : ℝ)
  have hβ : 0 < β := noiseTerm_pos hP hσ hg
  have hC : 0 ≤ C := by
    rw [show C = ∑ m : Fin M,
        bipartiteCut (normalizedWeight g bestBeam) (SimpleGraph.segment label m) from rfl,
      sum_bipartiteCut_eq_two_mul_sum]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ ↦
      Finset.sum_nonneg fun b _ ↦ normalizedWeight_nonneg g bestBeam u b)
  have hden : 0 < β + (1 / 2 : ℝ) * C := by linarith
  have hK : 0 < K := Nat.cast_pos.mpr Fintype.card_pos
  have harg : 0 < 1 + K / (β + (1 / 2 : ℝ) * C) := by positivity
  have hpow : 0 < (2 : ℝ) ^ R_th - 1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hR)
  rw [Real.le_logb_iff_rpow_le (by norm_num) harg]
  constructor
  · intro hle
    have h1 : (2 : ℝ) ^ R_th - 1 ≤ K / (β + (1 / 2 : ℝ) * C) := by linarith
    have h2 : ((2 : ℝ) ^ R_th - 1) * (β + (1 / 2 : ℝ) * C) ≤ K := (le_div_iff₀ hden).mp h1
    have h3 : β + (1 / 2 : ℝ) * C ≤ K / ((2 : ℝ) ^ R_th - 1) :=
      (le_div_iff₀ hpow).mpr (by linarith)
    have h4 : C ≤ 2 * (K / ((2 : ℝ) ^ R_th - 1)) - 2 * β := by linarith
    simpa [mul_div_assoc'] using h4
  · intro hle
    have h1 : C ≤ 2 * (K / ((2 : ℝ) ^ R_th - 1)) - 2 * β := by simpa [mul_div_assoc'] using hle
    have h2 : β + (1 / 2 : ℝ) * C ≤ K / ((2 : ℝ) ^ R_th - 1) := by linarith
    have h3 : (β + (1 / 2 : ℝ) * C) * ((2 : ℝ) ^ R_th - 1) ≤ K := (le_div_iff₀ hpow).mp h2
    have h4 : (2 : ℝ) ^ R_th - 1 ≤ K / (β + (1 / 2 : ℝ) * C) :=
      (le_div_iff₀ hden).mpr (by linarith)
    linarith

/-- Characterization of $\mathcal{P}2$-feasibility directly via the rate lower bound $R^{lb}$
when $R_{th} > 0$. -/
theorem isP2Feasible_iff_perUserRateLowerBound_ge [Fintype U] [Nonempty U] [Fintype B]
    {P_t σSq R_th : ℝ} (hP : 0 < P_t) (hσ : 0 < σSq)
    {g : U → B → ℂ} {bestBeam : U → B} (hg : ∀ u : U, g u (bestBeam u) ≠ 0)
    (hR : 0 < R_th) (label : U ⊕ B → Fin M) :
    IsP2Feasible (normalizedWeight g bestBeam) (noiseTerm P_t σSq g bestBeam) R_th label ↔
      IsBeamPartition label ∧ R_th ≤ perUserRateLowerBound P_t σSq g bestBeam label := by
  rw [isP2Feasible_iff, perUserRateLowerBound_ge_iff_sum_bipartiteCut_le hP hσ hg hR]

/-- Existence of a $\mathcal{P}2$-feasible $M$-partition is equivalent to the inner-loop
mincut value `optimalP3Cut` satisfying the $\mathcal{P}5$ sumcut threshold. -/
theorem exists_isP2Feasible_iff_optimalP3Cut_le [Fintype U] [Fintype B]
    (W : Matrix U B ℝ) (β R_th : ℝ) (hM : 0 < M) (hMB : M ≤ Fintype.card B) :
    (∃ label : U ⊕ B → Fin M, IsP2Feasible W β R_th label) ↔
      optimalP3Cut W hM hMB ≤ sumcutThreshold (Fintype.card U) β R_th := by
  constructor
  · rintro ⟨label, hfeas⟩
    rw [isP2Feasible_iff] at hfeas
    exact (optimalP3Cut_le_of_isBeamPartition W hM hMB hfeas.1).trans hfeas.2
  · intro hle
    obtain ⟨label, hpart, heq⟩ := exists_isBeamPartition_eq_optimalP3Cut W hM hMB
    exact ⟨label, (isP2Feasible_iff W β R_th label).mpr ⟨hpart, heq ▸ hle⟩⟩

/-- Any partition feasible for problem $\mathcal{P}2$ is feasible for problem $\mathcal{P}1$
whenever $R_{th} > 0$. -/
theorem isP2Feasible_imp_isP1Feasible [Fintype U] [Nonempty U] [Fintype B]
    {P_t σSq R_th : ℝ} (hP : 0 < P_t) (hσ : 0 < σSq)
    {g : U → B → ℂ} {bestBeam : U → B} (hg : ∀ u : U, g u (bestBeam u) ≠ 0)
    (hR : 0 < R_th) {label : U ⊕ B → Fin M}
    (hfeas : IsP2Feasible (normalizedWeight g bestBeam)
      (noiseTerm P_t σSq g bestBeam) R_th label) :
    IsP1Feasible P_t σSq g bestBeam R_th label := by
  rw [isP2Feasible_iff_perUserRateLowerBound_ge hP hσ hg hR] at hfeas
  rw [isP1Feasible_iff]
  exact ⟨hfeas.1, hfeas.2.trans (perUserRateLowerBound_le_perUserRate hP hσ hg label)⟩

/-- When $R_{th} \le 0$ (in particular $R_{th} = 0$), every beam-constrained $M$-partition is
automatically feasible for $\mathcal{P}1$. -/
theorem isP1Feasible_of_rate_nonpos [Fintype U] [Fintype B]
    {P_t σSq R_th : ℝ} (hP : 0 ≤ P_t) (hσ : 0 ≤ σSq) (hR : R_th ≤ 0)
    (g : U → B → ℂ) (bestBeam : U → B) {label : U ⊕ B → Fin M}
    (hpart : IsBeamPartition label) :
    IsP1Feasible P_t σSq g bestBeam R_th label := by
  rw [isP1Feasible_iff]
  refine ⟨hpart, hR.trans ?_⟩
  rw [perUserRate_eq_avg]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ ↦ ?_)
  rw [userRate_def]
  refine Real.logb_nonneg (by norm_num) ?_
  have hsinr : 0 ≤ userSINR P_t σSq g bestBeam label u := by
    rw [userSINR_def]
    exact div_nonneg (mul_nonneg hP (sq_nonneg _))
      (add_nonneg (userInterference_nonneg hP g label u) hσ)
  linarith

/-- In the unconstrained rate regime $R_{th} \le 0$ with at least one beam, problem
$\mathcal{P}1$ achieves the maximum possible number of subnetworks $|B|$. -/
theorem maxSubnetworksP1_of_rate_nonpos [Fintype U] [Fintype B] [Nonempty B]
    {P_t σSq R_th : ℝ} (hP : 0 ≤ P_t) (hσ : 0 ≤ σSq) (hR : R_th ≤ 0)
    (g : U → B → ℂ) (bestBeam : U → B) :
    maxSubnetworksP1 P_t σSq g bestBeam R_th = Fintype.card B := by
  refine le_antisymm (maxSubnetworksP1_le_card P_t σSq g bestBeam R_th) ?_
  obtain ⟨label, hmem⟩ := (beamPartitions_nonempty_iff (U := U) (B := B) Fintype.card_pos).mpr
    le_rfl
  exact le_maxSubnetworksP1_of_feasible le_rfl
    (isP1Feasible_of_rate_nonpos hP hσ hR g bestBeam (mem_beamPartitions_iff.mp hmem))

/-- The optimal number of subnetworks in problem $\mathcal{P}2$ is a lower bound on the optimal
number of subnetworks in problem $\mathcal{P}1$ whenever $R_{th} > 0$. -/
theorem maxSubnetworksP2_le_maxSubnetworksP1 [Fintype U] [Nonempty U] [Fintype B]
    {P_t σSq R_th : ℝ} (hP : 0 < P_t) (hσ : 0 < σSq)
    {g : U → B → ℂ} {bestBeam : U → B} (hg : ∀ u : U, g u (bestBeam u) ≠ 0)
    (hR : 0 < R_th) :
    maxSubnetworksP2 (normalizedWeight g bestBeam) (noiseTerm P_t σSq g bestBeam) R_th ≤
      maxSubnetworksP1 P_t σSq g bestBeam R_th := by
  set M₂ := maxSubnetworksP2 (normalizedWeight g bestBeam) (noiseTerm P_t σSq g bestBeam) R_th
  by_cases h0 : M₂ = 0
  · simp [h0]
  · have hpos : 0 < M₂ := Nat.pos_of_ne_zero h0
    obtain ⟨label, hfeas2⟩ := exists_isP2Feasible_of_maxSubnetworksP2_pos hpos
    have hfeas1 : IsP1Feasible P_t σSq g bestBeam R_th label :=
      isP2Feasible_imp_isP1Feasible hP hσ hg hR hfeas2
    have hle_card : M₂ ≤ Fintype.card B :=
      maxSubnetworksP2_le_card (normalizedWeight g bestBeam) (noiseTerm P_t σSq g bestBeam) R_th
    exact le_maxSubnetworksP1_of_feasible hle_card hfeas1

end CutReformulation

/-! ### 3. Section IV Channel Model and Special Cases ($N_l = 1$ and $L = 1$) -/

section ChannelModels

variable {U B : Type*}

/-- Path-loss and beamforming squared channel gain model $|g_{u,b}|^2 = d_{u,b}^{-\alpha} D_{u,b}$
from Section IV of the paper. -/
noncomputable def channelGainSq (d : U → B → ℝ) (α : ℝ) (D : U → B → ℝ) (u : U) (b : B) : ℝ :=
  d u b ^ (-α) * D u b

lemma channelGainSq_def (d : U → B → ℝ) (α : ℝ) (D : U → B → ℝ) :
    channelGainSq d α D = fun u b ↦ d u b ^ (-α) * D u b := by
  unfold channelGainSq; rfl

@[simp, grind =]
lemma channelGainSq_apply (d : U → B → ℝ) (α : ℝ) (D : U → B → ℝ) (u : U) (b : B) :
    channelGainSq d α D u b = d u b ^ (-α) * D u b := by
  unfold channelGainSq; rfl

/-- Under the path-loss and beamforming channel model, `normalizedWeight` equals the ratio
$w_{u,b} = \frac{d_{u,b}^{-\alpha} D_{u,b}}{d_{u, n_u^*}^{-\alpha} D_{u, n_u^*}}$. -/
theorem normalizedWeight_eq_channelGainSq {g : U → B → ℂ} {d D : U → B → ℝ} {α : ℝ}
    (hg : ∀ u b, ‖g u b‖ ^ 2 = channelGainSq d α D u b)
    (bestBeam : U → B) (u : U) (b : B) :
    normalizedWeight g bestBeam u b =
      (d u b ^ (-α) * D u b) / (d u (bestBeam u) ^ (-α) * D u (bestBeam u)) := by
  rw [normalizedWeight_apply, hg u b, hg u (bestBeam u), channelGainSq_apply, channelGainSq_apply]

/-- Special case $N_l = 1$ (cell-free massive MIMO, single omnidirectional antenna per AP,
$D_{u,b} = 1$): normalized weight reduces to $d_{u,b}^{-\alpha} / d_{u,n_u^*}^{-\alpha}$. -/
theorem normalizedWeight_singleBeamPerAP {g : U → B → ℂ} {d : U → B → ℝ} {α : ℝ}
    (hg : ∀ u b, ‖g u b‖ ^ 2 = d u b ^ (-α))
    (bestBeam : U → B) (u : U) (b : B) :
    normalizedWeight g bestBeam u b = d u b ^ (-α) / d u (bestBeam u) ^ (-α) := by
  have hg' : ∀ u b, ‖g u b‖ ^ 2 = channelGainSq d α (fun _ _ ↦ 1) u b := fun u b ↦ by
    rw [channelGainSq_apply, mul_one, hg u b]
  simpa using normalizedWeight_eq_channelGainSq hg' bestBeam u b

/-- Special case $N_l = 1$: maximizing the omnidirectional channel gain $d_{u,b}^{-\alpha}$
with $\alpha > 0$ selects the closest AP ($d_{u, n_u^*} = \min_b d_{u,b}$). -/
theorem minDist_of_isBestBeam_singleBeamPerAP {g : U → B → ℂ} {d : U → B → ℝ} {α : ℝ}
    (hd : ∀ u b, 0 < d u b) (hα : 0 < α)
    (hg : ∀ u b, ‖g u b‖ ^ 2 = d u b ^ (-α))
    {bestBeam : U → B} (hbest : IsBestBeam g bestBeam) (u : U) (b : B) :
    d u (bestBeam u) ≤ d u b := by
  have hle : d u b ^ (-α) ≤ d u (bestBeam u) ^ (-α) := by
    simpa [isBestBeam_iff, hg] using (isBestBeam_iff g bestBeam).mp hbest u b
  by_contra! hlt
  have hpow : d u b ^ α < d u (bestBeam u) ^ α := Real.rpow_lt_rpow (hd u b).le hlt hα
  have hpos : 0 < d u b ^ α := Real.rpow_pos_of_pos (hd u b) α
  have hinv : (d u (bestBeam u) ^ α)⁻¹ < (d u b ^ α)⁻¹ :=
    (inv_lt_inv₀ (hpos.trans hpow) hpos).mpr hpow
  rw [← Real.rpow_neg (hd u (bestBeam u)).le, ← Real.rpow_neg (hd u b).le] at hinv
  exact hinv.not_ge hle

/-- Special case $L = 1$ (single-cell fixed-beam massive MIMO, beam-independent distance
$d_{u,b} = d_0(u)$): the path-loss factor cancels and $w_{u,b} = D_{u,b} / D_{u,n_u^*}$. -/
theorem normalizedWeight_singleAP {g : U → B → ℂ} {d0 : U → ℝ} {D : U → B → ℝ} {α : ℝ}
    (hd : ∀ u, 0 < d0 u)
    (hg : ∀ u b, ‖g u b‖ ^ 2 = d0 u ^ (-α) * D u b)
    (bestBeam : U → B) (u : U) (b : B) :
    normalizedWeight g bestBeam u b = D u b / D u (bestBeam u) := by
  rw [normalizedWeight_apply, hg u b, hg u (bestBeam u)]
  have hne : d0 u ^ (-α) ≠ 0 := (Real.rpow_pos_of_pos (hd u) (-α)).ne'
  exact mul_div_mul_left _ _ hne

/-- Special case $L = 1$: maximizing $|g_{u,b}|^2 = d_0(u)^{-\alpha} D_{u,b}$ selects a beam
maximizing the beamforming power gain $D_{u,b}$. -/
theorem maxGain_of_isBestBeam_singleAP {g : U → B → ℂ} {d0 : U → ℝ} {D : U → B → ℝ} {α : ℝ}
    (hd : ∀ u, 0 < d0 u)
    (hg : ∀ u b, ‖g u b‖ ^ 2 = d0 u ^ (-α) * D u b)
    {bestBeam : U → B} (hbest : IsBestBeam g bestBeam) (u : U) (b : B) :
    D u b ≤ D u (bestBeam u) := by
  have hle : d0 u ^ (-α) * D u b ≤ d0 u ^ (-α) * D u (bestBeam u) := by
    simpa [isBestBeam_iff, hg] using (isBestBeam_iff g bestBeam).mp hbest u b
  exact le_of_mul_le_mul_left hle (Real.rpow_pos_of_pos (hd u) (-α))

/-- DFT beam center angle $\psi_n = (-\frac{N+1}{2} + (n + 1))\pi$ for 0-indexed `n : Fin N`
(matching 1-indexed $n \in \{1, \dots, N\}$ in Section IV.B). -/
noncomputable def dftBeamAngle (N : ℕ) (n : Fin N) : ℝ :=
  (-(N + 1 : ℝ) / 2 + ((n : ℕ) + 1 : ℝ)) * Real.pi

lemma dftBeamAngle_def (N : ℕ) :
    dftBeamAngle N = fun n : Fin N ↦ (-(N + 1 : ℝ) / 2 + ((n : ℕ) + 1 : ℝ)) * Real.pi := by
  unfold dftBeamAngle; rfl

@[simp, grind =]
lemma dftBeamAngle_apply (N : ℕ) (n : Fin N) :
    dftBeamAngle N n = (-(N + 1 : ℝ) / 2 + ((n : ℕ) + 1 : ℝ)) * Real.pi := by
  unfold dftBeamAngle; rfl

/-- DFT beamforming power gain
$D_{k,n} = \frac{\sin^2(\frac{N\pi}{2}\cos\theta - \psi_n)}
{N \sin^2(\frac{\pi}{2}\cos\theta - \frac{1}{N}\psi_n)}$
for a uniform linear array with $N$ half-wavelength spaced antennas (Section IV.B). -/
noncomputable def dftBeamGain (N : ℕ) (θ : ℝ) (n : Fin N) : ℝ :=
  (Real.sin (N * Real.pi / 2 * Real.cos θ - dftBeamAngle N n)) ^ 2 /
    (N * (Real.sin (Real.pi / 2 * Real.cos θ - dftBeamAngle N n / N)) ^ 2)

lemma dftBeamGain_def (N : ℕ) (θ : ℝ) (n : Fin N) :
    dftBeamGain N θ n =
      (Real.sin (N * Real.pi / 2 * Real.cos θ - dftBeamAngle N n)) ^ 2 /
        (N * (Real.sin (Real.pi / 2 * Real.cos θ - dftBeamAngle N n / N)) ^ 2) := by
  unfold dftBeamGain; rfl

@[simp, grind =]
lemma dftBeamGain_apply (N : ℕ) (θ : ℝ) (n : Fin N) :
    dftBeamGain N θ n =
      (Real.sin (N * Real.pi / 2 * Real.cos θ - dftBeamAngle N n)) ^ 2 /
        (N * (Real.sin (Real.pi / 2 * Real.cos θ - dftBeamAngle N n / N)) ^ 2) := by
  unfold dftBeamGain; rfl

lemma dftBeamGain_nonneg (N : ℕ) (θ : ℝ) (n : Fin N) : 0 ≤ dftBeamGain N θ n := by
  rw [dftBeamGain_apply]
  positivity

/-- Normalized Fejér/Dirichlet kernel representation
$\frac{1}{N}\bigl\|\sum_{k=0}^{N-1} e^{2 i k x}\bigr\|^2$, providing the continuous extension of
the DFT beam gain across exact beam alignment ($\sin x = 0$). -/
noncomputable def dftBeamDirichletKernel (N : ℕ) (x : ℝ) : ℝ :=
  ‖∑ k : Fin N, Complex.exp (Complex.I * (2 * (k : ℕ) * x))‖ ^ 2 / (N : ℝ)

lemma dftBeamDirichletKernel_def (N : ℕ) :
    dftBeamDirichletKernel N = fun x : ℝ ↦
      ‖∑ k : Fin N, Complex.exp (Complex.I * (2 * (k : ℕ) * x))‖ ^ 2 / (N : ℝ) := by
  unfold dftBeamDirichletKernel; rfl

@[simp, grind =]
lemma dftBeamDirichletKernel_apply (N : ℕ) (x : ℝ) :
    dftBeamDirichletKernel N x =
      ‖∑ k : Fin N, Complex.exp (Complex.I * (2 * (k : ℕ) * x))‖ ^ 2 / (N : ℝ) := by
  unfold dftBeamDirichletKernel; rfl

lemma dftBeamDirichletKernel_nonneg (N : ℕ) (x : ℝ) : 0 ≤ dftBeamDirichletKernel N x := by
  rw [dftBeamDirichletKernel_apply]
  positivity

lemma continuous_dftBeamDirichletKernel (N : ℕ) : Continuous (dftBeamDirichletKernel N) := by
  rw [dftBeamDirichletKernel_def]
  fun_prop

lemma dftBeamDirichletKernel_zero {N : ℕ} (hN : 0 < N) :
    dftBeamDirichletKernel N 0 = (N : ℝ) := by
  rw [dftBeamDirichletKernel_apply]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Complex.norm_natCast]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp [hN0]

private lemma norm_dirichlet_sum_mul_sin (N : ℕ) (x : ℝ) :
    ‖∑ k : Fin N, Complex.exp (Complex.I * (2 * (k : ℕ) * x))‖ * |Real.sin x| =
      |Real.sin (N * x)| := by
  let z : ℂ := Complex.exp (Complex.I * (2 * x))
  have hsum : (∑ k : Fin N, Complex.exp (Complex.I * (2 * (k : ℕ) * x))) =
      ∑ k ∈ Finset.range N, z ^ k := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [z, ← Complex.exp_nat_mul]
    congr 1
    ring
  have hgeom : (∑ k ∈ Finset.range N, z ^ k) * (z - 1) = z ^ N - 1 := geom_sum_mul z N
  have hnorm_eq : ‖∑ k ∈ Finset.range N, z ^ k‖ * ‖z - 1‖ = ‖z ^ N - 1‖ := by
    rw [← norm_mul, hgeom]
  have hz_sub : ‖z - 1‖ = 2 * |Real.sin x| := by
    have h1 := Complex.norm_exp_I_mul_ofReal_sub_one (2 * x)
    have h2 : Complex.I * ↑(2 * x) = Complex.I * (2 * (x : ℂ)) := by push_cast; ring
    have h3 : (2 * x) / 2 = x := by ring
    rw [h2] at h1
    rw [show z = Complex.exp (Complex.I * (2 * (x : ℂ))) from rfl, h1, h3,
      Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num)]
  have hzN : z ^ N = Complex.exp (Complex.I * ↑(2 * (N * x))) := by
    simp only [z, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hzN_sub : ‖z ^ N - 1‖ = 2 * |Real.sin (N * x)| := by
    have h1 := Complex.norm_exp_I_mul_ofReal_sub_one (2 * (N * x))
    have h3 : (2 * (N * x)) / 2 = N * x := by ring
    rw [hzN, h1, h3, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num)]
  rw [← hsum, hz_sub, hzN_sub] at hnorm_eq
  linarith

/-- Off the singular points where $\sin x = 0$, the exponential sum `dftBeamDirichletKernel`
agrees identically with the Dirichlet ratio $\frac{\sin^2(N x)}{N \sin^2 x}$. -/
theorem dftBeamDirichletKernel_eq_sin_sq_div (N : ℕ) {x : ℝ} (hsin : Real.sin x ≠ 0) :
    dftBeamDirichletKernel N x = Real.sin (N * x) ^ 2 / (N * Real.sin x ^ 2) := by
  have hmul := congrArg (· ^ 2) (norm_dirichlet_sum_mul_sin N x)
  simp only [mul_pow, sq_abs] at hmul
  have hsin2 : Real.sin x ^ 2 ≠ 0 := pow_ne_zero 2 hsin
  rw [dftBeamDirichletKernel_apply, ← mul_div_mul_right _ (N : ℝ) hsin2, hmul]

/-- Away from zeros of $\sin(\frac{\pi}{2}\cos\theta - \frac{1}{N}\psi_n)$, `dftBeamGain`
equals the continuous Dirichlet kernel `dftBeamDirichletKernel`. -/
theorem dftBeamGain_eq_dirichlet {N : ℕ} (hN : 0 < N) (θ : ℝ) (n : Fin N)
    (hsin : Real.sin (Real.pi / 2 * Real.cos θ - dftBeamAngle N n / N) ≠ 0) :
    dftBeamGain N θ n =
      dftBeamDirichletKernel N (Real.pi / 2 * Real.cos θ - dftBeamAngle N n / N) := by
  rw [dftBeamGain_apply, dftBeamDirichletKernel_eq_sin_sq_div N hsin]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have harg : (N : ℝ) * (Real.pi / 2 * Real.cos θ - dftBeamAngle N n / N) =
      N * Real.pi / 2 * Real.cos θ - dftBeamAngle N n := by
    field_simp [hN0]
  rw [harg]

private lemma sin_ne_zero_of_ne_zero_of_abs_lt_pi {x : ℝ}
    (hx0 : x ≠ 0) (hxpi : |x| < Real.pi) : Real.sin x ≠ 0 := by
  intro hzero
  rcases lt_trichotomy x 0 with hxlt | rfl | hxgt
  · have hpos : 0 < Real.sin (-x) :=
      Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hxlt) (by linarith [abs_lt.mp hxpi])
    rw [Real.sin_neg, hzero, neg_zero] at hpos
    exact lt_irrefl 0 hpos
  · exact hx0 rfl
  · exact (Real.sin_pos_of_pos_of_lt_pi hxgt (by linarith [abs_lt.mp hxpi])).ne' hzero

/-- As $x \to 0$ ($x \ne 0$), the Dirichlet ratio $\frac{\sin^2(Nx)}{N \sin^2 x}$ converges to
$N$. -/
theorem tendsto_dftBeamDirichletKernel_zero {N : ℕ} (hN : 0 < N) :
    Tendsto (fun x ↦ Real.sin (N * x) ^ 2 / (N * Real.sin x ^ 2))
      (𝓝[≠] (0 : ℝ)) (𝓝 (N : ℝ)) := by
  have hcont : Tendsto (dftBeamDirichletKernel N) (𝓝[≠] (0 : ℝ)) (𝓝 (N : ℝ)) := by
    rw [← dftBeamDirichletKernel_zero hN]
    exact (continuous_dftBeamDirichletKernel N).continuousWithinAt
  refine hcont.congr' ?_
  have hball : Metric.ball (0 : ℝ) Real.pi ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 Real.pi_pos
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hball] with x hx0 hxball
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hxball
  exact dftBeamDirichletKernel_eq_sin_sq_div N (sin_ne_zero_of_ne_zero_of_abs_lt_pi hx0 hxball)

/-- Every DFT beam `n : Fin N` ($N > 0$) admits an exact alignment angle
$\theta_0 \in [0, \pi]$ satisfying $\frac{\pi}{2}\cos\theta_0 = \frac{1}{N}\psi_n$. -/
theorem exists_aligned_angle_dftBeam {N : ℕ} (hN : 0 < N) (n : Fin N) :
    ∃ θ₀ : ℝ, Real.pi / 2 * Real.cos θ₀ = dftBeamAngle N n / N := by
  let c : ℝ := (-(N + 1 : ℝ) + 2 * ((n : ℕ) + 1 : ℝ)) / N
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hc_lo : -1 ≤ c := by
    rw [le_div_iff₀ hNpos]
    have : (0 : ℝ) ≤ (n : ℕ) := Nat.cast_nonneg _
    linarith
  have hc_hi : c ≤ 1 := by
    rw [div_le_one hNpos]
    have hlt : ((n : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast n.isLt
    linarith
  refine ⟨Real.arccos c, ?_⟩
  rw [Real.cos_arccos hc_lo hc_hi, dftBeamAngle_apply]
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  dsimp only [c]
  field_simp [hN0]

/-- At exact beam alignment $\frac{\pi}{2}\cos\theta_0 = \frac{1}{N}\psi_n$, the DFT beam
gain `dftBeamGain N θ n` converges to the array size $N$ as $\theta \to \theta_0$
($\theta \ne \theta_0$). -/
theorem tendsto_dftBeamGain_of_aligned {N : ℕ} (hN : 0 < N) (n : Fin N) {θ₀ : ℝ}
    (halign : Real.pi / 2 * Real.cos θ₀ = dftBeamAngle N n / N) :
    Tendsto (fun θ ↦ dftBeamGain N θ n) (𝓝[≠] θ₀) (𝓝 (N : ℝ)) := by
  let φ : ℝ → ℝ := fun θ ↦ Real.pi / 2 * Real.cos θ - dftBeamAngle N n / N
  have hφ_cont : Continuous φ :=
    (continuous_const.mul Real.continuous_cos).sub continuous_const
  have hφ0 : φ θ₀ = 0 := sub_eq_zero.mpr halign
  have hφ_ne : ∀ᶠ θ in 𝓝[≠] θ₀, φ θ ≠ 0 := by
    by_cases hsin : Real.sin θ₀ = 0
    · have hball : Metric.ball θ₀ Real.pi ∈ 𝓝 θ₀ := Metric.ball_mem_nhds θ₀ Real.pi_pos
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hball] with θ hθ hmem
      intro hzero
      dsimp only [φ] at hzero
      have hcos_eq : Real.cos θ = Real.cos θ₀ := by
        have hsub : Real.pi / 2 * Real.cos θ = Real.pi / 2 * Real.cos θ₀ := by
          linarith [hzero, halign]
        exact mul_left_cancel₀ (div_ne_zero Real.pi_ne_zero (by norm_num)) hsub
      have hcos_sub : Real.cos (θ - θ₀) = 1 := by
        rw [Real.cos_sub, hcos_eq, hsin, mul_zero, add_zero, ← sq]
        have hsc := Real.sin_sq_add_cos_sq θ₀
        rw [hsin, sq, mul_zero, zero_add] at hsc
        exact hsc
      rw [Metric.mem_ball, Real.dist_eq] at hmem
      have hne0 : θ - θ₀ ≠ 0 := sub_ne_zero.mpr hθ
      have hcos_lt : Real.cos (θ - θ₀) < 1 := by
        rcases lt_trichotomy (θ - θ₀) 0 with hlt | h0 | hgt
        · rw [← Real.cos_neg, ← Real.cos_zero]
          exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
            ⟨(neg_pos.mpr hlt).le, by linarith [abs_lt.mp hmem]⟩ (neg_pos.mpr hlt)
        · exact absurd h0 hne0
        · rw [← Real.cos_zero]
          exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
            ⟨hgt.le, by linarith [abs_lt.mp hmem]⟩ hgt
      linarith
    · have hderiv : HasDerivAt φ (- (Real.pi / 2 * Real.sin θ₀)) θ₀ := by
        have hc : HasDerivAt (fun θ ↦ Real.pi / 2 * Real.cos θ)
            (Real.pi / 2 * (-Real.sin θ₀)) θ₀ :=
          (Real.hasDerivAt_cos θ₀).const_mul (Real.pi / 2)
        simpa [φ] using hc.sub_const (dftBeamAngle N n / N)
      have hne_lim : -(Real.pi / 2 * Real.sin θ₀) ≠ 0 :=
        neg_ne_zero.mpr (mul_ne_zero (div_ne_zero Real.pi_ne_zero (by norm_num)) hsin)
      have hev : ∀ᶠ h in 𝓝[≠] (0 : ℝ), h⁻¹ * (φ (θ₀ + h) - φ θ₀) ≠ 0 :=
        hderiv.tendsto_slope_zero.eventually_ne hne_lim
      have hshift : Tendsto (fun θ ↦ θ - θ₀) (𝓝[≠] θ₀) (𝓝[≠] (0 : ℝ)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have ht : Tendsto (fun θ : ℝ ↦ θ - θ₀) (𝓝 θ₀) (𝓝 (θ₀ - θ₀)) :=
            (continuous_id.sub continuous_const).continuousAt
          rw [sub_self] at ht
          exact ht.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with θ hθ
          exact sub_ne_zero.mpr hθ
      filter_upwards [hshift.eventually hev] with θ hθ
      intro hzero
      simp only [hzero, hφ0, sub_self, mul_zero, ne_eq, not_true_eq_false, add_sub_cancel] at hθ
  have htend_φ : Tendsto φ (𝓝[≠] θ₀) (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hφ0 ▸ hφ_cont.continuousWithinAt, hφ_ne⟩
  have hmain := (tendsto_dftBeamDirichletKernel_zero hN).comp htend_φ
  refine hmain.congr' ?_
  have hball : ∀ᶠ θ in 𝓝[≠] θ₀, |φ θ| < Real.pi := by
    have hmem : Metric.ball (0 : ℝ) Real.pi ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 Real.pi_pos
    filter_upwards [htend_φ.mono_right nhdsWithin_le_nhds hmem] with θ hθ
    rwa [Set.mem_preimage, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hθ
  filter_upwards [hφ_ne, hball] with θ hne habs
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have harg : (N : ℝ) * φ θ = N * Real.pi / 2 * Real.cos θ - dftBeamAngle N n := by
    simp only [φ]
    field_simp [hN0]
  simp only [Function.comp_apply, dftBeamGain_apply, ← harg]
  rfl

end ChannelModels

end Papers.arxiv_2207_11641
