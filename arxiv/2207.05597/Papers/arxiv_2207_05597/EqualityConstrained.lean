module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengmeng Song, Yong Xia, Jinyang Zheng, "On
   globally solving nonconvex trust region subproblem via projected gradient method",
   arXiv:2207.05597, https://arxiv.org/abs/2207.05597. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_05597.LiftedGlobalConvergence
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Order.IntermediateValue

/-!
# Equality-Constrained Trust-Region Subproblem (TRSe): GPG, Lifted (PGe2), and KKT Characterization

Formalization of Section 4 (lines 665–813, Proposition 4.1, Lemma 4.2, and `(TRSe)` KKT
optimality and recovery) of Song, Xia, and Zheng (`arXiv:2207.05597v1`):

1. **Generalized Projected Gradient `(GPG)` (Proposition 4.1)**: sufficient
   decrease along `(GPG)` iterations on compact LICQ constraint manifolds `{x | g(x) = 0}` and
   first-order KKT stationarity of every accumulation point (`gpgStep_descent`,
   `gpgStep_descent_printed_const_false`, `gpgSeq_clusterPt_stationary`).
2. **Lifted `(PGe2)` Convergence to Stationary Points (Lemma 4.2)**:
   finite termination or global sequence convergence of `(PGe2)` on `∂B_{2n}` to a KKT stationary
   point of `(De)` (`pgeStep_descent`, `tendsto_liftedPgeSeq_stationary`).
3. **KKT Characterization & Solution Recovery for `(TRSe)` and `(De)`**: necessary and sufficient
   global optimality on `∂B_n` (`isTrseGlobalMin_iff_existsUnique_kkt`) and solution recovery from
   `(De)` (`isTrseGlobalMin_recoverTrsSol_sphere`).

## Main declarations

- **Proposition 4.1**: `gpgStep_descent`, `gpgStep_descent_printed_const_false`,
  `gpgSeq_clusterPt_stationary`.
- **Lemma 4.2**: `pgeStep_descent`, `tendsto_liftedPgeSeq_stationary`.
- **`(TRSe)` KKT & Recovery**: `isTrseGlobalMin_iff_existsUnique_kkt`,
  `isTrseGlobalMin_recoverTrsSol_sphere`.

## Source correspondence

- `TRS_Solving_0711.tex` (`arXiv:2207.05597v1`, Section 4):
  - Proposition 4.1 (lines 670–723): `gpgStep_descent`,
    `gpgStep_descent_printed_const_false`, `gpgSeq_clusterPt_stationary`.
  - Lemma 4.2 (lines 729–813): `pgeStep_descent`,
    `tendsto_liftedPgeSeq_stationary`.
  - Theorem 4.3 prerequisites (lines 816–841): `isTrseGlobalMin_iff_existsUnique_kkt`,
    `isTrseGlobalMin_recoverTrsSol_sphere`.

## Formalization Notes

- In Proposition 4.1(i) (`TRS_Solving_0711.tex:687-689`), the display prints the factor
  `1 / η_e` instead of `1 / (2 * η_e)`. Because `‖x^{k+1} - s^k‖² - ‖x^k - s^k‖² ≤ 0`, the
  factor `1 / η_e` yields a strictly smaller (invalid) upper bound, whereas the paper's own proof
  (`TRS_Solving_0711.tex:700`) derives the valid constant `1 / (2 * η_e)`. `gpgStep_descent`
  formalizes the valid bound with `1 / (2 * η_e)`, and `gpgStep_descent_printed_const_false`
  exhibits a concrete 1D counterexample refuting the printed `1 / η_e` bound.
- In Lemma 4.2 (`TRS_Solving_0711.tex:761`), the statement prints `z⁰ ∈ B_{2n}`, whereas `(De)`
  minimizes over `∂B_{2n}` and the descent/feasibility argument requires `z⁰ ∈ ∂B_{2n}` (matching
  line 803 of the proof and Theorem 4.3 at line 817). `tendsto_liftedPgeSeq_stationary` takes
  `hz₀ : z₀ ∈ unitSphere (ι ⊕ ι)`.
-/
public section

open Filter Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2207_05597

section DefLemmas

private lemma metricProjSet_def {E : Type*} [PseudoMetricSpace E] (Q : Set E) (y : E) :
    metricProjSet Q y = {x ∈ Q | ∀ z ∈ Q, dist x y ≤ dist z y} := rfl

private lemma isGpgStep_def {E : Type*} [PseudoMetricSpace E] (gradH : E → E) (Q : Set E)
    (η : ℝ) [SMul ℝ E] [Sub E] (x x' : E) :
    IsGpgStep gradH Q η x x' =
      (let s := x - η • gradH x
       x' ∈ metricProjSet Q s ∧ ∀ z ∈ metricProjSet Q s, dist x' x ≤ dist z x) := rfl

private lemma trseOptVal_def {ι : Type*} [Fintype ι] (H : Matrix ι ι ℝ) (c : ι → ℝ) :
    trseOptVal H c = sInf (trsObj H c '' unitSphere ι) := rfl

private lemma isTrseStationary_def {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℝ)
    (c : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    IsTrseStationary H c x = ∃ lam : ℝ, IsTrseKKT H c x lam := rfl

private lemma liftedPgeSeq_def {ι : Type*} [Fintype ι] (H : Matrix ι ι ℝ) (c : ι → ℝ)
    (η : ℝ) (z₀ : EuclideanSpace ℝ (ι ⊕ ι)) :
    liftedPgeSeq H c η z₀ = pgeSeq (liftMat H) (liftVec c) η z₀ := rfl

end DefLemmas

/-! ### Proposition 4.1: Generalized Projected Gradient `(GPG)` -/

section GeneralizedProjectedGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- **Proposition 4.1, part (i)**: one `(GPG)` step `x ↦ x'` on `Q` with
constant step size `ηe ∈ (0, 1 / L]` satisfies the descent bound
`h(x') - h(x) ≤ (1 / (2 * ηe)) * (‖x' - s‖² - ‖x - s‖²) ≤ 0`, where `s = x - ηe ∇h(x)`. -/
theorem gpgStep_descent {Q : Set E} {h : E → ℝ} {gradH : E → E} {L ηe : ℝ}
    (hL : 0 < L) (hηe0 : 0 < ηe) (hηeL : ηe ≤ 1 / L)
    (hh_smooth : ∀ x ∈ Q, ∀ y ∈ Q, h y - h x ≤ inner ℝ (gradH x) (y - x) + (L / 2) * ‖y - x‖ ^ 2)
    {x x' : E} (hx : x ∈ Q) (hstep : IsGpgStep gradH Q ηe x x') :
    let s := x - ηe • gradH x
    h x' - h x ≤ (1 / (2 * ηe)) * (‖x' - s‖ ^ 2 - ‖x - s‖ ^ 2) ∧
      ‖x' - s‖ ^ 2 - ‖x - s‖ ^ 2 ≤ 0 := by
  intro s
  rw [isGpgStep_def] at hstep
  dsimp only at hstep
  rw [metricProjSet_def] at hstep
  rcases hstep with ⟨⟨hx'_mem, hx'_proj⟩, _⟩
  have hdist_le : ‖x' - s‖ ≤ ‖x - s‖ := by
    simpa only [dist_eq_norm] using hx'_proj x hx
  have hsq_nonpos : ‖x' - s‖ ^ 2 - ‖x - s‖ ^ 2 ≤ 0 := by
    nlinarith [norm_nonneg (x' - s), norm_nonneg (x - s)]
  have hL_le : L ≤ 1 / ηe := (le_div_iff₀ hηe0).mpr (by linarith [(le_div_iff₀ hL).mp hηeL])
  have hsm := hh_smooth x hx x' hx'_mem
  have hquad_le : (L / 2) * ‖x' - x‖ ^ 2 ≤ (1 / (2 * ηe)) * ‖x' - x‖ ^ 2 := by
    have hhalf : L / 2 ≤ 1 / (2 * ηe) := by
      have : 1 / (2 * ηe) = (1 / ηe) / 2 := by ring
      linarith
    exact mul_le_mul_of_nonneg_right hhalf (sq_nonneg _)
  have hgrad_eq : gradH x = (1 / ηe) • (x - s) := by
    have h1 : x - s = ηe • gradH x := by dsimp [s]; abel
    rw [h1, one_div, smul_smul, inv_mul_cancel₀ hηe0.ne', one_smul]
  have hnorm_id : ‖x' - s‖ ^ 2 - ‖x - s‖ ^ 2 =
      2 * inner ℝ (x - s) (x' - x) + ‖x' - x‖ ^ 2 := by
    have hsum : (x - s) + (x' - x) = x' - s := by abel
    have h1 := norm_add_sq_real (x - s) (x' - x)
    rw [hsum] at h1
    linarith
  have hident : inner ℝ (gradH x) (x' - x) + (1 / (2 * ηe)) * ‖x' - x‖ ^ 2 =
      (1 / (2 * ηe)) * (‖x' - s‖ ^ 2 - ‖x - s‖ ^ 2) := by
    rw [hgrad_eq, real_inner_smul_left, hnorm_id]
    ring
  exact ⟨by linarith, hsq_nonpos⟩

/-- Counterexample refuting the printed descent constant `1 / η_e` in Proposition 4.1(i)
(`TRS_Solving_0711.tex:687-689`): on `Q = {x : ℝ | x ^ 2 - 1 = 0} = {-1, 1}` with
`h x = (1 / 2) * (x - 1) ^ 2`, `L = 1`, `η_e = 1`, and `(GPG)` step `-1 ↦ 1`, all
compactness/LICQ/smoothness hypotheses hold, yet
`h 1 - h (-1) = -2 > -4 = (1 / η_e) * (‖1 - s‖ ^ 2 - ‖-1 - s‖ ^ 2)`. -/
theorem gpgStep_descent_printed_const_false :
    let g : ℝ → ℝ := fun x ↦ x ^ 2 - 1
    let gradG : ℝ → ℝ := fun x ↦ 2 * x
    let Q : Set ℝ := {x | g x = 0}
    let h : ℝ → ℝ := fun x ↦ (1 / 2) * (x - 1) ^ 2
    let gradH : ℝ → ℝ := fun x ↦ x - 1
    let L : ℝ := 1
    let ηe : ℝ := 1
    let x : ℝ := -1
    let x' : ℝ := 1
    let s : ℝ := x - ηe • gradH x
    IsCompact Q ∧ (∀ z, HasFDerivAt g (innerSL ℝ (gradG z)) z) ∧
      (∀ z ∈ Q, gradG z ≠ 0) ∧ 0 < L ∧ 0 < ηe ∧ ηe ≤ 1 / L ∧
      (∀ u ∈ Q, ∀ v ∈ Q, h v - h u ≤ inner ℝ (gradH u) (v - u) + (L / 2) * ‖v - u‖ ^ 2) ∧
      x ∈ Q ∧ IsGpgStep gradH Q ηe x x' ∧
      ¬ (h x' - h x ≤ (1 / ηe) * (‖x' - s‖ ^ 2 - ‖x - s‖ ^ 2)) := by
  intro g gradG Q h gradH L ηe x x' s
  have hQ_eq : Q = ({(-1 : ℝ), 1} : Set ℝ) := by
    ext z
    simp only [Q, g, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hz
      have hfac : (z + 1) * (z - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with hz1 | hz2 <;> [left; right] <;> linarith
    · rintro (rfl | rfl) <;> norm_num
  have hQ_comp : IsCompact Q := by
    rw [hQ_eq]; exact (Set.toFinite ({(-1 : ℝ), 1} : Set ℝ)).isCompact
  have hg_diff : ∀ z, HasFDerivAt g (innerSL ℝ (gradG z)) z := by
    intro z
    have h1 : HasFDerivAt (fun w : ℝ ↦ w * w - 1)
        (z • ContinuousLinearMap.id ℝ ℝ + z • ContinuousLinearMap.id ℝ ℝ) z :=
      ((hasFDerivAt_id z).mul (hasFDerivAt_id z)).sub_const (1 : ℝ)
    have hg_fun : g = fun w : ℝ ↦ w * w - 1 := funext fun w ↦ by simp [g, sq]
    rw [hg_fun]
    refine h1.congr_fderiv ?_
    ext1
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      innerSL_apply_apply, RCLike.inner_apply, conj_trivial, gradG]
    ring
  have hlicq : ∀ z ∈ Q, gradG z ≠ 0 := by
    intro z hz
    rw [hQ_eq] at hz
    rcases hz with rfl | rfl <;> norm_num [gradG]
  have hh_smooth :
      ∀ u ∈ Q, ∀ v ∈ Q, h v - h u ≤ inner ℝ (gradH u) (v - u) + (L / 2) * ‖v - u‖ ^ 2 := by
    intro u _ v _
    simp only [h, gradH, L, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    linarith [show (1 / 2 : ℝ) * (v - 1) ^ 2 - (1 / 2) * (u - 1) ^ 2 =
      (v - u) * (u - 1) + (1 / 2) * (v - u) ^ 2 by ring]
  have hx_mem : x ∈ Q := by rw [hQ_eq]; left; rfl
  have hx'_mem : x' ∈ Q := by rw [hQ_eq]; right; rfl
  have hs_eq : s = 1 := by simp [s, x, ηe, gradH]
  have hstep : IsGpgStep gradH Q ηe x x' := by
    rw [isGpgStep_def]
    dsimp only
    change x' ∈ metricProjSet Q s ∧ ∀ z ∈ metricProjSet Q s, dist x' x ≤ dist z x
    rw [hs_eq]
    have hx'_proj : x' ∈ metricProjSet Q 1 := by
      rw [metricProjSet_def]
      refine ⟨hx'_mem, fun z _ ↦ ?_⟩
      simp [x', dist_nonneg]
    refine ⟨hx'_proj, fun z hz ↦ ?_⟩
    rw [metricProjSet_def] at hz
    have hzd := hz.2 x' hx'_mem
    have hz1 : z = 1 := by
      have : dist z 1 ≤ 0 := by simpa [x'] using hzd
      exact dist_le_zero.mp this
    simp [x', hz1]
  refine ⟨hQ_comp, hg_diff, hlicq, zero_lt_one, zero_lt_one, by norm_num [L, ηe],
    hh_smooth, hx_mem, hstep, ?_⟩
  simp only [h, x, x', s, ηe, gradH, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  norm_num

private noncomputable def distSqToSet (Q : Set E) (y : E) : ℝ :=
  sInf ((fun z ↦ ‖z - y‖ ^ 2) '' Q)

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma distSqToSet_le_of_mem {Q : Set E} (hQ_comp : IsCompact Q) {y z : E} (hz : z ∈ Q) :
    distSqToSet Q y ≤ ‖z - y‖ ^ 2 := by
  have hcont : Continuous (fun w : E ↦ ‖w - y‖ ^ 2) :=
    (continuous_id.sub continuous_const).norm.pow 2
  exact csInf_le (hQ_comp.image hcont).bddBelow ⟨z, hz, rfl⟩

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma distSqToSet_eq_of_mem_metricProjSet {Q : Set E} (hQ_ne : Q.Nonempty)
    (hQ_comp : IsCompact Q) {y p : E} (hp : p ∈ metricProjSet Q y) :
    distSqToSet Q y = ‖p - y‖ ^ 2 := by
  rw [metricProjSet_def] at hp
  refine le_antisymm (distSqToSet_le_of_mem hQ_comp hp.1) (le_csInf (hQ_ne.image _) ?_)
  rintro _ ⟨z, hz, rfl⟩
  have hd : ‖p - y‖ ≤ ‖z - y‖ := by simpa only [dist_eq_norm] using hp.2 z hz
  nlinarith [norm_nonneg (p - y), norm_nonneg (z - y)]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma continuous_distSqToSet {Q : Set E} (hQ_ne : Q.Nonempty) (hQ_comp : IsCompact Q) :
    Continuous (distSqToSet Q) := by
  obtain ⟨M, hM⟩ := hQ_comp.isBounded.subset_closedBall 0
  have hM_nn : 0 ≤ M := by
    rcases hQ_ne with ⟨z₀, hz₀⟩
    have h0 : dist z₀ 0 ≤ M := hM hz₀
    rw [dist_zero_right] at h0
    exact (norm_nonneg z₀).trans h0
  have hbound : ∀ y₁ y₂ : E,
      distSqToSet Q y₁ - distSqToSet Q y₂ ≤ ‖y₁ - y₂‖ * (2 * M + ‖y₁‖ + ‖y₂‖) := by
    intro y₁ y₂
    have hcont₂ : Continuous (fun z : E ↦ ‖z - y₂‖ ^ 2) :=
      (continuous_id.sub continuous_const).norm.pow 2
    obtain ⟨z₂, hz₂_mem, hz₂_min⟩ := hQ_comp.exists_isMinOn hQ_ne hcont₂.continuousOn
    have hval₂ : distSqToSet Q y₂ = ‖z₂ - y₂‖ ^ 2 :=
      le_antisymm (distSqToSet_le_of_mem hQ_comp hz₂_mem)
        (le_csInf (hQ_ne.image _) (by rintro _ ⟨z, hz, rfl⟩; exact hz₂_min hz))
    have hle₁ := distSqToSet_le_of_mem (y := y₁) hQ_comp hz₂_mem
    have hz₂_norm : ‖z₂‖ ≤ M := by simpa [dist_zero_right] using hM hz₂_mem
    have hdiff_norm : ‖z₂ - y₁‖ - ‖z₂ - y₂‖ ≤ ‖y₁ - y₂‖ := by
      have h1 := norm_sub_norm_le (z₂ - y₁) (z₂ - y₂)
      have h2 : (z₂ - y₁) - (z₂ - y₂) = -(y₁ - y₂) := by abel
      rwa [h2, norm_neg] at h1
    have hsum_norm : ‖z₂ - y₁‖ + ‖z₂ - y₂‖ ≤ 2 * M + ‖y₁‖ + ‖y₂‖ := by
      linarith [norm_sub_le z₂ y₁, norm_sub_le z₂ y₂]
    have hsq_diff : ‖z₂ - y₁‖ ^ 2 - ‖z₂ - y₂‖ ^ 2 =
        (‖z₂ - y₁‖ - ‖z₂ - y₂‖) * (‖z₂ - y₁‖ + ‖z₂ - y₂‖) := by ring
    have hmul := mul_le_mul hdiff_norm hsum_norm (by positivity) (norm_nonneg (y₁ - y₂))
    linarith
  rw [Metric.continuous_iff]
  intro y₀ ε hε
  let C := 2 * M + 2 * ‖y₀‖ + 2
  have hC_pos : 0 < C := by positivity
  refine ⟨min 1 (ε / C), lt_min zero_lt_one (div_pos hε hC_pos), fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy
  have hy_lt1 : ‖y - y₀‖ < 1 := hy.trans_le (min_le_left _ _)
  have hy_norm : ‖y‖ ≤ ‖y₀‖ + 1 := by linarith [norm_sub_norm_le y y₀]
  have h1 := hbound y y₀
  have h2 := hbound y₀ y
  rw [norm_sub_rev y₀ y] at h2
  have hprod : ‖y - y₀‖ * (2 * M + ‖y‖ + ‖y₀‖) < ε := by
    have hlt_C : ‖y - y₀‖ * C < ε := (lt_div_iff₀ hC_pos).mp (hy.trans_le (min_le_right _ _))
    have hle_C : ‖y - y₀‖ * (2 * M + ‖y‖ + ‖y₀‖) ≤ ‖y - y₀‖ * C :=
      mul_le_mul_of_nonneg_left (by dsimp [C]; linarith) (norm_nonneg _)
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

omit [CompleteSpace E] in
/-- Multiplier existence at `xBar ∈ Q` minimizing `z ↦ ‖z - sBar‖²` over `Q = {g = 0}` under
LICQ (`gradG xBar ≠ 0`), via the 1D Mean Value and Intermediate Value Theorems. -/
private lemma exists_multiplier_of_isMin_distSq {Q : Set E} {g : E → ℝ} {gradG : E → E}
    (hg_diff : ∀ x, HasFDerivAt g (innerSL ℝ (gradG x)) x) (hg_cont : Continuous gradG)
    (hQ_eq : Q = {x | g x = 0}) {xBar sBar : E} (hxBar : xBar ∈ Q)
    (hlicq : gradG xBar ≠ 0) (hmin : ∀ z ∈ Q, ‖xBar - sBar‖ ^ 2 ≤ ‖z - sBar‖ ^ 2) :
    ∃ lam : ℝ, (xBar - sBar) + lam • gradG xBar = 0 := by
  let w := gradG xBar
  have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hlicq)
  have hg_xBar : g xBar = 0 := by simpa [hQ_eq] using hxBar
  have horth : ∀ v : E, inner ℝ w v = 0 → 0 ≤ inner ℝ (xBar - sBar) v := by
    intro v hv
    by_contra hneg
    push Not at hneg
    let p : ℝ → ℝ → E := fun t r ↦ xBar + t • v + r • w
    have hp_cont : Continuous (fun q : ℝ × ℝ ↦ p q.1 q.2) := by dsimp [p]; fun_prop
    have hnhds_w : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0), ‖w‖ ^ 2 / 2 < inner ℝ (gradG (p q.1 q.2)) w :=
      (((hg_cont.comp hp_cont).inner continuous_const).tendsto (0, 0)).eventually
        (Ioi_mem_nhds (by simp [p, w]; linarith))
    rw [Metric.eventually_nhds_iff] at hnhds_w
    obtain ⟨δ₁, hδ₁_pos, hball_w⟩ := hnhds_w
    let d := -inner ℝ (xBar - sBar) v
    have hd_pos : 0 < d := neg_pos.mpr hneg
    let C₁ := |inner ℝ (xBar - sBar) w| + 1
    have hC₁_pos : 0 < C₁ := by positivity
    let ε' := min (‖w‖ ^ 2 / 4) ((d * (‖w‖ ^ 2 / 2)) / (4 * C₁))
    have hε'_pos : 0 < ε' := lt_min (by positivity) (div_pos (by positivity) (by positivity))
    have hinner_v_cont : Continuous (fun t : ℝ ↦ inner ℝ (gradG (xBar + t • v)) v) := by
      refine (hg_cont.comp ?_).inner continuous_const; fun_prop
    have hnhds_v : ∀ᶠ t : ℝ in 𝓝 0, |inner ℝ (gradG (xBar + t • v)) v| < ε' := by
      have h1 : Tendsto (fun t : ℝ ↦ |inner ℝ (gradG (xBar + t • v)) v|) (𝓝 0) (𝓝 0) := by
        have h0 := (hinner_v_cont.continuousAt (x := (0 : ℝ))).norm.tendsto
        simpa [w, hv] using h0
      exact h1.eventually (Iio_mem_nhds hε'_pos)
    rw [Metric.eventually_nhds_iff] at hnhds_v
    obtain ⟨δ₂, hδ₂_pos, hball_v⟩ := hnhds_v
    let ρ := min (δ₁ / 2) (min δ₂ 1)
    have hρ_pos : 0 < ρ := lt_min (by positivity) (lt_min hδ₂_pos zero_lt_one)
    have hρ_le_δ₁ : ρ ≤ δ₁ := by
      have h1 : ρ ≤ δ₁ / 2 := min_le_left _ _
      linarith
    let B := (‖v‖ + ‖w‖) ^ 2 + 1
    have hB_pos : 0 < B := by positivity
    let t := min (ρ / 2)
      (min ((‖w‖ ^ 2 / 2) / 2) (min ((d * (‖w‖ ^ 2 / 2)) / (4 * C₁)) (d / (4 * B))))
    have ht_pos : 0 < t :=
      lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
    have ht_lt_ρ : t < ρ := (min_le_left _ _).trans_lt (by linarith)
    let r₀ := (ε' * t + t ^ 2) / (‖w‖ ^ 2 / 2)
    have hr₀_pos : 0 < r₀ := div_pos (by positivity) (by positivity)
    have hr₀_le_t : r₀ ≤ t := by
      dsimp [r₀]
      rw [div_le_iff₀ (by positivity)]
      have hε'_le : ε' ≤ ‖w‖ ^ 2 / 4 := min_le_left _ _
      have ht_le : t ≤ (‖w‖ ^ 2 / 2) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      nlinarith
    have hr₀_lt_ρ : r₀ < ρ := hr₀_le_t.trans_lt ht_lt_ρ
    have hderiv_s : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ g (xBar + u • v))
        (inner ℝ (gradG (xBar + s • v)) v) s := by
      intro s
      have hline : HasDerivAt (fun u : ℝ ↦ xBar + u • v) v s := by
        simpa using ((hasDerivAt_id s).smul_const v).const_add xBar
      have hcomp := (hg_diff (xBar + s • v)).comp_hasDerivAt s hline
      simp only [Function.comp_def, innerSL_apply_apply] at hcomp
      exact hcomp
    have hft0_bound : |g (xBar + t • v)| ≤ ε' * t := by
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ g (xBar + u • v))
        (fun u ↦ inner ℝ (gradG (xBar + u • v)) v) ht_pos
        (fun u _ ↦ (hderiv_s u).continuousAt.continuousWithinAt) (fun u _ ↦ hderiv_s u)
      have hξ_lt : ξ < t := hξ_mem.2
      have hξ_dist : dist ξ 0 < δ₂ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hξ_mem.1]
        exact hξ_lt.trans (ht_lt_ρ.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      simp only [zero_smul, add_zero, hg_xBar, sub_zero] at hξ_eq
      rw [eq_div_iff ht_pos.ne'] at hξ_eq
      rw [← hξ_eq, abs_mul, abs_of_pos ht_pos]
      exact mul_le_mul_of_nonneg_right (hball_v hξ_dist).le ht_pos.le
    have hderiv_r : ∀ r : ℝ, HasDerivAt (fun u : ℝ ↦ g (p t u))
        (inner ℝ (gradG (p t r)) w) r := by
      intro r
      have hline : HasDerivAt (fun u : ℝ ↦ p t u) w r := by
        dsimp [p]
        simpa using ((hasDerivAt_id r).smul_const w).const_add (xBar + t • v)
      have hcomp := (hg_diff (p t r)).comp_hasDerivAt r hline
      simp only [Function.comp_def, innerSL_apply_apply] at hcomp
      exact hcomp
    have hr₀_mul : (‖w‖ ^ 2 / 2) * r₀ = ε' * t + t ^ 2 := by
      dsimp [r₀]
      field_simp [hw_pos.ne']
      exact div_self (norm_ne_zero_iff.mpr hlicq)
    have hpos_r₀ : 0 < g (p t r₀) := by
      obtain ⟨η, hη_mem, hη_eq⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ g (p t u))
        (fun u ↦ inner ℝ (gradG (p t u)) w) hr₀_pos
        (fun u _ ↦ (hderiv_r u).continuousAt.continuousWithinAt) (fun u _ ↦ hderiv_r u)
      have hη_lt : η < r₀ := hη_mem.2
      have hη_dist : dist (t, η) (0, 0) < δ₁ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_pos ht_pos,
          abs_of_pos hη_mem.1]
        exact max_lt (ht_lt_ρ.trans_le hρ_le_δ₁) (hη_lt.trans (hr₀_lt_ρ.trans_le hρ_le_δ₁))
      simp only [sub_zero] at hη_eq
      rw [eq_div_iff hr₀_pos.ne'] at hη_eq
      have hlb := mul_le_mul_of_nonneg_right (hball_w hη_dist).le hr₀_pos.le
      have hp0 : p t 0 = xBar + t • v := by simp [p]
      have hg0_ge : -(ε' * t) ≤ g (p t 0) := by rw [hp0]; exact (abs_le.mp hft0_bound).1
      linarith [sq_pos_of_pos ht_pos]
    have hneg_r₀ : g (p t (-r₀)) < 0 := by
      obtain ⟨η, hη_mem, hη_eq⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ g (p t u))
        (fun u ↦ inner ℝ (gradG (p t u)) w) (neg_lt_zero.mpr hr₀_pos)
        (fun u _ ↦ (hderiv_r u).continuousAt.continuousWithinAt) (fun u _ ↦ hderiv_r u)
      have hη_dist : dist (t, η) (0, 0) < δ₁ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, max_lt_iff,
          abs_of_pos ht_pos, abs_lt]
        have hr₀_lt_δ₁ : r₀ < δ₁ := hr₀_lt_ρ.trans_le hρ_le_δ₁
        exact ⟨ht_lt_ρ.trans_le hρ_le_δ₁, ⟨by linarith [hη_mem.1], by linarith [hη_mem.2]⟩⟩
      simp only [zero_sub, neg_neg] at hη_eq
      rw [eq_div_iff hr₀_pos.ne'] at hη_eq
      have hlb := mul_le_mul_of_nonneg_right (hball_w hη_dist).le hr₀_pos.le
      have hp0 : p t 0 = xBar + t • v := by simp [p]
      have hg0_le : g (p t 0) ≤ ε' * t := by rw [hp0]; exact (abs_le.mp hft0_bound).2
      linarith [sq_pos_of_pos ht_pos]
    obtain ⟨r_sol, hr_mem, hr_eq⟩ := intermediate_value_Icc (by linarith)
      (fun u _ ↦ (hderiv_r u).continuousAt.continuousWithinAt) ⟨hneg_r₀.le, hpos_r₀.le⟩
    have hopt := hmin (p t r_sol) (by simpa [hQ_eq] using hr_eq)
    have hdiff_z : p t r_sol - xBar = t • v + r_sol • w := by dsimp [p]; abel
    have hexp : ‖p t r_sol - sBar‖ ^ 2 - ‖xBar - sBar‖ ^ 2 =
        2 * inner ℝ (xBar - sBar) (p t r_sol - xBar) + ‖p t r_sol - xBar‖ ^ 2 := by
      have hsum : (xBar - sBar) + (p t r_sol - xBar) = p t r_sol - sBar := by abel
      have h1 := norm_add_sq_real (xBar - sBar) (p t r_sol - xBar)
      rw [hsum] at h1
      linarith
    rw [hdiff_z, inner_add_right, real_inner_smul_right, real_inner_smul_right] at hexp
    have hr_abs : |r_sol| ≤ r₀ := abs_le.mpr hr_mem
    have hquad_bound : ‖t • v + r_sol • w‖ ^ 2 ≤ B * t ^ 2 := by
      have hn1 : ‖t • v + r_sol • w‖ ≤ (‖v‖ + ‖w‖) * t := by
        calc
          ‖t • v + r_sol • w‖ ≤ ‖t • v‖ + ‖r_sol • w‖ := norm_add_le _ _
          _ = |t| * ‖v‖ + |r_sol| * ‖w‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ t * ‖v‖ + t * ‖w‖ := by
            rw [abs_of_pos ht_pos]
            nlinarith [hr_abs.trans hr₀_le_t, norm_nonneg v, norm_nonneg w]
          _ = (‖v‖ + ‖w‖) * t := by ring
      have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hn1 2
      have hsq2 : ((‖v‖ + ‖w‖) * t) ^ 2 ≤ B * t ^ 2 := by dsimp [B]; nlinarith [sq_nonneg t]
      linarith
    have hw_term : 2 * (r_sol * inner ℝ (xBar - sBar) w) ≤ 2 * C₁ * r₀ := by
      have h1 : |r_sol * inner ℝ (xBar - sBar) w| ≤ C₁ * r₀ := by
        rw [abs_mul]
        have hC₁_ge : |inner ℝ (xBar - sBar) w| ≤ C₁ := by dsimp [C₁]; linarith
        exact (mul_le_mul_of_nonneg_left hC₁_ge (abs_nonneg r_sol)).trans
          (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hr_abs hC₁_pos.le)
      linarith [(abs_le.mp h1).2]
    have h1_bound : 2 * C₁ * r₀ ≤ d * t := by
      have h1 : ε' * (4 * C₁) ≤ d * (‖w‖ ^ 2 / 2) :=
        (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
      have h2 : t * (4 * C₁) ≤ d * (‖w‖ ^ 2 / 2) :=
        (le_div_iff₀ (by positivity)).mp
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hr₀_eq : 2 * C₁ * r₀ = (4 * C₁ * ε' * t + 4 * C₁ * t * t) / (‖w‖ ^ 2) := by
        dsimp [r₀]; field_simp [hw_pos.ne']; ring
      rw [hr₀_eq, div_le_iff₀ hw_pos]
      have hm1 : 4 * C₁ * ε' * t ≤ d * (‖w‖ ^ 2 / 2) * t := by
        nlinarith only [h1, ht_pos]
      have hm2 : 4 * C₁ * t * t ≤ d * (‖w‖ ^ 2 / 2) * t := by
        nlinarith only [h2, ht_pos]
      linarith only [hm1, hm2]
    have h2_bound : B * t ^ 2 ≤ (d / 4) * t := by
      have h1 : t * (4 * B) ≤ d :=
        (le_div_iff₀ (by positivity)).mp
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      nlinarith only [h1, ht_pos]
    have hv_term : 2 * (t * inner ℝ (xBar - sBar) v) = -2 * d * t := by dsimp [d]; ring
    have hneg_sum : 2 * (t * inner ℝ (xBar - sBar) v) + 2 * (r_sol * inner ℝ (xBar - sBar) w) +
        ‖t • v + r_sol • w‖ ^ 2 < 0 := by
      nlinarith only [hv_term, hw_term, h1_bound, hquad_bound, h2_bound, hd_pos, ht_pos]
    linarith only [hopt, hexp, hneg_sum]
  have horth_eq : ∀ v : E, inner ℝ w v = 0 → inner ℝ (xBar - sBar) v = 0 := by
    intro v hv
    have h2 := horth (-v) (by rw [inner_neg_right, hv, neg_zero])
    rw [inner_neg_right] at h2
    linarith [horth v hv]
  let lam := -(inner ℝ (xBar - sBar) w) / ‖w‖ ^ 2
  refine ⟨lam, ?_⟩
  rw [← @inner_self_eq_zero ℝ]
  let r := (xBar - sBar) + lam • w
  let v := r - ((inner ℝ w r) / ‖w‖ ^ 2) • w
  have hw_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hlicq
  have hv_orth : inner ℝ w v = 0 := by
    dsimp [v]; rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hw_ne]; ring
  have hr_w : inner ℝ w r = 0 := by
    dsimp [r, lam]
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm]
    field_simp [hw_ne]; ring
  have h3 : inner ℝ r v = 0 := by
    dsimp [r]
    rw [inner_add_left, horth_eq v hv_orth, real_inner_smul_left, hv_orth,
      mul_zero, add_zero]
  have hrv : r = v := by simp [v, hr_w]
  rwa [← hrv] at h3

omit [CompleteSpace E] in
/-- **Proposition 4.1, part (ii)**: if `xSeq` is generated by `(GPG)` on a
nonempty compact constraint set `Q = {x | g(x) = 0}` satisfying LICQ with step size `ηe ∈ (0, 1/L]`,
then every cluster point `xBar` of `xSeq` lies in `Q` and satisfies KKT stationarity
`gradH xBar + lam • gradG xBar = 0` for some `lam : ℝ`. -/
theorem gpgSeq_clusterPt_stationary {Q : Set E} (hQ_ne : Q.Nonempty) (hQ_comp : IsCompact Q)
    {h g : E → ℝ} {gradH gradG : E → E} {L ηe : ℝ}
    (hL : 0 < L) (hηe0 : 0 < ηe) (hηeL : ηe ≤ 1 / L)
    (hh_smooth : ∀ x ∈ Q, ∀ y ∈ Q, h y - h x ≤ inner ℝ (gradH x) (y - x) + (L / 2) * ‖y - x‖ ^ 2)
    (hh_cont : ContinuousOn h Q) (hgradH_cont : ContinuousOn gradH Q)
    (hg_diff : ∀ x, HasFDerivAt g (innerSL ℝ (gradG x)) x) (hg_cont : Continuous gradG)
    (hQ_eq : Q = {x | g x = 0}) (hlicq : ∀ x ∈ Q, gradG x ≠ 0)
    {xSeq : ℕ → E} (hx0 : xSeq 0 ∈ Q)
    (hstep : ∀ k : ℕ, IsGpgStep gradH Q ηe (xSeq k) (xSeq (k + 1)))
    {xBar : E} (hcp : MapClusterPt xBar atTop xSeq) :
    xBar ∈ Q ∧ ∃ lam : ℝ, gradH xBar + lam • gradG xBar = 0 := by
  have hx_mem : ∀ k : ℕ, xSeq k ∈ Q := by
    intro k
    induction k with
    | zero => exact hx0
    | succ k _ =>
      have hk := hstep k
      rw [isGpgStep_def] at hk
      dsimp only at hk
      rw [metricProjSet_def] at hk
      exact hk.1.1
  have hxBar_mem : xBar ∈ Q :=
    hQ_comp.isClosed.mem_of_mapClusterPt hcp (Eventually.of_forall hx_mem)
  let sSeq : ℕ → E := fun k ↦ xSeq k - ηe • gradH (xSeq k)
  have hdesc : ∀ k : ℕ,
      h (xSeq (k + 1)) - h (xSeq k) ≤
        (1 / (2 * ηe)) * (‖xSeq (k + 1) - sSeq k‖ ^ 2 - ‖xSeq k - sSeq k‖ ^ 2) ∧
      ‖xSeq (k + 1) - sSeq k‖ ^ 2 - ‖xSeq k - sSeq k‖ ^ 2 ≤ 0 :=
    fun k ↦ gpgStep_descent hL hηe0 hηeL hh_smooth (hx_mem k) (hstep k)
  have hanti : Antitone (fun k ↦ h (xSeq k)) := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    obtain ⟨h1, h2⟩ := hdesc k
    linarith [mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ 1 / (2 * ηe) by positivity) h2]
  obtain ⟨m_lb, hm_lb⟩ := (hQ_comp.image_of_continuousOn hh_cont).bddBelow
  have hh_tendsto : Tendsto (fun k ↦ h (xSeq k)) atTop (𝓝 (⨅ k, h (xSeq k))) :=
    tendsto_atTop_ciInf hanti ⟨m_lb, by rintro _ ⟨k, rfl⟩; exact hm_lb ⟨xSeq k, hx_mem k, rfl⟩⟩
  have hsq_tendsto : Tendsto (fun k ↦ ‖xSeq k - sSeq k‖ ^ 2 - ‖xSeq (k + 1) - sSeq k‖ ^ 2)
      atTop (𝓝 0) := by
    have hdiff_tendsto : Tendsto (fun k ↦ h (xSeq k) - h (xSeq (k + 1))) atTop (𝓝 0) := by
      simpa using hh_tendsto.sub (hh_tendsto.comp (tendsto_add_atTop_nat 1))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ ↦ (0 : ℝ))
      (h := fun k ↦ (2 * ηe) * (h (xSeq k) - h (xSeq (k + 1))))
      tendsto_const_nhds (by simpa using hdiff_tendsto.const_mul (2 * ηe))
      (Eventually.of_forall fun k ↦ by linarith [(hdesc k).2]) ?_
    filter_upwards with k
    have hm := mul_le_mul_of_nonneg_left (hdesc k).1 (show (0 : ℝ) ≤ 2 * ηe by positivity)
    have hcancel : (2 * ηe) * ((1 / (2 * ηe)) *
        (‖xSeq (k + 1) - sSeq k‖ ^ 2 - ‖xSeq k - sSeq k‖ ^ 2)) =
        ‖xSeq (k + 1) - sSeq k‖ ^ 2 - ‖xSeq k - sSeq k‖ ^ 2 := by field_simp [hηe0.ne']
    linarith
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := hcp.tendsto_subseq
  have hgrad_lim : Tendsto (fun n ↦ gradH (xSeq (φ n))) atTop (𝓝 (gradH xBar)) :=
    (hgradH_cont.continuousWithinAt hxBar_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim
        (Eventually.of_forall fun n ↦ hx_mem (φ n)))
  let sBar := xBar - ηe • gradH xBar
  have hs_lim : Tendsto (fun n ↦ sSeq (φ n)) atTop (𝓝 sBar) := hφ_lim.sub (hgrad_lim.const_smul ηe)
  have hdist_sq_eq : ∀ n : ℕ, distSqToSet Q (sSeq (φ n)) = ‖xSeq (φ n + 1) - sSeq (φ n)‖ ^ 2 := by
    intro n; have hk := hstep (φ n); rw [isGpgStep_def] at hk
    exact distSqToSet_eq_of_mem_metricProjSet hQ_ne hQ_comp hk.1
  have hlim1 := ((hφ_lim.sub hs_lim).norm.pow 2).sub
    ((continuous_distSqToSet hQ_ne hQ_comp).tendsto sBar |>.comp hs_lim)
  have hlim2 : Tendsto (fun n ↦ ‖xSeq (φ n) - sSeq (φ n)‖ ^ 2 - distSqToSet Q (sSeq (φ n)))
      atTop (𝓝 0) := by
    simp_rw [hdist_sq_eq]; exact hsq_tendsto.comp hφ_mono.tendsto_atTop
  have heq_min : ‖xBar - sBar‖ ^ 2 = distSqToSet Q sBar :=
    sub_eq_zero.mp (tendsto_nhds_unique hlim1 hlim2)
  obtain ⟨μ, hμ⟩ := exists_multiplier_of_isMin_distSq hg_diff hg_cont hQ_eq hxBar_mem
    (hlicq xBar hxBar_mem) fun z hz ↦ by rw [heq_min]; exact distSqToSet_le_of_mem hQ_comp hz
  refine ⟨hxBar_mem, μ / ηe, ?_⟩
  have hdiff_sBar : xBar - sBar = ηe • gradH xBar := by dsimp [sBar]; abel
  rw [hdiff_sBar] at hμ
  have hscale := congrArg (fun v : E ↦ ηe⁻¹ • v) hμ
  rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hηe0.ne', one_smul, smul_zero] at hscale
  rwa [div_eq_inv_mul]

end GeneralizedProjectedGradient

/-! ### Lemma 4.2: Convergence of `(PGe2)` to a Stationary Point -/

section LiftedPgeConvergence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma continuous_trsGrad (H : Matrix ι ι ℝ) (c : ι → ℝ) :
    Continuous (trsGrad H c) := by
  rw [funext fun w ↦ trsGrad_def H c w]
  have heval : ∀ j : ι, Continuous (fun w : EuclideanSpace ℝ ι ↦ w.ofLp j) :=
    fun j ↦ (continuous_apply j).comp (EuclideanSpace.equiv ι ℝ).continuous
  refine (EuclideanSpace.equiv ι ℝ).symm.continuous.comp (continuous_pi fun j ↦ ?_)
  simp only [Pi.add_apply, mulVec, dotProduct]
  fun_prop

private lemma isHermitian_spectral_coord {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (w : ι → ℝ) (j : ι) :
    let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
    Uᵀ.mulVec (H.mulVec w) j = hH.eigenvalues j * (Uᵀ.mulVec w j) := by
  intro U
  obtain ⟨hUtU, _, hdecomp⟩ := isHermitian_spectral_real hH
  calc
    Uᵀ.mulVec (H.mulVec w) j
        = (Uᵀ.mulVec ((U * Matrix.diagonal hH.eigenvalues * Uᵀ).mulVec w)) j := by
          rw [← hdecomp]
    _ = (((Uᵀ * U) * Matrix.diagonal hH.eigenvalues * Uᵀ).mulVec w) j := by
          simp only [mulVec_mulVec, Matrix.mul_assoc]
    _ = ((Matrix.diagonal hH.eigenvalues * Uᵀ).mulVec w) j := by rw [hUtU, Matrix.one_mul]
    _ = hH.eigenvalues j * (Uᵀ.mulVec w j) := by
          rw [← mulVec_mulVec, Matrix.mulVec_diagonal]

/-- Descent bound for one step of `(PGe)` on the unit sphere `∂B_n` with `0 < ηe ≤ 1 / L`. -/
theorem pgeStep_descent {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (c : ι → ℝ)
    {L ηe : ℝ} (hL : 0 < L) (hHL : opNormMat H ≤ L) (hηe0 : 0 < ηe) (hηeL : ηe ≤ 1 / L)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ unitSphere ι) :
    let s := x - ηe • trsGrad H c x
    let x' := pgeStep H c ηe x
    trsObj H c x' - trsObj H c x ≤ (1 / (2 * ηe)) * (‖x' - s‖ ^ 2 - ‖x - s‖ ^ 2) ∧
      ‖x' - s‖ ^ 2 - ‖x - s‖ ^ 2 ≤ 0 := by
  intro s x'
  have hx_norm : ‖x‖ = 1 := (mem_unitSphere_iff ι x).mp hx
  have hx'_norm : ‖x'‖ = 1 := (mem_unitSphere_iff ι x').mp (pgeStep_mem_unitSphere hx)
  have hsq_nonpos : ‖x' - s‖ ^ 2 - ‖x - s‖ ^ 2 ≤ 0 := by
    by_cases hs : s = 0
    · have hx'_eq : x' = x := by dsimp [x']; rw [pgeStep_def]; dsimp only; rw [ite_eq_left hs]
      simp [hx'_eq]
    · have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs
      have hx'_eq : x' = ‖s‖⁻¹ • s := by
        dsimp [x']; rw [pgeStep_def]; dsimp only; rw [ite_eq_right hs]
      have hinner_x' : inner ℝ x' s = ‖s‖ := by
        rw [hx'_eq, real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp [hs_pos.ne']
      have hinner_x : inner ℝ x s ≤ ‖s‖ := by
        have hcs := real_inner_le_norm x s; rwa [hx_norm, one_mul] at hcs
      have hsq1 : ‖x' - s‖ ^ 2 = 1 ^ 2 - 2 * ‖s‖ + ‖s‖ ^ 2 := by
        rw [norm_sub_sq_real, hx'_norm, hinner_x']
      have hsq2 : ‖x - s‖ ^ 2 = 1 ^ 2 - 2 * inner ℝ x s + ‖s‖ ^ 2 := by
        rw [norm_sub_sq_real, hx_norm]
      nlinarith only [hsq1, hsq2, hinner_x, hs_pos]
  have hL_le : L ≤ 1 / ηe := (le_div_iff₀ hηe0).mpr (by linarith [(le_div_iff₀ hL).mp hηeL])
  have hsm := trsObj_descent_of_smooth hH c x x'
  have hquad_le : (opNormMat H / 2) * ‖x' - x‖ ^ 2 ≤ (1 / (2 * ηe)) * ‖x' - x‖ ^ 2 := by
    have hhalf : opNormMat H / 2 ≤ 1 / (2 * ηe) := by
      have : 1 / (2 * ηe) = (1 / ηe) / 2 := by ring
      linarith
    exact mul_le_mul_of_nonneg_right hhalf (sq_nonneg _)
  have hgrad_eq : trsGrad H c x = (1 / ηe) • (x - s) := by
    have h1 : x - s = ηe • trsGrad H c x := by dsimp [s]; abel
    rw [h1, one_div, smul_smul, inv_mul_cancel₀ hηe0.ne', one_smul]
  have hnorm_id : ‖x' - s‖ ^ 2 - ‖x - s‖ ^ 2 =
      2 * inner ℝ (x - s) (x' - x) + ‖x' - x‖ ^ 2 := by
    have hsum : (x - s) + (x' - x) = x' - s := by abel
    have h1 := norm_add_sq_real (x - s) (x' - x)
    rw [hsum] at h1
    linarith
  have hident : inner ℝ (trsGrad H c x) (x' - x) + (1 / (2 * ηe)) * ‖x' - x‖ ^ 2 =
      (1 / (2 * ηe)) * (‖x' - s‖ ^ 2 - ‖x - s‖ ^ 2) := by
    rw [hgrad_eq, real_inner_smul_left, hnorm_id]
    ring
  exact ⟨by linarith, hsq_nonpos⟩

private lemma two_mul_trsObj_sub_of_trseKKT {H : Matrix ι ι ℝ} (hH : H.IsHermitian) {c : ι → ℝ}
    {xBar xTilde : EuclideanSpace ℝ ι} {lamBar lamTilde : ℝ}
    (hBar : IsTrseKKT H c xBar lamBar) (hTilde : IsTrseKKT H c xTilde lamTilde) :
    2 * (trsObj H c xTilde - trsObj H c xBar) =
      (lamTilde - lamBar) * (inner ℝ xBar xTilde - 1) := by
  rw [isTrseKKT_iff] at hBar hTilde
  have hvalBar : 2 * trsObj H c xBar = dotProduct c xBar.ofLp - lamBar := by
    have h1 := congrArg (dotProduct xBar.ofLp) hBar.1
    rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      ← norm_euclidean_sq, hBar.2, one_pow, mul_one, dotProduct_neg,
      dotProduct_comm xBar.ofLp c] at h1
    rw [trsObj_def]; linarith
  have hvalTilde : 2 * trsObj H c xTilde = dotProduct c xTilde.ofLp - lamTilde := by
    have h1 := congrArg (dotProduct xTilde.ofLp) hTilde.1
    rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      ← norm_euclidean_sq, hTilde.2, one_pow, mul_one, dotProduct_neg,
      dotProduct_comm xTilde.ofLp c] at h1
    rw [trsObj_def]; linarith
  have hcross1 : dotProduct xTilde.ofLp ((H + lamBar • 1).mulVec xBar.ofLp) =
      -dotProduct c xTilde.ofLp := by rw [hBar.1, dotProduct_neg, dotProduct_comm]
  have hcross2 : dotProduct xBar.ofLp ((H + lamTilde • 1).mulVec xTilde.ofLp) =
      -dotProduct c xBar.ofLp := by rw [hTilde.1, dotProduct_neg, dotProduct_comm]
  rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    at hcross1 hcross2
  rw [dotProduct_comm xBar.ofLp xTilde.ofLp] at hcross2
  have hsym := dotProduct_mulVec_comm hH xTilde.ofLp xBar.ofLp
  have hinner : inner ℝ xBar xTilde = dotProduct xTilde.ofLp xBar.ofLp := by
    rw [inner_euclidean_eq_dotProduct, dotProduct_comm]
  rw [hinner]
  linarith only [hvalBar, hvalTilde, hcross1, hcross2, hsym]

private lemma isTrseStationary_of_step_eq_zero {H : Matrix ι ι ℝ} (c : ι → ℝ) {ηe : ℝ}
    (hηe0 : 0 < ηe) {x : EuclideanSpace ℝ ι} (hx : x ∈ unitSphere ι)
    (hs0 : x - ηe • trsGrad H c x = 0) :
    IsTrseStationary H c x := by
  rw [isTrseStationary_def]
  refine ⟨-1 / ηe, (isTrseKKT_iff H c x (-1 / ηe)).mpr ⟨?_, (mem_unitSphere_iff ι x).mp hx⟩⟩
  ext i
  have hi := congrFun (congrArg WithLp.ofLp hs0) i
  rw [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    trsGrad_apply, WithLp.ofLp_zero, Pi.zero_apply] at hi
  simp only [add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.neg_apply]
  have hdiv : (-1 / ηe) * ηe = -1 := by rw [neg_div, neg_mul, one_div_mul_cancel hηe0.ne']
  linear_combination -(1 / ηe) * hi + (H.mulVec x.ofLp i + c i) * hdiv

/-- **Lemma 4.2**: for `0 < L`, `opNormMat H ≤ L`, `0 < ηe ≤ 1 / L`, and
`z₀ ∈ ∂B_{2n}`, the `(PGe2)` sequence `{z^k}` either terminates at a KKT stationary point `z^K`
of `(De)` (`z^K - ηe ∇f(z^K) = 0`) or converges to a KKT stationary point `zBar` of `(De)`. -/
theorem tendsto_liftedPgeSeq_stationary {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (c : ι → ℝ) {L ηe : ℝ} (hL : 0 < L) (hHL : opNormMat H ≤ L) (hηe0 : 0 < ηe)
    (hηeL : ηe ≤ 1 / L) {z₀ : EuclideanSpace ℝ (ι ⊕ ι)} (hz₀ : z₀ ∈ unitSphere (ι ⊕ ι)) :
    (∃ K : ℕ, IsTrseStationary (liftMat H) (liftVec c) (liftedPgeSeq H c ηe z₀ K)) ∨
      ∃ zBar : EuclideanSpace ℝ (ι ⊕ ι), IsTrseStationary (liftMat H) (liftVec c) zBar ∧
        Tendsto (liftedPgeSeq H c ηe z₀) atTop (𝓝 zBar) := by
  let A := liftMat H
  let a := liftVec c
  have hA : A.IsHermitian := liftMat_isHermitian hH
  have hAL : opNormMat A ≤ L := by simpa [A, opNormMat_liftMat H] using hHL
  let z : ℕ → EuclideanSpace ℝ (ι ⊕ ι) := liftedPgeSeq H c ηe z₀
  let s : ℕ → EuclideanSpace ℝ (ι ⊕ ι) := fun k ↦ z k - ηe • trsGrad A a (z k)
  have hz_sphere : ∀ k : ℕ, z k ∈ unitSphere (ι ⊕ ι) := by
    intro k; dsimp [z]; rw [liftedPgeSeq_def]; exact pgeSeq_mem_unitSphere hz₀ k
  by_cases hex_zero : ∃ K : ℕ, s K = 0
  · obtain ⟨K, hK⟩ := hex_zero
    exact Or.inl ⟨K, isTrseStationary_of_step_eq_zero a hηe0 (hz_sphere K) hK⟩
  · push Not at hex_zero
    right
    have hz_succ : ∀ k : ℕ, z (k + 1) = ‖s k‖⁻¹ • s k := by
      intro k
      have hk : z (k + 1) = pgeStep A a ηe (z k) := by dsimp [z]; rw [liftedPgeSeq_def, pgeSeq_succ]
      rw [hk, pgeStep_def]; dsimp only [s]; rw [ite_eq_right (hex_zero k)]
    have hdesc : ∀ k : ℕ,
        trsObj A a (z (k + 1)) - trsObj A a (z k) ≤
          (1 / (2 * ηe)) * (‖z (k + 1) - s k‖ ^ 2 - ‖z k - s k‖ ^ 2) ∧
        ‖z (k + 1) - s k‖ ^ 2 - ‖z k - s k‖ ^ 2 ≤ 0 := by
      intro k
      have hk : z (k + 1) = pgeStep A a ηe (z k) := by dsimp [z]; rw [liftedPgeSeq_def, pgeSeq_succ]
      rw [hk]; exact pgeStep_descent hA a hL hAL hηe0 hηeL (hz_sphere k)
    have hanti : Antitone (fun k ↦ trsObj A a (z k)) := by
      refine antitone_nat_of_succ_le fun k ↦ ?_
      obtain ⟨h1, h2⟩ := hdesc k
      linarith [mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ 1 / (2 * ηe) by positivity) h2]
    obtain ⟨m_lb, hm_lb⟩ := ((isCompact_unitSphere (ι ⊕ ι)).image (continuous_trsObj A a)).bddBelow
    have hobj_tendsto : Tendsto (fun k ↦ trsObj A a (z k)) atTop (𝓝 (⨅ k, trsObj A a (z k))) :=
      tendsto_atTop_ciInf hanti ⟨m_lb, by rintro _ ⟨k, rfl⟩; exact hm_lb ⟨z k, hz_sphere k, rfl⟩⟩
    have hsq_tendsto : Tendsto (fun k ↦ ‖z k - s k‖ ^ 2 - ‖z (k + 1) - s k‖ ^ 2)
        atTop (𝓝 0) := by
      have hdiff_tendsto : Tendsto (fun k ↦ trsObj A a (z k) - trsObj A a (z (k + 1)))
          atTop (𝓝 0) := by
        simpa using hobj_tendsto.sub (hobj_tendsto.comp (tendsto_add_atTop_nat 1))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ ↦ (0 : ℝ))
        (h := fun k ↦ (2 * ηe) * (trsObj A a (z k) - trsObj A a (z (k + 1))))
        tendsto_const_nhds (by simpa using hdiff_tendsto.const_mul (2 * ηe))
        (Eventually.of_forall fun k ↦ by linarith [(hdesc k).2]) ?_
      filter_upwards with k
      have hm := mul_le_mul_of_nonneg_left (hdesc k).1 (show (0 : ℝ) ≤ 2 * ηe by positivity)
      have hcancel : (2 * ηe) * ((1 / (2 * ηe)) *
          (‖z (k + 1) - s k‖ ^ 2 - ‖z k - s k‖ ^ 2)) =
          ‖z (k + 1) - s k‖ ^ 2 - ‖z k - s k‖ ^ 2 := by field_simp [hηe0.ne']
      linarith
    have hstep_sq_id : ∀ k : ℕ,
        ‖z k - s k‖ ^ 2 - ‖z (k + 1) - s k‖ ^ 2 = ‖s k‖ * ‖z (k + 1) - z k‖ ^ 2 := by
      intro k
      have hs_pos : 0 < ‖s k‖ := norm_pos_iff.mpr (hex_zero k)
      have hzk : ‖z k‖ = 1 := (mem_unitSphere_iff (ι ⊕ ι) (z k)).mp (hz_sphere k)
      have hzk1 : ‖z (k + 1)‖ = 1 := (mem_unitSphere_iff (ι ⊕ ι) (z (k + 1))).mp (hz_sphere (k + 1))
      have hsk_eq : s k = ‖s k‖ • z (k + 1) := by
        rw [hz_succ k, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
      have hsq1 : ‖z k - s k‖ ^ 2 = 1 - 2 * (‖s k‖ * inner ℝ (z k) (z (k + 1))) + ‖s k‖ ^ 2 := by
        have h1 : inner ℝ (z k) (s k) = ‖s k‖ * inner ℝ (z k) (z (k + 1)) := by
          conv_lhs => rw [hsk_eq]
          rw [real_inner_smul_right]
        rw [norm_sub_sq_real, hzk]
        linarith only [h1]
      have hsq2 : ‖z (k + 1) - s k‖ ^ 2 = 1 - 2 * ‖s k‖ + ‖s k‖ ^ 2 := by
        have h1 : inner ℝ (z (k + 1)) (s k) = ‖s k‖ := by
          conv_lhs => rw [hsk_eq]
          rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hzk1]
          ring
        rw [norm_sub_sq_real, hzk1]
        linarith only [h1]
      have hsq3 : ‖z (k + 1) - z k‖ ^ 2 = 2 - 2 * inner ℝ (z k) (z (k + 1)) := by
        rw [norm_sub_sq_real, hzk1, hzk, real_inner_comm (z (k + 1)) (z k)]; ring
      rw [hsq1, hsq2, hsq3]; ring
    have hcont_s : Continuous (fun w : EuclideanSpace ℝ (ι ⊕ ι) ↦ w - ηe • trsGrad A a w) :=
      continuous_id.sub ((continuous_trsGrad A a).const_smul ηe)
    have hcluster_stat : ∀ w : EuclideanSpace ℝ (ι ⊕ ι), MapClusterPt w atTop z →
        w ∈ unitSphere (ι ⊕ ι) ∧ IsTrseStationary A a w ∧ trsObj A a w = ⨅ k, trsObj A a (z k) := by
      intro w hw
      have hw_sphere : w ∈ unitSphere (ι ⊕ ι) :=
        (isCompact_unitSphere (ι ⊕ ι)).isClosed.mem_of_mapClusterPt hw
          (Eventually.of_forall hz_sphere)
      obtain ⟨φ, hφ_mono, hφ_lim⟩ := hw.tendsto_subseq
      have hval := tendsto_nhds_unique (((continuous_trsObj A a).tendsto w).comp hφ_lim)
        (hobj_tendsto.comp hφ_mono.tendsto_atTop)
      let sBar := w - ηe • trsGrad A a w
      have hs_lim : Tendsto (fun n ↦ s (φ n)) atTop (𝓝 sBar) := (hcont_s.tendsto w).comp hφ_lim
      by_cases hsBar0 : sBar = 0
      · exact ⟨hw_sphere, isTrseStationary_of_step_eq_zero a hηe0 hw_sphere hsBar0, hval⟩
      · have hsBar_pos : 0 < ‖sBar‖ := norm_pos_iff.mpr hsBar0
        have hev_lb : ∀ᶠ n in atTop, ‖sBar‖ / 2 ≤ ‖s (φ n)‖ :=
          hs_lim.norm.eventually (le_mem_nhds (half_lt_self hsBar_pos))
        have hprod_lim : Tendsto (fun n ↦ ‖s (φ n)‖ * ‖z (φ n + 1) - z (φ n)‖ ^ 2) atTop (𝓝 0) := by
          simp_rw [← hstep_sq_id]; exact hsq_tendsto.comp hφ_mono.tendsto_atTop
        have hstep_lim0 : Tendsto (fun n ↦ ‖z (φ n + 1) - z (φ n)‖) atTop (𝓝 0) := by
          have hsq0 : Tendsto (fun n ↦ ‖z (φ n + 1) - z (φ n)‖ ^ 2) atTop (𝓝 0) := by
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ ↦ (0 : ℝ))
              (h := fun n ↦ (‖s (φ n)‖ * ‖z (φ n + 1) - z (φ n)‖ ^ 2) / (‖sBar‖ / 2))
              tendsto_const_nhds (by simpa using hprod_lim.div_const _)
              (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
            filter_upwards [hev_lb] with n hn
            rw [le_div_iff₀ (by positivity)]
            nlinarith [sq_nonneg ‖z (φ n + 1) - z (φ n)‖]
          rw [Metric.tendsto_nhds] at hsq0 ⊢
          intro ε hε
          filter_upwards [hsq0 (ε ^ 2) (sq_pos_of_pos hε)] with n hn
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hn
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
          nlinarith [norm_nonneg (z (φ n + 1) - z (φ n))]
        have hφ_succ1 : Tendsto (fun n ↦ z (φ n + 1)) atTop (𝓝 w) := by
          simpa using hφ_lim.add (tendsto_zero_iff_norm_tendsto_zero.mpr hstep_lim0)
        have hφ_succ2 : Tendsto (fun n ↦ z (φ n + 1)) atTop (𝓝 (‖sBar‖⁻¹ • sBar)) := by
          simp_rw [hz_succ]; exact (hs_lim.norm.inv₀ hsBar_pos.ne').smul hs_lim
        have hw_fix := tendsto_nhds_unique hφ_succ1 hφ_succ2
        have hsBar_eq : sBar = ‖sBar‖ • w := by
          rw [hw_fix, smul_smul, mul_inv_cancel₀ hsBar_pos.ne', one_smul]
        refine ⟨hw_sphere, ?_, hval⟩
        rw [isTrseStationary_def]
        refine ⟨(‖sBar‖ - 1) / ηe, (isTrseKKT_iff A a w _).mpr
          ⟨?_, (mem_unitSphere_iff (ι ⊕ ι) w).mp hw_sphere⟩⟩
        ext j
        have hj := congrFun (congrArg WithLp.ofLp hsBar_eq) j
        dsimp [sBar] at hj
        rw [trsGrad_apply] at hj
        change w.ofLp j - ηe * (A.mulVec w.ofLp j + a j) = ‖sBar‖ * w.ofLp j at hj
        simp only [add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.neg_apply] at *
        have hdiv : ((‖sBar‖ - 1) / ηe) * ηe = ‖sBar‖ - 1 := div_mul_cancel₀ _ hηe0.ne'
        linear_combination (norm := skip) -(1 / ηe) * hj + (w.ofLp j / ηe) * hdiv
        field_simp [hηe0.ne']; ring
    obtain ⟨zBar, hzBar_mem, hzBar_cp⟩ :=
      (isCompact_unitSphere (ι ⊕ ι)) (f := Filter.map z atTop)
        (tendsto_principal.mpr (Eventually.of_forall hz_sphere))
    obtain ⟨_, hzBar_stat, hzBar_val⟩ := hcluster_stat zBar hzBar_cp
    refine ⟨zBar, hzBar_stat, ?_⟩
    refine (isCompact_unitSphere (ι ⊕ ι)).tendsto_nhds_of_unique_mapClusterPt
      (Eventually.of_forall hz_sphere) ?_
    intro zTilde _ hzTilde_cp
    obtain ⟨hzTilde_mem, hzTilde_stat, hzTilde_val⟩ := hcluster_stat zTilde hzTilde_cp
    rw [isTrseStationary_def] at hzBar_stat hzTilde_stat
    obtain ⟨μBar, hKKT_bar⟩ := hzBar_stat
    obtain ⟨μTilde, hKKT_tilde⟩ := hzTilde_stat
    have hprod0 : (μTilde - μBar) * (inner ℝ zBar zTilde - 1) = 0 := by
      have h2 := two_mul_trsObj_sub_of_trseKKT hA hKKT_bar hKKT_tilde; linarith
    rcases mul_eq_zero.mp hprod0 with hμ_eq | hinner1
    · have hμ : μTilde = μBar := sub_eq_zero.mp hμ_eq
      rw [hμ] at hKKT_tilde
      let U : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := hA.eigenvectorUnitary
      let eig : ι ⊕ ι → ℝ := hA.eigenvalues
      obtain ⟨hUtU, hUUt, _⟩ := isHermitian_spectral_real hA
      have hcoord_kkt : ∀ {w : EuclideanSpace ℝ (ι ⊕ ι)}, IsTrseKKT A a w μBar →
          ∀ j : ι ⊕ ι, (eig j + μBar) * (Uᵀ.mulVec w.ofLp j) = -(Uᵀ.mulVec a j) := by
        intro w hw j
        rw [isTrseKKT_iff] at hw
        have h1 := congrFun (congrArg (Uᵀ.mulVec) hw.1) j
        rw [add_mulVec, smul_mulVec, one_mulVec, mulVec_add, mulVec_smul, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, mulVec_neg, Pi.neg_apply] at h1
        have hspec := isHermitian_spectral_coord hA w.ofLp j
        dsimp only at hspec
        rw [hspec] at h1
        linarith only [h1]
      let I₀ : Finset (ι ⊕ ι) := Finset.univ.filter (fun j ↦ eig j + μBar = 0)
      have houtside : ∀ j ∉ I₀, Uᵀ.mulVec zTilde.ofLp j = Uᵀ.mulVec zBar.ofLp j := by
        intro j hj
        have hne : eig j + μBar ≠ 0 := by simpa [I₀] using hj
        exact mul_left_cancel₀ hne ((hcoord_kkt hKKT_tilde j).trans (hcoord_kkt hKKT_bar j).symm)
      have hI₀_coord_eq : ∀ j ∈ I₀, Uᵀ.mulVec zTilde.ofLp j = Uᵀ.mulVec zBar.ofLp j := by
        by_cases hI₀_empty : I₀ = ∅
        · intro j hj; simp [hI₀_empty] at hj
        · obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr hI₀_empty
          have heq0 : eig j₀ + μBar = 0 := (Finset.mem_filter.mp hj₀).2
          have hμ_ge : -L ≤ μBar := by
            linarith [(abs_le.mp (eigenvalues_abs_le_opNormMat hA j₀)).2]
          have hbase : 0 ≤ 1 + ηe * μBar := by
            have h1 : ηe * (-L) ≤ ηe * μBar := mul_le_mul_of_nonneg_left hμ_ge hηe0.le
            linarith [(le_div_iff₀ hL).mp hηeL]
          let cSeq : ℕ → ℝ := fun k ↦ (1 + ηe * μBar) ^ k / (∏ m ∈ Finset.range k, ‖s m‖)
          have hcSeq_nonneg : ∀ k : ℕ, 0 ≤ cSeq k := fun k ↦
            div_nonneg (pow_nonneg hbase k)
              (Finset.prod_pos fun m _ ↦ norm_pos_iff.mpr (hex_zero m)).le
          have hcoord_I₀ : ∀ (k : ℕ) (j : ι ⊕ ι), j ∈ I₀ →
              Uᵀ.mulVec (z k).ofLp j = cSeq k * Uᵀ.mulVec z₀.ofLp j := by
            intro k j hj
            have heq_j : eig j + μBar = 0 := (Finset.mem_filter.mp hj).2
            have ha0 : Uᵀ.mulVec a j = 0 := by
              have h1 := hcoord_kkt hKKT_bar j; rw [heq_j, zero_mul] at h1; linarith
            induction k with
            | zero => simp [cSeq, z, liftedPgeSeq_def]
            | succ k ih =>
              have hs_pos : 0 < ‖s k‖ := norm_pos_iff.mpr (hex_zero k)
              have hzk1 : (z (k + 1)).ofLp =
                  ‖s k‖⁻¹ • ((z k).ofLp - ηe • (A.mulVec (z k).ofLp + a)) := by
                rw [hz_succ k]; ext r; rfl
              have h1 := congrFun (congrArg (Uᵀ.mulVec) hzk1) j
              simp only [mulVec_smul, mulVec_sub, mulVec_add, Pi.smul_apply, Pi.sub_apply,
                Pi.add_apply, smul_eq_mul, ha0, add_zero] at h1
              have hspec := isHermitian_spectral_coord hA (z k).ofLp j
              dsimp only at hspec
              rw [hspec] at h1
              change (Uᵀ.mulVec (z (k + 1)).ofLp) j =
                ‖s k‖⁻¹ * ((Uᵀ.mulVec (z k).ofLp) j - ηe * (eig j * (Uᵀ.mulVec (z k).ofLp) j))
                at h1
              rw [show eig j = -μBar by linarith, ih] at h1
              rw [h1]
              dsimp [cSeq]; rw [Finset.prod_range_succ, pow_succ]; field_simp [hs_pos.ne']; ring
          have hcont_j : ∀ j : ι ⊕ ι,
              Continuous (fun v : EuclideanSpace ℝ (ι ⊕ ι) ↦ Uᵀ.mulVec v.ofLp j) := by
            intro j; simp only [mulVec, dotProduct]
            have heval : ∀ m : ι ⊕ ι, Continuous (fun v : EuclideanSpace ℝ (ι ⊕ ι) ↦ v.ofLp m) :=
              fun m ↦ (continuous_apply m).comp (EuclideanSpace.equiv (ι ⊕ ι) ℝ).continuous
            fun_prop
          have hex_coeff : ∀ w : EuclideanSpace ℝ (ι ⊕ ι), MapClusterPt w atTop z →
              ∃ α : ℝ, 0 ≤ α ∧ ∀ j ∈ I₀, Uᵀ.mulVec w.ofLp j = α * Uᵀ.mulVec z₀.ofLp j := by
            intro w hw
            obtain ⟨φ, _, hφ_lim⟩ := hw.tendsto_subseq
            by_cases hzero0 : ∀ j ∈ I₀, Uᵀ.mulVec z₀.ofLp j = 0
            · refine ⟨0, le_refl 0, fun j hj ↦ ?_⟩
              have hlim : Tendsto (fun n ↦ Uᵀ.mulVec (z (φ n)).ofLp j) atTop
                  (𝓝 (Uᵀ.mulVec w.ofLp j)) := (hcont_j j).tendsto w |>.comp hφ_lim
              have h0 : ∀ n : ℕ, Uᵀ.mulVec (z (φ n)).ofLp j = 0 := fun n ↦ by
                rw [hcoord_I₀ (φ n) j hj, hzero0 j hj, mul_zero]
              rw [funext h0] at hlim
              rw [tendsto_nhds_unique hlim tendsto_const_nhds, hzero0 j hj, mul_zero]
            · push Not at hzero0
              obtain ⟨j₁, hj₁, hne₁⟩ := hzero0
              let α := Uᵀ.mulVec w.ofLp j₁ / Uᵀ.mulVec z₀.ofLp j₁
              have hc_lim : Tendsto (fun n ↦ cSeq (φ n)) atTop (𝓝 α) := by
                have h1 : ∀ n : ℕ, cSeq (φ n) =
                    Uᵀ.mulVec (z (φ n)).ofLp j₁ / Uᵀ.mulVec z₀.ofLp j₁ := fun n ↦ by
                  rw [hcoord_I₀ (φ n) j₁ hj₁]; field_simp [hne₁]
                simp_rw [h1]
                exact ((hcont_j j₁).tendsto w |>.comp hφ_lim).div_const _
              refine ⟨α, ge_of_tendsto' hc_lim fun n ↦ hcSeq_nonneg (φ n), fun j hj ↦ ?_⟩
              have hlim2 : Tendsto (fun n ↦ Uᵀ.mulVec (z (φ n)).ofLp j) atTop
                  (𝓝 (α * Uᵀ.mulVec z₀.ofLp j)) := by
                rw [funext fun n ↦ hcoord_I₀ (φ n) j hj]; exact hc_lim.mul_const _
              exact tendsto_nhds_unique ((hcont_j j).tendsto w |>.comp hφ_lim) hlim2
          obtain ⟨α, hα_nn, hα_eq⟩ := hex_coeff zBar hzBar_cp
          obtain ⟨β, hβ_nn, hβ_eq⟩ := hex_coeff zTilde hzTilde_cp
          have hnorm_bar : ∑ j : ι ⊕ ι, (Uᵀ.mulVec zBar.ofLp j) ^ 2 = 1 := by
            have ho := dotProduct_orthogonal_mulVec hUtU (Uᵀ.mulVec zBar.ofLp)
            rw [mulVec_mulVec, hUUt, one_mulVec, ← norm_euclidean_sq,
              (mem_unitSphere_iff (ι ⊕ ι) zBar).mp hzBar_mem, one_pow] at ho
            simpa [dotProduct, pow_two] using ho.symm
          have hnorm_tilde : ∑ j : ι ⊕ ι, (Uᵀ.mulVec zTilde.ofLp j) ^ 2 = 1 := by
            have ho := dotProduct_orthogonal_mulVec hUtU (Uᵀ.mulVec zTilde.ofLp)
            rw [mulVec_mulVec, hUUt, one_mulVec, ← norm_euclidean_sq,
              (mem_unitSphere_iff (ι ⊕ ι) zTilde).mp hzTilde_mem, one_pow] at ho
            simpa [dotProduct, pow_two] using ho.symm
          have hsum_I₀ : ∑ j ∈ I₀, (Uᵀ.mulVec zTilde.ofLp j) ^ 2 =
              ∑ j ∈ I₀, (Uᵀ.mulVec zBar.ofLp j) ^ 2 := by
            have hsplit1 := (Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun j ↦ eig j + μBar = 0) (fun j ↦ (Uᵀ.mulVec zBar.ofLp j) ^ 2)).symm
            have hsplit2 := (Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun j ↦ eig j + μBar = 0) (fun j ↦ (Uᵀ.mulVec zTilde.ofLp j) ^ 2)).symm
            have hout_sum : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ eig j + μBar = 0),
                (Uᵀ.mulVec zTilde.ofLp j) ^ 2 =
                ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ eig j + μBar = 0),
                  (Uᵀ.mulVec zBar.ofLp j) ^ 2 :=
              Finset.sum_congr rfl fun j hj ↦ by rw [houtside j (by simpa [I₀] using hj)]
            dsimp [I₀]; linarith
          have hmul_sum : (β ^ 2 - α ^ 2) * ∑ j ∈ I₀, (Uᵀ.mulVec z₀.ofLp j) ^ 2 = 0 := by
            have hs1 : ∑ j ∈ I₀, (Uᵀ.mulVec zTilde.ofLp j) ^ 2 =
                β ^ 2 * ∑ j ∈ I₀, (Uᵀ.mulVec z₀.ofLp j) ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ by rw [hβ_eq j hj]; ring
            have hs2 : ∑ j ∈ I₀, (Uᵀ.mulVec zBar.ofLp j) ^ 2 =
                α ^ 2 * ∑ j ∈ I₀, (Uᵀ.mulVec z₀.ofLp j) ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ by rw [hα_eq j hj]; ring
            linarith
          rcases mul_eq_zero.mp hmul_sum with hsq_eq | hsum0
          · have hαβ : α = β := by nlinarith
            intro j hj; rw [hβ_eq j hj, hα_eq j hj, hαβ]
          · intro j hj
            have h0 : Uᵀ.mulVec z₀.ofLp j = 0 := sq_eq_zero_iff.mp
              ((Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ sq_nonneg _).mp hsum0 j hj)
            rw [hβ_eq j hj, hα_eq j hj, h0, mul_zero, mul_zero]
      have hcoord_all : Uᵀ.mulVec zTilde.ofLp = Uᵀ.mulVec zBar.ofLp := by
        ext j
        by_cases hj : j ∈ I₀
        · exact hI₀_coord_eq j hj
        · exact houtside j hj
      have h1 : zTilde.ofLp = U.mulVec (Uᵀ.mulVec zTilde.ofLp) := by
        rw [mulVec_mulVec, hUUt, one_mulVec]
      have h2 : zBar.ofLp = U.mulVec (Uᵀ.mulVec zBar.ofLp) := by
        rw [mulVec_mulVec, hUUt, one_mulVec]
      ext j
      exact congrFun (h1.trans ((congrArg U.mulVec hcoord_all).trans h2.symm)) j
    · have hinner_eq : inner ℝ zBar zTilde = 1 := sub_eq_zero.mp hinner1
      have hnorm_eq : ‖zTilde - zBar‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, real_inner_comm,
          (mem_unitSphere_iff (ι ⊕ ι) zBar).mp hzBar_mem,
          (mem_unitSphere_iff (ι ⊕ ι) zTilde).mp hzTilde_mem, hinner_eq]
        ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_eq))

end LiftedPgeConvergence

/-! ### Theorem 4.3: Almost-Sure Global Convergence of `(PGe2)` -/

section EqualityGlobalConvergence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Uniqueness of the KKT multiplier `lam` at any fixed point `x` of `(TRSe)`. -/
lemma IsTrseKKT.unique_lam {H : Matrix ι ι ℝ} {c : ι → ℝ} {x : EuclideanSpace ℝ ι}
    {lam₁ lam₂ : ℝ} (h₁ : IsTrseKKT H c x lam₁) (h₂ : IsTrseKKT H c x lam₂) :
    lam₁ = lam₂ := by
  rw [isTrseKKT_iff] at h₁ h₂
  have hx_ne : x ≠ 0 := by intro hx0; subst hx0; simp at h₁
  have hsub : ((H + lam₁ • 1) - (H + lam₂ • 1)).mulVec x.ofLp = 0 := by
    rw [sub_mulVec, h₁.1, h₂.1, sub_self]
  have hsmul : (lam₁ - lam₂) • x.ofLp = 0 := by
    ext i; have hi := congrFun hsub i
    simp only [sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    linarith only [hi]
  rcases smul_eq_zero.mp hsmul with h | hx0
  · linarith
  · exfalso; apply hx_ne; ext i; exact congrFun hx0 i

lemma trsObj_sub_eq_of_trseKKT {H : Matrix ι ι ℝ} (hH : H.IsHermitian) {c : ι → ℝ}
    {x : EuclideanSpace ℝ ι} {lam : ℝ} (hKKT : IsTrseKKT H c x lam)
    (y : EuclideanSpace ℝ ι) :
    trsObj H c y - trsObj H c x =
      (1 / 2) * dotProduct (y.ofLp - x.ofLp) ((H + lam • 1).mulVec (y.ofLp - x.ofLp)) +
        (lam / 2) * (1 - ‖y‖ ^ 2) := by
  rw [isTrseKKT_iff] at hKKT
  have h1 := trsObj_sub_eq hH c x y
  have hgrad : inner ℝ (trsGrad H c x) (y - x) = -lam * inner ℝ x (y - x) := by
    rw [inner_euclidean_eq_dotProduct, inner_euclidean_eq_dotProduct]
    have hg : (trsGrad H c x).ofLp = (-lam) • x.ofLp := by
      ext i; have hi := congrFun hKKT.1 i
      simp only [add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.neg_apply] at hi
      rw [trsGrad_apply]; simp only [Pi.smul_apply, smul_eq_mul]; linarith only [hi]
    rw [hg, smul_dotProduct, smul_eq_mul]
  have hquad : dotProduct (y.ofLp - x.ofLp) ((H + lam • 1).mulVec (y.ofLp - x.ofLp)) =
      dotProduct (y.ofLp - x.ofLp) (H.mulVec (y.ofLp - x.ofLp)) + lam * ‖y - x‖ ^ 2 := by
    rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      norm_euclidean_sq]; rfl
  have hnorm_id : -‖y - x‖ ^ 2 - 2 * inner ℝ x (y - x) = 1 - ‖y‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, hKKT.2, real_inner_comm]
    ring
  have hlam_norm : lam * (-‖y - x‖ ^ 2 - 2 * inner ℝ x (y - x)) = lam * (1 - ‖y‖ ^ 2) :=
    congrArg (lam * ·) hnorm_id
  rw [hgrad] at h1
  linarith

/-- Sufficiency direction of global optimality on the unit sphere `∂B_n`. -/
lemma isTrseGlobalMin_of_trseKKT_ge_neg_minEig [Nonempty ι] {H : Matrix ι ι ℝ}
    (hH : H.IsHermitian) {c : ι → ℝ} {x : EuclideanSpace ℝ ι} {lam : ℝ}
    (hKKT : IsTrseKKT H c x lam) (hlam : -minEig H ≤ lam) :
    IsTrseGlobalMin H c x := by
  rw [isTrseGlobalMin_iff]
  refine ⟨(mem_unitSphere_iff ι x).mpr ((isTrseKKT_iff H c x lam).mp hKKT).2, fun y hy ↦ ?_⟩
  have hy_norm : ‖y‖ = 1 := (mem_unitSphere_iff ι y).mp hy
  have hdiff := trsObj_sub_eq_of_trseKKT hH hKKT y
  have hpsd := (shifted_posSemidef_iff_ge_neg_minEig hH lam).mpr hlam
  have hquad : 0 ≤ dotProduct (y.ofLp - x.ofLp) ((H + lam • 1).mulVec (y.ofLp - x.ofLp)) := by
    simpa using hpsd.dotProduct_mulVec_nonneg (y.ofLp - x.ofLp)
  rw [hy_norm, one_pow, sub_self, mul_zero, add_zero] at hdiff
  linarith

private lemma sphere_globalMin_stationarity {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    {c : ι → ℝ} {x : EuclideanSpace ℝ ι} (hx_eq : ‖x‖ = 1)
    (hmin : ∀ y ∈ unitSphere ι, trsObj H c x ≤ trsObj H c y) :
    let lam : ℝ := -inner ℝ (trsGrad H c x) x
    (H + lam • 1).mulVec x.ofLp = -c := by
  intro lam
  have hgrad_proj : trsGrad H c x + lam • x = 0 := by
    let r := trsGrad H c x + lam • x
    have hrx : inner ℝ r x = 0 := by simp [r, lam, inner_add_left, real_inner_smul_left, hx_eq]
    by_cases hr0 : r = 0
    · exact hr0
    · exfalso
      have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr0
      let M := opNormMat H + |lam| + 1
      let C := (‖r‖ ^ 2 + 1) * M + 1
      have hC_pos : 0 < C := by
        have : 1 ≤ M := by dsimp [M]; linarith [opNormMat_nonneg H, abs_nonneg lam]
        positivity
      let t := -‖r‖ / C
      have ht_neg : t < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hr_pos) hC_pos
      have hxt_norm_sq : ‖x + t • r‖ ^ 2 = 1 + t ^ 2 * ‖r‖ ^ 2 := by
        rw [norm_add_sq_real, hx_eq, real_inner_smul_right, real_inner_comm, hrx,
          norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
      have hxt_ge1 : 1 ≤ ‖x + t • r‖ := by
        nlinarith [hxt_norm_sq, sq_nonneg t, sq_nonneg ‖r‖, norm_nonneg (x + t • r)]
      have hxt_pos : 0 < ‖x + t • r‖ := zero_lt_one.trans_le hxt_ge1
      let α := ‖x + t • r‖⁻¹
      have hα_pos : 0 < α := inv_pos.mpr hxt_pos
      have hα_le1 : α ≤ 1 := inv_le_one_of_one_le₀ hxt_ge1
      let y := α • (x + t • r)
      have hy_norm : ‖y‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos]; exact inv_mul_cancel₀ hxt_pos.ne'
      have hdesc := trsObj_descent_of_smooth hH c x y
      have hgrad_eq : trsGrad H c x = r - lam • x := by simp [r]
      have hyx_inner : inner ℝ y x = α := by
        simp [y, real_inner_smul_left, inner_add_left, hx_eq, hrx]
      have hyr_inner : inner ℝ y r = α * t * ‖r‖ ^ 2 := by
        have hxr : inner ℝ x r = 0 := by rw [real_inner_comm]; exact hrx
        simp [y, real_inner_smul_left, inner_add_left, hxr]; ring
      have hxy_sq : ‖y - x‖ ^ 2 = 2 * (1 - α) := by
        rw [norm_sub_sq_real, hy_norm, hx_eq, hyx_inner]; ring
      have h1_sub_α : 1 - α ≤ α * (t ^ 2 * ‖r‖ ^ 2) := by
        have hsub_eq : 1 - α = (‖x + t • r‖ - 1) * α := by dsimp [α]; field_simp [hxt_pos.ne']
        have hnorm_diff : ‖x + t • r‖ - 1 ≤ t ^ 2 * ‖r‖ ^ 2 := by nlinarith [hxt_norm_sq, hxt_ge1]
        rw [hsub_eq, mul_comm]; exact mul_le_mul_of_nonneg_left hnorm_diff hα_pos.le
      have hlin_term : inner ℝ (trsGrad H c x) (y - x) = α * t * ‖r‖ ^ 2 + lam * (1 - α) := by
        rw [hgrad_eq, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          hx_eq, one_pow, real_inner_comm (x := y) (y := x), hyx_inner,
          real_inner_comm (x := y) (y := r), hyr_inner, hrx]
        ring
      have hquad_bound : lam * (1 - α) + (opNormMat H / 2) * ‖y - x‖ ^ 2 ≤
          α * ((|lam| + opNormMat H) * (t ^ 2 * ‖r‖ ^ 2)) := by
        rw [hxy_sq]
        have h2 : (lam + opNormMat H) * (1 - α) ≤ (|lam| + opNormMat H) * (1 - α) := by
          nlinarith [opNormMat_nonneg H, le_abs_self lam, sub_nonneg.mpr hα_le1]
        have h3 := mul_le_mul_of_nonneg_left h1_sub_α
          (show (0 : ℝ) ≤ |lam| + opNormMat H by linarith [abs_nonneg lam, opNormMat_nonneg H])
        linarith only [h2, h3]
      have hstrict : t * ‖r‖ ^ 2 + (|lam| + opNormMat H) * (t ^ 2 * ‖r‖ ^ 2) < 0 := by
        have hfac : t * ‖r‖ ^ 2 + (|lam| + opNormMat H) * (t ^ 2 * ‖r‖ ^ 2) =
            t * ‖r‖ ^ 2 * (1 - (|lam| + opNormMat H) * ‖r‖ / C) := by dsimp [t]; ring
        rw [hfac]
        have hpos_br : 0 < 1 - (|lam| + opNormMat H) * ‖r‖ / C := by
          rw [sub_pos, div_lt_one hC_pos]
          have hprod := mul_le_mul (show |lam| + opNormMat H ≤ M by dsimp [M]; linarith)
            (show ‖r‖ ≤ ‖r‖ ^ 2 + 1 by nlinarith [sq_nonneg (‖r‖ - 1)]) hr_pos.le
            (by dsimp [M]; linarith [abs_nonneg lam, opNormMat_nonneg H])
          dsimp [C]; linarith only [hprod]
        exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ht_neg (sq_pos_of_pos hr_pos)) hpos_br
      have hobj_lt : trsObj H c y - trsObj H c x < 0 := by
        rw [hlin_term] at hdesc
        have hexp : α * (t * ‖r‖ ^ 2 + (|lam| + opNormMat H) * (t ^ 2 * ‖r‖ ^ 2)) =
            α * t * ‖r‖ ^ 2 + α * ((|lam| + opNormMat H) * (t ^ 2 * ‖r‖ ^ 2)) := by ring
        have h1 : trsObj H c y - trsObj H c x ≤
            α * (t * ‖r‖ ^ 2 + (|lam| + opNormMat H) * (t ^ 2 * ‖r‖ ^ 2)) := by
          linarith only [hdesc, hquad_bound, hexp]
        linarith only [h1, mul_neg_of_pos_of_neg hα_pos hstrict]
      have hmin_y := hmin y ((mem_unitSphere_iff ι y).mpr hy_norm)
      dsimp only [y] at hobj_lt
      linarith only [hobj_lt, hmin_y]
  ext i
  have hi : (trsGrad H c x + lam • x).ofLp i = 0 := congrFun (congrArg WithLp.ofLp hgrad_proj) i
  have hi' : (H.mulVec x.ofLp) i + c i + lam * x.ofLp i = 0 := by simpa [trsGrad_apply] using hi
  simp only [add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.neg_apply]
  linarith only [hi']

private lemma sphere_globalMin_tangent_second_order {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    {c : ι → ℝ} {x : EuclideanSpace ℝ ι} {lam : ℝ}
    (hKKT : IsTrseKKT H c x lam)
    (hmin : ∀ y ∈ unitSphere ι, trsObj H c x ≤ trsObj H c y)
    (u : EuclideanSpace ℝ ι) (hux : inner ℝ u x = 0) :
    0 ≤ dotProduct u.ofLp ((H + lam • 1).mulVec u.ofLp) := by
  have hx_eq : ‖x‖ = 1 := ((isTrseKKT_iff H c x lam).mp hKKT).2
  by_cases hu0 : u = 0
  · subst hu0; simp
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    let B := H + lam • 1
    let qxx := dotProduct x.ofLp (B.mulVec x.ofLp)
    let qxu := dotProduct x.ofLp (B.mulVec u.ofLp)
    let quu := dotProduct u.ofLp (B.mulVec u.ofLp)
    by_contra hquu_neg
    push Not at hquu_neg
    let D := ‖u‖ ^ 4 * |qxx| + ‖u‖ ^ 2 * |qxu| + 1
    have hD_pos : 0 < D := by positivity
    let t := min (1 / (‖u‖ + 1)) ((-quu) / (16 * D))
    have ht_pos : 0 < t := lt_min (by positivity) (div_pos (neg_pos.mpr hquu_neg) (by positivity))
    have ht_le1 : t ≤ 1 := by
      have h1 : t * (‖u‖ + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
      nlinarith [norm_nonneg u]
    have htu_le1 : t ^ 2 * ‖u‖ ^ 2 ≤ 1 := by
      have h1 : t * (‖u‖ + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
      have htu : t * ‖u‖ ≤ 1 := by nlinarith
      nlinarith [mul_nonneg ht_pos.le (norm_nonneg u)]
    let s := Real.sqrt (1 + t ^ 2 * ‖u‖ ^ 2)
    have hs_ge1 : 1 ≤ s := Real.one_le_sqrt.mpr (by nlinarith)
    have hs_le2 : s ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; nlinarith
    let α := s⁻¹
    have hα_pos : 0 < α := inv_pos.mpr (zero_lt_one.trans_le hs_ge1)
    have hα_le1 : α ≤ 1 := inv_le_one_of_one_le₀ hs_ge1
    have hα_ge_half : 1 / 2 ≤ α := by
      rw [one_div]; exact inv_anti₀ (zero_lt_one.trans_le hs_ge1) hs_le2
    let y := α • (x + t • u)
    have hy_norm : ‖y‖ = 1 := by
      have hnorm_sq : ‖x + t • u‖ ^ 2 = s ^ 2 := by
        rw [norm_add_sq_real, hx_eq, real_inner_smul_right, real_inner_comm, hux,
          norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt (by positivity)]; ring
      have hnorm_eq : ‖x + t • u‖ = s := by nlinarith [norm_nonneg (x + t • u)]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos, hnorm_eq]
      exact inv_mul_cancel₀ (zero_lt_one.trans_le hs_ge1).ne'
    have hsub := trsObj_sub_eq_of_trseKKT hH hKKT y
    rw [hy_norm, one_pow, sub_self, mul_zero, add_zero] at hsub
    have hyx_of : y.ofLp - x.ofLp = (α - 1) • x.ofLp + (α * t) • u.ofLp := by
      ext i; simp [y]; ring
    have hquad_exp : dotProduct (y.ofLp - x.ofLp) (B.mulVec (y.ofLp - x.ofLp)) =
        (α - 1) ^ 2 * qxx + 2 * (α - 1) * (α * t) * qxu + (α * t) ^ 2 * quu := by
      rw [hyx_of, mulVec_add, mulVec_smul, mulVec_smul, add_dotProduct, dotProduct_add,
        dotProduct_add, smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
        dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, dotProduct_mulVec_comm (shifted_isHermitian hH lam) u.ofLp x.ofLp]
      dsimp [qxx, qxu, quu]; ring
    have h1_sub_α : 1 - α ≤ t ^ 2 * ‖u‖ ^ 2 := by
      have hsub_eq : 1 - α = (s - 1) * α := by
        dsimp [α]; field_simp [(zero_lt_one.trans_le hs_ge1).ne']
      have hs_diff : s - 1 ≤ t ^ 2 * ‖u‖ ^ 2 := by
        nlinarith [Real.sq_sqrt (show 0 ≤ 1 + t ^ 2 * ‖u‖ ^ 2 by positivity), hs_ge1]
      rw [hsub_eq]; nlinarith only [hs_diff, hα_le1, hs_ge1]
    have hterm1 : (α - 1) ^ 2 * qxx ≤ t ^ 3 * D := by
      have hsq : (α - 1) ^ 2 ≤ t ^ 4 * ‖u‖ ^ 4 := by
        rw [show (α - 1) ^ 2 = (1 - α) ^ 2 by ring]
        nlinarith only [sub_nonneg.mpr hα_le1, h1_sub_α]
      have hq1 : (α - 1) ^ 2 * qxx ≤ (t ^ 4 * ‖u‖ ^ 4) * |qxx| :=
        (mul_le_mul_of_nonneg_left (le_abs_self qxx) (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_right hsq (abs_nonneg _))
      have hq2 : (t ^ 4 * ‖u‖ ^ 4) * |qxx| ≤ t ^ 3 * (‖u‖ ^ 4 * |qxx|) := by
        calc
          (t ^ 4 * ‖u‖ ^ 4) * |qxx| = t ^ 3 * (t * (‖u‖ ^ 4 * |qxx|)) := by ring
          _ ≤ t ^ 3 * (1 * (‖u‖ ^ 4 * |qxx|)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right ht_le1 (by positivity)) (pow_nonneg ht_pos.le 3)
          _ = t ^ 3 * (‖u‖ ^ 4 * |qxx|) := by ring
      have hq3 : t ^ 3 * (‖u‖ ^ 4 * |qxx|) ≤ t ^ 3 * D :=
        mul_le_mul_of_nonneg_left
          (by dsimp [D]; linarith only [mul_nonneg (sq_nonneg ‖u‖) (abs_nonneg qxu)])
          (pow_pos ht_pos 3).le
      linarith only [hq1, hq2, hq3]
    have hterm2 : 2 * (α - 1) * (α * t) * qxu ≤ 2 * t ^ 3 * D := by
      have habs : 2 * (α - 1) * (α * t) * qxu ≤ 2 * (1 - α) * (α * t) * |qxu| := by
        rw [show 2 * (α - 1) * (α * t) * qxu = -(2 * (1 - α) * (α * t) * qxu) by ring]
        nlinarith only [show (0 : ℝ) ≤ 2 * (1 - α) * (α * t) by positivity, neg_abs_le qxu]
      have hq1 : 2 * (1 - α) * (α * t) * |qxu| ≤ 2 * (t ^ 2 * ‖u‖ ^ 2) * t * |qxu| := by
        rw [show 2 * (1 - α) * (α * t) * |qxu| = (2 * t * |qxu|) * ((1 - α) * α) by ring,
          show 2 * (t ^ 2 * ‖u‖ ^ 2) * t * |qxu| = (2 * t * |qxu|) * (t ^ 2 * ‖u‖ ^ 2) by ring]
        have hmul_a : (1 - α) * α ≤ t ^ 2 * ‖u‖ ^ 2 := by
          nlinarith only [h1_sub_α, hα_le1, sub_nonneg.mpr hα_le1]
        exact mul_le_mul_of_nonneg_left hmul_a (by positivity)
      have hq2 : 2 * (t ^ 2 * ‖u‖ ^ 2) * t * |qxu| ≤ 2 * t ^ 3 * D := by
        rw [show 2 * (t ^ 2 * ‖u‖ ^ 2) * t * |qxu| = 2 * t ^ 3 * (‖u‖ ^ 2 * |qxu|) by ring]
        exact mul_le_mul_of_nonneg_left
          (by dsimp [D]; linarith only [mul_nonneg (pow_nonneg (norm_nonneg u) 4) (abs_nonneg qxx)])
          (by positivity)
      linarith only [habs, hq1, hq2]
    have hterm3 : (α * t) ^ 2 * quu ≤ (1 / 4) * t ^ 2 * quu := by
      rw [show (α * t) ^ 2 = α ^ 2 * t ^ 2 by ring]
      have hsq_a : 1 / 4 ≤ α ^ 2 := by nlinarith only [hα_ge_half]
      have h1 : (1 / 4) * (t ^ 2 * (-quu)) ≤ α ^ 2 * (t ^ 2 * (-quu)) :=
        mul_le_mul_of_nonneg_right hsq_a
          (mul_nonneg (sq_nonneg t) (neg_nonneg.mpr hquu_neg.le))
      linarith only [h1]
    have htD : t * D ≤ (-quu) / 16 := by
      have h1 : t * (16 * D) ≤ -quu := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
      linarith only [h1]
    have hneg_quad : dotProduct (y.ofLp - x.ofLp) (B.mulVec (y.ofLp - x.ofLp)) < 0 := by
      rw [hquad_exp]
      have hsum : (α - 1) ^ 2 * qxx + 2 * (α - 1) * (α * t) * qxu + (α * t) ^ 2 * quu ≤
          t ^ 2 * (3 * (t * D) + (1 / 4) * quu) := by linarith only [hterm1, hterm2, hterm3]
      have hbr : 3 * (t * D) + (1 / 4) * quu < 0 := by
        have h3 : 3 * (t * D) ≤ 3 * (-quu / 16) := mul_le_mul_of_nonneg_left htD (by norm_num)
        have h5 : quu / 16 < 0 := div_neg_of_neg_of_pos (show quu < 0 from hquu_neg) (by norm_num)
        linarith only [h3, h5, show 3 * (-quu / 16) + (1 / 4) * quu = quu / 16 by ring]
      linarith only [hsum, mul_neg_of_pos_of_neg (sq_pos_of_pos ht_pos) hbr]
    have hmin_y := hmin y ((mem_unitSphere_iff ι y).mpr hy_norm)
    dsimp only [y] at hsub
    linarith only [hsub, hneg_quad, hmin_y]

/-- Necessity direction of global optimality on the unit sphere `∂B_n`. -/
lemma exists_trseKKT_ge_neg_minEig_of_isTrseGlobalMin [Nonempty ι] {H : Matrix ι ι ℝ}
    (hH : H.IsHermitian) {c : ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hx : IsTrseGlobalMin H c x) :
    ∃ lam : ℝ, IsTrseKKT H c x lam ∧ -minEig H ≤ lam := by
  rw [isTrseGlobalMin_iff] at hx
  rcases hx with ⟨hx_sphere, hmin⟩
  have hx_eq : ‖x‖ = 1 := (mem_unitSphere_iff ι x).mp hx_sphere
  let lam : ℝ := -inner ℝ (trsGrad H c x) x
  have hstat : (H + lam • 1).mulVec x.ofLp = -c := sphere_globalMin_stationarity hH hx_eq hmin
  have hKKT : IsTrseKKT H c x lam := (isTrseKKT_iff H c x lam).mpr ⟨hstat, hx_eq⟩
  refine ⟨lam, hKKT, ?_⟩
  obtain ⟨v, hv_ne, hv⟩ := exists_eigenvector_minEig hH
  let w₀ : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  have hw₀_ne : w₀ ≠ 0 := by
    intro h0; apply hv_ne; ext i; exact congrFun (congrArg WithLp.ofLp h0) i
  have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
  have hBv : (H + lam • 1).mulVec v = (minEig H + lam) • v := by
    rw [add_mulVec, smul_mulVec, one_mulVec, hv, add_smul]
  by_cases hwx : inner ℝ w₀ x = 0
  · have hnonneg := sphere_globalMin_tangent_second_order hH hKKT hmin w₀ hwx
    have hw₀_of : w₀.ofLp = v := rfl
    rw [hw₀_of, hBv, dotProduct_smul, smul_eq_mul, ← norm_euclidean_sq] at hnonneg
    linarith [nonneg_of_mul_nonneg_left hnonneg (sq_pos_of_pos hw₀_pos)]
  · let β := (2 * inner ℝ w₀ x) / ‖w₀‖ ^ 2
    let y := x - β • w₀
    have hy_norm : ‖y‖ = 1 := by
      have hsq : ‖y‖ ^ 2 = 1 := by
        rw [norm_sub_sq_real, hx_eq, real_inner_smul_right, real_inner_comm, norm_smul,
          Real.norm_eq_abs, mul_pow, sq_abs]
        dsimp [β]; field_simp [hw₀_pos.ne']; ring
      nlinarith [norm_nonneg y]
    have hsub := trsObj_sub_eq_of_trseKKT hH hKKT y
    rw [hy_norm, one_pow, sub_self, mul_zero, add_zero] at hsub
    have hyx_of : y.ofLp - x.ofLp = (-β) • v := by ext i; simp [y, w₀]
    rw [hyx_of, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      hBv, dotProduct_smul, smul_eq_mul, ← norm_euclidean_sq] at hsub
    have hβ_ne : β ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hwx) (sq_pos_of_pos hw₀_pos).ne'
    have hnn : 0 ≤ ((1 / 2) * β ^ 2 * ‖w₀‖ ^ 2) * (minEig H + lam) := by
      have : (1 / 2) * (-β * (-β * ((minEig H + lam) * ‖w₀‖ ^ 2))) =
          ((1 / 2) * β ^ 2 * ‖w₀‖ ^ 2) * (minEig H + lam) := by ring
      linarith [hmin y ((mem_unitSphere_iff ι y).mpr hy_norm)]
    linarith [nonneg_of_mul_nonneg_right hnn (by positivity)]

/-- Necessary and sufficient global optimality characterization for `(TRSe)`. -/
theorem isTrseGlobalMin_iff_existsUnique_kkt [Nonempty ι] {H : Matrix ι ι ℝ}
    (hH : H.IsHermitian) (c : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    IsTrseGlobalMin H c x ↔ ∃! lam : ℝ, IsTrseKKT H c x lam ∧ -minEig H ≤ lam := by
  constructor
  · intro hx
    obtain ⟨lam, hKKT, hlam⟩ := exists_trseKKT_ge_neg_minEig_of_isTrseGlobalMin hH hx
    exact ⟨lam, ⟨hKKT, hlam⟩, fun lam' h' ↦ h'.1.unique_lam hKKT⟩
  · rintro ⟨lam, ⟨hKKT, hlam⟩, _⟩
    exact isTrseGlobalMin_of_trseKKT_ge_neg_minEig hH hKKT hlam

omit [DecidableEq ι] in
lemma liftMat_mulVec_sum {H : Matrix ι ι ℝ} (u v : ι → ℝ) :
    (liftMat H).mulVec (Sum.elim u v) = Sum.elim (H.mulVec u) (H.mulVec v) := by
  ext s; rcases s with i | i <;> simp [liftMat_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

omit [DecidableEq ι] in
/-- Recovery of a global minimizer of `(TRSe)` from any global minimizer `(x̃, ỹ) ∈ ∂B_{2n}` of
the lifted equality-constrained problem `(De)`. -/
theorem isTrseGlobalMin_recoverTrsSol_sphere [Nonempty ι] {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    {c : ι → ℝ} {xTilde yTilde : EuclideanSpace ℝ ι}
    (hgmin : IsTrseGlobalMin (liftMat H) (liftVec c) (pairToLifted xTilde yTilde)) :
    IsTrseGlobalMin H c (recoverTrsSol xTilde yTilde) := by
  classical
  obtain ⟨lamTilde, ⟨hKKT, hlam_ge⟩, _⟩ :=
    (isTrseGlobalMin_iff_existsUnique_kkt (liftMat_isHermitian hH) (liftVec c)
      (pairToLifted xTilde yTilde)).mp hgmin
  rw [minEig_liftMat hH] at hlam_ge
  rw [isTrseKKT_iff] at hKKT
  rcases hKKT with ⟨hstat, hnorm_eq⟩
  have hstat_x : (H + lamTilde • 1).mulVec xTilde.ofLp = -c := by
    ext i; have hi := congrFun hstat (Sum.inl i)
    rw [liftVec_def, pairToLifted_def, add_mulVec, smul_mulVec, one_mulVec,
      liftMat_mulVec_sum] at hi
    simpa [add_mulVec, smul_mulVec, one_mulVec] using hi
  have hstat_y : (H + lamTilde • 1).mulVec yTilde.ofLp = 0 := by
    ext i; have hi := congrFun hstat (Sum.inr i)
    rw [liftVec_def, pairToLifted_def, add_mulVec, smul_mulVec, one_mulVec,
      liftMat_mulVec_sum] at hi
    simpa [add_mulVec, smul_mulVec, one_mulVec] using hi
  have hsum_sq : ‖xTilde‖ ^ 2 + ‖yTilde‖ ^ 2 = 1 := by
    rw [← norm_pairToLifted_sq, hnorm_eq, one_pow]
  have hx_le1 : ‖xTilde‖ ≤ 1 := by nlinarith [norm_nonneg xTilde, sq_nonneg ‖yTilde‖]
  by_cases hy0 : yTilde = 0
  · rw [recoverTrsSol_of_eq_zero hy0]
    have hx_norm1 : ‖xTilde‖ = 1 := by
      have hx_sq1 : ‖xTilde‖ ^ 2 = 1 := by
        rw [hy0, norm_zero, zero_pow two_ne_zero, add_zero] at hsum_sq; exact hsum_sq
      nlinarith [norm_nonneg xTilde]
    exact isTrseGlobalMin_of_trseKKT_ge_neg_minEig hH
      ((isTrseKKT_iff H c xTilde lamTilde).mpr ⟨hstat_x, hx_norm1⟩) hlam_ge
  · have hxStar_norm : ‖recoverTrsSol xTilde yTilde‖ = 1 := recoverTrsSol_norm_eq_one hx_le1 hy0
    have hxStar_stat : (H + lamTilde • 1).mulVec (recoverTrsSol xTilde yTilde).ofLp = -c := by
      rw [recoverTrsSol_of_ne_zero hy0]
      set θ := (Real.sqrt ((inner ℝ xTilde yTilde) ^ 2 +
        inner ℝ yTilde yTilde * (1 - inner ℝ xTilde xTilde)) -
        inner ℝ xTilde yTilde) / inner ℝ yTilde yTilde
      have hof : (xTilde + θ • yTilde).ofLp = xTilde.ofLp + θ • yTilde.ofLp := rfl
      rw [hof, mulVec_add, mulVec_smul, hstat_x, hstat_y, smul_zero, add_zero]
    exact isTrseGlobalMin_of_trseKKT_ge_neg_minEig hH
      ((isTrseKKT_iff H c (recoverTrsSol xTilde yTilde) lamTilde).mpr ⟨hxStar_stat, hxStar_norm⟩)
      hlam_ge

end EqualityGlobalConvergence

end Papers.arxiv_2207_05597
