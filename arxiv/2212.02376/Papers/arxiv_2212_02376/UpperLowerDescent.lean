module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peiwen Qiu, Yining Li, Zhuqing Liu,
   Prashant Khanduri, Jia Liu, Ness B. Shroff, Elizabeth Serena Bentley, Kurt Turck, "DIAMOND:
   Taming Sample and Communication Complexities in Decentralized Bilevel Optimization",
   arXiv:2212.02376 (v1), https://arxiv.org/abs/2212.02376. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02376.HypergradientBounds

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.FirstOrder.Smoothness
import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper/Lower Descent, Nesterov Co-coercivity, and Consensus Iterate Bounds (`arXiv:2212.02376v1`)

Consensus-mean and gradient-tracking conservation identities, Nesterov strong-convexity
co-coercivity for the lower-level gradient, pointwise upper-level descent (Lemma 4), pointwise and
summed lower-level tracking error recursion (Lemma 5), and deterministic consensus/tracking
iterate contractions (Lemma 8 parts 1–3) for `arXiv:2212.02376v1`, proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2212_02376.consensusMean_x_succ`,
  `Papers.arxiv_2212_02376.consensusMean_u_eq_consensusMean_p`.
* `Papers.arxiv_2212_02376.inner_partialGradY_ge_nesterov`.
* `Papers.arxiv_2212_02376.lemma_upper_level_pointwise`.
* `Papers.arxiv_2212_02376.lemma_err_y_pointwise`,
  `Papers.arxiv_2212_02376.lemma_err_y_sum_specialized`.
* `Papers.arxiv_2212_02376.lemma_iterates_x_pointwise`,
  `Papers.arxiv_2212_02376.lemma_iterates_x_contract`,
  `Papers.arxiv_2212_02376.lemma_iterates_u_pointwise`,
  `Papers.arxiv_2212_02376.lemma_iterates_u_contract`,
  `Papers.arxiv_2212_02376.lemma_iterates_xdiff_pointwise`.

## Source correspondence

Anchored to compiled `arXiv:2212.02376v1`:

* `Sec4_Algorithm.tex:90-105`:
  `consensusMean_x_succ`, `consensusMean_u_eq_consensusMean_p`.
* `Sec5_ConvergenceAnalysis.tex:182-193` (`\label{lem_upper_level}`, Lemma 4):
  `lemma_upper_level_pointwise`.
* `Sec5_ConvergenceAnalysis.tex:206-215` (`\label{lem_err_y}`, Lemma 5) and `295`:
  `inner_partialGradY_ge_nesterov`, `lemma_err_y_pointwise`, `lemma_err_y_sum_specialized`.
* `Sec5_ConvergenceAnalysis.tex:258-277` (`\label{lemma:iterates}`, Lemma 8 parts 1–3):
  `lemma_iterates_x_pointwise`, `lemma_iterates_x_contract`, `lemma_iterates_u_pointwise`,
  `lemma_iterates_u_contract`, `lemma_iterates_xdiff_pointwise`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Optimization.Bilevel
open scoped InnerProductSpace

namespace Papers.arxiv_2212_02376

/-! ### 1. Private Algebraic and Consensus Helpers -/

section Helpers

private lemma consensusMean_add {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : StackVec ι E) :
    Matrix.consensusMean (x + y) = Matrix.consensusMean x + Matrix.consensusMean y := by
  simp only [Matrix.consensusMean_apply, PiLp.add_apply, Finset.sum_add_distrib, smul_add]

private lemma consensusMean_sub {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : StackVec ι E) :
    Matrix.consensusMean (x - y) = Matrix.consensusMean x - Matrix.consensusMean y := by
  simp only [Matrix.consensusMean_apply, PiLp.sub_apply, Finset.sum_sub_distrib, smul_sub]

private lemma consensusMean_smul {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : ℝ) (x : StackVec ι E) :
    Matrix.consensusMean (c • x) = c • Matrix.consensusMean x := by
  simp only [Matrix.consensusMean_apply, PiLp.smul_apply, ← Finset.smul_sum]
  rw [smul_comm]

private lemma consensusBroadcast_add {ι E : Type*} [NormedAddCommGroup E] (a b : E) :
    Matrix.consensusBroadcast (ι := ι) (a + b) =
      Matrix.consensusBroadcast a + Matrix.consensusBroadcast b := by
  ext i; simp

private lemma consensusBroadcast_sub {ι E : Type*} [NormedAddCommGroup E] (a b : E) :
    Matrix.consensusBroadcast (ι := ι) (a - b) =
      Matrix.consensusBroadcast a - Matrix.consensusBroadcast b := by
  ext i; simp

private lemma consensusBroadcast_smul {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (a : E) :
    Matrix.consensusBroadcast (ι := ι) (c • a) = c • Matrix.consensusBroadcast a := by
  ext i; simp

private lemma norm_add_sq_le_young {H : Type*} [NormedAddCommGroup H]
    (u v : H) {c : ℝ} (hc : 0 < c) :
    ‖u + v‖ ^ 2 ≤ (1 + c) * ‖u‖ ^ 2 + (1 + 1 / c) * ‖v‖ ^ 2 := by
  have hsq : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  have hmul : c * (‖u‖ + ‖v‖) ^ 2 ≤ c * ((1 + c) * ‖u‖ ^ 2 + (1 + 1 / c) * ‖v‖ ^ 2) := by
    have hc0 : c ≠ 0 := hc.ne'
    have hdiff : c * ((1 + c) * ‖u‖ ^ 2 + (1 + 1 / c) * ‖v‖ ^ 2) - c * (‖u‖ + ‖v‖) ^ 2 =
        (c * ‖u‖ - ‖v‖) ^ 2 := by
      field_simp
      ring
    linarith [sq_nonneg (c * ‖u‖ - ‖v‖)]
  exact hsq.trans (le_of_mul_le_mul_left hmul hc)

private lemma norm_sub_sq_le_young {H : Type*} [NormedAddCommGroup H]
    (u v : H) {c : ℝ} (hc : 0 < c) :
    ‖u - v‖ ^ 2 ≤ (1 + c) * ‖u‖ ^ 2 + (1 + 1 / c) * ‖v‖ ^ 2 := by
  simpa [sub_eq_add_neg, norm_neg] using norm_add_sq_le_young u (-v) hc

private lemma norm_add_four_sq_le {H : Type*} [NormedAddCommGroup H] (u₁ u₂ u₃ u₄ : H) :
    ‖u₁ + u₂ + u₃ + u₄‖ ^ 2 ≤ 4 * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 + ‖u₃‖ ^ 2 + ‖u₄‖ ^ 2) := by
  have htri : ‖u₁ + u₂ + u₃ + u₄‖ ≤ ‖u₁‖ + ‖u₂‖ + ‖u₃‖ + ‖u₄‖ :=
    (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  have hsq : ‖u₁ + u₂ + u₃ + u₄‖ ^ 2 ≤ (‖u₁‖ + ‖u₂‖ + ‖u₃‖ + ‖u₄‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have halg : (‖u₁‖ + ‖u₂‖ + ‖u₃‖ + ‖u₄‖) ^ 2 ≤
      4 * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 + ‖u₃‖ ^ 2 + ‖u₄‖ ^ 2) := by
    nlinarith [sq_nonneg (‖u₁‖ - ‖u₂‖), sq_nonneg (‖u₁‖ - ‖u₃‖), sq_nonneg (‖u₁‖ - ‖u₄‖),
      sq_nonneg (‖u₂‖ - ‖u₃‖), sq_nonneg (‖u₂‖ - ‖u₄‖), sq_nonneg (‖u₃‖ - ‖u₄‖)]
  exact hsq.trans halg

private lemma norm_sum_sq_le_card_mul_sum_norm_sq {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] (f : ι → H) :
    ‖∑ i : ι, f i‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, ‖f i‖ ^ 2 := by
  have h1 : ‖∑ i : ι, f i‖ ^ 2 ≤ (∑ i : ι, ‖f i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ f) 2
  have h2 : (∑ i : ι, (1 : ℝ) * ‖f i‖) ^ 2 ≤
      (∑ _i : ι, (1 : ℝ) ^ 2) * ∑ i : ι, ‖f i‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖f i‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h2
  exact h1.trans h2

private lemma norm_add_sq_contract_of_lam_lt_one {H : Type*} [NormedAddCommGroup H]
    {a b : H} {lam A B : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hA : ‖a‖ ^ 2 ≤ lam ^ 2 * A) (hB : ‖b‖ ^ 2 ≤ B) :
    ‖a + b‖ ^ 2 ≤ lam * A + (1 - lam)⁻¹ * B := by
  rcases hlam0.eq_or_lt with rfl | hlam_pos
  · have ha0 : ‖a‖ = 0 := by
      have ha_sq : ‖a‖ ^ 2 ≤ 0 := by simpa using hA
      exact sq_eq_zero_iff.mp (le_antisymm ha_sq (sq_nonneg _))
    rw [norm_eq_zero.mp ha0, zero_add, zero_mul, sub_zero, inv_one, one_mul, zero_add]
    exact hB
  · have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
    have hc : 0 < 1 / lam - 1 := sub_pos.mpr (one_lt_one_div hlam_pos hlam1)
    have hy := norm_add_sq_le_young a b hc
    have h1c : 1 + (1 / lam - 1) = lam⁻¹ := by rw [add_sub_cancel, one_div]
    have h1cinv : 1 + 1 / (1 / lam - 1) = (1 - lam)⁻¹ := by
      have hc_ne : 1 / lam - 1 ≠ 0 := hc.ne'
      field_simp [hlam_pos.ne', h1lam.ne', hc_ne]
      ring
    have hterm1 : (1 + (1 / lam - 1)) * ‖a‖ ^ 2 ≤ lam * A := by
      rw [h1c]
      calc lam⁻¹ * ‖a‖ ^ 2 ≤ lam⁻¹ * (lam ^ 2 * A) := by gcongr
        _ = lam * A := by field_simp [hlam_pos.ne']
    have hterm2 : (1 + 1 / (1 / lam - 1)) * ‖b‖ ^ 2 ≤ (1 - lam)⁻¹ * B := by
      rw [h1cinv]
      exact mul_le_mul_of_nonneg_left hB (inv_nonneg.mpr h1lam.le)
    exact hy.trans (add_le_add hterm1 hterm2)

end Helpers

/-! ### 2. Consensus Mean and Gradient-Tracking Conservation -/

section Conservation

variable {ι E F Ξ Ζ : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Mean upper-level iterate update `x̄_{t+1} = x̄_t - α_t ū_t` under doubly stochastic consensus
mixing. -/
theorem consensusMean_x_succ (net : ConsensusNetwork ι)
    (fStoch : ι → Ξ → E → F → ℝ) (gStoch : ι → Ζ → E → F → ℝ)
    (L_g : ℝ) (K : ℕ) (sched : DiamondSchedule) (init : DiamondInit ι E F)
    {T : ℕ} (ω : AlgSample T ι Ξ Ζ K) (t : ℕ) :
    Matrix.consensusMean (diamondIter net fStoch gStoch L_g K sched init ω (t + 1)).x =
      Matrix.consensusMean (diamondIter net fStoch gStoch L_g K sched init ω t).x -
        sched.α t •
          Matrix.consensusMean (diamondIter net fStoch gStoch L_g K sched init ω t).u := by
  rw [diamondIter_x_succ, consensusMean_sub, consensusMean_smul,
    Matrix.consensusMean_kronIdMap net.doubly_stochastic]

/-- Exact gradient-tracking mean conservation `ū_t = p̄_t` for all `t : ℕ`. -/
theorem consensusMean_u_eq_consensusMean_p (net : ConsensusNetwork ι)
    (fStoch : ι → Ξ → E → F → ℝ) (gStoch : ι → Ζ → E → F → ℝ)
    (L_g : ℝ) (K : ℕ) (sched : DiamondSchedule) (init : DiamondInit ι E F)
    {T : ℕ} (ω : AlgSample T ι Ξ Ζ K) :
    ∀ t : ℕ,
      Matrix.consensusMean (diamondIter net fStoch gStoch L_g K sched init ω t).u =
        Matrix.consensusMean (diamondIter net fStoch gStoch L_g K sched init ω t).p
  | 0 => by rw [diamondIter_u_zero]
  | t + 1 => by
      have ih := consensusMean_u_eq_consensusMean_p net fStoch gStoch L_g K sched init ω t
      rw [diamondIter_u_succ, consensusMean_sub, consensusMean_add,
        Matrix.consensusMean_kronIdMap net.doubly_stochastic, ih, add_sub_cancel_left]

end Conservation

/-! ### 3. Nesterov Co-coercivity and Upper/Lower Descent (Lemmas 4 and 5) -/

section NesterovCoercivity

variable {ι E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Nesterov's strong-convexity and `L_g`-smoothness interpolation inequality for the lower-level
partial gradient `∇_y g_i(x, y)` anchored at `y_i*(x)`. -/
theorem inner_partialGradY_ge_nesterov {P : DecentralizedBilevelProblem ι E F}
    {pm : BilevelParams} (hlo : LowerLevelAssumption P.g pm) (hμL : pm.μ_g ≤ pm.L_g)
    (i : ι) (x : E) (y : F) :
    pm.L_mu_g * ‖y - P.yStar i x‖ ^ 2 +
        (pm.μ_g + pm.L_g)⁻¹ * ‖partialGradY (P.g i) x y‖ ^ 2 ≤
      ⟪partialGradY (P.g i) x y, y - P.yStar i x⟫_ℝ := by
  have hL_pos : 0 < pm.L_g := hlo.μ_g_pos.trans_le hμL
  have hsmooth : TauCeti.HasLipschitzGrad pm.L_g (P.g i x) (partialGradY (P.g i) x) := by
    refine ⟨hL_pos.le, fun z ↦ ?_, hlo.lip_gradY_snd i x⟩
    have hdiff := (hlo.contDiff_g_snd i x).differentiable (by decide)
    rw [partialGradY_apply]
    exact PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (hdiff z).hasGradientAt
  have hnest := TauCeti.nesterov_coercivity_of_strongConvexOn_of_hasLipschitzGrad
    hlo.μ_g_pos hL_pos (hlo.strongConvex_y i x) hsmooth y (P.yStar i x)
  rw [partialGradY_yStar_eq_zero hlo i x, sub_zero, one_div,
    ← BilevelParams.L_mu_g_def] at hnest
  exact hnest

end NesterovCoercivity

section UpperLowerDescent

variable {ι E F Ξ Ζ : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Pointwise per-iteration upper-level descent bound (Lemma 4). -/
theorem lemma_upper_level_pointwise [Nonempty ι] [MeasurableSpace Ξ] [MeasurableSpace Ζ]
    {P : DecentralizedBilevelProblem ι E F} {pm : BilevelParams}
    (net : ConsensusNetwork ι) (π_f : ι → Measure Ξ) (π_g : ι → Measure Ζ)
    (fStoch : ι → Ξ → E → F → ℝ) (gStoch : ι → Ζ → E → F → ℝ)
    (K : ℕ) (sched : DiamondSchedule) (init : DiamondInit ι E F)
    {T : ℕ} (ω : AlgSample T ι Ξ Ζ K) (t : ℕ)
    (hup : UpperLevelAssumption P.f pm) (hlo : LowerLevelAssumption P.g pm)
    (hα : 0 ≤ sched.α t) :
    let st := diamondIter net fStoch gStoch pm.L_g K sched init ω t
    let stNext := diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)
    P.globalUpperObj (Matrix.consensusMean stNext.x) -
      P.globalUpperObj (Matrix.consensusMean st.x) ≤
      -(sched.α t / 2) * ‖gradient P.globalUpperObj (Matrix.consensusMean st.x)‖ ^ 2 +
      (2 * sched.α t / (Fintype.card ι : ℝ)) *
        ∑ i : ι, ‖errF P π_f π_g fStoch gStoch pm.L_g K st i‖ ^ 2 -
      (sched.α t / 2 - pm.L_l * sched.α t ^ 2 / 2) * ‖Matrix.consensusMean st.u‖ ^ 2 +
      (2 * pm.L_l ^ 2 * sched.α t / (Fintype.card ι : ℝ)) *
        ∑ i : ι, ‖Matrix.consensusMean st.x - st.x i‖ ^ 2 +
      (2 * pm.L_f ^ 2 * sched.α t / (Fintype.card ι : ℝ)) *
        ∑ i : ι, ‖P.yStar i (st.x i) - st.y i‖ ^ 2 +
      (2 * sched.α t / (Fintype.card ι : ℝ)) *
        ∑ i : ι, ‖biasVec P π_f π_g fStoch gStoch pm.L_g K i (st.x i) (st.y i)‖ ^ 2 := by
  dsimp only
  set st := diamondIter net fStoch gStoch pm.L_g K sched init ω t
  set stNext := diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)
  set xBar := Matrix.consensusMean st.x
  set xBarNext := Matrix.consensusMean stNext.x
  set uBar := Matrix.consensusMean st.u
  set gBar := gradient P.globalUpperObj xBar
  have hsmooth := hasLipschitzGrad_globalUpperObj hup hlo
  have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq xBar xBarNext
  have hx_mean : xBarNext = xBar - sched.α t • uBar :=
    consensusMean_x_succ net fStoch gStoch pm.L_g K sched init ω t
  have hdiff : xBarNext - xBar = -(sched.α t • uBar) := by rw [hx_mean, sub_sub_cancel_left]
  have hquad : P.globalUpperObj xBarNext - P.globalUpperObj xBar ≤
      -sched.α t * ⟪gBar, uBar⟫_ℝ + pm.L_l * sched.α t ^ 2 / 2 * ‖uBar‖ ^ 2 := by
    rw [hdiff, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
      Real.norm_of_nonneg hα, mul_pow] at hdesc
    linarith
  have hsplit : -⟪gBar, uBar⟫_ℝ =
      -(1 / 2 : ℝ) * ‖gBar‖ ^ 2 - (1 / 2 : ℝ) * ‖uBar‖ ^ 2 + (1 / 2 : ℝ) * ‖gBar - uBar‖ ^ 2 := by
    have hsub := norm_sub_sq_real gBar uBar
    linarith
  have hmul_split : -sched.α t * ⟪gBar, uBar⟫_ℝ =
      -(sched.α t / 2) * ‖gBar‖ ^ 2 - (sched.α t / 2) * ‖uBar‖ ^ 2 +
        (sched.α t / 2) * ‖gBar - uBar‖ ^ 2 := by
    have hmul := congrArg (fun r : ℝ ↦ sched.α t * r) hsplit
    linarith
  have hstep1 : P.globalUpperObj xBarNext - P.globalUpperObj xBar ≤
      -(sched.α t / 2) * ‖gBar‖ ^ 2 -
        (sched.α t / 2 - pm.L_l * sched.α t ^ 2 / 2) * ‖uBar‖ ^ 2 +
        (sched.α t / 2) * ‖gBar - uBar‖ ^ 2 := by
    linarith
  have hcard_pos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hu_eq_p : uBar = Matrix.consensusMean st.p :=
    consensusMean_u_eq_consensusMean_p net fStoch gStoch pm.L_g K sched init ω t
  have hg_eq : gBar = (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, gradient (P.localUpperObj i) xBar :=
    gradient_globalUpperObj_eq hup hlo xBar
  have hg_sub_u : gBar - uBar =
      (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, (gradient (P.localUpperObj i) xBar - st.p i) := by
    rw [hg_eq, hu_eq_p, Matrix.consensusMean_apply, ← smul_sub, ← Finset.sum_sub_distrib]
  have hnorm_gu : ‖gBar - uBar‖ ^ 2 ≤
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖gradient (P.localUpperObj i) xBar - st.p i‖ ^ 2 := by
    rw [hg_sub_u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hcard_pos.le), mul_pow]
    have hsum := norm_sum_sq_le_card_mul_sum_norm_sq
      (fun i : ι ↦ gradient (P.localUpperObj i) xBar - st.p i)
    calc ((Fintype.card ι : ℝ)⁻¹) ^ 2 *
          ‖∑ i : ι, (gradient (P.localUpperObj i) xBar - st.p i)‖ ^ 2
        ≤ ((Fintype.card ι : ℝ)⁻¹) ^ 2 *
            ((Fintype.card ι : ℝ) * ∑ i : ι, ‖gradient (P.localUpperObj i) xBar - st.p i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
      _ = (Fintype.card ι : ℝ)⁻¹ *
            ∑ i : ι, ‖gradient (P.localUpperObj i) xBar - st.p i‖ ^ 2 := by
          field_simp [hcard_pos.ne']
  have hterm_i : ∀ i : ι, ‖gradient (P.localUpperObj i) xBar - st.p i‖ ^ 2 ≤
      4 * (pm.L_l ^ 2 * ‖xBar - st.x i‖ ^ 2 + pm.L_f ^ 2 * ‖P.yStar i (st.x i) - st.y i‖ ^ 2 +
        ‖errF P π_f π_g fStoch gStoch pm.L_g K st i‖ ^ 2 +
        ‖biasVec P π_f π_g fStoch gStoch pm.L_g K i (st.x i) (st.y i)‖ ^ 2) := fun i ↦ by
    have hdecomp : gradient (P.localUpperObj i) xBar - st.p i =
        (gradient (P.localUpperObj i) xBar - gradient (P.localUpperObj i) (st.x i)) +
        (gradient (P.localUpperObj i) (st.x i) -
          surrogateHypergrad (P.f i) (P.g i) (st.x i) (st.y i)) +
        (-errF P π_f π_g fStoch gStoch pm.L_g K st i) +
        (-biasVec P π_f π_g fStoch gStoch pm.L_g K i (st.x i) (st.y i)) := by
      rw [errF_apply]
      abel
    rw [hdecomp]
    have h4 := norm_add_four_sq_le
      (gradient (P.localUpperObj i) xBar - gradient (P.localUpperObj i) (st.x i))
      (gradient (P.localUpperObj i) (st.x i) -
        surrogateHypergrad (P.f i) (P.g i) (st.x i) (st.y i))
      (-errF P π_f π_g fStoch gStoch pm.L_g K st i)
      (-biasVec P π_f π_g fStoch gStoch pm.L_g K i (st.x i) (st.y i))
    have h1 : ‖gradient (P.localUpperObj i) xBar - gradient (P.localUpperObj i) (st.x i)‖ ^ 2 ≤
        pm.L_l ^ 2 * ‖xBar - st.x i‖ ^ 2 := by
      have hl := lemma_lip_hypergrad hup hlo i xBar (st.x i)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hl 2
      rwa [mul_pow] at hsq
    have h2 : ‖gradient (P.localUpperObj i) (st.x i) -
          surrogateHypergrad (P.f i) (P.g i) (st.x i) (st.y i)‖ ^ 2 ≤
        pm.L_f ^ 2 * ‖P.yStar i (st.x i) - st.y i‖ ^ 2 := by
      rw [norm_sub_rev]
      have hl := lemma_lip_surrogate hup hlo i (st.x i) (st.y i)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hl 2
      rwa [mul_pow] at hsq
    rw [norm_neg, norm_neg] at h4
    linarith
  have hsum_i : ∑ i : ι, ‖gradient (P.localUpperObj i) xBar - st.p i‖ ^ 2 ≤
      4 * (pm.L_l ^ 2 * ∑ i : ι, ‖xBar - st.x i‖ ^ 2 +
        pm.L_f ^ 2 * ∑ i : ι, ‖P.yStar i (st.x i) - st.y i‖ ^ 2 +
        ∑ i : ι, ‖errF P π_f π_g fStoch gStoch pm.L_g K st i‖ ^ 2 +
        ∑ i : ι, ‖biasVec P π_f π_g fStoch gStoch pm.L_g K i (st.x i) (st.y i)‖ ^ 2) := by
    calc ∑ i : ι, ‖gradient (P.localUpperObj i) xBar - st.p i‖ ^ 2
        ≤ ∑ i : ι, 4 * (pm.L_l ^ 2 * ‖xBar - st.x i‖ ^ 2 +
            pm.L_f ^ 2 * ‖P.yStar i (st.x i) - st.y i‖ ^ 2 +
            ‖errF P π_f π_g fStoch gStoch pm.L_g K st i‖ ^ 2 +
            ‖biasVec P π_f π_g fStoch gStoch pm.L_g K i (st.x i) (st.y i)‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hterm_i i
      _ = _ := by
          simp only [← Finset.mul_sum, Finset.sum_add_distrib]
  have hgu_mul : (sched.α t / 2) * ‖gBar - uBar‖ ^ 2 ≤
      (2 * sched.α t / (Fintype.card ι : ℝ)) *
        ∑ i : ι, ‖errF P π_f π_g fStoch gStoch pm.L_g K st i‖ ^ 2 +
      (2 * pm.L_l ^ 2 * sched.α t / (Fintype.card ι : ℝ)) *
        ∑ i : ι, ‖xBar - st.x i‖ ^ 2 +
      (2 * pm.L_f ^ 2 * sched.α t / (Fintype.card ι : ℝ)) *
        ∑ i : ι, ‖P.yStar i (st.x i) - st.y i‖ ^ 2 +
      (2 * sched.α t / (Fintype.card ι : ℝ)) *
        ∑ i : ι, ‖biasVec P π_f π_g fStoch gStoch pm.L_g K i (st.x i) (st.y i)‖ ^ 2 := by
    have hle := mul_le_mul_of_nonneg_left
      (hnorm_gu.trans (mul_le_mul_of_nonneg_left hsum_i (inv_nonneg.mpr hcard_pos.le)))
      (div_nonneg hα zero_le_two)
    have hrew : (sched.α t / 2) * ((Fintype.card ι : ℝ)⁻¹ *
        (4 * (pm.L_l ^ 2 * ∑ i : ι, ‖xBar - st.x i‖ ^ 2 +
          pm.L_f ^ 2 * ∑ i : ι, ‖P.yStar i (st.x i) - st.y i‖ ^ 2 +
          ∑ i : ι, ‖errF P π_f π_g fStoch gStoch pm.L_g K st i‖ ^ 2 +
          ∑ i : ι, ‖biasVec P π_f π_g fStoch gStoch pm.L_g K i (st.x i) (st.y i)‖ ^ 2))) =
        (2 * sched.α t / (Fintype.card ι : ℝ)) *
          ∑ i : ι, ‖errF P π_f π_g fStoch gStoch pm.L_g K st i‖ ^ 2 +
        (2 * pm.L_l ^ 2 * sched.α t / (Fintype.card ι : ℝ)) *
          ∑ i : ι, ‖xBar - st.x i‖ ^ 2 +
        (2 * pm.L_f ^ 2 * sched.α t / (Fintype.card ι : ℝ)) *
          ∑ i : ι, ‖P.yStar i (st.x i) - st.y i‖ ^ 2 +
        (2 * sched.α t / (Fintype.card ι : ℝ)) *
          ∑ i : ι, ‖biasVec P π_f π_g fStoch gStoch pm.L_g K i (st.x i) (st.y i)‖ ^ 2 := by
      field_simp [hcard_pos.ne']
      ring
    linarith
  linarith

/-- Pointwise per-agent lower-level optimality gap recursion (Lemma 5). -/
theorem lemma_err_y_pointwise
    {P : DecentralizedBilevelProblem ι E F} {pm : BilevelParams}
    (net : ConsensusNetwork ι)
    (fStoch : ι → Ξ → E → F → ℝ) (gStoch : ι → Ζ → E → F → ℝ)
    (K : ℕ) (sched : DiamondSchedule) (init : DiamondInit ι E F)
    {T : ℕ} (ω : AlgSample T ι Ξ Ζ K)
    (hlo : LowerLevelAssumption P.g pm) (hμL : pm.μ_g ≤ pm.L_g)
    (i : ι) (t : ℕ) (hβ : 0 ≤ sched.β t) {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) :
    let st := diamondIter net fStoch gStoch pm.L_g K sched init ω t
    let stNext := diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)
    ‖stNext.y i - P.yStar i (stNext.x i)‖ ^ 2 ≤
      (1 + 1 / c₁) * pm.L_y ^ 2 * ‖stNext.x i - st.x i‖ ^ 2 +
      (1 + c₁) * (1 + c₀) * (1 - 2 * sched.β t * pm.L_mu_g) *
        ‖st.y i - P.yStar i (st.x i)‖ ^ 2 +
      (1 + c₁) * (1 + c₀) * (sched.β t ^ 2 - 2 * sched.β t / (pm.μ_g + pm.L_g)) *
        ‖partialGradY (P.g i) (st.x i) (st.y i)‖ ^ 2 +
      (1 + c₁) * (1 + 1 / c₀) * sched.β t ^ 2 * ‖errG P st i‖ ^ 2 := by
  dsimp only
  set st := diamondIter net fStoch gStoch pm.L_g K sched init ω t
  set stNext := diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)
  have h1 : ‖stNext.y i - P.yStar i (stNext.x i)‖ ^ 2 ≤
      (1 + c₁) * ‖stNext.y i - P.yStar i (st.x i)‖ ^ 2 +
      (1 + 1 / c₁) * ‖P.yStar i (st.x i) - P.yStar i (stNext.x i)‖ ^ 2 := by
    rw [show stNext.y i - P.yStar i (stNext.x i) =
      (stNext.y i - P.yStar i (st.x i)) + (P.yStar i (st.x i) - P.yStar i (stNext.x i)) by abel]
    exact norm_add_sq_le_young _ _ hc₁
  have hyStar : ‖P.yStar i (st.x i) - P.yStar i (stNext.x i)‖ ^ 2 ≤
      pm.L_y ^ 2 * ‖stNext.x i - st.x i‖ ^ 2 := by
    rw [norm_sub_rev (P.yStar i (st.x i)) (P.yStar i (stNext.x i))]
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (lemma_lip_yStar hlo i (stNext.x i) (st.x i)) 2
    rwa [mul_pow] at hsq
  have hy_next_i : stNext.y i = st.y i - sched.β t • st.v i := by
    rw [diamondIter_y_succ, PiLp.sub_apply, PiLp.smul_apply]
  have hv_eq : st.v i = partialGradY (P.g i) (st.x i) (st.y i) + errG P st i := by
    rw [errG_apply]; abel
  have h2 : ‖stNext.y i - P.yStar i (st.x i)‖ ^ 2 ≤
      (1 + c₀) * ‖(st.y i - P.yStar i (st.x i)) -
          sched.β t • partialGradY (P.g i) (st.x i) (st.y i)‖ ^ 2 +
      (1 + 1 / c₀) * (sched.β t ^ 2 * ‖errG P st i‖ ^ 2) := by
    rw [hy_next_i, hv_eq, smul_add, show st.y i - (sched.β t • partialGradY (P.g i)
        (st.x i) (st.y i) + sched.β t • errG P st i) - P.yStar i (st.x i) =
      ((st.y i - P.yStar i (st.x i)) - sched.β t • partialGradY (P.g i) (st.x i) (st.y i)) -
        sched.β t • errG P st i by abel]
    have hy := norm_sub_sq_le_young
      ((st.y i - P.yStar i (st.x i)) - sched.β t • partialGradY (P.g i) (st.x i) (st.y i))
      (sched.β t • errG P st i) hc₀
    have hnorm : ‖sched.β t • errG P st i‖ ^ 2 = sched.β t ^ 2 * ‖errG P st i‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hβ, mul_pow]
    rwa [hnorm] at hy
  have hnest := inner_partialGradY_ge_nesterov hlo hμL i (st.x i) (st.y i)
  have h3 : ‖(st.y i - P.yStar i (st.x i)) -
        sched.β t • partialGradY (P.g i) (st.x i) (st.y i)‖ ^ 2 ≤
      (1 - 2 * sched.β t * pm.L_mu_g) * ‖st.y i - P.yStar i (st.x i)‖ ^ 2 +
      (sched.β t ^ 2 - 2 * sched.β t / (pm.μ_g + pm.L_g)) *
        ‖partialGradY (P.g i) (st.x i) (st.y i)‖ ^ 2 := by
    have hexp : ‖(st.y i - P.yStar i (st.x i)) -
          sched.β t • partialGradY (P.g i) (st.x i) (st.y i)‖ ^ 2 =
        ‖st.y i - P.yStar i (st.x i)‖ ^ 2 -
          2 * sched.β t * ⟪partialGradY (P.g i) (st.x i) (st.y i),
            st.y i - P.yStar i (st.x i)⟫_ℝ +
          sched.β t ^ 2 * ‖partialGradY (P.g i) (st.x i) (st.y i)‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hβ, real_inner_smul_right,
        real_inner_comm, mul_pow]
      ring
    have hmul := mul_le_mul_of_nonneg_left hnest (by positivity : 0 ≤ 2 * sched.β t)
    rw [hexp, ← div_eq_inv_mul] at *
    have hdiv : 2 * sched.β t *
        (pm.L_mu_g * ‖st.y i - P.yStar i (st.x i)‖ ^ 2 +
          ‖partialGradY (P.g i) (st.x i) (st.y i)‖ ^ 2 / (pm.μ_g + pm.L_g)) =
        2 * sched.β t * pm.L_mu_g * ‖st.y i - P.yStar i (st.x i)‖ ^ 2 +
        2 * sched.β t / (pm.μ_g + pm.L_g) * ‖partialGradY (P.g i) (st.x i) (st.y i)‖ ^ 2 := by
      ring
    linarith
  have hc0_pos : 0 ≤ 1 + c₀ := by linarith
  have hc1_pos : 0 ≤ 1 + c₁ := by linarith
  have hc1_inv : 0 ≤ 1 + 1 / c₁ := by positivity
  have h2' := h2.trans (add_le_add (mul_le_mul_of_nonneg_left h3 hc0_pos) le_rfl)
  have h1' := h1.trans (add_le_add (mul_le_mul_of_nonneg_left h2' hc1_pos)
    (mul_le_mul_of_nonneg_left hyStar hc1_inv))
  nlinarith

/-- Summed lower-level tracking error bound (Lemma 5 specialized at
`c₀ = β_t L_{μ_g} / (1 - 2 β_t L_{μ_g})`, `c₁ = β_t L_{μ_g} / (2 (1 - β_t L_{μ_g}))`). -/
theorem lemma_err_y_sum_specialized
    {P : DecentralizedBilevelProblem ι E F} {pm : BilevelParams}
    (net : ConsensusNetwork ι)
    (fStoch : ι → Ξ → E → F → ℝ) (gStoch : ι → Ζ → E → F → ℝ)
    (K : ℕ) (sched : DiamondSchedule) (init : DiamondInit ι E F)
    {T : ℕ} (ω : AlgSample T ι Ξ Ζ K)
    (hlo : LowerLevelAssumption P.g pm) (hμL : pm.μ_g ≤ pm.L_g)
    (t : ℕ) (hβ_pos : 0 < sched.β t) (hβ_le : sched.β t ≤ (pm.μ_g + pm.L_g)⁻¹) :
    let st := diamondIter net fStoch gStoch pm.L_g K sched init ω t
    let stNext := diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)
    ‖stNext.y - P.yStarStack stNext.x‖ ^ 2 - ‖st.y - P.yStarStack st.x‖ ^ 2 ≤
      -(sched.β t * pm.L_mu_g / 2) * ‖st.y - P.yStarStack st.x‖ ^ 2 +
      (2 * pm.L_y ^ 2 / (sched.β t * pm.L_mu_g)) * ‖stNext.x - st.x‖ ^ 2 -
      (sched.β t / (pm.μ_g + pm.L_g)) *
        ∑ i : ι, ‖partialGradY (P.g i) (st.x i) (st.y i)‖ ^ 2 +
      (sched.β t / pm.L_mu_g) * ‖errG P st‖ ^ 2 := by
  dsimp only
  set st := diamondIter net fStoch gStoch pm.L_g K sched init ω t
  set stNext := diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)
  have hμ := hlo.μ_g_pos
  have hL : 0 < pm.L_g := hμ.trans_le hμL
  have hsum_pos : 0 < pm.μ_g + pm.L_g := add_pos hμ hL
  have hLmu_pos : 0 < pm.L_mu_g := by rw [BilevelParams.L_mu_g_def]; positivity
  set u : ℝ := sched.β t * pm.L_mu_g
  have hu_pos : 0 < u := mul_pos hβ_pos hLmu_pos
  have hu_le_quarter : u ≤ 1 / 4 := by
    have h4 : 4 * (pm.μ_g * pm.L_g) ≤ (pm.μ_g + pm.L_g) ^ 2 := by
      nlinarith [sq_nonneg (pm.μ_g - pm.L_g)]
    have hLmu_le : pm.L_mu_g ≤ (pm.μ_g + pm.L_g) / 4 := by
      rw [BilevelParams.L_mu_g_def, div_le_div_iff₀ hsum_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    calc sched.β t * pm.L_mu_g
        ≤ (pm.μ_g + pm.L_g)⁻¹ * ((pm.μ_g + pm.L_g) / 4) :=
          mul_le_mul hβ_le hLmu_le hLmu_pos.le (inv_nonneg.mpr hsum_pos.le)
      _ = 1 / 4 := by field_simp [hsum_pos.ne']
  have h12u_pos : 0 < 1 - 2 * u := by linarith
  have h1u_pos : 0 < 1 - u := by linarith
  set c₀ : ℝ := u / (1 - 2 * u)
  set c₁ : ℝ := u / (2 * (1 - u))
  have hc₀ : 0 < c₀ := div_pos hu_pos h12u_pos
  have hc₁ : 0 < c₁ := div_pos hu_pos (by positivity)
  have hcoef_y : (1 + c₁) * (1 + c₀) * (1 - 2 * u) = 1 - u / 2 := by
    have h0 : (1 + c₀) * (1 - 2 * u) = 1 - u := by
      dsimp only [c₀]
      rw [add_mul, one_mul, div_mul_cancel₀ _ h12u_pos.ne']
      ring
    have h1 : (1 + c₁) * (1 - u) = 1 - u / 2 := by
      dsimp only [c₁]
      rw [add_mul, one_mul, show u / (2 * (1 - u)) * (1 - u) = u / 2 by
        field_simp [h1u_pos.ne']]
      ring
    rw [mul_assoc, h0, h1]
  have hcoef_x : (1 + 1 / c₁) * pm.L_y ^ 2 ≤ 2 * pm.L_y ^ 2 / u := by
    have hle : 1 + 1 / c₁ ≤ 2 / u := by
      dsimp only [c₁]
      rw [one_div_div, add_div' _ _ _ hu_pos.ne', div_le_div_iff₀ hu_pos hu_pos]
      nlinarith
    simpa [div_mul_eq_mul_div] using mul_le_mul_of_nonneg_right hle (sq_nonneg pm.L_y)
  have hcoef_g : (1 + c₁) * (1 + c₀) * (sched.β t ^ 2 - 2 * sched.β t / (pm.μ_g + pm.L_g)) ≤
      -(sched.β t / (pm.μ_g + pm.L_g)) := by
    have hneg : sched.β t ^ 2 - 2 * sched.β t / (pm.μ_g + pm.L_g) ≤
        -(sched.β t / (pm.μ_g + pm.L_g)) := by
      have hmul : sched.β t ^ 2 ≤ sched.β t / (pm.μ_g + pm.L_g) := by
        rw [sq, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hβ_le hβ_pos.le
      rw [show 2 * sched.β t / (pm.μ_g + pm.L_g) = 2 * (sched.β t / (pm.μ_g + pm.L_g)) by ring]
      linarith
    have hge1 : 1 ≤ (1 + c₁) * (1 + c₀) := by nlinarith
    have hnonpos : sched.β t ^ 2 - 2 * sched.β t / (pm.μ_g + pm.L_g) ≤ 0 :=
      hneg.trans (neg_nonpos.mpr (div_nonneg hβ_pos.le hsum_pos.le))
    calc (1 + c₁) * (1 + c₀) * (sched.β t ^ 2 - 2 * sched.β t / (pm.μ_g + pm.L_g))
        ≤ 1 * (sched.β t ^ 2 - 2 * sched.β t / (pm.μ_g + pm.L_g)) :=
          mul_le_mul_of_nonpos_right hge1 hnonpos
      _ ≤ -(sched.β t / (pm.μ_g + pm.L_g)) := by linarith
  have hcoef_e : (1 + c₁) * (1 + 1 / c₀) * sched.β t ^ 2 ≤ sched.β t / pm.L_mu_g := by
    have hprod : (1 + c₁) * (1 + 1 / c₀) ≤ 1 / u := by
      have hid : (1 + c₁) * (1 + 1 / c₀) = (2 - u) / (2 * u) := by
        dsimp only [c₀, c₁]
        field_simp [h12u_pos.ne', h1u_pos.ne', hu_pos.ne']
        ring
      rw [hid, div_le_div_iff₀ (by positivity) hu_pos]
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hprod (sq_nonneg (sched.β t))
    have heq : 1 / u * sched.β t ^ 2 = sched.β t / pm.L_mu_g := by
      dsimp only [u]
      field_simp [hβ_pos.ne', hLmu_pos.ne']
    rwa [heq] at hmul
  have hpt : ∀ i : ι, ‖stNext.y i - P.yStar i (stNext.x i)‖ ^ 2 ≤
      (2 * pm.L_y ^ 2 / u) * ‖stNext.x i - st.x i‖ ^ 2 +
      (1 - u / 2) * ‖st.y i - P.yStar i (st.x i)‖ ^ 2 -
      (sched.β t / (pm.μ_g + pm.L_g)) * ‖partialGradY (P.g i) (st.x i) (st.y i)‖ ^ 2 +
      (sched.β t / pm.L_mu_g) * ‖errG P st i‖ ^ 2 := fun i ↦ by
    have hbase := lemma_err_y_pointwise net fStoch gStoch K sched init ω hlo hμL i t
      hβ_pos.le hc₀ hc₁
    dsimp only at hbase
    rw [show 2 * sched.β t * pm.L_mu_g = 2 * u by dsimp only [u]; ring, hcoef_y] at hbase
    have ht1 := mul_le_mul_of_nonneg_right hcoef_x (sq_nonneg ‖stNext.x i - st.x i‖)
    have ht3 := mul_le_mul_of_nonneg_right hcoef_g
      (sq_nonneg ‖partialGradY (P.g i) (st.x i) (st.y i)‖)
    have ht4 := mul_le_mul_of_nonneg_right hcoef_e (sq_nonneg ‖errG P st i‖)
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
  have hnorm_next : ‖stNext.y - P.yStarStack stNext.x‖ ^ 2 =
      ∑ i : ι, ‖stNext.y i - P.yStar i (stNext.x i)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [PiLp.sub_apply, DecentralizedBilevelProblem.yStarStack_apply]
  have hnorm_cur : ‖st.y - P.yStarStack st.x‖ ^ 2 =
      ∑ i : ι, ‖st.y i - P.yStar i (st.x i)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [PiLp.sub_apply, DecentralizedBilevelProblem.yStarStack_apply]
  have hnorm_x : ‖stNext.x - st.x‖ ^ 2 = ∑ i : ι, ‖stNext.x i - st.x i‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [PiLp.sub_apply]
  have hnorm_e : ‖errG P st‖ ^ 2 = ∑ i : ι, ‖errG P st i‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [← hnorm_next, ← hnorm_x, ← hnorm_cur, ← hnorm_e] at hsum
  dsimp only [u] at hsum
  linarith

end UpperLowerDescent

/-! ### 4. Deterministic Iterate Contractions (Lemma 8 Parts 1–3) -/

section IterateContractions

variable {ι E F Ξ Ζ : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Upper-level consensus error bound with arbitrary Young parameter `c₂ > 0`
(Lemma 8 part 1). -/
theorem lemma_iterates_x_pointwise (net : ConsensusNetwork ι)
    (fStoch : ι → Ξ → E → F → ℝ) (gStoch : ι → Ζ → E → F → ℝ)
    (L_g : ℝ) (K : ℕ) (sched : DiamondSchedule) (init : DiamondInit ι E F)
    {T : ℕ} (ω : AlgSample T ι Ξ Ζ K) (t : ℕ) {c₂ : ℝ} (hc₂ : 0 < c₂) :
    let st := diamondIter net fStoch gStoch L_g K sched init ω t
    let stNext := diamondIter net fStoch gStoch L_g K sched init ω (t + 1)
    ‖stNext.x - Matrix.consensusBroadcast (Matrix.consensusMean stNext.x)‖ ^ 2 ≤
      (1 + c₂) * net.lam ^ 2 *
        ‖st.x - Matrix.consensusBroadcast (Matrix.consensusMean st.x)‖ ^ 2 +
      (1 + 1 / c₂) * sched.α t ^ 2 *
        ‖st.u - Matrix.consensusBroadcast (Matrix.consensusMean st.u)‖ ^ 2 := by
  dsimp only
  set st := diamondIter net fStoch gStoch L_g K sched init ω t
  set stNext := diamondIter net fStoch gStoch L_g K sched init ω (t + 1)
  have hdecomp : stNext.x - Matrix.consensusBroadcast (Matrix.consensusMean stNext.x) =
      (Matrix.kronIdMap net.M st.x - Matrix.consensusBroadcast (Matrix.consensusMean st.x)) -
      sched.α t • (st.u - Matrix.consensusBroadcast (Matrix.consensusMean st.u)) := by
    rw [consensusMean_x_succ, diamondIter_x_succ, consensusBroadcast_sub, consensusBroadcast_smul,
      smul_sub]
    abel
  rw [hdecomp]
  have hy := norm_sub_sq_le_young
    (Matrix.kronIdMap net.M st.x - Matrix.consensusBroadcast (Matrix.consensusMean st.x))
    (sched.α t • (st.u - Matrix.consensusBroadcast (Matrix.consensusMean st.u))) hc₂
  have hmix := net.norm_kronIdMap_sub_consensusBroadcast_sq_le st.x
  have hnorm_u :
      ‖sched.α t • (st.u - Matrix.consensusBroadcast (Matrix.consensusMean st.u))‖ ^ 2 =
      sched.α t ^ 2 * ‖st.u - Matrix.consensusBroadcast (Matrix.consensusMean st.u)‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hnorm_u] at hy
  have hc2_pos : 0 ≤ 1 + c₂ := by linarith
  have ht1 := mul_le_mul_of_nonneg_left hmix hc2_pos
  linarith

/-- Specialized upper-level consensus contraction for all `net.lam < 1` (handling both
`net.lam = 0` and `0 < net.lam`). -/
theorem lemma_iterates_x_contract (net : ConsensusNetwork ι)
    (fStoch : ι → Ξ → E → F → ℝ) (gStoch : ι → Ζ → E → F → ℝ)
    (L_g : ℝ) (K : ℕ) (sched : DiamondSchedule) (init : DiamondInit ι E F)
    {T : ℕ} (ω : AlgSample T ι Ξ Ζ K) (t : ℕ) (hlam : net.lam < 1) :
    let st := diamondIter net fStoch gStoch L_g K sched init ω t
    let stNext := diamondIter net fStoch gStoch L_g K sched init ω (t + 1)
    ‖stNext.x - Matrix.consensusBroadcast (Matrix.consensusMean stNext.x)‖ ^ 2 ≤
      net.lam * ‖st.x - Matrix.consensusBroadcast (Matrix.consensusMean st.x)‖ ^ 2 +
      (1 - net.lam)⁻¹ * sched.α t ^ 2 *
        ‖st.u - Matrix.consensusBroadcast (Matrix.consensusMean st.u)‖ ^ 2 := by
  dsimp only
  set st := diamondIter net fStoch gStoch L_g K sched init ω t
  set stNext := diamondIter net fStoch gStoch L_g K sched init ω (t + 1)
  have hdecomp : stNext.x - Matrix.consensusBroadcast (Matrix.consensusMean stNext.x) =
      (Matrix.kronIdMap net.M st.x - Matrix.consensusBroadcast (Matrix.consensusMean st.x)) +
      (-(sched.α t • (st.u - Matrix.consensusBroadcast (Matrix.consensusMean st.u)))) := by
    rw [consensusMean_x_succ, diamondIter_x_succ, consensusBroadcast_sub, consensusBroadcast_smul,
      smul_sub]
    abel
  rw [hdecomp]
  have hB : ‖-(sched.α t • (st.u - Matrix.consensusBroadcast (Matrix.consensusMean st.u)))‖ ^ 2 ≤
      sched.α t ^ 2 * ‖st.u - Matrix.consensusBroadcast (Matrix.consensusMean st.u)‖ ^ 2 := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simpa only [mul_assoc] using norm_add_sq_contract_of_lam_lt_one net.lam_nonneg hlam
    (net.norm_kronIdMap_sub_consensusBroadcast_sq_le st.x) hB

/-- Gradient-tracking consensus error bound with arbitrary Young parameter `c₃ > 0`
(Lemma 8 part 2). -/
theorem lemma_iterates_u_pointwise (net : ConsensusNetwork ι)
    (fStoch : ι → Ξ → E → F → ℝ) (gStoch : ι → Ζ → E → F → ℝ)
    (L_g : ℝ) (K : ℕ) (sched : DiamondSchedule) (init : DiamondInit ι E F)
    {T : ℕ} (ω : AlgSample T ι Ξ Ζ K) (t : ℕ) {c₃ : ℝ} (hc₃ : 0 < c₃) :
    let st := diamondIter net fStoch gStoch L_g K sched init ω t
    let stNext := diamondIter net fStoch gStoch L_g K sched init ω (t + 1)
    ‖stNext.u - Matrix.consensusBroadcast (Matrix.consensusMean stNext.u)‖ ^ 2 ≤
      (1 + c₃) * net.lam ^ 2 *
        ‖st.u - Matrix.consensusBroadcast (Matrix.consensusMean st.u)‖ ^ 2 +
      (1 + 1 / c₃) * ‖stNext.p - st.p‖ ^ 2 := by
  dsimp only
  set st := diamondIter net fStoch gStoch L_g K sched init ω t
  set stNext := diamondIter net fStoch gStoch L_g K sched init ω (t + 1)
  have hu_mean : Matrix.consensusMean stNext.u =
      Matrix.consensusMean st.u + Matrix.consensusMean (stNext.p - st.p) := by
    rw [diamondIter_u_succ, show Matrix.kronIdMap net.M st.u + stNext.p - st.p =
      Matrix.kronIdMap net.M st.u + (stNext.p - st.p) by abel, consensusMean_add,
      Matrix.consensusMean_kronIdMap net.doubly_stochastic]
  have hdecomp : stNext.u - Matrix.consensusBroadcast (Matrix.consensusMean stNext.u) =
      (Matrix.kronIdMap net.M st.u - Matrix.consensusBroadcast (Matrix.consensusMean st.u)) +
      ((stNext.p - st.p) - Matrix.consensusBroadcast (Matrix.consensusMean (stNext.p - st.p))) := by
    rw [hu_mean, diamondIter_u_succ, consensusBroadcast_add]
    abel
  rw [hdecomp]
  have hy := norm_add_sq_le_young
    (Matrix.kronIdMap net.M st.u - Matrix.consensusBroadcast (Matrix.consensusMean st.u))
    ((stNext.p - st.p) - Matrix.consensusBroadcast (Matrix.consensusMean (stNext.p - st.p))) hc₃
  have hmix := net.norm_kronIdMap_sub_consensusBroadcast_sq_le st.u
  have hp : ‖(stNext.p - st.p) -
      Matrix.consensusBroadcast (Matrix.consensusMean (stNext.p - st.p))‖ ^ 2 ≤
      ‖stNext.p - st.p‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (Matrix.norm_sub_consensusBroadcast_le (stNext.p - st.p)) 2
  have hc3_pos : 0 ≤ 1 + c₃ := by linarith
  have hc3_inv : 0 ≤ 1 + 1 / c₃ := by positivity
  have ht1 := mul_le_mul_of_nonneg_left hmix hc3_pos
  have ht2 := mul_le_mul_of_nonneg_left hp hc3_inv
  linarith

/-- Specialized gradient-tracking consensus contraction for all `net.lam < 1` (handling both
`net.lam = 0` and `0 < net.lam`). -/
theorem lemma_iterates_u_contract (net : ConsensusNetwork ι)
    (fStoch : ι → Ξ → E → F → ℝ) (gStoch : ι → Ζ → E → F → ℝ)
    (L_g : ℝ) (K : ℕ) (sched : DiamondSchedule) (init : DiamondInit ι E F)
    {T : ℕ} (ω : AlgSample T ι Ξ Ζ K) (t : ℕ) (hlam : net.lam < 1) :
    let st := diamondIter net fStoch gStoch L_g K sched init ω t
    let stNext := diamondIter net fStoch gStoch L_g K sched init ω (t + 1)
    ‖stNext.u - Matrix.consensusBroadcast (Matrix.consensusMean stNext.u)‖ ^ 2 ≤
      net.lam * ‖st.u - Matrix.consensusBroadcast (Matrix.consensusMean st.u)‖ ^ 2 +
      (1 - net.lam)⁻¹ * ‖stNext.p - st.p‖ ^ 2 := by
  dsimp only
  set st := diamondIter net fStoch gStoch L_g K sched init ω t
  set stNext := diamondIter net fStoch gStoch L_g K sched init ω (t + 1)
  have hu_mean : Matrix.consensusMean stNext.u =
      Matrix.consensusMean st.u + Matrix.consensusMean (stNext.p - st.p) := by
    rw [diamondIter_u_succ, show Matrix.kronIdMap net.M st.u + stNext.p - st.p =
      Matrix.kronIdMap net.M st.u + (stNext.p - st.p) by abel, consensusMean_add,
      Matrix.consensusMean_kronIdMap net.doubly_stochastic]
  have hdecomp : stNext.u - Matrix.consensusBroadcast (Matrix.consensusMean stNext.u) =
      (Matrix.kronIdMap net.M st.u - Matrix.consensusBroadcast (Matrix.consensusMean st.u)) +
      ((stNext.p - st.p) - Matrix.consensusBroadcast (Matrix.consensusMean (stNext.p - st.p))) := by
    rw [hu_mean, diamondIter_u_succ, consensusBroadcast_add]
    abel
  rw [hdecomp]
  have hp : ‖(stNext.p - st.p) -
      Matrix.consensusBroadcast (Matrix.consensusMean (stNext.p - st.p))‖ ^ 2 ≤
      ‖stNext.p - st.p‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (Matrix.norm_sub_consensusBroadcast_le (stNext.p - st.p)) 2
  exact norm_add_sq_contract_of_lam_lt_one net.lam_nonneg hlam
    (net.norm_kronIdMap_sub_consensusBroadcast_sq_le st.u) hp

/-- One-step stacked iterate difference bound `‖x_{t+1} - x_t‖²` (Lemma 8 part 3). -/
theorem lemma_iterates_xdiff_pointwise (net : ConsensusNetwork ι)
    (fStoch : ι → Ξ → E → F → ℝ) (gStoch : ι → Ζ → E → F → ℝ)
    (L_g : ℝ) (K : ℕ) (sched : DiamondSchedule) (init : DiamondInit ι E F)
    {T : ℕ} (ω : AlgSample T ι Ξ Ζ K) (t : ℕ) :
    let st := diamondIter net fStoch gStoch L_g K sched init ω t
    let stNext := diamondIter net fStoch gStoch L_g K sched init ω (t + 1)
    ‖stNext.x - st.x‖ ^ 2 ≤
      8 * ‖st.x - Matrix.consensusBroadcast (Matrix.consensusMean st.x)‖ ^ 2 +
      4 * sched.α t ^ 2 * ‖st.u - Matrix.consensusBroadcast (Matrix.consensusMean st.u)‖ ^ 2 +
      4 * sched.α t ^ 2 * (Fintype.card ι : ℝ) * ‖Matrix.consensusMean st.u‖ ^ 2 := by
  dsimp only
  set st := diamondIter net fStoch gStoch L_g K sched init ω t
  set stNext := diamondIter net fStoch gStoch L_g K sched init ω (t + 1)
  have hdecomp : stNext.x - st.x = (Matrix.kronIdMap net.M st.x - st.x) - sched.α t • st.u := by
    rw [diamondIter_x_succ]
    abel
  rw [hdecomp]
  have hy := norm_sub_sq_le_young (Matrix.kronIdMap net.M st.x - st.x) (sched.α t • st.u)
    zero_lt_one
  have h1 : ‖Matrix.kronIdMap net.M st.x - st.x‖ ^ 2 ≤
      4 * ‖st.x - Matrix.consensusBroadcast (Matrix.consensusMean st.x)‖ ^ 2 :=
    Matrix.norm_kronIdMap_sub_self_sq_le_four net.doubly_stochastic net.isHermitian st.x
  have h2 : ‖sched.α t • st.u‖ ^ 2 =
      sched.α t ^ 2 *
        (‖st.u - Matrix.consensusBroadcast (Matrix.consensusMean st.u)‖ ^ 2 +
          (Fintype.card ι : ℝ) * ‖Matrix.consensusMean st.u‖ ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Matrix.norm_sq_eq_consensusBroadcast_add]
  have hα_sq : 0 ≤ sched.α t ^ 2 := sq_nonneg _
  have hu_nn : 0 ≤ ‖st.u - Matrix.consensusBroadcast (Matrix.consensusMean st.u)‖ ^ 2 :=
    sq_nonneg _
  have hm_nn : 0 ≤ (Fintype.card ι : ℝ) * ‖Matrix.consensusMean st.u‖ ^ 2 := by positivity
  nlinarith

end IterateContractions

end Papers.arxiv_2212_02376
