module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinan Hu, Quanyan Zhu, "Finitely Repeated
   Adversarial Quantum Hypothesis Testing", arXiv:2212.02314 (v1),
   https://arxiv.org/abs/2212.02314. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02314.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PaperLib.Analysis.Matrix.SkewHermitianSpectral
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Bayesian Helstrom Detection and the Stackelberg Game Equilibrium

Formalization of Section 2 and Appendix A of Yinan Hu and Quanyan Zhu, *Finitely Repeated
Adversarial Quantum Hypothesis Testing* (`arXiv:2212.02314v1`), proved under standard Lean axioms.

## Main declarations

- `bayesianRisk`, `helstromProj`, `passiveDecisionRule`, `bayesianRisk_helstromProj_le`: detector
  counterfactual Bayesian risk, Helstrom threshold optimality, and pure-state passive decision rule.
- `thresholdSchedule`, `thresholdSchedule_pos`, `tendsto_inv_mul_log_thresholdSchedule`: rational
  decision-threshold schedule and its subexponential asymptotic scaling `(1 / n) * log (τ n) → 0`.
- `regParam`, `attackerUtility`, `StackelbergGame`: attacker KL-regularized utility and Stackelberg
  game model between the passive quantum detector and the strategic attacker.
- `optimalAttackerNull`, `optimalAttackerAlt`, `attackerUtility_optimal_le`,
  `attackerUtility_eq_optimal_iff`, `StackelbergGame.detectorStrategy_optimal`,
  `StackelbergGame.attackerStrategies_optimal`,
  `StackelbergGame.exists_optimal_krausStrategies`: equilibrium optimality, uniqueness, and
  trace-preserving Kraus channel realizability via the quantum Gibbs variational principle.

## Source correspondence

- Section 2, Eqs. (5)–(8) (`MAIN_IFAC_draft.tex`, lines 217–241): `bayesianRisk`, `helstromProj`,
  `thresholdSchedule`, `passiveDecisionRule`, and `bayesianRisk_helstromProj_le`.
- Section 2, Eqs. (9)–(10) and Definition 1 (`MAIN_IFAC_draft.tex`, lines 242–281): `regParam`,
  `attackerUtility`, `StackelbergGame`, and `StackelbergGame.exists_optimal_krausStrategies`.
- Section 2.1, Proposition 2.1, Eqs. (13)–(14), and Appendix A (`MAIN_IFAC_draft.tex`,
  lines 316–343, 548–556): `optimalAttackerNull`, `optimalAttackerAlt`,
  `attackerUtility_optimal_le`, and `attackerUtility_eq_optimal_iff`.

## Formalization Notes

- In Eq. (6) (`MAIN_IFAC_draft.tex`, lines 226–231), the Bayesian threshold is written as
  `τ(n) = c_{1,n} / c_{0,n}`; minimizing `c_{1,n} Tr((1 - Π) ρ_1^{⊗ n}) +
  c_{0,n} Tr(Π ρ_0^{⊗ n})` requires the reciprocal ratio `τ(n) = c_{0,n} / c_{1,n}` (proved in
  `bayesianRisk_helstromProj_le`; counterexample to `c_{1,n} / c_{0,n}` in `Errata.lean` and
  `README.md#formalization-notes`).
-/

public section

noncomputable section

open Filter Topology
open scoped ComplexOrder MatrixOrder

namespace Papers.arxiv_2212_02314

/-! ### Bayesian Risk and Helstrom Optimality -/

section Helstrom

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- The detector's Bayesian risk `c₁ * Re Tr((1 - P) * σ₁) + c₀ * Re Tr(P * σ₀)` weighting missed
detection by `c₁` and false alarm by `c₀`. -/
def bayesianRisk (c₀ c₁ : ℝ) (P σ₁ σ₀ : Matrix m m 𝕜) : ℝ :=
  c₁ * RCLike.re ((1 - P) * σ₁).trace + c₀ * RCLike.re (P * σ₀).trace

/-- Definitional unfolding of `bayesianRisk`. -/
theorem bayesianRisk_def (c₀ c₁ : ℝ) (P σ₁ σ₀ : Matrix m m 𝕜) :
    bayesianRisk c₀ c₁ P σ₁ σ₀ =
      c₁ * RCLike.re ((1 - P) * σ₁).trace + c₀ * RCLike.re (P * σ₀).trace := by rfl

/-- The Helstrom threshold projector `cfc (Set.Ioi 0 |>.indicator 1) (σ₁ - τ • σ₀)` onto the
strictly positive spectral subspace of `σ₁ - τ • σ₀`. -/
def helstromProj (τ : ℝ) (σ₁ σ₀ : Matrix m m 𝕜) : Matrix m m 𝕜 :=
  cfc (Set.Ioi (0 : ℝ) |>.indicator (1 : ℝ → ℝ)) (σ₁ - τ • σ₀)

/-- Definitional unfolding of `helstromProj`. -/
theorem helstromProj_def (τ : ℝ) (σ₁ σ₀ : Matrix m m 𝕜) :
    helstromProj τ σ₁ σ₀ =
      cfc (Set.Ioi (0 : ℝ) |>.indicator (1 : ℝ → ℝ)) (σ₁ - τ • σ₀) := by rfl

/-- `helstromProj τ σ₁ σ₀` is a valid POVM effect (`0 ≤ P* ≤ 1`). -/
theorem isEffect_helstromProj (τ : ℝ) (σ₁ σ₀ : Matrix m m 𝕜) :
    IsEffect (helstromProj τ σ₁ σ₀) := by
  rw [helstromProj_def]
  exact isEffect_cfc_indicator (σ₁ - τ • σ₀) (Set.Ioi (0 : ℝ))

/-- `helstromProj τ σ₁ σ₀` is Hermitian. -/
theorem isHermitian_helstromProj (τ : ℝ) (σ₁ σ₀ : Matrix m m 𝕜) :
    (helstromProj τ σ₁ σ₀).IsHermitian :=
  (isEffect_helstromProj τ σ₁ σ₀).isHermitian

/-- `helstromProj τ σ₁ σ₀` is idempotent when `σ₁` and `σ₀` are Hermitian. -/
theorem helstromProj_mul_self (τ : ℝ) {σ₁ σ₀ : Matrix m m 𝕜}
    (hσ₁ : σ₁.IsHermitian) (hσ₀ : σ₀.IsHermitian) :
    helstromProj τ σ₁ σ₀ * helstromProj τ σ₁ σ₀ = helstromProj τ σ₁ σ₀ := by
  set Δ : Matrix m m 𝕜 := σ₁ - τ • σ₀
  have hΔ : Δ.IsHermitian := hσ₁.sub (hσ₀.smul (IsSelfAdjoint.all τ))
  have hfin := Δ.finite_real_spectrum
  rw [helstromProj_def, ← cfc_mul _ _ Δ (hfin.continuousOn _) (hfin.continuousOn _)]
  refine cfc_congr fun t _ ↦ ?_
  by_cases ht : 0 < t <;> simp [ht]

/-- Algebraic identity relating the Bayesian risk difference to the Helstrom operator
`σ₁ - (c₀ / c₁) • σ₀` when `c₁ ≠ 0`. -/
theorem bayesianRisk_sub_eq {c₀ c₁ : ℝ} (hc₁ : c₁ ≠ 0) (P₁ P₂ σ₁ σ₀ : Matrix m m 𝕜) :
    bayesianRisk c₀ c₁ P₁ σ₁ σ₀ - bayesianRisk c₀ c₁ P₂ σ₁ σ₀ =
      c₁ * RCLike.re ((P₂ - P₁) * (σ₁ - (c₀ / c₁) • σ₀)).trace := by
  simp only [bayesianRisk_def]
  have h1 (P : Matrix m m 𝕜) :
      RCLike.re ((1 - P) * σ₁).trace = RCLike.re σ₁.trace - RCLike.re (P * σ₁).trace := by
    rw [sub_mul, one_mul, Matrix.trace_sub, map_sub]
  rw [h1 P₁, h1 P₂]
  have htr : RCLike.re ((P₂ - P₁) * (σ₁ - (c₀ / c₁) • σ₀)).trace =
      RCLike.re (P₂ * σ₁).trace - RCLike.re (P₁ * σ₁).trace -
        (c₀ / c₁) * (RCLike.re (P₂ * σ₀).trace - RCLike.re (P₁ * σ₀).trace) := by
    rw [sub_mul, mul_sub, mul_sub, mul_smul_comm, mul_smul_comm, Matrix.trace_sub,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      map_sub, map_sub, map_sub, RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul,
      RCLike.re_ofReal_mul, RCLike.re_ofReal_mul]
    ring
  rw [htr]
  field_simp [hc₁]
  ring

/-- For positive missed-detection cost `c₁ > 0` and Hermitian matrices `σ₁, σ₀`, the Helstrom
projector `helstromProj (c₀ / c₁) σ₁ σ₀` minimizes `bayesianRisk c₀ c₁ P σ₁ σ₀` over all POVM
effects `P`. -/
theorem bayesianRisk_helstromProj_le {c₀ c₁ : ℝ} (hc₁ : 0 < c₁)
    {P σ₁ σ₀ : Matrix m m 𝕜} (hP : IsEffect P)
    (hσ₁ : σ₁.IsHermitian) (hσ₀ : σ₀.IsHermitian) :
    bayesianRisk c₀ c₁ (helstromProj (c₀ / c₁) σ₁ σ₀) σ₁ σ₀ ≤
      bayesianRisk c₀ c₁ P σ₁ σ₀ := by
  set τ : ℝ := c₀ / c₁
  set Δ : Matrix m m 𝕜 := σ₁ - τ • σ₀
  set Ps : Matrix m m 𝕜 := helstromProj τ σ₁ σ₀
  have hΔ : Δ.IsHermitian := hσ₁.sub (hσ₀.smul (IsSelfAdjoint.all τ))
  have hP_eff := Matrix.isEffect_iff.mp hP
  have hdiff : bayesianRisk c₀ c₁ P σ₁ σ₀ - bayesianRisk c₀ c₁ Ps σ₁ σ₀ =
      c₁ * RCLike.re ((Ps - P) * Δ).trace := by
    simpa only [τ, Δ, Ps] using bayesianRisk_sub_eq hc₁.ne' P Ps σ₁ σ₀
  rw [← sub_nonneg, hdiff]
  refine mul_nonneg hc₁.le ?_
  have hfin := Δ.finite_real_spectrum
  have hPs_Δ : Ps * Δ = cfc (fun t : ℝ ↦ max t 0) Δ := by
    dsimp only [Ps]
    rw [helstromProj_def, hΔ.cfc_mul]
    refine cfc_congr fun t _ ↦ ?_
    by_cases ht : 0 < t
    · simp [ht, max_eq_left ht.le]
    · have hle : t ≤ 0 := le_of_not_gt ht
      simp [ht, max_eq_right hle]
  have h1Ps_Δ : (1 - Ps) * Δ = -cfc (fun t : ℝ ↦ max (-t) 0) Δ := by
    dsimp only [Ps]
    rw [helstromProj_def, sub_mul, one_mul, hΔ.cfc_mul]
    have hΔid : Δ = cfc (fun t : ℝ ↦ t) Δ := (cfc_id' ℝ Δ hΔ.isSelfAdjoint).symm
    conv_lhs =>
      lhs
      rw [hΔid]
    rw [← cfc_sub (fun t : ℝ ↦ t) _ Δ (hfin.continuousOn _) (hfin.continuousOn _), ← cfc_neg]
    refine cfc_congr fun t _ ↦ ?_
    by_cases ht : 0 < t
    · simp [ht, max_eq_right (neg_nonpos.mpr ht.le)]
    · have hle : t ≤ 0 := le_of_not_gt ht
      simp [ht, max_eq_left (neg_nonneg.mpr hle)]
  have hdecomp : (Ps - P) * Δ = (1 - P) * (Ps * Δ) + P * (-(1 - Ps) * Δ) := by
    have hsplit : (Ps - P) = (1 - P) * Ps - P * (1 - Ps) := by noncomm_ring
    rw [hsplit, sub_mul, mul_assoc, mul_assoc]
    noncomm_ring
  rw [hdecomp, Matrix.trace_add, map_add]
  have hpos_part : 0 ≤ RCLike.re ((1 - P) * (Ps * Δ)).trace := by
    rw [hPs_Δ]
    exact Matrix.PosSemidef.re_trace_mul_nonneg hP_eff.2
      (Matrix.posSemidef_cfc_of_nonneg fun t _ ↦ le_max_right t 0)
  have hneg_part : 0 ≤ RCLike.re (P * (-(1 - Ps) * Δ)).trace := by
    have hneg_eq : -(1 - Ps) * Δ = cfc (fun t : ℝ ↦ max (-t) 0) Δ := by
      rw [neg_mul, h1Ps_Δ, neg_neg]
    rw [hneg_eq]
    exact Matrix.PosSemidef.re_trace_mul_nonneg hP_eff.1
      (Matrix.posSemidef_cfc_of_nonneg fun t _ ↦ le_max_right (-t) 0)
  exact add_nonneg hpos_part hneg_part

/-- Rational decision-threshold schedule `τ(n) = (c₀bar * n + d₀bar) / (c₁bar * n + d₁bar)`. -/
def thresholdSchedule (c₀bar d₀bar c₁bar d₁bar : ℝ) (n : ℕ) : ℝ :=
  (c₀bar * n + d₀bar) / (c₁bar * n + d₁bar)

/-- Definitional unfolding of `thresholdSchedule`. -/
theorem thresholdSchedule_def (c₀bar d₀bar c₁bar d₁bar : ℝ) (n : ℕ) :
    thresholdSchedule c₀bar d₀bar c₁bar d₁bar n =
      (c₀bar * n + d₀bar) / (c₁bar * n + d₁bar) := by rfl

/-- For positive schedule parameters `c₀bar, d₀bar, c₁bar, d₁bar > 0`, `thresholdSchedule` is
strictly positive for every sample count `n : ℕ`. -/
theorem thresholdSchedule_pos {c₀bar d₀bar c₁bar d₁bar : ℝ}
    (hc₀ : 0 < c₀bar) (hd₀ : 0 < d₀bar) (hc₁ : 0 < c₁bar) (hd₁ : 0 < d₁bar) (n : ℕ) :
    0 < thresholdSchedule c₀bar d₀bar c₁bar d₁bar n := by
  rw [thresholdSchedule_def]
  positivity

/-- As `n → ∞`, `thresholdSchedule c₀bar d₀bar c₁bar d₁bar n` converges to `c₀bar / c₁bar > 0`
for any offset constants `d₀bar, d₁bar : ℝ`, so
`(n : ℝ)⁻¹ * Real.log (thresholdSchedule c₀bar d₀bar c₁bar d₁bar n) → 0`. -/
theorem tendsto_inv_mul_log_thresholdSchedule {c₀bar d₀bar c₁bar d₁bar : ℝ}
    (hc₀ : 0 < c₀bar) (hc₁ : 0 < c₁bar) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (thresholdSchedule c₀bar d₀bar c₁bar d₁bar n))
      atTop (𝓝 0) := by
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlim : Tendsto (thresholdSchedule c₀bar d₀bar c₁bar d₁bar) atTop (𝓝 (c₀bar / c₁bar)) := by
    have hnum : Tendsto (fun n : ℕ ↦ c₀bar + d₀bar / (n : ℝ)) atTop (𝓝 c₀bar) := by
      simpa using (tendsto_const_nhds (x := c₀bar)).add
        ((tendsto_const_nhds (x := d₀bar)).div_atTop hnat)
    have hden : Tendsto (fun n : ℕ ↦ c₁bar + d₁bar / (n : ℝ)) atTop (𝓝 c₁bar) := by
      simpa using (tendsto_const_nhds (x := c₁bar)).add
        ((tendsto_const_nhds (x := d₁bar)).div_atTop hnat)
    have hq : Tendsto (fun n : ℕ ↦ (c₀bar + d₀bar / (n : ℝ)) / (c₁bar + d₁bar / (n : ℝ)))
        atTop (𝓝 (c₀bar / c₁bar)) := hnum.div hden hc₁.ne'
    refine hq.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [thresholdSchedule_def]
    field_simp [hn0]
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (thresholdSchedule c₀bar d₀bar c₁bar d₁bar n))
      atTop (𝓝 (Real.log (c₀bar / c₁bar))) :=
    (Real.continuousAt_log (div_pos hc₀ hc₁).ne').tendsto.comp hlim
  simpa using (tendsto_inv_atTop_zero.comp hnat).mul hlog

/-- The passive quantum detector's collective Born-rule decision probability
`Re ⟪φ, (helstromProj τ (ρ₁^{⊗ n}) (ρ₀^{⊗ n})).toEuclideanLin φ⟫` on `n`-copy state `φ`. -/
def passiveDecisionRule (n : ℕ) (τ : ℝ) (ρ₁ ρ₀ : Matrix m m 𝕜)
    (φ : EuclideanSpace 𝕜 (Fin n → m)) : ℝ :=
  pureDecisionRule (helstromProj τ (tensorState n ρ₁) (tensorState n ρ₀)) φ

/-- Definitional unfolding of `passiveDecisionRule`. -/
theorem passiveDecisionRule_def (n : ℕ) (τ : ℝ) (ρ₁ ρ₀ : Matrix m m 𝕜)
    (φ : EuclideanSpace 𝕜 (Fin n → m)) :
    passiveDecisionRule n τ ρ₁ ρ₀ φ =
      pureDecisionRule (helstromProj τ (tensorState n ρ₁) (tensorState n ρ₀)) φ := by rfl

/-- For any unit vector `φ` (`‖φ‖ = 1`), `passiveDecisionRule n τ ρ₁ ρ₀ φ ∈ [0, 1]`. -/
theorem passiveDecisionRule_mem_Icc (n : ℕ) (τ : ℝ) (ρ₁ ρ₀ : Matrix m m 𝕜)
    {φ : EuclideanSpace 𝕜 (Fin n → m)} (hφ : ‖φ‖ = 1) :
    passiveDecisionRule n τ ρ₁ ρ₀ φ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [passiveDecisionRule_def]
  exact pureDecisionRule_mem_Icc (isEffect_helstromProj τ (tensorState n ρ₁) (tensorState n ρ₀)) hφ

end Helstrom

/-! ### Attacker Utility, Stackelberg Game, and Gibbs Equilibrium Strategies -/

section StackelbergGame

variable {𝕜 m : Type*} [RCLike 𝕜]

/-- Exponential KL regularization schedule `regParam lam n = lam ^ n`. -/
def regParam (lam : ℝ) (n : ℕ) : ℝ := lam ^ n

/-- Definitional unfolding of `regParam`. -/
theorem regParam_def (lam : ℝ) (n : ℕ) : regParam lam n = lam ^ n := by rfl

/-- Positivity of `regParam lam n` when `0 < lam`. -/
theorem regParam_pos {lam : ℝ} (hlam : 0 < lam) (n : ℕ) : 0 < regParam lam n := by
  rw [regParam_def]
  exact pow_pos hlam n

/-- The attacker's KL-regularized utility functional on `(P, σ₁, σ₀)`:
`Re Tr(P * σ₁) + β * S(σ₁ ‖ ρ₁^{⊗ n}) + β * S(σ₀ ‖ ρ₀^{⊗ n})`, valued in `EReal` so singular
reference states `σ ≰ supp(ρ)` evaluate faithfully without totalized junk values. -/
def attackerUtility [Fintype m] [DecidableEq m] (n : ℕ) (β : ℝ) (ρ₀ ρ₁ : Matrix m m 𝕜)
    (P σ₁ σ₀ : Matrix (Fin n → m) (Fin n → m) 𝕜) : EReal :=
  ((RCLike.re (P * σ₁).trace : ℝ) : EReal) +
    ((β : ℝ) : EReal) * Matrix.relativeEntropy σ₁ (tensorState n ρ₁) +
    ((β : ℝ) : EReal) * Matrix.relativeEntropy σ₀ (tensorState n ρ₀)

/-- Definitional unfolding of `attackerUtility`. -/
theorem attackerUtility_def [Fintype m] [DecidableEq m] (n : ℕ) (β : ℝ) (ρ₀ ρ₁ : Matrix m m 𝕜)
    (P σ₁ σ₀ : Matrix (Fin n → m) (Fin n → m) 𝕜) :
    attackerUtility n β ρ₀ ρ₁ P σ₁ σ₀ =
      ((RCLike.re (P * σ₁).trace : ℝ) : EReal) +
        ((β : ℝ) : EReal) * Matrix.relativeEntropy σ₁ (tensorState n ρ₁) +
        ((β : ℝ) : EReal) * Matrix.relativeEntropy σ₀ (tensorState n ρ₀) := by rfl

/-- Decomposition of `attackerUtility` when `ρ₁` is positive definite (`ρ₀` may be an arbitrary,
possibly singular density matrix). -/
theorem attackerUtility_eq_altReal_add_nullRelEntropy [Fintype m] [DecidableEq m] {n : ℕ}
    (β : ℝ) (ρ₀ : Matrix m m 𝕜) {ρ₁ : Matrix m m 𝕜} (hρ₁ : ρ₁.PosDef)
    (P : Matrix (Fin n → m) (Fin n → m) 𝕜)
    {σ₁ : Matrix (Fin n → m) (Fin n → m) 𝕜} (hσ₁ : σ₁.IsDensityMatrix)
    (σ₀ : Matrix (Fin n → m) (Fin n → m) 𝕜) :
    attackerUtility n β ρ₀ ρ₁ P σ₁ σ₀ =
      ((RCLike.re (P * σ₁).trace +
        β * (-σ₁.vonNeumannEntropy -
          RCLike.re (σ₁ * cfc Real.log (tensorState n ρ₁)).trace) : ℝ) : EReal) +
        ((β : ℝ) : EReal) * Matrix.relativeEntropy σ₀ (tensorState n ρ₀) := by
  have hker₁ : LinearMap.ker (tensorState n ρ₁).mulVecLin ≤ LinearMap.ker σ₁.mulVecLin := by
    rw [LinearMap.ker_eq_bot.mpr (PosDef.tensorState n hρ₁).mulVec_injective]; exact bot_le
  rw [attackerUtility_def, hσ₁.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker₁,
    ← EReal.coe_mul, ← EReal.coe_add]

/-- Finite real formula for `attackerUtility` when both `ρ₀` and `ρ₁` are positive definite. -/
theorem attackerUtility_eq_coe_real [Fintype m] [DecidableEq m] {n : ℕ} (β : ℝ)
    {ρ₀ ρ₁ : Matrix m m 𝕜} (hρ₀ : ρ₀.PosDef) (hρ₁ : ρ₁.PosDef)
    (P : Matrix (Fin n → m) (Fin n → m) 𝕜)
    {σ₀ σ₁ : Matrix (Fin n → m) (Fin n → m) 𝕜}
    (hσ₀ : σ₀.IsDensityMatrix) (hσ₁ : σ₁.IsDensityMatrix) :
    attackerUtility n β ρ₀ ρ₁ P σ₁ σ₀ =
      ((RCLike.re (P * σ₁).trace +
        β * (-σ₁.vonNeumannEntropy -
          RCLike.re (σ₁ * cfc Real.log (tensorState n ρ₁)).trace) +
        β * (-σ₀.vonNeumannEntropy -
          RCLike.re (σ₀ * cfc Real.log (tensorState n ρ₀)).trace) : ℝ) : EReal) := by
  have hker₀ : LinearMap.ker (tensorState n ρ₀).mulVecLin ≤ LinearMap.ker σ₀.mulVecLin := by
    rw [LinearMap.ker_eq_bot.mpr (PosDef.tensorState n hρ₀).mulVec_injective]; exact bot_le
  rw [attackerUtility_eq_altReal_add_nullRelEntropy β ρ₀ hρ₁ P hσ₁ σ₀,
    hσ₀.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker₀,
    ← EReal.coe_mul, ← EReal.coe_add]

end StackelbergGame

section StackelbergStructure

/-- Stackelberg game between the passive quantum detector (leader committing to a counterfactual
Bayesian POVM rule on `n` samples) and the strategic attacker (follower distorting the `n`-copy
quantum state under KL regularization weight `regWeight > 0`). -/
structure StackelbergGame (𝕜 m : Type*) [RCLike 𝕜] [Fintype m] [DecidableEq m] where
  /-- Number of repeated quantum observations `n`. -/
  sampleCount : ℕ
  /-- Underlying density matrix `ρ₀` under hypothesis `H₀`. -/
  nullState : Matrix m m 𝕜
  /-- Underlying density matrix `ρ₁` under hypothesis `H₁`. -/
  altState : Matrix m m 𝕜
  /-- Proof that `nullState` is a density matrix. -/
  nullState_isDensity : nullState.IsDensityMatrix
  /-- Proof that `altState` is a density matrix. -/
  altState_isDensity : altState.IsDensityMatrix
  /-- Detector counterfactual Bayesian cost weight `c₀` for false alarm. -/
  costNull : ℝ
  /-- Detector counterfactual Bayesian cost weight `c₁` for missed detection. -/
  costAlt : ℝ
  /-- Positivity of `costNull`. -/
  costNull_pos : 0 < costNull
  /-- Positivity of `costAlt`. -/
  costAlt_pos : 0 < costAlt
  /-- Attacker KL regularization weight `β_n > 0`. -/
  regWeight : ℝ
  /-- Positivity of `regWeight`. -/
  regWeight_pos : 0 < regWeight

end StackelbergStructure

section StackelbergEquilibrium

variable {𝕜 m : Type*} [RCLike 𝕜]

/-- The attacker's optimal distorted state under hypothesis `H₀`: `ρ₀^{⊗ n}`. -/
def optimalAttackerNull (n : ℕ) (ρ₀ : Matrix m m 𝕜) :
    Matrix (Fin n → m) (Fin n → m) 𝕜 :=
  tensorState n ρ₀

/-- Definitional unfolding of `optimalAttackerNull`. -/
theorem optimalAttackerNull_def (n : ℕ) (ρ₀ : Matrix m m 𝕜) :
    optimalAttackerNull n ρ₀ = tensorState n ρ₀ := by rfl

/-- The attacker's optimal distorted state under hypothesis `H₁`:
`Matrix.gibbsDensity (β⁻¹ • P - cfc Real.log (tensorState n ρ₁)) 1`, equal to the normalized
matrix exponential `exp(log ρ₁^{⊗ n} - β⁻¹ • P) / Re Tr(exp(log ρ₁^{⊗ n} - β⁻¹ • P))`. -/
def optimalAttackerAlt [Fintype m] [DecidableEq m] (n : ℕ) (β : ℝ) (ρ₁ : Matrix m m 𝕜)
    (P : Matrix (Fin n → m) (Fin n → m) 𝕜) :
    Matrix (Fin n → m) (Fin n → m) 𝕜 :=
  Matrix.gibbsDensity (β⁻¹ • P - cfc Real.log (tensorState n ρ₁)) 1

/-- Definitional unfolding of `optimalAttackerAlt`. -/
theorem optimalAttackerAlt_def [Fintype m] [DecidableEq m] (n : ℕ) (β : ℝ)
    (ρ₁ : Matrix m m 𝕜) (P : Matrix (Fin n → m) (Fin n → m) 𝕜) :
    optimalAttackerAlt n β ρ₁ P =
      Matrix.gibbsDensity (β⁻¹ • P - cfc Real.log (tensorState n ρ₁)) 1 := by rfl

/-- Normalized exponential form of `optimalAttackerAlt`. -/
theorem optimalAttackerAlt_eq_exp_div [Fintype m] [DecidableEq m] (n : ℕ) (β : ℝ)
    (ρ₁ : Matrix m m 𝕜) (P : Matrix (Fin n → m) (Fin n → m) 𝕜) :
    optimalAttackerAlt n β ρ₁ P =
      (RCLike.re (NormedSpace.exp (cfc Real.log (tensorState n ρ₁) - β⁻¹ • P)).trace)⁻¹ •
        NormedSpace.exp (cfc Real.log (tensorState n ρ₁) - β⁻¹ • P) := by
  rw [optimalAttackerAlt, Matrix.gibbsDensity_def, inv_one, one_smul, neg_sub]

/-- `optimalAttackerNull n ρ₀` is a density matrix whenever `ρ₀` is a density matrix. -/
theorem IsDensityMatrix.optimalAttackerNull [Fintype m] (n : ℕ) {ρ₀ : Matrix m m 𝕜}
    (hρ₀ : ρ₀.IsDensityMatrix) :
    (optimalAttackerNull n ρ₀).IsDensityMatrix := by
  rw [optimalAttackerNull_def]
  exact IsDensityMatrix.tensorState n hρ₀

/-- `optimalAttackerAlt n β ρ₁ P` is a density matrix when `m` is nonempty and `P` is Hermitian. -/
theorem IsDensityMatrix.optimalAttackerAlt [Fintype m] [DecidableEq m] (n : ℕ) [Nonempty m]
    (β : ℝ) (ρ₁ : Matrix m m 𝕜) {P : Matrix (Fin n → m) (Fin n → m) 𝕜} (hP : P.IsHermitian) :
    (optimalAttackerAlt n β ρ₁ P).IsDensityMatrix := by
  have hH : (β⁻¹ • P - cfc Real.log (Papers.arxiv_2212_02314.tensorState n ρ₁)).IsHermitian :=
    (hP.smul (IsSelfAdjoint.all β⁻¹)).sub
      (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _))
  exact hH.isDensityMatrix_gibbsDensity 1

/-- `optimalAttackerAlt n β ρ₁ P` is positive definite when `m` is nonempty and `P` is Hermitian. -/
theorem PosDef.optimalAttackerAlt [Fintype m] [DecidableEq m] (n : ℕ) [Nonempty m]
    (β : ℝ) (ρ₁ : Matrix m m 𝕜) {P : Matrix (Fin n → m) (Fin n → m) 𝕜} (hP : P.IsHermitian) :
    (optimalAttackerAlt n β ρ₁ P).PosDef := by
  have hH : (β⁻¹ • P - cfc Real.log (Papers.arxiv_2212_02314.tensorState n ρ₁)).IsHermitian :=
    (hP.smul (IsSelfAdjoint.all β⁻¹)).sub
      (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _))
  exact hH.posDef_gibbsDensity 1

/-- For any density matrix `ρ₀` (possibly singular), positive definite `ρ₁`, regularization weight
`β > 0`, and Hermitian measurement operator `P`, the pair
`(optimalAttackerAlt n β ρ₁ P, optimalAttackerNull n ρ₀)` minimizes
`attackerUtility n β ρ₀ ρ₁ P σ₁ σ₀` over all density-matrix pairs `(σ₁, σ₀)`. -/
theorem attackerUtility_optimal_le [Fintype m] [DecidableEq m] {n : ℕ} {β : ℝ} (hβ : 0 < β)
    {ρ₀ ρ₁ : Matrix m m 𝕜} (hρ₀_dens : ρ₀.IsDensityMatrix) (hρ₁_pd : ρ₁.PosDef)
    {P : Matrix (Fin n → m) (Fin n → m) 𝕜} (hP : P.IsHermitian)
    {σ₁ σ₀ : Matrix (Fin n → m) (Fin n → m) 𝕜}
    (hσ₁ : σ₁.IsDensityMatrix) (hσ₀ : σ₀.IsDensityMatrix) :
    attackerUtility n β ρ₀ ρ₁ P (optimalAttackerAlt n β ρ₁ P) (optimalAttackerNull n ρ₀) ≤
      attackerUtility n β ρ₀ ρ₁ P σ₁ σ₀ := by
  have _ : Nonempty m := hρ₀_dens.nonempty
  set ρ₁n := tensorState n ρ₁
  set ρ₀n := tensorState n ρ₀
  set H : Matrix (Fin n → m) (Fin n → m) 𝕜 := β⁻¹ • P - cfc Real.log ρ₁n
  have hH : H.IsHermitian :=
    (hP.smul (IsSelfAdjoint.all β⁻¹)).sub
      (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _))
  have hσ₀_opt : (optimalAttackerNull n ρ₀).IsDensityMatrix :=
    Papers.arxiv_2212_02314.IsDensityMatrix.tensorState n hρ₀_dens
  have hσ₁_opt : (optimalAttackerAlt n β ρ₁ P).IsDensityMatrix :=
    Papers.arxiv_2212_02314.IsDensityMatrix.optimalAttackerAlt n β ρ₁ hP
  rw [attackerUtility_eq_altReal_add_nullRelEntropy β ρ₀ hρ₁_pd P hσ₁_opt
      (optimalAttackerNull n ρ₀),
    attackerUtility_eq_altReal_add_nullRelEntropy β ρ₀ hρ₁_pd P hσ₁ σ₀]
  have hrel₀_zero : Matrix.relativeEntropy (optimalAttackerNull n ρ₀) ρ₀n = 0 :=
    Matrix.relativeEntropy_self ρ₀n
  have hrel₀_nonneg : 0 ≤ ((β : ℝ) : EReal) * Matrix.relativeEntropy σ₀ ρ₀n :=
    mul_nonneg (EReal.coe_nonneg.mpr hβ.le) (hσ₀.relativeEntropy_nonneg hσ₀_opt)
  have halt_eq (X : Matrix (Fin n → m) (Fin n → m) 𝕜) :
      RCLike.re (P * X).trace +
          β * (-X.vonNeumannEntropy - RCLike.re (X * cfc Real.log ρ₁n).trace) =
        β * (RCLike.re (H * X).trace - 1 * X.vonNeumannEntropy) := by
    have htr : RCLike.re (H * X).trace =
        β⁻¹ * RCLike.re (P * X).trace - RCLike.re (X * cfc Real.log ρ₁n).trace := by
      dsimp only [H]
      rw [sub_mul, smul_mul_assoc, Matrix.trace_sub, Matrix.trace_smul, map_sub,
        RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul,
        Matrix.trace_mul_comm (cfc Real.log ρ₁n) X]
    rw [htr, one_mul]
    field_simp [hβ.ne']
    ring
  rw [hrel₀_zero, mul_zero, add_zero, halt_eq _, halt_eq _]
  have hgibbs : RCLike.re (H * optimalAttackerAlt n β ρ₁ P).trace -
        1 * (optimalAttackerAlt n β ρ₁ P).vonNeumannEntropy ≤
      RCLike.re (H * σ₁).trace - 1 * σ₁.vonNeumannEntropy := by
    change RCLike.re (H * H.gibbsDensity 1).trace - 1 * (H.gibbsDensity 1).vonNeumannEntropy ≤ _
    rw [hH.gibbsFreeEnergy_eq_re_trace_sub_vonNeumannEntropy zero_lt_one]
    exact hH.gibbsFreeEnergy_le zero_lt_one hσ₁
  have hterm1 : (((β * (RCLike.re (H * optimalAttackerAlt n β ρ₁ P).trace -
        1 * (optimalAttackerAlt n β ρ₁ P).vonNeumannEntropy)) : ℝ) : EReal) ≤
      ((β * (RCLike.re (H * σ₁).trace - 1 * σ₁.vonNeumannEntropy) : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left hgibbs hβ.le)
  simpa only [add_zero] using add_le_add hterm1 hrel₀_nonneg

/-- Strict uniqueness of the attacker's optimal Gibbs and tensor strategies: equality in
`attackerUtility_optimal_le` holds if and only if `σ₁ = optimalAttackerAlt n β ρ₁ P` and
`σ₀ = optimalAttackerNull n ρ₀`. -/
theorem attackerUtility_eq_optimal_iff [Fintype m] [DecidableEq m] {n : ℕ} {β : ℝ} (hβ : 0 < β)
    {ρ₀ ρ₁ : Matrix m m 𝕜} (hρ₀_dens : ρ₀.IsDensityMatrix) (hρ₁_pd : ρ₁.PosDef)
    {P : Matrix (Fin n → m) (Fin n → m) 𝕜} (hP : P.IsHermitian)
    {σ₁ σ₀ : Matrix (Fin n → m) (Fin n → m) 𝕜}
    (hσ₁ : σ₁.IsDensityMatrix) (hσ₀ : σ₀.IsDensityMatrix) :
    attackerUtility n β ρ₀ ρ₁ P σ₁ σ₀ =
        attackerUtility n β ρ₀ ρ₁ P (optimalAttackerAlt n β ρ₁ P) (optimalAttackerNull n ρ₀) ↔
      σ₁ = optimalAttackerAlt n β ρ₁ P ∧ σ₀ = optimalAttackerNull n ρ₀ := by
  have _ : Nonempty m := hρ₀_dens.nonempty
  constructor
  · intro heq
    set ρ₁n := tensorState n ρ₁
    set ρ₀n := tensorState n ρ₀
    set H : Matrix (Fin n → m) (Fin n → m) 𝕜 := β⁻¹ • P - cfc Real.log ρ₁n
    have hH : H.IsHermitian :=
      (hP.smul (IsSelfAdjoint.all β⁻¹)).sub
        (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _))
    have hσ₀_opt : (optimalAttackerNull n ρ₀).IsDensityMatrix :=
      Papers.arxiv_2212_02314.IsDensityMatrix.tensorState n hρ₀_dens
    have hσ₁_opt : (optimalAttackerAlt n β ρ₁ P).IsDensityMatrix :=
      Papers.arxiv_2212_02314.IsDensityMatrix.optimalAttackerAlt n β ρ₁ hP
    rw [attackerUtility_eq_altReal_add_nullRelEntropy β ρ₀ hρ₁_pd P hσ₁ σ₀,
      attackerUtility_eq_altReal_add_nullRelEntropy β ρ₀ hρ₁_pd P hσ₁_opt
        (optimalAttackerNull n ρ₀),
      optimalAttackerNull_def, Matrix.relativeEntropy_self (tensorState n ρ₀),
      mul_zero, add_zero] at heq
    have hS₀_nonneg : 0 ≤ Matrix.relativeEntropy σ₀ ρ₀n :=
      hσ₀.relativeEntropy_nonneg hσ₀_opt
    have hS₀_ne_top : Matrix.relativeEntropy σ₀ ρ₀n ≠ ⊤ := by
      intro htop
      rw [htop, EReal.coe_mul_top_of_pos hβ, EReal.coe_add_top] at heq
      exact EReal.top_ne_coe _ heq
    have hS₀_ne_bot : Matrix.relativeEntropy σ₀ ρ₀n ≠ ⊥ :=
      ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hS₀_nonneg)
    set s₀ : ℝ := (Matrix.relativeEntropy σ₀ ρ₀n).toReal
    have hs₀_coe : Matrix.relativeEntropy σ₀ ρ₀n = (s₀ : EReal) :=
      (EReal.coe_toReal hS₀_ne_top hS₀_ne_bot).symm
    have hs₀_nonneg : 0 ≤ s₀ := by
      rwa [hs₀_coe, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hS₀_nonneg
    rw [hs₀_coe, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff] at heq
    have halt_eq (X : Matrix (Fin n → m) (Fin n → m) 𝕜) :
        RCLike.re (P * X).trace +
            β * (-X.vonNeumannEntropy - RCLike.re (X * cfc Real.log ρ₁n).trace) =
          β * (RCLike.re (H * X).trace - 1 * X.vonNeumannEntropy) := by
      have htr : RCLike.re (H * X).trace =
          β⁻¹ * RCLike.re (P * X).trace - RCLike.re (X * cfc Real.log ρ₁n).trace := by
        dsimp only [H]
        rw [sub_mul, smul_mul_assoc, Matrix.trace_sub, Matrix.trace_smul, map_sub,
          RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul,
          Matrix.trace_mul_comm (cfc Real.log ρ₁n) X]
      rw [htr, one_mul]
      field_simp [hβ.ne']
      ring
    rw [halt_eq σ₁, halt_eq _] at heq
    have hgibbs_le : Matrix.gibbsFreeEnergy H 1 ≤
        RCLike.re (H * σ₁).trace - 1 * σ₁.vonNeumannEntropy :=
      hH.gibbsFreeEnergy_le zero_lt_one hσ₁
    have hgibbs_opt : RCLike.re (H * optimalAttackerAlt n β ρ₁ P).trace -
          1 * (optimalAttackerAlt n β ρ₁ P).vonNeumannEntropy =
        Matrix.gibbsFreeEnergy H 1 := by
      change RCLike.re (H * H.gibbsDensity 1).trace - 1 * (H.gibbsDensity 1).vonNeumannEntropy = _
      exact hH.gibbsFreeEnergy_eq_re_trace_sub_vonNeumannEntropy zero_lt_one
    rw [hgibbs_opt] at heq
    have h1_ge : β * Matrix.gibbsFreeEnergy H 1 ≤
        β * (RCLike.re (H * σ₁).trace - 1 * σ₁.vonNeumannEntropy) :=
      mul_le_mul_of_nonneg_left hgibbs_le hβ.le
    have h0_ge : 0 ≤ β * s₀ := mul_nonneg hβ.le hs₀_nonneg
    have h1_eq : RCLike.re (H * σ₁).trace - 1 * σ₁.vonNeumannEntropy =
        Matrix.gibbsFreeEnergy H 1 :=
      mul_left_cancel₀ hβ.ne' (by linarith)
    have hs₀_zero : s₀ = 0 :=
      mul_left_cancel₀ hβ.ne' (by linarith)
    refine ⟨(hH.gibbsFreeEnergy_eq_iff zero_lt_one hσ₁).mp h1_eq, ?_⟩
    rw [← hσ₀.relativeEntropy_eq_zero_iff hσ₀_opt]
    change Matrix.relativeEntropy σ₀ ρ₀n = 0
    rw [hs₀_coe, hs₀_zero, EReal.coe_zero]
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The passive detector's optimal Helstrom projector in `StackelbergGame`. -/
def StackelbergGame.detectorStrategy [Fintype m] [DecidableEq m]
    (G : StackelbergGame 𝕜 m) :
    Matrix (Fin G.sampleCount → m) (Fin G.sampleCount → m) 𝕜 :=
  helstromProj (G.costNull / G.costAlt)
    (tensorState G.sampleCount G.altState)
    (tensorState G.sampleCount G.nullState)

/-- Definitional unfolding of `StackelbergGame.detectorStrategy`. -/
theorem StackelbergGame.detectorStrategy_def [Fintype m] [DecidableEq m]
    (G : StackelbergGame 𝕜 m) :
    G.detectorStrategy =
      helstromProj (G.costNull / G.costAlt)
        (tensorState G.sampleCount G.altState)
        (tensorState G.sampleCount G.nullState) := by rfl

/-- The attacker's equilibrium strategy under hypothesis `H₀` in `StackelbergGame`. -/
def StackelbergGame.attackerNullStrategy [Fintype m] [DecidableEq m]
    (G : StackelbergGame 𝕜 m) :
    Matrix (Fin G.sampleCount → m) (Fin G.sampleCount → m) 𝕜 :=
  optimalAttackerNull G.sampleCount G.nullState

/-- Definitional unfolding of `StackelbergGame.attackerNullStrategy`. -/
theorem StackelbergGame.attackerNullStrategy_def [Fintype m] [DecidableEq m]
    (G : StackelbergGame 𝕜 m) :
    G.attackerNullStrategy = optimalAttackerNull G.sampleCount G.nullState := by rfl

/-- The attacker's equilibrium strategy under hypothesis `H₁` in `StackelbergGame`. -/
def StackelbergGame.attackerAltStrategy [Fintype m] [DecidableEq m]
    (G : StackelbergGame 𝕜 m) :
    Matrix (Fin G.sampleCount → m) (Fin G.sampleCount → m) 𝕜 :=
  optimalAttackerAlt G.sampleCount G.regWeight G.altState G.detectorStrategy

/-- Definitional unfolding of `StackelbergGame.attackerAltStrategy`. -/
theorem StackelbergGame.attackerAltStrategy_def [Fintype m] [DecidableEq m]
    (G : StackelbergGame 𝕜 m) :
    G.attackerAltStrategy =
      optimalAttackerAlt G.sampleCount G.regWeight G.altState G.detectorStrategy := by rfl

/-- Sequential rationality of the passive detector in `StackelbergGame`: `G.detectorStrategy` is
a valid POVM effect minimizing counterfactual Bayesian risk over all `n`-copy POVM effects `P`. -/
theorem StackelbergGame.detectorStrategy_optimal [Fintype m] [DecidableEq m]
    (G : StackelbergGame 𝕜 m) {P : Matrix (Fin G.sampleCount → m) (Fin G.sampleCount → m) 𝕜}
    (hP : IsEffect P) :
    IsEffect G.detectorStrategy ∧
      bayesianRisk G.costNull G.costAlt G.detectorStrategy
        (tensorState G.sampleCount G.altState) (tensorState G.sampleCount G.nullState) ≤
      bayesianRisk G.costNull G.costAlt P
        (tensorState G.sampleCount G.altState) (tensorState G.sampleCount G.nullState) := by
  rw [StackelbergGame.detectorStrategy_def]
  exact ⟨isEffect_helstromProj _ _ _,
    bayesianRisk_helstromProj_le G.costAlt_pos hP
      (IsDensityMatrix.tensorState G.sampleCount G.altState_isDensity).isHermitian
      (IsDensityMatrix.tensorState G.sampleCount G.nullState_isDensity).isHermitian⟩

/-- Sequential rationality and uniqueness of the follower (attacker) in `StackelbergGame`: when
`G.altState` is positive definite, `(G.attackerAltStrategy, G.attackerNullStrategy)` are valid
density matrices that uniquely minimize `attackerUtility` given `G.detectorStrategy`. -/
theorem StackelbergGame.attackerStrategies_optimal [Fintype m] [DecidableEq m]
    (G : StackelbergGame 𝕜 m) (halt_pd : G.altState.PosDef)
    {σ₁ σ₀ : Matrix (Fin G.sampleCount → m) (Fin G.sampleCount → m) 𝕜}
    (hσ₁ : σ₁.IsDensityMatrix) (hσ₀ : σ₀.IsDensityMatrix) :
    G.attackerAltStrategy.IsDensityMatrix ∧
      G.attackerNullStrategy.IsDensityMatrix ∧
      attackerUtility G.sampleCount G.regWeight G.nullState G.altState G.detectorStrategy
        G.attackerAltStrategy G.attackerNullStrategy ≤
      attackerUtility G.sampleCount G.regWeight G.nullState G.altState G.detectorStrategy
        σ₁ σ₀ ∧
      (attackerUtility G.sampleCount G.regWeight G.nullState G.altState G.detectorStrategy
          σ₁ σ₀ =
        attackerUtility G.sampleCount G.regWeight G.nullState G.altState G.detectorStrategy
          G.attackerAltStrategy G.attackerNullStrategy ↔
        σ₁ = G.attackerAltStrategy ∧ σ₀ = G.attackerNullStrategy) := by
  have _ : Nonempty m := G.nullState_isDensity.nonempty
  have hP : G.detectorStrategy.IsHermitian := isHermitian_helstromProj _ _ _
  exact ⟨IsDensityMatrix.optimalAttackerAlt G.sampleCount G.regWeight G.altState hP,
    IsDensityMatrix.optimalAttackerNull G.sampleCount G.nullState_isDensity,
    attackerUtility_optimal_le G.regWeight_pos G.nullState_isDensity halt_pd hP hσ₁ hσ₀,
    attackerUtility_eq_optimal_iff G.regWeight_pos G.nullState_isDensity halt_pd hP hσ₁ hσ₀⟩

/-- Trace-preserving Kraus channel realizability and optimality in `StackelbergGame`: when
`G.altState` is positive definite, there exist collective Kraus families `(E₀, E₁)` on `n` copies
satisfying `isTracePreservingKraus E₀` and `isTracePreservingKraus E₁` that map
`(tensorState n ρ₀, tensorState n ρ₁)` to `(G.attackerNullStrategy, G.attackerAltStrategy)` and
minimize `attackerUtility` over all trace-preserving Kraus channel pairs `(E'₀, E'₁)`. -/
theorem StackelbergGame.exists_optimal_krausStrategies [Fintype m] [DecidableEq m]
    (G : StackelbergGame 𝕜 m) (halt_pd : G.altState.PosDef) :
    ∃ E₀ E₁ : ((Fin G.sampleCount → m) × (Fin G.sampleCount → m)) →
        Matrix (Fin G.sampleCount → m) (Fin G.sampleCount → m) 𝕜,
      isTracePreservingKraus E₀ ∧
      isTracePreservingKraus E₁ ∧
      krausAction E₀ (tensorState G.sampleCount G.nullState) = G.attackerNullStrategy ∧
      krausAction E₁ (tensorState G.sampleCount G.altState) = G.attackerAltStrategy ∧
      ∀ {ι₀ ι₁ : Type*} [Fintype ι₀] [Fintype ι₁]
        {E'₀ : ι₀ → Matrix (Fin G.sampleCount → m) (Fin G.sampleCount → m) 𝕜}
        {E'₁ : ι₁ → Matrix (Fin G.sampleCount → m) (Fin G.sampleCount → m) 𝕜},
        isTracePreservingKraus E'₀ → isTracePreservingKraus E'₁ →
        attackerUtility G.sampleCount G.regWeight G.nullState G.altState G.detectorStrategy
          (krausAction E₁ (tensorState G.sampleCount G.altState))
          (krausAction E₀ (tensorState G.sampleCount G.nullState)) ≤
        attackerUtility G.sampleCount G.regWeight G.nullState G.altState G.detectorStrategy
          (krausAction E'₁ (tensorState G.sampleCount G.altState))
          (krausAction E'₀ (tensorState G.sampleCount G.nullState)) := by
  have _ : Nonempty m := G.nullState_isDensity.nonempty
  have hP : G.detectorStrategy.IsHermitian := isHermitian_helstromProj _ _ _
  have h₀_dens : G.attackerNullStrategy.IsDensityMatrix :=
    IsDensityMatrix.optimalAttackerNull G.sampleCount G.nullState_isDensity
  have h₁_dens : G.attackerAltStrategy.IsDensityMatrix :=
    IsDensityMatrix.optimalAttackerAlt G.sampleCount G.regWeight G.altState hP
  have hρ₀n : (tensorState G.sampleCount G.nullState).IsDensityMatrix :=
    IsDensityMatrix.tensorState G.sampleCount G.nullState_isDensity
  have hρ₁n : (tensorState G.sampleCount G.altState).IsDensityMatrix :=
    IsDensityMatrix.tensorState G.sampleCount G.altState_isDensity
  have hact₀ : krausAction (replacementKraus G.attackerNullStrategy)
      (tensorState G.sampleCount G.nullState) = G.attackerNullStrategy := by
    rw [krausAction_replacementKraus h₀_dens.posSemidef, hρ₀n.trace, one_smul]
  have hact₁ : krausAction (replacementKraus G.attackerAltStrategy)
      (tensorState G.sampleCount G.altState) = G.attackerAltStrategy := by
    rw [krausAction_replacementKraus h₁_dens.posSemidef, hρ₁n.trace, one_smul]
  refine ⟨replacementKraus G.attackerNullStrategy, replacementKraus G.attackerAltStrategy,
    isTracePreservingKraus_replacementKraus h₀_dens,
    isTracePreservingKraus_replacementKraus h₁_dens, hact₀, hact₁, ?_⟩
  intro ι₀ ι₁ _ _ E'₀ E'₁ hE'₀ hE'₁
  rw [hact₀, hact₁]
  exact (G.attackerStrategies_optimal halt_pd
    (IsDensityMatrix.krausAction hE'₁ hρ₁n) (IsDensityMatrix.krausAction hE'₀ hρ₀n)).2.2.1

end StackelbergEquilibrium

end Papers.arxiv_2212_02314
