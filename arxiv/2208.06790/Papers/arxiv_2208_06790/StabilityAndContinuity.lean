module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yalchin Efendiev, Wing Tat Leung, Wenyuan
   Li, Zecheng Zhang, "Hybrid explicit-implicit learning for multiscale problems with time
   dependent source", arXiv:2208.06790 (v1), https://arxiv.org/abs/2208.06790, DOI:
   https://doi.org/10.1016/j.cnsns.2022.107081. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2208_06790.PodAndHybrid

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-!
# Stability of the Partially Explicit Scheme and Continuity of the Target Map

This module formalizes Appendix A (`\label{appendixA}`, Lemma A.1 `\label{conditionDeltatAppendix}`)
and Lemma 3.1 of Yalchin Efendiev, Wing Tat Leung, Wenyuan Li, and Zecheng
Zhang, *Hybrid explicit-implicit learning for multiscale problems with time dependent source*
(`arXiv:2208.06790v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2208_06790.strengthenedCauchySchwarz_bounds`,
  `Papers.arxiv_2208_06790.explicitEnergySup_nonneg`,
  `Papers.arxiv_2208_06790.energySeminorm_sq_le_explicitEnergySup_mul`,
  `Papers.arxiv_2208_06790.explicitEnergySup_pos`,
  `Papers.arxiv_2208_06790.cfl_le_inv_iff_mul_le`:
  bounds on the strengthened Cauchy–Schwarz constant `\gamma \in [0, 1)`, the
  explicit-subspace Rayleigh quotient supremum, and equivalence of the
  inverse and division-free CFL conditions.
* `Papers.arxiv_2208_06790.peDiff₁`, `Papers.arxiv_2208_06790.peDiff₁_zero`,
  `Papers.arxiv_2208_06790.peDiff₂`, `Papers.arxiv_2208_06790.peDiff₂_zero`,
  `Papers.arxiv_2208_06790.peDiffTotal`,
  `Papers.arxiv_2208_06790.peDiff_step_one_total_bound`,
  `Papers.arxiv_2208_06790.peDiff_step_one_stability`:
  difference trajectories `r_1^n, r_2^n, r^n` and Appendix A Case I Backward Euler step-1
  stability estimate (`\label{stability1}`, `paper17.tex` lines 684–739).
* `Papers.arxiv_2208_06790.peDiff_energy_identity`,
  `Papers.arxiv_2208_06790.peDiff_kinetic_cross_bound`,
  `Papers.arxiv_2208_06790.peDiff_energy_polarization_bound`,
  `Papers.arxiv_2208_06790.peDiff_one_step_energy_bound`,
  `Papers.arxiv_2208_06790.peDiff_telescoped_energy_bound`,
  `Papers.arxiv_2208_06790.peDiff_energySeminorm_sq_le`,
  `Papers.arxiv_2208_06790.peDiff_step_diff_sq_le`,
  `Papers.arxiv_2208_06790.exists_energy_coercivity_const`,
  `Papers.arxiv_2208_06790.peDiff_component_norm_sq_le`:
  Appendix A Case II energy identity, strengthened Cauchy–Schwarz and symmetric
  energy polarization bounds, CFL absorption, telescoped energy stability, and
  coercivity-derived component `L^2` stability valid for all `\gamma \in [0, 1)`.
* `Papers.arxiv_2208_06790.solutionMapH2`, `Papers.arxiv_2208_06790.sampleTimeSource`,
  `Papers.arxiv_2208_06790.continuous_solutionMap_h2`,
  `Papers.arxiv_2208_06790.continuous_solutionMap_h2_continuousTime`,
  `Papers.arxiv_2208_06790.continuousOn_podTrajectoryMap`,
  `Papers.arxiv_2208_06790.continuous_podTrajectoryMap`:
  Lemma A.1 on discrete time-slice sources and
  continuous-in-time sources `C([0, T], H)`, and Lemma 3.1 establishing
  continuity of the parameter-to-POD trajectory map `h = \mathcal{P} \circ h_2 \circ h_1` on `W`.

## Source correspondence

* `paper17.tex` (`arXiv:2208.06790v1`):
  * Section 3, Lemma 3.1 (`\label{thelemma}`, lines 407–423), Equation
    `\label{s_CS}` (line 412), and CFL condition `\label{conditionDeltat}` (line 419).
  * Appendix A (`\label{appendixA}`, lines 656–958), decomposition
    `h = \mathcal{P} \circ h_2 \circ h_1` (lines 665–671), Lemma A.1
    (`\label{conditionDeltatAppendix}`, lines 674–682), Case I (`\label{stability1}`, lines
    684–739), and Case II (`\label{eqn1}` and `\label{ineq-1}`, lines 743–954).

## Formalization Notes

* In `paper17.tex` line 412, `\gamma > 0` holds only when `V_{H,1}` and `V_{H,2}`
  are not mutually orthogonal (`\neg (V_1 \le V_2^\perp)`); in general `0 \le \gamma < 1`.
* In `paper17.tex` lines 880–952 (Appendix A Case II), the source inner product estimate carries a
  spurious factor `\gamma` and lines 928–942 omit a factor of `2` while dividing by `\gamma`; here
  we establish the sharp `\gamma`-free Cauchy–Schwarz source estimate and the coercivity-based
  component bound valid uniformly for all `\gamma \in [0, 1)` (including `\gamma = 0`).
-/

public section

open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2208_06790

/-! ### 1. Strengthened Cauchy–Schwarz and Explicit-Subspace Energy Ratio API -/

section EnergyRatioAPI

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For finite-dimensional subspaces `V₁, V₂ ≤ H` with `V₁ ⊓ V₂ = ⊥`, the strengthened
Cauchy–Schwarz constant `γ` satisfies `0 ≤ γ < 1`, and `0 < γ ↔ ¬ (V₁ ≤ V₂ᗮ)`. -/
theorem strengthenedCauchySchwarz_bounds {V₁ V₂ : Submodule ℝ H}
    [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂] (hdisj : V₁ ⊓ V₂ = ⊥) :
    0 ≤ V₁.strengthenedCauchySchwarzConst V₂ ∧
      V₁.strengthenedCauchySchwarzConst V₂ < 1 ∧
      (0 < V₁.strengthenedCauchySchwarzConst V₂ ↔ ¬ (V₁ ≤ V₂ᗮ)) := by
  have h0 := V₁.strengthenedCauchySchwarzConst_nonneg V₂
  have h1 := V₁.strengthenedCauchySchwarzConst_lt_one_of_finiteDimensional V₂ hdisj
  refine ⟨h0, h1, ?_⟩
  rw [lt_iff_le_and_ne, and_iff_right h0, ne_comm, ne_eq,
    V₁.strengthenedCauchySchwarzConst_eq_zero_iff]

/-- Strict positivity of `f` on `V` implies nonnegativity `0 ≤ ⟪f v, v⟫_ℝ` for all `v ∈ V`. -/
theorem IsStrictlyPositiveOn.nonneg {V : Submodule ℝ H} {f : H → H}
    (hpos : IsStrictlyPositiveOn V f) :
    ∀ v ∈ V, 0 ≤ ⟪f v, v⟫_ℝ := by
  intro v hv
  by_cases hv0 : v = 0
  · subst hv0; simp
  · exact ((isStrictlyPositiveOn_iff V f).mp hpos v hv hv0).le

private lemma exists_energy_upper_bound_on_finiteDimensional (V : Submodule ℝ H)
    [FiniteDimensional ℝ V] (f : H →ₗ[ℝ] H) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v ∈ V, ⟪f v, v⟫_ℝ ≤ M * ‖v‖ ^ 2 := by
  let L : V →L[ℝ] H := LinearMap.toContinuousLinearMap (f.comp V.subtype)
  refine ⟨‖L‖, norm_nonneg L, fun v hv ↦ ?_⟩
  calc
    ⟪f v, v⟫_ℝ ≤ ‖L ⟨v, hv⟩‖ * ‖v‖ := real_inner_le_norm (L ⟨v, hv⟩) v
    _ ≤ (‖L‖ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right (L.le_opNorm ⟨v, hv⟩) (norm_nonneg v)
    _ = ‖L‖ * ‖v‖ ^ 2 := by ring

private lemma bddAbove_explicitEnergySet (V₂ : Submodule ℝ H) [FiniteDimensional ℝ V₂]
    (f : H →ₗ[ℝ] H) :
    BddAbove {r : ℝ | ∃ v₂ ∈ V₂, v₂ ≠ 0 ∧ energySeminorm f v₂ ^ 2 / ‖v₂‖ ^ 2 = r} := by
  obtain ⟨M, hM0, hM⟩ := exists_energy_upper_bound_on_finiteDimensional V₂ f
  refine ⟨M, ?_⟩
  rintro r ⟨v₂, hv₂, hv0, rfl⟩
  rw [div_le_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv0))]
  have hsq : energySeminorm f v₂ ^ 2 ≤ max ⟪f v₂, v₂⟫_ℝ 0 := by
    rw [energySeminorm_apply]
    by_cases hfv : 0 ≤ ⟪f v₂, v₂⟫_ℝ
    · rw [Real.sq_sqrt hfv, max_eq_left hfv]
    · push Not at hfv
      rw [Real.sqrt_eq_zero_of_nonpos hfv.le, max_eq_right hfv.le]
      norm_num
  exact hsq.trans (max_le (hM v₂ hv₂) (mul_nonneg hM0 (sq_nonneg _)))

/-- The explicit-subspace Rayleigh quotient supremum is always nonnegative. -/
theorem explicitEnergySup_nonneg (f : H →ₗ[ℝ] H) (V₂ : Submodule ℝ H) :
    0 ≤ explicitEnergySup f V₂ := by
  rw [explicitEnergySup_def]
  exact Real.sSup_nonneg (by rintro r ⟨v₂, _, _, rfl⟩; positivity)

/-- On a finite-dimensional subspace `V₂`, `‖v₂‖_a² ≤ explicitEnergySup f V₂ * ‖v₂‖²` for every
`v₂ ∈ V₂`. -/
theorem energySeminorm_sq_le_explicitEnergySup_mul {V₂ : Submodule ℝ H}
    [FiniteDimensional ℝ V₂] (f : H →ₗ[ℝ] H) {v₂ : H} (hv₂ : v₂ ∈ V₂) :
    energySeminorm f v₂ ^ 2 ≤ explicitEnergySup f V₂ * ‖v₂‖ ^ 2 := by
  by_cases hv0 : v₂ = 0
  · subst hv0; simp
  · rw [← div_le_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv0)), explicitEnergySup_def]
    exact le_csSup (bddAbove_explicitEnergySet V₂ f) ⟨v₂, hv₂, hv0, rfl⟩

/-- When `V₂` is finite-dimensional and nontrivial and `f` is strictly positive on `V₂`, the
explicit-subspace Rayleigh quotient supremum `explicitEnergySup f V₂` is strictly positive. -/
theorem explicitEnergySup_pos {V₂ : Submodule ℝ H} [FiniteDimensional ℝ V₂] [Nontrivial V₂]
    {f : H →ₗ[ℝ] H} (hpos₂ : IsStrictlyPositiveOn V₂ f) :
    0 < explicitEnergySup f V₂ := by
  obtain ⟨u, hu0⟩ := exists_ne (0 : V₂)
  have hv0 : (u : H) ≠ 0 := Subtype.coe_ne_coe.mpr hu0
  have hfv : 0 < ⟪f (u : H), (u : H)⟫_ℝ := (isStrictlyPositiveOn_iff V₂ f).mp hpos₂ (u : H) u.2 hv0
  have hnum_pos : 0 < energySeminorm f (u : H) ^ 2 := by
    rw [sq_energySeminorm hfv.le]; exact hfv
  rw [explicitEnergySup_def]
  exact lt_of_lt_of_le (div_pos hnum_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv0)))
    (le_csSup (bddAbove_explicitEnergySet V₂ f) ⟨(u : H), u.2, hv0, rfl⟩)

/-- When `0 < explicitEnergySup f V₂`, the inverse CFL inequality
`Δt ≤ (1 - γ) * (explicitEnergySup f V₂)⁻¹` is equivalent to the division-free inequality
`Δt * explicitEnergySup f V₂ ≤ 1 - γ`. -/
theorem cfl_le_inv_iff_mul_le {V₁ V₂ : Submodule ℝ H} {f : H →ₗ[ℝ] H} {Δt : ℝ}
    (hsup : 0 < explicitEnergySup f V₂) :
    Δt ≤ (1 - V₁.strengthenedCauchySchwarzConst V₂) * (explicitEnergySup f V₂)⁻¹ ↔
      Δt * explicitEnergySup f V₂ ≤ 1 - V₁.strengthenedCauchySchwarzConst V₂ := by
  rw [← div_eq_mul_inv, le_div_iff₀ hsup]

/-- Corollary of `cfl_le_inv_iff_mul_le` when `V₂` is finite-dimensional and nontrivial and `f`
is strictly positive on `V₂`. -/
theorem cfl_le_inv_iff_mul_le_of_isStrictlyPositiveOn {V₁ V₂ : Submodule ℝ H}
    [FiniteDimensional ℝ V₂] [Nontrivial V₂] {f : H →ₗ[ℝ] H}
    (hpos₂ : IsStrictlyPositiveOn V₂ f) {Δt : ℝ} :
    Δt ≤ (1 - V₁.strengthenedCauchySchwarzConst V₂) * (explicitEnergySup f V₂)⁻¹ ↔
      Δt * explicitEnergySup f V₂ ≤ 1 - V₁.strengthenedCauchySchwarzConst V₂ :=
  cfl_le_inv_iff_mul_le (explicitEnergySup_pos hpos₂)

end EnergyRatioAPI

/-! ### 2. Difference Trajectories and Step-1 Backward Euler Stability -/

section StepOneStability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {V₁ V₂ : Submodule ℝ H} [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂]

/-- First-component difference `r_1^n = u_{1, g_1}^n - u_{1, g_2}^n ∈ V₁` between two partially
explicit trajectories sharing the same initial condition. -/
noncomputable def peDiff₁ (hdisj : V₁ ⊓ V₂ = ⊥) (f : H →ₗ[ℝ] H)
    (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ) {Δt : ℝ} (hΔt : 0 < Δt)
    (u₁_init u₂_init : H) (g₁ g₂ : ℕ → H) (n : ℕ) : H :=
  (peTrajectory hdisj f hf hΔt u₁_init u₂_init g₁ n).1 -
    (peTrajectory hdisj f hf hΔt u₁_init u₂_init g₂ n).1

theorem peDiff₁_def (hdisj : V₁ ⊓ V₂ = ⊥) (f : H →ₗ[ℝ] H)
    (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ) {Δt : ℝ} (hΔt : 0 < Δt)
    (u₁_init u₂_init : H) (g₁ g₂ : ℕ → H) :
    peDiff₁ hdisj f hf hΔt u₁_init u₂_init g₁ g₂ = fun n ↦
      (peTrajectory hdisj f hf hΔt u₁_init u₂_init g₁ n).1 -
        (peTrajectory hdisj f hf hΔt u₁_init u₂_init g₂ n).1 := by
  rfl

@[simp, grind =]
theorem peDiff₁_apply (hdisj : V₁ ⊓ V₂ = ⊥) (f : H →ₗ[ℝ] H)
    (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ) {Δt : ℝ} (hΔt : 0 < Δt)
    (u₁_init u₂_init : H) (g₁ g₂ : ℕ → H) (n : ℕ) :
    peDiff₁ hdisj f hf hΔt u₁_init u₂_init g₁ g₂ n =
      (peTrajectory hdisj f hf hΔt u₁_init u₂_init g₁ n).1 -
        (peTrajectory hdisj f hf hΔt u₁_init u₂_init g₂ n).1 := by
  rfl

theorem peDiff₁_zero (hdisj : V₁ ⊓ V₂ = ⊥) (f : H →ₗ[ℝ] H)
    (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ) {Δt : ℝ} (hΔt : 0 < Δt)
    (u₁_init u₂_init : H) (g₁ g₂ : ℕ → H) :
    peDiff₁ hdisj f hf hΔt u₁_init u₂_init g₁ g₂ 0 = 0 := by
  simp [peDiff₁_apply]

theorem peDiff₁_mem (hdisj : V₁ ⊓ V₂ = ⊥) (f : H →ₗ[ℝ] H)
    (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ) {Δt : ℝ} (hΔt : 0 < Δt)
    (u₁_init u₂_init : H) (g₁ g₂ : ℕ → H) (n : ℕ) :
    peDiff₁ hdisj f hf hΔt u₁_init u₂_init g₁ g₂ n ∈ V₁ := by
  cases n with
  | zero => rw [peDiff₁_zero]; exact V₁.zero_mem
  | succ m =>
      exact V₁.sub_mem
        (peTrajectory_fst_mem hdisj f hf hΔt u₁_init u₂_init g₁ (Nat.succ_pos m))
        (peTrajectory_fst_mem hdisj f hf hΔt u₁_init u₂_init g₂ (Nat.succ_pos m))

/-- Second-component difference `r_2^n = u_{2, g_1}^n - u_{2, g_2}^n ∈ V₂` between two partially
explicit trajectories sharing the same initial condition. -/
noncomputable def peDiff₂ (hdisj : V₁ ⊓ V₂ = ⊥) (f : H →ₗ[ℝ] H)
    (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ) {Δt : ℝ} (hΔt : 0 < Δt)
    (u₁_init u₂_init : H) (g₁ g₂ : ℕ → H) (n : ℕ) : H :=
  (peTrajectory hdisj f hf hΔt u₁_init u₂_init g₁ n).2 -
    (peTrajectory hdisj f hf hΔt u₁_init u₂_init g₂ n).2

theorem peDiff₂_def (hdisj : V₁ ⊓ V₂ = ⊥) (f : H →ₗ[ℝ] H)
    (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ) {Δt : ℝ} (hΔt : 0 < Δt)
    (u₁_init u₂_init : H) (g₁ g₂ : ℕ → H) :
    peDiff₂ hdisj f hf hΔt u₁_init u₂_init g₁ g₂ = fun n ↦
      (peTrajectory hdisj f hf hΔt u₁_init u₂_init g₁ n).2 -
        (peTrajectory hdisj f hf hΔt u₁_init u₂_init g₂ n).2 := by
  rfl

@[simp, grind =]
theorem peDiff₂_apply (hdisj : V₁ ⊓ V₂ = ⊥) (f : H →ₗ[ℝ] H)
    (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ) {Δt : ℝ} (hΔt : 0 < Δt)
    (u₁_init u₂_init : H) (g₁ g₂ : ℕ → H) (n : ℕ) :
    peDiff₂ hdisj f hf hΔt u₁_init u₂_init g₁ g₂ n =
      (peTrajectory hdisj f hf hΔt u₁_init u₂_init g₁ n).2 -
        (peTrajectory hdisj f hf hΔt u₁_init u₂_init g₂ n).2 := by
  rfl

theorem peDiff₂_zero (hdisj : V₁ ⊓ V₂ = ⊥) (f : H →ₗ[ℝ] H)
    (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ) {Δt : ℝ} (hΔt : 0 < Δt)
    (u₁_init u₂_init : H) (g₁ g₂ : ℕ → H) :
    peDiff₂ hdisj f hf hΔt u₁_init u₂_init g₁ g₂ 0 = 0 := by
  simp [peDiff₂_apply]

theorem peDiff₂_mem (hdisj : V₁ ⊓ V₂ = ⊥) (f : H →ₗ[ℝ] H)
    (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ) {Δt : ℝ} (hΔt : 0 < Δt)
    (u₁_init u₂_init : H) (g₁ g₂ : ℕ → H) (n : ℕ) :
    peDiff₂ hdisj f hf hΔt u₁_init u₂_init g₁ g₂ n ∈ V₂ := by
  cases n with
  | zero => rw [peDiff₂_zero]; exact V₂.zero_mem
  | succ m =>
      exact V₂.sub_mem
        (peTrajectory_snd_mem hdisj f hf hΔt u₁_init u₂_init g₁ (Nat.succ_pos m))
        (peTrajectory_snd_mem hdisj f hf hΔt u₁_init u₂_init g₂ (Nat.succ_pos m))

/-- Total difference `r^n = r_1^n + r_2^n ∈ V₁ ⊔ V₂` between two partially explicit trajectories
sharing the same initial condition. -/
noncomputable def peDiffTotal (hdisj : V₁ ⊓ V₂ = ⊥) (f : H →ₗ[ℝ] H)
    (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ) {Δt : ℝ} (hΔt : 0 < Δt)
    (u₁_init u₂_init : H) (g₁ g₂ : ℕ → H) (n : ℕ) : H :=
  peDiff₁ hdisj f hf hΔt u₁_init u₂_init g₁ g₂ n +
    peDiff₂ hdisj f hf hΔt u₁_init u₂_init g₁ g₂ n

theorem peDiffTotal_def (hdisj : V₁ ⊓ V₂ = ⊥) (f : H →ₗ[ℝ] H)
    (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ) {Δt : ℝ} (hΔt : 0 < Δt)
    (u₁_init u₂_init : H) (g₁ g₂ : ℕ → H) :
    peDiffTotal hdisj f hf hΔt u₁_init u₂_init g₁ g₂ = fun n ↦
      peDiff₁ hdisj f hf hΔt u₁_init u₂_init g₁ g₂ n +
        peDiff₂ hdisj f hf hΔt u₁_init u₂_init g₁ g₂ n := by
  rfl

@[simp, grind =]
theorem peDiffTotal_apply (hdisj : V₁ ⊓ V₂ = ⊥) (f : H →ₗ[ℝ] H)
    (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ) {Δt : ℝ} (hΔt : 0 < Δt)
    (u₁_init u₂_init : H) (g₁ g₂ : ℕ → H) (n : ℕ) :
    peDiffTotal hdisj f hf hΔt u₁_init u₂_init g₁ g₂ n =
      peDiff₁ hdisj f hf hΔt u₁_init u₂_init g₁ g₂ n +
        peDiff₂ hdisj f hf hΔt u₁_init u₂_init g₁ g₂ n := by
  rfl

theorem peDiffTotal_zero (hdisj : V₁ ⊓ V₂ = ⊥) (f : H →ₗ[ℝ] H)
    (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ) {Δt : ℝ} (hΔt : 0 < Δt)
    (u₁_init u₂_init : H) (g₁ g₂ : ℕ → H) :
    peDiffTotal hdisj f hf hΔt u₁_init u₂_init g₁ g₂ 0 = 0 := by
  simp [peDiffTotal_apply]

theorem peDiffTotal_mem (hdisj : V₁ ⊓ V₂ = ⊥) (f : H →ₗ[ℝ] H)
    (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ) {Δt : ℝ} (hΔt : 0 < Δt)
    (u₁_init u₂_init : H) (g₁ g₂ : ℕ → H) (n : ℕ) :
    peDiffTotal hdisj f hf hΔt u₁_init u₂_init g₁ g₂ n ∈ V₁ ⊔ V₂ :=
  Submodule.add_mem_sup
    (peDiff₁_mem hdisj f hf hΔt u₁_init u₂_init g₁ g₂ n)
    (peDiff₂_mem hdisj f hf hΔt u₁_init u₂_init g₁ g₂ n)

/-- **Step-1 Total Stability Bound**: at `n = 1` (computed via Backward Euler on `V₁ ⊔ V₂`),
`(1 / (2 * Δt)) * ‖r^1‖² + ‖r^1‖_a² ≤ (Δt / 2) * ‖g₁ 1 - g₂ 1‖²`. -/
theorem peDiff_step_one_total_bound (hdisj : V₁ ⊓ V₂ = ⊥) (f : H →ₗ[ℝ] H)
    (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ) {Δt : ℝ} (hΔt : 0 < Δt)
    (u₁_init u₂_init : H) (g₁ g₂ : ℕ → H) :
    let r := peDiffTotal hdisj f hf hΔt u₁_init u₂_init g₁ g₂
    (1 / (2 * Δt)) * ‖r 1‖ ^ 2 + energySeminorm f (r 1) ^ 2 ≤
      (Δt / 2) * ‖g₁ 1 - g₂ 1‖ ^ 2 := by
  intro r
  have hbe₁ := peTrajectory_one_spec hdisj f hf hΔt u₁_init u₂_init g₁
  have hbe₂ := peTrajectory_one_spec hdisj f hf hΔt u₁_init u₂_init g₂
  have hr1_mem : r 1 ∈ V₁ ⊔ V₂ := peDiffTotal_mem hdisj f hf hΔt u₁_init u₂_init g₁ g₂ 1
  have hr1_eq : r 1 =
      ((peTrajectory hdisj f hf hΔt u₁_init u₂_init g₁ 1).1 +
        (peTrajectory hdisj f hf hΔt u₁_init u₂_init g₁ 1).2) -
      ((peTrajectory hdisj f hf hΔt u₁_init u₂_init g₂ 1).1 +
        (peTrajectory hdisj f hf hΔt u₁_init u₂_init g₂ 1).2) := by
    simp only [r, peDiffTotal_apply, peDiff₁_apply, peDiff₂_apply]; abel
  have heq₁ := ((isBackwardEulerStep_iff _ _ _ _ _ _).mp hbe₁.2.2).2 (r 1) hr1_mem
  have heq₂ := ((isBackwardEulerStep_iff _ _ _ _ _ _).mp hbe₂.2.2).2 (r 1) hr1_mem
  have hsub : Δt⁻¹ * ⟪r 1, r 1⟫_ℝ + ⟪f (r 1), r 1⟫_ℝ = ⟪g₁ 1 - g₂ 1, r 1⟫_ℝ := by
    have hdiff := congrArg₂ (· - ·) heq₁ heq₂
    have hrearr : ∀ a b c d : ℝ, (a + b) - (c + d) = (a - c) + (b - d) := fun _ _ _ _ ↦ by ring
    rw [hrearr] at hdiff
    have hstep_diff :
        Δt⁻¹ • (((peTrajectory hdisj f hf hΔt u₁_init u₂_init g₁ 1).1 +
          (peTrajectory hdisj f hf hΔt u₁_init u₂_init g₁ 1).2) - (u₁_init + u₂_init)) -
        Δt⁻¹ • (((peTrajectory hdisj f hf hΔt u₁_init u₂_init g₂ 1).1 +
          (peTrajectory hdisj f hf hΔt u₁_init u₂_init g₂ 1).2) - (u₁_init + u₂_init)) =
        Δt⁻¹ • r 1 := by
      rw [← smul_sub, sub_sub_sub_cancel_right, ← hr1_eq]
    rw [← inner_sub_left, ← inner_sub_left, ← inner_sub_left, hstep_diff, ← map_sub, ← hr1_eq,
      real_inner_smul_left] at hdiff
    exact hdiff
  have hcs : ⟪g₁ 1 - g₂ 1, r 1⟫_ℝ ≤
      (Δt / 2) * ‖g₁ 1 - g₂ 1‖ ^ 2 + (1 / (2 * Δt)) * ‖r 1‖ ^ 2 := by
    have hmul : 2 * Δt * (‖g₁ 1 - g₂ 1‖ * ‖r 1‖) ≤
        Δt ^ 2 * ‖g₁ 1 - g₂ 1‖ ^ 2 + ‖r 1‖ ^ 2 := by
      nlinarith [sq_nonneg (Δt * ‖g₁ 1 - g₂ 1‖ - ‖r 1‖)]
    have h2Δt : 0 < 2 * Δt := by positivity
    have hdiv : ‖g₁ 1 - g₂ 1‖ * ‖r 1‖ ≤
        (Δt / 2) * ‖g₁ 1 - g₂ 1‖ ^ 2 + (1 / (2 * Δt)) * ‖r 1‖ ^ 2 := by
      calc
        ‖g₁ 1 - g₂ 1‖ * ‖r 1‖ = (2 * Δt * (‖g₁ 1 - g₂ 1‖ * ‖r 1‖)) / (2 * Δt) := by
          field_simp [hΔt.ne']
        _ ≤ (Δt ^ 2 * ‖g₁ 1 - g₂ 1‖ ^ 2 + ‖r 1‖ ^ 2) / (2 * Δt) :=
          div_le_div_of_nonneg_right hmul h2Δt.le
        _ = (Δt / 2) * ‖g₁ 1 - g₂ 1‖ ^ 2 + (1 / (2 * Δt)) * ‖r 1‖ ^ 2 := by
          field_simp [hΔt.ne']
    exact (real_inner_le_norm (g₁ 1 - g₂ 1) (r 1)).trans hdiv
  rw [real_inner_self_eq_norm_sq, ← sq_energySeminorm (hf (r 1) hr1_mem)] at hsub
  have hinv_eq : Δt⁻¹ * ‖r 1‖ ^ 2 - (1 / (2 * Δt)) * ‖r 1‖ ^ 2 = (1 / (2 * Δt)) * ‖r 1‖ ^ 2 := by
    field_simp [hΔt.ne']; ring
  linarith

/-- **Step-1 Component Stability Bound**: combining `peDiff_step_one_total_bound` with the
strengthened Cauchy–Schwarz coercivity bound yields
`((1 - γ) / (2 * Δt)) * (‖r_1^1‖² + ‖r_2^1‖²) + ‖r^1‖_a² ≤ (Δt / 2) * ‖g₁ 1 - g₂ 1‖²`. -/
theorem peDiff_step_one_stability (hdisj : V₁ ⊓ V₂ = ⊥) (f : H →ₗ[ℝ] H)
    (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ) {Δt : ℝ} (hΔt : 0 < Δt)
    (u₁_init u₂_init : H) (g₁ g₂ : ℕ → H) :
    let γ := V₁.strengthenedCauchySchwarzConst V₂
    let r₁ := peDiff₁ hdisj f hf hΔt u₁_init u₂_init g₁ g₂
    let r₂ := peDiff₂ hdisj f hf hΔt u₁_init u₂_init g₁ g₂
    let r := peDiffTotal hdisj f hf hΔt u₁_init u₂_init g₁ g₂
    ((1 - γ) / (2 * Δt)) * (‖r₁ 1‖ ^ 2 + ‖r₂ 1‖ ^ 2) + energySeminorm f (r 1) ^ 2 ≤
      (Δt / 2) * ‖g₁ 1 - g₂ 1‖ ^ 2 := by
  intro γ r₁ r₂ r
  have htot := peDiff_step_one_total_bound hdisj f hf hΔt u₁_init u₂_init g₁ g₂
  have hscs : (1 - γ) * (‖r₁ 1‖ ^ 2 + ‖r₂ 1‖ ^ 2) ≤ ‖r 1‖ ^ 2 :=
    V₁.one_sub_strengthenedCauchySchwarzConst_mul_le_norm_add_sq V₂
      (peDiff₁_mem hdisj f hf hΔt u₁_init u₂_init g₁ g₂ 1)
      (peDiff₂_mem hdisj f hf hΔt u₁_init u₂_init g₁ g₂ 1)
  have hscaled : ((1 - γ) / (2 * Δt)) * (‖r₁ 1‖ ^ 2 + ‖r₂ 1‖ ^ 2) ≤
      (1 / (2 * Δt)) * ‖r 1‖ ^ 2 := by
    calc
      ((1 - γ) / (2 * Δt)) * (‖r₁ 1‖ ^ 2 + ‖r₂ 1‖ ^ 2) =
          ((1 - γ) * (‖r₁ 1‖ ^ 2 + ‖r₂ 1‖ ^ 2)) / (2 * Δt) := by ring
      _ ≤ ‖r 1‖ ^ 2 / (2 * Δt) := div_le_div_of_nonneg_right hscs (by positivity)
      _ = (1 / (2 * Δt)) * ‖r 1‖ ^ 2 := by ring
  linarith

end StepOneStability

/-! ### 3. Partially Explicit Energy Identity, One-Step Estimate, and Telescoped Bounds -/

section TelescopedStability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {V₁ V₂ : Submodule ℝ H} [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂]

/-- **Partially Explicit Difference Energy Identity**: for every `n ≥ 1`, testing the subtracted
coupled step equations with `r_1^{n+1} - r_1^n ∈ V₁` and `r_2^{n+1} - r_2^n ∈ V₂` and summing
produces the kinetic, cross-coupling, and bilinear energy identity. -/
theorem peDiff_energy_identity (hdisj : V₁ ⊓ V₂ = ⊥) (f : H →ₗ[ℝ] H)
    (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ) {Δt : ℝ} (hΔt : 0 < Δt)
    (u₁_init u₂_init : H) (g₁ g₂ : ℕ → H) {n : ℕ} (hn : 1 ≤ n) :
    let r₁ := peDiff₁ hdisj f hf hΔt u₁_init u₂_init g₁ g₂
    let r₂ := peDiff₂ hdisj f hf hΔt u₁_init u₂_init g₁ g₂
    let r := peDiffTotal hdisj f hf hΔt u₁_init u₂_init g₁ g₂
    Δt⁻¹ * (‖r₁ (n + 1) - r₁ n‖ ^ 2 + ‖r₂ (n + 1) - r₂ n‖ ^ 2) +
      Δt⁻¹ * (⟪r₁ (n + 1) - r₁ n, r₂ n - r₂ (n - 1)⟫_ℝ +
        ⟪r₂ (n + 1) - r₂ n, r₁ n - r₁ (n - 1)⟫_ℝ) +
      ⟪f (r₁ (n + 1) + r₂ n), r (n + 1) - r n⟫_ℝ =
      ⟪g₁ n - g₂ n, r (n + 1) - r n⟫_ℝ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  intro r₁ r₂ r
  have hpe₁ := (isPartiallyExplicitStep_iff _ _ _ _ _ _ _ _ _ _ _).mp
    (peTrajectory_succ_succ_spec hdisj f hf hΔt u₁_init u₂_init g₁ m)
  have hpe₂ := (isPartiallyExplicitStep_iff _ _ _ _ _ _ _ _ _ _ _).mp
    (peTrajectory_succ_succ_spec hdisj f hf hΔt u₁_init u₂_init g₂ m)
  have hv₁_mem : r₁ (m + 2) - r₁ (m + 1) ∈ V₁ :=
    V₁.sub_mem (peDiff₁_mem hdisj f hf hΔt u₁_init u₂_init g₁ g₂ (m + 2))
      (peDiff₁_mem hdisj f hf hΔt u₁_init u₂_init g₁ g₂ (m + 1))
  have hv₂_mem : r₂ (m + 2) - r₂ (m + 1) ∈ V₂ :=
    V₂.sub_mem (peDiff₂_mem hdisj f hf hΔt u₁_init u₂_init g₁ g₂ (m + 2))
      (peDiff₂_mem hdisj f hf hΔt u₁_init u₂_init g₁ g₂ (m + 1))
  have heq₁_sub := congrArg₂ (· - ·)
    (hpe₁.2.2.1 (r₁ (m + 2) - r₁ (m + 1)) hv₁_mem)
    (hpe₂.2.2.1 (r₁ (m + 2) - r₁ (m + 1)) hv₁_mem)
  have heq₂_sub := congrArg₂ (· - ·)
    (hpe₁.2.2.2 (r₂ (m + 2) - r₂ (m + 1)) hv₂_mem)
    (hpe₂.2.2.2 (r₂ (m + 2) - r₂ (m + 1)) hv₂_mem)
  have hrearr : ∀ a b c d : ℝ, (a + b) - (c + d) = (a - c) + (b - d) := fun _ _ _ _ ↦ by ring
  have hkin₁ :
      (Δt⁻¹ • ((peTrajectory hdisj f hf hΔt u₁_init u₂_init g₁ (m + 2)).1 -
        (peTrajectory hdisj f hf hΔt u₁_init u₂_init g₁ (m + 1)).1) +
        Δt⁻¹ • ((peTrajectory hdisj f hf hΔt u₁_init u₂_init g₁ (m + 1)).2 -
          (peTrajectory hdisj f hf hΔt u₁_init u₂_init g₁ m).2)) -
      (Δt⁻¹ • ((peTrajectory hdisj f hf hΔt u₁_init u₂_init g₂ (m + 2)).1 -
        (peTrajectory hdisj f hf hΔt u₁_init u₂_init g₂ (m + 1)).1) +
        Δt⁻¹ • ((peTrajectory hdisj f hf hΔt u₁_init u₂_init g₂ (m + 1)).2 -
          (peTrajectory hdisj f hf hΔt u₁_init u₂_init g₂ m).2)) =
      Δt⁻¹ • (r₁ (m + 2) - r₁ (m + 1)) + Δt⁻¹ • (r₂ (m + 1) - r₂ m) := by
    simp only [r₁, r₂, peDiff₁_apply, peDiff₂_apply, smul_sub]; abel_nf
  have hkin₂ :
      (Δt⁻¹ • ((peTrajectory hdisj f hf hΔt u₁_init u₂_init g₁ (m + 1)).1 -
        (peTrajectory hdisj f hf hΔt u₁_init u₂_init g₁ m).1) +
        Δt⁻¹ • ((peTrajectory hdisj f hf hΔt u₁_init u₂_init g₁ (m + 2)).2 -
          (peTrajectory hdisj f hf hΔt u₁_init u₂_init g₁ (m + 1)).2)) -
      (Δt⁻¹ • ((peTrajectory hdisj f hf hΔt u₁_init u₂_init g₂ (m + 1)).1 -
        (peTrajectory hdisj f hf hΔt u₁_init u₂_init g₂ m).1) +
        Δt⁻¹ • ((peTrajectory hdisj f hf hΔt u₁_init u₂_init g₂ (m + 2)).2 -
          (peTrajectory hdisj f hf hΔt u₁_init u₂_init g₂ (m + 1)).2)) =
      Δt⁻¹ • (r₁ (m + 1) - r₁ m) + Δt⁻¹ • (r₂ (m + 2) - r₂ (m + 1)) := by
    simp only [r₁, r₂, peDiff₁_apply, peDiff₂_apply, smul_sub]; abel_nf
  have harg :
      ((peTrajectory hdisj f hf hΔt u₁_init u₂_init g₁ (m + 2)).1 +
        (peTrajectory hdisj f hf hΔt u₁_init u₂_init g₁ (m + 1)).2) -
      ((peTrajectory hdisj f hf hΔt u₁_init u₂_init g₂ (m + 2)).1 +
        (peTrajectory hdisj f hf hΔt u₁_init u₂_init g₂ (m + 1)).2) =
      r₁ (m + 2) + r₂ (m + 1) := by
    simp only [r₁, r₂, peDiff₁_apply, peDiff₂_apply]; abel
  rw [hrearr, ← inner_sub_left, ← inner_sub_left, ← inner_sub_left, hkin₁, ← map_sub, harg]
    at heq₁_sub
  rw [hrearr, ← inner_sub_left, ← inner_sub_left, ← inner_sub_left, hkin₂, ← map_sub, harg]
    at heq₂_sub
  have hsum := congrArg₂ (· + ·) heq₁_sub heq₂_sub
  have hr_diff : r (m + 2) - r (m + 1) =
      (r₁ (m + 2) - r₁ (m + 1)) + (r₂ (m + 2) - r₂ (m + 1)) := by
    simp only [r, peDiffTotal_apply]; abel
  change Δt⁻¹ * (‖r₁ (m + 2) - r₁ (m + 1)‖ ^ 2 + ‖r₂ (m + 2) - r₂ (m + 1)‖ ^ 2) +
      Δt⁻¹ * (⟪r₁ (m + 2) - r₁ (m + 1), r₂ (m + 1) - r₂ m⟫_ℝ +
        ⟪r₂ (m + 2) - r₂ (m + 1), r₁ (m + 1) - r₁ m⟫_ℝ) +
      ⟪f (r₁ (m + 2) + r₂ (m + 1)), r (m + 2) - r (m + 1)⟫_ℝ =
    ⟪g₁ (m + 1) - g₂ (m + 1), r (m + 2) - r (m + 1)⟫_ℝ
  rw [hr_diff, inner_add_right, inner_add_right]
  simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hsum
  have hcomm₁ : ⟪r₂ (m + 1) - r₂ m, r₁ (m + 2) - r₁ (m + 1)⟫_ℝ =
      ⟪r₁ (m + 2) - r₁ (m + 1), r₂ (m + 1) - r₂ m⟫_ℝ := real_inner_comm _ _
  have hcomm₂ : ⟪r₁ (m + 1) - r₁ m, r₂ (m + 2) - r₂ (m + 1)⟫_ℝ =
      ⟪r₂ (m + 2) - r₂ (m + 1), r₁ (m + 1) - r₁ m⟫_ℝ := real_inner_comm _ _
  rw [hcomm₁, hcomm₂] at hsum
  rw [← hsum]
  ring

/-- **Kinetic Cross-Term Lower Bound**: strengthened Cauchy–Schwarz bounds the off-diagonal
kinetic inner products in `peDiff_energy_identity` by
`(γ / (2 * Δt) + (1 - γ) / Δt) * (‖r_1^{n+1} - r_1^n‖² + ‖r_2^{n+1} - r_2^n‖²) -`
`(γ / (2 * Δt)) * (‖r_1^n - r_1^{n-1}‖² + ‖r_2^n - r_2^{n-1}‖²)`. -/
theorem peDiff_kinetic_cross_bound (hdisj : V₁ ⊓ V₂ = ⊥) (f : H →ₗ[ℝ] H)
    (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ) {Δt : ℝ} (hΔt : 0 < Δt)
    (u₁_init u₂_init : H) (g₁ g₂ : ℕ → H) (n : ℕ) :
    let γ := V₁.strengthenedCauchySchwarzConst V₂
    let r₁ := peDiff₁ hdisj f hf hΔt u₁_init u₂_init g₁ g₂
    let r₂ := peDiff₂ hdisj f hf hΔt u₁_init u₂_init g₁ g₂
    (γ / (2 * Δt) + (1 - γ) / Δt) * (‖r₁ (n + 1) - r₁ n‖ ^ 2 + ‖r₂ (n + 1) - r₂ n‖ ^ 2) -
      (γ / (2 * Δt)) * (‖r₁ n - r₁ (n - 1)‖ ^ 2 + ‖r₂ n - r₂ (n - 1)‖ ^ 2) ≤
      Δt⁻¹ * (‖r₁ (n + 1) - r₁ n‖ ^ 2 + ‖r₂ (n + 1) - r₂ n‖ ^ 2) +
        Δt⁻¹ * (⟪r₁ (n + 1) - r₁ n, r₂ n - r₂ (n - 1)⟫_ℝ +
          ⟪r₂ (n + 1) - r₂ n, r₁ n - r₁ (n - 1)⟫_ℝ) := by
  intro γ r₁ r₂
  have hγ0 : 0 ≤ γ := V₁.strengthenedCauchySchwarzConst_nonneg V₂
  have hcs₁ : |⟪r₁ (n + 1) - r₁ n, r₂ n - r₂ (n - 1)⟫_ℝ| ≤
      γ * ‖r₁ (n + 1) - r₁ n‖ * ‖r₂ n - r₂ (n - 1)‖ :=
    V₁.abs_inner_le_strengthenedCauchySchwarzConst_mul V₂
      (V₁.sub_mem (peDiff₁_mem hdisj f hf hΔt u₁_init u₂_init g₁ g₂ (n + 1))
        (peDiff₁_mem hdisj f hf hΔt u₁_init u₂_init g₁ g₂ n))
      (V₂.sub_mem (peDiff₂_mem hdisj f hf hΔt u₁_init u₂_init g₁ g₂ n)
        (peDiff₂_mem hdisj f hf hΔt u₁_init u₂_init g₁ g₂ (n - 1)))
  have hcs₂ : |⟪r₂ (n + 1) - r₂ n, r₁ n - r₁ (n - 1)⟫_ℝ| ≤
      γ * ‖r₂ (n + 1) - r₂ n‖ * ‖r₁ n - r₁ (n - 1)‖ := by
    have hcomm : V₂.strengthenedCauchySchwarzConst V₁ = γ :=
      Submodule.strengthenedCauchySchwarzConst_comm V₂ V₁
    rw [← hcomm]
    exact V₂.abs_inner_le_strengthenedCauchySchwarzConst_mul V₁
      (V₂.sub_mem (peDiff₂_mem hdisj f hf hΔt u₁_init u₂_init g₁ g₂ (n + 1))
        (peDiff₂_mem hdisj f hf hΔt u₁_init u₂_init g₁ g₂ n))
      (V₁.sub_mem (peDiff₁_mem hdisj f hf hΔt u₁_init u₂_init g₁ g₂ n)
        (peDiff₁_mem hdisj f hf hΔt u₁_init u₂_init g₁ g₂ (n - 1)))
  have hamgm₁ : 2 * ‖r₁ (n + 1) - r₁ n‖ * ‖r₂ n - r₂ (n - 1)‖ ≤
      ‖r₁ (n + 1) - r₁ n‖ ^ 2 + ‖r₂ n - r₂ (n - 1)‖ ^ 2 := by
    nlinarith [sq_nonneg (‖r₁ (n + 1) - r₁ n‖ - ‖r₂ n - r₂ (n - 1)‖)]
  have hamgm₂ : 2 * ‖r₂ (n + 1) - r₂ n‖ * ‖r₁ n - r₁ (n - 1)‖ ≤
      ‖r₂ (n + 1) - r₂ n‖ ^ 2 + ‖r₁ n - r₁ (n - 1)‖ ^ 2 := by
    nlinarith [sq_nonneg (‖r₂ (n + 1) - r₂ n‖ - ‖r₁ n - r₁ (n - 1)‖)]
  have hcross_sum :
      -(⟪r₁ (n + 1) - r₁ n, r₂ n - r₂ (n - 1)⟫_ℝ +
        ⟪r₂ (n + 1) - r₂ n, r₁ n - r₁ (n - 1)⟫_ℝ) ≤
      (γ / 2) * (‖r₁ (n + 1) - r₁ n‖ ^ 2 + ‖r₂ (n + 1) - r₂ n‖ ^ 2) +
        (γ / 2) * (‖r₁ n - r₁ (n - 1)‖ ^ 2 + ‖r₂ n - r₂ (n - 1)‖ ^ 2) := by
    have hneg₁ := neg_le_abs ⟪r₁ (n + 1) - r₁ n, r₂ n - r₂ (n - 1)⟫_ℝ
    have hneg₂ := neg_le_abs ⟪r₂ (n + 1) - r₂ n, r₁ n - r₁ (n - 1)⟫_ℝ
    nlinarith
  have hscaled := mul_le_mul_of_nonneg_left hcross_sum (inv_pos.mpr hΔt).le
  have halg₁ : γ / (2 * Δt) + (1 - γ) / Δt = Δt⁻¹ - Δt⁻¹ * (γ / 2) := by
    field_simp [hΔt.ne']; ring
  have halg₂ : γ / (2 * Δt) = Δt⁻¹ * (γ / 2) := by field_simp [hΔt.ne']
  rw [halg₁, halg₂]; linarith

/-- **Symmetric Energy Polarization Lower Bound**: when `f` is symmetric and nonnegative on
`V₁ ⊔ V₂`,
`(1 / 2) * (‖r^{n+1}‖_a² - ‖r^n‖_a²) - (1 / 2) * ‖r_2^{n+1} - r_2^n‖_a² ≤`
`⟪f (r_1^{n+1} + r_2^n), r^{n+1} - r^n⟫_ℝ`. -/
theorem peDiff_energy_polarization_bound (hdisj : V₁ ⊓ V₂ = ⊥) {f : H →ₗ[ℝ] H}
    (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ)
    (hsym : ∀ u ∈ V₁ ⊔ V₂, ∀ v ∈ V₁ ⊔ V₂, ⟪f u, v⟫_ℝ = ⟪f v, u⟫_ℝ)
    {Δt : ℝ} (hΔt : 0 < Δt) (u₁_init u₂_init : H) (g₁ g₂ : ℕ → H) (n : ℕ) :
    let r₁ := peDiff₁ hdisj f hf hΔt u₁_init u₂_init g₁ g₂
    let r₂ := peDiff₂ hdisj f hf hΔt u₁_init u₂_init g₁ g₂
    let r := peDiffTotal hdisj f hf hΔt u₁_init u₂_init g₁ g₂
    (1 / 2 : ℝ) * (energySeminorm f (r (n + 1)) ^ 2 - energySeminorm f (r n) ^ 2) -
      (1 / 2 : ℝ) * energySeminorm f (r₂ (n + 1) - r₂ n) ^ 2 ≤
      ⟪f (r₁ (n + 1) + r₂ n), r (n + 1) - r n⟫_ℝ := by
  intro r₁ r₂ r
  set a := r (n + 1)
  set b := r n
  set d₂ := r₂ (n + 1) - r₂ n
  have ha_mem : a ∈ V₁ ⊔ V₂ := peDiffTotal_mem hdisj f hf hΔt u₁_init u₂_init g₁ g₂ (n + 1)
  have hb_mem : b ∈ V₁ ⊔ V₂ := peDiffTotal_mem hdisj f hf hΔt u₁_init u₂_init g₁ g₂ n
  have hd₂_mem : d₂ ∈ V₁ ⊔ V₂ := Submodule.mem_sup_right
    (V₂.sub_mem (peDiff₂_mem hdisj f hf hΔt u₁_init u₂_init g₁ g₂ (n + 1))
      (peDiff₂_mem hdisj f hf hΔt u₁_init u₂_init g₁ g₂ n))
  have hsplit : r₁ (n + 1) + r₂ n = a - d₂ := by simp only [a, d₂, r, peDiffTotal_apply]; abel
  have hsym_ab : ⟪f b, a⟫_ℝ = ⟪f a, b⟫_ℝ := hsym b hb_mem a ha_mem
  have hsym_ad₂ : ⟪f a, d₂⟫_ℝ = ⟪f d₂, a⟫_ℝ := hsym a ha_mem d₂ hd₂_mem
  have hsym_bd₂ : ⟪f b, d₂⟫_ℝ = ⟪f d₂, b⟫_ℝ := hsym b hb_mem d₂ hd₂_mem
  have hbilin_pol : ⟪f a, a - b⟫_ℝ =
      (1 / 2 : ℝ) * (⟪f a, a⟫_ℝ + ⟪f (a - b), a - b⟫_ℝ - ⟪f b, b⟫_ℝ) := by
    simp only [map_sub, inner_sub_left, inner_sub_right]; linarith
  have hbilin_cs : ⟪f d₂, a - b⟫_ℝ ≤
      (1 / 2 : ℝ) * ⟪f d₂, d₂⟫_ℝ + (1 / 2 : ℝ) * ⟪f (a - b), a - b⟫_ℝ := by
    have hnonneg := hf (d₂ - (a - b))
      ((V₁ ⊔ V₂).sub_mem hd₂_mem ((V₁ ⊔ V₂).sub_mem ha_mem hb_mem))
    simp only [map_sub, inner_sub_left, inner_sub_right] at hnonneg ⊢
    linarith
  change (1 / 2 : ℝ) * (energySeminorm f a ^ 2 - energySeminorm f b ^ 2) -
      (1 / 2 : ℝ) * energySeminorm f d₂ ^ 2 ≤ ⟪f (r₁ (n + 1) + r₂ n), a - b⟫_ℝ
  rw [sq_energySeminorm (hf a ha_mem), sq_energySeminorm (hf b hb_mem),
    sq_energySeminorm (hf d₂ hd₂_mem), hsplit]
  rw [map_sub f a d₂, inner_sub_left]
  linarith

/-- **One-Step Partially Explicit Energy Estimate**: under the CFL condition
`Δt * explicitEnergySup f V₂ ≤ 1 - γ`, for every `n ≥ 1`,
`(γ / (2 * Δt)) * (‖r_1^{n+1} - r_1^n‖² + ‖r_2^{n+1} - r_2^n‖²) + (1 / 2) * ‖r^{n+1}‖_a² ≤`
`(γ / (2 * Δt)) * (‖r_1^n - r_1^{n-1}‖² + ‖r_2^n - r_2^{n-1}‖²) + (1 / 2) * ‖r^n‖_a² +`
`(Δt / (1 - γ)) * ‖g₁ n - g₂ n‖²`. -/
theorem peDiff_one_step_energy_bound (hdisj : V₁ ⊓ V₂ = ⊥) (f : H →ₗ[ℝ] H)
    (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ)
    (hsym : ∀ u ∈ V₁ ⊔ V₂, ∀ v ∈ V₁ ⊔ V₂, ⟪f u, v⟫_ℝ = ⟪f v, u⟫_ℝ)
    {Δt : ℝ} (hΔt : 0 < Δt)
    (hcfl : Δt * explicitEnergySup f V₂ ≤ 1 - V₁.strengthenedCauchySchwarzConst V₂)
    (u₁_init u₂_init : H) (g₁ g₂ : ℕ → H) {n : ℕ} (hn : 1 ≤ n) :
    let γ := V₁.strengthenedCauchySchwarzConst V₂
    let r₁ := peDiff₁ hdisj f hf hΔt u₁_init u₂_init g₁ g₂
    let r₂ := peDiff₂ hdisj f hf hΔt u₁_init u₂_init g₁ g₂
    let r := peDiffTotal hdisj f hf hΔt u₁_init u₂_init g₁ g₂
    (γ / (2 * Δt)) * (‖r₁ (n + 1) - r₁ n‖ ^ 2 + ‖r₂ (n + 1) - r₂ n‖ ^ 2) +
      (1 / 2 : ℝ) * energySeminorm f (r (n + 1)) ^ 2 ≤
      (γ / (2 * Δt)) * (‖r₁ n - r₁ (n - 1)‖ ^ 2 + ‖r₂ n - r₂ (n - 1)‖ ^ 2) +
        (1 / 2 : ℝ) * energySeminorm f (r n) ^ 2 +
        (Δt / (1 - γ)) * ‖g₁ n - g₂ n‖ ^ 2 := by
  intro γ r₁ r₂ r
  have h1mγ : 0 < 1 - γ := sub_pos.mpr
    (V₁.strengthenedCauchySchwarzConst_lt_one_of_finiteDimensional V₂ hdisj)
  have hid := peDiff_energy_identity hdisj f hf hΔt u₁_init u₂_init g₁ g₂ hn
  have hkin := peDiff_kinetic_cross_bound hdisj f hf hΔt u₁_init u₂_init g₁ g₂ n
  have hpol := peDiff_energy_polarization_bound hdisj hf hsym hΔt u₁_init u₂_init g₁ g₂ n
  have hsrc_cs : ⟪g₁ n - g₂ n, r (n + 1) - r n⟫_ℝ ≤
      (Δt / (1 - γ)) * ‖g₁ n - g₂ n‖ ^ 2 +
        ((1 - γ) / (4 * Δt)) * ‖r (n + 1) - r n‖ ^ 2 := by
    have hmul : 4 * Δt * (1 - γ) * (‖g₁ n - g₂ n‖ * ‖r (n + 1) - r n‖) ≤
        4 * Δt ^ 2 * ‖g₁ n - g₂ n‖ ^ 2 + (1 - γ) ^ 2 * ‖r (n + 1) - r n‖ ^ 2 := by
      nlinarith [sq_nonneg (2 * Δt * ‖g₁ n - g₂ n‖ - (1 - γ) * ‖r (n + 1) - r n‖)]
    have hden : 0 < 4 * Δt * (1 - γ) := by positivity
    have hdiv : ‖g₁ n - g₂ n‖ * ‖r (n + 1) - r n‖ ≤
        (Δt / (1 - γ)) * ‖g₁ n - g₂ n‖ ^ 2 +
          ((1 - γ) / (4 * Δt)) * ‖r (n + 1) - r n‖ ^ 2 := by
      calc
        ‖g₁ n - g₂ n‖ * ‖r (n + 1) - r n‖ =
            (4 * Δt * (1 - γ) * (‖g₁ n - g₂ n‖ * ‖r (n + 1) - r n‖)) /
              (4 * Δt * (1 - γ)) := by field_simp [hΔt.ne', h1mγ.ne']
        _ ≤ (4 * Δt ^ 2 * ‖g₁ n - g₂ n‖ ^ 2 + (1 - γ) ^ 2 * ‖r (n + 1) - r n‖ ^ 2) /
              (4 * Δt * (1 - γ)) := div_le_div_of_nonneg_right hmul hden.le
        _ = (Δt / (1 - γ)) * ‖g₁ n - g₂ n‖ ^ 2 +
              ((1 - γ) / (4 * Δt)) * ‖r (n + 1) - r n‖ ^ 2 := by
          field_simp [hΔt.ne', h1mγ.ne']
    exact (real_inner_le_norm (g₁ n - g₂ n) (r (n + 1) - r n)).trans hdiv
  have hr_diff_sq : ‖r (n + 1) - r n‖ ^ 2 ≤
      2 * (‖r₁ (n + 1) - r₁ n‖ ^ 2 + ‖r₂ (n + 1) - r₂ n‖ ^ 2) := by
    have hsplit : r (n + 1) - r n = (r₁ (n + 1) - r₁ n) + (r₂ (n + 1) - r₂ n) := by
      simp only [r, peDiffTotal_apply]; abel
    have htri : ‖r (n + 1) - r n‖ ≤ ‖r₁ (n + 1) - r₁ n‖ + ‖r₂ (n + 1) - r₂ n‖ := by
      rw [hsplit]; exact norm_add_le _ _
    have hnonneg : 0 ≤ ‖r (n + 1) - r n‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖r₁ (n + 1) - r₁ n‖ - ‖r₂ (n + 1) - r₂ n‖)]
  have hcfl_absorb : (1 / 2 : ℝ) * energySeminorm f (r₂ (n + 1) - r₂ n) ^ 2 ≤
      ((1 - γ) / (2 * Δt)) * (‖r₁ (n + 1) - r₁ n‖ ^ 2 + ‖r₂ (n + 1) - r₂ n‖ ^ 2) := by
    have hsup_le : energySeminorm f (r₂ (n + 1) - r₂ n) ^ 2 ≤
        explicitEnergySup f V₂ * ‖r₂ (n + 1) - r₂ n‖ ^ 2 :=
      energySeminorm_sq_le_explicitEnergySup_mul f
        (V₂.sub_mem (peDiff₂_mem hdisj f hf hΔt u₁_init u₂_init g₁ g₂ (n + 1))
          (peDiff₂_mem hdisj f hf hΔt u₁_init u₂_init g₁ g₂ n))
    have hnorm₂_le : ‖r₂ (n + 1) - r₂ n‖ ^ 2 ≤
        ‖r₁ (n + 1) - r₁ n‖ ^ 2 + ‖r₂ (n + 1) - r₂ n‖ ^ 2 := by
      nlinarith [sq_nonneg ‖r₁ (n + 1) - r₁ n‖]
    have hmul_cfl : explicitEnergySup f V₂ * ‖r₂ (n + 1) - r₂ n‖ ^ 2 ≤
        ((1 - γ) / Δt) * (‖r₁ (n + 1) - r₁ n‖ ^ 2 + ‖r₂ (n + 1) - r₂ n‖ ^ 2) := by
      have hsup_div : explicitEnergySup f V₂ ≤ (1 - γ) / Δt :=
        (le_div_iff₀ hΔt).mpr (by linarith)
      calc
        explicitEnergySup f V₂ * ‖r₂ (n + 1) - r₂ n‖ ^ 2 ≤
            ((1 - γ) / Δt) * ‖r₂ (n + 1) - r₂ n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hsup_div (sq_nonneg _)
        _ ≤ ((1 - γ) / Δt) * (‖r₁ (n + 1) - r₁ n‖ ^ 2 + ‖r₂ (n + 1) - r₂ n‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm₂_le (div_nonneg h1mγ.le hΔt.le)
    have hhalf_le : (1 / 2 : ℝ) * energySeminorm f (r₂ (n + 1) - r₂ n) ^ 2 ≤
        (1 / 2 : ℝ) * (((1 - γ) / Δt) *
          (‖r₁ (n + 1) - r₁ n‖ ^ 2 + ‖r₂ (n + 1) - r₂ n‖ ^ 2)) := by linarith
    have hhalf : (1 / 2 : ℝ) * (((1 - γ) / Δt) *
        (‖r₁ (n + 1) - r₁ n‖ ^ 2 + ‖r₂ (n + 1) - r₂ n‖ ^ 2)) =
        ((1 - γ) / (2 * Δt)) * (‖r₁ (n + 1) - r₁ n‖ ^ 2 + ‖r₂ (n + 1) - r₂ n‖ ^ 2) := by ring
    linarith
  have halg_split :
      (γ / (2 * Δt) + (1 - γ) / Δt) * (‖r₁ (n + 1) - r₁ n‖ ^ 2 + ‖r₂ (n + 1) - r₂ n‖ ^ 2) -
        ((1 - γ) / (4 * Δt)) * (2 * (‖r₁ (n + 1) - r₁ n‖ ^ 2 + ‖r₂ (n + 1) - r₂ n‖ ^ 2)) =
      (γ / (2 * Δt)) * (‖r₁ (n + 1) - r₁ n‖ ^ 2 + ‖r₂ (n + 1) - r₂ n‖ ^ 2) +
        ((1 - γ) / (2 * Δt)) * (‖r₁ (n + 1) - r₁ n‖ ^ 2 + ‖r₂ (n + 1) - r₂ n‖ ^ 2) := by
    field_simp [hΔt.ne']; ring
  have hsrc_term := mul_le_mul_of_nonneg_left hr_diff_sq (show 0 ≤ (1 - γ) / (4 * Δt) by positivity)
  linarith

/-- **Telescoped Partially Explicit Energy Bound**: summing `peDiff_one_step_energy_bound` from
`k = 1` to `n` and applying Step-1 Backward Euler stability (`peDiff_step_one_stability`) yields
for every `n ≥ 1` and all `γ ∈ [0, 1)`:
`(γ / (2 * Δt)) * (‖r_1^{n+1} - r_1^n‖² + ‖r_2^{n+1} - r_2^n‖²) + (1 / 2) * ‖r^{n+1}‖_a² ≤`
`(Δt / (2 * (1 - γ))) * ‖g₁ 1 - g₂ 1‖² + (Δt / (1 - γ)) * ∑ k ∈ Icc 1 n, ‖g₁ k - g₂ k‖²`. -/
theorem peDiff_telescoped_energy_bound (hdisj : V₁ ⊓ V₂ = ⊥) (f : H →ₗ[ℝ] H)
    (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ)
    (hsym : ∀ u ∈ V₁ ⊔ V₂, ∀ v ∈ V₁ ⊔ V₂, ⟪f u, v⟫_ℝ = ⟪f v, u⟫_ℝ)
    {Δt : ℝ} (hΔt : 0 < Δt)
    (hcfl : Δt * explicitEnergySup f V₂ ≤ 1 - V₁.strengthenedCauchySchwarzConst V₂)
    (u₁_init u₂_init : H) (g₁ g₂ : ℕ → H) {n : ℕ} (hn : 1 ≤ n) :
    let γ := V₁.strengthenedCauchySchwarzConst V₂
    let r₁ := peDiff₁ hdisj f hf hΔt u₁_init u₂_init g₁ g₂
    let r₂ := peDiff₂ hdisj f hf hΔt u₁_init u₂_init g₁ g₂
    let r := peDiffTotal hdisj f hf hΔt u₁_init u₂_init g₁ g₂
    (γ / (2 * Δt)) * (‖r₁ (n + 1) - r₁ n‖ ^ 2 + ‖r₂ (n + 1) - r₂ n‖ ^ 2) +
      (1 / 2 : ℝ) * energySeminorm f (r (n + 1)) ^ 2 ≤
      (Δt / (2 * (1 - γ))) * ‖g₁ 1 - g₂ 1‖ ^ 2 +
        (Δt / (1 - γ)) * ∑ k ∈ Finset.Icc 1 n, ‖g₁ k - g₂ k‖ ^ 2 := by
  intro γ r₁ r₂ r
  have hγ0 : 0 ≤ γ := V₁.strengthenedCauchySchwarzConst_nonneg V₂
  have hγ_lt : γ < 1 := V₁.strengthenedCauchySchwarzConst_lt_one_of_finiteDimensional V₂ hdisj
  have h1mγ : 0 < 1 - γ := sub_pos.mpr hγ_lt
  have h1mγ_le : 1 - γ ≤ 1 := by linarith
  have hbase_step1 :
      (γ / (2 * Δt)) * (‖r₁ 1 - r₁ 0‖ ^ 2 + ‖r₂ 1 - r₂ 0‖ ^ 2) +
        (1 / 2 : ℝ) * energySeminorm f (r 1) ^ 2 ≤
        (Δt / (2 * (1 - γ))) * ‖g₁ 1 - g₂ 1‖ ^ 2 := by
    have hstep1 := peDiff_step_one_stability hdisj f hf hΔt u₁_init u₂_init g₁ g₂
    dsimp only [r₁, r₂, r]
    simp only [peDiff₁_zero, peDiff₂_zero, sub_zero]
    have hnorm_nonneg : 0 ≤ ‖peDiff₁ hdisj f hf hΔt u₁_init u₂_init g₁ g₂ 1‖ ^ 2 +
        ‖peDiff₂ hdisj f hf hΔt u₁_init u₂_init g₁ g₂ 1‖ ^ 2 := by positivity
    have hkin_cmp := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hγ_lt.le (by positivity : (0 : ℝ) < 2 * Δt).le) hnorm_nonneg
    have h_lhs_le : (1 - γ) * ((γ / (2 * Δt)) *
          (‖peDiff₁ hdisj f hf hΔt u₁_init u₂_init g₁ g₂ 1‖ ^ 2 +
            ‖peDiff₂ hdisj f hf hΔt u₁_init u₂_init g₁ g₂ 1‖ ^ 2) +
          (1 / 2 : ℝ) *
            energySeminorm f (peDiffTotal hdisj f hf hΔt u₁_init u₂_init g₁ g₂ 1) ^ 2) ≤
        ((1 - γ) / (2 * Δt)) *
          (‖peDiff₁ hdisj f hf hΔt u₁_init u₂_init g₁ g₂ 1‖ ^ 2 +
            ‖peDiff₂ hdisj f hf hΔt u₁_init u₂_init g₁ g₂ 1‖ ^ 2) +
          energySeminorm f (peDiffTotal hdisj f hf hΔt u₁_init u₂_init g₁ g₂ 1) ^ 2 := by
      have hen_nonneg : 0 ≤
          energySeminorm f (peDiffTotal hdisj f hf hΔt u₁_init u₂_init g₁ g₂ 1) ^ 2 :=
        sq_nonneg _
      have hhalf_en : (1 - γ) * ((1 / 2 : ℝ) *
          energySeminorm f (peDiffTotal hdisj f hf hΔt u₁_init u₂_init g₁ g₂ 1) ^ 2) ≤
          energySeminorm f (peDiffTotal hdisj f hf hΔt u₁_init u₂_init g₁ g₂ 1) ^ 2 := by
        nlinarith
      have hkin_mul : (1 - γ) * ((γ / (2 * Δt)) *
          (‖peDiff₁ hdisj f hf hΔt u₁_init u₂_init g₁ g₂ 1‖ ^ 2 +
            ‖peDiff₂ hdisj f hf hΔt u₁_init u₂_init g₁ g₂ 1‖ ^ 2)) ≤
          ((1 - γ) / (2 * Δt)) *
            (‖peDiff₁ hdisj f hf hΔt u₁_init u₂_init g₁ g₂ 1‖ ^ 2 +
              ‖peDiff₂ hdisj f hf hΔt u₁_init u₂_init g₁ g₂ 1‖ ^ 2) := by
        have h1 := mul_le_mul_of_nonneg_left hkin_cmp h1mγ.le
        have h2 : (1 - γ) * ((1 / (2 * Δt)) *
            (‖peDiff₁ hdisj f hf hΔt u₁_init u₂_init g₁ g₂ 1‖ ^ 2 +
              ‖peDiff₂ hdisj f hf hΔt u₁_init u₂_init g₁ g₂ 1‖ ^ 2)) =
            ((1 - γ) / (2 * Δt)) *
              (‖peDiff₁ hdisj f hf hΔt u₁_init u₂_init g₁ g₂ 1‖ ^ 2 +
                ‖peDiff₂ hdisj f hf hΔt u₁_init u₂_init g₁ g₂ 1‖ ^ 2) := by ring
        linarith
      rw [mul_add]
      linarith
    refine le_of_mul_le_mul_left ?_ h1mγ
    calc
      _ ≤ _ := h_lhs_le
      _ ≤ (Δt / 2) * ‖g₁ 1 - g₂ 1‖ ^ 2 := hstep1
      _ = (1 - γ) * ((Δt / (2 * (1 - γ))) * ‖g₁ 1 - g₂ 1‖ ^ 2) := by field_simp [h1mγ.ne']
  induction n, hn using Nat.le_induction with
  | base =>
      have hone := peDiff_one_step_energy_bound hdisj f hf hsym hΔt hcfl u₁_init u₂_init g₁ g₂
        (le_refl 1)
      simp only [Nat.sub_self, Finset.Icc_self, Finset.sum_singleton] at hone ⊢
      linarith
  | succ m hm ih =>
      have hstep := peDiff_one_step_energy_bound hdisj f hf hsym hΔt hcfl u₁_init u₂_init g₁ g₂
        (Nat.le_succ_of_le hm)
      have hsum_split : ∑ k ∈ Finset.Icc 1 (m + 1), ‖g₁ k - g₂ k‖ ^ 2 =
          (∑ k ∈ Finset.Icc 1 m, ‖g₁ k - g₂ k‖ ^ 2) + ‖g₁ (m + 1) - g₂ (m + 1)‖ ^ 2 :=
        Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1) (fun k ↦ ‖g₁ k - g₂ k‖ ^ 2)
      dsimp only [r₁, r₂, r] at ih ⊢
      dsimp only at hstep
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hstep
      rw [hsum_split, mul_add]
      linarith

/-- **Energy Seminorm Trajectory Bound**: for every `n ≥ 1`,
`‖r^{n+1}‖_a² ≤ (Δt / (1 - γ)) * ‖g₁ 1 - g₂ 1‖² +`
`((2 * Δt) / (1 - γ)) * ∑ k ∈ Icc 1 n, ‖g₁ k - g₂ k‖²`. -/
theorem peDiff_energySeminorm_sq_le (hdisj : V₁ ⊓ V₂ = ⊥) (f : H →ₗ[ℝ] H)
    (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ)
    (hsym : ∀ u ∈ V₁ ⊔ V₂, ∀ v ∈ V₁ ⊔ V₂, ⟪f u, v⟫_ℝ = ⟪f v, u⟫_ℝ)
    {Δt : ℝ} (hΔt : 0 < Δt)
    (hcfl : Δt * explicitEnergySup f V₂ ≤ 1 - V₁.strengthenedCauchySchwarzConst V₂)
    (u₁_init u₂_init : H) (g₁ g₂ : ℕ → H) {n : ℕ} (hn : 1 ≤ n) :
    let γ := V₁.strengthenedCauchySchwarzConst V₂
    let r := peDiffTotal hdisj f hf hΔt u₁_init u₂_init g₁ g₂
    energySeminorm f (r (n + 1)) ^ 2 ≤
      (Δt / (1 - γ)) * ‖g₁ 1 - g₂ 1‖ ^ 2 +
        ((2 * Δt) / (1 - γ)) * ∑ k ∈ Finset.Icc 1 n, ‖g₁ k - g₂ k‖ ^ 2 := by
  intro γ r
  have htel := peDiff_telescoped_energy_bound hdisj f hf hsym hΔt hcfl u₁_init u₂_init g₁ g₂ hn
  dsimp only [γ, r] at htel ⊢
  have hγ0 : 0 ≤ V₁.strengthenedCauchySchwarzConst V₂ :=
    V₁.strengthenedCauchySchwarzConst_nonneg V₂
  have hkin_nonneg : 0 ≤ (V₁.strengthenedCauchySchwarzConst V₂ / (2 * Δt)) *
      (‖peDiff₁ hdisj f hf hΔt u₁_init u₂_init g₁ g₂ (n + 1) -
          peDiff₁ hdisj f hf hΔt u₁_init u₂_init g₁ g₂ n‖ ^ 2 +
        ‖peDiff₂ hdisj f hf hΔt u₁_init u₂_init g₁ g₂ (n + 1) -
          peDiff₂ hdisj f hf hΔt u₁_init u₂_init g₁ g₂ n‖ ^ 2) := by positivity
  have h1mγ : 1 - V₁.strengthenedCauchySchwarzConst V₂ ≠ 0 :=
    sub_ne_zero.mpr (V₁.strengthenedCauchySchwarzConst_lt_one_of_finiteDimensional V₂ hdisj).ne.symm
  have halg : 2 * ((Δt / (2 * (1 - V₁.strengthenedCauchySchwarzConst V₂))) * ‖g₁ 1 - g₂ 1‖ ^ 2 +
      (Δt / (1 - V₁.strengthenedCauchySchwarzConst V₂)) *
        ∑ k ∈ Finset.Icc 1 n, ‖g₁ k - g₂ k‖ ^ 2) =
      (Δt / (1 - V₁.strengthenedCauchySchwarzConst V₂)) * ‖g₁ 1 - g₂ 1‖ ^ 2 +
        ((2 * Δt) / (1 - V₁.strengthenedCauchySchwarzConst V₂)) *
          ∑ k ∈ Finset.Icc 1 n, ‖g₁ k - g₂ k‖ ^ 2 := by
    field_simp [h1mγ]
  linarith

/-- **Discrete Step-Difference Bound (`0 < γ`)**: when `0 < γ`, dividing
`peDiff_telescoped_energy_bound` by `γ / (2 * Δt)` yields
`‖r_1^{n+1} - r_1^n‖² + ‖r_2^{n+1} - r_2^n‖² ≤`
`(Δt² / (γ * (1 - γ))) * ‖g₁ 1 - g₂ 1‖² +`
`((2 * Δt²) / (γ * (1 - γ))) * ∑ k ∈ Icc 1 n, ‖g₁ k - g₂ k‖²`. -/
theorem peDiff_step_diff_sq_le (hdisj : V₁ ⊓ V₂ = ⊥) (f : H →ₗ[ℝ] H)
    (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ)
    (hsym : ∀ u ∈ V₁ ⊔ V₂, ∀ v ∈ V₁ ⊔ V₂, ⟪f u, v⟫_ℝ = ⟪f v, u⟫_ℝ)
    {Δt : ℝ} (hΔt : 0 < Δt)
    (hγ_pos : 0 < V₁.strengthenedCauchySchwarzConst V₂)
    (hcfl : Δt * explicitEnergySup f V₂ ≤ 1 - V₁.strengthenedCauchySchwarzConst V₂)
    (u₁_init u₂_init : H) (g₁ g₂ : ℕ → H) {n : ℕ} (hn : 1 ≤ n) :
    let γ := V₁.strengthenedCauchySchwarzConst V₂
    let r₁ := peDiff₁ hdisj f hf hΔt u₁_init u₂_init g₁ g₂
    let r₂ := peDiff₂ hdisj f hf hΔt u₁_init u₂_init g₁ g₂
    ‖r₁ (n + 1) - r₁ n‖ ^ 2 + ‖r₂ (n + 1) - r₂ n‖ ^ 2 ≤
      (Δt ^ 2 / (γ * (1 - γ))) * ‖g₁ 1 - g₂ 1‖ ^ 2 +
        ((2 * Δt ^ 2) / (γ * (1 - γ))) * ∑ k ∈ Finset.Icc 1 n, ‖g₁ k - g₂ k‖ ^ 2 := by
  intro γ r₁ r₂
  have htel := peDiff_telescoped_energy_bound hdisj f hf hsym hΔt hcfl u₁_init u₂_init g₁ g₂ hn
  dsimp only [γ, r₁, r₂] at htel ⊢
  have h1mγ : 0 < 1 - V₁.strengthenedCauchySchwarzConst V₂ := sub_pos.mpr
    (V₁.strengthenedCauchySchwarzConst_lt_one_of_finiteDimensional V₂ hdisj)
  have hen_nonneg : 0 ≤ (1 / 2 : ℝ) *
      energySeminorm f (peDiffTotal hdisj f hf hΔt u₁_init u₂_init g₁ g₂ (n + 1)) ^ 2 :=
    by positivity
  have hmul : V₁.strengthenedCauchySchwarzConst V₂ *
      (‖peDiff₁ hdisj f hf hΔt u₁_init u₂_init g₁ g₂ (n + 1) -
          peDiff₁ hdisj f hf hΔt u₁_init u₂_init g₁ g₂ n‖ ^ 2 +
        ‖peDiff₂ hdisj f hf hΔt u₁_init u₂_init g₁ g₂ (n + 1) -
          peDiff₂ hdisj f hf hΔt u₁_init u₂_init g₁ g₂ n‖ ^ 2) ≤
      (Δt ^ 2 / (1 - V₁.strengthenedCauchySchwarzConst V₂)) * ‖g₁ 1 - g₂ 1‖ ^ 2 +
        ((2 * Δt ^ 2) / (1 - V₁.strengthenedCauchySchwarzConst V₂)) *
          ∑ k ∈ Finset.Icc 1 n, ‖g₁ k - g₂ k‖ ^ 2 := by
    have h2Δt_le := mul_le_mul_of_nonneg_left (by linarith :
      (V₁.strengthenedCauchySchwarzConst V₂ / (2 * Δt)) *
        (‖peDiff₁ hdisj f hf hΔt u₁_init u₂_init g₁ g₂ (n + 1) -
            peDiff₁ hdisj f hf hΔt u₁_init u₂_init g₁ g₂ n‖ ^ 2 +
          ‖peDiff₂ hdisj f hf hΔt u₁_init u₂_init g₁ g₂ (n + 1) -
            peDiff₂ hdisj f hf hΔt u₁_init u₂_init g₁ g₂ n‖ ^ 2) ≤
        (Δt / (2 * (1 - V₁.strengthenedCauchySchwarzConst V₂))) * ‖g₁ 1 - g₂ 1‖ ^ 2 +
          (Δt / (1 - V₁.strengthenedCauchySchwarzConst V₂)) *
            ∑ k ∈ Finset.Icc 1 n, ‖g₁ k - g₂ k‖ ^ 2)
      (by positivity : (0 : ℝ) ≤ 2 * Δt)
    have hleft :
        (2 * Δt) * ((V₁.strengthenedCauchySchwarzConst V₂ / (2 * Δt)) *
          (‖peDiff₁ hdisj f hf hΔt u₁_init u₂_init g₁ g₂ (n + 1) -
              peDiff₁ hdisj f hf hΔt u₁_init u₂_init g₁ g₂ n‖ ^ 2 +
            ‖peDiff₂ hdisj f hf hΔt u₁_init u₂_init g₁ g₂ (n + 1) -
              peDiff₂ hdisj f hf hΔt u₁_init u₂_init g₁ g₂ n‖ ^ 2)) =
        V₁.strengthenedCauchySchwarzConst V₂ *
          (‖peDiff₁ hdisj f hf hΔt u₁_init u₂_init g₁ g₂ (n + 1) -
              peDiff₁ hdisj f hf hΔt u₁_init u₂_init g₁ g₂ n‖ ^ 2 +
            ‖peDiff₂ hdisj f hf hΔt u₁_init u₂_init g₁ g₂ (n + 1) -
              peDiff₂ hdisj f hf hΔt u₁_init u₂_init g₁ g₂ n‖ ^ 2) := by
      field_simp [hΔt.ne']
    have hright :
        (2 * Δt) * ((Δt / (2 * (1 - V₁.strengthenedCauchySchwarzConst V₂))) *
          ‖g₁ 1 - g₂ 1‖ ^ 2 +
          (Δt / (1 - V₁.strengthenedCauchySchwarzConst V₂)) *
            ∑ k ∈ Finset.Icc 1 n, ‖g₁ k - g₂ k‖ ^ 2) =
        (Δt ^ 2 / (1 - V₁.strengthenedCauchySchwarzConst V₂)) * ‖g₁ 1 - g₂ 1‖ ^ 2 +
          ((2 * Δt ^ 2) / (1 - V₁.strengthenedCauchySchwarzConst V₂)) *
            ∑ k ∈ Finset.Icc 1 n, ‖g₁ k - g₂ k‖ ^ 2 := by
      field_simp [h1mγ.ne']
    linarith
  refine le_of_mul_le_mul_left ?_ hγ_pos
  calc
    _ ≤ _ := hmul
    _ = V₁.strengthenedCauchySchwarzConst V₂ *
          ((Δt ^ 2 / (V₁.strengthenedCauchySchwarzConst V₂ *
            (1 - V₁.strengthenedCauchySchwarzConst V₂))) * ‖g₁ 1 - g₂ 1‖ ^ 2 +
            ((2 * Δt ^ 2) / (V₁.strengthenedCauchySchwarzConst V₂ *
              (1 - V₁.strengthenedCauchySchwarzConst V₂))) *
              ∑ k ∈ Finset.Icc 1 n, ‖g₁ k - g₂ k‖ ^ 2) := by
      field_simp [hγ_pos.ne', h1mγ.ne']

/-- **Finite-Dimensional Energy Coercivity**: if `V ≤ H` is finite-dimensional and `f` is linear
and strictly positive on `V`, then there exists `c_a > 0` such that `c_a * ‖v‖² ≤ ‖v‖_a²` for all
`v ∈ V`. -/
theorem exists_energy_coercivity_const (V : Submodule ℝ H) [FiniteDimensional ℝ V]
    {f : H →ₗ[ℝ] H} (hpos : IsStrictlyPositiveOn V f) :
    ∃ c_a : ℝ, 0 < c_a ∧ ∀ v ∈ V, c_a * ‖v‖ ^ 2 ≤ energySeminorm f v ^ 2 := by
  by_cases hnt : Nontrivial V
  · let L : V →ₗ[ℝ] H := f.comp V.subtype
    let φ : V → ℝ := fun u ↦ ⟪L u, (u : H)⟫_ℝ
    have hφ_cont : Continuous φ := L.continuous_of_finiteDimensional.inner continuous_subtype_val
    let S : Set V := Metric.sphere 0 1
    obtain ⟨u₀, hu₀_ne⟩ := exists_ne (0 : V)
    have hS_ne : S.Nonempty := ⟨‖u₀‖⁻¹ • u₀, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀_ne)]⟩
    obtain ⟨u_min, hu_minS, hmin⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn
      hS_ne hφ_cont.continuousOn
    have hu_min_norm : ‖u_min‖ = 1 := mem_sphere_zero_iff_norm.mp hu_minS
    have hu_min_ne : (u_min : H) ≠ 0 := by
      intro h0
      have : ‖u_min‖ = 0 := by simp [h0]
      linarith
    have hc_pos : 0 < φ u_min :=
      (isStrictlyPositiveOn_iff V f).mp hpos (u_min : H) u_min.2 hu_min_ne
    refine ⟨φ u_min, hc_pos, fun v hv ↦ ?_⟩
    rw [sq_energySeminorm (hpos.nonneg v hv)]
    by_cases hv0 : v = 0
    · subst hv0; simp
    · let u : V := ⟨v, hv⟩
      have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr fun h0 ↦ hv0 (congrArg Subtype.val h0)
      have hus_mem : ‖u‖⁻¹ • u ∈ S := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ hu_norm_pos.ne']
      have hbound : φ u_min ≤ φ (‖u‖⁻¹ • u) := hmin hus_mem
      have hscale : φ (‖u‖⁻¹ • u) = (‖u‖ ^ 2)⁻¹ * ⟪f v, v⟫_ℝ := by
        simp only [φ, L, LinearMap.comp_apply, Submodule.coe_subtype, Submodule.coe_smul_of_tower,
          map_smul, real_inner_smul_left, real_inner_smul_right, u]
        field_simp [hu_norm_pos.ne']
      rw [hscale, ← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_ne_zero hu_norm_pos.ne')] at hbound
      simpa [u] using hbound
  · have hsub : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnt
    refine ⟨1, zero_lt_one, fun v hv ↦ ?_⟩
    have hv_eq : v = 0 := congrArg Subtype.val (@Subsingleton.elim V hsub ⟨v, hv⟩ 0)
    subst hv_eq; simp

/-- **Uniform `L²` Component Stability Bound (`γ ∈ [0, 1)`)**: when `c_a * ‖v‖² ≤ ‖v‖_a²` on
`V₁ ⊔ V₂` with `c_a > 0`, for every `m ≥ 1` and all `γ ∈ [0, 1)` (including `γ = 0`),
`‖r_1^m‖² + ‖r_2^m‖² ≤ (Δt / (c_a * (1 - γ)²)) * ‖g₁ 1 - g₂ 1‖² +`
`((2 * Δt) / (c_a * (1 - γ)²)) * ∑ k ∈ Icc 1 (m - 1), ‖g₁ k - g₂ k‖²`. -/
theorem peDiff_component_norm_sq_le (hdisj : V₁ ⊓ V₂ = ⊥) (f : H →ₗ[ℝ] H)
    (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ)
    (hsym : ∀ u ∈ V₁ ⊔ V₂, ∀ v ∈ V₁ ⊔ V₂, ⟪f u, v⟫_ℝ = ⟪f v, u⟫_ℝ)
    {c_a : ℝ} (hc_a : 0 < c_a)
    (hcoerc : ∀ v ∈ V₁ ⊔ V₂, c_a * ‖v‖ ^ 2 ≤ energySeminorm f v ^ 2)
    {Δt : ℝ} (hΔt : 0 < Δt)
    (hcfl : Δt * explicitEnergySup f V₂ ≤ 1 - V₁.strengthenedCauchySchwarzConst V₂)
    (u₁_init u₂_init : H) (g₁ g₂ : ℕ → H) {m : ℕ} (hm : 1 ≤ m) :
    let γ := V₁.strengthenedCauchySchwarzConst V₂
    let r₁ := peDiff₁ hdisj f hf hΔt u₁_init u₂_init g₁ g₂
    let r₂ := peDiff₂ hdisj f hf hΔt u₁_init u₂_init g₁ g₂
    ‖r₁ m‖ ^ 2 + ‖r₂ m‖ ^ 2 ≤
      (Δt / (c_a * (1 - γ) ^ 2)) * ‖g₁ 1 - g₂ 1‖ ^ 2 +
        ((2 * Δt) / (c_a * (1 - γ) ^ 2)) * ∑ k ∈ Finset.Icc 1 (m - 1), ‖g₁ k - g₂ k‖ ^ 2 := by
  intro γ r₁ r₂
  have h1mγ : 0 < 1 - γ := sub_pos.mpr
    (V₁.strengthenedCauchySchwarzConst_lt_one_of_finiteDimensional V₂ hdisj)
  have hdenom_pos : 0 < c_a * (1 - γ) ^ 2 := by positivity
  have hscs : (1 - γ) * (‖r₁ m‖ ^ 2 + ‖r₂ m‖ ^ 2) ≤
      ‖peDiffTotal hdisj f hf hΔt u₁_init u₂_init g₁ g₂ m‖ ^ 2 :=
    V₁.one_sub_strengthenedCauchySchwarzConst_mul_le_norm_add_sq V₂
      (peDiff₁_mem hdisj f hf hΔt u₁_init u₂_init g₁ g₂ m)
      (peDiff₂_mem hdisj f hf hΔt u₁_init u₂_init g₁ g₂ m)
  have hen_coerc : c_a * ((1 - γ) * (‖r₁ m‖ ^ 2 + ‖r₂ m‖ ^ 2)) ≤
      energySeminorm f (peDiffTotal hdisj f hf hΔt u₁_init u₂_init g₁ g₂ m) ^ 2 :=
    (mul_le_mul_of_nonneg_left hscs hc_a.le).trans
      (hcoerc _ (peDiffTotal_mem hdisj f hf hΔt u₁_init u₂_init g₁ g₂ m))
  have hen_bound :
      energySeminorm f (peDiffTotal hdisj f hf hΔt u₁_init u₂_init g₁ g₂ m) ^ 2 ≤
        (Δt / (1 - γ)) * ‖g₁ 1 - g₂ 1‖ ^ 2 +
          ((2 * Δt) / (1 - γ)) * ∑ k ∈ Finset.Icc 1 (m - 1), ‖g₁ k - g₂ k‖ ^ 2 := by
    rcases m with _ | n
    · omega
    · by_cases hn0 : n = 0
      · subst hn0
        have hstep1 := peDiff_step_one_total_bound hdisj f hf hΔt u₁_init u₂_init g₁ g₂
        have htot_nonneg : 0 ≤ (1 / (2 * Δt)) *
            ‖peDiffTotal hdisj f hf hΔt u₁_init u₂_init g₁ g₂ 1‖ ^ 2 := by positivity
        have hg1_nonneg : 0 ≤ Δt * ‖g₁ 1 - g₂ 1‖ ^ 2 := by positivity
        have h1mγ_le_one : 1 - γ ≤ 1 := by
          linarith [V₁.strengthenedCauchySchwarzConst_nonneg V₂]
        have hdiv_le : Δt * ‖g₁ 1 - g₂ 1‖ ^ 2 ≤ (Δt / (1 - γ)) * ‖g₁ 1 - g₂ 1‖ ^ 2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ h1mγ]; nlinarith
        simp only [Nat.sub_self, Finset.Icc_eq_empty_of_lt (by omega : 1 > 0),
          Finset.sum_empty, mul_zero, add_zero]
        linarith
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
        simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using
          peDiff_energySeminorm_sq_le hdisj f hf hsym hΔt hcfl u₁_init u₂_init g₁ g₂ hn1
  have hmul_1mγ := mul_le_mul_of_nonneg_left (hen_coerc.trans hen_bound) h1mγ.le
  refine le_of_mul_le_mul_left ?_ hdenom_pos
  calc
    c_a * (1 - γ) ^ 2 * (‖r₁ m‖ ^ 2 + ‖r₂ m‖ ^ 2) =
        (1 - γ) * (c_a * ((1 - γ) * (‖r₁ m‖ ^ 2 + ‖r₂ m‖ ^ 2))) := by ring
    _ ≤ (1 - γ) * ((Δt / (1 - γ)) * ‖g₁ 1 - g₂ 1‖ ^ 2 +
          ((2 * Δt) / (1 - γ)) * ∑ k ∈ Finset.Icc 1 (m - 1), ‖g₁ k - g₂ k‖ ^ 2) := hmul_1mγ
    _ = (c_a * (1 - γ) ^ 2) * ((Δt / (c_a * (1 - γ) ^ 2)) * ‖g₁ 1 - g₂ 1‖ ^ 2 +
          ((2 * Δt) / (c_a * (1 - γ) ^ 2)) * ∑ k ∈ Finset.Icc 1 (m - 1), ‖g₁ k - g₂ k‖ ^ 2) := by
      field_simp [hc_a.ne', h1mγ.ne']

end TelescopedStability

/-! ### 4. Continuity of the Solution Operator `h₂` and Target Map `h` -/

section ContinuousTimeSampling

variable {H : Type*} [NormedAddCommGroup H]

/-- Sample a continuous-in-time source `g : C([0, T], H)` at the discrete time nodes
`t^m = m * Δt ∈ [0, T]` (`m = 1, ..., N`) when `T = N * Δt`. -/
def sampleTimeSource (T : ℝ) (N : ℕ) (Δt : ℝ) (hΔt : 0 < Δt) (hT : T = (N : ℝ) * Δt)
    (g : C(Set.Icc (0 : ℝ) T, H)) (idx : Fin N) : H :=
  g ⟨((idx.val + 1 : ℕ) : ℝ) * Δt,
    ⟨by positivity, by
      rw [hT]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.succ_le_of_lt idx.isLt) hΔt.le⟩⟩

theorem norm_sampleTimeSource_sub_le (T : ℝ) (N : ℕ) (Δt : ℝ) (hΔt : 0 < Δt)
    (hT : T = (N : ℝ) * Δt) (g₁ g₂ : C(Set.Icc (0 : ℝ) T, H)) (idx : Fin N) :
    ‖sampleTimeSource T N Δt hΔt hT g₁ idx - sampleTimeSource T N Δt hΔt hT g₂ idx‖ ≤
      ‖g₁ - g₂‖ := by
  simpa [sampleTimeSource] using ContinuousMap.norm_coe_le_norm (g₁ - g₂)
    ⟨((idx.val + 1 : ℕ) : ℝ) * Δt,
      ⟨by positivity, by
        rw [hT]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.succ_le_of_lt idx.isLt) hΔt.le⟩⟩

theorem continuous_sampleTimeSource (T : ℝ) (N : ℕ) (Δt : ℝ) (hΔt : 0 < Δt)
    (hT : T = (N : ℝ) * Δt) :
    Continuous (sampleTimeSource T N Δt hΔt hT : C(Set.Icc (0 : ℝ) T, H) → Fin N → H) := by
  rw [continuous_pi_iff]
  intro idx
  rw [Metric.continuous_iff]
  intro g₀ ε hε
  refine ⟨ε, hε, fun g hg ↦ lt_of_le_of_lt ?_ hg⟩
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_sampleTimeSource_sub_le T N Δt hΔt hT g g₀ idx

end ContinuousTimeSampling

section SolutionAndTargetContinuity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Extend a finite discrete time-slice source `(g(t^1), ..., g(t^N)) : Fin N → H` to `ℕ → H` by
`k ↦ g(t^k)` for `1 ≤ k ≤ N` and `0` otherwise. -/
def extendSliceSource (N : ℕ) (g_slice : Fin N → H) (k : ℕ) : H :=
  if hk : 1 ≤ k ∧ k ≤ N then g_slice ⟨k - 1, by omega⟩ else 0

/-- Extract the discrete time-slice vector `(g 1, ..., g N) : Fin N → H` from `g : ℕ → H`. -/
def sliceOfSeq (N : ℕ) (g : ℕ → H) (idx : Fin N) : H :=
  g (idx.val + 1)

theorem peTrajectory_congr_source {V₁ V₂ : Submodule ℝ H}
    [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂] (hdisj : V₁ ⊓ V₂ = ⊥)
    (f : H →ₗ[ℝ] H) (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ) {Δt : ℝ} (hΔt : 0 < Δt)
    (u₁_init u₂_init : H) {g₁ g₂ : ℕ → H} {n : ℕ}
    (hg : ∀ k : ℕ, 1 ≤ k → k ≤ n → g₁ k = g₂ k) :
    peTrajectory hdisj f hf hΔt u₁_init u₂_init g₁ n =
      peTrajectory hdisj f hf hΔt u₁_init u₂_init g₂ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      match n with
      | 0 => simp only [peTrajectory_zero]
      | 1 =>
          have hsup : FiniteDimensional ℝ ↥(V₁ ⊔ V₂) := Submodule.finiteDimensional_sup V₁ V₂
          have h1 := peTrajectory_one_spec hdisj f hf hΔt u₁_init u₂_init g₁
          have h2 := peTrajectory_one_spec hdisj f hf hΔt u₁_init u₂_init g₂
          dsimp only at h1 h2
          have hg1 : g₁ 1 = g₂ 1 := hg 1 (le_refl 1) (le_refl 1)
          have hbe2 : IsBackwardEulerStep (V₁ ⊔ V₂) f Δt (u₁_init + u₂_init) (g₁ 1)
              ((peTrajectory hdisj f hf hΔt u₁_init u₂_init g₂ 1).1 +
                (peTrajectory hdisj f hf hΔt u₁_init u₂_init g₂ 1).2) := by
            rw [hg1]; exact h2.2.2
          have htot_eq :
              (peTrajectory hdisj f hf hΔt u₁_init u₂_init g₁ 1).1 +
                (peTrajectory hdisj f hf hΔt u₁_init u₂_init g₁ 1).2 =
              (peTrajectory hdisj f hf hΔt u₁_init u₂_init g₂ 1).1 +
                (peTrajectory hdisj f hf hΔt u₁_init u₂_init g₂ 1).2 := by
            rw [eq_backwardEulerStep_of_isBackwardEulerStep (V₁ ⊔ V₂) f hf hΔt h1.2.2,
              eq_backwardEulerStep_of_isBackwardEulerStep (V₁ ⊔ V₂) f hf hΔt hbe2]
          let u_tot : ↥(V₁ ⊔ V₂) :=
            ⟨(peTrajectory hdisj f hf hΔt u₁_init u₂_init g₁ 1).1 +
              (peTrajectory hdisj f hf hΔt u₁_init u₂_init g₁ 1).2,
              Submodule.add_mem_sup h1.1 h1.2.1⟩
          have hs1 := eq_splitProj_of_add_eq hdisj (u := u_tot) h1.1 h1.2.1 rfl
          have hs2 := eq_splitProj_of_add_eq hdisj (u := u_tot) h2.1 h2.2.1 htot_eq.symm
          exact Prod.ext (hs1.1.trans hs2.1.symm) (hs1.2.trans hs2.2.symm)
      | m + 2 =>
          have hprev := ih m (by omega) (fun k hk1 hk2 ↦ hg k hk1 (by omega))
          have hcurr := ih (m + 1) (by omega) (fun k hk1 hk2 ↦ hg k hk1 (by omega))
          have hgm := hg (m + 1) (by omega) (by omega)
          have h1 := (isPartiallyExplicitStep_iff _ _ _ _ _ _ _ _ _ _ _).mp
            (peTrajectory_succ_succ_spec hdisj f hf hΔt u₁_init u₂_init g₁ m)
          have h2 := (isPartiallyExplicitStep_iff _ _ _ _ _ _ _ _ _ _ _).mp
            (peTrajectory_succ_succ_spec hdisj f hf hΔt u₁_init u₂_init g₂ m)
          rw [hprev, hcurr, hgm] at h1
          have hf₁ : ∀ v₁ ∈ V₁, 0 ≤ ⟪f v₁, v₁⟫_ℝ := fun v₁ hv₁ ↦ hf v₁ (Submodule.mem_sup_left hv₁)
          have hfst : (peTrajectory hdisj f hf hΔt u₁_init u₂_init g₁ (m + 2)).1 =
              (peTrajectory hdisj f hf hΔt u₁_init u₂_init g₂ (m + 2)).1 := by
            refine (existsUnique_implicit_subspace_eq V₁ hf₁ hΔt
              (g₂ (m + 1) + Δt⁻¹ • (peTrajectory hdisj f hf hΔt u₁_init u₂_init g₂ (m + 1)).1 -
                Δt⁻¹ • ((peTrajectory hdisj f hf hΔt u₁_init u₂_init g₂ (m + 1)).2 -
                  (peTrajectory hdisj f hf hΔt u₁_init u₂_init g₂ m).2) -
                f (peTrajectory hdisj f hf hΔt u₁_init u₂_init g₂ (m + 1)).2)).unique
              ⟨h1.1, fun v₁ hv₁ ↦ ?_⟩ ⟨h2.1, fun v₁ hv₁ ↦ ?_⟩
            · have hv := h1.2.2.1 v₁ hv₁
              simp only [inner_sub_left, inner_add_left, real_inner_smul_left, map_add] at hv ⊢
              linarith
            · have hv := h2.2.2.1 v₁ hv₁
              simp only [inner_sub_left, inner_add_left, real_inner_smul_left, map_add] at hv ⊢
              linarith
          have hsnd : (peTrajectory hdisj f hf hΔt u₁_init u₂_init g₁ (m + 2)).2 =
              (peTrajectory hdisj f hf hΔt u₁_init u₂_init g₂ (m + 2)).2 := by
            have huniq := existsUnique_implicit_subspace_eq V₂ (f := 0)
              (fun _ _ ↦ by simp) hΔt
              (g₂ (m + 1) + Δt⁻¹ • (peTrajectory hdisj f hf hΔt u₁_init u₂_init g₂ (m + 1)).2 -
                Δt⁻¹ • ((peTrajectory hdisj f hf hΔt u₁_init u₂_init g₂ (m + 1)).1 -
                  (peTrajectory hdisj f hf hΔt u₁_init u₂_init g₂ m).1) -
                f ((peTrajectory hdisj f hf hΔt u₁_init u₂_init g₂ (m + 2)).1 +
                  (peTrajectory hdisj f hf hΔt u₁_init u₂_init g₂ (m + 1)).2))
            refine huniq.unique ⟨h1.2.1, fun v₂ hv₂ ↦ ?_⟩ ⟨h2.2.1, fun v₂ hv₂ ↦ ?_⟩
            · have hv := h1.2.2.2 v₂ hv₂
              rw [hfst] at hv
              simp only [inner_sub_left, inner_add_left, real_inner_smul_left,
                LinearMap.zero_apply, inner_zero_left] at hv ⊢
              linarith
            · have hv := h2.2.2.2 v₂ hv₂
              simp only [inner_sub_left, inner_add_left, real_inner_smul_left,
                LinearMap.zero_apply, inner_zero_left] at hv ⊢
              linarith
          exact Prod.ext hfst hsnd

theorem peTrajectory_extendSliceSource_sliceOfSeq {V₁ V₂ : Submodule ℝ H}
    [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂] (hdisj : V₁ ⊓ V₂ = ⊥)
    (f : H →ₗ[ℝ] H) (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ) {Δt : ℝ} (hΔt : 0 < Δt)
    (u₁_init u₂_init : H) {N : ℕ} (g : ℕ → H) {m : ℕ} (hm : m ≤ N) :
    peTrajectory hdisj f hf hΔt u₁_init u₂_init (extendSliceSource N (sliceOfSeq N g)) m =
      peTrajectory hdisj f hf hΔt u₁_init u₂_init g m := by
  refine peTrajectory_congr_source hdisj f hf hΔt u₁_init u₂_init fun k hk1 hk2 ↦ ?_
  have hkN : k ≤ N := by omega
  simp only [extendSliceSource, sliceOfSeq, hk1, hkN, and_self, ↓reduceDIte,
    Nat.sub_add_cancel hk1]

/-- Discrete partially explicit solution operator `h₂ : (Fin N → H) → (Fin N → H × H)` mapping
time-slice source values `(g(t^1), ..., g(t^N))` to trajectory pairs
`{(u_{H, 1}^m, u_{H, 2}^m)}_{m = 1}^N`. -/
noncomputable def solutionMapH2 {V₁ V₂ : Submodule ℝ H}
    [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂] (hdisj : V₁ ⊓ V₂ = ⊥)
    (f : H →ₗ[ℝ] H) (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ) {Δt : ℝ} (hΔt : 0 < Δt)
    (u₁_init u₂_init : H) (N : ℕ) (g_slice : Fin N → H) (idx : Fin N) : H × H :=
  peTrajectory hdisj f hf hΔt u₁_init u₂_init (extendSliceSource N g_slice) (idx.val + 1)

theorem solutionMapH2_def {V₁ V₂ : Submodule ℝ H}
    [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂] (hdisj : V₁ ⊓ V₂ = ⊥)
    (f : H →ₗ[ℝ] H) (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ) {Δt : ℝ} (hΔt : 0 < Δt)
    (u₁_init u₂_init : H) (N : ℕ) :
    solutionMapH2 hdisj f hf hΔt u₁_init u₂_init N = fun g_slice idx ↦
      peTrajectory hdisj f hf hΔt u₁_init u₂_init (extendSliceSource N g_slice) (idx.val + 1) := by
  rfl

@[simp, grind =]
theorem solutionMapH2_apply {V₁ V₂ : Submodule ℝ H}
    [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂] (hdisj : V₁ ⊓ V₂ = ⊥)
    (f : H →ₗ[ℝ] H) (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ) {Δt : ℝ} (hΔt : 0 < Δt)
    (u₁_init u₂_init : H) (N : ℕ) (g_slice : Fin N → H) (idx : Fin N) :
    solutionMapH2 hdisj f hf hΔt u₁_init u₂_init N g_slice idx =
      peTrajectory hdisj f hf hΔt u₁_init u₂_init (extendSliceSource N g_slice) (idx.val + 1) := by
  rfl

/-- **Quantitative Discrete Stability of `h₂`**: under symmetry, strict positivity on `V₁ ⊔ V₂`,
and the CFL condition, there exists `C > 0` such that for all `g₁, g₂ : Fin N → H` and
`idx : Fin N`,
`‖u_{1, g₁}^{idx+1} - u_{1, g₂}^{idx+1}‖² + ‖u_{2, g₁}^{idx+1} - u_{2, g₂}^{idx+1}‖² ≤`
`C * dist g₁ g₂ ^ 2`. -/
theorem solutionMapH2_norm_sq_bound_of_mul_le {V₁ V₂ : Submodule ℝ H}
    [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂] (hdisj : V₁ ⊓ V₂ = ⊥)
    (f : H →ₗ[ℝ] H) (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ)
    (hsym : ∀ u ∈ V₁ ⊔ V₂, ∀ v ∈ V₁ ⊔ V₂, ⟪f u, v⟫_ℝ = ⟪f v, u⟫_ℝ)
    (hpos : IsStrictlyPositiveOn (V₁ ⊔ V₂) f)
    {Δt : ℝ} (hΔt : 0 < Δt)
    (hcfl : Δt * explicitEnergySup f V₂ ≤ 1 - V₁.strengthenedCauchySchwarzConst V₂)
    (u₁_init u₂_init : H) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g₁ g₂ : Fin N → H) (idx : Fin N),
      ‖(solutionMapH2 hdisj f hf hΔt u₁_init u₂_init N g₁ idx).1 -
          (solutionMapH2 hdisj f hf hΔt u₁_init u₂_init N g₂ idx).1‖ ^ 2 +
        ‖(solutionMapH2 hdisj f hf hΔt u₁_init u₂_init N g₁ idx).2 -
          (solutionMapH2 hdisj f hf hΔt u₁_init u₂_init N g₂ idx).2‖ ^ 2 ≤
        C * dist g₁ g₂ ^ 2 := by
  have hsup : FiniteDimensional ℝ ↥(V₁ ⊔ V₂) := Submodule.finiteDimensional_sup V₁ V₂
  obtain ⟨c_a, hc_a, hcoerc⟩ := exists_energy_coercivity_const (V₁ ⊔ V₂) hpos
  let γ := V₁.strengthenedCauchySchwarzConst V₂
  have h1mγ : 0 < 1 - γ := sub_pos.mpr
    (V₁.strengthenedCauchySchwarzConst_lt_one_of_finiteDimensional V₂ hdisj)
  let C : ℝ := ((2 * (N : ℝ) + 1) * Δt) / (c_a * (1 - γ) ^ 2)
  refine ⟨C, by positivity, fun g₁ g₂ idx ↦ ?_⟩
  have hcomp := peDiff_component_norm_sq_le hdisj f hf hsym hc_a hcoerc hΔt hcfl
    u₁_init u₂_init (extendSliceSource N g₁) (extendSliceSource N g₂) (Nat.succ_pos idx.val)
  have hslice_le : ∀ k : ℕ, 1 ≤ k → k ≤ N →
      ‖extendSliceSource N g₁ k - extendSliceSource N g₂ k‖ ^ 2 ≤ dist g₁ g₂ ^ 2 := by
    intro k hk1 hkN
    simp only [extendSliceSource, hk1, hkN, and_self, ↓reduceDIte]
    have hdist : ‖g₁ ⟨k - 1, by omega⟩ - g₂ ⟨k - 1, by omega⟩‖ ≤ dist g₁ g₂ := by
      rw [← dist_eq_norm]; exact dist_le_pi_dist g₁ g₂ ⟨k - 1, by omega⟩
    exact pow_le_pow_left₀ (norm_nonneg _) hdist 2
  have hk1 : 1 ≤ N := Nat.one_le_of_lt idx.isLt
  have hg1_le := hslice_le 1 (le_refl 1) hk1
  have hsum_le :
      ∑ k ∈ Finset.Icc 1 idx.val, ‖extendSliceSource N g₁ k - extendSliceSource N g₂ k‖ ^ 2 ≤
        (N : ℝ) * dist g₁ g₂ ^ 2 := by
    calc
      ∑ k ∈ Finset.Icc 1 idx.val, ‖extendSliceSource N g₁ k - extendSliceSource N g₂ k‖ ^ 2 ≤
          ∑ _k ∈ Finset.Icc 1 idx.val, dist g₁ g₂ ^ 2 := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk_le : k ≤ idx.val := (Finset.mem_Icc.mp hk).2
        have hidx_lt : idx.val < N := idx.isLt
        exact hslice_le k (Finset.mem_Icc.mp hk).1 (by omega)
      _ = ((Finset.Icc 1 idx.val).card : ℝ) * dist g₁ g₂ ^ 2 := by simp
      _ ≤ (N : ℝ) * dist g₁ g₂ ^ 2 := by
        have hcard : (Finset.Icc 1 idx.val).card ≤ N := by
          have hidx_lt : idx.val < N := idx.isLt
          rw [Nat.card_Icc]; omega
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (sq_nonneg _)
  have hcoeff₁ : 0 < Δt / (c_a * (1 - γ) ^ 2) := by positivity
  have hcoeff₂ : 0 < (2 * Δt) / (c_a * (1 - γ) ^ 2) := by positivity
  have hbound_sum :
      (Δt / (c_a * (1 - γ) ^ 2)) *
          ‖extendSliceSource N g₁ 1 - extendSliceSource N g₂ 1‖ ^ 2 +
        ((2 * Δt) / (c_a * (1 - γ) ^ 2)) *
          ∑ k ∈ Finset.Icc 1 idx.val,
            ‖extendSliceSource N g₁ k - extendSliceSource N g₂ k‖ ^ 2 ≤
      C * dist g₁ g₂ ^ 2 := by
    calc
      _ ≤ (Δt / (c_a * (1 - γ) ^ 2)) * dist g₁ g₂ ^ 2 +
            ((2 * Δt) / (c_a * (1 - γ) ^ 2)) * ((N : ℝ) * dist g₁ g₂ ^ 2) := by gcongr
      _ = C * dist g₁ g₂ ^ 2 := by dsimp [C]; ring
  simpa only [solutionMapH2_apply, peDiff₁_apply, peDiff₂_apply, Nat.add_sub_cancel] using
    hcomp.trans hbound_sum

/-- **Discrete Solution Operator Continuity (Division-Free Form)**: continuity of the discrete
partially explicit solution operator `h₂ : (Fin N → H) → (Fin N → H × H)` with respect to the
time-slice source term when `Δt * explicitEnergySup f V₂ ≤ 1 - γ`. -/
theorem continuous_solutionMap_h2_of_mul_le {V₁ V₂ : Submodule ℝ H}
    [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂] (hdisj : V₁ ⊓ V₂ = ⊥)
    (f : H →ₗ[ℝ] H) (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ)
    (hsym : ∀ u ∈ V₁ ⊔ V₂, ∀ v ∈ V₁ ⊔ V₂, ⟪f u, v⟫_ℝ = ⟪f v, u⟫_ℝ)
    (hpos : IsStrictlyPositiveOn (V₁ ⊔ V₂) f)
    {Δt : ℝ} (hΔt : 0 < Δt)
    (hcfl : Δt * explicitEnergySup f V₂ ≤ 1 - V₁.strengthenedCauchySchwarzConst V₂)
    (u₁_init u₂_init : H) (N : ℕ) :
    Continuous (solutionMapH2 hdisj f hf hΔt u₁_init u₂_init N) := by
  obtain ⟨C, hC_pos, hbound⟩ :=
    solutionMapH2_norm_sq_bound_of_mul_le hdisj f hf hsym hpos hΔt hcfl u₁_init u₂_init N
  rw [Metric.continuous_iff]
  intro g₀ ε hε
  refine ⟨ε / Real.sqrt C, div_pos hε (Real.sqrt_pos.mpr hC_pos), fun g hg ↦ ?_⟩
  rw [dist_pi_lt_iff hε]
  intro idx
  have hsq := hbound g g₀ idx
  have hprod_lt : C * dist g g₀ ^ 2 < ε ^ 2 := by
    calc
      C * dist g g₀ ^ 2 < C * (ε / Real.sqrt C) ^ 2 :=
        mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hg dist_nonneg (by decide)) hC_pos
      _ = ε ^ 2 := by rw [div_pow, Real.sq_sqrt hC_pos.le]; field_simp [hC_pos.ne']
  have h1_lt : ‖(solutionMapH2 hdisj f hf hΔt u₁_init u₂_init N g idx).1 -
      (solutionMapH2 hdisj f hf hΔt u₁_init u₂_init N g₀ idx).1‖ < ε := by
    have h1_sq : ‖(solutionMapH2 hdisj f hf hΔt u₁_init u₂_init N g idx).1 -
        (solutionMapH2 hdisj f hf hΔt u₁_init u₂_init N g₀ idx).1‖ ^ 2 < ε ^ 2 := by
      nlinarith [sq_nonneg ‖(solutionMapH2 hdisj f hf hΔt u₁_init u₂_init N g idx).2 -
        (solutionMapH2 hdisj f hf hΔt u₁_init u₂_init N g₀ idx).2‖]
    nlinarith [norm_nonneg ((solutionMapH2 hdisj f hf hΔt u₁_init u₂_init N g idx).1 -
      (solutionMapH2 hdisj f hf hΔt u₁_init u₂_init N g₀ idx).1)]
  have h2_lt : ‖(solutionMapH2 hdisj f hf hΔt u₁_init u₂_init N g idx).2 -
      (solutionMapH2 hdisj f hf hΔt u₁_init u₂_init N g₀ idx).2‖ < ε := by
    have h2_sq : ‖(solutionMapH2 hdisj f hf hΔt u₁_init u₂_init N g idx).2 -
        (solutionMapH2 hdisj f hf hΔt u₁_init u₂_init N g₀ idx).2‖ ^ 2 < ε ^ 2 := by
      nlinarith [sq_nonneg ‖(solutionMapH2 hdisj f hf hΔt u₁_init u₂_init N g idx).1 -
        (solutionMapH2 hdisj f hf hΔt u₁_init u₂_init N g₀ idx).1‖]
    nlinarith [norm_nonneg ((solutionMapH2 hdisj f hf hΔt u₁_init u₂_init N g idx).2 -
      (solutionMapH2 hdisj f hf hΔt u₁_init u₂_init N g₀ idx).2)]
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
  exact ⟨h1_lt, h2_lt⟩

/-- **Discrete Solution Operator Continuity (Discrete Time-Slice Source)**: under
`Δt ≤ (1 - γ) * (sup_{v₂ ∈ V₂} ‖v₂‖_a² / ‖v₂‖²)⁻¹`, the partially explicit solution map
`h₂ : (Fin N → H) → (Fin N → H × H)` is continuous. -/
theorem continuous_solutionMap_h2 {V₁ V₂ : Submodule ℝ H}
    [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂] [Nontrivial V₂] (hdisj : V₁ ⊓ V₂ = ⊥)
    (f : H →ₗ[ℝ] H) (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ)
    (hsym : ∀ u ∈ V₁ ⊔ V₂, ∀ v ∈ V₁ ⊔ V₂, ⟪f u, v⟫_ℝ = ⟪f v, u⟫_ℝ)
    (hpos : IsStrictlyPositiveOn (V₁ ⊔ V₂) f)
    {Δt : ℝ} (hΔt : 0 < Δt)
    (hcfl : Δt ≤ (1 - V₁.strengthenedCauchySchwarzConst V₂) * (explicitEnergySup f V₂)⁻¹)
    (u₁_init u₂_init : H) (N : ℕ) :
    Continuous (solutionMapH2 hdisj f hf hΔt u₁_init u₂_init N) := by
  have hpos₂ : IsStrictlyPositiveOn V₂ f := (isStrictlyPositiveOn_iff V₂ f).mpr fun v₂ hv₂ hv0 ↦
    (isStrictlyPositiveOn_iff (V₁ ⊔ V₂) f).mp hpos v₂ (Submodule.mem_sup_right hv₂) hv0
  exact continuous_solutionMap_h2_of_mul_le hdisj f hf hsym hpos hΔt
    ((cfl_le_inv_iff_mul_le_of_isStrictlyPositiveOn hpos₂).mp hcfl) u₁_init u₂_init N

/-- **Discrete Solution Operator Continuity (Continuous-in-Time Source `C([0, T], H)`)**:
when `T = N * Δt` and `Δt ≤ (1 - γ) * (sup_{v₂ ∈ V₂} ‖v₂‖_a² / ‖v₂‖²)⁻¹`, the partially explicit
solution map `C([0, T], H) → (Fin N → H × H)` evaluating `g` at `t^m = m * Δt` is continuous. -/
theorem continuous_solutionMap_h2_continuousTime {V₁ V₂ : Submodule ℝ H}
    [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂] [Nontrivial V₂] (hdisj : V₁ ⊓ V₂ = ⊥)
    (f : H →ₗ[ℝ] H) (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ)
    (hsym : ∀ u ∈ V₁ ⊔ V₂, ∀ v ∈ V₁ ⊔ V₂, ⟪f u, v⟫_ℝ = ⟪f v, u⟫_ℝ)
    (hpos : IsStrictlyPositiveOn (V₁ ⊔ V₂) f)
    {T Δt : ℝ} (hΔt : 0 < Δt) (N : ℕ) (hT : T = (N : ℝ) * Δt)
    (hcfl : Δt ≤ (1 - V₁.strengthenedCauchySchwarzConst V₂) * (explicitEnergySup f V₂)⁻¹)
    (u₁_init u₂_init : H) :
    Continuous (solutionMapH2 hdisj f hf hΔt u₁_init u₂_init N ∘ sampleTimeSource T N Δt hΔt hT) :=
  (continuous_solutionMap_h2 hdisj f hf hsym hpos hΔt hcfl u₁_init u₂_init N).comp
    (continuous_sampleTimeSource T N Δt hΔt hT)

private noncomputable def solutionMapH2Subspace {V₁ V₂ : Submodule ℝ H}
    [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂] (hdisj : V₁ ⊓ V₂ = ⊥)
    (f : H →ₗ[ℝ] H) (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ) {Δt : ℝ} (hΔt : 0 < Δt)
    (u₁_init u₂_init : H) (N : ℕ) (g_slice : Fin N → H) (s : Fin (N - 1)) : V₁ :=
  ⟨(solutionMapH2 hdisj f hf hΔt u₁_init u₂_init N g_slice ⟨s.val + 1, by omega⟩).1,
    peTrajectory_fst_mem hdisj f hf hΔt u₁_init u₂_init (extendSliceSource N g_slice) (by omega)⟩

private theorem continuous_solutionMapH2Subspace {V₁ V₂ : Submodule ℝ H}
    [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂] (hdisj : V₁ ⊓ V₂ = ⊥)
    (f : H →ₗ[ℝ] H) (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ)
    (hsym : ∀ u ∈ V₁ ⊔ V₂, ∀ v ∈ V₁ ⊔ V₂, ⟪f u, v⟫_ℝ = ⟪f v, u⟫_ℝ)
    (hpos : IsStrictlyPositiveOn (V₁ ⊔ V₂) f)
    {Δt : ℝ} (hΔt : 0 < Δt)
    (hcfl : Δt * explicitEnergySup f V₂ ≤ 1 - V₁.strengthenedCauchySchwarzConst V₂)
    (u₁_init u₂_init : H) (N : ℕ) :
    Continuous (solutionMapH2Subspace hdisj f hf hΔt u₁_init u₂_init N) := by
  have hh2 := continuous_solutionMap_h2_of_mul_le hdisj f hf hsym hpos hΔt hcfl u₁_init u₂_init N
  rw [continuous_pi_iff]
  intro s
  have hcomp : Continuous fun g_slice : Fin N → H ↦
      (solutionMapH2 hdisj f hf hΔt u₁_init u₂_init N g_slice ⟨s.val + 1, by omega⟩).1 :=
    continuous_fst.comp ((continuous_apply (⟨s.val + 1, by omega⟩ : Fin N)).comp hh2)
  exact hcomp.subtype_mk _

private theorem podTrajectoryMap_eq_comp {V₁ V₂ : Submodule ℝ H}
    [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂] (hdisj : V₁ ⊓ V₂ = ⊥)
    (f : H →ₗ[ℝ] H) (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ) {Δt : ℝ} (hΔt : 0 < Δt)
    (u₁_init u₂_init : H) {d₁ l k : ℕ} (N : ℕ)
    (b₁ : Module.Basis (Fin d₁) ℝ V₁) (P : Matrix (Fin d₁) (Fin l) ℝ)
    (g_param : (Fin k → ℝ) → ℕ → H) (w : Fin k → ℝ) :
    podTrajectoryMap hdisj f hf hΔt u₁_init u₂_init N b₁ P g_param w =
      podTrajectoryProj N b₁ P
        (solutionMapH2Subspace hdisj f hf hΔt u₁_init u₂_init N
          (sliceOfSeq N (g_param w))) := by
  rw [podTrajectoryMap_def]
  congr 1
  ext s : 2
  have hcongr := peTrajectory_extendSliceSource_sliceOfSeq hdisj f hf hΔt u₁_init u₂_init
    (g_param w) (show s.val + 2 ≤ N by omega)
  exact congrArg Prod.fst hcongr.symm

/-- **Target Map Continuity (Division-Free Form)**: continuity on `W` of the parameter-to-POD
trajectory mapping `h = 𝒫 ∘ h₂ ∘ h₁ : (Fin k → ℝ) → (Fin (l * (N - 1)) → ℝ)`. -/
theorem continuousOn_podTrajectoryMap_of_mul_le {V₁ V₂ : Submodule ℝ H}
    [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂] (hdisj : V₁ ⊓ V₂ = ⊥)
    (f : H →ₗ[ℝ] H) (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ)
    (hsym : ∀ u ∈ V₁ ⊔ V₂, ∀ v ∈ V₁ ⊔ V₂, ⟪f u, v⟫_ℝ = ⟪f v, u⟫_ℝ)
    (hpos : IsStrictlyPositiveOn (V₁ ⊔ V₂) f)
    {Δt : ℝ} (hΔt : 0 < Δt)
    (hcfl : Δt * explicitEnergySup f V₂ ≤ 1 - V₁.strengthenedCauchySchwarzConst V₂)
    (u₁_init u₂_init : H) {d₁ l k : ℕ} (N : ℕ)
    (b₁ : Module.Basis (Fin d₁) ℝ V₁) (P : Matrix (Fin d₁) (Fin l) ℝ)
    (g_param : (Fin k → ℝ) → ℕ → H) (W : Set (Fin k → ℝ))
    (hg : ∀ n : ℕ, ContinuousOn (fun w ↦ g_param w n) W) :
    ContinuousOn (podTrajectoryMap hdisj f hf hΔt u₁_init u₂_init N b₁ P g_param) W := by
  let h₂_sub := solutionMapH2Subspace hdisj f hf hΔt u₁_init u₂_init N
  let h₁ : (Fin k → ℝ) → Fin N → H := fun w ↦ sliceOfSeq N (g_param w)
  have heq : podTrajectoryMap hdisj f hf hΔt u₁_init u₂_init N b₁ P g_param =
      (podTrajectoryProj N b₁ P ∘ h₂_sub) ∘ h₁ := by
    ext w : 1; exact podTrajectoryMap_eq_comp hdisj f hf hΔt u₁_init u₂_init N b₁ P g_param w
  rw [heq]
  have hh1 : ContinuousOn h₁ W := continuousOn_pi.mpr fun idx ↦ hg (idx.val + 1)
  have hh2 : Continuous h₂_sub :=
    continuous_solutionMapH2Subspace hdisj f hf hsym hpos hΔt hcfl u₁_init u₂_init N
  exact ((continuous_podTrajectoryProj N b₁ P).comp hh2).comp_continuousOn hh1

/-- **Continuity of the Parameter-to-POD Trajectory Map on `W`**: when `V₁` and `V₂` are
finite-dimensional with `V₁ ⊓ V₂ = ⊥`, `f` is linear, symmetric, and strictly positive on `V₁ ⊔ V₂`,
`w ↦ g_param w n` is continuous on `W`, and `Δt ≤ (1 - γ) * (sup_{v₂ ∈ V₂} ‖v₂‖_a² / ‖v₂‖²)⁻¹`,
the target parameter-to-POD trajectory map `h` is continuous on `W`. -/
theorem continuousOn_podTrajectoryMap {V₁ V₂ : Submodule ℝ H}
    [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂] [Nontrivial V₂] (hdisj : V₁ ⊓ V₂ = ⊥)
    (f : H →ₗ[ℝ] H) (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ)
    (hsym : ∀ u ∈ V₁ ⊔ V₂, ∀ v ∈ V₁ ⊔ V₂, ⟪f u, v⟫_ℝ = ⟪f v, u⟫_ℝ)
    (hpos : IsStrictlyPositiveOn (V₁ ⊔ V₂) f)
    {Δt : ℝ} (hΔt : 0 < Δt)
    (hcfl : Δt ≤ (1 - V₁.strengthenedCauchySchwarzConst V₂) * (explicitEnergySup f V₂)⁻¹)
    (u₁_init u₂_init : H) {d₁ l k : ℕ} (N : ℕ)
    (b₁ : Module.Basis (Fin d₁) ℝ V₁) (P : Matrix (Fin d₁) (Fin l) ℝ)
    (g_param : (Fin k → ℝ) → ℕ → H) (W : Set (Fin k → ℝ))
    (hg : ∀ n : ℕ, ContinuousOn (fun w ↦ g_param w n) W) :
    ContinuousOn (podTrajectoryMap hdisj f hf hΔt u₁_init u₂_init N b₁ P g_param) W := by
  have hpos₂ : IsStrictlyPositiveOn V₂ f := (isStrictlyPositiveOn_iff V₂ f).mpr fun v₂ hv₂ hv0 ↦
    (isStrictlyPositiveOn_iff (V₁ ⊔ V₂) f).mp hpos v₂ (Submodule.mem_sup_right hv₂) hv0
  exact continuousOn_podTrajectoryMap_of_mul_le hdisj f hf hsym hpos hΔt
    ((cfl_le_inv_iff_mul_le_of_isStrictlyPositiveOn hpos₂).mp hcfl)
    u₁_init u₂_init N b₁ P g_param W hg

/-- Global continuity corollary when `w ↦ g_param w n` is everywhere continuous. -/
theorem continuous_podTrajectoryMap {V₁ V₂ : Submodule ℝ H}
    [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂] [Nontrivial V₂] (hdisj : V₁ ⊓ V₂ = ⊥)
    (f : H →ₗ[ℝ] H) (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ)
    (hsym : ∀ u ∈ V₁ ⊔ V₂, ∀ v ∈ V₁ ⊔ V₂, ⟪f u, v⟫_ℝ = ⟪f v, u⟫_ℝ)
    (hpos : IsStrictlyPositiveOn (V₁ ⊔ V₂) f)
    {Δt : ℝ} (hΔt : 0 < Δt)
    (hcfl : Δt ≤ (1 - V₁.strengthenedCauchySchwarzConst V₂) * (explicitEnergySup f V₂)⁻¹)
    (u₁_init u₂_init : H) {d₁ l k : ℕ} (N : ℕ)
    (b₁ : Module.Basis (Fin d₁) ℝ V₁) (P : Matrix (Fin d₁) (Fin l) ℝ)
    (g_param : (Fin k → ℝ) → ℕ → H)
    (hg : ∀ n : ℕ, Continuous (fun w ↦ g_param w n)) :
    Continuous (podTrajectoryMap hdisj f hf hΔt u₁_init u₂_init N b₁ P g_param) := by
  rw [← continuousOn_univ]
  exact continuousOn_podTrajectoryMap hdisj f hf hsym hpos hΔt hcfl u₁_init u₂_init N b₁ P g_param
    Set.univ fun n ↦ (hg n).continuousOn

end SolutionAndTargetContinuity

end Papers.arxiv_2208_06790

end
