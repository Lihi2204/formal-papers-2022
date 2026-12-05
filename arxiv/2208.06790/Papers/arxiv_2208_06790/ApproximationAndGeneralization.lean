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

public import PaperLib.NumericalAnalysis.NeuralNetwork.UniversalApproximation
public import Papers.arxiv_2208_06790.BenchmarksAndErrata
public import Papers.arxiv_2208_06790.MultiscaleSpaces
public import Papers.arxiv_2208_06790.StabilityAndContinuity

/-!
# Universal Approximation, Generalization Error, and Hybrid Reconstruction

This module formalizes the neural-network approximation and generalization theorems of Section 3
(Universal Approximation in `\mathcal{N}_{k, D}^\sigma` — Theorem 3.1, Theorem 3.2, and the
uniform continuity generalization bound on compact parameter sets — Theorem 3.3), the hybrid
explicit-implicit trajectory reconstruction consistency, and a joint intended-domain non-vacuity
theorem for Yalchin Efendiev, Wing Tat Leung, Wenyuan Li, and Zecheng Zhang, *Hybrid
explicit-implicit learning for multiscale problems with time dependent source*
(`arXiv:2208.06790v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2208_06790.universal_approximation_neuralNetSpace`,
  `Papers.arxiv_2208_06790.universal_approximation_selu_neuralNetSpace`:
  universal approximation in `neuralNetSpace σ k D` (`\mathcal{N}_{k, D}^\sigma`, Theorem 3.1,
  `paper17.tex` lines 398–401) for general non-affine continuous activations `C¹` with nonzero
  derivative at one point, and specialized to SELU (`selu lam α` with `lam ≠ 0`).
* `Papers.arxiv_2208_06790.exists_neuralNetSpace_approx_podTrajectoryMap`,
  `Papers.arxiv_2208_06790.exists_neuralNetSpace_sSup_approx_podTrajectoryMap`:
  existence of `ĥ ∈ neuralNetSpace σ k (l * (N - 1))` approximating the partially explicit
  parameter-to-POD trajectory map `h = podTrajectoryMap ...` within `ε / 3` uniformly and in
  supremum norm on compact `W` (Theorem 3.2, `paper17.tex` lines 426–430).
* `Papers.arxiv_2208_06790.generalization_error_of_training_cover`,
  `Papers.arxiv_2208_06790.podTrajectoryMap_generalization_error`:
  uniform-continuity `δ`-net training-cover generalization error bound `< ε` on compact `W`
  (Theorem 3.3, `paper17.tex` lines 442–465).
* `Papers.arxiv_2208_06790.hybridLearnedTrajectory_fst_eq_podLift`,
  `Papers.arxiv_2208_06790.hybridLearnedTrajectory_eq_peTrajectory_of_exact_pod`:
  exact recovery of the reference partially explicit trajectory `peTrajectory` by
  `hybridLearnedTrajectory` when the network predicts `podTrajectoryMap` and `P` spans `V₁`.
* `Papers.arxiv_2208_06790.intended_domain_joint_satisfiability`:
  joint intended-domain non-vacuity witness showing that all hypotheses of the multiscale
  splitting, stability, continuity, universal approximation, and generalization theorems hold
  simultaneously on a concrete non-orthogonal CEM splitting with SELU activation and parametric
  well sources.

## Source correspondence

* `paper17.tex` (`arXiv:2208.06790v1`):
  * Section 3, Universal Approximation Theorem (Theorem 3.1, lines 398–401), Theorem 3.2
    (lines 426–430), Generalization Error Theorem and proof (Theorem 3.3, lines 442–465), and POD
    lifting `u_{H, 1}^n = P u_{H, 1}^{n, ′}` (line 370).
  * Section 4, `u_{H, l}` vs `u_{H, c}` (lines 538–549), SELU activation (line 551), and
    4-parameter / 10-parameter well sources (lines 565–606).
-/

public section

open scoped InnerProductSpace BigOperators Matrix
open PaperLib

namespace Papers.arxiv_2208_06790

/-! ### 1. Universal Approximation in `𝒩_{k, D}^σ` (`paper17.tex` lines 398–401) -/

section UniversalApproximation

/-- **Universal Approximation in `𝒩_{k, D}^σ` (`paper17.tex` lines 398–401).**
For any non-affine continuous activation `σ : ℝ → ℝ` that is `C¹` at at least one point with nonzero
derivative there, any compact set `W ⊆ Fin k → ℝ`, any `ℋ : (Fin k → ℝ) → (Fin D → ℝ)` continuous
on `W`, and any `ε > 0`, there exists a feedforward network `ĥ ∈ neuralNetSpace σ k D` such that
`‖ĥ w - ℋ w‖ < ε` (in the `l_∞` `Pi` norm on `Fin D → ℝ`) for all `w ∈ W`. -/
theorem universal_approximation_neuralNetSpace (k D : ℕ) {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hna : ¬ ∃ a b : ℝ, ∀ t : ℝ, σ t = a * t + b)
    (hcd : ∃ x₀ : ℝ, ContDiffAt ℝ 1 σ x₀ ∧ deriv σ x₀ ≠ 0)
    {W : Set (Fin k → ℝ)} (hW : IsCompact W) {ℋ : (Fin k → ℝ) → (Fin D → ℝ)}
    (hℋ : ContinuousOn ℋ W) {ε : ℝ} (hε : 0 < ε) :
    ∃ ĥ ∈ neuralNetSpace σ k D, ∀ w ∈ W, ‖ĥ w - ℋ w‖ < ε := by
  obtain ⟨Φ, hin, hout, happrox⟩ :=
    NeuralNetwork.exists_ann_realizeAt_sub_lt_of_contDiffAt k D hσ hna hcd hW hℋ hε
  refine ⟨Φ.realizeAt σ hin hout, ?_, happrox.2⟩
  exact (mem_neuralNetSpace_iff_exists_ann σ k D _).mpr ⟨Φ, hin, hout, rfl⟩

/-- Specialization of `universal_approximation_neuralNetSpace` to the Scaled Exponential Linear
Unit activation `selu lam α` (`paper17.tex` line 551) for any nonzero scale `lam ≠ 0` and
arbitrary parameter `α : ℝ`. -/
theorem universal_approximation_selu_neuralNetSpace (k D : ℕ) {lam : ℝ} (hlam : lam ≠ 0) (α : ℝ)
    {W : Set (Fin k → ℝ)} (hW : IsCompact W) {ℋ : (Fin k → ℝ) → (Fin D → ℝ)}
    (hℋ : ContinuousOn ℋ W) {ε : ℝ} (hε : 0 < ε) :
    ∃ ĥ ∈ neuralNetSpace (selu lam α) k D, ∀ w ∈ W, ‖ĥ w - ℋ w‖ < ε := by
  obtain ⟨hσ, hna, hcd⟩ := selu_universal_approx_hypotheses hlam α
  exact universal_approximation_neuralNetSpace k D hσ hna hcd hW hℋ hε

end UniversalApproximation

/-! ### 2. Approximation of the Parameter-to-POD Trajectory Map -/

section TrajectoryApproximation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma sSup_image_norm_sub_lt_of_isCompact {k D : ℕ} {W : Set (Fin k → ℝ)}
    (hW : IsCompact W) (hW_ne : W.Nonempty) {f g : (Fin k → ℝ) → (Fin D → ℝ)}
    (hf : ContinuousOn f W) (hg : ContinuousOn g W) {B : ℝ}
    (hpt : ∀ w ∈ W, ‖f w - g w‖ < B) :
    sSup ((fun w ↦ ‖f w - g w‖) '' W) < B := by
  have hcont : ContinuousOn (fun w ↦ ‖f w - g w‖) W := (hf.sub hg).norm
  obtain ⟨w₀, hw₀, hmax⟩ := hW.exists_isMaxOn hW_ne hcont
  have hle : sSup ((fun w ↦ ‖f w - g w‖) '' W) ≤ ‖f w₀ - g w₀‖ :=
    csSup_le (hW_ne.image _) (by rintro _ ⟨w, hw, rfl⟩; exact hmax hw)
  exact lt_of_le_of_lt hle (hpt w₀ hw₀)

/-- **Approximation of the Target Map `h` within `ε / 3` (`\label{theorem1}`, `paper17.tex`
lines 426–430).**
Under the CFL stability and continuity hypotheses of `continuousOn_podTrajectoryMap` and the
universal-approximation activation hypotheses on `σ`, for any `ε > 0` there exists
`ĥ ∈ neuralNetSpace σ k (l * (N - 1))` such that `‖ĥ w - h w‖ < ε / 3` for all `w ∈ W`. -/
theorem exists_neuralNetSpace_approx_podTrajectoryMap {V₁ V₂ : Submodule ℝ H}
    [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂] [Nontrivial V₂] (hdisj : V₁ ⊓ V₂ = ⊥)
    (f : H →ₗ[ℝ] H) (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ)
    (hsym : ∀ u ∈ V₁ ⊔ V₂, ∀ v ∈ V₁ ⊔ V₂, ⟪f u, v⟫_ℝ = ⟪f v, u⟫_ℝ)
    (hpos : IsStrictlyPositiveOn (V₁ ⊔ V₂) f)
    {Δt : ℝ} (hΔt : 0 < Δt)
    (hcfl : Δt ≤ (1 - V₁.strengthenedCauchySchwarzConst V₂) * (explicitEnergySup f V₂)⁻¹)
    (u₁_init u₂_init : H) {d₁ l k : ℕ} (N : ℕ)
    (b₁ : Module.Basis (Fin d₁) ℝ V₁) (P : Matrix (Fin d₁) (Fin l) ℝ)
    (g_param : (Fin k → ℝ) → ℕ → H) {W : Set (Fin k → ℝ)} (hW : IsCompact W)
    (hg : ∀ n : ℕ, ContinuousOn (fun w ↦ g_param w n) W)
    {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hna : ¬ ∃ a b : ℝ, ∀ t : ℝ, σ t = a * t + b)
    (hcd : ∃ x₀ : ℝ, ContDiffAt ℝ 1 σ x₀ ∧ deriv σ x₀ ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ĥ ∈ neuralNetSpace σ k (l * (N - 1)),
      ∀ w ∈ W, ‖ĥ w - podTrajectoryMap hdisj f hf hΔt u₁_init u₂_init N b₁ P g_param w‖ <
        ε / 3 := by
  have hh_cont : ContinuousOn (podTrajectoryMap hdisj f hf hΔt u₁_init u₂_init N b₁ P g_param) W :=
    continuousOn_podTrajectoryMap hdisj f hf hsym hpos hΔt hcfl u₁_init u₂_init N b₁ P g_param W hg
  exact universal_approximation_neuralNetSpace k (l * (N - 1)) hσ hna hcd hW hh_cont
    (by linarith)

/-- Supremum-norm version of `exists_neuralNetSpace_approx_podTrajectoryMap` on nonempty compact `W`
matching `\sup_{w ∈ W} ‖ĥ(w) - h(w)‖_{l_∞} < ε / 3` (`\label{theorem1}`, line 429). -/
theorem exists_neuralNetSpace_sSup_approx_podTrajectoryMap {V₁ V₂ : Submodule ℝ H}
    [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂] [Nontrivial V₂] (hdisj : V₁ ⊓ V₂ = ⊥)
    (f : H →ₗ[ℝ] H) (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ)
    (hsym : ∀ u ∈ V₁ ⊔ V₂, ∀ v ∈ V₁ ⊔ V₂, ⟪f u, v⟫_ℝ = ⟪f v, u⟫_ℝ)
    (hpos : IsStrictlyPositiveOn (V₁ ⊔ V₂) f)
    {Δt : ℝ} (hΔt : 0 < Δt)
    (hcfl : Δt ≤ (1 - V₁.strengthenedCauchySchwarzConst V₂) * (explicitEnergySup f V₂)⁻¹)
    (u₁_init u₂_init : H) {d₁ l k : ℕ} (N : ℕ)
    (b₁ : Module.Basis (Fin d₁) ℝ V₁) (P : Matrix (Fin d₁) (Fin l) ℝ)
    (g_param : (Fin k → ℝ) → ℕ → H) {W : Set (Fin k → ℝ)} (hW : IsCompact W)
    (hW_ne : W.Nonempty) (hg : ∀ n : ℕ, ContinuousOn (fun w ↦ g_param w n) W)
    {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hna : ¬ ∃ a b : ℝ, ∀ t : ℝ, σ t = a * t + b)
    (hcd : ∃ x₀ : ℝ, ContDiffAt ℝ 1 σ x₀ ∧ deriv σ x₀ ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ĥ ∈ neuralNetSpace σ k (l * (N - 1)),
      sSup ((fun w ↦
        ‖ĥ w - podTrajectoryMap hdisj f hf hΔt u₁_init u₂_init N b₁ P g_param w‖) '' W) <
        ε / 3 := by
  obtain ⟨ĥ, hĥ_mem, hĥ_pt⟩ :=
    exists_neuralNetSpace_approx_podTrajectoryMap hdisj f hf hsym hpos hΔt hcfl u₁_init u₂_init
      N b₁ P g_param hW hg hσ hna hcd hε
  have hh_cont : ContinuousOn (podTrajectoryMap hdisj f hf hΔt u₁_init u₂_init N b₁ P g_param) W :=
    continuousOn_podTrajectoryMap hdisj f hf hsym hpos hΔt hcfl u₁_init u₂_init N b₁ P g_param W hg
  have hĥ_cont : ContinuousOn ĥ W := (continuous_of_mem_neuralNetSpace hσ hĥ_mem).continuousOn
  exact ⟨ĥ, hĥ_mem, sSup_image_norm_sub_lt_of_isCompact hW hW_ne hĥ_cont hh_cont hĥ_pt⟩

end TrajectoryApproximation

/-! ### 3. Uniform Continuity and Training-Cover Generalization (`paper17.tex` lines 442–465) -/

section GeneralizationError

/-- **Generalization Error Bound via Uniform Continuity (`paper17.tex` lines 442–465).**
Let `W ⊆ Fin k → ℝ` be compact, `W_T ⊆ W` a training sample set, `h : (Fin k → ℝ) → (Fin D → ℝ)`
continuous on `W`, and `ĥ ∈ neuralNetSpace σ k D` a network (with continuous activation `σ`)
satisfying `‖ĥ w - h w‖ < ε / 3` on `W`. Then there exists `δ > 0` such that:
1. `ĥ` and `h` have `W`-oscillation strictly less than `ε / 3` at distance `< δ`; and
2. whenever every `w ∈ W` lies within distance `< δ` of some training sample `w_i ∈ W_T`, we have
   `‖ĥ w - h w‖ < ε` for all `w ∈ W` (and `sSup {‖ĥ w - h w‖ | w ∈ W} < ε` when `W.Nonempty`). -/
theorem generalization_error_of_training_cover {k D : ℕ} {W W_T : Set (Fin k → ℝ)}
    (hW : IsCompact W) (hWT : W_T ⊆ W) {h ĥ : (Fin k → ℝ) → (Fin D → ℝ)}
    (hh : ContinuousOn h W) {σ : ℝ → ℝ} (hσ : Continuous σ) (hĥ_mem : ĥ ∈ neuralNetSpace σ k D)
    {ε : ℝ} (hε : 0 < ε) (happrox : ∀ w ∈ W, ‖ĥ w - h w‖ < ε / 3) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ w' ∈ W, ∀ w'' ∈ W, ‖w' - w''‖ < δ →
        ‖ĥ w' - ĥ w''‖ < ε / 3 ∧ ‖h w' - h w''‖ < ε / 3) ∧
      ((∀ w ∈ W, ∃ w_i ∈ W_T, ‖w - w_i‖ < δ) →
        (∀ w ∈ W, ‖ĥ w - h w‖ < ε) ∧
        (W.Nonempty → sSup ((fun w ↦ ‖ĥ w - h w‖) '' W) < ε)) := by
  have hĥ_cont : ContinuousOn ĥ W := (continuous_of_mem_neuralNetSpace hσ hĥ_mem).continuousOn
  have huc_ĥ : UniformContinuousOn ĥ W := hW.uniformContinuousOn_of_continuous hĥ_cont
  have huc_h : UniformContinuousOn h W := hW.uniformContinuousOn_of_continuous hh
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp huc_ĥ (ε / 3) (by linarith)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.uniformContinuousOn_iff.mp huc_h (ε / 3) (by linarith)
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, ?_, ?_⟩
  · intro w' hw' w'' hw'' hdist
    rw [← dist_eq_norm] at hdist
    refine ⟨?_, ?_⟩
    · rw [← dist_eq_norm]
      exact hδ₁ w' hw' w'' hw'' (lt_of_lt_of_le hdist (min_le_left _ _))
    · rw [← dist_eq_norm]
      exact hδ₂ w' hw' w'' hw'' (lt_of_lt_of_le hdist (min_le_right _ _))
  · intro hcover
    have hpt : ∀ w ∈ W, ‖ĥ w - h w‖ < ε := by
      intro w hw
      obtain ⟨w_i, hw_i, hdist⟩ := hcover w hw
      have hw_iW : w_i ∈ W := hWT hw_i
      rw [← dist_eq_norm] at hdist
      have h1 : ‖ĥ w - ĥ w_i‖ < ε / 3 := by
        rw [← dist_eq_norm]
        exact hδ₁ w hw w_i hw_iW (lt_of_lt_of_le hdist (min_le_left _ _))
      have h2 : ‖ĥ w_i - h w_i‖ < ε / 3 := happrox w_i hw_iW
      have h3 : ‖h w_i - h w‖ < ε / 3 := by
        rw [dist_comm] at hdist
        rw [← dist_eq_norm]
        exact hδ₂ w_i hw_iW w hw (lt_of_lt_of_le hdist (min_le_right _ _))
      have htri : ‖ĥ w - h w‖ ≤ ‖ĥ w - ĥ w_i‖ + ‖ĥ w_i - h w_i‖ + ‖h w_i - h w‖ := by
        calc
          ‖ĥ w - h w‖ = ‖(ĥ w - ĥ w_i) + (ĥ w_i - h w_i) + (h w_i - h w)‖ := by
            congr 1; abel
          _ ≤ ‖(ĥ w - ĥ w_i) + (ĥ w_i - h w_i)‖ + ‖h w_i - h w‖ := norm_add_le _ _
          _ ≤ ‖ĥ w - ĥ w_i‖ + ‖ĥ w_i - h w_i‖ + ‖h w_i - h w‖ := by
            gcongr; exact norm_add_le _ _
      linarith
    exact ⟨hpt, fun hW_ne ↦ sSup_image_norm_sub_lt_of_isCompact hW hW_ne hĥ_cont hh hpt⟩

/-- **Combined Generalization Error Theorem for the Partially Explicit POD Target Map**
(`paper17.tex` lines 426–465): combines `exists_neuralNetSpace_approx_podTrajectoryMap` with
`generalization_error_of_training_cover` for `h = podTrajectoryMap ...`. -/
theorem podTrajectoryMap_generalization_error {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {V₁ V₂ : Submodule ℝ H} [FiniteDimensional ℝ V₁]
    [FiniteDimensional ℝ V₂] [Nontrivial V₂] (hdisj : V₁ ⊓ V₂ = ⊥) (f : H →ₗ[ℝ] H)
    (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ)
    (hsym : ∀ u ∈ V₁ ⊔ V₂, ∀ v ∈ V₁ ⊔ V₂, ⟪f u, v⟫_ℝ = ⟪f v, u⟫_ℝ)
    (hpos : IsStrictlyPositiveOn (V₁ ⊔ V₂) f) {Δt : ℝ} (hΔt : 0 < Δt)
    (hcfl : Δt ≤ (1 - V₁.strengthenedCauchySchwarzConst V₂) * (explicitEnergySup f V₂)⁻¹)
    (u₁_init u₂_init : H) {d₁ l k : ℕ} (N : ℕ) (b₁ : Module.Basis (Fin d₁) ℝ V₁)
    (P : Matrix (Fin d₁) (Fin l) ℝ) (g_param : (Fin k → ℝ) → ℕ → H)
    {W W_T : Set (Fin k → ℝ)} (hW : IsCompact W) (hWT : W_T ⊆ W)
    (hg : ∀ n : ℕ, ContinuousOn (fun w ↦ g_param w n) W)
    {σ : ℝ → ℝ} (hσ : Continuous σ) (hna : ¬ ∃ a b : ℝ, ∀ t : ℝ, σ t = a * t + b)
    (hcd : ∃ x₀ : ℝ, ContDiffAt ℝ 1 σ x₀ ∧ deriv σ x₀ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ ĥ ∈ neuralNetSpace σ k (l * (N - 1)), ∃ δ : ℝ, 0 < δ ∧
      ((∀ w ∈ W, ∃ w_i ∈ W_T, ‖w - w_i‖ < δ) →
        (∀ w ∈ W, ‖ĥ w - podTrajectoryMap hdisj f hf hΔt u₁_init u₂_init N b₁ P g_param w‖ < ε) ∧
        (W.Nonempty →
          sSup ((fun w ↦
            ‖ĥ w - podTrajectoryMap hdisj f hf hΔt u₁_init u₂_init N b₁ P g_param w‖) '' W) <
            ε)) := by
  obtain ⟨ĥ, hĥ_mem, hĥ_pt⟩ :=
    exists_neuralNetSpace_approx_podTrajectoryMap hdisj f hf hsym hpos hΔt hcfl u₁_init u₂_init
      N b₁ P g_param hW hg hσ hna hcd hε
  have hh_cont : ContinuousOn (podTrajectoryMap hdisj f hf hΔt u₁_init u₂_init N b₁ P g_param) W :=
    continuousOn_podTrajectoryMap hdisj f hf hsym hpos hΔt hcfl u₁_init u₂_init N b₁ P g_param W hg
  obtain ⟨δ, hδ_pos, _, hgen⟩ :=
    generalization_error_of_training_cover hW hWT hh_cont hσ hĥ_mem hε hĥ_pt
  exact ⟨ĥ, hĥ_mem, δ, hδ_pos, hgen⟩

end GeneralizationError

/-! ### 4. Hybrid Explicit-Implicit Reconstruction Consistency (`paper17.tex` lines 370, 538) -/

section HybridReconstruction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Unfolding formula for the implicit component `(hybridLearnedTrajectory ... (m + 2)).1` when
`m < N - 1`. -/
theorem hybridLearnedTrajectory_fst_eq_podLift {V₁ : Submodule ℝ H} (V₂ : Submodule ℝ H)
    [FiniteDimensional ℝ V₂] (f : H → H) (Δt : ℝ) (u₁_init u₂_init u₁_one u₂_one : H)
    {d₁ l N : ℕ} (b₁ : Module.Basis (Fin d₁) ℝ V₁) (P : Matrix (Fin d₁) (Fin l) ℝ)
    (pred : Fin (l * (N - 1)) → ℝ) (g : ℕ → H) {m : ℕ} (hm : m < N - 1) :
    (hybridLearnedTrajectory V₂ f Δt u₁_init u₂_init u₁_one u₂_one b₁ P pred g (m + 2)).1 =
      podLift b₁ P fun j : Fin l ↦ pred (podPackEquiv l N (⟨m, hm⟩, j)) := by
  rw [hybridLearnedTrajectory_succ_succ]
  dsimp only
  split_ifs
  rfl

/-- **Exact Hybrid Recovery on the POD Subspace (`paper17.tex` lines 370 and 538)**:
when `P *ᵥ (ReducedOrder.podCoordProj P c) = c` for all `c : Fin d₁ → ℝ` (lossless POD basis
spanning `V₁`) and `pred = podTrajectoryMap ... w`, the hybrid explicit-implicit trajectory
`hybridLearnedTrajectory` initialized with `(u_1^0, u_2^0)` and `(u_1^1, u_2^1)` equals the
reference partially explicit trajectory `peTrajectory` at every time step `n ≤ N`, with
`relErrorPercent` equal to `0` (`e_3 = e_4 = 0`). -/
theorem hybridLearnedTrajectory_eq_peTrajectory_of_exact_pod {V₁ V₂ : Submodule ℝ H}
    [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂] (hdisj : V₁ ⊓ V₂ = ⊥)
    (f : H →ₗ[ℝ] H) (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ) {Δt : ℝ} (hΔt : 0 < Δt)
    (u₁_init u₂_init : H) {d₁ l k : ℕ} (N : ℕ) (b₁ : Module.Basis (Fin d₁) ℝ V₁)
    (P : Matrix (Fin d₁) (Fin l) ℝ)
    (hP_span : ∀ c : Fin d₁ → ℝ, P *ᵥ (ReducedOrder.podCoordProj P c) = c)
    (g_param : (Fin k → ℝ) → ℕ → H) (w : Fin k → ℝ) {n : ℕ} (hn : n ≤ N) :
    let u₁_one := (peTrajectory hdisj f hf hΔt u₁_init u₂_init (g_param w) 1).1
    let u₂_one := (peTrajectory hdisj f hf hΔt u₁_init u₂_init (g_param w) 1).2
    let pred := podTrajectoryMap hdisj f hf hΔt u₁_init u₂_init N b₁ P g_param w
    hybridLearnedTrajectory V₂ f Δt u₁_init u₂_init u₁_one u₂_one b₁ P pred (g_param w) n =
      peTrajectory hdisj f hf hΔt u₁_init u₂_init (g_param w) n := by
  intro u₁_one u₂_one pred
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      match n with
      | 0 => simp only [hybridLearnedTrajectory_zero, peTrajectory_zero]
      | 1 => simp only [hybridLearnedTrajectory_one, u₁_one, u₂_one]
      | m + 2 =>
          have hm : m < N - 1 := by omega
          have hprev := ih m (by omega) (by omega)
          have hcurr := ih (m + 1) (by omega) (by omega)
          have hfst :
              (hybridLearnedTrajectory V₂ f Δt u₁_init u₂_init u₁_one u₂_one b₁ P pred
                (g_param w) (m + 2)).1 =
              (peTrajectory hdisj f hf hΔt u₁_init u₂_init (g_param w) (m + 2)).1 := by
            rw [hybridLearnedTrajectory_fst_eq_podLift V₂ f Δt u₁_init u₂_init u₁_one u₂_one b₁ P
              pred (g_param w) hm]
            have hcoord :
                (fun j : Fin l ↦ pred (podPackEquiv l N (⟨m, hm⟩, j))) =
                  ReducedOrder.podCoordProj P
                    (b₁.equivFun
                      ⟨(peTrajectory hdisj f hf hΔt u₁_init u₂_init (g_param w) (m + 2)).1,
                        peTrajectory_fst_mem hdisj f hf hΔt u₁_init u₂_init (g_param w)
                          (by omega)⟩) := by
              ext j
              simp only [pred, podTrajectoryMap_def, podTrajectoryProj_pack]
            rw [hcoord, podLift_def, hP_span, LinearEquiv.symm_apply_apply]
          have hsnd :
              (hybridLearnedTrajectory V₂ f Δt u₁_init u₂_init u₁_one u₂_one b₁ P pred
                (g_param w) (m + 2)).2 =
              (peTrajectory hdisj f hf hΔt u₁_init u₂_init (g_param w) (m + 2)).2 := by
            rw [hybridLearnedTrajectory_succ_succ]
            dsimp only
            split_ifs
            have hlift :
                (podLift b₁ P fun j : Fin l ↦ pred (podPackEquiv l N (⟨m, hm⟩, j))) =
                (peTrajectory hdisj f hf hΔt u₁_init u₂_init (g_param w) (m + 2)).1 := by
              have h1 := hybridLearnedTrajectory_fst_eq_podLift V₂ f Δt u₁_init u₂_init u₁_one
                u₂_one b₁ P pred (g_param w) hm
              exact h1.symm.trans hfst
            rw [hlift, hcurr, hprev, peTrajectory_succ_succ]
          exact Prod.ext hfst hsnd

end HybridReconstruction

/-! ### 5. Joint Intended-Domain Non-Vacuity Witness -/

section JointNonVacuity

private noncomputable def wellSourceR3 (T Δt : ℝ) (w : Fin 4 → ℝ) (n : ℕ) :
    EuclideanSpace ℝ (Fin 3) :=
  fourParamWellSource T w ![1 / 4, 1 / 4] ((n : ℝ) * Δt) • EuclideanSpace.single 0 1 +
    fourParamWellSource T w ![17 / 20, 17 / 20] ((n : ℝ) * Δt) • EuclideanSpace.single 1 1

private lemma continuous_wellSourceR3 (T Δt : ℝ) (n : ℕ) :
    Continuous fun w : Fin 4 → ℝ ↦ wellSourceR3 T Δt w n := by
  have h1 : Continuous fun w : Fin 4 → ℝ ↦
      fourParamWellSource T w ![1 / 4, 1 / 4] ((n : ℝ) * Δt) :=
    continuous_fourParamWellSource_param T ![1 / 4, 1 / 4] ((n : ℝ) * Δt)
  have h2 : Continuous fun w : Fin 4 → ℝ ↦
      fourParamWellSource T w ![17 / 20, 17 / 20] ((n : ℝ) * Δt) :=
    continuous_fourParamWellSource_param T ![17 / 20, 17 / 20] ((n : ℝ) * Δt)
  exact (h1.smul continuous_const).add (h2.smul continuous_const)

private noncomputable def rieszLinOpFin {d : ℕ}
    (a : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun u := ∑ i : Fin d, a u (EuclideanSpace.single i 1) • EuclideanSpace.single i 1
  map_add' u₁ u₂ := by
    simp only [map_add, LinearMap.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum,
      RingHom.id_apply]

private lemma inner_rieszLinOpFin_eq {d : ℕ}
    (a : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin d)))
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪rieszLinOpFin a u, v⟫_ℝ = a u v := by
  have hv : v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [EuclideanSpace.single, Finset.sum_apply, Pi.single_apply]
  calc
    ⟪rieszLinOpFin a u, v⟫_ℝ =
        ∑ i : Fin d, a u (EuclideanSpace.single i 1) * ⟪EuclideanSpace.single i 1, v⟫_ℝ := by
      simp only [rieszLinOpFin, LinearMap.coe_mk, AddHom.coe_mk, sum_inner, real_inner_smul_left]
    _ = ∑ i : Fin d, v i * a u (EuclideanSpace.single i 1) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [EuclideanSpace.inner_single_left, mul_comm]
    _ = a u (∑ i : Fin d, v i • EuclideanSpace.single i 1) := by
      simp [map_sum, map_smul, smul_eq_mul]
    _ = a u v := by rw [← hv]

/-- **Joint Intended-Domain Non-Vacuity Theorem**:
There exist a genuine non-orthogonal CEM multiscale splitting `(V₁, V₂)` in
`EuclideanSpace ℝ (Fin 3)` (generated by first- and second-stage local spectral eigenfunctions of a
symmetric positive-definite anisotropic energy bilinear form `a` against the `L²` inner product
`s`), a positive time step `Δt` strictly satisfying the CFL condition with `0 < γ < 1`, the SELU
activation `σ = selu (10507 / 10000) (16733 / 10000)`, the compact 4-parameter hypercube
`W = fourParamBox` (`[1, 10]^4`) with the Section 4 two-well source `fourParamWellSource`, and a
finite training sample set `W_T ⊆ W` such that **all** hypotheses and conclusions of the
multiscale splitting, stability, continuity, universal approximation, and generalization theorems
hold simultaneously with `< 1 / 10` supremum error. -/
theorem intended_domain_joint_satisfiability :
    ∃ (V₁ V₂ : Submodule ℝ (EuclideanSpace ℝ (Fin 3)))
      (hdisj : V₁ ⊓ V₂ = ⊥)
      (f : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      (hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ)
      (Δt : ℝ) (hΔt : 0 < Δt)
      (b₁ : Module.Basis (Fin (Module.finrank ℝ V₁)) ℝ V₁)
      (P : Matrix (Fin (Module.finrank ℝ V₁)) (Fin 1) ℝ)
      (g_param : (Fin 4 → ℝ) → ℕ → EuclideanSpace ℝ (Fin 3))
      (W_T : Set (Fin 4 → ℝ)),
      let σ := selu (10507 / 10000) (16733 / 10000)
      let γ := V₁.strengthenedCauchySchwarzConst V₂
      let h := podTrajectoryMap hdisj f hf hΔt 0 0 3 b₁ P g_param
      Nontrivial V₁ ∧ Nontrivial V₂ ∧ 0 < γ ∧ γ < 1 ∧
      IsStrictlyPositiveOn (V₁ ⊔ V₂) f ∧
      (∀ u ∈ V₁ ⊔ V₂, ∀ v ∈ V₁ ⊔ V₂, ⟪f u, v⟫_ℝ = ⟪f v, u⟫_ℝ) ∧
      Δt ≤ (1 - γ) * (explicitEnergySup f V₂)⁻¹ ∧
      W_T.Finite ∧ W_T ⊆ fourParamBox ∧
      ∃ ĥ ∈ neuralNetSpace σ 4 (1 * (3 - 1)),
        sSup ((fun w ↦ ‖ĥ w - h w‖) '' fourParamBox) < 1 / 10 := by
  obtain ⟨a, s, hs_sym, ha_pos, hs_top, ψ, ξ, V_loc₁, ha_sym, heig₁, heig₂, hcompat,
    hnt₁, hnt₂, hdisj, hγ_pos, hγ_lt⟩ := exists_nonorthogonal_cem_multiscale_spaces_fin3
  let V_top : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := ⊤
  let hs_pos : ∀ ν ∈ localAuxSpace ψ, ν ≠ 0 → 0 < s ν ν := fun ν _ hν ↦ hs_top ν trivial hν
  let V₁ := cemSpace (V_ov := fun _ : Fin 1 ↦ V_top) (fun _ ↦ le_top) (fun _ ↦ ha_pos) hs_sym
    (fun _ ↦ hs_pos) ψ
  let V₂ := secondMultiscaleSpace (V_ov := fun _ : Fin 1 ↦ V_top) (fun _ ↦ le_top)
    (fun _ ↦ le_top) (fun _ ↦ hcompat) (fun _ ↦ ha_pos) hs_sym (fun _ ↦ hs_pos) ξ
  let f : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := rieszLinOpFin a
  have hpos : IsStrictlyPositiveOn (V₁ ⊔ V₂) f :=
    (isStrictlyPositiveOn_iff _ _).mpr fun v _ hv ↦ by
      rw [inner_rieszLinOpFin_eq]; exact ha_pos v trivial hv
  have hpos₂ : IsStrictlyPositiveOn V₂ f :=
    (isStrictlyPositiveOn_iff V₂ f).mpr fun v₂ hv₂ hv0 ↦
      (isStrictlyPositiveOn_iff (V₁ ⊔ V₂) f).mp hpos v₂ (Submodule.mem_sup_right hv₂) hv0
  have hsym : ∀ u ∈ V₁ ⊔ V₂, ∀ v ∈ V₁ ⊔ V₂, ⟪f u, v⟫_ℝ = ⟪f v, u⟫_ℝ := fun u _ v _ ↦ by
    rw [inner_rieszLinOpFin_eq, inner_rieszLinOpFin_eq]; exact ha_sym.eq u v
  have hf : ∀ v ∈ V₁ ⊔ V₂, 0 ≤ ⟪f v, v⟫_ℝ := hpos.nonneg
  have hsup_pos : 0 < explicitEnergySup f V₂ := explicitEnergySup_pos hpos₂
  let γ := V₁.strengthenedCauchySchwarzConst V₂
  have h1mγ_pos : 0 < 1 - γ := sub_pos.mpr hγ_lt
  have hbound_pos : 0 < (1 - γ) * (explicitEnergySup f V₂)⁻¹ :=
    mul_pos h1mγ_pos (inv_pos.mpr hsup_pos)
  let Δt : ℝ := ((1 - γ) * (explicitEnergySup f V₂)⁻¹) / 2
  have hΔt_pos : 0 < Δt := div_pos hbound_pos two_pos
  have hcfl : Δt ≤ (1 - γ) * (explicitEnergySup f V₂)⁻¹ := by
    change ((1 - γ) * (explicitEnergySup f V₂)⁻¹) / 2 ≤ (1 - γ) * (explicitEnergySup f V₂)⁻¹
    linarith
  let b₁ : Module.Basis (Fin (Module.finrank ℝ V₁)) ℝ V₁ := Module.finBasis ℝ V₁
  let P : Matrix (Fin (Module.finrank ℝ V₁)) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let g_param : (Fin 4 → ℝ) → ℕ → EuclideanSpace ℝ (Fin 3) := wellSourceR3 (1 / 100) Δt
  have hg_cont : ∀ n : ℕ, ContinuousOn (fun w ↦ g_param w n) fourParamBox := fun n ↦
    (continuous_wellSourceR3 (1 / 100) Δt n).continuousOn
  have hlam : (10507 / 10000 : ℝ) ≠ 0 := by norm_num
  obtain ⟨hσ, hna, hcd⟩ := selu_universal_approx_hypotheses hlam (16733 / 10000)
  obtain ⟨ĥ, hĥ_mem, hĥ_sup⟩ :=
    exists_neuralNetSpace_sSup_approx_podTrajectoryMap hdisj f hf hsym hpos hΔt_pos hcfl 0 0 3
      b₁ P g_param isCompact_fourParamBox nonempty_fourParamBox hg_cont hσ hna hcd
      (by norm_num : (0 : ℝ) < 3 / 10)
  refine ⟨V₁, V₂, hdisj, f, hf, Δt, hΔt_pos, b₁, P, g_param, {fun _ ↦ 1},
    hnt₁, hnt₂, hγ_pos, hγ_lt, hpos, hsym, hcfl,
    Set.finite_singleton _,
    Set.singleton_subset_iff.mpr ((mem_fourParamBox_iff _).mpr fun _ ↦ ⟨le_rfl, by norm_num⟩),
    ⟨ĥ, hĥ_mem, ?_⟩⟩
  calc
    sSup ((fun w ↦ ‖ĥ w - podTrajectoryMap hdisj f hf hΔt_pos 0 0 3 b₁ P g_param w‖) ''
        fourParamBox) < (3 / 10 : ℝ) / 3 := hĥ_sup
    _ = 1 / 10 := by norm_num

end JointNonVacuity

end Papers.arxiv_2208_06790

end
