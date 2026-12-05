module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Caravelli, Fabio L. Traversa,
   Michele Bonnin, Fabrizio Bonani, "Projective Embedding of Dynamical Systems: uniform mean
   field equations", arXiv:2201.02355 (arXiv:2201.02355v1), https://arxiv.org/abs/2201.02355,
   DOI: https://doi.org/10.1016/j.physd.2023.133747. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2201_02355.MatrixMaps

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Projective Embedding of Dynamical Systems: Scalar Dynamics, Containment, and Lyapunov Decay

Linear exponential PEDS dynamics and scalar uniform mean-field embeddings from Sections 2, 3.1,
and 3.2 of Caravelli, Traversa, Bonnin, and Bonani, *Projective Embedding of Dynamical Systems:
uniform mean field equations* (`arXiv:2201.02355v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2201_02355.exp_smul_idempotent`,
  `Papers.arxiv_2201_02355.exp_smul_pedsLinear`,
  `Papers.arxiv_2201_02355.linearPedsTrajectory`,
  `Papers.arxiv_2201_02355.tendsto_linearPedsTrajectory_sub`,
  `Papers.arxiv_2201_02355.linearPedsTrajectory_sub_undamped_tendsto_ne_zero`.
- `Papers.arxiv_2201_02355.IsContainedDynamics`,
  `Papers.arxiv_2201_02355.prop_banality_comm_contained`,
  `Papers.arxiv_2201_02355.prop_banality_noncomm_contained`,
  `Papers.arxiv_2201_02355.not_contained_banality_comm_of_mulVec_ones_ne_ones`,
  `Papers.arxiv_2201_02355.not_contained_banality_noncomm_of_mulVec_ones_ne_ones`.
- `Papers.arxiv_2201_02355.standardDecay_isOmegaEligible`,
  `Papers.arxiv_2201_02355.prop_convergence1_comm`,
  `Papers.arxiv_2201_02355.prop_convergence1_noncomm`,
  `Papers.arxiv_2201_02355.prop_span`, `Papers.arxiv_2201_02355.lyapunov_hasDerivAt`,
  `Papers.arxiv_2201_02355.cor_lyapunov1`,
  `Papers.arxiv_2201_02355.generalizedDecayA_isOmegaEligible`,
  `Papers.arxiv_2201_02355.generalizedDecayB_isOmegaEligible`.

## Source correspondence

- `Draft_JNS.tex:191-245, 464-472` (Example 2.1, , Example 2.15):
  `exp_smul_idempotent`, `exp_smul_pedsLinear`, `linearPedsTrajectory`,
  `linearPedsTrajectory_hasDerivAt`, `mulVec_linearPedsTrajectory`,
  `tendsto_linearPedsTrajectory_sub`, `linearPedsTrajectory_sub_undamped_tendsto_ne_zero`,
  `pedsProjection_linearPedsTrajectory`, `linearPeds_rhs_eq_pedsForm`.
- `Draft_JNS.tex:527-558` (Definition 3.1 , Proposition 3.2
  ): `IsContainedDynamics`, `IsContainedTrajectory`,
  `prop_banality_comm_fixedPoint_iff`, `prop_banality_noncomm_fixedPoint_iff`,
  `prop_banality_comm_contained`, `prop_banality_noncomm_contained`,
  `not_contained_banality_comm_of_mulVec_ones_ne_ones`,
  `not_contained_banality_noncomm_of_mulVec_ones_ne_ones`.
- `Draft_JNS.tex:572-712` (Propositions 3.3–3.4, Corollary 3.5, Example 3.6):
  `standardDecay_isOmegaEligible`, `prop_convergence1_comm`, `prop_convergence1_noncomm`,
  `scalarPeds_transverse_eq_exp_smul`, `scalarPedsNoncomm_meanVal_hasDerivAt`,
  `logisticTwoDim_scalarPedsNoncommField_apply`, `logisticTwoDim_fixedPoint_iff`, `prop_span`,
  `lyapunov_hasDerivAt`, `cor_lyapunov1`, `generalizedDecayA_isOmegaEligible`,
  `generalizedDecayB_isOmegaEligible`.

## Formalization Notes

1. In Example 2.1 (–, `Draft_JNS.tex:211-222`), the complement
   component decays as `e^{-α t} (I - Ω) X(0) → 0` (`tendsto_linearPedsTrajectory_sub`), rather
   than retaining an undamped `(I - Ω) X(0)` term
   (`linearPedsTrajectory_sub_undamped_tendsto_ne_zero`).
2. In Proposition 3.2, decay-free trajectory containment requires
   `Ω *ᵥ 1 = 1` (`prop_banality_comm_contained`, `prop_banality_noncomm_contained`), while
   `Ω *ᵥ 1 ≠ 0` suffices for homogeneous equilibrium equivalence (see
   `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2201_02355

open Matrix Filter Set
open scoped BigOperators Topology

private lemma mul_one_sub_of_idempotent {N : ℕ} {Ω : Matrix (Fin N) (Fin N) ℝ}
    (hΩ : IsIdempotentElem Ω) : Ω * (1 - Ω) = 0 := by rw [mul_sub, mul_one, hΩ.eq, sub_self]
private lemma one_sub_mul_of_idempotent {N : ℕ} {Ω : Matrix (Fin N) (Fin N) ℝ}
    (hΩ : IsIdempotentElem Ω) : (1 - Ω) * Ω = 0 := by rw [sub_mul, one_mul, hΩ.eq, sub_self]
private lemma hasDerivAt_exp_const_mul (c t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (c * s)) (c * Real.exp (c * t)) t := by
  have h : HasDerivAt (fun s ↦ c * s) c t := by simpa using (hasDerivAt_id t).const_mul c
  simpa [mul_comm] using h.exp
private lemma hasDerivAt_mulVec {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    {X : ℝ → Fin N → ℝ} {X' : Fin N → ℝ} {t : ℝ} (hX : HasDerivAt X X' t) :
    HasDerivAt (fun s ↦ M *ᵥ X s) (M *ᵥ X') t := by
  rw [hasDerivAt_pi] at hX ⊢; intro i; simp only [Matrix.mulVec, dotProduct]
  exact HasDerivAt.fun_sum fun j _ ↦ (hX j).const_mul (M i j)
private lemma hasDerivAt_meanVal {N : ℕ} {X : ℝ → Fin N → ℝ} {X' : Fin N → ℝ} {t : ℝ}
    (hX : HasDerivAt X X' t) : HasDerivAt (fun s ↦ meanVal (X s)) (meanVal X') t := by
  rw [hasDerivAt_pi] at hX; simp only [meanVal_def]
  exact (HasDerivAt.fun_sum fun j _ ↦ hX j).const_mul (N : ℝ)⁻¹
private lemma linear_decay_eq_exp_smul {N : ℕ} {α : ℝ} {Y : ℝ → Fin N → ℝ}
    (hY : ∀ t : ℝ, HasDerivAt Y (-α • Y t) t) (t : ℝ) : Y t = Real.exp (-α * t) • Y 0 := by
  let g : ℝ → Fin N → ℝ := fun s ↦ Real.exp (α * s) • Y s
  have hg : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦
    ((hasDerivAt_exp_const_mul α s).smul (hY s)).congr_deriv
      (by ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; ring)
  have hg_eq : g t = g 0 := by
    ext i; have hi := fun s ↦ (hasDerivAt_pi.mp (hg s)) i
    exact is_const_of_deriv_eq_zero (fun s ↦ (hi s).differentiableAt) (fun s ↦ (hi s).deriv) t 0
  have hcancel : Real.exp (-α * t) • g t = Y t := by
    dsimp [g]; rw [smul_smul, ← Real.exp_add, show -α * t + α * t = 0 by ring,
      Real.exp_zero, one_smul]
  rw [← hcancel, hg_eq]; simp [g]
private lemma tendsto_exp_neg_mul_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) := by
  simpa [Function.comp_def, neg_mul] using
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop' hα tendsto_id)
private lemma hasSum_of_hasFPowerSeriesOnBall_top {a : ℕ → ℝ} {f : ℝ → ℝ}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ a) 0 ⊤) (x : ℝ) :
    HasSum (fun k : ℕ ↦ a k * x ^ k) (f x) := by
  have h := hf.hasSum (y := x) (by simp); rw [zero_add] at h
  exact h.congr_fun fun n ↦ by rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
private lemma hasFPowerSeriesOnBall_of_forall_ge_eq_zero {a : ℕ → ℝ} {f : ℝ → ℝ} (M : ℕ)
    (ha : ∀ k : ℕ, M ≤ k → a k = 0) (hf : ∀ x : ℝ, ∑ k ∈ Finset.range M, a k * x ^ k = f x) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ a) 0 ⊤ := by
  have hrad : (FormalMultilinearSeries.ofScalars ℝ a).radius = ⊤ :=
    (FormalMultilinearSeries.ofScalars ℝ a).radius_eq_top_of_forall_image_add_eq_zero M fun m ↦
      FormalMultilinearSeries.ofScalars_eq_zero_of_scalar_zero ℝ (ha (m + M) (Nat.le_add_left M m))
  refine ⟨hrad.ge, ENNReal.zero_lt_top, fun {y} _ ↦ ?_⟩
  rw [show (fun n : ℕ ↦ (FormalMultilinearSeries.ofScalars ℝ a) n fun _ : Fin n ↦ y) =
      fun n : ℕ ↦ a n * y ^ n from funext fun n ↦ by
        rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul], zero_add, ← hf y]
  exact hasSum_sum_of_ne_finset_zero fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk; rw [ha k hk, zero_mul]

/-! ### Projector matrix exponential and linear PEDS dynamics -/

/-- Matrix exponential identity `exp(a • Ω) = I + (e^a - 1) • Ω` for idempotent `Ω`. -/
theorem exp_smul_idempotent {N : ℕ} {Ω : Matrix (Fin N) (Fin N) ℝ}
    (hΩ : IsIdempotentElem Ω) (a : ℝ) : NormedSpace.exp (a • Ω) = 1 + (Real.exp a - 1) • Ω := by
  have hreal : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * a ^ n) (Real.exp a) := by
    simpa [Real.exp_eq_exp_ℝ, smul_eq_mul] using
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (𝔸 := ℝ) a)
  have hshift : HasSum (fun k : ℕ ↦ ((k + 1).factorial : ℝ)⁻¹ * a ^ (k + 1)) (Real.exp a - 1) := by
    simpa [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr hreal
  have hmat : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • (a • Ω) ^ n)
      (1 + (Real.exp a - 1) • Ω) := by
    rw [← hasSum_nat_add_iff' 1]; simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one,
      inv_one, pow_zero, one_smul, add_sub_cancel_left]
    exact (hshift.smul_const Ω).congr_fun fun k ↦ by rw [smul_pow, hΩ.pow_succ_eq k, smul_smul]
  rw [congr_fun (NormedSpace.exp_eq_tsum ℝ) (a • Ω), hmat.tsum_eq]

/-- Orthogonal-idempotent decomposition of `exp(t • (a • Ω - α • (I - Ω)))`. -/
theorem exp_smul_pedsLinear {N : ℕ} {Ω : Matrix (Fin N) (Fin N) ℝ}
    (hΩ : IsIdempotentElem Ω) (a α t : ℝ) : NormedSpace.exp (t • (a • Ω - α • (1 - Ω))) =
      Real.exp (-α * t) • (1 - Ω) + Real.exp (a * t) • Ω := by
  have hsplit : t • (a • Ω - α • (1 - Ω)) = (a * t) • Ω + (-α * t) • (1 - Ω) := by
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]; ring
  have hcomm : Commute ((a * t) • Ω) ((-α * t) • (1 - Ω)) := by
    change ((a * t) • Ω) * ((-α * t) • (1 - Ω)) = ((-α * t) • (1 - Ω)) * ((a * t) • Ω)
    rw [smul_mul_smul_comm, mul_one_sub_of_idempotent hΩ, smul_zero,
      smul_mul_smul_comm, one_sub_mul_of_idempotent hΩ, smul_zero]
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, exp_smul_idempotent hΩ (a * t),
    exp_smul_idempotent hΩ.one_sub (-α * t), mul_add, mul_one, add_mul, one_mul,
    smul_mul_smul_comm, mul_one_sub_of_idempotent hΩ, smul_zero, add_zero]
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Analytical trajectory `X(t) = exp(t • (a • Ω - α • (I - Ω))) *ᵥ (x₀ • b)` of the linear PEDS. -/
noncomputable def linearPedsTrajectory {N : ℕ} (Ω : Matrix (Fin N) (Fin N) ℝ)
    (a α x₀ : ℝ) (b : Fin N → ℝ) (t : ℝ) : Fin N → ℝ :=
  NormedSpace.exp (t • (a • Ω - α • (1 - Ω))) *ᵥ (x₀ • b)
theorem linearPedsTrajectory_def {N : ℕ} (Ω : Matrix (Fin N) (Fin N) ℝ)
    (a α x₀ : ℝ) (b : Fin N → ℝ) : linearPedsTrajectory Ω a α x₀ b =
      fun t ↦ NormedSpace.exp (t • (a • Ω - α • (1 - Ω))) *ᵥ (x₀ • b) := by rfl
@[simp, grind =] theorem linearPedsTrajectory_apply {N : ℕ} (Ω : Matrix (Fin N) (Fin N) ℝ)
    (a α x₀ : ℝ) (b : Fin N → ℝ) (t : ℝ) : linearPedsTrajectory Ω a α x₀ b t =
      NormedSpace.exp (t • (a • Ω - α • (1 - Ω))) *ᵥ (x₀ • b) := by rfl
/-- Initial condition `X(0) = x₀ • b` for `linearPedsTrajectory`. -/
theorem linearPedsTrajectory_zero {N : ℕ} (Ω : Matrix (Fin N) (Fin N) ℝ)
    (a α x₀ : ℝ) (b : Fin N → ℝ) : linearPedsTrajectory Ω a α x₀ b 0 = x₀ • b := by
  rw [linearPedsTrajectory_apply, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
private lemma linearPedsTrajectory_eq_decomp {N : ℕ} {Ω : Matrix (Fin N) (Fin N) ℝ}
    (hΩ : IsIdempotentElem Ω) (a α x₀ : ℝ) (b : Fin N → ℝ) (t : ℝ) :
    linearPedsTrajectory Ω a α x₀ b t =
      Real.exp (-α * t) • ((1 - Ω) *ᵥ (x₀ • b)) + (Real.exp (a * t) * x₀) • (Ω *ᵥ b) := by
  ext i; simp only [linearPedsTrajectory_apply, exp_smul_pedsLinear hΩ, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- `linearPedsTrajectory` solves `dX/dt = (a • Ω - α • (I - Ω)) *ᵥ X(t)` for all `t : ℝ`. -/
theorem linearPedsTrajectory_hasDerivAt {N : ℕ} {Ω : Matrix (Fin N) (Fin N) ℝ}
    (hΩ : IsIdempotentElem Ω) (a α x₀ : ℝ) (b : Fin N → ℝ) (t : ℝ) :
    HasDerivAt (linearPedsTrajectory Ω a α x₀ b)
      ((a • Ω - α • (1 - Ω)) *ᵥ linearPedsTrajectory Ω a α x₀ b t) t := by
  have hd1 := (hasDerivAt_exp_const_mul (-α) t).smul_const ((1 - Ω) *ᵥ (x₀ • b))
  have hd2 := ((hasDerivAt_exp_const_mul a t).mul_const x₀).smul_const (Ω *ᵥ b)
  rw [funext (linearPedsTrajectory_eq_decomp hΩ a α x₀ b)]; refine (hd1.add hd2).congr_deriv ?_
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub,
    Matrix.mulVec_smul, Matrix.one_mulVec, Matrix.mulVec_mulVec, sub_mul, one_mul, smul_mul_assoc,
    hΩ.eq]
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
/-- Projected trajectory identity `Ω *ᵥ X(t) = (e^{a t} x₀) • (Ω *ᵥ b)` when `Ω` is idempotent. -/
theorem mulVec_linearPedsTrajectory {N : ℕ} {Ω : Matrix (Fin N) (Fin N) ℝ}
    (hΩ : IsIdempotentElem Ω) (a α x₀ : ℝ) (b : Fin N → ℝ) (t : ℝ) :
    Ω *ᵥ linearPedsTrajectory Ω a α x₀ b t = (Real.exp (a * t) * x₀) • (Ω *ᵥ b) := by
  rw [linearPedsTrajectory_eq_decomp hΩ, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, mul_one_sub_of_idempotent hΩ, Matrix.zero_mulVec, smul_zero, zero_add,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, hΩ.eq]
/-- When `0 < α`, `X(t) - (e^{a t} x₀) • (Ω *ᵥ b)` converges to `0` as `t → +∞`. -/
theorem tendsto_linearPedsTrajectory_sub {N : ℕ} {Ω : Matrix (Fin N) (Fin N) ℝ}
    (hΩ : IsIdempotentElem Ω) (a : ℝ) {α : ℝ} (hα : 0 < α) (x₀ : ℝ) (b : Fin N → ℝ) :
    Tendsto (fun t ↦ linearPedsTrajectory Ω a α x₀ b t - (Real.exp (a * t) * x₀) • (Ω *ᵥ b))
      atTop (𝓝 0) := by
  simp_rw [linearPedsTrajectory_eq_decomp hΩ, add_sub_cancel_right]
  simpa using (tendsto_exp_neg_mul_atTop hα).smul_const ((1 - Ω) *ᵥ (x₀ • b))

/-- Explicit `N = 2` witness showing that when `(1 - Ω) *ᵥ (x₀ • b) ≠ 0`, subtracting the
undamped expression `(1 - Ω) *ᵥ (x₀ • b) + (e^{a t} x₀) • (Ω *ᵥ b)` from `linearPedsTrajectory`
converges to `-((1 - Ω) *ᵥ (x₀ • b)) ≠ 0` rather than `0` as `t → +∞`. -/
theorem linearPedsTrajectory_sub_undamped_tendsto_ne_zero :
    let Ω := uniformMeanFieldProj 2
    let b : Fin 2 → ℝ := ![2, 0]
    IsIdempotentElem Ω ∧ Ω *ᵥ b ≠ 0 ∧ pedsProjection Ω b = 1 ∧ (0 : ℝ) < 1 ∧
      ∃ v : Fin 2 → ℝ, v ≠ 0 ∧
        Tendsto (fun t ↦ linearPedsTrajectory Ω 0 1 1 b t -
          ((1 - Ω) *ᵥ ((1 : ℝ) • b) + (Real.exp (0 * t) * 1) • (Ω *ᵥ b))) atTop (𝓝 v) := by
  dsimp only
  set Ω := uniformMeanFieldProj 2
  set b : Fin 2 → ℝ := ![2, 0]
  have hΩ : IsIdempotentElem Ω := isIdempotentElem_uniformMeanFieldProj 2
  have hb_proj : pedsProjection Ω b = 1 := by
    rw [pedsProjection_uniformMeanFieldProj, meanVal_def, Fin.sum_univ_two]; norm_num [b]
  have hΩb : Ω *ᵥ b ≠ 0 := by
    rw [uniformMeanFieldProj_mulVec, meanVal_def, Fin.sum_univ_two]
    intro h; have h0 := congr_fun h 0; norm_num [b] at h0
  refine ⟨hΩ, hΩb, hb_proj, zero_lt_one, -((1 - Ω) *ᵥ ((1 : ℝ) • b)), ?_, ?_⟩
  · intro h; have h0 := congr_fun h 0
    rw [Pi.neg_apply, one_smul, one_sub_uniformMeanFieldProj_mulVec, Pi.sub_apply, Pi.smul_apply,
      onesVec_apply, smul_eq_mul, mul_one, meanVal_def, Fin.sum_univ_two] at h0
    norm_num [b] at h0
  · have hrew : (fun t ↦ linearPedsTrajectory Ω 0 1 1 b t -
        ((1 - Ω) *ᵥ ((1 : ℝ) • b) + (Real.exp (0 * t) * 1) • (Ω *ᵥ b))) =
        fun t ↦ (Real.exp (-1 * t) - 1) • ((1 - Ω) *ᵥ ((1 : ℝ) • b)) := by
      ext t i
      rw [linearPedsTrajectory_eq_decomp hΩ]
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hrew]
    simpa using ((tendsto_exp_neg_mul_atTop zero_lt_one).sub_const 1).smul_const
      ((1 - Ω) *ᵥ ((1 : ℝ) • b))
/-- If `pedsProjection Ω b = 1` and `Ω` is idempotent, `pedsProjection Ω (X(t)) = e^{a t} x₀`. -/
theorem pedsProjection_linearPedsTrajectory {N : ℕ} {Ω : Matrix (Fin N) (Fin N) ℝ}
    (hΩ : IsIdempotentElem Ω) (a α x₀ : ℝ) {b : Fin N → ℝ} (hb : pedsProjection Ω b = 1)
    (t : ℝ) : pedsProjection Ω (linearPedsTrajectory Ω a α x₀ b t) = Real.exp (a * t) * x₀ := by
  rw [pedsProjection_eq_meanVal_mulVec, mulVec_linearPedsTrajectory hΩ, meanVal_smul,
    ← pedsProjection_eq_meanVal_mulVec, hb, mul_one]
/-- PEDS canonical form rewrite for `(a • Ω - α • (I - Ω)) *ᵥ X` when `Ω` is idempotent. -/
theorem linearPeds_rhs_eq_pedsForm {N : ℕ} {Ω : Matrix (Fin N) (Fin N) ℝ}
    (hΩ : IsIdempotentElem Ω) (a α : ℝ) (X : Fin N → ℝ) : (a • Ω - α • (1 - Ω)) *ᵥ X =
      Ω *ᵥ ((a • (Ω * diagMat X)) *ᵥ onesVec N) + standardDecay α Ω X := by
  rw [standardDecay_def, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, diagMat_mulVec_ones,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, hΩ.eq, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, neg_smul, sub_eq_add_neg]

/-! ### Trajectory containment -/

/-- A trajectory `x : ℝ → Fin N_A → ℝ` is *contained* in `X : ℝ → Fin N_B → ℝ` (`N_A < N_B`) on
`I : Set ℝ` if there exists a linear map `P` with `P (X t) = x t` on `I`. -/
def IsContainedDynamics {N_A N_B : ℕ} (I : Set ℝ) (x : ℝ → Fin N_A → ℝ)
    (X : ℝ → Fin N_B → ℝ) : Prop :=
  N_A < N_B ∧ ∃ P : (Fin N_B → ℝ) →ₗ[ℝ] (Fin N_A → ℝ), ∀ t ∈ I, P (X t) = x t
theorem isContainedDynamics_def {N_A N_B : ℕ} (I : Set ℝ) (x : ℝ → Fin N_A → ℝ)
    (X : ℝ → Fin N_B → ℝ) : IsContainedDynamics I x X ↔
      N_A < N_B ∧ ∃ P : (Fin N_B → ℝ) →ₗ[ℝ] (Fin N_A → ℝ), ∀ t ∈ I, P (X t) = x t := by rfl
/-- Scalar (`N_A = 1`) characterization of `IsContainedDynamics` via linear functionals. -/
theorem isContainedDynamics_fin_one_iff {N : ℕ} (I : Set ℝ) (x : ℝ → ℝ) (X : ℝ → Fin N → ℝ) :
    IsContainedDynamics I (fun t (_ : Fin 1) ↦ x t) X ↔
      1 < N ∧ ∃ P : (Fin N → ℝ) →ₗ[ℝ] ℝ, ∀ t ∈ I, P (X t) = x t := by
  rw [isContainedDynamics_def]; refine and_congr_right fun _ ↦ ?_
  let e : (Fin 1 → ℝ) ≃ₗ[ℝ] ℝ := LinearEquiv.funUnique (Fin 1) ℝ ℝ
  exact ⟨fun ⟨P, hP⟩ ↦ ⟨e.toLinearMap.comp P, fun t ht ↦ by simpa [e] using congr_fun (hP t ht) 0⟩,
    fun ⟨P, hP⟩ ↦ ⟨e.symm.toLinearMap.comp P, fun t ht ↦ by
      ext i; fin_cases i; simpa [e] using hP t ht⟩⟩
/-- Global (`I = Set.univ`) trajectory containment of `x` inside `X`. -/
def IsContainedTrajectory {N_A N_B : ℕ} (x : ℝ → Fin N_A → ℝ) (X : ℝ → Fin N_B → ℝ) : Prop :=
  IsContainedDynamics Set.univ x X
theorem isContainedTrajectory_def {N_A N_B : ℕ} (x : ℝ → Fin N_A → ℝ) (X : ℝ → Fin N_B → ℝ) :
    IsContainedTrajectory x X ↔ IsContainedDynamics Set.univ x X := by rfl
@[simp, grind =] theorem isContainedTrajectory_iff {N_A N_B : ℕ}
    (x : ℝ → Fin N_A → ℝ) (X : ℝ → Fin N_B → ℝ) : IsContainedTrajectory x X ↔
      N_A < N_B ∧ ∃ P : (Fin N_B → ℝ) →ₗ[ℝ] (Fin N_A → ℝ), ∀ t : ℝ, P (X t) = x t := by
  simp [isContainedTrajectory_def, isContainedDynamics_def]

/-! ### Decay-free scalar PEDS embedding: homogeneous equilibria, containment, and counterexample -/

private lemma scalarCommMatrixMap_smul_ones {N : ℕ} {a : ℕ → ℝ} {f : ℝ → ℝ}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ a) 0 ⊤) (x : ℝ) :
    scalarCommMatrixMap a (x • onesVec N) = f x • (1 : Matrix (Fin N) (Fin N) ℝ) := by
  have hdiag := scalarCommMatrixMap_eq_diagMat (f := f) (X := x • onesVec N) fun _ ↦ by
    simpa using hasSum_of_hasFPowerSeriesOnBall_top hf x
  rw [hdiag, show (fun s : Fin N ↦ f ((x • onesVec N) s)) = f x • onesVec N by ext; simp,
    diagMat_smul_ones]
private lemma scalarNoncommMatrixMap_smul_ones {N : ℕ} {a : ℕ → ℝ} {f : ℝ → ℝ}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ a) 0 ⊤)
    {Ω : Matrix (Fin N) (Fin N) ℝ} (hΩ : IsIdempotentElem Ω) (x : ℝ) :
    scalarNoncommMatrixMap a Ω (x • onesVec N) = a 0 • 1 + (f x - a 0) • Ω := by
  have hshift : HasSum (fun k : ℕ ↦ a (k + 1) * x ^ (k + 1)) (f x - a 0) := by
    simpa [Finset.sum_range_one] using
      (hasSum_nat_add_iff' 1).mpr (hasSum_of_hasFPowerSeriesOnBall_top hf x)
  have hmat : HasSum (fun k : ℕ ↦ a k • (Ω * diagMat (x • onesVec N)) ^ k)
      (a 0 • 1 + (f x - a 0) • Ω) := by
    rw [← hasSum_nat_add_iff' 1]; simp only [Finset.sum_range_one, pow_zero, add_sub_cancel_left]
    exact (hshift.smul_const Ω).congr_fun fun k ↦ by
      rw [diagMat_smul_ones, mul_smul_comm, mul_one, smul_pow, hΩ.pow_succ_eq k, smul_smul]
  rw [scalarNoncommMatrixMap_def, hmat.tsum_eq]

/-- On homogeneous states `x • 1`, `scalarPedsCommField` equals `f(x) • (Ω *ᵥ 1) + G(x • 1)`. -/
theorem scalarPedsCommField_smul_ones {N : ℕ} {a : ℕ → ℝ} {f : ℝ → ℝ}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ a) 0 ⊤)
    (Ω : Matrix (Fin N) (Fin N) ℝ) (G : (Fin N → ℝ) → (Fin N → ℝ)) (x : ℝ) :
    scalarPedsCommField a Ω G (onesVec N) (x • onesVec N) =
      f x • (Ω *ᵥ onesVec N) + G (x • onesVec N) := by
  rw [scalarPedsCommField_apply, scalarCommMatrixMap_smul_ones hf, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.mulVec_smul]
/-- On homogeneous states `x • 1` (`Ω² = Ω`), `scalarPedsNoncommField` equals
`f(x) • (Ω *ᵥ 1) + G(x • 1)`. -/
theorem scalarPedsNoncommField_smul_ones {N : ℕ} {a : ℕ → ℝ} {f : ℝ → ℝ}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ a) 0 ⊤)
    {Ω : Matrix (Fin N) (Fin N) ℝ} (hΩ : IsIdempotentElem Ω)
    (G : (Fin N → ℝ) → (Fin N → ℝ)) (x : ℝ) :
    scalarPedsNoncommField a Ω G (onesVec N) (x • onesVec N) =
      f x • (Ω *ᵥ onesVec N) + G (x • onesVec N) := by
  rw [scalarPedsNoncommField_apply, scalarNoncommMatrixMap_smul_ones hf hΩ, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add,
    Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hΩ.eq, ← add_smul, add_sub_cancel]
/-- Homogeneous equilibrium equivalence for decay-free commutative scalar PEDS (`Ω *ᵥ 1 ≠ 0`). -/
theorem prop_banality_comm_fixedPoint_iff {N : ℕ} {a : ℕ → ℝ} {f : ℝ → ℝ}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ a) 0 ⊤)
    {Ω : Matrix (Fin N) (Fin N) ℝ} (hΩ1 : Ω *ᵥ onesVec N ≠ 0) (xStar : ℝ) :
    scalarPedsCommField a Ω (fun _ ↦ 0) (onesVec N) (xStar • onesVec N) = 0 ↔ f xStar = 0 := by
  rw [scalarPedsCommField_smul_ones hf, add_zero, smul_eq_zero]; exact or_iff_left hΩ1
/-- Homogeneous equilibrium equivalence for the decay-free non-commutative scalar PEDS. -/
theorem prop_banality_noncomm_fixedPoint_iff {N : ℕ} {a : ℕ → ℝ} {f : ℝ → ℝ}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ a) 0 ⊤)
    {Ω : Matrix (Fin N) (Fin N) ℝ} (hΩ : IsIdempotentElem Ω) (hΩ1 : Ω *ᵥ onesVec N ≠ 0)
    (xStar : ℝ) :
    scalarPedsNoncommField a Ω (fun _ ↦ 0) (onesVec N) (xStar • onesVec N) = 0 ↔ f xStar = 0 := by
  rw [scalarPedsNoncommField_smul_ones hf hΩ, add_zero, smul_eq_zero]; exact or_iff_left hΩ1

private lemma contained_of_smul_ones {N : ℕ} (hN : 1 < N) {f : ℝ → ℝ}
    {V : (Fin N → ℝ) → Fin N → ℝ} {Ω : Matrix (Fin N) (Fin N) ℝ}
    (hones : Ω *ᵥ onesVec N = onesVec N) (hV : ∀ x : ℝ, V (x • onesVec N) = f x • onesVec N)
    {I : Set ℝ} {x : ℝ → ℝ} (hx : ∀ t ∈ I, HasDerivAt x (f (x t)) t) :
    (∀ t ∈ I, HasDerivAt (fun s ↦ x s • onesVec N) (V (x t • onesVec N)) t) ∧
      (∀ t : ℝ, pedsProjectionLinearMap Ω (x t • onesVec N) = x t) ∧
      IsContainedDynamics I (fun t (_ : Fin 1) ↦ x t) (fun t ↦ x t • onesVec N) := by
  have : NeZero N := ⟨by omega⟩
  have hproj : ∀ t : ℝ, pedsProjectionLinearMap Ω (x t • onesVec N) = x t := fun t ↦ by
    rw [pedsProjectionLinearMap_apply, pedsProjection_eq_meanVal_mulVec, Matrix.mulVec_smul,
      hones, meanVal_smul_ones]
  exact ⟨fun t ht ↦ by rw [hV (x t)]; exact (hx t ht).smul_const (onesVec N), hproj,
    (isContainedDynamics_fin_one_iff I x _).mpr ⟨hN, pedsProjectionLinearMap Ω, fun t _ ↦ hproj t⟩⟩
/-- Trajectory containment for the decay-free commutative scalar PEDS under `Ω *ᵥ 1 = 1`. -/
theorem prop_banality_comm_contained {N : ℕ} (hN : 1 < N) {a : ℕ → ℝ} {f : ℝ → ℝ}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ a) 0 ⊤)
    {Ω : Matrix (Fin N) (Fin N) ℝ} (hones : Ω *ᵥ onesVec N = onesVec N)
    {I : Set ℝ} {x : ℝ → ℝ} (hx : ∀ t ∈ I, HasDerivAt x (f (x t)) t) :
    (∀ t ∈ I, HasDerivAt (fun s ↦ x s • onesVec N)
        (scalarPedsCommField a Ω (fun _ ↦ 0) (onesVec N) (x t • onesVec N)) t) ∧
      (∀ t : ℝ, pedsProjectionLinearMap Ω (x t • onesVec N) = x t) ∧
      IsContainedDynamics I (fun t (_ : Fin 1) ↦ x t) (fun t ↦ x t • onesVec N) :=
  contained_of_smul_ones hN hones
    (fun y ↦ by rw [scalarPedsCommField_smul_ones hf, hones, add_zero]) hx
/-- Trajectory containment for decay-free non-commutative scalar PEDS (`Ω² = Ω`, `Ω *ᵥ 1 = 1`). -/
theorem prop_banality_noncomm_contained {N : ℕ} (hN : 1 < N) {a : ℕ → ℝ} {f : ℝ → ℝ}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ a) 0 ⊤)
    {Ω : Matrix (Fin N) (Fin N) ℝ} (hΩ : IsIdempotentElem Ω) (hones : Ω *ᵥ onesVec N = onesVec N)
    {I : Set ℝ} {x : ℝ → ℝ} (hx : ∀ t ∈ I, HasDerivAt x (f (x t)) t) :
    (∀ t ∈ I, HasDerivAt (fun s ↦ x s • onesVec N)
        (scalarPedsNoncommField a Ω (fun _ ↦ 0) (onesVec N) (x t • onesVec N)) t) ∧
      (∀ t : ℝ, pedsProjectionLinearMap Ω (x t • onesVec N) = x t) ∧
      IsContainedDynamics I (fun t (_ : Fin 1) ↦ x t) (fun t ↦ x t • onesVec N) :=
  contained_of_smul_ones hN hones
    (fun y ↦ by rw [scalarPedsNoncommField_smul_ones hf hΩ, hones, add_zero]) hx

private lemma hasDerivAt_tan_one_add_sq {t : ℝ}
    (ht : t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt Real.tan (1 + Real.tan t ^ 2) t := by
  have hcos : Real.cos t ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo ht)
  refine (Real.hasDerivAt_tan_of_mem_Ioo ht).congr_deriv ?_
  have hsq : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := by simp
  rw [Real.tan_eq_sin_div_cos, div_pow]; field_simp [hcos]; linarith
private lemma riccati_not_affine_tan {u : ℝ → ℝ} {K p₀ c₀ : ℝ} (hK : 1 ≤ K)
    (hu : ∀ t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), HasDerivAt u (u t ^ 2 - K) t)
    (heq : ∀ t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), p₀ * u t + c₀ = Real.tan t) : False := by
  set I := Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
  have h0 : (0 : ℝ) ∈ I := ⟨by linarith [Real.pi_pos], half_pos Real.pi_pos⟩
  have h1 : ∀ t ∈ I, p₀ * (u t ^ 2 - K) = 1 + Real.tan t ^ 2 := fun t ht ↦
    (((hu t ht).const_mul p₀).add_const c₀).unique
      ((hasDerivAt_tan_one_add_sq ht).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) heq))
  have h1_zero : p₀ * (u 0 ^ 2 - K) = 1 := by simpa [Real.tan_zero] using h1 0 h0
  have hd_u2 : ∀ t ∈ I, HasDerivAt (fun s ↦ u s ^ 2 - K)
      (2 * u t * (u t ^ 2 - K)) t := fun t ht ↦ by
    simpa only [sq] using (((hu t ht).fun_mul (hu t ht)).sub_const K).congr_deriv (by ring)
  have hd_tan2 : ∀ t ∈ I, HasDerivAt (fun s ↦ 1 + Real.tan s ^ 2)
      (2 * Real.tan t * (1 + Real.tan t ^ 2)) t := fun t ht ↦ by
    simpa only [sq] using (((hasDerivAt_tan_one_add_sq ht).fun_mul
      (hasDerivAt_tan_one_add_sq ht)).const_add 1).congr_deriv (by ring)
  have h2 : ∀ t ∈ I, (2 * p₀ * u t) * (u t ^ 2 - K) =
      (2 * Real.tan t) * (1 + Real.tan t ^ 2) := fun t ht ↦ by
    have hdL : HasDerivAt (fun s ↦ p₀ * (u s ^ 2 - K)) ((2 * p₀ * u t) * (u t ^ 2 - K)) t := by
      simpa [mul_assoc, mul_left_comm] using (hd_u2 t ht).const_mul p₀
    exact hdL.unique ((hd_tan2 t ht).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) h1))
  have hu0 : u 0 = 0 := by have h2_zero := h2 0 h0; rw [Real.tan_zero] at h2_zero; nlinarith
  have hd_lhs2 := ((hu 0 h0).const_mul (2 * p₀)).fun_mul (hd_u2 0 h0)
  have hd_rhs2 := ((hasDerivAt_tan_one_add_sq h0).const_mul 2).fun_mul (hd_tan2 0 h0)
  have h3 := hd_lhs2.unique (hd_rhs2.congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds h0) h2))
  rw [hu0] at h1_zero h3; rw [Real.tan_zero] at h3; nlinarith
private lemma not_contained_of_riccati_row {V : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hV1 : ∀ Y : Fin 2 → ℝ, V Y 1 = 0)
    (hV0 : ∀ c : ℝ, ∃ shift K : ℝ, 1 ≤ K ∧ ∀ y : ℝ, V ![y, c] 0 = (y - shift) ^ 2 - K) :
    ¬ ∃ (X : ℝ → Fin 2 → ℝ) (P : (Fin 2 → ℝ) →ₗ[ℝ] ℝ),
      (∀ t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), HasDerivAt X (V (X t)) t) ∧
      (∀ t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), P (X t) = Real.tan t) := by
  set I := Set.Ioo (-(Real.pi / 2)) (Real.pi / 2); rintro ⟨X, P, hX, hP⟩
  have h0_mem : (0 : ℝ) ∈ I := ⟨by linarith [Real.pi_pos], half_pos Real.pi_pos⟩
  have hx1 : ∀ t ∈ I, HasDerivAt (fun s ↦ X s 1) 0 t := fun t ht ↦ by
    simpa [hV1 (X t)] using (hasDerivAt_pi.mp (hX t ht)) 1
  have hc : ∀ t ∈ I, X t 1 = X 0 1 := fun t ht ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo _ _).isPreconnected
      (fun s hs ↦ (hx1 s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hx1 s hs).deriv) ht h0_mem
  obtain ⟨shift, K, hK, hric⟩ := hV0 (X 0 1)
  have hu : ∀ t ∈ I, HasDerivAt (fun s ↦ X s 0 - shift) ((X t 0 - shift) ^ 2 - K) t := fun t ht ↦ by
    refine (((hasDerivAt_pi.mp (hX t ht)) 0).sub_const shift).congr_deriv ?_
    rw [show X t = ![X t 0, X 0 1] by ext i; fin_cases i <;> simp [hc t ht], hric (X t 0)]; rfl
  have hlin : ∀ t ∈ I, P (Pi.single 0 1) * (X t 0 - shift) +
      (P (Pi.single 0 1) * shift + P (Pi.single 1 1) * X 0 1) = Real.tan t := fun t ht ↦ by
    have hPt := hP t ht
    rw [show X t = X t 0 • Pi.single 0 1 + X t 1 • Pi.single 1 1 by ext i; fin_cases i <;> simp,
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hc t ht] at hPt; linarith
  exact riccati_not_affine_tan hK hu hlin
private lemma banality_counterexample_base :
    IsIdempotentElem (Matrix.of ![![1, -2], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (Matrix.of ![![1, -2], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ onesVec 2 ≠ 0 ∧
      HasFPowerSeriesOnBall (fun x : ℝ ↦ 1 + x ^ 2)
        (FormalMultilinearSeries.ofScalars ℝ
          (fun k ↦ if k = 0 then (1 : ℝ) else if k = 2 then 1 else 0)) 0 ⊤ := by
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    fun h ↦ ?_, hasFPowerSeriesOnBall_of_forall_ge_eq_zero 3
      (fun _ hk ↦ by split_ifs <;> first | rfl | omega) fun x ↦ by simp [Finset.sum_range_succ]⟩
  have h0 := congr_fun h 0; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0; norm_num at h0

/-- Counterexample showing that under `Ω² = Ω` and `Ω *ᵥ 1 ≠ 0` without `Ω *ᵥ 1 = 1`, the
decay-free commutative scalar PEDS system need not contain all analytic target trajectories. -/
theorem not_contained_banality_comm_of_mulVec_ones_ne_ones :
    let Ω : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -2], ![0, 0]]
    let a : ℕ → ℝ := fun k ↦ if k = 0 then 1 else if k = 2 then 1 else 0
    let f : ℝ → ℝ := fun x ↦ 1 + x ^ 2; let I : Set ℝ := Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
    IsIdempotentElem Ω ∧ Ω *ᵥ onesVec 2 ≠ 0 ∧
      HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ a) 0 ⊤ ∧
      Real.tan 0 = 0 ∧ (∀ t ∈ I, HasDerivAt Real.tan (f (Real.tan t)) t) ∧
      ¬ ∃ (X : ℝ → Fin 2 → ℝ) (P : (Fin 2 → ℝ) →ₗ[ℝ] ℝ),
        (∀ t ∈ I, HasDerivAt X (scalarPedsCommField a Ω (fun _ ↦ 0) (onesVec 2) (X t)) t) ∧
        (∀ t ∈ I, P (X t) = Real.tan t) := by
  obtain ⟨hΩ1, hΩ2, hf⟩ := banality_counterexample_base
  refine ⟨hΩ1, hΩ2, hf, Real.tan_zero, fun t ht ↦ hasDerivAt_tan_one_add_sq ht, ?_⟩
  set Ω : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -2], ![0, 0]]
  set a : ℕ → ℝ := fun k ↦ if k = 0 then 1 else if k = 2 then 1 else 0
  have hfield : ∀ Y : Fin 2 → ℝ, scalarPedsCommField a Ω (fun _ ↦ 0) (onesVec 2) Y =
      ![-1 + Y 0 ^ 2 - 2 * Y 1 ^ 2, 0] := fun Y ↦ by
    rw [scalarPedsCommField_apply, scalarCommMatrixMap_eq_diagMat (f := fun x ↦ 1 + x ^ 2)
      (fun s ↦ hasSum_of_hasFPowerSeriesOnBall_top hf (Y s)), diagMat_mulVec_ones, add_zero]
    ext i; fin_cases i <;> simp [Ω, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  refine not_contained_of_riccati_row (fun Y ↦ by rw [hfield Y]; rfl) fun c ↦
    ⟨0, 1 + 2 * c ^ 2, by nlinarith [sq_nonneg c], fun y ↦ ?_⟩
  rw [hfield ![y, c]]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Counterexample showing that under `Ω² = Ω` and `Ω *ᵥ 1 ≠ 0` without `Ω *ᵥ 1 = 1`, the
decay-free non-commutative scalar PEDS system need not contain all analytic target trajectories. -/
theorem not_contained_banality_noncomm_of_mulVec_ones_ne_ones :
    let Ω : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -2], ![0, 0]]
    let a : ℕ → ℝ := fun k ↦ if k = 0 then 1 else if k = 2 then 1 else 0
    let f : ℝ → ℝ := fun x ↦ 1 + x ^ 2; let I : Set ℝ := Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
    IsIdempotentElem Ω ∧ Ω *ᵥ onesVec 2 ≠ 0 ∧
      HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ a) 0 ⊤ ∧
      Real.tan 0 = 0 ∧ (∀ t ∈ I, HasDerivAt Real.tan (f (Real.tan t)) t) ∧
      ¬ ∃ (X : ℝ → Fin 2 → ℝ) (P : (Fin 2 → ℝ) →ₗ[ℝ] ℝ),
        (∀ t ∈ I, HasDerivAt X (scalarPedsNoncommField a Ω (fun _ ↦ 0) (onesVec 2) (X t)) t) ∧
        (∀ t ∈ I, P (X t) = Real.tan t) := by
  obtain ⟨hΩ1, hΩ2, hf⟩ := banality_counterexample_base
  refine ⟨hΩ1, hΩ2, hf, Real.tan_zero, fun t ht ↦ hasDerivAt_tan_one_add_sq ht, ?_⟩
  set Ω : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -2], ![0, 0]]
  set a : ℕ → ℝ := fun k ↦ if k = 0 then 1 else if k = 2 then 1 else 0
  have hfield : ∀ Y : Fin 2 → ℝ, scalarPedsNoncommField a Ω (fun _ ↦ 0) (onesVec 2) Y =
      ![-1 + Y 0 ^ 2 - 2 * Y 0 * Y 1, 0] := fun Y ↦ by
    have hmap : scalarNoncommMatrixMap a Ω Y = 1 + (Ω * diagMat Y) ^ 2 := by
      rw [scalarNoncommMatrixMap_def, tsum_eq_sum (s := Finset.range 3) fun k hk ↦ by
        rw [Finset.mem_range, not_lt] at hk
        rw [show a k = 0 by dsimp [a]; split_ifs <;> first | rfl | omega, zero_smul]]
      simp [Finset.sum_range_succ, a]
    have h1 : (Ω * diagMat Y) *ᵥ onesVec 2 = ![Y 0 - 2 * Y 1, 0] := by
      rw [← Matrix.mulVec_mulVec, diagMat_mulVec_ones]
      ext i; fin_cases i <;> simp [Ω, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    have h2 : ((Ω * diagMat Y) ^ 2) *ᵥ onesVec 2 = ![Y 0 * (Y 0 - 2 * Y 1), 0] := by
      rw [sq, ← Matrix.mulVec_mulVec, h1, ← Matrix.mulVec_mulVec]; ext i; fin_cases i <;>
        simp [Ω, diagMat_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [scalarPedsNoncommField_apply, hmap, add_zero, Matrix.add_mulVec, Matrix.one_mulVec, h2]
    ext i; fin_cases i <;> simp [Ω, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  refine not_contained_of_riccati_row (fun Y ↦ by rw [hfield Y]; rfl) fun c ↦
    ⟨c, 1 + c ^ 2, by nlinarith [sq_nonneg c], fun y ↦ ?_⟩
  rw [hfield ![y, c]]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-! ### Convergence to the mean, decoupled equations, and two-dimensional logistic example -/

/-- For any idempotent matrix `Ω` and decay rate `0 < α`, `standardDecay α Ω` is `Ω`-eligible. -/
theorem standardDecay_isOmegaEligible {N : ℕ} {Ω : Matrix (Fin N) (Fin N) ℝ}
    (hΩ : IsIdempotentElem Ω) {α : ℝ} (hα : 0 < α) : IsOmegaEligible Ω (standardDecay α Ω) := by
  rw [isOmegaEligible_def]; intro X hderiv
  refine ⟨by simp_rw [mulVec_standardDecay_of_isIdempotentElem α hΩ]; exact tendsto_const_nhds, ?_⟩
  have hlin : ∀ t : ℝ, HasDerivAt (fun s ↦ (1 - Ω) *ᵥ X s) (-α • ((1 - Ω) *ᵥ X t)) t := fun t ↦
    (hderiv t).congr_deriv (by
      rw [standardDecay_def, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hΩ.one_sub.eq])
  rw [funext (linear_decay_eq_exp_smul hlin)]
  simpa using (tendsto_exp_neg_mul_atTop hα).smul_const ((1 - Ω) *ᵥ X 0)

private lemma scalarNoncommMatrixMap_uniformMeanFieldProj_mulVec_ones {N : ℕ} {a : ℕ → ℝ}
    {f : ℝ → ℝ} (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ a) 0 ⊤)
    (X : Fin N → ℝ) : scalarNoncommMatrixMap a (uniformMeanFieldProj N) X *ᵥ onesVec N =
      f (meanVal X) • onesVec N := by
  have hshift_mul : HasSum (fun k : ℕ ↦ a (k + 1) * meanVal X ^ (k + 1)) (f (meanVal X) - a 0) := by
    simpa [Finset.sum_range_one] using
      (hasSum_nat_add_iff' 1).mpr (hasSum_of_hasFPowerSeriesOnBall_top hf (meanVal X))
  have hsum_shift : Summable (fun k : ℕ ↦ a (k + 1) * meanVal X ^ k) := by
    by_cases hy : meanVal X = 0
    · rw [hy]; exact (hasSum_sum_of_ne_finset_zero (s := {0}) fun k hk ↦ by
        rw [Finset.mem_singleton] at hk; rw [zero_pow hk, mul_zero]).summable
    · exact ((hshift_mul.mul_right (meanVal X)⁻¹).congr_fun fun k ↦ by
        rw [pow_succ, mul_assoc, mul_assoc, mul_inv_cancel₀ hy, mul_one]).summable
  let c : ℝ := ∑' k : ℕ, a (k + 1) * meanVal X ^ k
  have hc_mul : c * meanVal X = f (meanVal X) - a 0 :=
    ((hsum_shift.hasSum.mul_right (meanVal X)).congr_fun fun k ↦ by
      rw [pow_succ, mul_assoc]).unique hshift_mul
  have hmat_sum : HasSum (fun k : ℕ ↦ a k • (uniformMeanFieldProj N * diagMat X) ^ k)
      (a 0 • 1 + c • (uniformMeanFieldProj N * diagMat X)) := by
    rw [← hasSum_nat_add_iff' 1]; simp only [Finset.sum_range_one, pow_zero, add_sub_cancel_left]
    exact (hsum_shift.hasSum.smul_const (uniformMeanFieldProj N * diagMat X)).congr_fun fun k ↦ by
      rw [pow_succ_uniformMeanFieldProj_mul_diagMat, smul_smul]
  rw [scalarNoncommMatrixMap_def, hmat_sum.tsum_eq, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, diagMat_mulVec_ones,
    uniformMeanFieldProj_mulVec, smul_smul, ← add_smul, hc_mul, add_sub_cancel]

/-- Under `uniformMeanFieldProj N`, `scalarPedsNoncommField` equals `f(meanVal X) • 1 + G X`. -/
theorem scalarPedsNoncommField_uniformMeanFieldProj_eq {N : ℕ} [NeZero N] {a : ℕ → ℝ} {f : ℝ → ℝ}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ a) 0 ⊤)
    (G : (Fin N → ℝ) → (Fin N → ℝ)) (X : Fin N → ℝ) :
    scalarPedsNoncommField a (uniformMeanFieldProj N) G (onesVec N) X =
      f (meanVal X) • onesVec N + G X := by
  rw [scalarPedsNoncommField_apply, scalarNoncommMatrixMap_uniformMeanFieldProj_mulVec_ones hf,
    Matrix.mulVec_smul, uniformMeanFieldProj_mulVec_ones]
private lemma fixedPoint_uniformMeanFieldProj_iff {N : ℕ} [NeZero N] (f : ℝ → ℝ)
    (M : (Fin N → ℝ) → Fin N → ℝ) {α : ℝ} (hα : 0 < α)
    (hones : ∀ x : ℝ, uniformMeanFieldProj N *ᵥ M (x • onesVec N) = f x • onesVec N)
    (XStar : Fin N → ℝ) :
    uniformMeanFieldProj N *ᵥ M XStar + standardDecay α (uniformMeanFieldProj N) XStar = 0 ↔
      ∃ xStar : ℝ, XStar = xStar • onesVec N ∧ f xStar = 0 := by
  have hΩ := isIdempotentElem_uniformMeanFieldProj N; constructor
  · intro hfp; have hcomp := congr_arg ((1 - uniformMeanFieldProj N) *ᵥ ·) hfp
    rw [Matrix.mulVec_zero, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      one_sub_mul_of_idempotent hΩ, Matrix.zero_mulVec, zero_add, standardDecay_def,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, hΩ.one_sub.eq, smul_eq_zero] at hcomp
    have htrans : XStar = meanVal XStar • onesVec N := by
      simpa [one_sub_uniformMeanFieldProj_mulVec, sub_eq_zero] using
        hcomp.resolve_left (neg_ne_zero.mpr hα.ne')
    refine ⟨meanVal XStar, htrans, ?_⟩; set xStar := meanVal XStar
    rw [htrans, hones xStar, standardDecay_def, Matrix.mulVec_smul,
      one_sub_uniformMeanFieldProj_mulVec_ones, smul_zero, smul_zero, add_zero, smul_eq_zero] at hfp
    exact hfp.resolve_right onesVec_ne_zero
  · rintro ⟨xStar, rfl, hfx⟩; rw [hones xStar, hfx, zero_smul, zero_add, standardDecay_def,
      Matrix.mulVec_smul, one_sub_uniformMeanFieldProj_mulVec_ones, smul_zero, smul_zero]

/-- Fixed-point equivalence for the standard commutative scalar PEDS system with `Ω₁` (`0 < α`). -/
theorem prop_convergence1_comm {N : ℕ} [NeZero N] {a : ℕ → ℝ} {f : ℝ → ℝ}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ a) 0 ⊤)
    {α : ℝ} (hα : 0 < α) (XStar : Fin N → ℝ) :
    scalarPedsCommField a (uniformMeanFieldProj N)
        (standardDecay α (uniformMeanFieldProj N)) (onesVec N) XStar = 0 ↔
      ∃ xStar : ℝ, XStar = xStar • onesVec N ∧ f xStar = 0 := by
  rw [scalarPedsCommField_apply]
  exact fixedPoint_uniformMeanFieldProj_iff f (fun X ↦ scalarCommMatrixMap a X *ᵥ onesVec N) hα
    (fun x ↦ by rw [scalarCommMatrixMap_smul_ones hf, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_smul, uniformMeanFieldProj_mulVec_ones]) XStar
/-- Fixed-point equivalence for the standard non-commutative scalar PEDS system (`0 < α`). -/
theorem prop_convergence1_noncomm {N : ℕ} [NeZero N] {a : ℕ → ℝ} {f : ℝ → ℝ}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ a) 0 ⊤)
    {α : ℝ} (hα : 0 < α) (XStar : Fin N → ℝ) :
    scalarPedsNoncommField a (uniformMeanFieldProj N)
        (standardDecay α (uniformMeanFieldProj N)) (onesVec N) XStar = 0 ↔
      ∃ xStar : ℝ, XStar = xStar • onesVec N ∧ f xStar = 0 := by
  rw [scalarPedsNoncommField_apply]
  exact fixedPoint_uniformMeanFieldProj_iff f
    (fun X ↦ scalarNoncommMatrixMap a (uniformMeanFieldProj N) X *ᵥ onesVec N) hα (fun x ↦ by
      rw [scalarNoncommMatrixMap_uniformMeanFieldProj_mulVec_ones hf, meanVal_smul_ones,
        Matrix.mulVec_smul, uniformMeanFieldProj_mulVec_ones]) XStar

/-- Exact exponential law and synchronization along `dX/dt = Ω₁ *ᵥ F(t) + standardDecay α Ω₁ X`. -/
theorem scalarPeds_transverse_eq_exp_smul {N : ℕ} [NeZero N] {α : ℝ} {F X : ℝ → Fin N → ℝ}
    (hX : ∀ t : ℝ, HasDerivAt X
      (uniformMeanFieldProj N *ᵥ F t + standardDecay α (uniformMeanFieldProj N) (X t)) t) :
    (∀ t : ℝ, HasDerivAt (fun s ↦ X s - meanVal (X s) • onesVec N)
        (-α • (X t - meanVal (X t) • onesVec N)) t) ∧
      (∀ t : ℝ, X t - meanVal (X t) • onesVec N =
        Real.exp (-α * t) • (X 0 - meanVal (X 0) • onesVec N)) ∧
      (0 < α → Tendsto (fun t ↦ X t - meanVal (X t) • onesVec N) atTop (𝓝 0)) := by
  have hΩ := isIdempotentElem_uniformMeanFieldProj N
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s ↦ X s - meanVal (X s) • onesVec N)
      (-α • (X t - meanVal (X t) • onesVec N)) t := fun t ↦ by
    rw [funext fun s ↦ (one_sub_uniformMeanFieldProj_mulVec (X s)).symm]
    refine (hasDerivAt_mulVec (1 - uniformMeanFieldProj N) (hX t)).congr_deriv ?_
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, one_sub_mul_of_idempotent hΩ,
      Matrix.zero_mulVec, zero_add, standardDecay_def, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      hΩ.one_sub.eq, one_sub_uniformMeanFieldProj_mulVec]
  have hsol := linear_decay_eq_exp_smul hderiv
  refine ⟨hderiv, hsol, fun hα ↦ ?_⟩; rw [funext hsol]
  simpa using (tendsto_exp_neg_mul_atTop hα).smul_const (X 0 - meanVal (X 0) • onesVec N)
/-- Exact decoupled mean and transverse equations for the non-commutative scalar PEDS under `Ω₁`. -/
theorem scalarPedsNoncomm_meanVal_hasDerivAt {N : ℕ} [NeZero N] {a : ℕ → ℝ} {f : ℝ → ℝ}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℝ a) 0 ⊤)
    {α : ℝ} {X : ℝ → Fin N → ℝ}
    (hX : ∀ t : ℝ, HasDerivAt X (scalarPedsNoncommField a (uniformMeanFieldProj N)
      (standardDecay α (uniformMeanFieldProj N)) (onesVec N) (X t)) t) :
    (∀ t : ℝ, HasDerivAt (fun s ↦ meanVal (X s)) (f (meanVal (X t))) t) ∧
      (∀ t : ℝ, HasDerivAt (fun s ↦ meanVal (X s) • onesVec N) (f (meanVal (X t)) • onesVec N) t) ∧
      (∀ t : ℝ, HasDerivAt (fun s ↦ X s - meanVal (X s) • onesVec N)
        (-α • (X t - meanVal (X t) • onesVec N)) t) ∧
      (∀ t : ℝ, X t - meanVal (X t) • onesVec N =
        Real.exp (-α * t) • (X 0 - meanVal (X 0) • onesVec N)) := by
  have hmean : ∀ t : ℝ, HasDerivAt (fun s ↦ meanVal (X s)) (f (meanVal (X t))) t := fun t ↦ by
    refine (hasDerivAt_meanVal (hX t)).congr_deriv ?_
    rw [scalarPedsNoncommField_uniformMeanFieldProj_eq hf, meanVal_add, meanVal_smul_ones,
      standardDecay_def, one_sub_uniformMeanFieldProj_mulVec, meanVal_smul, meanVal_sub,
      meanVal_smul_ones, sub_self, mul_zero, add_zero]
  have htrans := scalarPeds_transverse_eq_exp_smul
    (F := fun t ↦ scalarNoncommMatrixMap a (uniformMeanFieldProj N) (X t) *ᵥ onesVec N)
    fun t ↦ by simpa [scalarPedsNoncommField_apply] using hX t
  exact ⟨hmean, fun t ↦ (hmean t).smul_const (onesVec N), htrans.1, htrans.2.1⟩

private lemma logisticTwoDim_hasFPowerSeriesOnBall :
    HasFPowerSeriesOnBall (fun x : ℝ ↦ x - x ^ 2)
      (FormalMultilinearSeries.ofScalars ℝ
        (fun k ↦ if k = 1 then (1 : ℝ) else if k = 2 then -1 else 0)) 0 ⊤ :=
  hasFPowerSeriesOnBall_of_forall_ge_eq_zero 3
    (fun _ hk ↦ by split_ifs <;> first | rfl | omega) fun x ↦ by simp [Finset.sum_range_succ]; ring
/-- Componentwise formula for the `N = 2` uniform mean-field PEDS embedding of `dx/dt = x - x^2`. -/
theorem logisticTwoDim_scalarPedsNoncommField_apply (α : ℝ) (X : Fin 2 → ℝ) (i : Fin 2) :
    let a : ℕ → ℝ := fun k ↦ if k = 1 then 1 else if k = 2 then -1 else 0
    scalarPedsNoncommField a (uniformMeanFieldProj 2)
        (standardDecay α (uniformMeanFieldProj 2)) (onesVec 2) X i =
      meanVal X - meanVal X ^ 2 - α * (X i - meanVal X) := by
  intro a; have heq := congr_fun (scalarPedsNoncommField_uniformMeanFieldProj_eq
    logisticTwoDim_hasFPowerSeriesOnBall (standardDecay α (uniformMeanFieldProj 2)) X) i
  rw [heq, standardDecay_def, one_sub_uniformMeanFieldProj_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, onesVec_apply, smul_eq_mul]; ring
/-- Equilibria `(0, 0)` and `(1, 1)` of the `N = 2` uniform mean-field PEDS (`dx/dt = x - x^2`). -/
theorem logisticTwoDim_fixedPoint_iff {α : ℝ} (hα : 0 < α) (XStar : Fin 2 → ℝ) :
    let a : ℕ → ℝ := fun k ↦ if k = 1 then 1 else if k = 2 then -1 else 0
    scalarPedsNoncommField a (uniformMeanFieldProj 2)
        (standardDecay α (uniformMeanFieldProj 2)) (onesVec 2) XStar = 0 ↔
      XStar = 0 ∨ XStar = onesVec 2 := by
  dsimp only; rw [prop_convergence1_noncomm logisticTwoDim_hasFPowerSeriesOnBall hα]; constructor
  · rintro ⟨xStar, rfl, hroot⟩
    rcases mul_eq_zero.mp (show xStar * (1 - xStar) = 0 by linarith) with rfl | h1
    · exact Or.inl (zero_smul ℝ (onesVec 2))
    · rw [show xStar = 1 by linarith, one_smul]; exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨0, (zero_smul ℝ (onesVec 2)).symm, by norm_num⟩
    · exact ⟨1, (one_smul ℝ (onesVec 2)).symm, by norm_num⟩

/-! ### Complementary subspace invariance and diagonal Lyapunov stability -/

private lemma mem_range_one_sub_mulVecLin_iff {N : ℕ} {Ω : Matrix (Fin N) (Fin N) ℝ}
    (hΩ : IsIdempotentElem Ω) (v : Fin N → ℝ) :
    v ∈ LinearMap.range (1 - Ω).mulVecLin ↔ (1 - Ω) *ᵥ v = v :=
  ⟨fun ⟨w, hw⟩ ↦ by rw [← hw, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hΩ.one_sub.eq],
    fun hv ↦ ⟨v, hv⟩⟩
/-- Subspace invariance `X_c(t) ∈ range (I - Ω)` along `dX_c/dt = -((I - Ω) D) *ᵥ X_c`. -/
theorem prop_span {N : ℕ} {Ω : Matrix (Fin N) (Fin N) ℝ} (hΩ : IsIdempotentElem Ω)
    (D : Matrix (Fin N) (Fin N) ℝ) {X_c : ℝ → Fin N → ℝ}
    (hderiv : ∀ t : ℝ, HasDerivAt X_c (-(((1 - Ω) * D) *ᵥ X_c t)) t)
    (h0 : X_c 0 ∈ LinearMap.range (1 - Ω).mulVecLin) (t : ℝ) :
    X_c t ∈ LinearMap.range (1 - Ω).mulVecLin ∧ (1 - Ω) *ᵥ X_c t = X_c t := by
  have hker0 : Ω *ᵥ X_c 0 = 0 := by
    have hfix0 := (mem_range_one_sub_mulVecLin_iff hΩ (X_c 0)).mp h0
    rwa [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_self] at hfix0
  have hY : ∀ s : ℝ, HasDerivAt (fun u ↦ Ω *ᵥ X_c u) 0 s := fun s ↦
    (hasDerivAt_mulVec Ω (hderiv s)).congr_deriv (by
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        mul_one_sub_of_idempotent hΩ, Matrix.zero_mul, Matrix.zero_mulVec, neg_zero])
  have hYt : Ω *ᵥ X_c t = 0 := by
    ext i; have hi := fun s ↦ (hasDerivAt_pi.mp (hY s)) i
    simpa [hker0] using is_const_of_deriv_eq_zero (fun s ↦ (hi s).differentiableAt)
      (fun s ↦ (hi s).deriv) t 0
  have hfix : (1 - Ω) *ᵥ X_c t = X_c t := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hYt, sub_zero]
  exact ⟨(mem_range_one_sub_mulVecLin_iff hΩ (X_c t)).mpr hfix, hfix⟩
/-- Quadratic Lyapunov derivative along `dX_c/dt = -((I - Ω) * diagMat D) *ᵥ X_c`. -/
theorem lyapunov_hasDerivAt {N : ℕ} {Ω : Matrix (Fin N) (Fin N) ℝ}
    (hΩ : IsIdempotentElem Ω) (hSymm : Ω.IsSymm) (D : Fin N → ℝ) {X_c : ℝ → Fin N → ℝ}
    (hderiv : ∀ t : ℝ, HasDerivAt X_c (-(((1 - Ω) * diagMat D) *ᵥ X_c t)) t)
    (h0 : X_c 0 ∈ LinearMap.range (1 - Ω).mulVecLin) (t : ℝ) :
    HasDerivAt (fun s ↦ X_c s ⬝ᵥ X_c s) (-2 * ∑ i : Fin N, D i * X_c t i ^ 2) t := by
  have hfix : (1 - Ω) *ᵥ X_c t = X_c t := (prop_span hΩ (diagMat D) hderiv h0 t).2
  have hdot : (((1 - Ω) * diagMat D) *ᵥ X_c t) ⬝ᵥ X_c t = ∑ i : Fin N, D i * X_c t i ^ 2 := by
    rw [← Matrix.mulVec_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.transpose_sub, Matrix.transpose_one, hSymm.eq, hfix]
    simp only [dotProduct, diagMat_def, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hd_coord := hasDerivAt_pi.mp (hderiv t)
  refine (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    (hd_coord i).fun_mul (hd_coord i)).congr_deriv ?_
  rw [← hdot]; simp only [dotProduct, Pi.neg_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma lyapunov_tendsto_zero {N : ℕ} [NeZero N] {Ω : Matrix (Fin N) (Fin N) ℝ}
    (hΩ : IsIdempotentElem Ω) (hSymm : Ω.IsSymm) {D : Fin N → ℝ} (hD : ∀ i : Fin N, 0 < D i)
    {X_c : ℝ → Fin N → ℝ} (hderiv : ∀ t : ℝ, HasDerivAt X_c (-(((1 - Ω) * diagMat D) *ᵥ X_c t)) t)
    (h0 : X_c 0 ∈ LinearMap.range (1 - Ω).mulVecLin) : Tendsto X_c atTop (𝓝 0) := by
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty D
  have hm_pos : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hD i
  have hm_le : ∀ i : Fin N, m ≤ D i := fun i ↦ Finset.inf'_le D (Finset.mem_univ i)
  let V : ℝ → ℝ := fun s ↦ X_c s ⬝ᵥ X_c s
  have hV_eq : ∀ s : ℝ, V s = ∑ i : Fin N, X_c s i ^ 2 := fun s ↦ by simp [V, dotProduct, sq]
  let W : ℝ → ℝ := fun s ↦ Real.exp (2 * m * s) * V s
  have hW_deriv : ∀ t : ℝ, HasDerivAt W ((2 * m * Real.exp (2 * m * t)) * V t +
      Real.exp (2 * m * t) * (-2 * ∑ i : Fin N, D i * X_c t i ^ 2)) t := fun t ↦
    (hasDerivAt_exp_const_mul (2 * m) t).fun_mul (lyapunov_hasDerivAt hΩ hSymm D hderiv h0 t)
  have hW_anti : Antitone W := antitone_of_deriv_nonpos (fun t ↦ (hW_deriv t).differentiableAt)
    fun t ↦ by
      rw [(hW_deriv t).deriv]
      have hsum_ge : m * V t ≤ ∑ i : Fin N, D i * X_c t i ^ 2 := by
        rw [hV_eq t, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hm_le i) (sq_nonneg _)
      have hexp_pos : 0 < Real.exp (2 * m * t) := Real.exp_pos _; nlinarith
  rw [tendsto_pi_nhds]; intro i; rw [Pi.zero_apply, tendsto_zero_iff_norm_tendsto_zero]
  have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-(2 * m) * t) * V 0) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_mul_atTop (by positivity : 0 < 2 * m)).mul_const (V 0)
  have hupper : Tendsto (fun t : ℝ ↦ Real.sqrt (Real.exp (-(2 * m) * t) * V 0)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  have hWt : W t ≤ V 0 := by simpa [W] using hW_anti ht
  have hid : Real.exp (-(2 * m) * t) * W t = V t := by
    simp only [W, ← mul_assoc, ← Real.exp_add]
    rw [show -(2 * m) * t + 2 * m * t = 0 by ring, Real.exp_zero, one_mul]
  have hVt : V t ≤ Real.exp (-(2 * m) * t) * V 0 :=
    hid ▸ mul_le_mul_of_nonneg_left hWt (Real.exp_pos _).le
  have hcoord : X_c t i ^ 2 ≤ V t := by
    rw [hV_eq t]; exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (X_c t j)) (Finset.mem_univ i)
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (hcoord.trans hVt)

/-- `generalizedDecayA D Ω₁` is `Ω₁`-eligible when `N ≠ 0` and `∀ i, 0 < D i`. -/
theorem generalizedDecayA_isOmegaEligible {N : ℕ} [NeZero N] {D : Fin N → ℝ}
    (hD : ∀ i : Fin N, 0 < D i) :
    IsOmegaEligible (uniformMeanFieldProj N) (generalizedDecayA D (uniformMeanFieldProj N)) := by
  set Ω := uniformMeanFieldProj N; rw [isOmegaEligible_def]; intro X hderiv
  have hXc : ∀ t : ℝ, HasDerivAt (fun s ↦ (1 - Ω) *ᵥ X s)
      (-(((1 - Ω) * diagMat D) *ᵥ ((1 - Ω) *ᵥ X t))) t := fun t ↦
    (hderiv t).congr_deriv (by
      rw [generalizedDecayA_def, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_assoc])
  have htend := lyapunov_tendsto_zero (isIdempotentElem_uniformMeanFieldProj N)
    (isSymm_uniformMeanFieldProj N) hD hXc ⟨X 0, rfl⟩
  have hcont : Continuous (fun v : Fin N → ℝ ↦ -((Ω * diagMat D) *ᵥ v)) := by fun_prop
  refine ⟨?_, htend⟩; simp_rw [show ∀ v, Ω *ᵥ generalizedDecayA D Ω v =
      -((Ω * diagMat D) *ᵥ ((1 - Ω) *ᵥ v)) from fun v ↦ by
        rw [generalizedDecayA_def, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          Matrix.mul_assoc]]
  simpa [Function.comp_def] using (hcont.tendsto 0).comp htend
/-- `generalizedDecayB D Ω₁` is `Ω₁`-eligible when `N ≠ 0` and `∀ i, 0 < D i`. -/
theorem generalizedDecayB_isOmegaEligible {N : ℕ} [NeZero N] {D : Fin N → ℝ}
    (hD : ∀ i : Fin N, 0 < D i) :
    IsOmegaEligible (uniformMeanFieldProj N) (generalizedDecayB D (uniformMeanFieldProj N)) := by
  set Ω := uniformMeanFieldProj N; have hΩ := isIdempotentElem_uniformMeanFieldProj N
  rw [isOmegaEligible_def]; intro X hderiv
  have hXc : ∀ t : ℝ, HasDerivAt (fun s ↦ (1 - Ω) *ᵥ X s)
      (-(((1 - Ω) * diagMat D) *ᵥ ((1 - Ω) *ᵥ X t))) t := fun t ↦
    (hderiv t).congr_deriv (by
      rw [generalizedDecayB_def, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, hΩ.one_sub.eq, Matrix.mul_assoc])
  refine ⟨?_, lyapunov_tendsto_zero hΩ (isSymm_uniformMeanFieldProj N) hD hXc ⟨X 0, rfl⟩⟩
  simp_rw [show ∀ v, Ω *ᵥ generalizedDecayB D Ω v = 0 from fun v ↦ by
    rw [generalizedDecayB_def, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, mul_one_sub_of_idempotent hΩ, Matrix.zero_mul, Matrix.zero_mul,
      Matrix.zero_mulVec, neg_zero]]; exact tendsto_const_nhds
private lemma tendsto_sub_meanVal_of_eligible {N : ℕ} [NeZero N]
    {G : (Fin N → ℝ) → (Fin N → ℝ)} (hG : IsOmegaEligible (uniformMeanFieldProj N) G)
    (F X : ℝ → Fin N → ℝ)
    (hX : ∀ t : ℝ, HasDerivAt X (uniformMeanFieldProj N *ᵥ F t + G (X t)) t) :
    Tendsto (fun t ↦ X t - meanVal (X t) • onesVec N) atTop (𝓝 0) := by
  have hΩ := isIdempotentElem_uniformMeanFieldProj N
  have hcomp : ∀ t : ℝ, HasDerivAt (fun s ↦ (1 - uniformMeanFieldProj N) *ᵥ X s)
      ((1 - uniformMeanFieldProj N) *ᵥ G (X t)) t := fun t ↦
    (hasDerivAt_mulVec (1 - uniformMeanFieldProj N) (hX t)).congr_deriv (by
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, one_sub_mul_of_idempotent hΩ,
        Matrix.zero_mulVec, zero_add])
  simpa [one_sub_uniformMeanFieldProj_mulVec] using
    ((isOmegaEligible_def (uniformMeanFieldProj N) G).mp hG X hcomp).2

/-- Synchronization `X(t) - ⟨X(t)⟩ • 1 → 0` under `Ω₁` and positive diagonal `D_i > 0`. -/
theorem cor_lyapunov1 {N : ℕ} [NeZero N] {D : Fin N → ℝ} (hD : ∀ i : Fin N, 0 < D i) :
    (∀ X_c : ℝ → Fin N → ℝ,
        (∀ t : ℝ, HasDerivAt X_c (-(((1 - uniformMeanFieldProj N) * diagMat D) *ᵥ X_c t)) t) →
        X_c 0 ∈ LinearMap.range (1 - uniformMeanFieldProj N).mulVecLin →
        Tendsto X_c atTop (𝓝 0)) ∧
      (∀ F X : ℝ → Fin N → ℝ,
        (∀ t : ℝ, HasDerivAt X
          (uniformMeanFieldProj N *ᵥ F t + generalizedDecayA D (uniformMeanFieldProj N) (X t)) t) →
        Tendsto (fun t ↦ X t - meanVal (X t) • onesVec N) atTop (𝓝 0)) ∧
      (∀ F X : ℝ → Fin N → ℝ,
        (∀ t : ℝ, HasDerivAt X
          (uniformMeanFieldProj N *ᵥ F t + generalizedDecayB D (uniformMeanFieldProj N) (X t)) t) →
        Tendsto (fun t ↦ X t - meanVal (X t) • onesVec N) atTop (𝓝 0)) :=
  ⟨fun _ hderiv h0 ↦ lyapunov_tendsto_zero (isIdempotentElem_uniformMeanFieldProj N)
      (isSymm_uniformMeanFieldProj N) hD hderiv h0,
    tendsto_sub_meanVal_of_eligible (generalizedDecayA_isOmegaEligible hD),
    tendsto_sub_meanVal_of_eligible (generalizedDecayB_isOmegaEligible hD)⟩

end Papers.arxiv_2201_02355
