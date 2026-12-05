module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sundar Ganesh, Fabio Nobile,
   "Gradient-based optimisation of the conditional-value-at-risk using the multi-level Monte
   Carlo method", arXiv:2210.03485, https://arxiv.org/abs/2210.03485, DOI:
   https://doi.org/10.1016/j.jcp.2023.112523. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_03485.PollutantTransportPDE

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Pollutant Transport PDE QoI, Sensitivities, OUU Convexity, and Witness (`arXiv:2210.03485`)

Formalizes the quadratic $L^2(D)$ quantity of interest, design sensitivities, pathwise and OUU
joint convexity theorems coupled directly to the classical and Sobolev weak mixed-BC steady
advection-diffusion PDE (`IsPollutantClassicalSol` and `IsPollutantWeakSol` from
`PollutantTransportPDE`), together with a non-constant PDE-coupled intended-domain witness under
`pollutantParamProductLaw` (`a ~ U[4.95, 5.05]`, `b ~ U[3.05, 3.95]`), for Section 5.2
(`sections/numerical_results.tex`, lines 173–271) of Sundar Ganesh
and Fabio Nobile (`arXiv:2210.03485v4`, *J. Comput. Phys.* 495, 112523, 2023).

## Main declarations

* `pollutantKappaS`, `pollutantTau`, `pollutantZ0`.
* `pollutantSuperposition`, `pollutantSuperpositionQoI`, `pollutantSuperpositionQoIGrad`.
* `convexOn_pollutantSuperpositionQoI`, `hasFDerivAt_pollutantSuperpositionQoI`,
  `convexOn_ouuObjective_pollutant`.
* `pollutantWeakSolQoI`, `pollutantWeakSolQoI_eq_superpositionQoI`, `convexOn_pollutantWeakSolQoI`,
  `hasFDerivAt_pollutantWeakSolQoI`, `convexOn_ouuObjective_pollutantWeakSol`.
* `pollutantClassicalSolQoI`, `convexOn_pollutantClassicalSolQoI`,
  `hasFDerivAt_pollutantClassicalSolQoI`, `convexOn_ouuObjective_pollutantClassicalSol`.
* `pollutantSuperpositionQoI_witness`.

## Source correspondence

* `sections/numerical_results.tex`: $\kappa_s = 10^4$, $\tau = 0.7$,
  $z_0 = [0.1]^9$, PDE superposition, quadratic $L^2(D)$ QoI (line 208), Fréchet design
  sensitivities, and joint Rockafellar–Uryasev convexity for Problem `(11)`.
-/

public section
noncomputable section

namespace Papers.arxiv_2210_03485

open Filter InnerProductSpace MeasureTheory Module ProbabilityTheory Set TauCeti Topology
open scoped ENNReal Gradient InnerProductSpace Laplacian RealInnerProductSpace

/-! ### 1. Superposition QoI, design gradients, and convexity on `pollutantDomain` -/

section SuperpositionQoI

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-- Quadratic QoI scaling factor `κ_s = 10^4`. -/
def pollutantKappaS : ℝ := 10 ^ 4
lemma pollutantKappaS_def : pollutantKappaS = 10 ^ 4 := by rfl

/-- CVaR confidence parameter `τ = 0.7`. -/
def pollutantTau : ℝ := 0.7
lemma pollutantTau_def : pollutantTau = 0.7 := by rfl

/-- Initial 9-well control vector `z_0 = (0.1, ..., 0.1)`. -/
def pollutantZ0 : Euc(9) := WithLp.toLp 2 fun _ ↦ (0.1 : ℝ)
lemma pollutantZ0_def : pollutantZ0 = WithLp.toLp 2 fun _ : Fin 9 ↦ (0.1 : ℝ) := by rfl
@[simp, grind =] lemma pollutantZ0_apply (k : Fin 9) : pollutantZ0 k = 0.1 := by rfl

/-- Affine-superposition concentration field `u(x, z, ω) = u_0(ω, x) - ∑ k, z_k ψ_k(ω, x)` on
the spatial unit square `EuclideanSpace ℝ (Fin 2)`. -/
def pollutantSuperposition {Ω : Type*} (u0 : Ω → Euc(2) → ℝ) (ψ : Fin 9 → Ω → Euc(2) → ℝ)
    (z : Euc(9)) (ω : Ω) (x : Euc(2)) : ℝ := u0 ω x - ∑ k : Fin 9, z k * ψ k ω x
lemma pollutantSuperposition_def {Ω : Type*} (u0 : Ω → Euc(2) → ℝ)
    (ψ : Fin 9 → Ω → Euc(2) → ℝ) :
    pollutantSuperposition u0 ψ = fun z ω x ↦ u0 ω x - ∑ k : Fin 9, z k * ψ k ω x := by rfl
@[simp, grind =] lemma pollutantSuperposition_apply {Ω : Type*} (u0 : Ω → Euc(2) → ℝ)
    (ψ : Fin 9 → Ω → Euc(2) → ℝ) (z : Euc(9)) (ω : Ω) (x : Euc(2)) :
    pollutantSuperposition u0 ψ z ω x = u0 ω x - ∑ k : Fin 9, z k * ψ k ω x := by rfl

/-- Quadratic $L^2(D)$ concentration QoI
`Q(z, ω) = (κ_s / 2) * ∫ x in pollutantDomain, u(x, z, ω)²`. -/
def pollutantSuperpositionQoI {Ω : Type*} (κs : ℝ) (u0 : Ω → Euc(2) → ℝ)
    (ψ : Fin 9 → Ω → Euc(2) → ℝ) (z : Euc(9)) (ω : Ω) : ℝ :=
  (κs / 2) * ∫ x in pollutantDomain, (pollutantSuperposition u0 ψ z ω x) ^ 2
lemma pollutantSuperpositionQoI_def {Ω : Type*} (κs : ℝ) (u0 : Ω → Euc(2) → ℝ)
    (ψ : Fin 9 → Ω → Euc(2) → ℝ) :
    pollutantSuperpositionQoI κs u0 ψ = fun z ω ↦
      (κs / 2) * ∫ x in pollutantDomain, (pollutantSuperposition u0 ψ z ω x) ^ 2 := by rfl
@[simp, grind =] lemma pollutantSuperpositionQoI_apply {Ω : Type*} (κs : ℝ)
    (u0 : Ω → Euc(2) → ℝ) (ψ : Fin 9 → Ω → Euc(2) → ℝ) (z : Euc(9)) (ω : Ω) :
    pollutantSuperpositionQoI κs u0 ψ z ω =
      (κs / 2) * ∫ x in pollutantDomain, (pollutantSuperposition u0 ψ z ω x) ^ 2 := by rfl

/-- Design gradient `Q_z(z, ω)` with `k`-th entry
`-κ_s * ∫ x in pollutantDomain, u(x, z, ω) * ψ_k(ω, x)`. -/
def pollutantSuperpositionQoIGrad {Ω : Type*} (κs : ℝ) (u0 : Ω → Euc(2) → ℝ)
    (ψ : Fin 9 → Ω → Euc(2) → ℝ) (z : Euc(9)) (ω : Ω) : Euc(9) :=
  WithLp.toLp 2 fun k : Fin 9 ↦
    -κs * ∫ x in pollutantDomain, pollutantSuperposition u0 ψ z ω x * ψ k ω x
lemma pollutantSuperpositionQoIGrad_def {Ω : Type*} (κs : ℝ) (u0 : Ω → Euc(2) → ℝ)
    (ψ : Fin 9 → Ω → Euc(2) → ℝ) :
    pollutantSuperpositionQoIGrad κs u0 ψ = fun z ω ↦ WithLp.toLp 2 fun k : Fin 9 ↦
      -κs * ∫ x in pollutantDomain, pollutantSuperposition u0 ψ z ω x * ψ k ω x := by rfl
@[simp, grind =] lemma pollutantSuperpositionQoIGrad_apply {Ω : Type*} (κs : ℝ)
    (u0 : Ω → Euc(2) → ℝ) (ψ : Fin 9 → Ω → Euc(2) → ℝ) (z : Euc(9)) (ω : Ω) (k : Fin 9) :
    pollutantSuperpositionQoIGrad κs u0 ψ z ω k =
      -κs * ∫ x in pollutantDomain, pollutantSuperposition u0 ψ z ω x * ψ k ω x := by rfl

private lemma memLp_fin9_linear_comb {ψ : Fin 9 → Euc(2) → ℝ}
    (hψ : ∀ k, MemLp (ψ k) 2 (volume.restrict pollutantDomain)) (c : Euc(9)) :
    MemLp (fun x ↦ ∑ k : Fin 9, c k * ψ k x) 2 (volume.restrict pollutantDomain) := by
  classical
  have hmem : ∀ s : Finset (Fin 9),
      MemLp (fun x ↦ ∑ k ∈ s, c k * ψ k x) 2 (volume.restrict pollutantDomain) := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp
    | insert k s hk ih =>
      simpa only [Finset.sum_insert hk, Pi.add_def] using ((hψ k).const_mul (c k)).add ih
  exact hmem Finset.univ

private lemma memLp_pollutantSuperposition {Ω : Type*} {u0 : Ω → Euc(2) → ℝ}
    {ψ : Fin 9 → Ω → Euc(2) → ℝ} {ω : Ω}
    (hu0 : MemLp (u0 ω) 2 (volume.restrict pollutantDomain))
    (hψ : ∀ k, MemLp (ψ k ω) 2 (volume.restrict pollutantDomain)) (z : Euc(9)) :
    MemLp (pollutantSuperposition u0 ψ z ω) 2 (volume.restrict pollutantDomain) := by
  simpa only [pollutantSuperposition_def, Pi.sub_def] using hu0.sub (memLp_fin9_linear_comb hψ z)

private lemma integrable_mul_of_memLp_two {f g : Euc(2) → ℝ}
    (hf : MemLp f 2 (volume.restrict pollutantDomain))
    (hg : MemLp g 2 (volume.restrict pollutantDomain)) :
    Integrable (fun x ↦ f x * g x) (volume.restrict pollutantDomain) := by
  rw [show (fun x ↦ f x * g x) = fun x ↦ ((f x + g x) ^ 2 - f x ^ 2 - g x ^ 2) / 2 from
    funext fun _ ↦ by ring]
  exact (((hf.add hg).integrable_sq.sub hf.integrable_sq).sub hg.integrable_sq).div_const 2

/-- Pathwise convexity of `z ↦ pollutantSuperpositionQoI κs u0 ψ z ω` on `pollutantDomain` for
`0 ≤ κs`. -/
theorem convexOn_pollutantSuperpositionQoI {Ω : Type*} {κs : ℝ} (hκs : 0 ≤ κs)
    {u0 : Ω → Euc(2) → ℝ} {ψ : Fin 9 → Ω → Euc(2) → ℝ} {ω : Ω}
    (hu0 : MemLp (u0 ω) 2 (volume.restrict pollutantDomain))
    (hψ : ∀ k, MemLp (ψ k ω) 2 (volume.restrict pollutantDomain)) :
    ConvexOn ℝ Set.univ (fun z ↦ pollutantSuperpositionQoI κs u0 ψ z ω) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  have hi1 := (memLp_pollutantSuperposition hu0 hψ z₁).integrable_sq
  have hi2 := (memLp_pollutantSuperposition hu0 hψ z₂).integrable_sq
  have hic := (memLp_pollutantSuperposition hu0 hψ (a • z₁ + b • z₂)).integrable_sq
  have hpt : ∀ x, (pollutantSuperposition u0 ψ (a • z₁ + b • z₂) ω x) ^ 2 ≤
      a * (pollutantSuperposition u0 ψ z₁ ω x) ^ 2 +
        b * (pollutantSuperposition u0 ψ z₂ ω x) ^ 2 := fun x ↦ by
    have hb_eq : b = 1 - a := by linarith
    have haff : pollutantSuperposition u0 ψ (a • z₁ + b • z₂) ω x =
        a * pollutantSuperposition u0 ψ z₁ ω x + b * pollutantSuperposition u0 ψ z₂ ω x := by
      simp only [pollutantSuperposition_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; rw [hb_eq]; ring
    rw [haff]
    have hdiff := mul_nonneg (mul_nonneg ha hb)
      (sq_nonneg (pollutantSuperposition u0 ψ z₁ ω x - pollutantSuperposition u0 ψ z₂ ω x))
    have hid : a * (pollutantSuperposition u0 ψ z₁ ω x) ^ 2 +
        b * (pollutantSuperposition u0 ψ z₂ ω x) ^ 2 -
        (a * pollutantSuperposition u0 ψ z₁ ω x + b * pollutantSuperposition u0 ψ z₂ ω x) ^ 2 =
        a * b * (pollutantSuperposition u0 ψ z₁ ω x - pollutantSuperposition u0 ψ z₂ ω x) ^ 2 := by
      rw [hb_eq]; ring
    linarith
  have hint_mono := integral_mono hic ((hi1.const_mul a).add (hi2.const_mul b)) hpt
  dsimp only [Pi.add_apply] at hint_mono
  rw [integral_add (hi1.const_mul a) (hi2.const_mul b), integral_const_mul, integral_const_mul]
    at hint_mono
  have hmul := mul_le_mul_of_nonneg_left hint_mono (div_nonneg hκs zero_le_two)
  dsimp only; rw [pollutantSuperpositionQoI_apply, pollutantSuperpositionQoI_apply,
    pollutantSuperpositionQoI_apply, smul_eq_mul, smul_eq_mul]; linarith

/-- Exact Fréchet differentiability of `z ↦ pollutantSuperpositionQoI κs u0 ψ z ω` with gradient
`pollutantSuperpositionQoIGrad κs u0 ψ z ω`. -/
theorem hasFDerivAt_pollutantSuperpositionQoI {Ω : Type*} (κs : ℝ) {u0 : Ω → Euc(2) → ℝ}
    {ψ : Fin 9 → Ω → Euc(2) → ℝ} {ω : Ω}
    (hu0 : MemLp (u0 ω) 2 (volume.restrict pollutantDomain))
    (hψ : ∀ k, MemLp (ψ k ω) 2 (volume.restrict pollutantDomain)) (z : Euc(9)) :
    HasFDerivAt (fun z' ↦ pollutantSuperpositionQoI κs u0 ψ z' ω)
      (innerSL ℝ (pollutantSuperpositionQoIGrad κs u0 ψ z ω)) z := by
  let μ := (volume : Measure Euc(2)).restrict pollutantDomain
  let uz := pollutantSuperposition u0 ψ z ω
  have huz : MemLp uz 2 μ := memLp_pollutantSuperposition hu0 hψ z
  have hrem : ∀ δz : Euc(9), pollutantSuperpositionQoI κs u0 ψ (z + δz) ω -
      pollutantSuperpositionQoI κs u0 ψ z ω -
      innerSL ℝ (pollutantSuperpositionQoIGrad κs u0 ψ z ω) δz =
      (κs / 2) * ∫ x, (∑ k : Fin 9, δz k * ψ k ω x) ^ 2 ∂μ := fun δz ↦ by
    let d : Euc(2) → ℝ := fun x ↦ ∑ k : Fin 9, δz k * ψ k ω x
    have hd : MemLp d 2 μ := memLp_fin9_linear_comb hψ δz
    have hshift : ∀ x, pollutantSuperposition u0 ψ (z + δz) ω x = uz x - d x := fun x ↦ by
      simp only [uz, d, pollutantSuperposition_apply, PiLp.add_apply, add_mul,
        Finset.sum_add_distrib]; ring
    have hi_uzd : Integrable (fun x ↦ uz x * d x) μ := integrable_mul_of_memLp_two huz hd
    have hint_uzd : ∫ x, uz x * d x ∂μ = ∑ k : Fin 9, δz k * ∫ x, uz x * ψ k ω x ∂μ := by
      rw [show (fun x ↦ uz x * d x) = fun x ↦ ∑ k : Fin 9, δz k * (uz x * ψ k ω x) from funext
        fun x ↦ by simp only [d, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        MeasureTheory.integral_finsetSum Finset.univ fun k _ ↦
          (integrable_mul_of_memLp_two huz (hψ k)).const_mul (δz k)]
      exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul (δz k) _
    have hgrad_inner : innerSL ℝ (pollutantSuperpositionQoIGrad κs u0 ψ z ω) δz =
        -κs * ∑ k : Fin 9, δz k * ∫ x, uz x * ψ k ω x ∂μ := by
      rw [innerSL_apply_apply, PiLp.inner_apply]
      simp only [pollutantSuperpositionQoIGrad_apply, uz, RCLike.inner_apply, conj_trivial,
        Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hint_expand : ∫ x, (pollutantSuperposition u0 ψ (z + δz) ω x) ^ 2 ∂μ =
        (∫ x, uz x ^ 2 ∂μ - 2 * ∑ k : Fin 9, δz k * ∫ x, uz x * ψ k ω x ∂μ) +
          ∫ x, d x ^ 2 ∂μ := by
      have hsq : ∀ x, (pollutantSuperposition u0 ψ (z + δz) ω x) ^ 2 =
          (uz x ^ 2 - 2 * (uz x * d x)) + d x ^ 2 := fun x ↦ by rw [hshift x]; ring
      have hi1 : Integrable (fun x ↦ uz x ^ 2 - 2 * (uz x * d x)) μ := by
        simpa only [Pi.sub_def] using huz.integrable_sq.sub (hi_uzd.const_mul 2)
      simp only [hsq]; rw [integral_add hi1 hd.integrable_sq,
        integral_sub huz.integrable_sq (hi_uzd.const_mul 2), integral_const_mul, hint_uzd]
    rw [pollutantSuperpositionQoI_apply, pollutantSuperpositionQoI_apply, hint_expand, hgrad_inner]
    change (κs / 2) * ((∫ x, uz x ^ 2 ∂μ - 2 * ∑ k : Fin 9, δz k * ∫ x, uz x * ψ k ω x ∂μ) +
        ∫ x, d x ^ 2 ∂μ) - (κs / 2) * ∫ x, uz x ^ 2 ∂μ -
        (-κs * ∑ k : Fin 9, δz k * ∫ x, uz x * ψ k ω x ∂μ) = (κs / 2) * ∫ x, d x ^ 2 ∂μ; ring
  let S : Euc(2) → ℝ := fun x ↦ ∑ k : Fin 9, (ψ k ω x) ^ 2
  have hS_int : Integrable S μ :=
    MeasureTheory.integrable_finsetSum Finset.univ fun k _ ↦ (hψ k).integrable_sq
  let C : ℝ := (|κs| / 2) * ∫ x, S x ∂μ
  have hC_nonneg : 0 ≤ C := mul_nonneg (div_nonneg (abs_nonneg _) zero_le_two)
    (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hquad_bound : ∀ δz : Euc(9), |pollutantSuperpositionQoI κs u0 ψ (z + δz) ω -
      pollutantSuperpositionQoI κs u0 ψ z ω -
      innerSL ℝ (pollutantSuperpositionQoIGrad κs u0 ψ z ω) δz| ≤ C * ‖δz‖ ^ 2 := fun δz ↦ by
    have h2 : |(2 : ℝ)| = 2 := abs_of_pos zero_lt_two
    rw [hrem δz, abs_mul, abs_div, h2]
    have hcs : ∀ x, (∑ k : Fin 9, δz k * ψ k ω x) ^ 2 ≤ ‖δz‖ ^ 2 * S x := fun x ↦ by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ δz k) (fun k ↦ ψ k ω x)
      have hnorm : ∑ k : Fin 9, (δz k) ^ 2 = ‖δz‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        simp [Real.norm_eq_abs]
      rwa [hnorm] at h1
    have hint_le : |∫ x, (∑ k : Fin 9, δz k * ψ k ω x) ^ 2 ∂μ| ≤ ‖δz‖ ^ 2 * ∫ x, S x ∂μ := by
      rw [abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
      exact (integral_mono (memLp_fin9_linear_comb hψ δz).integrable_sq
        (hS_int.const_mul (‖δz‖ ^ 2)) hcs).trans_eq (integral_const_mul _ _)
    exact (mul_le_mul_of_nonneg_left hint_le (div_nonneg (abs_nonneg _) zero_le_two)).trans_eq
      (by dsimp [C]; ring)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro ε hε
  have hC1 : 0 < C + 1 := by linarith
  filter_upwards [Metric.ball_mem_nhds (0 : Euc(9)) (div_pos hε hC1)] with δz hδz
  have hle_ε : (C + 1) * ‖δz‖ ≤ ε :=
    ((lt_div_iff₀' hC1).mp (by simpa [Metric.mem_ball, dist_zero_right] using hδz)).le
  rw [Real.norm_eq_abs]
  calc |pollutantSuperpositionQoI κs u0 ψ (z + δz) ω -
          pollutantSuperpositionQoI κs u0 ψ z ω -
          innerSL ℝ (pollutantSuperpositionQoIGrad κs u0 ψ z ω) δz|
      ≤ C * ‖δz‖ ^ 2 := hquad_bound δz
    _ ≤ ((C + 1) * ‖δz‖) * ‖δz‖ := by nlinarith [norm_nonneg δz]
    _ ≤ ε * ‖δz‖ := mul_le_mul_of_nonneg_right hle_ε (norm_nonneg δz)

/-- Joint Rockafellar–Uryasev convexity of `ouuObjective` for `pollutantSuperpositionQoI` when
`0 ≤ τ ∧ τ < 1`, `0 ≤ κ`, and `0 ≤ κs`. -/
theorem convexOn_ouuObjective_pollutant {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {τ κ κs : ℝ} (hτ : 0 ≤ τ ∧ τ < 1) (hκ : 0 ≤ κ)
    (hκs : 0 ≤ κs) (zRef : Euc(9)) {u0 : Ω → Euc(2) → ℝ} {ψ : Fin 9 → Ω → Euc(2) → ℝ}
    (hu0 : ∀ᵐ ω ∂P, MemLp (u0 ω) 2 (volume.restrict pollutantDomain))
    (hψ : ∀ᵐ ω ∂P, ∀ k, MemLp (ψ k ω) 2 (volume.restrict pollutantDomain))
    (hQ_int : ∀ z, Integrable (pollutantSuperpositionQoI κs u0 ψ z) P) :
    ConvexOn ℝ Set.univ (ouuObjective P τ κ zRef (pollutantSuperpositionQoI κs u0 ψ)) := by
  have hae_conv : ∀ᵐ ω ∂P,
      ConvexOn ℝ Set.univ (fun z ↦ pollutantSuperpositionQoI κs u0 ψ z ω) := by
    filter_upwards [hu0, hψ] with ω hω0 hωψ; exact convexOn_pollutantSuperpositionQoI hκs hω0 hωψ
  rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
  · refine ⟨convex_univ, fun w₁ _ w₂ _ a b ha hb hab ↦ ?_⟩
    let Q := pollutantSuperpositionQoI κs u0 ψ
    have hi_max : ∀ θ z, Integrable (fun ω ↦ max (Q z ω - θ) 0) P := fun θ z ↦
      ((hQ_int z).sub (integrable_const θ)).sup (integrable_zero Ω ℝ P)
    have hae_le : ∀ᵐ ω ∂P, max (Q (a • w₁.snd + b • w₂.snd) ω - (a * w₁.fst + b * w₂.fst)) 0 ≤
        a * max (Q w₁.snd ω - w₁.fst) 0 + b * max (Q w₂.snd ω - w₂.fst) 0 := by
      filter_upwards [hae_conv] with ω hconv
      have hq := hconv.2 (Set.mem_univ w₁.snd) (Set.mem_univ w₂.snd) ha hb hab
      have hm1 := le_max_left (Q w₁.snd ω - w₁.fst) 0
      have hm2 := le_max_left (Q w₂.snd ω - w₂.fst) 0
      simp only [smul_eq_mul] at hq
      exact max_le (by nlinarith)
        (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
    have hint := integral_mono_ae (hi_max (a * w₁.fst + b * w₂.fst) (a • w₁.snd + b • w₂.snd))
      (((hi_max w₁.fst w₁.snd).const_mul a).add ((hi_max w₂.fst w₂.snd).const_mul b)) hae_le
    dsimp only [Pi.add_apply] at hint
    rw [integral_add ((hi_max w₁.fst w₁.snd).const_mul a) ((hi_max w₂.fst w₂.snd).const_mul b),
      integral_const_mul, integral_const_mul] at hint
    dsimp only [Q] at hint
    have hnorm_sq : ConvexOn ℝ Set.univ (fun x : Euc(9) ↦ ‖x‖ ^ 2) :=
      (convexOn_norm convex_univ).pow (fun _ _ ↦ norm_nonneg _) 2
    have hlin : (a • w₁ + b • w₂).snd - zRef = a • (w₁.snd - zRef) + b • (w₂.snd - zRef) := by
      simp only [WithLp.add_snd, WithLp.smul_snd, smul_sub, sub_add_sub_comm]
      rw [← add_smul, hab, one_smul]
    have hpen := hnorm_sq.2 (Set.mem_univ (w₁.snd - zRef)) (Set.mem_univ (w₂.snd - zRef)) ha hb hab
    rw [← hlin] at hpen
    simp only [ouuObjective_apply, cvarPhi_apply, sub_zero, inv_one, one_mul, WithLp.add_fst,
      WithLp.add_snd, WithLp.smul_fst, WithLp.smul_snd, smul_eq_mul] at hpen ⊢
    nlinarith
  · exact convexOn_ouuObjective_of_ae_convexOn ⟨hτ_pos, hτ.2⟩ hκ zRef hQ_int hae_conv

end SuperpositionQoI

/-! ### 2. Weak Sobolev & classical PDE-coupled QoI theorems (`PollutantTransportPDE`) -/

section PDECoefficientBridge

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-- Quadratic $L^2(D)$ concentration QoI evaluated directly on the weak Sobolev state
`u ∈ H¹(D)` solving the mixed-BC advection-diffusion PDE via superposition
`u0 - ∑ k, z k • ψ k`. -/
def pollutantWeakSolQoI {Ω : Type*} (κs : ℝ) (u : Ω → Euc(9) → W1p volume pollutantOpens 2)
    (z : Euc(9)) (ω : Ω) : ℝ :=
  (κs / 2) * ∫ x in pollutantDomain, (W1p.value (u ω z) x) ^ 2
lemma pollutantWeakSolQoI_def {Ω : Type*} (κs : ℝ)
    (u : Ω → Euc(9) → W1p volume pollutantOpens 2) :
    pollutantWeakSolQoI κs u = fun z ω ↦
      (κs / 2) * ∫ x in pollutantDomain, (W1p.value (u ω z) x) ^ 2 := by rfl
@[simp, grind =] lemma pollutantWeakSolQoI_apply {Ω : Type*} (κs : ℝ)
    (u : Ω → Euc(9) → W1p volume pollutantOpens 2) (z : Euc(9)) (ω : Ω) :
    pollutantWeakSolQoI κs u z ω =
      (κs / 2) * ∫ x in pollutantDomain, (W1p.value (u ω z) x) ^ 2 := by rfl

private lemma w1p_value_memLp {w : W1p volume pollutantOpens 2} :
    MemLp (W1p.value w) 2 (volume.restrict pollutantDomain) := by
  simpa only [coe_pollutantOpens] using Lp.memLp (W1p.value w)

private lemma w1p_superposition_value_ae {u0 : W1p volume pollutantOpens 2}
    {ψ : Fin 9 → W1p volume pollutantOpens 2} (z : Euc(9)) :
    W1p.value (u0 - ∑ k : Fin 9, z k • ψ k) =ᵐ[volume.restrict pollutantDomain]
      fun x ↦ W1p.value u0 x - ∑ k : Fin 9, z k * W1p.value (ψ k) x := by
  have hsub := W1p.value_sub_ae u0 (∑ k : Fin 9, z k • ψ k)
  have hsum := W1p.value_finsetSum_ae Finset.univ (fun k : Fin 9 ↦ z k • ψ k)
  have hsmul : ∀ k : Fin 9,
      W1p.value (z k • ψ k) =ᵐ[volume.restrict pollutantOpens] fun x ↦ z k * W1p.value (ψ k) x :=
    fun k ↦ by
      have h1 := W1p.value_smul_ae (z k) (ψ k)
      filter_upwards [h1] with x hx
      simpa only [Pi.smul_apply, smul_eq_mul] using hx
  have hcomb : ∀ᵐ x ∂volume.restrict (pollutantOpens : Set Euc(2)),
      W1p.value (u0 - ∑ k : Fin 9, z k • ψ k) x =
        W1p.value u0 x - ∑ k : Fin 9, z k * W1p.value (ψ k) x := by
    have hall := ae_all_iff.mpr hsmul
    filter_upwards [hsub, hsum, hall] with x hxs hxm hxk
    simp only [Pi.sub_apply] at hxs
    rw [hxs, hxm]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ hxk k
  rw [← coe_pollutantOpens]
  exact hcomb

/-- Exact equality between the PDE weak-solution QoI and `pollutantSuperpositionQoI` on the
bulk `W1p.value` representatives when `u ω z` equals the affine PDE superposition of
`(u0 ω, ψ · ω)`, derived from `isPollutantWeakSol_superposition`. -/
theorem pollutantWeakSolQoI_eq_superpositionQoI {Ω : Type*} (κs : ℝ)
    (u0 : Ω → W1p volume pollutantOpens 2) (ψ : Fin 9 → Ω → W1p volume pollutantOpens 2)
    (u : Ω → Euc(9) → W1p volume pollutantOpens 2)
    (hu : ∀ ω z, u ω z = u0 ω - ∑ k : Fin 9, z k • ψ k ω) (z : Euc(9)) (ω : Ω) :
    pollutantWeakSolQoI κs u z ω =
      pollutantSuperpositionQoI κs (fun ω x ↦ W1p.value (u0 ω) x)
        (fun k ω x ↦ W1p.value (ψ k ω) x) z ω := by
  rw [pollutantWeakSolQoI_apply, pollutantSuperpositionQoI_apply, hu ω z]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [w1p_superposition_value_ae (u0 := u0 ω) (ψ := fun k ↦ ψ k ω) z] with x hx
  rw [hx]
  rfl

/-- Pathwise convexity of the weak-BC PDE QoI `z ↦ pollutantWeakSolQoI κs ... z ω`
when `u0 ω` and `ψ k ω` are weak mixed-BC solutions of `-ε Δu + V · ∇u = f` and `B_k`
(via `isPollutantWeakSol_superposition`). -/
theorem convexOn_pollutantWeakSolQoI {Ω : Type*} {ε κs : ℝ} (hκs : 0 ≤ κs)
    {a b : Ω → ℝ} {u0 : Ω → W1p volume pollutantOpens 2}
    {ψ : Fin 9 → Ω → W1p volume pollutantOpens 2} {ω : Ω}
    (hu0 : IsPollutantWeakSol ε (a ω) (b ω) pollutantSource (u0 ω))
    (hψ : ∀ k : Fin 9, IsPollutantWeakSol ε (a ω) (b ω) (pollutantSinkBasis k) (ψ k ω)) :
    (∀ z, IsPollutantWeakSol ε (a ω) (b ω) (fun x ↦ pollutantSource x - pollutantSink x z)
        (u0 ω - ∑ k : Fin 9, z k • ψ k ω)) ∧
      ConvexOn ℝ Set.univ
        (fun z ↦ pollutantWeakSolQoI κs (fun ω' z' ↦ u0 ω' - ∑ k : Fin 9, z' k • ψ k ω') z ω) := by
  refine ⟨fun z ↦ isPollutantWeakSol_superposition hu0 hψ z, ?_⟩
  have hconv := convexOn_pollutantSuperpositionQoI hκs
    (u0 := fun ω x ↦ W1p.value (u0 ω) x) (ψ := fun k ω x ↦ W1p.value (ψ k ω) x) (ω := ω)
    w1p_value_memLp (fun k ↦ w1p_value_memLp)
  have heq : (fun z ↦ pollutantWeakSolQoI κs (fun ω' z' ↦ u0 ω' - ∑ k : Fin 9, z' k • ψ k ω')
      z ω) = fun z ↦ pollutantSuperpositionQoI κs (fun ω x ↦ W1p.value (u0 ω) x)
        (fun k ω x ↦ W1p.value (ψ k ω) x) z ω :=
    funext fun z ↦ pollutantWeakSolQoI_eq_superpositionQoI κs u0 ψ _ (fun _ _ ↦ rfl) z ω
  rwa [heq]

/-- Fréchet differentiability and weak PDE superposition of the weak-BC PDE QoI with exact
inner-product sensitivity gradient computed from the basis weak solutions `u0, ψ k`. -/
theorem hasFDerivAt_pollutantWeakSolQoI {Ω : Type*} {ε : ℝ} (κs : ℝ)
    {a b : Ω → ℝ} {u0 : Ω → W1p volume pollutantOpens 2}
    {ψ : Fin 9 → Ω → W1p volume pollutantOpens 2} {ω : Ω}
    (hu0 : IsPollutantWeakSol ε (a ω) (b ω) pollutantSource (u0 ω))
    (hψ : ∀ k : Fin 9, IsPollutantWeakSol ε (a ω) (b ω) (pollutantSinkBasis k) (ψ k ω))
    (z : Euc(9)) :
    (∀ z', IsPollutantWeakSol ε (a ω) (b ω) (fun x ↦ pollutantSource x - pollutantSink x z')
        (u0 ω - ∑ k : Fin 9, z' k • ψ k ω)) ∧
      HasFDerivAt
        (fun z' ↦ pollutantWeakSolQoI κs (fun ω' z'' ↦ u0 ω' - ∑ k : Fin 9, z'' k • ψ k ω') z' ω)
        (innerSL ℝ (pollutantSuperpositionQoIGrad κs (fun ω x ↦ W1p.value (u0 ω) x)
          (fun k ω x ↦ W1p.value (ψ k ω) x) z ω)) z := by
  refine ⟨fun z' ↦ isPollutantWeakSol_superposition hu0 hψ z', ?_⟩
  have hf := hasFDerivAt_pollutantSuperpositionQoI κs (u0 := fun ω x ↦ W1p.value (u0 ω) x)
    (ψ := fun k ω x ↦ W1p.value (ψ k ω) x) (ω := ω) w1p_value_memLp (fun _ ↦ w1p_value_memLp) z
  refine hf.congr_of_eventuallyEq (Eventually.of_forall fun z' ↦ ?_)
  exact pollutantWeakSolQoI_eq_superpositionQoI κs u0 ψ _ (fun _ _ ↦ rfl) z' ω

/-- Joint Rockafellar–Uryasev convexity and a.e. weak PDE superposition of `ouuObjective` for weak
mixed-BC PDE solution families `(u0, ψ)` of the Section 5.2 steady advection-diffusion equation. -/
theorem convexOn_ouuObjective_pollutantWeakSol {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε τ κ κs : ℝ} (hτ : 0 ≤ τ ∧ τ < 1) (hκ : 0 ≤ κ)
    (hκs : 0 ≤ κs) (zRef : Euc(9)) {a b : Ω → ℝ}
    {u0 : Ω → W1p volume pollutantOpens 2} {ψ : Fin 9 → Ω → W1p volume pollutantOpens 2}
    (hu0 : ∀ᵐ ω ∂P, IsPollutantWeakSol ε (a ω) (b ω) pollutantSource (u0 ω))
    (hψ : ∀ᵐ ω ∂P, ∀ k, IsPollutantWeakSol ε (a ω) (b ω) (pollutantSinkBasis k) (ψ k ω))
    (hQ_int : ∀ z, Integrable
      (pollutantWeakSolQoI κs (fun ω' z' ↦ u0 ω' - ∑ k : Fin 9, z' k • ψ k ω') z) P) :
    (∀ᵐ ω ∂P, ∀ z, IsPollutantWeakSol ε (a ω) (b ω)
        (fun x ↦ pollutantSource x - pollutantSink x z)
        (u0 ω - ∑ k : Fin 9, z k • ψ k ω)) ∧
      ConvexOn ℝ Set.univ (ouuObjective P τ κ zRef
        (pollutantWeakSolQoI κs (fun ω' z' ↦ u0 ω' - ∑ k : Fin 9, z' k • ψ k ω'))) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [hu0, hψ] with ω hω0 hωψ z
    exact isPollutantWeakSol_superposition hω0 hωψ z
  · have heq : pollutantWeakSolQoI κs (fun ω' z' ↦ u0 ω' - ∑ k : Fin 9, z' k • ψ k ω') =
        pollutantSuperpositionQoI κs (fun ω x ↦ W1p.value (u0 ω) x)
          (fun k ω x ↦ W1p.value (ψ k ω) x) := by
      ext z ω
      exact pollutantWeakSolQoI_eq_superpositionQoI κs u0 ψ _ (fun _ _ ↦ rfl) z ω
    rw [heq]
    exact convexOn_ouuObjective_pollutant hτ hκ hκs zRef
      (ae_of_all _ fun _ ↦ w1p_value_memLp)
      (ae_of_all _ fun _ _ ↦ w1p_value_memLp) (heq ▸ hQ_int)

/-- Pathwise convexity, classical-to-weak embedding, and classical PDE superposition for `C²`
classical solution families `(u0, ψ)` satisfying `IsPollutantClassicalSol`. -/
theorem convexOn_pollutantClassicalSolQoI {Ω : Type*} {ε κs : ℝ} (hκs : 0 ≤ κs)
    {a b : Ω → ℝ} {u0 : Ω → Euc(2) → ℝ} {ψ : Fin 9 → Ω → Euc(2) → ℝ} {ω : Ω}
    (hu0 : IsPollutantClassicalSol ε (a ω) (b ω) pollutantSource (u0 ω))
    (hψ : ∀ k : Fin 9, IsPollutantClassicalSol ε (a ω) (b ω) (pollutantSinkBasis k) (ψ k ω)) :
    (∀ z, IsPollutantClassicalSol ε (a ω) (b ω) (fun x ↦ pollutantSource x - pollutantSink x z)
        (pollutantSuperposition u0 ψ z ω)) ∧
      (∀ z, IsPollutantWeakSol ε (a ω) (b ω) (fun x ↦ pollutantSource x - pollutantSink x z)
        (pollutantW1pOfContDiff hu0.contDiff -
          ∑ k : Fin 9, z k • pollutantW1pOfContDiff (hψ k).contDiff)) ∧
      ConvexOn ℝ Set.univ (fun z ↦ pollutantSuperpositionQoI κs u0 ψ z ω) := by
  have hw0 := isPollutantClassicalSol_to_weak hu0
  have hwψ := fun k ↦ isPollutantClassicalSol_to_weak (hψ k)
  refine ⟨fun z ↦ isPollutantClassicalSol_superposition hu0 hψ z,
    fun z ↦ isPollutantWeakSol_superposition hw0 hwψ z, ?_⟩
  have hu0_mem : MemLp (u0 ω) 2 (volume.restrict pollutantDomain) := by
    have hfin : IsFiniteMeasure (volume.restrict pollutantDomain) :=
      ⟨by rw [Measure.restrict_apply_univ, volume_pollutantDomain]; exact ENNReal.one_lt_top⟩
    obtain ⟨M, hM⟩ := isCompact_closure_pollutantDomain.exists_bound_of_continuousOn
      hu0.contDiff.continuous.continuousOn
    refine MemLp.of_bound hu0.contDiff.continuous.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem
      (by rw [← coe_pollutantOpens]; exact pollutantOpens.isOpen.measurableSet)] with x hx
    exact hM x (subset_closure hx)
  have hψ_mem : ∀ k, MemLp (ψ k ω) 2 (volume.restrict pollutantDomain) := fun k ↦ by
    have hfin : IsFiniteMeasure (volume.restrict pollutantDomain) :=
      ⟨by rw [Measure.restrict_apply_univ, volume_pollutantDomain]; exact ENNReal.one_lt_top⟩
    obtain ⟨M, hM⟩ := isCompact_closure_pollutantDomain.exists_bound_of_continuousOn
      (hψ k).contDiff.continuous.continuousOn
    refine MemLp.of_bound (hψ k).contDiff.continuous.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem
      (by rw [← coe_pollutantOpens]; exact pollutantOpens.isOpen.measurableSet)] with x hx
    exact hM x (subset_closure hx)
  exact convexOn_pollutantSuperpositionQoI hκs hu0_mem hψ_mem

/-- Fréchet differentiability and classical/weak PDE superposition of
`z ↦ pollutantSuperpositionQoI κs u0 ψ z ω` for `C²` classical mixed-BC PDE solution families
`(u0, ψ)`. -/
theorem hasFDerivAt_pollutantClassicalSolQoI {Ω : Type*} {ε : ℝ} (κs : ℝ)
    {a b : Ω → ℝ} {u0 : Ω → Euc(2) → ℝ} {ψ : Fin 9 → Ω → Euc(2) → ℝ} {ω : Ω}
    (hu0 : IsPollutantClassicalSol ε (a ω) (b ω) pollutantSource (u0 ω))
    (hψ : ∀ k : Fin 9, IsPollutantClassicalSol ε (a ω) (b ω) (pollutantSinkBasis k) (ψ k ω))
    (z : Euc(9)) :
    (∀ z', IsPollutantClassicalSol ε (a ω) (b ω) (fun x ↦ pollutantSource x - pollutantSink x z')
        (pollutantSuperposition u0 ψ z' ω)) ∧
      (∀ z', IsPollutantWeakSol ε (a ω) (b ω) (fun x ↦ pollutantSource x - pollutantSink x z')
        (pollutantW1pOfContDiff hu0.contDiff -
          ∑ k : Fin 9, z' k • pollutantW1pOfContDiff (hψ k).contDiff)) ∧
      HasFDerivAt (fun z' ↦ pollutantSuperpositionQoI κs u0 ψ z' ω)
        (innerSL ℝ (pollutantSuperpositionQoIGrad κs u0 ψ z ω)) z := by
  have hw0 := isPollutantClassicalSol_to_weak hu0
  have hwψ := fun k ↦ isPollutantClassicalSol_to_weak (hψ k)
  refine ⟨fun z' ↦ isPollutantClassicalSol_superposition hu0 hψ z',
    fun z' ↦ isPollutantWeakSol_superposition hw0 hwψ z', ?_⟩
  have hu0_mem : MemLp (u0 ω) 2 (volume.restrict pollutantDomain) := by
    have hfin : IsFiniteMeasure (volume.restrict pollutantDomain) :=
      ⟨by rw [Measure.restrict_apply_univ, volume_pollutantDomain]; exact ENNReal.one_lt_top⟩
    obtain ⟨M, hM⟩ := isCompact_closure_pollutantDomain.exists_bound_of_continuousOn
      hu0.contDiff.continuous.continuousOn
    refine MemLp.of_bound hu0.contDiff.continuous.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem
      (by rw [← coe_pollutantOpens]; exact pollutantOpens.isOpen.measurableSet)] with x hx
    exact hM x (subset_closure hx)
  have hψ_mem : ∀ k, MemLp (ψ k ω) 2 (volume.restrict pollutantDomain) := fun k ↦ by
    have hfin : IsFiniteMeasure (volume.restrict pollutantDomain) :=
      ⟨by rw [Measure.restrict_apply_univ, volume_pollutantDomain]; exact ENNReal.one_lt_top⟩
    obtain ⟨M, hM⟩ := isCompact_closure_pollutantDomain.exists_bound_of_continuousOn
      (hψ k).contDiff.continuous.continuousOn
    refine MemLp.of_bound (hψ k).contDiff.continuous.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem
      (by rw [← coe_pollutantOpens]; exact pollutantOpens.isOpen.measurableSet)] with x hx
    exact hM x (subset_closure hx)
  exact hasFDerivAt_pollutantSuperpositionQoI κs hu0_mem hψ_mem z

/-- Joint Rockafellar–Uryasev convexity and a.e. classical PDE superposition of `ouuObjective` for
`C²` classical mixed-BC PDE solution families `(u0, ψ)`. -/
theorem convexOn_ouuObjective_pollutantClassicalSol {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε τ κ κs : ℝ} (hτ : 0 ≤ τ ∧ τ < 1) (hκ : 0 ≤ κ)
    (hκs : 0 ≤ κs) (zRef : Euc(9)) {a b : Ω → ℝ}
    {u0 : Ω → Euc(2) → ℝ} {ψ : Fin 9 → Ω → Euc(2) → ℝ}
    (hu0 : ∀ᵐ ω ∂P, IsPollutantClassicalSol ε (a ω) (b ω) pollutantSource (u0 ω))
    (hψ : ∀ᵐ ω ∂P, ∀ k, IsPollutantClassicalSol ε (a ω) (b ω) (pollutantSinkBasis k) (ψ k ω))
    (hQ_int : ∀ z, Integrable (pollutantSuperpositionQoI κs u0 ψ z) P) :
    (∀ᵐ ω ∂P, ∀ z, IsPollutantClassicalSol ε (a ω) (b ω)
        (fun x ↦ pollutantSource x - pollutantSink x z)
        (pollutantSuperposition u0 ψ z ω)) ∧
      ConvexOn ℝ Set.univ (ouuObjective P τ κ zRef (pollutantSuperpositionQoI κs u0 ψ)) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [hu0, hψ] with ω hω0 hωψ z
    exact isPollutantClassicalSol_superposition hω0 hωψ z
  · have hae0 : ∀ᵐ ω ∂P, MemLp (u0 ω) 2 (volume.restrict pollutantDomain) := by
      filter_upwards [hu0] with ω hω
      have hfin : IsFiniteMeasure (volume.restrict pollutantDomain) :=
        ⟨by rw [Measure.restrict_apply_univ, volume_pollutantDomain]; exact ENNReal.one_lt_top⟩
      obtain ⟨M, hM⟩ := isCompact_closure_pollutantDomain.exists_bound_of_continuousOn
        hω.contDiff.continuous.continuousOn
      refine MemLp.of_bound hω.contDiff.continuous.aestronglyMeasurable M ?_
      filter_upwards [ae_restrict_mem
        (by rw [← coe_pollutantOpens]; exact pollutantOpens.isOpen.measurableSet)] with x hx
      exact hM x (subset_closure hx)
    have haeψ : ∀ᵐ ω ∂P, ∀ k, MemLp (ψ k ω) 2 (volume.restrict pollutantDomain) := by
      filter_upwards [hψ] with ω hω k
      have hfin : IsFiniteMeasure (volume.restrict pollutantDomain) :=
        ⟨by rw [Measure.restrict_apply_univ, volume_pollutantDomain]; exact ENNReal.one_lt_top⟩
      obtain ⟨M, hM⟩ := isCompact_closure_pollutantDomain.exists_bound_of_continuousOn
        (hω k).contDiff.continuous.continuousOn
      refine MemLp.of_bound (hω k).contDiff.continuous.aestronglyMeasurable M ?_
      filter_upwards [ae_restrict_mem
        (by rw [← coe_pollutantOpens]; exact pollutantOpens.isOpen.measurableSet)] with x hx
      exact hM x (subset_closure hx)
    exact convexOn_ouuObjective_pollutant hτ hκ hκs zRef hae0 haeψ hQ_int

end PDECoefficientBridge

/-! ### 3. Non-constant PDE-coupled witness under `pollutantParamProductLaw` -/

section Witness

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-- Smooth spatial profile `g(x) = x₁ * (2 - x₁)` vanishing on the Dirichlet inflow edge
`{0} × [0, 1]` and having vanishing normal derivative `∂_n g = 0` on all three Neumann edges
`x₁ = 1`, `x₂ = 0`, `x₂ = 1`, with constant Laplacian `Δ g = -2`. -/
private def witnessProfile (x : Euc(2)) : ℝ := x 0 * (2 - x 0)

private lemma witnessProfile_contDiff : ContDiff ℝ 2 witnessProfile := by
  have hp0 : ContDiff ℝ 2 (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  exact hp0.mul (contDiff_const.sub hp0)

private lemma witnessProfile_grad (x : Euc(2)) :
    ∇ witnessProfile x = (2 - 2 * x 0) • EuclideanSpace.single (0 : Fin 2) 1 := by
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt (x := x)
  have hfn : HasFDerivAt witnessProfile
      ((2 - 2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) x := by
    have hm := hp0.mul (hp0.const_sub 2)
    refine hm.congr_fderiv (ContinuousLinearMap.ext fun δ ↦ ?_)
    change x 0 * (-δ 0) + (2 - x 0) * δ 0 = (2 - 2 * x 0) * δ 0
    ring
  have hg : HasGradientAt witnessProfile
      ((2 - 2 * x 0) • EuclideanSpace.single (0 : Fin 2) 1) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hfn.congr_fderiv (ContinuousLinearMap.ext fun δ ↦ ?_)
    simp [EuclideanSpace.inner_single_left]
  exact hg.gradient

private lemma witnessProfile_laplacian (x : Euc(2)) : Δ witnessProfile x = -2 := by
  let e := stdOrthonormalBasis ℝ Euc(2)
  have hderiv : Differentiable ℝ (fderiv ℝ witnessProfile) :=
    (witnessProfile_contDiff.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply e (hderiv x)]
  have hf_eq : ∀ v : Euc(2), (fun y : Euc(2) ↦ fderiv ℝ witnessProfile y v) =
      fun y : Euc(2) ↦ (2 - 2 * y 0) * v 0 := fun v ↦ funext fun y ↦ by
    rw [← inner_gradient_left, witnessProfile_grad y, real_inner_smul_left,
      EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul]
  have hdf : ∀ v : Euc(2),
      fderiv ℝ (fun y : Euc(2) ↦ fderiv ℝ witnessProfile y v) x v = -2 * (v 0) ^ 2 := fun v ↦ by
    rw [hf_eq v]
    have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt (x := x)
    have h1 : HasFDerivAt (fun y : Euc(2) ↦ (2 - 2 * y 0) * v 0)
        ((-2 * v 0) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) x := by
      have hsub := ((hp0.const_mul 2).const_sub 2).mul_const (v 0)
      refine hsub.congr_fderiv (ContinuousLinearMap.ext fun δ ↦ ?_)
      simp; ring
    rw [h1.fderiv]; simp; ring
  simp_rw [hdf]
  rw [← Finset.mul_sum]
  have hsum : ∑ m : Fin (finrank ℝ Euc(2)), (e m 0) ^ 2 = 1 := by
    let u0 : Euc(2) := EuclideanSpace.single 0 1
    have h0 : ∑ m : Fin (finrank ℝ Euc(2)), ⟪u0, e m⟫_ℝ * ⟪e m, u0⟫_ℝ = ⟪u0, u0⟫_ℝ :=
      e.sum_inner_mul_inner u0 u0
    have h1 : ⟪u0, u0⟫_ℝ = 1 := by simp [u0]
    have h2 : ∀ m, ⟪u0, e m⟫_ℝ * ⟪e m, u0⟫_ℝ = (e m 0) ^ 2 := fun m ↦ by
      simp [u0, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]; ring
    simp_rw [h2] at h0; rw [h1] at h0; exact h0
  rw [hsum, mul_one]

private lemma witnessProfile_boundary_dirichlet (x : Euc(2))
    (hx : x ∈ pollutantDirichletFacet) : witnessProfile x = 0 := by
  rw [mem_pollutantDirichletFacet] at hx
  simp [witnessProfile, hx.1]

private lemma unitCubeNormal_inl_val (k : Fin 2) :
    unitCubeNormal 2 (Sum.inl k) = EuclideanSpace.single k 1 := rfl

private lemma unitCubeNormal_inr_val (k : Fin 2) :
    unitCubeNormal 2 (Sum.inr k) = -EuclideanSpace.single k 1 := rfl

private lemma unitCubeThreshold_inl_val (k : Fin 2) :
    unitCubeThreshold 2 (Sum.inl k) = 1 := rfl

private lemma witnessProfile_boundary_neumann (i : Fin 2 ⊕ Fin 2)
    (hi : i ≠ pollutantDirichletFacetIdx) (x : Euc(2))
    (hx : x ∈ polyhedronFacet (unitCubeNormal 2) (unitCubeThreshold 2) i) :
    ⟪∇ witnessProfile x, unitCubeNormal 2 i⟫_ℝ = 0 := by
  rw [witnessProfile_grad x, real_inner_smul_left]
  rw [polyhedronFacet_eq_closedPolyhedron_inter nonempty_and_isBounded_pollutantDomain.1,
    Set.mem_inter_iff, mem_polyhedronHyperplane_iff] at hx
  rcases i with k | k
  · fin_cases k
    · have hx2 := hx.2
      rw [unitCubeNormal_inl_val, unitCubeThreshold_inl_val,
        EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial] at hx2
      dsimp at hx2 ⊢
      rw [hx2]; ring
    · rw [unitCubeNormal_inl_val, EuclideanSpace.inner_single_right, one_mul,
        starRingEnd_apply, star_trivial, PiLp.single_apply]
      simp
  · fin_cases k
    · exact absurd pollutantDirichletFacetIdx_def.symm hi
    · rw [unitCubeNormal_inr_val, inner_neg_right, EuclideanSpace.inner_single_right, one_mul,
        starRingEnd_apply, star_trivial, PiLp.single_apply]
      simp

private lemma integral_witness_1d :
    ∫ t in Set.Ioo (0 : ℝ) 1, (t * (2 - t)) ^ 2 = (8 / 15 : ℝ) := by
  have hi : ∫ t in (0 : ℝ)..1, (t * (2 - t)) ^ 2 = (8 / 15 : ℝ) := by
    let F : ℝ → ℝ := fun t ↦ (4 / 3) * t ^ 3 - t ^ 4 + (1 / 5) * t ^ 5
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((t * (2 - t)) ^ 2) t := fun t _ ↦ by
      have h3 := (hasDerivAt_pow 3 t).const_mul (4 / 3 : ℝ)
      have h4 := hasDerivAt_pow 4 t
      have h5 := (hasDerivAt_pow 5 t).const_mul (1 / 5 : ℝ)
      convert (h3.sub h4).add h5 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    norm_num [F]
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  exact hi

private lemma witness_integral_profile_sq :
    ∫ x in pollutantDomain, (witnessProfile x) ^ 2 = (8 / 15 : ℝ) := by
  have heq_pi : pollutantDomain = (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
      (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1) := by
    ext x; simp [mem_pollutantDomain, Fin.forall_fin_two]
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  have hm_prod : (volume : Measure (ℝ × ℝ)).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1) =
      (volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hprod_meas :
      ∫ y in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, (y.1 * (2 - y.1)) ^ 2 =
        ∫ y : ℝ × ℝ, (y.1 * (2 - y.1)) ^ 2
          ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
    rw [hm_prod]
  have hset : ∫ x in pollutantDomain, (witnessProfile x) ^ 2 =
      ∫ y : ℝ × ℝ, (y.1 * (2 - y.1)) ^ 2
        ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
    rw [← hprod_meas, heq_pi]
    have h1 := hmp.setIntegral_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.measurableEmbedding
      (fun y : Fin 2 → ℝ ↦ (y 0 * (2 - y 0)) ^ 2)
      (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1)
    have hfun : (fun x : Euc(2) ↦ (witnessProfile x) ^ 2) =
        fun x ↦ ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm x 0 *
          (2 - (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm x 0)) ^ 2 := funext fun x ↦ by
      simp [witnessProfile]
    rw [hfun, h1]
    have hpi := MeasureTheory.volume_preserving_finTwoArrow ℝ
    have hpair : (volume : Measure (Fin 2 → ℝ)).restrict
        (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1) =
        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
          (volume.restrict (Set.Ioo (0 : ℝ) 1))).map
          (fun p : ℝ × ℝ ↦ ![p.1, p.2]) := by
      have hres := hpi.symm.restrict_preimage_emb
        (MeasurableEquiv.finTwoArrow.symm.measurableEmbedding)
        (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1)
      have hmap_eq := (hpi.symm.restrict_preimage_emb
        MeasurableEquiv.finTwoArrow.symm.measurableEmbedding
        (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1)).map_eq
      have himg : (MeasurableEquiv.finTwoArrow (α := ℝ)).symm ⁻¹'
          (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1) =
          Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := by
        ext p; simp [Fin.forall_fin_two]
      rw [himg] at hmap_eq
      rw [← hmap_eq, ← hm_prod]
      rfl
    rw [hpair]
    have hmeas_map : AEMeasurable (fun p : ℝ × ℝ ↦ ![p.1, p.2])
        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) :=
      (continuous_pi fun i ↦ by
        fin_cases i <;> [exact continuous_fst; exact continuous_snd]).measurable.aemeasurable
    have hmeas_int : AEStronglyMeasurable (fun y : Fin 2 → ℝ ↦ (y 0 * (2 - y 0)) ^ 2)
        (((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))).map
          (fun p : ℝ × ℝ ↦ ![p.1, p.2])) := by
      refine Continuous.aestronglyMeasurable ?_
      have hc0 : Continuous (fun y : Fin 2 → ℝ ↦ y 0) := continuous_apply 0
      fun_prop
    rw [integral_map hmeas_map hmeas_int]
    simp only [Matrix.cons_val_zero]
    rw [← hm_prod]
  have hfin1 : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Ioo]⟩
  have hint_prod : Integrable (fun y : ℝ × ℝ ↦ (y.1 * (2 - y.1)) ^ 2)
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
    have hmem : ∀ᵐ y ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
        (volume.restrict (Set.Ioo (0 : ℝ) 1))), y ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := by
      rw [← hm_prod]
      exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
    have hmeas_y : AEStronglyMeasurable (fun y : ℝ × ℝ ↦ (y.1 * (2 - y.1)) ^ 2)
        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) :=
      Continuous.aestronglyMeasurable (by fun_prop)
    refine (MemLp.of_bound (p := ⊤) hmeas_y 1 ?_).integrable le_top
    filter_upwards [hmem] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h0 : 0 ≤ y.1 := hy.1.1.le
    have h1 : y.1 ≤ 1 := hy.1.2.le
    have hp0 : 0 ≤ y.1 * (2 - y.1) := mul_nonneg h0 (by linarith)
    have hp1 : y.1 * (2 - y.1) ≤ 1 := by nlinarith [sq_nonneg (1 - y.1)]
    exact pow_le_one₀ hp0 hp1
  rw [hset, integral_prod _ hint_prod]
  have hinner : (fun x : ℝ ↦ ∫ _y : ℝ, (x * (2 - x)) ^ 2 ∂volume.restrict (Set.Ioo (0 : ℝ) 1)) =
      fun x : ℝ ↦ (x * (2 - x)) ^ 2 := funext fun x ↦ by
    rw [integral_const, measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioo,
      sub_zero]
    simp
  rw [hinner, integral_witness_1d]

private lemma witnessProfile_scaled_sol (c a b : ℝ) :
    IsPollutantClassicalSol 1 a b
      (fun x ↦ 2 * c + c * ((b - a * x 0) * (2 - 2 * x 0)))
      (fun x ↦ c * witnessProfile x) := by
  have hcont : ContDiff ℝ 2 (fun x : Euc(2) ↦ c * witnessProfile x) :=
    contDiff_const.mul witnessProfile_contDiff
  have hgrad : ∀ x : Euc(2),
      ∇ (fun y : Euc(2) ↦ c * witnessProfile y) x = c • ∇ witnessProfile x := fun x ↦ by
    have hg : HasGradientAt (fun y : Euc(2) ↦ c * witnessProfile y)
        (c • ∇ witnessProfile x) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have h1 := ((witnessProfile_contDiff.differentiable (by norm_num) x).hasGradientAt)
      rw [hasGradientAt_iff_hasFDerivAt] at h1
      have h2 := h1.const_mul c
      convert h2 using 1
      ext δ; simp [map_smul]
    exact hg.gradient
  have hlap : ∀ x : Euc(2), Δ (fun y : Euc(2) ↦ c * witnessProfile y) x = -2 * c := fun x ↦ by
    change Δ (c • witnessProfile) x = _
    rw [InnerProductSpace.laplacian_smul c witnessProfile_contDiff.contDiffAt,
      witnessProfile_laplacian x, smul_eq_mul]
    ring
  rw [isPollutantClassicalSol_def]
  refine ⟨zero_lt_one, hcont, fun x _ ↦ ?_, fun x hx ↦ ?_, fun i hi x hx ↦ ?_⟩
  · rw [hlap x, hgrad x, real_inner_smul_right, witnessProfile_grad x, real_inner_smul_right]
    have hin : ⟪pollutantVelocity a b x, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ =
        b - a * x 0 := by
      rw [EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul,
        pollutantVelocity_apply_zero]
    rw [hin]
    ring
  · rw [witnessProfile_boundary_dirichlet x hx, mul_zero]
  · rw [one_mul, hgrad x, real_inner_smul_left, witnessProfile_boundary_neumann i hi x hx, mul_zero]

private lemma measure_productLaw_sq_add_eq_zero (c : ℝ) (r : ℝ) :
    pollutantParamProductLaw {p : ℝ × ℝ | (p.1 + p.2 - c) ^ 2 = r} = 0 := by
  have hs_meas : MeasurableSet {p : ℝ × ℝ | (p.1 + p.2 - c) ^ 2 = r} :=
    (Continuous.measurable (by fun_prop)) (measurableSet_singleton r)
  have hprobA := isProbabilityMeasure_pollutantParamLawA
  have hprobB := isProbabilityMeasure_pollutantParamLawB
  rw [pollutantParamProductLaw_def, Measure.prod_apply_symm hs_meas]
  have hmeas_int : Measurable fun b : ℝ ↦
      pollutantParamLawA ((fun a : ℝ ↦ (a, b)) ⁻¹' {p : ℝ × ℝ | (p.1 + p.2 - c) ^ 2 = r}) :=
    measurable_measure_prodMk_right hs_meas
  refine (lintegral_eq_zero_iff' hmeas_int.aemeasurable).mpr (ae_of_all _ fun b ↦ ?_)
  have hpre : (fun a : ℝ ↦ (a, b)) ⁻¹' {p : ℝ × ℝ | (p.1 + p.2 - c) ^ 2 = r} =
      {a : ℝ | (a + b - c) ^ 2 = r} := rfl
  change pollutantParamLawA ((fun a : ℝ ↦ (a, b)) ⁻¹' {p : ℝ × ℝ | (p.1 + p.2 - c) ^ 2 = r}) = 0
  rw [hpre]
  by_cases hr : 0 ≤ r
  · have hsub : {a : ℝ | (a + b - c) ^ 2 = r} ⊆
        ({c - b + Real.sqrt r, c - b - Real.sqrt r} : Set ℝ) := fun a ha ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
      have hsq : (a + b - c) ^ 2 = (Real.sqrt r) ^ 2 := by rw [ha, Real.sq_sqrt hr]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
      · left; linarith
      · right; linarith
    have ha_zero : ∀ t : ℝ, pollutantParamLawA {t} = 0 := fun t ↦ by
      rw [pollutantParamLawA_def, TauCeti.Probability.uniformMeasure_apply]
      have hinter : ({t} : Set ℝ) ∩ Set.Ioc (4.95 : ℝ) 5.05 ⊆ {t} := Set.inter_subset_left
      rw [measure_mono_null hinter Real.volume_singleton, mul_zero]
    have hpair0 : pollutantParamLawA ({c - b + Real.sqrt r, c - b - Real.sqrt r} : Set ℝ) = 0 := by
      rw [Set.insert_eq]
      exact nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans_eq
        (by rw [ha_zero _, ha_zero _, add_zero]))
    exact measure_mono_null hsub hpair0
  · have hemp : {a : ℝ | (a + b - c) ^ 2 = r} = ∅ := by
      ext a; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h; exact hr (h ▸ sq_nonneg _)
    rw [hemp, measure_empty]

private lemma pollutantSuperposition_witness_eval (z : Euc(9)) (p : ℝ × ℝ) (x : Euc(2)) :
    pollutantSuperposition (fun q y ↦ (q.1 + q.2) * witnessProfile y)
        (fun _ _ y ↦ (1 / 9 : ℝ) * witnessProfile y) z p x =
      (p.1 + p.2 - (1 / 9 : ℝ) * ∑ k : Fin 9, z k) * witnessProfile x := by
  rw [pollutantSuperposition_apply]
  have hs : ∑ k : Fin 9, z k * ((1 / 9 : ℝ) * witnessProfile x) =
      ((1 / 9 : ℝ) * ∑ k : Fin 9, z k) * witnessProfile x := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hs]; ring

private lemma pollutantSuperpositionQoI_witness_eval (z : Euc(9)) (p : ℝ × ℝ) :
    pollutantSuperpositionQoI pollutantKappaS (fun q y ↦ (q.1 + q.2) * witnessProfile y)
        (fun _ _ y ↦ (1 / 9 : ℝ) * witnessProfile y) z p =
      (8000 / 3 : ℝ) * (p.1 + p.2 - (1 / 9 : ℝ) * ∑ k : Fin 9, z k) ^ 2 := by
  rw [pollutantSuperpositionQoI_apply]
  have heq : (fun x ↦ (pollutantSuperposition (fun q y ↦ (q.1 + q.2) * witnessProfile y)
        (fun _ _ y ↦ (1 / 9 : ℝ) * witnessProfile y) z p x) ^ 2) =
      fun x ↦ (p.1 + p.2 - (1 / 9 : ℝ) * ∑ k : Fin 9, z k) ^ 2 * (witnessProfile x) ^ 2 := by
    ext x; rw [pollutantSuperposition_witness_eval]; ring
  rw [heq, integral_const_mul, witness_integral_profile_sq, pollutantKappaS_def]
  ring

private lemma pollutantSuperpositionQoIGrad_witness_eval (z : Euc(9)) (p : ℝ × ℝ) (k : Fin 9) :
    pollutantSuperpositionQoIGrad pollutantKappaS (fun q y ↦ (q.1 + q.2) * witnessProfile y)
        (fun _ _ y ↦ (1 / 9 : ℝ) * witnessProfile y) z p k =
      -(16000 / 27 : ℝ) * (p.1 + p.2 - (1 / 9 : ℝ) * ∑ j : Fin 9, z j) := by
  rw [pollutantSuperpositionQoIGrad_apply]
  have heq : (fun x ↦ pollutantSuperposition (fun q y ↦ (q.1 + q.2) * witnessProfile y)
        (fun _ _ y ↦ (1 / 9 : ℝ) * witnessProfile y) z p x * ((1 / 9 : ℝ) * witnessProfile x)) =
      fun x ↦ ((p.1 + p.2 - (1 / 9 : ℝ) * ∑ j : Fin 9, z j) * (1 / 9 : ℝ)) *
        (witnessProfile x) ^ 2 := by
    ext x; rw [pollutantSuperposition_witness_eval]; ring
  rw [heq, integral_const_mul, witness_integral_profile_sq, pollutantKappaS_def]
  ring

/-- Non-constant PDE-coupled intended-domain witness for Section 5.2 under
`pollutantParamProductLaw` (`a ~ U[4.95, 5.05]`, `b ~ U[3.05, 3.95]`): constructs smooth
spatial concentration modes `u0 (a, b) x = (a + b) * x₁ (2 - x₁)` and
`ψ k (a, b) x = (1 / 9) * x₁ (2 - x₁)` satisfying homogeneous Dirichlet condition on
`pollutantDirichletFacet`, homogeneous Neumann condition on all remaining facets, and both the
classical and Sobolev weak mixed-BC steady advection-diffusion PDEs with smooth forcings
`rhs0 p` and `rhsk p`; proves `IsRegularQoI pollutantParamProductLaw 2 Q Qz` (including
`IsAtomFreeRV` via `Measure.prod_apply_symm`), nonzero gradient sensitivity
`Qz pollutantZ0 p k < 0` at `z_0 = [0.1]^9`, and joint Rockafellar–Uryasev convexity of
`ouuObjective pollutantParamProductLaw pollutantTau 1 0 Q`. -/
theorem pollutantSuperpositionQoI_witness :
    let P := pollutantParamProductLaw
    let u0 : ℝ × ℝ → Euc(2) → ℝ := fun p x ↦ (p.1 + p.2) * (x 0 * (2 - x 0))
    let ψ : Fin 9 → ℝ × ℝ → Euc(2) → ℝ := fun _ _ x ↦ (1 / 9 : ℝ) * (x 0 * (2 - x 0))
    let rhs0 : ℝ × ℝ → Euc(2) → ℝ :=
      fun p x ↦ 2 * (p.1 + p.2) + (p.1 + p.2) * ((p.2 - p.1 * x 0) * (2 - 2 * x 0))
    let rhsk : ℝ × ℝ → Euc(2) → ℝ :=
      fun p x ↦ 2 * (1 / 9 : ℝ) + (1 / 9 : ℝ) * ((p.2 - p.1 * x 0) * (2 - 2 * x 0))
    let Q := pollutantSuperpositionQoI pollutantKappaS u0 ψ
    let Qz := pollutantSuperpositionQoIGrad pollutantKappaS u0 ψ
    (∀ᵐ p ∂P, IsPollutantClassicalSol 1 p.1 p.2 (rhs0 p) (u0 p)) ∧
      (∀ᵐ p ∂P, ∀ k, IsPollutantClassicalSol 1 p.1 p.2 (rhsk p) (ψ k p)) ∧
      (∀ᵐ p ∂P, ∀ z : Euc(9),
        IsPollutantWeakSol 1 p.1 p.2
          (fun x ↦ rhs0 p x - ∑ k : Fin 9, z k * rhsk p x)
          (pollutantW1pOfContDiff
              ((contDiff_const (c := p.1 + p.2)).mul
                ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.mul
                  (contDiff_const (c := (2 : ℝ)) |>.sub
                    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff)) :
                ContDiff ℝ 2 (u0 p)) -
            ∑ k : Fin 9, z k • pollutantW1pOfContDiff
              ((contDiff_const (c := (1 / 9 : ℝ))).mul
                ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.mul
                  (contDiff_const (c := (2 : ℝ)) |>.sub
                    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff)) :
                ContDiff ℝ 2 (ψ k p)))) ∧
      IsRegularQoI P 2 Q Qz ∧
      (∀ᵐ p ∂P, ∀ k : Fin 9, Qz pollutantZ0 p k < 0) ∧
      ConvexOn ℝ Set.univ (ouuObjective P pollutantTau 1 0 Q) := by
  intro P u0 ψ rhs0 rhsk Q Qz
  have hprobA := isProbabilityMeasure_pollutantParamLawA
  have hprobB := isProbabilityMeasure_pollutantParamLawB
  have hprobP := isProbabilityMeasure_pollutantParamProductLaw
  have hp_box : ∀ᵐ p ∂P, p.1 ∈ Set.Ioc (4.95 : ℝ) 5.05 ∧ p.2 ∈ Set.Ioc (3.05 : ℝ) 3.95 := by
    have haeA : ∀ᵐ a ∂pollutantParamLawA, a ∈ Set.Ioc (4.95 : ℝ) 5.05 := by
      rw [pollutantParamLawA_def]; exact TauCeti.Probability.ae_mem_Ioc_uniformMeasure
    have haeB : ∀ᵐ b ∂pollutantParamLawB, b ∈ Set.Ioc (3.05 : ℝ) 3.95 := by
      rw [pollutantParamLawB_def]; exact TauCeti.Probability.ae_mem_Ioc_uniformMeasure
    rw [show P = pollutantParamLawA.prod pollutantParamLawB from pollutantParamProductLaw_def,
      Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.prod measurableSet_Ioc)]
    filter_upwards [haeA] with a ha
    filter_upwards [haeB] with b hb
    exact ⟨ha, hb⟩
  have hclass0 : ∀ p : ℝ × ℝ, IsPollutantClassicalSol 1 p.1 p.2 (rhs0 p) (u0 p) := fun p ↦
    witnessProfile_scaled_sol (p.1 + p.2) p.1 p.2
  have hclassk : ∀ (p : ℝ × ℝ) (k : Fin 9), IsPollutantClassicalSol 1 p.1 p.2 (rhsk p) (ψ k p) :=
    fun p _ ↦ witnessProfile_scaled_sol (1 / 9 : ℝ) p.1 p.2
  have hweak_tot : ∀ (p : ℝ × ℝ) (z : Euc(9)),
      IsPollutantWeakSol 1 p.1 p.2 (fun x ↦ rhs0 p x - ∑ k : Fin 9, z k * rhsk p x)
        (pollutantW1pOfContDiff
            ((contDiff_const (c := p.1 + p.2)).mul
              ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.mul
                (contDiff_const (c := (2 : ℝ)) |>.sub
                  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff)) :
              ContDiff ℝ 2 (u0 p)) -
          ∑ k : Fin 9, z k • pollutantW1pOfContDiff
            ((contDiff_const (c := (1 / 9 : ℝ))).mul
              ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.mul
                (contDiff_const (c := (2 : ℝ)) |>.sub
                  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff)) :
              ContDiff ℝ 2 (ψ k p))) := by
    intro p z
    have hcoeff := memLp_energyIntegrand_pollutant 1 p.1 p.2
    have hw0 := isPollutantClassicalSol_to_weak (hclass0 p)
    have hwk := fun k ↦ isPollutantClassicalSol_to_weak (hclassk p k)
    have hdir_sum : pollutantDirichletTrace
        (pollutantW1pOfContDiff (hclass0 p).contDiff -
          ∑ k : Fin 9, z k • pollutantW1pOfContDiff (hclassk p k).contDiff) = 0 := by
      rw [map_sub, map_sum]
      have h0d : pollutantDirichletTrace (pollutantW1pOfContDiff (hclass0 p).contDiff) = 0 :=
        (isPollutantWeakSol_def 1 p.1 p.2 (rhs0 p) _).mp hw0 |>.2.1
      have hkd : ∀ k : Fin 9,
          pollutantDirichletTrace (pollutantW1pOfContDiff (hclassk p k).contDiff) = 0 := fun k ↦
        (isPollutantWeakSol_def 1 p.1 p.2 (rhsk p) _).mp (hwk k) |>.2.1
      rw [h0d, zero_sub, neg_eq_zero]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [map_smul, hkd k, smul_zero]
    rw [isPollutantWeakSol_def]
    refine ⟨zero_lt_one, hdir_sum, fun v hv ↦ ?_⟩
    have hform_sum : ∀ s : Finset (Fin 9),
        TauCeti.PDE.energyFormH1 (pollutantPrincipalCoeff 1) (pollutantVelocity p.1 p.2) 0
            (∑ k ∈ s, z k • pollutantW1pOfContDiff (hclassk p k).contDiff) v =
          ∑ k ∈ s, z k * TauCeti.PDE.energyFormH1 (pollutantPrincipalCoeff 1)
            (pollutantVelocity p.1 p.2) 0 (pollutantW1pOfContDiff (hclassk p k).contDiff) v := by
      intro s; classical
      induction s using Finset.induction with
      | empty => simp [TauCeti.PDE.energyFormH1_zero_left]
      | insert k s hks ih =>
        rw [Finset.sum_insert hks, TauCeti.PDE.energyFormH1_add_left hcoeff,
          TauCeti.PDE.energyFormH1_smul_left, ih, Finset.sum_insert hks]
    have hfin_dom : IsFiniteMeasure (volume.restrict pollutantDomain) :=
      ⟨by rw [Measure.restrict_apply_univ, volume_pollutantDomain]; exact ENNReal.one_lt_top⟩
    have hfin_opens : IsFiniteMeasure (volume.restrict (pollutantOpens : Set Euc(2))) := by
      rwa [coe_pollutantOpens]
    have hv_int : Integrable (W1p.value v) (volume.restrict pollutantDomain) := by
      have hv0 : Integrable (W1p.value v) (volume.restrict (pollutantOpens : Set Euc(2))) :=
        (Lp.memLp (W1p.value v)).integrable one_le_two
      simpa only [coe_pollutantOpens] using hv0
    have hint_cont : ∀ {gfun : Euc(2) → ℝ}, Continuous gfun →
        Integrable (fun x ↦ gfun x * W1p.value v x) (volume.restrict pollutantDomain) := by
      intro gfun hgfun
      obtain ⟨M, hM⟩ := isCompact_closure_pollutantDomain.exists_bound_of_continuousOn
        hgfun.continuousOn
      refine Integrable.bdd_mul (c := M) hv_int hgfun.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem
        (by rw [← coe_pollutantOpens]; exact pollutantOpens.isOpen.measurableSet)] with x hx
      exact hM x (subset_closure hx)
    have hcont_rhs0 : Continuous (rhs0 p) := by dsimp only [rhs0]; fun_prop
    have hcont_rhsk : Continuous (rhsk p) := by dsimp only [rhsk]; fun_prop
    have hint_rhs0 := hint_cont hcont_rhs0
    have hint_rhsk := hint_cont hcont_rhsk
    have hint_diff : Integrable (fun x ↦ (∑ k : Fin 9, z k * rhsk p x) * W1p.value v x)
        (volume.restrict pollutantDomain) :=
      hint_cont (continuous_finsetSum Finset.univ fun _ _ ↦ continuous_const.mul hcont_rhsk)
    change TauCeti.PDE.energyFormH1 (pollutantPrincipalCoeff 1) (pollutantVelocity p.1 p.2) 0
        (pollutantW1pOfContDiff (hclass0 p).contDiff -
          ∑ k : Fin 9, z k • pollutantW1pOfContDiff (hclassk p k).contDiff) v = _
    have hw0_eq := (isPollutantWeakSol_def 1 p.1 p.2 (rhs0 p) _).mp hw0 |>.2.2 v hv
    have hwk_eq : ∀ k : Fin 9,
        TauCeti.PDE.energyFormH1 (pollutantPrincipalCoeff 1) (pollutantVelocity p.1 p.2) 0
          (pollutantW1pOfContDiff (hclassk p k).contDiff) v =
          ∫ x in pollutantDomain, rhsk p x * W1p.value v x := fun k ↦
      (isPollutantWeakSol_def 1 p.1 p.2 (rhsk p) _).mp (hwk k) |>.2.2 v hv
    have hsum_k :
        ∑ k : Fin 9, z k * TauCeti.PDE.energyFormH1 (pollutantPrincipalCoeff 1)
            (pollutantVelocity p.1 p.2) 0 (pollutantW1pOfContDiff (hclassk p k).contDiff) v =
          ∑ k : Fin 9, z k * ∫ x in pollutantDomain, rhsk p x * W1p.value v x :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hwk_eq k]
    rw [TauCeti.PDE.energyFormH1_sub_left hcoeff, hw0_eq, hform_sum, hsum_k]
    have hsum_int :
        ∑ k : Fin 9, z k * ∫ x in pollutantDomain, rhsk p x * W1p.value v x =
          ∫ x in pollutantDomain, (∑ k : Fin 9, z k * rhsk p x) * W1p.value v x := by
      simp_rw [← integral_const_mul,
        ← integral_finsetSum Finset.univ fun k _ ↦ hint_rhsk.const_mul (z k)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum_int, ← integral_sub hint_rhs0 hint_diff]
    refine integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  have hQ_eq : ∀ z p, Q z p =
      (8000 / 3 : ℝ) * (p.1 + p.2 - (1 / 9 : ℝ) * ∑ k : Fin 9, z k) ^ 2 :=
    pollutantSuperpositionQoI_witness_eval
  have hQz_eq : ∀ z p k, Qz z p k =
      -(16000 / 27 : ℝ) * (p.1 + p.2 - (1 / 9 : ℝ) * ∑ j : Fin 9, z j) :=
    pollutantSuperpositionQoIGrad_witness_eval
  have hQ_mem : ∀ z, MemLp (Q z) 2 P := fun z ↦ by
    have hmeas : AEStronglyMeasurable (Q z) P :=
      Continuous.aestronglyMeasurable (by
        have heq_f : Q z = fun p ↦ (8000 / 3 : ℝ) *
            (p.1 + p.2 - (1 / 9 : ℝ) * ∑ k : Fin 9, z k) ^ 2 := funext fun p ↦ hQ_eq z p
        rw [heq_f]; fun_prop)
    refine MemLp.of_bound hmeas ((8000 / 3 : ℝ) * (9 + (1 / 9 : ℝ) * |∑ k : Fin 9, z k|) ^ 2) ?_
    filter_upwards [hp_box] with p hp
    rw [Real.norm_eq_abs, hQ_eq z p, abs_of_nonneg (by positivity)]
    have hlin : |p.1 + p.2 - (1 / 9 : ℝ) * ∑ k : Fin 9, z k| ≤
        9 + (1 / 9 : ℝ) * |∑ k : Fin 9, z k| := by
      have hp_abs : |p.1 + p.2| ≤ 9 := by
        rw [abs_of_nonneg (by linarith [hp.1.1, hp.2.1])]
        linarith [hp.1.2, hp.2.2]
      calc |p.1 + p.2 - (1 / 9 : ℝ) * ∑ k : Fin 9, z k|
          ≤ |p.1 + p.2| + |(1 / 9 : ℝ) * ∑ k : Fin 9, z k| := abs_sub _ _
        _ = |p.1 + p.2| + (1 / 9 : ℝ) * |∑ k : Fin 9, z k| := by
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 9)]
        _ ≤ 9 + (1 / 9 : ℝ) * |∑ k : Fin 9, z k| := by linarith
    have hsq : (p.1 + p.2 - (1 / 9 : ℝ) * ∑ k : Fin 9, z k) ^ 2 ≤
        (9 + (1 / 9 : ℝ) * |∑ k : Fin 9, z k|) ^ 2 := by
      rw [← sq_abs (p.1 + p.2 - (1 / 9 : ℝ) * ∑ k : Fin 9, z k)]
      exact pow_le_pow_left₀ (abs_nonneg _) hlin 2
    exact mul_le_mul_of_nonneg_left hsq (by positivity)
  have hQ_atom : ∀ z, IsAtomFreeRV P (Q z) := fun z ↦ by
    refine (isAtomFreeRV_iff_measure_eq_zero (hQ_mem z).aestronglyMeasurable.aemeasurable).mpr
      fun c ↦ ?_
    have hpre : {p : ℝ × ℝ | Q z p = c} =
        {p : ℝ × ℝ | (p.1 + p.2 - (1 / 9 : ℝ) * ∑ k : Fin 9, z k) ^ 2 = (3 / 8000 : ℝ) * c} := by
      ext p; simp only [Set.mem_ofPred_eq, hQ_eq z p]
      constructor <;> intro h <;> linarith
    rw [hpre]
    exact measure_productLaw_sq_add_eq_zero _ _
  have hQz_mem : ∀ z, MemLp (Qz z) 2 P := fun z ↦ by
    have heq_f : Qz z = fun p : ℝ × ℝ ↦ WithLp.toLp 2 fun _ : Fin 9 ↦
        -(16000 / 27 : ℝ) * (p.1 + p.2 - (1 / 9 : ℝ) * ∑ j : Fin 9, z j) := by
      ext p k; exact hQz_eq z p k
    have hmeas : AEStronglyMeasurable (Qz z) P := by
      rw [heq_f]
      refine ((EuclideanSpace.equiv (Fin 9) ℝ).symm.continuous.comp
        (continuous_pi fun _ ↦ by fun_prop)).aestronglyMeasurable
    refine MemLp.of_bound hmeas
        (3 * ((16000 / 27 : ℝ) * (9 + (1 / 9 : ℝ) * |∑ j : Fin 9, z j|))) ?_
    filter_upwards [hp_box] with p hp
    have hbd_k : ∀ k : Fin 9,
        ‖Qz z p k‖ ≤ (16000 / 27 : ℝ) * (9 + (1 / 9 : ℝ) * |∑ j : Fin 9, z j|) := fun k ↦ by
      rw [Real.norm_eq_abs, hQz_eq z p k, abs_mul, abs_neg,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 16000 / 27)]
      have hlin : |p.1 + p.2 - (1 / 9 : ℝ) * ∑ j : Fin 9, z j| ≤
          9 + (1 / 9 : ℝ) * |∑ j : Fin 9, z j| := by
        have hp_abs : |p.1 + p.2| ≤ 9 := by
          rw [abs_of_nonneg (by linarith [hp.1.1, hp.2.1])]
          linarith [hp.1.2, hp.2.2]
        calc |p.1 + p.2 - (1 / 9 : ℝ) * ∑ j : Fin 9, z j|
            ≤ |p.1 + p.2| + |(1 / 9 : ℝ) * ∑ j : Fin 9, z j| := abs_sub _ _
          _ = |p.1 + p.2| + (1 / 9 : ℝ) * |∑ j : Fin 9, z j| := by
              rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 9)]
          _ ≤ 9 + (1 / 9 : ℝ) * |∑ j : Fin 9, z j| := by linarith
      exact mul_le_mul_of_nonneg_left hlin (by positivity)
    rw [EuclideanSpace.norm_eq]
    calc Real.sqrt (∑ k : Fin 9, ‖Qz z p k‖ ^ 2)
        ≤ Real.sqrt (∑ _k : Fin 9,
            ((16000 / 27 : ℝ) * (9 + (1 / 9 : ℝ) * |∑ j : Fin 9, z j|)) ^ 2) := by
          refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ ↦ ?_)
          exact pow_le_pow_left₀ (norm_nonneg _) (hbd_k k) 2
      _ = 3 * ((16000 / 27 : ℝ) * (9 + (1 / 9 : ℝ) * |∑ j : Fin 9, z j|)) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
            Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 9),
            show Real.sqrt 9 = 3 from by rw [show (9 : ℝ) = 3 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)],
            Real.sqrt_sq (by positivity)]
  have hsum_le_3norm : ∀ v : Euc(9), |∑ k : Fin 9, v k| ≤ 3 * ‖v‖ := fun v ↦ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 9 ↦ (1 : ℝ)) (fun k ↦ |v k|)
    have h1 : (∑ k : Fin 9, |v k|) ^ 2 ≤ 9 * ‖v‖ ^ 2 := by
      have hn : ∑ k : Fin 9, (|v k|) ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        simp [Real.norm_eq_abs]
      have hsum_one : ∑ _i : Fin 9, (1 : ℝ) ^ 2 = 9 := by norm_num
      have hcs' : (∑ i : Fin 9, |v i|) ^ 2 ≤ 9 * ∑ i : Fin 9, |v i| ^ 2 := by
        simpa [hsum_one, one_mul] using hcs
      rwa [hn] at hcs'
    calc |∑ k : Fin 9, v k| ≤ ∑ k : Fin 9, |v k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ 3 * ‖v‖ := by
          have hsq : (∑ k : Fin 9, |v k|) ^ 2 ≤ (3 * ‖v‖) ^ 2 := by linarith
          have h3 : 0 ≤ 3 * ‖v‖ := mul_nonneg zero_le_three (norm_nonneg v)
          have := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _), Real.sqrt_sq h3] at this
  have hQ_lip : ∀ z, ∃ K : ℝ × ℝ → ℝ, (∀ p, 0 < K p) ∧ Integrable K P ∧
      ∃ r > 0, ∀ Δz : Euc(9), ‖Δz‖ < r → ∀ᵐ p ∂P, |Q (z + Δz) p - Q z p| ≤ K p * ‖Δz‖ := by
    intro z
    let C : ℝ := 2 * |∑ k : Fin 9, z k| + 1
    let B : ℝ := (16000 / 9 : ℝ) * (C + 2)
    refine ⟨fun p ↦ B * (|p.1 + p.2| + 1), fun p ↦ by positivity, ?_, 1, zero_lt_one,
        fun Δz hΔz ↦ ae_of_all _ fun p ↦ ?_⟩
    · have hcontK : Continuous (fun p : ℝ × ℝ ↦ B * (|p.1 + p.2| + 1)) := by fun_prop
      have h_int_a : Integrable (fun a : ℝ ↦ |a|) pollutantParamLawA := by
        rw [pollutantParamLawA_def]
        exact TauCeti.Probability.integrable_uniformMeasure
          (continuous_abs.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      have h_int_b : Integrable (fun b : ℝ ↦ |b|) pollutantParamLawB := by
        rw [pollutantParamLawB_def]
        exact TauCeti.Probability.integrable_uniformMeasure
          (continuous_abs.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      have hint_aP : Integrable (fun p : ℝ × ℝ ↦ |p.1|) P := by
        rw [show P = pollutantParamLawA.prod pollutantParamLawB from pollutantParamProductLaw_def]
        exact h_int_a.comp_fst (ν := pollutantParamLawB)
      have hint_bP : Integrable (fun p : ℝ × ℝ ↦ |p.2|) P := by
        rw [show P = pollutantParamLawA.prod pollutantParamLawB from pollutantParamProductLaw_def]
        exact h_int_b.comp_snd (μ := pollutantParamLawA)
      have hdom : Integrable (fun p : ℝ × ℝ ↦ B * (|p.1| + |p.2| + 1)) P :=
        ((hint_aP.add hint_bP).add (integrable_const 1)).const_mul B
      refine hdom.mono hcontK.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (by linarith [abs_add_le p.1 p.2]) (by positivity)
    · have hsum_Δ : |∑ k : Fin 9, Δz k| ≤ 3 * ‖Δz‖ := hsum_le_3norm Δz
      have hΔ_bd : |∑ k : Fin 9, Δz k| ≤ 3 := hsum_Δ.trans (by linarith)
      let S1 : ℝ := p.1 + p.2 - (1 / 9 : ℝ) * ∑ k : Fin 9, (z + Δz) k
      let S0 : ℝ := p.1 + p.2 - (1 / 9 : ℝ) * ∑ k : Fin 9, z k
      have hS_diff : S1 - S0 = -(1 / 9 : ℝ) * ∑ k : Fin 9, Δz k := by
        simp only [S1, S0, PiLp.add_apply, Finset.sum_add_distrib]; ring
      have hS_add : S1 + S0 = 2 * (p.1 + p.2) - (2 / 9 : ℝ) * ∑ k : Fin 9, z k -
          (1 / 9 : ℝ) * ∑ k : Fin 9, Δz k := by
        simp only [S1, S0, PiLp.add_apply, Finset.sum_add_distrib]; ring
      have hS_add_bd : |S1 + S0| ≤ (C + 2) * (|p.1 + p.2| + 1) := by
        have h1 : |S1 + S0| ≤ 2 * |p.1 + p.2| + (2 / 9 : ℝ) * |∑ k : Fin 9, z k| +
            (1 / 9 : ℝ) * |∑ k : Fin 9, Δz k| := by
          rw [hS_add]
          have ha1 := abs_sub (2 * (p.1 + p.2) - (2 / 9 : ℝ) * ∑ k : Fin 9, z k)
            ((1 / 9 : ℝ) * ∑ k : Fin 9, Δz k)
          have ha2 := abs_sub (2 * (p.1 + p.2)) ((2 / 9 : ℝ) * ∑ k : Fin 9, z k)
          have habs2 : |2 * (p.1 + p.2)| = 2 * |p.1 + p.2| := by
            rw [abs_mul, abs_of_nonneg (by positivity)]
          have habsz : |(2 / 9 : ℝ) * ∑ k : Fin 9, z k| = (2 / 9 : ℝ) * |∑ k : Fin 9, z k| := by
            rw [abs_mul, abs_of_nonneg (by positivity)]
          have habsd : |(1 / 9 : ℝ) * ∑ k : Fin 9, Δz k| = (1 / 9 : ℝ) * |∑ k : Fin 9, Δz k| := by
            rw [abs_mul, abs_of_nonneg (by positivity)]
          linarith
        have h2 : (2 / 9 : ℝ) * |∑ k : Fin 9, z k| + (1 / 9 : ℝ) * |∑ k : Fin 9, Δz k| ≤
            C + 2 := by
          dsimp only [C]; linarith [abs_nonneg (∑ k : Fin 9, z k)]
        have hC0 : 0 ≤ C := by dsimp only [C]; positivity
        have hp_nn : 0 ≤ |p.1 + p.2| := abs_nonneg _
        nlinarith
      have hdiff_eq : Q (z + Δz) p - Q z p = (8000 / 3 : ℝ) * ((S1 - S0) * (S1 + S0)) := by
        rw [hQ_eq (z + Δz) p, hQ_eq z p]
        change (8000 / 3 : ℝ) * S1 ^ 2 - (8000 / 3 : ℝ) * S0 ^ 2 = _
        ring
      rw [hdiff_eq, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 8000 / 3), abs_mul, hS_diff,
        abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 9)]
      calc (8000 / 3 : ℝ) * ((1 / 9 : ℝ) * |∑ k : Fin 9, Δz k| * |S1 + S0|)
          ≤ (8000 / 3 : ℝ) * ((1 / 9 : ℝ) * (3 * ‖Δz‖) * ((C + 2) * (|p.1 + p.2| + 1))) := by
              gcongr
        _ = ((8000 / 9 : ℝ) * (C + 2)) * (|p.1 + p.2| + 1) * ‖Δz‖ := by ring
        _ ≤ B * (|p.1 + p.2| + 1) * ‖Δz‖ := by
              dsimp only [B, C]
              have hn0 : 0 ≤ (|p.1 + p.2| + 1) * ‖Δz‖ :=
                mul_nonneg (by positivity) (norm_nonneg Δz)
              nlinarith [abs_nonneg (∑ k : Fin 9, z k)]
  have hQ_diff : ∀ᵐ p ∂P, ∀ z, HasFDerivAt (fun z' ↦ Q z' p) (innerSL ℝ (Qz z p)) z := by
    refine ae_of_all _ fun p z ↦ ?_
    have hm0 : MemLp (u0 p) 2 (volume.restrict pollutantDomain) := by
      have hfin_dom : IsFiniteMeasure (volume.restrict pollutantDomain) :=
        ⟨by rw [Measure.restrict_apply_univ, volume_pollutantDomain]; exact ENNReal.one_lt_top⟩
      obtain ⟨M, hM⟩ := isCompact_closure_pollutantDomain.exists_bound_of_continuousOn
        (contDiff_const.mul witnessProfile_contDiff : ContDiff ℝ 2 (u0 p)).continuous.continuousOn
      refine MemLp.of_bound
        (contDiff_const.mul witnessProfile_contDiff :
          ContDiff ℝ 2 (u0 p)).continuous.aestronglyMeasurable
        M ?_
      filter_upwards [ae_restrict_mem
        (by rw [← coe_pollutantOpens]; exact pollutantOpens.isOpen.measurableSet)] with x hx
      exact hM x (subset_closure hx)
    have hmψ : ∀ k : Fin 9, MemLp (ψ k p) 2 (volume.restrict pollutantDomain) := fun k ↦ by
      have hfin_dom : IsFiniteMeasure (volume.restrict pollutantDomain) :=
        ⟨by rw [Measure.restrict_apply_univ, volume_pollutantDomain]; exact ENNReal.one_lt_top⟩
      obtain ⟨M, hM⟩ := isCompact_closure_pollutantDomain.exists_bound_of_continuousOn
        (contDiff_const.mul witnessProfile_contDiff : ContDiff ℝ 2 (ψ k p)).continuous.continuousOn
      refine MemLp.of_bound
        (contDiff_const.mul witnessProfile_contDiff :
          ContDiff ℝ 2 (ψ k p)).continuous.aestronglyMeasurable
        M ?_
      filter_upwards [ae_restrict_mem
        (by rw [← coe_pollutantOpens]; exact pollutantOpens.isOpen.measurableSet)] with x hx
      exact hM x (subset_closure hx)
    exact hasFDerivAt_pollutantSuperpositionQoI pollutantKappaS hm0 hmψ z
  have hreg : IsRegularQoI P 2 Q Qz := by
    rw [isRegularQoI_iff]
    exact ⟨⟨by norm_num, ENNReal.ofNat_ne_top⟩, fun z ↦ ⟨hQ_mem z, hQ_atom z⟩, hQ_lip, hQ_diff,
      hQz_mem⟩
  have hsens_neg : ∀ᵐ p ∂P, ∀ k : Fin 9, Qz pollutantZ0 p k < 0 := by
    filter_upwards [hp_box] with p hp k
    rw [hQz_eq pollutantZ0 p k]
    have hsum_z0 : ∑ j : Fin 9, pollutantZ0 j = 0.9 := by
      simp_rw [pollutantZ0_apply]; norm_num
    rw [hsum_z0]
    have hpos : 0 < p.1 + p.2 - (1 / 9 : ℝ) * 0.9 := by linarith [hp.1.1, hp.2.1]
    nlinarith
  have hconv : ConvexOn ℝ Set.univ (ouuObjective P pollutantTau 1 0 Q) := by
    refine convexOn_ouuObjective_pollutant ?_ zero_le_one (by rw [pollutantKappaS_def]; norm_num)
      0 ?_ ?_ (fun z ↦ hreg.integrable z)
    · rw [pollutantTau_def]; norm_num
    · refine ae_of_all _ fun p ↦ ?_
      have hfin_dom : IsFiniteMeasure (volume.restrict pollutantDomain) :=
        ⟨by rw [Measure.restrict_apply_univ, volume_pollutantDomain]; exact ENNReal.one_lt_top⟩
      obtain ⟨M, hM⟩ := isCompact_closure_pollutantDomain.exists_bound_of_continuousOn
        (contDiff_const.mul witnessProfile_contDiff : ContDiff ℝ 2 (u0 p)).continuous.continuousOn
      refine MemLp.of_bound
        (contDiff_const.mul witnessProfile_contDiff :
          ContDiff ℝ 2 (u0 p)).continuous.aestronglyMeasurable
        M ?_
      filter_upwards [ae_restrict_mem
        (by rw [← coe_pollutantOpens]; exact pollutantOpens.isOpen.measurableSet)] with x hx
      exact hM x (subset_closure hx)
    · refine ae_of_all _ fun p k ↦ ?_
      have hfin_dom : IsFiniteMeasure (volume.restrict pollutantDomain) :=
        ⟨by rw [Measure.restrict_apply_univ, volume_pollutantDomain]; exact ENNReal.one_lt_top⟩
      obtain ⟨M, hM⟩ := isCompact_closure_pollutantDomain.exists_bound_of_continuousOn
        (contDiff_const.mul witnessProfile_contDiff : ContDiff ℝ 2 (ψ k p)).continuous.continuousOn
      refine MemLp.of_bound
        (contDiff_const.mul witnessProfile_contDiff :
          ContDiff ℝ 2 (ψ k p)).continuous.aestronglyMeasurable
        M ?_
      filter_upwards [ae_restrict_mem
        (by rw [← coe_pollutantOpens]; exact pollutantOpens.isOpen.measurableSet)] with x hx
      exact hM x (subset_closure hx)
  exact ⟨ae_of_all _ hclass0, ae_of_all _ hclassk, ae_of_all _ hweak_tot, hreg, hsens_neg, hconv⟩

end Witness

end Papers.arxiv_2210_03485

end
