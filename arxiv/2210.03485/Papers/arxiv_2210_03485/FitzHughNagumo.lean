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

public import Papers.arxiv_2210_03485.EulerMaruyamaAdjoint
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Topology.Order.IntermediateValue

/-!
# FitzHugh–Nagumo Oscillator, Nullcline Stability, and Adjoint Sensitivities (`arXiv:2210.03485`)

Formalizes Section 5.1 (`sections/numerical_results.tex`, `\label{sec:fhn}`, lines 1–160 & Fig. 1)
and the source-clarification counterexamples for Section 5.1 line 53 and Appendix B line 162 of
Sundar Ganesh and Fabio Nobile (`arXiv:2210.03485`).

* **Model & parameters**: `fhnDrift`, `differentiable_fhnDrift`, `fhnObs`, `differentiable_fhnObs`,
  `fhnTimeSteps`, `fhnHorizon`, `fhnNoiseSigma`, `fhnTau`, `fhnZRef`, `fhnZ0`.
* **Nullclines & stability**: `IsFhnEquilibrium`, `isFhnEquilibrium_iff`,
  `isFhnEquilibrium_iff_nullclines`, `existsUnique_fhnEquilibrium`, `fhnStateJacobian`,
  `toMatrix_fderiv_fhnDrift_u`, `fhnStateJacobian_hurwitz_of_one_lt_abs`,
  `fhnStateJacobian_unstable_of_sq_lt`.
* **Discrete adjoints & counterexamples**: `fhnTrapQoI`, `fhnAdjointPair`, `fhnAdjointLambda`,
  `fhnAdjointNu`, `fhnSensA`, `fhnSensB`, `fhnSensZeta`, `fhnSensI`, `fhnAdjoint_eq_general`,
  `hasGradientAt_fhnTrapQoI_eq_sens`, `hasFDerivAt_fhnTrapQoI_eq_sens`,
  `not_fhnAdjoint_terminal_arbitrary_step`, `not_appendixB_eq162_factor_outside_expectation`.
-/

public section
noncomputable section

namespace Papers.arxiv_2210_03485

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Gradient InnerProduct InnerProductSpace

section ModelParameters
local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-- FitzHugh–Nagumo drift `g(u, z) = (v - v^3 / 3 - w + I, ζ * (v + a - b * w))`. -/
def fhnDrift (u : Euc(2)) (z : Euc(4)) : Euc(2) :=
  WithLp.toLp 2 ![u 0 - (u 0) ^ 3 / 3 - u 1 + z 3, z 2 * (u 0 + z 0 - z 1 * u 1)]
lemma fhnDrift_def (u : Euc(2)) (z : Euc(4)) : fhnDrift u z =
    WithLp.toLp 2 ![u 0 - (u 0) ^ 3 / 3 - u 1 + z 3, z 2 * (u 0 + z 0 - z 1 * u 1)] := by rfl
@[simp, grind =] lemma fhnDrift_apply_zero (u : Euc(2)) (z : Euc(4)) :
    fhnDrift u z 0 = u 0 - (u 0) ^ 3 / 3 - u 1 + z 3 := by rfl
@[simp, grind =] lemma fhnDrift_apply_one (u : Euc(2)) (z : Euc(4)) :
    fhnDrift u z 1 = z 2 * (u 0 + z 0 - z 1 * u 1) := by rfl

/-- FitzHugh–Nagumo observable `f(v, w) = v^2`. -/
def fhnObs (u : Euc(2)) : ℝ := (u 0) ^ 2
lemma fhnObs_def : fhnObs = fun u : Euc(2) ↦ (u 0) ^ 2 := by rfl
@[simp, grind =] lemma fhnObs_apply (u : Euc(2)) : fhnObs u = (u 0) ^ 2 := by rfl

/-- Multilevel temporal step count `N_{T, l} = 20 * 2^l` at level `l`. -/
def fhnTimeSteps (l : ℕ) : ℕ := 20 * 2 ^ l
lemma fhnTimeSteps_def : fhnTimeSteps = fun l : ℕ ↦ 20 * 2 ^ l := by rfl
@[simp, grind =] lemma fhnTimeSteps_apply (l : ℕ) : fhnTimeSteps l = 20 * 2 ^ l := by rfl

/-- FitzHugh–Nagumo time horizon `T = 10`. -/
def fhnHorizon : ℝ := 10
lemma fhnHorizon_def : fhnHorizon = 10 := by rfl

/-- FitzHugh–Nagumo additive noise intensity `σ = 0.01`. -/
def fhnNoiseSigma : ℝ := 0.01
lemma fhnNoiseSigma_def : fhnNoiseSigma = 0.01 := by rfl

/-- FitzHugh–Nagumo CVaR confidence parameter `τ = 0.7`. -/
def fhnTau : ℝ := 0.7
lemma fhnTau_def : fhnTau = 0.7 := by rfl

/-- Nominal reference parameter vector `z_{ref} = (0.8, 0.7, 0.08, 1.0)` (line 34). -/
def fhnZRef : Euc(4) := WithLp.toLp 2 ![0.8, 0.7, 0.08, 1.0]
lemma fhnZRef_def : fhnZRef = WithLp.toLp 2 ![0.8, 0.7, 0.08, 1.0] := by rfl
@[simp, grind =] lemma fhnZRef_zero : fhnZRef 0 = 0.8 := by rfl
@[simp, grind =] lemma fhnZRef_one : fhnZRef 1 = 0.7 := by rfl
@[simp, grind =] lemma fhnZRef_two : fhnZRef 2 = 0.08 := by rfl
@[simp, grind =] lemma fhnZRef_three : fhnZRef 3 = 1.0 := by rfl

/-- Initial optimization design vector `z_0 = (0.7, 0.8, 0.08, 1.0)` (lines 69 and 111–112). -/
def fhnZ0 : Euc(4) := WithLp.toLp 2 ![0.7, 0.8, 0.08, 1.0]
lemma fhnZ0_def : fhnZ0 = WithLp.toLp 2 ![0.7, 0.8, 0.08, 1.0] := by rfl
@[simp, grind =] lemma fhnZ0_zero : fhnZ0 0 = 0.7 := by rfl
@[simp, grind =] lemma fhnZ0_one : fhnZ0 1 = 0.8 := by rfl
@[simp, grind =] lemma fhnZ0_two : fhnZ0 2 = 0.08 := by rfl
@[simp, grind =] lemma fhnZ0_three : fhnZ0 3 = 1.0 := by rfl

private lemma inner_fin2 (x y : Euc(2)) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
private lemma inner_fin4 (x y : Euc(4)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]; simp [mul_comm, add_assoc]
private lemma hasFDerivAt_fhnObs (u : Euc(2)) :
    HasFDerivAt fhnObs (InnerProductSpace.toDual ℝ Euc(2) (WithLp.toLp 2 ![2 * u 0, 0])) u := by
  have h0 : HasFDerivAt (fun x : Euc(2) ↦ x 0) (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) u :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt
  rw [show fhnObs = fun x : Euc(2) ↦ x 0 * x 0 from funext fun x ↦ by simp [fhnObs, sq]]
  convert h0.mul h0 using 1; ext δu; rw [InnerProductSpace.toDual_apply_apply, inner_fin2]
  simp; ring

/-- Global Fréchet differentiability of `fhnObs`. -/
theorem differentiable_fhnObs : Differentiable ℝ fhnObs :=
  fun u ↦ (hasFDerivAt_fhnObs u).differentiableAt

private lemma gradient_fhnObs (u : Euc(2)) : ∇ fhnObs u = WithLp.toLp 2 ![2 * u 0, 0] := by
  rw [← (InnerProductSpace.toDual ℝ Euc(2)).symm_apply_apply (WithLp.toLp 2 ![2 * u 0, 0])]
  exact (hasFDerivAt_fhnObs u).hasGradientAt.gradient
private def fhnDriftPairDeriv (u : Euc(2)) (z : Euc(4)) : (Euc(2) × Euc(4)) →L[ℝ] Euc(2) :=
  let p := fun j : Fin 2 ↦ EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j
  let q := fun j : Fin 4 ↦ EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) j
  let fstL := ContinuousLinearMap.fst ℝ Euc(2) Euc(4)
  let sndL := ContinuousLinearMap.snd ℝ Euc(2) Euc(4)
  ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi fun i : Fin 2 ↦ match i with
      | 0 => ((1 - (u 0) ^ 2) • p 0 - p 1).comp fstL + (q 3).comp sndL
      | 1 => (z 2 • (p 0 - z 1 • p 1)).comp fstL +
          (z 2 • q 0 - (z 2 * u 1) • q 1 + (u 0 + z 0 - z 1 * u 1) • q 2).comp sndL)
private lemma hasFDerivAt_fhnDrift_uncurry (u : Euc(2)) (z : Euc(4)) :
    HasFDerivAt (Function.uncurry fhnDrift) (fhnDriftPairDeriv u z) (u, z) := by
  let p := fun j : Fin 2 ↦ EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j
  let q := fun j : Fin 4 ↦ EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) j
  let fstL := ContinuousLinearMap.fst ℝ Euc(2) Euc(4)
  let sndL := ContinuousLinearMap.snd ℝ Euc(2) Euc(4)
  have hu := fun i ↦ (p i).hasFDerivAt.comp (u, z) fstL.hasFDerivAt
  have hz := fun i ↦ (q i).hasFDerivAt.comp (u, z) sndL.hasFDerivAt
  have hc0 : HasFDerivAt (fun x : Euc(2) × Euc(4) ↦ x.1 0 - (x.1 0) ^ 3 / 3 - x.1 1 + x.2 3)
      (((1 - (u 0) ^ 2) • p 0 - p 1).comp fstL + (q 3).comp sndL) (u, z) := by
    have hcomb := (((hu 0).sub (((hu 0).mul ((hu 0).mul (hu 0))).const_smul (1 / 3 : ℝ))).sub
      (hu 1)).add (hz 3)
    rw [show (((⇑(p 0) ∘ ⇑fstL) - (1 / 3 : ℝ) • ((⇑(p 0) ∘ ⇑fstL) * ((⇑(p 0) ∘ ⇑fstL) *
        (⇑(p 0) ∘ ⇑fstL)))) - (⇑(p 1) ∘ ⇑fstL) + (⇑(q 3) ∘ ⇑sndL)) =
        fun x : Euc(2) × Euc(4) ↦ x.1 0 - (x.1 0) ^ 3 / 3 - x.1 1 + x.2 3 from
      funext fun x ↦ by simp [p, q, fstL, sndL, pow_three, smul_eq_mul]; ring] at hcomb
    exact hcomb.congr_fderiv (ContinuousLinearMap.ext fun x ↦ by
      simp [p, q, fstL, sndL, smul_eq_mul]; ring)
  have hc1 : HasFDerivAt (fun x : Euc(2) × Euc(4) ↦ x.2 2 * (x.1 0 + x.2 0 - x.2 1 * x.1 1))
      ((z 2 • (p 0 - z 1 • p 1)).comp fstL +
        (z 2 • q 0 - (z 2 * u 1) • q 1 + (u 0 + z 0 - z 1 * u 1) • q 2).comp sndL) (u, z) :=
    ((hz 2).mul (((hu 0).add (hz 0)).sub ((hz 1).mul (hu 1)))).congr_fderiv
      (ContinuousLinearMap.ext fun x ↦ by simp [p, q, fstL, sndL, smul_eq_mul]; ring)
  exact ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt).comp (u, z)
    (hasFDerivAt_pi.mpr fun i ↦ by fin_cases i <;> [exact hc0; exact hc1])

/-- Global Fréchet differentiability of `Function.uncurry fhnDrift`. -/
theorem differentiable_fhnDrift : Differentiable ℝ (Function.uncurry fhnDrift) :=
  fun p ↦ (hasFDerivAt_fhnDrift_uncurry p.1 p.2).differentiableAt

private lemma fderiv_fhnDrift_u_apply (u δu : Euc(2)) (z : Euc(4)) : fderiv ℝ (fhnDrift · z) u δu =
    WithLp.toLp 2 ![(1 - (u 0) ^ 2) * δu 0 - δu 1, z 2 * (δu 0 - z 1 * δu 1)] := by
  have hc := HasFDerivAt.comp (f := (·, z)) u (hasFDerivAt_fhnDrift_uncurry u z)
    ((hasFDerivAt_id u).prodMk (hasFDerivAt_const z u))
  change HasFDerivAt (fhnDrift · z) _ u at hc; rw [hc.fderiv]; ext i
  fin_cases i <;> simp [fhnDriftPairDeriv]
private lemma fderiv_fhnDrift_z_apply (u : Euc(2)) (z δz : Euc(4)) : fderiv ℝ (fhnDrift u) z δz =
    WithLp.toLp 2 ![δz 3, z 2 * δz 0 - z 2 * u 1 * δz 1 + (u 0 + z 0 - z 1 * u 1) * δz 2] := by
  have hc := HasFDerivAt.comp (f := (u, ·)) z (hasFDerivAt_fhnDrift_uncurry u z)
    ((hasFDerivAt_const u z).prodMk (hasFDerivAt_id z))
  change HasFDerivAt (fhnDrift u) _ z at hc; rw [hc.fderiv]; ext i
  fin_cases i <;> simp [fhnDriftPairDeriv]
private lemma adjoint_fderiv_fhnDrift_u_apply (u p : Euc(2)) (z : Euc(4)) :
    ((fderiv ℝ (fhnDrift · z) u)†) p =
      WithLp.toLp 2 ![(1 - (u 0) ^ 2) * p 0 + z 2 * p 1, -p 0 - z 2 * z 1 * p 1] := by
  refine ext_inner_right ℝ fun δu ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_fin2, inner_fin2, fderiv_fhnDrift_u_apply]
  simp; ring
private lemma adjoint_fderiv_fhnDrift_z_apply (u p : Euc(2)) (z : Euc(4)) :
    ((fderiv ℝ (fun z' ↦ fhnDrift u z') z)†) p =
      WithLp.toLp 2 ![z 2 * p 1, -(z 2 * u 1 * p 1), (u 0 + z 0 - z 1 * u 1) * p 1, p 0] := by
  refine ext_inner_right ℝ fun δz ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_fin4, inner_fin2, fderiv_fhnDrift_z_apply]
  simp; ring
end ModelParameters

section NullclinesAndStability
local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-- Equilibrium predicate `fhnDrift u z = 0` for the autonomous FitzHugh–Nagumo system. -/
def IsFhnEquilibrium (z : Euc(4)) (u : Euc(2)) : Prop := fhnDrift u z = 0
lemma isFhnEquilibrium_def (z : Euc(4)) (u : Euc(2)) :
    IsFhnEquilibrium z u = (fhnDrift u z = 0) := by rfl

/-- Coordinate characterization of autonomous FitzHugh–Nagumo equilibria. -/
@[simp, grind =] theorem isFhnEquilibrium_iff {z : Euc(4)} {u : Euc(2)} :
    IsFhnEquilibrium z u ↔
      u 1 = u 0 - (u 0) ^ 3 / 3 + z 3 ∧ z 2 * (u 0 + z 0 - z 1 * u 1) = 0 := by
  rw [isFhnEquilibrium_def]; refine ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ ↦ ?_⟩
  · have h0 := congrArg (· 0) h; have h1 := congrArg (· 1) h
    simp only [fhnDrift_apply_zero, fhnDrift_apply_one, PiLp.zero_apply] at h0 h1
    exact ⟨by linarith, h1⟩
  · ext i; fin_cases i <;> [ (simp [PiLp.zero_apply]; linarith); simpa [PiLp.zero_apply] using h1 ]

/-- Equivalence of `IsFhnEquilibrium z u` with the cubic/linear nullcline intersection when
`z 2 ≠ 0` and `z 1 ≠ 0`. -/
theorem isFhnEquilibrium_iff_nullclines {z : Euc(4)} {u : Euc(2)} (hz2 : z 2 ≠ 0) (hz1 : z 1 ≠ 0) :
    IsFhnEquilibrium z u ↔ u 1 = u 0 - (u 0) ^ 3 / 3 + z 3 ∧ u 1 = (u 0 + z 0) / z 1 := by
  rw [isFhnEquilibrium_iff, mul_eq_zero]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ Or.inr ?_⟩
  · have hlin := h.resolve_left hz2; rw [eq_div_iff hz1]; linarith
  · rw [h, mul_div_cancel₀ _ hz1]; ring

/-- Existence and uniqueness of the autonomous FitzHugh–Nagumo equilibrium whenever `0 < z 2` and
`0 < z 1 ∧ z 1 ≤ 1`. -/
theorem existsUnique_fhnEquilibrium {z : Euc(4)} (hz2 : 0 < z 2) (hz1 : 0 < z 1 ∧ z 1 ≤ 1) :
    ∃! u : Euc(2), IsFhnEquilibrium z u := by
  rcases hz1 with ⟨hz1_pos, hz1_le⟩
  have hinv : 0 ≤ (z 1)⁻¹ - 1 := by
    by_contra hlt; have hmul := mul_neg_of_pos_of_neg hz1_pos (lt_of_not_ge hlt)
    rw [mul_sub, mul_inv_cancel₀ hz1_pos.ne', mul_one] at hmul; linarith
  let c : ℝ := z 0 / z 1 - z 3; let p : ℝ → ℝ := fun v ↦ v ^ 3 / 3 + ((z 1)⁻¹ - 1) * v + c
  have hp_mono : StrictMono p := fun v₁ v₂ hlt ↦ by
    have hpos : 0 < (v₁ + v₂ / 2) ^ 2 + 3 * v₂ ^ 2 / 4 := by
      by_cases hv2 : v₂ = 0 <;> [(subst hv2; nlinarith [sq_nonneg v₁]);
        nlinarith [sq_pos_of_ne_zero hv2, sq_nonneg (v₁ + v₂ / 2)]]
    have hcube : v₁ ^ 3 < v₂ ^ 3 := by nlinarith [mul_pos (sub_pos.mpr hlt) hpos,
      show v₂ ^ 3 - v₁ ^ 3 = (v₂ - v₁) * ((v₁ + v₂ / 2) ^ 2 + 3 * v₂ ^ 2 / 4) by ring]
    dsimp only [p]; linarith [mul_le_mul_of_nonneg_left hlt.le hinv]
  have hp_cont : Continuous p := by dsimp only [p]; fun_prop
  let R : ℝ := |c| + 3
  have hR : R ^ 3 / 3 = |c| ^ 3 / 3 + 3 * |c| ^ 2 + 9 * |c| + 9 := by dsimp [R]; ring
  have hc3 : 0 ≤ |c| ^ 3 := pow_nonneg (abs_nonneg c) 3
  have hinvR : 0 ≤ ((z 1)⁻¹ - 1) * R := mul_nonneg hinv (by positivity)
  have hp_neg : p (-R) ≤ 0 := by
    dsimp only [p]; rw [Odd.neg_pow (by decide : Odd 3), neg_div, mul_neg, hR]
    linarith [le_abs_self c, abs_nonneg c, sq_nonneg |c|]
  have hp_pos : 0 ≤ p R := by
    dsimp only [p]; rw [hR]; linarith [neg_abs_le c, abs_nonneg c, sq_nonneg |c|]
  obtain ⟨v₀, _, hv₀⟩ := intermediate_value_Icc (by dsimp [R]; linarith [abs_nonneg c] : -R ≤ R)
    hp_cont.continuousOn ⟨hp_neg, hp_pos⟩
  have hp_iff : ∀ v : ℝ, p v = 0 ↔ (v + z 0) / z 1 = v - v ^ 3 / 3 + z 3 := fun v ↦ by
    dsimp only [p, c]; rw [div_eq_mul_inv (v + z 0), div_eq_mul_inv (z 0)]
    constructor <;> intro h <;> linarith [show (v + z 0) * (z 1)⁻¹ - (v - v ^ 3 / 3 + z 3) =
      v ^ 3 / 3 + ((z 1)⁻¹ - 1) * v + (z 0 * (z 1)⁻¹ - z 3) by ring]
  refine ⟨WithLp.toLp 2 ![v₀, (v₀ + z 0) / z 1], ?_, fun u hu ↦ ?_⟩
  · dsimp only; rw [isFhnEquilibrium_iff_nullclines hz2.ne' hz1_pos.ne']
    exact ⟨by simpa using (hp_iff v₀).mp hv₀, rfl⟩
  · dsimp only at hu; rw [isFhnEquilibrium_iff_nullclines hz2.ne' hz1_pos.ne'] at hu
    have hu0 : u 0 = v₀ := hp_mono.injective ((hp_iff (u 0)).mpr (hu.2.symm.trans hu.1) |>.trans
      hv₀.symm)
    ext i; fin_cases i <;> [exact hu0; simpa [hu0] using hu.2]

/-- Autonomous state Jacobian matrix `[[1 - v^2, -1], [ζ, -ζ * b]]` at `v = u 0`. -/
def fhnStateJacobian (z : Euc(4)) (v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 - v ^ 2, -1], ![z 2, -z 2 * z 1]]
lemma fhnStateJacobian_def (z : Euc(4)) (v : ℝ) :
    fhnStateJacobian z v = Matrix.of ![![1 - v ^ 2, -1], ![z 2, -z 2 * z 1]] := by rfl
@[simp, grind =] lemma fhnStateJacobian_zero_zero (z : Euc(4)) (v : ℝ) :
    fhnStateJacobian z v 0 0 = 1 - v ^ 2 := by rfl
@[simp, grind =] lemma fhnStateJacobian_zero_one (z : Euc(4)) (v : ℝ) :
    fhnStateJacobian z v 0 1 = -1 := by rfl
@[simp, grind =] lemma fhnStateJacobian_one_zero (z : Euc(4)) (v : ℝ) :
    fhnStateJacobian z v 1 0 = z 2 := by rfl
@[simp, grind =] lemma fhnStateJacobian_one_one (z : Euc(4)) (v : ℝ) :
    fhnStateJacobian z v 1 1 = -z 2 * z 1 := by rfl

/-- In the standard basis of `EuclideanSpace ℝ (Fin 2)`, `fderiv ℝ (fun u' ↦ fhnDrift u' z) u` has
matrix `fhnStateJacobian z (u 0)`. -/
theorem toMatrix_fderiv_fhnDrift_u (u : Euc(2)) (z : Euc(4)) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (fderiv ℝ (fun u' ↦ fhnDrift u' z) u).toLinearMap = fhnStateJacobian z (u 0) := by
  ext i j; rw [LinearMap.toMatrix_apply]; fin_cases i <;> fin_cases j <;>
    simp [fderiv_fhnDrift_u_apply, fhnStateJacobian, EuclideanSpace.basisFun_apply,
      EuclideanSpace.basisFun_repr]

/-- Hurwitz stability exterior to `[-1, 1]` (`1 < |v|`, `0 < z 2`, `0 < z 1`). -/
theorem fhnStateJacobian_hurwitz_of_one_lt_abs {z : Euc(4)} {v : ℝ}
    (hz2 : 0 < z 2) (hz1 : 0 < z 1) (hv : 1 < |v|) :
    (fhnStateJacobian z v).trace < 0 ∧ 0 < (fhnStateJacobian z v).det := by
  have hv_sq : 1 < v ^ 2 := by simpa using sq_lt_sq.mpr (by simpa using hv : |(1 : ℝ)| < |v|)
  rw [Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [fhnStateJacobian_zero_zero, fhnStateJacobian_zero_one, fhnStateJacobian_one_zero,
    fhnStateJacobian_one_one]
  refine ⟨by nlinarith [mul_pos hz2 hz1], ?_⟩
  rw [show (1 - v ^ 2) * (-z 2 * z 1) - -1 * z 2 = z 2 * (1 + z 1 * (v ^ 2 - 1)) by ring]
  exact mul_pos hz2 (by nlinarith [mul_pos hz1 (sub_pos.mpr hv_sq)])

/-- Strict linear instability inside `(-1, 1)` when `0 < z 2`, `0 < z 1`, `z 1 < 1` (the standard
FitzHugh–Nagumo regime $0 < b < 1$, satisfied by `fhnZRef` and `fhnZ0`), and
`v ^ 2 < 1 - z 2 * z 1`. -/
theorem fhnStateJacobian_unstable_of_sq_lt {z : Euc(4)} {v : ℝ}
    (hz2 : 0 < z 2) (hz1 : 0 < z 1) (hz1_lt : z 1 < 1) (hv : v ^ 2 < 1 - z 2 * z 1) :
    0 < (fhnStateJacobian z v).trace ∧ 0 < (fhnStateJacobian z v).det := by
  rw [Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [fhnStateJacobian_zero_zero, fhnStateJacobian_zero_one, fhnStateJacobian_one_zero,
    fhnStateJacobian_one_one]
  refine ⟨by linarith, ?_⟩
  rw [show (1 - v ^ 2) * (-z 2 * z 1) - -1 * z 2 = z 2 * ((1 - z 1) + z 1 * v ^ 2) by ring]
  exact mul_pos hz2 (by nlinarith [sq_nonneg v])

end NullclinesAndStability

section DiscreteAdjointSensitivities
local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-- Trapezoidal QoI for the Euler–Maruyama discretization of the FitzHugh–Nagumo system. -/
def fhnTrapQoI (T : ℝ) (N : ℕ) (σ : ℝ) (u0 : Euc(2)) (ξ : Fin N → Euc(2)) (z : Euc(4)) : ℝ :=
  eulerMaruyamaTrapQoI fhnDrift fhnObs T N σ u0 ξ z
lemma fhnTrapQoI_def (T : ℝ) (N : ℕ) (σ : ℝ) (u0 : Euc(2)) (ξ : Fin N → Euc(2)) :
    fhnTrapQoI T N σ u0 ξ = eulerMaruyamaTrapQoI fhnDrift fhnObs T N σ u0 ξ := by rfl
@[simp, grind =] lemma fhnTrapQoI_apply (T : ℝ) (N : ℕ) (σ : ℝ) (u0 : Euc(2)) (ξ : Fin N → Euc(2))
    (z : Euc(4)) : fhnTrapQoI T N σ u0 ξ z = eulerMaruyamaTrapQoI fhnDrift fhnObs T N σ u0 ξ z :=
  by rfl

/-- Coupled scalar FitzHugh–Nagumo backward adjoint pair `(λ_n, ν_n)` for `n : Fin (N + 1)`
(repairing the terminal subscript typo `v_n^l → v_{N_{T,l}}^l` in Section 5.1 line 53). -/
def fhnAdjointPair (T : ℝ) (N : ℕ) (u : Fin (N + 1) → Euc(2)) (z : Euc(4)) : Fin (N + 1) → ℝ × ℝ :=
  let dt := T / (N : ℝ)
  Fin.reverseInduction (dt * (u (Fin.last N) 0 / T), (0 : ℝ)) fun n prev ↦
    let v := u n.castSucc 0
    (prev.1 + dt * ((1 - v ^ 2) * prev.1 + z 2 * prev.2 + if n.1 = 0 then 0 else 2 * v / T),
     prev.2 + dt * (-prev.1 - z 2 * z 1 * prev.2))
lemma fhnAdjointPair_def (T : ℝ) (N : ℕ) (u : Fin (N + 1) → Euc(2)) (z : Euc(4)) :
    fhnAdjointPair T N u z =
      let dt := T / (N : ℝ)
      Fin.reverseInduction (dt * (u (Fin.last N) 0 / T), (0 : ℝ)) fun n prev ↦
        let v := u n.castSucc 0
        (prev.1 + dt * ((1 - v ^ 2) * prev.1 + z 2 * prev.2 + if n.1 = 0 then 0 else 2 * v / T),
         prev.2 + dt * (-prev.1 - z 2 * z 1 * prev.2)) := by rfl

/-- First FitzHugh–Nagumo backward adjoint component `λ_n`. -/
def fhnAdjointLambda (T : ℝ) (N : ℕ) (u : Fin (N + 1) → Euc(2)) (z : Euc(4)) (n : Fin (N + 1)) :
    ℝ := (fhnAdjointPair T N u z n).1
lemma fhnAdjointLambda_def (T : ℝ) (N : ℕ) (u : Fin (N + 1) → Euc(2)) (z : Euc(4))
    (n : Fin (N + 1)) : fhnAdjointLambda T N u z n = (fhnAdjointPair T N u z n).1 := by rfl

/-- Second FitzHugh–Nagumo backward adjoint component `ν_n`. -/
def fhnAdjointNu (T : ℝ) (N : ℕ) (u : Fin (N + 1) → Euc(2)) (z : Euc(4)) (n : Fin (N + 1)) : ℝ :=
  (fhnAdjointPair T N u z n).2
lemma fhnAdjointNu_def (T : ℝ) (N : ℕ) (u : Fin (N + 1) → Euc(2)) (z : Euc(4)) (n : Fin (N + 1)) :
    fhnAdjointNu T N u z n = (fhnAdjointPair T N u z n).2 := by rfl

@[simp, grind =] lemma fhnAdjointLambda_last (T : ℝ) (N : ℕ) (u : Fin (N + 1) → Euc(2))
    (z : Euc(4)) : fhnAdjointLambda T N u z (Fin.last N) = (T / (N : ℝ)) * (u (Fin.last N) 0 / T) :=
  by simp [fhnAdjointLambda, fhnAdjointPair]
@[simp, grind =] lemma fhnAdjointNu_last (T : ℝ) (N : ℕ) (u : Fin (N + 1) → Euc(2)) (z : Euc(4)) :
    fhnAdjointNu T N u z (Fin.last N) = 0 := by simp [fhnAdjointNu, fhnAdjointPair]
@[simp, grind =] lemma fhnAdjointLambda_castSucc (T : ℝ) (N : ℕ) (u : Fin (N + 1) → Euc(2))
    (z : Euc(4)) (n : Fin N) :
    fhnAdjointLambda T N u z n.castSucc = fhnAdjointLambda T N u z n.succ +
      (T / (N : ℝ)) * ((1 - (u n.castSucc 0) ^ 2) * fhnAdjointLambda T N u z n.succ +
        z 2 * fhnAdjointNu T N u z n.succ + if n.1 = 0 then 0 else 2 * (u n.castSucc 0) / T) := by
  simp [fhnAdjointLambda, fhnAdjointNu, fhnAdjointPair]
@[simp, grind =] lemma fhnAdjointNu_castSucc (T : ℝ) (N : ℕ) (u : Fin (N + 1) → Euc(2))
    (z : Euc(4)) (n : Fin N) : fhnAdjointNu T N u z n.castSucc = fhnAdjointNu T N u z n.succ +
      (T / (N : ℝ)) * (-fhnAdjointLambda T N u z n.succ -
        z 2 * z 1 * fhnAdjointNu T N u z n.succ) := by
  simp [fhnAdjointLambda, fhnAdjointNu, fhnAdjointPair]

/-- Interior step of `fhnAdjointLambda` for `1 ≤ n ≤ N - 1`. -/
theorem fhnAdjointLambda_castSucc_of_ne_zero (T : ℝ) (N : ℕ) (u : Fin (N + 1) → Euc(2))
    (z : Euc(4)) {n : Fin N} (hn : n.1 ≠ 0) :
    fhnAdjointLambda T N u z n.castSucc = fhnAdjointLambda T N u z n.succ +
      (T / (N : ℝ)) * ((1 - (u n.castSucc 0) ^ 2) * fhnAdjointLambda T N u z n.succ +
        z 2 * fhnAdjointNu T N u z n.succ + 2 * (u n.castSucc 0) / T) := by simp [hn]

/-- FitzHugh–Nagumo adjoint sensitivity `Q_{a, l}` with respect to `a = z 0`. -/
def fhnSensA (T : ℝ) (N : ℕ) (σ : ℝ) (u0 : Euc(2)) (ξ : Fin N → Euc(2)) (z : Euc(4)) : ℝ :=
  let dt := T / (N : ℝ); let u := eulerMaruyamaState fhnDrift σ dt u0 ξ z;
  ∑ n : Fin N, dt * z 2 * fhnAdjointNu T N u z n.succ
@[simp, grind =] lemma fhnSensA_apply (T : ℝ) (N : ℕ) (σ : ℝ) (u0 : Euc(2)) (ξ : Fin N → Euc(2))
    (z : Euc(4)) : fhnSensA T N σ u0 ξ z = ∑ n : Fin N, (T / (N : ℝ)) * z 2 *
      fhnAdjointNu T N (eulerMaruyamaState fhnDrift σ (T / (N : ℝ)) u0 ξ z) z n.succ := by rfl
lemma fhnSensA_def (T : ℝ) (N : ℕ) (σ : ℝ) (u0 : Euc(2)) (ξ : Fin N → Euc(2)) :
    fhnSensA T N σ u0 ξ = fun z ↦ ∑ n : Fin N, (T / (N : ℝ)) * z 2 *
      fhnAdjointNu T N (eulerMaruyamaState fhnDrift σ (T / (N : ℝ)) u0 ξ z) z n.succ := by rfl

/-- FitzHugh–Nagumo adjoint sensitivity `Q_{b, l}` with respect to `b = z 1`. -/
def fhnSensB (T : ℝ) (N : ℕ) (σ : ℝ) (u0 : Euc(2)) (ξ : Fin N → Euc(2)) (z : Euc(4)) : ℝ :=
  let dt := T / (N : ℝ); let u := eulerMaruyamaState fhnDrift σ dt u0 ξ z;
  -(∑ n : Fin N, dt * z 2 * u n.castSucc 1 * fhnAdjointNu T N u z n.succ)
@[simp, grind =] lemma fhnSensB_apply (T : ℝ) (N : ℕ) (σ : ℝ) (u0 : Euc(2)) (ξ : Fin N → Euc(2))
    (z : Euc(4)) : fhnSensB T N σ u0 ξ z = -(∑ n : Fin N, (T / (N : ℝ)) * z 2 *
      eulerMaruyamaState fhnDrift σ (T / (N : ℝ)) u0 ξ z n.castSucc 1 *
      fhnAdjointNu T N (eulerMaruyamaState fhnDrift σ (T / (N : ℝ)) u0 ξ z) z n.succ) := by rfl
lemma fhnSensB_def (T : ℝ) (N : ℕ) (σ : ℝ) (u0 : Euc(2)) (ξ : Fin N → Euc(2)) :
    fhnSensB T N σ u0 ξ = fun z ↦ -(∑ n : Fin N, (T / (N : ℝ)) * z 2 *
      eulerMaruyamaState fhnDrift σ (T / (N : ℝ)) u0 ξ z n.castSucc 1 *
      fhnAdjointNu T N (eulerMaruyamaState fhnDrift σ (T / (N : ℝ)) u0 ξ z) z n.succ) := by rfl

/-- FitzHugh–Nagumo adjoint sensitivity `Q_{ζ, l}` with respect to `ζ = z 2`. -/
def fhnSensZeta (T : ℝ) (N : ℕ) (σ : ℝ) (u0 : Euc(2)) (ξ : Fin N → Euc(2)) (z : Euc(4)) : ℝ :=
  let dt := T / (N : ℝ); let u := eulerMaruyamaState fhnDrift σ dt u0 ξ z;
  ∑ n : Fin N, dt * (u n.castSucc 0 + z 0 - z 1 * u n.castSucc 1) * fhnAdjointNu T N u z n.succ
@[simp, grind =] lemma fhnSensZeta_apply (T : ℝ) (N : ℕ) (σ : ℝ) (u0 : Euc(2)) (ξ : Fin N → Euc(2))
    (z : Euc(4)) : fhnSensZeta T N σ u0 ξ z = ∑ n : Fin N, (T / (N : ℝ)) *
      (eulerMaruyamaState fhnDrift σ (T / (N : ℝ)) u0 ξ z n.castSucc 0 + z 0 -
        z 1 * eulerMaruyamaState fhnDrift σ (T / (N : ℝ)) u0 ξ z n.castSucc 1) *
      fhnAdjointNu T N (eulerMaruyamaState fhnDrift σ (T / (N : ℝ)) u0 ξ z) z n.succ := by rfl
lemma fhnSensZeta_def (T : ℝ) (N : ℕ) (σ : ℝ) (u0 : Euc(2)) (ξ : Fin N → Euc(2)) :
    fhnSensZeta T N σ u0 ξ = fun z ↦ ∑ n : Fin N, (T / (N : ℝ)) *
      (eulerMaruyamaState fhnDrift σ (T / (N : ℝ)) u0 ξ z n.castSucc 0 + z 0 -
        z 1 * eulerMaruyamaState fhnDrift σ (T / (N : ℝ)) u0 ξ z n.castSucc 1) *
      fhnAdjointNu T N (eulerMaruyamaState fhnDrift σ (T / (N : ℝ)) u0 ξ z) z n.succ := by rfl

/-- FitzHugh–Nagumo adjoint sensitivity `Q_{I, l}` with respect to `I = z 3`. -/
def fhnSensI (T : ℝ) (N : ℕ) (σ : ℝ) (u0 : Euc(2)) (ξ : Fin N → Euc(2)) (z : Euc(4)) : ℝ :=
  let dt := T / (N : ℝ); let u := eulerMaruyamaState fhnDrift σ dt u0 ξ z;
  ∑ n : Fin N, dt * fhnAdjointLambda T N u z n.succ
@[simp, grind =] lemma fhnSensI_apply (T : ℝ) (N : ℕ) (σ : ℝ) (u0 : Euc(2)) (ξ : Fin N → Euc(2))
    (z : Euc(4)) : fhnSensI T N σ u0 ξ z = ∑ n : Fin N, (T / (N : ℝ)) *
      fhnAdjointLambda T N (eulerMaruyamaState fhnDrift σ (T / (N : ℝ)) u0 ξ z) z n.succ := by rfl
lemma fhnSensI_def (T : ℝ) (N : ℕ) (σ : ℝ) (u0 : Euc(2)) (ξ : Fin N → Euc(2)) :
    fhnSensI T N σ u0 ξ = fun z ↦ ∑ n : Fin N, (T / (N : ℝ)) *
      fhnAdjointLambda T N (eulerMaruyamaState fhnDrift σ (T / (N : ℝ)) u0 ξ z) z n.succ := by rfl

/-- Equivalence between `eulerMaruyamaAdjoint fhnDrift fhnObs` and `(fhnAdjointLambda,
fhnAdjointNu)` for all `n : Fin (N + 1)`. -/
theorem fhnAdjoint_eq_general (T : ℝ) (N : ℕ) (u : Fin (N + 1) → Euc(2)) (z : Euc(4))
    (n : Fin (N + 1)) : eulerMaruyamaAdjoint fhnDrift fhnObs T N u z n =
      WithLp.toLp 2 ![fhnAdjointLambda T N u z n, fhnAdjointNu T N u z n] := by
  induction n using Fin.reverseInduction with
  | last =>
    rw [eulerMaruyamaAdjoint_last, gradient_fhnObs, fhnAdjointLambda_last, fhnAdjointNu_last]
    ext i; fin_cases i
    · simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.zero_eta, PiLp.smul_apply,
        Matrix.cons_val_zero, smul_eq_mul]
      by_cases hT : T = 0 <;> [simp [hT]; field_simp]
    · simp
  | cast k ih =>
    rw [eulerMaruyamaAdjoint_castSucc, ih, adjoint_fderiv_fhnDrift_u_apply, gradient_fhnObs,
      fhnAdjointLambda_castSucc, fhnAdjointNu_castSucc]
    ext i; fin_cases i
    · by_cases hk : k.1 = 0
      · simp [hk]
      · simp only [hk, ↓reduceIte, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.zero_eta,
          PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, smul_eq_mul]
        by_cases hT : T = 0 <;> [simp [hT]; (field_simp; ring)]
    · by_cases hk : k.1 = 0 <;> simp [hk]

/-- First coordinate of `eulerMaruyamaAdjoint fhnDrift fhnObs` equals `fhnAdjointLambda`. -/
theorem fhnAdjoint_apply_zero (T : ℝ) (N : ℕ) (u : Fin (N + 1) → Euc(2)) (z : Euc(4))
    (n : Fin (N + 1)) : eulerMaruyamaAdjoint fhnDrift fhnObs T N u z n 0 =
      fhnAdjointLambda T N u z n := by rw [fhnAdjoint_eq_general]; rfl

/-- Second coordinate of `eulerMaruyamaAdjoint fhnDrift fhnObs` equals `fhnAdjointNu`. -/
theorem fhnAdjoint_apply_one (T : ℝ) (N : ℕ) (u : Fin (N + 1) → Euc(2)) (z : Euc(4))
    (n : Fin (N + 1)) : eulerMaruyamaAdjoint fhnDrift fhnObs T N u z n 1 =
      fhnAdjointNu T N u z n := by rw [fhnAdjoint_eq_general]; rfl

/-- FitzHugh–Nagumo gradient identity (`HasGradientAt` form): the gradient of `z ↦ fhnTrapQoI`
equals `(fhnSensA, fhnSensB, fhnSensZeta, fhnSensI)`. -/
theorem hasGradientAt_fhnTrapQoI_eq_sens (T : ℝ) (N : ℕ) (σ : ℝ) (u0 : Euc(2)) (ξ : Fin N → Euc(2))
    (z : Euc(4)) : HasGradientAt (fun z' ↦ fhnTrapQoI T N σ u0 ξ z')
      (WithLp.toLp 2 ![fhnSensA T N σ u0 ξ z, fhnSensB T N σ u0 ξ z,
        fhnSensZeta T N σ u0 ξ z, fhnSensI T N σ u0 ξ z]) z := by
  rw [fhnTrapQoI_def]
  convert hasGradientAt_eulerMaruyamaTrapQoI_adjoint fhnDrift fhnObs T N σ u0 ξ z
    (fun _ ↦ differentiable_fhnDrift _) (fun _ ↦ differentiable_fhnObs _) using 1
  rw [eulerMaruyamaTrapQoIGrad_apply]; apply (EuclideanSpace.equiv (Fin 4) ℝ).injective; ext i
  change ![fhnSensA T N σ u0 ξ z, fhnSensB T N σ u0 ξ z, fhnSensZeta T N σ u0 ξ z,
    fhnSensI T N σ u0 ξ z] i = (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) i) (∑ n : Fin N, _)
  rw [map_sum]; fin_cases i
  · change fhnSensA T N σ u0 ξ z = ∑ x : Fin N, (EuclideanSpace.proj 0) _
    rw [fhnSensA_apply]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [EuclideanSpace.proj, PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul,
      adjoint_fderiv_fhnDrift_z_apply, fhnAdjoint_apply_one]; simp [mul_assoc]
  · change fhnSensB T N σ u0 ξ z = ∑ x : Fin N, (EuclideanSpace.proj 1) _
    rw [fhnSensB_apply, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [EuclideanSpace.proj, PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul,
      adjoint_fderiv_fhnDrift_z_apply, fhnAdjoint_apply_one]; simp; ring
  · change fhnSensZeta T N σ u0 ξ z = ∑ x : Fin N, (EuclideanSpace.proj 2) _
    rw [fhnSensZeta_apply]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [EuclideanSpace.proj, PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul,
      adjoint_fderiv_fhnDrift_z_apply, fhnAdjoint_apply_one]; simp; ring
  · change fhnSensI T N σ u0 ξ z = ∑ x : Fin N, (EuclideanSpace.proj 3) _
    rw [fhnSensI_apply]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [EuclideanSpace.proj, PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul,
      adjoint_fderiv_fhnDrift_z_apply, fhnAdjoint_apply_zero]; simp

/-- FitzHugh–Nagumo Fréchet derivative identity (`HasFDerivAt` form). -/
theorem hasFDerivAt_fhnTrapQoI_eq_sens (T : ℝ) (N : ℕ) (σ : ℝ) (u0 : Euc(2)) (ξ : Fin N → Euc(2))
    (z : Euc(4)) : HasFDerivAt (fun z' ↦ fhnTrapQoI T N σ u0 ξ z')
      (InnerProductSpace.toDual ℝ Euc(4)
        (WithLp.toLp 2 ![fhnSensA T N σ u0 ξ z, fhnSensB T N σ u0 ξ z,
          fhnSensZeta T N σ u0 ξ z, fhnSensI T N σ u0 ξ z])) z :=
  (hasGradientAt_fhnTrapQoI_eq_sens T N σ u0 ξ z).hasFDerivAt

end DiscreteAdjointSensitivities

section SourceClarificationCounterexamples
local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-- **Counterexample to Section 5.1 line 53**: on the 2-step FitzHugh–Nagumo trajectory (`N = 2`,
`T = fhnHorizon = 10`, `σ = fhnNoiseSigma`, `u0 = 0`, `ξ = 0`, `z = fhnZ0`), setting the terminal
adjoint from interior step `n = 1` (`λ_N = Δt * (v_1 / T)`) instead of `v_N` yields an erroneous
sensitivity disagreeing with `(gradient (fhnTrapQoI ...) z) 3`. -/
theorem not_fhnAdjoint_terminal_arbitrary_step :
    let T := fhnHorizon; let dt := T / (2 : ℝ); let σ := fhnNoiseSigma
    let u0 : Euc(2) := 0; let ξ : Fin 2 → Euc(2) := 0; let z := fhnZ0
    let u := eulerMaruyamaState fhnDrift σ dt u0 ξ z
    let altPair : Fin 3 → ℝ × ℝ := Fin.reverseInduction (dt * (u 1 0 / T), (0 : ℝ)) fun k prev ↦
      let v := u k.castSucc 0
      (prev.1 + dt * ((1 - v ^ 2) * prev.1 + z 2 * prev.2 + if k.1 = 0 then 0 else 2 * v / T),
       prev.2 + dt * (-prev.1 - z 2 * z 1 * prev.2))
    u 1 0 ≠ u (Fin.last 2) 0 ∧ (gradient (fun z' ↦ fhnTrapQoI T 2 σ u0 ξ z') z) 3 ≠
      ∑ k : Fin 2, dt * (altPair k.succ).1 := by
  intro T dt σ u0 ξ z u altPair
  have hdt : dt = 5 := by norm_num [dt, T, fhnHorizon]
  have hu1_0 : u 1 0 = 5 := by
    have hs := congrArg (· 0) (eulerMaruyamaState_succ fhnDrift σ dt u0 ξ z 0)
    change u 1 0 = _ at hs; rw [Fin.castSucc_zero, eulerMaruyamaState_zero] at hs
    simp only [u0, ξ, Pi.zero_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
      smul_eq_mul, mul_zero, add_zero, fhnDrift_apply_zero, hdt, z, fhnZ0_three] at hs
    norm_num at hs; exact hs
  have hu1_1 : u 1 1 = 7 / 25 := by
    have hs := congrArg (· 1) (eulerMaruyamaState_succ fhnDrift σ dt u0 ξ z 0)
    change u 1 1 = _ at hs; rw [Fin.castSucc_zero, eulerMaruyamaState_zero] at hs
    simp only [u0, ξ, Pi.zero_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
      mul_zero, add_zero, fhnDrift_apply_one, hdt, z, fhnZ0_zero, fhnZ0_one, fhnZ0_two] at hs
    norm_num at hs; exact hs
  have hu2_0 : u (Fin.last 2) 0 = -(2621 / 15) := by
    have hs := congrArg (· 0) (eulerMaruyamaState_succ fhnDrift σ dt u0 ξ z 1)
    change u (Fin.last 2) 0 = (u ((1 : Fin 2).castSucc) +
      dt • fhnDrift (u ((1 : Fin 2).castSucc)) z + (σ * Real.sqrt dt) • ξ 1) 0 at hs
    rw [show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl] at hs
    simp only [ξ, Pi.zero_apply, smul_zero, add_zero, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, fhnDrift_apply_zero, hu1_0, hu1_1, hdt, z, fhnZ0_three] at hs
    norm_num at hs; exact hs
  have hgrad3 : (gradient (fun z' ↦ fhnTrapQoI T 2 σ u0 ξ z') z) 3 = fhnSensI T 2 σ u0 ξ z := by
    rw [(hasGradientAt_fhnTrapQoI_eq_sens T 2 σ u0 ξ z).gradient]; rfl
  have hsens_true : fhnSensI T 2 σ u0 ξ z =
      dt * (fhnAdjointLambda T 2 u z 1 + fhnAdjointLambda T 2 u z (Fin.last 2)) := by
    rw [fhnSensI_apply, Fin.sum_univ_two]
    change dt * fhnAdjointLambda T 2 u z 1 + dt * fhnAdjointLambda T 2 u z (Fin.last 2) = _; ring
  have hlam1 : fhnAdjointLambda T 2 u z 1 = fhnAdjointLambda T 2 u z (Fin.last 2) +
      dt * ((1 - (u 1 0) ^ 2) * fhnAdjointLambda T 2 u z (Fin.last 2) + 2 * (u 1 0) / T) := by
    have hstep := fhnAdjointLambda_castSucc T 2 u z 1
    rw [show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl,
      show (1 : Fin 2).succ = Fin.last 2 from rfl, fhnAdjointNu_last, mul_zero, add_zero] at hstep
    simpa using hstep
  have halt_last : altPair (Fin.last 2) = (dt * (u 1 0 / T), (0 : ℝ)) := Fin.reverseInduction_last
  have halt1 : (altPair 1).1 = (altPair (Fin.last 2)).1 +
      dt * ((1 - (u 1 0) ^ 2) * (altPair (Fin.last 2)).1 + 2 * (u 1 0) / T) := by
    have h1 := congrArg Prod.fst
      (Fin.reverseInduction_castSucc (1 : Fin 2) : altPair ((1 : Fin 2).castSucc) = _)
    change (altPair 1).1 = (altPair (Fin.last 2)).1 + dt * ((1 - (u 1 0) ^ 2) *
      (altPair (Fin.last 2)).1 + z 2 * (altPair (Fin.last 2)).2 +
      if (1 : Fin 2).1 = 0 then 0 else 2 * (u 1 0) / T) at h1
    rw [halt_last] at h1 ⊢; simpa using h1
  have halt_sum : (∑ k : Fin 2, dt * (altPair k.succ).1) =
      dt * ((altPair 1).1 + (altPair (Fin.last 2)).1) := by
    rw [Fin.sum_univ_two]; change dt * (altPair 1).1 + dt * (altPair (Fin.last 2)).1 = _; ring
  refine ⟨by rw [hu1_0, hu2_0]; norm_num, ?_⟩
  rw [hgrad3, hsens_true, halt_sum, hlam1, halt1, fhnAdjointLambda_last, halt_last, hu1_0, hu2_0,
    hdt]; norm_num [T, fhnHorizon]

private lemma sqrt_ten_bounds : (3 : ℝ) < Real.sqrt 10 ∧ Real.sqrt 10 < 4 :=
  ⟨(Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num),
   (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)⟩

private lemma fhnTrapQoI_one_step_eq (ω : ℝ) (z : Euc(4)) :
    fhnTrapQoI fhnHorizon 1 fhnNoiseSigma 0 (fun _ ↦ WithLp.toLp 2 ![ω, 0]) z =
      (10 * z 3 + 0.01 * Real.sqrt 10 * ω) ^ 2 / 2 := by
  rw [fhnTrapQoI_apply, eulerMaruyamaTrapQoI_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Fin.castSucc_zero, eulerMaruyamaState_zero, eulerMaruyamaState_succ,
    Fin.castSucc_zero, eulerMaruyamaState_zero]; simp [fhnHorizon, fhnNoiseSigma, fhnObs]

private lemma fhnSensI_one_step_eq (ω : ℝ) (z : Euc(4)) :
    fhnSensI fhnHorizon 1 fhnNoiseSigma 0 (fun _ ↦ WithLp.toLp 2 ![ω, 0]) z =
      10 * (10 * z 3 + 0.01 * Real.sqrt 10 * ω) := by
  rw [fhnSensI_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    show (0 : Fin 1).succ = Fin.last 1 from rfl, fhnAdjointLambda_last,
    show (Fin.last 1 : Fin 2) = (0 : Fin 1).succ from rfl,
    eulerMaruyamaState_succ, Fin.castSucc_zero, eulerMaruyamaState_zero]
  simp [fhnHorizon, fhnNoiseSigma]; ring

private lemma fhnSens_one_step_continuous (z : Euc(4)) : Continuous (fun ω : ℝ ↦ WithLp.toLp 2
    ![fhnSensA fhnHorizon 1 fhnNoiseSigma 0 (fun _ ↦ WithLp.toLp 2 ![ω, 0]) z,
      fhnSensB fhnHorizon 1 fhnNoiseSigma 0 (fun _ ↦ WithLp.toLp 2 ![ω, 0]) z,
      fhnSensZeta fhnHorizon 1 fhnNoiseSigma 0 (fun _ ↦ WithLp.toLp 2 ![ω, 0]) z,
      fhnSensI fhnHorizon 1 fhnNoiseSigma 0 (fun _ ↦ WithLp.toLp 2 ![ω, 0]) z]) := by
  have heq : (fun ω : ℝ ↦ ![fhnSensA fhnHorizon 1 fhnNoiseSigma 0 (fun _ ↦ WithLp.toLp 2 ![ω, 0]) z,
        fhnSensB fhnHorizon 1 fhnNoiseSigma 0 (fun _ ↦ WithLp.toLp 2 ![ω, 0]) z,
        fhnSensZeta fhnHorizon 1 fhnNoiseSigma 0 (fun _ ↦ WithLp.toLp 2 ![ω, 0]) z,
        fhnSensI fhnHorizon 1 fhnNoiseSigma 0 (fun _ ↦ WithLp.toLp 2 ![ω, 0]) z]) =
      fun ω ↦ ![0, 0, 0, 10 * (10 * z 3 + 0.01 * Real.sqrt 10 * ω)] := by
    ext ω i; fin_cases i
    · change fhnSensA fhnHorizon 1 fhnNoiseSigma 0 _ z = 0
      rw [fhnSensA_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        show (0 : Fin 1).succ = Fin.last 1 from rfl, fhnAdjointNu_last, mul_zero]
    · change fhnSensB fhnHorizon 1 fhnNoiseSigma 0 _ z = 0
      rw [fhnSensB_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        show (0 : Fin 1).succ = Fin.last 1 from rfl, fhnAdjointNu_last, mul_zero, neg_zero]
    · change fhnSensZeta fhnHorizon 1 fhnNoiseSigma 0 _ z = 0
      rw [fhnSensZeta_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        show (0 : Fin 1).succ = Fin.last 1 from rfl, fhnAdjointNu_last, mul_zero]
    · exact fhnSensI_one_step_eq ω z
  change Continuous ((EuclideanSpace.equiv (Fin 4) ℝ).symm ∘ _); rw [heq]
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ by fin_cases i <;> dsimp only <;> fun_prop)

private lemma setIntegral_Icc_bounds {f : ℝ → ℝ} {a b lo hi : ℝ} (hab : a ≤ b) (hf : Continuous f)
    (hbounds : ∀ x ∈ Set.Icc a b, lo ≤ f x ∧ f x ≤ hi) :
    (b - a) * lo ≤ ∫ x in Set.Icc a b, f x ∂volume ∧
      ∫ x in Set.Icc a b, f x ∂volume ≤ (b - a) * hi := by
  have hint : IntegrableOn f (Set.Icc a b) volume :=
    hf.continuousOn.integrableOn_compact isCompact_Icc
  have hfin : volume (Set.Icc a b) ≠ ⊤ := by simp [Real.volume_Icc]
  have hvol : volume.real (Set.Icc a b) = b - a := by
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  have hlo := setIntegral_mono_on (integrableOn_const (hs := hfin)) hint measurableSet_Icc
    fun x hx ↦ (hbounds x hx).1
  have hhi := setIntegral_mono_on hint (integrableOn_const (hs := hfin)) measurableSet_Icc
    fun x hx ↦ (hbounds x hx).2
  exact ⟨by simpa [setIntegral_const, hvol, smul_eq_mul] using hlo,
    by simpa [setIntegral_const, hvol, smul_eq_mul] using hhi⟩
private lemma fhn_one_step_lip_ball (z : Euc(4)) (hz3 : z 3 = 1) :
    ∃ r > 0, ∃ K : ℝ → ℝ, Integrable K (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
      ∀ᵐ ω ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), ∀ z' ∈ Metric.ball z r,
        |fhnTrapQoI fhnHorizon 1 fhnNoiseSigma 0 (fun _ ↦ WithLp.toLp 2 ![ω, 0]) z' -
          fhnTrapQoI fhnHorizon 1 fhnNoiseSigma 0 (fun _ ↦ WithLp.toLp 2 ![ω, 0]) z| ≤
          K ω * ‖z' - z‖ := by
  refine ⟨1, one_pos, fun _ ↦ 250, integrable_const _, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with ω hω z' hz'
  rw [fhnTrapQoI_one_step_eq ω z', fhnTrapQoI_one_step_eq ω z, hz3, mul_one]
  have hdz3 : |z' 3 - 1| ≤ ‖z' - z‖ := by
    simpa [hz3, PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) (z' - z) 3
  have hz'3_le : |z' 3| ≤ 2 := by
    have := hdz3.trans (by simpa [dist_eq_norm] using hz' : ‖z' - z‖ < 1).le
    rw [abs_sub_le_iff] at this; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsum_le : |10 * z' 3 + 0.01 * Real.sqrt 10 * ω + (10 + 0.01 * Real.sqrt 10 * ω)| ≤ 50 := by
    have h1 : |0.01 * Real.sqrt 10 * ω| ≤ 1 := by
      rw [abs_of_nonneg (by nlinarith [hω.1, sqrt_ten_bounds.1])]
      nlinarith [hω.1, hω.2, sqrt_ten_bounds.2]
    have h2 : |10 * z' 3 + 10| ≤ 30 := (abs_add_le _ _).trans
      (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]; linarith)
    have h2_val : |(2 : ℝ)| = 2 := abs_of_pos zero_lt_two
    rw [show 10 * z' 3 + 0.01 * Real.sqrt 10 * ω + (10 + 0.01 * Real.sqrt 10 * ω) =
      (10 * z' 3 + 10) + 2 * (0.01 * Real.sqrt 10 * ω) by ring]
    exact (abs_add_le _ _).trans (by rw [abs_mul, h2_val]; linarith)
  rw [show (10 * z' 3 + 0.01 * Real.sqrt 10 * ω) ^ 2 / 2 - (10 + 0.01 * Real.sqrt 10 * ω) ^ 2 / 2 =
      5 * (10 * z' 3 + 0.01 * Real.sqrt 10 * ω + (10 + 0.01 * Real.sqrt 10 * ω)) * (z' 3 - 1)
      by ring, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hsum_le (by norm_num)) hdz3 (abs_nonneg _)
    (by norm_num)).trans_eq (by ring)

/-- **Counterexample to Appendix B (line 162)**: on `P = volume.restrict (Set.Icc 0 1)` with
`N = 1`, `T = fhnHorizon`, `σ = fhnNoiseSigma`, `τ = fhnTau`, `u0 = 0`, `z = fhnZ0`,
`ξ ω 0 = (ω, 0)`, and `θ = 50.15`, `Q_h` is atom-free and crosses `θ`, `(gradient J z) 3 > 0`,
and pulling the indicator outside `∫ ... ∂P` fails for every `ω : ℝ`. -/
theorem not_appendixB_eq162_factor_outside_expectation :
    let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let T := fhnHorizon; let N := 1; let σ := fhnNoiseSigma; let τ := fhnTau
    let u0 : Euc(2) := 0; let z := fhnZ0
    let ξ : ℝ → Fin 1 → Euc(2) := fun ω _ ↦ WithLp.toLp 2 ![ω, 0]
    let θ : ℝ := 50.15; let Q := fun ω z' ↦ fhnTrapQoI T N σ u0 (ξ ω) z'
    let J := fun z' ↦ θ + (1 - τ)⁻¹ * ∫ ω, max (Q ω z' - θ) 0 ∂P
    IsProbabilityMeasure P ∧ IsAtomFreeRV P (fun ω ↦ Q ω z) ∧
      (∃ ω₁ ∈ Set.Icc (0 : ℝ) 1, Q ω₁ z < θ) ∧ (∃ ω₂ ∈ Set.Icc (0 : ℝ) 1, θ ≤ Q ω₂ z) ∧
      0 < (gradient J z) 3 ∧
      (∀ ω : ℝ, (gradient J z) 3 ≠
        (if θ ≤ Q ω z then ((1 - τ) * T)⁻¹ else 0) * ∫ ω', fhnSensI T N σ u0 (ξ ω') z ∂P) ∧
      (∀ ω : ℝ, (gradient J z) 3 ≠
        (if θ ≤ Q ω z then ((1 - τ) * T)⁻¹ else 0) * ∫ ω', T * fhnSensI T N σ u0 (ξ ω') z ∂P) := by
  intro P T N σ τ u0 z ξ θ Q J
  have hprob : IsProbabilityMeasure P := ⟨by simp [P]⟩
  have hz3 : z 3 = 1 := by norm_num [z, fhnZ0]
  have hQ_at_z : ∀ ω, Q ω z = (10 + 0.01 * Real.sqrt 10 * ω) ^ 2 / 2 := fun ω ↦ by
    rw [show Q ω z = fhnTrapQoI fhnHorizon 1 fhnNoiseSigma 0 (fun _ ↦ WithLp.toLp 2 ![ω, 0]) z
      from rfl, fhnTrapQoI_one_step_eq ω z, hz3, mul_one]
  have hQ_cont : Continuous (fun ω ↦ Q ω z) := by simp only [hQ_at_z]; fun_prop
  have hQ_mono : StrictMonoOn (fun ω ↦ Q ω z) (Set.Icc (0 : ℝ) 1) := fun x hx y _ hxy ↦ by
    dsimp only; rw [hQ_at_z x, hQ_at_z y]
    nlinarith [show 0 < 10 + 0.01 * Real.sqrt 10 * x by nlinarith [hx.1, sqrt_ten_bounds.1],
      show 10 + 0.01 * Real.sqrt 10 * x < 10 + 0.01 * Real.sqrt 10 * y by
        nlinarith [sqrt_ten_bounds.1]]
  have hQ_atom : IsAtomFreeRV P (fun ω ↦ Q ω z) := by
    rw [isAtomFreeRV_iff_measure_eq_zero hQ_cont.measurable.aemeasurable]; intro c
    have hsub : ({ω | Q ω z = c} ∩ Set.Icc (0 : ℝ) 1).Subsingleton := fun x hx y hy ↦
      hQ_mono.injOn hx.2 hy.2 (by rw [show Q x z = c from hx.1, show Q y z = c from hy.1])
    dsimp only [P]; rw [show {ω | Q ω z = c} = (fun ω ↦ Q ω z) ⁻¹' {c} from rfl,
      Measure.restrict_apply (hQ_cont.measurable (measurableSet_singleton c))]
    exact hsub.measure_zero volume
  have hQ_below : ∀ ω ∈ Set.Icc (0 : ℝ) (1 / 5), Q ω z < θ := fun ω hω ↦ by
    rw [hQ_at_z ω]; nlinarith [show 10 + 0.01 * Real.sqrt 10 * ω ≤ 10.008 by
      nlinarith [hω.1, hω.2, sqrt_ten_bounds.2],
      show 0 ≤ 10 + 0.01 * Real.sqrt 10 * ω by nlinarith [hω.1, sqrt_ten_bounds.1],
      show (10.008 : ℝ) ^ 2 / 2 < θ by norm_num [θ]]
  have hQ_above : ∀ ω ∈ Set.Icc (3 / 5 : ℝ) 1, θ < Q ω z := fun ω hω ↦ by
    rw [hQ_at_z ω]; nlinarith [show 10.018 ≤ 10 + 0.01 * Real.sqrt 10 * ω by
      nlinarith [hω.1, hω.2, sqrt_ten_bounds.1], show θ < (10.018 : ℝ) ^ 2 / 2 by norm_num [θ]]
  have hξ_meas : AEMeasurable ξ P := (Continuous.measurable (continuous_pi_iff.mpr fun _ ↦
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_id; exact continuous_const]))
    ).aemeasurable
  have hgrad_J := hasGradientAt_cvar_eulerMaruyamaTrapQoI fhnDrift fhnObs T σ u0 ξ τ θ z
    differentiable_fhnDrift differentiable_fhnObs hξ_meas
    (hQ_cont.continuousOn.integrableOn_compact isCompact_Icc) hQ_atom (fhn_one_step_lip_ball z hz3)
  have hsens_eval : ∀ ω, fhnSensI T N σ u0 (ξ ω) z = 10 * (10 + 0.01 * Real.sqrt 10 * ω) :=
    fun ω ↦ by rw [show fhnSensI T N σ u0 (ξ ω) z = fhnSensI fhnHorizon 1 fhnNoiseSigma 0
      (fun _ ↦ WithLp.toLp 2 ![ω, 0]) z from rfl, fhnSensI_one_step_eq ω z, hz3, mul_one]
  have hsens_bounds : ∀ ω ∈ Set.Icc (0 : ℝ) 1,
      (100 : ℝ) ≤ fhnSensI T N σ u0 (ξ ω) z ∧ fhnSensI T N σ u0 (ξ ω) z ≤ 100.4 := fun ω hω ↦ by
    rw [hsens_eval ω]; constructor <;> nlinarith [hω.1, hω.2, sqrt_ten_bounds.1, sqrt_ten_bounds.2]
  have hsens_cont : Continuous (fun ω ↦ fhnSensI T N σ u0 (ξ ω) z) := by
    simp only [hsens_eval]; fun_prop
  let A : Set ℝ := {ω | θ ≤ Q ω z}
  have hA_meas : MeasurableSet A := hQ_cont.measurable measurableSet_Ici
  have hgrad_eval : (gradient J z) 3 =
      (1 - τ)⁻¹ * ∫ ω in A ∩ Set.Icc (0 : ℝ) 1, fhnSensI T N σ u0 (ξ ω) z ∂volume := by
    have heq_vec : (fun ω ↦ eulerMaruyamaTrapQoIGrad fhnDrift fhnObs T N σ u0 (ξ ω) z) =
        fun ω ↦ WithLp.toLp 2 ![fhnSensA T N σ u0 (ξ ω) z, fhnSensB T N σ u0 (ξ ω) z,
          fhnSensZeta T N σ u0 (ξ ω) z, fhnSensI T N σ u0 (ξ ω) z] :=
      funext fun ω ↦ (hasGradientAt_eulerMaruyamaTrapQoI_adjoint fhnDrift fhnObs T N σ u0 (ξ ω) z
        (fun _ ↦ differentiable_fhnDrift _) (fun _ ↦ differentiable_fhnObs _)).unique
        (hasGradientAt_fhnTrapQoI_eq_sens T N σ u0 (ξ ω) z)
    have hvec_cont := heq_vec.symm ▸ fhnSens_one_step_continuous z
    have hint_grad : Integrable (fun ω ↦ (if θ ≤ Q ω z then (1 - τ)⁻¹ else 0) •
        eulerMaruyamaTrapQoIGrad fhnDrift fhnObs T N σ u0 (ξ ω) z) P :=
      ((((hvec_cont.continuousOn.integrableOn_compact isCompact_Icc).norm).const_mul
        |(1 - τ)⁻¹|).mono' ((((aestronglyMeasurable_const (b := (1 - τ)⁻¹)).indicator hA_meas).congr
          (ae_of_all P fun ω ↦ by simp [A, Set.indicator_apply, Set.mem_ofPred_eq])).smul
          hvec_cont.aestronglyMeasurable)
        (ae_of_all P fun ω ↦ by rw [norm_smul, Real.norm_eq_abs]; split_ifs <;> simp [mul_nonneg]))
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 3).integral_comp_comm hint_grad
    have heq_grad : (gradient J z) 3 = ∫ ω, (if θ ≤ Q ω z then (1 - τ)⁻¹ else 0) *
        fhnSensI T N σ u0 (ξ ω) z ∂P := by
      have hgrad_J' : HasGradientAt J (∫ ω, (if θ ≤ Q ω z then (1 - τ)⁻¹ else 0) •
          eulerMaruyamaTrapQoIGrad fhnDrift fhnObs T N σ u0 (ξ ω) z ∂P) z := hgrad_J
      change (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 3) (gradient J z) = _
      rw [hgrad_J'.gradient, ← hproj]; refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
      have hc3 : (eulerMaruyamaTrapQoIGrad fhnDrift fhnObs T N σ u0 (ξ ω) z) 3 =
          fhnSensI T N σ u0 (ξ ω) z := by simpa using congrArg (· 3) (congrFun heq_vec ω)
      change ((if θ ≤ Q ω z then (1 - τ)⁻¹ else 0) •
        eulerMaruyamaTrapQoIGrad fhnDrift fhnObs T N σ u0 (ξ ω) z) 3 = _
      rw [PiLp.smul_apply, smul_eq_mul, hc3]
    rw [heq_grad, show (fun ω ↦ (if θ ≤ Q ω z then (1 - τ)⁻¹ else 0) * fhnSensI T N σ u0 (ξ ω) z) =
        A.indicator (fun ω ↦ (1 - τ)⁻¹ * fhnSensI T N σ u0 (ξ ω) z) from
        funext fun ω ↦ by simp [A, Set.indicator_apply, Set.mem_ofPred_eq],
      integral_indicator hA_meas, integral_const_mul, Measure.restrict_restrict hA_meas]
  have h1τ_val : (1 - τ)⁻¹ = (10 / 3 : ℝ) := by norm_num [τ, fhnTau]
  have hgrad_lb : (400 / 3 : ℝ) ≤ (gradient J z) 3 := by
    rw [hgrad_eval, h1τ_val]
    have hint_A : IntegrableOn (fun ω ↦ fhnSensI T N σ u0 (ξ ω) z) (A ∩ Set.Icc (0 : ℝ) 1) volume :=
      hsens_cont.continuousOn.integrableOn_compact
        (isCompact_Icc.inter_left (isClosed_Ici.preimage hQ_cont))
    have hmono := setIntegral_mono_set hint_A
      (ae_restrict_of_forall_mem (hA_meas.inter measurableSet_Icc) fun ω hω ↦ by
        change (0 : ℝ) ≤ fhnSensI T N σ u0 (ξ ω) z; linarith [(hsens_bounds ω hω.2).1])
      (ae_of_all _ fun ω (hω : ω ∈ Set.Icc (3 / 5 : ℝ) 1) ↦
        ⟨(hQ_above ω hω).le, ⟨by linarith [hω.1], hω.2⟩⟩)
    linarith [(setIntegral_Icc_bounds (by norm_num : (3 / 5 : ℝ) ≤ 1) hsens_cont
      fun ω hω ↦ hsens_bounds ω ⟨by linarith [hω.1], hω.2⟩).1]
  have hgrad_ub : (gradient J z) 3 ≤ 803.2 / 3 := by
    rw [hgrad_eval, h1τ_val]
    have hint_B : IntegrableOn (fun ω ↦ fhnSensI T N σ u0 (ξ ω) z) (Set.Icc (1 / 5 : ℝ) 1) volume :=
      hsens_cont.continuousOn.integrableOn_compact isCompact_Icc
    have hmono := setIntegral_mono_set hint_B
      (ae_restrict_of_forall_mem measurableSet_Icc fun ω hω ↦ by
        change (0 : ℝ) ≤ fhnSensI T N σ u0 (ξ ω) z
        linarith [(hsens_bounds ω ⟨by linarith [hω.1], hω.2⟩).1])
      (ae_of_all _ fun ω (hω : ω ∈ A ∩ Set.Icc (0 : ℝ) 1) ↦ ⟨by
        by_contra hlt; exact (hQ_below ω ⟨hω.2.1, (not_le.mp hlt).le⟩).not_ge hω.1, hω.2.2⟩)
    linarith [(setIntegral_Icc_bounds (by norm_num : (1 / 5 : ℝ) ≤ 1) hsens_cont
      fun ω hω ↦ hsens_bounds ω ⟨by linarith [hω.1], hω.2⟩).2]
  have hfull := setIntegral_Icc_bounds (by norm_num : (0 : ℝ) ≤ 1) hsens_cont hsens_bounds
  have hfull_P : (100 : ℝ) ≤ ∫ ω', fhnSensI T N σ u0 (ξ ω') z ∂P := by linarith [hfull.1]
  have hinv_val : ((1 - τ) * T)⁻¹ = (1 / 3 : ℝ) := by norm_num [τ, fhnTau, T, fhnHorizon]
  refine ⟨hprob, hQ_atom, ⟨0, ⟨le_rfl, zero_le_one⟩, hQ_below 0 ⟨le_rfl, by norm_num⟩⟩,
    ⟨1, ⟨zero_le_one, le_rfl⟩, (hQ_above 1 ⟨by norm_num, le_rfl⟩).le⟩, by linarith,
    fun ω ↦ ?_, fun ω ↦ ?_⟩
  · by_cases hω : θ ≤ Q ω z <;> [ (simp only [hω, ↓reduceIte, hinv_val]; linarith [hfull_P]);
      (simp only [hω, ↓reduceIte, zero_mul]; linarith) ]
  · rw [integral_const_mul]; by_cases hω : θ ≤ Q ω z
    · simp only [hω, ↓reduceIte]; rw [hinv_val]; nth_rw 1 [show T = 10 from rfl]; linarith [hfull_P]
    · simp only [hω, ↓reduceIte, zero_mul]; linarith

end SourceClarificationCounterexamples

end Papers.arxiv_2210_03485
