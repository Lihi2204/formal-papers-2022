module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanyang Hu, "Existence of solutions to a
   generalized self-dual Chern-Simons equation on finite graphs", arXiv:2202.02525v2,
   https://arxiv.org/abs/2202.02525v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02525.MonotoneMethod
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Variational Energy Functional $I_\lambda$ and Local Minimum Solution (Lemma 3.5)

This module formalizes the variational functional $I_\lambda(v)$ (`\eqref{ene}`,
`main.tex:306-308`), its Fréchet differentiability and Euler–Lagrange characterization on
`GraphSobolevSpace G w μ`, and Lemma 3.5 (`\label{ji}`, `main.tex:311-339`):

- **Variational functional (`\eqref{ene}`)**: `energyFunctional` on `V → ℝ` and
  `energyFunctionalH1` on `GraphSobolevSpace G w μ`.
- **Smoothness and Fréchet derivative**: `contDiff_energyFunctionalH1`,
  `fderiv_energyFunctionalH1_apply`, `fderiv_energyFunctionalH1_apply_eq_residual`, and
  `fderiv_energyFunctionalH1_eq_zero_iff`.
- **Lemma 3.5 (`\label{ji}`)**: `exists_localMin_reducedSolution`, establishing that for
  $\lambda > \hat{\lambda}$, constrained minimization on $\{v \in W^{1,2}(V) \mid v \ge U\}$ yields
  a solution $v_\lambda$ of `\eqref{6}` satisfying $v_\lambda > U$ strictly on $V$ and forming
  an interior local minimum of $I_\lambda$ on $W^{1,2}(V)$.

## Main declarations

- `energyFunctional`, `energyFunctionalH1`
- `contDiff_energyFunctionalH1`, `fderiv_energyFunctionalH1_apply`,
  `fderiv_energyFunctionalH1_eq_zero_iff`
- `exists_localMin_reducedSolution`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2202.02525v2`):
- Section 3, `\eqref{ene}` (`main.tex:306-308`): `energyFunctional`, `energyFunctionalH1`
- Section 3, Lemma 3.5 (`\label{ji}`, `main.tex:311-339`): `exists_localMin_reducedSolution`
-/

@[expose] public section

open Finset Filter Topology

namespace Papers.arxiv_2202_02525

/-! ### 1. Variational Energy Functional $I_\lambda$ (`\eqref{ene}`) -/

section EnergyDefinition

/-- The variational energy functional (`\eqref{ene}`, `main.tex:306-308`)
$I_\lambda(v) = \int_V \left(\frac{1}{2}|\nabla v|^2 + \frac{\lambda}{6}(e^{u_0 + v} - 1)^6 +
  \frac{4\pi N}{\mathrm{Vol}(V)} v\right) d\mu$
on vertex functions `v : V → ℝ`. -/
noncomputable def energyFunctional {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) (μ : V → ℝ) (u₀ : V → ℝ) (N : ℕ) (lam : ℝ) (v : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * graphIntegral μ (fun x ↦ gradNorm G w μ v x ^ 2) +
    (lam / 6 : ℝ) * graphIntegral μ (fun x ↦ (Real.exp (u₀ x + v x) - 1) ^ 6) +
    (4 * Real.pi * N / graphVol μ) * graphIntegral μ v

/-- Definitional equality for `energyFunctional`. -/
theorem energyFunctional_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) (μ : V → ℝ) (u₀ : V → ℝ) (N : ℕ) (lam : ℝ) (v : V → ℝ) :
    energyFunctional G w μ u₀ N lam v =
      (1 / 2 : ℝ) * graphIntegral μ (fun x ↦ gradNorm G w μ v x ^ 2) +
        (lam / 6 : ℝ) * graphIntegral μ (fun x ↦ (Real.exp (u₀ x + v x) - 1) ^ 6) +
        (4 * Real.pi * N / graphVol μ) * graphIntegral μ v := rfl

/-- The variational energy functional $I_\lambda$ on the discrete Sobolev Hilbert space
`GraphSobolevSpace G w μ`. -/
noncomputable def energyFunctionalH1 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) (μ : V → ℝ) (u₀ : V → ℝ) (N : ℕ) (lam : ℝ)
    (v : GraphSobolevSpace G w μ) : ℝ :=
  energyFunctional G w μ u₀ N lam v.toFun

/-- Definitional equality for `energyFunctionalH1`. -/
theorem energyFunctionalH1_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) (μ : V → ℝ) (u₀ : V → ℝ) (N : ℕ) (lam : ℝ)
    (v : GraphSobolevSpace G w μ) :
    energyFunctionalH1 G w μ u₀ N lam v = energyFunctional G w μ u₀ N lam v.toFun := rfl

end EnergyDefinition

/-! ### 2. Smoothness and Fréchet Derivative of $I_\lambda$ -/

section SmoothnessAndFDeriv

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}

private noncomputable def evalLinearMap (G : SimpleGraph V) (w : V → V → ℝ) (μ : V → ℝ)
    (x : V) : GraphSobolevSpace G w μ →ₗ[ℝ] ℝ where
  toFun v := v.toFun x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma contDiff_eval [hG : Fact (IsPositiveWeightedGraph G w μ)] (x : V) :
    ContDiff ℝ 1 (fun v : GraphSobolevSpace G w μ ↦ v.toFun x) :=
  (evalLinearMap G w μ x).toContinuousLinearMap.contDiff.of_le le_top

/-- `energyFunctionalH1` is $C^1$ on `GraphSobolevSpace G w μ`. -/
theorem contDiff_energyFunctionalH1 [hG : Fact (IsPositiveWeightedGraph G w μ)]
    (u₀ : V → ℝ) (N : ℕ) (lam : ℝ) :
    ContDiff ℝ 1 (energyFunctionalH1 G w μ u₀ N lam) := by
  classical
  have hgrad : ContDiff ℝ 1 (fun v : GraphSobolevSpace G w μ ↦
      graphIntegral μ (fun x ↦ gradNorm G w μ v.toFun x ^ 2)) := by
    simp only [graphIntegral_def, gradNorm_sq hG.out, carreDuChamp_def, Finset.sum_filter]
    refine ContDiff.sum fun x _ ↦ contDiff_const.mul (contDiff_const.mul ?_)
    refine ContDiff.sum fun y _ ↦ ?_
    by_cases hadj : G.Adj x y
    · simp only [hadj]
      have hdiff : ContDiff ℝ 1 (fun v : GraphSobolevSpace G w μ ↦ v.toFun y - v.toFun x) :=
        (contDiff_eval y).sub (contDiff_eval x)
      exact (contDiff_const.mul hdiff).mul hdiff
    · simp [hadj, contDiff_const]
  have hnonlin : ContDiff ℝ 1
      (fun v : GraphSobolevSpace G w μ ↦
        graphIntegral μ (fun x ↦ (Real.exp (u₀ x + v.toFun x) - 1) ^ 6)) := by
    simp only [graphIntegral_def]
    refine ContDiff.sum fun x _ ↦ contDiff_const.mul ?_
    have hexp : ContDiff ℝ 1 (fun v : GraphSobolevSpace G w μ ↦ Real.exp (u₀ x + v.toFun x)) :=
      (contDiff_const.add (contDiff_eval x)).exp
    exact (hexp.sub contDiff_const).pow 6
  have hlin : ContDiff ℝ 1
      (fun v : GraphSobolevSpace G w μ ↦ graphIntegral μ v.toFun) := by
    simp only [graphIntegral_def]
    refine ContDiff.sum fun x _ ↦ contDiff_const.mul (contDiff_eval x)
  change ContDiff ℝ 1 (fun v : GraphSobolevSpace G w μ ↦
    (1 / 2 : ℝ) * graphIntegral μ (fun x ↦ gradNorm G w μ v.toFun x ^ 2) +
      (lam / 6 : ℝ) * graphIntegral μ (fun x ↦ (Real.exp (u₀ x + v.toFun x) - 1) ^ 6) +
      (4 * Real.pi * N / graphVol μ) * graphIntegral μ v.toFun)
  exact ((contDiff_const.mul hgrad).add (contDiff_const.mul hnonlin)).add
    (contDiff_const.mul hlin)

/-- Continuity of `energyFunctionalH1` on `GraphSobolevSpace G w μ`. -/
theorem continuous_energyFunctionalH1 [hG : Fact (IsPositiveWeightedGraph G w μ)]
    (u₀ : V → ℝ) (N : ℕ) (lam : ℝ) :
    Continuous (energyFunctionalH1 G w μ u₀ N lam) :=
  (contDiff_energyFunctionalH1 u₀ N lam).continuous

/-- Directional derivative of `energyFunctionalH1` along `v + t • φ` at `t = 0`. -/
theorem hasDerivAt_energyFunctionalH1_line (hG : IsPositiveWeightedGraph G w μ)
    (u₀ : V → ℝ) (N : ℕ) (lam : ℝ) (v φ : GraphSobolevSpace G w μ) :
    HasDerivAt (fun t : ℝ ↦ energyFunctionalH1 G w μ u₀ N lam (v + t • φ))
      (graphIntegral μ (carreDuChamp G w μ v.toFun φ.toFun) +
        lam * graphIntegral μ (fun x ↦ csNonlinearity (u₀ x + v.toFun x) * φ.toFun x) +
        (4 * Real.pi * N / graphVol μ) * graphIntegral μ φ.toFun) 0 := by
  have hgrad : HasDerivAt
      (fun t : ℝ ↦ (1 / 2 : ℝ) *
        graphIntegral μ (fun x ↦ gradNorm G w μ (v.toFun + t • φ.toFun) x ^ 2))
      (graphIntegral μ (carreDuChamp G w μ v.toFun φ.toFun)) 0 := by
    have heq : (fun t : ℝ ↦ (1 / 2 : ℝ) *
        graphIntegral μ (fun x ↦ gradNorm G w μ (v.toFun + t • φ.toFun) x ^ 2)) =
        fun t : ℝ ↦ (1 / 2 : ℝ) * graphIntegral μ (fun x ↦ gradNorm G w μ v.toFun x ^ 2) +
          graphIntegral μ (carreDuChamp G w μ v.toFun φ.toFun) * t +
          ((1 / 2 : ℝ) * graphIntegral μ (fun x ↦ gradNorm G w μ φ.toFun x ^ 2)) * t ^ 2 := by
      ext t
      simp only [gradNorm_sq hG]
      have hsymm : carreDuChamp G w μ (v.toFun + t • φ.toFun) (v.toFun + t • φ.toFun) =
          carreDuChamp G w μ v.toFun v.toFun + (2 * t) • carreDuChamp G w μ v.toFun φ.toFun +
            (t ^ 2) • carreDuChamp G w μ φ.toFun φ.toFun := by
        ext x
        have h1 : carreDuChamp G w μ (v.toFun + t • φ.toFun) (v.toFun + t • φ.toFun) x =
            carreDuChamp G w μ v.toFun (v.toFun + t • φ.toFun) x +
              t * carreDuChamp G w μ φ.toFun (v.toFun + t • φ.toFun) x := by
          rw [carreDuChamp_add_left, carreDuChamp_smul_left]; rfl
        have h2 : carreDuChamp G w μ v.toFun (v.toFun + t • φ.toFun) x =
            carreDuChamp G w μ v.toFun v.toFun x + t * carreDuChamp G w μ v.toFun φ.toFun x := by
          rw [carreDuChamp_symm, carreDuChamp_add_left, carreDuChamp_smul_left,
            carreDuChamp_symm G w μ φ.toFun v.toFun]
          rfl
        have h3 : carreDuChamp G w μ φ.toFun (v.toFun + t • φ.toFun) x =
            carreDuChamp G w μ v.toFun φ.toFun x + t * carreDuChamp G w μ φ.toFun φ.toFun x := by
          rw [carreDuChamp_symm, carreDuChamp_add_left, carreDuChamp_smul_left]
          rfl
        rw [h1, h2, h3]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hsymm, graphIntegral_add, graphIntegral_add, graphIntegral_smul, graphIntegral_smul]
      ring
    rw [heq]
    set c₀ : ℝ := (1 / 2 : ℝ) * graphIntegral μ (fun x ↦ gradNorm G w μ v.toFun x ^ 2)
    set c₁ : ℝ := graphIntegral μ (carreDuChamp G w μ v.toFun φ.toFun)
    set c₂ : ℝ := (1 / 2 : ℝ) * graphIntegral μ (fun x ↦ gradNorm G w μ φ.toFun x ^ 2)
    have hd1 : HasDerivAt (fun t : ℝ ↦ c₀ + c₁ * t) c₁ 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_mul c₁).const_add c₀).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun t : ℝ ↦ c₂ * t ^ 2) 0 0 :=
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul c₂).congr_deriv (by norm_num)
    exact (hd1.add hd2).congr_deriv (by ring)
  have hnonlin : HasDerivAt
      (fun t : ℝ ↦ (lam / 6 : ℝ) *
        graphIntegral μ (fun x ↦ (Real.exp (u₀ x + (v.toFun + t • φ.toFun) x) - 1) ^ 6))
      (lam * graphIntegral μ (fun x ↦ csNonlinearity (u₀ x + v.toFun x) * φ.toFun x)) 0 := by
    have hterm : ∀ x : V, HasDerivAt
        (fun t : ℝ ↦ μ x * (Real.exp (u₀ x + (v.toFun + t • φ.toFun) x) - 1) ^ 6)
        (6 * (μ x * (csNonlinearity (u₀ x + v.toFun x) * φ.toFun x))) 0 := by
      intro x
      have harg : HasDerivAt (fun t : ℝ ↦ u₀ x + (v.toFun x + t * φ.toFun x)) (φ.toFun x) 0 :=
        ((((hasDerivAt_id (0 : ℝ)).mul_const (φ.toFun x)).const_add (v.toFun x)).const_add
          (u₀ x)).congr_deriv (by ring)
      have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (u₀ x + (v.toFun x + t * φ.toFun x)))
          (Real.exp (u₀ x + (v.toFun x + 0 * φ.toFun x)) * φ.toFun x) 0 :=
        (Real.hasDerivAt_exp _).comp 0 harg
      have hsub : HasDerivAt (fun t : ℝ ↦ Real.exp (u₀ x + (v.toFun x + t * φ.toFun x)) - 1)
          (Real.exp (u₀ x + (v.toFun x + 0 * φ.toFun x)) * φ.toFun x) 0 :=
        hexp.sub_const 1
      have hpow : HasDerivAt
          (fun t : ℝ ↦ (Real.exp (u₀ x + (v.toFun + t • φ.toFun) x) - 1) ^ 6)
          ((6 : ℕ) * (Real.exp (u₀ x + v.toFun x) - 1) ^ 5 *
            (Real.exp (u₀ x + v.toFun x) * φ.toFun x)) 0 := by
        have hp := hsub.pow 6
        have hfun : ((fun t : ℝ ↦ Real.exp (u₀ x + (v.toFun x + t * φ.toFun x)) - 1) ^ 6) =
            (fun t : ℝ ↦ (Real.exp (u₀ x + (v.toFun + t • φ.toFun) x) - 1) ^ 6) := by
          ext t; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hfun] at hp
        exact hp.congr_deriv (by simp)
      refine (hpow.const_mul (μ x)).congr_deriv ?_
      rw [csNonlinearity_def]
      norm_num
      ring
    have hsum : HasDerivAt
        (fun t : ℝ ↦ ∑ x : V, μ x * (Real.exp (u₀ x + (v.toFun + t • φ.toFun) x) - 1) ^ 6)
        (∑ x : V, 6 * (μ x * (csNonlinearity (u₀ x + v.toFun x) * φ.toFun x))) 0 := by
      have hs := HasDerivAt.sum fun x (_ : x ∈ Finset.univ) ↦ hterm x
      have hfun : (∑ x : V, fun t : ℝ ↦
          μ x * (Real.exp (u₀ x + (v.toFun + t • φ.toFun) x) - 1) ^ 6) =
          fun t : ℝ ↦ ∑ x : V, μ x * (Real.exp (u₀ x + (v.toFun + t • φ.toFun) x) - 1) ^ 6 := by
        ext t; simp [Finset.sum_apply]
      rwa [hfun] at hs
    refine (hsum.const_mul (lam / 6 : ℝ)).congr_deriv ?_
    simp only [graphIntegral_def, ← Finset.mul_sum]
    ring
  have hlin : HasDerivAt
      (fun t : ℝ ↦ (4 * Real.pi * N / graphVol μ) * graphIntegral μ (v.toFun + t • φ.toFun))
      ((4 * Real.pi * N / graphVol μ) * graphIntegral μ φ.toFun) 0 := by
    have heq : (fun t : ℝ ↦
        (4 * Real.pi * N / graphVol μ) * graphIntegral μ (v.toFun + t • φ.toFun)) =
        fun t : ℝ ↦ (4 * Real.pi * N / graphVol μ) * graphIntegral μ v.toFun +
          ((4 * Real.pi * N / graphVol μ) * graphIntegral μ φ.toFun) * t := by
      ext t
      rw [graphIntegral_add, graphIntegral_smul]
      ring
    rw [heq]
    set a₀ : ℝ := (4 * Real.pi * N / graphVol μ) * graphIntegral μ v.toFun
    set a₁ : ℝ := (4 * Real.pi * N / graphVol μ) * graphIntegral μ φ.toFun
    exact (((hasDerivAt_id (0 : ℝ)).const_mul a₁).const_add a₀).congr_deriv (by ring)
  change HasDerivAt (fun t : ℝ ↦
    (1 / 2 : ℝ) * graphIntegral μ (fun x ↦ gradNorm G w μ (v.toFun + t • φ.toFun) x ^ 2) +
      (lam / 6 : ℝ) *
        graphIntegral μ (fun x ↦ (Real.exp (u₀ x + (v.toFun + t • φ.toFun) x) - 1) ^ 6) +
      (4 * Real.pi * N / graphVol μ) * graphIntegral μ (v.toFun + t • φ.toFun)) _ 0
  exact (hgrad.add hnonlin).add hlin

/-- Fréchet derivative formula for `energyFunctionalH1` on `GraphSobolevSpace G w μ`. -/
theorem fderiv_energyFunctionalH1_apply [hG : Fact (IsPositiveWeightedGraph G w μ)]
    (u₀ : V → ℝ) (N : ℕ) (lam : ℝ) (v φ : GraphSobolevSpace G w μ) :
    fderiv ℝ (energyFunctionalH1 G w μ u₀ N lam) v φ =
      graphIntegral μ (carreDuChamp G w μ v.toFun φ.toFun) +
        lam * graphIntegral μ (fun x ↦ csNonlinearity (u₀ x + v.toFun x) * φ.toFun x) +
        (4 * Real.pi * N / graphVol μ) * graphIntegral μ φ.toFun := by
  have hd_fderiv : HasDerivAt (fun t : ℝ ↦ energyFunctionalH1 G w μ u₀ N lam (v + t • φ))
      (fderiv ℝ (energyFunctionalH1 G w μ u₀ N lam) v φ) 0 := by
    have hdiff : DifferentiableAt ℝ (energyFunctionalH1 G w μ u₀ N lam) (v + (0 : ℝ) • φ) :=
      ((contDiff_energyFunctionalH1 u₀ N lam).differentiable one_ne_zero).differentiableAt
    have hline : HasDerivAt (fun t : ℝ ↦ v + t • φ) φ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const φ).const_add v
    convert hdiff.hasFDerivAt.comp_hasDerivAt 0 hline <;> simp
  exact hd_fderiv.unique (hasDerivAt_energyFunctionalH1_line hG.out u₀ N lam v φ)

/-- Integration-by-parts form of the Fréchet derivative of `energyFunctionalH1`:
$I'_\lambda(v)(\varphi) = \int_V \left(-\Delta v + \lambda F(u_0 + v) +
  \frac{4\pi N}{\mathrm{Vol}(V)}\right) \varphi\,d\mu$. -/
theorem fderiv_energyFunctionalH1_apply_eq_residual [hG : Fact (IsPositiveWeightedGraph G w μ)]
    (u₀ : V → ℝ) (N : ℕ) (lam : ℝ) (v φ : GraphSobolevSpace G w μ) :
    fderiv ℝ (energyFunctionalH1 G w μ u₀ N lam) v φ =
      graphIntegral μ (fun x ↦
        (-graphLaplacian G w μ v.toFun x + lam * csNonlinearity (u₀ x + v.toFun x) +
          4 * Real.pi * N / graphVol μ) * φ.toFun x) := by
  rw [fderiv_energyFunctionalH1_apply,
    graphIntegral_carreDuChamp_eq_neg_graphIntegral_laplacian_mul hG.out]
  simp only [graphIntegral_def, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ by ring

/-- Critical points of `energyFunctionalH1` coincide with solutions of `\eqref{6}`. -/
theorem fderiv_energyFunctionalH1_eq_zero_iff [hG : Fact (IsPositiveWeightedGraph G w μ)]
    (u₀ : V → ℝ) (N : ℕ) (lam : ℝ) (v : GraphSobolevSpace G w μ) :
    fderiv ℝ (energyFunctionalH1 G w μ u₀ N lam) v = 0 ↔
      IsReducedChernSimonsSolution G w μ u₀ N lam v.toFun := by
  constructor
  · intro hcrit
    let res : V → ℝ := fun x ↦
      -graphLaplacian G w μ v.toFun x + lam * csNonlinearity (u₀ x + v.toFun x) +
        4 * Real.pi * N / graphVol μ
    have h0 : fderiv ℝ (energyFunctionalH1 G w μ u₀ N lam) v ⟨res⟩ = 0 := by
      rw [hcrit]
      rfl
    rw [fderiv_energyFunctionalH1_apply_eq_residual] at h0
    have hsq : graphIntegral μ (fun x ↦ res x ^ 2) = 0 := by
      simpa [res, sq] using h0
    intro x
    have hres0 : res x = 0 := by
      have hle : μ x * res x ^ 2 ≤ graphIntegral μ (fun z ↦ res z ^ 2) := by
        rw [graphIntegral_def]
        exact Finset.single_le_sum (fun z _ ↦ mul_nonneg (hG.out.2.2.2 z).le (sq_nonneg _))
          (Finset.mem_univ x)
      have hnonneg : 0 ≤ μ x * res x ^ 2 := mul_nonneg (hG.out.2.2.2 x).le (sq_nonneg _)
      have hmul0 : μ x * res x ^ 2 = 0 := by linarith
      rcases mul_eq_zero.mp hmul0 with hμx | hx0
      · exact absurd hμx (hG.out.2.2.2 x).ne'
      · exact sq_eq_zero_iff.mp hx0
    dsimp only [res] at hres0
    rw [csNonlinearity_def] at hres0
    linarith
  · intro hsol
    ext φ
    rw [fderiv_energyFunctionalH1_apply_eq_residual]
    simp only [graphIntegral_def, zero_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hx := hsol x
    rw [hx, csNonlinearity_def]
    ring

end SmoothnessAndFDeriv

/-! ### 3. Local Minimum Solution for $\lambda > \hat{\lambda}$ (Lemma 3.5, `\label{ji}`) -/

section LocalMinSolution

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}

/-- **Lemma 3.5 (`\label{ji}`, `main.tex:311-339`) — Local Minimum Solution for
$\lambda > \hat{\lambda}$.**
If $\lambda > \hat{\lambda}$ (`criticalLambda G w μ p`), then there exists a solution $v_\lambda$
of `\eqref{6}` which is an interior local minimum of $I_\lambda$ on `GraphSobolevSpace G w μ`. -/
theorem exists_localMin_reducedSolution [hG : Fact (IsPositiveWeightedGraph G w μ)]
    {N : ℕ} (hN : 0 < N) (p : Fin N → V) {u₀ : V → ℝ}
    (hu₀ : ∀ x : V, graphLaplacian G w μ u₀ x =
      -(4 * Real.pi * N / graphVol μ) + 4 * Real.pi * ∑ s : Fin N, diracMass μ (p s) x)
    {lam : ℝ} (hlam_gt : criticalLambda G w μ p < lam) :
    ∃ v_lam : GraphSobolevSpace G w μ,
      IsReducedChernSimonsSolution G w μ u₀ N lam v_lam.toFun ∧
      ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ z : GraphSobolevSpace G w μ,
        ‖z - v_lam‖ ≤ ρ₀ →
          energyFunctionalH1 G w μ u₀ N lam v_lam ≤ energyFunctionalH1 G w μ u₀ N lam z := by
  have : Nonempty V := hG.out.1.nonempty
  obtain ⟨hcrit_ge, ⟨U, hU_sol, hU_neg⟩, _, _⟩ := exists_critical_lambda hG.out hN p hu₀
  have hvol_pos : 0 < graphVol μ := graphVol_pos hG.out
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h4piN_pos : 0 < 4 * Real.pi * N := by positivity
  have hcrit_pos : 0 < criticalLambda G w μ p := by
    have hlb : 0 < criticalLowerBound μ N := by rw [criticalLowerBound_def]; positivity
    exact hlb.trans_le hcrit_ge
  have hlam_pos : 0 < lam := hcrit_pos.trans hlam_gt
  let A : Set (GraphSobolevSpace G w μ) := {v | ∀ x : V, U x ≤ v.toFun x}
  have hA_closed : IsClosed A := by
    have heq : A = ⋂ x : V, {v : GraphSobolevSpace G w μ | U x ≤ v.toFun x} := by
      ext v; simp [A]
    rw [heq]
    refine isClosed_iInter fun x ↦ ?_
    exact isClosed_le continuous_const (contDiff_eval x).continuous
  let vU : GraphSobolevSpace G w μ := ⟨U⟩
  have hvU_mem : vU ∈ A := fun _ ↦ le_rfl
  let M₀ : ℝ := energyFunctionalH1 G w μ u₀ N lam vU
  let S_sub : Set (GraphSobolevSpace G w μ) :=
    A ∩ {v | energyFunctionalH1 G w μ u₀ N lam v ≤ M₀}
  have hS_closed : IsClosed S_sub :=
    hA_closed.inter (isClosed_le (continuous_energyFunctionalH1 u₀ N lam) continuous_const)
  have hS_ne : S_sub.Nonempty :=
    ⟨vU, hvU_mem, show energyFunctionalH1 G w μ u₀ N lam vU ≤ M₀ from le_rfl⟩
  -- Coercivity bound on A to show S_sub is bounded hence compact
  obtain ⟨Cp, hCp_pos, hpoin⟩ := poincare_inequality hG.out
  let cU : ℝ := graphIntegral μ U / graphVol μ
  have hS_bdd : Bornology.IsBounded S_sub := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : GraphSobolevSpace G w μ)]
    let R_c : ℝ := max (|cU|) (|M₀| / (4 * Real.pi * N)) + 1
    let R_grad : ℝ := 2 * (|M₀| + 4 * Real.pi * N * R_c) + 1
    let R_tot : ℝ := Real.sqrt ((1 + Cp) * R_grad + R_c ^ 2 * graphVol μ) + 1
    refine ⟨R_tot, fun v ⟨hvA, hvM⟩ ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, GraphSobolevSpace.norm_eq_sobolevNorm,
      sobolevNorm_def]
    let c : ℝ := graphIntegral μ v.toFun / graphVol μ
    let v' : V → ℝ := fun x ↦ v.toFun x - c
    have hc_ge : cU ≤ c := by
      dsimp only [cU, c]
      refine div_le_div_of_nonneg_right ?_ hvol_pos.le
      exact Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hvA x) (hG.out.2.2.2 x).le
    have hv'_int0 : graphIntegral μ v' = 0 := by
      have h1 : v' = v.toFun - fun _ ↦ c := rfl
      rw [h1, graphIntegral_sub, graphIntegral_const]
      dsimp only [c]
      rw [div_mul_cancel₀ _ hvol_pos.ne', sub_self]
    have hgrad_eq : graphIntegral μ (fun x ↦ gradNorm G w μ v.toFun x ^ 2) =
        graphIntegral μ (fun x ↦ gradNorm G w μ v' x ^ 2) := by
      classical
      simp only [graphIntegral_def, gradNorm_sq hG.out, carreDuChamp_def, Finset.sum_filter,
        decide_eq_true_eq]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hsum :
          (∑ y : V, if G.Adj x y then
              w x y * (v.toFun y - v.toFun x) * (v.toFun y - v.toFun x) else 0) =
            ∑ y : V, if G.Adj x y then w x y * (v' y - v' x) * (v' y - v' x) else 0 := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hadj : G.Adj x y
        · simp only [hadj, ↓reduceIte, v']
          ring
        · simp [hadj]
      rw [hsum]
    have hnonlin_nn : 0 ≤ (lam / 6 : ℝ) *
        graphIntegral μ (fun x ↦ (Real.exp (u₀ x + v.toFun x) - 1) ^ 6) :=
      mul_nonneg (by positivity)
        (graphIntegral_nonneg hG.out fun _ ↦ (even_two.mul_right 3).pow_nonneg _)
    have hgrad_nn : 0 ≤ graphIntegral μ (fun x ↦ gradNorm G w μ v.toFun x ^ 2) :=
      graphIntegral_nonneg hG.out fun _ ↦ sq_nonneg _
    have hlin_eq : (4 * Real.pi * N / graphVol μ) * graphIntegral μ v.toFun =
        4 * Real.pi * N * c := by
      dsimp only [c]
      field_simp
    have hE_ge : (1 / 2 : ℝ) * graphIntegral μ (fun x ↦ gradNorm G w μ v.toFun x ^ 2) +
        4 * Real.pi * N * c ≤ M₀ := by
      have h1 : energyFunctionalH1 G w μ u₀ N lam v ≤ M₀ := hvM
      rw [energyFunctionalH1_def, energyFunctional_def, hlin_eq] at h1
      linarith
    have hc_le : c ≤ M₀ / (4 * Real.pi * N) := by
      rw [le_div_iff₀' h4piN_pos]
      linarith
    have hc_abs : |c| ≤ R_c := by
      rw [abs_le]
      have h1 : -R_c ≤ cU := by
        have := neg_abs_le cU
        have := le_max_left (|cU|) (|M₀| / (4 * Real.pi * N))
        linarith
      have h2 : M₀ / (4 * Real.pi * N) ≤ R_c := by
        have hdiv : M₀ / (4 * Real.pi * N) ≤ |M₀| / (4 * Real.pi * N) :=
          div_le_div_of_nonneg_right (le_abs_self M₀) h4piN_pos.le
        have := le_max_right (|cU|) (|M₀| / (4 * Real.pi * N))
        linarith
      constructor <;> linarith
    have hgrad_le : graphIntegral μ (fun x ↦ gradNorm G w μ v.toFun x ^ 2) ≤ R_grad := by
      have hc_low : -R_c ≤ c := (abs_le.mp hc_abs).1
      have hmul_low : -(4 * Real.pi * N * R_c) ≤ 4 * Real.pi * N * c := by nlinarith
      have hM0_le : M₀ ≤ |M₀| := le_abs_self M₀
      dsimp only [R_grad]
      linarith
    have hv_sq : graphIntegral μ (fun x ↦ v.toFun x ^ 2) =
        graphIntegral μ (fun x ↦ v' x ^ 2) + c ^ 2 * graphVol μ := by
      have h1 : graphIntegral μ (fun x ↦ v.toFun x ^ 2) =
          graphIntegral μ (fun x ↦ v' x ^ 2 + 2 * c * v' x + c ^ 2) := by
        simp only [graphIntegral_def]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        dsimp only [v']
        ring
      have h2 : graphIntegral μ (fun x ↦ v' x ^ 2 + 2 * c * v' x + c ^ 2) =
          graphIntegral μ (fun x ↦ v' x ^ 2) + (2 * c) * graphIntegral μ v' +
            graphIntegral μ (fun _ ↦ c ^ 2) := by
        simp only [graphIntegral_def, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      rw [h1, h2, hv'_int0, graphIntegral_const]
      ring
    have hv'_sq : graphIntegral μ (fun x ↦ v' x ^ 2) ≤ Cp * R_grad :=
      (hpoin v' hv'_int0).trans (mul_le_mul_of_nonneg_left (hgrad_eq ▸ hgrad_le) hCp_pos.le)
    have hc_sq : c ^ 2 ≤ R_c ^ 2 := by
      nlinarith [abs_nonneg c, (abs_le.mp hc_abs).1, (abs_le.mp hc_abs).2]
    have htot_le : graphIntegral μ (fun x ↦ gradNorm G w μ v.toFun x ^ 2 + v.toFun x ^ 2) ≤
        (1 + Cp) * R_grad + R_c ^ 2 * graphVol μ := by
      have hsplit : graphIntegral μ (fun x ↦ gradNorm G w μ v.toFun x ^ 2 + v.toFun x ^ 2) =
          graphIntegral μ (fun x ↦ gradNorm G w μ v.toFun x ^ 2) +
            graphIntegral μ (fun x ↦ v.toFun x ^ 2) := by
        simp only [graphIntegral_def, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hsplit, hv_sq]
      nlinarith [hvol_pos.le]
    have hsqrt : Real.sqrt (graphIntegral μ
        (fun x ↦ gradNorm G w μ v.toFun x ^ 2 + v.toFun x ^ 2)) ≤
        Real.sqrt ((1 + Cp) * R_grad + R_c ^ 2 * graphVol μ) :=
      Real.sqrt_le_sqrt htot_le
    dsimp only [R_tot]
    linarith
  have hS_comp : IsCompact S_sub := by
    obtain ⟨R, hR⟩ :=
      (Metric.isBounded_iff_subset_closedBall (0 : GraphSobolevSpace G w μ)).mp hS_bdd
    exact (isCompact_closedBall (0 : GraphSobolevSpace G w μ) R).of_isClosed_subset hS_closed hR
  obtain ⟨v_lam, hv_sub_mem, hv_sub_min⟩ :=
    hS_comp.exists_isMinOn hS_ne (continuous_energyFunctionalH1 u₀ N lam).continuousOn
  have hv_min_A : ∀ z ∈ A,
      energyFunctionalH1 G w μ u₀ N lam v_lam ≤ energyFunctionalH1 G w μ u₀ N lam z := by
    intro z hzA
    by_cases hzM : energyFunctionalH1 G w μ u₀ N lam z ≤ M₀
    · exact hv_sub_min ⟨hzA, hzM⟩
    · push Not at hzM
      exact hv_sub_mem.2.trans hzM.le
  -- First-variation inequality for nonnegative test directions: Δ v_lam ≤ λ F(u₀ + v_lam) + 4πN/Vol
  have hvar_ineq : ∀ x : V,
      graphLaplacian G w μ v_lam.toFun x ≤
        lam * csNonlinearity (u₀ x + v_lam.toFun x) + 4 * Real.pi * N / graphVol μ := by
    intro x
    classical
    let ex : GraphSobolevSpace G w μ := ⟨fun y ↦ if y = x then 1 else 0⟩
    have hex_nonneg : ∀ y : V, 0 ≤ ex.toFun y := by
      intro y; dsimp [ex]; split_ifs <;> norm_num
    have hline_min : ∀ t : ℝ, 0 ≤ t →
        energyFunctionalH1 G w μ u₀ N lam v_lam ≤
          energyFunctionalH1 G w μ u₀ N lam (v_lam + t • ex) := by
      intro t ht
      refine hv_min_A (v_lam + t • ex) fun y ↦ ?_
      simp only [GraphSobolevSpace.add_toFun, GraphSobolevSpace.smul_toFun, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      linarith [hv_sub_mem.1 y, mul_nonneg ht (hex_nonneg y)]
    have hd : HasDerivAt (fun t : ℝ ↦ energyFunctionalH1 G w μ u₀ N lam (v_lam + t • ex))
        (fderiv ℝ (energyFunctionalH1 G w μ u₀ N lam) v_lam ex) 0 := by
      have hdiff : DifferentiableAt ℝ (energyFunctionalH1 G w μ u₀ N lam) (v_lam + (0 : ℝ) • ex) :=
        ((contDiff_energyFunctionalH1 u₀ N lam).differentiable one_ne_zero).differentiableAt
      have hline : HasDerivAt (fun t : ℝ ↦ v_lam + t • ex) ex 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ex).const_add v_lam
      convert hdiff.hasFDerivAt.comp_hasDerivAt 0 hline <;> simp
    have hd_nonneg : 0 ≤ fderiv ℝ (energyFunctionalH1 G w μ u₀ N lam) v_lam ex := by
      by_contra hneg
      push Not at hneg
      have hlt : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          energyFunctionalH1 G w μ u₀ N lam (v_lam + t • ex) <
            energyFunctionalH1 G w μ u₀ N lam v_lam := by
        have h1 := (hasDerivAt_iff_tendsto_slope.mp hd).eventually (gt_mem_nhds hneg)
        have h2 := h1.filter_mono (nhdsWithin_mono 0 fun t (ht : t ∈ Set.Ioi 0) ↦ ne_of_gt ht)
        filter_upwards [h2, self_mem_nhdsWithin] with t ht ht_pos
        rw [slope_def_field, zero_smul, add_zero, sub_zero, div_lt_iff₀ ht_pos] at ht
        linarith
      obtain ⟨t, ht_lt, ht_pos⟩ := (hlt.and self_mem_nhdsWithin).exists
      linarith [hline_min t ht_pos.le]
    rw [fderiv_energyFunctionalH1_apply_eq_residual] at hd_nonneg
    have hsum_eval : graphIntegral μ (fun y ↦
        (-graphLaplacian G w μ v_lam.toFun y + lam * csNonlinearity (u₀ y + v_lam.toFun y) +
          4 * Real.pi * N / graphVol μ) * ex.toFun y) =
        μ x * (-graphLaplacian G w μ v_lam.toFun x + lam * csNonlinearity (u₀ x + v_lam.toFun x) +
          4 * Real.pi * N / graphVol μ) := by
      simp [graphIntegral_def, ex]
    rw [hsum_eval] at hd_nonneg
    have hres_nonneg : 0 ≤ -graphLaplacian G w μ v_lam.toFun x +
        lam * csNonlinearity (u₀ x + v_lam.toFun x) + 4 * Real.pi * N / graphVol μ :=
      nonneg_of_mul_nonneg_right hd_nonneg (hG.out.2.2.2 x)
    linarith
  -- Strict inequality U < v_lam everywhere on V
  have hv_strict : ∀ x : V, U x < v_lam.toFun x := by
    intro x
    by_contra hle
    push Not at hle
    have heq_x : v_lam.toFun x = U x := le_antisymm hle (hv_sub_mem.1 x)
    have hmax_x : ∀ y : V, (U - v_lam.toFun) y ≤ (U - v_lam.toFun) x := by
      intro y
      simp only [Pi.sub_apply, heq_x, sub_self]
      linarith [hv_sub_mem.1 y]
    have hlap_nonpos : graphLaplacian G w μ (U - v_lam.toFun) x ≤ 0 :=
      graphLaplacian_nonpos_of_isMax hG.out hmax_x
    rw [graphLaplacian_sub, Pi.sub_apply] at hlap_nonpos
    have hU_x := hU_sol x
    rw [mul_assoc, ← csNonlinearity_def] at hU_x
    have hv_x := hvar_ineq x
    rw [heq_x] at hv_x
    have hF_neg : csNonlinearity (u₀ x + U x) < 0 := csNonlinearity_neg_of_neg (hU_neg x)
    have hstrict_mul : lam * csNonlinearity (u₀ x + U x) <
        criticalLambda G w μ p * csNonlinearity (u₀ x + U x) :=
      mul_lt_mul_of_neg_right hlam_gt hF_neg
    linarith
  -- Open neighborhood of v_lam inside A
  let O : Set (GraphSobolevSpace G w μ) :=
    ⋂ x : V, {w : GraphSobolevSpace G w μ | U x < w.toFun x}
  have hO_open : IsOpen O :=
    isOpen_iInter_of_finite fun x ↦ isOpen_lt continuous_const (contDiff_eval x).continuous
  have hv_mem_O : v_lam ∈ O := by
    simp only [O, Set.mem_iInter, Set.mem_ofPred_eq]
    exact hv_strict
  have hO_sub_A : O ⊆ A := by
    intro w hw x
    simp only [O, Set.mem_iInter, Set.mem_ofPred_eq] at hw
    exact (hw x).le
  obtain ⟨ρ₁, hρ₁_pos, hball_sub⟩ := Metric.isOpen_iff.mp hO_open v_lam hv_mem_O
  let ρ₀ : ℝ := ρ₁ / 2
  have hρ₀_pos : 0 < ρ₀ := half_pos hρ₁_pos
  have hloc_min : ∀ z : GraphSobolevSpace G w μ,
      ‖z - v_lam‖ ≤ ρ₀ →
        energyFunctionalH1 G w μ u₀ N lam v_lam ≤ energyFunctionalH1 G w μ u₀ N lam z := by
    intro z hz
    refine hv_min_A z (hO_sub_A (hball_sub ?_))
    rw [Metric.mem_ball, dist_eq_norm]
    dsimp only [ρ₀] at hz
    linarith
  have his_loc_min : IsLocalMin (energyFunctionalH1 G w μ u₀ N lam) v_lam := by
    change ∀ᶠ z in 𝓝 v_lam, energyFunctionalH1 G w μ u₀ N lam v_lam ≤
      energyFunctionalH1 G w μ u₀ N lam z
    refine Filter.mem_of_superset (Metric.closedBall_mem_nhds v_lam hρ₀_pos) fun z hz ↦ ?_
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    exact hloc_min z hz
  have hfderiv0 : fderiv ℝ (energyFunctionalH1 G w μ u₀ N lam) v_lam = 0 :=
    his_loc_min.hasFDerivAt_eq_zero
      (((contDiff_energyFunctionalH1 u₀ N lam).differentiable
        one_ne_zero).differentiableAt.hasFDerivAt)
  exact ⟨v_lam, (fderiv_energyFunctionalH1_eq_zero_iff u₀ N lam v_lam).mp hfderiv0, ρ₀, hρ₀_pos,
    hloc_min⟩

end LocalMinSolution

end Papers.arxiv_2202_02525
