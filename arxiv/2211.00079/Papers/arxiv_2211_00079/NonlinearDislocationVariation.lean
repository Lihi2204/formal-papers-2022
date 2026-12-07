module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amit Acharya, "A dual variational principle for nonlinear dislocation dynamics",
arXiv:2211.00079 (2022-10-27), https://arxiv.org/abs/2211.00079. Original paper copyright
(c) 2022 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2211_00079.NonlinearDislocation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Dual Variational Principle for Nonlinear Dislocation Mechanics: First Variation & Instantiation

This module formalizes the first variation $\delta S_H$ (`\eqref{eq:var_SH}`) of the reduced dual
action for finite-deformation dislocation dynamics, the envelope first-variation theorem,
Euler--Lagrange recovery of the nonlinear dislocation PDE system, and concrete quadratic-potential
inversion and unit-ball non-vacuity instantiation.

## Main declarations

* `nonlinearDislocFirstVariation`, `hasDerivAt_nonlinearDislocDualAction`,
  `nonlinearDislocFirstVariation_eq_integral_residual_pairing`,
  `isNonlinearDislocationSolution_of_stationary_dualAction`,
  `isNonlinearDislocationSolution_of_deriv_dualAction_eq_zero`: first variation and recovery.
* `quadraticDislocPotential`, `quadraticDislocW`, `quadraticDislocRho`, `quadraticDislocV`,
  `quadraticDislocAlpha`, `isNonlinearDislocStationary_quadratic_of_A_gradA_gradLam_eq_zero`,
  `quadratic_ball3_dual_instantiation`: quadratic inversion and unit-ball instantiation.

## Source correspondence

* `Dislocations_dual.tex` (`arXiv:2211.00079v4`), Section 3
  (`\label{sec:dual_finite_disloc}`, lines 153–223):
  - `\label{eq:var_SH}` (lines 163–171): `nonlinearDislocFirstVariation`,
    `hasDerivAt_nonlinearDislocDualAction`,
    `nonlinearDislocFirstVariation_eq_integral_residual_pairing`,
    `isNonlinearDislocationSolution_of_stationary_dualAction`,
    `isNonlinearDislocationSolution_of_deriv_dualAction_eq_zero`.
  - Quadratic $H$ solvability (line 211): `quadraticDislocPotential`, `quadraticDislocW`,
    `quadraticDislocRho`, `quadraticDislocV`, `quadraticDislocAlpha`,
    `isNonlinearDislocStationary_quadratic_of_A_gradA_gradLam_eq_zero`,
    `quadratic_ball3_dual_instantiation`.

## Formalization Notes

* Display symbol typo in `Dislocations_dual.tex`
  (`arXiv:2211.00079v4`, Section 3, line 167): the third integrand term
  prints `r_{rkj}` in place of `e_{rkj}` appearing in $\widehat{S}_H$ (line 140) and
  `\label{eq:invert}` (lines 181, 183); `nonlinearDislocFirstVariation` uses `leviCivita r k j`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace Papers.arxiv_2211_00079

/-! ### First Variation `\eqref{eq:var_SH}` and Euler--Lagrange Recovery -/

section FirstVariationAndEulerLagrange

private lemma integrableOn_sum1 {S : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {f : Fin 3 → EuclideanSpace ℝ (Fin 3) × ℝ → ℝ} (hf : ∀ i, IntegrableOn (f i) S volume) :
    IntegrableOn (fun p ↦ ∑ i : Fin 3, f i p) S volume := by
  simp only [Fin.sum_univ_three]; exact ((hf 0).add (hf 1)).add (hf 2)

private lemma integrableOn_sum2 {S : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {f : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    (hf : ∀ i j, IntegrableOn (f i j) S volume) :
    IntegrableOn (fun p ↦ ∑ i : Fin 3, ∑ j : Fin 3, f i j p) S volume :=
  integrableOn_sum1 fun i ↦ integrableOn_sum1 fun j ↦ hf i j

private lemma integrableOn_sum3 {S : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {f : Fin 3 → Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    (hf : ∀ i j k, IntegrableOn (f i j k) S volume) :
    IntegrableOn (fun p ↦ ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, f i j k p) S volume :=
  integrableOn_sum2 fun i j ↦ integrableOn_sum1 fun k ↦ hf i j k

private lemma integrableOn_sum4 {S : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    (hf : ∀ i j r s, IntegrableOn (f i j r s) S volume) :
    IntegrableOn (fun p ↦ ∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3, f i j r s p)
      S volume :=
  integrableOn_sum2 fun i j ↦ integrableOn_sum2 fun r s ↦ hf i j r s

private lemma integral_sum1_eq_zero {S : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {f : Fin 3 → EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    (hi : ∀ i, IntegrableOn (f i) S volume) (hz : ∀ i, (∫ p in S, f i p) = 0) :
    (∫ p in S, ∑ i : Fin 3, f i p) = 0 := by
  simp only [Fin.sum_univ_three]
  have h01 : IntegrableOn (fun p ↦ f 0 p + f 1 p) S volume := (hi 0).add (hi 1)
  rw [integral_add h01 (hi 2), integral_add (hi 0) (hi 1), hz 0, hz 1, hz 2]; ring

private lemma integral_sum2_eq_zero {S : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {f : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    (hi : ∀ i j, IntegrableOn (f i j) S volume) (hz : ∀ i j, (∫ p in S, f i j p) = 0) :
    (∫ p in S, ∑ i : Fin 3, ∑ j : Fin 3, f i j p) = 0 :=
  integral_sum1_eq_zero (fun i ↦ integrableOn_sum1 fun j ↦ hi i j)
    fun i ↦ integral_sum1_eq_zero (fun j ↦ hi i j) fun j ↦ hz i j

private lemma integral_sum3_eq_zero {S : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {f : Fin 3 → Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    (hi : ∀ i j k, IntegrableOn (f i j k) S volume) (hz : ∀ i j k, (∫ p in S, f i j k p) = 0) :
    (∫ p in S, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, f i j k p) = 0 :=
  integral_sum2_eq_zero (fun i j ↦ integrableOn_sum1 fun k ↦ hi i j k)
    fun i j ↦ integral_sum1_eq_zero (fun k ↦ hi i j k) fun k ↦ hz i j k

private lemma integral_sum4_eq_zero {S : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
    {f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    (hi : ∀ i j r s, IntegrableOn (f i j r s) S volume)
    (hz : ∀ i j r s, (∫ p in S, f i j r s p) = 0) :
    (∫ p in S, ∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3, f i j r s p) = 0 :=
  integral_sum2_eq_zero (fun i j ↦ integrableOn_sum2 fun r s ↦ hi i j r s)
    fun i j ↦ integral_sum2_eq_zero (fun r s ↦ hi i j r s) fun r s ↦ hz i j r s

/-- First variation $\delta S_H$ of the dual action along variation fields
$\delta D = (\delta A, \delta \theta, \delta \lambda, \delta B)$. -/
def nonlinearDislocFirstVariation (ψ' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (V : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (T : ℝ)
    (W α δA δB : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ)
    (ρ δθ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ)
    (v δlam : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ) : ℝ :=
  ∫ p in Ω ×ˢ Ioo 0 T,
    nonlinearDislocDualPairing ψ' V
      (fun i j ↦ timePartial (fun q ↦ δA q i j) p) (δA p) (δB p) (W p) (α p)
      (fun j i l ↦ spacePartial j (fun q ↦ δA q i l) p)
      (fun r i j ↦ spacePartial r (fun q ↦ δB q i j) p)
      (timePartial δθ p) (ρ p) (fun k ↦ spacePartial k δθ p)
      (fun i ↦ timePartial (fun q ↦ δlam q i) p) (v p)
      (fun j i ↦ spacePartial j (fun q ↦ δlam q i) p)

theorem nonlinearDislocFirstVariation_def (ψ' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (V : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (T : ℝ) :
    nonlinearDislocFirstVariation ψ' V Ω T =
      fun W α δA δB ρ δθ v δlam ↦
        nonlinearDislocFirstVariation ψ' V Ω T W α δA δB ρ δθ v δlam := by rfl

@[simp, grind =] theorem nonlinearDislocFirstVariation_apply
    (ψ' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (V : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (T : ℝ)
    (W α δA δB : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ)
    (ρ δθ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ)
    (v δlam : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ) :
    nonlinearDislocFirstVariation ψ' V Ω T W α δA δB ρ δθ v δlam =
      ∫ p in Ω ×ˢ Ioo 0 T,
        nonlinearDislocDualPairing ψ' V
          (fun i j ↦ timePartial (fun q ↦ δA q i j) p) (δA p) (δB p) (W p) (α p)
          (fun j i l ↦ spacePartial j (fun q ↦ δA q i l) p)
          (fun r i j ↦ spacePartial r (fun q ↦ δB q i j) p)
          (timePartial δθ p) (ρ p) (fun k ↦ spacePartial k δθ p)
          (fun i ↦ timePartial (fun q ↦ δlam q i) p) (v p)
          (fun j i ↦ spacePartial j (fun q ↦ δlam q i) p) := by rfl

/-- **Envelope first-variation theorem** for the reduced dual action $S_H[A, \theta, \lambda, B]$:
when the perturbed primal curves $(W_\varepsilon, \rho_\varepsilon, v_\varepsilon,
\alpha_\varepsilon)$ are continuously differentiable in $\varepsilon$ on $\mathbb{R} \times
(\overline{\Omega} \times [0, T])$ and satisfy `IsNonlinearDislocStationary` at
$\varepsilon = 0$, the directional derivative
$\left.\frac{d}{d\varepsilon}\right|_{\varepsilon=0} S_H[D + \varepsilon \delta D]$ equals
$\delta S_H$ (`nonlinearDislocFirstVariation`). -/
theorem hasDerivAt_nonlinearDislocDualAction
    {Ω U : Set (EuclideanSpace ℝ (Fin 3))} {J : Set ℝ} {T : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (_hT : 0 < T)
    (hU : IsOpen U) (hJ : IsOpen J) (hsub : closure Ω ×ˢ Icc 0 T ⊆ U ×ˢ J)
    {ψ' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ}
    {ψ'' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ}
    {V : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ}
    {dVdα dVdW : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → Fin 3 → Fin 3 → ℝ}
    {dVdρ : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ}
    {H : (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ}
    {dHdW dHdα : (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ}
    {dHdρ : (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ}
    {dHdv : (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → ℝ}
    (hψ'_cd : ContDiff ℝ 1 ψ')
    (hψ'_deriv : ∀ U₀ (dW : Fin 3 → Fin 3 → ℝ) k j,
      fderiv ℝ ψ' U₀ dW k j = ∑ l : Fin 3, ∑ p : Fin 3, ψ'' U₀ k j l p * dW l p)
    (hV_cd : ContDiff ℝ 1 (fun q :
      (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × ℝ ↦ V q.1 q.2.1 q.2.2))
    (hV_deriv : ∀ α₀ W₀ ρ₀ dα dW dρ s,
      fderiv ℝ (fun q : (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × ℝ ↦ V q.1 q.2.1 q.2.2)
        (α₀, W₀, ρ₀) (dα, dW, dρ) s =
        (∑ l : Fin 3, ∑ p : Fin 3, dVdα α₀ W₀ ρ₀ s l p * dα l p) +
        (∑ l : Fin 3, ∑ p : Fin 3, dVdW α₀ W₀ ρ₀ s l p * dW l p) +
        dVdρ α₀ W₀ ρ₀ s * dρ)
    (hH_cd : ContDiff ℝ 1 (fun q :
      (Fin 3 → Fin 3 → ℝ) × ℝ × (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) ↦ H q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hH_deriv : ∀ W₀ ρ₀ v₀ α₀ dW dρ dv dα,
      fderiv ℝ (fun q : (Fin 3 → Fin 3 → ℝ) × ℝ × (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) ↦
        H q.1 q.2.1 q.2.2.1 q.2.2.2) (W₀, ρ₀, v₀, α₀) (dW, dρ, dv, dα) =
        (∑ l : Fin 3, ∑ p : Fin 3, dHdW W₀ ρ₀ v₀ α₀ l p * dW l p) +
        dHdρ W₀ ρ₀ v₀ α₀ * dρ +
        (∑ p : Fin 3, dHdv W₀ ρ₀ v₀ α₀ p * dv p) +
        (∑ l : Fin 3, ∑ p : Fin 3, dHdα W₀ ρ₀ v₀ α₀ l p * dα l p))
    (hψ''_c : ∀ k j l p, Continuous (fun U₀ ↦ ψ'' U₀ k j l p))
    (hdVdα_c : ∀ s l p, Continuous (fun q :
      (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × ℝ ↦ dVdα q.1 q.2.1 q.2.2 s l p))
    (hdVdW_c : ∀ s l p, Continuous (fun q :
      (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × ℝ ↦ dVdW q.1 q.2.1 q.2.2 s l p))
    (hdVdρ_c : ∀ s, Continuous (fun q :
      (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × ℝ ↦ dVdρ q.1 q.2.1 q.2.2 s))
    (hdHdW_c : ∀ l p, Continuous (fun q :
      (Fin 3 → Fin 3 → ℝ) × ℝ × (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) ↦
        dHdW q.1 q.2.1 q.2.2.1 q.2.2.2 l p))
    (hdHdρ_c : Continuous (fun q :
      (Fin 3 → Fin 3 → ℝ) × ℝ × (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) ↦
        dHdρ q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hdHdv_c : ∀ p, Continuous (fun q :
      (Fin 3 → Fin 3 → ℝ) × ℝ × (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) ↦
        dHdv q.1 q.2.1 q.2.2.1 q.2.2.2 p))
    (hdHdα_c : ∀ l p, Continuous (fun q :
      (Fin 3 → Fin 3 → ℝ) × ℝ × (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) ↦
        dHdα q.1 q.2.1 q.2.2.1 q.2.2.2 l p))
    {A δA B δB : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ}
    {θ δθ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    {lam δlam : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun q ↦ A q i j) (U ×ˢ J))
    (hδA : ∀ i j, ContDiffOn ℝ 1 (fun q ↦ δA q i j) (U ×ˢ J))
    (hθ : ContDiffOn ℝ 1 θ (U ×ˢ J)) (hδθ : ContDiffOn ℝ 1 δθ (U ×ˢ J))
    (hlam : ∀ i, ContDiffOn ℝ 1 (fun q ↦ lam q i) (U ×ˢ J))
    (hδlam : ∀ i, ContDiffOn ℝ 1 (fun q ↦ δlam q i) (U ×ˢ J))
    (hB : ∀ i j, ContDiffOn ℝ 1 (fun q ↦ B q i j) (U ×ˢ J))
    (hδB : ∀ i j, ContDiffOn ℝ 1 (fun q ↦ δB q i j) (U ×ˢ J))
    {Wε αε W'ε α'ε : ℝ → EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ}
    {ρε ρ'ε : ℝ → EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    {vε v'ε : ℝ → EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ}
    (hWε_c : ∀ i j, ContinuousOn (fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) ↦ Wε q.1 q.2 i j)
      (univ ×ˢ (closure Ω ×ˢ Icc 0 T)))
    (hρε_c : ContinuousOn (fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) ↦ ρε q.1 q.2)
      (univ ×ˢ (closure Ω ×ˢ Icc 0 T)))
    (hvε_c : ∀ i, ContinuousOn (fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) ↦ vε q.1 q.2 i)
      (univ ×ˢ (closure Ω ×ˢ Icc 0 T)))
    (hαε_c : ∀ i j, ContinuousOn (fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) ↦ αε q.1 q.2 i j)
      (univ ×ˢ (closure Ω ×ˢ Icc 0 T)))
    (hW'ε_c : ∀ i j, ContinuousOn (fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) ↦ W'ε q.1 q.2 i j)
      (univ ×ˢ (closure Ω ×ˢ Icc 0 T)))
    (hρ'ε_c : ContinuousOn (fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) ↦ ρ'ε q.1 q.2)
      (univ ×ˢ (closure Ω ×ˢ Icc 0 T)))
    (hv'ε_c : ∀ i, ContinuousOn (fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) ↦ v'ε q.1 q.2 i)
      (univ ×ˢ (closure Ω ×ˢ Icc 0 T)))
    (hα'ε_c : ∀ i j, ContinuousOn (fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) ↦ α'ε q.1 q.2 i j)
      (univ ×ˢ (closure Ω ×ˢ Icc 0 T)))
    (hWε_d : ∀ p ∈ closure Ω ×ˢ Icc 0 T, ∀ ε i j, HasDerivAt (fun s ↦ Wε s p i j) (W'ε ε p i j) ε)
    (hρε_d : ∀ p ∈ closure Ω ×ˢ Icc 0 T, ∀ ε, HasDerivAt (fun s ↦ ρε s p) (ρ'ε ε p) ε)
    (hvε_d : ∀ p ∈ closure Ω ×ˢ Icc 0 T, ∀ ε i, HasDerivAt (fun s ↦ vε s p i) (v'ε ε p i) ε)
    (hαε_d : ∀ p ∈ closure Ω ×ˢ Icc 0 T, ∀ ε i j, HasDerivAt (fun s ↦ αε s p i j) (α'ε ε p i j) ε)
    (hstat : ∀ p ∈ closure Ω ×ˢ Icc 0 T,
      IsNonlinearDislocStationary ψ' ψ'' V dVdα dVdW dVdρ dHdW dHdα dHdρ dHdv
        (fun i j ↦ timePartial (fun q ↦ A q i j) p)
        (fun j i l ↦ spacePartial j (fun q ↦ A q i l) p)
        (A p) (timePartial θ p) (fun k ↦ spacePartial k θ p)
        (fun i ↦ timePartial (fun q ↦ lam q i) p)
        (fun j i ↦ spacePartial j (fun q ↦ lam q i) p)
        (fun r i j ↦ spacePartial r (fun q ↦ B q i j) p)
        (B p) (Wε 0 p) (ρε 0 p) (vε 0 p) (αε 0 p)) :
    HasDerivAt
      (fun ε ↦ nonlinearDislocPreAction ψ' V H Ω T
        (fun q i j ↦ A q i j + ε * δA q i j) (Wε ε)
        (fun q i j ↦ B q i j + ε * δB q i j) (αε ε)
        (fun q ↦ θ q + ε * δθ q) (ρε ε)
        (fun q i ↦ lam q i + ε * δlam q i) (vε ε))
      (nonlinearDislocFirstVariation ψ' V Ω T (Wε 0) (αε 0) δA δB (ρε 0) δθ (vε 0) δlam) 0 := by
  let K := closure Ω ×ˢ Icc 0 T
  let pair := fun (A_ B_ : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ)
      (θ_ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) (lam_ : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
      (ε : ℝ) (p : EuclideanSpace ℝ (Fin 3) × ℝ) ↦
    nonlinearDislocDualPairing ψ' V
      (fun i j ↦ timePartial (fun q ↦ A_ q i j) p) (A_ p) (B_ p) (Wε ε p) (αε ε p)
      (fun j i l ↦ spacePartial j (fun q ↦ A_ q i l) p)
      (fun r i j ↦ spacePartial r (fun q ↦ B_ q i j) p)
      (timePartial θ_ p) (ρε ε p) (fun k ↦ spacePartial k θ_ p)
      (fun i ↦ timePartial (fun q ↦ lam_ q i) p) (vε ε p)
      (fun j i ↦ spacePartial j (fun q ↦ lam_ q i) p)
  let dL_primal := fun (A_ B_ : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ)
      (θ_ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) (lam_ : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
      (dHW dHα : (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
      (dHρ : (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ)
      (dHv : (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → ℝ)
      (ε : ℝ) (p : EuclideanSpace ℝ (Fin 3) × ℝ) ↦
    (∑ l : Fin 3, ∑ p_ : Fin 3, lagrangianPartialW ψ' ψ'' dVdW dHW
        (fun i j ↦ timePartial (fun q ↦ A_ q i j) p)
        (fun j i l ↦ spacePartial j (fun q ↦ A_ q i l) p)
        (A_ p) (fun j i ↦ spacePartial j (fun q ↦ lam_ q i) p)
        (fun r i j ↦ spacePartial r (fun q ↦ B_ q i j) p)
        (Wε ε p) (ρε ε p) (vε ε p) (αε ε p) l p_ * W'ε ε p l p_) +
      lagrangianPartialRho ψ' dVdρ dHρ (A_ p) (timePartial θ_ p) (fun k ↦ spacePartial k θ_ p)
        (fun i ↦ timePartial (fun q ↦ lam_ q i) p) (fun j i ↦ spacePartial j (fun q ↦ lam_ q i) p)
        (Wε ε p) (ρε ε p) (vε ε p) (αε ε p) * ρ'ε ε p +
      (∑ p_ : Fin 3, lagrangianPartialV dHv (fun j i l ↦ spacePartial j (fun q ↦ A_ q i l) p)
        (A_ p) (fun k ↦ spacePartial k θ_ p) (fun i ↦ timePartial (fun q ↦ lam_ q i) p)
        (fun j i ↦ spacePartial j (fun q ↦ lam_ q i) p)
        (Wε ε p) (ρε ε p) (vε ε p) (αε ε p) p_ * v'ε ε p p_) +
      (∑ l : Fin 3, ∑ p_ : Fin 3, lagrangianPartialAlpha V dVdα dHα
        (A_ p) (B_ p) (Wε ε p) (ρε ε p) (vε ε p) (αε ε p) l p_ * α'ε ε p l p_)
  let Φ : ℝ → EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun ε p ↦
    pair A B θ lam ε p + H (Wε ε p) (ρε ε p) (vε ε p) (αε ε p) + ε * pair δA δB δθ δlam ε p
  let Φ' : ℝ → EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun ε p ↦
    dL_primal A B θ lam dHdW dHdα dHdρ dHdv ε p + (pair δA δB δθ δlam ε p +
      ε * dL_primal δA δB δθ δlam
        (fun _ _ _ _ _ _ ↦ 0) (fun _ _ _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0) (fun _ _ _ _ _ ↦ 0) ε p)
  have hsum3 : ∀ {f : Fin 3 → ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) → ℝ},
      (∀ i, ContinuousOn (f i) (univ ×ˢ K)) →
      ContinuousOn (fun q ↦ ∑ i : Fin 3, f i q) (univ ×ˢ K) := fun hf ↦ by
    simp only [Fin.sum_univ_three]; exact ((hf 0).add (hf 1)).add (hf 2)
  have hW_pi : ContinuousOn (fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) ↦ Wε q.1 q.2)
      (univ ×ˢ K) := continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ hWε_c i j
  have hv_pi : ContinuousOn (fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) ↦ vε q.1 q.2)
      (univ ×ˢ K) := continuousOn_pi.2 fun i ↦ hvε_c i
  have hα_pi : ContinuousOn (fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) ↦ αε q.1 q.2)
      (univ ×ˢ K) := continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ hαε_c i j
  have hV_c : ∀ s, ContinuousOn (fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) ↦
      V (αε q.1 q.2) (Wε q.1 q.2) (ρε q.1 q.2) s) (univ ×ˢ K) := fun s ↦
    (contDiff_pi.1 hV_cd s).continuous.comp_continuousOn (hα_pi.prodMk (hW_pi.prodMk hρε_c))
  have hψ_c : ∀ k j, ContinuousOn (fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) ↦
      ψ' (Wε q.1 q.2) k j) (univ ×ˢ K) := fun k j ↦
    (contDiff_pi.1 (contDiff_pi.1 hψ'_cd k) j).continuous.comp_continuousOn hW_pi
  have hH_c : ContinuousOn (fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) ↦
      H (Wε q.1 q.2) (ρε q.1 q.2) (vε q.1 q.2) (αε q.1 q.2)) (univ ×ˢ K) :=
    hH_cd.continuous.comp_continuousOn (hW_pi.prodMk (hρε_c.prodMk (hv_pi.prodMk hα_pi)))
  have hlift : ∀ {f : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}, ContinuousOn f (U ×ˢ J) →
      ContinuousOn (fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) ↦ f q.2) (univ ×ˢ K) :=
    fun hf ↦ (hf.mono hsub).comp continuousOn_snd fun _ h ↦ h.2
  have hpair_cont : ∀ {A_ B_ : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ}
      {θ_ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ} {lam_ : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ},
      (∀ i j, ContDiffOn ℝ 1 (fun q ↦ A_ q i j) (U ×ˢ J)) → ContDiffOn ℝ 1 θ_ (U ×ˢ J) →
      (∀ i, ContDiffOn ℝ 1 (fun q ↦ lam_ q i) (U ×ˢ J)) →
      (∀ i j, ContDiffOn ℝ 1 (fun q ↦ B_ q i j) (U ×ˢ J)) →
      ContinuousOn (fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) ↦
        pair A_ B_ θ_ lam_ q.1 q.2) (univ ×ˢ K) := by
    intro A_ B_ θ_ lam_ hA_ hθ_ hlam_ hB_
    simp only [pair, nonlinearDislocDualPairing_apply]
    refine ((((((((((hsum3 fun i ↦ hsum3 fun j ↦
          (hWε_c i j).mul (hlift (continuousOn_timePartial hU hJ (hA_ i j)))).neg.sub
        (hsum3 fun i ↦ hsum3 fun j ↦ hsum3 fun k ↦
          ((hWε_c i k).mul (hvε_c k)).mul
            (hlift (continuousOn_spacePartial j hU hJ (hA_ i j))))).sub
        (hsum3 fun i ↦ hsum3 fun j ↦ hsum3 fun k ↦ hsum3 fun r ↦
          (((hlift (hA_ i j).continuousOn).mul (hvε_c k)).mul continuousOn_const).mul
            (hαε_c i r))).sub
        (hsum3 fun i ↦ hsum3 fun j ↦ hsum3 fun r ↦ hsum3 fun s ↦
          (((hlift (hA_ i j).continuousOn).mul continuousOn_const).mul (hαε_c i r)).mul
            (hV_c s))).sub
        (hρε_c.mul (hlift (continuousOn_timePartial hU hJ hθ_)))).sub
        (hsum3 fun k ↦
          (hρε_c.mul (hvε_c k)).mul (hlift (continuousOn_spacePartial k hU hJ hθ_)))).sub
        (hsum3 fun i ↦
          (hρε_c.mul (hvε_c i)).mul (hlift (continuousOn_timePartial hU hJ (hlam_ i))))).sub
        (hsum3 fun i ↦ hsum3 fun j ↦
          ((hρε_c.mul (hvε_c i)).mul (hvε_c j)).mul
            (hlift (continuousOn_spacePartial j hU hJ (hlam_ i))))).sub
        (hsum3 fun i ↦ hsum3 fun j ↦ hsum3 fun k ↦
          ((hρε_c.mul (hWε_c k i)).mul (hψ_c k j)).mul
            (hlift (continuousOn_spacePartial j hU hJ (hlam_ i))))).sub
        (hsum3 fun i ↦ hsum3 fun j ↦ hsum3 fun r ↦ hsum3 fun s ↦
          (continuousOn_const.mul (hWε_c i s)).mul
            (hlift (continuousOn_spacePartial r hU hJ (hB_ i j))))).add
        (hsum3 fun i ↦ hsum3 fun j ↦ (hlift (hB_ i j).continuousOn).mul (hαε_c i j))
  have hΦ_cont : ContinuousOn Φ.uncurry (univ ×ˢ K) :=
    ((hpair_cont hA hθ hlam hB).add hH_c).add (continuousOn_fst.mul (hpair_cont hδA hδθ hδlam hδB))
  have hpart_cont : ∀ {A_ B_ : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ}
      {θ_ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ} {lam_ : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ}
      {dHW dHα : (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ}
      {dHρ : (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ}
      {dHv : (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → ℝ},
      (∀ i j, ContDiffOn ℝ 1 (fun q ↦ A_ q i j) (U ×ˢ J)) → ContDiffOn ℝ 1 θ_ (U ×ˢ J) →
      (∀ i, ContDiffOn ℝ 1 (fun q ↦ lam_ q i) (U ×ˢ J)) →
      (∀ i j, ContDiffOn ℝ 1 (fun q ↦ B_ q i j) (U ×ˢ J)) →
      (∀ l p, Continuous (fun q : (Fin 3 → Fin 3 → ℝ) × ℝ × (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) ↦
        dHW q.1 q.2.1 q.2.2.1 q.2.2.2 l p)) →
      Continuous (fun q : (Fin 3 → Fin 3 → ℝ) × ℝ × (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) ↦
        dHρ q.1 q.2.1 q.2.2.1 q.2.2.2) →
      (∀ p, Continuous (fun q : (Fin 3 → Fin 3 → ℝ) × ℝ × (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) ↦
        dHv q.1 q.2.1 q.2.2.1 q.2.2.2 p)) →
      (∀ l p, Continuous (fun q : (Fin 3 → Fin 3 → ℝ) × ℝ × (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) ↦
        dHα q.1 q.2.1 q.2.2.1 q.2.2.2 l p)) →
      ContinuousOn (fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) ↦
        dL_primal A_ B_ θ_ lam_ dHW dHα dHρ dHv q.1 q.2) (univ ×ˢ K) := by
    intro A_ B_ θ_ lam_ dHW dHα dHρ dHv hA_ hθ_ hlam_ hB_ hdHW hdHρ hdHv hdHα
    have hU_arg := hW_pi.prodMk (hρε_c.prodMk (hv_pi.prodMk hα_pi))
    have hV_arg := hα_pi.prodMk (hW_pi.prodMk hρε_c)
    simp only [dL_primal, lagrangianPartialW_apply, lagrangianPartialRho_apply,
      lagrangianPartialV_apply, lagrangianPartialAlpha_apply]
    have hW_part : ContinuousOn (fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) ↦
        ∑ l : Fin 3, ∑ p_ : Fin 3,
          (-timePartial (fun q_1 ↦ A_ q_1 l p_) q.2 -
            vε q.1 q.2 p_ * (∑ j : Fin 3, spacePartial j (fun q_1 ↦ A_ q_1 l j) q.2) -
            (∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
              A_ q.2 i j * leviCivita j r s * αε q.1 q.2 i r *
                dVdW (αε q.1 q.2) (Wε q.1 q.2) (ρε q.1 q.2) s l p_) -
            (∑ j : Fin 3, ∑ r : Fin 3,
              leviCivita j r p_ * spacePartial r (fun q_1 ↦ B_ q_1 l j) q.2) -
            ρε q.1 q.2 * ((∑ j : Fin 3, ψ' (Wε q.1 q.2) l j *
              spacePartial j (fun q_1 ↦ lam_ q_1 p_) q.2) +
              (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
                Wε q.1 q.2 k i * ψ'' (Wε q.1 q.2) k j l p_ *
                  spacePartial j (fun q_1 ↦ lam_ q_1 i) q.2)) +
            dHW (Wε q.1 q.2) (ρε q.1 q.2) (vε q.1 q.2) (αε q.1 q.2) l p_) *
          W'ε q.1 q.2 l p_) (univ ×ˢ K) :=
      hsum3 fun l ↦ hsum3 fun p_ ↦
        ((((((hlift (continuousOn_timePartial hU hJ (hA_ l p_))).neg.sub
          ((hvε_c p_).mul (hsum3 fun j ↦
            hlift (continuousOn_spacePartial j hU hJ (hA_ l j))))).sub
          (hsum3 fun i ↦ hsum3 fun j ↦ hsum3 fun r ↦ hsum3 fun s ↦
            (((hlift (hA_ i j).continuousOn).mul continuousOn_const).mul (hαε_c i r)).mul
              ((hdVdW_c s l p_).comp_continuousOn hV_arg))).sub
          (hsum3 fun j ↦ hsum3 fun r ↦
            continuousOn_const.mul (hlift (continuousOn_spacePartial r hU hJ (hB_ l j))))).sub
          (hρε_c.mul ((hsum3 fun j ↦
            (hψ_c l j).mul (hlift (continuousOn_spacePartial j hU hJ (hlam_ p_)))).add
            (hsum3 fun i ↦ hsum3 fun j ↦ hsum3 fun k ↦
              ((hWε_c k i).mul ((hψ''_c k j l p_).comp_continuousOn hW_pi)).mul
                (hlift (continuousOn_spacePartial j hU hJ (hlam_ i))))))).add
          ((hdHW l p_).comp_continuousOn hU_arg)).mul (hW'ε_c l p_)
    have hρ_part : ContinuousOn (fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) ↦
        (-(∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
            A_ q.2 i j * leviCivita j r s * αε q.1 q.2 i r *
              dVdρ (αε q.1 q.2) (Wε q.1 q.2) (ρε q.1 q.2) s) -
          timePartial θ_ q.2 -
          (∑ k : Fin 3, vε q.1 q.2 k * spacePartial k θ_ q.2) -
          (∑ i : Fin 3, vε q.1 q.2 i * timePartial (fun q_1 ↦ lam_ q_1 i) q.2) -
          (∑ i : Fin 3, ∑ j : Fin 3,
            vε q.1 q.2 i * vε q.1 q.2 j * spacePartial j (fun q_1 ↦ lam_ q_1 i) q.2) -
          (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
            Wε q.1 q.2 k i * ψ' (Wε q.1 q.2) k j * spacePartial j (fun q_1 ↦ lam_ q_1 i) q.2) +
          dHρ (Wε q.1 q.2) (ρε q.1 q.2) (vε q.1 q.2) (αε q.1 q.2)) * ρ'ε q.1 q.2) (univ ×ˢ K) :=
      (((((((hsum3 fun i ↦ hsum3 fun j ↦ hsum3 fun r ↦ hsum3 fun s ↦
          (((hlift (hA_ i j).continuousOn).mul continuousOn_const).mul (hαε_c i r)).mul
            ((hdVdρ_c s).comp_continuousOn hV_arg)).neg.sub
        (hlift (continuousOn_timePartial hU hJ hθ_))).sub
        (hsum3 fun k ↦ (hvε_c k).mul (hlift (continuousOn_spacePartial k hU hJ hθ_)))).sub
        (hsum3 fun i ↦ (hvε_c i).mul (hlift (continuousOn_timePartial hU hJ (hlam_ i))))).sub
        (hsum3 fun i ↦ hsum3 fun j ↦
          ((hvε_c i).mul (hvε_c j)).mul
            (hlift (continuousOn_spacePartial j hU hJ (hlam_ i))))).sub
        (hsum3 fun i ↦ hsum3 fun j ↦ hsum3 fun k ↦
          ((hWε_c k i).mul (hψ_c k j)).mul
            (hlift (continuousOn_spacePartial j hU hJ (hlam_ i))))).add
        (hdHρ.comp_continuousOn hU_arg)).mul hρ'ε_c
    have hv_part : ContinuousOn (fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) ↦
        ∑ p_ : Fin 3,
          (-(∑ i : Fin 3, ∑ j : Fin 3,
              Wε q.1 q.2 i p_ * spacePartial j (fun q_1 ↦ A_ q_1 i j) q.2) -
            (∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 3,
              A_ q.2 i j * leviCivita r p_ j * αε q.1 q.2 i r) -
            ρε q.1 q.2 * spacePartial p_ θ_ q.2 -
            ρε q.1 q.2 * timePartial (fun q_1 ↦ lam_ q_1 p_) q.2 -
            (∑ j : Fin 3,
              ρε q.1 q.2 * vε q.1 q.2 j * spacePartial j (fun q_1 ↦ lam_ q_1 p_) q.2) -
            (∑ i : Fin 3,
              ρε q.1 q.2 * vε q.1 q.2 i * spacePartial p_ (fun q_1 ↦ lam_ q_1 i) q.2) +
            dHv (Wε q.1 q.2) (ρε q.1 q.2) (vε q.1 q.2) (αε q.1 q.2) p_) *
          v'ε q.1 q.2 p_) (univ ×ˢ K) :=
      hsum3 fun p_ ↦
        (((((((hsum3 fun i ↦ hsum3 fun j ↦
            (hWε_c i p_).mul (hlift (continuousOn_spacePartial j hU hJ (hA_ i j)))).neg.sub
          (hsum3 fun i ↦ hsum3 fun j ↦ hsum3 fun r ↦
            ((hlift (hA_ i j).continuousOn).mul continuousOn_const).mul (hαε_c i r))).sub
          (hρε_c.mul (hlift (continuousOn_spacePartial p_ hU hJ hθ_)))).sub
          (hρε_c.mul (hlift (continuousOn_timePartial hU hJ (hlam_ p_))))).sub
          (hsum3 fun j ↦
            (hρε_c.mul (hvε_c j)).mul
              (hlift (continuousOn_spacePartial j hU hJ (hlam_ p_))))).sub
          (hsum3 fun i ↦
            (hρε_c.mul (hvε_c i)).mul
              (hlift (continuousOn_spacePartial p_ hU hJ (hlam_ i))))).add
          ((hdHv p_).comp_continuousOn hU_arg)).mul (hv'ε_c p_)
    have hα_part : ContinuousOn (fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) ↦
        ∑ l : Fin 3, ∑ p_ : Fin 3,
          (-(∑ j : Fin 3, ∑ k : Fin 3, A_ q.2 l j * vε q.1 q.2 k * leviCivita p_ k j) -
            (∑ j : Fin 3, ∑ s : Fin 3,
              A_ q.2 l j * leviCivita j p_ s * V (αε q.1 q.2) (Wε q.1 q.2) (ρε q.1 q.2) s) -
            (∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
              A_ q.2 i j * leviCivita j r s * αε q.1 q.2 i r *
                dVdα (αε q.1 q.2) (Wε q.1 q.2) (ρε q.1 q.2) s l p_) +
            B_ q.2 l p_ + dHα (Wε q.1 q.2) (ρε q.1 q.2) (vε q.1 q.2) (αε q.1 q.2) l p_) *
          α'ε q.1 q.2 l p_) (univ ×ˢ K) :=
      hsum3 fun l ↦ hsum3 fun p_ ↦
        (((((hsum3 fun j ↦ hsum3 fun k ↦
            ((hlift (hA_ l j).continuousOn).mul (hvε_c k)).mul continuousOn_const).neg.sub
          (hsum3 fun j ↦ hsum3 fun s ↦
            ((hlift (hA_ l j).continuousOn).mul continuousOn_const).mul (hV_c s))).sub
          (hsum3 fun i ↦ hsum3 fun j ↦ hsum3 fun r ↦ hsum3 fun s ↦
            (((hlift (hA_ i j).continuousOn).mul continuousOn_const).mul (hαε_c i r)).mul
              ((hdVdα_c s l p_).comp_continuousOn hV_arg))).add
          (hlift (hB_ l p_).continuousOn)).add
          ((hdHα l p_).comp_continuousOn hU_arg)).mul (hα'ε_c l p_)
    exact ((hW_part.add hρ_part).add hv_part).add hα_part
  have hΦ'_cont : ContinuousOn Φ'.uncurry (univ ×ˢ K) :=
    (hpart_cont hA hθ hlam hB hdHdW_c hdHdρ_c hdHdv_c hdHdα_c).add
      ((hpair_cont hδA hδθ hδlam hδB).add (continuousOn_fst.mul
        (hpart_cont hδA hδθ hδlam hδB (fun _ _ ↦ continuous_const)
          continuous_const (fun _ ↦ continuous_const) (fun _ _ ↦ continuous_const))))
  have hderiv_pt : ∀ p ∈ K, ∀ ε ∈ (univ : Set ℝ), HasDerivAt (fun s ↦ Φ s p) (Φ' ε p) ε := by
    intro p hp ε _
    have hψ'_d : ∀ k j, HasDerivAt (fun s ↦ ψ' (Wε s p) k j)
        (∑ l : Fin 3, ∑ p_ : Fin 3, ψ'' (Wε ε p) k j l p_ * W'ε ε p l p_) ε := fun k j ↦ by
      have harg : HasDerivAt (fun s ↦ Wε s p) (W'ε ε p) ε := by
        simpa using (hasFDerivAt_pi.2 fun i ↦ (hasFDerivAt_pi.2 fun j_ ↦
          (hWε_d p hp ε i j_).hasFDerivAt)).hasDerivAt
      have hc := (hψ'_cd.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt ε harg
      have hcomp : HasDerivAt (fun s ↦ ψ' (Wε s p) k j)
          (fderiv ℝ ψ' (Wε ε p) (W'ε ε p) k j) ε :=
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ Fin 3 → ℝ)
            k)).hasFDerivAt.comp_hasDerivAt ε hc).congr_deriv (by simp)
      rwa [hψ'_deriv] at hcomp
    have hV_d : ∀ s, HasDerivAt (fun r ↦ V (αε r p) (Wε r p) (ρε r p) s)
        ((∑ l : Fin 3, ∑ p_ : Fin 3, dVdα (αε ε p) (Wε ε p) (ρε ε p) s l p_ * α'ε ε p l p_) +
          (∑ l : Fin 3, ∑ p_ : Fin 3, dVdW (αε ε p) (Wε ε p) (ρε ε p) s l p_ * W'ε ε p l p_) +
          dVdρ (αε ε p) (Wε ε p) (ρε ε p) s * ρ'ε ε p) ε := fun s ↦ by
      have hα_d : HasDerivAt (fun r ↦ αε r p) (α'ε ε p) ε := by
        simpa using (hasFDerivAt_pi.2 fun i ↦ (hasFDerivAt_pi.2 fun j ↦
          (hαε_d p hp ε i j).hasFDerivAt)).hasDerivAt
      have hW_d : HasDerivAt (fun r ↦ Wε r p) (W'ε ε p) ε := by
        simpa using (hasFDerivAt_pi.2 fun i ↦ (hasFDerivAt_pi.2 fun j ↦
          (hWε_d p hp ε i j).hasFDerivAt)).hasDerivAt
      have harg : HasDerivAt (fun r ↦ (αε r p, Wε r p, ρε r p))
          (α'ε ε p, W'ε ε p, ρ'ε ε p) ε :=
        hα_d.prodMk (hW_d.prodMk (hρε_d p hp ε))
      have hc := (hV_cd.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt ε harg
      have hcomp : HasDerivAt (fun r ↦ V (αε r p) (Wε r p) (ρε r p) s)
          (fderiv ℝ (fun q : (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × ℝ ↦ V q.1 q.2.1 q.2.2)
            (αε ε p, Wε ε p, ρε ε p) (α'ε ε p, W'ε ε p, ρ'ε ε p) s) ε :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ)
          s).hasFDerivAt.comp_hasDerivAt ε hc).congr_deriv (by simp)
      rwa [hV_deriv] at hcomp
    have hH_d : HasDerivAt (fun r ↦ H (Wε r p) (ρε r p) (vε r p) (αε r p))
        ((∑ l : Fin 3, ∑ p_ : Fin 3, dHdW (Wε ε p) (ρε ε p) (vε ε p) (αε ε p) l p_ *
            W'ε ε p l p_) + dHdρ (Wε ε p) (ρε ε p) (vε ε p) (αε ε p) * ρ'ε ε p +
          (∑ p_ : Fin 3, dHdv (Wε ε p) (ρε ε p) (vε ε p) (αε ε p) p_ * v'ε ε p p_) +
          (∑ l : Fin 3, ∑ p_ : Fin 3, dHdα (Wε ε p) (ρε ε p) (vε ε p) (αε ε p) l p_ *
            α'ε ε p l p_)) ε := by
      have hW_d : HasDerivAt (fun r ↦ Wε r p) (W'ε ε p) ε := by
        simpa using (hasFDerivAt_pi.2 fun i ↦ (hasFDerivAt_pi.2 fun j ↦
          (hWε_d p hp ε i j).hasFDerivAt)).hasDerivAt
      have hv_d : HasDerivAt (fun r ↦ vε r p) (v'ε ε p) ε := by
        simpa using (hasFDerivAt_pi.2 fun i ↦ (hvε_d p hp ε i).hasFDerivAt).hasDerivAt
      have hα_d : HasDerivAt (fun r ↦ αε r p) (α'ε ε p) ε := by
        simpa using (hasFDerivAt_pi.2 fun i ↦ (hasFDerivAt_pi.2 fun j ↦
          (hαε_d p hp ε i j).hasFDerivAt)).hasDerivAt
      have harg : HasDerivAt (fun r ↦ (Wε r p, ρε r p, vε r p, αε r p))
          (W'ε ε p, ρ'ε ε p, v'ε ε p, α'ε ε p) ε :=
        hW_d.prodMk ((hρε_d p hp ε).prodMk (hv_d.prodMk hα_d))
      have hc := (hH_cd.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt ε harg
      rwa [hH_deriv] at hc
    have hL1 := hasDerivAt_nonlinearDislocLagrangian_primal
      (fun i j ↦ timePartial (fun q ↦ A q i j) p) (A p) (B p)
      (fun j i l ↦ spacePartial j (fun q ↦ A q i l) p)
      (fun r i j ↦ spacePartial r (fun q ↦ B q i j) p)
      (timePartial θ p) (fun k ↦ spacePartial k θ p)
      (fun i ↦ timePartial (fun q ↦ lam q i) p) (fun j i ↦ spacePartial j (fun q ↦ lam q i) p)
      (hWε_d p hp ε) (hρε_d p hp ε) (hvε_d p hp ε) (hαε_d p hp ε) hψ'_d hV_d hH_d
    have hL2 := hasDerivAt_nonlinearDislocLagrangian_primal (H := fun _ _ _ _ ↦ 0)
      (dHdW := fun _ _ _ _ _ _ ↦ 0) (dHdα := fun _ _ _ _ _ _ ↦ 0)
      (dHdρ := fun _ _ _ _ ↦ 0) (dHdv := fun _ _ _ _ _ ↦ 0)
      (fun i j ↦ timePartial (fun q ↦ δA q i j) p) (δA p) (δB p)
      (fun j i l ↦ spacePartial j (fun q ↦ δA q i l) p)
      (fun r i j ↦ spacePartial r (fun q ↦ δB q i j) p)
      (timePartial δθ p) (fun k ↦ spacePartial k δθ p)
      (fun i ↦ timePartial (fun q ↦ δlam q i) p) (fun j i ↦ spacePartial j (fun q ↦ δlam q i) p)
      (hWε_d p hp ε) (hρε_d p hp ε) (hvε_d p hp ε) (hαε_d p hp ε) hψ'_d hV_d
      ((hasDerivAt_const ε (0 : ℝ)).congr_deriv (by simp))
    have hmul := hL1.fun_add ((hasDerivAt_id ε).fun_mul hL2)
    convert hmul using 1
    · ext s; simp [Φ, pair, nonlinearDislocLagrangian_apply]
    · simp only [Φ', pair, dL_primal, id_eq, nonlinearDislocLagrangian_apply]; ring
  have hint_deriv := hasDerivAt_integral_prod_of_continuousOn (T := T) (ε₀ := 0)
    hΩ_bdd isOpen_univ (mem_univ 0) hΦ_cont hΦ'_cont hderiv_pt
  have hW_open : IsOpen (U ×ˢ J) := hU.prod hJ
  have heq_act : (fun ε ↦ nonlinearDislocPreAction ψ' V H Ω T
      (fun q i j ↦ A q i j + ε * δA q i j) (Wε ε)
      (fun q i j ↦ B q i j + ε * δB q i j) (αε ε)
      (fun q ↦ θ q + ε * δθ q) (ρε ε)
      (fun q i ↦ lam q i + ε * δlam q i) (vε ε)) =
      fun ε ↦ ∫ p in Ω ×ˢ Ioo 0 T, Φ ε p := by
    ext ε; rw [nonlinearDislocPreAction_apply]
    refine setIntegral_congr_fun (hΩ_open.measurableSet.prod measurableSet_Ioo) fun p hp ↦ ?_
    have hp_U : p ∈ U ×ˢ J := hsub ⟨subset_closure hp.1, Ioo_subset_Icc_self hp.2⟩
    have hdt : ∀ {f δf : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ},
        ContDiffOn ℝ 1 f (U ×ˢ J) → ContDiffOn ℝ 1 δf (U ×ˢ J) →
        timePartial (fun q ↦ f q + ε * δf q) p = timePartial f p + ε * timePartial δf p :=
      fun hf hδf ↦ by
        simpa only [smul_eq_mul] using timePartial_variation (p := p) ε
          (differentiableAt_timeSlice
            ((hf.contDiffAt (hW_open.mem_nhds hp_U)).differentiableAt one_ne_zero))
          (differentiableAt_timeSlice
            ((hδf.contDiffAt (hW_open.mem_nhds hp_U)).differentiableAt one_ne_zero))
    have hsp : ∀ (r : Fin 3) {f δf : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ},
        ContDiffOn ℝ 1 f (U ×ˢ J) → ContDiffOn ℝ 1 δf (U ×ˢ J) →
        spacePartial r (fun q ↦ f q + ε * δf q) p = spacePartial r f p + ε * spacePartial r δf p :=
      fun r {f δf} hf hδf ↦ by
        simpa only [smul_eq_mul] using spacePartial_variation (p := p) r ε
          (differentiableAt_spaceSlice
            ((hf.contDiffAt (hW_open.mem_nhds hp_U)).differentiableAt one_ne_zero))
          (differentiableAt_spaceSlice
            ((hδf.contDiffAt (hW_open.mem_nhds hp_U)).differentiableAt one_ne_zero))
    simp only [Φ, pair, nonlinearDislocLagrangian_apply,
      hdt (hA _ _) (hδA _ _), hsp _ (hA _ _) (hδA _ _),
      hdt hθ hδθ, hsp _ hθ hδθ, hdt (hlam _) (hδlam _), hsp _ (hlam _) (hδlam _),
      hsp _ (hB _ _) (hδB _ _)]
    rw [nonlinearDislocDualPairing_add, nonlinearDislocDualPairing_smul]; ring
  have hrhs_eq : (∫ p in Ω ×ˢ Ioo 0 T, Φ' 0 p) =
      nonlinearDislocFirstVariation ψ' V Ω T (Wε 0) (αε 0) δA δB (ρε 0) δθ (vε 0) δlam := by
    rw [nonlinearDislocFirstVariation_apply]
    refine setIntegral_congr_fun (hΩ_open.measurableSet.prod measurableSet_Ioo) fun p hp ↦ ?_
    obtain ⟨hW0, hρ0, hv0, hα0⟩ :=
      isNonlinearDislocStationary_iff.mp (hstat p ⟨subset_closure hp.1, Ioo_subset_Icc_self hp.2⟩)
    simp only [Φ', pair, dL_primal, hW0, hρ0, hv0, hα0, zero_mul, Finset.sum_const_zero, add_zero,
      zero_add]
  rw [heq_act, ← hrhs_eq]
  exact hint_deriv

/-- **Integration-by-parts identity for the first variation** against smooth compactly supported
test variations $\delta D = (\delta A, \delta \theta, \delta \lambda, \delta B)$ with
$\mathrm{tsupport}(\delta D) \subset \Omega \times (0, T)$. -/
theorem nonlinearDislocFirstVariation_eq_integral_residual_pairing
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {T : ℝ} (hΩ : IsOpen Ω) (hT : 0 < T)
    {ψ' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ}
    {V : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ}
    (hψ' : ContDiff ℝ 1 ψ') (hV : ContDiff ℝ 1 (fun q :
      (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × ℝ ↦ V q.1 q.2.1 q.2.2))
    {W α δA δB : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ}
    {ρ δθ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    {v δlam : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ}
    (hW : ∀ i j, ContDiffOn ℝ 1 (fun q ↦ W q i j) (Ω ×ˢ Ioo 0 T))
    (hρ : ContDiffOn ℝ 1 ρ (Ω ×ˢ Ioo 0 T))
    (hv : ∀ i, ContDiffOn ℝ 1 (fun q ↦ v q i) (Ω ×ˢ Ioo 0 T))
    (hα : ∀ i j, ContDiffOn ℝ 1 (fun q ↦ α q i j) (Ω ×ˢ Ioo 0 T))
    (hδA_cd : ∀ i j, ContDiff ℝ 1 (fun q ↦ δA q i j))
    (hδA_cpt : ∀ i j, HasCompactSupport (fun q ↦ δA q i j))
    (hδA_ts : ∀ i j, tsupport (fun q ↦ δA q i j) ⊆ Ω ×ˢ Ioo 0 T)
    (hδθ_cd : ContDiff ℝ 1 δθ) (hδθ_cpt : HasCompactSupport δθ)
    (hδθ_ts : tsupport δθ ⊆ Ω ×ˢ Ioo 0 T)
    (hδlam_cd : ∀ i, ContDiff ℝ 1 (fun q ↦ δlam q i))
    (hδlam_cpt : ∀ i, HasCompactSupport (fun q ↦ δlam q i))
    (hδlam_ts : ∀ i, tsupport (fun q ↦ δlam q i) ⊆ Ω ×ˢ Ioo 0 T)
    (hδB_cd : ∀ i j, ContDiff ℝ 1 (fun q ↦ δB q i j))
    (hδB_cpt : ∀ i j, HasCompactSupport (fun q ↦ δB q i j))
    (hδB_ts : ∀ i j, tsupport (fun q ↦ δB q i j) ⊆ Ω ×ˢ Ioo 0 T) :
    nonlinearDislocFirstVariation ψ' V Ω T W α δA δB ρ δθ v δlam =
      ∫ p in Ω ×ˢ Ioo 0 T,
        ((∑ i : Fin 3, ∑ j : Fin 3,
            δA p i j * distortionEvolutionResidual V W α ρ v p i j) +
          δθ p * massBalanceResidual ρ v p +
          (∑ i : Fin 3, δlam p i * momentumBalanceResidual ψ' ρ v W p i) +
          (∑ i : Fin 3, ∑ j : Fin 3, δB p i j * incompatibilityResidual W α p i j)) := by
  let S := Ω ×ˢ Ioo 0 T
  have hS : IsOpen S := hΩ.prod isOpen_Ioo
  have hts_t : ∀ φ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ, tsupport (timePartial φ) ⊆ tsupport φ :=
    fun φ ↦ closure_minimal (fun p hp ↦ by
      by_contra h
      exact hp ((timePartial_congr_nhds (notMem_tsupport_iff_eventuallyEq.mp h)).trans
        (timePartial_zero p))) (isClosed_tsupport φ)
  have hts_s : ∀ (r : Fin 3) (φ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ),
      tsupport (spacePartial r φ) ⊆ tsupport φ := fun r φ ↦
    closure_minimal (fun p hp ↦ by
      by_contra h
      exact hp ((spacePartial_congr_nhds r (notMem_tsupport_iff_eventuallyEq.mp h)).trans
        (spacePartial_zero r p))) (isClosed_tsupport φ)
  have hint_cpt : ∀ {u φ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ},
      ContinuousOn u S → Continuous φ → HasCompactSupport φ → tsupport φ ⊆ S →
      IntegrableOn (fun p ↦ u p * φ p) S volume := by
    intro u φ hu hφ hφ_cpt hφ_ts
    have hu0 : ContDiffOn ℝ 0 u S := contDiffOn_zero.mpr hu
    exact ((hu0.contDiff_smul_of_tsupport_subset hS
      (contDiff_zero.mpr hφ).contDiffOn hφ_ts).continuous.integrable_of_hasCompactSupport
      hφ_cpt.smul_right).integrableOn.congr_fun (fun _ _ ↦ mul_comm _ _) hS.measurableSet
  have hint_t : ∀ {u φ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ},
      ContDiffOn ℝ 1 u S → ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ S →
      IntegrableOn (fun p ↦ u p * timePartial φ p + timePartial u p * φ p) S volume :=
    fun hu φ_cd hφ_cpt hφ_ts ↦
      (hint_cpt hu.continuousOn (contDiff_timePartial φ_cd (m := 0) (by norm_num)).continuous
        (HasCompactSupport.of_support_subset_isCompact hφ_cpt ((subset_tsupport _).trans (hts_t _)))
        ((hts_t _).trans hφ_ts)).add
        (hint_cpt (continuousOn_timePartial hΩ isOpen_Ioo hu) φ_cd.continuous hφ_cpt hφ_ts)
  have hint_s : ∀ (r : Fin 3) {u φ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ},
      ContDiffOn ℝ 1 u S → ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ S →
      IntegrableOn (fun p ↦ u p * spacePartial r φ p + spacePartial r u p * φ p) S volume :=
    fun r {u φ} hu φ_cd hφ_cpt hφ_ts ↦
      (hint_cpt hu.continuousOn (contDiff_spacePartial φ_cd (m := 0) (by norm_num) r).continuous
        (HasCompactSupport.of_support_subset_isCompact hφ_cpt
          ((subset_tsupport _).trans (hts_s r _))) ((hts_s r _).trans hφ_ts)).add
        (hint_cpt (continuousOn_spacePartial r hΩ isOpen_Ioo hu) φ_cd.continuous hφ_cpt hφ_ts)
  have hz_t : ∀ {u φ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ},
      ContDiffOn ℝ 1 u S → ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ S →
      (∫ p in S, (u p * timePartial φ p + timePartial u p * φ p)) = 0 := by
    intro u φ hu φ_cd hφ_cpt hφ_ts
    have h1 := hint_cpt hu.continuousOn
      (contDiff_timePartial φ_cd (m := 0) (by norm_num)).continuous
      (HasCompactSupport.of_support_subset_isCompact hφ_cpt ((subset_tsupport _).trans (hts_t φ)))
      ((hts_t φ).trans hφ_ts)
    have h2 := hint_cpt (continuousOn_timePartial hΩ isOpen_Ioo hu) φ_cd.continuous hφ_cpt hφ_ts
    rw [integral_add h1 h2,
      integral_prod_mul_timePartial_of_tsupport_subset hΩ hT hu φ_cd hφ_cpt hφ_ts]; ring
  have hz_s : ∀ (r : Fin 3) {u φ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ},
      ContDiffOn ℝ 1 u S → ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ S →
      (∫ p in S, (u p * spacePartial r φ p + spacePartial r u p * φ p)) = 0 := by
    intro r u φ hu φ_cd hφ_cpt hφ_ts
    have h1 := hint_cpt hu.continuousOn
      (contDiff_spacePartial φ_cd (m := 0) (by norm_num) r).continuous
      (HasCompactSupport.of_support_subset_isCompact hφ_cpt
        ((subset_tsupport _).trans (hts_s r φ))) ((hts_s r φ).trans hφ_ts)
    have h2 := hint_cpt (continuousOn_spacePartial r hΩ isOpen_Ioo hu) φ_cd.continuous hφ_cpt hφ_ts
    rw [integral_add h1 h2,
      integral_prod_mul_spacePartial_of_tsupport_subset hΩ r hu φ_cd hφ_cpt hφ_ts]; ring
  have hW_cd : ContDiffOn ℝ 1 W S := contDiffOn_pi.2 fun i ↦ contDiffOn_pi.2 fun j ↦ hW i j
  have hψ'W : ∀ k j, ContDiffOn ℝ 1 (fun q ↦ ψ' (W q) k j) S := fun k j ↦
    (contDiff_pi.1 (contDiff_pi.1 hψ' k) j).comp_contDiffOn hW_cd
  obtain ⟨hcL, hcR⟩ := continuousOn_dualPairing_and_residualPairing hΩ isOpen_Ioo hψ' hV
    (fun i j ↦ (hδA_cd i j).contDiffOn) hW hδθ_cd.contDiffOn hρ
    (fun i ↦ (hδlam_cd i).contDiffOn) hv (fun i j ↦ (hδB_cd i j).contDiffOn) hα
  let K_all := (⋃ i, ⋃ j, tsupport (fun q ↦ δA q i j)) ∪ tsupport δθ ∪
    (⋃ i, tsupport (fun q ↦ δlam q i)) ∪ (⋃ i, ⋃ j, tsupport (fun q ↦ δB q i j))
  have hK_cpt : IsCompact K_all :=
    (((isCompact_iUnion fun i ↦ isCompact_iUnion fun j ↦ hδA_cpt i j).union hδθ_cpt).union
      (isCompact_iUnion fun i ↦ hδlam_cpt i)).union
      (isCompact_iUnion fun i ↦ isCompact_iUnion fun j ↦ hδB_cpt i j)
  have hK_sub : K_all ⊆ S := union_subset (union_subset (union_subset
    (iUnion_subset fun i ↦ iUnion_subset fun j ↦ hδA_ts i j) hδθ_ts)
    (iUnion_subset fun i ↦ hδlam_ts i))
    (iUnion_subset fun i ↦ iUnion_subset fun j ↦ hδB_ts i j)
  have h_not_mem : ∀ {p}, p ∉ K_all →
      (∀ i j, p ∉ tsupport (fun q ↦ δA q i j)) ∧ (p ∉ tsupport δθ) ∧
      (∀ i, p ∉ tsupport (fun q ↦ δlam q i)) ∧ (∀ i j, p ∉ tsupport (fun q ↦ δB q i j)) := by
    intro p hpK
    refine ⟨fun i j hm ↦ hpK (Or.inl (Or.inl (Or.inl (mem_iUnion_of_mem i
        (mem_iUnion_of_mem (s := fun j ↦ tsupport (fun q ↦ δA q i j)) j hm))))),
      fun hm ↦ hpK (Or.inl (Or.inl (Or.inr hm))),
      fun i hm ↦ hpK (Or.inl (Or.inr (mem_iUnion_of_mem i hm))),
      fun i j hm ↦ hpK (Or.inr (mem_iUnion_of_mem i
        (mem_iUnion_of_mem (s := fun j ↦ tsupport (fun q ↦ δB q i j)) j hm)))⟩
  have hL_int : IntegrableOn (fun p ↦ nonlinearDislocDualPairing ψ' V
      (fun i j ↦ timePartial (fun q ↦ δA q i j) p) (δA p) (δB p) (W p) (α p)
      (fun j i l ↦ spacePartial j (fun q ↦ δA q i l) p)
      (fun r i j ↦ spacePartial r (fun q ↦ δB q i j) p) (timePartial δθ p) (ρ p)
      (fun k ↦ spacePartial k δθ p) (fun i ↦ timePartial (fun q ↦ δlam q i) p) (v p)
      (fun j i ↦ spacePartial j (fun q ↦ δlam q i) p)) S volume := by
    have h0 : ∀ p ∉ K_all,
        nonlinearDislocDualPairing ψ' V
          (fun i j ↦ timePartial (fun q ↦ δA q i j) p) (δA p) (δB p) (W p) (α p)
          (fun j i l ↦ spacePartial j (fun q ↦ δA q i l) p)
          (fun r i j ↦ spacePartial r (fun q ↦ δB q i j) p) (timePartial δθ p) (ρ p)
          (fun k ↦ spacePartial k δθ p) (fun i ↦ timePartial (fun q ↦ δlam q i) p) (v p)
          (fun j i ↦ spacePartial j (fun q ↦ δlam q i) p) = 0 := by
      intro p hpK
      obtain ⟨hmA, hmθ, hml, hmB⟩ := h_not_mem hpK
      have hdt : ∀ {f : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}, p ∉ tsupport f → timePartial f p = 0 :=
        fun hf ↦ (timePartial_congr_nhds (notMem_tsupport_iff_eventuallyEq.mp hf)).trans
          (timePartial_zero p)
      have hsp : ∀ (r : Fin 3) {f : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ},
          p ∉ tsupport f → spacePartial r f p = 0 := fun r {f} hf ↦
        (spacePartial_congr_nhds r (notMem_tsupport_iff_eventuallyEq.mp hf)).trans
          (spacePartial_zero r p)
      have hA0 : ∀ i j, δA p i j = 0 := fun i j ↦
        image_eq_zero_of_notMem_tsupport (f := fun q ↦ δA q i j) (hmA i j)
      have hB0 : ∀ i j, δB p i j = 0 := fun i j ↦
        image_eq_zero_of_notMem_tsupport (f := fun q ↦ δB q i j) (hmB i j)
      simp [nonlinearDislocDualPairing_apply, hdt, hsp, hmA, hmθ, hml, hmB, hA0, hB0]
    have hu := ((hcL.mono hK_sub).integrableOn_compact hK_cpt).union
      ((integrableOn_zero (μ := volume) (s := S \ K_all)).congr_fun
        (fun p hp ↦ (h0 p hp.2).symm) (hS.measurableSet.diff hK_cpt.isClosed.measurableSet))
    rwa [Set.union_sdiff_cancel hK_sub] at hu
  have hR_int : IntegrableOn (fun p ↦
      (∑ i : Fin 3, ∑ j : Fin 3, δA p i j * distortionEvolutionResidual V W α ρ v p i j) +
        δθ p * massBalanceResidual ρ v p +
        (∑ i : Fin 3, δlam p i * momentumBalanceResidual ψ' ρ v W p i) +
        (∑ i : Fin 3, ∑ j : Fin 3, δB p i j * incompatibilityResidual W α p i j)) S volume := by
    have h0 : ∀ p ∉ K_all,
        (∑ i : Fin 3, ∑ j : Fin 3, δA p i j * distortionEvolutionResidual V W α ρ v p i j) +
          δθ p * massBalanceResidual ρ v p +
          (∑ i : Fin 3, δlam p i * momentumBalanceResidual ψ' ρ v W p i) +
          (∑ i : Fin 3, ∑ j : Fin 3, δB p i j * incompatibilityResidual W α p i j) = 0 := by
      intro p hpK
      obtain ⟨hmA, hmθ, hml, hmB⟩ := h_not_mem hpK
      have hA0 : ∀ i j, δA p i j = 0 := fun i j ↦
        image_eq_zero_of_notMem_tsupport (f := fun q ↦ δA q i j) (hmA i j)
      have hB0 : ∀ i j, δB p i j = 0 := fun i j ↦
        image_eq_zero_of_notMem_tsupport (f := fun q ↦ δB q i j) (hmB i j)
      have hθ0 : δθ p = 0 := image_eq_zero_of_notMem_tsupport hmθ
      have hl0 : ∀ i, δlam p i = 0 := fun i ↦
        image_eq_zero_of_notMem_tsupport (f := fun q ↦ δlam q i) (hml i)
      simp [hA0, hB0, hθ0, hl0]
    have hu := ((hcR.mono hK_sub).integrableOn_compact hK_cpt).union
      ((integrableOn_zero (μ := volume) (s := S \ K_all)).congr_fun
        (fun p hp ↦ (h0 p hp.2).symm) (hS.measurableSet.diff hK_cpt.isClosed.measurableSet))
    rwa [Set.union_sdiff_cancel hK_sub] at hu
  rw [nonlinearDislocFirstVariation_apply, ← sub_eq_zero, ← integral_sub hL_int hR_int]
  simp_rw [dualPairing_sub_residualPairing_eq_productRules ψ' V δA W δB α δθ ρ δlam v]
  rw [integral_neg, neg_eq_zero]
  have hint_add2 : ∀ {f g : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ},
      IntegrableOn f S volume → IntegrableOn g S volume →
      (∫ p in S, f p) = 0 → (∫ p in S, g p) = 0 →
      (∫ p in S, (f p + g p)) = 0 := fun hf hg hzf hzg ↦ by
    rw [integral_add hf hg, hzf, hzg, add_zero]
  have hi1 := integrableOn_sum2 fun i j ↦ hint_t (hW i j) (hδA_cd i j) (hδA_cpt i j) (hδA_ts i j)
  have hi2 := integrableOn_sum3 fun i j k ↦
    hint_s j ((hW i k).mul (hv k)) (hδA_cd i j) (hδA_cpt i j) (hδA_ts i j)
  have hi3 := hint_t hρ hδθ_cd hδθ_cpt hδθ_ts
  have hi4 := integrableOn_sum1 fun k ↦ hint_s k (hρ.mul (hv k)) hδθ_cd hδθ_cpt hδθ_ts
  have hi5 := integrableOn_sum1 fun i ↦
    hint_t (hρ.mul (hv i)) (hδlam_cd i) (hδlam_cpt i) (hδlam_ts i)
  have hi6 := integrableOn_sum2 fun i j ↦
    hint_s j ((hρ.mul (hv i)).mul (hv j)) (hδlam_cd i) (hδlam_cpt i) (hδlam_ts i)
  have hi7 := integrableOn_sum3 fun i j k ↦
    hint_s j ((hρ.mul (hW k i)).mul (hψ'W k j)) (hδlam_cd i) (hδlam_cpt i) (hδlam_ts i)
  have hi8 := integrableOn_sum4 fun i j r s ↦
    hint_s r ((contDiffOn_const (c := leviCivita j r s)).mul (hW i s))
      (hδB_cd i j) (hδB_cpt i j) (hδB_ts i j)
  have hz1 := integral_sum2_eq_zero
    (fun i j ↦ hint_t (hW i j) (hδA_cd i j) (hδA_cpt i j) (hδA_ts i j))
    (fun i j ↦ hz_t (hW i j) (hδA_cd i j) (hδA_cpt i j) (hδA_ts i j))
  have hz2 := integral_sum3_eq_zero
    (fun i j k ↦ hint_s j ((hW i k).mul (hv k)) (hδA_cd i j) (hδA_cpt i j) (hδA_ts i j))
    (fun i j k ↦ hz_s j ((hW i k).mul (hv k)) (hδA_cd i j) (hδA_cpt i j) (hδA_ts i j))
  have hz3 := hz_t hρ hδθ_cd hδθ_cpt hδθ_ts
  have hz4 := integral_sum1_eq_zero (fun k ↦ hint_s k (hρ.mul (hv k)) hδθ_cd hδθ_cpt hδθ_ts)
    (fun k ↦ hz_s k (hρ.mul (hv k)) hδθ_cd hδθ_cpt hδθ_ts)
  have hz5 := integral_sum1_eq_zero
    (fun i ↦ hint_t (hρ.mul (hv i)) (hδlam_cd i) (hδlam_cpt i) (hδlam_ts i))
    (fun i ↦ hz_t (hρ.mul (hv i)) (hδlam_cd i) (hδlam_cpt i) (hδlam_ts i))
  have hz6 := integral_sum2_eq_zero
    (fun i j ↦ hint_s j ((hρ.mul (hv i)).mul (hv j)) (hδlam_cd i) (hδlam_cpt i) (hδlam_ts i))
    (fun i j ↦ hz_s j ((hρ.mul (hv i)).mul (hv j)) (hδlam_cd i) (hδlam_cpt i) (hδlam_ts i))
  have hz7 := integral_sum3_eq_zero
    (fun i j k ↦
      hint_s j ((hρ.mul (hW k i)).mul (hψ'W k j)) (hδlam_cd i) (hδlam_cpt i) (hδlam_ts i))
    (fun i j k ↦
      hz_s j ((hρ.mul (hW k i)).mul (hψ'W k j)) (hδlam_cd i) (hδlam_cpt i) (hδlam_ts i))
  have hz8 := integral_sum4_eq_zero
    (fun i j r s ↦
      hint_s r ((contDiffOn_const (c := leviCivita j r s)).mul (hW i s))
        (hδB_cd i j) (hδB_cpt i j) (hδB_ts i j))
    (fun i j r s ↦
      hz_s r ((contDiffOn_const (c := leviCivita j r s)).mul (hW i s))
        (hδB_cd i j) (hδB_cpt i j) (hδB_ts i j))
  exact hint_add2
    ((((((hi1.add hi2).add hi3).add hi4).add hi5).add hi6).add hi7) hi8
    (hint_add2
      (((((hi1.add hi2).add hi3).add hi4).add hi5).add hi6) hi7
      (hint_add2
        ((((hi1.add hi2).add hi3).add hi4).add hi5) hi6
        (hint_add2
          (((hi1.add hi2).add hi3).add hi4) hi5
          (hint_add2
            ((hi1.add hi2).add hi3) hi4
            (hint_add2
              (hi1.add hi2) hi3
              (hint_add2 hi1 hi2 hz1 hz2)
              hz3)
            hz4)
          hz5)
        hz6)
      hz7)
    hz8

/-- **Euler--Lagrange recovery for the nonlinear dislocation PDE system**: if
`nonlinearDislocFirstVariation` ($\delta S_H$) vanishes for all smooth compactly supported
variations $(\delta A, \delta \theta, \delta \lambda, \delta B)$ in $\Omega \times (0, T)$,
then $(W, \rho, v, \alpha)$ is a `IsNonlinearDislocationSolution` on $\Omega \times (0, T)$. -/
theorem isNonlinearDislocationSolution_of_stationary_dualAction
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {T : ℝ} (hΩ : IsOpen Ω) (hT : 0 < T)
    {ψ' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ}
    {V : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ}
    (hψ' : ContDiff ℝ 1 ψ') (hV : ContDiff ℝ 1 (fun q :
      (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × ℝ ↦ V q.1 q.2.1 q.2.2))
    {W α : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ}
    {ρ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    {v : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ}
    (hW : ∀ i j, ContDiffOn ℝ 1 (fun q ↦ W q i j) (Ω ×ˢ Ioo 0 T))
    (hρ : ContDiffOn ℝ 1 ρ (Ω ×ˢ Ioo 0 T))
    (hv : ∀ i, ContDiffOn ℝ 1 (fun q ↦ v q i) (Ω ×ˢ Ioo 0 T))
    (hα : ∀ i j, ContDiffOn ℝ 1 (fun q ↦ α q i j) (Ω ×ˢ Ioo 0 T))
    (hstat : ∀ (δA δB : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ)
      (δθ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ)
      (δlam : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ),
      (∀ i j, ContDiff ℝ ∞ (fun q ↦ δA q i j)) →
      (∀ i j, HasCompactSupport (fun q ↦ δA q i j)) →
      (∀ i j, tsupport (fun q ↦ δA q i j) ⊆ Ω ×ˢ Ioo 0 T) →
      ContDiff ℝ ∞ δθ → HasCompactSupport δθ → tsupport δθ ⊆ Ω ×ˢ Ioo 0 T →
      (∀ i, ContDiff ℝ ∞ (fun q ↦ δlam q i)) →
      (∀ i, HasCompactSupport (fun q ↦ δlam q i)) →
      (∀ i, tsupport (fun q ↦ δlam q i) ⊆ Ω ×ˢ Ioo 0 T) →
      (∀ i j, ContDiff ℝ ∞ (fun q ↦ δB q i j)) →
      (∀ i j, HasCompactSupport (fun q ↦ δB q i j)) →
      (∀ i j, tsupport (fun q ↦ δB q i j) ⊆ Ω ×ˢ Ioo 0 T) →
      nonlinearDislocFirstVariation ψ' V Ω T W α δA δB ρ δθ v δlam = 0) :
    IsNonlinearDislocationSolution ψ' V Ω T W α ρ v := by
  let S := Ω ×ˢ Ioo 0 T
  have hS : IsOpen S := hΩ.prod isOpen_Ioo
  have hW_cd : ContDiffOn ℝ 1 W S := contDiffOn_pi.2 fun i ↦ contDiffOn_pi.2 fun j ↦ hW i j
  have hψ'W : ∀ k j, ContDiffOn ℝ 1 (fun q ↦ ψ' (W q) k j) S := fun k j ↦
    (contDiff_pi.1 (contDiff_pi.1 hψ' k) j).comp_contDiffOn hW_cd
  have hV_cd : ContDiffOn ℝ 1 (fun q ↦ V (α q) (W q) (ρ q)) S :=
    hV.comp_contDiffOn ((contDiffOn_pi.2 fun i ↦ contDiffOn_pi.2 fun j ↦ hα i j).prodMk
      (hW_cd.prodMk hρ))
  have hV_c : ∀ s, ContinuousOn (fun q ↦ V (α q) (W q) (ρ q) s) S := fun s ↦
    (contDiffOn_pi.1 hV_cd s).continuousOn
  have hsum3_c : ∀ {f : Fin 3 → EuclideanSpace ℝ (Fin 3) × ℝ → ℝ},
      (∀ k, ContinuousOn (f k) S) → ContinuousOn (fun q ↦ ∑ k : Fin 3, f k q) S := fun hf ↦ by
    simp only [Fin.sum_univ_three]; exact ((hf 0).add (hf 1)).add (hf 2)
  let single2 : Fin 3 → Fin 3 → (EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) →
      EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ :=
    fun i₀ j₀ φ q i j ↦ if i = i₀ ∧ j = j₀ then φ q else 0
  have h2_cd : ∀ i₀ j₀ {φ}, ContDiff ℝ ∞ φ → ∀ i j, ContDiff ℝ ∞ (fun q ↦ single2 i₀ j₀ φ q i j) :=
    fun i₀ j₀ φ hφ i j ↦ by by_cases h : i = i₀ ∧ j = j₀ <;> simp [single2, h, hφ, contDiff_const]
  have h2_cpt : ∀ i₀ j₀ {φ}, HasCompactSupport φ →
      ∀ i j, HasCompactSupport (fun q ↦ single2 i₀ j₀ φ q i j) :=
    fun i₀ j₀ φ hφ i j ↦ by
      by_cases h : i = i₀ ∧ j = j₀
      · simpa [single2, h] using hφ
      · simp only [single2, h, ↓reduceIte]; exact HasCompactSupport.zero
  have h2_ts : ∀ i₀ j₀ {φ}, tsupport φ ⊆ S →
      ∀ i j, tsupport (fun q ↦ single2 i₀ j₀ φ q i j) ⊆ S := fun i₀ j₀ φ hφ i j ↦ by
    by_cases h : i = i₀ ∧ j = j₀
    · simpa [single2, h] using hφ
    · simp [single2, h]
  let single1 : Fin 3 → (EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) →
      EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ :=
    fun i₀ φ q i ↦ if i = i₀ then φ q else 0
  have h1_cd : ∀ i₀ {φ}, ContDiff ℝ ∞ φ → ∀ i, ContDiff ℝ ∞ (fun q ↦ single1 i₀ φ q i) :=
    fun i₀ φ hφ i ↦ by by_cases h : i = i₀ <;> simp [single1, h, hφ, contDiff_const]
  have h1_cpt : ∀ i₀ {φ}, HasCompactSupport φ →
      ∀ i, HasCompactSupport (fun q ↦ single1 i₀ φ q i) :=
    fun i₀ φ hφ i ↦ by
      by_cases h : i = i₀
      · simpa [single1, h] using hφ
      · simp only [single1, h, ↓reduceIte]; exact HasCompactSupport.zero
  have h1_ts : ∀ i₀ {φ}, tsupport φ ⊆ S →
      ∀ i, tsupport (fun q ↦ single1 i₀ φ q i) ⊆ S := fun i₀ φ hφ i ↦ by
    by_cases h : i = i₀
    · simpa [single1, h] using hφ
    · simp [single1, h]
  have hts0 : tsupport (0 : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) ⊆ S := by
    rw [tsupport_zero]; exact empty_subset _
  have hz2_cd : ∀ i j, ContDiff ℝ ∞ (fun q ↦
      (0 : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ) q i j) := fun _ _ ↦ contDiff_const
  have hz2_cd1 : ∀ i j, ContDiff ℝ 1 (fun q ↦
      (0 : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ) q i j) := fun _ _ ↦ contDiff_const
  have hz2_cpt : ∀ i j, HasCompactSupport (fun q ↦
      (0 : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ) q i j) :=
    fun _ _ ↦ HasCompactSupport.zero
  have hz2_ts : ∀ i j, tsupport (fun q ↦
      (0 : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ) q i j) ⊆ S := fun _ _ ↦ hts0
  have hz1_cd : ∀ i, ContDiff ℝ ∞ (fun q ↦
      (0 : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ) q i) := fun _ ↦ contDiff_const
  have hz1_cd1 : ∀ i, ContDiff ℝ 1 (fun q ↦
      (0 : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ) q i) := fun _ ↦ contDiff_const
  have hz1_cpt : ∀ i, HasCompactSupport (fun q ↦
      (0 : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ) q i) := fun _ ↦ HasCompactSupport.zero
  have hz1_ts : ∀ i, tsupport (fun q ↦
      (0 : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ) q i) ⊆ S := fun _ ↦ hts0
  have hinc_eq : ∀ i₀ j₀ : Fin 3, ∀ p ∈ S, incompatibilityResidual W α p i₀ j₀ = 0 := by
    intro i₀ j₀ p hp
    have hcont : ContinuousOn (fun q ↦ incompatibilityResidual W α q i₀ j₀) S := by
      simp only [incompatibilityResidual_apply]
      exact (hsum3_c fun r ↦ hsum3_c fun s ↦
        continuousOn_const.mul (continuousOn_spacePartial r hΩ isOpen_Ioo (hW i₀ s))).add
        (hα i₀ j₀).continuousOn
    refine eq_zero_on_prod_of_integral_contDiff_mul_eq_zero hΩ hcont
      (fun φ hφ hφ_cpt hφ_ts ↦ ?_) p.1 hp.1 p.2 hp.2
    have h0 := hstat 0 (single2 i₀ j₀ φ) 0 0 hz2_cd hz2_cpt hz2_ts contDiff_const
      HasCompactSupport.zero hts0 hz1_cd hz1_cpt hz1_ts
      (h2_cd i₀ j₀ hφ) (h2_cpt i₀ j₀ hφ_cpt) (h2_ts i₀ j₀ hφ_ts)
    rw [nonlinearDislocFirstVariation_eq_integral_residual_pairing (δθ := 0)
      hΩ hT hψ' hV hW hρ hv hα
      hz2_cd1 hz2_cpt hz2_ts contDiff_const HasCompactSupport.zero hts0 hz1_cd1 hz1_cpt hz1_ts
      (fun i j ↦ (h2_cd i₀ j₀ hφ i j).of_le (by simp))
      (h2_cpt i₀ j₀ hφ_cpt) (h2_ts i₀ j₀ hφ_ts)] at h0
    have hsimp : (∫ q in S, ((∑ i : Fin 3, ∑ j : Fin 3,
          (0 : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ) q i j *
            distortionEvolutionResidual V W α ρ v q i j) +
        (0 : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) q * massBalanceResidual ρ v q +
        (∑ i : Fin 3, (0 : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ) q i *
          momentumBalanceResidual ψ' ρ v W q i) +
        (∑ i : Fin 3, ∑ j : Fin 3,
          single2 i₀ j₀ φ q i j * incompatibilityResidual W α q i j))) =
        ∫ q in S, incompatibilityResidual W α q i₀ j₀ * φ q := by
      refine setIntegral_congr_fun hS.measurableSet fun q _ ↦ ?_
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
      fin_cases i₀ <;> fin_cases j₀ <;> simp [single2, Fin.sum_univ_three] <;> ring
    rwa [hsimp] at h0
  have hdist_eq : ∀ i₀ j₀ : Fin 3, ∀ p ∈ S,
      distortionEvolutionResidual V W α ρ v p i₀ j₀ = 0 := by
    intro i₀ j₀ p hp
    have hcont : ContinuousOn (fun q ↦ distortionEvolutionResidual V W α ρ v q i₀ j₀) S := by
      simp only [distortionEvolutionResidual_apply]
      exact (((continuousOn_timePartial hΩ isOpen_Ioo (hW i₀ j₀)).add
        (hsum3_c fun k ↦ continuousOn_spacePartial j₀ hΩ isOpen_Ioo ((hW i₀ k).mul (hv k)))).sub
        (hsum3_c fun k ↦ hsum3_c fun r ↦
          (((hv k).continuousOn.mul continuousOn_const).mul (hα i₀ r).continuousOn))).sub
        (hsum3_c fun r ↦ hsum3_c fun s ↦
          ((continuousOn_const.mul (hα i₀ r).continuousOn).mul (hV_c s)))
    refine eq_zero_on_prod_of_integral_contDiff_mul_eq_zero hΩ hcont
      (fun φ hφ hφ_cpt hφ_ts ↦ ?_) p.1 hp.1 p.2 hp.2
    have h0 := hstat (single2 i₀ j₀ φ) 0 0 0 (h2_cd i₀ j₀ hφ) (h2_cpt i₀ j₀ hφ_cpt)
      (h2_ts i₀ j₀ hφ_ts) contDiff_const HasCompactSupport.zero hts0
      hz1_cd hz1_cpt hz1_ts hz2_cd hz2_cpt hz2_ts
    rw [nonlinearDislocFirstVariation_eq_integral_residual_pairing (δθ := 0)
      hΩ hT hψ' hV hW hρ hv hα
      (fun i j ↦ (h2_cd i₀ j₀ hφ i j).of_le (by simp)) (h2_cpt i₀ j₀ hφ_cpt) (h2_ts i₀ j₀ hφ_ts)
      contDiff_const HasCompactSupport.zero hts0
      hz1_cd1 hz1_cpt hz1_ts hz2_cd1 hz2_cpt hz2_ts] at h0
    have hsimp : (∫ q in S, ((∑ i : Fin 3, ∑ j : Fin 3,
          single2 i₀ j₀ φ q i j * distortionEvolutionResidual V W α ρ v q i j) +
        (0 : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) q * massBalanceResidual ρ v q +
        (∑ i : Fin 3, (0 : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ) q i *
          momentumBalanceResidual ψ' ρ v W q i) +
        (∑ i : Fin 3, ∑ j : Fin 3, (0 : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ) q i j *
          incompatibilityResidual W α q i j))) =
        ∫ q in S, distortionEvolutionResidual V W α ρ v q i₀ j₀ * φ q := by
      refine setIntegral_congr_fun hS.measurableSet fun q _ ↦ ?_
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      fin_cases i₀ <;> fin_cases j₀ <;> simp [single2, Fin.sum_univ_three] <;> ring
    rwa [hsimp] at h0
  have hmass_eq : ∀ p ∈ S, massBalanceResidual ρ v p = 0 := by
    intro p hp
    have hcont : ContinuousOn (massBalanceResidual ρ v) S := by
      simp only [massBalanceResidual_def, massBalanceResidual_apply]
      exact (continuousOn_timePartial hΩ isOpen_Ioo hρ).add
        (hsum3_c fun k ↦ continuousOn_spacePartial k hΩ isOpen_Ioo (hρ.mul (hv k)))
    refine eq_zero_on_prod_of_integral_contDiff_mul_eq_zero hΩ hcont
      (fun φ hφ hφ_cpt hφ_ts ↦ ?_) p.1 hp.1 p.2 hp.2
    have h0 := hstat 0 0 φ 0 hz2_cd hz2_cpt hz2_ts hφ hφ_cpt hφ_ts
      hz1_cd hz1_cpt hz1_ts hz2_cd hz2_cpt hz2_ts
    rw [nonlinearDislocFirstVariation_eq_integral_residual_pairing hΩ hT hψ' hV hW hρ hv hα
      hz2_cd1 hz2_cpt hz2_ts (hφ.of_le (by simp)) hφ_cpt hφ_ts
      hz1_cd1 hz1_cpt hz1_ts hz2_cd1 hz2_cpt hz2_ts] at h0
    have hsimp : (∫ q in S, ((∑ i : Fin 3, ∑ j : Fin 3,
          (0 : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ) q i j *
            distortionEvolutionResidual V W α ρ v q i j) +
        φ q * massBalanceResidual ρ v q +
        (∑ i : Fin 3, (0 : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ) q i *
          momentumBalanceResidual ψ' ρ v W q i) +
        (∑ i : Fin 3, ∑ j : Fin 3, (0 : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ) q i j *
          incompatibilityResidual W α q i j))) =
        ∫ q in S, massBalanceResidual ρ v q * φ q := by
      refine setIntegral_congr_fun hS.measurableSet fun q _ ↦ ?_
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, add_zero]; ring
    rwa [hsimp] at h0
  have hmom_eq : ∀ i₀ : Fin 3, ∀ p ∈ S, momentumBalanceResidual ψ' ρ v W p i₀ = 0 := by
    intro i₀ p hp
    have hcont : ContinuousOn (fun q ↦ momentumBalanceResidual ψ' ρ v W q i₀) S := by
      simp only [momentumBalanceResidual_apply]
      exact ((continuousOn_timePartial hΩ isOpen_Ioo (hρ.mul (hv i₀))).add
        (hsum3_c fun j ↦
          continuousOn_spacePartial j hΩ isOpen_Ioo ((hρ.mul (hv i₀)).mul (hv j)))).add
        (hsum3_c fun j ↦ hsum3_c fun k ↦
          continuousOn_spacePartial j hΩ isOpen_Ioo ((hρ.mul (hW k i₀)).mul (hψ'W k j)))
    refine eq_zero_on_prod_of_integral_contDiff_mul_eq_zero hΩ hcont
      (fun φ hφ hφ_cpt hφ_ts ↦ ?_) p.1 hp.1 p.2 hp.2
    have h0 := hstat 0 0 0 (single1 i₀ φ) hz2_cd hz2_cpt hz2_ts contDiff_const
      HasCompactSupport.zero hts0 (h1_cd i₀ hφ) (h1_cpt i₀ hφ_cpt) (h1_ts i₀ hφ_ts)
      hz2_cd hz2_cpt hz2_ts
    rw [nonlinearDislocFirstVariation_eq_integral_residual_pairing (δθ := 0)
      hΩ hT hψ' hV hW hρ hv hα
      hz2_cd1 hz2_cpt hz2_ts contDiff_const HasCompactSupport.zero hts0
      (fun i ↦ (h1_cd i₀ hφ i).of_le (by simp)) (h1_cpt i₀ hφ_cpt) (h1_ts i₀ hφ_ts)
      hz2_cd1 hz2_cpt hz2_ts] at h0
    have hsimp : (∫ q in S, ((∑ i : Fin 3, ∑ j : Fin 3,
          (0 : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ) q i j *
            distortionEvolutionResidual V W α ρ v q i j) +
        (0 : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) q * massBalanceResidual ρ v q +
        (∑ i : Fin 3, single1 i₀ φ q i * momentumBalanceResidual ψ' ρ v W q i) +
        (∑ i : Fin 3, ∑ j : Fin 3, (0 : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ) q i j *
          incompatibilityResidual W α q i j))) =
        ∫ q in S, momentumBalanceResidual ψ' ρ v W q i₀ * φ q := by
      refine setIntegral_congr_fun hS.measurableSet fun q _ ↦ ?_
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
      fin_cases i₀ <;> simp [single1, Fin.sum_univ_three] <;> ring
    rwa [hsimp] at h0
  exact isNonlinearDislocationSolution_iff.mpr fun p hp ↦
    ⟨fun i j ↦ hinc_eq i j p hp, fun i j ↦ hdist_eq i j p hp,
      hmass_eq p hp, fun i ↦ hmom_eq i p hp⟩

/-- **Combined envelope-derivative Euler--Lagrange theorem**: if the directional derivative
$\left.\frac{d}{d\varepsilon}\right|_{\varepsilon=0} \widehat{S}_H[D + \varepsilon \delta D,
U_\varepsilon]$ vanishes along stationary primal response curves $U_\varepsilon$ for every
smooth compactly supported variation $\delta D$ in $\Omega \times (0, T)$, then $U_0$ is a
`IsNonlinearDislocationSolution` on $\Omega \times (0, T)$. -/
theorem isNonlinearDislocationSolution_of_deriv_dualAction_eq_zero
    {Ω U : Set (EuclideanSpace ℝ (Fin 3))} {J : Set ℝ} {T : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hT : 0 < T)
    (hU : IsOpen U) (hJ : IsOpen J) (hsub : closure Ω ×ˢ Icc 0 T ⊆ U ×ˢ J)
    {ψ' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ}
    {ψ'' : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ}
    {V : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ}
    {dVdα dVdW : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → Fin 3 → Fin 3 → ℝ}
    {dVdρ : (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ}
    {H : (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ}
    {dHdW dHdα : (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ}
    {dHdρ : (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ}
    {dHdv : (Fin 3 → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → ℝ}
    (hψ'_cd : ContDiff ℝ 1 ψ')
    (hψ'_deriv : ∀ U₀ (dW : Fin 3 → Fin 3 → ℝ) k j,
      fderiv ℝ ψ' U₀ dW k j = ∑ l : Fin 3, ∑ p : Fin 3, ψ'' U₀ k j l p * dW l p)
    (hV_cd : ContDiff ℝ 1 (fun q :
      (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × ℝ ↦ V q.1 q.2.1 q.2.2))
    (hV_deriv : ∀ α₀ W₀ ρ₀ dα dW dρ s,
      fderiv ℝ (fun q : (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × ℝ ↦ V q.1 q.2.1 q.2.2)
        (α₀, W₀, ρ₀) (dα, dW, dρ) s =
        (∑ l : Fin 3, ∑ p : Fin 3, dVdα α₀ W₀ ρ₀ s l p * dα l p) +
        (∑ l : Fin 3, ∑ p : Fin 3, dVdW α₀ W₀ ρ₀ s l p * dW l p) +
        dVdρ α₀ W₀ ρ₀ s * dρ)
    (hH_cd : ContDiff ℝ 1 (fun q :
      (Fin 3 → Fin 3 → ℝ) × ℝ × (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) ↦ H q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hH_deriv : ∀ W₀ ρ₀ v₀ α₀ dW dρ dv dα,
      fderiv ℝ (fun q : (Fin 3 → Fin 3 → ℝ) × ℝ × (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) ↦
        H q.1 q.2.1 q.2.2.1 q.2.2.2) (W₀, ρ₀, v₀, α₀) (dW, dρ, dv, dα) =
        (∑ l : Fin 3, ∑ p : Fin 3, dHdW W₀ ρ₀ v₀ α₀ l p * dW l p) +
        dHdρ W₀ ρ₀ v₀ α₀ * dρ +
        (∑ p : Fin 3, dHdv W₀ ρ₀ v₀ α₀ p * dv p) +
        (∑ l : Fin 3, ∑ p : Fin 3, dHdα W₀ ρ₀ v₀ α₀ l p * dα l p))
    (hψ''_c : ∀ k j l p, Continuous (fun U₀ ↦ ψ'' U₀ k j l p))
    (hdVdα_c : ∀ s l p, Continuous (fun q :
      (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × ℝ ↦ dVdα q.1 q.2.1 q.2.2 s l p))
    (hdVdW_c : ∀ s l p, Continuous (fun q :
      (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × ℝ ↦ dVdW q.1 q.2.1 q.2.2 s l p))
    (hdVdρ_c : ∀ s, Continuous (fun q :
      (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × ℝ ↦ dVdρ q.1 q.2.1 q.2.2 s))
    (hdHdW_c : ∀ l p, Continuous (fun q :
      (Fin 3 → Fin 3 → ℝ) × ℝ × (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) ↦
        dHdW q.1 q.2.1 q.2.2.1 q.2.2.2 l p))
    (hdHdρ_c : Continuous (fun q :
      (Fin 3 → Fin 3 → ℝ) × ℝ × (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) ↦
        dHdρ q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hdHdv_c : ∀ p, Continuous (fun q :
      (Fin 3 → Fin 3 → ℝ) × ℝ × (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) ↦
        dHdv q.1 q.2.1 q.2.2.1 q.2.2.2 p))
    (hdHdα_c : ∀ l p, Continuous (fun q :
      (Fin 3 → Fin 3 → ℝ) × ℝ × (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) ↦
        dHdα q.1 q.2.1 q.2.2.1 q.2.2.2 l p))
    {A B : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ}
    {θ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    {lam : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun q ↦ A q i j) (U ×ˢ J))
    (hθ : ContDiffOn ℝ 1 θ (U ×ˢ J))
    (hlam : ∀ i, ContDiffOn ℝ 1 (fun q ↦ lam q i) (U ×ˢ J))
    (hB : ∀ i j, ContDiffOn ℝ 1 (fun q ↦ B q i j) (U ×ˢ J))
    {W₀ α₀ : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ}
    {ρ₀ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    {v₀ : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ}
    (hW₀ : ∀ i j, ContDiffOn ℝ 1 (fun q ↦ W₀ q i j) (Ω ×ˢ Ioo 0 T))
    (hρ₀ : ContDiffOn ℝ 1 ρ₀ (Ω ×ˢ Ioo 0 T))
    (hv₀ : ∀ i, ContDiffOn ℝ 1 (fun q ↦ v₀ q i) (Ω ×ˢ Ioo 0 T))
    (hα₀ : ∀ i j, ContDiffOn ℝ 1 (fun q ↦ α₀ q i j) (Ω ×ˢ Ioo 0 T))
    (hstat0 : ∀ p ∈ closure Ω ×ˢ Icc 0 T,
      IsNonlinearDislocStationary ψ' ψ'' V dVdα dVdW dVdρ dHdW dHdα dHdρ dHdv
        (fun i j ↦ timePartial (fun q ↦ A q i j) p)
        (fun j i l ↦ spacePartial j (fun q ↦ A q i l) p)
        (A p) (timePartial θ p) (fun k ↦ spacePartial k θ p)
        (fun i ↦ timePartial (fun q ↦ lam q i) p)
        (fun j i ↦ spacePartial j (fun q ↦ lam q i) p)
        (fun r i j ↦ spacePartial r (fun q ↦ B q i j) p)
        (B p) (W₀ p) (ρ₀ p) (v₀ p) (α₀ p))
    (hderiv0 : ∀ (δA δB : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ)
      (δθ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ)
      (δlam : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ),
      (∀ i j, ContDiff ℝ ∞ (fun q ↦ δA q i j)) →
      (∀ i j, HasCompactSupport (fun q ↦ δA q i j)) →
      (∀ i j, tsupport (fun q ↦ δA q i j) ⊆ Ω ×ˢ Ioo 0 T) →
      ContDiff ℝ ∞ δθ → HasCompactSupport δθ → tsupport δθ ⊆ Ω ×ˢ Ioo 0 T →
      (∀ i, ContDiff ℝ ∞ (fun q ↦ δlam q i)) →
      (∀ i, HasCompactSupport (fun q ↦ δlam q i)) →
      (∀ i, tsupport (fun q ↦ δlam q i) ⊆ Ω ×ˢ Ioo 0 T) →
      (∀ i j, ContDiff ℝ ∞ (fun q ↦ δB q i j)) →
      (∀ i j, HasCompactSupport (fun q ↦ δB q i j)) →
      (∀ i j, tsupport (fun q ↦ δB q i j) ⊆ Ω ×ˢ Ioo 0 T) →
      ∃ (Wε αε W'ε α'ε : ℝ → EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ)
        (ρε ρ'ε : ℝ → EuclideanSpace ℝ (Fin 3) × ℝ → ℝ)
        (vε v'ε : ℝ → EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ),
        Wε 0 = W₀ ∧ ρε 0 = ρ₀ ∧ vε 0 = v₀ ∧ αε 0 = α₀ ∧
        (∀ i j, ContinuousOn (fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) ↦ Wε q.1 q.2 i j)
          (univ ×ˢ (closure Ω ×ˢ Icc 0 T))) ∧
        ContinuousOn (fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) ↦ ρε q.1 q.2)
          (univ ×ˢ (closure Ω ×ˢ Icc 0 T)) ∧
        (∀ i, ContinuousOn (fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) ↦ vε q.1 q.2 i)
          (univ ×ˢ (closure Ω ×ˢ Icc 0 T))) ∧
        (∀ i j, ContinuousOn (fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) ↦ αε q.1 q.2 i j)
          (univ ×ˢ (closure Ω ×ˢ Icc 0 T))) ∧
        (∀ i j, ContinuousOn (fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) ↦ W'ε q.1 q.2 i j)
          (univ ×ˢ (closure Ω ×ˢ Icc 0 T))) ∧
        ContinuousOn (fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) ↦ ρ'ε q.1 q.2)
          (univ ×ˢ (closure Ω ×ˢ Icc 0 T)) ∧
        (∀ i, ContinuousOn (fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) ↦ v'ε q.1 q.2 i)
          (univ ×ˢ (closure Ω ×ˢ Icc 0 T))) ∧
        (∀ i j, ContinuousOn (fun q : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) ↦ α'ε q.1 q.2 i j)
          (univ ×ˢ (closure Ω ×ˢ Icc 0 T))) ∧
        (∀ p ∈ closure Ω ×ˢ Icc 0 T, ∀ ε i j,
          HasDerivAt (fun s ↦ Wε s p i j) (W'ε ε p i j) ε) ∧
        (∀ p ∈ closure Ω ×ˢ Icc 0 T, ∀ ε, HasDerivAt (fun s ↦ ρε s p) (ρ'ε ε p) ε) ∧
        (∀ p ∈ closure Ω ×ˢ Icc 0 T, ∀ ε i, HasDerivAt (fun s ↦ vε s p i) (v'ε ε p i) ε) ∧
        (∀ p ∈ closure Ω ×ˢ Icc 0 T, ∀ ε i j,
          HasDerivAt (fun s ↦ αε s p i j) (α'ε ε p i j) ε) ∧
        HasDerivAt
          (fun ε ↦ nonlinearDislocPreAction ψ' V H Ω T
            (fun q i j ↦ A q i j + ε * δA q i j) (Wε ε)
            (fun q i j ↦ B q i j + ε * δB q i j) (αε ε)
            (fun q ↦ θ q + ε * δθ q) (ρε ε)
            (fun q i ↦ lam q i + ε * δlam q i) (vε ε))
          0 0) :
    IsNonlinearDislocationSolution ψ' V Ω T W₀ α₀ ρ₀ v₀ := by
  refine isNonlinearDislocationSolution_of_stationary_dualAction hΩ_open hT hψ'_cd hV_cd
    hW₀ hρ₀ hv₀ hα₀ fun δA δB δθ δlam hδA_cd hδA_cpt hδA_ts hδθ_cd hδθ_cpt hδθ_ts
      hδlam_cd hδlam_cpt hδlam_ts hδB_cd hδB_cpt hδB_ts ↦ ?_
  obtain ⟨Wε, αε, W'ε, α'ε, ρε, ρ'ε, vε, v'ε, rfl, rfl, rfl, rfl,
    hWε_c, hρε_c, hvε_c, hαε_c, hW'ε_c, hρ'ε_c, hv'ε_c, hα'ε_c,
    hWε_d, hρε_d, hvε_d, hαε_d, hd0⟩ :=
    hderiv0 δA δB δθ δlam hδA_cd hδA_cpt hδA_ts hδθ_cd hδθ_cpt hδθ_ts
      hδlam_cd hδlam_cpt hδlam_ts hδB_cd hδB_cpt hδB_ts
  exact (hasDerivAt_nonlinearDislocDualAction hΩ_open hΩ_bdd hT hU hJ hsub
    hψ'_cd hψ'_deriv hV_cd hV_deriv hH_cd hH_deriv hψ''_c hdVdα_c hdVdW_c hdVdρ_c
    hdHdW_c hdHdρ_c hdHdv_c hdHdα_c hA (fun i j ↦ ((hδA_cd i j).of_le (by simp)).contDiffOn)
    hθ (hδθ_cd.of_le (by simp)).contDiffOn hlam (fun i ↦ ((hδlam_cd i).of_le (by simp)).contDiffOn)
    hB (fun i j ↦ ((hδB_cd i j).of_le (by simp)).contDiffOn)
    hWε_c hρε_c hvε_c hαε_c hW'ε_c hρ'ε_c hv'ε_c hα'ε_c hWε_d hρε_d hvε_d hαε_d hstat0).unique hd0

end FirstVariationAndEulerLagrange

/-! ### Concrete Quadratic-Potential Inversion and Unit-Ball Instantiation -/

section ConcreteQuadraticInstantiation

/-- Separably quadratic auxiliary potential
$H(W, \rho, v, \alpha) = \frac{\alpha_W}{2} \sum_{i,j} W_{ij}^2 + \frac{\alpha_\rho}{2} \rho^2 +
\frac{\alpha_v}{2} \sum_i v_i^2 + \frac{\alpha_\alpha}{2} \sum_{i,j} \alpha_{ij}^2$. -/
def quadraticDislocPotential (αW αρ αv αα : ℝ)
    (W : Fin 3 → Fin 3 → ℝ) (ρ : ℝ) (v : Fin 3 → ℝ) (α : Fin 3 → Fin 3 → ℝ) : ℝ :=
  (αW / 2) * (∑ i : Fin 3, ∑ j : Fin 3, W i j ^ 2) + (αρ / 2) * ρ ^ 2 +
    (αv / 2) * (∑ i : Fin 3, v i ^ 2) + (αα / 2) * (∑ i : Fin 3, ∑ j : Fin 3, α i j ^ 2)

theorem quadraticDislocPotential_def (αW αρ αv αα : ℝ) :
    quadraticDislocPotential αW αρ αv αα =
      fun W ρ v α ↦ quadraticDislocPotential αW αρ αv αα W ρ v α := by rfl

@[simp, grind =] theorem quadraticDislocPotential_apply (αW αρ αv αα : ℝ)
    (W : Fin 3 → Fin 3 → ℝ) (ρ : ℝ) (v : Fin 3 → ℝ) (α : Fin 3 → Fin 3 → ℝ) :
    quadraticDislocPotential αW αρ αv αα W ρ v α =
      (αW / 2) * (∑ i : Fin 3, ∑ j : Fin 3, W i j ^ 2) + (αρ / 2) * ρ ^ 2 +
        (αv / 2) * (∑ i : Fin 3, v i ^ 2) + (αα / 2) * (∑ i : Fin 3, ∑ j : Fin 3, α i j ^ 2) := by
  rfl

/-- Closed-form inversion map $v_H(\mathcal{D})$ for the quadratic potential with
$(\alpha_W, \alpha_\rho, \alpha_v, \alpha_\alpha) = (1, -1, 1, 1)$ and $\psi' = 0, V = 0$. -/
def quadraticDislocV (dtTheta : ℝ) (gradTheta dtLam : Fin 3 → ℝ) (p : Fin 3) : ℝ :=
  -((gradTheta p + dtLam p) * dtTheta) / (1 + ∑ k : Fin 3, (gradTheta k + dtLam k) ^ 2)

theorem quadraticDislocV_def :
    quadraticDislocV = fun dtTheta gradTheta dtLam p ↦
      quadraticDislocV dtTheta gradTheta dtLam p := by rfl

@[simp, grind =] theorem quadraticDislocV_apply
    (dtTheta : ℝ) (gradTheta dtLam : Fin 3 → ℝ) (p : Fin 3) :
    quadraticDislocV dtTheta gradTheta dtLam p =
      -((gradTheta p + dtLam p) * dtTheta) / (1 + ∑ k : Fin 3, (gradTheta k + dtLam k) ^ 2) := by
  rfl

/-- Closed-form inversion map $\rho_H(\mathcal{D})$ for the quadratic potential with
$(\alpha_W, \alpha_\rho, \alpha_v, \alpha_\alpha) = (1, -1, 1, 1)$ and $\psi' = 0, V = 0$. -/
def quadraticDislocRho (dtTheta : ℝ) (gradTheta dtLam : Fin 3 → ℝ) : ℝ :=
  -(dtTheta / (1 + ∑ k : Fin 3, (gradTheta k + dtLam k) ^ 2))

theorem quadraticDislocRho_def :
    quadraticDislocRho = fun dtTheta gradTheta dtLam ↦
      quadraticDislocRho dtTheta gradTheta dtLam := by rfl

@[simp, grind =] theorem quadraticDislocRho_apply
    (dtTheta : ℝ) (gradTheta dtLam : Fin 3 → ℝ) :
    quadraticDislocRho dtTheta gradTheta dtLam =
      -(dtTheta / (1 + ∑ k : Fin 3, (gradTheta k + dtLam k) ^ 2)) := by rfl

/-- Closed-form inversion map $W_H(\mathcal{D})$ for the quadratic potential with
$(\alpha_W, \alpha_\rho, \alpha_v, \alpha_\alpha) = (1, -1, 1, 1)$ and $\psi' = 0, V = 0$. -/
def quadraticDislocW (dtA : Fin 3 → Fin 3 → ℝ) (gradA : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (dtTheta : ℝ) (gradTheta dtLam : Fin 3 → ℝ)
    (gradB : Fin 3 → Fin 3 → Fin 3 → ℝ) (l p : Fin 3) : ℝ :=
  dtA l p + quadraticDislocV dtTheta gradTheta dtLam p * (∑ j : Fin 3, gradA j l j) +
    (∑ j : Fin 3, ∑ r : Fin 3, leviCivita j r p * gradB r l j)

theorem quadraticDislocW_def :
    quadraticDislocW = fun dtA gradA dtTheta gradTheta dtLam gradB l p ↦
      quadraticDislocW dtA gradA dtTheta gradTheta dtLam gradB l p := by rfl

@[simp, grind =] theorem quadraticDislocW_apply (dtA : Fin 3 → Fin 3 → ℝ)
    (gradA : Fin 3 → Fin 3 → Fin 3 → ℝ) (dtTheta : ℝ) (gradTheta dtLam : Fin 3 → ℝ)
    (gradB : Fin 3 → Fin 3 → Fin 3 → ℝ) (l p : Fin 3) :
    quadraticDislocW dtA gradA dtTheta gradTheta dtLam gradB l p =
      dtA l p + quadraticDislocV dtTheta gradTheta dtLam p * (∑ j : Fin 3, gradA j l j) +
        (∑ j : Fin 3, ∑ r : Fin 3, leviCivita j r p * gradB r l j) := by rfl

/-- Closed-form inversion map $\alpha_H(\mathcal{D})$ for the quadratic potential with
$(\alpha_W, \alpha_\rho, \alpha_v, \alpha_\alpha) = (1, -1, 1, 1)$ and $\psi' = 0, V = 0$. -/
def quadraticDislocAlpha (A B : Fin 3 → Fin 3 → ℝ) (dtTheta : ℝ)
    (gradTheta dtLam : Fin 3 → ℝ) (l p : Fin 3) : ℝ :=
  (∑ j : Fin 3, ∑ k : Fin 3, A l j * quadraticDislocV dtTheta gradTheta dtLam k *
    leviCivita p k j) - B l p

theorem quadraticDislocAlpha_def :
    quadraticDislocAlpha = fun A B dtTheta gradTheta dtLam l p ↦
      quadraticDislocAlpha A B dtTheta gradTheta dtLam l p := by rfl

@[simp, grind =] theorem quadraticDislocAlpha_apply (A B : Fin 3 → Fin 3 → ℝ) (dtTheta : ℝ)
    (gradTheta dtLam : Fin 3 → ℝ) (l p : Fin 3) :
    quadraticDislocAlpha A B dtTheta gradTheta dtLam l p =
      (∑ j : Fin 3, ∑ k : Fin 3, A l j * quadraticDislocV dtTheta gradTheta dtLam k *
        leviCivita p k j) - B l p := by rfl

/-- For the quadratic potential $H$ with $(\alpha_W, \alpha_\rho, \alpha_v, \alpha_\alpha) =
(1, -1, 1, 1)$ and zero constitutive coupling ($\psi' = 0, V = 0$), the closed-form maps
`(quadraticDislocW, quadraticDislocRho, quadraticDislocV, quadraticDislocAlpha)` solve the
algebraic stationarity system `IsNonlinearDislocStationary` identically for every dual jet with
$A = 0$, $\nabla A = 0$, and $\nabla \lambda = 0$ (and arbitrary $\partial_t A, \partial_t \theta,
\nabla \theta, \partial_t \lambda, \nabla B, B$). -/
theorem isNonlinearDislocStationary_quadratic_of_A_gradA_gradLam_eq_zero
    (dtA : Fin 3 → Fin 3 → ℝ) (dtTheta : ℝ) (gradTheta dtLam : Fin 3 → ℝ)
    (gradB : Fin 3 → Fin 3 → Fin 3 → ℝ) (B : Fin 3 → Fin 3 → ℝ) :
    IsNonlinearDislocStationary
      (fun _ _ _ ↦ 0) (fun _ _ _ _ _ ↦ 0)
      (fun _ _ _ _ ↦ 0) (fun _ _ _ _ _ _ ↦ 0) (fun _ _ _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0)
      (fun W _ _ _ l p ↦ 1 * W l p) (fun _ _ _ α l p ↦ 1 * α l p)
      (fun _ ρ _ _ ↦ (-1) * ρ) (fun _ _ v _ p ↦ 1 * v p)
      dtA 0 0 dtTheta gradTheta dtLam 0 gradB B
      (quadraticDislocW dtA 0 dtTheta gradTheta dtLam gradB)
      (quadraticDislocRho dtTheta gradTheta dtLam)
      (quadraticDislocV dtTheta gradTheta dtLam)
      (quadraticDislocAlpha 0 B dtTheta gradTheta dtLam) := by
  set D : ℝ := 1 + ∑ k : Fin 3, (gradTheta k + dtLam k) ^ 2
  have hden_pos : 0 < D := by
    have hsq : 0 ≤ ∑ k : Fin 3, (gradTheta k + dtLam k) ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    linarith
  have hden_ne : D ≠ 0 := hden_pos.ne'
  refine isNonlinearDislocStationary_iff.mpr ⟨fun l p ↦ ?_, ?_, fun p ↦ ?_, fun l p ↦ ?_⟩
  · simp only [lagrangianPartialW_apply, quadraticDislocW_apply, zero_mul, Finset.sum_const_zero,
      sub_zero, mul_zero, add_zero, one_mul]; ring
  · simp only [lagrangianPartialRho_apply, quadraticDislocRho_apply, quadraticDislocV_apply,
      Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero, mul_zero, neg_zero]
    rw [show 1 + ∑ k : Fin 3, (gradTheta k + dtLam k) ^ 2 = D from rfl]
    have hcomb : (∑ k : Fin 3, -((gradTheta k + dtLam k) * dtTheta) / D * gradTheta k) +
        (∑ i : Fin 3, -((gradTheta i + dtLam i) * dtTheta) / D * dtLam i) =
        -(dtTheta * (D - 1)) / D := by
      have hs : (∑ k : Fin 3, -((gradTheta k + dtLam k) * dtTheta) / D * gradTheta k) +
          (∑ k : Fin 3, -((gradTheta k + dtLam k) * dtTheta) / D * dtLam k) =
          ∑ k : Fin 3, -((gradTheta k + dtLam k) ^ 2 * dtTheta) / D := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hs, ← Finset.sum_div]
      have hd1 : ∑ k : Fin 3, (gradTheta k + dtLam k) ^ 2 = D - 1 := by dsimp [D]; ring
      have hmul :
          (∑ k : Fin 3, -((gradTheta k + dtLam k) ^ 2 * dtTheta)) = -(dtTheta * (D - 1)) := by
        rw [Finset.sum_neg_distrib, ← Finset.sum_mul, hd1]; ring
      rw [hmul]
    have hsub :
        0 - dtTheta - (∑ k : Fin 3, -((gradTheta k + dtLam k) * dtTheta) / D * gradTheta k) -
        (∑ i : Fin 3, -((gradTheta i + dtLam i) * dtTheta) / D * dtLam i) +
        (-1) * -(dtTheta / D) =
        -dtTheta - ((∑ k : Fin 3, -((gradTheta k + dtLam k) * dtTheta) / D * gradTheta k) +
          (∑ i : Fin 3, -((gradTheta i + dtLam i) * dtTheta) / D * dtLam i)) + dtTheta / D := by
      ring
    rw [hsub, hcomb]; field_simp [hden_ne]; ring
  · simp only [lagrangianPartialV_apply, quadraticDislocV_apply, quadraticDislocRho_apply,
      Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, sub_zero, one_mul]
    rw [show 1 + ∑ k : Fin 3, (gradTheta k + dtLam k) ^ 2 = D from rfl]
    field_simp [hden_ne]; ring
  · simp only [lagrangianPartialAlpha_apply, quadraticDislocAlpha_apply,
      Pi.zero_apply, zero_mul, Finset.sum_const_zero, neg_zero, zero_sub]; ring

/-- **Concrete non-vacuity instantiation on the unit ball `Metric.ball 0 1` in $\mathbb{R}^3$**:
`MeasureTheory.ballGaussGreenBundle3 0 1` is a `IsGaussGreenBoundaryDomain` satisfying
`HasFullSupportBoundaryMeasure`, the quadratic-potential closed-form inversion solves
`IsNonlinearDislocStationary` at a spatially varying dual state ($\theta(x, t) = t \cdot \|x\|^2$,
$B_{ij}(x, t) = \delta_{ij}$), and at the stationary dual state $D = 0$ the recovered primal state
$(W, \rho, v, \alpha) = (0, 0, 0, 0)$ satisfies `IsNonlinearDislocationSolution`. -/
theorem quadratic_ball3_dual_instantiation :
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
    let D_gg : MeasureTheory.GaussGreenBundle 3 := MeasureTheory.ballGaussGreenBundle3 0 1
    MeasureTheory.IsGaussGreenBoundaryDomain Ω D_gg ∧
    HasFullSupportBoundaryMeasure Ω D_gg ∧
    (∀ p : EuclideanSpace ℝ (Fin 3) × ℝ,
      IsNonlinearDislocStationary
        (fun _ _ _ ↦ 0) (fun _ _ _ _ _ ↦ 0)
        (fun _ _ _ _ ↦ 0) (fun _ _ _ _ _ _ ↦ 0) (fun _ _ _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0)
        (fun W _ _ _ l p ↦ 1 * W l p) (fun _ _ _ α l p ↦ 1 * α l p)
        (fun _ ρ _ _ ↦ (-1) * ρ) (fun _ _ v _ p ↦ 1 * v p)
        0 0 0 (p.2 * ‖p.1‖ ^ 2) (fun k ↦ 2 * p.2 * p.1 k) 0 0 0
        (fun i j ↦ if i = j then 1 else 0)
        (quadraticDislocW 0 0 (p.2 * ‖p.1‖ ^ 2) (fun k ↦ 2 * p.2 * p.1 k) 0 0)
        (quadraticDislocRho (p.2 * ‖p.1‖ ^ 2) (fun k ↦ 2 * p.2 * p.1 k) 0)
        (quadraticDislocV (p.2 * ‖p.1‖ ^ 2) (fun k ↦ 2 * p.2 * p.1 k) 0)
        (quadraticDislocAlpha 0 (fun i j ↦ if i = j then 1 else 0)
          (p.2 * ‖p.1‖ ^ 2) (fun k ↦ 2 * p.2 * p.1 k) 0)) ∧
    IsNonlinearDislocationSolution (fun _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0) Ω 1 0 0 0 0 := by
  refine ⟨MeasureTheory.isGaussGreenBoundaryDomain_ball3 0 zero_lt_one,
    hasFullSupportBoundaryMeasure_ball3 0 zero_lt_one, fun p ↦
      isNonlinearDislocStationary_quadratic_of_A_gradA_gradLam_eq_zero
        0 (p.2 * ‖p.1‖ ^ 2) (fun k ↦ 2 * p.2 * p.1 k) 0 0 (fun i j ↦ if i = j then 1 else 0),
    isNonlinearDislocationSolution_iff.mpr fun p _ ↦ by
      simp [incompatibilityResidual_apply, distortionEvolutionResidual_apply,
        massBalanceResidual_apply, momentumBalanceResidual_apply]⟩

end ConcreteQuadraticInstantiation

end Papers.arxiv_2211_00079

end
