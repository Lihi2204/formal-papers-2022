module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amit Acharya, "A dual variational principle for nonlinear dislocation dynamics",
arXiv:2211.00079 (2022-10-27), https://arxiv.org/abs/2211.00079. Original paper copyright
(c) 2022 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2211_00079.LinearDislocation

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Dual Variational Principle for Linear Dislocation Mechanics: Legendre Dual and Euler--Lagrange

This module formalizes the second half of Section 4 of
`arXiv:2211.00079`, developing the Legendre transform $M^*(p)$, the envelope derivative relation
$\partial_p M^*(p) = Q_M(p)$, the dual action functional $S_M[D]$, its
first variation $\delta S_M$, Euler--Lagrange recovery of the linearized dislocation PDE system,
and a non-invariant strictly convex quadratic potential realized on
`Metric.ball 0 1`.

## Main declarations

* `IsLinearLegendreInverse`, `linLegendreTransform`, `hasFDerivAt_linLegendreTransform`,
  `linearDislocDualAction`, `linearDislocPreAction_comp_legendreInverse_eq_linearDislocDualAction`:
  Legendre transform $M^*(p) = Q_M(p) \cdot p - M(Q_M(p))$, derivative identity
  $\partial_p M^*(p) = Q_M(p)$, and dual action $S_M[D]$.
* `linDualMomentumVar_variation`, `linDualDistortionVar_variation`,
  `linDualIncompatibilityVar_variation`, `hasDerivAt_linearDislocDualAction`,
  `integral_linDualDot_variation_eq_residuals`, `IsStationaryLinearDualAction`,
  `isLinearDislocationSolution_of_stationary_linearDualAction`: first variation $\delta S_M$ and
  Euler--Lagrange recovery of the linearized dislocation PDE system for every smooth potential $M$
  admitting a smooth Legendre inverse $Q_M$. (Concrete quadratic potential instantiation and
  printed-sign counterexample live in `Papers.arxiv_2211_00079.LinearDislocationWitness`.)

## Source correspondence

* `Dislocations_dual.tex` (`arXiv:2211.00079v4`), Section 4
  (`\label{sec:dual_lin_disloc}`, lines 255–276):
  - Legendre transform `\label{eq:lin_map}` and dual action $S_M[D]$ (lines 255–265):
    `IsLinearLegendreInverse`, `linLegendreTransform`, `hasFDerivAt_linLegendreTransform`,
    `linearDislocDualAction`,
    `linearDislocPreAction_comp_legendreInverse_eq_linearDislocDualAction`.
  - First variation $\delta S_M$ and Euler--Lagrange recovery (lines 266–276):
    `hasDerivAt_linearDislocDualAction`, `integral_linDualDot_variation_eq_residuals`,
    `IsStationaryLinearDualAction`, `isLinearDislocationSolution_of_stationary_linearDualAction`.

## Formalization Notes

* Sign convention note on `Dislocations_dual.tex`
  (`arXiv:2211.00079v4`, Section 4, lines 246 & 252 vs. lines 239 & 272): see
  `Papers.arxiv_2211_00079.LinearDislocation` and `LinearDislocationWitness` for the
  sign-consistent definition of `linDualDistortionVar` and the printed-sign counterexample.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace Papers.arxiv_2211_00079

private lemma integrableOn_sum_fin3 {α : Type*} [MeasurableSpace α] {s : Set α} {μ : Measure α}
    {f : Fin 3 → α → ℝ} (hf : ∀ i : Fin 3, IntegrableOn (f i) s μ) :
    IntegrableOn (fun p ↦ ∑ i : Fin 3, f i p) s μ := by
  simp_rw [Fin.sum_univ_three]; exact ((hf 0).add (hf 1)).add (hf 2)

private lemma integrableOn_sum_fin3_fin3 {α : Type*} [MeasurableSpace α] {s : Set α}
    {μ : Measure α} {f : Fin 3 → Fin 3 → α → ℝ}
    (hf : ∀ i j : Fin 3, IntegrableOn (f i j) s μ) :
    IntegrableOn (fun p ↦ ∑ i : Fin 3, ∑ j : Fin 3, f i j p) s μ :=
  integrableOn_sum_fin3 fun i ↦ integrableOn_sum_fin3 fun j ↦ hf i j

private lemma hasFDerivAt_state_v
    (p₀ : (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)) (i : Fin 3) :
    HasFDerivAt (fun p : (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) ↦ p.1 i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ)
          ((Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)))) p₀ :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp p₀
    (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ)
      ((Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ))).hasFDerivAt)

private lemma hasFDerivAt_state_U
    (p₀ : (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)) (i j : Fin 3) :
    HasFDerivAt (fun p : (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) ↦ p.2.1 i j)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ Fin 3 → ℝ) i).comp
          ((ContinuousLinearMap.fst ℝ (Fin 3 → Fin 3 → ℝ) (Fin 3 → Fin 3 → ℝ)).comp
            (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ)
              ((Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)))))) p₀ :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).hasFDerivAt.comp p₀
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ Fin 3 → ℝ) i).hasFDerivAt.comp p₀
      ((ContinuousLinearMap.fst ℝ (Fin 3 → Fin 3 → ℝ) (Fin 3 → Fin 3 → ℝ)).hasFDerivAt.comp p₀
        (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ)
          ((Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ))).hasFDerivAt)))

private lemma hasFDerivAt_state_α
    (p₀ : (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)) (i r : Fin 3) :
    HasFDerivAt (fun p : (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) ↦ p.2.2 i r)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) r).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ Fin 3 → ℝ) i).comp
          ((ContinuousLinearMap.snd ℝ (Fin 3 → Fin 3 → ℝ) (Fin 3 → Fin 3 → ℝ)).comp
            (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ)
              ((Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)))))) p₀ :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) r).hasFDerivAt.comp p₀
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ Fin 3 → ℝ) i).hasFDerivAt.comp p₀
      ((ContinuousLinearMap.snd ℝ (Fin 3 → Fin 3 → ℝ) (Fin 3 → Fin 3 → ℝ)).hasFDerivAt.comp p₀
        (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ)
          ((Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ))).hasFDerivAt)))

/-! ### Legendre Transform `M*(p)` and Dual Action `S_M[D]` -/

section LinearLegendreDual

/-- Predicate expressing that $Q_M(p) = (v_M(p), U_M(p), \alpha_M(p))$ satisfies the Legendre
inversion relation $\partial_Q M(Q_M(p)) = p$ in every direction
$(\delta v, \delta U, \delta \alpha)$ (`\label{eq:lin_map}` line 1, line 257). -/
def IsLinearLegendreInverse
    (M : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ)
    (vM : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → ℝ)
    (UM αM : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ) :
    Prop :=
  ∀ (pv : Fin 3 → ℝ) (pU pα : Fin 3 → Fin 3 → ℝ),
    HasFDerivAt (fun q : (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) ↦
        M q.1 q.2.1 q.2.2)
      { toFun := fun dq ↦ linDualDot pv pU pα dq.1 dq.2.1 dq.2.2
        map_add' := fun dq₁ dq₂ ↦
          linDualDot_add_right pv pU pα dq₁.1 dq₂.1 dq₁.2.1 dq₂.2.1 dq₁.2.2 dq₂.2.2
        map_smul' := fun c dq ↦ linDualDot_smul_right c pv pU pα dq.1 dq.2.1 dq.2.2
        cont := by simp only [linDualDot_apply]; fun_prop } (vM pv pU pα, UM pv pU pα, αM pv pU pα)

theorem isLinearLegendreInverse_def
    (M : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ)
    (vM : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → ℝ)
    (UM αM : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ) :
    IsLinearLegendreInverse M vM UM αM =
      (∀ (pv : Fin 3 → ℝ) (pU pα : Fin 3 → Fin 3 → ℝ),
        HasFDerivAt (fun q : (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) ↦
            M q.1 q.2.1 q.2.2)
          { toFun := fun dq ↦ linDualDot pv pU pα dq.1 dq.2.1 dq.2.2
            map_add' := fun dq₁ dq₂ ↦
              linDualDot_add_right pv pU pα dq₁.1 dq₂.1 dq₁.2.1 dq₂.2.1 dq₁.2.2 dq₂.2.2
            map_smul' := fun c dq ↦ linDualDot_smul_right c pv pU pα dq.1 dq.2.1 dq.2.2
            cont := by simp only [linDualDot_apply]; fun_prop }
          (vM pv pU pα, UM pv pU pα, αM pv pU pα)) := by rfl

@[simp, grind =] theorem isLinearLegendreInverse_iff
    (M : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ)
    (vM : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → ℝ)
    (UM αM : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ) :
    IsLinearLegendreInverse M vM UM αM ↔
      ∀ (pv : Fin 3 → ℝ) (pU pα : Fin 3 → Fin 3 → ℝ),
        HasFDerivAt (fun q : (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) ↦
            M q.1 q.2.1 q.2.2)
          { toFun := fun dq ↦ linDualDot pv pU pα dq.1 dq.2.1 dq.2.2
            map_add' := fun dq₁ dq₂ ↦
              linDualDot_add_right pv pU pα dq₁.1 dq₂.1 dq₁.2.1 dq₂.2.1 dq₁.2.2 dq₂.2.2
            map_smul' := fun c dq ↦ linDualDot_smul_right c pv pU pα dq.1 dq.2.1 dq.2.2
            cont := by simp only [linDualDot_apply]; fun_prop }
          (vM pv pU pα, UM pv pU pα, αM pv pU pα) := Iff.rfl

/-- Legendre transform $M^*(p) = Q_M(p) \cdot p - M(Q_M(p))$ (`\label{eq:lin_map}` line 2,
line 258). -/
def linLegendreTransform
    (M : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ)
    (vM : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → ℝ)
    (UM αM : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (pv : Fin 3 → ℝ) (pU pα : Fin 3 → Fin 3 → ℝ) : ℝ :=
  linDualDot pv pU pα (vM pv pU pα) (UM pv pU pα) (αM pv pU pα) -
    M (vM pv pU pα) (UM pv pU pα) (αM pv pU pα)

theorem linLegendreTransform_def
    (M : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ)
    (vM : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → ℝ)
    (UM αM : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ) :
    linLegendreTransform M vM UM αM = fun pv pU pα ↦
      linDualDot pv pU pα (vM pv pU pα) (UM pv pU pα) (αM pv pU pα) -
        M (vM pv pU pα) (UM pv pU pα) (αM pv pU pα) := by rfl

@[simp, grind =] theorem linLegendreTransform_apply
    (M : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ)
    (vM : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → ℝ)
    (UM αM : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (pv : Fin 3 → ℝ) (pU pα : Fin 3 → Fin 3 → ℝ) :
    linLegendreTransform M vM UM αM pv pU pα =
      linDualDot pv pU pα (vM pv pU pα) (UM pv pU pα) (αM pv pU pα) -
        M (vM pv pU pα) (UM pv pU pα) (αM pv pU pα) := by rfl

/-- **Envelope derivative identity for the Legendre transform**: $\partial_p M^*(p) = Q_M(p)$,
i.e., $DM^*(p)[\delta p] = Q_M(p) \cdot \delta p$ (`\label{eq:lin_map}` line 3, line 259). -/
theorem hasFDerivAt_linLegendreTransform
    {M : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ}
    {vM : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → ℝ}
    {UM αM : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ}
    (hinv : IsLinearLegendreInverse M vM UM αM) (pv : Fin 3 → ℝ) (pU pα : Fin 3 → Fin 3 → ℝ)
    (hQ_diff : DifferentiableAt ℝ
      (fun p : (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) ↦
        (vM p.1 p.2.1 p.2.2, UM p.1 p.2.1 p.2.2, αM p.1 p.2.1 p.2.2)) (pv, pU, pα)) :
    HasFDerivAt (fun p : (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) ↦
        linLegendreTransform M vM UM αM p.1 p.2.1 p.2.2)
      { toFun := fun dp ↦ linDualDot dp.1 dp.2.1 dp.2.2 (vM pv pU pα) (UM pv pU pα) (αM pv pU pα)
        map_add' := fun dp₁ dp₂ ↦
          linDualDot_add_left dp₁.1 dp₂.1 dp₁.2.1 dp₂.2.1 dp₁.2.2 dp₂.2.2
            (vM pv pU pα) (UM pv pU pα) (αM pv pU pα)
        map_smul' := fun c dp ↦
          linDualDot_smul_left c dp.1 dp.2.1 dp.2.2 (vM pv pU pα) (UM pv pU pα) (αM pv pU pα)
        cont := by simp only [linDualDot_apply]; fun_prop } (pv, pU, pα) := by
  let Q : ((Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)) →
      (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) :=
    fun p ↦ (vM p.1 p.2.1 p.2.2, UM p.1 p.2.1 p.2.2, αM p.1 p.2.1 p.2.2)
  let p₀ : (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) := (pv, pU, pα)
  have hQ_hd := hQ_diff.hasFDerivAt
  have h1 := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    ((hasFDerivAt_state_v (Q p₀) i).comp p₀ hQ_hd).fun_mul (hasFDerivAt_state_v p₀ i)
  have h2 := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      ((hasFDerivAt_state_U (Q p₀) i j).comp p₀ hQ_hd).fun_mul (hasFDerivAt_state_U p₀ i j)
  have h3 := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    HasFDerivAt.fun_sum (u := Finset.univ) fun r _ ↦
      ((hasFDerivAt_state_α (Q p₀) i r).comp p₀ hQ_hd).fun_mul (hasFDerivAt_state_α p₀ i r)
  simp_rw [linLegendreTransform_apply, linDualDot_apply]
  refine (((h1.fun_add h2).fun_add h3).fun_sub ((hinv pv pU pα).comp p₀ hQ_hd)).congr_fderiv
    (ContinuousLinearMap.ext fun dp ↦ ?_)
  simp only [Q, p₀, Function.comp_apply, sub_apply, add_apply, sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    smul_eq_mul, linDualDot_apply, Finset.sum_add_distrib]
  have hs1 : (∑ x : Fin 3, (Q p₀).1 x * dp.1 x) = ∑ x : Fin 3, dp.1 x * vM pv pU pα x :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hs2 : (∑ x : Fin 3, ∑ x_1 : Fin 3, (Q p₀).2.1 x x_1 * dp.2.1 x x_1) =
      ∑ x : Fin 3, ∑ x_1 : Fin 3, dp.2.1 x x_1 * UM pv pU pα x x_1 :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hs3 : (∑ x : Fin 3, ∑ x_1 : Fin 3, (Q p₀).2.2 x x_1 * dp.2.2 x x_1) =
      ∑ x : Fin 3, ∑ x_1 : Fin 3, dp.2.2 x x_1 * αM pv pU pα x x_1 :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hc1 : (∑ x : Fin 3, pv x * (fderiv ℝ Q p₀ dp).1 x) =
      ∑ x : Fin 3, (fderiv ℝ Q p₀ dp).1 x * pv x :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hc2 : (∑ x : Fin 3, ∑ x_1 : Fin 3, pU x x_1 * (fderiv ℝ Q p₀ dp).2.1 x x_1) =
      ∑ x : Fin 3, ∑ x_1 : Fin 3, (fderiv ℝ Q p₀ dp).2.1 x x_1 * pU x x_1 :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hc3 : (∑ x : Fin 3, ∑ x_1 : Fin 3, pα x x_1 * (fderiv ℝ Q p₀ dp).2.2 x x_1) =
      ∑ x : Fin 3, ∑ x_1 : Fin 3, (fderiv ℝ Q p₀ dp).2.2 x x_1 * pα x x_1 :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hs1, hs2, hs3, hc1, hc2, hc3]; ring

/-- Dual action functional $S_M[D] = \int_{\Omega \times (0, T)} M^*(p)$ for linearized
dislocation dynamics (Section 4, line 264). -/
def linearDislocDualAction (C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) (V : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (M : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ)
    (vM : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → ℝ)
    (UM αM : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (T : ℝ)
    (lam : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (A B : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∫ p in Ω ×ˢ Ioo 0 T, linLegendreTransform M vM UM αM (linDualMomentumVar ρ lam A p)
    (linDualDistortionVar C lam A B p) (linDualIncompatibilityVar V A B p)

theorem linearDislocDualAction_def :
    linearDislocDualAction = fun C ρ V M vM UM αM Ω T lam A B ↦ ∫ p in Ω ×ˢ Ioo 0 T,
      linLegendreTransform M vM UM αM (linDualMomentumVar ρ lam A p)
        (linDualDistortionVar C lam A B p) (linDualIncompatibilityVar V A B p) := by rfl

@[simp, grind =] theorem linearDislocDualAction_apply (C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) (V : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (M : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ)
    (vM : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → ℝ)
    (UM αM : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (T : ℝ)
    (lam : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (A B : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ) :
    linearDislocDualAction C ρ V M vM UM αM Ω T lam A B = ∫ p in Ω ×ˢ Ioo 0 T,
      linLegendreTransform M vM UM αM (linDualMomentumVar ρ lam A p)
        (linDualDistortionVar C lam A B p) (linDualIncompatibilityVar V A B p) := by rfl

/-- Evaluating the pre-action $\widehat{S}$ at the dual-to-primal mapping $Q_M(p)$ yields the
dual action $S_M[D]$ (Section 4, line 264). -/
theorem linearDislocPreAction_comp_legendreInverse_eq_linearDislocDualAction
    (C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) (V : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (M : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ)
    (vM : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → ℝ)
    (UM αM : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (T : ℝ)
    (lam : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (A B : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ) :
    linearDislocPreAction C ρ V M Ω T lam A B
        (fun q ↦ vM (linDualMomentumVar ρ lam A q) (linDualDistortionVar C lam A B q)
          (linDualIncompatibilityVar V A B q))
        (fun q ↦ UM (linDualMomentumVar ρ lam A q) (linDualDistortionVar C lam A B q)
          (linDualIncompatibilityVar V A B q))
        (fun q ↦ αM (linDualMomentumVar ρ lam A q) (linDualDistortionVar C lam A B q)
          (linDualIncompatibilityVar V A B q)) =
      linearDislocDualAction C ρ V M vM UM αM Ω T lam A B := by
  rw [linearDislocPreAction_apply, linearDislocDualAction_apply]
  congr 1 with q

end LinearLegendreDual

/-! ### First Variation `δ S_M` and Euler--Lagrange Recovery -/

section LinearEulerLagrange

/-- Affine variation expansion of `linDualMomentumVar` along `D + ε • δD`. -/
theorem linDualMomentumVar_variation
    {ρ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    {lam dlam : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ}
    {A dA : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ}
    {p : EuclideanSpace ℝ (Fin 3) × ℝ} (ε : ℝ)
    (hlam : ∀ i, DifferentiableAt ℝ (fun t ↦ lam (p.1, t) i) p.2)
    (hdlam : ∀ i, DifferentiableAt ℝ (fun t ↦ dlam (p.1, t) i) p.2)
    (hA : ∀ i j, DifferentiableAt ℝ (fun x ↦ A (x, p.2) i j) p.1)
    (hdA : ∀ i j, DifferentiableAt ℝ (fun x ↦ dA (x, p.2) i j) p.1) (i : Fin 3) :
    linDualMomentumVar ρ (fun q k ↦ lam q k + ε * dlam q k)
      (fun q k l ↦ A q k l + ε * dA q k l) p i =
      linDualMomentumVar ρ lam A p i + ε * linDualMomentumVar ρ dlam dA p i := by
  simp only [linDualMomentumVar_apply]
  have hsp : ∀ j : Fin 3, spacePartial j (fun q ↦ A q i j + ε * dA q i j) p =
      spacePartial j (fun q ↦ A q i j) p + ε * spacePartial j (fun q ↦ dA q i j) p := fun j ↦ by
    have h := spacePartial_variation j ε (f := fun q ↦ A q i j) (δf := fun q ↦ dA q i j)
      (hA i j) (hdA i j)
    simp only [smul_eq_mul] at h; exact h
  have htp : timePartial (fun q ↦ lam q i + ε * dlam q i) p =
      timePartial (fun q ↦ lam q i) p + ε * timePartial (fun q ↦ dlam q i) p := by
    have h := timePartial_variation ε (f := fun q ↦ lam q i) (δf := fun q ↦ dlam q i)
      (hlam i) (hdlam i)
    simp only [smul_eq_mul] at h; exact h
  simp_rw [hsp, htp, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

/-- Affine variation expansion of `linDualDistortionVar` along `D + ε • δD`. -/
theorem linDualDistortionVar_variation (C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    {lam dlam : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ}
    {A dA B dB : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ}
    {p : EuclideanSpace ℝ (Fin 3) × ℝ} (ε : ℝ)
    (hlam : ∀ k, DifferentiableAt ℝ (fun x ↦ lam (x, p.2) k) p.1)
    (hdlam : ∀ k, DifferentiableAt ℝ (fun x ↦ dlam (x, p.2) k) p.1)
    (hA : ∀ i j, DifferentiableAt ℝ (fun t ↦ A (p.1, t) i j) p.2)
    (hdA : ∀ i j, DifferentiableAt ℝ (fun t ↦ dA (p.1, t) i j) p.2)
    (hB : ∀ i s, DifferentiableAt ℝ (fun x ↦ B (x, p.2) i s) p.1)
    (hdB : ∀ i s, DifferentiableAt ℝ (fun x ↦ dB (x, p.2) i s) p.1) (i j : Fin 3) :
    linDualDistortionVar C (fun q k ↦ lam q k + ε * dlam q k)
      (fun q a b ↦ A q a b + ε * dA q a b) (fun q a b ↦ B q a b + ε * dB q a b) p i j =
      linDualDistortionVar C lam A B p i j + ε * linDualDistortionVar C dlam dA dB p i j := by
  simp only [linDualDistortionVar_apply]
  have htp : timePartial (fun q ↦ A q i j + ε * dA q i j) p =
      timePartial (fun q ↦ A q i j) p + ε * timePartial (fun q ↦ dA q i j) p := by
    have h := timePartial_variation ε (f := fun q ↦ A q i j) (δf := fun q ↦ dA q i j)
      (hA i j) (hdA i j)
    simp only [smul_eq_mul] at h; exact h
  have hspB : ∀ r s : Fin 3, spacePartial r (fun q ↦ B q i s + ε * dB q i s) p =
      spacePartial r (fun q ↦ B q i s) p + ε * spacePartial r (fun q ↦ dB q i s) p :=
    fun r s ↦ by
      have h := spacePartial_variation r ε (f := fun q ↦ B q i s) (δf := fun q ↦ dB q i s)
        (hB i s) (hdB i s)
      simp only [smul_eq_mul] at h; exact h
  have hsplam : ∀ l k : Fin 3, spacePartial l (fun q ↦ lam q k + ε * dlam q k) p =
      spacePartial l (fun q ↦ lam q k) p + ε * spacePartial l (fun q ↦ dlam q k) p :=
    fun l k ↦ by
      have h := spacePartial_variation l ε (f := fun q ↦ lam q k) (δf := fun q ↦ dlam q k)
        (hlam k) (hdlam k)
      simp only [smul_eq_mul] at h; exact h
  simp_rw [htp, hspB, hsplam, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have hs1 : (∑ x : Fin 3, ∑ x_1 : Fin 3,
      linLeviCivita x j x_1 * (ε * spacePartial x_1 (fun q ↦ dB q i x) p)) =
      ∑ x : Fin 3, ∑ x_1 : Fin 3,
        ε * (linLeviCivita x j x_1 * spacePartial x_1 (fun q ↦ dB q i x) p) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hs2 : (∑ x : Fin 3, ∑ x_1 : Fin 3,
      C i j x x_1 * (ε * spacePartial x_1 (fun q ↦ dlam q x) p)) =
      ∑ x : Fin 3, ∑ x_1 : Fin 3,
        ε * (C i j x x_1 * spacePartial x_1 (fun q ↦ dlam q x) p) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hs1, hs2]; ring

/-- Affine variation expansion of `linDualIncompatibilityVar` along `D + ε • δD`. -/
theorem linDualIncompatibilityVar_variation (V : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (A dA B dB : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ)
    (p : EuclideanSpace ℝ (Fin 3) × ℝ) (ε : ℝ) (i r : Fin 3) :
    linDualIncompatibilityVar V (fun q a b ↦ A q a b + ε * dA q a b)
      (fun q a b ↦ B q a b + ε * dB q a b) p i r =
      linDualIncompatibilityVar V A B p i r + ε * linDualIncompatibilityVar V dA dB p i r := by
  have hterm : ∀ j s, (A p i j + ε * dA p i j) * linLeviCivita j r s * V p s =
      A p i j * linLeviCivita j r s * V p s + ε * (dA p i j * linLeviCivita j r s * V p s) :=
    fun j s ↦ by ring
  simp only [linDualIncompatibilityVar_apply, hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- **First variation of the dual action `S_M[D]`** (Section 4, line 269):
$\left.\frac{d}{d\varepsilon}\right|_{\varepsilon=0} S_M[D + \varepsilon \delta D] =
\int_{\Omega \times (0, T)} Q_M(p) \cdot \delta p$. -/
theorem hasDerivAt_linearDislocDualAction
    {C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ}
    {Ω U_open : Set (EuclideanSpace ℝ (Fin 3))} {J : Set ℝ} {T : ℝ}
    (hΩ : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hU_open : IsOpen U_open) (hJ : IsOpen J)
    (hsub : closure Ω ×ˢ Icc 0 T ⊆ U_open ×ˢ J)
    {ρ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    {V lam dlam : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ}
    {A dA B dB : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ}
    {M : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ}
    {vM : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → ℝ}
    {UM αM : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ}
    (hinv : IsLinearLegendreInverse M vM UM αM)
    (hQ_cd : ContDiff ℝ 1 (fun p : (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) ↦
      (vM p.1 p.2.1 p.2.2, UM p.1 p.2.1 p.2.2, αM p.1 p.2.1 p.2.2)))
    (hρ : ContDiffOn ℝ 1 ρ (U_open ×ˢ J))
    (hV : ∀ s, ContDiffOn ℝ 1 (fun q ↦ V q s) (U_open ×ˢ J))
    (hlam : ∀ i, ContDiffOn ℝ 1 (fun q ↦ lam q i) (U_open ×ˢ J))
    (hdlam : ∀ i, ContDiffOn ℝ 1 (fun q ↦ dlam q i) (U_open ×ˢ J))
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun q ↦ A q i j) (U_open ×ˢ J))
    (hdA : ∀ i j, ContDiffOn ℝ 1 (fun q ↦ dA q i j) (U_open ×ˢ J))
    (hB : ∀ i s, ContDiffOn ℝ 1 (fun q ↦ B q i s) (U_open ×ˢ J))
    (hdB : ∀ i s, ContDiffOn ℝ 1 (fun q ↦ dB q i s) (U_open ×ˢ J)) :
    HasDerivAt
      (fun ε : ℝ ↦ linearDislocDualAction C ρ V M vM UM αM Ω T
        (fun q i ↦ lam q i + ε * dlam q i) (fun q i j ↦ A q i j + ε * dA q i j)
        (fun q i s ↦ B q i s + ε * dB q i s))
      (∫ q in Ω ×ˢ Ioo 0 T, linDualDot (linDualMomentumVar ρ dlam dA q)
        (linDualDistortionVar C dlam dA dB q) (linDualIncompatibilityVar V dA dB q)
        (vM (linDualMomentumVar ρ lam A q) (linDualDistortionVar C lam A B q)
          (linDualIncompatibilityVar V A B q))
        (UM (linDualMomentumVar ρ lam A q) (linDualDistortionVar C lam A B q)
          (linDualIncompatibilityVar V A B q))
        (αM (linDualMomentumVar ρ lam A q) (linDualDistortionVar C lam A B q)
          (linDualIncompatibilityVar V A B q))) 0 := by
  let K := closure Ω ×ˢ Icc 0 T
  let p₀ : EuclideanSpace ℝ (Fin 3) × ℝ →
      (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) := fun q ↦
    (linDualMomentumVar ρ lam A q, linDualDistortionVar C lam A B q,
      linDualIncompatibilityVar V A B q)
  let δp : EuclideanSpace ℝ (Fin 3) × ℝ →
      (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) := fun q ↦
    (linDualMomentumVar ρ dlam dA q, linDualDistortionVar C dlam dA dB q,
      linDualIncompatibilityVar V dA dB q)
  have hcs3 : ∀ {g : Fin 3 → EuclideanSpace ℝ (Fin 3) × ℝ → ℝ},
      (∀ i, ContinuousOn (g i) K) → ContinuousOn (fun x ↦ ∑ i : Fin 3, g i x) K :=
    fun hg ↦ by simp_rw [Fin.sum_univ_three]; exact ((hg 0).add (hg 1)).add (hg 2)
  have hcont_p : ∀ (l : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
      (a b : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ),
      (∀ i, ContDiffOn ℝ 1 (fun q ↦ l q i) (U_open ×ˢ J)) →
      (∀ i j, ContDiffOn ℝ 1 (fun q ↦ a q i j) (U_open ×ˢ J)) →
      (∀ i s, ContDiffOn ℝ 1 (fun q ↦ b q i s) (U_open ×ˢ J)) →
      ContinuousOn (fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦
        (linDualMomentumVar ρ l a q, linDualDistortionVar C l a b q,
          linDualIncompatibilityVar V a b q)) K := by
    intro l a b hl ha hb
    refine ((continuousOn_pi.mpr fun i ↦ ?_).prodMk
      ((continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_).prodMk
        (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun r ↦ ?_)))
    · simp only [linDualMomentumVar_apply]
      exact (hcs3 fun j ↦
        (continuousOn_spacePartial j hU_open hJ (ha i j)).mono hsub).neg.sub
        ((hρ.continuousOn.mono hsub).mul ((continuousOn_timePartial hU_open hJ (hl i)).mono hsub))
    · simp only [linDualDistortionVar_apply]
      exact (((continuousOn_timePartial hU_open hJ (ha i j)).mono hsub).add
        (hcs3 fun s ↦ hcs3 fun r ↦ continuousOn_const.mul
          ((continuousOn_spacePartial r hU_open hJ (hb i s)).mono hsub))).add
        (hcs3 fun k ↦ hcs3 fun l' ↦ continuousOn_const.mul
          ((continuousOn_spacePartial l' hU_open hJ (hl k)).mono hsub))
    · simp only [linDualIncompatibilityVar_apply]
      exact (hcs3 fun j ↦ hcs3 fun s ↦
        (((ha i j).continuousOn.mono hsub).mul continuousOn_const).mul
          ((hV s).continuousOn.mono hsub)).neg.sub ((hb i r).continuousOn.mono hsub)
  let Mstar : (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) → ℝ :=
    fun e ↦ linLegendreTransform M vM UM αM e.1 e.2.1 e.2.2
  have hMstar_cont : Continuous Mstar := by
    have hv_c : Continuous (fun e : (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) ↦
        vM e.1 e.2.1 e.2.2) := continuous_fst.comp hQ_cd.continuous
    have hU_c : Continuous (fun e : (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) ↦
        UM e.1 e.2.1 e.2.2) := continuous_fst.comp (continuous_snd.comp hQ_cd.continuous)
    have hα_c : Continuous (fun e : (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) ↦
        αM e.1 e.2.1 e.2.2) := continuous_snd.comp (continuous_snd.comp hQ_cd.continuous)
    have hdot_cont : Continuous (fun e : (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) ↦
        linDualDot e.1 e.2.1 e.2.2 (vM e.1 e.2.1 e.2.2) (UM e.1 e.2.1 e.2.2)
          (αM e.1 e.2.1 e.2.2)) := by
      simp only [linDualDot_apply]; fun_prop
    have hM_cont : Continuous (fun e : (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) ↦
        M (vM e.1 e.2.1 e.2.2) (UM e.1 e.2.1 e.2.2) (αM e.1 e.2.1 e.2.2)) :=
      continuous_iff_continuousAt.mpr fun e ↦
        (hinv e.1 e.2.1 e.2.2).continuousAt.comp
          (f := fun p : (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) ↦
            (vM p.1 p.2.1 p.2.2, UM p.1 p.2.1 p.2.2, αM p.1 p.2.1 p.2.2))
          (hQ_cd.continuous.continuousAt (x := e))
    exact hdot_cont.sub hM_cont
  let Φ : ℝ → EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun ε q ↦ Mstar (p₀ q + ε • δp q)
  let Φ' : ℝ → EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun ε q ↦
    let e := p₀ q + ε • δp q
    linDualDot (δp q).1 (δp q).2.1 (δp q).2.2
      (vM e.1 e.2.1 e.2.2) (UM e.1 e.2.1 e.2.2) (αM e.1 e.2.1 e.2.2)
  have haff : ∀ q ∈ K, ∀ ε : ℝ,
      (linDualMomentumVar ρ (fun r i ↦ lam r i + ε * dlam r i)
          (fun r i j ↦ A r i j + ε * dA r i j) q,
        linDualDistortionVar C (fun r i ↦ lam r i + ε * dlam r i)
          (fun r i j ↦ A r i j + ε * dA r i j) (fun r i s ↦ B r i s + ε * dB r i s) q,
        linDualIncompatibilityVar V (fun r i j ↦ A r i j + ε * dA r i j)
          (fun r i s ↦ B r i s + ε * dB r i s) q) = p₀ q + ε • δp q := by
    intro q hq ε
    have hqU : q ∈ U_open ×ˢ J := hsub hq
    have hnhds := (hU_open.prod hJ).mem_nhds hqU
    ext
    · exact linDualMomentumVar_variation ε
        (fun i ↦ differentiableAt_timeSlice
          (((hlam i).contDiffAt hnhds).differentiableAt one_ne_zero))
        (fun i ↦ differentiableAt_timeSlice
          (((hdlam i).contDiffAt hnhds).differentiableAt one_ne_zero))
        (fun i j ↦ differentiableAt_spaceSlice
          (((hA i j).contDiffAt hnhds).differentiableAt one_ne_zero))
        (fun i j ↦ differentiableAt_spaceSlice
          (((hdA i j).contDiffAt hnhds).differentiableAt one_ne_zero)) _
    · exact linDualDistortionVar_variation C ε
        (fun k ↦ differentiableAt_spaceSlice
          (((hlam k).contDiffAt hnhds).differentiableAt one_ne_zero))
        (fun k ↦ differentiableAt_spaceSlice
          (((hdlam k).contDiffAt hnhds).differentiableAt one_ne_zero))
        (fun i j ↦ differentiableAt_timeSlice
          (((hA i j).contDiffAt hnhds).differentiableAt one_ne_zero))
        (fun i j ↦ differentiableAt_timeSlice
          (((hdA i j).contDiffAt hnhds).differentiableAt one_ne_zero))
        (fun i s ↦ differentiableAt_spaceSlice
          (((hB i s).contDiffAt hnhds).differentiableAt one_ne_zero))
        (fun i s ↦ differentiableAt_spaceSlice
          (((hdB i s).contDiffAt hnhds).differentiableAt one_ne_zero)) _ _
    · exact linDualIncompatibilityVar_variation V A dA B dB q ε _ _
  have he_cont : ContinuousOn (fun x : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) ↦ p₀ x.2 + x.1 • δp x.2)
      (univ ×ˢ K) :=
    ((hcont_p lam A B hlam hA hB).comp continuousOn_snd fun _ (hx : _ ∈ univ ×ˢ K) ↦ hx.2).add
      (continuousOn_fst.smul ((hcont_p dlam dA dB hdlam hdA hdB).comp continuousOn_snd
        fun _ (hx : _ ∈ univ ×ˢ K) ↦ hx.2))
  have hΦ'_cont : ContinuousOn Φ'.uncurry (univ ×ˢ K) := by
    have hcs3_u : ∀ {g : Fin 3 → ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) → ℝ},
        (∀ i, ContinuousOn (g i) (univ ×ˢ K)) →
          ContinuousOn (fun x ↦ ∑ i : Fin 3, g i x) (univ ×ˢ K) :=
      fun hg ↦ by simp_rw [Fin.sum_univ_three]; exact ((hg 0).add (hg 1)).add (hg 2)
    have hQe_cont : ContinuousOn (fun x : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) ↦
        let e := p₀ x.2 + x.1 • δp x.2
        (vM e.1 e.2.1 e.2.2, UM e.1 e.2.1 e.2.2, αM e.1 e.2.1 e.2.2)) (univ ×ˢ K) :=
      hQ_cd.continuous.comp_continuousOn he_cont
    have hδ_cont : ContinuousOn (fun x : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) ↦ δp x.2) (univ ×ˢ K) :=
      (hcont_p dlam dA dB hdlam hdA hdB).comp continuousOn_snd fun _ (hx : _ ∈ univ ×ˢ K) ↦ hx.2
    have h1 := hcs3_u fun i ↦
      (((continuous_apply i).comp continuous_fst).comp_continuousOn hQe_cont).mul
        (((continuous_apply i).comp continuous_fst).comp_continuousOn hδ_cont)
    have h2 := hcs3_u fun i ↦ hcs3_u fun j ↦
      (((continuous_apply j).comp ((continuous_apply i).comp
        (continuous_fst.comp continuous_snd))).comp_continuousOn hQe_cont).mul
        (((continuous_apply j).comp ((continuous_apply i).comp
          (continuous_fst.comp continuous_snd))).comp_continuousOn hδ_cont)
    have h3 := hcs3_u fun i ↦ hcs3_u fun r ↦
      (((continuous_apply r).comp ((continuous_apply i).comp
        (continuous_snd.comp continuous_snd))).comp_continuousOn hQe_cont).mul
        (((continuous_apply r).comp ((continuous_apply i).comp
          (continuous_snd.comp continuous_snd))).comp_continuousOn hδ_cont)
    refine ((h1.add h2).add h3).congr fun x _ ↦ ?_
    simp only [Φ', Function.uncurry, Function.comp_apply, linDualDot_apply, Pi.add_apply,
      Pi.mul_apply]
  have hderiv : ∀ q ∈ K, ∀ ε ∈ (univ : Set ℝ), HasDerivAt (fun s : ℝ ↦ Φ s q) (Φ' ε q) ε := by
    intro q _ ε _
    let e := p₀ q + ε • δp q
    have hline : HasDerivAt (fun s : ℝ ↦ p₀ q + s • δp q) (δp q) ε := by
      have hd := (hasDerivAt_const ε (p₀ q)).fun_add ((hasDerivAt_id ε).smul_const (δp q))
      dsimp only [id_eq] at hd; simpa only [one_smul, zero_add] using hd
    exact (hasFDerivAt_linLegendreTransform hinv e.1 e.2.1 e.2.2
      (hQ_cd.differentiable one_ne_zero e)).comp_hasDerivAt ε hline
  have hint_hd := hasDerivAt_integral_prod_of_continuousOn hΩ_bdd isOpen_univ (mem_univ (0 : ℝ))
    (show ContinuousOn Φ.uncurry (univ ×ˢ K) from hMstar_cont.comp_continuousOn he_cont)
    hΦ'_cont hderiv
  have heq_fun : (fun ε : ℝ ↦ ∫ q in Ω ×ˢ Ioo 0 T, linLegendreTransform M vM UM αM
      (linDualMomentumVar ρ (fun r i ↦ lam r i + ε * dlam r i)
        (fun r i j ↦ A r i j + ε * dA r i j) q)
      (linDualDistortionVar C (fun r i ↦ lam r i + ε * dlam r i)
        (fun r i j ↦ A r i j + ε * dA r i j) (fun r i s ↦ B r i s + ε * dB r i s) q)
      (linDualIncompatibilityVar V (fun r i j ↦ A r i j + ε * dA r i j)
        (fun r i s ↦ B r i s + ε * dB r i s) q)) = fun ε : ℝ ↦ ∫ q in Ω ×ˢ Ioo 0 T, Φ ε q := by
    ext ε; refine setIntegral_congr_fun (hΩ.measurableSet.prod measurableSet_Ioo) fun q hq ↦ ?_
    have ha := haff q ⟨subset_closure hq.1, Ioo_subset_Icc_self hq.2⟩ ε
    have ha1 : linDualMomentumVar ρ (fun r i ↦ lam r i + ε * dlam r i)
        (fun r i j ↦ A r i j + ε * dA r i j) q = (p₀ q + ε • δp q).1 := congr_arg Prod.fst ha
    have ha2 : linDualDistortionVar C (fun r i ↦ lam r i + ε * dlam r i)
        (fun r i j ↦ A r i j + ε * dA r i j) (fun r i s ↦ B r i s + ε * dB r i s) q =
        (p₀ q + ε • δp q).2.1 := congr_arg (fun z ↦ z.2.1) ha
    have ha3 : linDualIncompatibilityVar V (fun r i j ↦ A r i j + ε * dA r i j)
        (fun r i s ↦ B r i s + ε * dB r i s) q = (p₀ q + ε • δp q).2.2 :=
      congr_arg (fun z ↦ z.2.2) ha
    dsimp only [Φ, Mstar]; rw [ha1, ha2, ha3]
  have hval : ∫ q in Ω ×ˢ Ioo 0 T, Φ' 0 q = ∫ q in Ω ×ˢ Ioo 0 T,
      linDualDot (linDualMomentumVar ρ dlam dA q) (linDualDistortionVar C dlam dA dB q)
        (linDualIncompatibilityVar V dA dB q)
        (vM (linDualMomentumVar ρ lam A q) (linDualDistortionVar C lam A B q)
          (linDualIncompatibilityVar V A B q))
        (UM (linDualMomentumVar ρ lam A q) (linDualDistortionVar C lam A B q)
          (linDualIncompatibilityVar V A B q))
        (αM (linDualMomentumVar ρ lam A q) (linDualDistortionVar C lam A B q)
          (linDualIncompatibilityVar V A B q)) :=
    setIntegral_congr_fun (hΩ.measurableSet.prod measurableSet_Ioo) fun q _ ↦ by
      simp [Φ', p₀, δp]
  simp_rw [linearDislocDualAction_apply]; rw [heq_fun, ← hval]; exact hint_hd

/-- **Integration by parts of the first variation against compactly supported dual variations**
(Section 4, lines 270–272): for variations $(\delta\lambda, \delta A, \delta B)$ with compact
support inside $\Omega \times (0, T)$, under major symmetry $C_{klij} = C_{ijkl}$,
$\int_{\Omega \times (0, T)} Q_M(p) \cdot \delta p$ equals the spacetime pairing of
$(\delta\lambda, \delta A, \delta B)$ with the linearized dislocation PDE residuals evaluated at
$Q_M(p) = (v_M(p), U_M(p), \alpha_M(p))$. -/
theorem integral_linDualDot_variation_eq_residuals
    {C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ} (hC : HasMajorElasticSymmetry C)
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {T : ℝ}
    (hΩ : IsOpen Ω) (hT : 0 < T)
    {ρ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    {V dlam : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ}
    {dA dB : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ}
    {v_field : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ}
    {U_field α_field : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ}
    (hρ : ContDiffOn ℝ 1 ρ (Ω ×ˢ Ioo 0 T))
    (hV : ∀ s, ContDiffOn ℝ 1 (fun q ↦ V q s) (Ω ×ˢ Ioo 0 T))
    (hv : ∀ i, ContDiffOn ℝ 1 (fun q ↦ v_field q i) (Ω ×ˢ Ioo 0 T))
    (hU : ∀ i j, ContDiffOn ℝ 1 (fun q ↦ U_field q i j) (Ω ×ˢ Ioo 0 T))
    (hα : ∀ i r, ContDiffOn ℝ 1 (fun q ↦ α_field q i r) (Ω ×ˢ Ioo 0 T))
    (hdlam_cd : ∀ i, ContDiff ℝ 1 (fun q ↦ dlam q i))
    (hdlam_cpt : ∀ i, HasCompactSupport (fun q ↦ dlam q i))
    (hdlam_ts : ∀ i, tsupport (fun q ↦ dlam q i) ⊆ Ω ×ˢ Ioo 0 T)
    (hdA_cd : ∀ i j, ContDiff ℝ 1 (fun q ↦ dA q i j))
    (hdA_cpt : ∀ i j, HasCompactSupport (fun q ↦ dA q i j))
    (hdA_ts : ∀ i j, tsupport (fun q ↦ dA q i j) ⊆ Ω ×ˢ Ioo 0 T)
    (hdB_cd : ∀ i s, ContDiff ℝ 1 (fun q ↦ dB q i s))
    (hdB_cpt : ∀ i s, HasCompactSupport (fun q ↦ dB q i s))
    (hdB_ts : ∀ i s, tsupport (fun q ↦ dB q i s) ⊆ Ω ×ˢ Ioo 0 T) :
    ∫ q in Ω ×ˢ Ioo 0 T, linDualDot (linDualMomentumVar ρ dlam dA q)
        (linDualDistortionVar C dlam dA dB q) (linDualIncompatibilityVar V dA dB q)
        (v_field q) (U_field q) (α_field q) =
      ∫ q in Ω ×ˢ Ioo 0 T, ((∑ i : Fin 3, dlam q i * linMomentumResidual C ρ v_field U_field q i) +
        (∑ i : Fin 3, ∑ j : Fin 3,
          dA q i j * linDistortionResidual V v_field U_field α_field q i j) +
        (∑ i : Fin 3, ∑ s : Fin 3,
          dB q i s * linIncompatibilityResidual U_field α_field q i s)) := by
  let W := Ω ×ˢ Ioo 0 T
  have hW : IsOpen W := hΩ.prod isOpen_Ioo
  have hW_meas : MeasurableSet W := hW.measurableSet
  have hcd_ρv : ∀ i, ContDiffOn ℝ 1 (fun q ↦ ρ q * v_field q i) W := fun i ↦ hρ.mul (hv i)
  have hint_cpt : ∀ (f φ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ),
      ContDiffOn ℝ 0 f W → ContDiff ℝ 0 φ → HasCompactSupport φ → tsupport φ ⊆ W →
      IntegrableOn (fun p ↦ f p * φ p) W volume := by
    intro f φ hf hφ hφ_cpt hφ_ts
    have hcont : Continuous (fun p ↦ f p * φ p) := continuous_iff_continuousAt.mpr fun p ↦ by
      by_cases hp : p ∈ W
      · exact (hf.continuousOn.continuousAt (hW.mem_nhds hp)).mul hφ.continuous.continuousAt
      · exact continuousAt_const.congr
          ((notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hp (hφ_ts h)).mono fun q (hq : φ q = 0) ↦ by
            dsimp only; rw [hq, mul_zero])
    exact (hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hφ_cpt fun p hp ↦
        subset_tsupport φ fun h0 ↦ hp (by simp [h0]))).integrableOn
  have hint_cpt_left : ∀ (φ f : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ),
      ContDiff ℝ 0 φ → HasCompactSupport φ → tsupport φ ⊆ W → ContDiffOn ℝ 0 f W →
      IntegrableOn (fun p ↦ φ p * f p) W volume := fun φ f hφ hφ_cpt hφ_ts hf ↦
    (hint_cpt f φ hf hφ hφ_cpt hφ_ts).congr_fun (fun _ _ ↦ mul_comm _ _) hW_meas
  have hsupp_dt : ∀ φ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ, tsupport (timePartial φ) ⊆ tsupport φ :=
    fun φ ↦ closure_minimal (fun p hp ↦ by
      by_contra h; exact hp ((timePartial_congr_nhds (notMem_tsupport_iff_eventuallyEq.mp h)).trans
        (timePartial_zero p))) (isClosed_tsupport φ)
  have hsupp_ds : ∀ (i : Fin 3) (φ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ),
      tsupport (spacePartial i φ) ⊆ tsupport φ := fun i φ ↦
    closure_minimal (fun p hp ↦ by
      by_contra h
      exact hp ((spacePartial_congr_nhds i (notMem_tsupport_iff_eventuallyEq.mp h)).trans
        (spacePartial_zero i p))) (isClosed_tsupport φ)
  have hts_dt : ∀ {φ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ},
      tsupport φ ⊆ W → tsupport (timePartial φ) ⊆ W := fun {φ} h ↦ (hsupp_dt φ).trans h
  have hts_ds : ∀ (i : Fin 3) {φ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ},
      tsupport φ ⊆ W → tsupport (spacePartial i φ) ⊆ W := fun i {φ} h ↦ (hsupp_ds i φ).trans h
  have hcpt_dt : ∀ {φ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ},
      HasCompactSupport φ → HasCompactSupport (timePartial φ) := fun {φ} h ↦
    HasCompactSupport.of_support_subset_isCompact h
      ((subset_tsupport (timePartial φ)).trans (hsupp_dt φ))
  have hcpt_ds : ∀ (i : Fin 3) {φ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ},
      HasCompactSupport φ → HasCompactSupport (spacePartial i φ) := fun i {φ} h ↦
    HasCompactSupport.of_support_subset_isCompact h
      ((subset_tsupport (spacePartial i φ)).trans (hsupp_ds i φ))
  exact integral_linDualDot_ibp_core hW_meas
    (fun p hp i j ↦ differentiableAt_spaceSlice
      (((hU i j).contDiffAt (hW.mem_nhds hp)).differentiableAt one_ne_zero))
    (fun i j ↦ hint_cpt _ _ ((hv i).of_le zero_le_one)
      (contDiff_spacePartial (hdA_cd i j) (m := 0) (by norm_num) j).neg
      (hcpt_ds j (hdA_cpt i j)).neg
      (tsupport_neg (spacePartial j fun q ↦ dA q i j) ▸ hts_ds j (hdA_ts i j)))
    (fun i ↦ by
      have heq : (fun p ↦ v_field p i * (-(ρ p * timePartial (fun q ↦ dlam q i) p))) =
          fun p ↦ (-(v_field p i * ρ p)) * timePartial (fun q ↦ dlam q i) p :=
        funext fun p ↦ by ring
      rw [heq]; exact hint_cpt _ _ (((hv i).mul hρ).neg.of_le zero_le_one)
        (contDiff_timePartial (hdlam_cd i) (m := 0) (by norm_num))
        (hcpt_dt (hdlam_cpt i)) (hts_dt (hdlam_ts i)))
    (fun i j ↦ hint_cpt _ _ ((hU i j).of_le zero_le_one)
      (contDiff_timePartial (hdA_cd i j) (m := 0) (by norm_num))
      (hcpt_dt (hdA_cpt i j)) (hts_dt (hdA_ts i j)))
    (fun i j s r ↦ by
      have heq : (fun p ↦ U_field p i j *
          (linLeviCivita s j r * spacePartial r (fun q ↦ dB q i s) p)) =
          fun p ↦ (linLeviCivita s j r * U_field p i j) * spacePartial r (fun q ↦ dB q i s) p :=
        funext fun p ↦ by ring
      rw [heq]; exact hint_cpt _ _ ((contDiffOn_const.mul (hU i j)).of_le zero_le_one)
        (contDiff_spacePartial (hdB_cd i s) (m := 0) (by norm_num) r)
        (hcpt_ds r (hdB_cpt i s)) (hts_ds r (hdB_ts i s)))
    (fun i j k l ↦ by
      have heq : (fun p ↦ U_field p i j * (C i j k l * spacePartial l (fun q ↦ dlam q k) p)) =
          fun p ↦ (C i j k l * U_field p i j) * spacePartial l (fun q ↦ dlam q k) p :=
        funext fun p ↦ by ring
      rw [heq]; exact hint_cpt _ _ ((contDiffOn_const.mul (hU i j)).of_le zero_le_one)
        (contDiff_spacePartial (hdlam_cd k) (m := 0) (by norm_num) l)
        (hcpt_ds l (hdlam_cpt k)) (hts_ds l (hdlam_ts k)))
    (fun i j r s ↦ hint_cpt_left _ _ ((hdA_cd i j).of_le zero_le_one) (hdA_cpt i j) (hdA_ts i j)
      (((contDiffOn_const.mul (hα i r)).mul (hV s)).neg.of_le zero_le_one))
    (fun i r ↦ hint_cpt_left _ _ ((hdB_cd i r).of_le zero_le_one) (hdB_cpt i r) (hdB_ts i r)
      ((hα i r).neg.of_le zero_le_one))
    (fun k ↦ hint_cpt_left _ _ ((hdlam_cd k).of_le zero_le_one) (hdlam_cpt k) (hdlam_ts k)
      (contDiffOn_timePartial (hcd_ρv k) hW (m := 0) (by norm_num)))
    (fun k l i j ↦ hint_cpt_left _ _ ((hdlam_cd k).of_le zero_le_one) (hdlam_cpt k) (hdlam_ts k)
      ((contDiffOn_spacePartial (contDiffOn_const.mul (hU i j)) hW (m := 0) (by norm_num) l).neg))
    (fun i j ↦ hint_cpt_left _ _ ((hdA_cd i j).of_le zero_le_one) (hdA_cpt i j) (hdA_ts i j)
      (contDiffOn_spacePartial (hv i) hW (m := 0) (by norm_num) j))
    (fun i j ↦ hint_cpt_left _ _ ((hdA_cd i j).of_le zero_le_one) (hdA_cpt i j) (hdA_ts i j)
      ((contDiffOn_timePartial (hU i j) hW (m := 0) (by norm_num)).neg))
    (fun i s r j ↦ hint_cpt_left _ _ ((hdB_cd i s).of_le zero_le_one) (hdB_cpt i s) (hdB_ts i s)
      (contDiffOn_const.mul (contDiffOn_spacePartial (hU i j) hW (m := 0) (by norm_num) r)))
    (fun i ↦ by
      have hibp := integral_prod_mul_timePartial_of_tsupport_subset hΩ hT (hcd_ρv i)
        (hdlam_cd i) (hdlam_cpt i) (hdlam_ts i)
      have hl : ∫ p in W, (ρ p * v_field p i) * timePartial (fun q ↦ dlam q i) p =
          -∫ p in W, v_field p i * (-(ρ p * timePartial (fun q ↦ dlam q i) p)) := by
        rw [← integral_neg]; congr 1; ext p; ring
      have hr : -∫ p in W, timePartial (fun q ↦ ρ q * v_field q i) p * dlam p i =
          -∫ p in W, dlam p i * timePartial (fun q ↦ ρ q * v_field q i) p := by
        congr 1; congr 1; ext p; ring
      rw [hl, hr] at hibp; linarith)
    (fun i j ↦ by
      have hibp := integral_prod_mul_spacePartial_of_tsupport_subset hΩ j (hv i)
        (hdA_cd i j) (hdA_cpt i j) (hdA_ts i j)
      have hl : ∫ p in W, v_field p i * spacePartial j (fun q ↦ dA q i j) p =
          -∫ p in W, v_field p i * (-spacePartial j (fun q ↦ dA q i j) p) := by
        rw [← integral_neg]; congr 1; ext p; ring
      have hr : -∫ p in W, spacePartial j (fun q ↦ v_field q i) p * dA p i j =
          -∫ p in W, dA p i j * spacePartial j (fun q ↦ v_field q i) p := by
        congr 1; congr 1; ext p; ring
      rw [hl, hr] at hibp; linarith)
    (fun i j ↦ by
      have hibp := integral_prod_mul_timePartial_of_tsupport_subset hΩ hT (hU i j)
        (hdA_cd i j) (hdA_cpt i j) (hdA_ts i j)
      have hr : -∫ p in W, timePartial (fun q ↦ U_field q i j) p * dA p i j =
          ∫ p in W, dA p i j * (-timePartial (fun q ↦ U_field q i j) p) := by
        rw [← integral_neg]; congr 1; ext p; ring
      rw [hibp, hr])
    (fun i j s r ↦ by
      have hibp := integral_prod_mul_spacePartial_of_tsupport_subset hΩ r (hU i j)
        (hdB_cd i s) (hdB_cpt i s) (hdB_ts i s)
      have hl : ∫ p in W, U_field p i j *
          (linLeviCivita s j r * spacePartial r (fun q ↦ dB q i s) p) =
          linLeviCivita s j r * ∫ p in W, U_field p i j * spacePartial r (fun q ↦ dB q i s) p := by
        rw [← integral_const_mul]; congr 1; ext p; ring
      have hr : ∫ p in W, dB p i s *
          (linLeviCivita s r j * spacePartial r (fun q ↦ U_field q i j) p) =
          (-linLeviCivita s j r) *
            ∫ p in W, spacePartial r (fun q ↦ U_field q i j) p * dB p i s := by
        rw [← integral_const_mul]; congr 1; ext p; rw [linLeviCivita_swap_right s j r]; ring
      rw [hl, hibp, hr]; ring)
    (fun i j k l ↦ by
      have hibp := integral_prod_mul_spacePartial_of_tsupport_subset hΩ l
        (u := fun q ↦ C i j k l * U_field q i j) (contDiffOn_const.mul (hU i j))
        (hdlam_cd k) (hdlam_cpt k) (hdlam_ts k)
      have hl : ∫ p in W, U_field p i j * (C i j k l * spacePartial l (fun q ↦ dlam q k) p) =
          ∫ p in W, (fun q ↦ C i j k l * U_field q i j) p *
            spacePartial l (fun q ↦ dlam q k) p := by
        congr 1; ext p; ring
      have hr : -∫ p in W, spacePartial l (fun q ↦ C i j k l * U_field q i j) p * dlam p k =
          ∫ p in W, dlam p k * (-spacePartial l (fun q ↦ C k l i j * U_field q i j) p) := by
        rw [← integral_neg]; congr 1; ext p
        have hsp : spacePartial l (fun q ↦ C i j k l * U_field q i j) p =
            spacePartial l (fun q ↦ C k l i j * U_field q i j) p := by
          congr 1; ext q; rw [(hasMajorElasticSymmetry_iff C).mp hC i j k l]
        rw [hsp]; ring
      exact hl.trans (hibp.trans hr))

/-- Stationarity predicate for the dual action $S_M[D]$ at $D = (\lambda, A, B)$ with respect to
all smooth compactly supported variations $(\delta\lambda, \delta A, \delta B)$ in
$\Omega \times (0, T)$. -/
def IsStationaryLinearDualAction (C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) (V : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (M : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ)
    (vM : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → ℝ)
    (UM αM : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (T : ℝ)
    (lam : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (A B : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ) : Prop :=
  ∀ (dlam : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (dA dB : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ),
    (∀ i, ContDiff ℝ ∞ (fun q ↦ dlam q i)) → (∀ i, HasCompactSupport (fun q ↦ dlam q i)) →
    (∀ i, tsupport (fun q ↦ dlam q i) ⊆ Ω ×ˢ Ioo 0 T) →
    (∀ i j, ContDiff ℝ ∞ (fun q ↦ dA q i j)) → (∀ i j, HasCompactSupport (fun q ↦ dA q i j)) →
    (∀ i j, tsupport (fun q ↦ dA q i j) ⊆ Ω ×ˢ Ioo 0 T) →
    (∀ i s, ContDiff ℝ ∞ (fun q ↦ dB q i s)) → (∀ i s, HasCompactSupport (fun q ↦ dB q i s)) →
    (∀ i s, tsupport (fun q ↦ dB q i s) ⊆ Ω ×ˢ Ioo 0 T) →
    deriv (fun ε : ℝ ↦ linearDislocDualAction C ρ V M vM UM αM Ω T
      (fun q i ↦ lam q i + ε * dlam q i) (fun q i j ↦ A q i j + ε * dA q i j)
      (fun q i s ↦ B q i s + ε * dB q i s)) 0 = 0

theorem isStationaryLinearDualAction_def (C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) (V : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (M : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ)
    (vM : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → ℝ)
    (UM αM : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (T : ℝ)
    (lam : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (A B : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ) :
    IsStationaryLinearDualAction C ρ V M vM UM αM Ω T lam A B =
      (∀ (dlam : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
        (dA dB : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ),
        (∀ i, ContDiff ℝ ∞ (fun q ↦ dlam q i)) → (∀ i, HasCompactSupport (fun q ↦ dlam q i)) →
        (∀ i, tsupport (fun q ↦ dlam q i) ⊆ Ω ×ˢ Ioo 0 T) →
        (∀ i j, ContDiff ℝ ∞ (fun q ↦ dA q i j)) → (∀ i j, HasCompactSupport (fun q ↦ dA q i j)) →
        (∀ i j, tsupport (fun q ↦ dA q i j) ⊆ Ω ×ˢ Ioo 0 T) →
        (∀ i s, ContDiff ℝ ∞ (fun q ↦ dB q i s)) → (∀ i s, HasCompactSupport (fun q ↦ dB q i s)) →
        (∀ i s, tsupport (fun q ↦ dB q i s) ⊆ Ω ×ˢ Ioo 0 T) →
        deriv (fun ε : ℝ ↦ linearDislocDualAction C ρ V M vM UM αM Ω T
          (fun q i ↦ lam q i + ε * dlam q i) (fun q i j ↦ A q i j + ε * dA q i j)
          (fun q i s ↦ B q i s + ε * dB q i s)) 0 = 0) := by rfl

@[simp, grind =] theorem isStationaryLinearDualAction_iff
    (C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) (V : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (M : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ)
    (vM : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → ℝ)
    (UM αM : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (T : ℝ)
    (lam : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (A B : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ) :
    IsStationaryLinearDualAction C ρ V M vM UM αM Ω T lam A B ↔
      ∀ (dlam : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
        (dA dB : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ),
        (∀ i, ContDiff ℝ ∞ (fun q ↦ dlam q i)) → (∀ i, HasCompactSupport (fun q ↦ dlam q i)) →
        (∀ i, tsupport (fun q ↦ dlam q i) ⊆ Ω ×ˢ Ioo 0 T) →
        (∀ i j, ContDiff ℝ ∞ (fun q ↦ dA q i j)) → (∀ i j, HasCompactSupport (fun q ↦ dA q i j)) →
        (∀ i j, tsupport (fun q ↦ dA q i j) ⊆ Ω ×ˢ Ioo 0 T) →
        (∀ i s, ContDiff ℝ ∞ (fun q ↦ dB q i s)) → (∀ i s, HasCompactSupport (fun q ↦ dB q i s)) →
        (∀ i s, tsupport (fun q ↦ dB q i s) ⊆ Ω ×ˢ Ioo 0 T) →
        deriv (fun ε : ℝ ↦ linearDislocDualAction C ρ V M vM UM αM Ω T
          (fun q i ↦ lam q i + ε * dlam q i) (fun q i j ↦ A q i j + ε * dA q i j)
          (fun q i s ↦ B q i s + ε * dB q i s)) 0 = 0 := Iff.rfl

/-- **Dual Euler--Lagrange recovery theorem for linear dislocation mechanics** (Section 4,
lines 273–277): if $D = (\lambda, A, B)$ is a stationary point of $S_M$ for a smooth Legendre
inverse $Q_M = (v_M, U_M, \alpha_M)$ under major elastic symmetry $C_{klij} = C_{ijkl}$, then the
reconstructed primal fields $Q_M(p(D))$ satisfy the linearized dislocation PDE system
`\label{eq:lin_FDM}` everywhere on $\Omega \times (0, T)$, regardless of the choice of
potential $M$. -/
theorem isLinearDislocationSolution_of_stationary_linearDualAction
    {C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ} (hC : HasMajorElasticSymmetry C)
    {Ω U_open : Set (EuclideanSpace ℝ (Fin 3))} {J : Set ℝ} {T : ℝ}
    (hΩ : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hT : 0 < T)
    (hU_open : IsOpen U_open) (hJ : IsOpen J)
    (hsub : closure Ω ×ˢ Icc 0 T ⊆ U_open ×ˢ J)
    {ρ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    {V lam : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ}
    {A B : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ}
    {M : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ}
    {vM : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → ℝ}
    {UM αM : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ}
    (hinv : IsLinearLegendreInverse M vM UM αM)
    (hQ_cd : ContDiff ℝ 1 (fun p : (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) ↦
      (vM p.1 p.2.1 p.2.2, UM p.1 p.2.1 p.2.2, αM p.1 p.2.1 p.2.2)))
    (hρ : ContDiffOn ℝ 1 ρ (U_open ×ˢ J))
    (hV : ∀ s, ContDiffOn ℝ 1 (fun q ↦ V q s) (U_open ×ˢ J))
    (hlam : ∀ i, ContDiffOn ℝ 2 (fun q ↦ lam q i) (U_open ×ˢ J))
    (hA : ∀ i j, ContDiffOn ℝ 2 (fun q ↦ A q i j) (U_open ×ˢ J))
    (hB : ∀ i s, ContDiffOn ℝ 2 (fun q ↦ B q i s) (U_open ×ˢ J))
    (hstat : IsStationaryLinearDualAction C ρ V M vM UM αM Ω T lam A B) :
    IsLinearDislocationSolution C ρ V Ω T
      (fun q ↦ vM (linDualMomentumVar ρ lam A q) (linDualDistortionVar C lam A B q)
        (linDualIncompatibilityVar V A B q))
      (fun q ↦ UM (linDualMomentumVar ρ lam A q) (linDualDistortionVar C lam A B q)
        (linDualIncompatibilityVar V A B q))
      (fun q ↦ αM (linDualMomentumVar ρ lam A q) (linDualDistortionVar C lam A B q)
        (linDualIncompatibilityVar V A B q)) := by
  let W := Ω ×ˢ Ioo 0 T
  have hW : IsOpen W := hΩ.prod isOpen_Ioo
  have hWU : W ⊆ U_open ×ˢ J := (Set.prod_mono subset_closure Ioo_subset_Icc_self).trans hsub
  have hlam1 : ∀ i, ContDiffOn ℝ 1 (fun q ↦ lam q i) (U_open ×ˢ J) :=
    fun i ↦ (hlam i).of_le one_le_two
  have hA1 : ∀ i j, ContDiffOn ℝ 1 (fun q ↦ A q i j) (U_open ×ˢ J) :=
    fun i j ↦ (hA i j).of_le one_le_two
  have hB1 : ∀ i s, ContDiffOn ℝ 1 (fun q ↦ B q i s) (U_open ×ˢ J) :=
    fun i s ↦ (hB i s).of_le one_le_two
  let p_field : EuclideanSpace ℝ (Fin 3) × ℝ →
      (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) := fun q ↦
    (linDualMomentumVar ρ lam A q, linDualDistortionVar C lam A B q,
      linDualIncompatibilityVar V A B q)
  have hp_cd : ContDiffOn ℝ 1 p_field W := by
    dsimp only [p_field]
    refine ContDiffOn.prodMk (contDiffOn_pi.mpr fun i ↦ ?_)
      (ContDiffOn.prodMk (contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ ?_)
        (contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun r ↦ ?_))
    · simp only [linDualMomentumVar_apply]
      exact (ContDiffOn.sum fun j _ ↦
        (contDiffOn_spacePartial (hA i j) (hU_open.prod hJ) (m := 1) le_rfl j).mono hWU).neg.sub
        ((hρ.mono hWU).mul
          ((contDiffOn_timePartial (hlam i) (hU_open.prod hJ) (m := 1) le_rfl).mono hWU))
    · simp only [linDualDistortionVar_apply]
      exact (((contDiffOn_timePartial (hA i j) (hU_open.prod hJ) (m := 1) le_rfl).mono hWU).add
        (ContDiffOn.sum fun s _ ↦ ContDiffOn.sum fun r _ ↦ contDiffOn_const.mul
          ((contDiffOn_spacePartial (hB i s) (hU_open.prod hJ) (m := 1) le_rfl r).mono hWU))).add
        (ContDiffOn.sum fun k _ ↦ ContDiffOn.sum fun l _ ↦ contDiffOn_const.mul
          ((contDiffOn_spacePartial (hlam k) (hU_open.prod hJ) (m := 1) le_rfl l).mono hWU))
    · simp only [linDualIncompatibilityVar_apply]
      exact (ContDiffOn.sum fun j _ ↦ ContDiffOn.sum fun s _ ↦
        (((hA1 i j).mono hWU).mul contDiffOn_const).mul ((hV s).mono hWU)).neg.sub
        ((hB1 i r).mono hWU)
  let v_field : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ :=
    fun q ↦ vM (p_field q).1 (p_field q).2.1 (p_field q).2.2
  let U_field : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ :=
    fun q ↦ UM (p_field q).1 (p_field q).2.1 (p_field q).2.2
  let α_field : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ :=
    fun q ↦ αM (p_field q).1 (p_field q).2.1 (p_field q).2.2
  have hQ_comp : ContDiffOn ℝ 1 (fun q ↦ (v_field q, U_field q, α_field q)) W :=
    hQ_cd.comp_contDiffOn hp_cd
  have hv_cd : ∀ i, ContDiffOn ℝ 1 (fun q ↦ v_field q i) W :=
    fun i ↦ contDiffOn_pi.mp (contDiff_fst.comp_contDiffOn hQ_comp) i
  have hU_cd : ∀ i j, ContDiffOn ℝ 1 (fun q ↦ U_field q i j) W := fun i j ↦
    contDiffOn_pi.mp (contDiffOn_pi.mp (contDiff_fst.comp_contDiffOn
      (contDiff_snd.comp_contDiffOn hQ_comp)) i) j
  have hα_cd : ∀ i r, ContDiffOn ℝ 1 (fun q ↦ α_field q i r) W := fun i r ↦
    contDiffOn_pi.mp (contDiffOn_pi.mp (contDiff_snd.comp_contDiffOn
      (contDiff_snd.comp_contDiffOn hQ_comp)) i) r
  have hts0 : tsupport (0 : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) ⊆ W := by
    rw [tsupport_zero]; exact empty_subset _
  have hvar_zero : ∀ (dlam : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
      (dA dB : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ),
      (∀ i, ContDiff ℝ ∞ (fun q ↦ dlam q i)) → (∀ i, HasCompactSupport (fun q ↦ dlam q i)) →
      (∀ i, tsupport (fun q ↦ dlam q i) ⊆ W) →
      (∀ i j, ContDiff ℝ ∞ (fun q ↦ dA q i j)) → (∀ i j, HasCompactSupport (fun q ↦ dA q i j)) →
      (∀ i j, tsupport (fun q ↦ dA q i j) ⊆ W) →
      (∀ i s, ContDiff ℝ ∞ (fun q ↦ dB q i s)) → (∀ i s, HasCompactSupport (fun q ↦ dB q i s)) →
      (∀ i s, tsupport (fun q ↦ dB q i s) ⊆ W) →
      ∫ q in W, ((∑ i : Fin 3, dlam q i * linMomentumResidual C ρ v_field U_field q i) +
        (∑ i : Fin 3, ∑ j : Fin 3,
          dA q i j * linDistortionResidual V v_field U_field α_field q i j) +
        (∑ i : Fin 3, ∑ s : Fin 3,
          dB q i s * linIncompatibilityResidual U_field α_field q i s)) = 0 := by
    intro dlam dA dB hdl_s hdl_c hdl_t hdA_s hdA_c hdA_t hdB_s hdB_c hdB_t
    have hd := (hasDerivAt_linearDislocDualAction (C := C)
      hΩ hΩ_bdd hU_open hJ hsub hinv hQ_cd hρ hV
      hlam1 (fun i ↦ ((hdl_s i).of_le (by simp)).contDiffOn)
      hA1 (fun i j ↦ ((hdA_s i j).of_le (by simp)).contDiffOn)
      hB1 (fun i s ↦ ((hdB_s i s).of_le (by simp)).contDiffOn)).deriv
    have hs := hstat dlam dA dB hdl_s hdl_c hdl_t hdA_s hdA_c hdA_t hdB_s hdB_c hdB_t
    have hibp := integral_linDualDot_variation_eq_residuals hC hΩ hT (hρ.mono hWU)
      (fun s ↦ (hV s).mono hWU) hv_cd hU_cd hα_cd
      (fun i ↦ (hdl_s i).of_le (by simp)) hdl_c hdl_t
      (fun i j ↦ (hdA_s i j).of_le (by simp)) hdA_c hdA_t
      (fun i s ↦ (hdB_s i s).of_le (by simp)) hdB_c hdB_t
    rw [← hibp, ← hd, hs]
  have hcont_sum3 : ∀ {g : Fin 3 → EuclideanSpace ℝ (Fin 3) × ℝ → ℝ},
      (∀ i, ContinuousOn (g i) W) → ContinuousOn (fun q ↦ ∑ i : Fin 3, g i q) W := fun hg ↦ by
    simp_rw [Fin.sum_univ_three]; exact ((hg 0).add (hg 1)).add (hg 2)
  rw [isLinearDislocationSolution_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx t ht i₀
    simp only [linMomentumResidual_apply, linearCauchyStress_apply]
    refine eq_zero_on_prod_of_integral_contDiff_mul_eq_zero hΩ
      ((contDiffOn_timePartial ((hρ.mono hWU).mul (hv_cd i₀)) hW (m := 0)
        (by norm_num)).continuousOn.sub (hcont_sum3 fun j ↦
          (contDiffOn_spacePartial (ContDiffOn.sum fun k _ ↦ ContDiffOn.sum fun l _ ↦
            contDiffOn_const.mul (hU_cd k l)) hW (m := 0) (by norm_num) j).continuousOn))
      (fun φ hφ hφ_c hφ_t ↦ ?_) x hx t ht
    have hv0 := hvar_zero (fun q i ↦ if i = i₀ then φ q else 0) 0 0
      (fun i ↦ by split_ifs with h <;> [exact hφ; exact contDiff_const])
      (fun i ↦ by split_ifs with h <;> [exact hφ_c; exact HasCompactSupport.zero])
      (fun i ↦ by split_ifs with h <;> [exact hφ_t; exact hts0])
      (fun _ _ ↦ contDiff_const) (fun _ _ ↦ HasCompactSupport.zero) (fun _ _ ↦ hts0)
      (fun _ _ ↦ contDiff_const) (fun _ _ ↦ HasCompactSupport.zero) (fun _ _ ↦ hts0)
    have hpt : ∀ q, ((∑ i : Fin 3, (if i = i₀ then φ q else 0) *
          linMomentumResidual C ρ v_field U_field q i) +
        (∑ i : Fin 3, ∑ j : Fin 3, (0 : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ) q i j *
          linDistortionResidual V v_field U_field α_field q i j) +
        (∑ i : Fin 3, ∑ s : Fin 3, (0 : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ) q i s *
          linIncompatibilityResidual U_field α_field q i s)) =
        linMomentumResidual C ρ v_field U_field q i₀ * φ q := fun q ↦ by
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Pi.zero_apply, Finset.sum_const_zero, add_zero]; ring
    simp_rw [hpt] at hv0
    simp only [linMomentumResidual_apply, linearCauchyStress_apply] at hv0
    exact hv0
  · intro x hx t ht i₀ j₀
    simp only [linDistortionResidual_apply]
    refine eq_zero_on_prod_of_integral_contDiff_mul_eq_zero hΩ
      (((contDiffOn_spacePartial (hv_cd i₀) hW (m := 0) (by norm_num) j₀).continuousOn.sub
        (contDiffOn_timePartial (hU_cd i₀ j₀) hW (m := 0) (by norm_num)).continuousOn).sub
        (hcont_sum3 fun r ↦ hcont_sum3 fun s ↦ ((continuousOn_const.mul
          (hα_cd i₀ r).continuousOn).mul ((hV s).mono hWU).continuousOn)))
      (fun φ hφ hφ_c hφ_t ↦ ?_) x hx t ht
    have hv0 := hvar_zero 0 (fun q i j ↦ if i = i₀ ∧ j = j₀ then φ q else 0) 0
      (fun _ ↦ contDiff_const) (fun _ ↦ HasCompactSupport.zero) (fun _ ↦ hts0)
      (fun i j ↦ by split_ifs with h <;> [exact hφ; exact contDiff_const])
      (fun i j ↦ by split_ifs with h <;> [exact hφ_c; exact HasCompactSupport.zero])
      (fun i j ↦ by split_ifs with h <;> [exact hφ_t; exact hts0])
      (fun _ _ ↦ contDiff_const) (fun _ _ ↦ HasCompactSupport.zero) (fun _ _ ↦ hts0)
    have hpt : ∀ q, ((∑ i : Fin 3, (0 : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ) q i *
          linMomentumResidual C ρ v_field U_field q i) +
        (∑ i : Fin 3, ∑ j : Fin 3, (if i = i₀ ∧ j = j₀ then φ q else 0) *
          linDistortionResidual V v_field U_field α_field q i j) +
        (∑ i : Fin 3, ∑ s : Fin 3, (0 : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ) q i s *
          linIncompatibilityResidual U_field α_field q i s)) =
        linDistortionResidual V v_field U_field α_field q i₀ j₀ * φ q := fun q ↦ by
      have hs : (∑ i : Fin 3, ∑ j : Fin 3, (if i = i₀ ∧ j = j₀ then φ q else 0) *
          linDistortionResidual V v_field U_field α_field q i j) =
          φ q * linDistortionResidual V v_field U_field α_field q i₀ j₀ := by
        fin_cases i₀ <;> fin_cases j₀ <;> simp [Fin.sum_univ_three]
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, add_zero, hs]; ring
    simp_rw [hpt] at hv0
    simp only [linDistortionResidual_apply] at hv0
    exact hv0
  · intro x hx t ht i₀ s₀
    simp only [linIncompatibilityResidual_apply]
    refine eq_zero_on_prod_of_integral_contDiff_mul_eq_zero hΩ
      ((hcont_sum3 fun r ↦ hcont_sum3 fun j ↦ continuousOn_const.mul
        (contDiffOn_spacePartial (hU_cd i₀ j) hW (m := 0) (by norm_num) r).continuousOn).sub
        (hα_cd i₀ s₀).continuousOn)
      (fun φ hφ hφ_c hφ_t ↦ ?_) x hx t ht
    have hv0 := hvar_zero 0 0 (fun q i s ↦ if i = i₀ ∧ s = s₀ then φ q else 0)
      (fun _ ↦ contDiff_const) (fun _ ↦ HasCompactSupport.zero) (fun _ ↦ hts0)
      (fun _ _ ↦ contDiff_const) (fun _ _ ↦ HasCompactSupport.zero) (fun _ _ ↦ hts0)
      (fun i s ↦ by split_ifs with h <;> [exact hφ; exact contDiff_const])
      (fun i s ↦ by split_ifs with h <;> [exact hφ_c; exact HasCompactSupport.zero])
      (fun i s ↦ by split_ifs with h <;> [exact hφ_t; exact hts0])
    have hpt : ∀ q, ((∑ i : Fin 3, (0 : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ) q i *
          linMomentumResidual C ρ v_field U_field q i) +
        (∑ i : Fin 3, ∑ j : Fin 3, (0 : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ) q i j *
          linDistortionResidual V v_field U_field α_field q i j) +
        (∑ i : Fin 3, ∑ s : Fin 3, (if i = i₀ ∧ s = s₀ then φ q else 0) *
          linIncompatibilityResidual U_field α_field q i s)) =
        linIncompatibilityResidual U_field α_field q i₀ s₀ * φ q := fun q ↦ by
      have hs : (∑ i : Fin 3, ∑ s : Fin 3, (if i = i₀ ∧ s = s₀ then φ q else 0) *
          linIncompatibilityResidual U_field α_field q i s) =
          φ q * linIncompatibilityResidual U_field α_field q i₀ s₀ := by
        fin_cases i₀ <;> fin_cases s₀ <;> simp [Fin.sum_univ_three]
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, add_zero, hs]; ring
    simp_rw [hpt] at hv0
    simp only [linIncompatibilityResidual_apply] at hv0
    exact hv0

end LinearEulerLagrange

end Papers.arxiv_2211_00079

end
