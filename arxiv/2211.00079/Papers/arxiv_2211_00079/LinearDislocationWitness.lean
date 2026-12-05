module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amit Acharya, "A dual variational principle for nonlinear dislocation dynamics",
arXiv:2211.00079 (2022-10-27), https://arxiv.org/abs/2211.00079. Original paper copyright
(c) 2022 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2211_00079.LinearDislocationVariation

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Linear Dislocation Mechanics: Non-Invariant Convex Potential Witness & Printed-Sign Counterexample

This module formalizes the non-invariant strictly convex quadratic potential remark (Section 4,
line 277 of `arXiv:2211.00079`), its unit-ball non-vacuity realization on `Metric.ball 0 1`, and
an explicit counterexample demonstrating the sign discrepancy `- e_{sjr} \partial_r B_{is}` vs.
`+ e_{sjr} \partial_r B_{is}` in Section 4 (lines 246 and 252).

## Main declarations

* `linQuadraticPotential`, `linQuadraticPotential_skew_dependence`,
  `isLinearLegendreInverse_linQuadraticPotential`, `linLegendreTransform_linQuadraticPotential`,
  `linearDisloc_ball_witness`: isotropic strictly convex quadratic potential $M(v, U, \alpha)$,
  its dependence on the skew-symmetric part of $U$, its Legendre dual $M^*$, and a stationary
  realization on `Metric.ball 0 1 ×ˢ Ioo 0 1`.
* `linDualDistortionVarPrinted`, `printedLinearDislocDualAction`,
  `counterexample_linDualDistortionVar_printed_sign`: counterexample showing that the printed sign
  `- e_{sjr} \partial_r B_{is}` in lines 246 and 252 admits stationary points violating
  `\label{eq:lin_FDM}`.

## Source correspondence

* `Dislocations_dual.tex` (`arXiv:2211.00079v1`), Section 4
  (`\label{sec:dual_lin_disloc}`, lines 246, 252, and 277):
  - Non-invariant convex quadratic potential remark (line 277): `linQuadraticPotential`,
    `linQuadraticPotential_skew_dependence`, `isLinearLegendreInverse_linQuadraticPotential`,
    `linLegendreTransform_linQuadraticPotential`, `linearDisloc_ball_witness`.

## Formalization Notes

* Display sign counterexample on `Dislocations_dual.tex`
  (`arXiv:2211.00079v1`, Section 4, lines 246 & 252):
  `counterexample_linDualDistortionVar_printed_sign` exhibits a smooth stationary point of
  `printedLinearDislocDualAction` (built with `- e_{sjr} \partial_r B_{is}`) whose reconstructed
  fields fail `linIncompatibilityResidual = 0` at `(0, 1/2)`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace Papers.arxiv_2211_00079

private lemma hasFDerivAt_quad_v
    (p₀ : (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)) (i : Fin 3) :
    HasFDerivAt (fun p : (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) ↦ p.1 i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ)
          ((Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)))) p₀ :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp p₀
    (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ)
      ((Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ))).hasFDerivAt)

private lemma hasFDerivAt_quad_U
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

private lemma hasFDerivAt_quad_α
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

/-! ### Non-Invariant Convex Quadratic Potential and Ball Domain Witness -/

section NonInvariantQuadraticWitness

/-- Isotropic strictly convex quadratic potential
$M(v, U, \alpha) = \frac{1}{2}\big(\sum_i v_i^2 + \sum_{i,j} U_{ij}^2 +
\sum_{i,r} \alpha_{ir}^2\big)$ (Section 4, line 277). -/
def linQuadraticPotential (v : Fin 3 → ℝ) (U α : Fin 3 → Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((∑ i : Fin 3, v i ^ 2) + (∑ i : Fin 3, ∑ j : Fin 3, U i j ^ 2) +
    ∑ i : Fin 3, ∑ r : Fin 3, α i r ^ 2)

theorem linQuadraticPotential_def (v : Fin 3 → ℝ) (U α : Fin 3 → Fin 3 → ℝ) :
    linQuadraticPotential v U α = (1 / 2 : ℝ) * ((∑ i : Fin 3, v i ^ 2) +
      (∑ i : Fin 3, ∑ j : Fin 3, U i j ^ 2) + ∑ i : Fin 3, ∑ r : Fin 3, α i r ^ 2) := by rfl

@[simp, grind =] theorem linQuadraticPotential_apply (v : Fin 3 → ℝ) (U α : Fin 3 → Fin 3 → ℝ) :
    linQuadraticPotential v U α = (1 / 2 : ℝ) * ((∑ i : Fin 3, v i ^ 2) +
      (∑ i : Fin 3, ∑ j : Fin 3, U i j ^ 2) + ∑ i : Fin 3, ∑ r : Fin 3, α i r ^ 2) := by rfl

/-- Orthogonal energy decomposition
$M(v, U, \alpha) = M(v, \mathrm{sym}(U), \alpha) + \frac{1}{2} \sum_{i,j} \mathrm{skew}(U)_{ij}^2$,
showing that any strictly convex potential $M$ must depend on the skew-symmetric part of $U$ and
cannot be invariant under superposed infinitesimal rigid rotations (Section 4, line 277). -/
theorem linQuadraticPotential_skew_dependence (v : Fin 3 → ℝ) (U α : Fin 3 → Fin 3 → ℝ) :
    linQuadraticPotential v U α =
      linQuadraticPotential v (symTensorPart U) α +
        (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, skewTensorPart U i j ^ 2 := by
  simp only [linQuadraticPotential_apply, symTensorPart_apply, skewTensorPart_apply]
  have hcross : ∑ i : Fin 3, ∑ j : Fin 3, (U i j + U j i) * (U i j - U j i) = 0 := by
    have hswap : (∑ i : Fin 3, ∑ j : Fin 3, (U i j + U j i) * (U i j - U j i)) =
        ∑ i : Fin 3, ∑ j : Fin 3, (U j i + U i j) * (U j i - U i j) := by rw [Finset.sum_comm]
    have hneg : (∑ i : Fin 3, ∑ j : Fin 3, (U j i + U i j) * (U j i - U i j)) =
        -(∑ i : Fin 3, ∑ j : Fin 3, (U i j + U j i) * (U i j - U j i)) := by
      simp only [← Finset.sum_neg_distrib]; congr 1; ext i; congr 1; ext j; ring
    linarith
  have hsq : ∀ i j : Fin 3, U i j ^ 2 = ((U i j + U j i) / 2) ^ 2 +
      ((U i j - U j i) / 2) ^ 2 + (1 / 2 : ℝ) * ((U i j + U j i) * (U i j - U j i)) :=
    fun i j ↦ by ring
  simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum, hcross]; ring

/-- The identity map $Q_M(p) = (p_v, p_U, p_\alpha)$ is the exact Legendre inverse of
`linQuadraticPotential`. -/
theorem isLinearLegendreInverse_linQuadraticPotential :
    IsLinearLegendreInverse linQuadraticPotential
      (fun pv _ _ ↦ pv) (fun _ pU _ ↦ pU) (fun _ _ pα ↦ pα) := by
  rw [isLinearLegendreInverse_iff]
  intro pv pU pα
  simp_rw [linQuadraticPotential_apply, sq]
  have h1 := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    (hasFDerivAt_quad_v (pv, pU, pα) i).fun_mul (hasFDerivAt_quad_v (pv, pU, pα) i)
  have h2 := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
      (hasFDerivAt_quad_U (pv, pU, pα) i j).fun_mul (hasFDerivAt_quad_U (pv, pU, pα) i j)
  have h3 := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    HasFDerivAt.fun_sum (u := Finset.univ) fun r _ ↦
      (hasFDerivAt_quad_α (pv, pU, pα) i r).fun_mul (hasFDerivAt_quad_α (pv, pU, pα) i r)
  refine (((h1.fun_add h2).fun_add h3).const_mul (1 / 2 : ℝ)).congr_fderiv
    (ContinuousLinearMap.ext fun dq ↦ ?_)
  simp only [ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    smul_apply, add_apply, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
    linDualDot_apply]
  rw [mul_add, mul_add]
  simp_rw [Finset.mul_sum]
  have hs1 : (∑ x : Fin 3, (1 / 2 : ℝ) * (pv x * dq.1 x + pv x * dq.1 x)) =
      ∑ x : Fin 3, dq.1 x * pv x := Finset.sum_congr rfl fun _ _ ↦ by ring
  have hs2 : (∑ x : Fin 3, ∑ x_1 : Fin 3,
        (1 / 2 : ℝ) * (pU x x_1 * dq.2.1 x x_1 + pU x x_1 * dq.2.1 x x_1)) =
      ∑ x : Fin 3, ∑ x_1 : Fin 3, dq.2.1 x x_1 * pU x x_1 :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hs3 : (∑ x : Fin 3, ∑ x_1 : Fin 3,
        (1 / 2 : ℝ) * (pα x x_1 * dq.2.2 x x_1 + pα x x_1 * dq.2.2 x x_1)) =
      ∑ x : Fin 3, ∑ x_1 : Fin 3, dq.2.2 x x_1 * pα x x_1 :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hs1, hs2, hs3]

/-- Closed-form Legendre dual potential $M^*(p) = \frac{1}{2} \|p\|^2$ for
`linQuadraticPotential`. -/
theorem linLegendreTransform_linQuadraticPotential
    (pv : Fin 3 → ℝ) (pU pα : Fin 3 → Fin 3 → ℝ) :
    linLegendreTransform linQuadraticPotential
      (fun pv _ _ ↦ pv) (fun _ pU _ ↦ pU) (fun _ _ pα ↦ pα) pv pU pα =
      linQuadraticPotential pv pU pα := by
  simp only [linLegendreTransform_apply, linDualDot_apply, linQuadraticPotential_apply]
  have hsq : ∀ a : ℝ, a * a = a ^ 2 := fun a ↦ by ring
  simp_rw [hsq]; ring

/-- **Non-vacuity realization on the unit ball `Metric.ball 0 1` in `ℝ³`** (Section 4, line 277):
with the non-invariant quadratic potential `linQuadraticPotential` and identity Legendre inverse
$Q_M(p) = p$, any major-symmetric stiffness tensor $C$ (here $C_{ijkl} = \delta_{ik}\delta_{jl} +
\delta_{il}\delta_{jk}$), uniform density $\rho \equiv 1$, and zero dislocation velocity
$V \equiv 0$, vanishing dual fields $(\lambda, A, B) = (0, 0, 0)$ form a stationary point of $S_M$
and recover a classical solution of `\label{eq:lin_FDM}` on `Metric.ball 0 1 ×ˢ Ioo 0 1`. -/
theorem linearDisloc_ball_witness :
    let C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ := fun i j k l ↦
      (if i = k ∧ j = l then 1 else 0) + (if i = l ∧ j = k then 1 else 0)
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
    let ρ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun _ ↦ 1
    let V : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ := fun _ _ ↦ 0
    HasMinorElasticSymmetry C ∧ HasMajorElasticSymmetry C ∧
      IsStationaryLinearDualAction C ρ V linQuadraticPotential
        (fun pv _ _ ↦ pv) (fun _ pU _ ↦ pU) (fun _ _ pα ↦ pα) Ω 1 0 0 0 ∧
      IsLinearDislocationSolution C ρ V Ω 1 0 0 0 := by
  dsimp only
  let C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ := fun i j k l ↦
    (if i = k ∧ j = l then 1 else 0) + (if i = l ∧ j = k then 1 else 0)
  let Ω : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
  let ρ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun _ ↦ 1
  let V : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ := fun _ _ ↦ 0
  have hminor : HasMinorElasticSymmetry C := (hasMinorElasticSymmetry_iff C).mpr
    ⟨fun i j k l ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> norm_num [C],
     fun i j k l ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> norm_num [C]⟩
  have hmajor : HasMajorElasticSymmetry C := (hasMajorElasticSymmetry_iff C).mpr fun i j k l ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> norm_num [C]
  have hQ_cd : ContDiff ℝ 1
      (fun p : (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) ↦ (p.1, p.2.1, p.2.2)) :=
    contDiff_id
  have hsub : closure Ω ×ˢ Icc 0 1 ⊆ (univ : Set (EuclideanSpace ℝ (Fin 3))) ×ˢ (univ : Set ℝ) :=
    fun _ _ ↦ ⟨mem_univ _, mem_univ _⟩
  have hp0 : ∀ q, linDualMomentumVar ρ 0 0 q = 0 := fun q ↦ by
    ext i; simp [linDualMomentumVar_apply]
  have hU0 : ∀ q, linDualDistortionVar C 0 0 0 q = 0 := fun q ↦ by
    ext i j; simp [linDualDistortionVar_apply]
  have hα0 : ∀ q, linDualIncompatibilityVar V 0 0 q = 0 := fun q ↦ by
    ext i r; simp [linDualIncompatibilityVar_apply]
  have hstat : IsStationaryLinearDualAction C ρ V linQuadraticPotential
      (fun pv _ _ ↦ pv) (fun _ pU _ ↦ pU) (fun _ _ pα ↦ pα) Ω 1 0 0 0 := by
    rw [isStationaryLinearDualAction_iff]
    intro dlam dA dB hdl_s _ _ hdA_s _ _ hdB_s _ _
    have hd := (hasDerivAt_linearDislocDualAction (C := C) (Ω := Ω) (U_open := univ) (J := univ)
      (T := 1) (ρ := ρ) (V := V) (lam := 0) (A := 0) (B := 0)
      isOpen_ball isBounded_ball isOpen_univ isOpen_univ hsub
      isLinearLegendreInverse_linQuadraticPotential hQ_cd
      contDiffOn_const (fun _ ↦ contDiffOn_const)
      (fun _ ↦ contDiffOn_const) (fun i ↦ ((hdl_s i).of_le (by simp)).contDiffOn)
      (fun _ _ ↦ contDiffOn_const) (fun i j ↦ ((hdA_s i j).of_le (by simp)).contDiffOn)
      (fun _ _ ↦ contDiffOn_const) (fun i s ↦ ((hdB_s i s).of_le (by simp)).contDiffOn)).deriv
    rw [hd]
    simp only [hp0, hU0, hα0, linDualDot_apply, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero]
    exact MeasureTheory.integral_zero _ ℝ
  have hsol := isLinearDislocationSolution_of_stationary_linearDualAction hmajor
    (Ω := Ω) (U_open := univ) (J := univ) (T := 1)
    isOpen_ball isBounded_ball zero_lt_one isOpen_univ isOpen_univ hsub
    isLinearLegendreInverse_linQuadraticPotential hQ_cd
    contDiffOn_const (fun _ ↦ contDiffOn_const)
    (fun _ ↦ contDiffOn_const) (fun _ _ ↦ contDiffOn_const) (fun _ _ ↦ contDiffOn_const) hstat
  have h01 : (fun q ↦ linDualMomentumVar ρ 0 0 q) = 0 := funext hp0
  have h02 : (fun q ↦ linDualDistortionVar C 0 0 0 q) = 0 := funext hU0
  have h03 : (fun q ↦ linDualIncompatibilityVar V 0 0 q) = 0 := funext hα0
  have hsol' : IsLinearDislocationSolution C ρ V Ω 1
      (fun q ↦ linDualMomentumVar ρ 0 0 q) (fun q ↦ linDualDistortionVar C 0 0 0 q)
      (fun q ↦ linDualIncompatibilityVar V 0 0 q) := hsol
  rw [h01, h02, h03] at hsol'
  exact ⟨hminor, hmajor, hstat, hsol'⟩

/-! ### Printed Sign Counterexample for Section 4 -/

/-- Distortion-conjugate dual variable using the printed sign `- e_{sjr} \partial_r B_{is}` from
Section 4 (lines 246 and 252) in place of `+ e_{sjr} \partial_r B_{is}`. -/
def linDualDistortionVarPrinted (C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (lam : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (A B : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ)
    (p : EuclideanSpace ℝ (Fin 3) × ℝ) (i j : Fin 3) : ℝ :=
  timePartial (fun q ↦ A q i j) p -
    (∑ s : Fin 3, ∑ r : Fin 3, linLeviCivita s j r * spacePartial r (fun q ↦ B q i s) p) +
    ∑ k : Fin 3, ∑ l : Fin 3, C i j k l * spacePartial l (fun q ↦ lam q k) p

@[simp, grind =] theorem linDualDistortionVarPrinted_apply
    (C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (lam : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (A B : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ)
    (p : EuclideanSpace ℝ (Fin 3) × ℝ) (i j : Fin 3) :
    linDualDistortionVarPrinted C lam A B p i j =
      timePartial (fun q ↦ A q i j) p -
        (∑ s : Fin 3, ∑ r : Fin 3, linLeviCivita s j r * spacePartial r (fun q ↦ B q i s) p) +
        ∑ k : Fin 3, ∑ l : Fin 3, C i j k l * spacePartial l (fun q ↦ lam q k) p := by rfl

/-- Dual action $S_M^{\mathrm{printed}}[D]$ defined using the printed sign in
`linDualDistortionVarPrinted` (Section 4, lines 246, 252, and 264). -/
def printedLinearDislocDualAction (C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) (V : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (M : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ)
    (vM : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → ℝ)
    (UM αM : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (T : ℝ)
    (lam : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (A B : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∫ p in Ω ×ˢ Ioo 0 T, linLegendreTransform M vM UM αM (linDualMomentumVar ρ lam A p)
    (linDualDistortionVarPrinted C lam A B p) (linDualIncompatibilityVar V A B p)

@[simp, grind =] theorem printedLinearDislocDualAction_apply
    (C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) (V : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (M : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → ℝ)
    (vM : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → ℝ)
    (UM αM : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (T : ℝ)
    (lam : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
    (A B : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ) :
    printedLinearDislocDualAction C ρ V M vM UM αM Ω T lam A B =
      ∫ p in Ω ×ˢ Ioo 0 T, linLegendreTransform M vM UM αM (linDualMomentumVar ρ lam A p)
        (linDualDistortionVarPrinted C lam A B p) (linDualIncompatibilityVar V A B p) := by rfl

private def ceStiffness : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ := fun i j k l ↦
  (if i = k ∧ j = l then 1 else 0) + (if i = l ∧ j = k then 1 else 0)

private def ceBField (q : EuclideanSpace ℝ (Fin 3) × ℝ) (i s : Fin 3) : ℝ :=
  if i = 0 ∧ s = 0 then Real.exp (q.1 1) else 0

private lemma spacePartial_exp1 (r : Fin 3) (q : EuclideanSpace ℝ (Fin 3) × ℝ) :
    spacePartial r (fun w ↦ Real.exp (w.1 1)) q = if r = 1 then Real.exp (q.1 1) else 0 := by
  have hfd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (x 1))
      (Real.exp (q.1 1) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))) q.1 :=
    ((Real.hasDerivAt_exp (q.1 1)).comp_hasFDerivAt q.1
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [spacePartial_apply, hfd.fderiv]
  by_cases hr : r = 1
  · subst hr; simp
  · simp [hr]

private lemma timePartial_exp1 (q : EuclideanSpace ℝ (Fin 3) × ℝ) :
    timePartial (fun w ↦ Real.exp (w.1 1)) q = 0 := by
  rw [timePartial_apply]
  exact deriv_const q.2 (Real.exp (q.1 1))

private lemma contDiff_ceBField (i s : Fin 3) : ContDiff ℝ 1 (fun q ↦ ceBField q i s) := by
  by_cases h : i = 0 ∧ s = 0
  · simp only [ceBField, h, and_self, ↓reduceIte]
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp contDiff_fst).exp).of_le
      (by simp : (1 : WithTop ℕ∞) ≤ ∞)
  · simp only [ceBField, h, ↓reduceIte]; exact contDiff_const

private lemma ce_hp_U0 (q : EuclideanSpace ℝ (Fin 3) × ℝ) (i j : Fin 3) :
    linDualDistortionVarPrinted ceStiffness 0 0 ceBField q i j =
      if i = 0 ∧ j = 2 then Real.exp (q.1 1) else 0 := by
  simp only [linDualDistortionVarPrinted_apply, Pi.zero_apply]
  have hspB : ∀ s r, spacePartial r (fun w ↦ ceBField w i s) q =
      if i = 0 ∧ s = 0 then (if r = 1 then Real.exp (q.1 1) else 0) else 0 := fun s r ↦ by
    by_cases h : i = 0 ∧ s = 0
    · simp only [ceBField, h, and_self, ↓reduceIte, spacePartial_exp1]
    · simp [ceBField, h]
  simp_rw [hspB]
  fin_cases i <;> fin_cases j <;> simp [linLeviCivita_apply]

private lemma linQuadraticPotential_expand
    (a b : (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)) (ε : ℝ) :
    linQuadraticPotential (fun i ↦ a.1 i + ε * b.1 i) (fun i j ↦ a.2.1 i j + ε * b.2.1 i j)
      (fun i r ↦ a.2.2 i r + ε * b.2.2 i r) =
      linQuadraticPotential a.1 a.2.1 a.2.2 +
        ε * linDualDot b.1 b.2.1 b.2.2 a.1 a.2.1 a.2.2 +
        ε ^ 2 * linQuadraticPotential b.1 b.2.1 b.2.2 := by
  simp only [linQuadraticPotential_apply, linDualDot_apply]
  have h1 : ∀ x : Fin 3, (a.1 x + ε * b.1 x) ^ 2 =
      a.1 x ^ 2 + (2 : ℝ) * (ε * (a.1 x * b.1 x)) + ε ^ 2 * b.1 x ^ 2 := fun x ↦ by ring
  have h2 : ∀ x y : Fin 3, (a.2.1 x y + ε * b.2.1 x y) ^ 2 =
      a.2.1 x y ^ 2 + (2 : ℝ) * (ε * (a.2.1 x y * b.2.1 x y)) + ε ^ 2 * b.2.1 x y ^ 2 :=
    fun x y ↦ by ring
  have h3 : ∀ x y : Fin 3, (a.2.2 x y + ε * b.2.2 x y) ^ 2 =
      a.2.2 x y ^ 2 + (2 : ℝ) * (ε * (a.2.2 x y * b.2.2 x y)) + ε ^ 2 * b.2.2 x y ^ 2 :=
    fun x y ↦ by ring
  simp_rw [h1, h2, h3, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

private lemma hasDerivAt_quadratic_poly (c₀ c₁ c₂ : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ c₀ + ε * c₁ + ε ^ 2 * c₂) c₁ 0 := by
  have hsq : HasDerivAt (fun ε : ℝ ↦ ε ^ 2) 0 0 := by
    simpa [sq] using (hasDerivAt_id (0 : ℝ)).fun_mul (hasDerivAt_id (0 : ℝ))
  have hd := (((hasDerivAt_const (0 : ℝ) c₀).fun_add
    ((hasDerivAt_id (0 : ℝ)).mul_const c₁)).fun_add (hsq.mul_const c₂))
  refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦ by simp [mul_comm])
    |>.congr_deriv (by ring)

/-- **Section 4 printed-sign counterexample** (`Dislocations_dual.tex`, lines 246 & 252):
with the printed sign `- e_{sjr} \partial_r B_{is}` in $p_U$, on `Ω = Metric.ball 0 1`, $T = 1$,
$\rho \equiv 1$, $V \equiv 0$, $C_{ijkl} = \delta_{ik}\delta_{jl} + \delta_{il}\delta_{jk}$,
and the quadratic potential `linQuadraticPotential`, the smooth dual configuration
$(\lambda, A, B)$ with $\lambda = 0$, $A = 0$, and $B_{is}(x,t) = \delta_{i0}\delta_{s0} e^{x_1}$
is an exact stationary point of `printedLinearDislocDualAction` for all smooth compactly supported
variations, yet the reconstructed fields fail `\label{eq:lin_FDM}` at $(0, 1/2)$ with residual
`linIncompatibilityResidual ... (0, 1/2) 0 0 = 2 ≠ 0`. -/
theorem counterexample_linDualDistortionVar_printed_sign :
    let C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ := fun i j k l ↦
      (if i = k ∧ j = l then 1 else 0) + (if i = l ∧ j = k then 1 else 0)
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
    let ρ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ := fun _ ↦ 1
    let V : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ := fun _ _ ↦ 0
    let vM : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → ℝ :=
      fun pv _ _ ↦ pv
    let UM : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ :=
      fun _ pU _ ↦ pU
    let αM : (Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ :=
      fun _ _ pα ↦ pα
    let lam : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ := 0
    let A : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ := 0
    let B : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ :=
      fun q i s ↦ if i = 0 ∧ s = 0 then Real.exp (q.1 1) else 0
    HasMinorElasticSymmetry C ∧ HasMajorElasticSymmetry C ∧
      IsLinearLegendreInverse linQuadraticPotential vM UM αM ∧
      (∀ (dlam : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
        (dA dB : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ),
        (∀ i, ContDiff ℝ ∞ (fun q ↦ dlam q i)) → (∀ i, HasCompactSupport (fun q ↦ dlam q i)) →
        (∀ i, tsupport (fun q ↦ dlam q i) ⊆ Ω ×ˢ Ioo 0 1) →
        (∀ i j, ContDiff ℝ ∞ (fun q ↦ dA q i j)) →
        (∀ i j, HasCompactSupport (fun q ↦ dA q i j)) →
        (∀ i j, tsupport (fun q ↦ dA q i j) ⊆ Ω ×ˢ Ioo 0 1) →
        (∀ i s, ContDiff ℝ ∞ (fun q ↦ dB q i s)) →
        (∀ i s, HasCompactSupport (fun q ↦ dB q i s)) →
        (∀ i s, tsupport (fun q ↦ dB q i s) ⊆ Ω ×ˢ Ioo 0 1) →
        deriv (fun ε : ℝ ↦ printedLinearDislocDualAction C ρ V linQuadraticPotential vM UM αM
          Ω 1 (fun q i ↦ lam q i + ε * dlam q i) (fun q i j ↦ A q i j + ε * dA q i j)
          (fun q i s ↦ B q i s + ε * dB q i s)) 0 = 0) ∧
      ¬ IsLinearDislocationSolution C ρ V Ω 1
        (fun q ↦ vM (linDualMomentumVar ρ lam A q) (linDualDistortionVarPrinted C lam A B q)
          (linDualIncompatibilityVar V A B q))
        (fun q ↦ UM (linDualMomentumVar ρ lam A q) (linDualDistortionVarPrinted C lam A B q)
          (linDualIncompatibilityVar V A B q))
        (fun q ↦ αM (linDualMomentumVar ρ lam A q) (linDualDistortionVarPrinted C lam A B q)
          (linDualIncompatibilityVar V A B q)) := by
  change HasMinorElasticSymmetry ceStiffness ∧ HasMajorElasticSymmetry ceStiffness ∧
    IsLinearLegendreInverse linQuadraticPotential
      (fun pv _ _ ↦ pv) (fun _ pU _ ↦ pU) (fun _ _ pα ↦ pα) ∧
    (∀ (dlam : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
      (dA dB : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ),
      (∀ i, ContDiff ℝ ∞ (fun q ↦ dlam q i)) → (∀ i, HasCompactSupport (fun q ↦ dlam q i)) →
      (∀ i, tsupport (fun q ↦ dlam q i) ⊆ Metric.ball 0 1 ×ˢ Ioo 0 1) →
      (∀ i j, ContDiff ℝ ∞ (fun q ↦ dA q i j)) →
      (∀ i j, HasCompactSupport (fun q ↦ dA q i j)) →
      (∀ i j, tsupport (fun q ↦ dA q i j) ⊆ Metric.ball 0 1 ×ˢ Ioo 0 1) →
      (∀ i s, ContDiff ℝ ∞ (fun q ↦ dB q i s)) →
      (∀ i s, HasCompactSupport (fun q ↦ dB q i s)) →
      (∀ i s, tsupport (fun q ↦ dB q i s) ⊆ Metric.ball 0 1 ×ˢ Ioo 0 1) →
      deriv (fun ε : ℝ ↦ printedLinearDislocDualAction ceStiffness (fun _ ↦ 1) (fun _ _ ↦ 0)
        linQuadraticPotential (fun pv _ _ ↦ pv) (fun _ pU _ ↦ pU) (fun _ _ pα ↦ pα)
        (Metric.ball 0 1) 1
        (fun q i ↦ (0 : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ) q i + ε * dlam q i)
        (fun q i j ↦ (0 : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ) q i j + ε * dA q i j)
        (fun q i s ↦ ceBField q i s + ε * dB q i s)) 0 = 0) ∧
    ¬ IsLinearDislocationSolution ceStiffness (fun _ ↦ 1) (fun _ _ ↦ 0) (Metric.ball 0 1) 1
      (fun q ↦ linDualMomentumVar (fun _ ↦ 1) 0 0 q)
      (fun q ↦ linDualDistortionVarPrinted ceStiffness 0 0 ceBField q)
      (fun q ↦ linDualIncompatibilityVar (fun _ _ ↦ 0) 0 ceBField q)
  have hminor : HasMinorElasticSymmetry ceStiffness := (hasMinorElasticSymmetry_iff _).mpr
    ⟨fun i j k l ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> norm_num [ceStiffness],
     fun i j k l ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> norm_num [ceStiffness]⟩
  have hmajor : HasMajorElasticSymmetry ceStiffness := (hasMajorElasticSymmetry_iff _).mpr
    fun i j k l ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> norm_num [ceStiffness]
  have hp_v0 : ∀ q, linDualMomentumVar (fun _ ↦ 1) 0 0 q = 0 := fun q ↦ by
    ext i; simp [linDualMomentumVar_apply]
  have hp_α0 : ∀ q i r, linDualIncompatibilityVar (fun _ _ ↦ 0) 0 ceBField q i r =
      -ceBField q i r := fun q i r ↦ by simp [linDualIncompatibilityVar_apply]
  have hle1 : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  have hstat : ∀ (dlam : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ)
      (dA dB : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ),
      (∀ i, ContDiff ℝ ∞ (fun q ↦ dlam q i)) → (∀ i, HasCompactSupport (fun q ↦ dlam q i)) →
      (∀ i, tsupport (fun q ↦ dlam q i) ⊆ Metric.ball 0 1 ×ˢ Ioo 0 1) →
      (∀ i j, ContDiff ℝ ∞ (fun q ↦ dA q i j)) → (∀ i j, HasCompactSupport (fun q ↦ dA q i j)) →
      (∀ i j, tsupport (fun q ↦ dA q i j) ⊆ Metric.ball 0 1 ×ˢ Ioo 0 1) →
      (∀ i s, ContDiff ℝ ∞ (fun q ↦ dB q i s)) → (∀ i s, HasCompactSupport (fun q ↦ dB q i s)) →
      (∀ i s, tsupport (fun q ↦ dB q i s) ⊆ Metric.ball 0 1 ×ˢ Ioo 0 1) →
      deriv (fun ε : ℝ ↦ printedLinearDislocDualAction ceStiffness (fun _ ↦ 1) (fun _ _ ↦ 0)
        linQuadraticPotential (fun pv _ _ ↦ pv) (fun _ pU _ ↦ pU) (fun _ _ pα ↦ pα)
        (Metric.ball 0 1) 1
        (fun q i ↦ (0 : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ) q i + ε * dlam q i)
        (fun q i j ↦ (0 : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ) q i j + ε * dA q i j)
        (fun q i s ↦ ceBField q i s + ε * dB q i s)) 0 = 0 := by
    intro dlam dA dB hdl_s hdl_c hdl_t hdA_s hdA_c hdA_t hdB_s hdB_c hdB_t
    let z1 : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → ℝ := 0
    let z2 : EuclideanSpace ℝ (Fin 3) × ℝ → Fin 3 → Fin 3 → ℝ := 0
    let p₀ : EuclideanSpace ℝ (Fin 3) × ℝ →
        (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) := fun q ↦
      (linDualMomentumVar (fun _ ↦ 1) 0 0 q,
        linDualDistortionVarPrinted ceStiffness 0 0 ceBField q,
        linDualIncompatibilityVar (fun _ _ ↦ 0) 0 ceBField q)
    let δp : EuclideanSpace ℝ (Fin 3) × ℝ →
        (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) := fun q ↦
      (linDualMomentumVar (fun _ ↦ 1) dlam dA q,
        linDualDistortionVarPrinted ceStiffness dlam dA dB q,
        linDualIncompatibilityVar (fun _ _ ↦ 0) dA dB q)
    have hvar_U : ∀ (q : EuclideanSpace ℝ (Fin 3) × ℝ) (ε : ℝ) (i j : Fin 3),
        linDualDistortionVarPrinted ceStiffness (fun w k ↦ z1 w k + ε * dlam w k)
          (fun w a b ↦ z2 w a b + ε * dA w a b)
          (fun w a b ↦ ceBField w a b + ε * dB w a b) q i j =
          (p₀ q).2.1 i j + ε * (δp q).2.1 i j := fun q ε i j ↦ by
      simp only [p₀, δp, z1, z2, linDualDistortionVarPrinted_apply, Pi.zero_apply]
      simp_rw [zero_add]
      have htp_z : timePartial (fun w ↦ ε * dA w i j) q =
          ε * timePartial (fun w ↦ dA w i j) q := by
        simpa [smul_eq_mul] using timePartial_const_smul ε (fun w ↦ dA w i j) q
      have hsp_B : ∀ s r, spacePartial r (fun w ↦ ceBField w i s + ε * dB w i s) q =
          spacePartial r (fun w ↦ ceBField w i s) q + ε * spacePartial r (fun w ↦ dB w i s) q :=
        fun s r ↦ by
          simpa [smul_eq_mul] using spacePartial_variation (f := fun w ↦ ceBField w i s)
            (δf := fun w ↦ dB w i s) r ε
            (differentiableAt_spaceSlice ((contDiff_ceBField i s).differentiable one_ne_zero q))
            (differentiableAt_spaceSlice ((hdB_s i s).differentiable (by simp) q))
      have hsp_l : ∀ k l, spacePartial l (fun w ↦ ε * dlam w k) q =
          ε * spacePartial l (fun w ↦ dlam w k) q := fun k l ↦ by
        simpa [smul_eq_mul] using spacePartial_const_smul l ε (fun w ↦ dlam w k) q
      simp_rw [htp_z, hsp_B, hsp_l, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      have hz0 : (fun _ : EuclideanSpace ℝ (Fin 3) × ℝ ↦ (0 : ℝ)) = 0 := rfl
      simp only [hz0, timePartial_zero, spacePartial_zero, mul_zero, Finset.sum_const_zero]
      have hsub_sum : ε * (∑ s : Fin 3, ∑ r : Fin 3,
          linLeviCivita s j r * spacePartial r (fun w ↦ dB w i s) q) =
          ∑ s : Fin 3, ∑ r : Fin 3,
            ε * linLeviCivita s j r * spacePartial r (fun w ↦ dB w i s) q := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      rw [mul_sub, hsub_sum]
      ring
    have hvar_v : ∀ (q : EuclideanSpace ℝ (Fin 3) × ℝ) (ε : ℝ) (i : Fin 3),
        linDualMomentumVar (fun _ ↦ 1) (fun w k ↦ z1 w k + ε * dlam w k)
          (fun w a b ↦ z2 w a b + ε * dA w a b) q i =
          (p₀ q).1 i + ε * (δp q).1 i := fun q ε i ↦ by
      have h := linDualMomentumVar_variation (ρ := fun _ ↦ 1) (lam := z1) (dlam := dlam)
        (A := z2) (dA := dA) (p := q) ε (fun _ ↦ differentiableAt_const _)
        (fun k ↦ differentiableAt_timeSlice ((hdl_s k).differentiable (by simp) q))
        (fun _ _ ↦ differentiableAt_const _)
        (fun a b ↦ differentiableAt_spaceSlice ((hdA_s a b).differentiable (by simp) q)) i
      simpa [p₀, δp, z1, z2] using h
    have hvar_α : ∀ (q : EuclideanSpace ℝ (Fin 3) × ℝ) (ε : ℝ) (i r : Fin 3),
        linDualIncompatibilityVar (fun _ _ ↦ 0)
          (fun w a b ↦ z2 w a b + ε * dA w a b)
          (fun w a b ↦ ceBField w a b + ε * dB w a b) q i r =
          (p₀ q).2.2 i r + ε * (δp q).2.2 i r := fun q ε i r ↦
      linDualIncompatibilityVar_variation (fun _ _ ↦ 0) z2 dA ceBField dB q ε i r
    have hcont_exp : Continuous (fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦ Real.exp (q.1 1)) :=
      Real.continuous_exp.comp ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp
        continuous_fst)
    have hp₀_c : Continuous p₀ := by
      refine (continuous_pi fun i ↦ ?_).prodMk
        ((continuous_pi fun i ↦ continuous_pi fun j ↦ ?_).prodMk
          (continuous_pi fun i ↦ continuous_pi fun r ↦ ?_))
      · simp only [hp_v0]; exact continuous_const
      · simp_rw [ce_hp_U0]; by_cases h : i = 0 ∧ j = 2
        · simp [h, hcont_exp]
        · simp [h, continuous_const]
      · simp only [hp_α0, ceBField]; by_cases h : i = 0 ∧ r = 0
        · simp [h, hcont_exp]
        · simp [h, continuous_const]
    have hδp_c : Continuous δp := by
      have hcs3 : ∀ {g : Fin 3 → EuclideanSpace ℝ (Fin 3) × ℝ → ℝ},
          (∀ i, Continuous (g i)) → Continuous (fun q ↦ ∑ i : Fin 3, g i q) := fun hg ↦ by
        simp_rw [Fin.sum_univ_three]; exact ((hg 0).add (hg 1)).add (hg 2)
      refine (continuous_pi fun i ↦ ?_).prodMk
        ((continuous_pi fun i ↦ continuous_pi fun j ↦ ?_).prodMk
          (continuous_pi fun i ↦ continuous_pi fun r ↦ ?_))
      · simp only [linDualMomentumVar_apply]
        exact (hcs3 fun j ↦ (contDiff_spacePartial ((hdA_s i j).of_le hle1) (m := 0)
          (by norm_num) j).continuous).neg.sub
          (continuous_const.mul (contDiff_timePartial ((hdl_s i).of_le hle1) (m := 0)
            (by norm_num)).continuous)
      · simp only [linDualDistortionVarPrinted_apply]
        exact ((contDiff_timePartial ((hdA_s i j).of_le hle1) (m := 0)
            (by norm_num)).continuous.sub
          (hcs3 fun s ↦ hcs3 fun r ↦ continuous_const.mul
            (contDiff_spacePartial ((hdB_s i s).of_le hle1) (m := 0)
              (by norm_num) r).continuous)).add
          (hcs3 fun k ↦ hcs3 fun l ↦ continuous_const.mul
            (contDiff_spacePartial ((hdl_s k).of_le hle1) (m := 0)
              (by norm_num) l).continuous)
      · simp only [linDualIncompatibilityVar_apply]
        exact (hcs3 fun j ↦ hcs3 fun s ↦
          (((hdA_s i j).continuous.mul continuous_const).mul continuous_const)).neg.sub
          (hdB_s i r).continuous
    have hcont_quad : ∀ g : EuclideanSpace ℝ (Fin 3) × ℝ →
        (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ),
        Continuous g →
        IntegrableOn (fun q ↦ linQuadraticPotential (g q).1 (g q).2.1 (g q).2.2)
          (Metric.ball 0 1 ×ˢ Ioo 0 1) volume := fun g hg ↦ by
      have hc : Continuous (fun q ↦ linQuadraticPotential (g q).1 (g q).2.1 (g q).2.2) := by
        simp only [linQuadraticPotential_apply]
        have hv : ∀ i, Continuous (fun q ↦ (g q).1 i) :=
          fun i ↦ (continuous_apply i).comp (continuous_fst.comp hg)
        have hU : ∀ i j, Continuous (fun q ↦ (g q).2.1 i j) :=
          fun i j ↦ (continuous_apply j).comp ((continuous_apply i).comp
            (continuous_fst.comp (continuous_snd.comp hg)))
        have hα : ∀ i r, Continuous (fun q ↦ (g q).2.2 i r) :=
          fun i r ↦ (continuous_apply r).comp ((continuous_apply i).comp
            (continuous_snd.comp (continuous_snd.comp hg)))
        fun_prop
      exact integrableOn_prod_of_continuousOn isBounded_ball hc.continuousOn
    have hint0 := hcont_quad p₀ hp₀_c
    have hint2 := hcont_quad δp hδp_c
    have hint1 : IntegrableOn (fun q ↦ linDualDot (δp q).1 (δp q).2.1 (δp q).2.2
        (p₀ q).1 (p₀ q).2.1 (p₀ q).2.2) (Metric.ball 0 1 ×ˢ Ioo 0 1) volume := by
      have hc : Continuous (fun q ↦ linDualDot (δp q).1 (δp q).2.1 (δp q).2.2
          (p₀ q).1 (p₀ q).2.1 (p₀ q).2.2) := by
        simp only [linDualDot_apply]
        have h1 : ∀ i, Continuous (fun q ↦ (p₀ q).1 i) :=
          fun i ↦ (continuous_apply i).comp (continuous_fst.comp hp₀_c)
        have h2 : ∀ i j, Continuous (fun q ↦ (p₀ q).2.1 i j) :=
          fun i j ↦ (continuous_apply j).comp ((continuous_apply i).comp
            (continuous_fst.comp (continuous_snd.comp hp₀_c)))
        have h3 : ∀ i r, Continuous (fun q ↦ (p₀ q).2.2 i r) :=
          fun i r ↦ (continuous_apply r).comp ((continuous_apply i).comp
            (continuous_snd.comp (continuous_snd.comp hp₀_c)))
        have h4 : ∀ i, Continuous (fun q ↦ (δp q).1 i) :=
          fun i ↦ (continuous_apply i).comp (continuous_fst.comp hδp_c)
        have h5 : ∀ i j, Continuous (fun q ↦ (δp q).2.1 i j) :=
          fun i j ↦ (continuous_apply j).comp ((continuous_apply i).comp
            (continuous_fst.comp (continuous_snd.comp hδp_c)))
        have h6 : ∀ i r, Continuous (fun q ↦ (δp q).2.2 i r) :=
          fun i r ↦ (continuous_apply r).comp ((continuous_apply i).comp
            (continuous_snd.comp (continuous_snd.comp hδp_c)))
        fun_prop
      exact integrableOn_prod_of_continuousOn isBounded_ball hc.continuousOn
    let c₀ := ∫ q in Metric.ball 0 1 ×ˢ Ioo 0 1,
      linQuadraticPotential (p₀ q).1 (p₀ q).2.1 (p₀ q).2.2
    let c₁ := ∫ q in Metric.ball 0 1 ×ˢ Ioo 0 1,
      linDualDot (δp q).1 (δp q).2.1 (δp q).2.2 (p₀ q).1 (p₀ q).2.1 (p₀ q).2.2
    let c₂ := ∫ q in Metric.ball 0 1 ×ˢ Ioo 0 1,
      linQuadraticPotential (δp q).1 (δp q).2.1 (δp q).2.2
    have hpoly :
        (fun ε : ℝ ↦ printedLinearDislocDualAction ceStiffness (fun _ ↦ 1) (fun _ _ ↦ 0)
          linQuadraticPotential (fun pv _ _ ↦ pv) (fun _ pU _ ↦ pU) (fun _ _ pα ↦ pα)
          (Metric.ball 0 1) 1 (fun q i ↦ z1 q i + ε * dlam q i)
          (fun q i j ↦ z2 q i j + ε * dA q i j)
          (fun q i s ↦ ceBField q i s + ε * dB q i s)) = fun ε ↦ c₀ + ε * c₁ + ε ^ 2 * c₂ := by
      ext ε
      rw [printedLinearDislocDualAction_apply]
      have hpt : ∀ q, linLegendreTransform linQuadraticPotential
          (fun pv _ _ ↦ pv) (fun _ pU _ ↦ pU) (fun _ _ pα ↦ pα)
          (linDualMomentumVar (fun _ ↦ 1) (fun w i ↦ z1 w i + ε * dlam w i)
            (fun w i j ↦ z2 w i j + ε * dA w i j) q)
          (linDualDistortionVarPrinted ceStiffness (fun w i ↦ z1 w i + ε * dlam w i)
            (fun w i j ↦ z2 w i j + ε * dA w i j)
            (fun w i s ↦ ceBField w i s + ε * dB w i s) q)
          (linDualIncompatibilityVar (fun _ _ ↦ 0)
            (fun w i j ↦ z2 w i j + ε * dA w i j)
            (fun w i s ↦ ceBField w i s + ε * dB w i s) q) =
          linQuadraticPotential (p₀ q).1 (p₀ q).2.1 (p₀ q).2.2 +
            ε * linDualDot (δp q).1 (δp q).2.1 (δp q).2.2 (p₀ q).1 (p₀ q).2.1 (p₀ q).2.2 +
            ε ^ 2 * linQuadraticPotential (δp q).1 (δp q).2.1 (δp q).2.2 := fun q ↦ by
        rw [linLegendreTransform_linQuadraticPotential,
          show linDualMomentumVar (fun _ ↦ 1) (fun w i ↦ z1 w i + ε * dlam w i)
            (fun w i j ↦ z2 w i j + ε * dA w i j) q =
            fun i ↦ (p₀ q).1 i + ε * (δp q).1 i from funext (hvar_v q ε),
          show linDualDistortionVarPrinted ceStiffness (fun w i ↦ z1 w i + ε * dlam w i)
            (fun w i j ↦ z2 w i j + ε * dA w i j)
            (fun w i s ↦ ceBField w i s + ε * dB w i s) q =
            fun i j ↦ (p₀ q).2.1 i j + ε * (δp q).2.1 i j from
              funext fun i ↦ funext (hvar_U q ε i),
          show linDualIncompatibilityVar (fun _ _ ↦ 0)
            (fun w i j ↦ z2 w i j + ε * dA w i j)
            (fun w i s ↦ ceBField w i s + ε * dB w i s) q =
            fun i r ↦ (p₀ q).2.2 i r + ε * (δp q).2.2 i r from
              funext fun i ↦ funext (hvar_α q ε i),
          linQuadraticPotential_expand (p₀ q) (δp q) ε]
      simp only [hpt]
      have hadd1 := integral_add (hint0.add (hint1.const_mul ε)) (hint2.const_mul (ε ^ 2))
      have hadd2 := integral_add hint0 (hint1.const_mul ε)
      simp only [Pi.add_apply] at hadd1 hadd2
      rw [hadd1, hadd2, integral_const_mul, integral_const_mul]
    rw [hpoly, (hasDerivAt_quadratic_poly c₀ c₁ c₂).deriv]
    have hE_cd : ContDiffOn ℝ 1 (fun w : EuclideanSpace ℝ (Fin 3) × ℝ ↦ Real.exp (w.1 1))
        (Metric.ball 0 1 ×ˢ Ioo 0 1) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp contDiff_fst).exp).contDiffOn
    have hit : ∀ {f : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ},
        ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Metric.ball 0 1 ×ˢ Ioo 0 1 →
        (∫ q : EuclideanSpace ℝ (Fin 3) × ℝ in Metric.ball 0 1 ×ˢ Ioo 0 1,
          Real.exp (q.1 1) * timePartial f q) = 0 :=
      fun hf hfc hft ↦ by
        rw [integral_prod_mul_timePartial_of_tsupport_subset isOpen_ball zero_lt_one hE_cd
          (hf.of_le hle1) hfc hft]
        simp [timePartial_exp1]
    have his0 : ∀ {f : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ},
        ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Metric.ball 0 1 ×ˢ Ioo 0 1 →
        (∫ q : EuclideanSpace ℝ (Fin 3) × ℝ in Metric.ball 0 1 ×ˢ Ioo 0 1,
          Real.exp (q.1 1) * spacePartial 0 f q) = 0 :=
      fun hf hfc hft ↦ by
        rw [integral_prod_mul_spacePartial_of_tsupport_subset isOpen_ball 0 hE_cd
          (hf.of_le hle1) hfc hft]
        simp [spacePartial_exp1]
    have his2 : ∀ {f : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ},
        ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Metric.ball 0 1 ×ˢ Ioo 0 1 →
        (∫ q : EuclideanSpace ℝ (Fin 3) × ℝ in Metric.ball 0 1 ×ˢ Ioo 0 1,
          Real.exp (q.1 1) * spacePartial 2 f q) = 0 :=
      fun hf hfc hft ↦ by
        rw [integral_prod_mul_spacePartial_of_tsupport_subset isOpen_ball 2 hE_cd
          (hf.of_le hle1) hfc hft]
        simp [spacePartial_exp1]
    have his1 : ∀ {f : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ},
        ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Metric.ball 0 1 ×ˢ Ioo 0 1 →
        (∫ q : EuclideanSpace ℝ (Fin 3) × ℝ in Metric.ball 0 1 ×ˢ Ioo 0 1,
          Real.exp (q.1 1) * spacePartial 1 f q) =
          -(∫ q : EuclideanSpace ℝ (Fin 3) × ℝ in Metric.ball 0 1 ×ˢ Ioo 0 1,
            Real.exp (q.1 1) * f q) :=
      fun hf hfc hft ↦ by
        rw [integral_prod_mul_spacePartial_of_tsupport_subset isOpen_ball 1 hE_cd
          (hf.of_le hle1) hfc hft]
        simp [spacePartial_exp1]
    have hc1_pt : ∀ q : EuclideanSpace ℝ (Fin 3) × ℝ,
        linDualDot (δp q).1 (δp q).2.1 (δp q).2.2 (p₀ q).1 (p₀ q).2.1 (p₀ q).2.2 =
        Real.exp (q.1 1) * timePartial (fun q ↦ dA q 0 2) q +
        Real.exp (q.1 1) * spacePartial 1 (fun q ↦ dB q 0 0) q -
        Real.exp (q.1 1) * spacePartial 0 (fun q ↦ dB q 0 1) q +
        Real.exp (q.1 1) * spacePartial 2 (fun q ↦ dlam q 0) q +
        Real.exp (q.1 1) * spacePartial 0 (fun q ↦ dlam q 2) q +
        Real.exp (q.1 1) * dB q 0 0 := fun q ↦ by
      simp only [p₀, δp, linDualDot_apply, hp_v0, hp_α0]
      simp_rw [ce_hp_U0]
      simp only [linDualDistortionVarPrinted_apply, linDualIncompatibilityVar_apply, ceBField,
        Fin.sum_univ_three, Fin.isValue, linLeviCivita_apply, ceStiffness]
      norm_num [ite_true]; ring
    have hint_f : ∀ {f : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ},
        Continuous f →
        IntegrableOn (fun q ↦ Real.exp (q.1 1) * f q) (Metric.ball 0 1 ×ˢ Ioo 0 1) volume :=
      fun hf ↦ integrableOn_prod_of_continuousOn isBounded_ball (hcont_exp.mul hf).continuousOn
    have hI_t := hint_f (contDiff_timePartial ((hdA_s 0 2).of_le hle1) (m := 0)
      (by norm_num)).continuous
    have hI_b1 := hint_f (contDiff_spacePartial ((hdB_s 0 0).of_le hle1) (m := 0)
      (by norm_num) 1).continuous
    have hI_b0 := hint_f (contDiff_spacePartial ((hdB_s 0 1).of_le hle1) (m := 0)
      (by norm_num) 0).continuous
    have hI_l2 := hint_f (contDiff_spacePartial ((hdl_s 0).of_le hle1) (m := 0)
      (by norm_num) 2).continuous
    have hI_l0 := hint_f (contDiff_spacePartial ((hdl_s 2).of_le hle1) (m := 0)
      (by norm_num) 0).continuous
    have hI_b00 := hint_f (hdB_s 0 0).continuous
    dsimp only [c₁]
    rw [setIntegral_congr_fun (isOpen_ball.measurableSet.prod measurableSet_Ioo)
      fun q _ ↦ hc1_pt q]
    have ha1 := integral_add ((((hI_t.add hI_b1).sub hI_b0).add hI_l2).add hI_l0) hI_b00
    have ha2 := integral_add (((hI_t.add hI_b1).sub hI_b0).add hI_l2) hI_l0
    have ha3 := integral_add ((hI_t.add hI_b1).sub hI_b0) hI_l2
    have ha4 := integral_sub (hI_t.add hI_b1) hI_b0
    have ha5 := integral_add hI_t hI_b1
    simp only [Pi.add_apply, Pi.sub_apply] at ha1 ha2 ha3 ha4 ha5
    rw [ha1, ha2, ha3, ha4, ha5,
      hit (hdA_s 0 2) (hdA_c 0 2) (hdA_t 0 2),
      his1 (hdB_s 0 0) (hdB_c 0 0) (hdB_t 0 0),
      his0 (hdB_s 0 1) (hdB_c 0 1) (hdB_t 0 1),
      his2 (hdl_s 0) (hdl_c 0) (hdl_t 0),
      his0 (hdl_s 2) (hdl_c 2) (hdl_t 2)]
    ring
  refine ⟨hminor, hmajor, isLinearLegendreInverse_linQuadraticPotential, hstat, fun hsol ↦ ?_⟩
  have hres := ((isLinearDislocationSolution_iff _ _ _ _ _ _ _ _).mp hsol).2.2
    0 (mem_ball_self zero_lt_one) (1 / 2) ⟨by norm_num, by norm_num⟩ 0 0
  have hU_eq : (fun q ↦ linDualDistortionVarPrinted ceStiffness 0 0 ceBField q) =
      fun q i j ↦ if i = 0 ∧ j = 2 then Real.exp (q.1 1) else 0 :=
    funext fun q ↦ funext fun i ↦ funext fun j ↦ ce_hp_U0 q i j
  have hα_eq : (fun q ↦ linDualIncompatibilityVar (fun _ _ ↦ 0) 0 ceBField q) =
      fun q i r ↦ -ceBField q i r :=
    funext fun q ↦ funext fun i ↦ funext fun r ↦ hp_α0 q i r
  rw [hU_eq, hα_eq] at hres
  simp only [linIncompatibilityResidual_apply, Fin.sum_univ_three, Fin.isValue,
    linLeviCivita_apply, PiLp.zero_apply, ceBField] at hres
  have h01 : spacePartial (1 : Fin 3) (fun q ↦ if True ∧ True then
      Real.exp (q.1 1) else 0) (0, (1 / 2 : ℝ)) = 1 := by
    simpa [ite_true, Real.exp_zero] using spacePartial_exp1 1 (0, (1 / 2 : ℝ))
  rw [h01, Real.exp_zero] at hres
  norm_num at hres

end NonInvariantQuadraticWitness

end Papers.arxiv_2211_00079

end
