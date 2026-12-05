module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordi Gaset, Manuel Lainz, Arnau Mas,
   Xavier Rivas, "The Herglotz variational principle for dissipative field theories",
   arXiv:2211.17058, https://arxiv.org/abs/2211.17058, DOI:
   https://doi.org/10.1142/S2972458924500060. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_17058.MechanicsFirstVariation
public import Papers.arxiv_2211_17058.MechanicsImplicit

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Non-Holonomic (Chetaev) Herglotz Variational Principle in Mechanics

Formalization of Section 2.3 (`\label{dfn:noholonomicmech}`,
`main.tex:475-497`) of *The Herglotz variational principle for dissipative field theories*
(`arXiv:2211.17058`) on smooth boundaryless configuration manifolds `Q`, proved under standard
Lean axioms:

1. **Vertical endomorphism and Chetaev constraint (`main.tex:478-485`)**: chart-local contraction
   `verticalEndomorphism_chetaev_formula` verifying
   `dϕ_L(ℐ(δq, δz, δq̇, δż)) = δz - (∂L / ∂q̇)(δq)`.
2. **Chetaev-admissible extended variations (`main.tex:488-497`)**: explicit construction
   `exists_chetaev_extension` of a smooth Chetaev-admissible extended variation `(C, Z)` from any
   fixed-endpoint variation `C` via `Z(s, t) := ζ(t) + s (∂L / ∂q̇)(t)(δc(t))`.
3. **Theorem 2.5 (`\label{thm:herglotz-mec-nonhol}`, `main.tex:488-497`)**: equivalence
   `isHerglotzSolution_iff_isNonholonomicHerglotzMech`, constrained-path version
   `herglotz_principle_nonholonomic`, and canonical-flow form `herglotz_principle_nonholonomic_ode`,
   together with a non-constant damped circle witness `exists_addCircle_nonholonomic_witness`.
4. **Compiled-source erratum counterexample (`main.tex:478-480`)**:
   `extendedActionFunctional_deriv_eq_zero_of_chetaev` and `unrepaired_nonholonomic_action_collapse`
   showing that varying the endpoint increment `ζ(1) - ζ(0)` (`extendedActionFunctional`) instead
   of `lagrangianIntegralAction` (`∫₀¹ L dt`) makes every curve trivially stationary because
   fixed endpoints (`δc(1) = 0`) and Chetaev admissibility (`δz(1) = (∂L / ∂q̇)(1)(δc(1))`) force
   `δz(1) = 0`.

## Main declarations

* `Papers.arxiv_2211_17058.verticalEndomorphism_chetaev_formula`,
  `Papers.arxiv_2211_17058.exists_chetaev_extension`,
  `Papers.arxiv_2211_17058.isHerglotzSolution_iff_isNonholonomicHerglotzMech`,
  `Papers.arxiv_2211_17058.herglotz_principle_nonholonomic`,
  `Papers.arxiv_2211_17058.herglotz_principle_nonholonomic_ode`,
  `Papers.arxiv_2211_17058.exists_addCircle_nonholonomic_witness`,
  `Papers.arxiv_2211_17058.extendedActionFunctional_deriv_eq_zero_of_chetaev`,
  `Papers.arxiv_2211_17058.unrepaired_nonholonomic_action_collapse`.

## Source correspondence

* Section 2.3 (`\label{dfn:noholonomicmech}`,
  `main.tex:475-497`).

## Formalization Notes

* Section 2.3 (`\label{dfn:noholonomicmech}`, `main.tex:478-480`): the display writes
  `T_{\widetilde{c}} \mathcal{A}(\delta c) = 0` under `dϕ_L(ℐ(δc̃)) = 0`. If `\mathcal{A}` is
  interpreted as the endpoint increment `ζ(1) - ζ(0)` (`extendedActionFunctional`), then `δc(1) = 0`
  and Chetaev admissibility `δz(1) = (∂L / ∂q̇)(1)(δc(1)) = 0` force `δz(1) - δz(0) = 0` for
  every curve (`extendedActionFunctional_deriv_eq_zero_of_chetaev`,
  `unrepaired_nonholonomic_action_collapse`). Varying the Lagrangian integral
  `lagrangianIntegralAction` (`∫₀¹ L(c, ċ, ζ) dt`) yields Theorem 2.5.
-/

public section

namespace Papers.arxiv_2211_17058

open Bundle ContinuousLinearMap Filter Function intervalIntegral MeasureTheory Metric Set Topology
open scoped ContDiff Manifold Topology

/-! ### 1. Vertical Endomorphism Formula and Chetaev Variations (`main.tex:478-485`) -/

section NonholonomicMechanics

variable {EQ HQ Q : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
  [TopologicalSpace HQ] (IQ : ModelWithCorners ℝ EQ HQ)
  [TopologicalSpace Q] [ChartedSpace HQ Q] [IsManifold IQ ∞ Q]

variable [IQ.Boundaryless]

/-- **Vertical endomorphism contraction formula (`main.tex:484`)**: in the preferred chart at
`q₀ : Q`, the differential of the local constraint `ϕ_L(q, z, q̇, ż) = ż - L(q, q̇, z)` applied
to `ℐ(δq, δz, δv, δzdot) = ((0, 0), (δq, δz))` equals `δz - (∂L / ∂q̇)(δq)`. -/
theorem verticalEndomorphism_chetaev_formula {L : TangentBundle IQ Q × ℝ → ℝ}
    (hL : ContMDiff (IQ.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L) (q₀ : Q)
    {q : EQ} (hq : q ∈ (extChartAt IQ q₀).target) (v : EQ) (z zdot : ℝ)
    (δq δv : EQ) (δz δzdot : ℝ) :
    fderiv ℝ (fun p : (EQ × ℝ) × (EQ × ℝ) ↦ p.2.2 - chartL IQ L q₀ p.1.1 p.2.1 p.1.2)
      ((q, z), (v, zdot)) (verticalEndomorphism ((δq, δz), (δv, δzdot))) =
      δz - partialV IQ L q₀ q v z δq := by
  let F : (EQ × EQ) × ℝ → ℝ := fun u ↦ chartL IQ L q₀ u.1.1 u.1.2 u.2
  have hF_cd : ContDiffAt ℝ ∞ F ((q, v), z) := (contDiffOn_chartL IQ hL q₀).contDiffAt
    ((((isOpen_extChartAt_target q₀).prod isOpen_univ).prod isOpen_univ).mem_nhds
      ⟨⟨hq, mem_univ v⟩, mem_univ z⟩)
  have hF_diff : DifferentiableAt ℝ F ((q, v), z) := hF_cd.differentiableAt (by simp)
  let pQ : (EQ × ℝ) × (EQ × ℝ) →L[ℝ] EQ :=
    (ContinuousLinearMap.fst ℝ EQ ℝ).comp (ContinuousLinearMap.fst ℝ (EQ × ℝ) (EQ × ℝ))
  let pZ : (EQ × ℝ) × (EQ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ EQ ℝ).comp (ContinuousLinearMap.fst ℝ (EQ × ℝ) (EQ × ℝ))
  let pV : (EQ × ℝ) × (EQ × ℝ) →L[ℝ] EQ :=
    (ContinuousLinearMap.fst ℝ EQ ℝ).comp (ContinuousLinearMap.snd ℝ (EQ × ℝ) (EQ × ℝ))
  let pZdot : (EQ × ℝ) × (EQ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ EQ ℝ).comp (ContinuousLinearMap.snd ℝ (EQ × ℝ) (EQ × ℝ))
  let A : (EQ × ℝ) × (EQ × ℝ) →L[ℝ] (EQ × EQ) × ℝ := (pQ.prod pV).prod pZ
  have hphi_eq : (fun p : (EQ × ℝ) × (EQ × ℝ) ↦ p.2.2 - chartL IQ L q₀ p.1.1 p.2.1 p.1.2) =
      ⇑pZdot - F ∘ A := by ext p; rfl
  have hfd_phi : HasFDerivAt
      (fun p : (EQ × ℝ) × (EQ × ℝ) ↦ p.2.2 - chartL IQ L q₀ p.1.1 p.2.1 p.1.2)
      (pZdot - (fderiv ℝ F ((q, v), z)).comp A) ((q, z), (v, zdot)) := by
    rw [hphi_eq]
    exact pZdot.hasFDerivAt.sub (hF_diff.hasFDerivAt.comp ((q, z), (v, zdot)) A.hasFDerivAt)
  let inrV : EQ →L[ℝ] (EQ × EQ) × ℝ :=
    (ContinuousLinearMap.inl ℝ (EQ × EQ) ℝ).comp (ContinuousLinearMap.inr ℝ EQ EQ)
  have hV : HasFDerivAt (F ∘ fun v' : EQ ↦ ((q, v'), z))
      ((fderiv ℝ F ((q, v), z)).comp inrV) v :=
    hF_diff.hasFDerivAt.comp v ((((hasFDerivAt_const q v).prodMk (hasFDerivAt_id v)).prodMk
      (hasFDerivAt_const z v)).congr_fderiv (by ext x <;> simp [inrV]))
  have hpV : partialV IQ L q₀ q v z = (fderiv ℝ F ((q, v), z)).comp inrV := by
    rw [partialV_apply]; exact hV.fderiv
  have hA_val : A (verticalEndomorphism ((δq, δz), (δv, δzdot))) = inrV δq := by
    ext <;> simp [A, pQ, pV, pZ, inrV]
  rw [hfd_phi.fderiv, sub_apply,
    show (fderiv ℝ F ((q, v), z) ∘SL A) (verticalEndomorphism ((δq, δz), (δv, δzdot))) =
        partialV IQ L q₀ q v z δq by
      rw [ContinuousLinearMap.comp_apply, hA_val, hpV]; rfl]
  simp [pZdot]

section BoundarylessNonholonomic

/-- **Construction of Chetaev-admissible extended variations**: any smooth fixed-endpoint
variation `C` of `c` lifts via `Z(s, t) := ζ(t) + s (∂L / ∂q̇)(t)(δc(t))` to a smooth extended
variation `(C, Z)` satisfying `chetaevAdmissible IQ L c ζ C Z`. -/
theorem exists_chetaev_extension {L : TangentBundle IQ Q × ℝ → ℝ}
    (hL : ContMDiff (IQ.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L)
    {c : ℝ → Q} (hc : ContMDiff 𝓘(ℝ, ℝ) IQ ∞ c) {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    {C : ℝ → ℝ → Q} (hC : IsFixedEndpointVariation IQ c C) :
    ∃ Z : ℝ → ℝ → ℝ,
      IsExtendedVariation IQ c ζ C Z ∧ chetaevAdmissible IQ L c ζ C Z := by
  rcases (isFixedEndpointVariation_iff IQ c C).mp hC with ⟨hC_sm, hC0, hCs0, _⟩
  let P : ℝ → ℝ := variationMomentumPairing IQ L c ζ C
  have hP_cd : ContDiff ℝ ∞ P := contDiff_variationMomentumPairing IQ hL hc hζ hC_sm hC0
  let Z : ℝ → ℝ → ℝ := fun s t ↦ ζ t + s * P t
  refine ⟨Z, (isExtendedVariation_iff IQ c ζ C Z).mpr ⟨hC, ?_, ?_, ?_⟩, ?_⟩
  · exact (hζ.comp contDiff_snd).add (contDiff_fst.mul (hP_cd.comp contDiff_snd))
  · intro t _; simp [Z]
  · intro s
    have hP0 : P 0 = 0 := variationMomentumPairing_eq_zero_of_const IQ L c ζ C hCs0
    simp [Z, hP0]
  · rw [chetaevAdmissible_iff]; intro t _
    have hd : HasDerivAt (fun s : ℝ ↦ Z s t) (P t) 0 := by
      simpa [Z] using ((hasDerivAt_id (0 : ℝ)).mul_const (P t)).const_add (ζ t)
    rw [hd.deriv]; dsimp only [P]; rw [variationMomentumPairing_apply]

/-- **Non-holonomic Herglotz equivalence for smooth curves**: on a smooth boundaryless manifold
`Q`, a smooth curve `(c, ζ)` satisfies Herglotz's equations if and only if it satisfies the
non-holonomic (Chetaev) Herglotz variational principle `IsNonholonomicHerglotzMech IQ L c ζ`. -/
theorem isHerglotzSolution_iff_isNonholonomicHerglotzMech {L : TangentBundle IQ Q × ℝ → ℝ}
    (hL : ContMDiff (IQ.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L)
    {c : ℝ → Q} (hc : ContMDiff 𝓘(ℝ, ℝ) IQ ∞ c) {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ) :
    IsHerglotzSolution IQ L c ζ ↔ IsNonholonomicHerglotzMech IQ L c ζ := by
  constructor
  · intro hHerg
    rw [isNonholonomicHerglotzMech_iff]
    intro C Z hCZ hch
    rw [deriv_lagrangianIntegralAction_of_chetaev IQ hL hc hζ hCZ hch,
      intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_,
      intervalIntegral.integral_zero, neg_zero]
    rw [uIcc_of_le zero_le_one] at ht
    rw [chartHerglotzOp_apply, chartEulerLagrangeLHS_apply,
      (isHerglotzSolution_iff IQ L c ζ).mp hHerg t ht, sub_self, zero_apply]
  · intro hnh
    refine isHerglotzSolution_of_weighted_variation_eq_zero IQ hL hc hζ continuousOn_const
      (fun _ _ ↦ one_ne_zero) fun C hC ↦ ?_
    obtain ⟨Z, hCZ, hch⟩ := exists_chetaev_extension IQ hL hc hζ hC
    have h0 := (isNonholonomicHerglotzMech_iff IQ L c ζ).mp hnh C Z hCZ hch
    rw [deriv_lagrangianIntegralAction_of_chetaev IQ hL hc hζ hCZ hch] at h0
    have hint0 : (∫ t in (0 : ℝ)..1,
        chartHerglotzOp IQ L c ζ (c t) t
          ((trivializationAt EQ (TangentSpace IQ) (c t)
            (TotalSpace.mk' EQ (C 0 t) (variationField IQ C t))).2)) = 0 := by linarith
    simpa only [one_mul, chartHerglotzOp_apply, chartEulerLagrangeLHS_apply] using hint0

/-- **Theorem 2.5 (`\label{thm:herglotz-mec-nonhol}`, `main.tex:488-497`): Non-Holonomic
Herglotz Variational Principle in Mechanics.** A constrained trajectory
`w = (c, c_z) ∈ Ω̃_L(q₀, q₁, z₀)` (with smooth extension `ζ`) satisfies Herglotz's equations if
and only if it satisfies the non-holonomic Herglotz variational principle. -/
theorem herglotz_principle_nonholonomic {L : TangentBundle IQ Q × ℝ → ℝ}
    (hL : ContMDiff (IQ.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L)
    {q₀ q₁ : Q} {z₀ : ℝ} (w : ConstrainedHerglotzPaths IQ L q₀ q₁ z₀)
    {ζ : ℝ → ℝ} (hζ_sm : ContDiff ℝ ∞ ζ) (_hζ : ∀ t : Icc (0 : ℝ) 1, w.1.action t = ζ t) :
    IsHerglotzSolution IQ L w.1.curve.1 ζ ↔ IsNonholonomicHerglotzMech IQ L w.1.curve.1 ζ :=
  isHerglotzSolution_iff_isNonholonomicHerglotzMech IQ hL w.1.curve.1.contMDiff hζ_sm

/-- Canonical-flow corollary of Theorem 2.5 stated directly on
`herglotzActionODE IQ L z₀ w.1.curve.1` without an auxiliary extension binder. -/
theorem herglotz_principle_nonholonomic_ode {L : TangentBundle IQ Q × ℝ → ℝ}
    (hL : ContMDiff (IQ.tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L)
    (hLip : LocallyUniformlyLipschitzInAction IQ L)
    {q₀ q₁ : Q} {z₀ : ℝ} (w : ConstrainedHerglotzPaths IQ L q₀ q₁ z₀) :
    IsHerglotzSolution IQ L w.1.curve.1 (herglotzActionODE IQ L z₀ w.1.curve.1) ↔
      IsNonholonomicHerglotzMech IQ L w.1.curve.1 (herglotzActionODE IQ L z₀ w.1.curve.1) := by
  obtain ⟨ζ, hζ_sm, heq_q, _, _⟩ := exists_smooth_action_extension IQ hL hLip w
  let c := w.1.curve.1; let ζ₀ := herglotzActionODE IQ L z₀ c
  have h0_mem : (0 : ℝ) ∈ Icc (-1 / 4 : ℝ) (5 / 4) := by norm_num
  have hIcc_sub : Icc (0 : ℝ) 1 ⊆ Icc (-1 / 4 : ℝ) (5 / 4) :=
    fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hζ0_eq : ζ 0 = ζ₀ 0 := heq_q h0_mem
  have hHerg_eq : IsHerglotzSolution IQ L c ζ₀ ↔ IsHerglotzSolution IQ L c ζ := by
    simp only [isHerglotzSolution_iff]; refine forall₂_congr fun t ht ↦ ?_
    have hnhds : ζ =ᶠ[𝓝 t] ζ₀ :=
      eventually_of_mem (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])) heq_q
    have hd_eq :
        deriv (fun s ↦ partialV IQ L (c t) (qChart IQ c (c t) s) (vChart IQ c (c t) s) (ζ₀ s)) t =
          deriv (fun s ↦ partialV IQ L (c t) (qChart IQ c (c t) s) (vChart IQ c (c t) s) (ζ s)) t :=
      Filter.EventuallyEq.deriv_eq (hnhds.symm.mono fun r hr ↦ by dsimp only; rw [hr])
    have hzt : ζ t = ζ₀ t := heq_q (hIcc_sub ht)
    rw [hd_eq, ← hzt]
  have hnh_eq : IsNonholonomicHerglotzMech IQ L c ζ₀ ↔ IsNonholonomicHerglotzMech IQ L c ζ := by
    simp only [isNonholonomicHerglotzMech_iff]
    refine forall₂_congr fun C Z ↦ imp_congr ?_ ?_
    · simp only [isExtendedVariation_iff]
      exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
        and_congr (forall₂_congr fun t ht ↦ by rw [heq_q (hIcc_sub ht)])
          (forall_congr' fun _ ↦ by rw [hζ0_eq])
    · refine imp_congr_left ?_
      simp only [chetaevAdmissible_iff]
      exact forall₂_congr fun t ht ↦ by rw [heq_q (hIcc_sub ht)]
  rw [hHerg_eq, hnh_eq]
  exact isHerglotzSolution_iff_isNonholonomicHerglotzMech IQ hL c.contMDiff hζ_sm

end BoundarylessNonholonomic

omit [IQ.Boundaryless] in
/-- **Erratum collapse theorem for the unrepaired Chetaev action functional (`main.tex:478-480`)**:
along every Chetaev-admissible extended variation `(C, Z)`, fixed spatial endpoints (`C s 1 = c 1`)
force `δc(1) = 0`, hence Chetaev admissibility `δz(1) = (∂L / ∂q̇)(1)(δc(1))` forces `δz(1) = 0`,
so the derivative of the endpoint increment `Z s 1 - Z s 0` vanishes identically. -/
theorem extendedActionFunctional_deriv_eq_zero_of_chetaev
    {L : TangentBundle IQ Q × ℝ → ℝ} {c : ℝ → Q} {ζ : ℝ → ℝ}
    {C : ℝ → ℝ → Q} {Z : ℝ → ℝ → ℝ}
    (hCZ : IsExtendedVariation IQ c ζ C Z) (hch : chetaevAdmissible IQ L c ζ C Z) :
    deriv (fun s ↦ Z s 1 - Z s 0) 0 = 0 := by
  rcases (isExtendedVariation_iff IQ c ζ C Z).mp hCZ with ⟨hC_fix, hZ, _, hZs0⟩
  rcases (isFixedEndpointVariation_iff IQ c C).mp hC_fix with ⟨_, _, _, hCs1⟩
  have hZ1_diff : DifferentiableAt ℝ (fun s ↦ Z s 1) 0 :=
    (hZ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) 0
  have hZ1_zero : deriv (fun s ↦ Z s 1) 0 = 0 := by
    rw [(chetaevAdmissible_iff IQ L c ζ C Z).mp hch 1 (right_mem_Icc.mpr zero_le_one),
      triv_variationField_eq_zero_of_const IQ hCs1, map_zero]
  have hd1 : HasDerivAt (fun s ↦ Z s 1) 0 0 := hZ1_diff.hasDerivAt.congr_deriv hZ1_zero
  have hd0 : HasDerivAt (fun s ↦ Z s 0) 0 0 := by
    rw [show (fun s ↦ Z s 0) = fun _ ↦ ζ 0 from funext hZs0]
    exact hasDerivAt_const 0 (ζ 0)
  rw [show (fun s ↦ Z s 1 - Z s 0) = (fun s ↦ Z s 1) - (fun s ↦ Z s 0) from funext fun _ ↦ rfl]
  simpa using (hd1.sub hd0).deriv

end NonholonomicMechanics

/-! ### 2. Non-Vacuity Witness and Collapse Counterexample on `AddCircle (2 * Real.pi)` -/

section CircleNonholonomic

local instance instFactTwoPiPosNH : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private def circleTangentValNH {p : ℝ} [Fact (0 < p)]
    (v : TangentBundle 𝓘(ℝ, ℝ) (AddCircle p)) : ℝ := v.snd

private lemma addCircle_tangentCoordChange_eq_id_nh {p : ℝ} [Fact (0 < p)] {x y : AddCircle p}
    (hx : x ∈ (chartAt ℝ y).source) :
    tangentCoordChange 𝓘(ℝ, ℝ) x y x = ContinuousLinearMap.id ℝ ℝ := by
  let cx := chartAt ℝ x
  let cy := chartAt ℝ y
  obtain ⟨k, hk⟩ := AddCircle.exists_eventuallyEq_add_zsmul
    (fun z hz ↦ AddCircle.coe_apply_of_mem_atlas (chart_mem_atlas ℝ x) hz)
    (fun z hz ↦ AddCircle.coe_apply_of_mem_atlas (chart_mem_atlas ℝ y) hz)
    (mem_chart_source ℝ x) hx
  set u₀ : ℝ := cx x
  have hu₀ : u₀ ∈ cx.target := cx.map_source (mem_chart_source ℝ x)
  have htend : Tendsto cx.symm (𝓝 u₀) (𝓝 x) :=
    (cx.left_inv (mem_chart_source ℝ x)) ▸
      cx.continuousOn_symm.continuousAt (cx.open_target.mem_nhds hu₀)
  have hev_u : (cy ∘ cx.symm) =ᶠ[𝓝 u₀] fun u : ℝ ↦ u + k • p := by
    filter_upwards [htend.eventually hk, cx.open_target.mem_nhds hu₀] with u hu hut
    dsimp only [Function.comp_apply, cy, cx]
    rw [hu, cx.right_inv hut]
  rw [tangentCoordChange_def, (𝓘(ℝ, ℝ)).range_eq_univ, fderivWithin_univ]
  exact (((hasFDerivAt_id u₀).add_const (k • p)).congr_of_eventuallyEq hev_u).fderiv

private lemma addCircle_contMDiff_snd_nh {p : ℝ} [Fact (0 < p)] :
    ContMDiff 𝓘(ℝ, ℝ).tangent 𝓘(ℝ, ℝ) ∞ (circleTangentValNH (p := p)) := by
  intro v₀
  let e := trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) v₀.proj
  have he_mem : v₀ ∈ e.source :=
    e.mem_source.mpr (FiberBundle.mem_baseSet_trivializationAt' v₀.proj)
  have he_snd : ContMDiffOn 𝓘(ℝ, ℝ).tangent 𝓘(ℝ, ℝ) ∞ (fun v ↦ (e v).2) e.source :=
    contMDiff_snd.comp_contMDiffOn e.contMDiffOn
  have heq : EqOn (circleTangentValNH (p := p)) (fun v ↦ (e v).2) e.source := fun v hv ↦ by
    have hbase : v.proj ∈ (chartAt ℝ v₀.proj).source := by
      rw [e.mem_source] at hv; simpa [e, TangentBundle.trivializationAt_baseSet] using hv
    have h1 : (e v).2 = tangentCoordChange 𝓘(ℝ, ℝ) v.proj v₀.proj v.proj v.snd := by
      simp [e, TangentBundle.trivializationAt_apply]
    dsimp only [circleTangentValNH]
    exact (h1.trans (by rw [addCircle_tangentCoordChange_eq_id_nh hbase]; rfl)).symm
  exact ((he_snd.congr heq) v₀ he_mem).contMDiffAt (e.open_source.mem_nhds he_mem)

private lemma addCircle_symmL_eq_self_nh {p : ℝ} [Fact (0 < p)] {x₀ y : AddCircle p}
    (hy : y ∈ (chartAt ℝ x₀).source) (u : ℝ) :
    circleTangentValNH (TotalSpace.mk' ℝ y
      ((trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) x₀).symmL ℝ y u)) = u := by
  let e := trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) x₀
  have hbase : y ∈ e.baseSet := by simpa [e, TangentBundle.trivializationAt_baseSet] using hy
  let uy : TangentSpace 𝓘(ℝ, ℝ) y := u
  have he_uy : e.continuousLinearMapAt ℝ y uy = u := by
    rw [e.continuousLinearMapAt_apply_of_mem (R := ℝ) hbase]
    have h1 : (e (TotalSpace.mk' ℝ y uy)).2 = tangentCoordChange 𝓘(ℝ, ℝ) y x₀ y uy := by
      simp [e, TangentBundle.trivializationAt_apply]
    exact h1.trans (by rw [addCircle_tangentCoordChange_eq_id_nh hy]; rfl)
  have hsymm : e.symmL ℝ y u = uy := by rw [← he_uy, e.symmL_continuousLinearMapAt hbase]
  rw [hsymm]; rfl

/-- **Non-vacuity witness for Theorem 2.5 on `AddCircle (2 * Real.pi)`**: exhibits a non-constant
damped trajectory `(w, ζ)` jointly satisfying smoothness, uniform action-Lipschitz control,
non-vanishing dissipation `partialZ = -1`, `IsHerglotzSolution`, and
`IsNonholonomicHerglotzMech`. -/
theorem exists_addCircle_nonholonomic_witness :
    ∃ (q₀ q₁ : AddCircle (2 * Real.pi))
      (L : TangentBundle 𝓘(ℝ, ℝ) (AddCircle (2 * Real.pi)) × ℝ → ℝ)
      (z₀ : ℝ) (w : ConstrainedHerglotzPaths 𝓘(ℝ, ℝ) L q₀ q₁ z₀) (ζ : ℝ → ℝ),
      q₀ ≠ q₁ ∧
      ContMDiff (𝓘(ℝ, ℝ).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L ∧
      LocallyUniformlyLipschitzInAction 𝓘(ℝ, ℝ) L ∧
      ContDiff ℝ ∞ ζ ∧
      (∀ t : Icc (0 : ℝ) 1, w.1.action t = ζ t) ∧
      (∀ p z, partialZ 𝓘(ℝ, ℝ) L p z = -1) ∧
      IsHerglotzSolution 𝓘(ℝ, ℝ) L w.1.curve.1 ζ ∧
      IsNonholonomicHerglotzMech 𝓘(ℝ, ℝ) L w.1.curve.1 ζ ∧
      IsHerglotzSolution 𝓘(ℝ, ℝ) L w.1.curve.1
        (herglotzActionODE 𝓘(ℝ, ℝ) L z₀ w.1.curve.1) ∧
      IsNonholonomicHerglotzMech 𝓘(ℝ, ℝ) L w.1.curve.1
        (herglotzActionODE 𝓘(ℝ, ℝ) L z₀ w.1.curve.1) := by
  obtain ⟨q₀, q₁, L, c, z₀, hq_ne, hL_sm, hLip, hpZ, hSol_ode, _⟩ :=
    exists_addCircle_herglotz_witness
  let w := implicitToVakonomicEquiv 𝓘(ℝ, ℝ) hL_sm.continuous hLip z₀ c
  have hw_curve : w.1.curve = c :=
    implicitToVakonomicEquiv_apply_curve 𝓘(ℝ, ℝ) hL_sm.continuous hLip z₀ c
  obtain ⟨ζ, hζ_sm, heq_q, hζ_act, _⟩ := exists_smooth_action_extension 𝓘(ℝ, ℝ) hL_sm hLip w
  rw [hw_curve] at heq_q
  have hIcc_sub : Icc (0 : ℝ) 1 ⊆ Icc (-1 / 4 : ℝ) (5 / 4) :=
    fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hSol_ζ : IsHerglotzSolution 𝓘(ℝ, ℝ) L w.1.curve.1 ζ := by
    rw [hw_curve, isHerglotzSolution_iff]
    intro t ht
    have hnhds : ζ =ᶠ[𝓝 t] herglotzActionODE 𝓘(ℝ, ℝ) L z₀ c.1 :=
      eventually_of_mem (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])) heq_q
    have hd_eq :
        deriv (fun s ↦ partialV 𝓘(ℝ, ℝ) L (c.1 t) (qChart 𝓘(ℝ, ℝ) c.1 (c.1 t) s)
            (vChart 𝓘(ℝ, ℝ) c.1 (c.1 t) s) (ζ s)) t =
          deriv (fun s ↦ partialV 𝓘(ℝ, ℝ) L (c.1 t) (qChart 𝓘(ℝ, ℝ) c.1 (c.1 t) s)
            (vChart 𝓘(ℝ, ℝ) c.1 (c.1 t) s) (herglotzActionODE 𝓘(ℝ, ℝ) L z₀ c.1 s)) t :=
      Filter.EventuallyEq.deriv_eq (hnhds.mono fun r hr ↦ by dsimp only; rw [hr])
    have hzt : ζ t = herglotzActionODE 𝓘(ℝ, ℝ) L z₀ c.1 t := heq_q (hIcc_sub ht)
    change deriv (fun s ↦ partialV 𝓘(ℝ, ℝ) L (c.1 t) (qChart 𝓘(ℝ, ℝ) c.1 (c.1 t) s)
      (vChart 𝓘(ℝ, ℝ) c.1 (c.1 t) s) (ζ s)) t - _ = _
    rw [hd_eq, hzt]
    exact (isHerglotzSolution_iff 𝓘(ℝ, ℝ) L c.1 (herglotzActionODE 𝓘(ℝ, ℝ) L z₀ c.1)).mp
      hSol_ode t ht
  have hSol_ode_w : IsHerglotzSolution 𝓘(ℝ, ℝ) L w.1.curve.1
      (herglotzActionODE 𝓘(ℝ, ℝ) L z₀ w.1.curve.1) := by rwa [hw_curve]
  exact ⟨q₀, q₁, L, z₀, w, ζ, hq_ne, hL_sm, hLip, hζ_sm, hζ_act, hpZ, hSol_ζ,
    (herglotz_principle_nonholonomic 𝓘(ℝ, ℝ) hL_sm w hζ_sm hζ_act).mp hSol_ζ,
    hSol_ode_w, (herglotz_principle_nonholonomic_ode 𝓘(ℝ, ℝ) hL_sm hLip w).mp hSol_ode_w⟩

/-- **Concrete counterexample to the unrepaired Section 2.3 endpoint variation
(`main.tex:478-480`)**: on `AddCircle (2 * Real.pi)` with damped kinetic Lagrangian
`L(v, z) = (1/2) v² - z`, the constant-speed constrained path `(c(t), ζ(t)) = (↑t, 1/2)` solves the
Herglotz constraint ODE `ζ'(t) = L(c t, ċ t, ζ t)`, fails Herglotz's equations, yet has zero
derivative of `Z s 1 - Z s 0` along every Chetaev-admissible extended variation. -/
theorem unrepaired_nonholonomic_action_collapse :
    ∃ (q₀ q₁ : AddCircle (2 * Real.pi))
      (L : TangentBundle 𝓘(ℝ, ℝ) (AddCircle (2 * Real.pi)) × ℝ → ℝ)
      (c : FixedEndpointCurve 𝓘(ℝ, ℝ) q₀ q₁) (z₀ : ℝ) (ζ : ℝ → ℝ),
      q₀ ≠ q₁ ∧
      ContMDiff (𝓘(ℝ, ℝ).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L ∧
      LocallyUniformlyLipschitzInAction 𝓘(ℝ, ℝ) L ∧
      ContDiff ℝ ∞ ζ ∧
      (∀ p z, partialZ 𝓘(ℝ, ℝ) L p z = -1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt ζ (L (tangentLift 𝓘(ℝ, ℝ) c.1 t, ζ t)) (Icc 0 1) t) ∧
      ζ 0 = z₀ ∧
      ¬ IsHerglotzSolution 𝓘(ℝ, ℝ) L c.1 ζ ∧
      ∀ (C : ℝ → ℝ → AddCircle (2 * Real.pi)) (Z : ℝ → ℝ → ℝ),
        IsExtendedVariation 𝓘(ℝ, ℝ) c.1 ζ C Z →
        chetaevAdmissible 𝓘(ℝ, ℝ) L c.1 ζ C Z →
        deriv (fun s ↦ Z s 1 - Z s 0) 0 = 0 := by
  let c_fun : ℝ → AddCircle (2 * Real.pi) := fun t ↦ (t : AddCircle (2 * Real.pi))
  have hc_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ c_fun :=
    (AddCircle.contMDiff_coe (2 * Real.pi) ∞).comp contMDiff_id
  let q₀ : AddCircle (2 * Real.pi) := c_fun 0
  let q₁ : AddCircle (2 * Real.pi) := c_fun 1
  let c : FixedEndpointCurve 𝓘(ℝ, ℝ) q₀ q₁ := ⟨⟨c_fun, hc_smooth⟩, ⟨rfl, rfl⟩⟩
  let L : TangentBundle 𝓘(ℝ, ℝ) (AddCircle (2 * Real.pi)) × ℝ → ℝ :=
    fun pz ↦ (1 / 2 : ℝ) * (circleTangentValNH pz.1) ^ 2 - pz.2
  let ζ : ℝ → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hq_ne : q₀ ≠ q₁ := by
    have hq₀_eq : q₀ = 0 := by simp [q₀, c_fun]
    rw [hq₀_eq]; intro h_eq
    have h1_lt : (1 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
    have hzero := (AddCircle.coe_eq_zero_iff_of_mem_Ico
      (p := 2 * Real.pi) ⟨zero_le_one, h1_lt⟩).mp h_eq.symm
    linarith
  have hL_smooth : ContMDiff (𝓘(ℝ, ℝ).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L :=
    ((contMDiff_iff_contDiff.mpr (contDiff_const.mul (contDiff_id.pow 2))).comp
      (addCircle_contMDiff_snd_nh.comp contMDiff_fst)).sub contMDiff_snd
  have hLip : LocallyUniformlyLipschitzInAction 𝓘(ℝ, ℝ) L := by
    rw [locallyUniformlyLipschitzInAction_iff]
    refine fun _ _ ↦ ⟨1, fun p _ z₁ z₂ ↦ ?_⟩
    dsimp [L]; rw [one_mul]
    have hsub : (1 / 2 : ℝ) * circleTangentValNH p ^ 2 - z₁ -
        ((1 / 2 : ℝ) * circleTangentValNH p ^ 2 - z₂) = -(z₁ - z₂) := by ring
    rw [hsub, abs_neg]
  have hpZ : ∀ p z, partialZ 𝓘(ℝ, ℝ) L p z = -1 := fun p z ↦ by
    rw [partialZ_apply]
    have hd : HasDerivAt (fun z' : ℝ ↦ (1 / 2 : ℝ) * circleTangentValNH p ^ 2 - z') (0 - 1) z :=
      (hasDerivAt_const z ((1 / 2 : ℝ) * circleTangentValNH p ^ 2)).sub (hasDerivAt_id z)
    exact (hd.congr_deriv (by ring)).deriv
  have hchartL_eq : ∀ (x₀ : AddCircle (2 * Real.pi)) (q : ℝ),
      q ∈ (extChartAt 𝓘(ℝ, ℝ) x₀).target → ∀ (u z : ℝ),
        chartL 𝓘(ℝ, ℝ) L x₀ q u z = (1 / 2 : ℝ) * u ^ 2 - z := fun x₀ q hq u z ↦ by
    have hy : (extChartAt 𝓘(ℝ, ℝ) x₀).symm q ∈ (chartAt ℝ x₀).source := by
      rw [← extChartAt_source (I := 𝓘(ℝ, ℝ))]; exact (extChartAt 𝓘(ℝ, ℝ) x₀).map_target hq
    rw [chartL_apply, chartLift_def]; dsimp only [L]
    rw [addCircle_symmL_eq_self_nh hy u]
  have hvel : ∀ s : ℝ, circleTangentValNH (tangentLift 𝓘(ℝ, ℝ) c_fun s) = 1 := fun s ↦ by
    have hdf : HasDerivAt (fun t : ℝ ↦ t) 1 s := hasDerivAt_id s
    have hhmfd := AddCircle.hasMFDerivAt_add_coe_comp (p := 2 * Real.pi) hdf 0
    have hfun : (fun t : ℝ ↦ (0 : AddCircle (2 * Real.pi)) + (t : AddCircle (2 * Real.pi))) =
        c_fun := by ext t; simp [c_fun]
    rw [hfun] at hhmfd
    rw [tangentLift_def]
    change (mfderiv 𝓘(ℝ) 𝓘(ℝ) c_fun s (1 : ℝ) : ℝ) = (1 : ℝ)
    rw [hhmfd.mfderiv]
    exact one_mul (1 : ℝ)
  have hODE : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt ζ (L (tangentLift 𝓘(ℝ, ℝ) c.1 t, ζ t)) (Icc 0 1) t := fun t _ ↦ by
    have hval : L (tangentLift 𝓘(ℝ, ℝ) c.1 t, ζ t) = 0 := by
      change (1 / 2 : ℝ) * circleTangentValNH (tangentLift 𝓘(ℝ, ℝ) c_fun t) ^ 2 - 1 / 2 = 0
      rw [hvel t]; norm_num
    rw [hval]
    exact hasDerivWithinAt_const t (Icc 0 1) (1 / 2 : ℝ)
  have hNotSol : ¬ IsHerglotzSolution 𝓘(ℝ, ℝ) L c.1 ζ := by
    intro hSol
    have h0 := (isHerglotzSolution_iff 𝓘(ℝ, ℝ) L c.1 ζ).mp hSol 0 (left_mem_Icc.mpr zero_le_one)
    set x₀ : AddCircle (2 * Real.pi) := c.1 0
    have hpQ0 : partialQ 𝓘(ℝ, ℝ) L x₀ (qChart 𝓘(ℝ, ℝ) c.1 x₀ 0) (vChart 𝓘(ℝ, ℝ) c.1 x₀ 0) (ζ 0) =
        0 := by
      rw [partialQ_apply]
      have hq_tgt : qChart 𝓘(ℝ, ℝ) c.1 x₀ 0 ∈ (extChartAt 𝓘(ℝ, ℝ) x₀).target := by
        rw [qChart_apply]; exact mem_extChartAt_target x₀
      have hev : (fun q' ↦ chartL 𝓘(ℝ, ℝ) L x₀ q' (vChart 𝓘(ℝ, ℝ) c.1 x₀ 0) (ζ 0)) =ᶠ[
          𝓝 (qChart 𝓘(ℝ, ℝ) c.1 x₀ 0)]
          fun _ ↦ (1 / 2 : ℝ) * (vChart 𝓘(ℝ, ℝ) c.1 x₀ 0) ^ 2 - ζ 0 := by
        filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hq_tgt] with q' hq'
        exact hchartL_eq x₀ q' hq' _ _
      exact ((hasFDerivAt_const _ _).congr_of_eventuallyEq hev).fderiv
    have hpV_at : ∀ s : ℝ, c.1 s ∈ (chartAt ℝ x₀).source →
        partialV 𝓘(ℝ, ℝ) L x₀ (qChart 𝓘(ℝ, ℝ) c.1 x₀ s) (vChart 𝓘(ℝ, ℝ) c.1 x₀ s) (ζ s) =
          ContinuousLinearMap.id ℝ ℝ := fun s hs ↦ by
      have hq_tgt : qChart 𝓘(ℝ, ℝ) c.1 x₀ s ∈ (extChartAt 𝓘(ℝ, ℝ) x₀).target := by
        rw [qChart_apply]; exact (extChartAt 𝓘(ℝ, ℝ) x₀).map_source (by rwa [extChartAt_source])
      have hv_eq : vChart 𝓘(ℝ, ℝ) c.1 x₀ s = 1 := by
        rw [vChart_apply]
        have h1 : (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) x₀ (tangentLift 𝓘(ℝ, ℝ) c.1 s)).2 =
            tangentCoordChange 𝓘(ℝ, ℝ) (c.1 s) x₀ (c.1 s) (tangentLift 𝓘(ℝ, ℝ) c.1 s).snd := by
          simp [TangentBundle.trivializationAt_apply]
        rw [h1, addCircle_tangentCoordChange_eq_id_nh hs]; exact hvel s
      rw [partialV_apply, hv_eq]
      have hfn : (fun v' : ℝ ↦ chartL 𝓘(ℝ, ℝ) L x₀ (qChart 𝓘(ℝ, ℝ) c.1 x₀ s) v' (ζ s)) =
          fun v' : ℝ ↦ (1 / 2 : ℝ) * v' ^ 2 - ζ s := by
        ext v'; exact hchartL_eq x₀ _ hq_tgt v' (ζ s)
      rw [hfn]
      have hd : HasDerivAt (fun v' : ℝ ↦ (1 / 2 : ℝ) * v' ^ 2 - ζ s) 1 1 :=
        ((((hasDerivAt_id (1 : ℝ)).mul (hasDerivAt_id (1 : ℝ))).const_mul (1 / 2 : ℝ)).sub_const
          (ζ s)).congr_of_eventuallyEq (Eventually.of_forall fun v' ↦ by dsimp; ring)
          |>.congr_deriv (by norm_num)
      ext; rw [hd.hasFDerivAt.fderiv]; simp
    have hev_pV : (fun s ↦ partialV 𝓘(ℝ, ℝ) L x₀ (qChart 𝓘(ℝ, ℝ) c.1 x₀ s)
        (vChart 𝓘(ℝ, ℝ) c.1 x₀ s) (ζ s)) =ᶠ[𝓝 0]
        fun _ ↦ ContinuousLinearMap.id ℝ ℝ := by
      filter_upwards [((chartAt ℝ x₀).open_source.preimage hc_smooth.continuous).mem_nhds
        (mem_chart_source ℝ x₀)] with s hs using hpV_at s hs
    have hd_zero :
        deriv (fun s ↦ partialV 𝓘(ℝ, ℝ) L x₀ (qChart 𝓘(ℝ, ℝ) c.1 x₀ s)
          (vChart 𝓘(ℝ, ℝ) c.1 x₀ s) (ζ s)) 0 = 0 := by
      rw [hev_pV.deriv_eq, deriv_const]
    rw [hd_zero, hpQ0, sub_zero, hpZ, hpV_at 0 (mem_chart_source ℝ x₀)] at h0
    have h1 := congrArg (fun f : ℝ →L[ℝ] ℝ ↦ f 1) h0
    simp at h1
  exact ⟨q₀, q₁, L, c, 1 / 2, ζ, hq_ne, hL_smooth, hLip, contDiff_const, hpZ, hODE, rfl, hNotSol,
    fun C Z hCZ hch ↦ extendedActionFunctional_deriv_eq_zero_of_chetaev 𝓘(ℝ, ℝ) hCZ hch⟩

end CircleNonholonomic

end Papers.arxiv_2211_17058
