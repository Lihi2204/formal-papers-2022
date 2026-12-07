module

/- Source paper attribution (adapted work):
   Adapted from: Kehan Long, Yinzhuang Yi, Jorge Cortés, and Nikolay Atanasov,
   "Safe and Stable Control Synthesis for Uncertain System Models via Distributionally Robust
   Optimization", arXiv:2210.01341 (v2), https://arxiv.org/abs/2210.01341v2.
   Copyright (c) 2022 Kehan Long, Yinzhuang Yi, Jorge Cortés, and Nikolay Atanasov, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Optimization.DistributionallyRobust.WassersteinTailRisk
public import Papers.arxiv_2210_01341.ControlSystem

import Papers.arxiv_2210_01341.ChanceConstrained

/-!
# DR-CLF-CBF Problem Formulation, Closed-Loop Synthesis, and Multi-Constraint Program

Formalization of the data-driven safety and stability control synthesis problem, the
CVaR-approximated CLF-CBF distributionally robust chance-constrained program, closed-loop barrier
forward invariance, and the general multi-constraint control synthesis program from Kehan Long,
Yinzhuang Yi, Jorge Cortés, and Nikolay Atanasov, *Safe and Stable Control Synthesis for Uncertain
System Models via Distributionally Robust Optimization* (`arXiv:2210.01341v2`):

1. **Distributionally robust CLF-CBF safety and stability problem and CVaR-DRCCP**
   (`tex/Problem_formulation.tex`):
   `Papers.arxiv_2210_01341.IsDRSafetyStabilityController` (parameterized by an explicit
   state-dependent CLF relaxation profile `δ : EuclideanSpace ℝ (Fin n) → ℝ` matching the
   pointwise slack variable of the CVaR-DRCCP synthesis program),
   `Papers.arxiv_2210_01341.isDRSafetyStabilityController_iff_le_iInf`,
   `Papers.arxiv_2210_01341.IsCLFCBFCVaRDRCCPFeasible`,
   `Papers.arxiv_2210_01341.clfCbfCVaRDRCCPObj`, convexity of the objective and feasible set,
   `Papers.arxiv_2210_01341.IsCLFCBFCVaRDRCCPOptimal` (with
   `Papers.arxiv_2210_01341.IsCLFCBFCVaRDRCCPOptimal.feasible` and
   `Papers.arxiv_2210_01341.IsCLFCBFCVaRDRCCPOptimal.isDRSafetyStabilityController`), the
   closed-loop synthesis soundness theorem
   `Papers.arxiv_2210_01341.isDRSafetyStabilityController_of_forall_isCLFCBFCVaRDRCCPFeasible`,
   and the right-derivative closed-loop barrier forward-invariance bridge
   `Papers.arxiv_2210_01341.mem_cbfZeroSuperlevelSet_of_hasDerivWithinAt`.
2. **General multi-constraint control synthesis program and `Fin 2` CLF-CBF specialization**
   (`tex/Approach.tex`, lines 42–61):
   `Papers.arxiv_2210_01341.IsGeneralControlSynthesisFeasible` (minimizing the
   Rockafellar–Uryasev threshold `t : ℝ` independently for each constraint index `l : Fin M`),
   `Papers.arxiv_2210_01341.generalControlSynthesisObj`,
   `Papers.arxiv_2210_01341.IsGeneralControlSynthesisOptimal`, Kronecker synthesis coefficient
   families `Papers.arxiv_2210_01341.clfCbfSynthesisQVec`,
   `Papers.arxiv_2210_01341.clfCbfSynthesisRMat`,
   `Papers.arxiv_2210_01341.clfCbfSynthesisOffset`, and the exact two-constraint equivalence
   `Papers.arxiv_2210_01341.isCLFCBFCVaRDRCCPFeasible_iff_isGeneralControlSynthesisFeasible`.
3. **Planar `EuclideanSpace ℝ (Fin 2)` non-vacuity witnesses**: explicit inhabitation of
   `Papers.arxiv_2210_01341.IsCLFCBFCVaRDRCCPFeasible`,
   `Papers.arxiv_2210_01341.IsCLFCBFCVaRDRCCPOptimal`, and
   `Papers.arxiv_2210_01341.IsDRSafetyStabilityController` on the underactuated planar system.

## Main declarations

- `Papers.arxiv_2210_01341.IsDRSafetyStabilityController`,
  `Papers.arxiv_2210_01341.isDRSafetyStabilityController_iff_le_iInf`,
  `Papers.arxiv_2210_01341.IsCLFCBFCVaRDRCCPFeasible`,
  `Papers.arxiv_2210_01341.clfCbfCVaRDRCCPObj`,
  `Papers.arxiv_2210_01341.convex_clfCbfCVaRDRCCPFeasibleSet`,
  `Papers.arxiv_2210_01341.IsCLFCBFCVaRDRCCPOptimal`,
  `Papers.arxiv_2210_01341.IsCLFCBFCVaRDRCCPOptimal.feasible`,
  `Papers.arxiv_2210_01341.isDRSafetyStabilityController_of_forall_isCLFCBFCVaRDRCCPFeasible`,
  `Papers.arxiv_2210_01341.IsCLFCBFCVaRDRCCPOptimal.isDRSafetyStabilityController`,
  `Papers.arxiv_2210_01341.mem_cbfZeroSuperlevelSet_of_hasDerivWithinAt`.
- `Papers.arxiv_2210_01341.IsGeneralControlSynthesisFeasible`,
  `Papers.arxiv_2210_01341.convex_generalControlSynthesisFeasibleSet`,
  `Papers.arxiv_2210_01341.generalControlSynthesisObj`,
  `Papers.arxiv_2210_01341.IsGeneralControlSynthesisOptimal`,
  `Papers.arxiv_2210_01341.clfCbfSynthesisQVec`,
  `Papers.arxiv_2210_01341.clfCbfSynthesisRMat`,
  `Papers.arxiv_2210_01341.clfCbfSynthesisOffset`,
  `Papers.arxiv_2210_01341.isCLFCBFCVaRDRCCPFeasible_iff_isGeneralControlSynthesisFeasible`.
- `Papers.arxiv_2210_01341.exists_isCLFCBFCVaRDRCCPFeasible_planarWitness`,
  `Papers.arxiv_2210_01341.exists_isDRSafetyStabilityController_planarWitness`,
  `Papers.arxiv_2210_01341.exists_isCLFCBFCVaRDRCCPOptimal_planarWitness`.

## Source correspondence

- `tex/Background.tex` (Definition 2.2, Eq. (4),
  lines 51–80): `Papers.arxiv_2210_01341.mem_cbfZeroSuperlevelSet_of_hasDerivWithinAt` (forward
  invariance of `Papers.arxiv_2210_01341.cbfZeroSuperlevelSet` under
  `Papers.arxiv_2210_01341.cbcVal` nonnegativity along a right-differentiable closed-loop
  trajectory of `Papers.arxiv_2210_01341.systemMatrix`).
- `tex/Problem_formulation.tex` (Section III, lines 8–61):
  - Problem 1:
    `Papers.arxiv_2210_01341.IsDRSafetyStabilityController`,
    `Papers.arxiv_2210_01341.isDRSafetyStabilityController_def`,
    `Papers.arxiv_2210_01341.isDRSafetyStabilityController_iff`,
    `Papers.arxiv_2210_01341.isDRSafetyStabilityController_iff_le_iInf`.
  - Eq. (16):
    `Papers.arxiv_2210_01341.IsCLFCBFCVaRDRCCPFeasible`,
    `Papers.arxiv_2210_01341.isCLFCBFCVaRDRCCPFeasible_def`,
    `Papers.arxiv_2210_01341.isCLFCBFCVaRDRCCPFeasible_iff`,
    `Papers.arxiv_2210_01341.isCLFCBFCVaRDRCCPFeasible_iff_iSup_iInf_ereal_le_zero`,
    `Papers.arxiv_2210_01341.isCLFCBFCVaRDRCCPFeasible_one_iff_iSup_iInf_ereal_le_zero`,
    `Papers.arxiv_2210_01341.clfCbfCVaRDRCCPObj`,
    `Papers.arxiv_2210_01341.clfCbfCVaRDRCCPObj_def`,
    `Papers.arxiv_2210_01341.clfCbfCVaRDRCCPObj_apply`,
    `Papers.arxiv_2210_01341.clfCbfCVaRDRCCPObj_eq_baselineCLFCBFQPObj`,
    `Papers.arxiv_2210_01341.convexOn_clfCbfCVaRDRCCPObj`,
    `Papers.arxiv_2210_01341.convex_clfCbfCVaRDRCCPFeasibleSet`,
    `Papers.arxiv_2210_01341.IsCLFCBFCVaRDRCCPOptimal`,
    `Papers.arxiv_2210_01341.isCLFCBFCVaRDRCCPOptimal_def`,
    `Papers.arxiv_2210_01341.isCLFCBFCVaRDRCCPOptimal_iff`,
    `Papers.arxiv_2210_01341.IsCLFCBFCVaRDRCCPOptimal.feasible`,
    `Papers.arxiv_2210_01341.isDRSafetyStabilityController_of_forall_isCLFCBFCVaRDRCCPFeasible`,
    `Papers.arxiv_2210_01341.IsCLFCBFCVaRDRCCPOptimal.isDRSafetyStabilityController`.
- `tex/Approach.tex` (Section IV, lines 42–61):
  - Eq. (19) and Eq. (20):
    `Papers.arxiv_2210_01341.IsGeneralControlSynthesisFeasible`,
    `Papers.arxiv_2210_01341.isGeneralControlSynthesisFeasible_def`,
    `Papers.arxiv_2210_01341.isGeneralControlSynthesisFeasible_iff`,
    `Papers.arxiv_2210_01341.isGeneralControlSynthesisFeasible_iff_iSup_iInf_ereal_le_zero`,
    `Papers.arxiv_2210_01341.isGeneralControlSynthesisFeasible_one_iff_iSup_iInf_ereal_le_zero`,
    `Papers.arxiv_2210_01341.convex_generalControlSynthesisFeasibleSet`,
    `Papers.arxiv_2210_01341.generalControlSynthesisObj`,
    `Papers.arxiv_2210_01341.generalControlSynthesisObj_def`,
    `Papers.arxiv_2210_01341.generalControlSynthesisObj_apply`,
    `Papers.arxiv_2210_01341.socObjectiveIneq_iff_generalControlSynthesisObj_le`,
    `Papers.arxiv_2210_01341.IsGeneralControlSynthesisOptimal`,
    `Papers.arxiv_2210_01341.isGeneralControlSynthesisOptimal_def`,
    `Papers.arxiv_2210_01341.isGeneralControlSynthesisOptimal_iff`,
    `Papers.arxiv_2210_01341.isGeneralControlSynthesisOptimal_self_of_feasible`,
    `Papers.arxiv_2210_01341.clfCbfSynthesisQVec`,
    `Papers.arxiv_2210_01341.clfCbfSynthesisRMat`,
    `Papers.arxiv_2210_01341.clfCbfSynthesisOffset`,
    `Papers.arxiv_2210_01341.isCLFCBFCVaRDRCCPFeasible_iff_isGeneralControlSynthesisFeasible`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_01341

open Filter MeasureTheory Metric ProbabilityTheory Set ChanceConstrained
open scoped ENNReal Matrix NNReal Topology

/-! ## 1. Distributionally Robust Safety and Stability Problem & CLF-CBF CVaR-DRCCP -/

section SafetyStabilityProblem

private lemma isMeasureCVaRFeasible_affine_combo {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Q₁ Q₂ Q : Ω → ℝ} {ε : ℝ} (hε : 0 < ε) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hQ : ∀ ω, Q ω = a * Q₁ ω + b * Q₂ ω)
    (h₁ : IsMeasureCVaRFeasible P Q₁ ε) (h₂ : IsMeasureCVaRFeasible P Q₂ ε) :
    IsMeasureCVaRFeasible P Q ε := by
  rw [isMeasureCVaRFeasible_iff] at h₁ h₂ ⊢
  obtain ⟨hInt₁, t₁, ht₁⟩ := h₁
  obtain ⟨hInt₂, t₂, ht₂⟩ := h₂
  have hIntQ : Integrable Q P := by
    rw [funext hQ]
    exact (hInt₁.const_mul a).add (hInt₂.const_mul b)
  refine ⟨hIntQ, a * t₁ + b * t₂, ?_⟩
  have hmax₁ : Integrable (fun ω ↦ max (Q₁ ω + t₁) 0) P :=
    (hInt₁.add (integrable_const t₁)).sup (integrable_const 0)
  have hmax₂ : Integrable (fun ω ↦ max (Q₂ ω + t₂) 0) P :=
    (hInt₂.add (integrable_const t₂)).sup (integrable_const 0)
  have hmaxQ : Integrable (fun ω ↦ max (Q ω + (a * t₁ + b * t₂)) 0) P :=
    (hIntQ.add (integrable_const (a * t₁ + b * t₂))).sup (integrable_const 0)
  have hpt : ∀ ω, max (Q ω + (a * t₁ + b * t₂)) 0 ≤
      a * max (Q₁ ω + t₁) 0 + b * max (Q₂ ω + t₂) 0 := fun ω ↦ by
    rw [hQ ω, max_le_iff]
    refine ⟨?_, add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))⟩
    calc a * Q₁ ω + b * Q₂ ω + (a * t₁ + b * t₂)
        = a * (Q₁ ω + t₁) + b * (Q₂ ω + t₂) := by ring
      _ ≤ a * max (Q₁ ω + t₁) 0 + b * max (Q₂ ω + t₂) 0 :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
            (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
  have hint_le : (∫ ω, max (Q ω + (a * t₁ + b * t₂)) 0 ∂P) ≤
      a * (∫ ω, max (Q₁ ω + t₁) 0 ∂P) + b * (∫ ω, max (Q₂ ω + t₂) 0 ∂P) := by
    calc ∫ ω, max (Q ω + (a * t₁ + b * t₂)) 0 ∂P
        ≤ ∫ ω, (a * max (Q₁ ω + t₁) 0 + b * max (Q₂ ω + t₂) 0) ∂P :=
          integral_mono hmaxQ ((hmax₁.const_mul a).add (hmax₂.const_mul b)) hpt
      _ = a * (∫ ω, max (Q₁ ω + t₁) 0 ∂P) + b * (∫ ω, max (Q₂ ω + t₂) 0 ∂P) := by
          rw [integral_add (hmax₁.const_mul a) (hmax₂.const_mul b),
            integral_const_mul, integral_const_mul]
  rw [cvarShiftObj_apply] at ht₁ ht₂ ⊢
  have hmul := mul_le_mul_of_nonneg_left hint_le (inv_pos.mpr hε).le
  have hcomb : ε⁻¹ * (a * (∫ ω, max (Q₁ ω + t₁) 0 ∂P) + b * (∫ ω, max (Q₂ ω + t₂) 0 ∂P)) -
      (a * t₁ + b * t₂) =
      a * (ε⁻¹ * (∫ ω, max (Q₁ ω + t₁) 0 ∂P) - t₁) +
        b * (ε⁻¹ * (∫ ω, max (Q₂ ω + t₂) 0 ∂P) - t₂) := by ring
  linarith [mul_nonpos_of_nonneg_of_nonpos ha ht₁, mul_nonpos_of_nonneg_of_nonpos hb ht₂]

private lemma lipschitz_dotProduct_add_const {k : ℕ} (pNorm : ℝ≥0∞) [Fact (1 ≤ pNorm)]
    (a : Fin k → ℝ) (b : ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K
      (fun ζ : PiLp pNorm (fun _ : Fin k ↦ ℝ) ↦ a ⬝ᵥ WithLp.ofLp ζ + b) := by
  refine ⟨∑ j : Fin k, ‖a j‖₊, LipschitzWith.of_dist_le_mul fun ζ₁ ζ₂ ↦ ?_⟩
  rw [Real.dist_eq, add_sub_add_right_eq_sub, ← dotProduct_sub]
  calc |a ⬝ᵥ (WithLp.ofLp ζ₁ - WithLp.ofLp ζ₂)|
      = |∑ j : Fin k, a j * (WithLp.ofLp ζ₁ j - WithLp.ofLp ζ₂ j)| := rfl
    _ ≤ ∑ j : Fin k, |a j * (WithLp.ofLp ζ₁ j - WithLp.ofLp ζ₂ j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin k, ‖a j‖ * dist (WithLp.ofLp ζ₁ j) (WithLp.ofLp ζ₂ j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [abs_mul, Real.norm_eq_abs, Real.dist_eq]
    _ ≤ ∑ j : Fin k, ‖a j‖ * dist ζ₁ ζ₂ := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact (dist_le_pi_dist (WithLp.ofLp ζ₁) (WithLp.ofLp ζ₂) j).trans
          (PiLp.dist_ofLp_le ζ₁ ζ₂)
    _ = (↑(∑ j : Fin k, ‖a j‖₊) : ℝ) * dist ζ₁ ζ₂ := by
        rw [← Finset.sum_mul, NNReal.coe_sum]
        simp [coe_nnNorm]

/-- Feedback controller specification for **Distributionally Robust Safety and Stability for
Uncertain Systems**: at every state `x ∈ X`, the feedback law `kStar x` belongs to `U`, satisfies
the uncertain CLF chance constraint up to `δ x` across `empiricalWassersteinBall p Ξ ξ r₁`, and
satisfies the uncertain CBF chance constraint across `empiricalWassersteinBall p Ξ ξ r₂` with
probability at least `1 - ε`. -/
@[expose]
def IsDRSafetyStabilityController {n m k N : ℕ} (pNorm p : ℝ≥0∞) [Fact (1 ≤ pNorm)]
    (Ftilde : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (W : Fin k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (αV : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (αh : ℝ → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (U : Set (EuclideanSpace ℝ (Fin (m + 1))))
    (Ξ : Set (PiLp pNorm (fun _ : Fin k ↦ ℝ)))
    (ξ : Fin N → PiLp pNorm (fun _ : Fin k ↦ ℝ))
    (r₁ r₂ ε : ℝ)
    (kStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (m + 1)))
    (δ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x ∈ X, kStar x ∈ U ∧
    (∀ P ∈ empiricalWassersteinBall p Ξ ξ r₁,
      1 - ε ≤ P.real {ζ | uncertainCLC Ftilde W V αV x (kStar x) (WithLp.ofLp ζ) ≤ δ x}) ∧
    (∀ P ∈ empiricalWassersteinBall p Ξ ξ r₂,
      1 - ε ≤ P.real {ζ | 0 ≤ uncertainCBC Ftilde W h αh x (kStar x) (WithLp.ofLp ζ)})

theorem isDRSafetyStabilityController_def {n m k N : ℕ} (pNorm p : ℝ≥0∞) [Fact (1 ≤ pNorm)]
    (Ftilde : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (W : Fin k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (αV : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (αh : ℝ → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (U : Set (EuclideanSpace ℝ (Fin (m + 1))))
    (Ξ : Set (PiLp pNorm (fun _ : Fin k ↦ ℝ)))
    (ξ : Fin N → PiLp pNorm (fun _ : Fin k ↦ ℝ))
    (r₁ r₂ ε : ℝ)
    (kStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (m + 1)))
    (δ : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsDRSafetyStabilityController pNorm p Ftilde W V αV h αh X U Ξ ξ r₁ r₂ ε kStar δ ↔
      ∀ x ∈ X, kStar x ∈ U ∧
        (∀ P ∈ empiricalWassersteinBall p Ξ ξ r₁,
          1 - ε ≤ P.real {ζ | uncertainCLC Ftilde W V αV x (kStar x) (WithLp.ofLp ζ) ≤ δ x}) ∧
        (∀ P ∈ empiricalWassersteinBall p Ξ ξ r₂,
          1 - ε ≤ P.real {ζ | 0 ≤ uncertainCBC Ftilde W h αh x (kStar x) (WithLp.ofLp ζ)}) :=
  Iff.rfl

@[simp, grind =]
theorem isDRSafetyStabilityController_iff {n m k N : ℕ} {pNorm p : ℝ≥0∞} [Fact (1 ≤ pNorm)]
    {Ftilde : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ}
    {W : Fin k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {αV : ℝ → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {αh : ℝ → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {Ξ : Set (PiLp pNorm (fun _ : Fin k ↦ ℝ))}
    {ξ : Fin N → PiLp pNorm (fun _ : Fin k ↦ ℝ)}
    {r₁ r₂ ε : ℝ}
    {kStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (m + 1))}
    {δ : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsDRSafetyStabilityController pNorm p Ftilde W V αV h αh X U Ξ ξ r₁ r₂ ε kStar δ ↔
      ∀ x ∈ X, kStar x ∈ U ∧
        (∀ P ∈ empiricalWassersteinBall p Ξ ξ r₁,
          1 - ε ≤ P.real {ζ | uncertainCLC Ftilde W V αV x (kStar x) (WithLp.ofLp ζ) ≤ δ x}) ∧
        (∀ P ∈ empiricalWassersteinBall p Ξ ξ r₂,
          1 - ε ≤ P.real {ζ | 0 ≤ uncertainCBC Ftilde W h αh x (kStar x) (WithLp.ofLp ζ)}) :=
  Iff.rfl

/-- `EReal` worst-case infimum characterization of
`Papers.arxiv_2210_01341.IsDRSafetyStabilityController`. -/
theorem isDRSafetyStabilityController_iff_le_iInf {n m k N : ℕ} (pNorm p : ℝ≥0∞)
    [Fact (1 ≤ pNorm)]
    (Ftilde : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (W : Fin k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (αV : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (αh : ℝ → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (U : Set (EuclideanSpace ℝ (Fin (m + 1))))
    (Ξ : Set (PiLp pNorm (fun _ : Fin k ↦ ℝ)))
    (ξ : Fin N → PiLp pNorm (fun _ : Fin k ↦ ℝ))
    (r₁ r₂ ε : ℝ)
    (kStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (m + 1)))
    (δ : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsDRSafetyStabilityController pNorm p Ftilde W V αV h αh X U Ξ ξ r₁ r₂ ε kStar δ ↔
      ∀ x ∈ X, kStar x ∈ U ∧
        ((1 - ε : ℝ) : EReal) ≤
          (⨅ P ∈ empiricalWassersteinBall p Ξ ξ r₁,
            (P.real {ζ | uncertainCLC Ftilde W V αV x (kStar x) (WithLp.ofLp ζ) ≤ δ x} :
              EReal)) ∧
        ((1 - ε : ℝ) : EReal) ≤
          (⨅ P ∈ empiricalWassersteinBall p Ξ ξ r₂,
            (P.real {ζ | 0 ≤ uncertainCBC Ftilde W h αh x (kStar x) (WithLp.ofLp ζ)} :
              EReal)) := by
  rw [isDRSafetyStabilityController_iff]
  refine forall₂_congr fun x _ ↦ and_congr_right fun _ ↦ ?_
  simp_rw [le_iInf₂_iff, EReal.coe_le_coe_iff]

/-- Pointwise feasibility predicate at state `x` for the CVaR-approximated CLF-CBF DRCCP:
`uBar ∈ U`, worst-case CVaR feasibility of `CLC(x, uBar, ζ) - δ` over
`empiricalWassersteinBall p Ξ ξ r₁`, and worst-case CVaR feasibility of `-CBC(x, uBar, ζ)` over
`empiricalWassersteinBall p Ξ ξ r₂`. -/
@[expose]
def IsCLFCBFCVaRDRCCPFeasible {n m k N : ℕ} (pNorm p : ℝ≥0∞) [Fact (1 ≤ pNorm)]
    (Ftilde : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (W : Fin k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (αV : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (αh : ℝ → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin (m + 1))))
    (Ξ : Set (PiLp pNorm (fun _ : Fin k ↦ ℝ)))
    (ξ : Fin N → PiLp pNorm (fun _ : Fin k ↦ ℝ))
    (r₁ r₂ ε : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) (δ : ℝ) : Prop :=
  uBar ∈ U ∧
    IsDRCVaRFeasible (empiricalWassersteinBall p Ξ ξ r₁)
      (fun ζ ↦ uncertainCLC Ftilde W V αV x uBar (WithLp.ofLp ζ) - δ) ε ∧
    IsDRCVaRFeasible (empiricalWassersteinBall p Ξ ξ r₂)
      (fun ζ ↦ -uncertainCBC Ftilde W h αh x uBar (WithLp.ofLp ζ)) ε

theorem isCLFCBFCVaRDRCCPFeasible_def {n m k N : ℕ} (pNorm p : ℝ≥0∞) [Fact (1 ≤ pNorm)]
    (Ftilde : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (W : Fin k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (αV : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (αh : ℝ → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin (m + 1))))
    (Ξ : Set (PiLp pNorm (fun _ : Fin k ↦ ℝ)))
    (ξ : Fin N → PiLp pNorm (fun _ : Fin k ↦ ℝ))
    (r₁ r₂ ε : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) (δ : ℝ) :
    IsCLFCBFCVaRDRCCPFeasible pNorm p Ftilde W V αV h αh U Ξ ξ r₁ r₂ ε x uBar δ ↔
      uBar ∈ U ∧
        IsDRCVaRFeasible (empiricalWassersteinBall p Ξ ξ r₁)
          (fun ζ ↦ uncertainCLC Ftilde W V αV x uBar (WithLp.ofLp ζ) - δ) ε ∧
        IsDRCVaRFeasible (empiricalWassersteinBall p Ξ ξ r₂)
          (fun ζ ↦ -uncertainCBC Ftilde W h αh x uBar (WithLp.ofLp ζ)) ε :=
  Iff.rfl

@[simp, grind =]
theorem isCLFCBFCVaRDRCCPFeasible_iff {n m k N : ℕ} {pNorm p : ℝ≥0∞} [Fact (1 ≤ pNorm)]
    {Ftilde : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ}
    {W : Fin k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {αV : ℝ → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {αh : ℝ → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {Ξ : Set (PiLp pNorm (fun _ : Fin k ↦ ℝ))}
    {ξ : Fin N → PiLp pNorm (fun _ : Fin k ↦ ℝ)}
    {r₁ r₂ ε : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {uBar : EuclideanSpace ℝ (Fin (m + 1))} {δ : ℝ} :
    IsCLFCBFCVaRDRCCPFeasible pNorm p Ftilde W V αV h αh U Ξ ξ r₁ r₂ ε x uBar δ ↔
      uBar ∈ U ∧
        IsDRCVaRFeasible (empiricalWassersteinBall p Ξ ξ r₁)
          (fun ζ ↦ uncertainCLC Ftilde W V αV x uBar (WithLp.ofLp ζ) - δ) ε ∧
        IsDRCVaRFeasible (empiricalWassersteinBall p Ξ ξ r₂)
          (fun ζ ↦ -uncertainCBC Ftilde W h αh x uBar (WithLp.ofLp ζ)) ε :=
  Iff.rfl

/-- Minimax Rockafellar–Uryasev `EReal` characterization of
`Papers.arxiv_2210_01341.IsCLFCBFCVaRDRCCPFeasible` for `ε ∈ Set.Ioo 0 1`. -/
theorem isCLFCBFCVaRDRCCPFeasible_iff_iSup_iInf_ereal_le_zero {n m k N : ℕ} (pNorm p : ℝ≥0∞)
    [Fact (1 ≤ pNorm)]
    (Ftilde : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (W : Fin k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (αV : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (αh : ℝ → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin (m + 1))))
    (Ξ : Set (PiLp pNorm (fun _ : Fin k ↦ ℝ)))
    (ξ : Fin N → PiLp pNorm (fun _ : Fin k ↦ ℝ))
    (r₁ r₂ : ℝ) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (x : EuclideanSpace ℝ (Fin n))
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) (δ : ℝ) :
    IsCLFCBFCVaRDRCCPFeasible pNorm p Ftilde W V αV h αh U Ξ ξ r₁ r₂ ε x uBar δ ↔
      uBar ∈ U ∧
        ((∀ P ∈ empiricalWassersteinBall p Ξ ξ r₁,
          Integrable (fun ζ ↦ uncertainCLC Ftilde W V αV x uBar (WithLp.ofLp ζ) - δ) P) ∧
        (⨆ P ∈ empiricalWassersteinBall p Ξ ξ r₁,
          ⨅ t : ℝ, (cvarShiftObj P
            (fun ζ ↦ uncertainCLC Ftilde W V αV x uBar (WithLp.ofLp ζ) - δ) ε t :
            EReal)) ≤ 0) ∧
        ((∀ P ∈ empiricalWassersteinBall p Ξ ξ r₂,
          Integrable (fun ζ ↦ -uncertainCBC Ftilde W h αh x uBar (WithLp.ofLp ζ)) P) ∧
        (⨆ P ∈ empiricalWassersteinBall p Ξ ξ r₂,
          ⨅ t : ℝ, (cvarShiftObj P
            (fun ζ ↦ -uncertainCBC Ftilde W h αh x uBar (WithLp.ofLp ζ)) ε t :
            EReal)) ≤ 0) := by
  rw [isCLFCBFCVaRDRCCPFeasible_iff,
    isDRCVaRFeasible_iff_iSup_iInf_ereal_le_zero
      (fun _ hP ↦ (mem_empiricalWassersteinBall_iff.mp hP).1) hε,
    isDRCVaRFeasible_iff_iSup_iInf_ereal_le_zero
      (fun _ hP ↦ (mem_empiricalWassersteinBall_iff.mp hP).1) hε]

/-- Under the 1-Wasserstein ambiguity ball with `0 < N`, integrability of the bi-affine CLF and CBF
residuals holds automatically, yielding a pure minimax `EReal` characterization of
`Papers.arxiv_2210_01341.IsCLFCBFCVaRDRCCPFeasible`. -/
theorem isCLFCBFCVaRDRCCPFeasible_one_iff_iSup_iInf_ereal_le_zero {n m k N : ℕ} (hN : 0 < N)
    (pNorm : ℝ≥0∞) [Fact (1 ≤ pNorm)]
    (Ftilde : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (W : Fin k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (αV : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (αh : ℝ → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin (m + 1))))
    (Ξ : Set (PiLp pNorm (fun _ : Fin k ↦ ℝ)))
    (ξ : Fin N → PiLp pNorm (fun _ : Fin k ↦ ℝ))
    (r₁ r₂ : ℝ) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (x : EuclideanSpace ℝ (Fin n))
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) (δ : ℝ) :
    IsCLFCBFCVaRDRCCPFeasible pNorm 1 Ftilde W V αV h αh U Ξ ξ r₁ r₂ ε x uBar δ ↔
      uBar ∈ U ∧
        (⨆ P ∈ empiricalWassersteinBall 1 Ξ ξ r₁,
          ⨅ t : ℝ, (cvarShiftObj P
            (fun ζ ↦ uncertainCLC Ftilde W V αV x uBar (WithLp.ofLp ζ) - δ) ε t :
            EReal)) ≤ 0 ∧
        (⨆ P ∈ empiricalWassersteinBall 1 Ξ ξ r₂,
          ⨅ t : ℝ, (cvarShiftObj P
            (fun ζ ↦ -uncertainCBC Ftilde W h αh x uBar (WithLp.ofLp ζ)) ε t :
            EReal)) ≤ 0 := by
  have hInt₁ : ∀ P ∈ empiricalWassersteinBall 1 Ξ ξ r₁,
      Integrable (fun ζ ↦ uncertainCLC Ftilde W V αV x uBar (WithLp.ofLp ζ) - δ) P := by
    obtain ⟨K, hK⟩ := lipschitz_dotProduct_add_const pNorm
      ((kroneckerPertMat V W x)ᵀ *ᵥ WithLp.ofLp uBar)
      (WithLp.ofLp uBar ⬝ᵥ kroneckerNomVec V Ftilde x + (αV (V x) - δ))
    have heq : (fun ζ : PiLp pNorm (fun _ : Fin k ↦ ℝ) ↦
        uncertainCLC Ftilde W V αV x uBar (WithLp.ofLp ζ) - δ) =
        fun ζ ↦ ((kroneckerPertMat V W x)ᵀ *ᵥ WithLp.ofLp uBar) ⬝ᵥ WithLp.ofLp ζ +
          (WithLp.ofLp uBar ⬝ᵥ kroneckerNomVec V Ftilde x + (αV (V x) - δ)) := by
      ext ζ
      rw [uncertainCLC_sub_eq_affineUncertainConstraint,
        affineUncertainConstraint_eq_transpose]
      ring
    intro P hP
    rw [heq]
    exact integrable_of_lipschitzWith_of_mem_empiricalWassersteinBall hN hP hK
  have hInt₂ : ∀ P ∈ empiricalWassersteinBall 1 Ξ ξ r₂,
      Integrable (fun ζ ↦ -uncertainCBC Ftilde W h αh x uBar (WithLp.ofLp ζ)) P := by
    obtain ⟨K, hK⟩ := lipschitz_dotProduct_add_const pNorm
      ((-kroneckerPertMat h W x)ᵀ *ᵥ WithLp.ofLp uBar)
      (WithLp.ofLp uBar ⬝ᵥ (-kroneckerNomVec h Ftilde x) + (-αh (h x)))
    have heq : (fun ζ : PiLp pNorm (fun _ : Fin k ↦ ℝ) ↦
        -uncertainCBC Ftilde W h αh x uBar (WithLp.ofLp ζ)) =
        fun ζ ↦ ((-kroneckerPertMat h W x)ᵀ *ᵥ WithLp.ofLp uBar) ⬝ᵥ WithLp.ofLp ζ +
          (WithLp.ofLp uBar ⬝ᵥ (-kroneckerNomVec h Ftilde x) + (-αh (h x))) := by
      ext ζ
      rw [neg_uncertainCBC_eq_affineUncertainConstraint,
        affineUncertainConstraint_eq_transpose]
      ring
    intro P hP
    rw [heq]
    exact integrable_of_lipschitzWith_of_mem_empiricalWassersteinBall hN hP hK
  rw [isCLFCBFCVaRDRCCPFeasible_iff_iSup_iInf_ereal_le_zero pNorm 1 Ftilde W V αV h αh U Ξ ξ r₁ r₂
    hε x uBar δ]
  exact ⟨fun ⟨hu, ⟨_, hs₁⟩, ⟨_, hs₂⟩⟩ ↦ ⟨hu, hs₁, hs₂⟩,
    fun ⟨hu, hs₁, hs₂⟩ ↦ ⟨hu, ⟨hInt₁, hs₁⟩, ⟨hInt₂, hs₂⟩⟩⟩

/-- Quadratic objective `‖uBar - kBar‖ ^ 2 + lam * δ ^ 2` of the CVaR-approximated CLF-CBF DRCCP. -/
@[expose]
noncomputable def clfCbfCVaRDRCCPObj {m : ℕ} (kBar : EuclideanSpace ℝ (Fin (m + 1))) (lam : ℝ)
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) (δ : ℝ) : ℝ :=
  ‖uBar - kBar‖ ^ 2 + lam * δ ^ 2

theorem clfCbfCVaRDRCCPObj_def {m : ℕ} (kBar : EuclideanSpace ℝ (Fin (m + 1))) (lam : ℝ)
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) (δ : ℝ) :
    clfCbfCVaRDRCCPObj kBar lam uBar δ = ‖uBar - kBar‖ ^ 2 + lam * δ ^ 2 :=
  rfl

@[simp, grind =]
theorem clfCbfCVaRDRCCPObj_apply {m : ℕ} (kBar : EuclideanSpace ℝ (Fin (m + 1))) (lam : ℝ)
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) (δ : ℝ) :
    clfCbfCVaRDRCCPObj kBar lam uBar δ = ‖uBar - kBar‖ ^ 2 + lam * δ ^ 2 :=
  rfl

/-- `Papers.arxiv_2210_01341.clfCbfCVaRDRCCPObj` coincides with
`Papers.arxiv_2210_01341.baselineCLFCBFQPObj`. -/
theorem clfCbfCVaRDRCCPObj_eq_baselineCLFCBFQPObj {m : ℕ} (kBar : EuclideanSpace ℝ (Fin (m + 1)))
    (lam : ℝ) (uBar : EuclideanSpace ℝ (Fin (m + 1))) (δ : ℝ) :
    clfCbfCVaRDRCCPObj kBar lam uBar δ = baselineCLFCBFQPObj kBar lam uBar δ := by
  rw [clfCbfCVaRDRCCPObj_def, baselineCLFCBFQPObj_apply]

/-- Nonnegativity of `Papers.arxiv_2210_01341.clfCbfCVaRDRCCPObj` when `0 ≤ lam`. -/
theorem clfCbfCVaRDRCCPObj_nonneg {m : ℕ} (kBar : EuclideanSpace ℝ (Fin (m + 1))) {lam : ℝ}
    (hlam : 0 ≤ lam) (uBar : EuclideanSpace ℝ (Fin (m + 1))) (δ : ℝ) :
    0 ≤ clfCbfCVaRDRCCPObj kBar lam uBar δ := by
  rw [clfCbfCVaRDRCCPObj_eq_baselineCLFCBFQPObj]
  exact baselineCLFCBFQPObj_nonneg kBar hlam uBar δ

/-- Convexity of `Papers.arxiv_2210_01341.clfCbfCVaRDRCCPObj` on
`EuclideanSpace ℝ (Fin (m + 1)) × ℝ` for `0 ≤ lam`. -/
theorem convexOn_clfCbfCVaRDRCCPObj {m : ℕ} (kBar : EuclideanSpace ℝ (Fin (m + 1))) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ
      (fun ud : EuclideanSpace ℝ (Fin (m + 1)) × ℝ ↦ clfCbfCVaRDRCCPObj kBar lam ud.1 ud.2) := by
  simpa only [clfCbfCVaRDRCCPObj_eq_baselineCLFCBFQPObj] using
    convexOn_baselineCLFCBFQPObj kBar hlam

/-- Convexity of the feasible `(uBar, δ)` set for
`Papers.arxiv_2210_01341.IsCLFCBFCVaRDRCCPFeasible` whenever `U` is convex and `0 < ε`. -/
theorem convex_clfCbfCVaRDRCCPFeasibleSet {n m k N : ℕ} (pNorm p : ℝ≥0∞) [Fact (1 ≤ pNorm)]
    (Ftilde : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (W : Fin k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (αV : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (αh : ℝ → ℝ)
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU : Convex ℝ U)
    (Ξ : Set (PiLp pNorm (fun _ : Fin k ↦ ℝ)))
    (ξ : Fin N → PiLp pNorm (fun _ : Fin k ↦ ℝ))
    (r₁ r₂ : ℝ) {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ {ud : EuclideanSpace ℝ (Fin (m + 1)) × ℝ |
      IsCLFCBFCVaRDRCCPFeasible pNorm p Ftilde W V αV h αh U Ξ ξ r₁ r₂ ε x ud.1 ud.2} := by
  rintro ⟨u₁, δ₁⟩ h₁ ⟨u₂, δ₂⟩ h₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, isCLFCBFCVaRDRCCPFeasible_iff] at h₁ h₂ ⊢
  refine ⟨hU h₁.1 h₂.1 ha hb hab, ?_, ?_⟩
  · rw [isDRCVaRFeasible_iff]
    intro P hP
    have : IsProbabilityMeasure P := (mem_empiricalWassersteinBall_iff.mp hP).1
    refine isMeasureCVaRFeasible_affine_combo hε ha hb (fun ζ ↦ ?_)
      (isDRCVaRFeasible_iff.mp h₁.2.1 P hP) (isDRCVaRFeasible_iff.mp h₂.2.1 P hP)
    change uncertainCLC Ftilde W V αV x (a • u₁ + b • u₂) (WithLp.ofLp ζ) - (a * δ₁ + b * δ₂) = _
    have hof : WithLp.ofLp (a • u₁ + b • u₂) = a • WithLp.ofLp u₁ + b • WithLp.ofLp u₂ := rfl
    rw [uncertainCLC_apply, uncertainCLC_apply, uncertainCLC_apply, hof,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul]
    linear_combination αV (V x) * hab.symm
  · rw [isDRCVaRFeasible_iff]
    intro P hP
    have : IsProbabilityMeasure P := (mem_empiricalWassersteinBall_iff.mp hP).1
    refine isMeasureCVaRFeasible_affine_combo hε ha hb (fun ζ ↦ ?_)
      (isDRCVaRFeasible_iff.mp h₁.2.2 P hP) (isDRCVaRFeasible_iff.mp h₂.2.2 P hP)
    change -uncertainCBC Ftilde W h αh x (a • u₁ + b • u₂) (WithLp.ofLp ζ) = _
    have hof : WithLp.ofLp (a • u₁ + b • u₂) = a • WithLp.ofLp u₁ + b • WithLp.ofLp u₂ := rfl
    rw [uncertainCBC_apply, uncertainCBC_apply, uncertainCBC_apply, hof,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul]
    linear_combination -αh (h x) * hab.symm

/-- Global optimality predicate at state `x` for the CVaR-approximated CLF-CBF DRCCP: `(uBar, δ)`
is feasible for `Papers.arxiv_2210_01341.IsCLFCBFCVaRDRCCPFeasible` and minimizes
`Papers.arxiv_2210_01341.clfCbfCVaRDRCCPObj kBar lam` over all feasible `(uBar', δ')` pairs. -/
@[expose]
def IsCLFCBFCVaRDRCCPOptimal {n m k N : ℕ} (pNorm p : ℝ≥0∞) [Fact (1 ≤ pNorm)]
    (Ftilde : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (W : Fin k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (αV : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (αh : ℝ → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin (m + 1))))
    (kBar : EuclideanSpace ℝ (Fin (m + 1))) (lam : ℝ)
    (Ξ : Set (PiLp pNorm (fun _ : Fin k ↦ ℝ)))
    (ξ : Fin N → PiLp pNorm (fun _ : Fin k ↦ ℝ))
    (r₁ r₂ ε : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) (δ : ℝ) : Prop :=
  IsCLFCBFCVaRDRCCPFeasible pNorm p Ftilde W V αV h αh U Ξ ξ r₁ r₂ ε x uBar δ ∧
    ∀ uBar' δ',
      IsCLFCBFCVaRDRCCPFeasible pNorm p Ftilde W V αV h αh U Ξ ξ r₁ r₂ ε x uBar' δ' →
        clfCbfCVaRDRCCPObj kBar lam uBar δ ≤ clfCbfCVaRDRCCPObj kBar lam uBar' δ'

theorem isCLFCBFCVaRDRCCPOptimal_def {n m k N : ℕ} (pNorm p : ℝ≥0∞) [Fact (1 ≤ pNorm)]
    (Ftilde : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (W : Fin k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (αV : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (αh : ℝ → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin (m + 1))))
    (kBar : EuclideanSpace ℝ (Fin (m + 1))) (lam : ℝ)
    (Ξ : Set (PiLp pNorm (fun _ : Fin k ↦ ℝ)))
    (ξ : Fin N → PiLp pNorm (fun _ : Fin k ↦ ℝ))
    (r₁ r₂ ε : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) (δ : ℝ) :
    IsCLFCBFCVaRDRCCPOptimal pNorm p Ftilde W V αV h αh U kBar lam Ξ ξ r₁ r₂ ε x uBar δ ↔
      IsCLFCBFCVaRDRCCPFeasible pNorm p Ftilde W V αV h αh U Ξ ξ r₁ r₂ ε x uBar δ ∧
        ∀ uBar' δ',
          IsCLFCBFCVaRDRCCPFeasible pNorm p Ftilde W V αV h αh U Ξ ξ r₁ r₂ ε x uBar' δ' →
            clfCbfCVaRDRCCPObj kBar lam uBar δ ≤ clfCbfCVaRDRCCPObj kBar lam uBar' δ' :=
  Iff.rfl

@[simp, grind =]
theorem isCLFCBFCVaRDRCCPOptimal_iff {n m k N : ℕ} {pNorm p : ℝ≥0∞} [Fact (1 ≤ pNorm)]
    {Ftilde : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ}
    {W : Fin k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {αV : ℝ → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {αh : ℝ → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {kBar : EuclideanSpace ℝ (Fin (m + 1))} {lam : ℝ}
    {Ξ : Set (PiLp pNorm (fun _ : Fin k ↦ ℝ))}
    {ξ : Fin N → PiLp pNorm (fun _ : Fin k ↦ ℝ)}
    {r₁ r₂ ε : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {uBar : EuclideanSpace ℝ (Fin (m + 1))} {δ : ℝ} :
    IsCLFCBFCVaRDRCCPOptimal pNorm p Ftilde W V αV h αh U kBar lam Ξ ξ r₁ r₂ ε x uBar δ ↔
      IsCLFCBFCVaRDRCCPFeasible pNorm p Ftilde W V αV h αh U Ξ ξ r₁ r₂ ε x uBar δ ∧
        ∀ uBar' δ',
          IsCLFCBFCVaRDRCCPFeasible pNorm p Ftilde W V αV h αh U Ξ ξ r₁ r₂ ε x uBar' δ' →
            clfCbfCVaRDRCCPObj kBar lam uBar δ ≤ clfCbfCVaRDRCCPObj kBar lam uBar' δ' :=
  Iff.rfl

/-- Extracting pointwise feasibility from
`Papers.arxiv_2210_01341.IsCLFCBFCVaRDRCCPOptimal`. -/
theorem IsCLFCBFCVaRDRCCPOptimal.feasible {n m k N : ℕ} {pNorm p : ℝ≥0∞} [Fact (1 ≤ pNorm)]
    {Ftilde : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ}
    {W : Fin k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {αV : ℝ → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {αh : ℝ → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {kBar : EuclideanSpace ℝ (Fin (m + 1))} {lam : ℝ}
    {Ξ : Set (PiLp pNorm (fun _ : Fin k ↦ ℝ))}
    {ξ : Fin N → PiLp pNorm (fun _ : Fin k ↦ ℝ)}
    {r₁ r₂ ε : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {uBar : EuclideanSpace ℝ (Fin (m + 1))} {δ : ℝ}
    (hopt : IsCLFCBFCVaRDRCCPOptimal pNorm p Ftilde W V αV h αh U kBar lam Ξ ξ r₁ r₂ ε x uBar δ) :
    IsCLFCBFCVaRDRCCPFeasible pNorm p Ftilde W V αV h αh U Ξ ξ r₁ r₂ ε x uBar δ :=
  hopt.1

/-- **Closed-loop CVaR-DRCCP synthesis soundness**: for `ε ∈ Set.Ioo 0 1`, any feedback controller
`kStar` and relaxation profile `δ` that are pointwise feasible for
`Papers.arxiv_2210_01341.IsCLFCBFCVaRDRCCPFeasible` across `X` solve the distributionally robust
safety and stability problem `Papers.arxiv_2210_01341.IsDRSafetyStabilityController`. -/
theorem isDRSafetyStabilityController_of_forall_isCLFCBFCVaRDRCCPFeasible {n m k N : ℕ}
    {pNorm p : ℝ≥0∞} [Fact (1 ≤ pNorm)]
    {Ftilde : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ}
    {W : Fin k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {αV : ℝ → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {αh : ℝ → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {Ξ : Set (PiLp pNorm (fun _ : Fin k ↦ ℝ))}
    {ξ : Fin N → PiLp pNorm (fun _ : Fin k ↦ ℝ)}
    {r₁ r₂ ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {kStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (m + 1))}
    {δ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfeas : ∀ x ∈ X, IsCLFCBFCVaRDRCCPFeasible pNorm p Ftilde W V αV h αh U Ξ ξ r₁ r₂ ε x
      (kStar x) (δ x)) :
    IsDRSafetyStabilityController pNorm p Ftilde W V αV h αh X U Ξ ξ r₁ r₂ ε kStar δ := by
  rw [isDRSafetyStabilityController_iff]
  intro x hx
  obtain ⟨hu, hclc, hcbc⟩ := (isCLFCBFCVaRDRCCPFeasible_iff.mp (hfeas x hx))
  refine ⟨hu, fun P hP ↦ ?_, fun P hP ↦ ?_⟩
  · have hprob := drjcc_real_of_isDRCVaRFeasible
      (fun _ hQ ↦ (mem_empiricalWassersteinBall_iff.mp hQ).1) hε hclc P hP
    have hev : {ζ : PiLp pNorm (fun _ : Fin k ↦ ℝ) |
        uncertainCLC Ftilde W V αV x (kStar x) (WithLp.ofLp ζ) - δ x ≤ 0} =
        {ζ | uncertainCLC Ftilde W V αV x (kStar x) (WithLp.ofLp ζ) ≤ δ x} := by
      ext ζ; exact sub_nonpos
    rwa [hev] at hprob
  · have hprob := drjcc_real_of_isDRCVaRFeasible
      (fun _ hQ ↦ (mem_empiricalWassersteinBall_iff.mp hQ).1) hε hcbc P hP
    have hev : {ζ : PiLp pNorm (fun _ : Fin k ↦ ℝ) |
        -uncertainCBC Ftilde W h αh x (kStar x) (WithLp.ofLp ζ) ≤ 0} =
        {ζ | 0 ≤ uncertainCBC Ftilde W h αh x (kStar x) (WithLp.ofLp ζ)} := by
      ext ζ; exact neg_nonpos
    rwa [hev] at hprob

/-- Pointwise global optimality for the CVaR-approximated CLF-CBF DRCCP across `X` yields a
solution `(kStar, δ)` to the distributionally robust safety and stability synthesis problem
`Papers.arxiv_2210_01341.IsDRSafetyStabilityController`. -/
theorem IsCLFCBFCVaRDRCCPOptimal.isDRSafetyStabilityController {n m k N : ℕ}
    {pNorm p : ℝ≥0∞} [Fact (1 ≤ pNorm)]
    {Ftilde : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ}
    {W : Fin k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {αV : ℝ → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {αh : ℝ → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {kBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (m + 1))} {lam : ℝ}
    {Ξ : Set (PiLp pNorm (fun _ : Fin k ↦ ℝ))}
    {ξ : Fin N → PiLp pNorm (fun _ : Fin k ↦ ℝ)}
    {r₁ r₂ ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {kStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (m + 1))}
    {δ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hopt : ∀ x ∈ X, IsCLFCBFCVaRDRCCPOptimal pNorm p Ftilde W V αV h αh U (kBar x) lam Ξ ξ
      r₁ r₂ ε x (kStar x) (δ x)) :
    IsDRSafetyStabilityController pNorm p Ftilde W V αV h αh X U Ξ ξ r₁ r₂ ε kStar δ :=
  isDRSafetyStabilityController_of_forall_isCLFCBFCVaRDRCCPFeasible hε fun x hx ↦
    (hopt x hx).feasible

/-- Forward invariance of `Papers.arxiv_2210_01341.cbfZeroSuperlevelSet h` along any continuous,
right-differentiable closed-loop trajectory `x` starting in `cbfZeroSuperlevelSet h` at `t₀` whose
feedback law `kStar` satisfies `0 ≤ cbcVal f g h αh (x s) (kStar (x s))` for all `s ∈ Ici t₀`,
proved via `ODE.nonneg_of_hasDerivWithinAt_ge_neg_extendedClassKInf`. -/
theorem mem_cbfZeroSuperlevelSet_of_hasDerivWithinAt {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {αh : ℝ → ℝ}
    {kStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (m + 1))}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    (hαh : ODE.IsExtendedClassKInf αh) (hh : ContDiff ℝ 1 h)
    (hx_cont : ContinuousOn x (Ici t₀))
    (hx₀ : x t₀ ∈ cbfZeroSuperlevelSet h)
    (hderiv : ∀ s ∈ Ici t₀,
      HasDerivWithinAt x (WithLp.toLp 2 (systemMatrix f g (x s) *ᵥ WithLp.ofLp (kStar (x s))))
        (Ici s) s)
    (hcbc : ∀ s ∈ Ici t₀, 0 ≤ cbcVal f g h αh (x s) (kStar (x s))) :
    ∀ t, t₀ ≤ t → x t ∈ cbfZeroSuperlevelSet h := by
  have hy_cont : ContinuousOn (fun t ↦ h (x t)) (Ici t₀) :=
    hh.continuous.comp_continuousOn hx_cont
  have hy₀ : 0 ≤ h (x t₀) := mem_cbfZeroSuperlevelSet_iff.mp hx₀
  have hy_deriv : ∀ s ∈ Ici t₀,
      HasDerivWithinAt (fun t ↦ h (x t))
        (WithLp.ofLp (gradient h (x s)) ⬝ᵥ
          (systemMatrix f g (x s) *ᵥ WithLp.ofLp (kStar (x s))))
        (Ici s) s := by
    intro s hs
    have hdiff : DifferentiableAt ℝ h (x s) := (hh.differentiable one_ne_zero) (x s)
    have hcomp := hdiff.hasGradientAt.hasFDerivAt.comp_hasDerivWithinAt s (hderiv s hs)
    have hinner :
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient h (x s)))
            (WithLp.toLp 2 (systemMatrix f g (x s) *ᵥ WithLp.ofLp (kStar (x s)))) =
          WithLp.ofLp (gradient h (x s)) ⬝ᵥ
            (systemMatrix f g (x s) *ᵥ WithLp.ofLp (kStar (x s))) := by
      rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct_comm]
    simpa only [Function.comp_def, hinner] using hcomp
  have hy_ineq : ∀ s ∈ Ici t₀,
      -αh (h (x s)) ≤
        WithLp.ofLp (gradient h (x s)) ⬝ᵥ
          (systemMatrix f g (x s) *ᵥ WithLp.ofLp (kStar (x s))) := by
    intro s hs
    have hle := hcbc s hs
    rw [cbcVal_apply] at hle
    linarith
  exact ODE.nonneg_of_hasDerivWithinAt_ge_neg_extendedClassKInf
    hαh hy_cont hy₀ hy_deriv hy_ineq

end SafetyStabilityProblem

/-! ## 2. General Multi-Constraint Control Synthesis Program & `Fin 2` CLF-CBF Bridge -/

section GeneralControlSynthesis

/-- Feasibility predicate for the general multi-constraint distributionally robust control synthesis
program: `uBar ∈ U` and each affine uncertain constraint `l : Fin M` is worst-case CVaR-feasible
over `empiricalWassersteinBall p Ξ ξ r` at risk level `ε`. -/
@[expose]
def IsGeneralControlSynthesisFeasible {m k N M : ℕ} (pNorm p : ℝ≥0∞) [Fact (1 ≤ pNorm)]
    (U : Set (EuclideanSpace ℝ (Fin (m + 1))))
    (Ξ : Set (PiLp pNorm (fun _ : Fin k ↦ ℝ)))
    (ξ : Fin N → PiLp pNorm (fun _ : Fin k ↦ ℝ))
    (r ε : ℝ)
    (qVec : Fin M → Fin (m + 1) → ℝ)
    (RMat : Fin M → Matrix (Fin (m + 1)) (Fin k) ℝ)
    (offset : Fin M → ℝ)
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) : Prop :=
  uBar ∈ U ∧ ∀ l : Fin M, IsDRCVaRFeasible (empiricalWassersteinBall p Ξ ξ r)
    (fun ζ ↦ affineUncertainConstraint (qVec l) (RMat l) (offset l) uBar (WithLp.ofLp ζ)) ε

theorem isGeneralControlSynthesisFeasible_def {m k N M : ℕ} (pNorm p : ℝ≥0∞) [Fact (1 ≤ pNorm)]
    (U : Set (EuclideanSpace ℝ (Fin (m + 1))))
    (Ξ : Set (PiLp pNorm (fun _ : Fin k ↦ ℝ)))
    (ξ : Fin N → PiLp pNorm (fun _ : Fin k ↦ ℝ))
    (r ε : ℝ)
    (qVec : Fin M → Fin (m + 1) → ℝ)
    (RMat : Fin M → Matrix (Fin (m + 1)) (Fin k) ℝ)
    (offset : Fin M → ℝ)
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) :
    IsGeneralControlSynthesisFeasible pNorm p U Ξ ξ r ε qVec RMat offset uBar ↔
      uBar ∈ U ∧ ∀ l : Fin M, IsDRCVaRFeasible (empiricalWassersteinBall p Ξ ξ r)
        (fun ζ ↦ affineUncertainConstraint (qVec l) (RMat l) (offset l) uBar (WithLp.ofLp ζ))
        ε :=
  Iff.rfl

@[simp, grind =]
theorem isGeneralControlSynthesisFeasible_iff {m k N M : ℕ} {pNorm p : ℝ≥0∞} [Fact (1 ≤ pNorm)]
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {Ξ : Set (PiLp pNorm (fun _ : Fin k ↦ ℝ))}
    {ξ : Fin N → PiLp pNorm (fun _ : Fin k ↦ ℝ)}
    {r ε : ℝ}
    {qVec : Fin M → Fin (m + 1) → ℝ}
    {RMat : Fin M → Matrix (Fin (m + 1)) (Fin k) ℝ}
    {offset : Fin M → ℝ}
    {uBar : EuclideanSpace ℝ (Fin (m + 1))} :
    IsGeneralControlSynthesisFeasible pNorm p U Ξ ξ r ε qVec RMat offset uBar ↔
      uBar ∈ U ∧ ∀ l : Fin M, IsDRCVaRFeasible (empiricalWassersteinBall p Ξ ξ r)
        (fun ζ ↦ affineUncertainConstraint (qVec l) (RMat l) (offset l) uBar (WithLp.ofLp ζ))
        ε :=
  Iff.rfl

/-- Minimax Rockafellar–Uryasev `EReal` characterization of
`Papers.arxiv_2210_01341.IsGeneralControlSynthesisFeasible` for `ε ∈ Set.Ioo 0 1`. -/
theorem isGeneralControlSynthesisFeasible_iff_iSup_iInf_ereal_le_zero {m k N M : ℕ}
    (pNorm p : ℝ≥0∞) [Fact (1 ≤ pNorm)]
    (U : Set (EuclideanSpace ℝ (Fin (m + 1))))
    (Ξ : Set (PiLp pNorm (fun _ : Fin k ↦ ℝ)))
    (ξ : Fin N → PiLp pNorm (fun _ : Fin k ↦ ℝ))
    (r : ℝ) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (qVec : Fin M → Fin (m + 1) → ℝ)
    (RMat : Fin M → Matrix (Fin (m + 1)) (Fin k) ℝ)
    (offset : Fin M → ℝ)
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) :
    IsGeneralControlSynthesisFeasible pNorm p U Ξ ξ r ε qVec RMat offset uBar ↔
      uBar ∈ U ∧ ∀ l : Fin M,
        (∀ P ∈ empiricalWassersteinBall p Ξ ξ r,
          Integrable (fun ζ ↦
            affineUncertainConstraint (qVec l) (RMat l) (offset l) uBar (WithLp.ofLp ζ)) P) ∧
        (⨆ P ∈ empiricalWassersteinBall p Ξ ξ r,
          ⨅ t : ℝ, (cvarShiftObj P
            (fun ζ ↦
              affineUncertainConstraint (qVec l) (RMat l) (offset l) uBar (WithLp.ofLp ζ))
            ε t : EReal)) ≤ 0 := by
  rw [isGeneralControlSynthesisFeasible_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun l ↦ ?_
  exact isDRCVaRFeasible_iff_iSup_iInf_ereal_le_zero
    (fun _ hP ↦ (mem_empiricalWassersteinBall_iff.mp hP).1) hε

/-- Under the 1-Wasserstein ambiguity ball with `0 < N`, integrability of every affine constraint
holds automatically, giving a pure minimax `EReal` equivalence for
`Papers.arxiv_2210_01341.IsGeneralControlSynthesisFeasible`. -/
theorem isGeneralControlSynthesisFeasible_one_iff_iSup_iInf_ereal_le_zero {m k N M : ℕ}
    (hN : 0 < N) (pNorm : ℝ≥0∞) [Fact (1 ≤ pNorm)]
    (U : Set (EuclideanSpace ℝ (Fin (m + 1))))
    (Ξ : Set (PiLp pNorm (fun _ : Fin k ↦ ℝ)))
    (ξ : Fin N → PiLp pNorm (fun _ : Fin k ↦ ℝ))
    (r : ℝ) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (qVec : Fin M → Fin (m + 1) → ℝ)
    (RMat : Fin M → Matrix (Fin (m + 1)) (Fin k) ℝ)
    (offset : Fin M → ℝ)
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) :
    IsGeneralControlSynthesisFeasible pNorm 1 U Ξ ξ r ε qVec RMat offset uBar ↔
      uBar ∈ U ∧ ∀ l : Fin M,
        (⨆ P ∈ empiricalWassersteinBall 1 Ξ ξ r,
          ⨅ t : ℝ, (cvarShiftObj P
            (fun ζ ↦
              affineUncertainConstraint (qVec l) (RMat l) (offset l) uBar (WithLp.ofLp ζ))
            ε t : EReal)) ≤ 0 := by
  rw [isGeneralControlSynthesisFeasible_iff_iSup_iInf_ereal_le_zero pNorm 1 U Ξ ξ r hε qVec RMat
    offset uBar]
  refine and_congr_right fun _ ↦ forall_congr' fun l ↦ ?_
  have hInt : ∀ P ∈ empiricalWassersteinBall 1 Ξ ξ r,
      Integrable (fun ζ ↦
        affineUncertainConstraint (qVec l) (RMat l) (offset l) uBar (WithLp.ofLp ζ)) P := by
    obtain ⟨K, hK⟩ := lipschitz_dotProduct_add_const pNorm
      ((RMat l)ᵀ *ᵥ WithLp.ofLp uBar) (WithLp.ofLp uBar ⬝ᵥ qVec l + offset l)
    have heq : (fun ζ : PiLp pNorm (fun _ : Fin k ↦ ℝ) ↦
        affineUncertainConstraint (qVec l) (RMat l) (offset l) uBar (WithLp.ofLp ζ)) =
        fun ζ ↦ ((RMat l)ᵀ *ᵥ WithLp.ofLp uBar) ⬝ᵥ WithLp.ofLp ζ +
          (WithLp.ofLp uBar ⬝ᵥ qVec l + offset l) := by
      ext ζ; rw [affineUncertainConstraint_eq_transpose]; ring
    intro P hP
    rw [heq]
    exact integrable_of_lipschitzWith_of_mem_empiricalWassersteinBall hN hP hK
  exact ⟨fun ⟨_, hs⟩ ↦ hs, fun hs ↦ ⟨hInt, hs⟩⟩

/-- Convexity of the feasible set for
`Papers.arxiv_2210_01341.IsGeneralControlSynthesisFeasible` whenever `U` is convex and `0 < ε`. -/
theorem convex_generalControlSynthesisFeasibleSet {m k N M : ℕ} (pNorm p : ℝ≥0∞)
    [Fact (1 ≤ pNorm)]
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU : Convex ℝ U)
    (Ξ : Set (PiLp pNorm (fun _ : Fin k ↦ ℝ)))
    (ξ : Fin N → PiLp pNorm (fun _ : Fin k ↦ ℝ))
    (r : ℝ) {ε : ℝ} (hε : 0 < ε)
    (qVec : Fin M → Fin (m + 1) → ℝ)
    (RMat : Fin M → Matrix (Fin (m + 1)) (Fin k) ℝ)
    (offset : Fin M → ℝ) :
    Convex ℝ {uBar : EuclideanSpace ℝ (Fin (m + 1)) |
      IsGeneralControlSynthesisFeasible pNorm p U Ξ ξ r ε qVec RMat offset uBar} := by
  intro u₁ h₁ u₂ h₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, isGeneralControlSynthesisFeasible_iff] at h₁ h₂ ⊢
  refine ⟨hU h₁.1 h₂.1 ha hb hab, fun l ↦ ?_⟩
  rw [isDRCVaRFeasible_iff]
  intro P hP
  have : IsProbabilityMeasure P := (mem_empiricalWassersteinBall_iff.mp hP).1
  refine isMeasureCVaRFeasible_affine_combo hε ha hb (fun ζ ↦ ?_)
    (isDRCVaRFeasible_iff.mp (h₁.2 l) P hP) (isDRCVaRFeasible_iff.mp (h₂.2 l) P hP)
  have hof : WithLp.ofLp (a • u₁ + b • u₂) = a • WithLp.ofLp u₁ + b • WithLp.ofLp u₂ := rfl
  rw [affineUncertainConstraint_apply, affineUncertainConstraint_apply,
    affineUncertainConstraint_apply, hof, add_dotProduct, smul_dotProduct, smul_dotProduct,
    add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul]
  linear_combination offset l * hab.symm

/-- Quadratic tracking objective `‖uBar - kBar‖ ^ 2` of the general multi-constraint control
synthesis program. -/
@[expose]
noncomputable def generalControlSynthesisObj {m : ℕ}
    (kBar uBar : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  ‖uBar - kBar‖ ^ 2

theorem generalControlSynthesisObj_def {m : ℕ}
    (kBar uBar : EuclideanSpace ℝ (Fin (m + 1))) :
    generalControlSynthesisObj kBar uBar = ‖uBar - kBar‖ ^ 2 :=
  rfl

@[simp, grind =]
theorem generalControlSynthesisObj_apply {m : ℕ}
    (kBar uBar : EuclideanSpace ℝ (Fin (m + 1))) :
    generalControlSynthesisObj kBar uBar = ‖uBar - kBar‖ ^ 2 :=
  rfl

/-- Nonnegativity of `Papers.arxiv_2210_01341.generalControlSynthesisObj`. -/
theorem generalControlSynthesisObj_nonneg {m : ℕ}
    (kBar uBar : EuclideanSpace ℝ (Fin (m + 1))) :
    0 ≤ generalControlSynthesisObj kBar uBar :=
  sq_nonneg _

/-- `Papers.arxiv_2210_01341.generalControlSynthesisObj` vanishes on the diagonal
`uBar = kBar`. -/
@[grind =]
theorem generalControlSynthesisObj_self {m : ℕ} (kBar : EuclideanSpace ℝ (Fin (m + 1))) :
    generalControlSynthesisObj kBar kBar = 0 := by
  simp

/-- Evaluating `Papers.arxiv_2210_01341.clfCbfCVaRDRCCPObj` at zero slack `δ = 0` recovers
`Papers.arxiv_2210_01341.generalControlSynthesisObj`. -/
theorem generalControlSynthesisObj_eq_clfCbfCVaRDRCCPObj_zero {m : ℕ}
    (kBar : EuclideanSpace ℝ (Fin (m + 1))) (lam : ℝ)
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) :
    generalControlSynthesisObj kBar uBar = clfCbfCVaRDRCCPObj kBar lam uBar 0 := by
  simp

/-- Epigraph bridge connecting `Papers.arxiv_2210_01341.socObjectiveIneq` to
`Papers.arxiv_2210_01341.generalControlSynthesisObj`. -/
theorem socObjectiveIneq_iff_generalControlSynthesisObj_le {m : ℕ}
    (kBar uBar : EuclideanSpace ℝ (Fin (m + 1))) (y : ℝ) :
    socObjectiveIneq kBar uBar y ↔ generalControlSynthesisObj kBar uBar ≤ y := by
  rw [socObjectiveIneq_iff_norm_sq_le, generalControlSynthesisObj_def]

/-- Global optimality predicate for the general multi-constraint control synthesis program: `uBar`
is feasible and minimizes `Papers.arxiv_2210_01341.generalControlSynthesisObj kBar` over all
feasible controls. -/
@[expose]
def IsGeneralControlSynthesisOptimal {m k N M : ℕ} (pNorm p : ℝ≥0∞) [Fact (1 ≤ pNorm)]
    (U : Set (EuclideanSpace ℝ (Fin (m + 1))))
    (kBar : EuclideanSpace ℝ (Fin (m + 1)))
    (Ξ : Set (PiLp pNorm (fun _ : Fin k ↦ ℝ)))
    (ξ : Fin N → PiLp pNorm (fun _ : Fin k ↦ ℝ))
    (r ε : ℝ)
    (qVec : Fin M → Fin (m + 1) → ℝ)
    (RMat : Fin M → Matrix (Fin (m + 1)) (Fin k) ℝ)
    (offset : Fin M → ℝ)
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) : Prop :=
  IsGeneralControlSynthesisFeasible pNorm p U Ξ ξ r ε qVec RMat offset uBar ∧
    ∀ uBar', IsGeneralControlSynthesisFeasible pNorm p U Ξ ξ r ε qVec RMat offset uBar' →
      generalControlSynthesisObj kBar uBar ≤ generalControlSynthesisObj kBar uBar'

theorem isGeneralControlSynthesisOptimal_def {m k N M : ℕ} (pNorm p : ℝ≥0∞) [Fact (1 ≤ pNorm)]
    (U : Set (EuclideanSpace ℝ (Fin (m + 1))))
    (kBar : EuclideanSpace ℝ (Fin (m + 1)))
    (Ξ : Set (PiLp pNorm (fun _ : Fin k ↦ ℝ)))
    (ξ : Fin N → PiLp pNorm (fun _ : Fin k ↦ ℝ))
    (r ε : ℝ)
    (qVec : Fin M → Fin (m + 1) → ℝ)
    (RMat : Fin M → Matrix (Fin (m + 1)) (Fin k) ℝ)
    (offset : Fin M → ℝ)
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) :
    IsGeneralControlSynthesisOptimal pNorm p U kBar Ξ ξ r ε qVec RMat offset uBar ↔
      IsGeneralControlSynthesisFeasible pNorm p U Ξ ξ r ε qVec RMat offset uBar ∧
        ∀ uBar', IsGeneralControlSynthesisFeasible pNorm p U Ξ ξ r ε qVec RMat offset uBar' →
          generalControlSynthesisObj kBar uBar ≤ generalControlSynthesisObj kBar uBar' :=
  Iff.rfl

@[simp, grind =]
theorem isGeneralControlSynthesisOptimal_iff {m k N M : ℕ} {pNorm p : ℝ≥0∞} [Fact (1 ≤ pNorm)]
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {kBar : EuclideanSpace ℝ (Fin (m + 1))}
    {Ξ : Set (PiLp pNorm (fun _ : Fin k ↦ ℝ))}
    {ξ : Fin N → PiLp pNorm (fun _ : Fin k ↦ ℝ)}
    {r ε : ℝ}
    {qVec : Fin M → Fin (m + 1) → ℝ}
    {RMat : Fin M → Matrix (Fin (m + 1)) (Fin k) ℝ}
    {offset : Fin M → ℝ}
    {uBar : EuclideanSpace ℝ (Fin (m + 1))} :
    IsGeneralControlSynthesisOptimal pNorm p U kBar Ξ ξ r ε qVec RMat offset uBar ↔
      IsGeneralControlSynthesisFeasible pNorm p U Ξ ξ r ε qVec RMat offset uBar ∧
        ∀ uBar', IsGeneralControlSynthesisFeasible pNorm p U Ξ ξ r ε qVec RMat offset uBar' →
          generalControlSynthesisObj kBar uBar ≤ generalControlSynthesisObj kBar uBar' :=
  Iff.rfl

/-- Whenever the nominal reference control `kBar` is itself feasible, `kBar` is globally optimal
for the general multi-constraint control synthesis program. -/
theorem isGeneralControlSynthesisOptimal_self_of_feasible {m k N M : ℕ} {pNorm p : ℝ≥0∞}
    [Fact (1 ≤ pNorm)]
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {kBar : EuclideanSpace ℝ (Fin (m + 1))}
    {Ξ : Set (PiLp pNorm (fun _ : Fin k ↦ ℝ))}
    {ξ : Fin N → PiLp pNorm (fun _ : Fin k ↦ ℝ)}
    {r ε : ℝ}
    {qVec : Fin M → Fin (m + 1) → ℝ}
    {RMat : Fin M → Matrix (Fin (m + 1)) (Fin k) ℝ}
    {offset : Fin M → ℝ}
    (hfeas : IsGeneralControlSynthesisFeasible pNorm p U Ξ ξ r ε qVec RMat offset kBar) :
    IsGeneralControlSynthesisOptimal pNorm p U kBar Ξ ξ r ε qVec RMat offset kBar :=
  ⟨hfeas, fun uBar' _ ↦ by
    rw [generalControlSynthesisObj_self]
    exact generalControlSynthesisObj_nonneg kBar uBar'⟩

/-- Two-constraint (`M = 2`) nominal Kronecker vector family pairing the CLF coefficient
`Papers.arxiv_2210_01341.kroneckerNomVec V Ftilde x` at index `0` with the negated CBF coefficient
`-Papers.arxiv_2210_01341.kroneckerNomVec h Ftilde x` at index `1`. -/
@[expose]
noncomputable def clfCbfSynthesisQVec {n m : ℕ}
    (Ftilde : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (V h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Fin 2 → Fin (m + 1) → ℝ :=
  fun l ↦ if l = 0 then kroneckerNomVec V Ftilde x else -kroneckerNomVec h Ftilde x

theorem clfCbfSynthesisQVec_def {n m : ℕ}
    (Ftilde : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (V h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    clfCbfSynthesisQVec Ftilde V h x =
      fun l ↦ if l = 0 then kroneckerNomVec V Ftilde x else -kroneckerNomVec h Ftilde x :=
  rfl

@[simp, grind =]
theorem clfCbfSynthesisQVec_zero {n m : ℕ}
    (Ftilde : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (V h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    clfCbfSynthesisQVec Ftilde V h x 0 = kroneckerNomVec V Ftilde x :=
  rfl

@[simp, grind =]
theorem clfCbfSynthesisQVec_one {n m : ℕ}
    (Ftilde : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (V h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    clfCbfSynthesisQVec Ftilde V h x 1 = -kroneckerNomVec h Ftilde x :=
  rfl

/-- Two-constraint (`M = 2`) perturbation Kronecker matrix family pairing the CLF matrix
`Papers.arxiv_2210_01341.kroneckerPertMat V W x` at index `0` with the negated CBF matrix
`-Papers.arxiv_2210_01341.kroneckerPertMat h W x` at index `1`. -/
@[expose]
noncomputable def clfCbfSynthesisRMat {n m k : ℕ}
    (W : Fin k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (V h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Fin 2 → Matrix (Fin (m + 1)) (Fin k) ℝ :=
  fun l ↦ if l = 0 then kroneckerPertMat V W x else -kroneckerPertMat h W x

theorem clfCbfSynthesisRMat_def {n m k : ℕ}
    (W : Fin k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (V h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    clfCbfSynthesisRMat W V h x =
      fun l ↦ if l = 0 then kroneckerPertMat V W x else -kroneckerPertMat h W x :=
  rfl

@[simp, grind =]
theorem clfCbfSynthesisRMat_zero {n m k : ℕ}
    (W : Fin k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (V h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    clfCbfSynthesisRMat W V h x 0 = kroneckerPertMat V W x :=
  rfl

@[simp, grind =]
theorem clfCbfSynthesisRMat_one {n m k : ℕ}
    (W : Fin k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (V h : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    clfCbfSynthesisRMat W V h x 1 = -kroneckerPertMat h W x :=
  rfl

/-- Two-constraint (`M = 2`) scalar offset family pairing the slack-shifted CLF offset
`αV (V x) - δ` at index `0` with the negated CBF offset `-αh (h x)` at index `1`. -/
@[expose]
def clfCbfSynthesisOffset {n : ℕ}
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (αV : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (αh : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (δ : ℝ) : Fin 2 → ℝ :=
  fun l ↦ if l = 0 then αV (V x) - δ else -αh (h x)

theorem clfCbfSynthesisOffset_def {n : ℕ}
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (αV : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (αh : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    clfCbfSynthesisOffset V αV h αh x δ = fun l ↦ if l = 0 then αV (V x) - δ else -αh (h x) :=
  rfl

@[simp, grind =]
theorem clfCbfSynthesisOffset_zero {n : ℕ}
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (αV : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (αh : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    clfCbfSynthesisOffset V αV h αh x δ 0 = αV (V x) - δ :=
  rfl

@[simp, grind =]
theorem clfCbfSynthesisOffset_one {n : ℕ}
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (αV : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (αh : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    clfCbfSynthesisOffset V αV h αh x δ 1 = -αh (h x) :=
  rfl

/-- **Exact `M = 2` CLF-CBF specialization bridge**: under a common Wasserstein radius `r`,
`Papers.arxiv_2210_01341.IsCLFCBFCVaRDRCCPFeasible` is equivalent to
`Papers.arxiv_2210_01341.IsGeneralControlSynthesisFeasible` with `clfCbfSynthesisQVec`,
`clfCbfSynthesisRMat`, and `clfCbfSynthesisOffset`. -/
theorem isCLFCBFCVaRDRCCPFeasible_iff_isGeneralControlSynthesisFeasible {n m k N : ℕ}
    (pNorm p : ℝ≥0∞) [Fact (1 ≤ pNorm)]
    (Ftilde : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (W : Fin k → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin (m + 1)) ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (αV : ℝ → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (αh : ℝ → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin (m + 1))))
    (Ξ : Set (PiLp pNorm (fun _ : Fin k ↦ ℝ)))
    (ξ : Fin N → PiLp pNorm (fun _ : Fin k ↦ ℝ))
    (r ε : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (uBar : EuclideanSpace ℝ (Fin (m + 1))) (δ : ℝ) :
    IsCLFCBFCVaRDRCCPFeasible pNorm p Ftilde W V αV h αh U Ξ ξ r r ε x uBar δ ↔
      IsGeneralControlSynthesisFeasible pNorm p U Ξ ξ r ε
        (clfCbfSynthesisQVec Ftilde V h x)
        (clfCbfSynthesisRMat W V h x)
        (clfCbfSynthesisOffset V αV h αh x δ) uBar := by
  rw [isCLFCBFCVaRDRCCPFeasible_iff, isGeneralControlSynthesisFeasible_iff, Fin.forall_fin_two]
  simp only [clfCbfSynthesisQVec_zero, clfCbfSynthesisQVec_one, clfCbfSynthesisRMat_zero,
    clfCbfSynthesisRMat_one, clfCbfSynthesisOffset_zero, clfCbfSynthesisOffset_one]
  have h0 : (fun ζ : PiLp pNorm (fun _ : Fin k ↦ ℝ) ↦
      affineUncertainConstraint (kroneckerNomVec V Ftilde x) (kroneckerPertMat V W x)
        (αV (V x) - δ) uBar (WithLp.ofLp ζ)) =
      fun ζ ↦ uncertainCLC Ftilde W V αV x uBar (WithLp.ofLp ζ) - δ := by
    ext ζ; exact (uncertainCLC_sub_eq_affineUncertainConstraint Ftilde W V αV x δ uBar _).symm
  have h1 : (fun ζ : PiLp pNorm (fun _ : Fin k ↦ ℝ) ↦
      affineUncertainConstraint (-kroneckerNomVec h Ftilde x)
        (-kroneckerPertMat h W x) (-αh (h x)) uBar (WithLp.ofLp ζ)) =
      fun ζ ↦ -uncertainCBC Ftilde W h αh x uBar (WithLp.ofLp ζ) := by
    ext ζ; exact (neg_uncertainCBC_eq_affineUncertainConstraint Ftilde W h αh x uBar _).symm
  rw [h0, h1]

end GeneralControlSynthesis

/-! ## 3. Concrete `EuclideanSpace ℝ (Fin 2)` Non-Vacuity Witnesses -/

section PlanarWitnesses

private lemma isDRCVaRFeasible_const_nonpos {Ω : Type*} [MeasurableSpace Ω]
    {D : Set (Measure Ω)} (hprob : ∀ P ∈ D, IsProbabilityMeasure P) {c : ℝ} (hc : c ≤ 0)
    {ε : ℝ} :
    IsDRCVaRFeasible D (fun _ ↦ c) ε := by
  rw [isDRCVaRFeasible_iff]
  intro P hP
  have : IsProbabilityMeasure P := hprob P hP
  rw [isMeasureCVaRFeasible_iff]
  refine ⟨integrable_const c, 0, ?_⟩
  rw [cvarShiftObj_apply]
  simp [max_eq_right hc]

/-- Pointwise planar witness: on `EuclideanSpace ℝ (Fin 2)` for the underactuated coupled system
`(Papers.arxiv_2210_01341.planarCoupledDrift, Papers.arxiv_2210_01341.planarSecondInputMat)`
with `Papers.arxiv_2210_01341.planarQuadCLF` and `Papers.arxiv_2210_01341.planarDiskCBF`,
`Papers.arxiv_2210_01341.IsCLFCBFCVaRDRCCPFeasible` admits a feasible `(uBar, δ)` pair over
`Papers.arxiv_2210_01341.augmentedInputSet 1` at every state `x` for any Wasserstein order `p`,
radii `r₁, r₂`, and risk tolerance `ε`. -/
theorem exists_isCLFCBFCVaRDRCCPFeasible_planarWitness {k N : ℕ} (pNorm p : ℝ≥0∞)
    [Fact (1 ≤ pNorm)]
    (Ξ : Set (PiLp pNorm (fun _ : Fin k ↦ ℝ)))
    (ξ : Fin N → PiLp pNorm (fun _ : Fin k ↦ ℝ))
    (r₁ r₂ ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ uBar δ, IsCLFCBFCVaRDRCCPFeasible pNorm p
      (systemMatrix planarCoupledDrift planarSecondInputMat) 0
      planarQuadCLF id planarDiskCBF (fun s ↦ 2 * s)
      (augmentedInputSet 1) Ξ ξ r₁ r₂ ε x uBar δ := by
  obtain ⟨uBar, δ, hbase⟩ := exists_baselineCLFCBFQPFeasible_planarWitness x
  rw [isBaselineCLFCBFQPFeasible_iff] at hbase
  obtain ⟨hu, _, hclc, hcbc⟩ := hbase
  refine ⟨uBar, δ, ?_⟩
  rw [isCLFCBFCVaRDRCCPFeasible_iff]
  have hmat : ∀ ζ : PiLp pNorm (fun _ : Fin k ↦ ℝ),
      uncertainSystemMatrix
        (systemMatrix planarCoupledDrift planarSecondInputMat)
        (0 : Fin k → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) x (WithLp.ofLp ζ) =
      systemMatrix planarCoupledDrift planarSecondInputMat x := fun ζ ↦ by
    rw [uncertainSystemMatrix_def]
    simp
  have hclc_eq : (fun ζ : PiLp pNorm (fun _ : Fin k ↦ ℝ) ↦
      uncertainCLC (systemMatrix planarCoupledDrift planarSecondInputMat) 0
        planarQuadCLF id x uBar (WithLp.ofLp ζ) - δ) =
      fun _ ↦ clcVal planarCoupledDrift planarSecondInputMat
        planarQuadCLF id x uBar - δ := by
    ext ζ
    rw [uncertainCLC_apply, clcVal_apply, hmat ζ]
  have hcbc_eq : (fun ζ : PiLp pNorm (fun _ : Fin k ↦ ℝ) ↦
      -uncertainCBC (systemMatrix planarCoupledDrift planarSecondInputMat) 0
        planarDiskCBF (fun s ↦ 2 * s) x uBar (WithLp.ofLp ζ)) =
      fun _ ↦ -cbcVal planarCoupledDrift planarSecondInputMat
        planarDiskCBF (fun s ↦ 2 * s) x uBar := by
    ext ζ
    rw [uncertainCBC_apply, cbcVal_apply, hmat ζ]
  rw [hclc_eq, hcbc_eq]
  exact ⟨hu,
    isDRCVaRFeasible_const_nonpos
      (fun _ hP ↦ (mem_empiricalWassersteinBall_iff.mp hP).1) (sub_nonpos.mpr hclc),
    isDRCVaRFeasible_const_nonpos
      (fun _ hP ↦ (mem_empiricalWassersteinBall_iff.mp hP).1) (neg_nonpos.mpr hcbc)⟩

/-- Closed-loop planar witness: for `ε ∈ Set.Ioo 0 1`, there exist a global feedback controller
`kStar` and relaxation profile `δ` on `EuclideanSpace ℝ (Fin 2)` satisfying
`Papers.arxiv_2210_01341.IsDRSafetyStabilityController` on `Set.univ` over
`Papers.arxiv_2210_01341.augmentedInputSet 1`. -/
theorem exists_isDRSafetyStabilityController_planarWitness {k N : ℕ} (pNorm p : ℝ≥0∞)
    [Fact (1 ≤ pNorm)]
    (Ξ : Set (PiLp pNorm (fun _ : Fin k ↦ ℝ)))
    (ξ : Fin N → PiLp pNorm (fun _ : Fin k ↦ ℝ))
    (r₁ r₂ : ℝ) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ kStar δ, IsDRSafetyStabilityController pNorm p
      (systemMatrix planarCoupledDrift planarSecondInputMat) 0
      planarQuadCLF id planarDiskCBF (fun s ↦ 2 * s)
      Set.univ (augmentedInputSet 1) Ξ ξ r₁ r₂ ε kStar δ := by
  choose kStar δ hfeas using fun x ↦
    exists_isCLFCBFCVaRDRCCPFeasible_planarWitness pNorm p Ξ ξ r₁ r₂ ε x
  exact ⟨kStar, δ,
    isDRSafetyStabilityController_of_forall_isCLFCBFCVaRDRCCPFeasible hε fun x _ ↦ hfeas x⟩

private lemma hasGradientAt_planarQuadCLF (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt planarQuadCLF x x := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  have hident :
      (fun h : EuclideanSpace ℝ (Fin 2) ↦
          planarQuadCLF (x + h) - planarQuadCLF x - inner ℝ x h) =
        fun h ↦ (1 / 2 : ℝ) * ‖h‖ ^ 2 := by
    ext h
    simp only [planarQuadCLF_apply]
    rw [norm_add_sq_real]
    ring
  rw [hident, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2))
    (mul_pos two_pos hc)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  rw [Real.norm_of_nonneg (by positivity)]
  nlinarith [norm_nonneg h]

private lemma gradient_planarQuadCLF (x : EuclideanSpace ℝ (Fin 2)) :
    gradient planarQuadCLF x = x :=
  (hasGradientAt_planarQuadCLF x).gradient

private lemma gradient_planarDiskCBF (x : EuclideanSpace ℝ (Fin 2)) :
    gradient planarDiskCBF x = -x := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt, map_neg]
  have hV : HasFDerivAt planarQuadCLF
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) x) x :=
    hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_planarQuadCLF x)
  have hsub := (hasFDerivAt_const (1 : ℝ) x).sub hV
  have hfun : ((fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) - planarQuadCLF) = planarDiskCBF :=
    rfl
  rw [zero_sub] at hsub
  rwa [hfun] at hsub

/-- Unconditional joint planar optimality and closed-loop witness: for any `0 ≤ lam` and
`ε ∈ Set.Ioo 0 1`, under the stabilizing nominal controller
`kBar x = augmentedControl (WithLp.toLp 2 ![-x 0 - x 1])`, there exist a globally optimal
feedback controller `kStar` and relaxation profile `δ` on `EuclideanSpace ℝ (Fin 2)` satisfying
`Papers.arxiv_2210_01341.IsCLFCBFCVaRDRCCPOptimal` at every state `x` and solving
`Papers.arxiv_2210_01341.IsDRSafetyStabilityController` on `Set.univ` over
`Papers.arxiv_2210_01341.augmentedInputSet 1`. -/
theorem exists_isCLFCBFCVaRDRCCPOptimal_planarWitness {k N : ℕ} (pNorm p : ℝ≥0∞)
    [Fact (1 ≤ pNorm)]
    (Ξ : Set (PiLp pNorm (fun _ : Fin k ↦ ℝ)))
    (ξ : Fin N → PiLp pNorm (fun _ : Fin k ↦ ℝ))
    (r₁ r₂ : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    let kBar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ augmentedControl (WithLp.toLp 2 ![-x 0 - x 1])
    ∃ kStar δ,
      (∀ x : EuclideanSpace ℝ (Fin 2),
        IsCLFCBFCVaRDRCCPOptimal pNorm p
          (systemMatrix planarCoupledDrift planarSecondInputMat) 0
          planarQuadCLF id planarDiskCBF (fun s ↦ 2 * s)
          (augmentedInputSet 1) (kBar x) lam Ξ ξ r₁ r₂ ε x (kStar x) (δ x)) ∧
      IsDRSafetyStabilityController pNorm p
        (systemMatrix planarCoupledDrift planarSecondInputMat) 0
        planarQuadCLF id planarDiskCBF (fun s ↦ 2 * s)
        Set.univ (augmentedInputSet 1) Ξ ξ r₁ r₂ ε kStar δ := by
  intro kBar
  let δ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
  have hdyn : ∀ x : EuclideanSpace ℝ (Fin 2),
      systemMatrix planarCoupledDrift planarSecondInputMat x *ᵥ WithLp.ofLp (kBar x) =
        -WithLp.ofLp x := by
    intro x
    ext i
    dsimp only [kBar]
    rw [systemMatrix_mulVec_augmentedControl_apply]
    fin_cases i
    · simp [Matrix.mulVec, dotProduct]
    · simp [Matrix.mulVec, dotProduct]
      ring
  have hdot : ∀ x : EuclideanSpace ℝ (Fin 2), WithLp.ofLp x ⬝ᵥ WithLp.ofLp x = ‖x‖ ^ 2 := by
    intro x
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hclc_val : ∀ x : EuclideanSpace ℝ (Fin 2),
      clcVal planarCoupledDrift planarSecondInputMat planarQuadCLF id x (kBar x) =
        -(1 / 2 : ℝ) * ‖x‖ ^ 2 := by
    intro x
    rw [clcVal_apply, gradient_planarQuadCLF, hdyn x, dotProduct_neg, hdot x, id_eq,
      planarQuadCLF_apply]
    ring
  have hcbc_val : ∀ x : EuclideanSpace ℝ (Fin 2),
      cbcVal planarCoupledDrift planarSecondInputMat planarDiskCBF (fun s ↦ 2 * s) x (kBar x) =
        2 := by
    intro x
    have hof_neg : WithLp.ofLp (-x) = -WithLp.ofLp x := rfl
    rw [cbcVal_apply, gradient_planarDiskCBF, hdyn x, hof_neg, neg_dotProduct, dotProduct_neg,
      neg_neg, hdot x, planarDiskCBF_apply]
    ring
  have hmat : ∀ (x : EuclideanSpace ℝ (Fin 2)) (ζ : PiLp pNorm (fun _ : Fin k ↦ ℝ)),
      uncertainSystemMatrix
        (systemMatrix planarCoupledDrift planarSecondInputMat)
        (0 : Fin k → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) x (WithLp.ofLp ζ) =
      systemMatrix planarCoupledDrift planarSecondInputMat x := fun x ζ ↦ by
    rw [uncertainSystemMatrix_def]
    simp
  have hopt : ∀ x : EuclideanSpace ℝ (Fin 2),
      IsCLFCBFCVaRDRCCPOptimal pNorm p
        (systemMatrix planarCoupledDrift planarSecondInputMat) 0
        planarQuadCLF id planarDiskCBF (fun s ↦ 2 * s)
        (augmentedInputSet 1) (kBar x) lam Ξ ξ r₁ r₂ ε x (kBar x) (δ x) := by
    intro x
    have hfeas : IsCLFCBFCVaRDRCCPFeasible pNorm p
        (systemMatrix planarCoupledDrift planarSecondInputMat) 0
        planarQuadCLF id planarDiskCBF (fun s ↦ 2 * s)
        (augmentedInputSet 1) Ξ ξ r₁ r₂ ε x (kBar x) (δ x) := by
      rw [isCLFCBFCVaRDRCCPFeasible_iff]
      have hclc_eq : (fun ζ : PiLp pNorm (fun _ : Fin k ↦ ℝ) ↦
          uncertainCLC (systemMatrix planarCoupledDrift planarSecondInputMat) 0
            planarQuadCLF id x (kBar x) (WithLp.ofLp ζ) - δ x) =
          fun _ ↦ -(1 / 2 : ℝ) * ‖x‖ ^ 2 := by
        ext ζ
        rw [uncertainCLC_apply, hmat x ζ, ← clcVal_apply, hclc_val x]
        simp [δ]
      have hcbc_eq : (fun ζ : PiLp pNorm (fun _ : Fin k ↦ ℝ) ↦
          -uncertainCBC (systemMatrix planarCoupledDrift planarSecondInputMat) 0
            planarDiskCBF (fun s ↦ 2 * s) x (kBar x) (WithLp.ofLp ζ)) =
          fun _ ↦ (-2 : ℝ) := by
        ext ζ
        rw [uncertainCBC_apply, hmat x ζ, ← cbcVal_apply, hcbc_val x]
      rw [hclc_eq, hcbc_eq]
      refine ⟨augmentedControl_mem_augmentedInputSet _, ?_, ?_⟩
      · exact isDRCVaRFeasible_const_nonpos
          (fun _ hP ↦ (mem_empiricalWassersteinBall_iff.mp hP).1)
          (by nlinarith [sq_nonneg ‖x‖])
      · exact isDRCVaRFeasible_const_nonpos
          (fun _ hP ↦ (mem_empiricalWassersteinBall_iff.mp hP).1) (by norm_num)
    refine ⟨hfeas, fun uBar' δ' _ ↦ ?_⟩
    have hzero : clfCbfCVaRDRCCPObj (kBar x) lam (kBar x) (δ x) = 0 := by
      simp [clfCbfCVaRDRCCPObj_apply, δ]
    rw [hzero]
    exact clfCbfCVaRDRCCPObj_nonneg (kBar x) hlam uBar' δ'
  exact ⟨kBar, δ, hopt,
    IsCLFCBFCVaRDRCCPOptimal.isDRSafetyStabilityController hε fun x _ ↦ hopt x⟩

end PlanarWitnesses

end Papers.arxiv_2210_01341
