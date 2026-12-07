module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Wachsmuth, "A topological
   derivative-based algorithm to solve optimal control problems with $L^0(\Omega)$ control
   cost", arXiv:2211.12246 (v7), https://arxiv.org/abs/2211.12246, DOI:
   https://doi.org/10.46298/jnsao-2024-12366. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12246.AlgorithmConvergence

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Binary Control Topological Derivative, `(0, 1)^2` Witness & Error-Estimate Counterexample

Formalizes the binary-control topological derivative from `arXiv:2211.12246v7`, concrete joint
intended-domain and algorithm execution witnesses on $\Omega_0 = (0, 1)^2$, and a 1D counterexample
showing that the literal optimality-defect bound fails when `(A4)` and `(A4')` are omitted.

## Main declarations

- `Papers.arxiv_2211_12246.unitCtrl`, `Papers.arxiv_2211_12246.binaryState`,
  `Papers.arxiv_2211_12246.binaryAdjoint`, `Papers.arxiv_2211_12246.binaryObj`,
  `Papers.arxiv_2211_12246.HasBinaryTopDerivAt`, `Papers.arxiv_2211_12246.binaryTopDeriv`,
  `Papers.arxiv_2211_12246.lem_diff_J_binary`,
  `Papers.arxiv_2211_12246.binary_adjoint_stability`,
  `Papers.arxiv_2211_12246.thm_top_der_binary`,
  `Papers.arxiv_2211_12246.thm_top_der_binary_of_hasSmoothingOperator`: binary-control carriers,
  difference identity, $L^q$ adjoint stability, and almost-everywhere topological derivative.
- `Papers.arxiv_2211_12246.unitSquare`, `Papers.arxiv_2211_12246.boxQuadCost`,
  `Papers.arxiv_2211_12246.joint_intended_domain_witness`,
  `Papers.arxiv_2211_12246.joint_intended_domain_algorithm_witness`,
  `Papers.arxiv_2211_12246.joint_intended_domain_nsc_and_binary_witness`:
  concrete box-constrained problem on $(0, 1)^2$ instantiating `thm_top_der`, `thm_opt_con`,
  `lem_error_est`, `exists_topGradAlgTrace`, `thm_convergence`, their non-strongly-convex
  counterparts, and `thm_top_der_binary` / `binaryTopDeriv_ae_eq`.
- `Papers.arxiv_2211_12246.unitInterval1D`, `Papers.arxiv_2211_12246.absCost`,
  `Papers.arxiv_2211_12246.lem_error_est_counterexample`: 1D counterexample with $g_1(u) = |u|$
  where $\Omega_1$ solves `(1.6)` with $DJ(\Omega_1) \equiv 0$, $DJ(\emptyset)$ fails to exist
  anywhere on $\Omega_1$, $\bar{H}(p_\emptyset) = \bot$ a.e., and
  $J(\emptyset) - J(\Omega_1) = 1 / 2 > 0$.

## Source correspondence

Corresponds to `top.tex` (`arXiv:2211.12246v7`):
- Section 7.2, Theorem 7.1 (`top.tex:1656–1711`): `binaryObj`, `lem_diff_J_binary`,
  `binary_adjoint_stability`, `thm_top_der_binary`, `thm_top_der_binary_of_hasSmoothingOperator`
- Section 7.1.1 (`top.tex:1483–1510`), Algorithm 1 (`top.tex:1336–1365`), Theorem 6.7
  (`top.tex:1398–1407`): `unitSquare`, `boxQuadCost`, `joint_intended_domain_witness`,
  `joint_intended_domain_algorithm_witness`
- Corollary 4.5 (`top.tex:937–954`): `lem_error_est_counterexample`

## Formalization notes

- In Corollary 4.5 (`top.tex:937–954`), omitting `(A4)`/`(A4')` and writing $DJ(B)$ in
  place of $DJ(A)$ permits $DJ(B) \equiv 0$ on the global minimizer $B = \Omega_1$, nonexistence of
  $DJ(A)$ everywhere on $\Omega_1$, and $\bar{H}(p_A) = -\infty$ a.e. while
  $J(A) - J(B) = 1 / 2 > 0$ (`lem_error_est_counterexample`; see `## Formalization Notes` in
  `README.md`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal symmDiff InnerProductSpace

namespace Papers.arxiv_2211_12246

section BinaryDefs

/-- The constant function `1` lies in $L^2(\Omega)$ under `IsFiniteLebesgueSet Ω`. -/
theorem memLp_one_restrict {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω) : MemLp (fun _ ↦ (1 : ℝ)) 2 (volume.restrict Ω) := by
  let _ : IsFiniteMeasure (volume.restrict Ω) := hΩ.isFiniteMeasure_restrict; exact memLp_const 1

/-- Constant unit control $u \equiv 1$ in $L^2(\Omega)$ (`top.tex:1685`, `1689`). -/
def unitCtrl {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (hΩ : IsFiniteLebesgueSet Ω) :
    Lp ℝ 2 (volume.restrict Ω) := (memLp_one_restrict hΩ).toLp (fun _ ↦ (1 : ℝ))

theorem unitCtrl_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (hΩ : IsFiniteLebesgueSet Ω) :
    unitCtrl Ω hΩ = (memLp_one_restrict hΩ).toLp (fun _ ↦ (1 : ℝ)) := by rfl

/-- Almost-everywhere evaluation `unitCtrl Ω hΩ x = 1` on `Ω`. -/
theorem unitCtrl_coeFn {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (hΩ : IsFiniteLebesgueSet Ω) :
    (unitCtrl Ω hΩ : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω] fun _ ↦ (1 : ℝ) :=
  MemLp.coeFn_toLp (memLp_one_restrict hΩ)

/-- Squared $L^2(\Omega)$ norm of `unitCtrl Ω hΩ` equals `volume.real Ω`. -/
theorem norm_sq_unitCtrl {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hΩ : IsFiniteLebesgueSet Ω) : ‖unitCtrl Ω hΩ‖ ^ 2 = volume.real Ω := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hae : (fun x ↦ ⟪(unitCtrl Ω hΩ : _ → ℝ) x, (unitCtrl Ω hΩ : _ → ℝ) x⟫_ℝ)
      =ᵐ[volume.restrict Ω] fun _ ↦ (1 : ℝ) := by
    filter_upwards [unitCtrl_coeFn Ω hΩ] with x hx
    rw [RCLike.inner_apply, conj_trivial, hx, mul_one]
  rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_one, measureReal_def,
    Measure.restrict_apply_univ, ← measureReal_def]

private lemma chiMulCLM_unitCtrl_coeFn {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : NullMeasurableSet A (volume.restrict Ω)) :
    (chiMulCLM (volume.restrict Ω) hA (unitCtrl Ω hΩ) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict Ω] charFun A := by
  filter_upwards [chiMulCLM_coeFn_mul (volume.restrict Ω) hA (unitCtrl Ω hΩ),
    unitCtrl_coeFn Ω hΩ] with x hchi hu; rw [hchi, hu, mul_one]

variable {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (hΩ : IsFiniteLebesgueSet Ω)
  {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y) (yd : Y) (β : EuclideanSpace ℝ (Fin d) → ℝ)

/-- Binary-control state $y_A := S(\chi_A \cdot 1)$ (`top.tex:1680`, `1689`). -/
def binaryState (A : Set (EuclideanSpace ℝ (Fin d)))
    (hA : NullMeasurableSet A (volume.restrict Ω)) : Y := stateOf Ω S A hA (unitCtrl Ω hΩ)

theorem binaryState_def (A : Set (EuclideanSpace ℝ (Fin d)))
    (hA : NullMeasurableSet A (volume.restrict Ω)) :
    binaryState Ω hΩ S A hA = S (chiMulCLM (volume.restrict Ω) hA (unitCtrl Ω hΩ)) := by
  unfold binaryState; exact stateOf_def Ω S A hA (unitCtrl Ω hΩ)

/-- Binary-control adjoint state $p_A := S^*(y_A - y_d)$ (`top.tex:1698`, `1708`). -/
def binaryAdjoint [CompleteSpace Y] (A : Set (EuclideanSpace ℝ (Fin d)))
    (hA : NullMeasurableSet A (volume.restrict Ω)) : Lp ℝ 2 (volume.restrict Ω) :=
  adjointOf Ω S yd A hA (unitCtrl Ω hΩ)

theorem binaryAdjoint_def [CompleteSpace Y] (A : Set (EuclideanSpace ℝ (Fin d)))
    (hA : NullMeasurableSet A (volume.restrict Ω)) :
    binaryAdjoint Ω hΩ S yd A hA = S.adjoint (binaryState Ω hΩ S A hA - yd) := by
  unfold binaryAdjoint; rw [adjointOf_def, binaryState_def, stateOf_def]

/-- Binary-control objective $J_{\mathrm{bin}}(A) := \frac{1}{2}\|y_A - y_d\|_Y^2 + \int_A \beta$
(`top.tex:1676`, `1689`). -/
def binaryObj (A : Set (EuclideanSpace ℝ (Fin d)))
    (hA : NullMeasurableSet A (volume.restrict Ω)) : ℝ :=
  (1 / 2 : ℝ) * ‖binaryState Ω hΩ S A hA - yd‖ ^ 2 + ∫ x in A, β x ∂(volume.restrict Ω)

theorem binaryObj_def (A : Set (EuclideanSpace ℝ (Fin d)))
    (hA : NullMeasurableSet A (volume.restrict Ω)) :
    binaryObj Ω hΩ S yd β A hA =
      (1 / 2 : ℝ) * ‖binaryState Ω hΩ S A hA - yd‖ ^ 2 +
        ∫ x in A, β x ∂(volume.restrict Ω) := by rfl

/-- Bridge to `controlObj` (`top.tex:1676`, `1707`): $g \equiv 0$ and $u \equiv 1$ yield
`binaryObj`. -/
theorem binaryObj_eq_controlObj_zero_unitCtrl (A : Set (EuclideanSpace ℝ (Fin d)))
    (hA : NullMeasurableSet A (volume.restrict Ω)) :
    (binaryObj Ω hΩ S yd β A hA : EReal) = controlObj Ω S yd 0 β A hA (unitCtrl Ω hΩ) ∧
      binaryObj Ω hΩ S yd β A hA = (controlObj Ω S yd 0 β A hA (unitCtrl Ω hΩ)).toReal := by
  have hcost : costIntegral (volume.restrict Ω) 0 (unitCtrl Ω hΩ) = 0 := by simp [costIntegral_def]
  have heq : (binaryObj Ω hΩ S yd β A hA : EReal) = controlObj Ω S yd 0 β A hA (unitCtrl Ω hΩ) := by
    rw [controlObj_def, hcost, add_zero, binaryObj_def, binaryState_def]
  exact ⟨heq, by rw [← heq, EReal.toReal_coe]⟩

/-- Topological difference quotient for the binary control problem (`top.tex:1693`). -/
def binaryTopDerivQuotient (B : Set (EuclideanSpace ℝ (Fin d)))
    (hB : NullMeasurableSet B (volume.restrict Ω)) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) : ℝ :=
  (binaryObj Ω hΩ S yd β (topPerturb B x r) (nullMeasurableSet_topPerturb hB x r) -
    binaryObj Ω hΩ S yd β B hB) / volume.real (Metric.ball x r)

theorem binaryTopDerivQuotient_def (B : Set (EuclideanSpace ℝ (Fin d)))
    (hB : NullMeasurableSet B (volume.restrict Ω)) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    binaryTopDerivQuotient Ω hΩ S yd β B hB x r =
      (binaryObj Ω hΩ S yd β (topPerturb B x r) (nullMeasurableSet_topPerturb hB x r) -
        binaryObj Ω hΩ S yd β B hB) / volume.real (Metric.ball x r) := by rfl

/-- Predicate stating that `binaryObj` has topological derivative `v` at `(B, x)`. -/
def HasBinaryTopDerivAt (B : Set (EuclideanSpace ℝ (Fin d)))
    (hB : NullMeasurableSet B (volume.restrict Ω)) (x : EuclideanSpace ℝ (Fin d)) (v : ℝ) : Prop :=
  Tendsto (binaryTopDerivQuotient Ω hΩ S yd β B hB x) (𝓝[>] 0) (𝓝 v)

/-- Binary-control topological derivative $DJ_{\mathrm{bin}}(B)(x)$ (`top.tex:1698`). -/
def binaryTopDeriv (B : Set (EuclideanSpace ℝ (Fin d)))
    (hB : NullMeasurableSet B (volume.restrict Ω)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (binaryTopDerivQuotient Ω hΩ S yd β B hB x)

theorem binaryTopDeriv_def (B : Set (EuclideanSpace ℝ (Fin d)))
    (hB : NullMeasurableSet B (volume.restrict Ω)) (x : EuclideanSpace ℝ (Fin d)) :
    binaryTopDeriv Ω hΩ S yd β B hB x =
      limUnder (𝓝[>] (0 : ℝ)) (binaryTopDerivQuotient Ω hΩ S yd β B hB x) := by rfl

end BinaryDefs

section BinaryBasic

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {hΩ : IsFiniteLebesgueSet Ω}
  {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y} {β : EuclideanSpace ℝ (Fin d) → ℝ}
  {B : Set (EuclideanSpace ℝ (Fin d))} {hB : NullMeasurableSet B (volume.restrict Ω)}
  {x : EuclideanSpace ℝ (Fin d)} {v : ℝ}

@[simp, grind =]
theorem hasBinaryTopDerivAt_iff : HasBinaryTopDerivAt Ω hΩ S yd β B hB x v ↔
    Tendsto (binaryTopDerivQuotient Ω hΩ S yd β B hB x) (𝓝[>] 0) (𝓝 v) := Iff.rfl

/-- If `HasBinaryTopDerivAt` holds with value `v`, then `binaryTopDeriv` equals `v`. -/
theorem HasBinaryTopDerivAt.binaryTopDeriv_eq (h : HasBinaryTopDerivAt Ω hΩ S yd β B hB x v) :
    binaryTopDeriv Ω hΩ S yd β B hB x = v := h.limUnder_eq

private def unitIndicatorCost (u : ℝ) : EReal := ((|u - 1| : ℝ) : EReal) * ⊤

private lemma binaryObj_eq_valueFunc_unitIndicator (hΩ : IsFiniteLebesgueSet Ω)
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : NullMeasurableSet A (volume.restrict Ω)) :
    valueFunc Ω S yd unitIndicatorCost β A hA = binaryObj Ω hΩ S yd β A hA := by
  let μ := volume.restrict Ω; let u1 := unitCtrl Ω hΩ
  have hu1_cost : costIntegral μ unitIndicatorCost u1 = 0 := by
    rw [costIntegral_eq_lintegral_of_ae_eq unitIndicatorCost (unitCtrl_coeFn Ω hΩ).symm]
    simp [unitIndicatorCost]
  have hu1_obj : controlObj Ω S yd unitIndicatorCost β A hA u1 =
      (binaryObj Ω hΩ S yd β A hA : EReal) := by
    rw [controlObj_def, hu1_cost, add_zero, binaryObj_def, binaryState_def]
  have hmin : ∀ u : Lp ℝ 2 μ, controlObj Ω S yd unitIndicatorCost β A hA u1 ≤
      controlObj Ω S yd unitIndicatorCost β A hA u := fun u ↦ by
    by_cases heq : u = u1
    · rw [heq]
    · have hnot : ¬ (∀ᵐ y ∂μ, (u : _ → ℝ) y = 1) := fun hone ↦
        heq (Lp.ext (EventuallyEq.trans hone (unitCtrl_coeFn Ω hΩ).symm))
      have hmeas_ne : μ {y | (u : _ → ℝ) y ≠ 1} ≠ 0 := by rwa [ae_iff] at hnot
      have hmeas_set : NullMeasurableSet {y | (u : _ → ℝ) y ≠ 1} μ :=
        (Lp.aestronglyMeasurable u).aemeasurable.nullMeasurable
          (measurableSet_singleton (1 : ℝ)).compl
      have hge : ⊤ * μ {y | (u : _ → ℝ) y ≠ 1} ≤
          ∫⁻ y, (unitIndicatorCost (u y)).toENNReal ∂μ := by
        rw [← lintegral_indicator_const₀ hmeas_set ⊤]; refine lintegral_mono fun y ↦ ?_
        by_cases hy : (u : _ → ℝ) y = 1
        · simp [hy]
        · rw [indicator_of_mem (show y ∈ {z | (u : _ → ℝ) z ≠ 1} from hy),
            show unitIndicatorCost (u y) = ⊤ from
              EReal.coe_mul_top_of_pos (abs_pos.mpr (sub_ne_zero.mpr hy)), EReal.toENNReal_top]
      rw [ENNReal.top_mul hmeas_ne, top_le_iff] at hge
      rw [hu1_obj, controlObj_def, costIntegral_def, hge, EReal.coe_ennreal_top, EReal.coe_add_top]
      exact le_top
  rw [valueFunc_def, (le_antisymm (iInf_le _ u1) (le_iInf hmin)).trans hu1_obj, EReal.toReal_coe]

end BinaryBasic

section BinaryTheorems

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private lemma adjointOf_sub_eq (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y) (yd : Y)
    {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hA : NullMeasurableSet A (volume.restrict Ω)) (hB : NullMeasurableSet B (volume.restrict Ω))
    (u : Lp ℝ 2 (volume.restrict Ω)) : adjointOf Ω S yd A hA u - adjointOf Ω S yd B hB u =
      S.adjoint (S (chiMulCLM (volume.restrict Ω) hA u - chiMulCLM (volume.restrict Ω) hB u)) := by
  rw [adjointOf_def, adjointOf_def, ← S.adjoint.map_sub]; congr 1
  rw [stateOf_def, stateOf_def, sub_sub_sub_cancel_right, ← S.map_sub]

/-- **Binary value difference identity** (`top.tex:1705`):
$J_{\mathrm{bin}}(A) - J_{\mathrm{bin}}(B) + \frac{1}{2}\|y_B - y_A\|_Y^2 =
\int_\Omega (\chi_A - \chi_B)(\beta + p_A)\,dx$. -/
theorem lem_diff_J_binary (Ω : Set (EuclideanSpace ℝ (Fin d))) (hΩ : IsFiniteLebesgueSet Ω)
    (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y) (yd : Y)
    {β : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : Integrable β (volume.restrict Ω))
    {A B : Set (EuclideanSpace ℝ (Fin d))} (hA : NullMeasurableSet A (volume.restrict Ω))
    (hB : NullMeasurableSet B (volume.restrict Ω)) :
    binaryObj Ω hΩ S yd β A hA - binaryObj Ω hΩ S yd β B hB +
        (1 / 2 : ℝ) * ‖binaryState Ω hΩ S B hB - binaryState Ω hΩ S A hA‖ ^ 2 =
      ∫ x, (charFun A x - charFun B x) *
        (β x + binaryAdjoint Ω hΩ S yd A hA x) ∂(volume.restrict Ω) := by
  let μ := volume.restrict Ω; let _ : IsFiniteMeasure μ := hΩ.isFiniteMeasure_restrict
  let u1 := unitCtrl Ω hΩ; let pA := binaryAdjoint Ω hΩ S yd A hA
  have hinner : -⟪pA, chiMulCLM μ hB u1 - chiMulCLM μ hA u1⟫_ℝ =
      ∫ x, (charFun A x - charFun B x) * pA x ∂μ := by
    rw [inner_chiMulCLM_sub μ hA hB pA u1 u1, ← integral_neg]; refine integral_congr_ae ?_
    filter_upwards [unitCtrl_coeFn Ω hΩ] with x hu
    change -(pA x * (charFun B x * u1 x - charFun A x * u1 x)) = _
    rw [show u1 x = 1 from hu]; ring
  have hi_diff : ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ}, Integrable f μ →
      Integrable (fun x ↦ (charFun A x - charFun B x) * f x) μ := fun hf ↦
    ((hf.indicator₀ hA).sub (hf.indicator₀ hB)).congr <| Eventually.of_forall fun x ↦ by
      by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]
  have hsplit : binaryObj Ω hΩ S yd β A hA - binaryObj Ω hΩ S yd β B hB +
      (1 / 2 : ℝ) * ‖binaryState Ω hΩ S B hB - binaryState Ω hΩ S A hA‖ ^ 2 =
      (∫ x in A, β x ∂μ - ∫ x in B, β x ∂μ) + (-⟪pA, chiMulCLM μ hB u1 - chiMulCLM μ hA u1⟫_ℝ) := by
    rw [binaryObj_def, binaryObj_def]; dsimp only [pA]
    change (1 / 2 : ℝ) * ‖stateOf Ω S A hA u1 - yd‖ ^ 2 + ∫ x in A, β x ∂μ -
        ((1 / 2 : ℝ) * ‖stateOf Ω S B hB u1 - yd‖ ^ 2 + ∫ x in B, β x ∂μ) +
        (1 / 2 : ℝ) * ‖stateOf Ω S B hB u1 - stateOf Ω S A hA u1‖ ^ 2 =
      (∫ x in A, β x ∂μ - ∫ x in B, β x ∂μ) +
        (-⟪adjointOf Ω S yd A hA u1, chiMulCLM μ hB u1 - chiMulCLM μ hA u1⟫_ℝ)
    linarith [half_norm_sq_state_sub S yd hA hB u1 u1]
  rw [hsplit, setIntegral_sub_eq_integral_diffChar hA hB hβ, hinner,
    ← integral_add (hi_diff hβ) (hi_diff ((Lp.memLp pA).integrable one_le_two))]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)

/-- **Binary adjoint $L^q$ stability** (`top.tex:1708`): whenever $S^* S$ lifts to
$T \in \mathcal{L}(L^2(\Omega), L^q(\Omega))$,
$\|p_A - p_B\|_{L^q(\Omega)} \le \|T\| \, |\Omega \cap (A \triangle B)|^{1/2}$. -/
theorem binary_adjoint_stability (Ω : Set (EuclideanSpace ℝ (Fin d))) (hΩ : IsFiniteLebesgueSet Ω)
    (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y) (yd : Y) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (T : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ q (volume.restrict Ω))
    (hT : ∀ u : Lp ℝ 2 (volume.restrict Ω),
      (T u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω]
        (S.adjoint (S u) : EuclideanSpace ℝ (Fin d) → ℝ))
    {A B : Set (EuclideanSpace ℝ (Fin d))} (hA : NullMeasurableSet A (volume.restrict Ω))
    (hB : NullMeasurableSet B (volume.restrict Ω)) :
    (eLpNorm (binaryAdjoint Ω hΩ S yd A hA - binaryAdjoint Ω hΩ S yd B hB :
        EuclideanSpace ℝ (Fin d) → ℝ) q (volume.restrict Ω)).toReal ≤
      ‖T‖ * ((volume.restrict Ω).real (A ∆ B)) ^ (1 / 2 : ℝ) := by
  let μ := volume.restrict Ω
  let w : Lp ℝ 2 μ := chiMulCLM μ hA (unitCtrl Ω hΩ) - chiMulCLM μ hB (unitCtrl Ω hΩ)
  have hw_ae : (w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ] fun x ↦ charFun A x - charFun B x := by
    filter_upwards [Lp.coeFn_sub (chiMulCLM μ hA (unitCtrl Ω hΩ)) (chiMulCLM μ hB (unitCtrl Ω hΩ)),
      chiMulCLM_unitCtrl_coeFn hΩ hA, chiMulCLM_unitCtrl_coeFn hΩ hB] with x hsub hAw hBw
    rw [hsub, Pi.sub_apply, hAw, hBw]
  have hw_norm : ‖w‖ = (μ.real (A ∆ B)) ^ (1 / 2 : ℝ) := by
    rw [Lp.norm_def, eLpNorm_congr_ae hw_ae,
      toReal_eLpNorm_charFun_sub_eq μ hA hB (by norm_num) (by norm_num)]; norm_num
  have hadj : binaryAdjoint Ω hΩ S yd A hA - binaryAdjoint Ω hΩ S yd B hB = S.adjoint (S w) :=
    adjointOf_sub_eq S yd hA hB (unitCtrl Ω hΩ)
  have hae : (binaryAdjoint Ω hΩ S yd A hA - binaryAdjoint Ω hΩ S yd B hB :
      EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ] ⇑(T w) := by
    filter_upwards [Lp.coeFn_sub (binaryAdjoint Ω hΩ S yd A hA) (binaryAdjoint Ω hΩ S yd B hB),
      hT w] with x hsub hTw
    have hx : (binaryAdjoint Ω hΩ S yd A hA - binaryAdjoint Ω hΩ S yd B hB : Lp ℝ 2 μ) x =
        S.adjoint (S w) x := congrArg (fun f : Lp ℝ 2 μ ↦ f x) hadj
    change binaryAdjoint Ω hΩ S yd A hA x - binaryAdjoint Ω hΩ S yd B hB x = _
    rw [← Pi.sub_apply (⇑(binaryAdjoint Ω hΩ S yd A hA)) (⇑(binaryAdjoint Ω hΩ S yd B hB)),
      ← hsub, hx, ← hTw]
  calc (eLpNorm (binaryAdjoint Ω hΩ S yd A hA - binaryAdjoint Ω hΩ S yd B hB :
        EuclideanSpace ℝ (Fin d) → ℝ) q μ).toReal
      = ‖T w‖ := (congrArg ENNReal.toReal (eLpNorm_congr_ae hae)).trans (Lp.norm_def _).symm
    _ ≤ ‖T‖ * ‖w‖ := T.le_opNorm w
    _ = ‖T‖ * (μ.real (A ∆ B)) ^ (1 / 2 : ℝ) := by rw [hw_norm]

/-- **Topological derivative of the binary control value function** (`top.tex:1692–1701`):
under `(A1)`, $d \ge 1$, `(A6)`, and $S^* S \in \mathcal{L}(L^2(\Omega), L^q(\Omega))$ for
$2 < q \le \infty$, for almost every $x \in \Omega$ the binary topological derivative exists and
equals $\sigma(B, x)(\beta(x) + p_B(x))$. -/
theorem thm_top_der_binary [NeZero d] (hΩ : IsFiniteLebesgueSet Ω)
    (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y) (yd : Y)
    {β : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : Integrable β (volume.restrict Ω))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 < q)
    (T : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ q (volume.restrict Ω))
    (hT : ∀ u : Lp ℝ 2 (volume.restrict Ω),
      (T u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω]
        (S.adjoint (S u) : EuclideanSpace ℝ (Fin d) → ℝ))
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : NullMeasurableSet B (volume.restrict Ω)) :
    ∀ᵐ x ∂(volume.restrict Ω), HasBinaryTopDerivAt Ω hΩ S yd β B hB x
      (topSign B x * (β x + binaryAdjoint Ω hΩ S yd B hB x)) := by
  let μ := volume.restrict Ω; let _ : IsFiniteMeasure μ := hΩ.isFiniteMeasure_restrict
  let pB := binaryAdjoint Ω hΩ S yd B hB
  have hf_int : Integrable (fun x ↦ β x + pB x) μ := hβ.add ((Lp.memLp pB).integrable one_le_two)
  let ν : ℝ := (1 / 2 : ℝ) - (q⁻¹).toReal
  have hν_pos : 0 < ν := by
    dsimp only [ν]; rcases eq_or_ne q ⊤ with rfl | _
    · simp
    · have hlt := (ENNReal.toReal_lt_toReal (ENNReal.inv_ne_top.mpr (zero_lt_two.trans hq).ne')
        (by simp : (2 : ℝ≥0∞)⁻¹ ≠ ⊤)).mpr (ENNReal.inv_lt_inv.mpr hq)
      have h2 : ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 2 := by simp [one_div]
      linarith
  have hexp : ∀ (A : Set (EuclideanSpace ℝ (Fin d))) (hA : NullMeasurableSet A μ),
      |valueFunc Ω S yd unitIndicatorCost β A hA - valueFunc Ω S yd unitIndicatorCost β B hB -
          ∫ y, (charFun A y - charFun B y) * (β y + pB y) ∂μ| ≤
        ((1 / 2 : ℝ) * ‖T‖) * (μ.real (A ∆ B)) ^ (1 + ν) := fun A hA ↦ by
    rw [binaryObj_eq_valueFunc_unitIndicator hΩ, binaryObj_eq_valueFunc_unitIndicator hΩ]
    let pA := binaryAdjoint Ω hΩ S yd A hA
    let w : Lp ℝ 2 μ := chiMulCLM μ hA (unitCtrl Ω hΩ) - chiMulCLM μ hB (unitCtrl Ω hΩ)
    have hdiff_B := lem_diff_J_binary Ω hΩ S yd hβ hB hA
    have hadj : pA - pB = S.adjoint (S w) := adjointOf_sub_eq S yd hA hB (unitCtrl Ω hΩ)
    have hy_norm : ‖binaryState Ω hΩ S A hA - binaryState Ω hΩ S B hB‖ ^ 2 =
        ∫ x, (charFun A x - charFun B x) * (pA x - pB x) ∂μ := by
      have h1 : ‖binaryState Ω hΩ S A hA - binaryState Ω hΩ S B hB‖ ^ 2 = ⟪S w, S w⟫_ℝ := by
        rw [← real_inner_self_eq_norm_sq, binaryState_def, binaryState_def, ← S.map_sub]
      have h2 := (ContinuousLinearMap.adjoint_inner_left S w (S w)).symm.trans
        (congrArg (⟪·, w⟫_ℝ) hadj.symm)
      rw [h1, h2, L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub pA pB, Lp.coeFn_sub (chiMulCLM μ hA (unitCtrl Ω hΩ))
        (chiMulCLM μ hB (unitCtrl Ω hΩ)), chiMulCLM_unitCtrl_coeFn hΩ hA,
        chiMulCLM_unitCtrl_coeFn hΩ hB] with x hp hw hAw hBw
      change ⟪(pA - pB : Lp ℝ 2 μ) x, w x⟫_ℝ = _
      rw [RCLike.inner_apply, conj_trivial, hp, hw, Pi.sub_apply, Pi.sub_apply, hAw, hBw]
    have hBA_neg : ∫ x, (charFun B x - charFun A x) * (β x + pB x) ∂μ =
        - ∫ x, (charFun A x - charFun B x) * (β x + pB x) ∂μ := by
      rw [← integral_neg]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    have hid_rem : binaryObj Ω hΩ S yd β A hA - binaryObj Ω hΩ S yd β B hB -
        ∫ x, (charFun A x - charFun B x) * (β x + pB x) ∂μ =
        (1 / 2 : ℝ) * ∫ x, (charFun A x - charFun B x) * (pA x - pB x) ∂μ := by
      dsimp only [pB, μ] at hdiff_B hy_norm hBA_neg ⊢; linarith
    have hae_Tw : (T w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ] fun x ↦ pA x - pB x := by
      filter_upwards [hT w, Lp.coeFn_sub pA pB] with x hTw hsub
      rw [hTw, ← congrArg (fun f : Lp ℝ 2 μ ↦ f x) hadj, hsub, Pi.sub_apply]
    have hq2_div : q * 2 / 2 = q := ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)
    have hq2_ge : (2 : ℝ≥0∞) ≤ q * 2 :=
      (one_mul (2 : ℝ≥0∞)).symm.trans_le (mul_le_mul_of_nonneg_right (Fact.out : 1 ≤ q) zero_le_two)
    have hhold := integral_diffChar_sub_barH_le hΩ hA hB hq2_ge
      (hq2_div.symm ▸ (Lp.memLp (T w)).ae_eq hae_Tw)
    have hinv_eq : 2 * ((q * 2)⁻¹).toReal = (q⁻¹).toReal := by
      rw [ENNReal.mul_inv (Or.inr (by norm_num)) (Or.inr (by norm_num)), ENNReal.toReal_mul]
      have h2 : ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 2 := by simp [one_div]
      rw [h2]; ring
    rw [hq2_div, hinv_eq] at hhold
    have hrpow : (μ.real (A ∆ B)) ^ (1 - (q⁻¹).toReal) * (μ.real (A ∆ B)) ^ (1 / 2 : ℝ) =
        (μ.real (A ∆ B)) ^ (1 + ν) := by
      rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := A ∆ B)) with h0 | hpos
      · rw [← h0, Real.zero_rpow (by dsimp only [ν] at hν_pos; linarith), zero_mul,
          Real.zero_rpow (by linarith)]
      · rw [← Real.rpow_add hpos]; exact congrArg (μ.real (A ∆ B) ^ ·) (by dsimp only [ν]; ring)
    rw [hid_rem, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc (1 / 2 : ℝ) * |∫ x, (charFun A x - charFun B x) * (pA x - pB x) ∂μ|
        ≤ (1 / 2 : ℝ) * ((μ.real (A ∆ B)) ^ (1 - (q⁻¹).toReal) *
            (‖T‖ * (μ.real (A ∆ B)) ^ (1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hhold.trans (mul_le_mul_of_nonneg_left
            (binary_adjoint_stability Ω hΩ S yd T hT hA hB)
            (Real.rpow_nonneg measureReal_nonneg _))) (by norm_num)
      _ = ((1 / 2 : ℝ) * ‖T‖) * (μ.real (A ∆ B)) ^ (1 + ν) := by rw [← hrpow]; ring
  filter_upwards [hasTopDerivAt_of_valueFunc_expansion hΩ hB hf_int (by positivity) hν_pos hexp]
    with x hx
  rw [hasBinaryTopDerivAt_iff]
  refine (hasTopDerivAt_iff.mp hx).congr fun r ↦ ?_
  rw [topDerivQuotient_def, binaryTopDerivQuotient_def,
    binaryObj_eq_valueFunc_unitIndicator hΩ, binaryObj_eq_valueFunc_unitIndicator hΩ]

/-- Almost-everywhere evaluation of `binaryTopDeriv` for $2 < q \le \infty$ ($d \ge 1$). -/
theorem binaryTopDeriv_ae_eq [NeZero d] (hΩ : IsFiniteLebesgueSet Ω)
    (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y) (yd : Y)
    {β : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : Integrable β (volume.restrict Ω))
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 2 < q)
    (T : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ q (volume.restrict Ω))
    (hT : ∀ u : Lp ℝ 2 (volume.restrict Ω),
      (T u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω]
        (S.adjoint (S u) : EuclideanSpace ℝ (Fin d) → ℝ))
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : NullMeasurableSet B (volume.restrict Ω)) :
    ∀ᵐ x ∂(volume.restrict Ω), binaryTopDeriv Ω hΩ S yd β B hB x =
      topSign B x * (β x + binaryAdjoint Ω hΩ S yd B hB x) :=
  (thm_top_der_binary hΩ S yd hβ hq T hT hB).mono fun _ hx ↦ hx.binaryTopDeriv_eq

/-- Direct corollary of `thm_top_der_binary` under `(A5)` (`HasSmoothingOperator S yd q`). -/
theorem thm_top_der_binary_of_hasSmoothingOperator [NeZero d] (hΩ : IsFiniteLebesgueSet Ω)
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hS : HasSmoothingOperator S yd q)
    {β : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : Integrable β (volume.restrict Ω))
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : NullMeasurableSet B (volume.restrict Ω)) :
    (∀ᵐ x ∂(volume.restrict Ω), HasBinaryTopDerivAt Ω hΩ S yd β B hB x
        (topSign B x * (β x + binaryAdjoint Ω hΩ S yd B hB x))) ∧
      (∀ᵐ x ∂(volume.restrict Ω), binaryTopDeriv Ω hΩ S yd β B hB x =
        topSign B x * (β x + binaryAdjoint Ω hΩ S yd B hB x)) := by
  have hq2 : (2 : ℝ≥0∞) < q := lt_trans (by norm_num : (2 : ℝ≥0∞) < 6) hS.six_lt_q
  exact ⟨thm_top_der_binary hΩ S yd hβ hq2 (sstarSLift hS) (sstarSLift_coeFn hS) hB,
    binaryTopDeriv_ae_eq hΩ S yd hβ hq2 (sstarSLift hS) (sstarSLift_coeFn hS) hB⟩

end BinaryTheorems

section SharedRankOneAndCubes

private lemma isOpen_and_volume_cubeIoo (d : ℕ) :
    IsOpen {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Ioo (0 : ℝ) 1} ∧
      volume {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Ioo (0 : ℝ) 1} = 1 := by
  let P : Set (Fin d → ℝ) := Set.pi Set.univ fun _ ↦ Set.Ioo (0 : ℝ) 1
  have hpre : {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Ioo (0 : ℝ) 1} =
      (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' P := by ext x; simp [P]
  have hP_open : IsOpen P := isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo
  refine ⟨hpre ▸ hP_open.preimage (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)), ?_⟩
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    hP_open.measurableSet.nullMeasurableSet, MeasureTheory.volume_pi_pi]; simp [Real.volume_Ioo]

private lemma inner_unitCtrl_chiMulCLM {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : NullMeasurableSet A (volume.restrict Ω)) :
    ⟪unitCtrl Ω hΩ, chiMulCLM (volume.restrict Ω) hA (unitCtrl Ω hΩ)⟫_ℝ =
      (volume.restrict Ω).real A := by
  have hchar : ∫ y, charFun A y ∂(volume.restrict Ω) = (volume.restrict Ω).real A := by
    simpa using (setIntegral_eq_integral_charFun_mul hA (fun _ ↦ (1 : ℝ))).symm
  rw [inner_chiMulCLM, ← hchar]; refine integral_congr_ae ?_
  filter_upwards [unitCtrl_coeFn Ω hΩ] with y hy; rw [hy, mul_one, mul_one]

private lemma rankOneUnitOp_selfAdjoint {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω) (y : Lp ℝ 2 (volume.restrict Ω)) :
    (ContinuousLinearMap.smulRight (innerSL ℝ (unitCtrl Ω hΩ)) (unitCtrl Ω hΩ)).adjoint y =
      ContinuousLinearMap.smulRight (innerSL ℝ (unitCtrl Ω hΩ)) (unitCtrl Ω hΩ) y := by
  let e := unitCtrl Ω hΩ; refine ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]; change ⟪y, ⟪e, v⟫_ℝ • e⟫_ℝ = ⟪⟪e, y⟫_ℝ • e, v⟫_ℝ
  rw [inner_smul_right, inner_smul_left, RCLike.conj_to_real, real_inner_comm y e, mul_comm]

private lemma hasAdjointSmoothing_rankOneUnitOp {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω) : HasAdjointSmoothing
      (ContinuousLinearMap.smulRight (innerSL ℝ (unitCtrl Ω hΩ)) (unitCtrl Ω hΩ)) ⊤ := by
  let μ := volume.restrict Ω; let e := unitCtrl Ω hΩ
  let eTop : Lp ℝ ⊤ μ := (memLp_top_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))
  refine ⟨by simp, ContinuousLinearMap.smulRight (innerSL ℝ e) eTop, fun y ↦ ?_⟩
  have hadj : (ContinuousLinearMap.smulRight (innerSL ℝ e) e).adjoint y = ⟪e, y⟫_ℝ • e :=
    rankOneUnitOp_selfAdjoint hΩ y
  filter_upwards [Lp.coeFn_smul ⟪e, y⟫_ℝ eTop, MemLp.coeFn_toLp (memLp_top_const (1 : ℝ) (μ := μ)),
    Lp.coeFn_smul ⟪e, y⟫_ℝ e, unitCtrl_coeFn Ω hΩ] with x hs1 heTop hs2 he
  change (⟪e, y⟫_ℝ • eTop : Lp ℝ ⊤ μ) x = _
  rw [hadj, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, heTop, he]

private lemma chiMulCLM_domain_eq_self {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : NullMeasurableSet Ω volume) (hΩ_r : NullMeasurableSet Ω (volume.restrict Ω))
    (u : Lp ℝ 2 (volume.restrict Ω)) : chiMulCLM (volume.restrict Ω) hΩ_r u = u :=
  (chiMulCLM_eq_self_iff (volume.restrict Ω) hΩ_r u).mpr <|
    (ae_restrict_mem₀ hΩ).mono fun _ hx ↦ by rw [charFun_of_mem hx, one_mul]

private lemma rankOne_norm_sq_sub_two {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω) (hvol : volume Ω = 1) (v : Lp ℝ 2 (volume.restrict Ω)) :
    ‖ContinuousLinearMap.smulRight (innerSL ℝ (unitCtrl Ω hΩ)) (unitCtrl Ω hΩ) v -
        (2 : ℝ) • unitCtrl Ω hΩ‖ ^ 2 = (⟪unitCtrl Ω hΩ, v⟫_ℝ - 2) ^ 2 := by
  have he : ‖unitCtrl Ω hΩ‖ ^ 2 = 1 := by
    rw [norm_sq_unitCtrl, measureReal_def, hvol, ENNReal.toReal_one]
  have hsub : ContinuousLinearMap.smulRight (innerSL ℝ (unitCtrl Ω hΩ)) (unitCtrl Ω hΩ) v -
      (2 : ℝ) • unitCtrl Ω hΩ = (⟪unitCtrl Ω hΩ, v⟫_ℝ - 2) • unitCtrl Ω hΩ :=
    (sub_smul ⟪unitCtrl Ω hΩ, v⟫_ℝ 2 (unitCtrl Ω hΩ)).symm
  rw [hsub, norm_smul, mul_pow, he, mul_one, Real.norm_eq_abs, sq_abs]

private lemma rankOne_empty_min_and_val {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω) (hvol : volume Ω = 1) {g : ℝ → EReal} (hg : IsAdmissibleCost g)
    {β : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : Integrable β (volume.restrict Ω)) :
    IsSubproblemMin Ω
        (ContinuousLinearMap.smulRight (innerSL ℝ (unitCtrl Ω hΩ)) (unitCtrl Ω hΩ))
        ((2 : ℝ) • unitCtrl Ω hΩ) g β ∅ nullMeasurableSet_empty 0 ∧
      valueFunc Ω (ContinuousLinearMap.smulRight (innerSL ℝ (unitCtrl Ω hΩ)) (unitCtrl Ω hΩ))
        ((2 : ℝ) • unitCtrl Ω hΩ) g β ∅ nullMeasurableSet_empty = 2 := by
  let μ := volume.restrict Ω; let e := unitCtrl Ω hΩ
  let S := ContinuousLinearMap.smulRight (innerSL ℝ e) e
  have hmin : IsSubproblemMin Ω S ((2 : ℝ) • e) g β ∅ nullMeasurableSet_empty 0 := by
    refine isSubproblemMin_iff.mpr fun u ↦ ?_
    have hchi0 : chiMulCLM μ nullMeasurableSet_empty u = 0 := Lp.ext <| by
      filter_upwards [chiMulCLM_coeFn μ nullMeasurableSet_empty u, Lp.coeFn_zero ℝ 2 μ]
        with x hx h0; rw [hx, indicator_empty, h0, Pi.zero_apply]
    rw [controlObj_zero S ((2 : ℝ) • e) hg.map_zero, controlObj_def, hchi0, map_zero, zero_sub,
      norm_neg]
    exact le_add_of_nonneg_right (costIntegral_nonneg _ _ _)
  have hval : valueFunc Ω S ((2 : ℝ) • e) g β ∅ nullMeasurableSet_empty = 2 := by
    have h1 := (controlObj_eq_coe_valueFunc_of_isMin hg hβ hmin).2
    have hsq := rankOne_norm_sq_sub_two hΩ hvol 0
    rw [map_zero, zero_sub, norm_neg, inner_zero_right, zero_sub] at hsq; dsimp only [S, e] at h1
    rw [controlObj_zero _ _ hg.map_zero, hsq, setIntegral_empty, EReal.toReal_coe] at h1; linarith
  exact ⟨hmin, hval⟩

end SharedRankOneAndCubes

section IntendedDomainWitness

/-- Open unit square $\Omega_0 = (0, 1)^2 \subset \mathbb{R}^2$ (`top.tex:1493`). -/
def unitSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Set.Ioo (0 : ℝ) 1}

/-- `unitSquare` is open and Borel measurable with Lebesgue measure `1`. -/
theorem volume_unitSquare : IsOpen unitSquare ∧ MeasurableSet unitSquare ∧ volume unitSquare = 1 :=
  let ⟨ho, hv⟩ := isOpen_and_volume_cubeIoo 2; ⟨ho, ho.measurableSet, hv⟩

/-- `(A1)` holds for `unitSquare`. -/
theorem isFiniteLebesgueSet_unitSquare : IsFiniteLebesgueSet unitSquare :=
  ⟨volume_unitSquare.2.1.nullMeasurableSet, by rw [volume_unitSquare.2.2]; exact ENNReal.one_ne_top⟩

/-- Box-constrained quadratic control cost $g(u) := \frac{\alpha}{2} u^2 + I_{[u_a, u_b]}(u)$
(`top.tex:1483`). -/
def boxQuadCost (α ua ub : ℝ) (u : ℝ) : EReal :=
  if ua ≤ u ∧ u ≤ ub then (((α / 2 : ℝ) * u ^ 2 : ℝ) : EReal) else ⊤

theorem boxQuadCost_def (α ua ub u : ℝ) :
    boxQuadCost α ua ub u =
      if ua ≤ u ∧ u ≤ ub then (((α / 2 : ℝ) * u ^ 2 : ℝ) : EReal) else ⊤ := by rfl

/-- `(A3)` holds for `boxQuadCost α ua ub` whenever $\alpha > 0$ and $u_a \le 0 \le u_b$. -/
theorem isAdmissibleCost_boxQuad {α ua ub : ℝ} (hα : 0 < α) (hua : ua ≤ 0) (hub : 0 ≤ ub) :
    IsAdmissibleCost (boxQuadCost α ua ub) := by
  have hnn : ∀ u : ℝ, 0 ≤ boxQuadCost α ua ub u := fun u ↦ by
    by_cases h : ua ≤ u ∧ u ≤ ub
    · simp only [boxQuadCost_def, h, and_self, ite_true, EReal.coe_nonneg]; positivity
    · simp [boxQuadCost_def, h]
  refine ⟨?_, ?_, hnn, fun u ↦ ⟨fun h0 ↦ ?_, fun hu0 ↦ ?_⟩⟩
  · rintro ⟨u, r₁⟩ hu ⟨v, r₂⟩ hv a b ha hb hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_ofPred_eq, boxQuadCost_def] at hu hv ⊢
    have hu_b : ua ≤ u ∧ u ≤ ub := by by_contra hn; simp [hn] at hu
    have hv_b : ua ≤ v ∧ v ≤ ub := by by_contra hn; simp [hn] at hv
    simp only [hu_b, hv_b, and_self, ite_true, EReal.coe_le_coe_iff] at hu hv
    have hw_b : ua ≤ a * u + b * v ∧ a * u + b * v ≤ ub :=
      ⟨by nlinarith [hu_b.1, hv_b.1], by nlinarith [hu_b.2, hv_b.2]⟩
    simp only [hw_b, and_self, ite_true, EReal.coe_le_coe_iff]
    have hsq : (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := by
      have hid : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 =
          a * b * (u - v) ^ 2 + (1 - (a + b)) * (a * u ^ 2 + b * v ^ 2) := by ring
      rw [hab, sub_self, zero_mul, add_zero] at hid; nlinarith [sq_nonneg (u - v), mul_nonneg ha hb]
    nlinarith [mul_le_mul_of_nonneg_left hsq (div_pos hα zero_lt_two).le]
  · rw [lowerSemicontinuous_iff_isClosed_preimage]; intro c; induction c with
    | top => exact (show boxQuadCost α ua ub ⁻¹' Iic ⊤ = univ by ext; simp) ▸ isClosed_univ
    | bot =>
      have hempty : boxQuadCost α ua ub ⁻¹' Iic ⊥ = ∅ := eq_empty_iff_forall_notMem.mpr
        fun u hu ↦ not_le_of_gt ((EReal.bot_lt_coe 0).trans_le (hnn u)) hu
      exact hempty ▸ isClosed_empty
    | coe r =>
      have hpre : boxQuadCost α ua ub ⁻¹' Iic (r : EReal) =
          Icc ua ub ∩ {u : ℝ | (α / 2 : ℝ) * u ^ 2 ≤ r} := by
        ext u; by_cases h : ua ≤ u ∧ u ≤ ub
        · simp only [mem_preimage, mem_Iic, mem_inter_iff, mem_Icc, mem_ofPred_eq, boxQuadCost_def,
            h, and_self, ite_true, EReal.coe_le_coe_iff, true_and]
        · simp only [mem_preimage, mem_Iic, mem_inter_iff, mem_Icc, mem_ofPred_eq, boxQuadCost_def,
            h, ite_false, top_le_iff, EReal.coe_ne_top, false_and]
      exact hpre ▸ isClosed_Icc.inter
        (isClosed_le (continuous_const.mul (continuous_pow 2)) continuous_const)
  · have h : ua ≤ u ∧ u ≤ ub := by by_contra hn; simp [boxQuadCost_def, hn] at h0
    simp only [boxQuadCost_def, h, and_self, ite_true, EReal.coe_eq_zero] at h0
    exact sq_eq_zero_iff.mp (by nlinarith)
  · subst hu0; have h0 : ua ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ ub := ⟨hua, hub⟩; simp [boxQuadCost_def, h0]

/-- `(A4)` holds for `boxQuadCost α ua ub` with modulus $\mu = \alpha > 0$ (`top.tex:1486`). -/
theorem isStronglyConvexCost_boxQuad {α ua ub : ℝ} (hα : 0 < α) :
    IsStronglyConvexCost (boxQuadCost α ua ub) α where
  mu_nonneg := hα.le
  mu_pos := hα
  strong_convex u v hu hv t ht0 ht1 := by
    have hu_b : ua ≤ u ∧ u ≤ ub := by by_contra hn; exact hu (by simp [boxQuadCost_def, hn])
    have hv_b : ua ≤ v ∧ v ≤ ub := by by_contra hn; exact hv (by simp [boxQuadCost_def, hn])
    have hw_b : ua ≤ t * u + (1 - t) * v ∧ t * u + (1 - t) * v ≤ ub :=
      ⟨by nlinarith [hu_b.1, hv_b.1], by nlinarith [hu_b.2, hv_b.2]⟩
    simp only [boxQuadCost_def, hu_b, hv_b, hw_b, and_self, ite_true, ← EReal.coe_mul,
      ← EReal.coe_add, EReal.coe_le_coe_iff]; exact le_of_eq (by ring)

/-- `(A4')` (`HasBoundedDom`) holds for `boxQuadCost α ua ub`. -/
theorem hasBoundedDom_boxQuad (α ua ub : ℝ) : HasBoundedDom (boxQuadCost α ua ub) :=
  ⟨(Metric.isBounded_Icc ua ub).subset fun u hu ↦ by
    rw [mem_Icc]; by_contra hn; exact (mem_effDom_iff_ne_top.mp hu) (by simp [boxQuadCost_def, hn])⟩

/-- Nonzero self-adjoint rank-1 smoothing operator $S_0 u := \langle e_0, u \rangle e_0$ on
$L^2(\Omega_0)$. -/
def unitSquareOp :
    Lp ℝ 2 (volume.restrict unitSquare) →L[ℝ] Lp ℝ 2 (volume.restrict unitSquare) :=
  let e₀ := unitCtrl unitSquare isFiniteLebesgueSet_unitSquare
  ContinuousLinearMap.smulRight (innerSL ℝ e₀) e₀

/-- Nonzero target state $y_{d,0} := 2 e_0 \in L^2(\Omega_0)$. -/
def unitSquareTarget : Lp ℝ 2 (volume.restrict unitSquare) :=
  (2 : ℝ) • unitCtrl unitSquare isFiniteLebesgueSet_unitSquare

/-- Constant $L^0$-weight $\beta_0 \equiv 0.01$ (`top.tex:1509`). -/
def unitSquareBeta : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ (1 / 100 : ℝ)

theorem unitSquareBeta_def : unitSquareBeta = fun _ ↦ (1 / 100 : ℝ) := by rfl

/-- `(A5')` holds with $q = \infty$ for `unitSquareOp`. -/
theorem hasAdjointSmoothing_rankOne : HasAdjointSmoothing unitSquareOp ⊤ :=
  hasAdjointSmoothing_rankOneUnitOp isFiniteLebesgueSet_unitSquare

/-- `(A5)` holds with $q = \infty$ for `(unitSquareOp, unitSquareTarget)`. -/
theorem hasSmoothingOperator_rankOne : HasSmoothingOperator unitSquareOp unitSquareTarget ⊤ :=
  hasAdjointSmoothing_rankOne.toHasSmoothingOperator (by simp) unitSquareTarget

/-- `(A6)` holds for `unitSquareBeta` on `unitSquare`. -/
theorem integrable_beta_const : Integrable unitSquareBeta (volume.restrict unitSquare) := by
  let _ : IsFiniteMeasure (volume.restrict unitSquare) :=
    isFiniteLebesgueSet_unitSquare.isFiniteMeasure_restrict
  exact integrable_const (1 / 100 : ℝ)

private lemma unitSquare_lower_and_optimal :
    IsSubproblemMin unitSquare unitSquareOp unitSquareTarget (boxQuadCost (1 / 100) (-4) 4)
        unitSquareBeta unitSquare (volume_unitSquare.2.1.nullMeasurableSet)
        ((200 / 101 : ℝ) • unitCtrl unitSquare isFiniteLebesgueSet_unitSquare) ∧
      valueFunc unitSquare unitSquareOp unitSquareTarget (boxQuadCost (1 / 100) (-4) 4)
        unitSquareBeta unitSquare (volume_unitSquare.2.1.nullMeasurableSet) = 301 / 10100 ∧
      IsShapeOptimal unitSquare unitSquareOp unitSquareTarget (boxQuadCost (1 / 100) (-4) 4)
        unitSquareBeta unitSquare (volume_unitSquare.2.1.nullMeasurableSet) := by
  let μ₀ := volume.restrict unitSquare; let hA1 := isFiniteLebesgueSet_unitSquare
  let _ : IsFiniteMeasure μ₀ := hA1.isFiniteMeasure_restrict
  let hΩ₀ : NullMeasurableSet unitSquare μ₀ := volume_unitSquare.2.1.nullMeasurableSet
  let g₀ := boxQuadCost (1 / 100) (-4) 4; let e₀ := unitCtrl unitSquare hA1
  let uStar : Lp ℝ 2 μ₀ := (200 / 101 : ℝ) • e₀
  have hA3 := isAdmissibleCost_boxQuad (α := 1 / 100) (ua := -4) (ub := 4)
    (by norm_num) (by norm_num) (by norm_num)
  have he_sq : ‖e₀‖ ^ 2 = 1 := by
    rw [norm_sq_unitCtrl, measureReal_def, volume_unitSquare.2.2, ENNReal.toReal_one]
  have huStar_obj : controlObj unitSquare unitSquareOp unitSquareTarget g₀ unitSquareBeta
      unitSquare hΩ₀ uStar = ((301 / 10100 : ℝ) : EReal) := by
    have huStar_ae : (fun _ ↦ (200 / 101 : ℝ)) =ᵐ[μ₀] ⇑uStar := by
      filter_upwards [Lp.coeFn_smul (200 / 101 : ℝ) e₀, unitCtrl_coeFn unitSquare hA1] with x hs he
      dsimp only [uStar]; rw [hs, Pi.smul_apply, smul_eq_mul, he, mul_one]
    have hin : ⟪e₀, uStar⟫_ℝ = 200 / 101 := by
      dsimp only [uStar]; rw [inner_smul_right, real_inner_self_eq_norm_sq, he_sq, mul_one]
    have htrack : ‖unitSquareOp uStar - unitSquareTarget‖ ^ 2 = 4 / 10201 :=
      (rankOne_norm_sq_sub_two hA1 volume_unitSquare.2.2 uStar).trans (by rw [hin]; norm_num)
    have hbeta : ∫ x in unitSquare, unitSquareBeta x ∂μ₀ = 1 / 100 := by
      rw [unitSquareBeta_def, setIntegral_const, measureReal_def,
        Measure.restrict_apply volume_unitSquare.2.1, inter_self, volume_unitSquare.2.2,
        ENNReal.toReal_one, smul_eq_mul]; norm_num
    have hcost : costIntegral μ₀ g₀ uStar = ((200 / 10201 : ℝ) : EReal) := by
      rw [costIntegral_eq_lintegral_of_ae_eq g₀ huStar_ae]
      have hb : (-4 : ℝ) ≤ 200 / 101 ∧ (200 / 101 : ℝ) ≤ 4 := by norm_num
      have hμ1 : μ₀ Set.univ = 1 := by rw [Measure.restrict_apply_univ, volume_unitSquare.2.2]
      dsimp only [g₀]; rw [boxQuadCost_def]
      simp only [hb, and_self, ite_true, lintegral_const, hμ1, mul_one]
      rw [← EReal.coe_toENNReal (by norm_num : (0 : EReal) ≤ ((200 / 10201 : ℝ) : EReal))]
      congr 2; norm_num
    rw [controlObj_def, chiMulCLM_domain_eq_self volume_unitSquare.2.1.nullMeasurableSet hΩ₀ uStar,
      htrack, hbeta, hcost, ← EReal.coe_add, EReal.coe_eq_coe_iff]; norm_num
  have hlower : ∀ (A : Set (EuclideanSpace ℝ (Fin 2))) (hA : NullMeasurableSet A μ₀)
      (u : Lp ℝ 2 μ₀), ((301 / 10100 : ℝ) : EReal) ≤
        controlObj unitSquare unitSquareOp unitSquareTarget g₀ unitSquareBeta A hA u := by
    intro A hA u; by_cases htop : costIntegral μ₀ g₀ u = ⊤
    · rw [controlObj_def, htop, EReal.coe_add_top]; exact le_top
    obtain ⟨hu_nt, _, hu_cost_eq⟩ := costIntegral_integrable_of_ne_top hA3 htop
    have hm_le1 : μ₀.real A ≤ 1 := by
      have h1 : μ₀.real Set.univ = 1 := by
        rw [measureReal_def, Measure.restrict_apply_univ, volume_unitSquare.2.2, ENNReal.toReal_one]
      exact h1 ▸ measureReal_mono (subset_univ A) (measure_ne_top μ₀ _)
    let uA := chiMulCLM μ₀ hA u; let eA := chiMulCLM μ₀ hA e₀
    have htrack : ‖unitSquareOp uA - unitSquareTarget‖ ^ 2 = (⟪e₀, uA⟫_ℝ - 2) ^ 2 :=
      rankOne_norm_sq_sub_two hA1 volume_unitSquare.2.2 uA
    have hg_ae : ∀ᵐ x ∂μ₀, (g₀ (u x)).toReal = (1 / 200 : ℝ) * (u x) ^ 2 := by
      filter_upwards [hu_nt] with x hx; dsimp only [g₀] at hx ⊢
      have hb : -4 ≤ u x ∧ u x ≤ 4 := by by_contra hn; exact hx (by simp [boxQuadCost_def, hn])
      rw [boxQuadCost_def]; simp only [hb, and_self, ite_true, EReal.toReal_coe]; ring
    have hu_sq : ∫ x, (u x) ^ 2 ∂μ₀ = ‖u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
        dsimp only; rw [RCLike.inner_apply, conj_trivial, sq])
    have heA_sq : ‖eA‖ ^ 2 = μ₀.real A := by
      dsimp only [eA]; rw [← real_inner_self_eq_norm_sq, chiMulCLM_inner_left, chiMulCLM_idem,
        inner_unitCtrl_chiMulCLM hA1 hA]
    have hin_eq : ⟪uA, (200 / 101 : ℝ) • eA⟫_ℝ = (200 / 101 : ℝ) * ⟪e₀, uA⟫_ℝ := by
      dsimp only [uA, eA]; rw [inner_smul_right, real_inner_comm, chiMulCLM_inner_left,
        chiMulCLM_idem]
    have hsub_nn : 0 ≤ ‖uA‖ ^ 2 - 2 * ((200 / 101 : ℝ) * ⟪e₀, uA⟫_ℝ) +
        (200 / 101 : ℝ) ^ 2 * μ₀.real A := by
      have h0 : 0 ≤ ‖uA - (200 / 101 : ℝ) • eA‖ ^ 2 := sq_nonneg _
      rwa [norm_sub_sq_real, hin_eq, norm_smul, mul_pow, heA_sq, Real.norm_eq_abs, sq_abs] at h0
    have huA_le : ‖uA‖ ^ 2 ≤ ‖u‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_chiMulCLM_le μ₀ hA u) 2
    rw [controlObj_def, htrack, unitSquareBeta_def, setIntegral_const, smul_eq_mul, hu_cost_eq,
      integral_congr_ae hg_ae, integral_const_mul, hu_sq, ← EReal.coe_add, EReal.coe_le_coe_iff]
    nlinarith [sq_nonneg (⟪e₀, uA⟫_ℝ - 200 / 101)]
  have hmin_Ω : IsSubproblemMin unitSquare unitSquareOp unitSquareTarget g₀ unitSquareBeta
      unitSquare hΩ₀ uStar := isSubproblemMin_iff.mpr fun u ↦ huStar_obj ▸ hlower unitSquare hΩ₀ u
  have hval_Ω : valueFunc unitSquare unitSquareOp unitSquareTarget g₀ unitSquareBeta
      unitSquare hΩ₀ = 301 / 10100 := by
    have h1 := (controlObj_eq_coe_valueFunc_of_isMin hA3 integrable_beta_const hmin_Ω).2
    rw [huStar_obj, EReal.toReal_coe] at h1; exact h1.symm
  refine ⟨hmin_Ω, hval_Ω, isShapeOptimal_iff.mpr fun A hA ↦ ?_⟩
  rw [hval_Ω, ← EReal.coe_le_coe_iff,
    coe_valueFunc_eq_iInf unitSquareOp unitSquareTarget hA3 integrable_beta_const hA]
  exact le_iInf (hlower A hA)

/-- **Concrete joint intended-domain witness** (`top.tex:1483–1510`) on $\Omega_0 = (0, 1)^2$:
verifies $S_0 \ne 0$, $y_{d,0} \ne 0$, $|\Omega_0| = 1$, all standing assumptions `(A1)`–`(A6)`
plus `(A4')` and `(A5')`, and instantiates `thm_top_der`, `thm_opt_con` (on the globally
shape-optimal domain $\Omega_0$), and `lem_error_est` ($0 < \delta_\emptyset$). -/
theorem joint_intended_domain_witness :
    let hΩ₀ := volume_unitSquare.2.1.nullMeasurableSet (μ := volume.restrict unitSquare)
    let g₀ := boxQuadCost (1 / 100) (-4) 4
    unitSquareOp ≠ 0 ∧ unitSquareTarget ≠ 0 ∧ volume unitSquare = 1 ∧
    (IsFiniteLebesgueSet unitSquare ∧ IsAdmissibleCost g₀ ∧ IsStronglyConvexCost g₀ (1 / 100) ∧
      HasBoundedDom g₀ ∧ HasAdjointSmoothing unitSquareOp ⊤ ∧
      HasSmoothingOperator unitSquareOp unitSquareTarget ⊤ ∧
      Integrable unitSquareBeta (volume.restrict unitSquare)) ∧
    (∀ (B : Set (EuclideanSpace ℝ (Fin 2))) (hB : NullMeasurableSet B (volume.restrict unitSquare))
      {uB : Lp ℝ 2 (volume.restrict unitSquare)},
      IsSubproblemMin unitSquare unitSquareOp unitSquareTarget g₀ unitSquareBeta B hB uB →
      ∀ᵐ x ∂(volume.restrict unitSquare),
        HasTopDerivAt unitSquare unitSquareOp unitSquareTarget g₀ unitSquareBeta B hB x
          (topSign B x * (unitSquareBeta x + (minHamiltonian g₀
            (adjointOf unitSquare unitSquareOp unitSquareTarget B hB uB x)).toReal))) ∧
    (IsShapeOptimal unitSquare unitSquareOp unitSquareTarget g₀ unitSquareBeta unitSquare hΩ₀ ∧
      ∀ᵐ x ∂(volume.restrict unitSquare),
        0 ≤ topDeriv unitSquare unitSquareOp unitSquareTarget g₀ unitSquareBeta unitSquare hΩ₀ x) ∧
    (0 < defectDelta unitSquare unitSquareOp unitSquareTarget g₀ unitSquareBeta
        ∅ nullMeasurableSet_empty 0 ∧
      valueFunc unitSquare unitSquareOp unitSquareTarget g₀ unitSquareBeta
          ∅ nullMeasurableSet_empty -
        sInf {r : ℝ | ∃ (B : Set (EuclideanSpace ℝ (Fin 2)))
          (hB : NullMeasurableSet B (volume.restrict unitSquare)),
          r = valueFunc unitSquare unitSquareOp unitSquareTarget g₀ unitSquareBeta B hB} ≤
        defectDelta unitSquare unitSquareOp unitSquareTarget g₀ unitSquareBeta
          ∅ nullMeasurableSet_empty 0) := by
  let μ₀ := volume.restrict unitSquare; let hA1 := isFiniteLebesgueSet_unitSquare
  let hΩ₀ : NullMeasurableSet unitSquare μ₀ := volume_unitSquare.2.1.nullMeasurableSet
  let g₀ := boxQuadCost (1 / 100) (-4) 4; let e₀ := unitCtrl unitSquare hA1
  let uStar : Lp ℝ 2 μ₀ := (200 / 101 : ℝ) • e₀
  have hA3 : IsAdmissibleCost g₀ :=
    isAdmissibleCost_boxQuad (by norm_num) (by norm_num) (by norm_num)
  have hA4 : IsStronglyConvexCost g₀ (1 / 100) := isStronglyConvexCost_boxQuad (by norm_num)
  have hA6 := integrable_beta_const
  have he_sq : ‖e₀‖ ^ 2 = 1 := by
    rw [norm_sq_unitCtrl, measureReal_def, volume_unitSquare.2.2, ENNReal.toReal_one]
  have he_ne : e₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at he_sq; norm_num at he_sq
  have hS_ne : unitSquareOp ≠ 0 := fun h0 ↦ he_ne <| by
    have hSe : unitSquareOp e₀ = e₀ := by
      change ⟪e₀, e₀⟫_ℝ • e₀ = e₀; rw [real_inner_self_eq_norm_sq, he_sq, one_smul]
    rw [h0, zero_apply] at hSe; exact hSe.symm
  obtain ⟨hmin_Ω, hval_Ω, hopt⟩ := unitSquare_lower_and_optimal
  obtain ⟨hmin_empty, hval_empty⟩ := rankOne_empty_min_and_val hA1 volume_unitSquare.2.2 hA3 hA6
  have herr := lem_error_est hA1 hA3 hA4 hasSmoothingOperator_rankOne hA6
    nullMeasurableSet_empty hmin_empty
  have hgap_pos : 0 < defectDelta unitSquare unitSquareOp unitSquareTarget g₀ unitSquareBeta
      ∅ nullMeasurableSet_empty 0 := by
    have hB_est := herr.2.2 hΩ₀ hmin_Ω
    have hnn1 : 0 ≤ (1 / 2 : ℝ) * ‖stateOf unitSquare unitSquareOp unitSquare hΩ₀ uStar -
        stateOf unitSquare unitSquareOp ∅ nullMeasurableSet_empty 0‖ ^ 2 := by positivity
    have hnn2 : 0 ≤ ((1 / 100 : ℝ) / 2) *
        (∫ x in ∅ ∩ unitSquare, (uStar x - (0 : Lp ℝ 2 μ₀) x) ^ 2 ∂μ₀) :=
      mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)
    change valueFunc unitSquare unitSquareOp unitSquareTarget g₀ unitSquareBeta
        ∅ nullMeasurableSet_empty = 2 at hval_empty
    change valueFunc unitSquare unitSquareOp unitSquareTarget g₀ unitSquareBeta
        unitSquare hΩ₀ = 301 / 10100 at hval_Ω
    linarith
  exact ⟨hS_ne, smul_ne_zero (by norm_num) he_ne, volume_unitSquare.2.2,
    ⟨hA1, hA3, hA4, hasBoundedDom_boxQuad (1 / 100) (-4) 4, hasAdjointSmoothing_rankOne,
      hasSmoothingOperator_rankOne, hA6⟩,
    fun B hB {_} hminB ↦ thm_top_der hA1 hA3 hA4 hasSmoothingOperator_rankOne hA6 hB hminB,
    ⟨hopt, (thm_opt_con hA1 hA3 hA4 hasSmoothingOperator_rankOne hA6 hΩ₀ hopt).1⟩,
    ⟨hgap_pos, herr.2.1⟩⟩

/-- **Concrete Algorithm 1 execution & convergence witness** (Algorithm 1, `top.tex:1336–1365`;
Theorem 6.7, `top.tex:1398–1407`) on $\Omega_0 = (0, 1)^2$ with $\tau = 1/2$, $\sigma = 1/10$, and
$A_0 = \emptyset$:
1. for $\delta_{\mathrm{tol}} = 0$, Algorithm 1 admits a valid execution trace that takes at least
   one strict descent step ($A_1$ satisfies $J(A_1) < J(\emptyset) = 2$ and $\mathrm{stop} \ne
   \mathrm{some}\,0$) and satisfies the exact `thm_convergence` dichotomy;
2. for $\delta_{\mathrm{tol}} = 1/2 > 0$, Algorithm 1 terminates in finitely many steps at some
   $m \ge 1$ with $J(A_m) \le 301 / 10100 + 1 / 2 < 2$. -/
theorem joint_intended_domain_algorithm_witness :
    let g₀ := boxQuadCost (1 / 100) (-4) 4
    (∃ (A : ℕ → Set (EuclideanSpace ℝ (Fin 2)))
      (hA : ∀ k, NullMeasurableSet (A k) (volume.restrict unitSquare))
      (jStep : ℕ → ℕ) (D : ℕ → Set (EuclideanSpace ℝ (Fin 2))) (stop : Option ℕ),
      IsTopGradAlgTrace unitSquare unitSquareOp unitSquareTarget g₀ unitSquareBeta
        (1 / 2) (1 / 10) 0 ∅ A hA jStep D stop ∧
      stop ≠ some 0 ∧
      valueFunc unitSquare unitSquareOp unitSquareTarget g₀ unitSquareBeta (A 1) (hA 1) < 2 ∧
      Xor
        (∃ m : ℕ, stop = some m ∧
          valueFunc unitSquare unitSquareOp unitSquareTarget g₀ unitSquareBeta (A m) (hA m) -
            sInf {r : ℝ | ∃ (B : Set (EuclideanSpace ℝ (Fin 2)))
              (hB : NullMeasurableSet B (volume.restrict unitSquare)),
              r = valueFunc unitSquare unitSquareOp unitSquareTarget g₀ unitSquareBeta B hB} ≤ 0)
        (stop = none ∧
          Tendsto (fun k ↦ ∫ x, |topResidual unitSquare unitSquareOp unitSquareTarget g₀
            unitSquareBeta (A k) (hA k) x| ∂(volume.restrict unitSquare)) atTop (𝓝 0) ∧
          Tendsto (fun k ↦ valueFunc unitSquare unitSquareOp unitSquareTarget g₀ unitSquareBeta
            (A k) (hA k)) atTop
            (𝓝 (sInf {r : ℝ | ∃ (B : Set (EuclideanSpace ℝ (Fin 2)))
              (hB : NullMeasurableSet B (volume.restrict unitSquare)),
              r = valueFunc unitSquare unitSquareOp unitSquareTarget g₀ unitSquareBeta B hB})))) ∧
    (∃ (A : ℕ → Set (EuclideanSpace ℝ (Fin 2)))
      (hA : ∀ k, NullMeasurableSet (A k) (volume.restrict unitSquare))
      (jStep : ℕ → ℕ) (D : ℕ → Set (EuclideanSpace ℝ (Fin 2))) (m : ℕ),
      IsTopGradAlgTrace unitSquare unitSquareOp unitSquareTarget g₀ unitSquareBeta
        (1 / 2) (1 / 10) (1 / 2) ∅ A hA jStep D (some m) ∧
      1 ≤ m ∧
      valueFunc unitSquare unitSquareOp unitSquareTarget g₀ unitSquareBeta (A m) (hA m) ≤
        301 / 10100 + 1 / 2) := by
  let μ₀ := volume.restrict unitSquare; let hA1 := isFiniteLebesgueSet_unitSquare
  let hΩ₀ : NullMeasurableSet unitSquare μ₀ := volume_unitSquare.2.1.nullMeasurableSet
  let g₀ := boxQuadCost (1 / 100) (-4) 4
  have hA3 : IsAdmissibleCost g₀ :=
    isAdmissibleCost_boxQuad (by norm_num) (by norm_num) (by norm_num)
  have hA4 : IsStronglyConvexCost g₀ (1 / 100) := isStronglyConvexCost_boxQuad (by norm_num)
  have hA5 := hasSmoothingOperator_rankOne
  have hA6 := integrable_beta_const
  obtain ⟨-, hval_Ω, -⟩ := unitSquare_lower_and_optimal
  obtain ⟨-, hval_empty⟩ := rankOne_empty_min_and_val hA1 volume_unitSquare.2.2 hA3 hA6
  change valueFunc unitSquare unitSquareOp unitSquareTarget g₀ unitSquareBeta
    ∅ nullMeasurableSet_empty = 2 at hval_empty
  change valueFunc unitSquare unitSquareOp unitSquareTarget g₀ unitSquareBeta
    unitSquare hΩ₀ = 301 / 10100 at hval_Ω
  obtain ⟨-, hbdd_nm, -⟩ := bddBelow_and_iInf_valueFuncOnAlg unitSquareOp unitSquareTarget hA3 hA6
  have hJinf_le : sInf {r : ℝ | ∃ (B : Set (EuclideanSpace ℝ (Fin 2)))
      (hB : NullMeasurableSet B μ₀),
      r = valueFunc unitSquare unitSquareOp unitSquareTarget g₀ unitSquareBeta B hB} ≤
      301 / 10100 :=
    hval_Ω ▸ csInf_le hbdd_nm ⟨unitSquare, hΩ₀, rfl⟩
  have hτ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hσ : (1 / 10 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨A, hA, jStep, D, stop, htrace⟩ :=
      exists_topGradAlgTrace hA1 hA3 hA4 hA5 hA6 hτ hσ le_rfl nullMeasurableSet_empty
    have hconv := (thm_convergence hA1 hA3 hA4 hA5 hA6 htrace).1
    have hval_A0 : valueFunc unitSquare unitSquareOp unitSquareTarget g₀ unitSquareBeta
        (A 0) (hA 0) = 2 := by
      rw [← hval_empty]
      exact valueFunc_congr_ae unitSquareOp unitSquareTarget g₀ unitSquareBeta
        (hA 0) nullMeasurableSet_empty (htrace.hinit ▸ ae_of_all _ fun _ ↦ Iff.rfl)
    have hne0 : stop ≠ some 0 := by
      intro h0
      rcases hconv with ⟨⟨m, hm, hgap⟩, -⟩ | ⟨⟨hnone, -⟩, -⟩
      · have hm0 : m = 0 := Option.some.inj (hm.symm.trans h0)
        subst hm0
        linarith
      · rw [h0] at hnone; cases hnone
    have hact0 : ∀ m, stop = some m → 0 < m := by
      intro m hm
      exact Nat.pos_of_ne_zero fun hm0 ↦ hne0 (hm0 ▸ hm)
    have hρ0_pos : 0 < ∫ x, |topResidual unitSquare unitSquareOp unitSquareTarget g₀
        unitSquareBeta (A 0) (hA 0) x| ∂μ₀ := by
      cases hst : stop with
      | some m =>
        have hst_tr := htrace
        rw [hst] at hst_tr
        exact hst_tr.hstop_cond.1 0 (hact0 m hst)
      | none =>
        have hst_tr := htrace
        rw [hst] at hst_tr
        exact hst_tr.hstop_cond 0
    have hdesc0 := htrace.hdesc 0 hact0
    have harm0 := htrace.harmijo 0 hact0
    have hupd0 := htrace.hupdate 0 hact0
    have hval_A1 : valueFunc unitSquare unitSquareOp unitSquareTarget g₀ unitSquareBeta
        (A 1) (hA 1) < 2 := by
      have hdesc_nm := (isDescentDirection_iff.mp hdesc0).2.1
      have hval_eq : valueFunc unitSquare unitSquareOp unitSquareTarget g₀ unitSquareBeta
          (A 1) (hA 1) = valueFunc unitSquare unitSquareOp unitSquareTarget g₀ unitSquareBeta
            (A 0 ∆ D 0) ((hA 0).symmDiff hdesc_nm) :=
        valueFunc_congr_ae unitSquareOp unitSquareTarget g₀ unitSquareBeta
          (hA 1) ((hA 0).symmDiff hdesc_nm) (hupd0 ▸ ae_of_all _ fun _ ↦ Iff.rfl)
      have hchi := (lem_diffchi_rho
        (Eventually.of_forall (topResidual_nonpos unitSquare unitSquareOp unitSquareTarget g₀
          unitSquareBeta (A 0) (hA 0))) (A 0) hdesc0).2
      rw [satisfiesArmijoDescent_iff] at harm0
      have hmul := mul_le_mul_of_nonneg_left hchi (by norm_num : (0 : ℝ) ≤ 1 / 10)
      have hpos : 0 < (1 / 10 : ℝ) * ((1 / 2 : ℝ) ^ jStep 0 *
          ∫ x, |topResidual unitSquare unitSquareOp unitSquareTarget g₀ unitSquareBeta
            (A 0) (hA 0) x| ∂μ₀) :=
        mul_pos (by norm_num) (mul_pos (pow_pos (by norm_num) _) hρ0_pos)
      rw [hval_eq]
      linarith
    exact ⟨A, hA, jStep, D, stop, htrace, hne0, hval_A1, hconv⟩
  · obtain ⟨A, hA, jStep, D, stop, htrace⟩ :=
      exists_topGradAlgTrace hA1 hA3 hA4 hA5 hA6 hτ hσ (by norm_num : (0 : ℝ) ≤ 1 / 2)
        nullMeasurableSet_empty
    have hconv := thm_convergence hA1 hA3 hA4 hA5 hA6 htrace
    obtain ⟨m, rfl⟩ := hconv.2 (by norm_num)
    have hgap : valueFunc unitSquare unitSquareOp unitSquareTarget g₀ unitSquareBeta
        (A m) (hA m) - sInf {r : ℝ | ∃ (B : Set (EuclideanSpace ℝ (Fin 2)))
          (hB : NullMeasurableSet B μ₀),
          r = valueFunc unitSquare unitSquareOp unitSquareTarget g₀ unitSquareBeta B hB} ≤
        1 / 2 := by
      rcases hconv.1 with ⟨⟨m', hm', hg⟩, -⟩ | ⟨⟨hnone, -⟩, -⟩
      · cases Option.some.inj hm'; exact hg
      · cases hnone
    have hval_Am : valueFunc unitSquare unitSquareOp unitSquareTarget g₀ unitSquareBeta
        (A m) (hA m) ≤ 301 / 10100 + 1 / 2 := by linarith
    have hm1 : 1 ≤ m := by
      refine Nat.one_le_iff_ne_zero.mpr fun hm0 ↦ ?_
      subst hm0
      have hval_A0 : valueFunc unitSquare unitSquareOp unitSquareTarget g₀ unitSquareBeta
          (A 0) (hA 0) = 2 := by
        rw [← hval_empty]
        exact valueFunc_congr_ae unitSquareOp unitSquareTarget g₀ unitSquareBeta
          (hA 0) nullMeasurableSet_empty (htrace.hinit ▸ ae_of_all _ fun _ ↦ Iff.rfl)
      linarith
    exact ⟨A, hA, jStep, D, m, htrace, hm1, hval_Am⟩

/-- **Concrete non-strongly-convex & binary-control intended-domain witness** on
$\Omega_0 = (0, 1)^2$: instantiates `thm_top_der_nsc`, `thm_opt_con_nsc`, `lem_error_est_nsc`,
`exists_topGradAlgTrace_nsc`, `thm_convergence_nsc`, and `thm_top_der_binary` /
`binaryTopDeriv_ae_eq` on `unitSquare`. -/
theorem joint_intended_domain_nsc_and_binary_witness :
    let hΩ₀ := volume_unitSquare.2.1.nullMeasurableSet (μ := volume.restrict unitSquare)
    let g₀ := boxQuadCost (1 / 100) (-4) 4
    unitSquareOp ≠ 0 ∧ unitSquareTarget ≠ 0 ∧ volume unitSquare = 1 ∧
    (∀ (B : Set (EuclideanSpace ℝ (Fin 2))) (hB : NullMeasurableSet B (volume.restrict unitSquare))
      {uB : Lp ℝ 2 (volume.restrict unitSquare)},
      IsSubproblemMin unitSquare unitSquareOp unitSquareTarget g₀ unitSquareBeta B hB uB →
      ∀ᵐ x ∂(volume.restrict unitSquare),
        HasTopDerivAt unitSquare unitSquareOp unitSquareTarget g₀ unitSquareBeta B hB x
          (topSign B x * (unitSquareBeta x + (minHamiltonian g₀
            (adjointOf unitSquare unitSquareOp unitSquareTarget B hB uB x)).toReal))) ∧
    (∀ᵐ x ∂(volume.restrict unitSquare),
      0 ≤ topDeriv unitSquare unitSquareOp unitSquareTarget g₀ unitSquareBeta unitSquare hΩ₀ x) ∧
    (valueFunc unitSquare unitSquareOp unitSquareTarget g₀ unitSquareBeta
        ∅ nullMeasurableSet_empty -
      sInf {r : ℝ | ∃ (B : Set (EuclideanSpace ℝ (Fin 2)))
        (hB : NullMeasurableSet B (volume.restrict unitSquare)),
        r = valueFunc unitSquare unitSquareOp unitSquareTarget g₀ unitSquareBeta B hB} ≤
      defectDelta unitSquare unitSquareOp unitSquareTarget g₀ unitSquareBeta
        ∅ nullMeasurableSet_empty 0) ∧
    (∃ (A : ℕ → Set (EuclideanSpace ℝ (Fin 2)))
      (hA : ∀ k, NullMeasurableSet (A k) (volume.restrict unitSquare))
      (jStep : ℕ → ℕ) (D : ℕ → Set (EuclideanSpace ℝ (Fin 2))) (m : ℕ),
      IsTopGradAlgTrace unitSquare unitSquareOp unitSquareTarget g₀ unitSquareBeta
        (1 / 2) (1 / 10) (1 / 2) ∅ A hA jStep D (some m)) ∧
    (∀ (B : Set (EuclideanSpace ℝ (Fin 2))) (hB : NullMeasurableSet B (volume.restrict unitSquare)),
      ∀ᵐ x ∂(volume.restrict unitSquare),
        binaryTopDeriv unitSquare isFiniteLebesgueSet_unitSquare unitSquareOp unitSquareTarget
          unitSquareBeta B hB x =
          topSign B x * (unitSquareBeta x +
            binaryAdjoint unitSquare isFiniteLebesgueSet_unitSquare unitSquareOp unitSquareTarget
              B hB x)) := by
  let hA1 := isFiniteLebesgueSet_unitSquare
  let hΩ₀ : NullMeasurableSet unitSquare (volume.restrict unitSquare) :=
    volume_unitSquare.2.1.nullMeasurableSet
  let g₀ := boxQuadCost (1 / 100) (-4) 4
  have hA3 : IsAdmissibleCost g₀ :=
    isAdmissibleCost_boxQuad (by norm_num) (by norm_num) (by norm_num)
  have hbdd : HasBoundedDom g₀ := hasBoundedDom_boxQuad (1 / 100) (-4) 4
  have hA5' := hasAdjointSmoothing_rankOne
  have hA6 := integrable_beta_const
  obtain ⟨hS_ne, hyd_ne, hvol, -⟩ := joint_intended_domain_witness
  obtain ⟨-, -, hopt⟩ := unitSquare_lower_and_optimal
  obtain ⟨hmin_empty, -⟩ := rankOne_empty_min_and_val hA1 volume_unitSquare.2.2 hA3 hA6
  refine ⟨hS_ne, hyd_ne, hvol,
    fun B hB {_} hminB ↦ thm_top_der_nsc hA1 hA3 hbdd hA5' hA6 hB hminB,
    (thm_opt_con_nsc hA1 hA3 hbdd hA5' hA6 hΩ₀ hopt).1,
    (lem_error_est_nsc hA1 hA3 hbdd hA5' hA6 nullMeasurableSet_empty hmin_empty).2.1, ?_,
    fun B hB ↦ binaryTopDeriv_ae_eq hA1 unitSquareOp unitSquareTarget hA6
      (by norm_num : (2 : ℝ≥0∞) < ⊤) (sstarSLift hasSmoothingOperator_rankOne)
      (sstarSLift_coeFn hasSmoothingOperator_rankOne) hB⟩
  obtain ⟨A, hA, jStep, D, stop, htrace⟩ :=
    exists_topGradAlgTrace_nsc hA1 hA3 hbdd hA5' hA6 (τ := 1 / 2) (σ := 1 / 10)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num : (0 : ℝ) ≤ 1 / 2) nullMeasurableSet_empty
  obtain ⟨m, rfl⟩ := (thm_convergence_nsc hA1 hA3 hbdd hA5' hA6 htrace).2 (by norm_num)
  exact ⟨A, hA, jStep, D, m, htrace⟩

end IntendedDomainWitness

section ErrorEstimateCounterexample

/-- Open unit interval $\Omega_1 = (0, 1) \subset \mathbb{R}^1$. -/
def unitInterval1D : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ioo (0 : ℝ) 1}

/-- `unitInterval1D` is open and Borel measurable with Lebesgue measure `1`. -/
theorem volume_unitInterval1D :
    IsOpen unitInterval1D ∧ MeasurableSet unitInterval1D ∧ volume unitInterval1D = 1 := by
  have heq : unitInterval1D =
      {x : EuclideanSpace ℝ (Fin 1) | ∀ i : Fin 1, x i ∈ Set.Ioo (0 : ℝ) 1} := by
    ext x; simp [unitInterval1D, Fin.forall_fin_one]
  obtain ⟨ho, hv⟩ := isOpen_and_volume_cubeIoo 1
  exact ⟨heq ▸ ho, (heq ▸ ho).measurableSet, heq ▸ hv⟩

/-- `(A1)` holds for `unitInterval1D`. -/
theorem isFiniteLebesgueSet_unitInterval1D : IsFiniteLebesgueSet unitInterval1D :=
  ⟨volume_unitInterval1D.2.1.nullMeasurableSet,
    by rw [volume_unitInterval1D.2.2]; exact ENNReal.one_ne_top⟩

/-- Absolute-value control cost $g_1(u) := |u|$ (satisfies `(A3)` while violating `(A4)` and
`(A4')`). -/
def absCost (u : ℝ) : EReal := ((|u| : ℝ) : EReal)

theorem absCost_def (u : ℝ) : absCost u = ((|u| : ℝ) : EReal) := by rfl

/-- `(A3)` holds for `absCost`. -/
theorem isAdmissibleCost_absCost : IsAdmissibleCost absCost where
  convex_epigraph := by
    rintro ⟨u, r₁⟩ hu ⟨v, r₂⟩ hv a b ha hb _
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_ofPred_eq, absCost_def,
      EReal.coe_le_coe_iff] at hu hv ⊢
    calc |a * u + b * v| ≤ |a * u| + |b * v| := abs_add_le _ _
      _ = a * |u| + b * |v| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * r₁ + b * r₂ := add_le_add (mul_le_mul_of_nonneg_left hu ha)
          (mul_le_mul_of_nonneg_left hv hb)
  lowerSemicontinuous := (continuous_coe_real_ereal.comp continuous_abs).lowerSemicontinuous
  nonneg u := EReal.coe_nonneg.mpr (abs_nonneg u)
  eq_zero_iff u := EReal.coe_eq_zero.trans abs_eq_zero

private lemma unitInterval1D_scaled_controlObj {B : Set (EuclideanSpace ℝ (Fin 1))}
    (hB : NullMeasurableSet B (volume.restrict unitInterval1D))
    (hm_pos : 0 < (volume.restrict unitInterval1D).real B) :
    controlObj unitInterval1D
      (ContinuousLinearMap.smulRight
        (innerSL ℝ (unitCtrl unitInterval1D isFiniteLebesgueSet_unitInterval1D))
        (unitCtrl unitInterval1D isFiniteLebesgueSet_unitInterval1D))
      ((2 : ℝ) • unitCtrl unitInterval1D isFiniteLebesgueSet_unitInterval1D)
      absCost (fun _ ↦ 0) B hB
      (((volume.restrict unitInterval1D).real B)⁻¹ •
        chiMulCLM (volume.restrict unitInterval1D) hB
          (unitCtrl unitInterval1D isFiniteLebesgueSet_unitInterval1D)) =
      ((3 / 2 : ℝ) : EReal) := by
  let μ₁ := volume.restrict unitInterval1D; let hA1 := isFiniteLebesgueSet_unitInterval1D
  let _ : IsFiniteMeasure μ₁ := hA1.isFiniteMeasure_restrict; let e₁ := unitCtrl unitInterval1D hA1
  let ur : Lp ℝ 2 μ₁ := (μ₁.real B)⁻¹ • chiMulCLM μ₁ hB e₁
  have hchi_ur : chiMulCLM μ₁ hB ur = ur := by dsimp only [ur]; rw [map_smul, chiMulCLM_idem]
  have hinner_ur : ⟪e₁, ur⟫_ℝ = 1 := by
    dsimp only [ur, e₁]; rw [inner_smul_right, inner_unitCtrl_chiMulCLM hA1 hB,
      inv_mul_cancel₀ hm_pos.ne']
  have hcost_ur : costIntegral μ₁ absCost ur = ((1 : ℝ) : EReal) := by
    have hnt : ∀ᵐ x ∂μ₁, absCost (ur x) ≠ ⊤ := Eventually.of_forall fun _ ↦ EReal.coe_ne_top _
    have hint : Integrable (fun x ↦ (absCost (ur x)).toReal) μ₁ := by
      simpa [absCost_def] using ((Lp.memLp ur).integrable one_le_two).abs
    have h1 := costIntegral_eq_coe_of_integrable isAdmissibleCost_absCost hnt hint
    have hchar : ∫ y, charFun B y ∂μ₁ = μ₁.real B := by
      simpa using (setIntegral_eq_integral_charFun_mul hB (fun _ ↦ (1 : ℝ))).symm
    have hae : (fun y ↦ (absCost (ur y)).toReal) =ᵐ[μ₁] fun y ↦ (μ₁.real B)⁻¹ * charFun B y := by
      filter_upwards [Lp.coeFn_smul (μ₁.real B)⁻¹ (chiMulCLM μ₁ hB e₁),
        chiMulCLM_coeFn_mul μ₁ hB e₁, unitCtrl_coeFn unitInterval1D hA1] with y hs hchi hy
      rw [absCost_def, EReal.toReal_coe]
      have hy1 : ur y = (μ₁.real B)⁻¹ * charFun B y := by
        dsimp only [ur, e₁]; rw [hs, Pi.smul_apply, smul_eq_mul, hchi, hy, mul_one]
      rw [hy1, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hm_pos.le) (charFun_nonneg_le_one _ _).1)]
    rw [h1, integral_congr_ae hae, integral_const_mul, hchar, inv_mul_cancel₀ hm_pos.ne']
  rw [controlObj_def, hchi_ur, rankOne_norm_sq_sub_two hA1 volume_unitInterval1D.2.2 ur,
    hinner_ur, integral_zero, hcost_ur, ← EReal.coe_add, EReal.coe_eq_coe_iff]; norm_num

/-- **Counterexample to literal `lem_error_est` (`top.tex:937–954`) without `(A4)` or `(A4')`**:
on $\Omega_1 = (0, 1) \subset \mathbb{R}^1$ with $S_1 u = \langle e_1, u \rangle e_1$,
$y_{d,1} = 2 e_1$, $g_1(u) = |u|$, and $\beta_1 \equiv 0$, `(A1)`–`(A3)`, `(A5')`, `(A5)`, and
`(A6)` all hold, $B = \Omega_1$ globally solves `(1.6)` with $DJ(\Omega_1)(x) = 0$ at every
$x \in \Omega_1$, while at $A = \emptyset$, $DJ(\emptyset)(x)$ fails to exist at every
$x \in \Omega_1$, $\bar{H}(p_\emptyset) = \bot$ a.e., and
$J(\emptyset) - J(\Omega_1) = 1 / 2 > 0$. -/
theorem lem_error_est_counterexample :
    let hΩ₁ := volume_unitInterval1D.2.1.nullMeasurableSet (μ := volume.restrict unitInterval1D)
    let e₁ := unitCtrl unitInterval1D isFiniteLebesgueSet_unitInterval1D
    let S₁ := ContinuousLinearMap.smulRight (innerSL ℝ e₁) e₁
    let yd₁ := (2 : ℝ) • e₁; let β₁ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
    (IsFiniteLebesgueSet unitInterval1D ∧ IsAdmissibleCost absCost ∧ HasAdjointSmoothing S₁ ⊤ ∧
      HasSmoothingOperator S₁ yd₁ ⊤ ∧ Integrable β₁ (volume.restrict unitInterval1D)) ∧
    (IsSubproblemMin unitInterval1D S₁ yd₁ absCost β₁ ∅ nullMeasurableSet_empty 0 ∧
      IsSubproblemMin unitInterval1D S₁ yd₁ absCost β₁ unitInterval1D hΩ₁ e₁ ∧
      IsShapeOptimal unitInterval1D S₁ yd₁ absCost β₁ unitInterval1D hΩ₁) ∧
    (∀ x ∈ unitInterval1D,
      HasTopDerivAt unitInterval1D S₁ yd₁ absCost β₁ unitInterval1D hΩ₁ x 0) ∧
    (∀ x ∈ unitInterval1D, ∀ v : ℝ,
      ¬ HasTopDerivAt unitInterval1D S₁ yd₁ absCost β₁ ∅ nullMeasurableSet_empty x v) ∧
    (∀ᵐ x ∂(volume.restrict unitInterval1D),
      minHamiltonian absCost (adjointOf unitInterval1D S₁ yd₁ ∅ nullMeasurableSet_empty 0 x) =
        ⊥) ∧
    valueFunc unitInterval1D S₁ yd₁ absCost β₁ ∅ nullMeasurableSet_empty -
      valueFunc unitInterval1D S₁ yd₁ absCost β₁ unitInterval1D hΩ₁ = 1 / 2 := by
  let μ₁ := volume.restrict unitInterval1D; let hA1 := isFiniteLebesgueSet_unitInterval1D
  let _ : IsFiniteMeasure μ₁ := hA1.isFiniteMeasure_restrict
  let hΩ₁ : NullMeasurableSet unitInterval1D μ₁ := volume_unitInterval1D.2.1.nullMeasurableSet
  let e₁ := unitCtrl unitInterval1D hA1; let S₁ := ContinuousLinearMap.smulRight (innerSL ℝ e₁) e₁
  let yd₁ := (2 : ℝ) • e₁; let β₁ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
  have hA3 := isAdmissibleCost_absCost
  have hA5' : HasAdjointSmoothing S₁ ⊤ := hasAdjointSmoothing_rankOneUnitOp hA1
  have hA5 : HasSmoothingOperator S₁ yd₁ ⊤ := hA5'.toHasSmoothingOperator (by simp) yd₁
  have hA6 : Integrable β₁ μ₁ := integrable_zero _ _ _
  have he_sq : ‖e₁‖ ^ 2 = 1 := by
    rw [norm_sq_unitCtrl, measureReal_def, volume_unitInterval1D.2.2, ENNReal.toReal_one]
  obtain ⟨hmin_empty, hval_empty⟩ :=
    rankOne_empty_min_and_val hA1 volume_unitInterval1D.2.2 hA3 hA6
  have hμ₁_Ω : μ₁.real unitInterval1D = 1 := by
    rw [measureReal_def, Measure.restrict_apply volume_unitInterval1D.2.1, inter_self,
      volume_unitInterval1D.2.2, ENNReal.toReal_one]
  have he1_obj : controlObj unitInterval1D S₁ yd₁ absCost β₁ unitInterval1D hΩ₁ e₁ =
      ((3 / 2 : ℝ) : EReal) := by
    have h := unitInterval1D_scaled_controlObj hΩ₁ (by rw [hμ₁_Ω]; exact zero_lt_one)
    change controlObj unitInterval1D S₁ yd₁ absCost β₁ unitInterval1D hΩ₁
      ((μ₁.real unitInterval1D)⁻¹ • chiMulCLM μ₁ hΩ₁ e₁) = ((3 / 2 : ℝ) : EReal) at h
    rwa [hμ₁_Ω, inv_one, one_smul,
      chiMulCLM_domain_eq_self volume_unitInterval1D.2.1.nullMeasurableSet hΩ₁ e₁] at h
  have hlower_all : ∀ (C : Set (EuclideanSpace ℝ (Fin 1))) (hC : NullMeasurableSet C μ₁)
      (u : Lp ℝ 2 μ₁), ((3 / 2 : ℝ) : EReal) ≤
        controlObj unitInterval1D S₁ yd₁ absCost β₁ C hC u := by
    intro C hC u
    let w := chiMulCLM μ₁ hC u
    have hcost_u : costIntegral μ₁ absCost u = ((∫ x, |u x| ∂μ₁ : ℝ) : EReal) := by
      have hnt : ∀ᵐ x ∂μ₁, absCost (u x) ≠ ⊤ := Eventually.of_forall fun _ ↦ EReal.coe_ne_top _
      have hint : Integrable (fun x ↦ (absCost (u x)).toReal) μ₁ := by
        simpa [absCost_def] using ((Lp.memLp u).integrable one_le_two).abs
      simpa [absCost_def] using costIntegral_eq_coe_of_integrable hA3 hnt hint
    rw [controlObj_def, rankOne_norm_sq_sub_two hA1 volume_unitInterval1D.2.2 w,
      integral_zero, add_zero, hcost_u, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hI_le : ⟪e₁, w⟫_ℝ ≤ ∫ x, |u x| ∂μ₁ := by
      have hI_eq : ⟪e₁, w⟫_ℝ = ∫ x, w x ∂μ₁ := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [unitCtrl_coeFn unitInterval1D hA1] with x hx
        dsimp only [e₁]; rw [RCLike.inner_apply, conj_trivial, hx, mul_one]
      have hw_int : Integrable (fun x ↦ |w x|) μ₁ := ((Lp.memLp w).integrable one_le_two).abs
      have hu_int : Integrable (fun x ↦ |u x|) μ₁ := ((Lp.memLp u).integrable one_le_two).abs
      have hwu : ∫ x, |w x| ∂μ₁ ≤ ∫ x, |u x| ∂μ₁ := by
        refine integral_mono_ae hw_int hu_int ?_
        filter_upwards [chiMulCLM_coeFn_mul μ₁ hC u] with x hx
        dsimp only [w]
        rw [hx, abs_mul, abs_of_nonneg (charFun_nonneg_le_one C x).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (charFun_nonneg_le_one C x).2
      exact (hI_eq ▸ (le_abs_self _).trans abs_integral_le_integral_abs).trans hwu
    nlinarith [sq_nonneg (⟪e₁, w⟫_ℝ - 1)]
  have hmin_Ω₁ : IsSubproblemMin unitInterval1D S₁ yd₁ absCost β₁ unitInterval1D hΩ₁ e₁ :=
    isSubproblemMin_iff.mpr fun u ↦ he1_obj ▸ hlower_all unitInterval1D hΩ₁ u
  have hval_Ω₁ : valueFunc unitInterval1D S₁ yd₁ absCost β₁ unitInterval1D hΩ₁ = 3 / 2 := by
    have h1 := (controlObj_eq_coe_valueFunc_of_isMin hA3 hA6 hmin_Ω₁).2
    rw [he1_obj, EReal.toReal_coe] at h1; exact h1.symm
  have hopt_Ω₁ : IsShapeOptimal unitInterval1D S₁ yd₁ absCost β₁ unitInterval1D hΩ₁ :=
    isShapeOptimal_iff.mpr fun C hC ↦ by
      rw [hval_Ω₁, ← EReal.coe_le_coe_iff, coe_valueFunc_eq_iInf S₁ yd₁ hA3 hA6 hC]
      exact le_iInf (hlower_all C hC)
  have htd_Ω₁ : ∀ x ∈ unitInterval1D,
      HasTopDerivAt unitInterval1D S₁ yd₁ absCost β₁ unitInterval1D hΩ₁ x 0 := by
    intro x hx
    obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp volume_unitInterval1D.1 x hx
    have hev_ball : ∀ᶠ r in 𝓝[>] (0 : ℝ), volume.real (Metric.ball x r) < 1 / 2 :=
      (tendsto_volume_real_ball_nhdsWithin_zero x).eventually (Iio_mem_nhds (by norm_num))
    rw [hasTopDerivAt_iff]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ_pos, hev_ball] with r ⟨_, hrδ⟩ hvol_lt
    have hsub : Metric.ball x r ⊆ unitInterval1D :=
      (Metric.ball_subset_ball hrδ.le).trans hball_sub
    let hCr := nullMeasurableSet_topPerturb (μ := μ₁) hΩ₁ x r
    have hμ₁_Cr : 0 < μ₁.real (topPerturb unitInterval1D x r) := by
      rw [topPerturb_of_mem hx, measureReal_def,
        Measure.restrict_apply (volume_unitInterval1D.2.1.diff measurableSet_ball),
        inter_eq_left.mpr sdiff_subset,
        measure_sdiff hsub measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
        ENNReal.toReal_sub_of_le (measure_mono hsub) (by rw [volume_unitInterval1D.2.2]; simp),
        volume_unitInterval1D.2.2, ENNReal.toReal_one, ← measureReal_def]
      linarith
    have hur_obj := unitInterval1D_scaled_controlObj hCr hμ₁_Cr
    have hle : valueFunc unitInterval1D S₁ yd₁ absCost β₁ (topPerturb unitInterval1D x r) hCr ≤
        3 / 2 := by
      rw [← EReal.coe_le_coe_iff, coe_valueFunc_eq_iInf S₁ yd₁ hA3 hA6 hCr, ← hur_obj]
      exact iInf_le _ _
    have hge : 3 / 2 ≤ valueFunc unitInterval1D S₁ yd₁ absCost β₁
        (topPerturb unitInterval1D x r) hCr := hval_Ω₁ ▸ isShapeOptimal_iff.mp hopt_Ω₁ _ hCr
    have heq : valueFunc unitInterval1D S₁ yd₁ absCost β₁ (topPerturb unitInterval1D x r) hCr =
        3 / 2 := le_antisymm hle hge
    rw [topDerivQuotient_def, heq, hval_Ω₁, sub_self, zero_div]
  have hp_empty : adjointOf unitInterval1D S₁ yd₁ ∅ nullMeasurableSet_empty 0 = (-2 : ℝ) • e₁ := by
    have hst0 : stateOf unitInterval1D S₁ ∅ nullMeasurableSet_empty 0 - yd₁ = -yd₁ := by
      rw [stateOf_def, map_zero, map_zero, zero_sub]
    calc adjointOf unitInterval1D S₁ yd₁ ∅ nullMeasurableSet_empty 0
        = S₁.adjoint (stateOf unitInterval1D S₁ ∅ nullMeasurableSet_empty 0 - yd₁) :=
          adjointOf_def unitInterval1D S₁ yd₁ ∅ nullMeasurableSet_empty 0
      _ = S₁.adjoint (-yd₁) := congrArg (⇑S₁.adjoint) hst0
      _ = S₁ (-yd₁) := rankOneUnitOp_selfAdjoint hA1 (-yd₁)
      _ = (-2 : ℝ) • S₁ e₁ := by dsimp only [yd₁]; rw [← neg_smul, map_smul]
      _ = (-2 : ℝ) • e₁ := by
          congr 1; change ⟪e₁, e₁⟫_ℝ • e₁ = e₁; rw [real_inner_self_eq_norm_sq, he_sq, one_smul]
  have hH_neg2 : minHamiltonian absCost (-2) = ⊥ := by
    have hall : ∀ r : ℝ, minHamiltonian absCost (-2) ≤ (r : EReal) := fun r ↦ by
      rw [minHamiltonian_def]
      refine (iInf_le _ (max 0 (-r))).trans <| ?_
      rw [hamiltonian_def, absCost_def, abs_of_nonneg (le_max_left 0 (-r)), ← EReal.coe_add,
        EReal.coe_le_coe_iff]; linarith [le_max_right 0 (-r)]
    induction h : minHamiltonian absCost (-2) with
    | bot => rfl
    | top => exfalso; exact (EReal.coe_lt_top 0).not_ge (h ▸ hall 0)
    | coe r => exfalso; have hr := hall (r - 1); rw [h, EReal.coe_le_coe_iff] at hr; linarith
  have hH_ae : ∀ᵐ x ∂μ₁, minHamiltonian absCost
      (adjointOf unitInterval1D S₁ yd₁ ∅ nullMeasurableSet_empty 0 x) = ⊥ := by
    filter_upwards [Lp.coeFn_smul (-2 : ℝ) e₁, unitCtrl_coeFn unitInterval1D hA1] with x hs he
    have hx : adjointOf unitInterval1D S₁ yd₁ ∅ nullMeasurableSet_empty 0 x = -2 := by
      rw [hp_empty]; dsimp only [e₁]; rw [hs, Pi.smul_apply, smul_eq_mul, he, mul_one]
    rw [hx, hH_neg2]
  have hno_td : ∀ x ∈ unitInterval1D, ∀ v : ℝ,
      ¬ HasTopDerivAt unitInterval1D S₁ yd₁ absCost β₁ ∅ nullMeasurableSet_empty x v := by
    intro x hx v htd
    obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp volume_unitInterval1D.1 x hx
    have hbound : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        topDerivQuotient unitInterval1D S₁ yd₁ absCost β₁ ∅ nullMeasurableSet_empty x r *
          volume.real (Metric.ball x r) ≤ -(1 / 2 : ℝ) := by
      filter_upwards [Ioo_mem_nhdsGT hδ_pos] with r ⟨hr0, hrδ⟩
      have hsub : Metric.ball x r ⊆ unitInterval1D :=
        (Metric.ball_subset_ball hrδ.le).trans hball_sub
      have hmr_pos : 0 < volume.real (Metric.ball x r) :=
        ENNReal.toReal_pos (measure_ball_pos volume x hr0).ne' measure_ball_lt_top.ne
      let hBr := nullMeasurableSet_topPerturb (μ := μ₁) nullMeasurableSet_empty x r
      have hμ₁_Br : μ₁.real (topPerturb ∅ x r) = volume.real (Metric.ball x r) := by
        rw [topPerturb_of_notMem (notMem_empty x), empty_union, measureReal_def,
          Measure.restrict_apply measurableSet_ball, inter_eq_left.mpr hsub, ← measureReal_def]
      have hur_obj := unitInterval1D_scaled_controlObj hBr (by rw [hμ₁_Br]; exact hmr_pos)
      have hval_le : valueFunc unitInterval1D S₁ yd₁ absCost β₁ (topPerturb ∅ x r) hBr ≤ 3 / 2 := by
        rw [← EReal.coe_le_coe_iff, coe_valueFunc_eq_iInf S₁ yd₁ hA3 hA6 hBr, ← hur_obj]
        exact iInf_le _ _
      change valueFunc unitInterval1D S₁ yd₁ absCost β₁ ∅ nullMeasurableSet_empty = 2 at hval_empty
      rw [topDerivQuotient_def, div_mul_cancel₀ _ hmr_pos.ne', hval_empty]; linarith
    have hprod_lim : Tendsto (fun r ↦ topDerivQuotient unitInterval1D S₁ yd₁ absCost β₁
        ∅ nullMeasurableSet_empty x r * volume.real (Metric.ball x r)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using (hasTopDerivAt_iff.mp htd).mul
        (tendsto_volume_real_ball_nhdsWithin_zero x)
    linarith [le_of_tendsto hprod_lim hbound]
  change valueFunc unitInterval1D S₁ yd₁ absCost β₁ ∅ nullMeasurableSet_empty = 2 at hval_empty
  exact ⟨⟨hA1, hA3, hA5', hA5, hA6⟩, ⟨hmin_empty, hmin_Ω₁, hopt_Ω₁⟩, htd_Ω₁, hno_td, hH_ae,
    by rw [hval_empty, hval_Ω₁]; norm_num⟩

end ErrorEstimateCounterexample

end Papers.arxiv_2211_12246

end

end
