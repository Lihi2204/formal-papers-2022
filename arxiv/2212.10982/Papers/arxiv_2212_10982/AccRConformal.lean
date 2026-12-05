module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mancho Manev, "Yamabe Solitons on Conformal
   Almost Contact Complex Riemannian Manifolds with Vertical Torse-Forming Vector Field",
   arXiv:2212.10982 (v1), https://arxiv.org/abs/2212.10982, DOI:
   https://doi.org/10.3390/axioms12010044. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Contact.BMetric
public import PaperLib.Geometry.Contact.BMetricCurvature
public import PaperLib.Geometry.Contact.BMetricGMG

/-!
# Contact Conformal (accR) Transformations of Almost Contact B-Metric Manifolds

Formalization of Section 2 (structures, class `𝓕₁`, accR transformations, metric inversion,
auxiliary 1-forms `α` and `β`, and covariant Lie derivative) of Manev (`arXiv:2212.10982v1`).

## Main declarations

- **GMG main class `𝓕₁`**:
  `IsF1`, `isF1_def`, `isF1_iff`, `isF1_iff_isGMGBasicClass_zero`.
- **Contact conformal (accR) transformation**:
  `accRBarMetricBilin`, `accRBarMetricBilin_def`, `accRBarMetricBilin_apply`,
  `accRTransform`, `accRTransform_φ`, `accRTransform_ξ`, `accRTransform_η`,
  `accRTransform_metric_apply`, `accRTransform_halfDim`, `accRTransform_horizProj`,
  `accRTransform_associatedMetric_apply`.
- **Metric inversion & auxiliary 1-forms**:
  `accRTransform_metric_φ_φ`, `accRTransform_metric_φ_right`, `metric_φ_φ_eq_accRTransform`,
  `metric_φ_right_eq_accRTransform`, `accRAlpha`, `accRAlpha_def`, `accRAlpha_apply`,
  `accRBeta`, `accRBeta_def`, `accRBeta_apply`, `accRAlpha_φ_φ_add_accRBeta_φ`,
  `accRAlpha_φ_sub_accRBeta_φ_φ`.
- **Covariant expression for the Lie derivative of `ḡ`**:
  `lieDerivMetric_eq_cov`, `accRTransform_lieDerivMetric_ξ_eq_cov`.

## Source correspondence

- `main.tex` (`arXiv:2212.10982v1`, Section 2):
  - `\label{str}`, `\label{g}`, `\label{tg}`, `\label{F=nfi}`, `\label{F-prop}`,
    `\label{FXieta}`, `\label{tataom}`, `\label{tataom=id}`: verified directly on
    `TauCeti.Manifold.AlmostContactBMetricStructure`.
  - `\label{Fi-Ico-F1F5}` (`F¹` component): `IsF1`, `isF1_iff_isGMGBasicClass_zero`.
  - `\label{cct}`: `accRBarMetricBilin`, `accRTransform` and evaluation lemmas.
  - `\label{gbarg}`, `\label{gbarg2}`: `accRTransform_metric_φ_φ`,
    `accRTransform_metric_φ_right`, `metric_φ_φ_eq_accRTransform`,
    `metric_φ_right_eq_accRTransform`.
  - `\label{albt}`, `\label{albt2}`: `accRAlpha`, `accRBeta`, `accRAlpha_φ_φ_add_accRBeta_φ`,
    `accRAlpha_φ_sub_accRBeta_φ_φ`.
  - `\label{L1}`: `lieDerivMetric_eq_cov`, `accRTransform_lieDerivMetric_ξ_eq_cov`.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2212_10982

open TauCeti.Manifold

section ClassF1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : AlmostContactBMetricStructure I M)

/-- An almost contact B-metric manifold belongs to the GMG main class `𝓕₁` if its fundamental
tensor `F` coincides with the first GMG component `F¹`. -/
@[expose] def IsF1 : Prop :=
  ∀ (x : M) (u v w : TangentSpace I x), S.tensorF x u v w = S.gmgComponent 0 x u v w

theorem isF1_def :
    IsF1 S ↔
      ∀ (x : M) (u v w : TangentSpace I x), S.tensorF x u v w = S.gmgComponent 0 x u v w := by
  rfl

@[simp, grind =] theorem isF1_iff :
    IsF1 S ↔
      ∀ (x : M) (u v w : TangentSpace I x), S.tensorF x u v w = S.gmgComponent 0 x u v w := by
  rfl

private lemma gmgComponent_zero_horiz (x : M) (u v w : TangentSpace I x) :
    S.gmgComponent 0 x (S.horizProj x u) (S.horizProj x v) (S.horizProj x w) =
      S.gmgComponent 0 x u v w := by
  have hp_φ (a : TangentSpace I x) : S.φ x (S.horizProj x a) = S.φ x a := S.φ_horizProj x a
  have hm_φ (a b : TangentSpace I x) :
      S.metric x (S.horizProj x a) (S.φ x b) = S.metric x a (S.φ x b) := by
    rw [S.horizProj_apply, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
      S.metric_ξ_apply, S.η_φ, mul_zero, sub_zero]
  rw [S.gmgComponent_zero, S.gmgComponent_zero, hp_φ, hp_φ, hp_φ, hm_φ, hm_φ]

private lemma gmgComponent_two_eq_zero_of_isF1 (h1 : IsF1 S) (x : M)
    (u v w : TangentSpace I x) : S.gmgComponent 2 x u v w = 0 := by
  let u' := S.horizProj x u; let v' := S.horizProj x v; let w' := S.horizProj x w
  have hu' : S.η x u' = 0 := S.η_horizProj x u
  have hv' : S.η x v' = 0 := S.η_horizProj x v
  have hw' : S.η x w' = 0 := S.η_horizProj x w
  have hpφ (a : TangentSpace I x) : S.horizProj x (S.φ x a) = S.φ x a := by
    simp [AlmostContactBMetricStructure.horizProj_apply]
  have hφφ (a : TangentSpace I x) (ha : S.η x a = 0) : S.φ x (S.φ x a) = -a := by
    rw [S.φ_apply_φ, ha, zero_smul, add_zero]
  have hφφφ (a : TangentSpace I x) : S.φ x (S.φ x (S.φ x a)) = -S.φ x a := by
    rw [S.φ_apply_φ, S.η_φ, zero_smul, add_zero]
  have h1a : S.metric x (S.φ x (S.φ x v')) (S.φ x (S.φ x w')) =
      -S.metric x (S.φ x v') (S.φ x w') := by
    simp only [hφφ v' hv', hφφ w' hw', map_neg, neg_apply, neg_neg,
      S.metric_φ_φ' x v' w', hv', zero_mul, add_zero]
  have h1b : S.metric x (S.φ x v') (S.φ x (S.φ x w')) = -S.metric x v' (S.φ x w') := by
    rw [hφφ w' hw', map_neg, S.metric_φ_apply]
  have h1c : S.metric x (S.φ x (S.φ x v')) (S.φ x u') = -S.metric x v' (S.φ x u') := by
    simp only [hφφ v' hv', map_neg, neg_apply]
  have h1d : S.metric x (S.φ x v') (S.φ x u') = S.metric x (S.φ x u') (S.φ x v') :=
    S.metric.apply_comm x _ _
  have h2a : S.metric x (S.φ x (S.φ x w')) (S.φ x u') = -S.metric x w' (S.φ x u') := by
    simp only [hφφ w' hw', map_neg, neg_apply]
  have h2b : S.metric x (S.φ x w') (S.φ x u') = S.metric x (S.φ x u') (S.φ x w') :=
    S.metric.apply_comm x _ _
  have h2c : S.metric x (S.φ x (S.φ x w')) (S.φ x (S.φ x v')) =
      -S.metric x (S.φ x w') (S.φ x v') := by
    simp only [hφφ w' hw', hφφ v' hv', map_neg, neg_apply, neg_neg,
      S.metric_φ_φ' x w' v', hw', zero_mul, add_zero]
  have h2d : S.metric x (S.φ x w') (S.φ x (S.φ x v')) = -S.metric x w' (S.φ x v') := by
    rw [hφφ v' hv', map_neg, S.metric_φ_apply]
  have hsym_φ (a b : TangentSpace I x) : S.metric x b (S.φ x a) = S.metric x a (S.φ x b) := by
    rw [S.metric.apply_comm, S.metric_φ_apply]
  have hsym_φφ (a b : TangentSpace I x) :
      S.metric x (S.φ x b) (S.φ x a) = S.metric x (S.φ x a) (S.φ x b) :=
    S.metric.apply_comm x _ _
  rw [S.gmgComponent_two, hpφ v, hpφ w, ← S.φ_horizProj x v, ← S.φ_horizProj x w]
  change (1 / 4 : ℝ) * (2 * S.tensorF x u' v' w' - S.tensorF x v' w' u' -
    S.tensorF x w' u' v' - S.tensorF x (S.φ x v') (S.φ x w') u' -
    S.tensorF x (S.φ x w') u' (S.φ x v')) = 0
  rw [h1 x u' v' w', h1 x v' w' u', h1 x w' u' v',
    h1 x (S.φ x v') (S.φ x w') u', h1 x (S.φ x w') u' (S.φ x v'),
    S.gmgComponent_zero, S.gmgComponent_zero, S.gmgComponent_zero,
    S.gmgComponent_zero, S.gmgComponent_zero,
    h1a, h1b, h1c, h2a, h2c, h2d, hφφφ v', hφφφ w',
    map_neg, map_neg, hsym_φ u' v', hsym_φ u' w', hsym_φ v' w', hsym_φφ u' v', hsym_φφ u' w']
  ring

/-- Characterization of `𝓕₁`: `IsF1 S` is equivalent to `S.IsGMGBasicClass 0` in every
dimension. -/
theorem isF1_iff_isGMGBasicClass_zero : IsF1 S ↔ S.IsGMGBasicClass 0 := by
  refine ⟨fun h1 ↦ (S.isGMGBasicClass_iff 0).mpr fun j hj x u v w ↦ ?_,
    fun h0 x u v w ↦ h0.tensorF_eq x u v w⟩
  have hF0 (a b c : TangentSpace I x) :
      S.tensorF x a b c = S.gmgComponent 0 x a b c := h1 x a b c
  have hξ (y : M) (b c : TangentSpace I y) : S.tensorF y (S.ξ y) b c = 0 := by
    rw [h1 y, S.gmgComponent_ξ_left (by decide)]
  have hξ_right (a b : TangentSpace I x) : S.tensorF x a b (S.ξ x) = 0 := by
    simp only [hF0, S.gmgComponent_zero, S.φ_ξ, map_zero, mul_zero, zero_add, S.φ_apply_φ]
    ring
  have hB (a b : TangentSpace I x) :
      S.tensorF x (S.horizProj x a) (S.horizProj x b) (S.ξ x) = 0 := hξ_right _ _
  have hθξ : S.leeFormTheta x (S.ξ x) = 0 := by
    rw [S.leeFormTheta_def]
    have h0 : LinearMap.BilinForm.comp (LinearMap.mk₂ ℝ (fun a b ↦ S.tensorF x a b (S.ξ x))
          (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
          (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)) (S.horizProj x) (S.horizProj x) = 0 := by
      ext a b; exact hB a b
    change (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x) _ = 0
    rw [h0, LinearMap.BilinForm.metricTrace_zero]
  have hθsξ : S.leeFormThetaStar x (S.ξ x) = 0 := by
    rw [S.leeFormThetaStar_def]
    have h0 : LinearMap.BilinForm.compRight (LinearMap.mk₂ ℝ (fun a b ↦ S.tensorF x a b (S.ξ x))
          (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
          (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)) (S.φ x) = 0 := by
      ext a b; exact hξ_right a (S.φ x b)
    change (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x) _ = 0
    rw [h0, LinearMap.BilinForm.metricTrace_zero]
  have h3 : S.gmgComponent 3 x u v w = 0 := by rw [S.gmgComponent_three, hθξ]; simp
  have h4 : S.gmgComponent 4 x u v w = 0 := by rw [S.gmgComponent_four, hθsξ]; simp
  have h910 := (S.gmgComponent_nine_and_ten_eq_zero_iff.mpr hξ) x u v w
  fin_cases j
  · exact (hj rfl).elim
  · change S.gmgComponent 1 x u v w = 0
    rw [S.gmgComponent_one, hF0, gmgComponent_zero_horiz, gmgComponent_two_eq_zero_of_isF1 S h1]
    ring
  · exact gmgComponent_two_eq_zero_of_isF1 S h1 x u v w
  · exact h3
  · exact h4
  · change S.gmgComponent 5 x u v w = 0
    rw [S.gmgComponent_five, hB, hB, hB, hB, hB, hB, hB, hB, h3, h4]; ring
  · change S.gmgComponent 6 x u v w = 0
    rw [S.gmgComponent_six, hB, hB, hB, hB, hB, hB, hB, hB]; ring
  · change S.gmgComponent 7 x u v w = 0
    rw [S.gmgComponent_seven, hB, hB, hB, hB, hB, hB, hB, hB]; ring
  · change S.gmgComponent 8 x u v w = 0
    rw [S.gmgComponent_eight, hB, hB, hB, hB, hB, hB, hB, hB]; ring
  · exact h910.1
  · exact h910.2

end ClassF1

section AccRTransform

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : AlmostContactBMetricStructure I M) (u v w : M → ℝ)

/-- Pointwise contactly conformally transformed B-metric `ḡ_x` at `x : M` associated to functions
`(u, v, w)`:
`ḡ = e^{2u} cos(2v) g + e^{2u} sin(2v) g̃ + (e^{2w} - e^{2u} cos(2v) - e^{2u} sin(2v)) η ⊗ η`. -/
@[expose] def accRBarMetricBilin (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (Real.exp (2 * u x) * Real.cos (2 * v x)) • S.metric x +
    (Real.exp (2 * u x) * Real.sin (2 * v x)) • S.associatedMetric x +
    (Real.exp (2 * w x) - Real.exp (2 * u x) * Real.cos (2 * v x) -
      Real.exp (2 * u x) * Real.sin (2 * v x)) • S.etaTensor x

theorem accRBarMetricBilin_def (x : M) :
    accRBarMetricBilin S u v w x =
      (Real.exp (2 * u x) * Real.cos (2 * v x)) • S.metric x +
        (Real.exp (2 * u x) * Real.sin (2 * v x)) • S.associatedMetric x +
        (Real.exp (2 * w x) - Real.exp (2 * u x) * Real.cos (2 * v x) -
          Real.exp (2 * u x) * Real.sin (2 * v x)) • S.etaTensor x := by
  rfl

@[simp, grind =] theorem accRBarMetricBilin_apply (x : M) (X Y : TangentSpace I x) :
    accRBarMetricBilin S u v w x X Y =
      Real.exp (2 * u x) * Real.cos (2 * v x) * S.metric x X Y +
        Real.exp (2 * u x) * Real.sin (2 * v x) * S.metric x X (S.φ x Y) +
        (Real.exp (2 * w x) - Real.exp (2 * u x) * Real.cos (2 * v x)) *
          (S.η x X * S.η x Y) := by
  rw [accRBarMetricBilin_def]
  simp only [add_apply, smul_apply, smul_eq_mul, S.associatedMetric_apply, S.etaTensor_apply]
  ring

/-- The `g`-symmetric endomorphism `Φ_x : T_x M →ₗ[ℝ] T_x M` representing the transformed
B-metric `ḡ_x(X, Y) = g_x(Φ_x X, Y)` under an accR transformation with parameters `(u, v, w)`. -/
def accRMetricEndo (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  (Real.exp (2 * u x) * Real.cos (2 * v x)) • LinearMap.id +
    (Real.exp (2 * u x) * Real.sin (2 * v x)) • S.φ x +
    (Real.exp (2 * w x) - Real.exp (2 * u x) * Real.cos (2 * v x)) •
      (S.η x).smulRight (S.ξ x)

/-- The inverse endomorphism `Φ_x⁻¹ : T_x M →ₗ[ℝ] T_x M` of `accRMetricEndo`, obtained by
negating `(u, v, w)` (`\label{ttbartt0=g-1}`). -/
def accRMetricEndoInv (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  (Real.exp (-2 * u x) * Real.cos (2 * v x)) • LinearMap.id -
    (Real.exp (-2 * u x) * Real.sin (2 * v x)) • S.φ x +
    (Real.exp (-2 * w x) - Real.exp (-2 * u x) * Real.cos (2 * v x)) •
      (S.η x).smulRight (S.ξ x)

lemma accRMetricEndo_apply (x : M) (X : TangentSpace I x) :
    accRMetricEndo S u v w x X =
      (Real.exp (2 * u x) * Real.cos (2 * v x)) • X +
        (Real.exp (2 * u x) * Real.sin (2 * v x)) • S.φ x X +
        ((Real.exp (2 * w x) - Real.exp (2 * u x) * Real.cos (2 * v x)) * S.η x X) • S.ξ x := by
  simp [accRMetricEndo, mul_smul]

lemma accRMetricEndoInv_apply (x : M) (X : TangentSpace I x) :
    accRMetricEndoInv S u v w x X =
      (Real.exp (-2 * u x) * Real.cos (2 * v x)) • X -
        (Real.exp (-2 * u x) * Real.sin (2 * v x)) • S.φ x X +
        ((Real.exp (-2 * w x) - Real.exp (-2 * u x) * Real.cos (2 * v x)) * S.η x X) • S.ξ x := by
  simp [accRMetricEndoInv, mul_smul]

lemma accRMetricEndo_inv (x : M) (X : TangentSpace I x) :
    accRMetricEndo S u v w x (accRMetricEndoInv S u v w x X) = X := by
  have heu : Real.exp (2 * u x) * Real.exp (-2 * u x) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hew : Real.exp (2 * w x) * Real.exp (-2 * w x) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have htrig : Real.cos (2 * v x) ^ 2 + Real.sin (2 * v x) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (2 * v x)
  rw [accRMetricEndoInv_apply, accRMetricEndo_apply]
  simp only [map_add, map_sub, map_smul, S.φ_apply_φ, S.φ_ξ, S.η_φ, S.η_ξ, smul_zero,
    smul_eq_mul, add_zero, mul_one]
  calc
    (Real.exp (2 * u x) * Real.cos (2 * v x)) •
          ((Real.exp (-2 * u x) * Real.cos (2 * v x)) • X -
            (Real.exp (-2 * u x) * Real.sin (2 * v x)) • S.φ x X +
            ((Real.exp (-2 * w x) - Real.exp (-2 * u x) * Real.cos (2 * v x)) * S.η x X) • S.ξ x) +
        (Real.exp (2 * u x) * Real.sin (2 * v x)) •
          ((Real.exp (-2 * u x) * Real.cos (2 * v x)) • S.φ x X -
            (Real.exp (-2 * u x) * Real.sin (2 * v x)) • (-X + S.η x X • S.ξ x)) +
        ((Real.exp (2 * w x) - Real.exp (2 * u x) * Real.cos (2 * v x)) *
          ((Real.exp (-2 * u x) * Real.cos (2 * v x)) * S.η x X -
            Real.exp (-2 * u x) * Real.sin (2 * v x) * 0 +
            (Real.exp (-2 * w x) - Real.exp (-2 * u x) * Real.cos (2 * v x)) * S.η x X)) • S.ξ x
      = ((Real.exp (2 * u x) * Real.exp (-2 * u x)) *
          (Real.cos (2 * v x) ^ 2 + Real.sin (2 * v x) ^ 2)) • X +
        (((Real.exp (2 * w x) * Real.exp (-2 * w x)) -
          (Real.exp (2 * u x) * Real.exp (-2 * u x)) *
            (Real.cos (2 * v x) ^ 2 + Real.sin (2 * v x) ^ 2)) * S.η x X) • S.ξ x := by module
    _ = X := by rw [heu, hew, htrig]; module

lemma inv_accRMetricEndo (x : M) (X : TangentSpace I x) :
    accRMetricEndoInv S u v w x (accRMetricEndo S u v w x X) = X := by
  have heu : Real.exp (-2 * u x) * Real.exp (2 * u x) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hew : Real.exp (-2 * w x) * Real.exp (2 * w x) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have htrig : Real.cos (2 * v x) ^ 2 + Real.sin (2 * v x) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (2 * v x)
  rw [accRMetricEndo_apply, accRMetricEndoInv_apply]
  simp only [map_add, map_smul, S.φ_apply_φ, S.φ_ξ, S.η_φ, S.η_ξ, smul_zero,
    smul_eq_mul, add_zero, mul_one]
  calc
    (Real.exp (-2 * u x) * Real.cos (2 * v x)) •
          ((Real.exp (2 * u x) * Real.cos (2 * v x)) • X +
            (Real.exp (2 * u x) * Real.sin (2 * v x)) • S.φ x X +
            ((Real.exp (2 * w x) - Real.exp (2 * u x) * Real.cos (2 * v x)) * S.η x X) • S.ξ x) -
        (Real.exp (-2 * u x) * Real.sin (2 * v x)) •
          ((Real.exp (2 * u x) * Real.cos (2 * v x)) • S.φ x X +
            (Real.exp (2 * u x) * Real.sin (2 * v x)) • (-X + S.η x X • S.ξ x)) +
        ((Real.exp (-2 * w x) - Real.exp (-2 * u x) * Real.cos (2 * v x)) *
          ((Real.exp (2 * u x) * Real.cos (2 * v x)) * S.η x X +
            Real.exp (2 * u x) * Real.sin (2 * v x) * 0 +
            (Real.exp (2 * w x) - Real.exp (2 * u x) * Real.cos (2 * v x)) * S.η x X)) • S.ξ x
      = ((Real.exp (-2 * u x) * Real.exp (2 * u x)) *
          (Real.cos (2 * v x) ^ 2 + Real.sin (2 * v x) ^ 2)) • X +
        (((Real.exp (-2 * w x) * Real.exp (2 * w x)) -
          (Real.exp (-2 * u x) * Real.exp (2 * u x)) *
            (Real.cos (2 * v x) ^ 2 + Real.sin (2 * v x) ^ 2)) * S.η x X) • S.ξ x := by module
    _ = X := by rw [heu, hew, htrig]; module

lemma accRBarMetricBilin_eq_compLeft (x : M) :
    (accRBarMetricBilin S u v w x).toBilinForm =
      (S.metric x).toBilinForm.compLeft (accRMetricEndo S u v w x) := by
  ext X Y
  simp only [ContinuousLinearMap.toBilinForm_apply, accRBarMetricBilin_apply,
    LinearMap.BilinForm.compLeft_apply, accRMetricEndo_apply, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, S.metric_ξ_apply, S.metric_φ_apply]
  ring

lemma isSymm_accRBarMetricBilin (x : M) :
    (accRBarMetricBilin S u v w x).toBilinForm.IsSymm := by
  refine ⟨fun X Y ↦ ?_⟩
  simp only [ContinuousLinearMap.toBilinForm_apply, accRBarMetricBilin_apply,
    S.metric.apply_comm x X Y, S.metric.apply_comm x X (S.φ x Y), S.metric_φ_apply,
    mul_comm (S.η x X) (S.η x Y)]

lemma nondegenerate_accRBarMetricBilin (x : M) :
    (accRBarMetricBilin S u v w x).toBilinForm.Nondegenerate := by
  rw [accRBarMetricBilin_eq_compLeft]
  refine ⟨fun X hX ↦ ?_, fun Y hY ↦ ?_⟩
  · have h0 : accRMetricEndo S u v w x X = 0 := (S.metric.nondegenerate x).1 _ hX
    rw [← inv_accRMetricEndo S u v w x X, h0, map_zero]
  · have h0 : Y = 0 := (S.metric.nondegenerate x).2 Y fun Z ↦ by
      have hz := hY (accRMetricEndoInv S u v w x Z)
      simpa only [LinearMap.BilinForm.compLeft_apply, accRMetricEndo_inv] using hz
    exact h0

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
lemma contMDiff_exp_two (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ Real.exp (2 * f x)) :=
  (Real.contDiff_exp.of_le le_top).comp_contMDiff (contMDiff_const.mul hf)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
lemma contMDiff_cos_two (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ Real.cos (2 * f x)) :=
  (Real.contDiff_cos.of_le le_top).comp_contMDiff (contMDiff_const.mul hf)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
lemma contMDiff_sin_two (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ Real.sin (2 * f x)) :=
  (Real.contDiff_sin.of_le le_top).comp_contMDiff (contMDiff_const.mul hf)

/-- The **contact conformal (accR) transformation** of an almost contact B-metric structure `S`
by smooth functions `(u, v, w)`, yielding `(φ, e^{-w} ξ, e^w η, ḡ)`. -/
@[expose] def accRTransform (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    (hw : ContMDiff I 𝓘(ℝ) ∞ w) : AlmostContactBMetricStructure I M where
  toAlmostContact x :=
    { φ := S.φ x
      ξ := Real.exp (-w x) • S.ξ x
      η := Real.exp (w x) • S.η x
      η_ξ := by
        simp only [LinearMap.smul_apply, map_smul, smul_eq_mul, S.η_ξ, mul_one]
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      φ_apply_φ X := by
        rw [S.φ_apply_φ]
        simp only [LinearMap.smul_apply, smul_eq_mul, smul_smul]
        have he : Real.exp (w x) * Real.exp (-w x) = 1 := by
          rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        rw [mul_right_comm (Real.exp (w x)) (S.η x X) (Real.exp (-w x)), he, one_mul] }
  metric :=
    { toContMDiffSection :=
        ⟨accRBarMetricBilin S u v w, by
          have hp : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ Real.exp (2 * u x) * Real.cos (2 * v x)) :=
            (contMDiff_exp_two u hu).mul (contMDiff_cos_two v hv)
          have hq : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ Real.exp (2 * u x) * Real.sin (2 * v x)) :=
            (contMDiff_exp_two u hu).mul (contMDiff_sin_two v hv)
          have hr : ContMDiff I 𝓘(ℝ) ∞
              (fun x ↦ Real.exp (2 * w x) - Real.exp (2 * u x) * Real.cos (2 * v x) -
                Real.exp (2 * u x) * Real.sin (2 * v x)) :=
            ((contMDiff_exp_two w hw).sub hp).sub hq
          exact ((hp.smul_section S.metric.contMDiff).add_section
            (hq.smul_section S.associatedMetric.contMDiff)).add_section
            (hr.smul_section S.contMDiff_etaTensor)⟩
      symm := isSymm_accRBarMetricBilin S u v w
      nondegenerate := nondegenerate_accRBarMetricBilin S u v w }
  contMDiff_ξ :=
    ((Real.contDiff_exp.of_le le_top).comp_contMDiff hw.neg).smul_section S.contMDiff_ξ
  contMDiff_φ := S.contMDiff_φ
  metric_φ_φ x X Y := by
    change accRBarMetricBilin S u v w x (S.φ x X) (S.φ x Y) =
      -accRBarMetricBilin S u v w x X Y + (Real.exp (w x) * S.η x X) * (Real.exp (w x) * S.η x Y)
    have hew : Real.exp (w x) * Real.exp (w x) = Real.exp (2 * w x) := by
      rw [← Real.exp_add]; ring_nf
    rw [accRBarMetricBilin_apply, accRBarMetricBilin_apply, S.metric_φ_φ', S.η_φ,
      zero_mul, S.φ_apply_φ, map_add, map_neg, map_smul, smul_eq_mul,
      S.metric_apply_ξ, S.η_φ, mul_zero, add_zero, S.metric_φ_apply]
    calc
      Real.exp (2 * u x) * Real.cos (2 * v x) * (-S.metric x X Y + S.η x X * S.η x Y) +
          Real.exp (2 * u x) * Real.sin (2 * v x) * (-S.metric x X (S.φ x Y)) +
          (Real.exp (2 * w x) - Real.exp (2 * u x) * Real.cos (2 * v x)) * 0
        = -(Real.exp (2 * u x) * Real.cos (2 * v x) * S.metric x X Y +
            Real.exp (2 * u x) * Real.sin (2 * v x) * S.metric x X (S.φ x Y) +
            (Real.exp (2 * w x) - Real.exp (2 * u x) * Real.cos (2 * v x)) *
              (S.η x X * S.η x Y)) +
          (Real.exp (w x) * Real.exp (w x)) * (S.η x X * S.η x Y) := by rw [hew]; ring
      _ = _ := by ring

section Eval

variable {u v w} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hv : ContMDiff I 𝓘(ℝ) ∞ v)
  (hw : ContMDiff I 𝓘(ℝ) ∞ w)

@[simp, grind =] theorem accRTransform_φ (x : M) :
    (accRTransform S u v w hu hv hw).φ x = S.φ x := by rfl

@[simp, grind =] theorem accRTransform_ξ (x : M) :
    (accRTransform S u v w hu hv hw).ξ x = Real.exp (-w x) • S.ξ x := by rfl

@[simp, grind =] theorem accRTransform_η (x : M) (X : TangentSpace I x) :
    (accRTransform S u v w hu hv hw).η x X = Real.exp (w x) * S.η x X := by rfl

@[simp, grind =] theorem accRTransform_metric_apply (x : M) (X Y : TangentSpace I x) :
    (accRTransform S u v w hu hv hw).metric x X Y =
      Real.exp (2 * u x) * Real.cos (2 * v x) * S.metric x X Y +
        Real.exp (2 * u x) * Real.sin (2 * v x) * S.metric x X (S.φ x Y) +
        (Real.exp (2 * w x) - Real.exp (2 * u x) * Real.cos (2 * v x)) *
          (S.η x X * S.η x Y) := by
  exact accRBarMetricBilin_apply S u v w x X Y

@[simp] theorem accRTransform_halfDim :
    (accRTransform S u v w hu hv hw).halfDim = S.halfDim := by
  rw [AlmostContactBMetricStructure.halfDim_def, AlmostContactBMetricStructure.halfDim_def]

theorem accRTransform_horizProj (x : M) (X : TangentSpace I x) :
    (accRTransform S u v w hu hv hw).horizProj x X = S.horizProj x X := by
  rw [AlmostContactBMetricStructure.horizProj_apply, AlmostContactBMetricStructure.horizProj_apply,
    accRTransform_η, accRTransform_ξ, smul_smul]
  have he : Real.exp (w x) * S.η x X * Real.exp (-w x) = S.η x X := by
    rw [mul_right_comm, ← Real.exp_add]; ring_nf; simp
  rw [he]

theorem accRTransform_associatedMetric_apply (x : M) (X Y : TangentSpace I x) :
    (accRTransform S u v w hu hv hw).associatedMetric x X Y =
      Real.exp (2 * u x) * Real.cos (2 * v x) * S.metric x X (S.φ x Y) +
        Real.exp (2 * u x) * Real.sin (2 * v x) * S.metric x (S.φ x X) (S.φ x Y) +
        Real.exp (2 * w x) * (S.η x X * S.η x Y) := by
  have hew : Real.exp (w x) * Real.exp (w x) = Real.exp (2 * w x) := by
    rw [← Real.exp_add]; ring_nf
  rw [AlmostContactBMetricStructure.associatedMetric_apply, accRTransform_metric_apply,
    accRTransform_φ, accRTransform_η, accRTransform_η, S.η_φ, mul_zero,
    S.φ_apply_φ, map_add, map_neg, map_smul, smul_eq_mul, S.metric_apply_ξ,
    S.metric_φ_φ' x X Y]
  calc
    Real.exp (2 * u x) * Real.cos (2 * v x) * S.metric x X (S.φ x Y) +
        Real.exp (2 * u x) * Real.sin (2 * v x) * (-S.metric x X Y + S.η x Y * S.η x X) +
        (Real.exp (2 * w x) - Real.exp (2 * u x) * Real.cos (2 * v x)) * 0 +
        Real.exp (w x) * S.η x X * (Real.exp (w x) * S.η x Y)
      = _ := by rw [← hew]; ring

/-- Forward relation for `ḡ(φ X, φ Y)` under an accR transformation. -/
theorem accRTransform_metric_φ_φ (x : M) (X Y : TangentSpace I x) :
    (accRTransform S u v w hu hv hw).metric x (S.φ x X) (S.φ x Y) =
      Real.exp (2 * u x) * Real.cos (2 * v x) * S.metric x (S.φ x X) (S.φ x Y) -
        Real.exp (2 * u x) * Real.sin (2 * v x) * S.metric x X (S.φ x Y) := by
  simp only [accRTransform_metric_apply, S.η_φ, mul_zero, add_zero, S.φ_apply_φ,
    map_add, map_neg, map_smul, smul_eq_mul, S.φ_ξ, map_zero, S.metric_φ_apply]
  ring

/-- Forward relation for `ḡ(X, φ Y)` under an accR transformation. -/
theorem accRTransform_metric_φ_right (x : M) (X Y : TangentSpace I x) :
    (accRTransform S u v w hu hv hw).metric x X (S.φ x Y) =
      Real.exp (2 * u x) * Real.cos (2 * v x) * S.metric x X (S.φ x Y) +
        Real.exp (2 * u x) * Real.sin (2 * v x) * S.metric x (S.φ x X) (S.φ x Y) := by
  simp only [accRTransform_metric_apply, S.η_φ, mul_zero, add_zero,
    S.φ_apply_φ, map_add, map_neg, map_smul, smul_eq_mul, S.metric_apply_ξ, S.metric_φ_φ' x X Y]
  ring

/-- Inverse relation expressing `g(φ X, φ Y)` in terms of `ḡ`. -/
theorem metric_φ_φ_eq_accRTransform (x : M) (X Y : TangentSpace I x) :
    S.metric x (S.φ x X) (S.φ x Y) =
      Real.exp (-2 * u x) * Real.cos (2 * v x) *
          (accRTransform S u v w hu hv hw).metric x (S.φ x X) (S.φ x Y) +
        Real.exp (-2 * u x) * Real.sin (2 * v x) *
          (accRTransform S u v w hu hv hw).metric x X (S.φ x Y) := by
  have he : Real.exp (-2 * u x) * Real.exp (2 * u x) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have htrig : Real.cos (2 * v x) ^ 2 + Real.sin (2 * v x) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (2 * v x)
  rw [accRTransform_metric_φ_φ, accRTransform_metric_φ_right]
  calc
    S.metric x (S.φ x X) (S.φ x Y)
      = (Real.exp (-2 * u x) * Real.exp (2 * u x)) *
          (Real.cos (2 * v x) ^ 2 + Real.sin (2 * v x) ^ 2) * S.metric x (S.φ x X) (S.φ x Y) := by
          rw [he, htrig]; ring
    _ = Real.exp (-2 * u x) * Real.cos (2 * v x) *
          (Real.exp (2 * u x) * Real.cos (2 * v x) * S.metric x (S.φ x X) (S.φ x Y) -
            Real.exp (2 * u x) * Real.sin (2 * v x) * S.metric x X (S.φ x Y)) +
        Real.exp (-2 * u x) * Real.sin (2 * v x) *
          (Real.exp (2 * u x) * Real.cos (2 * v x) * S.metric x X (S.φ x Y) +
            Real.exp (2 * u x) * Real.sin (2 * v x) * S.metric x (S.φ x X) (S.φ x Y)) := by ring

/-- Inverse relation expressing `g(X, φ Y)` in terms of `ḡ`. -/
theorem metric_φ_right_eq_accRTransform (x : M) (X Y : TangentSpace I x) :
    S.metric x X (S.φ x Y) =
      Real.exp (-2 * u x) * Real.cos (2 * v x) *
          (accRTransform S u v w hu hv hw).metric x X (S.φ x Y) -
        Real.exp (-2 * u x) * Real.sin (2 * v x) *
          (accRTransform S u v w hu hv hw).metric x (S.φ x X) (S.φ x Y) := by
  have he : Real.exp (-2 * u x) * Real.exp (2 * u x) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have htrig : Real.cos (2 * v x) ^ 2 + Real.sin (2 * v x) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (2 * v x)
  rw [accRTransform_metric_φ_φ, accRTransform_metric_φ_right]
  calc
    S.metric x X (S.φ x Y)
      = (Real.exp (-2 * u x) * Real.exp (2 * u x)) *
          (Real.cos (2 * v x) ^ 2 + Real.sin (2 * v x) ^ 2) * S.metric x X (S.φ x Y) := by
          rw [he, htrig]; ring
    _ = Real.exp (-2 * u x) * Real.cos (2 * v x) *
          (Real.exp (2 * u x) * Real.cos (2 * v x) * S.metric x X (S.φ x Y) +
            Real.exp (2 * u x) * Real.sin (2 * v x) * S.metric x (S.φ x X) (S.φ x Y)) -
        Real.exp (-2 * u x) * Real.sin (2 * v x) *
          (Real.exp (2 * u x) * Real.cos (2 * v x) * S.metric x (S.φ x X) (S.φ x Y) -
            Real.exp (2 * u x) * Real.sin (2 * v x) * S.metric x X (S.φ x Y)) := by ring

end Eval

/-! ### Auxiliary 1-Forms `α` and `β` and Lie Derivative Formula -/

/-- Auxiliary `1`-form `α = du ∘ φ + dv` associated to functions `(u, v)`. -/
@[expose] def accRAlpha (x : M) : TangentSpace I x →ₗ[ℝ] ℝ :=
  (mvfderiv I u x).toLinearMap.comp (S.φ x) + (mvfderiv I v x).toLinearMap

/-- Auxiliary `1`-form `β = du - dv ∘ φ` associated to functions `(u, v)`. -/
@[expose] def accRBeta (x : M) : TangentSpace I x →ₗ[ℝ] ℝ :=
  (mvfderiv I u x).toLinearMap - (mvfderiv I v x).toLinearMap.comp (S.φ x)

theorem accRAlpha_def (x : M) :
    accRAlpha S u v x =
      (mvfderiv I u x).toLinearMap.comp (S.φ x) + (mvfderiv I v x).toLinearMap := by rfl

theorem accRBeta_def (x : M) :
    accRBeta S u v x =
      (mvfderiv I u x).toLinearMap - (mvfderiv I v x).toLinearMap.comp (S.φ x) := by rfl

@[simp, grind =] theorem accRAlpha_apply (x : M) (X : TangentSpace I x) :
    accRAlpha S u v x X = mvfderiv I u x (S.φ x X) + mvfderiv I v x X := by rfl

@[simp, grind =] theorem accRBeta_apply (x : M) (X : TangentSpace I x) :
    accRBeta S u v x X = mvfderiv I u x X - mvfderiv I v x (S.φ x X) := by rfl

/-- First identity relating `α` and `β`: `α(φ² X) + β(φ X) = 0`. -/
theorem accRAlpha_φ_φ_add_accRBeta_φ (x : M) (X : TangentSpace I x) :
    accRAlpha S u v x (S.φ x (S.φ x X)) + accRBeta S u v x (S.φ x X) = 0 := by
  simp only [accRAlpha_apply, accRBeta_apply, S.φ_apply_φ, map_add, map_neg, map_smul,
    S.φ_ξ, map_zero]
  ring

/-- Second identity relating `α` and `β`: `α(φ X) - β(φ² X) = 0`. -/
theorem accRAlpha_φ_sub_accRBeta_φ_φ (x : M) (X : TangentSpace I x) :
    accRAlpha S u v x (S.φ x X) - accRBeta S u v x (S.φ x (S.φ x X)) = 0 := by
  simp only [accRAlpha_apply, accRBeta_apply, S.φ_apply_φ, map_add, map_neg, map_smul,
    S.φ_ξ, map_zero]
  ring

/-- Covariant expression of the Lie derivative of any pseudo-Riemannian metric along a vector
field `V` with respect to its Levi-Civita connection:
`(𝓛_V g)(X, Y) = g(∇_X V, Y) + g(X, ∇_Y V)`. -/
theorem lieDerivMetric_eq_cov (V : Π x : M, TangentSpace I x) (x : M)
    (X Y : TangentSpace I x) :
    S.metric.lieDerivMetric S.cov V x X Y =
      S.metric x (S.cov V x X) Y + S.metric x X (S.cov V x Y) :=
  S.metric.lieDerivMetric_apply S.cov V x X Y

/-- Covariant expression `(𝓛_{ξ̄} ḡ)(X, Y) = ḡ(∇̄_X ξ̄, Y) + ḡ(X, ∇̄_Y ξ̄)` on the transformed
accR manifold. -/
theorem accRTransform_lieDerivMetric_ξ_eq_cov {u v w} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hw : ContMDiff I 𝓘(ℝ) ∞ w) (x : M)
    (X Y : TangentSpace I x) :
    (accRTransform S u v w hu hv hw).metric.lieDerivMetric
        (accRTransform S u v w hu hv hw).cov (accRTransform S u v w hu hv hw).ξ x X Y =
      (accRTransform S u v w hu hv hw).metric x
          ((accRTransform S u v w hu hv hw).cov (accRTransform S u v w hu hv hw).ξ x X) Y +
        (accRTransform S u v w hu hv hw).metric x X
          ((accRTransform S u v w hu hv hw).cov (accRTransform S u v w hu hv hw).ξ x Y) :=
  (accRTransform S u v w hu hv hw).metric.lieDerivMetric_apply _ _ x X Y

end AccRTransform

end Papers.arxiv_2212_10982

end
