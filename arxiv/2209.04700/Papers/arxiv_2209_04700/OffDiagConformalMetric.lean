module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonios Mitsopoulos, Michael Tsamparlis,
   "Quadratic first integrals of constrained autonomous conservative dynamical systems with
   fixed energy", arXiv:2209.04700 (v1), https://arxiv.org/abs/2209.04700, DOI:
   https://doi.org/10.3390/sym14091870. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.Geodesic
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Restriction

import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.CoordinateFrame

/-!
# The Two-Dimensional Off-Diagonal Conformal Lorentzian Metric

Core metric, signature, Levi-Civita connection, and coordinate geodesic framework of Section 6 of
Mitsopoulos and Tsamparlis (`arXiv:2209.04700v1`, Symmetry 14(9), 1870, 2022) for the
two-dimensional off-diagonal conformal Lorentzian metric
$\gamma_{ab} = f(x, y) \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ on an open subset
$U \subseteq \mathbb{R}^2$, formalized under standard Lean axioms.

## Main declarations
- `offDiagCoord`, `offDiagPartialX`, `offDiagPartialY`, `partialXOn`, `partialYOn`, `partialXYOn`:
  coordinate trivialization and partial derivatives on `U : Opens (ℝ × ℝ)`.
- `offDiagConformalMetric`, `signature_offDiagConformalMetric`,
  `isLorentzianMetric_offDiagConformalMetric`, `offDiagCoord_sharp_offDiagConformalMetric`:
  metric $\gamma_{ab} = f(x, y) \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$, signature $(1, 1)$,
  and explicit musical isomorphism `sharp`.
- `offDiagCoord_leviCivitaConnection_offDiagConformalMetric`,
  `isPseudoGeodesicCurveOn_offDiagConformalMetric_iff`,
  `half_offDiagConformalMetric_curveVelocityWithin_eq_iff`: Levi-Civita connection
  ($\Gamma^1_{11} = f_{,x}/f$, $\Gamma^2_{22} = f_{,y}/f$), coordinate geodesic equations, and
  energy constraint $f(x, y) \dot{x} \dot{y} = E_0$.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Set TopologicalSpace VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2209_04700

open TauCeti.Manifold

/-! ### 1. Coordinate Infrastructure and the Metric `offDiagConformalMetric` -/

section MetricConstruction

variable {U : Opens (ℝ × ℝ)}

/-- The canonical coordinate identification `T_p U ≃L[ℝ] ℝ × ℝ` on an open set `U ⊆ ℝ × ℝ`. -/
def offDiagCoord (p : U) : TangentSpace 𝓘(ℝ, ℝ × ℝ) p ≃L[ℝ] ℝ × ℝ :=
  tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ)) p

theorem offDiagCoord_def (p : U) :
    offDiagCoord p = tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ)) p := by rfl

theorem offDiagCoord_apply (p : U) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    offDiagCoord p v = tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ)) p v := by rfl

@[grind =] theorem offDiagCoord_symm_apply (p : U) (v : ℝ × ℝ) :
    offDiagCoord p ((offDiagCoord p).symm v) = v := (offDiagCoord p).apply_symm_apply v

/-- Construct a vector field on `U : Opens (ℝ × ℝ)` from coordinates `V : U → ℝ × ℝ`. -/
def offDiagVecField (U : Opens (ℝ × ℝ)) (V : U → ℝ × ℝ) (p : U) :
    TangentSpace 𝓘(ℝ, ℝ × ℝ) p := (offDiagCoord p).symm (V p)

theorem offDiagVecField_def (U : Opens (ℝ × ℝ)) (V : U → ℝ × ℝ) (p : U) :
    offDiagVecField U V p = (offDiagCoord p).symm (V p) := by rfl

@[simp, grind =] theorem offDiagCoord_offDiagVecField (U : Opens (ℝ × ℝ)) (V : U → ℝ × ℝ)
    (p : U) : offDiagCoord p (offDiagVecField U V p) = V p := by
  rw [offDiagVecField_def, offDiagCoord_symm_apply]

/-- The coordinate vector field `∂_x` on `U : Opens (ℝ × ℝ)`. -/
def offDiagPartialX (U : Opens (ℝ × ℝ)) (p : U) : TangentSpace 𝓘(ℝ, ℝ × ℝ) p :=
  offDiagVecField U (fun _ ↦ (1, 0)) p

theorem offDiagPartialX_def (U : Opens (ℝ × ℝ)) (p : U) :
    offDiagPartialX U p = offDiagVecField U (fun _ ↦ (1, 0)) p := by rfl

@[simp, grind =] theorem offDiagCoord_offDiagPartialX (U : Opens (ℝ × ℝ)) (p : U) :
    offDiagCoord p (offDiagPartialX U p) = (1, 0) :=
  offDiagCoord_offDiagVecField U (fun _ ↦ (1, 0)) p

/-- The coordinate vector field `∂_y` on `U : Opens (ℝ × ℝ)`. -/
def offDiagPartialY (U : Opens (ℝ × ℝ)) (p : U) : TangentSpace 𝓘(ℝ, ℝ × ℝ) p :=
  offDiagVecField U (fun _ ↦ (0, 1)) p

theorem offDiagPartialY_def (U : Opens (ℝ × ℝ)) (p : U) :
    offDiagPartialY U p = offDiagVecField U (fun _ ↦ (0, 1)) p := by rfl

@[simp, grind =] theorem offDiagCoord_offDiagPartialY (U : Opens (ℝ × ℝ)) (p : U) :
    offDiagCoord p (offDiagPartialY U p) = (0, 1) :=
  offDiagCoord_offDiagVecField U (fun _ ↦ (0, 1)) p

theorem offDiagVec_decomp (p : U) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    v = (offDiagCoord p v).1 • offDiagPartialX U p +
      (offDiagCoord p v).2 • offDiagPartialY U p := by
  apply (offDiagCoord p).injective
  rw [map_add, map_smul, map_smul, offDiagCoord_offDiagPartialX, offDiagCoord_offDiagPartialY]
  ext <;> simp

private theorem extChartAt_opens_apply (p q : U) : extChartAt 𝓘(ℝ, ℝ × ℝ) p q = (q : ℝ × ℝ) := by
  simp [extChartAt, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_coe]

private theorem trivializationAt_opens_apply (p q : U) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) q) :
    (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) p ⟨q, v⟩).2 = offDiagCoord q v := by
  rw [TangentBundle.trivializationAt_apply_tangentCoordChange, offDiagCoord_apply,
    tangentSpaceOpenEquiv_apply, tangentCoordChange_def]
  rw [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ, extChartAt_opens_apply]
  have hev : (extChartAt 𝓘(ℝ, ℝ × ℝ) p ∘ (extChartAt 𝓘(ℝ, ℝ × ℝ) q).symm) =ᶠ[𝓝 (q : ℝ × ℝ)] id := by
    filter_upwards [U.isOpen.mem_nhds q.2] with z hz
    have hzt : z ∈ (extChartAt 𝓘(ℝ, ℝ × ℝ) q).target := by
      rwa [Opens.extChartAt_opens_target U q]
    rw [Function.comp_apply, id_eq, extChartAt_opens_apply,
      Opens.coe_extChartAt_symm_apply U q hzt]
    rfl
  rw [hev.fderiv_eq, fderiv_id]; rfl

private theorem trivializationAt_opens_symm (p q : U) (v : ℝ × ℝ) :
    (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) p).symm q v =
      (offDiagCoord q).symm v := by
  have hmem : q ∈ (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) p).baseSet := by
    simp [TangentBundle.trivializationAt_baseSet, Opens.chartAt_eq,
      OpenPartialHomeomorph.subtypeRestr_source]
  apply (offDiagCoord q).injective
  rw [offDiagCoord_symm_apply, ← trivializationAt_opens_apply p q,
    (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) p).apply_mk_symm hmem]

private theorem mdifferentiableAt_offDiagVecField_iff {V : U → ℝ × ℝ} {p : U} :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent
        (fun q : U ↦ TotalSpace.mk' (ℝ × ℝ) q (offDiagVecField U V q)) p ↔
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) V p := by
  rw [mdifferentiableAt_section]
  refine iff_of_eq (congrArg (fun g ↦ MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g p) ?_)
  funext q; rw [trivializationAt_opens_apply, offDiagCoord_offDiagVecField]

theorem contMDiff_offDiagVecField_iff {V : U → ℝ × ℝ} :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
        (fun q : U ↦ TotalSpace.mk' (ℝ × ℝ) q (offDiagVecField U V q)) ↔
      ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ V := by
  constructor
  · intro h p
    exact ((contMDiffAt_section_iff p).1 (h p)).congr_of_eventuallyEq <|
      Filter.Eventually.of_forall fun q ↦ by
        dsimp only; rw [trivializationAt_opens_apply, offDiagCoord_offDiagVecField]
  · intro h p
    exact (contMDiffAt_section_iff p).2 <| (h p).congr_of_eventuallyEq <|
      Filter.Eventually.of_forall fun q ↦ by
        dsimp only; rw [trivializationAt_opens_apply, offDiagCoord_offDiagVecField]

theorem contMDiff_offDiagPartialX (U : Opens (ℝ × ℝ)) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
      (fun q : U ↦ TotalSpace.mk' (ℝ × ℝ) q (offDiagPartialX U q)) :=
  contMDiff_offDiagVecField_iff.2 contMDiff_const

theorem contMDiff_offDiagPartialY (U : Opens (ℝ × ℝ)) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
      (fun q : U ↦ TotalSpace.mk' (ℝ × ℝ) q (offDiagPartialY U q)) :=
  contMDiff_offDiagVecField_iff.2 contMDiff_const

theorem mlieBracket_offDiagPartialX_offDiagPartialY (U : Opens (ℝ × ℝ)) (p : U) :
    mlieBracket 𝓘(ℝ, ℝ × ℝ) (offDiagPartialX U) (offDiagPartialY U) p = 0 := by
  have hx : offDiagPartialX U =
      fun q ↦ (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) p).symm q (1, 0) := by
    funext q; rw [trivializationAt_opens_symm]; rfl
  have hy : offDiagPartialY U =
      fun q ↦ (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) p).symm q (0, 1) := by
    funext q; rw [trivializationAt_opens_symm]; rfl
  rw [hx, hy]
  exact mlieBracket_symm_trivializationAt p (mem_extChartAt_source p) (1, 0) (0, 1)

/-- The `x`-partial derivative `∂_x f` on `U : Opens (ℝ × ℝ)` via `mvfderiv`. -/
def partialXOn (U : Opens (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (p : U) : ℝ :=
  mvfderiv 𝓘(ℝ, ℝ × ℝ) (f ∘ Subtype.val : U → ℝ) p (offDiagPartialX U p)

theorem partialXOn_def (U : Opens (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (p : U) :
    partialXOn U f p = mvfderiv 𝓘(ℝ, ℝ × ℝ) (f ∘ Subtype.val : U → ℝ) p (offDiagPartialX U p) := by
  rfl

@[simp, grind =] theorem partialXOn_apply (U : Opens (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (p : U) :
    partialXOn U f p = mvfderiv 𝓘(ℝ, ℝ × ℝ) (f ∘ Subtype.val : U → ℝ) p (offDiagPartialX U p) := by
  rfl

/-- The `y`-partial derivative `∂_y f` on `U : Opens (ℝ × ℝ)` via `mvfderiv`. -/
def partialYOn (U : Opens (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (p : U) : ℝ :=
  mvfderiv 𝓘(ℝ, ℝ × ℝ) (f ∘ Subtype.val : U → ℝ) p (offDiagPartialY U p)

theorem partialYOn_def (U : Opens (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (p : U) :
    partialYOn U f p = mvfderiv 𝓘(ℝ, ℝ × ℝ) (f ∘ Subtype.val : U → ℝ) p (offDiagPartialY U p) := by
  rfl

@[simp, grind =] theorem partialYOn_apply (U : Opens (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (p : U) :
    partialYOn U f p = mvfderiv 𝓘(ℝ, ℝ × ℝ) (f ∘ Subtype.val : U → ℝ) p (offDiagPartialY U p) := by
  rfl

/-- The mixed partial derivative `∂_y (∂_x f)` on `U : Opens (ℝ × ℝ)` via `mvfderiv`. -/
def partialXYOn (U : Opens (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (p : U) : ℝ :=
  mvfderiv 𝓘(ℝ, ℝ × ℝ) (partialXOn U f) p (offDiagPartialY U p)

theorem partialXYOn_def (U : Opens (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (p : U) :
    partialXYOn U f p = mvfderiv 𝓘(ℝ, ℝ × ℝ) (partialXOn U f) p (offDiagPartialY U p) := by rfl

@[simp, grind =] theorem partialXYOn_apply (U : Opens (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (p : U) :
    partialXYOn U f p = mvfderiv 𝓘(ℝ, ℝ × ℝ) (partialXOn U f) p (offDiagPartialY U p) := by rfl

theorem mvfderiv_comp_val_apply (f : ℝ × ℝ → ℝ) (p : U) (u : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    mvfderiv 𝓘(ℝ, ℝ × ℝ) (f ∘ Subtype.val : U → ℝ) p u =
      (offDiagCoord p u).1 * partialXOn U f p + (offDiagCoord p u).2 * partialYOn U f p := by
  conv_lhs => rw [offDiagVec_decomp p u]
  simp only [map_add, map_smul, smul_eq_mul, partialXOn_apply, partialYOn_apply]

/-- Constant pseudo-Riemannian metric on `ℝ × ℝ` induced by a symmetric nondegenerate continuous
bilinear form `B`. -/
def constMetricR2 (B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ)
    (hsymm : B.toBilinForm.IsSymm) (hnd : B.toBilinForm.Nondegenerate) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ)) (M := ℝ × ℝ) where
  toContMDiffSection :=
    { toFun := fun x : ℝ × ℝ ↦
        (B : TangentSpace 𝓘(ℝ, ℝ × ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ) x →L[ℝ] ℝ)
      contMDiff_toFun := fun x₀ ↦ (contMDiffAt_section_iff x₀).2 <|
        (contMDiffAt_const (c := B)).congr_of_eventuallyEq <|
          Filter.Eventually.of_forall fun x ↦ by
            refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
            let b : TangentSpace 𝓘(ℝ, ℝ × ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ) x →L[ℝ] ℝ := B
            change ((trivializationAt (ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ)
              (fun y ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ) y →L[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ) y →L[ℝ] ℝ) x₀)
              ⟨x, b⟩).2 v w = B v w
            simp only [hom_trivializationAt_apply]
            rw [inCoordinates_apply_eq₂ (by simp) (by simp) (by simp)]
            simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
              LinearMap.id_apply]
            have hsymm' (u : ℝ × ℝ) :
                (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) x₀).symm x u = u := by
              have h := (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) x₀).symm_apply_apply_mk
                (by simp : x ∈ (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) x₀).baseSet)
                (u : TangentSpace 𝓘(ℝ, ℝ × ℝ) x)
              rwa [trivializationAt_model_space_apply] at h
            rw [hsymm' v, hsymm' w]; rfl }
  symm _ := hsymm
  nondegenerate _ := hnd

private def offDiagBilin : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)

private theorem offDiagBilin_apply (v w : ℝ × ℝ) :
    offDiagBilin v w = v.1 * w.2 + v.2 * w.1 := by simp [offDiagBilin]

private def offDiagConstMetric :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ)) (M := ℝ × ℝ) :=
  constMetricR2 offDiagBilin
    ⟨fun v w ↦ by simp only [ContinuousLinearMap.toBilinForm_apply, offDiagBilin_apply]; ring⟩
    ⟨fun v hv ↦ Prod.ext
        (by have h := hv (0, 1); simp only [ContinuousLinearMap.toBilinForm_apply,
          offDiagBilin_apply] at h; change v.1 = 0; linarith)
        (by have h := hv (1, 0); simp only [ContinuousLinearMap.toBilinForm_apply,
          offDiagBilin_apply] at h; change v.2 = 0; linarith),
      fun v hv ↦ Prod.ext
        (by have h := hv (0, 1); simp only [ContinuousLinearMap.toBilinForm_apply,
          offDiagBilin_apply] at h; change v.1 = 0; linarith)
        (by have h := hv (1, 0); simp only [ContinuousLinearMap.toBilinForm_apply,
          offDiagBilin_apply] at h; change v.2 = 0; linarith)⟩

/-- The two-dimensional off-diagonal conformal Lorentzian metric
`γ_{ab} = f(x, y) [[0, 1], [1, 0]]` on an open subset `U ⊆ ℝ × ℝ` (`eq.2d1`). -/
def offDiagConformalMetric (U : Opens (ℝ × ℝ)) (f : ℝ × ℝ → ℝ)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_ne : ∀ p : U, f p.1 ≠ 0) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ)) (M := U) where
  toContMDiffSection :=
    { toFun := fun p ↦ f p.1 • (offDiagConstMetric.restrictOpenTangentSpace U) p
      contMDiff_toFun := hf.smul_section (offDiagConstMetric.restrictOpenTangentSpace U).contMDiff }
  symm p := ⟨fun v w ↦ by
    change f p.1 * (offDiagConstMetric.restrictOpenTangentSpace U p v w) =
      f p.1 * (offDiagConstMetric.restrictOpenTangentSpace U p w v)
    rw [(offDiagConstMetric.restrictOpenTangentSpace U).apply_comm]⟩
  nondegenerate p := by
    have hnd := (offDiagConstMetric.restrictOpenTangentSpace U).nondegenerate p
    refine ⟨fun v hv ↦ hnd.1 v fun w ↦ (mul_eq_zero.mp (hv w)).resolve_left (hf_ne p),
      fun v hv ↦ hnd.2 v fun w ↦ (mul_eq_zero.mp (hv w)).resolve_left (hf_ne p)⟩

@[simp, grind =] theorem offDiagConformalMetric_apply (U : Opens (ℝ × ℝ)) (f : ℝ × ℝ → ℝ)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_ne : ∀ p : U, f p.1 ≠ 0) (p : U) (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    offDiagConformalMetric U f hf hf_ne p v w =
      f p.1 * ((offDiagCoord p v).1 * (offDiagCoord p w).2 +
        (offDiagCoord p v).2 * (offDiagCoord p w).1) := by
  change f p.1 * (offDiagConstMetric.restrictOpenTangentSpace U p v w) = _
  rw [ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply, offDiagCoord_apply]
  exact congrArg (f p.1 * ·) (offDiagBilin_apply _ _)

theorem offDiagConformalMetric_def (U : Opens (ℝ × ℝ)) (f : ℝ × ℝ → ℝ)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_ne : ∀ p : U, f p.1 ≠ 0) (p : U) :
    offDiagConformalMetric U f hf hf_ne p =
      f p.1 •
        ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (offDiagCoord p).toContinuousLinearMap).smulRight
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (offDiagCoord p).toContinuousLinearMap)) +
          (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (offDiagCoord p).toContinuousLinearMap).smulRight
            ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (offDiagCoord p).toContinuousLinearMap))) := by
  ext v w; rw [offDiagConformalMetric_apply]; simp [smul_eq_mul]; ring

/-- The metric `offDiagConformalMetric` has Lorentzian signature `(1, 1)` everywhere on `U`. -/
theorem signature_offDiagConformalMetric (U : Opens (ℝ × ℝ)) (f : ℝ × ℝ → ℝ)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_ne : ∀ p : U, f p.1 ≠ 0) (p : U) :
    (offDiagConformalMetric U f hf hf_ne).signature p = (1, 1) := by
  let g := offDiagConformalMetric U f hf hf_ne
  let Q₀ : QuadraticForm ℝ (ℝ × ℝ) :=
    (QuadraticMap.sq (R := ℝ)).prod (-(QuadraticMap.sq (R := ℝ)))
  have hne := hf_ne p
  let L : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun v ↦ (v.1 + v.2, (v.1 - v.2) / (2 * f p.1))
      invFun := fun w ↦ ((w.1 + 2 * f p.1 * w.2) / 2, (w.1 - 2 * f p.1 * w.2) / 2)
      map_add' := fun a b ↦ Prod.ext (by simp; ring) (by simp; ring)
      map_smul' := fun r a ↦ Prod.ext (by simp; ring) (by simp; ring)
      left_inv := fun v ↦ Prod.ext (by field_simp [hne]; ring) (by field_simp [hne]; ring)
      right_inv := fun w ↦ Prod.ext (by ring) (by field_simp [hne]; ring) }
  let e : Q₀.IsometryEquiv (g p).toBilinForm.toQuadraticMap :=
    { toLinearEquiv := L.trans (offDiagCoord p).symm.toLinearEquiv
      map_app' := fun v ↦ by
        change g p ((offDiagCoord p).symm (L v)) ((offDiagCoord p).symm (L v)) =
          v.1 * v.1 + -(v.2 * v.2)
        rw [offDiagConformalMetric_apply, offDiagCoord_symm_apply]
        change f p.1 * ((v.1 + v.2) * ((v.1 - v.2) / (2 * f p.1)) +
          ((v.1 - v.2) / (2 * f p.1)) * (v.1 + v.2)) = v.1 * v.1 + -(v.2 * v.2)
        field_simp [hne]; ring }
  let Qsq : QuadraticForm ℝ ℝ := QuadraticMap.sq (R := ℝ)
  have hpd : Qsq.PosDef := fun r hr ↦ by change (0 : ℝ) < r * r; exact mul_self_pos.mpr hr
  have hneg1 : sigNeg Qsq = 0 :=
    ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd).1
  have hpos1 : sigPos Qsq = 1 := by
    have hnd : Qsq.Nondegenerate := QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr
      ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd).2
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Qsq hnd
    rw [hneg1, Module.finrank_self] at hsum; omega
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst, ← QuadraticMap.Equivalent.sigPos_eq ⟨e⟩,
      QuadraticForm.sigPos_prod, sigPos_neg, hpos1, hneg1]
  · rw [ContMDiffNondegenerateMetric.signature_snd, ← QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩,
      QuadraticForm.sigNeg_prod, sigNeg_neg, hpos1, hneg1]

/-- The off-diagonal conformal metric is 2-dimensional Lorentzian (`IsLorentzianMetric 1`). -/
theorem isLorentzianMetric_offDiagConformalMetric (U : Opens (ℝ × ℝ)) (f : ℝ × ℝ → ℝ)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_ne : ∀ p : U, f p.1 ≠ 0) :
    IsLorentzianMetric 1 (offDiagConformalMetric U f hf hf_ne) :=
  (isLorentzianMetric_iff 1 _).2 (signature_offDiagConformalMetric U f hf hf_ne)

/-- Explicit coordinate formula for `sharp`: `g^{ab} α_b = (α(∂_y) / f, α(∂_x) / f)`. -/
theorem offDiagCoord_sharp_offDiagConformalMetric (U : Opens (ℝ × ℝ)) (f : ℝ × ℝ → ℝ)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_ne : ∀ p : U, f p.1 ≠ 0) (p : U) (α : Module.Dual ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) p)) :
    offDiagCoord p ((offDiagConformalMetric U f hf hf_ne).sharp p α) =
      (α (offDiagPartialY U p) / f p.1, α (offDiagPartialX U p) / f p.1) := by
  have heq : (offDiagCoord p).symm
      (α (offDiagPartialY U p) / f p.1, α (offDiagPartialX U p) / f p.1) =
      (offDiagConformalMetric U f hf hf_ne).sharp p α := by
    rw [ContMDiffNondegenerateMetric.eq_sharp_iff]
    intro v; rw [offDiagConformalMetric_apply, offDiagCoord_symm_apply]
    conv_rhs => rw [offDiagVec_decomp p v]
    simp only [map_add, map_smul, smul_eq_mul]
    have hne := hf_ne p; field_simp [hne]; ring
  rw [← heq, offDiagCoord_symm_apply]

end MetricConstruction

/-! ### 2. Levi-Civita Connection, Christoffel Symbols, and Geodesic Equations -/

section ConnectionAndGeodesics

variable {U : Opens (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
  {hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ)}
  {hf_ne : ∀ p : U, f p.1 ≠ 0}

private theorem offDiagCoord_eq_of_pairing (p : U) (w : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) (a b : ℝ)
    (hX : offDiagConformalMetric U f hf hf_ne p w (offDiagPartialX U p) = f p.1 * b)
    (hY : offDiagConformalMetric U f hf hf_ne p w (offDiagPartialY U p) = f p.1 * a) :
    offDiagCoord p w = (a, b) := by
  rw [offDiagConformalMetric_apply, offDiagCoord_offDiagPartialX] at hX
  rw [offDiagConformalMetric_apply, offDiagCoord_offDiagPartialY] at hY
  simp only [mul_zero, mul_one, zero_add, add_zero] at hX hY
  exact Prod.ext (mul_left_cancel₀ (hf_ne p) hY) (mul_left_cancel₀ (hf_ne p) hX)

private theorem mdiffAt_partialX (p : U) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent
      (fun q : U ↦ TotalSpace.mk' (ℝ × ℝ) q (offDiagPartialX U q)) p :=
  (contMDiff_offDiagPartialX U p).mdifferentiableAt (by simp)

private theorem mdiffAt_partialY (p : U) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent
      (fun q : U ↦ TotalSpace.mk' (ℝ × ℝ) q (offDiagPartialY U q)) p :=
  (contMDiff_offDiagPartialY U p).mdifferentiableAt (by simp)

private theorem mlieBracket_offDiagPartialY_offDiagPartialX (U : Opens (ℝ × ℝ)) (p : U) :
    mlieBracket 𝓘(ℝ, ℝ × ℝ) (offDiagPartialY U) (offDiagPartialX U) p = 0 := by
  have hx : offDiagPartialX U =
      fun q ↦ (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) p).symm q (1, 0) := by
    funext q; rw [trivializationAt_opens_symm]; rfl
  have hy : offDiagPartialY U =
      fun q ↦ (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) p).symm q (0, 1) := by
    funext q; rw [trivializationAt_opens_symm]; rfl
  rw [hx, hy]
  exact mlieBracket_symm_trivializationAt p (mem_extChartAt_source p) (0, 1) (1, 0)

private theorem offDiagConformalMetric_partialX_partialX :
    (fun q : U ↦ offDiagConformalMetric U f hf hf_ne q (offDiagPartialX U q)
      (offDiagPartialX U q)) = fun _ ↦ 0 :=
  funext fun q ↦ by
    rw [offDiagConformalMetric_apply, offDiagCoord_offDiagPartialX]; ring

private theorem offDiagConformalMetric_partialY_partialY :
    (fun q : U ↦ offDiagConformalMetric U f hf hf_ne q (offDiagPartialY U q)
      (offDiagPartialY U q)) = fun _ ↦ 0 :=
  funext fun q ↦ by
    rw [offDiagConformalMetric_apply, offDiagCoord_offDiagPartialY]; ring

private theorem offDiagConformalMetric_partialX_partialY :
    (fun q : U ↦ offDiagConformalMetric U f hf hf_ne q (offDiagPartialX U q)
      (offDiagPartialY U q)) = (f ∘ Subtype.val : U → ℝ) :=
  funext fun q ↦ by
    rw [offDiagConformalMetric_apply, offDiagCoord_offDiagPartialX, offDiagCoord_offDiagPartialY]
    dsimp only [Function.comp_apply]; ring

private theorem offDiagConformalMetric_partialY_partialX :
    (fun q : U ↦ offDiagConformalMetric U f hf hf_ne q (offDiagPartialY U q)
      (offDiagPartialX U q)) = (f ∘ Subtype.val : U → ℝ) :=
  funext fun q ↦ by
    rw [offDiagConformalMetric_apply, offDiagCoord_offDiagPartialX, offDiagCoord_offDiagPartialY]
    dsimp only [Function.comp_apply]; ring

private theorem offDiagConformalMetric_sect_XX :
    (fun q : U ↦ (offDiagConformalMetric U f hf hf_ne).toContMDiffSection q
      (offDiagPartialX U q) (offDiagPartialX U q)) = fun _ ↦ 0 :=
  offDiagConformalMetric_partialX_partialX

private theorem offDiagConformalMetric_sect_YY :
    (fun q : U ↦ (offDiagConformalMetric U f hf hf_ne).toContMDiffSection q
      (offDiagPartialY U q) (offDiagPartialY U q)) = fun _ ↦ 0 :=
  offDiagConformalMetric_partialY_partialY

private theorem offDiagConformalMetric_sect_XY :
    (fun q : U ↦ (offDiagConformalMetric U f hf hf_ne).toContMDiffSection q
      (offDiagPartialX U q) (offDiagPartialY U q)) = (f ∘ Subtype.val : U → ℝ) :=
  offDiagConformalMetric_partialX_partialY

private theorem offDiagConformalMetric_sect_YX :
    (fun q : U ↦ (offDiagConformalMetric U f hf hf_ne).toContMDiffSection q
      (offDiagPartialY U q) (offDiagPartialX U q)) = (f ∘ Subtype.val : U → ℝ) :=
  offDiagConformalMetric_partialY_partialX

theorem leviCivitaConnection_offDiagConformalMetric_partialX_partialX (p : U) :
    (offDiagConformalMetric U f hf hf_ne).leviCivitaConnection (offDiagPartialX U) p
      (offDiagPartialX U p) = (partialXOn U f p / f p.1) • offDiagPartialX U p := by
  have h1 := (offDiagConformalMetric U f hf hf_ne).two_apply_leviCivitaConnection_eq_koszul
    (mdiffAt_partialX p) (mdiffAt_partialX p) (mdiffAt_partialX p)
  have h2 := (offDiagConformalMetric U f hf hf_ne).two_apply_leviCivitaConnection_eq_koszul
    (mdiffAt_partialX p) (mdiffAt_partialX p) (mdiffAt_partialY p)
  rw [ContMDiffNondegenerateMetric.koszul_apply] at h1 h2
  simp only [offDiagConformalMetric_sect_XX, offDiagConformalMetric_sect_XY,
    offDiagConformalMetric_sect_YX, mvfderiv_const, _root_.zero_apply,
    mlieBracket_self, mlieBracket_offDiagPartialX_offDiagPartialY, Pi.zero_apply, map_zero,
    add_zero, sub_zero] at h1 h2
  apply (offDiagCoord p).injective
  rw [map_smul, offDiagCoord_offDiagPartialX, Prod.smul_mk, smul_eq_mul, smul_eq_mul, mul_one,
    mul_zero]
  refine offDiagCoord_eq_of_pairing (hf := hf) (hf_ne := hf_ne) p _ _ _ (by linarith) ?_
  have hne := hf_ne p; rw [partialXOn_apply]; field_simp [hne]; linarith

theorem leviCivitaConnection_offDiagConformalMetric_partialX_partialY (p : U) :
    (offDiagConformalMetric U f hf hf_ne).leviCivitaConnection (offDiagPartialY U) p
      (offDiagPartialX U p) = 0 := by
  have h1 := (offDiagConformalMetric U f hf hf_ne).two_apply_leviCivitaConnection_eq_koszul
    (mdiffAt_partialX p) (mdiffAt_partialY p) (mdiffAt_partialX p)
  have h2 := (offDiagConformalMetric U f hf hf_ne).two_apply_leviCivitaConnection_eq_koszul
    (mdiffAt_partialX p) (mdiffAt_partialY p) (mdiffAt_partialY p)
  rw [ContMDiffNondegenerateMetric.koszul_apply] at h1 h2
  simp only [offDiagConformalMetric_sect_XX, offDiagConformalMetric_sect_YY,
    offDiagConformalMetric_sect_XY, offDiagConformalMetric_sect_YX,
    mvfderiv_const, _root_.zero_apply, mlieBracket_offDiagPartialX_offDiagPartialY,
    mlieBracket_offDiagPartialY_offDiagPartialX, mlieBracket_self, Pi.zero_apply, map_zero,
    add_zero, zero_add, sub_self] at h1 h2
  apply (offDiagCoord p).injective; rw [map_zero]
  exact offDiagCoord_eq_of_pairing (hf := hf) (hf_ne := hf_ne) p _ 0 0 (by linarith) (by linarith)

theorem leviCivitaConnection_offDiagConformalMetric_partialY_partialX (p : U) :
    (offDiagConformalMetric U f hf hf_ne).leviCivitaConnection (offDiagPartialX U) p
      (offDiagPartialY U p) = 0 := by
  let g := offDiagConformalMetric U f hf hf_ne
  have ht := (torsion_eq_zero_iff g.leviCivitaConnection).1
    g.isLeviCivitaConnection_leviCivitaConnection.torsion (mdiffAt_partialX p) (mdiffAt_partialY p)
  rw [leviCivitaConnection_offDiagConformalMetric_partialX_partialY,
    mlieBracket_offDiagPartialX_offDiagPartialY, zero_sub, neg_eq_zero] at ht
  exact ht

theorem leviCivitaConnection_offDiagConformalMetric_partialY_partialY (p : U) :
    (offDiagConformalMetric U f hf hf_ne).leviCivitaConnection (offDiagPartialY U) p
      (offDiagPartialY U p) = (partialYOn U f p / f p.1) • offDiagPartialY U p := by
  have h1 := (offDiagConformalMetric U f hf hf_ne).two_apply_leviCivitaConnection_eq_koszul
    (mdiffAt_partialY p) (mdiffAt_partialY p) (mdiffAt_partialX p)
  have h2 := (offDiagConformalMetric U f hf hf_ne).two_apply_leviCivitaConnection_eq_koszul
    (mdiffAt_partialY p) (mdiffAt_partialY p) (mdiffAt_partialY p)
  rw [ContMDiffNondegenerateMetric.koszul_apply] at h1 h2
  simp only [offDiagConformalMetric_sect_YY, offDiagConformalMetric_sect_XY,
    offDiagConformalMetric_sect_YX, mvfderiv_const, _root_.zero_apply,
    mlieBracket_self, mlieBracket_offDiagPartialY_offDiagPartialX, Pi.zero_apply, map_zero,
    add_zero, sub_zero] at h1 h2
  apply (offDiagCoord p).injective
  rw [map_smul, offDiagCoord_offDiagPartialY, Prod.smul_mk, smul_eq_mul, smul_eq_mul, mul_one,
    mul_zero]
  refine offDiagCoord_eq_of_pairing (hf := hf) (hf_ne := hf_ne) p _ _ _ ?_ (by linarith)
  have hne := hf_ne p; rw [partialYOn_apply]; field_simp [hne]; linarith

/-- Exact coordinate formula for the Levi-Civita connection of `offDiagConformalMetric`:
`(∇_u V)^1 = u(V^1) + (f_{,x}/f) u^1 V^1`, `(∇_u V)^2 = u(V^2) + (f_{,y}/f) u^2 V^2`. -/
theorem offDiagCoord_leviCivitaConnection_offDiagConformalMetric
    {V : Π q : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) q} {p : U}
    (hV : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent
      (fun q : U ↦ TotalSpace.mk' (ℝ × ℝ) q (V q)) p)
    (u : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    offDiagCoord p ((offDiagConformalMetric U f hf hf_ne).leviCivitaConnection V p u) =
      (mvfderiv 𝓘(ℝ, ℝ × ℝ) (fun q ↦ (offDiagCoord q (V q)).1) p u +
          (partialXOn U f p / f p.1) * (offDiagCoord p u).1 * (offDiagCoord p (V p)).1,
        mvfderiv 𝓘(ℝ, ℝ × ℝ) (fun q ↦ (offDiagCoord q (V q)).2) p u +
          (partialYOn U f p / f p.1) * (offDiagCoord p u).2 * (offDiagCoord p (V p)).2) := by
  let g := offDiagConformalMetric U f hf hf_ne
  let V₁ : U → ℝ := fun q ↦ (offDiagCoord q (V q)).1
  let V₂ : U → ℝ := fun q ↦ (offDiagCoord q (V q)).2
  have hV_coord : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q ↦ offDiagCoord q (V q)) p := by
    have hV' := (mdifferentiableAt_section (IB := 𝓘(ℝ, ℝ × ℝ)) (s := V) (b₀ := p)).1 hV
    exact hV'.congr_of_eventuallyEq <|
      Filter.Eventually.of_forall fun q ↦ (trivializationAt_opens_apply p q (V q)).symm
  have hV₁ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) V₁ p :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).differentiableAt.mdifferentiableAt.comp p
      hV_coord
  have hV₂ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) V₂ p :=
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).differentiableAt.mdifferentiableAt.comp p
      hV_coord
  have hV_eq : V = V₁ • offDiagPartialX U + V₂ • offDiagPartialY U := by
    funext q; exact offDiagVec_decomp q (V q)
  have hcov := g.leviCivitaConnection.isCovariantDerivativeOnUniv.add
    (hV₁.smul_section (mdiffAt_partialX p)) (hV₂.smul_section (mdiffAt_partialY p))
  have hleib1 := g.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz
    (mdiffAt_partialX p) hV₁ (Set.mem_univ p)
  have hleib2 := g.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz
    (mdiffAt_partialY p) hV₂ (Set.mem_univ p)
  have hXu : g.leviCivitaConnection (offDiagPartialX U) p u =
      ((partialXOn U f p / f p.1) * (offDiagCoord p u).1) • offDiagPartialX U p := by
    conv_lhs => rw [offDiagVec_decomp p u]
    rw [map_add, map_smul, map_smul, leviCivitaConnection_offDiagConformalMetric_partialX_partialX,
      leviCivitaConnection_offDiagConformalMetric_partialY_partialX, smul_zero, add_zero, smul_smul]
    congr 1; ring
  have hYu : g.leviCivitaConnection (offDiagPartialY U) p u =
      ((partialYOn U f p / f p.1) * (offDiagCoord p u).2) • offDiagPartialY U p := by
    conv_lhs => rw [offDiagVec_decomp p u]
    rw [map_add, map_smul, map_smul, leviCivitaConnection_offDiagConformalMetric_partialX_partialY,
      leviCivitaConnection_offDiagConformalMetric_partialY_partialY, smul_zero, zero_add, smul_smul]
    congr 1; ring
  conv_lhs => rw [hV_eq, hcov, _root_.add_apply, hleib1, hleib2]
  simp only [_root_.add_apply, ContinuousLinearMap.smulRight_apply, _root_.smul_apply, hXu, hYu,
    map_add, map_smul, offDiagCoord_offDiagPartialX, offDiagCoord_offDiagPartialY, Prod.smul_mk,
    smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero, zero_add]
  exact Prod.ext (by ring) (by ring)

private theorem christoffelMap_offDiagConformalMetric (p : U) (v w : ℝ × ℝ) :
    christoffelMap (Module.finBasis ℝ (ℝ × ℝ))
      ((offDiagConformalMetric U f hf hf_ne).leviCivitaConnection.isCovariantDerivativeOn
        (s := (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) p).baseSet))
      p v w =
      ((partialXOn U f p / f p.1) * w.1 * v.1, (partialYOn U f p / f p.1) * w.2 * v.2) := by
  let g := offDiagConformalMetric U f hf hf_ne
  have hp : p ∈ (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) p).baseSet := by
    simp [TangentBundle.trivializationAt_baseSet, Opens.chartAt_eq,
      OpenPartialHomeomorph.subtypeRestr_source]
  have h := covariantDerivative_symm_apply_symm (Module.finBasis ℝ (ℝ × ℝ))
    (g.leviCivitaConnection.isCovariantDerivativeOn
      (s := (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) p).baseSet)) hp v w
  have hV : (fun q : U ↦ (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) p).symm q v) =
      offDiagVecField U (fun _ ↦ v) := by funext q; rw [trivializationAt_opens_symm]; rfl
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent
      (fun q : U ↦ TotalSpace.mk' (ℝ × ℝ) q (offDiagVecField U (fun _ ↦ v) q)) p :=
    mdifferentiableAt_offDiagVecField_iff.2 mdifferentiableAt_const
  have happly := congrArg (offDiagCoord p) h
  rw [hV, trivializationAt_opens_symm, trivializationAt_opens_symm, offDiagCoord_symm_apply,
    offDiagCoord_leviCivitaConnection_offDiagConformalMetric hmd] at happly
  simp only [offDiagCoord_offDiagVecField, offDiagCoord_symm_apply, mvfderiv_const,
    _root_.zero_apply, zero_add] at happly
  exact happly.symm

private theorem derivWithin_prod_eq {α : ℝ → ℝ × ℝ} {s : Set ℝ} {t : ℝ}
    (hα : DifferentiableWithinAt ℝ α s t) (hs : UniqueDiffWithinAt ℝ s t) :
    derivWithin α s t =
      (derivWithin (fun r ↦ (α r).1) s t, derivWithin (fun r ↦ (α r).2) s t) := by
  have h1 : HasDerivWithinAt (fun r ↦ (α r).1) (derivWithin α s t).1 s t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hα.hasDerivWithinAt
  have h2 : HasDerivWithinAt (fun r ↦ (α r).2) (derivWithin α s t).2 s t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hα.hasDerivWithinAt
  exact Prod.ext (h1.derivWithin hs).symm (h2.derivWithin hs).symm

/-- **Coordinate geodesic characterization (`eq.2d2.1`–`eq.2d2.2`)**: a curve `γ : ℝ → U` on `s`
(`UniqueDiffOn ℝ s`) is a pseudo-geodesic of `offDiagConformalMetric` iff it is `C²` and satisfies
`x'' + (f_{,x}/f) (x')² = 0` and `y'' + (f_{,y}/f) (y')² = 0` on `s`. -/
theorem isPseudoGeodesicCurveOn_offDiagConformalMetric_iff {γ : ℝ → U} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) :
    (offDiagConformalMetric U f hf hf_ne).IsPseudoGeodesicCurveOn γ s ↔
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) 2 γ s ∧
        ∀ t ∈ s,
          derivWithin (derivWithin (fun r ↦ (γ r).1.1) s) s t +
              (partialXOn U f (γ t) / f (γ t).1) *
                (derivWithin (fun r ↦ (γ r).1.1) s t) ^ 2 = 0 ∧
          derivWithin (derivWithin (fun r ↦ (γ r).1.2) s) s t +
              (partialYOn U f (γ t) / f (γ t).1) *
                (derivWithin (fun r ↦ (γ r).1.2) s t) ^ 2 = 0 := by
  let g := offDiagConformalMetric U f hf hf_ne
  rw [g.isPseudoGeodesicCurveOn_iff_chart hs]
  refine and_congr_right fun hγ ↦ ?_
  have hval : ContDiffOn ℝ 2 (fun r ↦ (γ r).1) s :=
    contMDiffOn_iff_contDiffOn.mp
      ((contMDiff_subtype_val (I := 𝓘(ℝ, ℝ × ℝ)) (U := U) (n := 2)).comp_contMDiffOn hγ)
  have hval_diff := hval.differentiableOn (by decide)
  have hval_d1_diff := (hval.derivWithin hs (m := 1) (by decide)).differentiableOn (by decide)
  have hfst_eq : Set.EqOn (fun r ↦ (derivWithin (fun u ↦ (γ u).1) s r).1)
      (derivWithin (fun r ↦ (γ r).1.1) s) s := fun r hr ↦ by
    dsimp only; rw [derivWithin_prod_eq (hval_diff r hr) (hs r hr)]
  have hsnd_eq : Set.EqOn (fun r ↦ (derivWithin (fun u ↦ (γ u).1) s r).2)
      (derivWithin (fun r ↦ (γ r).1.2) s) s := fun r hr ↦ by
    dsimp only; rw [derivWithin_prod_eq (hval_diff r hr) (hs r hr)]
  refine forall₂_congr fun t ht ↦ ?_
  have hch : (extChartAt 𝓘(ℝ, ℝ × ℝ) (γ t) ∘ γ) = fun r ↦ (γ r).1 :=
    funext fun r ↦ extChartAt_opens_apply (γ t) (γ r)
  rw [hch, christoffelMap_offDiagConformalMetric]
  have hd1 := derivWithin_prod_eq (hval_diff t ht) (hs t ht)
  have hd2 := derivWithin_prod_eq (hval_d1_diff t ht) (hs t ht)
  rw [derivWithin_congr hfst_eq (hfst_eq ht), derivWithin_congr hsnd_eq (hsnd_eq ht)] at hd2
  rw [hd1, hd2, Prod.mk_add_mk, Prod.mk_eq_zero]
  simp only [sq, mul_assoc]

/-- Open-set `deriv` form of the coordinate geodesic equations (`eq.2d2.1`–`eq.2d2.2`). -/
theorem isPseudoGeodesicCurveOn_offDiagConformalMetric_iff_of_isOpen {γ : ℝ → U} {s : Set ℝ}
    (hs : IsOpen s) :
    (offDiagConformalMetric U f hf hf_ne).IsPseudoGeodesicCurveOn γ s ↔
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) 2 γ s ∧
        ∀ t ∈ s,
          deriv (deriv (fun r ↦ (γ r).1.1)) t +
              (partialXOn U f (γ t) / f (γ t).1) * (deriv (fun r ↦ (γ r).1.1) t) ^ 2 = 0 ∧
          deriv (deriv (fun r ↦ (γ r).1.2)) t +
              (partialYOn U f (γ t) / f (γ t).1) * (deriv (fun r ↦ (γ r).1.2) t) ^ 2 = 0 := by
  rw [isPseudoGeodesicCurveOn_offDiagConformalMetric_iff hs.uniqueDiffOn]
  refine and_congr_right fun _ ↦ forall₂_congr fun t ht ↦ ?_
  have hnhds := hs.mem_nhds ht
  have hx1 : derivWithin (fun r ↦ (γ r).1.1) s =ᶠ[𝓝 t] deriv (fun r ↦ (γ r).1.1) :=
    Filter.eventually_of_mem hnhds fun r hr ↦ derivWithin_of_mem_nhds (hs.mem_nhds hr)
  have hy1 : derivWithin (fun r ↦ (γ r).1.2) s =ᶠ[𝓝 t] deriv (fun r ↦ (γ r).1.2) :=
    Filter.eventually_of_mem hnhds fun r hr ↦ derivWithin_of_mem_nhds (hs.mem_nhds hr)
  rw [derivWithin_of_mem_nhds hnhds, derivWithin_of_mem_nhds hnhds,
    derivWithin_of_mem_nhds hnhds, derivWithin_of_mem_nhds hnhds, hx1.deriv_eq, hy1.deriv_eq]

/-- **Quadratic energy constraint (`eq.2d2.3`)**: `(1 / 2) g(γ'(t), γ'(t)) = E₀` iff
`f(γ(t)) * x'(t) * y'(t) = E₀`. -/
theorem half_offDiagConformalMetric_curveVelocityWithin_eq_iff {γ : ℝ → U} {s : Set ℝ} {t : ℝ}
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) γ s t)
    (ht : UniqueDiffWithinAt ℝ s t) (E₀ : ℝ) :
    (1 / 2 : ℝ) * offDiagConformalMetric U f hf hf_ne (γ t)
        (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ s t)
        (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ s t) = E₀ ↔
      f (γ t).1 * derivWithin (fun r ↦ (γ r).1.1) s t *
        derivWithin (fun r ↦ (γ r).1.2) s t = E₀ := by
  have hsub : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Subtype.val : U → ℝ × ℝ) (γ t) :=
    (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ × ℝ)) (U := U) (n := ∞)).mdifferentiable (by simp) (γ t)
  have hval : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun r ↦ (γ r).1) s t :=
    hsub.comp_mdifferentiableWithinAt t hγ
  have hcoord : offDiagCoord (γ t) (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ s t) =
      derivWithin (fun r ↦ (γ r).1) s t := by
    have hcomp := curveVelocityWithin_map (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓘(ℝ, ℝ × ℝ))
      (f := (Subtype.val : U → ℝ × ℝ)) hsub ht hγ
    rw [mfderiv_subtype_val] at hcomp
    change (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ)) (γ t)).toContinuousLinearMap
      (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ s t) = _
    rw [← hcomp, curveVelocityWithin_eq_derivWithin]; rfl
  rw [offDiagConformalMetric_apply, hcoord, derivWithin_prod_eq hval.differentiableWithinAt ht]
  constructor <;> intro h <;> linarith

end ConnectionAndGeodesics

end Papers.arxiv_2209_04700
