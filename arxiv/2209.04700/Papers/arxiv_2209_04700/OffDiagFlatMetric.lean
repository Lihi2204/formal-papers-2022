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

public import PaperLib.Geometry.HomogeneousPseudoRiemannian.ClosedGeodesic
public import PaperLib.Geometry.HomogeneousPseudoRiemannian.IsometryAction
public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.Geodesic
public import Papers.arxiv_2209_04700.OffDiagConformalMetric
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Restriction

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# The Flat Off-Diagonal Conformal Metric `f(x, y) = x` (Remark 1)

Formalization of Remark 1 (`f(x, y) = x`) of Mitsopoulos and Tsamparlis (`arXiv:2209.04700v1`,
Symmetry 14(9), 1870, 2022): coordinate pullback of `γ_{ab} = x [[0, 1], [1, 0]]` via
`(u, v) = (y - x²/4, y + x²/4)` to the 2D Minkowski metric `η_{ab} = diag(-1, +1)` and the
resulting explicit constrained geodesics, proved under standard Lean axioms.

## Main declarations
- `etaMetric2`, `etaMetric2SwapIsometry`: 2D Minkowski metric `-du² + dv²` and swap isometry to
  `minkowskiMetric2`.
- `flatNonzeroX`, `flatHalfPlanePos`, `flatImageOpen`, `remark1Metric`: open domains and metric
  `γ_{ab} = x [[0, 1], [1, 0]]`.
- `remark1Map`, `remark1SwapMap`, `isPseudoLocalIsometry_remark1Map_etaMetric2`,
  `isPseudoLocalIsometry_remark1SwapMap_minkowskiMetric2`, `remark1PosIsometry`: local and global
  flatness isometries.
- `remark1AffineCurve`, `isPseudoGeodesicCurve_remark1AffineCurve`,
  `half_etaMetric2_remark1AffineCurve_eq_iff`, `remark1Pullback_constrained_geodesic`: pulled-back
  affine constrained geodesics with `E₀ = (k₃² - k₁²) / 2`.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Set TopologicalSpace VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2209_04700

open TauCeti.Manifold

/-! ### Remark 1: The Flat Case `f(x, y) = x` -/

section Remark1

private def etaBilin2 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  -((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem etaBilin2_apply (v w : ℝ × ℝ) : etaBilin2 v w = -v.1 * w.1 + v.2 * w.2 := by
  rw [etaBilin2, _root_.add_apply, _root_.add_apply, _root_.neg_apply, _root_.neg_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
    _root_.smul_apply, _root_.smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, smul_eq_mul]
  ring

private theorem etaBilin2_symm (v w : ℝ × ℝ) : etaBilin2 v w = etaBilin2 w v := by
  simp only [etaBilin2_apply]; ring

private theorem etaBilin2_nd :
    (∀ v : ℝ × ℝ, (∀ w : ℝ × ℝ, etaBilin2 v w = 0) → v = 0) ∧
      ∀ v : ℝ × ℝ, (∀ w : ℝ × ℝ, etaBilin2 w v = 0) → v = 0 :=
  ⟨fun v hv ↦ Prod.ext
      (by have h := hv (1, 0); rw [etaBilin2_apply] at h; change v.1 = 0; linarith)
      (by have h := hv (0, 1); rw [etaBilin2_apply] at h; change v.2 = 0; linarith),
    fun v hv ↦ Prod.ext
      (by have h := hv (1, 0); rw [etaBilin2_apply] at h; change v.1 = 0; linarith)
      (by have h := hv (0, 1); rw [etaBilin2_apply] at h; change v.2 = 0; linarith)⟩

/-- The canonical 2D Minkowski metric `η_{ab} = diag(-1, +1)` (`-du² + dv²`) of Remark 1. -/
def etaMetric2 : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ)) (M := ℝ × ℝ) where
  toContMDiffSection :=
    { toFun := fun x : ℝ × ℝ ↦
        (etaBilin2 : TangentSpace 𝓘(ℝ, ℝ × ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ) x →L[ℝ] ℝ)
      contMDiff_toFun := fun x₀ ↦ (contMDiffAt_section_iff x₀).2 <|
        (contMDiffAt_const (c := etaBilin2)).congr_of_eventuallyEq <|
          Filter.Eventually.of_forall fun x ↦ by
            refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
            let b : TangentSpace 𝓘(ℝ, ℝ × ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ) x →L[ℝ] ℝ :=
              etaBilin2
            change ((trivializationAt (ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ)
              (fun y ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ) y →L[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ) y →L[ℝ] ℝ) x₀)
              ⟨x, b⟩).2 v w = etaBilin2 v w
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
  symm _ := ⟨etaBilin2_symm⟩
  nondegenerate _ := etaBilin2_nd

@[simp, grind =] theorem etaMetric2_apply (x : ℝ × ℝ) (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :
    etaMetric2 x v w = -(v : ℝ × ℝ).1 * (w : ℝ × ℝ).1 + (v : ℝ × ℝ).2 * (w : ℝ × ℝ).2 :=
  etaBilin2_apply v w

theorem etaMetric2_def (x : ℝ × ℝ) :
    etaMetric2 x =
      -((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) := by
  refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  exact (etaMetric2_apply x v w).trans (etaBilin2_apply v w).symm

/-- Coordinate swap `(u, v) ↦ (v, u)` is a global isometry from `etaMetric2` (`-du² + dv²`) to
`minkowskiMetric2` (`dx² - dt²`). -/
def etaMetric2SwapIsometry : PseudoRiemannianIsometry etaMetric2 minkowskiMetric2 where
  toDiffeomorph := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toDiffeomorph
  apply_mfderiv' x u v := by
    have hmd : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
        (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toDiffeomorph x =
        (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearMap :=
      (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).hasFDerivAt.hasMFDerivAt.mfderiv
    rw [hmd, minkowskiMetric2_apply, etaMetric2_apply]
    change (u : ℝ × ℝ).2 * (v : ℝ × ℝ).2 - (u : ℝ × ℝ).1 * (v : ℝ × ℝ).1 = _
    ring

/-- The open set `{(x, y) : ℝ × ℝ | x ≠ 0}`. -/
def flatNonzeroX : Opens (ℝ × ℝ) := ⟨{p : ℝ × ℝ | p.1 ≠ 0}, isOpen_ne.preimage continuous_fst⟩

theorem flatNonzeroX_def :
    flatNonzeroX = ⟨{p : ℝ × ℝ | p.1 ≠ 0}, isOpen_ne.preimage continuous_fst⟩ := by rfl

@[simp, grind =] theorem mem_flatNonzeroX_iff (p : ℝ × ℝ) : p ∈ flatNonzeroX ↔ p.1 ≠ 0 := by rfl

/-- The positive half-plane `{(x, y) : ℝ × ℝ | 0 < x}`. -/
def flatHalfPlanePos : Opens (ℝ × ℝ) := ⟨{p : ℝ × ℝ | 0 < p.1}, isOpen_Ioi.preimage continuous_fst⟩

theorem flatHalfPlanePos_def :
    flatHalfPlanePos = ⟨{p : ℝ × ℝ | 0 < p.1}, isOpen_Ioi.preimage continuous_fst⟩ := by rfl

@[simp, grind =] theorem mem_flatHalfPlanePos_iff (p : ℝ × ℝ) : p ∈ flatHalfPlanePos ↔ 0 < p.1 := by
  rfl

/-- The open half-plane `{(u, v) : ℝ × ℝ | u < v}`. -/
def flatImageOpen : Opens (ℝ × ℝ) :=
  ⟨{q : ℝ × ℝ | q.1 < q.2}, isOpen_lt continuous_fst continuous_snd⟩

theorem flatImageOpen_def :
    flatImageOpen = ⟨{q : ℝ × ℝ | q.1 < q.2}, isOpen_lt continuous_fst continuous_snd⟩ := by rfl

@[simp, grind =] theorem mem_flatImageOpen_iff (q : ℝ × ℝ) : q ∈ flatImageOpen ↔ q.1 < q.2 := by rfl

/-- The flat Lorentzian metric `γ_{ab} = [[0, x], [x, 0]]` of Remark 1 on `U ⊆ {x ≠ 0}`. -/
def remark1Metric (U : Opens (ℝ × ℝ)) (hU : ∀ p : U, p.1.1 ≠ 0) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ)) (M := U) :=
  offDiagConformalMetric U Prod.fst (contDiff_fst.contMDiff.comp contMDiff_subtype_val) hU

theorem remark1Metric_def (U : Opens (ℝ × ℝ)) (hU : ∀ p : U, p.1.1 ≠ 0) :
    remark1Metric U hU =
      offDiagConformalMetric U Prod.fst (contDiff_fst.contMDiff.comp contMDiff_subtype_val) hU := by
  rfl

@[simp, grind =] theorem remark1Metric_apply (U : Opens (ℝ × ℝ)) (hU : ∀ p : U, p.1.1 ≠ 0)
    (p : U) (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    remark1Metric U hU p v w =
      p.1.1 * ((offDiagCoord p v).1 * (offDiagCoord p w).2 +
        (offDiagCoord p v).2 * (offDiagCoord p w).1) :=
  offDiagConformalMetric_apply U Prod.fst _ hU p v w

/-- Remark 1 coordinate transformation `(x, y) ↦ (y - x²/4, y + x²/4)`. -/
def remark1Map (p : ℝ × ℝ) : ℝ × ℝ := (p.2 - p.1 ^ 2 / 4, p.2 + p.1 ^ 2 / 4)

theorem remark1Map_def (p : ℝ × ℝ) :
    remark1Map p = (p.2 - p.1 ^ 2 / 4, p.2 + p.1 ^ 2 / 4) := by rfl

@[simp, grind =] theorem remark1Map_apply (x y : ℝ) :
    remark1Map (x, y) = (y - x ^ 2 / 4, y + x ^ 2 / 4) := by rfl

/-- Swapped Remark 1 map `(x, y) ↦ (y + x²/4, y - x²/4)` aligning with `minkowskiMetric2`. -/
def remark1SwapMap (p : ℝ × ℝ) : ℝ × ℝ := (p.2 + p.1 ^ 2 / 4, p.2 - p.1 ^ 2 / 4)

theorem remark1SwapMap_def (p : ℝ × ℝ) :
    remark1SwapMap p = (p.2 + p.1 ^ 2 / 4, p.2 - p.1 ^ 2 / 4) := by rfl

@[simp, grind =] theorem remark1SwapMap_apply (x y : ℝ) :
    remark1SwapMap (x, y) = (y + x ^ 2 / 4, y - x ^ 2 / 4) := by rfl

private theorem contDiff_remark1Map : ContDiff ℝ ∞ remark1Map :=
  (contDiff_snd.sub ((contDiff_fst.pow 2).div_const 4)).prodMk
    (contDiff_snd.add ((contDiff_fst.pow 2).div_const 4))

private theorem hasFDerivAt_remark1Map (p : ℝ × ℝ) :
    HasFDerivAt remark1Map
      ((ContinuousLinearMap.snd ℝ ℝ ℝ - (p.1 / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ + (p.1 / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ)) p := by
  have hsq : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1 ^ 2 / 4)
      ((p.1 / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 4) (p.1 / 2) p.1 := by
      convert (hasDerivAt_pow 2 p.1).div_const 4 using 1; ring
    convert h1.hasFDerivAt.comp p hasFDerivAt_fst using 1
    · rfl
    · exact ContinuousLinearMap.ext fun v ↦ by simp; ring
  exact (hasFDerivAt_snd.sub hsq).prodMk (hasFDerivAt_snd.add hsq)

private theorem mfderiv_remark1Map_opens {U : Opens (ℝ × ℝ)} (p : U)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : U ↦ remark1Map q.1) p v : ℝ × ℝ) =
      ((offDiagCoord p v).2 - (p.1.1 / 2) * (offDiagCoord p v).1,
        (offDiagCoord p v).2 + (p.1.1 / 2) * (offDiagCoord p v).1) := by
  have hsub : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Subtype.val : U → ℝ × ℝ) p
      (offDiagCoord p).toContinuousLinearMap := by
    have h0 := ((contMDiff_subtype_val (I := 𝓘(ℝ, ℝ × ℝ)) (U := U) (n := ∞)).mdifferentiable
      (by simp) p).hasMFDerivAt
    rw [mfderiv_subtype_val, ← offDiagCoord_def p] at h0
    exact h0
  have h : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : U ↦ remark1Map q.1) p
      (((ContinuousLinearMap.snd ℝ ℝ ℝ - (p.1.1 / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ + (p.1.1 / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ)).comp
        (offDiagCoord p).toContinuousLinearMap) :=
    (hasFDerivAt_remark1Map p.1).hasMFDerivAt.comp p hsub
  exact (DFunLike.congr_fun h.mfderiv v).trans rfl

/-- On `flatNonzeroX`, `(x, y) ↦ (y - x²/4, y + x²/4)` is a smooth pseudo-Riemannian local
isometry from `γ_{ab} = [[0, x], [x, 0]]` into `etaMetric2` (`-du² + dv²`). -/
theorem isPseudoLocalIsometry_remark1Map_etaMetric2 :
    (remark1Metric flatNonzeroX fun p ↦ (mem_flatNonzeroX_iff p.1).1 p.2).IsPseudoLocalIsometry
      etaMetric2 (fun p : flatNonzeroX ↦ remark1Map p.1) := by
  refine (ContMDiffNondegenerateMetric.isPseudoLocalIsometry_iff).2 ⟨fun p ↦ ?_, fun p u v ↦ ?_⟩
  · have hne : p.1.1 ≠ 0 := (mem_flatNonzeroX_iff p.1).1 p.2
    let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
      { toFun := fun w ↦ (w.2 - (p.1.1 / 2) * w.1, w.2 + (p.1.1 / 2) * w.1)
        invFun := fun z ↦ ((z.2 - z.1) / p.1.1, (z.1 + z.2) / 2)
        map_add' := fun a b ↦ Prod.ext (by simp; ring) (by simp; ring)
        map_smul' := fun r a ↦ Prod.ext (by simp; ring) (by simp; ring)
        left_inv := fun w ↦ Prod.ext (by field_simp [hne]; ring) (by ring)
        right_inv := fun z ↦ Prod.ext (by field_simp [hne]; ring) (by field_simp [hne]; ring)
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun q : flatNonzeroX ↦ remark1Map q.1)
        Set.univ := (contDiff_remark1Map.contMDiff.comp contMDiff_subtype_val).contMDiffOn
    exact TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq hsm isOpen_univ (Set.mem_univ p)
      (by simp [ModelWithCorners.IsInteriorPoint]) (by simp)
      (e := (offDiagCoord p).trans L) (ContinuousLinearMap.ext fun w ↦ by
        rw [mfderiv_remark1Map_opens]; rfl)
  · rw [etaMetric2_apply, mfderiv_remark1Map_opens, mfderiv_remark1Map_opens, remark1Metric_apply]
    ring

/-- On `flatNonzeroX`, `(x, y) ↦ (y + x²/4, y - x²/4)` is a smooth pseudo-Riemannian local
isometry from `γ_{ab} = [[0, x], [x, 0]]` directly into `minkowskiMetric2` (`dx² - dt²`). -/
theorem isPseudoLocalIsometry_remark1SwapMap_minkowskiMetric2 :
    (remark1Metric flatNonzeroX fun p ↦ (mem_flatNonzeroX_iff p.1).1 p.2).IsPseudoLocalIsometry
      minkowskiMetric2 (fun p : flatNonzeroX ↦ remark1SwapMap p.1) := by
  have h1 := isPseudoLocalIsometry_remark1Map_etaMetric2
  have h2 := etaMetric2SwapIsometry.isPseudoLocalIsometry
  have hcomp : (fun p : flatNonzeroX ↦ remark1SwapMap p.1) =
      ⇑etaMetric2SwapIsometry ∘ (fun p : flatNonzeroX ↦ remark1Map p.1) := by
    funext p
    change (p.1.2 + p.1.1 ^ 2 / 4, p.1.2 - p.1.1 ^ 2 / 4) =
      (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ) (remark1Map p.1)
    simp [remark1Map_def]
  rw [hcomp]
  refine (ContMDiffNondegenerateMetric.isPseudoLocalIsometry_iff).2
    ⟨fun p ↦ (h1.1 p).comp 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (h2.1 _), fun p u v ↦ ?_⟩
  rw [mfderiv_comp p (h2.1.contMDiff.mdifferentiable (by simp) _)
      (h1.1.contMDiff.mdifferentiable (by simp) _),
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  dsimp only [Function.comp_apply]
  rw [h2.2, h1.2]

private theorem tangentSpaceOpenEquiv_mfderiv_opens {U V : Opens (ℝ × ℝ)} {Φ : U → V} {p : U}
    (hΦ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) Φ p) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ)) (Φ p) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) Φ p v) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : U ↦ (Φ q : ℝ × ℝ)) p v := by
  have hsub := (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ × ℝ)) (U := V) (n := ∞)).mdifferentiable
    (by simp) (Φ p)
  have hcomp := mfderiv_comp p hsub hΦ
  rw [mfderiv_subtype_val] at hcomp
  exact (DFunLike.congr_fun hcomp v).symm

/-- Global pseudo-Riemannian isometry of Remark 1 on `{(x, y) | x > 0}` onto `{(u, v) | u < v}`
equipped with `etaMetric2` (`-du² + dv²`). -/
def remark1PosIsometry :
    PseudoRiemannianIsometry
      (remark1Metric flatHalfPlanePos fun p ↦ ((mem_flatHalfPlanePos_iff p.1).1 p.2).ne')
      (etaMetric2.restrictOpenTangentSpace flatImageOpen) where
  toDiffeomorph :=
    { toFun := fun p ↦ ⟨remark1Map p.1, (mem_flatImageOpen_iff _).2 <| by
        have hpos : 0 < p.1.1 ^ 2 := sq_pos_of_pos ((mem_flatHalfPlanePos_iff p.1).1 p.2)
        rw [remark1Map_def]; dsimp only; linarith⟩
      invFun := fun q ↦ ⟨(Real.sqrt (2 * (q.1.2 - q.1.1)), (q.1.1 + q.1.2) / 2),
        (mem_flatHalfPlanePos_iff _).2 <|
          Real.sqrt_pos.mpr (mul_pos two_pos (sub_pos.mpr ((mem_flatImageOpen_iff q.1).1 q.2)))⟩
      left_inv := fun p ↦ Subtype.ext <| Prod.ext
        (by
          have hp : 0 < p.1.1 := (mem_flatHalfPlanePos_iff p.1).1 p.2
          change Real.sqrt (2 * ((remark1Map p.1).2 - (remark1Map p.1).1)) = p.1.1
          have hsq : 2 * ((remark1Map p.1).2 - (remark1Map p.1).1) = p.1.1 ^ 2 := by
            rw [remark1Map_def]; dsimp only; ring
          rw [hsq, Real.sqrt_sq hp.le])
        (by
          change ((remark1Map p.1).1 + (remark1Map p.1).2) / 2 = p.1.2
          rw [remark1Map_def]; dsimp only; ring)
      right_inv := fun q ↦ Subtype.ext <| Prod.ext
        (by
          have hq : q.1.1 < q.1.2 := (mem_flatImageOpen_iff q.1).1 q.2
          change (remark1Map (Real.sqrt (2 * (q.1.2 - q.1.1)), (q.1.1 + q.1.2) / 2)).1 = q.1.1
          rw [remark1Map_apply, Real.sq_sqrt (mul_nonneg zero_le_two (sub_nonneg.mpr hq.le))]; ring)
        (by
          have hq : q.1.1 < q.1.2 := (mem_flatImageOpen_iff q.1).1 q.2
          change (remark1Map (Real.sqrt (2 * (q.1.2 - q.1.1)), (q.1.1 + q.1.2) / 2)).2 = q.1.2
          rw [remark1Map_apply, Real.sq_sqrt (mul_nonneg zero_le_two (sub_nonneg.mpr hq.le))]; ring)
      contMDiff_toFun :=
        (ContMDiff.subtypeVal_comp_iff flatImageOpen _).1
          (contDiff_remark1Map.contMDiff.comp contMDiff_subtype_val)
      contMDiff_invFun :=
        (ContMDiff.subtypeVal_comp_iff flatHalfPlanePos _).1 fun q ↦ by
          have hpos : 2 * (q.1.2 - q.1.1) ≠ 0 :=
            (mul_pos two_pos (sub_pos.mpr ((mem_flatImageOpen_iff q.1).1 q.2))).ne'
          have hlin : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ ↦ 2 * (z.2 - z.1)) q.1 :=
            contDiffAt_const.mul (contDiffAt_snd.sub contDiffAt_fst)
          have hsqrt : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ ↦ Real.sqrt (2 * (z.2 - z.1))) q.1 :=
            hlin.sqrt hpos
          have hmid : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ ↦ (z.1 + z.2) / 2) q.1 :=
            (contDiffAt_fst.add contDiffAt_snd).div_const 2
          exact (hsqrt.prodMk hmid).contMDiffAt.comp q contMDiff_subtype_val.contMDiffAt }
  apply_mfderiv' p u v := by
    let Φ : flatHalfPlanePos → flatImageOpen := fun x ↦ ⟨remark1Map x.1,
      (mem_flatImageOpen_iff _).2 <| by
        have hpos : 0 < x.1.1 ^ 2 := sq_pos_of_pos ((mem_flatHalfPlanePos_iff x.1).1 x.2)
        rw [remark1Map_def]; dsimp only; linarith⟩
    have hΦ_diff : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) Φ p :=
      (((ContMDiff.subtypeVal_comp_iff flatImageOpen Φ).1
        (contDiff_remark1Map.contMDiff.comp contMDiff_subtype_val)) p).mdifferentiableAt (by simp)
    change etaMetric2.restrictOpenTangentSpace flatImageOpen (Φ p)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) Φ p u) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) Φ p v) =
      remark1Metric flatHalfPlanePos _ p u v
    rw [ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply,
      tangentSpaceOpenEquiv_mfderiv_opens hΦ_diff u,
      tangentSpaceOpenEquiv_mfderiv_opens hΦ_diff v]
    change etaMetric2 (remark1Map p.1)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : flatHalfPlanePos ↦ remark1Map q.1) p u)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : flatHalfPlanePos ↦ remark1Map q.1) p v) = _
    rw [etaMetric2_apply, mfderiv_remark1Map_opens, mfderiv_remark1Map_opens, remark1Metric_apply]
    ring

@[simp, grind =] theorem remark1PosIsometry_coe_apply (p : flatHalfPlanePos) :
    (remark1PosIsometry p : ℝ × ℝ) = remark1Map p.1 := by rfl

/-- Remark 1 affine geodesic curve `t ↦ (k₁ t + k₂, k₃ t + k₄)` in `(u, v)` coordinates. -/
def remark1AffineCurve (k₁ k₂ k₃ k₄ : ℝ) (t : ℝ) : ℝ × ℝ := (k₁ * t + k₂, k₃ * t + k₄)

theorem remark1AffineCurve_def (k₁ k₂ k₃ k₄ t : ℝ) :
    remark1AffineCurve k₁ k₂ k₃ k₄ t = (k₁ * t + k₂, k₃ * t + k₄) := by rfl

@[simp, grind =] theorem remark1AffineCurve_apply (k₁ k₂ k₃ k₄ t : ℝ) :
    remark1AffineCurve k₁ k₂ k₃ k₄ t = (k₁ * t + k₂, k₃ * t + k₄) := by rfl

/-- The affine curve `u(t) = k₁ t + k₂, v(t) = k₃ t + k₄` is a global pseudo-geodesic of
`etaMetric2` (`-du² + dv²`). -/
theorem isPseudoGeodesicCurve_remark1AffineCurve (k₁ k₂ k₃ k₄ : ℝ) :
    etaMetric2.IsPseudoGeodesicCurve (remark1AffineCurve k₁ k₂ k₃ k₄) := by
  let swapIso : PseudoRiemannianIsometry minkowskiPlaneMetric etaMetric2 :=
    { toDiffeomorph := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toDiffeomorph
      apply_mfderiv' := fun x u v ↦ by
        have hmd : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
            (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toDiffeomorph x =
            (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearMap :=
          (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).hasFDerivAt.hasMFDerivAt.mfderiv
        rw [hmd, etaMetric2_apply, minkowskiPlaneMetric_apply]
        change -((u : ℝ × ℝ).2) * (v : ℝ × ℝ).2 + (u : ℝ × ℝ).1 * (v : ℝ × ℝ).1 = _
        ring }
  have hgeo := minkowskiPlaneMetric_isPseudoGeodesicCurveFrom_affine (k₄, k₂) (k₃, k₁)
  have hcomp :=
    swapIso.isPseudoLocalIsometry.isPseudoGeodesicCurve_comp hgeo.isPseudoGeodesicCurveOn
  have heq : (⇑swapIso ∘ fun t : ℝ ↦ (k₄, k₂) + t • (k₃, k₁)) = remark1AffineCurve k₁ k₂ k₃ k₄ := by
    funext t
    change (((k₄, k₂) + t • (k₃, k₁)).2, ((k₄, k₂) + t • (k₃, k₁)).1) = _
    rw [remark1AffineCurve_apply]; simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
    exact Prod.ext (by ring) (by ring)
  rwa [heq] at hcomp

/-- Along `remark1AffineCurve k₁ k₂ k₃ k₄`, the quadratic energy constraint
`(1 / 2) η(γ'(t), γ'(t)) = E₀` is equivalent to `E₀ = (k₃² - k₁²) / 2` (Remark 1). -/
theorem half_etaMetric2_remark1AffineCurve_eq_iff (k₁ k₂ k₃ k₄ t E₀ : ℝ) :
    (1 / 2 : ℝ) * etaMetric2 (remark1AffineCurve k₁ k₂ k₃ k₄ t)
        (curveVelocity 𝓘(ℝ, ℝ × ℝ) (remark1AffineCurve k₁ k₂ k₃ k₄) t)
        (curveVelocity 𝓘(ℝ, ℝ × ℝ) (remark1AffineCurve k₁ k₂ k₃ k₄) t) = E₀ ↔
      E₀ = (k₃ ^ 2 - k₁ ^ 2) / 2 := by
  have hvel : (curveVelocity 𝓘(ℝ, ℝ × ℝ) (remark1AffineCurve k₁ k₂ k₃ k₄) t : ℝ × ℝ) =
      (k₁, k₃) := by
    rw [curveVelocity_eq_deriv]
    have hd1 : HasDerivAt (fun r : ℝ ↦ k₁ * r + k₂) k₁ t := by
      simpa using (hasDerivAt_id t |>.const_mul k₁).add_const k₂
    have hd2 : HasDerivAt (fun r : ℝ ↦ k₃ * r + k₄) k₃ t := by
      simpa using (hasDerivAt_id t |>.const_mul k₃).add_const k₄
    exact (hd1.prodMk hd2).deriv
  rw [etaMetric2_apply, hvel]
  constructor <;> intro h <;> linarith

/-- Pulling back the Remark 1 affine solution `(k₁ t + k₂, k₃ t + k₄)` on any open set `s` where
`k₁ t + k₂ < k₃ t + k₄` yields a constrained geodesic of `γ_{ab} = [[0, x], [x, 0]]` on
`flatHalfPlanePos` with energy `E₀ = (k₃² - k₁²) / 2`. -/
theorem remark1Pullback_constrained_geodesic {k₁ k₂ k₃ k₄ : ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hlt : ∀ t ∈ s, k₁ * t + k₂ < k₃ * t + k₄) :
    let g := remark1Metric flatHalfPlanePos fun p ↦ ((mem_flatHalfPlanePos_iff p.1).1 p.2).ne'
    let γ_uv : ℝ → flatImageOpen := fun t ↦
      if h : k₁ * t + k₂ < k₃ * t + k₄ then
        ⟨(k₁ * t + k₂, k₃ * t + k₄), (mem_flatImageOpen_iff _).2 h⟩
      else ⟨(0, 1), (mem_flatImageOpen_iff _).2 zero_lt_one⟩
    let γ : ℝ → flatHalfPlanePos := remark1PosIsometry.symm ∘ γ_uv
    g.IsPseudoGeodesicCurveOn γ s ∧
      ∀ t ∈ s,
        (1 / 2 : ℝ) * g (γ t) (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ s t)
          (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ s t) = (k₃ ^ 2 - k₁ ^ 2) / 2 := by
  intro g γ_uv γ
  have hval_eq : Set.EqOn (fun t ↦ (γ_uv t : ℝ × ℝ)) (remark1AffineCurve k₁ k₂ k₃ k₄) s := by
    intro t ht; simp only [γ_uv, remark1AffineCurve_apply]
    split_ifs with h
    · rfl
    · exact absurd (hlt t ht) h
  have haff_geo : etaMetric2.IsPseudoGeodesicCurveOn (remark1AffineCurve k₁ k₂ k₃ k₄) s :=
    ((etaMetric2.isPseudoGeodesicCurve_def).1
      (isPseudoGeodesicCurve_remark1AffineCurve k₁ k₂ k₃ k₄)).mono hs.uniqueDiffOn (subset_univ s)
  have hγ_uv_c2 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) 2 γ_uv s :=
    (TauCeti.ContMDiffOn.subtypeVal_comp_iff flatImageOpen γ_uv s).1
      (haff_geo.contMDiffOn.congr hval_eq)
  have hsub_iso : (etaMetric2.restrictOpenTangentSpace flatImageOpen).IsPseudoLocalIsometry
      etaMetric2 (Subtype.val : flatImageOpen → ℝ × ℝ) := by
    refine (ContMDiffNondegenerateMetric.isPseudoLocalIsometry_iff).2 ⟨fun q ↦ ?_, fun q u v ↦ ?_⟩
    · exact TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq
        (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ × ℝ)) (U := flatImageOpen)).contMDiffOn isOpen_univ
        (Set.mem_univ q) (by simp [ModelWithCorners.IsInteriorPoint]) (by simp)
        (e := tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ)) q) (mfderiv_subtype_val q).symm
    · rw [mfderiv_subtype_val, ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply]; rfl
  have hγ_uv_geo : (etaMetric2.restrictOpenTangentSpace flatImageOpen).IsPseudoGeodesicCurveOn
      γ_uv s := by
    rw [← hsub_iso.isPseudoGeodesicCurveOn_comp_iff hγ_uv_c2,
      etaMetric2.isPseudoGeodesicCurveOn_iff_chart hs.uniqueDiffOn]
    refine ⟨haff_geo.contMDiffOn.congr hval_eq, fun t ht ↦ ?_⟩
    have hch := ((etaMetric2.isPseudoGeodesicCurveOn_iff_chart hs.uniqueDiffOn).1 haff_geo).2 t ht
    have h1_on : Set.EqOn (derivWithin (Subtype.val ∘ γ_uv) s)
        (derivWithin (remark1AffineCurve k₁ k₂ k₃ k₄) s) s := fun r hr ↦
      derivWithin_congr hval_eq (hval_eq hr)
    have h2 : derivWithin (derivWithin (Subtype.val ∘ γ_uv) s) s t =
        derivWithin (derivWithin (remark1AffineCurve k₁ k₂ k₃ k₄) s) s t :=
      derivWithin_congr h1_on (h1_on ht)
    have hpt : (γ_uv t : ℝ × ℝ) = remark1AffineCurve k₁ k₂ k₃ k₄ t := hval_eq ht
    simpa only [Function.comp_apply, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.id_comp, hpt, h2, h1_on ht] using hch
  refine ⟨(remark1PosIsometry.symm.isPseudoGeodesicCurveOn_comp_iff).2 hγ_uv_geo, fun t ht ↦ ?_⟩
  have hγ_uv_md : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) γ_uv s t :=
    hγ_uv_c2.mdifferentiableOn (by decide) t ht
  have hvel_symm : curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ s t =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) remark1PosIsometry.symm (γ_uv t)
        (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ_uv s t) :=
    curveVelocityWithin_map (remark1PosIsometry.symm.contMDiff.mdifferentiable (by simp) _)
      (hs.uniqueDiffWithinAt ht) hγ_uv_md
  rw [hvel_symm]
  change (1 / 2 : ℝ) * g (remark1PosIsometry.symm (γ_uv t))
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) remark1PosIsometry.symm (γ_uv t)
      (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ_uv s t))
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) remark1PosIsometry.symm (γ_uv t)
      (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ_uv s t)) = _
  rw [remark1PosIsometry.symm.apply_mfderiv,
    ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply]
  have hsub := (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ × ℝ)) (U := flatImageOpen)
    (n := ∞)).mdifferentiable (by simp) (γ_uv t)
  have hvel_sub : (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ)) (γ_uv t)
      (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ_uv s t) : ℝ × ℝ) = (k₁, k₃) := by
    have hcomp := curveVelocityWithin_map (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓘(ℝ, ℝ × ℝ))
      (f := (Subtype.val : flatImageOpen → ℝ × ℝ)) hsub (hs.uniqueDiffWithinAt ht) hγ_uv_md
    rw [mfderiv_subtype_val] at hcomp
    change (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ)) (γ_uv t)).toContinuousLinearMap
      (curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) γ_uv s t) = _
    rw [← hcomp, curveVelocityWithin_eq_derivWithin, derivWithin_of_mem_nhds (hs.mem_nhds ht)]
    refine (Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hs.mem_nhds ht)
      hval_eq)).trans ?_
    have hd1 : HasDerivAt (fun r : ℝ ↦ k₁ * r + k₂) k₁ t := by
      simpa using (hasDerivAt_id' t |>.const_mul k₁).add_const k₂
    have hd2 : HasDerivAt (fun r : ℝ ↦ k₃ * r + k₄) k₃ t := by
      simpa using (hasDerivAt_id' t |>.const_mul k₃).add_const k₄
    exact (hd1.prodMk hd2).deriv
  rw [etaMetric2_apply, hvel_sub]; ring

end Remark1

end Papers.arxiv_2209_04700
