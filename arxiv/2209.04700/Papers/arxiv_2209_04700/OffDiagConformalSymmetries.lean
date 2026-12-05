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

public import PaperLib.Geometry.PseudoRiemannian.ConformalKillingTensor
public import Papers.arxiv_2209_04700.Defs
public import Papers.arxiv_2209_04700.OffDiagConformalMetric

import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Curvature, Symmetries, and QFI Reduction for the Off-Diagonal Conformal Metric

Formalization of curvature (`eq.r1`), two-parameter CKV/KV/CKT families (`eq.2d5`--`eq.2d7a`), and
the general Section 6 QFI PDE reduction and integrability condition (`eq.2d3`--`eq.2d9`) for the
two-dimensional off-diagonal conformal metric
$\gamma_{ab} = f(x, y) \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ of Mitsopoulos and Tsamparlis
(`arXiv:2209.04700v1`, Section 6), proved under standard Lean axioms.

## Main declarations
- `offDiagCurvatureNum`, `ricciTensor_offDiagConformalMetric_apply`,
  `scalarCurvature_offDiagConformalMetric`, `offDiagConformalMetric_riemann_eq_half_scalar`:
  Riemann, Ricci, and scalar curvature $R = -2 f^{-2}(f_{,xy} - f_{,x} f_{,y} / f)$ (`eq.r1`).
- `offDiagCKVField`, `offDiagCKVFactor`, `isConformalKillingFieldWith_offDiagCKVField`,
  `isKillingField_offDiagCKVField_iff`, `offDiagCKT`, `offDiagCKTAssoc`,
  `isConformalKillingTensor2With_offDiagCKT`: two-parameter CKV, KV, and CKT families.
- `offDiagQFI`, `IsOffDiagQFIPDESolution`, `IsOffDiagQFIPDESolution.isConstrainedQFI`,
  `IsOffDiagQFIPDESolution.integrability_eq`: general Section 6 QFI `I_{(0)1}` and PDE system
  (`eq.2d3`--`eq.2d9`).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Set TopologicalSpace VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2209_04700

open TauCeti.Manifold

/-! ### 1. Riemann, Ricci, and Scalar Curvature (`eq.r1`) -/

section Curvature

variable {U : Opens (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
  {hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ)}
  {hf_ne : ∀ p : U, f p.1 ≠ 0}

private theorem mdiffAt_partialX' (p : U) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent
      (fun q : U ↦ TotalSpace.mk' (ℝ × ℝ) q (offDiagPartialX U q)) p :=
  (contMDiff_offDiagPartialX U p).mdifferentiableAt (by simp)

private theorem mdiffAt_partialY' (p : U) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent
      (fun q : U ↦ TotalSpace.mk' (ℝ × ℝ) q (offDiagPartialY U q)) p :=
  (contMDiff_offDiagPartialY U p).mdifferentiableAt (by simp)

/-- The curvature numerator `f_{,xy} - f_{,x} f_{,y} / f` appearing in `eq.r1`. -/
def offDiagCurvatureNum (U : Opens (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (p : U) : ℝ :=
  partialXYOn U f p - partialXOn U f p * partialYOn U f p / f p.1

theorem offDiagCurvatureNum_def (U : Opens (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (p : U) :
    offDiagCurvatureNum U f p =
      partialXYOn U f p - partialXOn U f p * partialYOn U f p / f p.1 := by rfl

@[simp, grind =] theorem offDiagCurvatureNum_apply (U : Opens (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (p : U) :
    offDiagCurvatureNum U f p =
      partialXYOn U f p - partialXOn U f p * partialYOn U f p / f p.1 := by rfl

theorem contMDiff_partialXOn (U : Opens (ℝ × ℝ)) (f : ℝ × ℝ → ℝ)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ)) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (partialXOn U f) := by
  rw [funext (partialXOn_def U f)]
  exact (ContMDiff.contMDiff_mvfderiv_apply hf (m := ∞) (by simp)).comp
    (contMDiff_offDiagPartialX U)

theorem contMDiff_partialYOn (U : Opens (ℝ × ℝ)) (f : ℝ × ℝ → ℝ)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ)) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (partialYOn U f) := by
  rw [funext (partialYOn_def U f)]
  exact (ContMDiff.contMDiff_mvfderiv_apply hf (m := ∞) (by simp)).comp
    (contMDiff_offDiagPartialY U)

/-- Curvature operator: `R(∂_x, ∂_y) ∂_x = -((f_{,xy} - f_{,x} f_{,y} / f) / f) ∂_x`. -/
theorem curvatureTensor_offDiagConformalMetric_partialX_partialY_partialX (p : U) :
    (offDiagConformalMetric U f hf hf_ne).leviCivitaConnection.curvatureTensor p
      (offDiagPartialX U p) (offDiagPartialY U p) (offDiagPartialX U p) =
      -(offDiagCurvatureNum U f p / f p.1) • offDiagPartialX U p := by
  let g := offDiagConformalMetric U f hf hf_ne
  rw [g.leviCivitaConnection.curvatureTensor_apply p (contMDiff_offDiagPartialX U)
      (contMDiff_offDiagPartialY U) (contMDiff_offDiagPartialX U),
    g.leviCivitaConnection.curvatureOperator_apply,
    mlieBracket_offDiagPartialX_offDiagPartialY, map_zero, sub_zero]
  have hYX : (fun q : U ↦ g.leviCivitaConnection (offDiagPartialX U) q (offDiagPartialY U q)) =
      0 := funext leviCivitaConnection_offDiagConformalMetric_partialY_partialX
  have hXX : (fun q : U ↦ g.leviCivitaConnection (offDiagPartialX U) q (offDiagPartialX U q)) =
      (fun q : U ↦ partialXOn U f q / f q.1) • offDiagPartialX U :=
    funext leviCivitaConnection_offDiagConformalMetric_partialX_partialX
  rw [hYX, CovariantDerivative.zero g.leviCivitaConnection, Pi.zero_apply, _root_.zero_apply,
    zero_sub, hXX]
  have hq_diff : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (fun q : U ↦ partialXOn U f q / f q.1) p :=
    ((contMDiff_partialXOn U f hf p).mdifferentiableAt (by simp)).div
      ((hf p).mdifferentiableAt (by simp)) (hf_ne p)
  have hleib := g.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz
    (mdiffAt_partialX' p) hq_diff (Set.mem_univ p)
  rw [hleib, _root_.add_apply, ContinuousLinearMap.smulRight_apply, _root_.smul_apply,
    leviCivitaConnection_offDiagConformalMetric_partialY_partialX, smul_zero, zero_add]
  have hdiv : mvfderiv 𝓘(ℝ, ℝ × ℝ) (fun q : U ↦ partialXOn U f q / f q.1) p
      (offDiagPartialY U p) = offDiagCurvatureNum U f p / f p.1 := by
    have hpx_d : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (partialXOn U f) p :=
      (contMDiff_partialXOn U f hf p).mdifferentiableAt (by simp)
    have hf_d : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (f ∘ Subtype.val : U → ℝ) p :=
      (hf p).mdifferentiableAt (by simp)
    have hinv_d : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (fun q : U ↦ (f q.1)⁻¹) p := hf_d.inv (hf_ne p)
    have hinv : mvfderiv 𝓘(ℝ, ℝ × ℝ) (fun q : U ↦ (f q.1)⁻¹) p (offDiagPartialY U p) =
        -(f p.1 ^ 2)⁻¹ * partialYOn U f p := by
      have hsc := DFunLike.congr_fun
        (TauCeti.mvfderiv_scalar_comp hf_d (differentiableAt_inv (hf_ne p)))
        (offDiagPartialY U p)
      change mvfderiv 𝓘(ℝ, ℝ × ℝ) (fun q : U ↦ (f q.1)⁻¹) p (offDiagPartialY U p) =
        deriv Inv.inv (f p.1) * mvfderiv 𝓘(ℝ, ℝ × ℝ) (f ∘ Subtype.val : U → ℝ) p
          (offDiagPartialY U p) at hsc
      rw [hsc, (hasDerivAt_inv (hf_ne p)).deriv, partialYOn_apply]
    have hm := DFunLike.congr_fun (mvfderiv_mul hpx_d hinv_d) (offDiagPartialY U p)
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul] at hm
    change mvfderiv 𝓘(ℝ, ℝ × ℝ) (fun q : U ↦ partialXOn U f q * (f q.1)⁻¹) p
        (offDiagPartialY U p) = _ at hm
    rw [show (fun q : U ↦ partialXOn U f q / f q.1) =
        fun q : U ↦ partialXOn U f q * (f q.1)⁻¹ from funext fun _ ↦ div_eq_mul_inv _ _,
      hm, hinv, offDiagCurvatureNum_apply, partialXYOn_apply]
    have hne := hf_ne p; field_simp [hne]; ring
  rw [hdiv, neg_smul]

/-- Lowered Riemann component `g(R(∂_x, ∂_y) ∂_x, ∂_y) = -(f_{,xy} - f_{,x} f_{,y} / f)`. -/
theorem offDiagConformalMetric_curvatureTensor_partialX_partialY_partialX_partialY (p : U) :
    offDiagConformalMetric U f hf hf_ne p
      ((offDiagConformalMetric U f hf hf_ne).leviCivitaConnection.curvatureTensor p
        (offDiagPartialX U p) (offDiagPartialY U p) (offDiagPartialX U p))
      (offDiagPartialY U p) = -offDiagCurvatureNum U f p := by
  rw [curvatureTensor_offDiagConformalMetric_partialX_partialY_partialX, map_smul,
    _root_.smul_apply, smul_eq_mul, offDiagConformalMetric_apply, offDiagCoord_offDiagPartialX,
    offDiagCoord_offDiagPartialY]
  have hne := hf_ne p; field_simp [hne]; ring

/-- Lowered Riemann component `R_{1212} = g(R(∂_x, ∂_y) ∂_y, ∂_x) = f_{,xy} - f_{,x} f_{,y} / f`
(`eq.r1`). -/
theorem offDiagConformalMetric_curvatureTensor_partialX_partialY_partialY_partialX (p : U) :
    offDiagConformalMetric U f hf hf_ne p
      ((offDiagConformalMetric U f hf hf_ne).leviCivitaConnection.curvatureTensor p
        (offDiagPartialX U p) (offDiagPartialY U p) (offDiagPartialY U p))
      (offDiagPartialX U p) = offDiagCurvatureNum U f p := by
  let g := offDiagConformalMetric U f hf hf_ne
  rw [g.apply_comm, ← neg_neg (g p (offDiagPartialX U p) _),
    ← g.isLeviCivitaConnection_leviCivitaConnection.apply_curvatureTensor_eq_neg,
    offDiagConformalMetric_curvatureTensor_partialX_partialY_partialX_partialY, neg_neg]

private theorem offDiagConformalMetric_eq_of_pairing (p : U) (w : TangentSpace 𝓘(ℝ, ℝ × ℝ) p)
    (a b : ℝ)
    (hX : offDiagConformalMetric U f hf hf_ne p w (offDiagPartialX U p) = f p.1 * b)
    (hY : offDiagConformalMetric U f hf hf_ne p w (offDiagPartialY U p) = f p.1 * a) :
    offDiagCoord p w = (a, b) := by
  rw [offDiagConformalMetric_apply, offDiagCoord_offDiagPartialX] at hX
  rw [offDiagConformalMetric_apply, offDiagCoord_offDiagPartialY] at hY
  simp only [mul_zero, mul_one, zero_add, add_zero] at hX hY
  exact Prod.ext (mul_left_cancel₀ (hf_ne p) hY) (mul_left_cancel₀ (hf_ne p) hX)

/-- Curvature operator: `R(∂_x, ∂_y) ∂_y = ((f_{,xy} - f_{,x} f_{,y} / f) / f) ∂_y`. -/
theorem curvatureTensor_offDiagConformalMetric_partialX_partialY_partialY (p : U) :
    (offDiagConformalMetric U f hf hf_ne).leviCivitaConnection.curvatureTensor p
      (offDiagPartialX U p) (offDiagPartialY U p) (offDiagPartialY U p) =
      (offDiagCurvatureNum U f p / f p.1) • offDiagPartialY U p := by
  let g := offDiagConformalMetric U f hf hf_ne
  have h1 : g p (g.leviCivitaConnection.curvatureTensor p
      (offDiagPartialX U p) (offDiagPartialY U p) (offDiagPartialY U p)) (offDiagPartialX U p) =
      offDiagCurvatureNum U f p :=
    offDiagConformalMetric_curvatureTensor_partialX_partialY_partialY_partialX p
  have h2 : g p (g.leviCivitaConnection.curvatureTensor p
      (offDiagPartialX U p) (offDiagPartialY U p) (offDiagPartialY U p)) (offDiagPartialY U p) =
      0 := by
    have hskew := g.isLeviCivitaConnection_leviCivitaConnection.apply_curvatureTensor_eq_neg
      p (offDiagPartialX U p) (offDiagPartialY U p) (offDiagPartialY U p) (offDiagPartialY U p)
    rw [g.apply_comm p (offDiagPartialY U p)] at hskew; linarith
  apply (offDiagCoord p).injective
  rw [map_smul, offDiagCoord_offDiagPartialY, Prod.smul_mk, smul_eq_mul, smul_eq_mul, mul_zero,
    mul_one]
  refine offDiagConformalMetric_eq_of_pairing p _ _ _ ?_ (by linarith)
  have hne := hf_ne p; field_simp [hne]; exact h1

/-- Exact Ricci tensor: `Ric_p(u, v) = -((f_{,xy} - f_{,x} f_{,y} / f) / f²) * g_p(u, v)`. -/
theorem ricciTensor_offDiagConformalMetric_apply (p : U) (u v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    (offDiagConformalMetric U f hf hf_ne).leviCivitaConnection.ricciTensor p u v =
      -(offDiagCurvatureNum U f p / f p.1 ^ 2) * offDiagConformalMetric U f hf hf_ne p u v := by
  let g := offDiagConformalMetric U f hf hf_ne
  change g.leviCivitaConnection.ricciTensor p u v =
    -(offDiagCurvatureNum U f p / f p.1 ^ 2) * g p u v
  let bp : Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :=
    (Module.Basis.mk (v := ![((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))])
      (by
        rw [Fintype.linearIndependent_iff]; intro c hc i
        have h0 := congrArg Prod.fst hc; have h1 := congrArg Prod.snd hc
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.smul_mk,
          smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero, zero_add,
          Prod.fst_zero, Prod.snd_zero] at h0 h1
        fin_cases i <;> assumption)
      (by
        intro x _; rw [Submodule.mem_span_range_iff_exists_fun]
        exact ⟨![x.1, x.2],
          Prod.ext (by simp [Fin.sum_univ_two]) (by simp [Fin.sum_univ_two])⟩)).map
      (offDiagCoord p).symm.toLinearEquiv
  have hb0 : bp 0 = offDiagPartialX U p := by simp [bp, offDiagPartialX_def, offDiagVecField_def]
  have hb1 : bp 1 = offDiagPartialY U p := by simp [bp, offDiagPartialY_def, offDiagVecField_def]
  have hrepr0 (w : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) : bp.repr w 0 = (offDiagCoord p w).1 := by
    have h := congrArg (fun z ↦ (offDiagCoord p z).1) (bp.sum_repr w)
    rw [Fin.sum_univ_two, hb0, hb1, map_add, map_smul, map_smul,
      offDiagCoord_offDiagPartialX, offDiagCoord_offDiagPartialY] at h
    simpa using h
  have hrepr1 (w : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) : bp.repr w 1 = (offDiagCoord p w).2 := by
    have h := congrArg (fun z ↦ (offDiagCoord p z).2) (bp.sum_repr w)
    rw [Fin.sum_univ_two, hb0, hb1, map_add, map_smul, map_smul,
      offDiagCoord_offDiagPartialX, offDiagCoord_offDiagPartialY] at h
    simpa using h
  have hRxx : g.leviCivitaConnection.ricciTensor p (offDiagPartialX U p) (offDiagPartialX U p) =
      0 := by
    rw [g.leviCivitaConnection.ricciTensor_eq_sum p bp, Fin.sum_univ_two, hb0, hb1,
      g.leviCivitaConnection.curvatureTensor_self, hrepr1,
      g.leviCivitaConnection.curvatureTensor_antisymm, LinearMap.neg_apply,
      curvatureTensor_offDiagConformalMetric_partialX_partialY_partialX]
    simp
  have hRyy : g.leviCivitaConnection.ricciTensor p (offDiagPartialY U p) (offDiagPartialY U p) =
      0 := by
    rw [g.leviCivitaConnection.ricciTensor_eq_sum p bp, Fin.sum_univ_two, hb0, hb1,
      g.leviCivitaConnection.curvatureTensor_self, hrepr0,
      curvatureTensor_offDiagConformalMetric_partialX_partialY_partialY]
    simp
  have hRyx : g.leviCivitaConnection.ricciTensor p (offDiagPartialY U p) (offDiagPartialX U p) =
      -(offDiagCurvatureNum U f p / f p.1) := by
    rw [g.leviCivitaConnection.ricciTensor_eq_sum p bp, Fin.sum_univ_two, hb0, hb1,
      g.leviCivitaConnection.curvatureTensor_self, hrepr0,
      curvatureTensor_offDiagConformalMetric_partialX_partialY_partialX]
    simp
  have hRxy : g.leviCivitaConnection.ricciTensor p (offDiagPartialX U p) (offDiagPartialY U p) =
      -(offDiagCurvatureNum U f p / f p.1) := by
    rw [g.leviCivitaConnection.ricciTensor_eq_sum p bp, Fin.sum_univ_two, hb0, hb1,
      g.leviCivitaConnection.curvatureTensor_self, hrepr1,
      g.leviCivitaConnection.curvatureTensor_antisymm, LinearMap.neg_apply,
      curvatureTensor_offDiagConformalMetric_partialX_partialY_partialY]
    simp
  conv_lhs => rw [offDiagVec_decomp p u, offDiagVec_decomp p v]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hRxx, hRyy, hRxy, hRyx, mul_zero, add_zero, zero_add]
  have hg_eq : g.toContMDiffSection p = offDiagConformalMetric U f hf hf_ne p := rfl
  rw [hg_eq, offDiagConformalMetric_apply]
  have hne := hf_ne p; field_simp [hne]; ring

/-- **Exact scalar curvature formula (`eq.r1`)**:
`R = -2 * (f_{,xy} - f_{,x} f_{,y} / f) / f²`. -/
theorem scalarCurvature_offDiagConformalMetric (p : U) :
    (offDiagConformalMetric U f hf hf_ne).scalarCurvature
      (offDiagConformalMetric U f hf hf_ne).leviCivitaConnection p =
      -2 * offDiagCurvatureNum U f p / f p.1 ^ 2 := by
  let g := offDiagConformalMetric U f hf hf_ne
  let c : ℝ := -(offDiagCurvatureNum U f p / f p.1 ^ 2)
  have hop : g.ricciOp g.leviCivitaConnection p = c • LinearMap.id := by
    ext u
    have h := (g.nondegenerate p).1 (g.ricciOp g.leviCivitaConnection p u - c • u) fun v ↦ by
      change g p (g.ricciOp g.leviCivitaConnection p u - c • u) v = 0
      rw [map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, smul_eq_mul,
        g.apply_ricciOp_apply, ricciTensor_offDiagConformalMetric_apply]
      exact sub_self _
    exact sub_eq_zero.mp h
  rw [g.scalarCurvature_eq_trace_ricciOp, hop, map_smul, LinearMap.trace_id,
    LinearEquiv.finrank_eq (offDiagCoord p).toLinearEquiv, Module.finrank_prod,
    Module.finrank_self]
  simp only [c, smul_eq_mul, Nat.cast_add, Nat.cast_one]; ring

/-- **Section 6 curvature identity (`eq.r1`)**:
`R_{1212} = f_{,xy} - f_{,x} f_{,y} / f = (R / 2) * γ_{1212}` with `γ_{1212} = -f²`. -/
theorem offDiagConformalMetric_riemann_eq_half_scalar (p : U) :
    let g := offDiagConformalMetric U f hf hf_ne
    let γ₁₂₁₂ := g p (offDiagPartialX U p) (offDiagPartialX U p) *
        g p (offDiagPartialY U p) (offDiagPartialY U p) -
      (g p (offDiagPartialX U p) (offDiagPartialY U p)) ^ 2
    g p (g.leviCivitaConnection.curvatureTensor p
        (offDiagPartialX U p) (offDiagPartialY U p) (offDiagPartialY U p))
      (offDiagPartialX U p) =
      (g.scalarCurvature g.leviCivitaConnection p / 2) * γ₁₂₁₂ ∧
      γ₁₂₁₂ = -(f p.1) ^ 2 := by
  intro g γ₁₂₁₂
  have hγ : γ₁₂₁₂ = -(f p.1) ^ 2 := by
    dsimp only [γ₁₂₁₂, g]
    simp only [offDiagConformalMetric_apply, offDiagCoord_offDiagPartialX,
      offDiagCoord_offDiagPartialY]
    ring
  refine ⟨?_, hγ⟩
  dsimp only [g]
  rw [hγ, offDiagConformalMetric_curvatureTensor_partialX_partialY_partialY_partialX,
    scalarCurvature_offDiagConformalMetric]
  have hne := hf_ne p; field_simp [hne]

end Curvature

/-! ### 2. Two-Parameter Families of CKVs, KVs, and CKTs (`eq.2d5`–`eq.2d7a`) -/

section Symmetries

variable {U : Opens (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
  {hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ)}
  {hf_ne : ∀ p : U, f p.1 ≠ 0}

/-- The two-parameter conformal Killing vector field `B = F₂(x) ∂_x + F₁(y) ∂_y` (`eq.2d5`). -/
def offDiagCKVField (U : Opens (ℝ × ℝ)) (F₁ F₂ : ℝ → ℝ) (p : U) :
    TangentSpace 𝓘(ℝ, ℝ × ℝ) p :=
  offDiagVecField U (fun q ↦ (F₂ q.1.1, F₁ q.1.2)) p

theorem offDiagCKVField_def (U : Opens (ℝ × ℝ)) (F₁ F₂ : ℝ → ℝ) (p : U) :
    offDiagCKVField U F₁ F₂ p = offDiagVecField U (fun q ↦ (F₂ q.1.1, F₁ q.1.2)) p := by rfl

@[simp, grind =] theorem offDiagCoord_offDiagCKVField (U : Opens (ℝ × ℝ)) (F₁ F₂ : ℝ → ℝ)
    (p : U) : offDiagCoord p (offDiagCKVField U F₁ F₂ p) = (F₂ p.1.1, F₁ p.1.2) :=
  offDiagCoord_offDiagVecField U (fun q ↦ (F₂ q.1.1, F₁ q.1.2)) p

/-- The lowered 1-form `B_a = f(x, y) (F₁(y), F₂(x))` of `offDiagCKVField` (`eq.2d5`). -/
theorem flat_offDiagConformalMetric_offDiagCKVField (F₁ F₂ : ℝ → ℝ) (p : U)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    offDiagConformalMetric U f hf hf_ne p (offDiagCKVField U F₁ F₂ p) v =
      f p.1 * (F₁ p.1.2 * (offDiagCoord p v).1 + F₂ p.1.1 * (offDiagCoord p v).2) := by
  rw [offDiagConformalMetric_apply, offDiagCoord_offDiagCKVField]; ring

/-- Conformal factor `ψ(x, y) = (F₂ f_{,x} + F₁ f_{,y} + f (F₁' + F₂')) / (2 f)` (`eq.2d5.1`). -/
def offDiagCKVFactor (U : Opens (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (F₁ F₂ : ℝ → ℝ) (p : U) : ℝ :=
  (F₂ p.1.1 * partialXOn U f p + F₁ p.1.2 * partialYOn U f p +
    f p.1 * (deriv F₁ p.1.2 + deriv F₂ p.1.1)) / (2 * f p.1)

theorem offDiagCKVFactor_def (U : Opens (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (F₁ F₂ : ℝ → ℝ) (p : U) :
    offDiagCKVFactor U f F₁ F₂ p =
      (F₂ p.1.1 * partialXOn U f p + F₁ p.1.2 * partialYOn U f p +
        f p.1 * (deriv F₁ p.1.2 + deriv F₂ p.1.1)) / (2 * f p.1) := by rfl

@[simp, grind =] theorem offDiagCKVFactor_apply (U : Opens (ℝ × ℝ)) (f : ℝ × ℝ → ℝ)
    (F₁ F₂ : ℝ → ℝ) (p : U) :
    offDiagCKVFactor U f F₁ F₂ p =
      (F₂ p.1.1 * partialXOn U f p + F₁ p.1.2 * partialYOn U f p +
        f p.1 * (deriv F₁ p.1.2 + deriv F₂ p.1.1)) / (2 * f p.1) := by rfl

/-- Coordinate formula for `mvfderiv (φ ∘ Subtype.val) p u` given `HasFDerivAt φ φ' p.1`. -/
theorem mvfderiv_comp_val_of_hasFDerivAt {U : Opens (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ}
    {φ' : (ℝ × ℝ) →L[ℝ] ℝ} {p : U} (hφ : HasFDerivAt φ φ' p.1)
    (u : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    mvfderiv 𝓘(ℝ, ℝ × ℝ) (φ ∘ Subtype.val : U → ℝ) p u = φ' (offDiagCoord p u) := by
  have hsub := (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ × ℝ)) (U := U) (n := ∞)).mdifferentiable
    (by simp) p
  rw [TauCeti.mvfderiv_comp_apply_of_differentiableAt hφ.differentiableAt hsub, hφ.fderiv,
    mvfderiv_apply_eq_mfderiv_apply, mfderiv_subtype_val, offDiagCoord_apply]; rfl

private theorem mvfderiv_comp_fst_val {F : ℝ → ℝ} {p : U} (hF : DifferentiableAt ℝ F p.1.1)
    (u : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    mvfderiv 𝓘(ℝ, ℝ × ℝ) (fun q : U ↦ F q.1.1) p u = deriv F p.1.1 * (offDiagCoord p u).1 :=
  (mvfderiv_comp_val_of_hasFDerivAt
    (hF.hasDerivAt.hasFDerivAt.comp p.1 hasFDerivAt_fst) u).trans (by simp; ring)

private theorem mvfderiv_comp_snd_val {F : ℝ → ℝ} {p : U} (hF : DifferentiableAt ℝ F p.1.2)
    (u : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    mvfderiv 𝓘(ℝ, ℝ × ℝ) (fun q : U ↦ F q.1.2) p u = deriv F p.1.2 * (offDiagCoord p u).2 :=
  (mvfderiv_comp_val_of_hasFDerivAt
    (hF.hasDerivAt.hasFDerivAt.comp p.1 hasFDerivAt_snd) u).trans (by simp; ring)

/-- **General two-parameter CKV family (`eq.2d5`–`eq.2d5.1`)**: `B = F₂(x) ∂_x + F₁(y) ∂_y` is a
conformal Killing field with factor `ψ = (F₂ f_{,x} + F₁ f_{,y} + f (F₁' + F₂')) / (2 f)`. -/
theorem isConformalKillingFieldWith_offDiagCKVField {F₁ F₂ : ℝ → ℝ}
    (hF₁ : ∀ p : U, ContDiffAt ℝ ∞ F₁ p.1.2) (hF₂ : ∀ p : U, ContDiffAt ℝ ∞ F₂ p.1.1) :
    (offDiagConformalMetric U f hf hf_ne).IsConformalKillingFieldWith
      (offDiagCKVFactor U f F₁ F₂) (offDiagCKVField U F₁ F₂) := by
  let g := offDiagConformalMetric U f hf hf_ne
  have hsmooth : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
      (fun q : U ↦ TotalSpace.mk' (ℝ × ℝ) q (offDiagCKVField U F₁ F₂ q)) :=
    contMDiff_offDiagVecField_iff.2 fun p ↦
      (((hF₂ p).contMDiffAt.comp p.1 (contDiff_fst.contMDiff p.1)).comp p
        (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ × ℝ)) (U := U) p)).prodMk_space
      (((hF₁ p).contMDiffAt.comp p.1 (contDiff_snd.contMDiff p.1)).comp p
        (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ × ℝ)) (U := U) p))
  refine ⟨hsmooth, fun p u v ↦ ?_⟩
  have hmd := (hsmooth p).mdifferentiableAt (by simp)
  have hcov (w : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
      offDiagCoord p (g.leviCivitaConnection (offDiagCKVField U F₁ F₂) p w) =
        ((deriv F₂ p.1.1 + (partialXOn U f p / f p.1) * F₂ p.1.1) * (offDiagCoord p w).1,
          (deriv F₁ p.1.2 + (partialYOn U f p / f p.1) * F₁ p.1.2) * (offDiagCoord p w).2) := by
    rw [offDiagCoord_leviCivitaConnection_offDiagConformalMetric hmd w]
    simp only [offDiagCoord_offDiagCKVField]
    rw [mvfderiv_comp_fst_val ((hF₂ p).differentiableAt (by simp)) w,
      mvfderiv_comp_snd_val ((hF₁ p).differentiableAt (by simp)) w]
    exact Prod.ext (by ring) (by ring)
  rw [g.lieDerivMetric_apply, offDiagConformalMetric_apply, offDiagConformalMetric_apply,
    offDiagConformalMetric_apply, hcov u, hcov v, offDiagCKVFactor_apply]
  have hne := hf_ne p; field_simp [hne]; ring

/-- **Killing vector condition (`eq.2d7a`)**: `offDiagCKVField U F₁ F₂` is a Killing field of
`offDiagConformalMetric` iff `F₂ f_{,x} + F₁ f_{,y} + f (F₁' + F₂') = 0` on `U`. -/
theorem isKillingField_offDiagCKVField_iff {F₁ F₂ : ℝ → ℝ}
    (hF₁ : ∀ p : U, ContDiffAt ℝ ∞ F₁ p.1.2) (hF₂ : ∀ p : U, ContDiffAt ℝ ∞ F₂ p.1.1) :
    (offDiagConformalMetric U f hf hf_ne).IsKillingField
        (offDiagConformalMetric U f hf hf_ne).leviCivitaConnection
        (offDiagCKVField U F₁ F₂) ↔
      ∀ p : U,
        F₂ p.1.1 * partialXOn U f p + F₁ p.1.2 * partialYOn U f p +
          f p.1 * (deriv F₁ p.1.2 + deriv F₂ p.1.1) = 0 := by
  let g := offDiagConformalMetric U f hf hf_ne
  have hckv := isConformalKillingFieldWith_offDiagCKVField (hf := hf) (hf_ne := hf_ne) hF₁ hF₂
  constructor
  · intro hkv p
    have h0 := hckv.lieDeriv_eq p (offDiagPartialX U p) (offDiagPartialY U p)
    have hkill := (g.isKillingField_iff_apply g.leviCivitaConnection _).1 hkv p
      (offDiagPartialX U p) (offDiagPartialY U p)
    rw [g.lieDerivMetric_apply, hkill, offDiagConformalMetric_apply,
      offDiagCoord_offDiagPartialX, offDiagCoord_offDiagPartialY, offDiagCKVFactor_apply] at h0
    simp only [mul_one, mul_zero, add_zero] at h0
    have hne := hf_ne p
    have hmul : 2 * ((F₂ p.1.1 * partialXOn U f p + F₁ p.1.2 * partialYOn U f p +
        f p.1 * (deriv F₁ p.1.2 + deriv F₂ p.1.1)) / (2 * f p.1)) * f p.1 =
        F₂ p.1.1 * partialXOn U f p + F₁ p.1.2 * partialYOn U f p +
          f p.1 * (deriv F₁ p.1.2 + deriv F₂ p.1.1) := by field_simp [hne]
    linarith
  · intro hzero
    refine ((g.isConformalKillingFieldWith_zero_iff _).1
      (hckv.congr fun p ↦ ?_)).2
    rw [offDiagCKVFactor_apply, hzero p, zero_div]; rfl

/-- The two-parameter symmetric `(0, 2)` tensor field
`C_{ab} = f(x, y)² diag(A₁(y), A₂(x))` (`eq.2d6`). -/
def offDiagCKT (U : Opens (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (A₁ A₂ : ℝ → ℝ) (p : U) :
    TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ] ℝ :=
  (f p.1 ^ 2 * A₁ p.1.2) •
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (offDiagCoord p).toContinuousLinearMap).smulRight
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (offDiagCoord p).toContinuousLinearMap)) +
    (f p.1 ^ 2 * A₂ p.1.1) •
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (offDiagCoord p).toContinuousLinearMap).smulRight
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (offDiagCoord p).toContinuousLinearMap))

theorem offDiagCKT_def (U : Opens (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (A₁ A₂ : ℝ → ℝ) (p : U) :
    offDiagCKT U f A₁ A₂ p =
      (f p.1 ^ 2 * A₁ p.1.2) •
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (offDiagCoord p).toContinuousLinearMap).smulRight
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (offDiagCoord p).toContinuousLinearMap)) +
      (f p.1 ^ 2 * A₂ p.1.1) •
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (offDiagCoord p).toContinuousLinearMap).smulRight
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (offDiagCoord p).toContinuousLinearMap)) := by rfl

@[simp, grind =] theorem offDiagCKT_apply (U : Opens (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (A₁ A₂ : ℝ → ℝ)
    (p : U) (u v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    offDiagCKT U f A₁ A₂ p u v =
      f p.1 ^ 2 * (A₁ p.1.2 * (offDiagCoord p u).1 * (offDiagCoord p v).1 +
        A₂ p.1.1 * (offDiagCoord p u).2 * (offDiagCoord p v).2) := by
  rw [offDiagCKT_def]; simp [smul_eq_mul]; ring

/-- The associated 1-form `X_a = (f_{,y} A₁(y) + (f/2) A₁'(y), f_{,x} A₂(x) + (f/2) A₂'(x))`
of `offDiagCKT` (`eq.2d7`). -/
def offDiagCKTAssoc (U : Opens (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (A₁ A₂ : ℝ → ℝ) (p : U) :
    TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ] ℝ :=
  (partialYOn U f p * A₁ p.1.2 + (f p.1 / 2) * deriv A₁ p.1.2) •
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (offDiagCoord p).toContinuousLinearMap) +
    (partialXOn U f p * A₂ p.1.1 + (f p.1 / 2) * deriv A₂ p.1.1) •
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (offDiagCoord p).toContinuousLinearMap)

theorem offDiagCKTAssoc_def (U : Opens (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (A₁ A₂ : ℝ → ℝ) (p : U) :
    offDiagCKTAssoc U f A₁ A₂ p =
      (partialYOn U f p * A₁ p.1.2 + (f p.1 / 2) * deriv A₁ p.1.2) •
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (offDiagCoord p).toContinuousLinearMap) +
      (partialXOn U f p * A₂ p.1.1 + (f p.1 / 2) * deriv A₂ p.1.1) •
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (offDiagCoord p).toContinuousLinearMap) := by rfl

@[simp, grind =] theorem offDiagCKTAssoc_apply (U : Opens (ℝ × ℝ)) (f : ℝ × ℝ → ℝ)
    (A₁ A₂ : ℝ → ℝ) (p : U) (u : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    offDiagCKTAssoc U f A₁ A₂ p u =
      (partialYOn U f p * A₁ p.1.2 + (f p.1 / 2) * deriv A₁ p.1.2) * (offDiagCoord p u).1 +
        (partialXOn U f p * A₂ p.1.1 + (f p.1 / 2) * deriv A₂ p.1.1) * (offDiagCoord p u).2 := by
  rw [offDiagCKTAssoc_def]; simp [smul_eq_mul]

/-- **General two-parameter second-order CKT family (`eq.2d6`–`eq.2d7`)**: constructed via
symmetrized products of the conformal Killing vector fields `offDiagCKVField`. -/
theorem isConformalKillingTensor2With_offDiagCKT {A₁ A₂ : ℝ → ℝ}
    (hA₁ : ∀ p : U, ContDiffAt ℝ ∞ A₁ p.1.2) (hA₂ : ∀ p : U, ContDiffAt ℝ ∞ A₂ p.1.1) :
    (offDiagConformalMetric U f hf hf_ne).IsConformalKillingTensor2With
      (offDiagCKTAssoc U f A₁ A₂) (offDiagCKT U f A₁ A₂) := by
  have hB1 := isConformalKillingFieldWith_offDiagCKVField (hf := hf) (hf_ne := hf_ne)
    (F₁ := A₁) (F₂ := fun _ ↦ (0 : ℝ)) hA₁ (fun _ ↦ contDiffAt_const)
  have hB2 := isConformalKillingFieldWith_offDiagCKVField (hf := hf) (hf_ne := hf_ne)
    (F₁ := fun _ ↦ (1 : ℝ)) (F₂ := fun _ ↦ (0 : ℝ))
    (fun _ ↦ contDiffAt_const) (fun _ ↦ contDiffAt_const)
  have hB3 := isConformalKillingFieldWith_offDiagCKVField (hf := hf) (hf_ne := hf_ne)
    (F₁ := fun _ ↦ (0 : ℝ)) (F₂ := A₂) (fun _ ↦ contDiffAt_const) hA₂
  have hB4 := isConformalKillingFieldWith_offDiagCKVField (hf := hf) (hf_ne := hf_ne)
    (F₁ := fun _ ↦ (0 : ℝ)) (F₂ := fun _ ↦ (1 : ℝ))
    (fun _ ↦ contDiffAt_const) (fun _ ↦ contDiffAt_const)
  have hsum :=
    ((offDiagConformalMetric U f hf hf_ne).isConformalKillingTensor2With_symmProductOneForm
      hB1 hB2).add
    ((offDiagConformalMetric U f hf hf_ne).isConformalKillingTensor2With_symmProductOneForm
      hB3 hB4)
  have hCeq :
      ContMDiffNondegenerateMetric.symmProductOneForm
          (fun q ↦ offDiagConformalMetric U f hf hf_ne q (offDiagCKVField U A₁ (fun _ ↦ 0) q))
          (fun q ↦ offDiagConformalMetric U f hf hf_ne q
            (offDiagCKVField U (fun _ ↦ 1) (fun _ ↦ 0) q)) +
        ContMDiffNondegenerateMetric.symmProductOneForm
          (fun q ↦ offDiagConformalMetric U f hf hf_ne q (offDiagCKVField U (fun _ ↦ 0) A₂ q))
          (fun q ↦ offDiagConformalMetric U f hf hf_ne q
            (offDiagCKVField U (fun _ ↦ 0) (fun _ ↦ 1) q)) =
      offDiagCKT U f A₁ A₂ := by
    funext p; ext u v
    simp only [Pi.add_apply, _root_.add_apply,
      ContMDiffNondegenerateMetric.symmProductOneForm_apply,
      offDiagCKT_apply, offDiagConformalMetric_apply, offDiagCoord_offDiagCKVField]
    ring
  rw [hCeq] at hsum
  refine hsum.congr fun p ↦ ContinuousLinearMap.ext fun u ↦ ?_
  simp only [Pi.add_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul, offDiagCKTAssoc_apply]
  change (offDiagCKVFactor U f A₁ (fun _ ↦ 0) p *
        offDiagConformalMetric U f hf hf_ne p (offDiagCKVField U (fun _ ↦ 1) (fun _ ↦ 0) p) u +
      offDiagCKVFactor U f (fun _ ↦ 1) (fun _ ↦ 0) p *
        offDiagConformalMetric U f hf hf_ne p (offDiagCKVField U A₁ (fun _ ↦ 0) p) u) +
    (offDiagCKVFactor U f (fun _ ↦ 0) A₂ p *
        offDiagConformalMetric U f hf hf_ne p (offDiagCKVField U (fun _ ↦ 0) (fun _ ↦ 1) p) u +
      offDiagCKVFactor U f (fun _ ↦ 0) (fun _ ↦ 1) p *
        offDiagConformalMetric U f hf hf_ne p (offDiagCKVField U (fun _ ↦ 0) A₂ p) u) = _
  simp only [offDiagCKVFactor_apply, deriv_const', offDiagConformalMetric_apply,
    offDiagCoord_offDiagCKVField]
  have hne := hf_ne p; field_simp [hne]; ring

end Symmetries

/-! ### 3. General Section 6 QFI `I_{(0)1}` and PDE System (`eq.2d3`–`eq.2d9`) -/

section GeneralQFI

variable {U : Opens (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
  {hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ)}
  {hf_ne : ∀ p : U, f p.1 ≠ 0}

/-- The Section 6 QFI `I_{(0)1} = f² (A₁(y) x'² + A₂(x) y'²) + G(x, y)` (`eq.2d3.1`). -/
def offDiagQFI (U : Opens (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (A₁ A₂ : ℝ → ℝ) (G : U → ℝ)
    (_t : ℝ) (p : U) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) : ℝ :=
  f p.1 ^ 2 * (A₁ p.1.2 * (offDiagCoord p v).1 ^ 2 + A₂ p.1.1 * (offDiagCoord p v).2 ^ 2) + G p

theorem offDiagQFI_def (U : Opens (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (A₁ A₂ : ℝ → ℝ) (G : U → ℝ) :
    offDiagQFI U f A₁ A₂ G = fun _t p v ↦
      f p.1 ^ 2 * (A₁ p.1.2 * (offDiagCoord p v).1 ^ 2 + A₂ p.1.1 * (offDiagCoord p v).2 ^ 2) +
        G p := by rfl

@[simp, grind =] theorem offDiagQFI_apply (U : Opens (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (A₁ A₂ : ℝ → ℝ)
    (G : U → ℝ) (t : ℝ) (p : U) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    offDiagQFI U f A₁ A₂ G t p v =
      f p.1 ^ 2 * (A₁ p.1.2 * (offDiagCoord p v).1 ^ 2 + A₂ p.1.1 * (offDiagCoord p v).2 ^ 2) +
        G p := by rfl

theorem offDiagQFI_eq_qfiTypeOne (A₁ A₂ : ℝ → ℝ) (G : U → ℝ) (t : ℝ) (p : U)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    offDiagQFI U f A₁ A₂ G t p v =
      qfiTypeOne (offDiagConformalMetric U f hf hf_ne) 0 0 (offDiagCKT U f A₁ A₂) Fin.elim0 G
        t p v := by
  simp only [offDiagQFI_apply, qfiTypeOne_apply, Finset.univ_eq_empty, Finset.sum_empty,
    neg_zero, zero_add, add_zero, offDiagCKT_apply, sq]
  ring

theorem offDiagQFI_eq_evalQuadraticForm (A₁ A₂ : ℝ → ℝ) (G : U → ℝ) (t : ℝ) (p : U)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    offDiagQFI U f A₁ A₂ G t p v =
      evalQuadraticForm (I := 𝓘(ℝ, ℝ × ℝ)) (fun _ ↦ offDiagCKT U f A₁ A₂) (fun _ _ ↦ 0)
        (fun _ ↦ G) t p v := by
  simp only [offDiagQFI_apply, evalQuadraticForm_apply, _root_.zero_apply, add_zero,
    offDiagCKT_apply, sq]
  ring

/-- System of PDEs (`eq.2d4` / `eq.2d8`) for `I_{(0)1}` on `(U, f, E₀)`. -/
structure IsOffDiagQFIPDESolution (U : Opens (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (E₀ : ℝ)
    (A₁ A₂ : ℝ → ℝ) (G : U → ℝ) : Prop where
  /-- Smoothness of `G`. -/
  smoothG : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ G
  /-- Smoothness of `A₁`. -/
  smoothA₁ : ∀ p : U, ContDiffAt ℝ ∞ A₁ p.1.2
  /-- Smoothness of `A₂`. -/
  smoothA₂ : ∀ p : U, ContDiffAt ℝ ∞ A₂ p.1.1
  /-- `x`-component PDE (`eq.2d8.1`). -/
  eq_Gx : ∀ p : U, mvfderiv 𝓘(ℝ, ℝ × ℝ) G p (offDiagPartialX U p) =
    -2 * E₀ * (partialYOn U f p * A₁ p.1.2 + (f p.1 / 2) * deriv A₁ p.1.2)
  /-- `y`-component PDE (`eq.2d8.2`). -/
  eq_Gy : ∀ p : U, mvfderiv 𝓘(ℝ, ℝ × ℝ) G p (offDiagPartialY U p) =
    -2 * E₀ * (partialXOn U f p * A₂ p.1.1 + (f p.1 / 2) * deriv A₂ p.1.1)

theorem IsOffDiagQFIPDESolution.eq_grad_G {E₀ : ℝ} {A₁ A₂ : ℝ → ℝ} {G : U → ℝ}
    (h : IsOffDiagQFIPDESolution U f E₀ A₁ A₂ G) (p : U) (u : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    mvfderiv 𝓘(ℝ, ℝ × ℝ) G p u = -2 * E₀ * offDiagCKTAssoc U f A₁ A₂ p u := by
  conv_lhs => rw [offDiagVec_decomp p u]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h.eq_Gx p, h.eq_Gy p,
    offDiagCKTAssoc_apply]
  ring

/-- Any solution of `eq.2d8` gives a direct-method QFI solution at `V = 0`. -/
theorem IsOffDiagQFIPDESolution.toIsDirectQFISolution {E₀ : ℝ} {A₁ A₂ : ℝ → ℝ} {G : U → ℝ}
    (h : IsOffDiagQFIPDESolution U f E₀ A₁ A₂ G) :
    IsDirectQFISolution (offDiagConformalMetric U f hf hf_ne) (0 : U → ℝ) E₀
      (fun _ ↦ offDiagCKT U f A₁ A₂) (fun _ _ ↦ 0) (fun _ ↦ G) (fun _ _ ↦ 0)
      (fun _ ↦ offDiagCKTAssoc U f A₁ A₂) := by
  have hckt := isConformalKillingTensor2With_offDiagCKT (hf := hf) (hf_ne := hf_ne)
    h.smoothA₁ h.smoothA₂
  have hS₂ : IsSmoothTimeDepBilin (I := 𝓘(ℝ, ℝ × ℝ)) (fun _ ↦ offDiagCKT U f A₁ A₂) :=
    IsSmoothTimeDepBilin.const hckt.contMDiff
  refine
    { smooth₂ := hS₂
      smooth₁ := IsSmoothTimeDepOneForm.zero
      smooth₀ := IsSmoothTimeDepScalar.const h.smoothG
      smoothψ := IsSmoothTimeDepScalar.zero
      smoothX := IsSmoothTimeDepOneForm.const hckt.contMDiff_associated
      symm₂ := fun _ p u v ↦ by simp only [offDiagCKT_apply]; ring
      eq_ckt := fun _ ↦ hckt
      eq_symm_deriv := fun t p u v ↦ by
        rw [show (fun _ : U ↦ (0 : TangentSpace 𝓘(ℝ, ℝ × ℝ) _ →L[ℝ] ℝ)) = 0 from rfl,
          (offDiagConformalMetric U f hf hf_ne).symmCovDerivOneForm_zero p, _root_.zero_apply,
          _root_.zero_apply, zero_mul, zero_sub, hS₂.timeDeriv_apply t p u v, deriv_const',
          neg_zero]
      eq_grad_scalar := fun t p u ↦ by
        have htd1 := (IsSmoothTimeDepOneForm.zero
          (I := 𝓘(ℝ, ℝ × ℝ)) (M := U)).timeDeriv_apply t p u
        rw [deriv_const'] at htd1
        have htd1' : timeDerivOneForm (I := 𝓘(ℝ, ℝ × ℝ)) (fun _ _ ↦ 0) t p u = 0 := by
          simpa only using htd1
        rw [h.eq_grad_G p u, show (0 : U → ℝ) = fun _ ↦ (0 : ℝ) from rfl, lorentzGrad_const,
          Pi.zero_apply, map_zero, mul_zero, zero_add, htd1', sub_zero]
        change -2 * E₀ * offDiagCKTAssoc U f A₁ A₂ p u =
          2 * ((0 : ℝ) - E₀) * offDiagCKTAssoc U f A₁ A₂ p u
        ring
      eq_time_scalar := fun _ p ↦ by
        rw [deriv_const', show (0 : U → ℝ) = fun _ ↦ (0 : ℝ) from rfl, lorentzGrad_const,
          _root_.zero_apply, mul_zero, add_zero] }

/-- Every solution of `eq.2d8` gives an `IsConstrainedQFI` `offDiagQFI U f A₁ A₂ G` of
`(g, 0, E₀)`. -/
theorem IsOffDiagQFIPDESolution.isConstrainedQFI {E₀ : ℝ} {A₁ A₂ : ℝ → ℝ} {G : U → ℝ}
    (h : IsOffDiagQFIPDESolution U f E₀ A₁ A₂ G) :
    IsConstrainedQFI (offDiagConformalMetric U f hf hf_ne) (0 : U → ℝ) E₀
      (offDiagQFI U f A₁ A₂ G) := by
  have hqfi := (h.toIsDirectQFISolution (hf := hf) (hf_ne := hf_ne)).isConstrainedQFI
  have hfn : offDiagQFI U f A₁ A₂ G =
      evalQuadraticForm (I := 𝓘(ℝ, ℝ × ℝ)) (fun _ ↦ offDiagCKT U f A₁ A₂) (fun _ _ ↦ 0)
        (fun _ ↦ G) :=
    funext fun t ↦ funext fun p ↦ funext fun v ↦ offDiagQFI_eq_evalQuadraticForm A₁ A₂ G t p v
  rwa [hfn]

/-- The second `x`-partial derivative `∂_x (∂_x f)` on `U : Opens (ℝ × ℝ)`. -/
def partialXXOn (U : Opens (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (p : U) : ℝ :=
  mvfderiv 𝓘(ℝ, ℝ × ℝ) (partialXOn U f) p (offDiagPartialX U p)

theorem partialXXOn_def (U : Opens (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (p : U) :
    partialXXOn U f p = mvfderiv 𝓘(ℝ, ℝ × ℝ) (partialXOn U f) p (offDiagPartialX U p) := by rfl

@[simp, grind =] theorem partialXXOn_apply (U : Opens (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (p : U) :
    partialXXOn U f p = mvfderiv 𝓘(ℝ, ℝ × ℝ) (partialXOn U f) p (offDiagPartialX U p) := by rfl

/-- The second `y`-partial derivative `∂_y (∂_y f)` on `U : Opens (ℝ × ℝ)`. -/
def partialYYOn (U : Opens (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (p : U) : ℝ :=
  mvfderiv 𝓘(ℝ, ℝ × ℝ) (partialYOn U f) p (offDiagPartialY U p)

theorem partialYYOn_def (U : Opens (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (p : U) :
    partialYYOn U f p = mvfderiv 𝓘(ℝ, ℝ × ℝ) (partialYOn U f) p (offDiagPartialY U p) := by rfl

@[simp, grind =] theorem partialYYOn_apply (U : Opens (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) (p : U) :
    partialYYOn U f p = mvfderiv 𝓘(ℝ, ℝ × ℝ) (partialYOn U f) p (offDiagPartialY U p) := by rfl

private theorem contDiffAt_ext_of_contMDiff [∀ z : ℝ × ℝ, Decidable (z ∈ U)] {G : U → ℝ}
    (hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ G) (p : U) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ ↦ if hz : z ∈ U then G ⟨z, hz⟩ else 0) p.1 := by
  let Gext : ℝ × ℝ → ℝ := fun z ↦ if hz : z ∈ U then G ⟨z, hz⟩ else 0
  have hcomp : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞
      (G ∘ (extChartAt 𝓘(ℝ, ℝ × ℝ) p).symm) (extChartAt 𝓘(ℝ, ℝ × ℝ) p).target :=
    (hG.contMDiffOn (s := Set.univ)).comp (contMDiffOn_extChartAt_symm p)
      (fun _ _ ↦ Set.mem_univ _)
  have hcd : ContDiffOn ℝ ∞ (G ∘ (extChartAt 𝓘(ℝ, ℝ × ℝ) p).symm) (U : Set (ℝ × ℝ)) := by
    rw [Opens.extChartAt_opens_target U p] at hcomp
    exact contMDiffOn_iff_contDiffOn.mp hcomp
  have hcd' : ContDiffOn ℝ ∞ Gext (U : Set (ℝ × ℝ)) := by
    refine hcd.congr fun z hz ↦ ?_
    have hzt : z ∈ (extChartAt 𝓘(ℝ, ℝ × ℝ) p).target := by rwa [Opens.extChartAt_opens_target U p]
    have hsymm : (extChartAt 𝓘(ℝ, ℝ × ℝ) p).symm z = ⟨z, hz⟩ :=
      Subtype.ext (Opens.coe_extChartAt_symm_apply U p hzt)
    change Gext z = G ((extChartAt 𝓘(ℝ, ℝ × ℝ) p).symm z)
    rw [hsymm]
    have hz' : z ∈ U := hz
    simp [Gext, hz']
  exact hcd'.contDiffAt (U.isOpen.mem_nhds p.2)

private theorem mvfderiv_partialXY_comm {G : U → ℝ}
    (hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ G) (p : U) :
    mvfderiv 𝓘(ℝ, ℝ × ℝ) (fun q : U ↦ mvfderiv 𝓘(ℝ, ℝ × ℝ) G q (offDiagPartialX U q)) p
        (offDiagPartialY U p) =
      mvfderiv 𝓘(ℝ, ℝ × ℝ) (fun q : U ↦ mvfderiv 𝓘(ℝ, ℝ × ℝ) G q (offDiagPartialY U q)) p
        (offDiagPartialX U p) := by
  classical
  let Gext : ℝ × ℝ → ℝ := fun z ↦ if hz : z ∈ U then G ⟨z, hz⟩ else 0
  have hG_eq : G = Gext ∘ (Subtype.val : U → ℝ × ℝ) := funext fun q ↦ by simp [Gext, q.2]
  have hGext_q (q : U) : ContDiffAt ℝ ∞ Gext q.1 := contDiffAt_ext_of_contMDiff hG q
  have h_eval (q : U) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) q) :
      mvfderiv 𝓘(ℝ, ℝ × ℝ) G q v = fderiv ℝ Gext q.1 (offDiagCoord q v) := by
    rw [hG_eq]
    exact mvfderiv_comp_val_of_hasFDerivAt (((hGext_q q).differentiableAt (by simp)).hasFDerivAt) v
  have hfx_eq : (fun q : U ↦ mvfderiv 𝓘(ℝ, ℝ × ℝ) G q (offDiagPartialX U q)) =
      (fun z ↦ fderiv ℝ Gext z ((1 : ℝ), (0 : ℝ))) ∘ (Subtype.val : U → ℝ × ℝ) :=
    funext fun q ↦ by rw [h_eval q, offDiagCoord_offDiagPartialX]; rfl
  have hfy_eq : (fun q : U ↦ mvfderiv 𝓘(ℝ, ℝ × ℝ) G q (offDiagPartialY U q)) =
      (fun z ↦ fderiv ℝ Gext z ((0 : ℝ), (1 : ℝ))) ∘ (Subtype.val : U → ℝ × ℝ) :=
    funext fun q ↦ by rw [h_eval q, offDiagCoord_offDiagPartialY]; rfl
  have hGp := hGext_q p
  have hfd : ContDiffAt ℝ 2 (fderiv ℝ Gext) p.1 := hGp.fderiv_right (by decide)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ Gext) p.1 := hfd.differentiableAt (by decide)
  have hfx_at : HasFDerivAt (fun z ↦ fderiv ℝ Gext z ((1 : ℝ), (0 : ℝ)))
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).comp (fderiv ℝ (fderiv ℝ Gext) p.1))
      p.1 :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp p.1
      hfd_diff.hasFDerivAt
  have hfy_at : HasFDerivAt (fun z ↦ fderiv ℝ Gext z ((0 : ℝ), (1 : ℝ)))
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ Gext) p.1))
      p.1 :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp p.1
      hfd_diff.hasFDerivAt
  rw [hfx_eq, hfy_eq, mvfderiv_comp_val_of_hasFDerivAt hfx_at,
    mvfderiv_comp_val_of_hasFDerivAt hfy_at,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, ContinuousLinearMap.apply_apply,
    offDiagCoord_offDiagPartialX, offDiagCoord_offDiagPartialY]
  exact hGp.isSymmSndFDerivAt (by simp) (0, 1) (1, 0)

/-- **Integrability condition `G_{,[xy]} = 0` (`eq.2d9`)**: for `E₀ ≠ 0`, any solution of
`eq.2d8` satisfies
`f_{,yy} A₁ - f_{,xx} A₂ + (3/2)(f_{,y} A₁' - f_{,x} A₂') + (f/2)(A₁'' - A₂'') = 0`. -/
theorem IsOffDiagQFIPDESolution.integrability_eq {E₀ : ℝ} {A₁ A₂ : ℝ → ℝ} {G : U → ℝ}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (h : IsOffDiagQFIPDESolution U f E₀ A₁ A₂ G) (hE : E₀ ≠ 0) (p : U) :
    partialYYOn U f p * A₁ p.1.2 - partialXXOn U f p * A₂ p.1.1 +
      (3 / 2 : ℝ) * (partialYOn U f p * deriv A₁ p.1.2 - partialXOn U f p * deriv A₂ p.1.1) +
      (f p.1 / 2) * (deriv (deriv A₁) p.1.2 - deriv (deriv A₂) p.1.1) = 0 := by
  have hfunX : (fun q : U ↦ mvfderiv 𝓘(ℝ, ℝ × ℝ) G q (offDiagPartialX U q)) =
      fun q : U ↦ -2 * E₀ * (partialYOn U f q * A₁ q.1.2 + (f q.1 / 2) * deriv A₁ q.1.2) :=
    funext h.eq_Gx
  have hfunY : (fun q : U ↦ mvfderiv 𝓘(ℝ, ℝ × ℝ) G q (offDiagPartialY U q)) =
      fun q : U ↦ -2 * E₀ * (partialXOn U f q * A₂ q.1.1 + (f q.1 / 2) * deriv A₂ q.1.1) :=
    funext h.eq_Gy
  have hcomm := mvfderiv_partialXY_comm h.smoothG p
  rw [hfunX, hfunY] at hcomm
  have hsub := (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ × ℝ)) (U := U) (n := ∞)).mdifferentiable
    (by simp) p
  have hmd_fst : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (fun q : U ↦ q.1.1) p :=
    hasFDerivAt_fst.differentiableAt.mdifferentiableAt.comp p hsub
  have hmd_snd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (fun q : U ↦ q.1.2) p :=
    hasFDerivAt_snd.differentiableAt.mdifferentiableAt.comp p hsub
  have hA₁_0 : DifferentiableAt ℝ A₁ p.1.2 := (h.smoothA₁ p).differentiableAt (by simp)
  have hA₁_1 : DifferentiableAt ℝ (deriv A₁) p.1.2 := by
    have hcd : ContDiffAt ℝ 1 (deriv A₁) p.1.2 := by
      rw [show (deriv A₁) = (fun x ↦ fderiv ℝ A₁ x 1) from funext fun x ↦ by
        rw [fderiv_eq_smul_deriv]; simp]
      exact ((h.smoothA₁ p).fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const
    exact hcd.differentiableAt (by decide)
  have hA₂_0 : DifferentiableAt ℝ A₂ p.1.1 := (h.smoothA₂ p).differentiableAt (by simp)
  have hA₂_1 : DifferentiableAt ℝ (deriv A₂) p.1.1 := by
    have hcd : ContDiffAt ℝ 1 (deriv A₂) p.1.1 := by
      rw [show (deriv A₂) = (fun x ↦ fderiv ℝ A₂ x 1) from funext fun x ↦ by
        rw [fderiv_eq_smul_deriv]; simp]
      exact ((h.smoothA₂ p).fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const
    exact hcd.differentiableAt (by decide)
  have hf_at : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (fun q : U ↦ f q.1) p :=
    (hf p).mdifferentiableAt (by simp)
  have hf_half : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (fun q : U ↦ f q.1 / 2) p :=
    hf_at.div mdifferentiableAt_const two_ne_zero
  have hpy : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (partialYOn U f) p :=
    ((contMDiff_partialYOn U f hf) p).mdifferentiableAt (by simp)
  have hpx : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (partialXOn U f) p :=
    ((contMDiff_partialXOn U f hf) p).mdifferentiableAt (by simp)
  have hmA₁ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (fun q : U ↦ A₁ q.1.2) p :=
    hA₁_0.mdifferentiableAt.comp p hmd_snd
  have hmA₁' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (fun q : U ↦ deriv A₁ q.1.2) p :=
    hA₁_1.mdifferentiableAt.comp p hmd_snd
  have hmA₂ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (fun q : U ↦ A₂ q.1.1) p :=
    hA₂_0.mdifferentiableAt.comp p hmd_fst
  have hmA₂' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (fun q : U ↦ deriv A₂ q.1.1) p :=
    hA₂_1.mdifferentiableAt.comp p hmd_fst
  have hhalf_eq : (fun q : U ↦ f q.1 / 2) = fun q : U ↦ (2 : ℝ)⁻¹ • f q.1 :=
    funext fun q ↦ by simp [div_eq_inv_mul]
  have hhalf_deriv (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
      mvfderiv 𝓘(ℝ, ℝ × ℝ) (fun q : U ↦ f q.1 / 2) p v =
        (2 : ℝ)⁻¹ * mvfderiv 𝓘(ℝ, ℝ × ℝ) (f ∘ Subtype.val) p v := by
    rw [hhalf_eq, TauCeti.mvfderiv_const_smul hf_at (2 : ℝ)⁻¹, _root_.smul_apply, smul_eq_mul]; rfl
  have hLHS : mvfderiv 𝓘(ℝ, ℝ × ℝ)
      (fun q : U ↦ -2 * E₀ * (partialYOn U f q * A₁ q.1.2 + (f q.1 / 2) * deriv A₁ q.1.2)) p
      (offDiagPartialY U p) =
      -2 * E₀ * (partialYYOn U f p * A₁ p.1.2 +
        (3 / 2 : ℝ) * partialYOn U f p * deriv A₁ p.1.2 +
        (f p.1 / 2) * deriv (deriv A₁) p.1.2) := by
    have hsm := TauCeti.mvfderiv_const_smul ((hpy.mul hmA₁).add (hf_half.mul hmA₁')) (-2 * E₀)
    change mvfderiv 𝓘(ℝ, ℝ × ℝ) (fun y : U ↦ (-2 * E₀) •
      ((partialYOn U f * fun q : U ↦ A₁ q.1.2) +
        (fun q : U ↦ f q.1 / 2) * fun q : U ↦ deriv A₁ q.1.2) y) p (offDiagPartialY U p) = _
    rw [hsm, _root_.smul_apply, smul_eq_mul,
      mvfderiv_add (hpy.mul hmA₁) (hf_half.mul hmA₁'),
      _root_.add_apply, mvfderiv_mul hpy hmA₁, mvfderiv_mul hf_half hmA₁',
      _root_.add_apply, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
      _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      ← partialYYOn_apply, mvfderiv_comp_snd_val hA₁_0, mvfderiv_comp_snd_val hA₁_1,
      hhalf_deriv, ← partialYOn_apply, offDiagCoord_offDiagPartialY]
    ring
  have hRHS : mvfderiv 𝓘(ℝ, ℝ × ℝ)
      (fun q : U ↦ -2 * E₀ * (partialXOn U f q * A₂ q.1.1 + (f q.1 / 2) * deriv A₂ q.1.1)) p
      (offDiagPartialX U p) =
      -2 * E₀ * (partialXXOn U f p * A₂ p.1.1 +
        (3 / 2 : ℝ) * partialXOn U f p * deriv A₂ p.1.1 +
        (f p.1 / 2) * deriv (deriv A₂) p.1.1) := by
    have hsm := TauCeti.mvfderiv_const_smul ((hpx.mul hmA₂).add (hf_half.mul hmA₂')) (-2 * E₀)
    change mvfderiv 𝓘(ℝ, ℝ × ℝ) (fun y : U ↦ (-2 * E₀) •
      ((partialXOn U f * fun q : U ↦ A₂ q.1.1) +
        (fun q : U ↦ f q.1 / 2) * fun q : U ↦ deriv A₂ q.1.1) y) p (offDiagPartialX U p) = _
    rw [hsm, _root_.smul_apply, smul_eq_mul,
      mvfderiv_add (hpx.mul hmA₂) (hf_half.mul hmA₂'),
      _root_.add_apply, mvfderiv_mul hpx hmA₂, mvfderiv_mul hf_half hmA₂',
      _root_.add_apply, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
      _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      ← partialXXOn_apply, mvfderiv_comp_fst_val hA₂_0, mvfderiv_comp_fst_val hA₂_1,
      hhalf_deriv, ← partialXOn_apply, offDiagCoord_offDiagPartialX]
    ring
  rw [hLHS, hRHS] at hcomm
  have hmul : -2 * E₀ * (partialYYOn U f p * A₁ p.1.2 - partialXXOn U f p * A₂ p.1.1 +
      (3 / 2 : ℝ) * (partialYOn U f p * deriv A₁ p.1.2 - partialXOn U f p * deriv A₂ p.1.1) +
      (f p.1 / 2) * (deriv (deriv A₁) p.1.2 - deriv (deriv A₂) p.1.1)) = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_left (by simp [hE])

end GeneralQFI

end Papers.arxiv_2209_04700
