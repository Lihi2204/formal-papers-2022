module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Bor, Connor Jackman, Serge Tabachnikov,
   "Bicycling geodesics are Kirchhoff rods", arXiv:2208.11242, https://arxiv.org/abs/2208.11242,
   DOI: https://doi.org/10.1088/1361-6544/acd613. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Euclidean.Projection
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Papers.arxiv_2208_11242.Defs
public import TauCeti.Geometry.Manifold.RegularValue.Level
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.ODE.Gronwall.Interior
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.MFDeriv.Curve

/-!
# Sub-Riemannian Geometry and Variational Equations of Bicycling Geodesics

Formalization of the sub-Riemannian reformulation, normal Hamiltonian equations, conservation
laws, three-dimensional reduction, scaling invariance, and bicycle correspondence isometry from
Gil Bor, Connor Jackman, and Serge Tabachnikov, *"Bicycling geodesics are Kirchhoff rods"*
(`arXiv:2208.11242`, `DOI: 10.1088/1361-6544/acd613`), working under standard Lean axioms.

## Main declarations

* Distribution (`lemma:distr`): `isBicyclePathOn_iff_backCurve_parallel`,
  `isHorizontalCurveOn_noSkidDist_iff`, `noSkidBasis`, `noSkidFrame_orthonormal_metric`,
  `finrank_noSkidSpace`.
* Cotangent set (`lemma:rv`): `BikePhase`, `bikeCotangentSet`, `bikeCovectorRestrict`,
  `lemma_rv_isRegularValue`, `bikeCotangentSet_isManifold`,
  `bikeCotangentSet_equiv_cotangentBundle`.
* Hamiltonian (`lm:ham`, `lm:ham1`): `momentumFrame`, `bikeHamiltonian`, `ham_lagrange_iff`,
  `isNormalBikeHamOn_iff_lagrange`, `isNormalBikeHam_implies_isBicyclePath`,
  `isNormalBikeHam_isCriticalBicyclePathOn`, `isNormalBikeHam_isBicycleGeodesic`.
* Invariants & flip (`lemma:p`, `cor:3d`, `lemma:sR`): `trivector_const_along_normalHam`,
  `exteriorTrivector_const_along_normalHam`, `mem_affineSpan_of_isNormalBikeHam`,
  `reflection_preserves_isBicyclePathOn`, `isNormalBikeHam_scale`, `bikeCCDist_bicycleFlip`,
  `isCriticalBicyclePathOn_bicycleFlip`, `isGlobalMinimizer_bicycleFlip`.

## Source correspondence (`arXiv:2208.11242`, `main.tex`)

* §2.1 (`318-343`): `lemma:distr`; §2.2 (`345-484`): `lemma:rv`, `lm:ham`, `lm:ham1`, `lemma:p`,
  `cor:3d`, energy/scaling; §3.6 (`1174-1202`): `lemma:sR`.
-/

namespace Papers.arxiv_2208_11242

open MeasureTheory Set
open scoped Bundle ContDiff EuclideanSpace Manifold RealInnerProductSpace Topology

/-- Ambient canonical symplectic phase space `T^*(ℝ^n × ℝ^n) ≃ (ℝ^n × ℝ^n) × (ℝ^n × ℝ^n)`
with coordinates `((x, v), (p, r))`. -/
public abbrev BikePhase (n : ℕ) : Type :=
  (BikeSpace n × BikeSpace n) × (BikeSpace n × BikeSpace n)

public section

/-! ### 1. Distribution geometry and no-skid paths (`lemma:distr`) -/

/-- A pair `(x, v)` is a bicycle path on `s ⊆ ℝ` iff `x, v` are `C¹` on `s` and the back-wheel
velocity `y' = (x - v)'` is parallel to `v` via `y' = ⟪x', v⟫ • v` (`lemma:distr`). -/
theorem isBicyclePathOn_iff_backCurve_parallel {n : ℕ} {x : ℝ → BikeSpace n}
    {v : ℝ → BikeSphere n} {s : Set ℝ} :
    IsBicyclePathOn x v s ↔
      ContDiffOn ℝ 1 x s ∧ ContDiffOn ℝ 1 (fun t ↦ (v t : BikeSpace n)) s ∧
        ∀ t ∈ s, derivWithin (backCurve x v) s t =
          ⟪derivWithin x s t, (v t : BikeSpace n)⟫ • (v t : BikeSpace n) := by
  rw [isBicyclePathOn_iff]
  refine and_congr_right fun hx ↦ and_congr_right fun hv ↦ forall₂_congr fun t ht ↦ ?_
  have hbc : backCurve x v = x - fun u ↦ (v u : BikeSpace n) := by ext u i; simp [backCurve_apply]
  rw [hbc, derivWithin_sub ((hx.differentiableOn one_ne_zero) t ht)
    ((hv.differentiableOn one_ne_zero) t ht)]
  exact ⟨fun h ↦ by rw [h]; abel, fun h ↦ by rw [← h]; abel⟩

/-- Global `ℝ` characterization of `IsBicyclePath` via parallel back-track velocity. -/
theorem isBicyclePath_iff_backCurve_parallel {n : ℕ} {x : ℝ → BikeSpace n}
    {v : ℝ → BikeSphere n} :
    IsBicyclePath x v ↔
      ContDiff ℝ 1 x ∧ ContDiff ℝ 1 (fun t ↦ (v t : BikeSpace n)) ∧
        ∀ t : ℝ, deriv (backCurve x v) t =
          ⟪deriv x t, (v t : BikeSpace n)⟫ • (v t : BikeSpace n) := by
  simp only [isBicyclePath_iff_on_univ, isBicyclePathOn_iff_backCurve_parallel,
    contDiffOn_univ, derivWithin_univ, mem_univ, forall_true_left]

/-- Membership in the intrinsic manifold distribution `noSkidDist m q` is equivalent to
membership of `(w.1, d(coe)(w.2))` in the ambient submodule `noSkidSpace q.2`. -/
theorem mem_noSkidDist_iff_mem_noSkidSpace {m : ℕ} {q : BikeConfig (m + 1)}
    {w : TangentSpace (bikeModel m) q} :
    w ∈ noSkidDist m q ↔
      (w.1, mvfderiv (𝓡 m) ((↑) : BikeSphere (m + 1) → BikeSpace (m + 1)) q.2 w.2) ∈
        noSkidSpace q.2 := by rw [mem_noSkidDist_iff, mem_noSkidSpace_iff]

/-- Every intrinsic tangent vector to `BikeSphere (m + 1)` pushes forward to a vector orthogonal
to the sphere point via `TauCeti.inner_coe_mvfderiv_subtypeVal_sphere`. -/
theorem inner_coe_mvfderiv_bikeSphere_eq_zero {m : ℕ} (v : BikeSphere (m + 1))
    (w : TangentSpace (𝓡 m) v) :
    ⟪(v : BikeSpace (m + 1)),
      mvfderiv (𝓡 m) ((↑) : BikeSphere (m + 1) → BikeSpace (m + 1)) v w⟫ = 0 := by
  have := TauCeti.finrank_euclideanSpace_fin_succ_fact m
  exact TauCeti.inner_coe_mvfderiv_subtypeVal_sphere v w

/-- Linear isomorphism between `noSkidDist m q` and `noSkidSpace q.2`, constructed via
`TauCeti.sphereTangentEquiv`. -/
noncomputable def noSkidDistEquivSpace {m : ℕ} (q : BikeConfig (m + 1)) :
    noSkidDist m q ≃ₗ[ℝ] noSkidSpace q.2 :=
  have := TauCeti.finrank_euclideanSpace_fin_succ_fact m
  { toFun := fun w ↦
      ⟨(w.1.1, mvfderiv (𝓡 m) ((↑) : BikeSphere (m + 1) → BikeSpace (m + 1)) q.2 w.1.2),
        mem_noSkidDist_iff_mem_noSkidSpace.mp w.2⟩
    map_add' := fun a b ↦ Subtype.ext (Prod.ext rfl (map_add _ a.1.2 b.1.2))
    map_smul' := fun c a ↦ Subtype.ext (Prod.ext rfl (map_smul _ c a.1.2))
    invFun := fun u ↦
      ⟨(u.1.1, (TauCeti.sphereTangentEquiv (n := m) q.2).symm ⟨u.1.2, by
          rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
          exact inner_snd_bikeSphere_eq_zero_of_mem_noSkidSpace u.2⟩),
        mem_noSkidDist_iff.mpr (by
          change mvfderiv (𝓡 m) ((↑) : BikeSphere (m + 1) → BikeSpace (m + 1)) q.2
            ((TauCeti.sphereTangentEquiv (n := m) q.2).symm _) = u.1.1 - _
          rw [mvfderiv_apply_eq_mfderiv_apply, ← TauCeti.coe_sphereTangentEquiv_apply,
            LinearIsometryEquiv.apply_symm_apply]
          exact mem_noSkidSpace_iff.mp u.2)⟩
    left_inv := fun w ↦ by
      refine Subtype.ext (Prod.ext rfl ?_)
      let w₂ : TangentSpace (𝓡 m) q.2 := w.1.2
      change (TauCeti.sphereTangentEquiv (n := m) q.2).symm
        ⟨mvfderiv (𝓡 m) ((↑) : BikeSphere (m + 1) → BikeSpace (m + 1)) q.2 w₂, _⟩ = w₂
      rw [LinearIsometryEquiv.symm_apply_eq]; apply Subtype.ext
      rw [TauCeti.coe_sphereTangentEquiv_apply, ← mvfderiv_apply_eq_mfderiv_apply]
    right_inv := fun u ↦ by
      refine Subtype.ext (Prod.ext rfl ?_)
      change mvfderiv (𝓡 m) ((↑) : BikeSphere (m + 1) → BikeSpace (m + 1)) q.2
        ((TauCeti.sphereTangentEquiv (n := m) q.2).symm _) = u.1.2
      rw [mvfderiv_apply_eq_mfderiv_apply, ← TauCeti.coe_sphereTangentEquiv_apply,
        LinearIsometryEquiv.apply_symm_apply] }

private lemma contMDiffOn_bikeSphere_iff {m : ℕ} {v : ℝ → BikeSphere (m + 1)} {s : Set ℝ} :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 m) 1 v s ↔
      ContDiffOn ℝ 1 (fun t ↦ (v t : BikeSpace (m + 1))) s := by
  have := TauCeti.finrank_euclideanSpace_fin_succ_fact m
  refine ⟨fun hv ↦ contMDiffOn_iff_contDiffOn.mp
    ((contMDiff_coe_sphere (n := m)).comp_contMDiffOn hv), fun hv ↦ ?_⟩
  rw [contMDiffOn_iff_target]
  refine ⟨continuousOn_iff_continuous_domRestrict.mpr (hv.continuousOn.domRestrict.subtype_mk _),
    fun y ↦ ?_⟩
  let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) (E := BikeSpace (m + 1)) m
    (ne_zero_of_mem_unit_sphere (-y))).repr
  have hmaps : MapsTo (fun t ↦ (v t : BikeSpace (m + 1)))
      (s ∩ v ⁻¹' (extChartAt (𝓡 m) y).source)
      {x | innerSL ℝ (-(y : BikeSpace (m + 1))) x ≠ 1} := fun t ht hinner ↦ by
    have hty : v t ≠ -y := by simpa [chartAt, ChartedSpace.chartAt, extChartAt_source] using ht.2
    rw [innerSL_apply_apply, real_inner_comm] at hinner
    exact hty (Subtype.ext ((inner_eq_one_iff_of_norm_eq_one (norm_bikeSphere_coe (v t))
      (norm_bikeSphere_coe (-y))).mp hinner))
  exact contMDiffOn_iff_contDiffOn.mpr (((U.contDiff.comp_contDiffOn
    (contDiffOn_stereoToFun (n := 1))).comp (hv.mono Set.inter_subset_left) hmaps).congr
      fun _ _ ↦ rfl)

/-- Characterization of `C¹` curves into `BikeConfig (m + 1)` in coordinates `(x, v)`. -/
theorem contMDiffOn_bikeConfig_iff {m : ℕ} {q : ℝ → BikeConfig (m + 1)} {s : Set ℝ} :
    ContMDiffOn 𝓘(ℝ, ℝ) (bikeModel m) 1 q s ↔
      ContDiffOn ℝ 1 (fun t ↦ (q t).1) s ∧
        ContDiffOn ℝ 1 (fun t ↦ ((q t).2 : BikeSpace (m + 1))) s :=
  ⟨fun hq ↦ ⟨contMDiffOn_iff_contDiffOn.mp (contMDiff_fst.comp_contMDiffOn hq),
      contMDiffOn_bikeSphere_iff.mp (contMDiff_snd.comp_contMDiffOn hq)⟩,
   fun ⟨hx, hv⟩ ↦ (contMDiffOn_iff_contDiffOn.mpr hx).prodMk (contMDiffOn_bikeSphere_iff.mpr hv)⟩

private lemma mfderivWithin_bikeConfig_eq {m : ℕ} {q : ℝ → BikeConfig (m + 1)} {s : Set ℝ}
    {t : ℝ} (ht : t ∈ s) (hs : UniqueDiffWithinAt ℝ s t)
    (hx : ContDiffOn ℝ 1 (fun u ↦ (q u).1) s)
    (hv : ContDiffOn ℝ 1 (fun u ↦ ((q u).2 : BikeSpace (m + 1))) s) :
    (mfderivWithin 𝓘(ℝ, ℝ) (bikeModel m) q s t 1).1 = derivWithin (fun u ↦ (q u).1) s t ∧
      mvfderiv (𝓡 m) ((↑) : BikeSphere (m + 1) → BikeSpace (m + 1)) (q t).2
        (mfderivWithin 𝓘(ℝ, ℝ) (bikeModel m) q s t 1).2 =
        derivWithin (fun u ↦ ((q u).2 : BikeSpace (m + 1))) s t := by
  have := TauCeti.finrank_euclideanSpace_fin_succ_fact m
  have h1m := ((contMDiffOn_iff_contDiffOn.mpr hx).mdifferentiableOn one_ne_zero) t ht
  have h2m := ((contMDiffOn_bikeSphere_iff.mpr hv).mdifferentiableOn one_ne_zero) t ht
  have hprod : mfderivWithin 𝓘(ℝ, ℝ) (bikeModel m) q s t 1 =
      (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, BikeSpace (m + 1)) (fun u ↦ (q u).1) s t 1,
        mfderivWithin 𝓘(ℝ, ℝ) (𝓡 m) (fun u ↦ (q u).2) s t 1) := by
    rw [show q = fun u ↦ ((q u).1, (q u).2) from rfl,
      mfderivWithin_prodMk h1m h2m hs.uniqueMDiffWithinAt]; rfl
  refine ⟨?_, ?_⟩
  · have hcv := (TauCeti.Manifold.curveVelocityWithin_eq_derivWithin
      (F := BikeSpace (m + 1)) (γ := fun u ↦ (q u).1) (s := s) (t := t))
    rw [TauCeti.Manifold.curveVelocityWithin_apply] at hcv; rw [hprod]; exact hcv
  · have hcoe := ((contMDiff_coe_sphere (n := m) (q t).2).mdifferentiableAt one_ne_zero)
    have hcv := (TauCeti.Manifold.curveVelocityWithin_eq_derivWithin
      (F := BikeSpace (m + 1))
      (γ := ((↑) : BikeSphere (m + 1) → BikeSpace (m + 1)) ∘ fun u ↦ (q u).2) (s := s) (t := t))
    rw [TauCeti.Manifold.curveVelocityWithin_apply,
      mfderiv_comp_mfderivWithin t hcoe h2m hs.uniqueMDiffWithinAt] at hcv
    rw [hprod]; dsimp only; rw [mvfderiv_apply_eq_mfderiv_apply]; exact hcv

/-- Equivalence between `C¹` horizontal curves of `noSkidDist m` on `BikeConfig (m + 1)` and
`IsBicyclePathOn` (`lemma:distr`). -/
theorem isHorizontalCurveOn_noSkidDist_iff {m : ℕ} {q : ℝ → BikeConfig (m + 1)} {s : Set ℝ} :
    (ContMDiffOn 𝓘(ℝ, ℝ) (bikeModel m) 1 q s ∧
        Manifold.IsHorizontalCurveOn (bikeModel m) (noSkidDist m) q s) ↔
      IsBicyclePathOn (fun t ↦ (q t).1) (fun t ↦ (q t).2) s := by
  have := TauCeti.finrank_euclideanSpace_fin_succ_fact m
  rw [contMDiffOn_bikeConfig_iff, isBicyclePathOn_iff]
  refine ⟨fun ⟨⟨hx, hv⟩, hhor⟩ ↦ ⟨hx, hv, fun t ht ↦ ?_⟩,
    fun ⟨hx, hv, heq⟩ ↦ ⟨⟨hx, hv⟩, Manifold.isHorizontalCurveOn_iff.mpr fun t ht ↦ ?_⟩⟩
  · by_cases hs : UniqueDiffWithinAt ℝ s t
    · have ht_hor := mem_noSkidDist_iff.mp ((Manifold.isHorizontalCurveOn_iff.mp hhor) t ht)
      obtain ⟨h1, h2⟩ := mfderivWithin_bikeConfig_eq ht hs hx hv; rwa [h1, h2] at ht_hor
    · simp [derivWithin_zero_of_not_uniqueDiffWithinAt hs]
  · by_cases hs : UniqueDiffWithinAt ℝ s t
    · obtain ⟨h1, h2⟩ := mfderivWithin_bikeConfig_eq ht hs hx hv
      rw [mem_noSkidDist_iff, h1, h2]; exact heq t ht
    · have h0 := TauCeti.Manifold.curveVelocityWithin_eq_zero_of_not_uniqueDiffWithinAt
        (I := bikeModel m) (γ := q) hs
      rw [TauCeti.Manifold.curveVelocityWithin_apply] at h0
      convert (noSkidDist m (q t)).zero_mem

/-- Canonical basis of `noSkidSpace v` formed by the frame vectors `noSkidFrame v i`. -/
noncomputable def noSkidBasis {n : ℕ} (v : BikeSphere n) :
    Module.Basis (Fin n) ℝ (noSkidSpace v) :=
  Module.Basis.mk (v := fun i : Fin n ↦ ⟨noSkidFrame v i, noSkidFrame_mem_noSkidSpace v i⟩)
    (by
      rw [Fintype.linearIndependent_iff]; intro c hc i
      have hc1 : ∑ j : Fin n, c j • (noSkidFrame v j).1 = 0 := by
        simpa [Submodule.coe_sum, Submodule.coe_smul, Prod.fst_sum, Prod.fst_smul] using
          congrArg (fun w : noSkidSpace v ↦ w.1.1) hc
      exact (Fintype.linearIndependent_iff.mp
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.linearIndependent) c
        (by simpa [EuclideanSpace.basisFun_apply, noSkidFrame_def] using hc1) i)
    (fun w _ ↦ by
      rw [Submodule.mem_span_range_iff_exists_fun]; refine ⟨fun i ↦ w.1.1 i, ?_⟩
      let u : noSkidSpace v := ∑ j : Fin n, w.1.1 j •
        ⟨noSkidFrame v j, noSkidFrame_mem_noSkidSpace v j⟩
      have hu1 : u.1.1 = w.1.1 := by
        simpa [u, Submodule.coe_sum, Submodule.coe_smul, Prod.fst_sum, Prod.fst_smul,
          EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, noSkidFrame_def] using
          (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w.1.1
      exact Subtype.ext (Prod.ext hu1 (by
        rw [mem_noSkidSpace_iff.mp u.2, mem_noSkidSpace_iff.mp w.2, hu1])))

/-- Evaluation of `noSkidBasis v` returns `noSkidFrame v i`. -/
@[simp, grind =] lemma noSkidBasis_apply {n : ℕ} (v : BikeSphere n) (i : Fin n) :
    (noSkidBasis v i : BikeSpace n × BikeSpace n) = noSkidFrame v i := by simp [noSkidBasis]

/-- The canonical frame `{noSkidFrame v i}` is orthonormal with respect to `noSkidMetric`. -/
theorem noSkidFrame_orthonormal_metric {n : ℕ} (v : BikeSphere n) (i j : Fin n) :
    noSkidMetric ⟨noSkidFrame v i, noSkidFrame_mem_noSkidSpace v i⟩
      ⟨noSkidFrame v j, noSkidFrame_mem_noSkidSpace v j⟩ = if i = j then 1 else 0 := by
  rw [noSkidMetric_apply]; dsimp only; rw [noSkidFrame_def, noSkidFrame_def]
  simp only [← EuclideanSpace.basisFun_apply]
  split_ifs with hij
  · subst hij
    rw [real_inner_self_eq_norm_sq, (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 i, one_pow]
  · exact (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.2 hij

/-- `noSkidMetric` is nonnegative on the diagonal. -/
theorem noSkidMetric_self_nonneg {n : ℕ} {v : BikeSphere n} (w : noSkidSpace v) :
    0 ≤ noSkidMetric w w := by rw [noSkidMetric_apply]; exact real_inner_self_nonneg

/-- `noSkidMetric` is positive definite on `noSkidSpace v`. -/
theorem noSkidMetric_self_eq_zero_iff {n : ℕ} {v : BikeSphere n} (w : noSkidSpace v) :
    noSkidMetric w w = 0 ↔ w = 0 := by
  rw [noSkidMetric_apply, inner_self_eq_zero]
  refine ⟨fun hw1 ↦ ?_, fun hw ↦ by simp [hw]⟩
  ext i <;> [simp [hw1];
    (have hw2 := mem_noSkidSpace_iff.mp w.2; simp [hw1] at hw2; simp [hw2])]

/-- `noSkidSpace v` has dimension `n` (`lemma:distr`). -/
theorem finrank_noSkidSpace {n : ℕ} (v : BikeSphere n) :
    Module.finrank ℝ (noSkidSpace v) = n := by
  rw [Module.finrank_eq_card_basis (noSkidBasis v), Fintype.card_fin]

/-- Intrinsic `noSkidDist m q` has dimension `m + 1`. -/
theorem finrank_noSkidDist {m : ℕ} (q : BikeConfig (m + 1)) :
    Module.finrank ℝ (noSkidDist m q) = m + 1 := by
  rw [(noSkidDistEquivSpace q).finrank_eq, finrank_noSkidSpace]

/-! ### 2. Cotangent bundle as a regular level set (`lemma:rv`) -/

/-- The smooth constraint map `(x, v, p, r) ↦ (‖v‖², ⟪r, v⟫)` cutting out `T^* Q` inside
`T^* (ℝ^n × ℝ^n)`. -/
noncomputable def bikeCotangentConstraint (n : ℕ) (z : BikePhase n) : ℝ × ℝ :=
  (‖z.1.2‖ ^ 2, ⟪z.2.2, z.1.2⟫)

/-- Definitional unfolding of `bikeCotangentConstraint`. -/
lemma bikeCotangentConstraint_def (n : ℕ) :
    bikeCotangentConstraint n = fun z : BikePhase n ↦ (‖z.1.2‖ ^ 2, ⟪z.2.2, z.1.2⟫) := by rfl

/-- Evaluation formula for `bikeCotangentConstraint`. -/
@[simp, grind =] lemma bikeCotangentConstraint_apply (n : ℕ) (z : BikePhase n) :
    bikeCotangentConstraint n z = (‖z.1.2‖ ^ 2, ⟪z.2.2, z.1.2⟫) := by rfl

/-- The cotangent bundle `T^* Q ⊂ T^*(ℝ^n × ℝ^n)` cut out by `‖v‖² = 1` and `⟪r, v⟫ = 0`. -/
def bikeCotangentSet (n : ℕ) : Set (BikePhase n) :=
  {z : BikePhase n | ‖z.1.2‖ ^ 2 = 1 ∧ ⟪z.2.2, z.1.2⟫ = 0}

/-- Membership characterization for `bikeCotangentSet`. -/
@[simp, grind =] lemma mem_bikeCotangentSet_iff {n : ℕ} {z : BikePhase n} :
    z ∈ bikeCotangentSet n ↔ ‖z.1.2‖ ^ 2 = 1 ∧ ⟪z.2.2, z.1.2⟫ = 0 := Iff.rfl

/-- Level-set characterization of `bikeCotangentSet`. -/
theorem bikeCotangentSet_eq_preimage (n : ℕ) :
    bikeCotangentSet n = bikeCotangentConstraint n ⁻¹' {(1, 0)} := by ext z; simp [Prod.ext_iff]

/-- Orthogonal projection of an ambient covector `(p, r)` onto `T^*_{(x,v)} Q`, sending `r` to
`r_Q = r - ⟪r, v⟫ • v`. -/
noncomputable def bikeCovectorRestrict {n : ℕ} (v : BikeSphere n) (p r : BikeSpace n) :
    BikeSpace n × BikeSpace n :=
  (p, r - ⟪r, (v : BikeSpace n)⟫ • (v : BikeSpace n))

/-- Definitional unfolding of `bikeCovectorRestrict`. -/
lemma bikeCovectorRestrict_def {n : ℕ} (v : BikeSphere n) (p r : BikeSpace n) :
    bikeCovectorRestrict v p r = (p, r - ⟪r, (v : BikeSpace n)⟫ • (v : BikeSpace n)) := by rfl

/-- Evaluation formula for `bikeCovectorRestrict`. -/
@[simp, grind =] lemma bikeCovectorRestrict_apply {n : ℕ} (v : BikeSphere n) (p r : BikeSpace n) :
    bikeCovectorRestrict v p r = (p, r - ⟪r, (v : BikeSpace n)⟫ • (v : BikeSpace n)) := by rfl

/-- `bikeCovectorRestrict` lands in `bikeCotangentSet n`. -/
theorem bikeCovectorRestrict_mem {n : ℕ} (x : BikeSpace n) (v : BikeSphere n)
    (p r : BikeSpace n) :
    ((x, (v : BikeSpace n)), bikeCovectorRestrict v p r) ∈ bikeCotangentSet n := by
  rw [mem_bikeCotangentSet_iff, bikeCovectorRestrict_apply]
  exact ⟨by rw [norm_bikeSphere_coe, one_pow],
    by rw [inner_sub_left, real_inner_smul_left, inner_bikeSphere_self, mul_one, sub_self]⟩

/-- `bikeCovectorRestrict v p r` induces the same linear functional as `(p, r)` on `T_{(x,v)} Q`. -/
theorem bikeCovectorRestrict_pairing {n : ℕ} (v : BikeSphere n) (p r x' v' : BikeSpace n)
    (hv' : ⟪v', (v : BikeSpace n)⟫ = 0) :
    ⟪(bikeCovectorRestrict v p r).1, x'⟫ + ⟪(bikeCovectorRestrict v p r).2, v'⟫ =
      ⟪p, x'⟫ + ⟪r, v'⟫ := by
  rw [bikeCovectorRestrict_apply]; dsimp only
  have hvv' : ⟪(v : BikeSpace n), v'⟫ = 0 := by rw [real_inner_comm]; exact hv'
  rw [inner_sub_left, real_inner_smul_left, hvv', mul_zero, sub_zero]

/-- Uniqueness of the canonical representative `(p_Q, r_Q)` with `⟪r_Q, v⟫ = 0` restricting to
a given covector on `T_{(x,v)} Q` (`lemma:rv`). -/
theorem bikeCovectorRestrict_unique {n : ℕ} (v : BikeSphere n) {p₁ r₁ p₂ r₂ : BikeSpace n}
    (hr₁ : ⟪r₁, (v : BikeSpace n)⟫ = 0) (hr₂ : ⟪r₂, (v : BikeSpace n)⟫ = 0)
    (hpair : ∀ x' v' : BikeSpace n, ⟪v', (v : BikeSpace n)⟫ = 0 →
      ⟪p₁, x'⟫ + ⟪r₁, v'⟫ = ⟪p₂, x'⟫ + ⟪r₂, v'⟫) :
    p₁ = p₂ ∧ r₁ = r₂ := by
  refine ⟨ext_inner_right ℝ fun x' ↦ by simpa [real_inner_comm] using hpair x' 0 (by simp), ?_⟩
  have hself := hpair 0 (r₁ - r₂) (by rw [inner_sub_left, hr₁, hr₂, sub_zero])
  simp only [inner_zero_right, zero_add] at hself
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp
    (by rw [inner_sub_left (𝕜 := ℝ), hself, sub_self]))

private lemma hasFDerivAt_bikeCotangentConstraint {n : ℕ} (z : BikePhase n) :
    let snd₁ := (ContinuousLinearMap.snd ℝ (BikeSpace n) (BikeSpace n)).comp
      (ContinuousLinearMap.fst ℝ (BikeSpace n × BikeSpace n) (BikeSpace n × BikeSpace n))
    let snd₂ := (ContinuousLinearMap.snd ℝ (BikeSpace n) (BikeSpace n)).comp
      (ContinuousLinearMap.snd ℝ (BikeSpace n × BikeSpace n) (BikeSpace n × BikeSpace n))
    HasFDerivAt (bikeCotangentConstraint n)
      (((2 : ℝ) • (innerSL ℝ z.1.2).comp snd₁).prod
        ((innerSL ℝ z.2.2).comp snd₁ + (innerSL ℝ z.1.2).comp snd₂)) z := by
  have hv := (ContinuousLinearMap.snd ℝ (BikeSpace n) (BikeSpace n)).hasFDerivAt.comp z
    (ContinuousLinearMap.fst ℝ (BikeSpace n × BikeSpace n) (BikeSpace n × BikeSpace n)).hasFDerivAt
  have hr := (ContinuousLinearMap.snd ℝ (BikeSpace n) (BikeSpace n)).hasFDerivAt.comp z
    (ContinuousLinearMap.snd ℝ (BikeSpace n × BikeSpace n) (BikeSpace n × BikeSpace n)).hasFDerivAt
  refine (hv.norm_sq.prodMk (hr.inner ℝ hv)).congr_fderiv ?_; ext w <;> simp [real_inner_comm]

/-- Explicit derivative formula for `bikeCotangentConstraint`. -/
theorem fderiv_bikeCotangentConstraint_apply {n : ℕ} (z w : BikePhase n) :
    fderiv ℝ (bikeCotangentConstraint n) z w =
      (2 * ⟪z.1.2, w.1.2⟫, ⟪z.2.2, w.1.2⟫ + ⟪w.2.2, z.1.2⟫) := by
  rw [(hasFDerivAt_bikeCotangentConstraint z).fderiv]; simp [real_inner_comm]

/-- `bikeCotangentConstraint n` is smooth (`C^ω`). -/
theorem contDiff_bikeCotangentConstraint {n : ℕ} {m : ℕ∞ω} :
    ContDiff ℝ m (bikeCotangentConstraint n) :=
  ((contDiff_snd.comp contDiff_fst).norm_sq ℝ).prodMk
    ((contDiff_snd.comp contDiff_snd).inner ℝ (contDiff_snd.comp contDiff_fst))

/-- `(1, 0)` is a regular value of `(x, v, p, r) ↦ (‖v‖², ⟪r, v⟫)` (`lemma:rv`). -/
theorem lemma_rv_isRegularValue (n : ℕ) :
    TauCeti.IsRegularValue 𝓘(ℝ, BikePhase n) 𝓘(ℝ, ℝ × ℝ) (bikeCotangentConstraint n) (1, 0) := by
  rw [TauCeti.isRegularValue_iff]; intro z hz
  rw [TauCeti.isRegularPoint_iff_surjective_fderiv]; intro ⟨a, b⟩
  refine ⟨((0, (a / 2) • z.1.2), (0, b • z.1.2)), ?_⟩
  rw [fderiv_bikeCotangentConstraint_apply]
  have hv1 : ‖z.1.2‖ ^ 2 = 1 := (Prod.ext_iff.mp hz).1
  have hrv : ⟪z.2.2, z.1.2⟫ = 0 := (Prod.ext_iff.mp hz).2
  ext <;> simp [real_inner_smul_right, real_inner_smul_left, hv1, hrv]; ring

private lemma finrank_bikePhase (n : ℕ) : Module.finrank ℝ (BikePhase n) = 4 * n := by
  change Module.finrank ℝ ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) = 4 * n
  rw [Module.finrank_prod, Module.finrank_prod, finrank_euclideanSpace_fin]; ring

/-- At every point `z ∈ bikeCotangentSet n`, the tangent kernel of `bikeCotangentConstraint n`
has dimension `4n - 2`. -/
theorem finrank_ker_fderiv_bikeCotangentConstraint {n : ℕ} {z : BikePhase n}
    (hz : z ∈ bikeCotangentSet n) :
    Module.finrank ℝ (LinearMap.ker (fderiv ℝ (bikeCotangentConstraint n) z :
      BikePhase n →ₗ[ℝ] ℝ × ℝ)) = 4 * n - 2 := by
  have hdim := ((lemma_rv_isRegularValue n).isRegularPoint
    (by simpa [Prod.ext_iff] using hz)).finrank_ker_mfderiv_add_finrank
  have hker : LinearMap.ker (mfderiv 𝓘(ℝ, BikePhase n) 𝓘(ℝ, ℝ × ℝ) (bikeCotangentConstraint n) z :
      TangentSpace 𝓘(ℝ, BikePhase n) z →ₗ[ℝ]
        TangentSpace 𝓘(ℝ, ℝ × ℝ) (bikeCotangentConstraint n z)) =
      LinearMap.ker (fderiv ℝ (bikeCotangentConstraint n) z : BikePhase n →ₗ[ℝ] ℝ × ℝ) := by
    ext w; change mfderiv 𝓘(ℝ, BikePhase n) 𝓘(ℝ, ℝ × ℝ) (bikeCotangentConstraint n) z w = 0 ↔ _
    rw [mfderiv_eq_fderiv]; rfl
  rw [hker] at hdim
  change Module.finrank ℝ (LinearMap.ker (fderiv ℝ (bikeCotangentConstraint n) z :
    BikePhase n →ₗ[ℝ] ℝ × ℝ)) + Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ (BikePhase n) at hdim
  rw [finrank_bikePhase, Module.finrank_prod, Module.finrank_self] at hdim; omega

/-- The submanifold `bikeCotangentSet (m + 1)` carries a `C^ω` `(4m + 2)`-dimensional manifold
structure smoothly embedded in `BikePhase (m + 1)` via `TauCeti.isManifold_regularLevel`. -/
theorem bikeCotangentSet_isManifold (m : ℕ) :
    let _ := TauCeti.regularLevelChartedSpace
      (I := 𝓘(ℝ, BikePhase (m + 1))) (f := bikeCotangentConstraint (m + 1)) (c := (1, 0))
      (n := 4 * (m + 1) - 2)
      (fun z _ ↦ (contDiff_bikeCotangentConstraint.contDiffAt.contMDiffAt).of_le le_rfl)
      (lemma_rv_isRegularValue (m + 1))
      (by rw [finrank_bikePhase, Module.finrank_prod, Module.finrank_self])
    IsManifold 𝓘(ℝ, Fin (4 * (m + 1) - 2) → ℝ) ω
        {z : BikePhase (m + 1) | bikeCotangentConstraint (m + 1) z = (1, 0)} ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (4 * (m + 1) - 2) → ℝ) 𝓘(ℝ, BikePhase (m + 1)) ω
        (Subtype.val : {z : BikePhase (m + 1) |
          bikeCotangentConstraint (m + 1) z = (1, 0)} → BikePhase (m + 1)) := by
  have hf : ∀ z : BikePhase (m + 1), bikeCotangentConstraint (m + 1) z = (1, 0) →
      ContMDiffAt 𝓘(ℝ, BikePhase (m + 1)) 𝓘(ℝ, ℝ × ℝ) ω (bikeCotangentConstraint (m + 1)) z :=
    fun z _ ↦ contDiff_bikeCotangentConstraint.contDiffAt.contMDiffAt
  have hn : Module.finrank ℝ (BikePhase (m + 1)) - Module.finrank ℝ (ℝ × ℝ) =
      4 * (m + 1) - 2 := by rw [finrank_bikePhase, Module.finrank_prod, Module.finrank_self]
  exact ⟨TauCeti.isManifold_regularLevel le_top hf (lemma_rv_isRegularValue (m + 1)) hn,
    TauCeti.isSmoothEmbedding_coe_regularLevel le_top hf (lemma_rv_isRegularValue (m + 1)) hn⟩

private noncomputable def bikeSphereInvCLM {m : ℕ} (v : BikeSphere (m + 1)) :
    (ℝ ∙ (v : BikeSpace (m + 1)))ᗮ →L[ℝ] TangentSpace (𝓡 m) v :=
  have := TauCeti.finrank_euclideanSpace_fin_succ_fact m
  ((TauCeti.sphereTangentEquiv (n := m) v).symm.toLinearEquiv :
    (ℝ ∙ (v : BikeSpace (m + 1)))ᗮ →ₗ[ℝ] TangentSpace (𝓡 m) v).toContinuousLinearMap

private noncomputable def bikeCovToCotangent {m : ℕ} (v : BikeSphere (m + 1))
    (p r : BikeSpace (m + 1)) : (BikeSpace (m + 1) × TangentSpace (𝓡 m) v) →L[ℝ] ℝ :=
  (innerSL ℝ p).comp (ContinuousLinearMap.fst ℝ _ _) + (innerSL ℝ r).comp
    ((mvfderiv (𝓡 m) ((↑) : BikeSphere (m + 1) → BikeSpace (m + 1)) v).comp
      (ContinuousLinearMap.snd ℝ _ _))

private noncomputable def bikeDualP {m : ℕ} (v : BikeSphere (m + 1))
    (cov : (BikeSpace (m + 1) × TangentSpace (𝓡 m) v) →L[ℝ] ℝ) : BikeSpace (m + 1) :=
  (InnerProductSpace.toDual ℝ (BikeSpace (m + 1))).symm
    (cov.comp (ContinuousLinearMap.inl ℝ _ (TangentSpace (𝓡 m) v)))

private noncomputable def bikeDualR {m : ℕ} (v : BikeSphere (m + 1))
    (cov : (BikeSpace (m + 1) × TangentSpace (𝓡 m) v) →L[ℝ] ℝ) :
    (ℝ ∙ (v : BikeSpace (m + 1)))ᗮ :=
  (InnerProductSpace.toDual ℝ (ℝ ∙ (v : BikeSpace (m + 1)))ᗮ).symm
    (cov.comp ((ContinuousLinearMap.inr ℝ _ (TangentSpace (𝓡 m) v)).comp (bikeSphereInvCLM v)))

/-- Canonical bijection between `bikeCotangentSet (m + 1)` and the intrinsic cotangent bundle
`TauCeti.CotangentBundle (bikeModel m) (BikeConfig (m + 1))` (`lemma:rv`). -/
noncomputable def bikeCotangentSet_equiv_cotangentBundle (m : ℕ) :
    bikeCotangentSet (m + 1) ≃
      TauCeti.CotangentBundle (bikeModel m) (BikeConfig (m + 1)) :=
  have := TauCeti.finrank_euclideanSpace_fin_succ_fact m
  { toFun := fun ⟨z, hz⟩ ↦
      let v : BikeSphere (m + 1) := ⟨z.1.2, Metric.mem_sphere.mpr (by
        rw [dist_zero_right]; nlinarith [norm_nonneg z.1.2, (mem_bikeCotangentSet_iff.mp hz).1])⟩
      Bundle.TotalSpace.mk' (BikeSpace (m + 1) × EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) (z.1.1, v)
        (bikeCovToCotangent v z.2.1 z.2.2)
    invFun := fun α ↦
      let rSub := bikeDualR α.proj.2 α.2
      ⟨((α.proj.1, (α.proj.2 : BikeSpace (m + 1))),
        (bikeDualP α.proj.2 α.2, (rSub : BikeSpace (m + 1)))), by
        rw [mem_bikeCotangentSet_iff, norm_bikeSphere_coe, one_pow, real_inner_comm]
        exact ⟨rfl, (Submodule.mem_orthogonal_singleton_iff_inner_right).mp rSub.2⟩⟩
    left_inv := fun ⟨⟨⟨x, v0⟩, ⟨p, r⟩⟩, hz⟩ ↦ by
      let v : BikeSphere (m + 1) := ⟨v0, Metric.mem_sphere.mpr (by
        rw [dist_zero_right]; nlinarith [norm_nonneg v0, (mem_bikeCotangentSet_iff.mp hz).1])⟩
      have hr_mem : r ∈ (ℝ ∙ v0)ᗮ := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
        exact (mem_bikeCotangentSet_iff.mp hz).2
      have hp_eq : bikeDualP v (bikeCovToCotangent v p r) = p := by
        apply (InnerProductSpace.toDual ℝ (BikeSpace (m + 1))).injective
        rw [bikeDualP, LinearIsometryEquiv.apply_symm_apply]; ext u
        change ⟪p, u⟫ + ⟪r, mvfderiv (𝓡 m) ((↑) : BikeSphere (m + 1) → BikeSpace (m + 1)) v 0⟫ =
          ⟪p, u⟫
        simp only [map_zero, inner_zero_right, add_zero]
      have hr_eq : bikeDualR v (bikeCovToCotangent v p r) = ⟨r, hr_mem⟩ := by
        apply (InnerProductSpace.toDual ℝ (ℝ ∙ v0)ᗮ).injective
        rw [bikeDualR, LinearIsometryEquiv.apply_symm_apply]; ext u
        change ⟪p, 0⟫ + ⟪r, mvfderiv (𝓡 m) ((↑) : BikeSphere (m + 1) → BikeSpace (m + 1)) v
            ((TauCeti.sphereTangentEquiv (n := m) v).symm u)⟫ = ⟪(⟨r, hr_mem⟩ : (ℝ ∙ v0)ᗮ), u⟫
        rw [inner_zero_right, zero_add, mvfderiv_apply_eq_mfderiv_apply,
          ← TauCeti.coe_sphereTangentEquiv_apply, LinearIsometryEquiv.apply_symm_apply]; rfl
      ext i <;> [rfl; rfl; exact congrArg (fun a : BikeSpace (m + 1) ↦ a i) hp_eq;
        exact congrArg (fun a : BikeSpace (m + 1) ↦ a i) (congrArg Subtype.val hr_eq)]
    right_inv := fun ⟨⟨x, v⟩, cov⟩ ↦ by
      refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_); ext w
      let wT : BikeSpace (m + 1) × TangentSpace (𝓡 m) v := w
      let cov' : (BikeSpace (m + 1) × TangentSpace (𝓡 m) v) →L[ℝ] ℝ := cov
      have hp1 : ⟪bikeDualP v cov', wT.1⟫ =
          cov' (ContinuousLinearMap.inl ℝ (BikeSpace (m + 1)) (TangentSpace (𝓡 m) v) wT.1) :=
        InnerProductSpace.toDual_symm_apply
      have hr2 : ⟪(bikeDualR v cov' : BikeSpace (m + 1)),
          mvfderiv (𝓡 m) ((↑) : BikeSphere (m + 1) → BikeSpace (m + 1)) v wT.2⟫ =
          cov' (ContinuousLinearMap.inr ℝ (BikeSpace (m + 1)) (TangentSpace (𝓡 m) v) wT.2) := by
        rw [mvfderiv_apply_eq_mfderiv_apply, ← TauCeti.coe_sphereTangentEquiv_apply]
        have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)
          (x := TauCeti.sphereTangentEquiv (n := m) v wT.2)
          (y := cov'.comp ((ContinuousLinearMap.inr ℝ (BikeSpace (m + 1))
            (TangentSpace (𝓡 m) v)).comp (bikeSphereInvCLM v)))
        change ⟪(bikeDualR v cov' : BikeSpace (m + 1)), _⟫ =
          cov' (ContinuousLinearMap.inr ℝ _ _
            ((TauCeti.sphereTangentEquiv (n := m) v).symm _)) at h
        rwa [LinearIsometryEquiv.symm_apply_apply] at h
      change ⟪bikeDualP v cov', wT.1⟫ + ⟪(bikeDualR v cov' : BikeSpace (m + 1)),
          mvfderiv (𝓡 m) ((↑) : BikeSphere (m + 1) → BikeSpace (m + 1)) v wT.2⟫ = cov' wT
      rw [hp1, hr2, ← cov'.map_add]; congr 1; exact Prod.ext (add_zero wT.1) (zero_add wT.2) }

/-! ### 3. Fiberwise momenta and Hamiltonian (`lm:ham`) -/

/-- Fiberwise linear momentum `P_i = α(ξ_i) = ⟪p, ξ_{i,1}⟫ + ⟪r, ξ_{i,2}⟫` along the canonical
horizontal frame `noSkidFrame v i`. -/
noncomputable def momentumFrame {n : ℕ} (v : BikeSphere n) (p r : BikeSpace n) (i : Fin n) : ℝ :=
  ⟪p, (noSkidFrame v i).1⟫ + ⟪r, (noSkidFrame v i).2⟫

/-- Definitional unfolding of `momentumFrame`. -/
lemma momentumFrame_def {n : ℕ} (v : BikeSphere n) (p r : BikeSpace n) (i : Fin n) :
    momentumFrame v p r i = ⟪p, (noSkidFrame v i).1⟫ + ⟪r, (noSkidFrame v i).2⟫ := by rfl

/-- Evaluation of `momentumFrame`. -/
@[simp, grind =] lemma momentumFrame_apply {n : ℕ} (v : BikeSphere n) (p r : BikeSpace n)
    (i : Fin n) : momentumFrame v p r i = ⟪p, (noSkidFrame v i).1⟫ + ⟪r, (noSkidFrame v i).2⟫ :=
  by rfl

/-- Sub-Riemannian normal Hamiltonian `H(x, v, p, r) = (1/2) * ‖p + r‖²` on `T^* Q`. -/
noncomputable def bikeHamiltonian {n : ℕ} (p r : BikeSpace n) : ℝ := (1 / 2 : ℝ) * ‖p + r‖ ^ 2

/-- Definitional unfolding of `bikeHamiltonian`. -/
lemma bikeHamiltonian_def {n : ℕ} (p r : BikeSpace n) :
    bikeHamiltonian p r = (1 / 2 : ℝ) * ‖p + r‖ ^ 2 := by rfl

/-- Evaluation of `bikeHamiltonian`. -/
@[simp, grind =] lemma bikeHamiltonian_apply {n : ℕ} (p r : BikeSpace n) :
    bikeHamiltonian p r = (1 / 2 : ℝ) * ‖p + r‖ ^ 2 := by rfl

/-- On `T^* Q` (`⟪r, v⟫ = 0`), the `i`-th fiberwise linear momentum equals `p_i + r_i`
(`lm:ham`). -/
theorem momentumFrame_eq_add {n : ℕ} {v : BikeSphere n} {p r : BikeSpace n}
    (hrv : ⟪r, (v : BikeSpace n)⟫ = 0) (i : Fin n) :
    momentumFrame v p r i = p i + r i := by
  rw [momentumFrame_apply, noSkidFrame_def]; simp only [← EuclideanSpace.basisFun_apply]
  rw [EuclideanSpace.inner_basisFun_real, inner_sub_right, EuclideanSpace.inner_basisFun_real,
    real_inner_smul_right, hrv, mul_zero, sub_zero]

/-- On `T^* Q`, `H = (1/2) * ∑ i, P_i² = (1/2) * ‖p + r‖²` (`lm:ham`). -/
theorem bikeHamiltonian_eq {n : ℕ} {v : BikeSphere n} {p r : BikeSpace n}
    (hrv : ⟪r, (v : BikeSpace n)⟫ = 0) :
    (1 / 2 : ℝ) * ∑ i : Fin n, momentumFrame v p r i ^ 2 = bikeHamiltonian p r := by
  rw [bikeHamiltonian_apply, EuclideanSpace.norm_sq_eq]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [momentumFrame_eq_add hrv i]; simp [Real.norm_eq_abs, sq_abs]

/-! ### 4. Normal Hamiltonian equations and criticality (`lm:ham1`, `eq:ham`) -/

/-- Pointwise Lagrange multiplier equivalence for the normal bicycle Hamiltonian (`lm:ham1`):
tangent vectors `(x', v', p', r')` to `T^* Q` solve `dH = i_X ω + λ(v·dv) + μ(r·dv + v·dr)`
iff they satisfy equations `eq:ham`. -/
theorem ham_lagrange_iff {n : ℕ} {v p r x' v' p' r' : BikeSpace n}
    (hv : ‖v‖ = 1) (hrv : ⟪r, v⟫ = 0)
    (htan : ⟪v, v'⟫ = 0 ∧ ⟪v', r⟫ + ⟪v, r'⟫ = 0) :
    (∃ lam mu : ℝ, ∀ δx δv δp δr : BikeSpace n,
      ⟪p + r, δp + δr⟫ =
        ⟪x', δp⟫ + ⟪v', δr⟫ - ⟪p', δx⟫ - ⟪r', δv⟫ +
          lam * ⟪v, δv⟫ + mu * (⟪r, δv⟫ + ⟪v, δr⟫)) ↔
      x' = p + r ∧ v' = p + r - ⟪v, p⟫ • v ∧ p' = 0 ∧
        r' = ⟪v, p⟫ • r - ⟪r, r + p⟫ • v := by
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hvr : ⟪v, r⟫ = 0 := by rw [real_inner_comm]; exact hrv
  refine ⟨fun ⟨lam, mu, h⟩ ↦ ?_, ?_⟩
  · have hx' : x' = p + r := ext_inner_right ℝ fun δp ↦ by simpa using (h 0 0 δp 0).symm
    have hp' : p' = 0 := ext_inner_right ℝ fun δx ↦ by
      have h1 := h δx 0 0 0
      simp only [add_zero, inner_zero_right, sub_zero, zero_sub, mul_zero] at h1
      rw [inner_zero_left]; linarith
    have hv'_mu : v' = p + r - mu • v := ext_inner_right ℝ fun δr ↦ by
      have h1 := h 0 0 0 δr
      simp only [zero_add, inner_zero_right, sub_zero, mul_zero, add_zero] at h1
      rw [inner_sub_left, real_inner_smul_left]; linarith
    have hmu : mu = ⟪v, p⟫ := by
      have h0 : ⟪v, p + r - mu • v⟫ = 0 := hv'_mu ▸ htan.1
      rw [inner_sub_right, inner_add_right, hvr, add_zero, real_inner_smul_right, hvv,
        mul_one, sub_eq_zero] at h0; exact h0.symm
    have hr'_lam : r' = lam • v + mu • r := ext_inner_right ℝ fun δv ↦ by
      have h1 := h 0 δv 0 0
      simp only [add_zero, inner_zero_right, zero_sub, sub_zero] at h1
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]; linarith
    have hlam : lam = -⟪r, r + p⟫ := by
      have h0 := htan.2; rw [hv'_mu, hr'_lam] at h0
      rw [inner_sub_left, inner_add_left, real_inner_smul_left, hvr, mul_zero, sub_zero,
        inner_add_right, real_inner_smul_right, real_inner_smul_right, hvv, hvr, mul_one,
        mul_zero, add_zero, real_inner_comm r p] at h0
      rw [inner_add_right]; linarith
    exact ⟨hx', hv'_mu.trans (by rw [hmu]), hp',
      hr'_lam.trans (by rw [hlam, hmu, neg_smul]; abel)⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨-⟪r, r + p⟫, ⟪v, p⟫, fun δx δv δp δr ↦ by
      simp only [inner_add_right, inner_sub_left, real_inner_smul_left, inner_zero_left]; ring⟩

/-- Equivalence between restricting `dH = i_X ω` to `ker(d(bikeCotangentConstraint))` and the
explicit Lagrange multiplier equation (`lm:ham1`). -/
theorem ham_kernel_iff_lagrange {n : ℕ} {x v p r x' v' p' r' : BikeSpace n}
    (hz : ((x, v), (p, r)) ∈ bikeCotangentSet n) :
    (∀ δz ∈ LinearMap.ker (fderiv ℝ (bikeCotangentConstraint n) ((x, v), (p, r)) :
        BikePhase n →ₗ[ℝ] ℝ × ℝ),
      ⟪p + r, δz.2.1 + δz.2.2⟫ =
        ⟪x', δz.2.1⟫ + ⟪v', δz.2.2⟫ - ⟪p', δz.1.1⟫ - ⟪r', δz.1.2⟫) ↔
      ∃ lam mu : ℝ, ∀ δx δv δp δr : BikeSpace n,
        ⟪p + r, δp + δr⟫ =
          ⟪x', δp⟫ + ⟪v', δr⟫ - ⟪p', δx⟫ - ⟪r', δv⟫ +
            lam * ⟪v, δv⟫ + mu * (⟪r, δv⟫ + ⟪v, δr⟫) := by
  have hv : ‖v‖ = 1 := by nlinarith [norm_nonneg v, (mem_bikeCotangentSet_iff.mp hz).1]
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hrv : ⟪r, v⟫ = 0 := (mem_bikeCotangentSet_iff.mp hz).2
  refine ⟨fun hker ↦ ?_, fun ⟨lam, mu, h⟩ δz hker ↦ ?_⟩
  · let L : BikePhase n → ℝ := fun δz ↦
      ⟪p + r, δz.2.1 + δz.2.2⟫ - (⟪x', δz.2.1⟫ + ⟪v', δz.2.2⟫ - ⟪p', δz.1.1⟫ - ⟪r', δz.1.2⟫)
    refine ⟨L ((0, v), (0, 0)), L ((0, 0), (0, v)), fun δx δv δp δr ↦ ?_⟩
    let δz : BikePhase n := ((δx, δv), (δp, δr))
    let w : BikePhase n :=
      δz - ⟪v, δv⟫ • ((0, v), (0, 0)) - (⟪r, δv⟫ + ⟪v, δr⟫) • ((0, 0), (0, v))
    have hw_ker : w ∈ LinearMap.ker (fderiv ℝ (bikeCotangentConstraint n) ((x, v), (p, r)) :
        BikePhase n →ₗ[ℝ] ℝ × ℝ) := by
      rw [LinearMap.mem_ker]; change fderiv ℝ (bikeCotangentConstraint n) ((x, v), (p, r)) w = 0
      rw [fderiv_bikeCotangentConstraint_apply]; refine Prod.ext ?_ ?_ <;>
        (dsimp only [w, δz]; simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
          smul_zero, sub_zero, inner_sub_left, inner_sub_right, real_inner_smul_left,
          real_inner_smul_right, hrv, hvv, mul_zero, mul_one, real_inner_comm δr v,
          Prod.fst_zero, Prod.snd_zero]; ring)
    have hLlin : L w = L δz - ⟪v, δv⟫ * L ((0, v), (0, 0)) -
        (⟪r, δv⟫ + ⟪v, δr⟫) * L ((0, 0), (0, v)) := by
      dsimp only [L, w, δz]; simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
        smul_zero, sub_zero, add_zero, zero_add, inner_add_right, inner_sub_right,
        real_inner_smul_right, inner_zero_right]; ring
    linarith [hker w hw_ker]
  · rw [LinearMap.mem_ker] at hker
    change fderiv ℝ (bikeCotangentConstraint n) ((x, v), (p, r)) δz = (0, 0) at hker
    rw [fderiv_bikeCotangentConstraint_apply, Prod.ext_iff] at hker; dsimp only at hker
    obtain ⟨hk1, hk2⟩ := hker
    have h1 : ⟪v, δz.1.2⟫ = 0 := by linarith
    have h2 : ⟪r, δz.1.2⟫ + ⟪v, δz.2.2⟫ = 0 := by rwa [real_inner_comm v δz.2.2] at hk2
    simpa [h1, h2] using h δz.1.1 δz.1.2 δz.2.1 δz.2.2

/-- Characterization of `IsNormalBikeHamOn` on a `UniqueDiffOn` set `s` via the Lagrange
multiplier equation (`lm:ham1`). -/
theorem isNormalBikeHamOn_iff_lagrange {n : ℕ} {x v p r : ℝ → BikeSpace n} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) :
    IsNormalBikeHamOn x v p r s ↔
      ContDiffOn ℝ 1 x s ∧ ContDiffOn ℝ 1 v s ∧ ContDiffOn ℝ 1 p s ∧ ContDiffOn ℝ 1 r s ∧
        ∀ t ∈ s,
          ‖v t‖ = 1 ∧ ⟪r t, v t⟫ = 0 ∧ ⟪v t, derivWithin v s t⟫ = 0 ∧
          ⟪derivWithin v s t, r t⟫ + ⟪v t, derivWithin r s t⟫ = 0 ∧
          ∃ lam mu : ℝ, ∀ δx δv δp δr : BikeSpace n,
            ⟪p t + r t, δp + δr⟫ =
              ⟪derivWithin x s t, δp⟫ + ⟪derivWithin v s t, δr⟫ -
                ⟪derivWithin p s t, δx⟫ - ⟪derivWithin r s t, δv⟫ +
                lam * ⟪v t, δv⟫ + mu * (⟪r t, δv⟫ + ⟪v t, δr⟫) := by
  rw [isNormalBikeHamOn_iff]
  refine and_congr_right fun hx ↦ and_congr_right fun hv ↦
    and_congr_right fun hp ↦ and_congr_right fun hr ↦ forall₂_congr fun t ht ↦
    and_congr_right fun hvn ↦ and_congr_right fun hrv ↦ ⟨?_, ?_⟩
  · rintro ⟨hx', hv', hp', hr'⟩
    have ex := hx'.derivWithin (hs t ht); have ev := hv'.derivWithin (hs t ht)
    have hvv : ⟪v t, v t⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hvn, one_pow]
    have hvr : ⟪v t, r t⟫ = 0 := by rw [real_inner_comm]; exact hrv
    have htan1 : ⟪v t, derivWithin v s t⟫ = 0 := by
      rw [ev, inner_sub_right, inner_add_right, hvr, add_zero, real_inner_smul_right, hvv,
        mul_one, sub_self]
    have htan2 : ⟪derivWithin v s t, r t⟫ + ⟪v t, derivWithin r s t⟫ = 0 := by
      rw [ev, hr'.derivWithin (hs t ht), inner_sub_left, inner_add_left, real_inner_smul_left, hvr,
        mul_zero, sub_zero, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hvr, hvv,
        mul_zero, mul_one, zero_sub, real_inner_comm (r t) (p t), inner_add_right (r t) (r t)]; ring
    exact ⟨htan1, htan2, (ham_lagrange_iff hvn hrv ⟨htan1, htan2⟩).mpr
      ⟨ex, ev, hp'.derivWithin (hs t ht), hr'.derivWithin (hs t ht)⟩⟩
  · rintro ⟨htan1, htan2, hlag⟩
    obtain ⟨ex, ev, ep, er⟩ := (ham_lagrange_iff hvn hrv ⟨htan1, htan2⟩).mp hlag
    exact ⟨ex ▸ ((hx.differentiableOn one_ne_zero) t ht).hasDerivWithinAt,
      ev ▸ ((hv.differentiableOn one_ne_zero) t ht).hasDerivWithinAt,
      ep ▸ ((hp.differentiableOn one_ne_zero) t ht).hasDerivWithinAt,
      er ▸ ((hr.differentiableOn one_ne_zero) t ht).hasDerivWithinAt⟩

/-- Global characterization of `IsNormalBikeHam` via the Lagrange multiplier equations. -/
theorem isNormalBikeHam_iff_lagrange {n : ℕ} {x v p r : ℝ → BikeSpace n} :
    IsNormalBikeHam x v p r ↔
      ContDiff ℝ 1 x ∧ ContDiff ℝ 1 v ∧ ContDiff ℝ 1 p ∧ ContDiff ℝ 1 r ∧
        ∀ t : ℝ,
          ‖v t‖ = 1 ∧ ⟪r t, v t⟫ = 0 ∧ ⟪v t, deriv v t⟫ = 0 ∧
          ⟪deriv v t, r t⟫ + ⟪v t, deriv r t⟫ = 0 ∧
          ∃ lam mu : ℝ, ∀ δx δv δp δr : BikeSpace n,
            ⟪p t + r t, δp + δr⟫ =
              ⟪deriv x t, δp⟫ + ⟪deriv v t, δr⟫ - ⟪deriv p t, δx⟫ - ⟪deriv r t, δv⟫ +
                lam * ⟪v t, δv⟫ + mu * (⟪r t, δv⟫ + ⟪v t, δr⟫) := by
  rw [isNormalBikeHam_iff_on_univ, isNormalBikeHamOn_iff_lagrange uniqueDiffOn_univ]
  simp [contDiffOn_univ, derivWithin_univ]

private lemma normalBikeHam_const_p_speed {n : ℕ} {x v p r : ℝ → BikeSpace n}
    (h : IsNormalBikeHam x v p r) :
    (∀ t : ℝ, p t = p 0) ∧ (∀ t : ℝ, ‖p t + r t‖ = ‖p 0 + r 0‖) ∧
      (∀ t : ℝ, deriv x t = p t + r t) := by
  have h' := isNormalBikeHam_iff.mp h
  refine ⟨fun t ↦ is_const_of_deriv_eq_zero (h'.2.2.1.differentiable one_ne_zero)
      (fun s ↦ (h'.2.2.2.2 s).2.2.2.2.1.deriv) t 0, fun t ↦ ?_,
    fun t ↦ (h'.2.2.2.2 t).2.2.1.deriv⟩
  have hpr_sq : ‖p t + r t‖ ^ 2 = ‖p 0 + r 0‖ ^ 2 := is_const_of_deriv_eq_zero
      (((h'.2.2.1.add h'.2.2.2.1).differentiable one_ne_zero).norm_sq ℝ) (fun s ↦ by
    have hnorm := ((h'.2.2.2.2 s).2.2.2.2.1.add (h'.2.2.2.2 s).2.2.2.2.2).norm_sq.deriv
    dsimp only [Pi.add_apply] at hnorm
    rw [hnorm]; simp only [zero_add, inner_sub_right, real_inner_smul_right, inner_add_left,
      (h'.2.2.2.2 s).2.1, real_inner_comm (r s) (p s), real_inner_comm (p s) (v s),
      inner_add_right]; ring) t 0
  rw [← Real.sqrt_sq (norm_nonneg _), hpr_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Every solution of the normal Hamiltonian equations `IsNormalBikeHam` projects to a bicycle
path on `ℝ` with constant front-track speed `‖deriv x t‖ = ‖p 0 + r 0‖` (`lm:ham1`). -/
theorem isNormalBikeHam_implies_isBicyclePath {n : ℕ} {x v p r : ℝ → BikeSpace n}
    (h : IsNormalBikeHam x v p r) :
    let vS : ℝ → BikeSphere n := fun t ↦ ⟨v t, by
      rw [Metric.mem_sphere, dist_zero_right]; exact ((isNormalBikeHam_iff.mp h).2.2.2.2 t).1⟩
    IsBicyclePath x vS ∧ (∀ t : ℝ, ‖deriv x t‖ = ‖p 0 + r 0‖) ∧ (∀ t : ℝ, p t = p 0) := by
  have h' := isNormalBikeHam_iff.mp h
  obtain ⟨hp_const, hspeed, hdx⟩ := normalBikeHam_const_p_speed h
  refine ⟨isBicyclePath_iff.mpr ⟨h'.1, h'.2.1, fun t ↦ ?_⟩, fun t ↦ by rw [hdx t, hspeed t],
    hp_const⟩
  rw [hdx t, (h'.2.2.2.2 t).2.2.2.1.deriv, inner_add_left, real_inner_comm (p t) (v t),
    (h'.2.2.2.2 t).2.1, add_zero]

private lemma intervalIntegral_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : ∀ t ∈ Ioo a b, f t = g t) : (∫ t in a..b, f t) = ∫ t in a..b, g t := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
  symm; rw [← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]; symm
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo h

private lemma slice_e_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ a b t₀ : ℝ} (hδ : 0 < δ) (ht₀ : t₀ ∈ Icc a b) {G : ℝ × ℝ → E}
    (hG : ContDiffOn ℝ 1 G (Ioo (-δ) δ ×ˢ Icc a b)) :
    HasDerivAt (fun ε ↦ G (ε, t₀))
      (fderivWithin ℝ G (Ioo (-δ) δ ×ˢ Icc a b) (0, t₀) (1, 0)) 0 := by
  have hmaps : MapsTo (fun ε ↦ (ε, t₀)) (Ioo (-δ) δ) (Ioo (-δ) δ ×ˢ Icc a b) :=
    fun _ hε ↦ ⟨hε, ht₀⟩
  exact ((((hG.differentiableOn one_ne_zero) (0, t₀)
      ⟨⟨neg_lt_zero.mpr hδ, hδ⟩, ht₀⟩).hasFDerivWithinAt).comp_hasDerivWithinAt 0
    ((hasDerivWithinAt_id (0 : ℝ) (Ioo (-δ) δ)).prodMk
      (hasDerivWithinAt_const (0 : ℝ) (Ioo (-δ) δ) t₀)) hmaps).hasDerivAt
    (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ)

private lemma slice_t_hasDerivWithinAt {n : ℕ} {δ a b : ℝ} {G : ℝ × ℝ → BikeSpace n}
    (hG : ContDiffOn ℝ 2 G (Ioo (-δ) δ ×ˢ Icc a b)) {ε t : ℝ}
    (hε : ε ∈ Ioo (-δ) δ) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun s ↦ G (ε, s))
      (fderivWithin ℝ G (Ioo (-δ) δ ×ˢ Icc a b) (ε, t) (0, 1)) (Icc a b) t :=
  (((hG.differentiableOn two_ne_zero) (ε, t) ⟨hε, ht⟩).hasFDerivWithinAt).comp_hasDerivWithinAt t
    (HasDerivWithinAt.prodMk (hasDerivWithinAt_const t (Icc a b) ε)
      (hasDerivWithinAt_id t (Icc a b))) (fun _ hs ↦ ⟨hε, hs⟩)

private lemma mixed_partial_symm {n : ℕ} {δ a b : ℝ} (hδ : 0 < δ)
    {G : ℝ × ℝ → BikeSpace n} (hG : ContDiffOn ℝ 2 G (Ioo (-δ) δ ×ˢ Icc a b))
    {t : ℝ} (ht : t ∈ Ioo a b) :
    let U : Set (ℝ × ℝ) := Ioo (-δ) δ ×ˢ Icc a b
    let η : ℝ → BikeSpace n := fun s ↦ fderivWithin ℝ G U (0, s) (1, 0)
    let DG : ℝ × ℝ → BikeSpace n := fun q ↦ fderivWithin ℝ G U q (0, 1)
    HasDerivAt η (derivWithin η (Icc a b) t) t ∧
      HasDerivAt (fun e ↦ DG (e, t)) (derivWithin η (Icc a b) t) 0 := by
  intro U η DG
  have hU_nhds : ∀ {ε s}, ε ∈ Ioo (-δ) δ → s ∈ Ioo a b → U ∈ 𝓝 (ε, s) := fun hε hs ↦
    Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hε, hs⟩)
      (Set.prod_mono Subset.rfl Ioo_subset_Icc_self)
  have hG_cd : ContDiffAt ℝ 2 G (0, t) :=
    (hG (0, t) ⟨⟨neg_lt_zero.mpr hδ, hδ⟩, Ioo_subset_Icc_self ht⟩).contDiffAt
      (hU_nhds ⟨neg_lt_zero.mpr hδ, hδ⟩ ht)
  have hsym := hG_cd.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])
  have hdiff_f := (hG_cd.fderiv_right (m := 1) (by rw [one_add_one_eq_two])).differentiableAt
    one_ne_zero
  have h1 := ((hdiff_f.hasFDerivAt.comp t ((hasFDerivAt_const (0 : ℝ) t).prodMk
    (hasFDerivAt_id t))).hasDerivAt).clm_apply (hasDerivAt_const t (1, 0))
  have h2 := ((hdiff_f.hasFDerivAt.comp (0 : ℝ) ((hasFDerivAt_id (0 : ℝ)).prodMk
    (hasFDerivAt_const t (0 : ℝ)))).hasDerivAt).clm_apply (hasDerivAt_const (0 : ℝ) (0, 1))
  have hη_at : HasDerivAt η (fderiv ℝ (fderiv ℝ G) (0, t) (0, 1) (1, 0)) t := by
    refine (h1.congr_deriv (by simp)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ ?_)
    dsimp only [η]; rw [fderivWithin_of_mem_nhds (hU_nhds ⟨neg_lt_zero.mpr hδ, hδ⟩ hs)]; rfl
  have hderiv_eq : derivWithin η (Icc a b) t = fderiv ℝ (fderiv ℝ G) (0, t) (0, 1) (1, 0) := by
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2), hη_at.deriv]
  refine ⟨hderiv_eq ▸ hη_at, ?_⟩
  rw [hderiv_eq, ← hsym (1, 0) (0, 1)]
  refine (h2.congr_deriv (by simp)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ) fun e he ↦ ?_)
  dsimp only [DG]; rw [fderivWithin_of_mem_nhds (hU_nhds he ht)]; rfl

private lemma exists_pos_nbhd_ne_zero {n : ℕ} {δ a b : ℝ} (hδ : 0 < δ) (hab : a < b)
    {DX : ℝ × ℝ → BikeSpace n} (hDX_cd : ContDiffOn ℝ 1 DX (Ioo (-δ) δ ×ˢ Icc a b))
    (hDX0_ne : ∀ t ∈ Icc a b, DX (0, t) ≠ 0) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ δ ∧ ∀ ε ∈ Ioo (-δ₁) δ₁, ∀ s ∈ Icc a b, DX (ε, s) ≠ 0 := by
  have hpos : ∀ t : Icc a b, ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε s, |ε| < ρ → s ∈ Metric.ball (t : ℝ) ρ →
      s ∈ Icc a b → ε ∈ Ioo (-δ) δ → DX (ε, s) ≠ 0 := fun ⟨t, ht⟩ ↦ by
    obtain ⟨ρ, hρpos, hρ⟩ := Metric.continuousWithinAt_iff.mp
      (hDX_cd.continuousOn.norm (0, t) ⟨⟨neg_lt_zero.mpr hδ, hδ⟩, ht⟩)
      (‖DX (0, t)‖ / 2) (half_pos (norm_pos_iff.mpr (hDX0_ne t ht)))
    refine ⟨ρ, hρpos, fun ε s hε hs hsI hεU ↦ ?_⟩
    have hlt := hρ (x := (ε, s)) ⟨hεU, hsI⟩ (by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [Real.dist_eq] using hε, Metric.mem_ball.mp hs⟩)
    rw [Real.dist_eq] at hlt
    exact norm_ne_zero_iff.mp
      (by linarith [(abs_lt.mp hlt).1, norm_pos_iff.mpr (hDX0_ne t ht)] : 0 < ‖DX (ε, s)‖).ne'
  choose ρ hρpos hρ using hpos
  obtain ⟨Fset, hFcov⟩ := isCompact_Icc.elim_finite_subcover
    (fun i : Icc a b ↦ Metric.ball (i : ℝ) (ρ i)) (fun _ ↦ Metric.isOpen_ball)
    (fun t ht ↦ Set.mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (hρpos ⟨t, ht⟩)⟩)
  have hFne : Fset.Nonempty := by
    obtain ⟨i, hiF, _⟩ := Set.mem_iUnion₂.mp (hFcov ⟨le_rfl, hab.le⟩); exact ⟨i, hiF⟩
  refine ⟨min δ (Fset.inf' hFne ρ), lt_min hδ ((Finset.lt_inf'_iff hFne).mpr fun i _ ↦ hρpos i),
    min_le_left _ _, fun ε hε s hs ↦ ?_⟩
  obtain ⟨i, hiF, hsi⟩ := Set.mem_iUnion₂.mp (hFcov hs)
  have hle : min δ (Fset.inf' hFne ρ) ≤ ρ i := (min_le_right _ _).trans (Finset.inf'_le ρ hiF)
  exact hρ i ε s (abs_lt.mpr ⟨lt_of_le_of_lt (neg_le_neg hle) hε.1, lt_of_lt_of_le hε.2 hle⟩)
    hsi hs ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hε.1,
      lt_of_lt_of_le hε.2 (min_le_left _ _)⟩

/-- Every normal Hamiltonian solution with nonzero speed `p 0 + r 0 ≠ 0` is critical for
`frontLength` on every interval `[a, b]` (`a < b`, `lm:ham1`). -/
theorem isNormalBikeHam_isCriticalBicyclePathOn {n : ℕ} {x v p r : ℝ → BikeSpace n}
    (h : IsNormalBikeHam x v p r) (hne : p 0 + r 0 ≠ 0) {a b : ℝ} (hab : a < b) :
    IsCriticalBicyclePathOn x (fun t ↦ ⟨v t, Metric.mem_sphere.mpr (by
      rw [dist_zero_right]; exact ((isNormalBikeHam_iff.mp h).2.2.2.2 t).1)⟩) a b := by
  have h' := isNormalBikeHam_iff.mp h
  obtain ⟨_, hspeed, hdx⟩ := normalBikeHam_const_p_speed h
  rw [isCriticalBicyclePathOn_def]; intro δ hδ X V hX hV h0 hpath hend
  let U : Set (ℝ × ℝ) := Ioo (-δ) δ ×ˢ Icc a b
  have hU : UniqueDiffOn ℝ U := isOpen_Ioo.uniqueDiffOn.prod (uniqueDiffOn_Icc hab)
  let F : ℝ × ℝ → BikeSpace n := fun q ↦ X q.1 q.2
  let FV : ℝ × ℝ → BikeSpace n := fun q ↦ (V q.1 q.2 : BikeSpace n)
  let DX : ℝ × ℝ → BikeSpace n := fun q ↦ fderivWithin ℝ F U q (0, 1)
  let η : ℝ → BikeSpace n := fun t ↦ fderivWithin ℝ F U (0, t) (1, 0)
  let w : ℝ → BikeSpace n := fun t ↦ fderivWithin ℝ FV U (0, t) (1, 0)
  have hDX_cd : ContDiffOn ℝ 1 DX U := (hX.fderivWithin hU le_rfl).clm_apply contDiffOn_const
  have hη_cd : ContDiffOn ℝ 1 η (Icc a b) :=
    ((hX.fderivWithin hU le_rfl).comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun t ht ↦ ⟨⟨neg_lt_zero.mpr hδ, hδ⟩, ht⟩)).clm_apply contDiffOn_const
  have hw_cd : ContDiffOn ℝ 1 w (Icc a b) :=
    ((hV.fderivWithin hU le_rfl).comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun t ht ↦ ⟨⟨neg_lt_zero.mpr hδ, hδ⟩, ht⟩)).clm_apply contDiffOn_const
  have hDX0 : ∀ t ∈ Icc a b, DX (0, t) = p t + r t := fun t ht ↦ by
    have h1 := (slice_t_hasDerivWithinAt hX ⟨neg_lt_zero.mpr hδ, hδ⟩ ht).derivWithin
      (uniqueDiffOn_Icc hab t ht)
    have h2 : HasDerivWithinAt (X 0) (p t + r t) (Icc a b) t :=
      (h'.2.2.2.2 t).2.2.1.hasDerivWithinAt.congr (fun s hs ↦ (h0 s hs).1) (h0 t ht).1
    change (fderivWithin ℝ F U (0, t)) (0, 1) = p t + r t
    rw [← h1, h2.derivWithin (uniqueDiffOn_Icc hab t ht)]
  obtain ⟨δ₁, hδ₁, hδ₁_le, hDX_ne⟩ := exists_pos_nbhd_ne_zero hδ hab hDX_cd (fun t ht ↦ by
    rw [hDX0 t ht]; exact norm_ne_zero_iff.mp (by rw [hspeed t]; exact norm_ne_zero_iff.mpr hne))
  have hcd_norm : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ ‖DX q‖) (Ioo (-δ₁) δ₁ ×ˢ Icc a b) :=
    (hDX_cd.mono (Set.prod_mono (Ioo_subset_Ioo (neg_le_neg hδ₁_le) hδ₁_le) Subset.rfl)).norm ℝ
      fun q hq ↦ hDX_ne q.1 hq.1 q.2 hq.2
  have hderiv_front : HasDerivAt (fun ε ↦ frontLength (X ε) a b)
      ((∫ t in a..b, fderiv ℝ (fun e ↦ ‖DX (e, t)‖) 0) 1) 0 :=
    (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
      (f := fun ε t ↦ ‖DX (ε, t)‖) (Ioo_mem_nhds (neg_lt_zero.mpr hδ₁) hδ₁)
      (uIcc_of_le hab.le ▸ hcd_norm)).hasDerivAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ) fun ε hε ↦ by
          dsimp only; rw [frontLength_def]; exact intervalIntegral_congr_Ioo hab.le fun t ht ↦ by
            rw [((slice_t_hasDerivWithinAt hX hε (Ioo_subset_Icc_self ht)).hasDerivAt
              (Icc_mem_nhds ht.1 ht.2)).deriv])
  have h_int_apply : ((∫ t in a..b, fderiv ℝ (fun e ↦ ‖DX (e, t)‖) 0) 1) =
      ∫ t in a..b, deriv (fun e ↦ ‖DX (e, t)‖) 0 := by
    let G : ℝ → ℝ := fun t ↦
      fderivWithin ℝ (fun q : ℝ × ℝ ↦ ‖DX q‖) (Ioo (-δ₁) δ₁ ×ˢ Icc a b) (0, t) (1, 0)
    have hG_cont : ContinuousOn G (Icc a b) :=
      ((hcd_norm.fderivWithin (isOpen_Ioo.uniqueDiffOn.prod (uniqueDiffOn_Icc hab))
        (by simp : (0 : ℕ∞ω) + 1 ≤ 1)).continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht ↦ ⟨⟨neg_lt_zero.mpr hδ₁, hδ₁⟩, ht⟩)).clm_apply continuousOn_const
    have hint_f : IntervalIntegrable (fun t ↦ fderiv ℝ (fun e ↦ ‖DX (e, t)‖) 0) volume a b := by
      refine (ContinuousOn.intervalIntegrable (a := a) (b := b) (uIcc_of_le hab.le ▸
        (hG_cont.smul continuousOn_const : ContinuousOn
          (fun t ↦ G t • ContinuousLinearMap.id ℝ ℝ) (Icc a b)))).congr fun t ht ↦ ?_
      rw [uIoc_of_le hab.le] at ht
      change G t • ContinuousLinearMap.id ℝ ℝ = fderiv ℝ (fun e ↦ ‖DX (e, t)‖) 0
      dsimp only [G]
      rw [← (slice_e_hasDerivAt hδ₁ (Set.Ioc_subset_Icc_self ht) hcd_norm).deriv,
        ← toSpanSingleton_deriv]
      ext; simp
    rw [ContinuousLinearMap.intervalIntegral_apply hint_f 1]; rfl
  rw [h_int_apply] at hderiv_front
  have hconst_zero : ∀ {G : ℝ × ℝ → BikeSpace n} {t₀ : ℝ} {c : BikeSpace n}, t₀ ∈ Icc a b →
      ContDiffOn ℝ 2 G U → (∀ ε ∈ Ioo (-δ) δ, G (ε, t₀) = c) →
      fderivWithin ℝ G U (0, t₀) (1, 0) = 0 := fun {G t₀ c} ht₀ hG hc ↦
    (slice_e_hasDerivAt hδ ht₀ (hG.of_le one_le_two)).unique
      ((hasDerivAt_const 0 c).congr_of_eventuallyEq (Filter.eventually_of_mem
        (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ) fun ε hε ↦ hc ε hε))
  have hηa : η a = 0 := hconst_zero ⟨le_rfl, hab.le⟩ hX fun ε hε ↦ (hend ε hε).1
  have hηb : η b = 0 := hconst_zero ⟨hab.le, le_rfl⟩ hX fun ε hε ↦ (hend ε hε).2.1
  have hwa : w a = 0 :=
    hconst_zero ⟨le_rfl, hab.le⟩ hV fun ε hε ↦ by dsimp [FV]; rw [(hend ε hε).2.2.1]
  have hwb : w b = 0 :=
    hconst_zero ⟨hab.le, le_rfl⟩ hV fun ε hε ↦ by dsimp [FV]; rw [(hend ε hε).2.2.2]
  have hw_ortho : ∀ t ∈ Icc a b, ⟪v t, w t⟫ = 0 := fun t ht ↦ by
    have hsq0 : HasDerivAt (fun ε ↦ ‖FV (ε, t)‖ ^ 2) 0 0 :=
      (hasDerivAt_const 0 (1 : ℝ)).congr_of_eventuallyEq (Filter.eventually_of_mem
        (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ) fun _ _ ↦ by simp [FV])
    have h0' := (slice_e_hasDerivAt hδ ht (hV.of_le one_le_two)).norm_sq.unique hsq0
    have hFV0 : (V 0 t : BikeSpace n) = v t := congrArg Subtype.val (h0 t ht).2
    dsimp only [FV] at h0'; rw [hFV0] at h0'; change 2 * ⟪v t, w t⟫ = 0 at h0'; linarith
  let η' : ℝ → BikeSpace n := fun t ↦ derivWithin η (Icc a b) t
  let w' : ℝ → BikeSpace n := fun t ↦ derivWithin w (Icc a b) t
  have h_integrand : ∀ t ∈ Ioo a b,
      deriv (fun e ↦ ‖DX (e, t)‖) 0 = ⟪deriv x t, η' t⟫ / ‖p 0 + r 0‖ ∧
        HasDerivAt (fun s ↦ ⟪r s, w s⟫ + ⟪p s, η s⟫) ⟪deriv x t, η' t⟫ t := by
    intro t ht; have htI := Ioo_subset_Icc_self ht
    obtain ⟨hη_at, hDX_at⟩ := mixed_partial_symm hδ hX ht
    obtain ⟨hw_at, hDV_at⟩ := mixed_partial_symm hδ hV ht
    have hFV0_t : FV (0, t) = v t := by dsimp [FV]; exact congrArg Subtype.val (h0 t htI).2
    have hnorm_d : HasDerivAt (fun e ↦ ‖DX (e, t)‖) (⟪DX (0, t), η' t⟫ / ‖DX (0, t)‖) 0 := by
      have hpos : 0 < ‖DX (0, t)‖ := by rw [hDX0 t htI, hspeed t]; exact norm_pos_iff.mpr hne
      have hsqrt : HasDerivAt (fun e ↦ Real.sqrt (‖DX (e, t)‖ ^ 2))
          ((1 / (2 * Real.sqrt (‖DX (0, t)‖ ^ 2))) * (2 * ⟪DX (0, t), η' t⟫)) 0 :=
        (Real.hasDerivAt_sqrt (pow_ne_zero 2 hpos.ne')).comp 0 hDX_at.norm_sq
      refine (hsqrt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun e ↦
        (Real.sqrt_sq (norm_nonneg _)).symm)).congr_deriv ?_
      dsimp only [DX, η', F] at hpos ⊢; rw [Real.sqrt_sq hpos.le]; field_simp [hpos.ne']
    have hFV_e := slice_e_hasDerivAt hδ htI (hV.of_le one_le_two)
    have hw'_eq : w' t = η' t - ((⟪DX (0, t), w t⟫ + ⟪η' t, FV (0, t)⟫) • FV (0, t) +
        ⟪DX (0, t), FV (0, t)⟫ • w t) := by
      have hsub := hDX_at.sub ((hDX_at.inner ℝ hFV_e).smul hFV_e)
      refine hDV_at.unique ((hsub.congr_deriv ?_).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ) fun e he ↦ ?_))
      · dsimp only [w', η', DX, FV, F, w]; rw [add_comm (⟪_, _⟫ • _)]
      · have h1 := (slice_t_hasDerivWithinAt hV he htI).derivWithin (uniqueDiffOn_Icc hab t htI)
        have h2 := (slice_t_hasDerivWithinAt hX he htI).derivWithin (uniqueDiffOn_Icc hab t htI)
        dsimp only [F, FV] at h1 h2
        change fderivWithin ℝ FV U (e, t) (0, 1) = fderivWithin ℝ F U (e, t) (0, 1) -
          ⟪fderivWithin ℝ F U (e, t) (0, 1), (V e t : BikeSpace n)⟫ • (V e t : BikeSpace n)
        rw [← h1, ← h2]; exact (isBicyclePathOn_iff.mp (hpath e he)).2.2 t htI
    have hrv_t := (h'.2.2.2.2 t).2.1
    have hDxv : ⟪DX (0, t), FV (0, t)⟫ = ⟪v t, p t⟫ := by
      rw [hDX0 t htI, hFV0_t, inner_add_left, real_inner_comm (p t) (v t), hrv_t, add_zero]
    have halg : (⟪r t, w' t⟫ + ⟪⟪v t, p t⟫ • r t - ⟪r t, r t + p t⟫ • v t, w t⟫) +
        (⟪p t, η' t⟫ + ⟪0, η t⟫) = ⟪deriv x t, η' t⟫ := by
      rw [hw'_eq, hDxv, hFV0_t, inner_sub_right, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, hrv_t, mul_zero, zero_add, inner_sub_left, real_inner_smul_left,
        real_inner_smul_left, hw_ortho t htI, mul_zero, sub_zero, inner_zero_left, add_zero,
        hdx t, inner_add_left]; ring
    exact ⟨by rw [hnorm_d.deriv, hDX0 t htI, hspeed t, hdx t],
      halg ▸ (((h'.2.2.2.2 t).2.2.2.2.2.inner ℝ hw_at).add
        ((h'.2.2.2.2 t).2.2.2.2.1.inner ℝ hη_at))⟩
  have hftc : ∫ t in a..b, ⟪deriv x t, η' t⟫ / ‖p 0 + r 0‖ = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
      (continuousOn_const.mul ((h'.2.2.2.1.continuous.continuousOn.inner hw_cd.continuousOn).add
        (h'.2.2.1.continuous.continuousOn.inner hη_cd.continuousOn)))
      (fun t ht ↦ ((h_integrand t ht).2.const_mul (‖p 0 + r 0‖)⁻¹).congr_deriv
        (by rw [div_eq_inv_mul]))
      (ContinuousOn.intervalIntegrable (uIcc_of_le hab.le ▸
        (((show Continuous (deriv x) from (funext hdx).symm ▸
            (h'.2.2.1.continuous.add h'.2.2.2.1.continuous)).continuousOn.inner
          (hη_cd.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl)).div_const _)))]
    simp [hηa, hηb, hwa, hwb]
  rw [intervalIntegral_congr_Ioo hab.le fun t ht ↦ (h_integrand t ht).1, hftc] at hderiv_front
  exact hderiv_front

/-- Every normal Hamiltonian solution with nonzero speed `p 0 + r 0 ≠ 0` defines a `C²`
bicycle geodesic (`IsBicycleGeodesic`, `lm:ham1`). -/
theorem isNormalBikeHam_isBicycleGeodesic {n : ℕ} {x v p r : ℝ → BikeSpace n}
    (h : IsNormalBikeHam x v p r) (hne : p 0 + r 0 ≠ 0) :
    IsBicycleGeodesic x (fun t ↦ ⟨v t, Metric.mem_sphere.mpr (by
      rw [dist_zero_right]; exact ((isNormalBikeHam_iff.mp h).2.2.2.2 t).1)⟩) := by
  have h' := isNormalBikeHam_iff.mp h
  obtain ⟨hpath, hspeed, _⟩ := isNormalBikeHam_implies_isBicyclePath h
  have hcd2 : ∀ {f g : ℝ → BikeSpace n}, ContDiff ℝ 1 f → (∀ t, HasDerivAt f (g t) t) →
      ContDiff ℝ 1 g → ContDiff ℝ 2 f := fun {f g} hf hd hg ↦ by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨hf.differentiable one_ne_zero, fun hω ↦ by simp at hω, ?_⟩
    rw [show deriv f = g from funext fun t ↦ (hd t).deriv]; exact hg
  refine isBicycleGeodesic_iff.mpr ⟨hcd2 h'.1 (fun t ↦ (h'.2.2.2.2 t).2.2.1)
      (h'.2.2.1.add h'.2.2.2.1),
    hcd2 h'.2.1 (fun t ↦ (h'.2.2.2.2 t).2.2.2.1)
      ((h'.2.2.1.add h'.2.2.2.1).sub ((h'.2.1.inner ℝ h'.2.2.1).smul h'.2.1)),
    hpath, fun t ↦ by rw [← norm_ne_zero_iff, hspeed t]; exact norm_ne_zero_iff.mpr hne,
    fun a b hab ↦ isNormalBikeHam_isCriticalBicyclePathOn h hne hab⟩

/-! ### 5. Conserved trivector `p ∧ v ∧ x'` (`lemma:p`) -/

private lemma alternating3_basis_expand {n : ℕ} (Φ : (BikeSpace n) [⋀^Fin 3]→ₗ[ℝ] ℝ)
    (a b c : BikeSpace n) :
    Φ ![a, b, c] = ∑ σ : Fin 3 → Fin n,
      (a (σ 0) * b (σ 1) * c (σ 2)) *
        Φ (fun m : Fin 3 ↦ EuclideanSpace.basisFun (Fin n) ℝ (σ m)) := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have hvec : ![a, b, c] = fun m : Fin 3 ↦ ∑ i : Fin n, (![a, b, c] m i) • e i := by
    ext m k; exact congrArg (fun z : BikeSpace n ↦ z k) (by
      simpa [e, EuclideanSpace.basisFun_repr] using (e.sum_repr (![a, b, c] m)).symm)
  conv_lhs => rw [hvec]
  change Φ.toMultilinearMap (fun m : Fin 3 ↦ ∑ i : Fin n, (![a, b, c] m i) • e i) = _
  rw [Φ.toMultilinearMap.map_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  dsimp only [e]; change Φ _ = _
  rw [Φ.map_smul_univ (fun m ↦ ![a, b, c] m (σ m))
    (fun m ↦ EuclideanSpace.basisFun (Fin n) ℝ (σ m)), Fin.prod_univ_three, smul_eq_mul]; rfl

/-- Along any normal Hamiltonian solution, `Φ ![p t, v t, deriv x t]` has derivative `0`
and is constant for every alternating trilinear form `Φ` (`lemma:p`). -/
theorem trivector_const_along_normalHam {n : ℕ} {x v p r : ℝ → BikeSpace n}
    (h : IsNormalBikeHam x v p r) (Φ : (BikeSpace n) [⋀^Fin 3]→ₗ[ℝ] ℝ) :
    (∀ t : ℝ, HasDerivAt (fun s ↦ Φ ![p s, v s, deriv x s]) 0 t) ∧
      (∀ t : ℝ, Φ ![p t, v t, deriv x t] = Φ ![p 0, v 0, deriv x 0]) := by
  have h' := isNormalBikeHam_iff.mp h
  have hdx : ∀ t : ℝ, deriv x t = p t + r t := fun t ↦ (h'.2.2.2.2 t).2.2.1.deriv
  have h_eq : ∀ s : ℝ, Φ ![p s, v s, deriv x s] = Φ ![p s, v s, r s] := fun s ↦ by
    rw [hdx s, show ![p s, v s, p s + r s] = Function.update ![p s, v s, p s + r s] 2 (p s + r s)
      from by ext i; fin_cases i <;> rfl]
    rw [Φ.map_update_add, Φ.map_eq_zero_of_eq _ (by simp) (by decide : (0 : Fin 3) ≠ 2), zero_add]
    congr 1; ext i; fin_cases i <;> rfl
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s ↦ Φ ![p s, v s, r s]) 0 t := fun t ↦ by
    let c (σ : Fin 3 → Fin n) : ℝ := Φ (fun m ↦ EuclideanSpace.basisFun (Fin n) ℝ (σ m))
    rw [show (fun s ↦ Φ ![p s, v s, r s]) =
        fun s ↦ ∑ σ : Fin 3 → Fin n, (p s (σ 0) * v s (σ 1) * r s (σ 2)) * c σ from
      funext fun s ↦ alternating3_basis_expand Φ (p s) (v s) (r s)]
    let v't := p t + r t - ⟪v t, p t⟫ • v t
    let r't := ⟪v t, p t⟫ • r t - ⟪r t, r t + p t⟫ • v t
    let S : ℝ := ∑ σ : Fin 3 → Fin n,
      (((0 * v t (σ 1) + p t (σ 0) * v't (σ 1)) * r t (σ 2) +
        (p t (σ 0) * v t (σ 1)) * r't (σ 2)) * c σ)
    have hsum : HasDerivAt
        (fun s ↦ ∑ σ : Fin 3 → Fin n, (p s (σ 0) * v s (σ 1) * r s (σ 2)) * c σ) S t := by
      have hsum' : HasDerivAt
          (∑ σ : Fin 3 → Fin n, fun s ↦ (p s (σ 0) * v s (σ 1) * r s (σ 2)) * c σ) S t :=
        HasDerivAt.sum fun σ _ ↦ by
          have hpσ : HasDerivAt (fun s ↦ p s (σ 0)) 0 t := by
            simpa [EuclideanSpace.inner_single_right] using (h'.2.2.2.2 t).2.2.2.2.1.inner ℝ
              (hasDerivAt_const t (EuclideanSpace.basisFun (Fin n) ℝ (σ 0)))
          have hvσ : HasDerivAt (fun s ↦ v s (σ 1)) (v't (σ 1)) t := by
            simpa [v't, EuclideanSpace.inner_single_right] using (h'.2.2.2.2 t).2.2.2.1.inner ℝ
              (hasDerivAt_const t (EuclideanSpace.basisFun (Fin n) ℝ (σ 1)))
          have hrσ : HasDerivAt (fun s ↦ r s (σ 2)) (r't (σ 2)) t := by
            simpa [r't, EuclideanSpace.inner_single_right] using (h'.2.2.2.2 t).2.2.2.2.2.inner ℝ
              (hasDerivAt_const t (EuclideanSpace.basisFun (Fin n) ℝ (σ 2)))
          exact ((hpσ.mul hvσ).mul hrσ).mul_const (c σ)
      exact hsum'.congr_of_eventuallyEq <| .of_forall fun s ↦ by simp [Finset.sum_apply]
    have hsum0 : S = 0 := by
      rw [show S = Φ ![p t, v't, r t] + Φ ![p t, v t, r't] from by
        dsimp only [S]; rw [alternating3_basis_expand, alternating3_basis_expand,
          ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      have hterm1 : Φ ![p t, v't, r t] = -⟪v t, p t⟫ * Φ ![p t, v t, r t] := by
        rw [show ![p t, v't, r t] = Function.update ![p t, v't, r t] 1
            ((p t + r t) + (-(⟪v t, p t⟫)) • v t) from by
          ext i; fin_cases i <;> simp [v't, sub_eq_add_neg, neg_smul],
          Φ.map_update_add, Φ.map_update_smul, smul_eq_mul,
          show Function.update ![p t, v't, r t] 1 (p t + r t) =
            Function.update ![p t, p t, r t] 1 (p t + r t) by ext i; fin_cases i <;> simp,
          Φ.map_update_add, Φ.map_eq_zero_of_eq _ (by simp) (by decide : (0 : Fin 3) ≠ 1),
          Φ.map_eq_zero_of_eq _ (by simp) (by decide : (1 : Fin 3) ≠ 2), add_zero, zero_add,
          show Function.update ![p t, v't, r t] 1 (v t) = ![p t, v t, r t] by
            ext i; fin_cases i <;> simp]
      have hterm2 : Φ ![p t, v t, r't] = ⟪v t, p t⟫ * Φ ![p t, v t, r t] := by
        rw [show ![p t, v t, r't] = Function.update ![p t, v t, r't] 2
            (⟪v t, p t⟫ • r t + (-(⟪r t, r t + p t⟫)) • v t) from by
          ext i; fin_cases i <;> simp [r't, sub_eq_add_neg, neg_smul],
          Φ.map_update_add, Φ.map_update_smul, Φ.map_update_smul, smul_eq_mul, smul_eq_mul,
          Φ.map_eq_zero_of_eq (v := Function.update ![p t, v t, r't] 2 (v t))
            (i := 1) (j := 2) (by simp) (by decide), mul_zero, add_zero,
          show Function.update ![p t, v t, r't] 2 (r t) = ![p t, v t, r t] by
            ext i; fin_cases i <;> simp]
      rw [hterm1, hterm2]; ring
    rwa [hsum0] at hsum
  have hd : ∀ t : ℝ, HasDerivAt (fun s ↦ Φ ![p s, v s, deriv x s]) 0 t :=
    fun t ↦ (hderiv t).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ h_eq s)
  exact ⟨hd, fun t ↦ is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv) t 0⟩

/-- Exterior algebra formulation of `trivector_const_along_normalHam`:
`p(t) ∧ v(t) ∧ x'(t)` is constant in `ExteriorAlgebra ℝ (BikeSpace n)` (`lemma:p`). -/
theorem exteriorTrivector_const_along_normalHam {n : ℕ} {x v p r : ℝ → BikeSpace n}
    (h : IsNormalBikeHam x v p r) (t : ℝ) :
    ExteriorAlgebra.ι ℝ (p t) * ExteriorAlgebra.ι ℝ (v t) * ExteriorAlgebra.ι ℝ (deriv x t) =
      ExteriorAlgebra.ι ℝ (p 0) * ExteriorAlgebra.ι ℝ (v 0) * ExteriorAlgebra.ι ℝ (deriv x 0) := by
  have hmul : ∀ a b c : BikeSpace n,
      ExteriorAlgebra.ι ℝ a * ExteriorAlgebra.ι ℝ b * ExteriorAlgebra.ι ℝ c =
        ExteriorAlgebra.ιMulti ℝ 3 ![a, b, c] := fun a b c ↦ by
    rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply,
      ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one, mul_assoc]; rfl
  rw [hmul, hmul, ← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro φ; rw [map_sub, sub_eq_zero]
  exact (trivector_const_along_normalHam h (φ.compAlternatingMap (ExteriorAlgebra.ιMulti ℝ 3))).2 t

/-! ### 6. Three-dimensional reduction (`cor:3d`) and reflection symmetry -/

/-- Along any normal Hamiltonian solution, `x(t) - x(0)`, `v(t)`, `r(t)`, `p(t)`, `x'(t)`,
and the back track `y(t) - x(0)` lie in the linear subspace `span {x'(0), v(0), p(0)}` of
dimension at most `3` (`cor:3d`). -/
theorem mem_affineSpan_of_isNormalBikeHam {n : ℕ} {x v p r : ℝ → BikeSpace n}
    (h : IsNormalBikeHam x v p r) :
    let W := Submodule.span ℝ ({deriv x 0, v 0, p 0} : Set (BikeSpace n))
    Module.finrank ℝ W ≤ 3 ∧
      ∀ t : ℝ,
        v t ∈ W ∧ r t ∈ W ∧ p t ∈ W ∧ deriv x t ∈ W ∧
          x t - x 0 ∈ W ∧ (x t - v t) - x 0 ∈ W := by
  intro W
  have h' := isNormalBikeHam_iff.mp h
  obtain ⟨hp_const, hspeed, hdx⟩ := normalBikeHam_const_p_speed h
  have hfin : Module.finrank ℝ W ≤ 3 := (finrank_span_le_card _).trans <| by
    simp only [Set.toFinset_insert, Set.toFinset_singleton]
    exact (Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton])))
  have h_ortho_vr : ∀ u ∈ Wᗮ, ∀ t : ℝ, ⟪u, v t⟫ = 0 ∧ ⟪u, r t⟫ = 0 := fun u hu t ↦ by
    have hu_mem : ∀ w ∈ ({deriv x 0, v 0, p 0} : Set (BikeSpace n)), ⟪u, w⟫ = 0 := fun w hw ↦
      real_inner_comm w u ▸ (Submodule.mem_orthogonal W u).mp hu w (Submodule.subset_span hw)
    have hu_dx0 := hu_mem (deriv x 0) (by simp)
    have hu_v0 := hu_mem (v 0) (by simp); have hu_p0 := hu_mem (p 0) (by simp)
    have hu_p : ∀ s : ℝ, ⟪u, p s⟫ = 0 := fun s ↦ by rw [hp_const s, hu_p0]
    have hu_r0 : ⟪u, r 0⟫ = 0 := by
      rw [show r 0 = deriv x 0 - p 0 by rw [hdx 0]; abel, inner_sub_right, hu_dx0, hu_p0, sub_zero]
    let E : ℝ → ℝ := fun s ↦ ⟪u, v s⟫ ^ 2 + ⟪u, r s⟫ ^ 2
    let M : ℝ := ‖p 0 + r 0‖ + ‖p 0‖; let K : ℝ := 1 + 2 * ‖p 0‖ + M * ‖p 0 + r 0‖
    have hE_deriv : ∀ s : ℝ, HasDerivAt E
        (2 * ⟪u, v s⟫ * (⟪u, r s⟫ - ⟪v s, p s⟫ * ⟪u, v s⟫) +
          2 * ⟪u, r s⟫ * (⟪v s, p s⟫ * ⟪u, r s⟫ - ⟪r s, r s + p s⟫ * ⟪u, v s⟫)) s := fun s ↦ by
      have huv : HasDerivAt (fun τ ↦ ⟪u, v τ⟫) (⟪u, r s⟫ - ⟪v s, p s⟫ * ⟪u, v s⟫) s := by
        simpa [inner_sub_right, inner_add_right, hu_p s, real_inner_smul_right] using
          (hasDerivAt_const s u).inner ℝ (h'.2.2.2.2 s).2.2.2.1
      have hur : HasDerivAt (fun τ ↦ ⟪u, r τ⟫)
          (⟪v s, p s⟫ * ⟪u, r s⟫ - ⟪r s, r s + p s⟫ * ⟪u, v s⟫) s := by
        simpa [inner_sub_right, real_inner_smul_right] using
          (hasDerivAt_const s u).inner ℝ (h'.2.2.2.2 s).2.2.2.2.2
      exact ((huv.pow 2).congr_deriv (by ring)).add ((hur.pow 2).congr_deriv (by ring))
    have hE_bound : ∀ s : ℝ,
        ‖2 * ⟪u, v s⟫ * (⟪u, r s⟫ - ⟪v s, p s⟫ * ⟪u, v s⟫) +
          2 * ⟪u, r s⟫ * (⟪v s, p s⟫ * ⟪u, r s⟫ - ⟪r s, r s + p s⟫ * ⟪u, v s⟫)‖ ≤
          K * ‖E s‖ := fun s ↦ by
      have hvp : |⟪v s, p s⟫| ≤ ‖p 0‖ :=
        (abs_real_inner_le_norm _ _).trans_eq (by rw [(h'.2.2.2.2 s).1, one_mul, hp_const s])
      have hrrp : |⟪r s, r s + p s⟫| ≤ M * ‖p 0 + r 0‖ := by
        refine (abs_real_inner_le_norm _ _).trans ?_; rw [add_comm (r s) (p s), hspeed s]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [show r s = (p s + r s) - p s by abel]
        exact (norm_sub_le _ _).trans (by rw [hspeed s, hp_const s])
      have h2ab : 2 * |⟪u, v s⟫ * ⟪u, r s⟫| ≤ E s := by
        nlinarith [sq_nonneg (|⟪u, v s⟫| - |⟪u, r s⟫|), sq_abs (⟪u, v s⟫), sq_abs (⟪u, r s⟫),
          abs_mul (⟪u, v s⟫) (⟪u, r s⟫)]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ E s), show
          2 * ⟪u, v s⟫ * (⟪u, r s⟫ - ⟪v s, p s⟫ * ⟪u, v s⟫) +
            2 * ⟪u, r s⟫ * (⟪v s, p s⟫ * ⟪u, r s⟫ - ⟪r s, r s + p s⟫ * ⟪u, v s⟫) =
            (1 - ⟪r s, r s + p s⟫) * (2 * (⟪u, v s⟫ * ⟪u, r s⟫)) +
              2 * ⟪v s, p s⟫ * (⟪u, r s⟫ ^ 2 - ⟪u, v s⟫ ^ 2) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul (2 : ℝ), abs_of_pos (a := (2 : ℝ)) two_pos, abs_mul (2 * ⟪v s, p s⟫),
        abs_mul (2 : ℝ), abs_of_pos (a := (2 : ℝ)) two_pos,
        show K * E s = (1 + M * ‖p 0 + r 0‖) * E s + 2 * ‖p 0‖ * E s by simp only [K]; ring]
      gcongr
      · exact (abs_sub (1 : ℝ) _).trans (by rw [abs_one]; linarith)
      · exact abs_le.mpr ⟨by linarith [sq_nonneg (⟪u, r s⟫), sq_nonneg (⟪u, v s⟫)],
          by linarith [sq_nonneg (⟪u, r s⟫), sq_nonneg (⟪u, v s⟫)]⟩
    have hgron := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (δ := 0) (K := K) (ε := 0)
      (a := min 0 t) (b := max 0 t) (t₀ := 0) ⟨min_le_left _ _, le_max_left _ _⟩
      (((continuous_const.inner h'.2.1.continuous).pow 2).add
        ((continuous_const.inner h'.2.2.2.1.continuous).pow 2)).continuousOn
      (fun s _ ↦ hE_deriv s) (by simp [E, hu_v0, hu_r0])
      (fun s _ ↦ by simpa only [add_zero] using hE_bound s) t
      ⟨min_le_right _ _, le_max_right _ _⟩
    rw [gronwallBound_ε0_δ0, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ E t)] at hgron
    exact ⟨sq_eq_zero_iff.mp (by linarith [sq_nonneg (⟪u, v t⟫), sq_nonneg (⟪u, r t⟫)]),
      sq_eq_zero_iff.mp (by linarith [sq_nonneg (⟪u, v t⟫), sq_nonneg (⟪u, r t⟫)])⟩
  refine ⟨hfin, fun t ↦ ?_⟩
  have hvW : v t ∈ W := W.orthogonal_orthogonal ▸
    (Submodule.mem_orthogonal Wᗮ _).mpr fun u hu ↦ (h_ortho_vr u hu t).1
  have hrW : r t ∈ W := W.orthogonal_orthogonal ▸
    (Submodule.mem_orthogonal Wᗮ _).mpr fun u hu ↦ (h_ortho_vr u hu t).2
  have hpW : p t ∈ W := hp_const t ▸ Submodule.subset_span (by simp)
  have hxW : x t - x 0 ∈ W := W.orthogonal_orthogonal ▸
    (Submodule.mem_orthogonal Wᗮ _).mpr fun u hu ↦ by
      simpa using is_const_of_deriv_eq_zero ((differentiable_const u).inner ℝ
        ((h'.1.differentiable one_ne_zero).sub_const (x 0))) (fun s ↦ by
          have hd : HasDerivAt (fun τ ↦ ⟪u, x τ - x 0⟫) (⟪u, deriv x s⟫) s := by
            simpa using (hasDerivAt_const s u).inner ℝ
              ((h'.1.differentiable one_ne_zero s).hasDerivAt.sub_const (x 0))
          rw [hd.deriv, hdx s, inner_add_right, (h_ortho_vr u hu s).2, add_zero, hp_const s,
            real_inner_comm]
          exact (Submodule.mem_orthogonal W u).mp hu _ (Submodule.subset_span (by simp))) t 0
  exact ⟨hvW, hrW, hpW, hdx t ▸ W.add_mem hpW hrW, hxW,
    (show (x t - v t) - x 0 = (x t - x 0) - v t by abel) ▸ W.sub_mem hxW hvW⟩

private lemma affineIsometryEquiv_eq_add_const {n : ℕ} (e : BikeSpace n ≃ᵃⁱ[ℝ] BikeSpace n) :
    (e : BikeSpace n → BikeSpace n) = fun y ↦ e.linearIsometryEquiv y + e 0 := funext fun y ↦ by
  simpa [vadd_eq_add, AffineIsometryEquiv.linear_eq_linear_isometry] using
    e.toAffineMap.map_vadd (0 : BikeSpace n) y

/-- Any affine isometry `e : BikeSpace n ≃ᵃⁱ[ℝ] BikeSpace n` preserves `IsBicyclePathOn`. -/
theorem affineIsometryEquiv_preserves_isBicyclePathOn {n : ℕ}
    (e : BikeSpace n ≃ᵃⁱ[ℝ] BikeSpace n) {x : ℝ → BikeSpace n} {v : ℝ → BikeSphere n}
    {s : Set ℝ} (hpath : IsBicyclePathOn x v s) :
    IsBicyclePathOn (fun t ↦ e (x t)) (fun t ↦ ⟨e.linearIsometryEquiv (v t),
      Metric.mem_sphere.mpr (by rw [dist_zero_right, e.linearIsometryEquiv.norm_map,
        norm_bikeSphere_coe])⟩) s := by
  rw [isBicyclePathOn_iff] at hpath ⊢; obtain ⟨hx, hv, heq⟩ := hpath
  let L := e.linearIsometryEquiv.toContinuousLinearMap
  have he_eq := affineIsometryEquiv_eq_add_const e
  refine ⟨(by rw [he_eq]; exact L.contDiff.add contDiff_const :
      ContDiff ℝ 1 (e : BikeSpace n → BikeSpace n)).comp_contDiffOn hx,
    L.contDiff.comp_contDiffOn hv, fun t ht ↦ ?_⟩
  by_cases hs : UniqueDiffWithinAt ℝ s t
  · have hdx_e : HasDerivWithinAt (fun u ↦ e (x u)) (L (derivWithin x s t)) s t := by
      rw [he_eq]; exact (L.hasFDerivAt.comp_hasDerivWithinAt t
        ((hx.differentiableOn one_ne_zero) t ht).hasDerivWithinAt).add_const (e 0)
    have hdv_e : HasDerivWithinAt (fun u ↦ (e.linearIsometryEquiv (v u) : BikeSpace n))
        (L (derivWithin (fun u ↦ (v u : BikeSpace n)) s t)) s t :=
      L.hasFDerivAt.comp_hasDerivWithinAt t
        ((hv.differentiableOn one_ne_zero) t ht).hasDerivWithinAt
    rw [hdx_e.derivWithin hs, hdv_e.derivWithin hs, heq t ht, map_sub, map_smul]
    congr 2; exact (e.linearIsometryEquiv.inner_map_map _ _).symm
  · simp [derivWithin_zero_of_not_uniqueDiffWithinAt hs]

/-- Any affine isometry preserves `frontLength` of a `C¹` curve. -/
theorem frontLength_affineIsometryEquiv {n : ℕ} (e : BikeSpace n ≃ᵃⁱ[ℝ] BikeSpace n)
    {x : ℝ → BikeSpace n} (hx : Differentiable ℝ x) (a b : ℝ) :
    frontLength (fun t ↦ e (x t)) a b = frontLength x a b := by
  rw [frontLength_def, frontLength_def]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t _ ↦ ?_)
  have hd : HasDerivAt (fun u ↦ e (x u)) (e.linearIsometryEquiv (deriv x t)) t := by
    rw [affineIsometryEquiv_eq_add_const e]
    exact (e.linearIsometryEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hx t).hasDerivAt).add_const (e 0)
  rw [hd.deriv]; exact e.linearIsometryEquiv.norm_map _

/-- Euclidean reflection across any nonempty affine subspace preserves `IsBicyclePathOn`
(Remark after `cor:3d`). -/
theorem reflection_preserves_isBicyclePathOn {n : ℕ} (S : AffineSubspace ℝ (BikeSpace n))
    [Nonempty S] {x : ℝ → BikeSpace n} {v : ℝ → BikeSphere n} {s : Set ℝ}
    (hpath : IsBicyclePathOn x v s) :
    IsBicyclePathOn (fun t ↦ EuclideanGeometry.reflection S (x t))
      (fun t ↦ ⟨(EuclideanGeometry.reflection S).linearIsometryEquiv (v t), Metric.mem_sphere.mpr
        (by rw [dist_zero_right, (EuclideanGeometry.reflection S).linearIsometryEquiv.norm_map,
          norm_bikeSphere_coe])⟩) s :=
  affineIsometryEquiv_preserves_isBicyclePathOn (EuclideanGeometry.reflection S) hpath

/-- Euclidean reflection across any nonempty affine subspace preserves `frontLength`. -/
theorem frontLength_reflection {n : ℕ} (S : AffineSubspace ℝ (BikeSpace n)) [Nonempty S]
    {x : ℝ → BikeSpace n} (hx : Differentiable ℝ x) (a b : ℝ) :
    frontLength (fun t ↦ EuclideanGeometry.reflection S (x t)) a b = frontLength x a b :=
  frontLength_affineIsometryEquiv (EuclideanGeometry.reflection S) hx a b

/-! ### 7. Energy and scaling corollaries (`main.tex:477-483`) -/

/-- Along any normal Hamiltonian solution, `‖x'(t)‖² = 2 H(p(t), r(t)) = ‖p(0) + r(0)‖²`. -/
theorem norm_deriv_sq_eq_two_mul_ham_const {n : ℕ} {x v p r : ℝ → BikeSpace n}
    (h : IsNormalBikeHam x v p r) (t : ℝ) :
    ‖deriv x t‖ ^ 2 = 2 * bikeHamiltonian (p t) (r t) ∧
      bikeHamiltonian (p t) (r t) = bikeHamiltonian (p 0) (r 0) ∧
      ‖deriv x t‖ ^ 2 = ‖p 0 + r 0‖ ^ 2 := by
  obtain ⟨_, hspeed, hdx⟩ := normalBikeHam_const_p_speed h
  exact ⟨by rw [hdx t, bikeHamiltonian_apply]; ring,
    by rw [bikeHamiltonian_apply, bikeHamiltonian_apply, hspeed t], by rw [hdx t, hspeed t]⟩

/-- Scaling invariance of the normal Hamiltonian equations: if `(x, v, p, r)` solves
`IsNormalBikeHam`, then `(x(ct), v(ct), c • p(ct), c • r(ct))` does as well. -/
theorem isNormalBikeHam_scale {n : ℕ} {x v p r : ℝ → BikeSpace n}
    (h : IsNormalBikeHam x v p r) (c : ℝ) :
    IsNormalBikeHam (fun t ↦ x (c * t)) (fun t ↦ v (c * t))
      (fun t ↦ c • p (c * t)) (fun t ↦ c • r (c * t)) := by
  have h' := isNormalBikeHam_iff.mp h
  have hsc : ContDiff ℝ 1 (fun t : ℝ ↦ c * t) := contDiff_const.mul contDiff_id
  refine isNormalBikeHam_iff.mpr ⟨h'.1.comp hsc, h'.2.1.comp hsc,
    ContDiff.const_smul c (h'.2.2.1.comp hsc), ContDiff.const_smul c (h'.2.2.2.1.comp hsc),
    fun t ↦ ?_⟩
  obtain ⟨hvn, hrv, hx', hv', hp', hr'⟩ := h'.2.2.2.2 (c * t)
  have hmul : HasDerivAt (fun s : ℝ ↦ c * s) c t := by simpa using (hasDerivAt_id t).const_mul c
  refine ⟨hvn, by rw [real_inner_smul_left, hrv, mul_zero],
    (HasDerivAt.scomp t hx' hmul).congr_deriv (smul_add c _ _),
    (HasDerivAt.scomp t hv' hmul).congr_deriv (by
      rw [smul_sub, smul_add, smul_smul, real_inner_smul_right, mul_comm c]),
    ((HasDerivAt.scomp t hp' hmul).const_smul c).congr_deriv (by simp),
    ((HasDerivAt.scomp t hr' hmul).const_smul c).congr_deriv (by
      rw [← smul_add, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]; module)⟩

/-- Scaling invariance of `IsBicycleGeodesic` under nonzero time rescaling `c ≠ 0`. -/
theorem isBicycleGeodesic_scale {n : ℕ} {x v p r : ℝ → BikeSpace n}
    (h : IsNormalBikeHam x v p r) (hne : p 0 + r 0 ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    IsBicycleGeodesic (fun t ↦ x (c * t)) (fun t ↦ ⟨v (c * t), Metric.mem_sphere.mpr (by
      rw [dist_zero_right]; exact ((isNormalBikeHam_iff.mp h).2.2.2.2 (c * t)).1)⟩) :=
  isNormalBikeHam_isBicycleGeodesic (isNormalBikeHam_scale h c)
    (by simpa [smul_add] using smul_ne_zero hc hne)

/-! ### 8. Bicycle correspondence isometry (`lemma:sR`) -/

/-- `bicycleFlip` is smooth (`C^ω`) in ambient coordinates `BikeSpace n × BikeSpace n`. -/
theorem bicycleFlip_contDiff {n : ℕ} {m : ℕ∞ω} :
    ContDiff ℝ m (fun q : BikeSpace n × BikeSpace n ↦ (q.1 - (2 : ℝ) • q.2, -q.2)) :=
  (contDiff_fst.sub (ContDiff.const_smul (2 : ℝ) contDiff_snd)).prodMk contDiff_snd.neg

/-- `bicycleFlip` is smooth (`C^ω`) as a map on the manifold `BikeConfig (m + 1)`. -/
theorem bicycleFlip_contMDiff {m : ℕ} :
    ContMDiff (bikeModel m) (bikeModel m) ω (bicycleFlip (n := m + 1)) := by
  have := TauCeti.finrank_euclideanSpace_fin_succ_fact m
  let sc : BikeSpace (m + 1) →L[ℝ] BikeSpace (m + 1) := (2 : ℝ) • ContinuousLinearMap.id ℝ _
  have h1 : ContMDiff (bikeModel m) 𝓘(ℝ, BikeSpace (m + 1)) ω
      (fun q : BikeConfig (m + 1) ↦ q.1 - (2 : ℝ) • (q.2 : BikeSpace (m + 1))) :=
    contMDiff_fst.sub (sc.contDiff.contMDiff.comp (contMDiff_coe_sphere.comp contMDiff_snd))
  let negLI : BikeSpace (m + 1) →ₗᵢ[ℝ] BikeSpace (m + 1) :=
    { toLinearMap := -LinearMap.id, norm_map' := norm_neg }
  have h2 : ContMDiff (𝓡 m) (𝓡 m) ω (negSphere (n := m + 1)) := by
    rw [show (negSphere (n := m + 1)) = negLI.unitSphereMap from by
      ext v i; simp [negLI, LinearIsometry.coe_unitSphereMap_apply]]
    exact negLI.isSmoothEmbedding_unitSphereMap.contMDiff
  rw [show (bicycleFlip (n := m + 1)) =
      fun q ↦ (q.1 - (2 : ℝ) • (q.2 : BikeSpace (m + 1)), negSphere q.2) from
    funext fun q ↦ bicycleFlip_def q]
  exact h1.prodMk (h2.comp contMDiff_snd)

/-- `bicycleFlip` preserves the no-skid distribution `noSkidSpace` (`lemma:sR`). -/
theorem bicycleFlip_preserves_noSkidSpace {n : ℕ} {v : BikeSphere n}
    {w : BikeSpace n × BikeSpace n} (hw : w ∈ noSkidSpace v) :
    (w.1 - (2 : ℝ) • w.2, -w.2) ∈ noSkidSpace (negSphere v) := by
  have hv' := inner_snd_bikeSphere_eq_zero_of_mem_noSkidSpace hw
  rw [mem_noSkidSpace_iff] at hw ⊢; dsimp only
  rw [coe_negSphere, inner_neg_right, smul_neg, sub_neg_eq_add, inner_sub_left,
    real_inner_smul_left, hv', mul_zero, sub_zero, hw]; module

/-- `bicycleFlip` preserves the sub-Riemannian metric `noSkidMetric` (`lemma:sR`). -/
theorem bicycleFlip_preserves_noSkidMetric {n : ℕ} {v : BikeSphere n}
    (w₁ w₂ : noSkidSpace v) :
    noSkidMetric
        ⟨(w₁.1.1 - (2 : ℝ) • w₁.1.2, -w₁.1.2), bicycleFlip_preserves_noSkidSpace w₁.2⟩
        ⟨(w₂.1.1 - (2 : ℝ) • w₂.1.2, -w₂.1.2), bicycleFlip_preserves_noSkidSpace w₂.2⟩ =
      noSkidMetric w₁ w₂ := by
  rw [noSkidMetric_apply, noSkidMetric_apply]; dsimp only
  have hv1 := mem_noSkidSpace_iff.mp w₁.2; have hv2 := mem_noSkidSpace_iff.mp w₂.2
  have h12 : ⟪w₁.1.2, w₂.1.1⟫ = ⟪w₁.1.2, w₂.1.2⟫ := by
    rw [hv2, inner_sub_right, real_inner_smul_right,
      inner_snd_bikeSphere_eq_zero_of_mem_noSkidSpace w₁.2, mul_zero, sub_zero]
  have h21 : ⟪w₁.1.1, w₂.1.2⟫ = ⟪w₁.1.2, w₂.1.2⟫ := by
    rw [hv1, inner_sub_left, real_inner_smul_left, real_inner_comm w₂.1.2 (v : BikeSpace n),
      inner_snd_bikeSphere_eq_zero_of_mem_noSkidSpace w₂.2, mul_zero, sub_zero]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_left, h12, h21]; ring

/-- `bicycleFlip` preserves `IsBicyclePathOn` (`lemma:sR`). -/
theorem bicycleFlip_preserves_isBicyclePathOn {n : ℕ} {x : ℝ → BikeSpace n}
    {v : ℝ → BikeSphere n} {s : Set ℝ} :
    IsBicyclePathOn (fun t ↦ (bicycleFlip (x t, v t)).1)
        (fun t ↦ (bicycleFlip (x t, v t)).2) s ↔
      IsBicyclePathOn x v s := by
  have hone : ∀ {a : ℝ → BikeSpace n} {b : ℝ → BikeSphere n}, IsBicyclePathOn a b s →
      IsBicyclePathOn (fun t ↦ (bicycleFlip (a t, b t)).1)
        (fun t ↦ (bicycleFlip (a t, b t)).2) s := fun {a b} hab ↦ by
    rw [isBicyclePathOn_iff] at hab ⊢; obtain ⟨ha, hb, heq⟩ := hab
    rw [show (fun t ↦ (bicycleFlip (a t, b t)).1) =
        fun t ↦ a t - (2 : ℝ) • (b t : BikeSpace n) from funext fun _ ↦ by simp,
      show (fun t ↦ ((bicycleFlip (a t, b t)).2 : BikeSpace n)) =
        fun t ↦ -(b t : BikeSpace n) from funext fun _ ↦ by simp]
    refine ⟨ha.sub (ContDiffOn.const_smul (2 : ℝ) hb), hb.neg, fun t ht ↦ ?_⟩
    by_cases hs : UniqueDiffWithinAt ℝ s t
    · have hdb := ((hb.differentiableOn one_ne_zero) t ht).hasDerivWithinAt
      have hda := ((ha.differentiableOn one_ne_zero) t ht).hasDerivWithinAt
      have hdb' : HasDerivWithinAt (fun u ↦ -(b u : BikeSpace n))
          (-derivWithin (fun u ↦ (b u : BikeSpace n)) s t) s t := hdb.neg
      have hda' : HasDerivWithinAt (fun u ↦ a u - (2 : ℝ) • (b u : BikeSpace n))
          (derivWithin a s t - (2 : ℝ) • derivWithin (fun u ↦ (b u : BikeSpace n)) s t) s t :=
        hda.sub (hdb.const_smul (2 : ℝ))
      rw [hdb'.derivWithin hs, hda'.derivWithin hs]
      have hmem := bicycleFlip_preserves_noSkidSpace (v := b t)
        (w := (derivWithin a s t, derivWithin (fun u ↦ (b u : BikeSpace n)) s t))
        (mem_noSkidSpace_iff.mpr (heq t ht))
      rw [mem_noSkidSpace_iff, coe_negSphere] at hmem; simpa using hmem
    · simp [derivWithin_zero_of_not_uniqueDiffWithinAt hs]
  exact ⟨fun hflip ↦ by simpa using hone hflip, hone⟩

/-- `bicycleFlip` preserves global `IsBicyclePath` (`lemma:sR`). -/
theorem bicycleFlip_preserves_isBicyclePath {n : ℕ} {x : ℝ → BikeSpace n}
    {v : ℝ → BikeSphere n} :
    IsBicyclePath (fun t ↦ (bicycleFlip (x t, v t)).1)
        (fun t ↦ (bicycleFlip (x t, v t)).2) ↔ IsBicyclePath x v := by
  simp only [isBicyclePath_iff_on_univ]; exact bicycleFlip_preserves_isBicyclePathOn

/-- `bicycleFlip` preserves `frontLength` on `[a, b]` (`a ≤ b`) for any `IsBicyclePathOn`
on `[a, b]` (`lemma:sR`). -/
theorem frontLength_bicycleFlip_of_on {n : ℕ} {x : ℝ → BikeSpace n} {v : ℝ → BikeSphere n}
    {a b : ℝ} (hab : a ≤ b) (hpath : IsBicyclePathOn x v (Icc a b)) :
    frontLength (fun t ↦ (bicycleFlip (x t, v t)).1) a b = frontLength x a b := by
  rw [isBicyclePathOn_iff] at hpath; obtain ⟨hx, hv, heq⟩ := hpath
  rw [frontLength_def, frontLength_def]
  refine intervalIntegral_congr_Ioo hab fun t ht ↦ ?_
  have htI := Ioo_subset_Icc_self ht; have hI := Icc_mem_nhds ht.1 ht.2
  have hdx := ((hx.differentiableOn one_ne_zero) t htI).differentiableAt hI
  have hdv := ((hv.differentiableOn one_ne_zero) t htI).differentiableAt hI
  have heq_t : deriv (fun u ↦ (v u : BikeSpace n)) t =
      deriv x t - ⟪deriv x t, (v t : BikeSpace n)⟫ • (v t : BikeSpace n) := by
    rw [← derivWithin_of_mem_nhds hI, ← derivWithin_of_mem_nhds hI]; exact heq t htI
  let w : noSkidSpace (v t) :=
    ⟨(deriv x t, deriv (fun u ↦ (v u : BikeSpace n)) t), mem_noSkidSpace_iff.mpr heq_t⟩
  have hnorm_sq := bicycleFlip_preserves_noSkidMetric w w
  rw [noSkidMetric_apply, noSkidMetric_apply, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at hnorm_sq
  have hdx_flip : deriv (fun u ↦ (bicycleFlip (x u, v u)).1) t =
      deriv x t - (2 : ℝ) • deriv (fun u ↦ (v u : BikeSpace n)) t :=
    ((hdx.hasDerivAt.sub (hdv.hasDerivAt.const_smul (2 : ℝ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp [bicycleFlip_apply])).deriv
  rw [hdx_flip, ← Real.sqrt_sq (norm_nonneg _), hnorm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- `bicycleFlip` preserves `frontLength` on every interval for global bicycle paths. -/
theorem frontLength_bicycleFlip {n : ℕ} {x : ℝ → BikeSpace n} {v : ℝ → BikeSphere n}
    (hpath : IsBicyclePath x v) (a b : ℝ) :
    frontLength (fun t ↦ (bicycleFlip (x t, v t)).1) a b = frontLength x a b := by
  wlog hab : a ≤ b with hw
  · rw [frontLength_def, intervalIntegral.integral_symm, ← frontLength_def,
      hw hpath b a (le_of_not_ge hab), frontLength_def, intervalIntegral.integral_symm,
      ← frontLength_def, neg_neg]
  rcases lt_or_eq_of_le hab with hlt | rfl
  · rw [isBicyclePath_iff] at hpath
    refine frontLength_bicycleFlip_of_on hab (isBicyclePathOn_iff.mpr
      ⟨hpath.1.contDiffOn, hpath.2.1.contDiffOn, fun t ht ↦ ?_⟩)
    rw [((hpath.1.differentiable one_ne_zero t).hasDerivAt.hasDerivWithinAt).derivWithin
        (uniqueDiffOn_Icc hlt t ht),
      ((hpath.2.1.differentiable one_ne_zero t).hasDerivAt.hasDerivWithinAt).derivWithin
        (uniqueDiffOn_Icc hlt t ht)]
    exact hpath.2.2 t
  · simp [frontLength_def]

/-- `bicycleFlip` is an isometry of the Carnot–Carathéodory distance `bikeCCDist` (`lemma:sR`). -/
theorem bikeCCDist_bicycleFlip {n : ℕ} (q₀ q₁ : BikeConfig n) :
    bikeCCDist (bicycleFlip q₀) (bicycleFlip q₁) = bikeCCDist q₀ q₁ := by
  have hle : ∀ a b : BikeConfig n,
      bikeCCDist (bicycleFlip a) (bicycleFlip b) ≤ bikeCCDist a b := fun ⟨ax, av⟩ ⟨bx, bv⟩ ↦ by
    rw [bikeCCDist_def, bikeCCDist_def]
    refine le_iInf fun x ↦ le_iInf fun v ↦ le_iInf fun hpath ↦
      le_iInf fun hx0 ↦ le_iInf fun hv0 ↦ le_iInf fun hx1 ↦ le_iInf fun hv1 ↦
      iInf_le_of_le _ <| iInf_le_of_le _ <| iInf_le_of_le
      (bicycleFlip_preserves_isBicyclePathOn.mpr hpath) <| iInf_le_of_le (by simp [hx0, hv0]) <|
      iInf_le_of_le (by simp [hv0]) <| iInf_le_of_le (by simp [hx1, hv1]) <|
      iInf_le_of_le (by simp [hv1]) (by rw [frontLength_bicycleFlip_of_on zero_le_one hpath])
  exact le_antisymm (hle q₀ q₁)
    (by simpa [bicycleFlip_bicycleFlip] using hle (bicycleFlip q₀) (bicycleFlip q₁))

/-- `bicycleFlip` preserves criticality (`IsCriticalBicyclePathOn`) for `a ≤ b` (`lemma:sR`). -/
theorem isCriticalBicyclePathOn_bicycleFlip {n : ℕ} {x : ℝ → BikeSpace n}
    {v : ℝ → BikeSphere n} {a b : ℝ} (hab : a ≤ b) (hcrit : IsCriticalBicyclePathOn x v a b) :
    IsCriticalBicyclePathOn (fun t ↦ (bicycleFlip (x t, v t)).1)
      (fun t ↦ (bicycleFlip (x t, v t)).2) a b := by
  rw [isCriticalBicyclePathOn_def] at hcrit ⊢; intro δ hδ X V hX hV h0 hpath hend
  let X' : ℝ → ℝ → BikeSpace n := fun ε t ↦ (bicycleFlip (X ε t, V ε t)).1
  let V' : ℝ → ℝ → BikeSphere n := fun ε t ↦ (bicycleFlip (X ε t, V ε t)).2
  have hX' : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ X' q.1 q.2) (Ioo (-δ) δ ×ˢ Icc a b) := by
    simpa [X', bicycleFlip_apply] using hX.sub (ContDiffOn.const_smul (2 : ℝ) hV)
  have hV' : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ (V' q.1 q.2 : BikeSpace n))
      (Ioo (-δ) δ ×ˢ Icc a b) := by simpa [V', bicycleFlip_apply, coe_negSphere] using hV.neg
  have hflip_pt : ∀ {a0 c0 : BikeSpace n} {b0 d0 : BikeSphere n},
      a0 = (bicycleFlip (c0, d0)).1 → b0 = (bicycleFlip (c0, d0)).2 →
      (bicycleFlip (a0, b0)).1 = c0 ∧ (bicycleFlip (a0, b0)).2 = d0 := fun {a0 c0 b0 d0} ha hb ↦ by
    have h := congrArg bicycleFlip (Prod.ext ha hb : (a0, b0) = bicycleFlip (c0, d0))
    rw [bicycleFlip_bicycleFlip] at h; exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  refine (hcrit δ hδ X' V' hX' hV' (fun t ht ↦ hflip_pt (h0 t ht).1 (h0 t ht).2)
    (fun ε hε ↦ bicycleFlip_preserves_isBicyclePathOn.mpr (hpath ε hε)) fun ε hε ↦
      let h := hend ε hε; ⟨(hflip_pt h.1 h.2.2.1).1, (hflip_pt h.2.1 h.2.2.2).1,
        (hflip_pt h.1 h.2.2.1).2, (hflip_pt h.2.1 h.2.2.2).2⟩).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ) fun ε hε ↦
      by simpa [X'] using (frontLength_bicycleFlip_of_on hab (hpath ε hε)).symm)

/-- `bicycleFlip` preserves global minimizers (`IsGlobalMinimizer`, `lemma:sR`). -/
theorem isGlobalMinimizer_bicycleFlip {n : ℕ} {x : ℝ → BikeSpace n} {v : ℝ → BikeSphere n}
    (hmin : IsGlobalMinimizer x v) :
    IsGlobalMinimizer (fun t ↦ (bicycleFlip (x t, v t)).1)
      (fun t ↦ (bicycleFlip (x t, v t)).2) := by
  rw [isGlobalMinimizer_iff] at hmin ⊢
  refine ⟨bicycleFlip_preserves_isBicyclePath.mpr hmin.1, fun a b hab ↦ ?_⟩
  rw [frontLength_bicycleFlip hmin.1 a b, hmin.2 a b hab]
  simpa using (bikeCCDist_bicycleFlip (x a, v a) (x b, v b)).symm

end

end Papers.arxiv_2208_11242
