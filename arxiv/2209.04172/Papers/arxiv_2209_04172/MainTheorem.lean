module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Cuevas, Javier Álvarez-Vizoso,
   Carlos Beltrán, Ignacio Santamaría, Vít Tuček, and Gunnar Peters, "Constellations on the Sphere
   with Efficient Encoding-Decoding for Noncoherent Communications", arXiv:2209.04172 (v1),
   https://arxiv.org/abs/2209.04172. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Geometry.Manifold.Instances.Projectivization
public import TauCeti.Geometry.Manifold.PullbackGroupoid
public import TauCeti.Topology.Grassmannian.Projectivization
public import Papers.arxiv_2209_04172.Defs
public import Papers.arxiv_2209_04172.MappingTheta1
public import Papers.arxiv_2209_04172.MappingTheta2
public import Papers.arxiv_2209_04172.ThetaMatrix
public import Papers.arxiv_2209_04172.MappingTheta3
public import Papers.arxiv_2209_04172.GrassmannianMeasure
public import Papers.arxiv_2209_04172.BallToGrassmannian
public import Papers.arxiv_2209_04172.EncodingDecoding
public import Papers.arxiv_2209_04172.GrassLatticeDecoders

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Main Results: Measure-Preserving Grass-Lattice Mapping $\vartheta$

This module formalizes Section 3.1 (Properties (1)–(3) of $\vartheta$), Section 3.5 (Theorem 1,
`th:genproj`), and Appendix C (`app_th1`) of Cuevas, Álvarez-Vizoso, Beltrán, Santamaría, Tuček,
and Peters, *"Constellations on the Sphere with Efficient Encoding-Decoding for Noncoherent
Communications"* (`arXiv:2209.04172v1`), under standard Lean axioms:

1. **Property (1) — Open image and zero-measure complement**: $\vartheta(\mathcal{I})$ equals
   the open affine chart locus $\{L \in \mathbb{G}(1, \mathbb{C}^T) : \exists \mathbf{v} \in L,\,
   v_0 \neq 0\}$, whose complement has `grassmannianHaarMeasure 1 T` measure `0`.
2. **Property (2) — $C^\infty$ diffeomorphism onto the open image**: explicit inverse
   $\vartheta^{-1}$, mutual inverse identities on $\mathcal{I}$ and $\vartheta(\mathcal{I})$, and
   $C^\infty$ manifold regularity (`ContMDiffOn`) of both $\vartheta$ and $\vartheta^{-1}$ under
   the pulled-back complex projective manifold structure on $\mathbb{G}(1, \mathbb{C}^T)$.
3. **Property (3) — Constant Jacobian of $\vartheta$**: exact real Jacobian determinant of
   $\vartheta_1$, constant real Jacobian determinant $\pi^{T-1} / \Gamma(T)$ of $\vartheta_2
   \circ \vartheta_1$, affine-chart Jacobian determinant of $\vartheta$, and constancy of the
   Fubini–Study Riemannian Jacobian $\mathrm{Jac}_{\mathrm{FS}}(\vartheta) = \pi^{T-1} / \Gamma(T)$
   across $\mathcal{I}$.
4. **Theorem 1 (`th:genproj`) & Appendix C (`app_th1`)**: measure preservation from
   `hypercubeMeasure T` to `grassmannianHaarMeasure 1 T`, coordinatewise i.i.d. uniform law
   statement, integral change-of-variables identities (`theorem_genproj` and
   `theorem_genproj_volume_form`), exact volume formulas $\mathrm{Vol}(\mathbb{B}_{\mathbb{C}^{T-1}}
   (0, 1)) = \mathrm{Vol}(\mathbb{G}(1, \mathbb{C}^T)) = \pi^{T-1} / \Gamma(T)$, and an explicit
   $T = 2, 3, B = 2$ non-vacuity check.

## Main declarations

* `image_vartheta2_comp_vartheta1`, `image_vartheta_eq_vartheta3_ball`, `mem_image_vartheta_iff`,
  `projIndexHomeomorph`, `grassmannianProjHomeomorph`, `grassmannianProjHomeomorph_def`,
  `isOpen_image_vartheta`, `grassmannianHaarMeasure_compl_image_vartheta`.
* `chartOfBall`, `chartOfBall_def`, `chartOfBall_apply`, `ballCoord`, `ballCoord_def`,
  `ballCoord_apply`, `varthetaInv`, `varthetaInv_def`, `varthetaInv_mapsTo`,
  `varthetaInv_vartheta`, `vartheta_varthetaInv`, `contMDiffOn_vartheta`,
  `contMDiffOn_varthetaInv`.
* `absDet_fderiv_vartheta1`, `absDet_fderiv_vartheta2_comp_vartheta1`,
  `absDet_fderiv_chartOfBall`, `absDet_fderiv_chart_vartheta`, `fubiniStudyJacobian`,
  `fubiniStudyJacobian_def`, `fubiniStudyJacobian_vartheta_eq_const`.
* `map_vartheta_hypercubeMeasure`, `measurePreserving_vartheta`, `hasLaw_vartheta_hypercubeMeasure`,
  `theorem_genproj_iid`, `theorem_genproj`, `volume_complexUnitBall_eq`,
  `grassmannianVolumeMeasure_one_univ_eq`, `theorem_genproj_volume_form`,
  `intended_domain_nonvacuity_example`.

## Source correspondence

* Section 3.1 (Properties (1)–(3)): `mem_image_vartheta_iff`, `isOpen_image_vartheta`,
  `grassmannianHaarMeasure_compl_image_vartheta`, `varthetaInv_vartheta`, `vartheta_varthetaInv`,
  `contMDiffOn_vartheta`, `contMDiffOn_varthetaInv`, `absDet_fderiv_vartheta2_comp_vartheta1`,
  `fubiniStudyJacobian_vartheta_eq_const`.
* Section 3.5 & Appendix C:
  `measurePreserving_vartheta`, `theorem_genproj_iid`, `theorem_genproj`,
  `grassmannianVolumeMeasure_one_univ_eq`, `theorem_genproj_volume_form`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Module Filter Matrix NormedSpace
open scoped Topology Manifold ENNReal NNReal ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2209_04172

/-! ### 1. Section 3.1 Property (1): Open Image of $\vartheta$ and Zero-Measure Complement -/

/-- The composite map $\vartheta_2 \circ \vartheta_1$ maps the open unit hypercube $\mathcal{I}$
surjectively onto the open complex unit ball $\mathbb{B}_{\mathbb{C}^{T-1}}(0, 1)$. -/
theorem image_vartheta2_comp_vartheta1 {T : ℕ} (hT : 2 ≤ T) :
    (vartheta2 T ∘ vartheta1 T) '' hypercubeOpen T = complexUnitBall (T - 1) := by
  ext w
  constructor
  · rintro ⟨p, _, rfl⟩
    exact vartheta2_mem_complexUnitBall hT _
  · intro hw
    refine ⟨vartheta1Inv T (vartheta2Inv T w), vartheta1Inv_mem_hypercubeOpen _, ?_⟩
    rw [Function.comp_apply, vartheta1_vartheta1Inv, vartheta2_vartheta2Inv hT hw]

/-- The image of $\vartheta$ on $\mathcal{I}$ equals the image of $\vartheta_3$ on
$\mathbb{B}_{\mathbb{C}^{T-1}}(0, 1)$. -/
theorem image_vartheta_eq_vartheta3_ball {T : ℕ} (hT : 2 ≤ T) :
    vartheta T hT '' hypercubeOpen T = vartheta3 T (by omega) '' complexUnitBall (T - 1) := by
  have hcomp : vartheta T hT = vartheta3 T (by omega) ∘ (vartheta2 T ∘ vartheta1 T) := by
    funext p
    rw [vartheta_def, Function.comp_apply, Function.comp_apply]
  rw [hcomp, Set.image_comp, image_vartheta2_comp_vartheta1 hT]

private theorem mem_coe_ofUnitVec_iff {T : ℕ} (v : Fin T → ℂ) (hv : ‖euclidVec T v‖ = 1)
    (x : Fin T → ℂ) :
    x ∈ (TauCeti.finiteGrassmannian.ofUnitVec (euclidVec T v) hv).1 ↔
      x ∈ Submodule.span ℂ {v} := by
  rw [← TauCeti.finiteGrassmannian.mem_toEuclidean (x := euclidVec T x),
    TauCeti.finiteGrassmannian.toEuclidean_ofUnitVec, Submodule.mem_span_singleton,
    Submodule.mem_span_singleton]
  refine exists_congr fun c => ?_
  exact (WithLp.linearEquiv 2 ℂ (Fin T → ℂ)).symm.injective.eq_iff

private theorem ofUnitVec_eq_of_mem {T : ℕ} (X : TauCeti.finiteGrassmannian ℂ 1 T)
    {v : Fin T → ℂ} (hvX : v ∈ X.1) (hv0 : v ≠ 0) :
    have hy : euclidVec T v ≠ 0 := fun h => hv0 (congrArg WithLp.ofLp h)
    TauCeti.finiteGrassmannian.ofUnitVec
      (‖euclidVec T v‖⁻¹ • euclidVec T v) (norm_smul_inv_norm hy) = X := by
  intro hy
  set u := ‖euclidVec T v‖⁻¹ • euclidVec T v
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hy
  apply TauCeti.finiteGrassmannian.toEuclidean_injective
  rw [TauCeti.finiteGrassmannian.toEuclidean_ofUnitVec]
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    change ‖euclidVec T v‖⁻¹ • euclidVec T v ∈ X.toEuclidean
    have hu_c : ‖euclidVec T v‖⁻¹ • euclidVec T v =
        ((‖euclidVec T v‖⁻¹ : ℝ) : ℂ) • euclidVec T v := by
      ext k; simp [Complex.real_smul]
    rw [hu_c]
    exact X.toEuclidean.smul_mem _ (TauCeti.finiteGrassmannian.mem_toEuclidean.2 hvX)
  · have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
    rw [finrank_span_singleton hu_ne, TauCeti.finiteGrassmannian.finrank_toEuclidean]

/-- **Section 3.1 Property (1) (Image characterization)**: a complex line $X \in
\mathbb{G}(1, \mathbb{C}^T)$ (`2 ≤ T`) belongs to $\vartheta(\mathcal{I})$ if and only if $X$
contains a vector with nonzero `0`-th coordinate. -/
theorem mem_image_vartheta_iff {T : ℕ} (hT : 2 ≤ T)
    (X : TauCeti.finiteGrassmannian ℂ 1 T) :
    X ∈ vartheta T hT '' hypercubeOpen T ↔ ∃ v ∈ X.1, v ⟨0, by omega⟩ ≠ 0 := by
  rw [image_vartheta_eq_vartheta3_ball hT]
  constructor
  · rintro ⟨w, hw, rfl⟩
    let v := theta3Vec T (by omega) w
    have hv : ‖euclidVec T v‖ = 1 := norm_euclidVec_theta3Vec (by omega) hw
    rw [vartheta3_of_mem (by omega) hw]
    refine ⟨v, (mem_coe_ofUnitVec_iff v hv v).2 (Submodule.subset_span (Set.mem_singleton v)), ?_⟩
    change theta3Vec T (by omega) w ⟨0, by omega⟩ ≠ 0
    rw [theta3Vec_def, vecCons_zero]
    have hlt : euclidNormSq (T - 1) w < 1 := (mem_complexUnitBall_iff_normSq w).1 hw
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (sub_pos.2 hlt)).ne'
  · rintro ⟨v, hvX, hv0⟩
    have hv_ne : v ≠ 0 := fun h => hv0 (by simp [h])
    refine ⟨decodeUnitBall T (by omega) v, decodeUnitBall_mem_complexUnitBall (by omega) v, ?_⟩
    rw [vartheta3_decodeUnitBall_eq (by omega) v hv0]
    exact ofUnitVec_eq_of_mem X hvX hv_ne

private def indexEquivSucc (T : ℕ) (hT : 2 ≤ T) : Fin T ≃ Fin ((T - 1) + 1) :=
  finCongr (by omega)

private def coordLinearEquiv (T : ℕ) (hT : 2 ≤ T) :
    (Fin T → ℂ) ≃ₗ[ℂ] (Fin ((T - 1) + 1) → ℂ) where
  toFun v j := v ((indexEquivSucc T hT).symm j)
  invFun w i := w (indexEquivSucc T hT i)
  left_inv v := by ext i; simp
  right_inv w := by ext j; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma coordLinearEquiv_zero {T : ℕ} (hT : 2 ≤ T) (v : Fin T → ℂ) :
    coordLinearEquiv T hT v 0 = v ⟨0, by omega⟩ :=
  rfl

private lemma coordLinearEquiv_succ {T : ℕ} (hT : 2 ≤ T) (v : Fin T → ℂ) (k : Fin (T - 1)) :
    coordLinearEquiv T hT v (Fin.succ k) = v ⟨k.1 + 1, by omega⟩ :=
  rfl

/-- Homeomorphism reindexing complex projective space $\mathbb{P}(\mathbb{C}^T)$ (`2 ≤ T`) as
$\mathbb{P}(\mathbb{C}^{(T-1)+1})$. -/
def projIndexHomeomorph (T : ℕ) (hT : 2 ≤ T) :
    ℙ ℂ (Fin T → ℂ) ≃ₜ ℙ ℂ (Fin ((T - 1) + 1) → ℂ) where
  toFun := Projectivization.map (coordLinearEquiv T hT).toLinearMap
    (coordLinearEquiv T hT).injective
  invFun := Projectivization.map (coordLinearEquiv T hT).symm.toLinearMap
    (coordLinearEquiv T hT).symm.injective
  left_inv x := Projectivization.ind (fun v hv => by
    rw [Projectivization.map_mk, Projectivization.map_mk]
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨1, by simp⟩) x
  right_inv x := Projectivization.ind (fun v hv => by
    rw [Projectivization.map_mk, Projectivization.map_mk]
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨1, by simp⟩) x
  continuous_toFun := Projectivization.continuous_map (coordLinearEquiv T hT).injective
    (coordLinearEquiv T hT).toLinearMap.continuous_of_finiteDimensional
  continuous_invFun := Projectivization.continuous_map (coordLinearEquiv T hT).symm.injective
    (coordLinearEquiv T hT).symm.toLinearMap.continuous_of_finiteDimensional

/-- Canonical homeomorphism identifying $\mathbb{G}(1, \mathbb{C}^T)$ (`2 ≤ T`) with complex
projective space $\mathbb{P}(\mathbb{C}^{(T-1)+1})$. -/
def grassmannianProjHomeomorph (T : ℕ) (hT : 2 ≤ T) :
    TauCeti.finiteGrassmannian ℂ 1 T ≃ₜ ℙ ℂ (Fin ((T - 1) + 1) → ℂ) :=
  (TauCeti.finiteGrassmannian.projectivizationHomeomorph ℂ T).symm.trans
    (projIndexHomeomorph T hT)

/-- Definitional formula for `grassmannianProjHomeomorph`. -/
theorem grassmannianProjHomeomorph_def (T : ℕ) (hT : 2 ≤ T) :
    grassmannianProjHomeomorph T hT =
      (TauCeti.finiteGrassmannian.projectivizationHomeomorph ℂ T).symm.trans
        (projIndexHomeomorph T hT) := by
  rfl

private theorem projectivizationHomeomorph_mk_eq_ofUnitVec {T : ℕ} (v : Fin T → ℂ)
    (hv : ‖euclidVec T v‖ = 1) (hv_ne : v ≠ 0) :
    TauCeti.finiteGrassmannian.projectivizationHomeomorph ℂ T (Projectivization.mk ℂ v hv_ne) =
      TauCeti.finiteGrassmannian.ofUnitVec (euclidVec T v) hv := by
  apply Subtype.ext
  ext x
  rw [TauCeti.finiteGrassmannian.coe_projectivizationHomeomorph, Projectivization.submodule_mk,
    mem_coe_ofUnitVec_iff]

private theorem grassmannianProjHomeomorph_ofUnitVec {T : ℕ} (hT : 2 ≤ T) (v : Fin T → ℂ)
    (hv : ‖euclidVec T v‖ = 1) (hv_ne : coordLinearEquiv T hT v ≠ 0) :
    grassmannianProjHomeomorph T hT
        (TauCeti.finiteGrassmannian.ofUnitVec (euclidVec T v) hv) =
      Projectivization.mk ℂ (coordLinearEquiv T hT v) hv_ne := by
  have hv0 : v ≠ 0 := fun h => hv_ne (by simp [h])
  rw [← projectivizationHomeomorph_mk_eq_ofUnitVec v hv hv0, grassmannianProjHomeomorph_def,
    Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
  exact Projectivization.map_mk (coordLinearEquiv T hT).toLinearMap
    (coordLinearEquiv T hT).injective v hv0

/-- Preimage of the standard `0`-th affine open of $\mathbb{P}(\mathbb{C}^{(T-1)+1})$ under
`grassmannianProjHomeomorph T hT` coincides with $\vartheta(\mathcal{I})$. -/
theorem grassmannianProjHomeomorph_preimage_affineOpen {T : ℕ} (hT : 2 ≤ T) :
    grassmannianProjHomeomorph T hT ⁻¹'
        Projectivization.affineOpen (K := ℂ) (0 : Fin ((T - 1) + 1)) =
      vartheta T hT '' hypercubeOpen T := by
  ext X
  rw [Set.mem_preimage, mem_image_vartheta_iff hT X]
  obtain ⟨p, hp⟩ := (TauCeti.finiteGrassmannian.projectivizationHomeomorph ℂ T).surjective X
  induction p using Projectivization.ind with | h v hv =>
  have hX : X = TauCeti.finiteGrassmannian.projectivizationHomeomorph ℂ T
      (Projectivization.mk ℂ v hv) := hp.symm
  have hX_sub : X.1 = Submodule.span ℂ {v} := by
    rw [hX, TauCeti.finiteGrassmannian.coe_projectivizationHomeomorph,
      Projectivization.submodule_mk]
  have hproj : grassmannianProjHomeomorph T hT X =
      Projectivization.mk ℂ (coordLinearEquiv T hT v)
        ((LinearEquiv.map_ne_zero_iff (coordLinearEquiv T hT)).2 hv) := by
    rw [hX, grassmannianProjHomeomorph_def, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
    exact Projectivization.map_mk (coordLinearEquiv T hT).toLinearMap
      (coordLinearEquiv T hT).injective v hv
  rw [hproj, Projectivization.mk_mem_affineOpen_iff, coordLinearEquiv_zero, hX_sub]
  constructor
  · intro hv0
    exact ⟨v, Submodule.subset_span (Set.mem_singleton v), hv0⟩
  · rintro ⟨w, hw, hw0⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    simp only [Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff] at hw0
    exact hw0.2

/-- **Section 3.1 Property (1) (Openness)**: for `2 ≤ T`, the image $\vartheta(\mathcal{I})$ is
an open subset of $\mathbb{G}(1, \mathbb{C}^T)$. -/
theorem isOpen_image_vartheta {T : ℕ} (hT : 2 ≤ T) :
    IsOpen (vartheta T hT '' hypercubeOpen T) := by
  rw [← grassmannianProjHomeomorph_preimage_affineOpen hT]
  exact (Projectivization.isOpen_affineOpen (0 : Fin ((T - 1) + 1))).preimage
    (grassmannianProjHomeomorph T hT).continuous

private theorem unitBallMeasure_compl_complexUnitBall (d : ℕ) :
    unitBallMeasure d (complexUnitBall d)ᶜ = 0 := by
  rw [unitBallMeasure_def, TauCeti.Probability.uniformBallMeasure_of_ne_zero one_ne_zero]
  let eLp : EuclideanSpace ℂ (Fin d) → (Fin d → ℂ) := WithLp.linearEquiv 2 ℂ (Fin d → ℂ)
  have heLp_cont : Continuous eLp := PiLp.continuous_ofLp 2 (fun _ : Fin d => ℂ)
  have hball_meas : MeasurableSet (complexUnitBall d) :=
    (isOpen_lt (continuous_norm.comp (PiLp.continuous_toLp 2 (fun _ : Fin d => ℂ)))
      continuous_const).measurableSet
  rw [Measure.map_apply heLp_cont.measurable hball_meas.compl,
    ProbabilityTheory.cond_apply measurableSet_ball]
  have hinter :
      Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 ∩ eLp ⁻¹' (complexUnitBall d)ᶜ = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Metric.mem_ball, dist_zero_right, Set.mem_preimage,
      Set.mem_compl_iff, mem_complexUnitBall_iff, Set.mem_empty_iff_false, iff_false, not_and,
      not_not]
    exact fun hx => hx
  rw [hinter, measure_empty, mul_zero]

/-- **Section 3.1 Property (1) (Null-set complement)**: for `2 ≤ T`, the complement of
$\vartheta(\mathcal{I})$ in $\mathbb{G}(1, \mathbb{C}^T)$ has measure zero with respect to
`grassmannianHaarMeasure 1 T`. -/
theorem grassmannianHaarMeasure_compl_image_vartheta {T : ℕ} (hT : 2 ≤ T) :
    grassmannianHaarMeasure 1 T (by omega) (vartheta T hT '' hypercubeOpen T)ᶜ = 0 := by
  have hmeas : MeasurableSet (vartheta T hT '' hypercubeOpen T)ᶜ :=
    (isOpen_image_vartheta hT).isClosed_compl.measurableSet
  rw [← (measurePreserving_vartheta3 T (by omega)).map_eq,
    Measure.map_apply (continuous_vartheta3 T (by omega)).measurable hmeas]
  have hsub : (vartheta3 T (by omega)) ⁻¹' (vartheta T hT '' hypercubeOpen T)ᶜ ⊆
      (complexUnitBall (T - 1))ᶜ := by
    intro w hw hw_ball
    apply hw
    rw [image_vartheta_eq_vartheta3_ball hT]
    exact ⟨w, hw_ball, rfl⟩
  exact measure_mono_null hsub (unitBallMeasure_compl_complexUnitBall (T - 1))

/-! ### 2. Section 3.1 Property (2): Global Inverse and $C^\infty$ Diffeomorphism -/

/-- Affine chart coordinate map sending $\mathbf{w} \in \mathbb{B}_{\mathbb{C}^{T-1}}(0, 1)$ to
$\mathbf{w} / \sqrt{1 - \|\mathbf{w}\|_2^2} \in \mathbb{C}^{T-1}$. -/
def chartOfBall (T : ℕ) (w : Fin (T - 1) → ℂ) : Fin (T - 1) → ℂ :=
  fun k => w k / (Real.sqrt (1 - euclidNormSq (T - 1) w) : ℂ)

/-- Definitional formula for `chartOfBall`. -/
theorem chartOfBall_def (T : ℕ) (w : Fin (T - 1) → ℂ) :
    chartOfBall T w = fun k => w k / (Real.sqrt (1 - euclidNormSq (T - 1) w) : ℂ) := by
  rfl

/-- Entrywise evaluation of `chartOfBall`. -/
@[simp, grind =]
theorem chartOfBall_apply (T : ℕ) (w : Fin (T - 1) → ℂ) (k : Fin (T - 1)) :
    chartOfBall T w k = w k / (Real.sqrt (1 - euclidNormSq (T - 1) w) : ℂ) := by
  rfl

/-- Inverse affine chart coordinate map sending $\mathbf{u} \in \mathbb{C}^{T-1}$ to
$\mathbf{u} / \sqrt{1 + \|\mathbf{u}\|_2^2} \in \mathbb{B}_{\mathbb{C}^{T-1}}(0, 1)$. -/
def ballCoord (T : ℕ) (u : Fin (T - 1) → ℂ) : Fin (T - 1) → ℂ :=
  fun k => (((Real.sqrt (1 + euclidNormSq (T - 1) u))⁻¹ : ℝ) : ℂ) * u k

/-- Definitional formula for `ballCoord`. -/
theorem ballCoord_def (T : ℕ) (u : Fin (T - 1) → ℂ) :
    ballCoord T u = fun k => (((Real.sqrt (1 + euclidNormSq (T - 1) u))⁻¹ : ℝ) : ℂ) * u k := by
  rfl

/-- Entrywise evaluation of `ballCoord`. -/
@[simp, grind =]
theorem ballCoord_apply (T : ℕ) (u : Fin (T - 1) → ℂ) (k : Fin (T - 1)) :
    ballCoord T u k = (((Real.sqrt (1 + euclidNormSq (T - 1) u))⁻¹ : ℝ) : ℂ) * u k := by
  rfl

/-- Squared Euclidean norm of `ballCoord T u`. -/
theorem euclidNormSq_ballCoord (T : ℕ) (u : Fin (T - 1) → ℂ) :
    euclidNormSq (T - 1) (ballCoord T u) =
      euclidNormSq (T - 1) u / (1 + euclidNormSq (T - 1) u) := by
  have h1pos : 0 < 1 + euclidNormSq (T - 1) u := by linarith [euclidNormSq_nonneg u]
  set r := Real.sqrt (1 + euclidNormSq (T - 1) u)
  have hr_pos : 0 < r := Real.sqrt_pos.2 h1pos
  have hr_sq : r ^ 2 = 1 + euclidNormSq (T - 1) u := Real.sq_sqrt h1pos.le
  rw [euclidNormSq_def]
  have hsum : (∑ k : Fin (T - 1), ‖ballCoord T u k‖ ^ 2) =
      (r⁻¹) ^ 2 * ∑ k : Fin (T - 1), ‖u k‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ballCoord_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 hr_pos.le), mul_pow]
  rw [hsum, ← euclidNormSq_def, inv_pow, hr_sq, div_eq_inv_mul]

/-- For every $\mathbf{u} \in \mathbb{C}^{T-1}$, `ballCoord T u` lies in the open unit ball
$\mathbb{B}_{\mathbb{C}^{T-1}}(0, 1)$. -/
theorem ballCoord_mem_complexUnitBall (T : ℕ) (u : Fin (T - 1) → ℂ) :
    ballCoord T u ∈ complexUnitBall (T - 1) := by
  rw [mem_complexUnitBall_iff_normSq, euclidNormSq_ballCoord,
    div_lt_one (by linarith [euclidNormSq_nonneg u])]
  linarith

/-- Left inverse identity `ballCoord T (chartOfBall T w) = w` on
$\mathbb{B}_{\mathbb{C}^{T-1}}(0, 1)$. -/
theorem ballCoord_chartOfBall {T : ℕ} {w : Fin (T - 1) → ℂ} (hw : w ∈ complexUnitBall (T - 1)) :
    ballCoord T (chartOfBall T w) = w := by
  have hlt : euclidNormSq (T - 1) w < 1 := (mem_complexUnitBall_iff_normSq w).1 hw
  set s := Real.sqrt (1 - euclidNormSq (T - 1) w)
  have hs_pos : 0 < s := Real.sqrt_pos.2 (sub_pos.2 hlt)
  have hs_sq : s ^ 2 = 1 - euclidNormSq (T - 1) w := Real.sq_sqrt (sub_pos.2 hlt).le
  have hnorm : euclidNormSq (T - 1) (chartOfBall T w) = euclidNormSq (T - 1) w / s ^ 2 := by
    rw [euclidNormSq_def, euclidNormSq_def, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [chartOfBall_apply, norm_div, Complex.norm_real, Real.norm_of_nonneg hs_pos.le, div_pow]
  have hadd : 1 + euclidNormSq (T - 1) (chartOfBall T w) = (s⁻¹) ^ 2 := by
    rw [hnorm]
    have hs2_ne : s ^ 2 ≠ 0 := (sq_pos_of_pos hs_pos).ne'
    field_simp
    linarith
  have hsqrt : (Real.sqrt (1 + euclidNormSq (T - 1) (chartOfBall T w)))⁻¹ = s := by
    rw [hadd, Real.sqrt_sq (inv_nonneg.2 hs_pos.le), inv_inv]
  ext k
  rw [ballCoord_apply, hsqrt, chartOfBall_apply]
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  exact mul_div_cancel₀ (w k) hsC

/-- Right inverse identity `chartOfBall T (ballCoord T u) = u` on $\mathbb{C}^{T-1}$. -/
theorem chartOfBall_ballCoord (T : ℕ) (u : Fin (T - 1) → ℂ) :
    chartOfBall T (ballCoord T u) = u := by
  have h1pos : 0 < 1 + euclidNormSq (T - 1) u := by linarith [euclidNormSq_nonneg u]
  set r := Real.sqrt (1 + euclidNormSq (T - 1) u)
  have hr_pos : 0 < r := Real.sqrt_pos.2 h1pos
  have hr_sq : r ^ 2 = 1 + euclidNormSq (T - 1) u := Real.sq_sqrt h1pos.le
  have hsub : 1 - euclidNormSq (T - 1) (ballCoord T u) = (r⁻¹) ^ 2 := by
    rw [euclidNormSq_ballCoord, ← hr_sq]
    have hr2_ne : r ^ 2 ≠ 0 := (sq_pos_of_pos hr_pos).ne'
    field_simp
    linarith
  have hsqrt : Real.sqrt (1 - euclidNormSq (T - 1) (ballCoord T u)) = r⁻¹ := by
    rw [hsub, Real.sqrt_sq (inv_nonneg.2 hr_pos.le)]
  ext k
  rw [chartOfBall_apply, hsqrt, ballCoord_apply]
  have hrC : ((r⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hr_pos.ne')
  exact mul_div_cancel_left₀ (u k) hrC

/-- Reading $\vartheta_3(\mathbf{w})$ in the standard `0`-th affine chart of
$\mathbb{P}(\mathbb{C}^{(T-1)+1})$ gives `chartOfBall T w` on
$\mathbb{B}_{\mathbb{C}^{T-1}}(0, 1)$. -/
theorem affineChart_grassmannianProjHomeomorph_vartheta3 {T : ℕ} (hT : 2 ≤ T)
    {w : Fin (T - 1) → ℂ} (hw : w ∈ complexUnitBall (T - 1)) :
    Projectivization.affineChart (K := ℂ) (0 : Fin ((T - 1) + 1))
        (grassmannianProjHomeomorph T hT (vartheta3 T (by omega) w)) =
      chartOfBall T w := by
  let v := theta3Vec T (by omega) w
  have hv : ‖euclidVec T v‖ = 1 := norm_euclidVec_theta3Vec (by omega) hw
  have hlt : euclidNormSq (T - 1) w < 1 := (mem_complexUnitBall_iff_normSq w).1 hw
  have hv0 : coordLinearEquiv T hT v 0 ≠ 0 := by
    rw [coordLinearEquiv_zero]
    change theta3Vec T (by omega) w ⟨0, by omega⟩ ≠ 0
    rw [theta3Vec_def, vecCons_zero]
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (sub_pos.2 hlt)).ne'
  have hv_ne : coordLinearEquiv T hT v ≠ 0 := fun h => hv0 (by simp [h])
  rw [vartheta3_of_mem (by omega) hw, grassmannianProjHomeomorph_ofUnitVec hT v hv hv_ne,
    Projectivization.affineChart_mk]
  ext k
  rw [Fin.succAbove_zero, coordLinearEquiv_succ, coordLinearEquiv_zero]
  dsimp only [v]
  rw [theta3Vec_def, vecCons_succ, vecCons_zero, chartOfBall_apply]

/-- Reading the inverse affine chart `(Projectivization.affineChart 0).symm u` via
`grassmannianProjHomeomorph T hT` gives $\vartheta_3(\mathrm{ballCoord}\ T\ u)$ for all
$\mathbf{u} \in \mathbb{C}^{T-1}$. -/
theorem vartheta3_ballCoord {T : ℕ} (hT : 2 ≤ T) (u : Fin (T - 1) → ℂ) :
    vartheta3 T (by omega) (ballCoord T u) =
      (grassmannianProjHomeomorph T hT).symm
        ((Projectivization.affineChart (K := ℂ) (0 : Fin ((T - 1) + 1))).symm u) := by
  have hw := ballCoord_mem_complexUnitBall T u
  have h1pos : 0 < 1 + euclidNormSq (T - 1) u := by linarith [euclidNormSq_nonneg u]
  set r := Real.sqrt (1 + euclidNormSq (T - 1) u)
  have hr_pos : 0 < r := Real.sqrt_pos.2 h1pos
  have hr_sq : r ^ 2 = 1 + euclidNormSq (T - 1) u := Real.sq_sqrt h1pos.le
  have hsub : 1 - euclidNormSq (T - 1) (ballCoord T u) = (r⁻¹) ^ 2 := by
    rw [euclidNormSq_ballCoord, ← hr_sq]
    have hr2_ne : r ^ 2 ≠ 0 := (sq_pos_of_pos hr_pos).ne'
    field_simp
    linarith
  have hsqrt : Real.sqrt (1 - euclidNormSq (T - 1) (ballCoord T u)) = r⁻¹ := by
    rw [hsub, Real.sqrt_sq (inv_nonneg.2 hr_pos.le)]
  let v := theta3Vec T (by omega) (ballCoord T u)
  have hv : ‖euclidVec T v‖ = 1 := norm_euclidVec_theta3Vec (by omega) hw
  have hvec : coordLinearEquiv T hT v =
      (((r⁻¹ : ℝ) : ℂ)) • Fin.insertNth (α := fun _ => ℂ) 0 1 u := by
    ext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
    · simp [v, coordLinearEquiv_zero, theta3Vec_def, vecCons_zero, hsqrt]
    · simp [v, coordLinearEquiv_succ, theta3Vec_def, vecCons_succ, ballCoord_apply, r]
  have hrC : ((r⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hr_pos.ne')
  have hv_ne : coordLinearEquiv T hT v ≠ 0 := by
    rw [hvec]
    exact smul_ne_zero hrC (Fin.insertNth_one_ne_zero 0 u)
  apply (grassmannianProjHomeomorph T hT).injective
  rw [Homeomorph.apply_symm_apply, vartheta3_of_mem (by omega) hw,
    grassmannianProjHomeomorph_ofUnitVec hT v hv hv_ne, Projectivization.affineChart_symm_apply,
    Projectivization.mk_eq_mk_iff']
  exact ⟨((r⁻¹ : ℝ) : ℂ), hvec.symm⟩

/-- Explicit global inverse $\vartheta^{-1} : \mathbb{G}(1, \mathbb{C}^T) \to \mathcal{I}$
(`2 ≤ T`) defined by composing the `0`-th projective affine chart with `ballCoord`,
$\vartheta_2^{-1}$, and $\vartheta_1^{-1}$. -/
def varthetaInv (T : ℕ) (hT : 2 ≤ T) (X : TauCeti.finiteGrassmannian ℂ 1 T) : HypercubePoint T :=
  vartheta1Inv T (vartheta2Inv T (ballCoord T
    (Projectivization.affineChart (K := ℂ) (0 : Fin ((T - 1) + 1))
      (grassmannianProjHomeomorph T hT X))))

/-- Definitional formula for `varthetaInv`. -/
theorem varthetaInv_def (T : ℕ) (hT : 2 ≤ T) (X : TauCeti.finiteGrassmannian ℂ 1 T) :
    varthetaInv T hT X =
      vartheta1Inv T (vartheta2Inv T (ballCoord T
        (Projectivization.affineChart (K := ℂ) (0 : Fin ((T - 1) + 1))
          (grassmannianProjHomeomorph T hT X)))) := by
  rfl

/-- `varthetaInv T hT` maps $\mathbb{G}(1, \mathbb{C}^T)$ into $\mathcal{I}$. -/
theorem varthetaInv_mapsTo (T : ℕ) (hT : 2 ≤ T) :
    MapsTo (varthetaInv T hT) (vartheta T hT '' hypercubeOpen T) (hypercubeOpen T) :=
  fun _ _ => vartheta1Inv_mem_hypercubeOpen _

/-- **Section 3.1 Property (2) (Left inverse)**: for `2 ≤ T` and all $p \in \mathcal{I}$,
$\vartheta^{-1}(\vartheta(p)) = p$. -/
theorem varthetaInv_vartheta {T : ℕ} (hT : 2 ≤ T) {p : HypercubePoint T}
    (hp : p ∈ hypercubeOpen T) :
    varthetaInv T hT (vartheta T hT p) = p := by
  have hw : vartheta2 T (vartheta1 T p) ∈ complexUnitBall (T - 1) :=
    vartheta2_mem_complexUnitBall hT _
  rw [varthetaInv_def, vartheta_def, affineChart_grassmannianProjHomeomorph_vartheta3 hT hw,
    ballCoord_chartOfBall hw, vartheta2Inv_vartheta2 hT, vartheta1Inv_vartheta1 hp]

/-- **Section 3.1 Property (2) (Right inverse)**: for `2 ≤ T` and all
$X \in \vartheta(\mathcal{I})$, $\vartheta(\vartheta^{-1}(X)) = X$. -/
theorem vartheta_varthetaInv {T : ℕ} (hT : 2 ≤ T) {X : TauCeti.finiteGrassmannian ℂ 1 T}
    (hX : X ∈ vartheta T hT '' hypercubeOpen T) :
    vartheta T hT (varthetaInv T hT X) = X := by
  obtain ⟨p, hp, rfl⟩ := hX
  rw [varthetaInv_vartheta hT hp]

private theorem contDiff_euclidNormSq_main (d : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (euclidNormSq d) := by
  rw [funext (euclidNormSq_def d)]
  refine ContDiff.sum fun k _ => ?_
  have hre : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin d → ℂ => Complex.reCLM (z k)) :=
    (Complex.reCLM.contDiff (n := (⊤ : ℕ∞))).comp
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ => ℂ) k).contDiff
        (n := (⊤ : ℕ∞)))
  have him : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin d → ℂ => Complex.imCLM (z k)) :=
    (Complex.imCLM.contDiff (n := (⊤ : ℕ∞))).comp
      ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ => ℂ) k).contDiff
        (n := (⊤ : ℕ∞)))
  have hsq : (fun z : Fin d → ℂ => ‖z k‖ ^ 2) =
      fun z => (Complex.reCLM (z k)) ^ 2 + (Complex.imCLM (z k)) ^ 2 := funext fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
    rfl
  rw [hsq]
  exact (hre.pow 2).add (him.pow 2)

/-- `ballCoord T` is smooth ($C^\infty$) on $\mathbb{C}^{T-1}$. -/
theorem contDiff_ballCoord (T : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (ballCoord T) := by
  have hadd : ContDiff ℝ (⊤ : ℕ∞) (fun u : Fin (T - 1) → ℂ => 1 + euclidNormSq (T - 1) u) :=
    contDiff_const.add (contDiff_euclidNormSq_main (T - 1))
  have hpos : ∀ u : Fin (T - 1) → ℂ, 1 + euclidNormSq (T - 1) u ≠ 0 :=
    fun u => by linarith [euclidNormSq_nonneg u]
  have hsqrt : ContDiff ℝ (⊤ : ℕ∞)
      (fun u : Fin (T - 1) → ℂ => Real.sqrt (1 + euclidNormSq (T - 1) u)) :=
    hadd.sqrt hpos
  have hinv : ContDiff ℝ (⊤ : ℕ∞)
      (fun u : Fin (T - 1) → ℂ => (Real.sqrt (1 + euclidNormSq (T - 1) u))⁻¹) :=
    hsqrt.inv fun u => (Real.sqrt_pos.2 (by linarith [euclidNormSq_nonneg u])).ne'
  have hc : ContDiff ℝ (⊤ : ℕ∞)
      (fun u : Fin (T - 1) → ℂ =>
        (((Real.sqrt (1 + euclidNormSq (T - 1) u))⁻¹ : ℝ) : ℂ)) :=
    (Complex.ofRealCLM.contDiff (n := (⊤ : ℕ∞))).comp hinv
  exact contDiff_pi.2 fun k => hc.mul
    ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin (T - 1)) (φ := fun _ => ℂ) k).contDiff
      (n := (⊤ : ℕ∞)))

/-- `chartOfBall T` is smooth ($C^\infty$) on $\mathbb{B}_{\mathbb{C}^{T-1}}(0, 1)$. -/
theorem contDiffOn_chartOfBall (T : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (chartOfBall T) (complexUnitBall (T - 1)) := by
  have hsub : ContDiff ℝ (⊤ : ℕ∞) (fun w : Fin (T - 1) → ℂ => 1 - euclidNormSq (T - 1) w) :=
    contDiff_const.sub (contDiff_euclidNormSq_main (T - 1))
  have hne : ∀ w ∈ complexUnitBall (T - 1), 1 - euclidNormSq (T - 1) w ≠ 0 := fun w hw =>
    (sub_pos.2 ((mem_complexUnitBall_iff_normSq w).1 hw)).ne'
  have hsqrt : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w : Fin (T - 1) → ℂ => Real.sqrt (1 - euclidNormSq (T - 1) w))
      (complexUnitBall (T - 1)) :=
    hsub.contDiffOn.sqrt hne
  have hinv : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w : Fin (T - 1) → ℂ => (Real.sqrt (1 - euclidNormSq (T - 1) w))⁻¹)
      (complexUnitBall (T - 1)) :=
    hsqrt.inv fun w hw =>
      (Real.sqrt_pos.2 (sub_pos.2 ((mem_complexUnitBall_iff_normSq w).1 hw))).ne'
  have hc : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun w : Fin (T - 1) → ℂ => (((Real.sqrt (1 - euclidNormSq (T - 1) w))⁻¹ : ℝ) : ℂ))
      (complexUnitBall (T - 1)) :=
    (Complex.ofRealCLM.contDiff (n := (⊤ : ℕ∞))).comp_contDiffOn hinv
  refine contDiffOn_pi.2 fun k => ?_
  have hfun : (fun w => chartOfBall T w k) =
      fun w => w k * (((Real.sqrt (1 - euclidNormSq (T - 1) w))⁻¹ : ℝ) : ℂ) := by
    ext1 w
    rw [chartOfBall_apply, Complex.ofReal_inv, div_eq_mul_inv]
  rw [hfun]
  exact ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin (T - 1)) (φ := fun _ => ℂ) k).contDiff
    (n := (⊤ : ℕ∞))).contDiffOn.mul hc

/-- **Section 3.1 Property (2) ($C^\infty$ smoothness of $\vartheta_3$)**: for `2 ≤ T`,
$\vartheta_3$ is $C^\infty$ on $\mathbb{B}_{\mathbb{C}^{T-1}}(0, 1)$ into
$\mathbb{G}(1, \mathbb{C}^T)$ equipped with the pulled-back projective manifold structure. -/
theorem contMDiffOn_vartheta3 {T : ℕ} (hT : 2 ≤ T) :
    let _ : ChartedSpace (Fin (T - 1) → ℂ) (TauCeti.finiteGrassmannian ℂ 1 T) :=
      (grassmannianProjHomeomorph T hT).pullbackChartedSpace
    ContMDiffOn 𝓘(ℝ, Fin (T - 1) → ℂ) 𝓘(ℝ, Fin (T - 1) → ℂ) (⊤ : ℕ∞)
      (vartheta3 T (by omega)) (complexUnitBall (T - 1)) := by
  intro _
  let Φ := (grassmannianProjHomeomorph T hT).pullbackDiffeomorph
    𝓘(ℝ, Fin (T - 1) → ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞)
  have hchart_symm :
      ContMDiff 𝓘(ℝ, Fin (T - 1) → ℂ) 𝓘(ℝ, Fin (T - 1) → ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞)
        (Projectivization.affineChart (K := ℂ) (0 : Fin ((T - 1) + 1))).symm := by
    rw [← contMDiffOn_univ]
    simpa using contMDiffOn_symm_of_mem_maximalAtlas
      (Projectivization.affineOpenPartialHomeomorph_mem_maximalAtlas
        (I := 𝓘(ℝ, Fin (T - 1) → ℂ)) (r := ((⊤ : ℕ∞) : WithTop ℕ∞)) 0)
  have hcomp :
      ContMDiffOn 𝓘(ℝ, Fin (T - 1) → ℂ) 𝓘(ℝ, Fin (T - 1) → ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun w => Φ.symm ((Projectivization.affineChart (K := ℂ) (0 : Fin ((T - 1) + 1))).symm
          (chartOfBall T w)))
        (complexUnitBall (T - 1)) :=
    (Φ.symm.contMDiff.comp hchart_symm).comp_contMDiffOn (contDiffOn_chartOfBall T).contMDiffOn
  refine hcomp.congr fun w hw => ?_
  rw [Homeomorph.coe_pullbackDiffeomorph_symm,
    ← vartheta3_ballCoord hT (chartOfBall T w), ballCoord_chartOfBall hw]

/-- **Section 3.1 Property (2) ($C^\infty$ smoothness of $\vartheta$)**: for `2 ≤ T`,
$\vartheta : \mathcal{I} \to \mathbb{G}(1, \mathbb{C}^T)$ is $C^\infty$ on the open unit
hypercube $\mathcal{I}$. -/
theorem contMDiffOn_vartheta {T : ℕ} (hT : 2 ≤ T) :
    let _ : ChartedSpace (Fin (T - 1) → ℂ) (TauCeti.finiteGrassmannian ℂ 1 T) :=
      (grassmannianProjHomeomorph T hT).pullbackChartedSpace
    ContMDiffOn 𝓘(ℝ, HypercubePoint T) 𝓘(ℝ, Fin (T - 1) → ℂ) (⊤ : ℕ∞)
      (vartheta T hT) (hypercubeOpen T) := by
  intro _
  have h12 :
      ContMDiffOn 𝓘(ℝ, HypercubePoint T) 𝓘(ℝ, Fin (T - 1) → ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun p => vartheta2 T (vartheta1 T p)) (hypercubeOpen T) :=
    ((contDiff_vartheta2 hT).contDiffOn.comp (contDiffOn_vartheta1 T) (mapsTo_univ _ _)).contMDiffOn
  exact ((contMDiffOn_vartheta3 hT).comp h12
    fun _ _ => vartheta2_mem_complexUnitBall hT _).congr fun p _ => vartheta_def T hT p

/-- **Section 3.1 Property (2) ($C^\infty$ smoothness of $\vartheta^{-1}$)**: for `2 ≤ T`,
$\vartheta^{-1}$ is $C^\infty$ on the open image $\vartheta(\mathcal{I})$. -/
theorem contMDiffOn_varthetaInv {T : ℕ} (hT : 2 ≤ T) :
    let _ : ChartedSpace (Fin (T - 1) → ℂ) (TauCeti.finiteGrassmannian ℂ 1 T) :=
      (grassmannianProjHomeomorph T hT).pullbackChartedSpace
    ContMDiffOn 𝓘(ℝ, Fin (T - 1) → ℂ) 𝓘(ℝ, HypercubePoint T) (⊤ : ℕ∞)
      (varthetaInv T hT) (vartheta T hT '' hypercubeOpen T) := by
  intro _
  let Φ := (grassmannianProjHomeomorph T hT).pullbackDiffeomorph
    𝓘(ℝ, Fin (T - 1) → ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞)
  have hchart :
      ContMDiffOn 𝓘(ℝ, Fin (T - 1) → ℂ) 𝓘(ℝ, Fin (T - 1) → ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞)
        (Projectivization.affineChart (K := ℂ) (0 : Fin ((T - 1) + 1)))
        (Projectivization.affineOpen (K := ℂ) (0 : Fin ((T - 1) + 1))) := by
    simpa using contMDiffOn_of_mem_maximalAtlas
      (Projectivization.affineOpenPartialHomeomorph_mem_maximalAtlas
        (I := 𝓘(ℝ, Fin (T - 1) → ℂ)) (r := ((⊤ : ℕ∞) : WithTop ℕ∞)) 0)
  have h12 : ContDiff ℝ (⊤ : ℕ∞) (fun u : Fin (T - 1) → ℂ =>
      vartheta1Inv T (vartheta2Inv T (ballCoord T u))) :=
    (contDiff_vartheta1Inv T).comp
      ((contDiffOn_vartheta2Inv hT).comp_contDiff (contDiff_ballCoord T)
        (ballCoord_mem_complexUnitBall T))
  have hmaps : MapsTo (Φ : TauCeti.finiteGrassmannian ℂ 1 T → ℙ ℂ (Fin ((T - 1) + 1) → ℂ))
      (vartheta T hT '' hypercubeOpen T)
      (Projectivization.affineOpen (K := ℂ) (0 : Fin ((T - 1) + 1))) := by
    intro X hX
    rw [Homeomorph.coe_pullbackDiffeomorph]
    rwa [← Set.mem_preimage, grassmannianProjHomeomorph_preimage_affineOpen hT]
  refine (h12.contMDiff.comp_contMDiffOn
    (hchart.comp Φ.contMDiff.contMDiffOn hmaps)).congr fun X _ => ?_
  dsimp only [Φ, Function.comp_apply]
  rw [Homeomorph.coe_pullbackDiffeomorph, varthetaInv_def]

/-! ### 3. Section 3.1 Property (3): Constant Jacobian of $\vartheta$ -/

private lemma clm_det_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : E →L[ℝ] E) : (A.comp B).det = A.det * B.det :=
  LinearMap.det_comp (A : E →ₗ[ℝ] E) (B : E →ₗ[ℝ] E)

private lemma clm_det_conj {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) (f : E →L[ℝ] E) :
    (e.toContinuousLinearMap.comp (f.comp e.symm.toContinuousLinearMap)).det = f.det := by
  let eL : E ≃ₗ[ℝ] F := e.toLinearEquiv
  change LinearMap.det ((eL : E →ₗ[ℝ] F) ∘ₗ (f : E →ₗ[ℝ] E) ∘ₗ (eL.symm : F →ₗ[ℝ] E)) =
    LinearMap.det (f : E →ₗ[ℝ] E)
  exact LinearMap.det_conj (f : E →ₗ[ℝ] E) eL

private lemma isOpen_hypercubeOpen (T : ℕ) : IsOpen (hypercubeOpen T) := by
  have heq : hypercubeOpen T =
      (⋂ k : Fin (T - 1), {p : HypercubePoint T | p.1 k ∈ Ioo (0 : ℝ) 1}) ∩
        (⋂ k : Fin (T - 1), {p : HypercubePoint T | p.2 k ∈ Ioo (0 : ℝ) 1}) := by
    ext p
    simp [mem_hypercubeOpen_iff]
  rw [heq]
  exact (isOpen_iInter_of_finite fun k =>
    isOpen_Ioo.preimage ((continuous_apply k).comp continuous_fst)).inter
    (isOpen_iInter_of_finite fun k =>
      isOpen_Ioo.preimage ((continuous_apply k).comp continuous_snd))

private theorem absDet_fderiv_gaussianHalfInv_complex {w : ℂ}
    (hw_re : w.re ∈ Ioo (0 : ℝ) 1) (hw_im : w.im ∈ Ioo (0 : ℝ) 1) :
    let φ : ℂ → ℂ := fun z => ⟨gaussianHalfInv z.re, gaussianHalfInv z.im⟩
    |(fderiv ℝ φ w).det| = Real.pi * Real.exp (‖φ w‖ ^ 2) := by
  intro φ
  let d1 := √Real.pi * Real.exp (gaussianHalfInv w.re ^ 2)
  let d2 := √Real.pi * Real.exp (gaussianHalfInv w.im ^ 2)
  have hd1 : HasDerivAt gaussianHalfInv d1 w.re := hasDerivAt_gaussianHalfInv hw_re
  have hd2 : HasDerivAt gaussianHalfInv d2 w.im := hasDerivAt_gaussianHalfInv hw_im
  let M : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (d1 • ContinuousLinearMap.id ℝ ℝ).prodMap (d2 • ContinuousLinearMap.id ℝ ℝ)
  let e : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM
  let L : ℂ →L[ℝ] ℂ :=
    e.symm.toContinuousLinearMap.comp (M.comp e.toContinuousLinearMap)
  have hφ : HasFDerivAt φ L w := by
    have hre := hd1.hasFDerivAt.comp w Complex.reCLM.hasFDerivAt
    have him := hd2.hasFDerivAt.comp w Complex.imCLM.hasFDerivAt
    refine (e.symm.hasFDerivAt.comp w (hre.prodMk him)).congr_fderiv ?_
    ext z
    simp [L, M, e, mul_comm]
  have hdet : (fderiv ℝ φ w).det = Real.pi * Real.exp (‖φ w‖ ^ 2) := by
    rw [hφ.fderiv]
    dsimp only [L]
    have hLdet : (e.symm.toContinuousLinearMap.comp (M.comp e.toContinuousLinearMap)).det =
        M.det := by
      simpa using clm_det_conj e.symm M
    rw [hLdet, ContinuousLinearMap.det]
    simp only [M, ContinuousLinearMap.coe_prodMap, LinearMap.det_prodMap,
      ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id, LinearMap.det_smul,
      LinearMap.det_id, mul_one, Module.finrank_self, pow_one]
    have hpi : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
    have hnorm : ‖φ w‖ ^ 2 = gaussianHalfInv w.re ^ 2 + gaussianHalfInv w.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
    rw [hnorm, Real.exp_add]
    calc (√Real.pi * Real.exp (gaussianHalfInv w.re ^ 2)) *
          (√Real.pi * Real.exp (gaussianHalfInv w.im ^ 2))
        = (√Real.pi * √Real.pi) *
            (Real.exp (gaussianHalfInv w.re ^ 2) * Real.exp (gaussianHalfInv w.im ^ 2)) := by
          ring
      _ = Real.pi * (Real.exp (gaussianHalfInv w.re ^ 2) *
            Real.exp (gaussianHalfInv w.im ^ 2)) := by rw [hpi]
  rw [hdet, abs_of_pos (by positivity)]

/-- **Section 3.1 Property (3) (Jacobian of $\vartheta_1$)**: for $p \in \mathcal{I}$, the real
Jacobian determinant of $\vartheta_1 \circ (\mathrm{splitComplexEquiv}\ (T - 1))^{-1}$ at
$\mathrm{splitComplexEquiv}\ (T - 1)\ p$ equals $\pi^{T-1} e^{\|\vartheta_1(p)\|_2^2}$. -/
theorem absDet_fderiv_vartheta1 {T : ℕ} {p : HypercubePoint T} (hp : p ∈ hypercubeOpen T) :
    let e := splitComplexEquiv (T - 1)
    |(fderiv ℝ (vartheta1 T ∘ e.symm) (e p)).det| =
      Real.pi ^ (T - 1) * Real.exp (euclidNormSq (T - 1) (vartheta1 T p)) := by
  intro e
  let φ : ℂ → ℂ := fun w => ⟨gaussianHalfInv w.re, gaussianHalfInv w.im⟩
  have hcomp : (vartheta1 T ∘ e.symm) = fun z (k : Fin (T - 1)) => φ (z k) := by
    funext z k
    rfl
  rw [hcomp]
  have hmem := (mem_hypercubeOpen_iff p).1 hp
  have hdiff : ∀ k : Fin (T - 1),
      DifferentiableAt ℝ φ (e p k) := fun k => by
    have hd1 := (hasDerivAt_gaussianHalfInv (hmem.1 k)).hasFDerivAt.comp (e p k)
      Complex.reCLM.hasFDerivAt
    have hd2 := (hasDerivAt_gaussianHalfInv (hmem.2 k)).hasFDerivAt.comp (e p k)
      Complex.imCLM.hasFDerivAt
    exact (Complex.equivRealProdCLM.symm.hasFDerivAt.comp (e p k) (hd1.prodMk hd2)).differentiableAt
  have hfderiv : fderiv ℝ (fun z (k : Fin (T - 1)) => φ (z k)) (e p) =
      ContinuousLinearMap.pi fun k =>
        (fderiv ℝ φ (e p k)).comp
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin (T - 1)) (φ := fun _ => ℂ) k) := by
    refine HasFDerivAt.fderiv (hasFDerivAt_pi.2 fun k => ?_)
    exact (hdiff k).hasFDerivAt.comp (e p)
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin (T - 1)) (φ := fun _ => ℂ) k).hasFDerivAt
  have hdet_eq : (fderiv ℝ (fun z (k : Fin (T - 1)) => φ (z k)) (e p)).det =
      ∏ k : Fin (T - 1), (fderiv ℝ φ (e p k)).det := by
    rw [hfderiv]
    exact LinearMap.det_pi fun k => (fderiv ℝ φ (e p k) : ℂ →ₗ[ℝ] ℂ)
  rw [hdet_eq, Finset.abs_prod]
  have hterm : ∀ k : Fin (T - 1), |(fderiv ℝ φ (e p k)).det| =
      Real.pi * Real.exp (‖vartheta1 T p k‖ ^ 2) := fun k => by
    have hre : (e p k).re ∈ Ioo (0 : ℝ) 1 := hmem.1 k
    have him : (e p k).im ∈ Ioo (0 : ℝ) 1 := hmem.2 k
    have h := absDet_fderiv_gaussianHalfInv_complex hre him
    simpa only [φ, e, splitComplexEquiv_apply, vartheta1_apply] using h
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, ← euclidNormSq_def]

/-- **Section 3.1 Property (3) (Constant Jacobian of $\vartheta_2 \circ \vartheta_1$)**: for
`2 ≤ T` and every $p \in \mathcal{I}$, the real Jacobian determinant of $\vartheta_2 \circ
\vartheta_1$ (read in Euclidean coordinates on $\mathbb{C}^{T-1}$) is identically equal to the
constant $\pi^{T-1} / \Gamma(T)$. -/
theorem absDet_fderiv_vartheta2_comp_vartheta1 {T : ℕ} (hT : 2 ≤ T) {p : HypercubePoint T}
    (hp : p ∈ hypercubeOpen T) :
    let e := splitComplexEquiv (T - 1)
    |(fderiv ℝ (vartheta2 T ∘ vartheta1 T ∘ e.symm) (e p)).det| =
      Real.pi ^ (T - 1) / Real.Gamma T := by
  intro e
  have hdiff1 : DifferentiableAt ℝ (vartheta1 T ∘ e.symm) (e p) := by
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (vartheta1 T ∘ e.symm) (e.symm ⁻¹' hypercubeOpen T) :=
      (contDiffOn_vartheta1 T).comp e.symm.contDiff.contDiffOn (fun _ h => h)
    have hopen : IsOpen (e.symm ⁻¹' hypercubeOpen T) :=
      (isOpen_hypercubeOpen T).preimage e.symm.continuous
    have hep : e p ∈ e.symm ⁻¹' hypercubeOpen T := by
      simpa [e.symm_apply_apply] using hp
    exact (h1.differentiableOn (by simp) (e p) hep).differentiableAt (hopen.mem_nhds hep)
  have hdiff2 : DifferentiableAt ℝ (vartheta2 T) (vartheta1 T p) :=
    (contDiff_vartheta2 hT).differentiable (by simp) (vartheta1 T p)
  have hcomp : fderiv ℝ (vartheta2 T ∘ (vartheta1 T ∘ e.symm)) (e p) =
      (fderiv ℝ (vartheta2 T) (vartheta1 T p)).comp (fderiv ℝ (vartheta1 T ∘ e.symm) (e p)) := by
    have h := hdiff2.hasFDerivAt.comp (e p) hdiff1.hasFDerivAt
    simpa [e.symm_apply_apply] using h.fderiv
  have hfun : (vartheta2 T ∘ vartheta1 T ∘ e.symm) = vartheta2 T ∘ (vartheta1 T ∘ e.symm) := rfl
  rw [hfun, hcomp, clm_det_comp, abs_mul,
    absDet_fderiv_vartheta2 hT (vartheta1 T p), absDet_fderiv_vartheta1 hp]
  have hexp : Real.exp (-euclidNormSq (T - 1) (vartheta1 T p)) *
      Real.exp (euclidNormSq (T - 1) (vartheta1 T p)) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc (Real.exp (-euclidNormSq (T - 1) (vartheta1 T p)) / Real.Gamma T) *
        (Real.pi ^ (T - 1) * Real.exp (euclidNormSq (T - 1) (vartheta1 T p)))
      = (Real.exp (-euclidNormSq (T - 1) (vartheta1 T p)) *
          Real.exp (euclidNormSq (T - 1) (vartheta1 T p))) *
          (Real.pi ^ (T - 1) / Real.Gamma T) := by ring
    _ = Real.pi ^ (T - 1) / Real.Gamma T := by rw [hexp, one_mul]

private lemma matRpow_fin_one_neg_half {r : ℝ} (hr : 0 < r) :
    matRpow (Matrix.diagonal (fun _ : Fin 1 => (r : ℂ))) (-(1 / 2 : ℝ)) =
      Matrix.diagonal (fun _ : Fin 1 => (((Real.sqrt r)⁻¹ : ℝ) : ℂ)) := by
  have hD : (Matrix.diagonal (fun _ : Fin 1 => (r : ℂ))).PosDef :=
    Matrix.PosDef.diagonal fun _ => Complex.zero_lt_real.2 hr
  let L : Matrix (Fin 1) (Fin 1) ℂ := Matrix.diagonal fun _ => ((Real.log r : ℝ) : ℂ)
  have hL : L.IsHermitian := by
    ext i j
    fin_cases i
    fin_cases j
    simp [L]
  have hexpL : NormedSpace.exp L = Matrix.diagonal (fun _ : Fin 1 => (r : ℂ)) := by
    rw [Matrix.exp_diagonal]
    ext i j
    fin_cases i
    fin_cases j
    simp only [Matrix.diagonal_apply_eq, Pi.exp_def]
    exact (RCLike.exp_ofReal (Real.log r)).trans (congrArg Complex.ofReal (Real.exp_log hr))
  have hlog : cfc Real.log (Matrix.diagonal (fun _ : Fin 1 => (r : ℂ))) = L := by
    rw [← hexpL, hL.cfc_log_exp]
  rw [matRpow_eq_exp_smul_cfc_log hD, hlog]
  have hsL : (-(1 / 2 : ℝ)) • L =
      Matrix.diagonal fun _ : Fin 1 => (((-(1 / 2 : ℝ) * Real.log r : ℝ)) : ℂ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [L, Complex.real_smul]
  rw [hsL, Matrix.exp_diagonal]
  ext i j
  fin_cases i
  fin_cases j
  simp only [Matrix.diagonal_apply_eq, Pi.exp_def]
  refine (RCLike.exp_ofReal (-(1 / 2) * Real.log r)).trans (congrArg (algebraMap ℝ ℂ) ?_)
  rw [mul_comm, ← Real.rpow_def_of_pos hr, Real.rpow_neg hr.le, ← Real.sqrt_eq_rpow]
  rfl

private def colVecCLEMain (q : ℕ) : Matrix (Fin q) (Fin 1) ℂ ≃L[ℝ] (Fin q → ℂ) where
  toFun W k := W k 0
  invFun w := Matrix.of fun k _ => w k
  left_inv W := by
    ext k j
    fin_cases j
    rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_pi fun k => continuous_apply 0 |>.comp (continuous_apply k)
  continuous_invFun := continuous_pi fun k => continuous_pi fun _ => continuous_apply k

private lemma chartOfBall_eq_colVecCLE_thetaMatrixInv {T : ℕ} {w : Fin (T - 1) → ℂ}
    (hw : w ∈ complexUnitBall (T - 1)) :
    chartOfBall T w =
      colVecCLEMain (T - 1) (thetaMatrixInv ((colVecCLEMain (T - 1)).symm w)) := by
  let W := (colVecCLEMain (T - 1)).symm w
  have hgram : (1 : Matrix (Fin 1) (Fin 1) ℂ) - Wᴴ * W =
      Matrix.diagonal (fun _ : Fin 1 => ((1 - euclidNormSq (T - 1) w : ℝ) : ℂ)) := by
    ext i j
    fin_cases i
    fin_cases j
    have h0 : (⟨0, Nat.zero_lt_one⟩ : Fin 1) = 0 := rfl
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply_eq, euclidNormSq_def, W, colVecCLEMain, h0, Complex.star_def,
      Complex.conj_mul', Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_sum,
      Complex.ofReal_pow]
    rfl
  have hpos : 0 < 1 - euclidNormSq (T - 1) w :=
    sub_pos.2 ((mem_complexUnitBall_iff_normSq w).1 hw)
  ext k
  rw [chartOfBall_apply]
  change w k / (Real.sqrt (1 - euclidNormSq (T - 1) w) : ℂ) =
    (W * matRpow ((1 : Matrix (Fin 1) (Fin 1) ℂ) - Wᴴ * W) (-(1 / 2 : ℝ))) k 0
  rw [hgram, matRpow_fin_one_neg_half hpos, Matrix.mul_diagonal]
  change w k / (Real.sqrt (1 - euclidNormSq (T - 1) w) : ℂ) =
    w k * (((Real.sqrt (1 - euclidNormSq (T - 1) w))⁻¹ : ℝ) : ℂ)
  rw [Complex.ofReal_inv, div_eq_mul_inv]

/-- **Section 3.1 Property (3) (Jacobian of `chartOfBall`)**: for `1 ≤ T` and
$\mathbf{w} \in \mathbb{B}_{\mathbb{C}^{T-1}}(0, 1)$,
$|\det D(\mathrm{chartOfBall}\ T)(\mathbf{w})| = (1 - \|\mathbf{w}\|_2^2)^{-T}$. -/
theorem absDet_fderiv_chartOfBall {T : ℕ} (hT : 1 ≤ T) {w : Fin (T - 1) → ℂ}
    (hw : w ∈ complexUnitBall (T - 1)) :
    |(fderiv ℝ (chartOfBall T) w).det| = (1 - euclidNormSq (T - 1) w) ^ (-(T : ℝ)) := by
  let e := colVecCLEMain (T - 1)
  have hopen_ball : IsOpen (complexUnitBall (T - 1)) :=
    isOpen_lt (continuous_norm.comp (PiLp.continuous_toLp 2 (fun _ : Fin (T - 1) => ℂ)))
      continuous_const
  have hev : chartOfBall T =ᶠ[𝓝 w] fun w' => e (thetaMatrixInv (e.symm w')) := by
    filter_upwards [hopen_ball.mem_nhds hw] with w' hw'
    exact chartOfBall_eq_colVecCLE_thetaMatrixInv hw'
  have hW_mem : e.symm w ∈ opUnitBall (T - 1) 1 := by
    rw [mem_opUnitBall_iff]
    have hnorm : matOpNorm (e.symm w) = ‖euclidVec (T - 1) w‖ := by
      rw [matOpNorm_def]
      let M : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin (T - 1)) :=
        (Matrix.toEuclideanLin (𝕜 := ℂ) (m := Fin (T - 1)) (n := Fin 1)).trans
          LinearMap.toContinuousLinearMap (e.symm w)
      change ‖M‖ = ‖euclidVec (T - 1) w‖
      have hMx : ∀ x : EuclideanSpace ℂ (Fin 1), M x = x 0 • euclidVec (T - 1) w := fun x => by
        ext k
        change ((e.symm w) *ᵥ x.ofLp) k = x.ofLp 0 * w k
        simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton]
        change w k * x.ofLp 0 = x.ofLp 0 * w k
        ring
      have hnx : ∀ x : EuclideanSpace ℂ (Fin 1), ‖x‖ = ‖x 0‖ := fun x => by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]
      refine le_antisymm ?_ ?_
      · refine ContinuousLinearMap.opNorm_le_bound M (norm_nonneg _) fun x => ?_
        rw [hMx x, norm_smul, hnx x, mul_comm]
      · let x₀ : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ => (1 : ℂ))
        have hx₀ : ‖x₀‖ = 1 := by
          rw [hnx x₀]
          simp [x₀]
        have hle := M.le_opNorm x₀
        rw [hMx x₀, hx₀, mul_one] at hle
        simpa [x₀] using hle
    rw [hnorm]
    exact (mem_complexUnitBall_iff w).1 hw
  have hdiff_inv : DifferentiableAt ℝ
      (thetaMatrixInv : Matrix (Fin (T - 1)) (Fin 1) ℂ → Matrix (Fin (T - 1)) (Fin 1) ℂ)
      (e.symm w) :=
    (contDiffOn_thetaMatrixInv.differentiableOn (by simp) (e.symm w) hW_mem).differentiableAt
      ((isOpen_opUnitBall (T - 1) 1).mem_nhds hW_mem)
  have hfderiv : fderiv ℝ (chartOfBall T) w =
      e.toContinuousLinearMap.comp
        ((fderiv ℝ thetaMatrixInv (e.symm w)).comp e.symm.toContinuousLinearMap) := by
    rw [hev.fderiv_eq]
    exact (e.hasFDerivAt.comp w (hdiff_inv.hasFDerivAt.comp w e.symm.hasFDerivAt)).fderiv
  rw [hfderiv, clm_det_conj e (fderiv ℝ thetaMatrixInv (e.symm w)),
    absDet_fderiv_thetaMatrixInv hT hW_mem]
  have hgram : (1 : Matrix (Fin 1) (Fin 1) ℂ) - (e.symm w)ᴴ * (e.symm w) =
      Matrix.diagonal (fun _ : Fin 1 => ((1 - euclidNormSq (T - 1) w : ℝ) : ℂ)) := by
    ext i j
    fin_cases i
    fin_cases j
    have h0 : (⟨0, Nat.zero_lt_one⟩ : Fin 1) = 0 := rfl
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply_eq, euclidNormSq_def, e, colVecCLEMain, h0, Complex.star_def,
      Complex.conj_mul', Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_sum,
      Complex.ofReal_pow]
    rfl
  rw [hgram, Matrix.det_fin_one, Matrix.diagonal_apply_eq, Complex.ofReal_re]

/-- **Section 3.1 Property (3) (Affine-chart Jacobian of $\vartheta$)**: for `2 ≤ T` and
$p \in \mathcal{I}$, the real Jacobian determinant of $\vartheta$ read in the standard `0`-th
projective affine chart equals $(1 + \|u(p)\|_2^2)^T \cdot (\pi^{T-1} / \Gamma(T))$. -/
theorem absDet_fderiv_chart_vartheta {T : ℕ} (hT : 2 ≤ T) {p : HypercubePoint T}
    (hp : p ∈ hypercubeOpen T) :
    let e := splitComplexEquiv (T - 1)
    let chart0 : TauCeti.finiteGrassmannian ℂ 1 T → Fin (T - 1) → ℂ :=
      fun X => Projectivization.affineChart (K := ℂ) (0 : Fin ((T - 1) + 1))
        (grassmannianProjHomeomorph T hT X)
    |(fderiv ℝ (fun z => chart0 (vartheta T hT (e.symm z))) (e p)).det| =
      (1 + euclidNormSq (T - 1) (chart0 (vartheta T hT p))) ^ (T : ℝ) *
        (Real.pi ^ (T - 1) / Real.Gamma T) := by
  intro e chart0
  let g12 : (Fin (T - 1) → ℂ) → (Fin (T - 1) → ℂ) := vartheta2 T ∘ vartheta1 T ∘ e.symm
  have hopen1 : IsOpen (e.symm ⁻¹' hypercubeOpen T) :=
    (isOpen_hypercubeOpen T).preimage e.symm.continuous
  have hep : e p ∈ e.symm ⁻¹' hypercubeOpen T := by
    simpa [e.symm_apply_apply] using hp
  have hdiff12 : DifferentiableAt ℝ g12 (e p) := by
    have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (vartheta1 T ∘ e.symm) (e.symm ⁻¹' hypercubeOpen T) :=
      (contDiffOn_vartheta1 T).comp e.symm.contDiff.contDiffOn (fun _ h => h)
    have h12 : ContDiffOn ℝ (⊤ : ℕ∞) g12 (e.symm ⁻¹' hypercubeOpen T) :=
      (contDiff_vartheta2 hT).contDiffOn.comp h1 (mapsTo_univ _ _)
    exact (h12.differentiableOn (by simp) (e p) hep).differentiableAt (hopen1.mem_nhds hep)
  let w := vartheta2 T (vartheta1 T p)
  have hw_ball : w ∈ complexUnitBall (T - 1) := vartheta2_mem_complexUnitBall hT _
  have hopen_ball : IsOpen (complexUnitBall (T - 1)) :=
    isOpen_lt (continuous_norm.comp (PiLp.continuous_toLp 2 (fun _ : Fin (T - 1) => ℂ)))
      continuous_const
  have hdiff3 : DifferentiableAt ℝ (chartOfBall T) w :=
    ((contDiffOn_chartOfBall T).differentiableOn (by simp) w hw_ball).differentiableAt
      (hopen_ball.mem_nhds hw_ball)
  have hev : (fun z => chart0 (vartheta T hT (e.symm z))) =ᶠ[𝓝 (e p)]
      fun z => chartOfBall T (g12 z) := by
    filter_upwards [hopen1.mem_nhds hep] with z _
    have hwz : vartheta2 T (vartheta1 T (e.symm z)) ∈ complexUnitBall (T - 1) :=
      vartheta2_mem_complexUnitBall hT _
    dsimp only [chart0, g12, Function.comp_apply]
    rw [vartheta_def]
    exact affineChart_grassmannianProjHomeomorph_vartheta3 hT hwz
  have hg12p : g12 (e p) = w := by
    simp [g12, w, e.symm_apply_apply]
  have hfderiv : fderiv ℝ (fun z => chart0 (vartheta T hT (e.symm z))) (e p) =
      (fderiv ℝ (chartOfBall T) w).comp (fderiv ℝ g12 (e p)) := by
    rw [hev.fderiv_eq, ← hg12p]
    exact (hdiff3.hasFDerivAt.comp (e p) hdiff12.hasFDerivAt).fderiv
  rw [hfderiv, clm_det_comp, abs_mul,
    absDet_fderiv_chartOfBall (by omega) hw_ball,
    absDet_fderiv_vartheta2_comp_vartheta1 hT hp]
  have hchart_p : chart0 (vartheta T hT p) = chartOfBall T w := by
    dsimp only [chart0, w]
    rw [vartheta_def]
    exact affineChart_grassmannianProjHomeomorph_vartheta3 hT hw_ball
  have hrel : (1 - euclidNormSq (T - 1) w)⁻¹ = 1 + euclidNormSq (T - 1) (chartOfBall T w) := by
    have hlt : euclidNormSq (T - 1) w < 1 := (mem_complexUnitBall_iff_normSq w).1 hw_ball
    set s := Real.sqrt (1 - euclidNormSq (T - 1) w)
    have hs_pos : 0 < s := Real.sqrt_pos.2 (sub_pos.2 hlt)
    have hs_sq : s ^ 2 = 1 - euclidNormSq (T - 1) w := Real.sq_sqrt (sub_pos.2 hlt).le
    have hnorm : euclidNormSq (T - 1) (chartOfBall T w) = euclidNormSq (T - 1) w / s ^ 2 := by
      rw [euclidNormSq_def, euclidNormSq_def, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [chartOfBall_apply, norm_div, Complex.norm_real, Real.norm_of_nonneg hs_pos.le, div_pow]
    rw [hnorm, ← hs_sq]
    have hs2_ne : s ^ 2 ≠ 0 := (sq_pos_of_pos hs_pos).ne'
    field_simp
    linarith
  have hpos1 : 0 ≤ 1 - euclidNormSq (T - 1) w :=
    (sub_pos.2 ((mem_complexUnitBall_iff_normSq w).1 hw_ball)).le
  rw [hchart_p, Real.rpow_neg hpos1, ← Real.inv_rpow hpos1, hrel]

/-- Fubini–Study Riemannian Jacobian of $\vartheta : \mathcal{I} \to \mathbb{G}(1, \mathbb{C}^T)$
at $p \in \mathcal{I}$, combining the affine-chart Jacobian determinant with the Fubini–Study
volume element $\det(\mathbf{I}_1 + \mathbf{u}^{\mathrm{H}}\mathbf{u})^{-T} =
(1 + \|\mathbf{u}\|_2^2)^{-T}$. -/
def fubiniStudyJacobian (T : ℕ) (hT : 2 ≤ T) (p : HypercubePoint T) : ℝ :=
  let e := splitComplexEquiv (T - 1)
  let chart0 : TauCeti.finiteGrassmannian ℂ 1 T → Fin (T - 1) → ℂ :=
    fun X => Projectivization.affineChart (K := ℂ) (0 : Fin ((T - 1) + 1))
      (grassmannianProjHomeomorph T hT X)
  (1 + euclidNormSq (T - 1) (chart0 (vartheta T hT p))) ^ (-(T : ℝ)) *
    |(fderiv ℝ (fun z => chart0 (vartheta T hT (e.symm z))) (e p)).det|

/-- Definitional formula for `fubiniStudyJacobian`. -/
theorem fubiniStudyJacobian_def (T : ℕ) (hT : 2 ≤ T) (p : HypercubePoint T) :
    fubiniStudyJacobian T hT p =
      let e := splitComplexEquiv (T - 1)
      let chart0 : TauCeti.finiteGrassmannian ℂ 1 T → Fin (T - 1) → ℂ :=
        fun X => Projectivization.affineChart (K := ℂ) (0 : Fin ((T - 1) + 1))
          (grassmannianProjHomeomorph T hT X)
      (1 + euclidNormSq (T - 1) (chart0 (vartheta T hT p))) ^ (-(T : ℝ)) *
        |(fderiv ℝ (fun z => chart0 (vartheta T hT (e.symm z))) (e p)).det| := by
  rfl

/-- **Section 3.1 Property (3) (Constant Fubini–Study Jacobian of $\vartheta$)**: for `2 ≤ T` and
every $p \in \mathcal{I}$, the Fubini–Study Jacobian of $\vartheta$ at $p$ equals the constant
$\pi^{T-1} / \Gamma(T)$. -/
theorem fubiniStudyJacobian_vartheta_eq_const {T : ℕ} (hT : 2 ≤ T) {p : HypercubePoint T}
    (hp : p ∈ hypercubeOpen T) :
    fubiniStudyJacobian T hT p = Real.pi ^ (T - 1) / Real.Gamma T := by
  rw [fubiniStudyJacobian_def]
  dsimp only
  rw [absDet_fderiv_chart_vartheta hT hp]
  set u := Projectivization.affineChart (K := ℂ) (0 : Fin ((T - 1) + 1))
    (grassmannianProjHomeomorph T hT (vartheta T hT p))
  have hpos : (0 : ℝ) < 1 + euclidNormSq (T - 1) u := by linarith [euclidNormSq_nonneg u]
  rw [← mul_assoc, ← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero, one_mul]

/-! ### 4. Section 3.5 Theorem 1 (`th:genproj`), Appendix C, Volume, and Non-Vacuity -/

/-- Pushing `hypercubeMeasure T` forward along $\vartheta : \mathcal{I} \to
\mathbb{G}(1, \mathbb{C}^T)$ (`2 ≤ T`) yields the uniform probability measure
`grassmannianHaarMeasure 1 T`. -/
theorem map_vartheta_hypercubeMeasure {T : ℕ} (hT : 2 ≤ T) :
    (hypercubeMeasure T).map (vartheta T hT) = grassmannianHaarMeasure 1 T (by omega) := by
  have hcomp : vartheta T hT = vartheta3 T (by omega) ∘ (vartheta2 T ∘ vartheta1 T) := by
    funext p
    rw [vartheta_def, Function.comp_apply, Function.comp_apply]
  rw [hcomp, ← Measure.map_map (continuous_vartheta3 T (by omega)).measurable
    ((contDiff_vartheta2 hT).continuous.measurable.comp (measurable_vartheta1 T)),
    ← Measure.map_map (contDiff_vartheta2 hT).continuous.measurable (measurable_vartheta1 T),
    map_vartheta1_hypercubeMeasure T, map_vartheta2_properComplexGaussianMeasure hT,
    (measurePreserving_vartheta3 T (by omega)).map_eq]

/-- **Theorem 1 (`th:genproj`, measure-preserving map form)**: for `2 ≤ T`,
$\vartheta = \vartheta_3 \circ \vartheta_2 \circ \vartheta_1$ is measure-preserving from
`(HypercubePoint T, hypercubeMeasure T)` to `(TauCeti.finiteGrassmannian ℂ 1 T,
grassmannianHaarMeasure 1 T)`. -/
theorem measurePreserving_vartheta {T : ℕ} (hT : 2 ≤ T) :
    MeasurePreserving (vartheta T hT) (hypercubeMeasure T)
      (grassmannianHaarMeasure 1 T (by omega)) := by
  have hmeas : Measurable (vartheta T hT) := by
    rw [funext (vartheta_def T hT)]
    exact (continuous_vartheta3 T (by omega)).measurable.comp
      ((contDiff_vartheta2 hT).continuous.measurable.comp (measurable_vartheta1 T))
  exact ⟨hmeas, map_vartheta_hypercubeMeasure hT⟩

/-- **Theorem 1 (`th:genproj`, `HasLaw` form)**: if $(\mathbf{a}, \mathbf{b})$ is uniformly
distributed on $\mathcal{I}$ (`hypercubeMeasure T`), then $\vartheta(\mathbf{a}, \mathbf{b})$ is
uniformly distributed on $\mathbb{G}(1, \mathbb{C}^T)$ (`grassmannianHaarMeasure 1 T`). -/
theorem hasLaw_vartheta_hypercubeMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ} (hT : 2 ≤ T) {X : Ω → HypercubePoint T} (hX : HasLaw X (hypercubeMeasure T) P) :
    HasLaw (fun ω => vartheta T hT (X ω)) (grassmannianHaarMeasure 1 T (by omega)) P :=
  (HasLaw.mk (measurePreserving_vartheta hT).measurable.aemeasurable
    (map_vartheta_hypercubeMeasure hT)).fun_comp hX

/-- **Theorem 1 (`th:genproj`, i.i.d. coordinate form)**: for a noncoherent SIMO system with
coherence time `2 ≤ T` and independent uniform random variables
$a_1, \ldots, a_{T-1}, b_1, \ldots, b_{T-1} \sim \mathcal{U}(0, 1)$, the point
$\vartheta(\mathbf{a}, \mathbf{b}) = \left[\sqrt{1 - \|\mathbf{w}\|_2^2},
\mathbf{w}^{\mathrm{T}}\right]^{\mathrm{T}}$ with
$\mathbf{w} = \mathbf{z} f_{T-1}(\|\mathbf{z}\|_2)$ and
$z_k = F^{-1}(a_k) + j F^{-1}(b_k)$ is uniformly distributed in $\mathbb{G}(1, \mathbb{C}^T)$. -/
theorem theorem_genproj_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ} (hT : 2 ≤ T) {a b : Fin (T - 1) → Ω → ℝ}
    (hindep : iIndepFun (Sum.elim a b) P)
    (ha : ∀ k, HasLaw (a k) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hb : ∀ k, HasLaw (b k) (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω => vartheta T hT (fun k => a k ω, fun k => b k ω))
      (grassmannianHaarMeasure 1 T (by omega)) P := by
  have htwo := lemma_twofold T hindep ha hb
  have hw := hasLaw_vartheta2_properComplexGaussian hT htwo.2.2.2.2
  have hϑ3 := hasLaw_vartheta3_unitBallMeasure (by omega : 1 ≤ T) hw
  simpa only [vartheta_def] using hϑ3

/-- **Theorem 1 (`th:genproj`) & Appendix C (`app_th1`) — Integral Identity**: for `2 ≤ T` and
any measurable function $G : \mathbb{G}(1, \mathbb{C}^T) \to E$ into a real Banach space,
$$\int_{[\mathbf{x}] \in \mathbb{G}(1, \mathbb{C}^T)} G([\mathbf{x}])\,d[\mathbf{x}] =
\int_{(\mathbf{a}, \mathbf{b}) \in \mathcal{I}} G(\vartheta(\mathbf{a}, \mathbf{b}))
\,d(\mathbf{a}, \mathbf{b})$$
with respect to `grassmannianHaarMeasure 1 T` and `hypercubeMeasure T`. -/
theorem theorem_genproj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℕ} (hT : 2 ≤ T) {G : TauCeti.finiteGrassmannian ℂ 1 T → E}
    (hG : AEStronglyMeasurable G (grassmannianHaarMeasure 1 T (by omega))) :
    ∫ X, G X ∂(grassmannianHaarMeasure 1 T (by omega)) =
      ∫ p, G (vartheta T hT p) ∂(hypercubeMeasure T) := by
  have hmp := measurePreserving_vartheta hT
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hG)]

private theorem finrank_real_complexEuclidean_main (d : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℂ (Fin d)) = 2 * d := by
  let e : EuclideanSpace ℂ (Fin d) ≃ₗ[ℝ] (Fin d → ℂ) :=
    (WithLp.linearEquiv 2 ℂ (Fin d → ℂ)).restrictScalars ℝ
  rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Complex.finrank_real_complex, smul_eq_mul, mul_comm]

/-- Closed-form Euclidean volume of the complex open unit ball $\mathbb{B}_{\mathbb{C}^d}(0, 1)$:
$\mathrm{Vol}(\mathbb{B}_{\mathbb{C}^d}(0, 1)) = \pi^d / \Gamma(d + 1)$. -/
theorem volume_complexUnitBall_eq (d : ℕ) :
    (volume : Measure (Fin d → ℂ)) (complexUnitBall d) =
      ENNReal.ofReal (Real.pi ^ d / Real.Gamma (d + 1)) := by
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℂ)).symm
  have hmp : MeasurePreserving e volume volume :=
    PiLp.volume_preserving_symm_measurableEquiv_toLp (fun _ : Fin d => ℂ)
  have hvol_real : volume.real (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) =
      Real.pi ^ d / Real.Gamma (d + 1) := by
    rw [TauCeti.volume_real_unitBall, finrank_real_complexEuclidean_main d]
    have hdiv : ((2 * d : ℕ) : ℝ) / 2 = (d : ℝ) := by
      push_cast
      ring
    rw [hdiv, Real.rpow_natCast]
  have hmeas_ball : MeasurableSet (complexUnitBall d) :=
    (isOpen_lt (continuous_norm.comp (PiLp.continuous_toLp 2 (fun _ : Fin d => ℂ)))
      continuous_const).measurableSet
  have hpre : e ⁻¹' complexUnitBall d = Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 := by
    ext x
    rw [Set.mem_preimage, mem_complexUnitBall_iff]
    change ‖(MeasurableEquiv.toLp 2 (Fin d → ℂ)) (e x)‖ < 1 ↔
      x ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1
    rw [MeasurableEquiv.apply_symm_apply, mem_ball_zero_iff]
  have hvol_eq : (volume : Measure (Fin d → ℂ)) (complexUnitBall d) =
      volume (Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1) := by
    rw [← hmp.map_eq, Measure.map_apply e.measurable hmeas_ball, hpre]
  rw [hvol_eq, ← ofReal_measureReal measure_ball_lt_top.ne, hvol_real]

/-- Closed-form volume of the rank-`1` complex Grassmannian $\mathbb{G}(1, \mathbb{C}^T)$
(`1 ≤ T`): $\mathrm{Vol}(\mathbb{G}(1, \mathbb{C}^T)) = \pi^{T-1} / \Gamma(T)$. -/
theorem grassmannianVolumeMeasure_one_univ_eq {T : ℕ} (hT : 1 ≤ T) :
    grassmannianVolumeMeasure 1 T hT Set.univ =
      ENNReal.ofReal (Real.pi ^ (T - 1) / Real.Gamma T) := by
  let q := T - 1
  let e1 : (Fin 1 → ℂ) ≃ᵐ ℂ := MeasurableEquiv.funUnique (Fin 1) ℂ
  have he1 : MeasurePreserving e1 (Measure.pi fun _ : Fin 1 => (volume : Measure ℂ))
      (volume : Measure ℂ) :=
    MeasureTheory.volume_preserving_funUnique (Fin 1) ℂ
  let φ : Matrix (Fin q) (Fin 1) ℂ → (Fin q → ℂ) := fun W k => W k 0
  have hmp_col : MeasurePreserving φ (matrixLebesgueMeasure q 1)
      (volume : Measure (Fin q → ℂ)) := by
    rw [matrixLebesgueMeasure_def, MeasureTheory.volume_pi]
    exact MeasureTheory.measurePreserving_pi
      (fun _ : Fin q => Measure.pi fun _ : Fin 1 => (volume : Measure ℂ))
      (fun _ : Fin q => (volume : Measure ℂ)) (fun _ => he1)
  have hpre : φ ⁻¹' complexUnitBall q = opUnitBall q 1 := by
    ext W
    rw [Set.mem_preimage, mem_complexUnitBall_iff, mem_opUnitBall_iff, matOpNorm_def]
    let M : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin q) :=
      (Matrix.toEuclideanLin (𝕜 := ℂ) (m := Fin q) (n := Fin 1)).trans
        LinearMap.toContinuousLinearMap W
    change ‖euclidVec q (φ W)‖ < 1 ↔ ‖M‖ < 1
    have hMx : ∀ x : EuclideanSpace ℂ (Fin 1), M x = x 0 • euclidVec q (φ W) := fun x => by
      ext k
      change (W *ᵥ x.ofLp) k = x.ofLp 0 * φ W k
      simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, φ]
      ring
    have hnx : ∀ x : EuclideanSpace ℂ (Fin 1), ‖x‖ = ‖x 0‖ := fun x => by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]
    have hnorm_eq : ‖M‖ = ‖euclidVec q (φ W)‖ := by
      refine le_antisymm ?_ ?_
      · refine ContinuousLinearMap.opNorm_le_bound M (norm_nonneg _) fun x => ?_
        rw [hMx x, norm_smul, hnx x, mul_comm]
      · let x₀ : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ => (1 : ℂ))
        have hx₀ : ‖x₀‖ = 1 := by
          rw [hnx x₀]
          simp [x₀]
        have hle := M.le_opNorm x₀
        rw [hMx x₀, hx₀, mul_one] at hle
        simpa [x₀] using hle
    rw [hnorm_eq]
  have hmeas_cball : MeasurableSet (complexUnitBall q) :=
    (isOpen_lt (continuous_norm.comp (PiLp.continuous_toLp 2 (fun _ : Fin q => ℂ)))
      continuous_const).measurableSet
  rw [grassmannianVolumeMeasure_univ_eq 1 T hT, ← hpre,
    ← Measure.map_apply hmp_col.measurable hmeas_cball, hmp_col.map_eq,
    volume_complexUnitBall_eq q]
  have hT_eq : ((q : ℕ) : ℝ) + 1 = (T : ℝ) := by
    rw [Nat.cast_sub hT, Nat.cast_one, sub_add_cancel]
  rw [hT_eq]

/-- **Appendix C (`app_th1`) Volume-Normalized Integral Identity**: for `2 ≤ T` and any
measurable function $G : \mathbb{G}(1, \mathbb{C}^T) \to E$ into a real Banach space,
$$\frac{1}{\mathrm{Vol}(\mathbb{G}(1, \mathbb{C}^T))}
\int_{[\mathbf{x}] \in \mathbb{G}(1, \mathbb{C}^T)} G([\mathbf{x}])\,d[\mathbf{x}] =
\int_{(\mathbf{a}, \mathbf{b}) \in \mathcal{I}} G(\vartheta(\mathbf{a}, \mathbf{b}))
\,d(\mathbf{a}, \mathbf{b}).$$ -/
theorem theorem_genproj_volume_form {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℕ} (hT : 2 ≤ T) {G : TauCeti.finiteGrassmannian ℂ 1 T → E}
    (hG : AEStronglyMeasurable G (grassmannianHaarMeasure 1 T (by omega))) :
    (grassmannianVolumeMeasure 1 T (by omega) Set.univ).toReal⁻¹ •
        ∫ X, G X ∂(grassmannianVolumeMeasure 1 T (by omega)) =
      ∫ p, G (vartheta T hT p) ∂(hypercubeMeasure T) := by
  set c := matrixLebesgueMeasure (T - 1) 1 (opUnitBall (T - 1) 1)
  have hc_pos : 0 < c.toReal :=
    ENNReal.toReal_pos (matrixLebesgueMeasure_opUnitBall_pos (T - 1) 1).ne'
      (matrixLebesgueMeasure_opUnitBall_lt_top (T - 1) 1).ne
  rw [grassmannianVolumeMeasure_univ_eq 1 T (by omega), grassmannianVolumeMeasure_eq_smul_haar,
    integral_smul_measure, inv_smul_smul₀ hc_pos.ne']
  exact theorem_genproj hT hG

/-- **Intended-domain non-vacuity check**: for `T = 2` (and `T = 3`), `B = 2`, and `α = 1 / 4`,
the hypotheses of the open hypercube domain, Grass-Lattice grid, Grass-Lattice codebook, open image
of $\vartheta$, left-inverse law $\vartheta^{-1}(\vartheta(p_0)) = p_0$, noiseless SIMO recovery
`decodeSIMO 2 2 (by omega) (1 / 4) (codewordVec 2 (by omega) p₀) = p₀`, and strict positivity of
`minChordalDist` at `T = 3, B = 2` (`256` codewords) are simultaneously satisfied. -/
theorem intended_domain_nonvacuity_example :
    let p₀ : HypercubePoint 2 := (fun _ => 1 / 4, fun _ => 1 / 4)
    p₀ ∈ hypercubeOpen 2 ∧
      p₀ ∈ grassLatticeGrid 2 2 (1 / 4) ∧
      vartheta 2 (by omega) p₀ ∈ grassLatticeCodebook 2 2 (by omega) (1 / 4) ∧
      vartheta 2 (by omega) p₀ ∈ vartheta 2 (by omega) '' hypercubeOpen 2 ∧
      varthetaInv 2 (by omega) (vartheta 2 (by omega) p₀) = p₀ ∧
      decodeSIMO 2 2 (by omega) (1 / 4) (codewordVec 2 (by omega) p₀) = p₀ ∧
      0 < minChordalDist 3 2 (by omega) (by omega) (1 / 4) := by
  intro p₀
  have hp_open : p₀ ∈ hypercubeOpen 2 := by
    rw [mem_hypercubeOpen_iff]
    constructor <;> intro _ <;> dsimp only [p₀] <;> norm_num
  have hp_grid : p₀ ∈ grassLatticeGrid 2 2 (1 / 4) := by
    rw [mem_grassLatticeGrid_iff]
    constructor <;> intro _ <;> refine mem_latticeSet_iff.mpr ⟨0, ?_⟩ <;>
      dsimp only [p₀] <;> norm_num [latticePoint_def]
  refine ⟨hp_open, hp_grid, vartheta_mem_grassLatticeCodebook (by omega) hp_grid,
    ⟨p₀, hp_open, rfl⟩, varthetaInv_vartheta (by omega) hp_open, ?_,
    minChordalDist_pos (by omega) (by omega) (by norm_num) (by norm_num)⟩
  have hrec := decodeSIMO_smul_codewordVec (T := 2) (B := 2) (α := 1 / 4)
    (by omega) (by omega) (by norm_num) (by norm_num) hp_grid (one_ne_zero (α := ℂ))
  simpa only [one_smul] using hrec

end Papers.arxiv_2209_04172
