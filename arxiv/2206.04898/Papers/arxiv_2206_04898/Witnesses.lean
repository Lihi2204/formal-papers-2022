module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Venkatesha, H. Aruna Kumara, "Quasi
   Yamabe Solitons on 3-Dimensional Contact Metric Manifolds with Q\varphi=\varphi Q",
   arXiv:2206.04898, https://arxiv.org/abs/2206.04898, DOI: https://doi.org/10.46298/cm.9695.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Contact.SasakianSphere
public import Papers.arxiv_2206_04898.MainTheorems
public import TauCeti.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Hessian.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Isometry.LeviCivita
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Non-Vacuity Witnesses and Statement Counterexamples

Establishes joint satisfiability of the main theorem hypotheses and verifies the concrete
counterexamples documented in `README.md#formalization-notes`:

- `witness_theorem_1_1_stdSphere`: the standard Sasakian 3-sphere
  `(S³, stdSphereSasakianStructure 1)` with `V = ξ` and `λ = 6` jointly satisfies all hypotheses of
  `theorem_1_1_yamabeSoliton`, and is non-flat (`R ≠ 0`).
- `witness_theorem_1_2_stdSphere`: the same `S³` with constant potential `f = 0`, `λ = 6`, `m = 1`
  jointly satisfies all hypotheses of `theorem_1_2_quasiYamabeGradientSoliton` and
  `theorem_1_2_yamabeGradientSoliton`, and is non-flat.
- `counterexample_theorem_1_2_nonGradient_yamabeSoliton_stdSphere`: `(S³, ξ, λ = 6)` is a compact
  connected 3D Sasakian (`Q φ = φ Q`) manifold admitting a non-trivial (`V ≠ 0`), non-gradient
  Yamabe soliton (`m = ∞` limit) while remaining non-flat, demonstrating why Theorem 1.2
  requires the gradient hypothesis in the `m = ∞` limit.
- `upperHemisphereS3`, `upperHemisphereSasakian`, `upperHemispherePotential`,
  `counterexample_remark_upperHemisphere`: on the connected open upper hemisphere
  `U = {p ∈ S³ | 0 < p₀}`, the restricted Sasakian structure gives a connected 3D contact metric
  manifold with `Q φ = φ Q`, constant scalar curvature `r = 6`, and a quasi Yamabe gradient
  soliton `f(p) = -log(p₀)` (`λ = 5`, `m = 1`) that is neither flat nor constant, refuting
  Remark 3.3 (`484.tex:231-233`) when `tr l = 2(r - λ) / m` and `r = 3 tr l`.
- `witness_isQuasiYamabeSoliton_upperHemisphere`: nonzero non-collapse witness for
  `IsQuasiYamabeSoliton` via `mgradient (𝓡 3) upperHemispherePotential ≠ 0`.

## Source correspondence
- `484.tex` (`arXiv:2206.04898v2`):
  - Section 1 / 3.1 (`484.tex:61-63`): `witness_theorem_1_1_stdSphere`.
  - Section 1 / 3.2 (`484.tex:65-67`): `witness_theorem_1_2_stdSphere`,
    `counterexample_theorem_1_2_nonGradient_yamabeSoliton_stdSphere`.
  - Section 3 (Remark 3.3, `484.tex:231-233`): `upperHemisphereS3`, `upperHemisphereSasakian`,
    `upperHemispherePotential`, `counterexample_remark_upperHemisphere`,
    `witness_isQuasiYamabeSoliton_upperHemisphere`.

## Formalization Notes
Formal counterexamples and non-vacuity witnesses for `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_04898

open Bundle CovariantDerivative Metric TauCeti TauCeti.Manifold TopologicalSpace VectorField
open scoped ContDiff Manifold TauCeti Topology

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

section SphereWitnesses

private theorem ricciOperator_stdSphere_one
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (u : TangentSpace (𝓡 3) p) :
    ricciOperator (𝓡 3) p u = (2 : ℝ) • u := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_ricciOperator, ricciTensor_sphere, inner_smul_left, RCLike.conj_to_real]
  norm_num

/-- The standard Sasakian structure on `S³` satisfies `Q φ = φ Q`. -/
theorem ricciCommutesPhi_stdSphereSasakianStructure_one :
    RicciCommutesPhi (stdSphereSasakianStructure 1) := by
  rw [ricciCommutesPhi_def]
  intro p u
  rw [ricciOperator_stdSphere_one, ricciOperator_stdSphere_one, map_smul]

/-- The round unit 3-sphere `S³` is everywhere non-flat (`R_p ≠ 0` at every `p : S³`). -/
theorem nonflat_stdSphere_one (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (leviCivitaConnection (𝓡 3)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).curvatureTensor p ≠ 0 := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨b, _, _, _, _⟩ := (stdSphereSasakianStructure 1).exists_phiOrthonormalBasis hdim p
  intro hR
  have hval := congrArg (fun T ↦ T (b 0) (b 1) (b 1)) hR
  rw [LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply, curvatureTensor_sphere,
    b.inner_eq_one, one_smul, b.inner_eq_zero (by decide : (0 : Fin 3) ≠ 1), zero_smul,
    sub_zero] at hval
  have hb0 : b 0 ≠ 0 := by
    intro h0
    have h1 := b.inner_eq_one 0
    rw [h0, inner_zero_left] at h1
    exact zero_ne_one h1
  exact hb0 hval

/-- Joint non-vacuity witness for Theorem 1.1 (`theorem_1_1_yamabeSoliton`, `m = ∞`): on
`(S³, stdSphereSasakianStructure 1)`, `V = ξ` and `λ = 6` satisfy all hypotheses of Theorem 1.1,
and `S³` is non-flat. -/
theorem witness_theorem_1_1_stdSphere :
    let S := stdSphereSasakianStructure 1
    S.IsContactMetric ∧
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 ∧
      RicciCommutesPhi S ∧
      IsYamabeSoliton (𝓡 3) S.ξ 6 ∧
      S.ξ ≠ 0 ∧
      (∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ∃ t : ℝ, S.ξ p = t • S.ξ p) ∧
      (∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (leviCivitaConnection (𝓡 3)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).curvatureTensor p ≠ 0) := by
  set S := stdSphereSasakianStructure 1
  have hc : S.IsContactMetric := isContactMetric_stdSphereSasakianStructure 1
  have hk : S.IsKContact := isKContact_stdSphereSasakianStructure 1
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hsol : IsYamabeSoliton (𝓡 3) S.ξ 6 := by
    rw [isYamabeSoliton_def]
    refine ⟨S.contMDiff_ξ, fun p u v ↦ ?_⟩
    have hkill := ((isKillingField_iff_lieDerivMetric_eq_zero (I := 𝓡 3)
      (V := S.ξ)).1 hk.2).2 p
    have hr : (leviCivitaConnection (𝓡 3)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).scalarCurvature p = 6 := by
      rw [scalarCurvature_sphere]
      norm_num
    rw [hkill, zero_apply, zero_apply, hr]
    norm_num
  have hξ_ne : S.ξ ≠ 0 := by
    let p₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
      ⟨EuclideanSpace.single 0 1, by simp⟩
    intro h0
    have hnorm := S.norm_ξ p₀
    rw [h0, Pi.zero_apply, norm_zero] at hnorm
    linarith
  exact ⟨hc, hdim, ricciCommutesPhi_stdSphereSasakianStructure_one, hsol, hξ_ne,
    fun p ↦ ⟨1, (one_smul ℝ _).symm⟩, nonflat_stdSphere_one⟩

/-- Joint non-vacuity witness for Theorem 1.2 (`theorem_1_2_quasiYamabeGradientSoliton` and
`theorem_1_2_yamabeGradientSoliton`): on compact connected `S³`, `f = 0`, `λ = 6`, `m = 1`
satisfies all hypotheses, while `S³` is non-flat. -/
theorem witness_theorem_1_2_stdSphere :
    let S := stdSphereSasakianStructure 1
    S.IsContactMetric ∧
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 ∧
      RicciCommutesPhi S ∧
      IsQuasiYamabeGradientSoliton (𝓡 3)
        (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ (0 : ℝ)) 6 1 ∧
      IsYamabeGradientSoliton (𝓡 3)
        (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ (0 : ℝ)) 6 ∧
      (∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (leviCivitaConnection (𝓡 3)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).curvatureTensor p ≠ 0) := by
  set S := stdSphereSasakianStructure 1
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hr : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (leviCivitaConnection (𝓡 3)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).scalarCurvature p = 6 := fun p ↦ by
    rw [scalarCurvature_sphere]
    norm_num
  have hhess : ∀ (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (u v : TangentSpace (𝓡 3) p),
      hessian (𝓡 3) (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ (0 : ℝ))
        p u v = 0 := fun p u v ↦ by
    have hfun : (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ (0 : ℝ)) =
        fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦
          inner ℝ (0 : EuclideanSpace ℝ (Fin 4)) (q : EuclideanSpace ℝ (Fin 4)) := by
      funext q
      rw [inner_zero_left]
    rw [hfun, hessian_inner_coe_sphere, inner_zero_left, neg_zero, zero_mul]
  have hdm : ∀ (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (u : TangentSpace (𝓡 3) p),
      mvfderiv (𝓡 3) (fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ (0 : ℝ))
        p u = 0 := fun p u ↦ by
    rw [mvfderiv_const, zero_apply]
  refine ⟨isContactMetric_stdSphereSasakianStructure 1, hdim,
    ricciCommutesPhi_stdSphereSasakianStructure_one,
    (isQuasiYamabeGradientSoliton_def (𝓡 3) _ 6 1).mpr
      ⟨one_ne_zero, contMDiff_const, fun p u v ↦ ?_⟩,
    (isYamabeGradientSoliton_def (𝓡 3) _ 6).mpr ⟨contMDiff_const, fun p u v ↦ ?_⟩,
    nonflat_stdSphere_one⟩
  · rw [hhess, hr, hdm, hdm]
    ring
  · rw [hhess, hr]
    ring

/-- **Counterexample for Theorem 1.2 without the gradient assumption (`m = ∞`)**:
the compact connected 3-dimensional Sasakian sphere `S³` (`Q φ = φ Q`) admits the non-gradient
Yamabe soliton `(S.ξ, λ = 6)`, which is neither trivial (`S.ξ ≠ 0`) nor flat (`R ≠ 0`). This shows
why Theorem 1.2 holds in general only for *gradient* solitons (`IsQuasiYamabeGradientSoliton` /
`IsYamabeGradientSoliton`, as in Section 3.2) or finite `m ≠ 0` constant-scalar / collinear
solitons (`theorem_1_2_nonGradient_constScalar`, `theorem_1_2_nonGradient_collinear`). -/
theorem counterexample_theorem_1_2_nonGradient_yamabeSoliton_stdSphere :
    let S := stdSphereSasakianStructure 1
    S.IsContactMetric ∧
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 ∧
      RicciCommutesPhi S ∧
      IsYamabeSoliton (𝓡 3) S.ξ 6 ∧
      (∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (leviCivitaConnection (𝓡 3)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).curvatureTensor p ≠ 0) ∧
      S.ξ ≠ 0 := by
  have hw := witness_theorem_1_1_stdSphere
  exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.2.2, hw.2.2.2.2.1⟩

end SphereWitnesses

section RemarkCounterexample

/-- The open upper hemisphere `U = {p ∈ S³ | 0 < p₀}` in the unit 3-sphere `S³`. -/
@[nolint defsWithUnderscore]
def upperHemisphereS3 : Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨{p | 0 < (p : EuclideanSpace ℝ (Fin 4)) 0},
    isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp
      continuous_subtype_val)⟩

/-- Membership characterization for `upperHemisphereS3`. -/
theorem upperHemisphereS3_def (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    p ∈ upperHemisphereS3 ↔ 0 < (p : EuclideanSpace ℝ (Fin 4)) 0 := by exact Iff.rfl

private theorem upperHemisphereS3_isLocalRiemannianIsometry :
    IsLocalRiemannianIsometry (𝓡 3) (𝓡 3)
      (Subtype.val : upperHemisphereS3 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) where
  contMDiff := contMDiff_subtype_val
  isInvertible_mfderiv x := ⟨tangentSpaceOpenEquiv (I := 𝓡 3) x, (mfderiv_subtype_val x).symm⟩
  inner_mfderiv x v w := by
    rw [mfderiv_subtype_val, inner_tangentSpace_open upperHemisphereS3 x v w]
    rfl

/-- The open upper hemisphere `upperHemisphereS3` is connected (`PreconnectedSpace`). -/
theorem preconnectedSpace_upperHemisphereS3 :
    PreconnectedSpace upperHemisphereS3 := by
  let e₀ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_pos : 0 < e₀ 0 := by simp [e₀]
  let base : upperHemisphereS3 := ⟨⟨e₀, by simp [he₀_norm]⟩, he₀_pos⟩
  have hjoined : ∀ p : upperHemisphereS3, Joined p base := by
    intro p
    let v : ℝ → EuclideanSpace ℝ (Fin 4) :=
      fun t ↦ (1 - t) • (p.1 : EuclideanSpace ℝ (Fin 4)) + t • e₀
    have hv_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (v t) 0 := by
      intro t ht
      have hp0 : 0 < (p.1 : EuclideanSpace ℝ (Fin 4)) 0 := p.2
      have hvt : (v t) 0 = (1 - t) * (p.1 : EuclideanSpace ℝ (Fin 4)) 0 + t * 1 := by
        simp [v, e₀]
      rw [hvt]
      rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · norm_num
      · have h1 : 0 < (1 - t) * (p.1 : EuclideanSpace ℝ (Fin 4)) 0 :=
          mul_pos (sub_pos.mpr ht1) hp0
        have h2 : 0 ≤ t * 1 := mul_nonneg ht.1 zero_le_one
        linarith
    have hv_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, v t ≠ 0 := by
      intro t ht h0
      have hpos := hv_pos t ht
      rw [h0, PiLp.zero_apply] at hpos
      exact lt_irrefl 0 hpos
    let γ : unitInterval → upperHemisphereS3 := fun t ↦
      ⟨⟨NormedSpace.normalize (v t), mem_sphere_zero_iff_norm.mpr
        (NormedSpace.norm_normalize_eq_one_iff.mpr (hv_ne t t.2))⟩, by
        have hnv : 0 < ‖v t‖ := norm_pos_iff.mpr (hv_ne t t.2)
        have hpos := hv_pos t t.2
        change 0 < (‖v t‖⁻¹ • v t) 0
        rw [PiLp.smul_apply, smul_eq_mul]
        exact mul_pos (inv_pos.mpr hnv) hpos⟩
    have hv_cont : Continuous fun t : unitInterval ↦ v t :=
      ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const)
    have hnorm_cont : Continuous fun t : unitInterval ↦ NormedSpace.normalize (v t) := by
      have hne_norm : ∀ t : unitInterval, ‖v t‖ ≠ 0 :=
        fun t ↦ norm_ne_zero_iff.mpr (hv_ne t t.2)
      exact (hv_cont.norm.inv₀ hne_norm).smul hv_cont
    have hγ_cont : Continuous γ :=
      Continuous.subtype_mk (Continuous.subtype_mk hnorm_cont _) _
    refine ⟨{ toFun := γ, continuous_toFun := hγ_cont, source' := ?_, target' := ?_ }⟩
    · ext i
      have hp1 : ‖(p.1 : EuclideanSpace ℝ (Fin 4))‖ = 1 := norm_eq_of_mem_sphere p.1
      change (‖v 0‖⁻¹ • v 0) i = (p.1 : EuclideanSpace ℝ (Fin 4)) i
      have hv0 : v 0 = (p.1 : EuclideanSpace ℝ (Fin 4)) := by simp [v]
      rw [hv0, hp1, inv_one, one_smul]
    · ext i
      change (‖v 1‖⁻¹ • v 1) i = e₀ i
      have hv1 : v 1 = e₀ := by simp [v]
      rw [hv1, he₀_norm, inv_one, one_smul]
  have hpc : IsPathConnected (Set.univ : Set upperHemisphereS3) :=
    ⟨base, Set.mem_univ base, fun p _ ↦
      let ⟨γ⟩ := (hjoined p).symm
      ⟨γ, fun _ ↦ Set.mem_univ _⟩⟩
  exact ⟨(IsPathConnected.isConnected hpc).isPreconnected⟩

private noncomputable def stdS3 :
    AlmostContactMetricStructure (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  stdSphereSasakianStructure 1

private theorem isSasakian_stdS3 : stdS3.IsSasakian :=
  isSasakian_stdSphereSasakianStructure 1

private noncomputable def stdBasis4 : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) :=
  (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 4))).reindex
    (finCongr finrank_euclideanSpace_fin)

private noncomputable def heightGradS3 (i : Fin 4) :
    Π q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) q :=
  mgradient (𝓡 3) (fun q ↦ inner ℝ (stdBasis4 i) (q : EuclideanSpace ℝ (Fin 4)))

private theorem contMDiff_heightGradS3 (i : Fin 4) :
    ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (T% (heightGradS3 i)) :=
  contMDiff_mgradient ((innerSL ℝ (stdBasis4 i)).contDiff.contMDiff.comp
    (contMDiff_coe_sphere.of_le le_top))

private noncomputable def heightGradU (i : Fin 4) :
    Π y : upperHemisphereS3, TangentSpace (𝓡 3) y :=
  mpullback (𝓡 3) (𝓡 3) Subtype.val (heightGradS3 i)

private theorem contMDiff_heightGradU (i : Fin 4) :
    ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (T% (heightGradU i)) :=
  upperHemisphereS3_isLocalRiemannianIsometry.contMDiff_mpullback (contMDiff_heightGradS3 i)

private noncomputable def coeffU
    (X : Π x : upperHemisphereS3, TangentSpace (𝓡 3) x) (i : Fin 4)
    (x : upperHemisphereS3) : ℝ :=
  inner ℝ (stdBasis4 i)
    (mvfderiv (𝓡 3)
      ((((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) ∘
        (Subtype.val : upperHemisphereS3 →
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) x (X x))

private theorem contMDiff_coeffU
    {X : Π x : upperHemisphereS3, TangentSpace (𝓡 3) x}
    (hX : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ (T% X))
    (i : Fin 4) :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (coeffU X i) := by
  have hj : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) ∘
        (Subtype.val : upperHemisphereS3 →
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    (contMDiff_coe_sphere.of_le le_top).comp
      (contMDiff_subtype_val (U := upperHemisphereS3))
  exact (innerSL ℝ (stdBasis4 i)).contDiff.contMDiff.comp
    ((hj.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp hX)

private theorem section_eq_sum_heightGradU
    (X : Π x : upperHemisphereS3, TangentSpace (𝓡 3) x) (x : upperHemisphereS3) :
    X x = ∑ i : Fin 4, coeffU X i x • heightGradU i x := by
  let hiso := upperHemisphereS3_isLocalRiemannianIsometry
  apply hiso.mfderiv_injective x
  rw [map_sum]
  simp_rw [map_smul, heightGradU, hiso.mfderiv_apply_mpullback]
  apply injective_mvfderiv_subtypeVal_sphere x.1
  rw [map_sum]
  have hstep : ∀ i : Fin 4,
      mvfderiv (𝓡 3)
          ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
          x.1 (coeffU X i x • heightGradS3 i x.1) =
        coeffU X i x • stdBasis4 i -
          (coeffU X i x * inner ℝ (stdBasis4 i) (x.1 : EuclideanSpace ℝ (Fin 4))) •
            (x.1 : EuclideanSpace ℝ (Fin 4)) := fun i ↦ by
    rw [map_smul, heightGradS3, mvfderiv_coe_mgradient_inner_coe_sphere, smul_sub, smul_smul]
  rw [Finset.sum_congr rfl fun i _ ↦ hstep i, Finset.sum_sub_distrib, ← Finset.sum_smul]
  have hjd : mvfderiv (𝓡 3)
      (((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) ∘
        (Subtype.val : upperHemisphereS3 →
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) x (X x) =
      mvfderiv (𝓡 3)
          ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
          x.1 (mfderiv (𝓡 3) (𝓡 3) Subtype.val x (X x)) := by
    rw [mvfderiv, mfderiv_comp x ((contMDiff_coe_sphere (m := 1) x.1).mdifferentiableAt
      one_ne_zero) ((contMDiff_subtype_val (n := ∞) x).mdifferentiableAt (by simp))]
    rfl
  have hW_sum : ∑ i : Fin 4, coeffU X i x • stdBasis4 i =
      mvfderiv (𝓡 3)
        (((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) ∘
          (Subtype.val : upperHemisphereS3 →
            Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) x (X x) := by
    have hs := stdBasis4.sum_repr' (mvfderiv (𝓡 3)
      (((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) ∘
        (Subtype.val : upperHemisphereS3 →
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) x (X x))
    simpa [coeffU] using hs
  have horth : (∑ i : Fin 4,
      coeffU X i x * inner ℝ (stdBasis4 i) (x.1 : EuclideanSpace ℝ (Fin 4))) = 0 := by
    have h1 : inner ℝ
        (mvfderiv (𝓡 3)
          (((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) ∘
            (Subtype.val : upperHemisphereS3 →
              Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) x (X x))
        (x.1 : EuclideanSpace ℝ (Fin 4)) =
        ∑ i : Fin 4, coeffU X i x * inner ℝ (stdBasis4 i) (x.1 : EuclideanSpace ℝ (Fin 4)) := by
      rw [← hW_sum, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_left]
    rw [← h1, hjd, real_inner_comm, inner_coe_mvfderiv_subtypeVal_sphere]
  rw [hW_sum, horth, zero_smul, sub_zero, hjd]

private noncomputable def upperHemispherePhi (x : upperHemisphereS3) :
    TangentSpace (𝓡 3) x →ₗ[ℝ] TangentSpace (𝓡 3) x where
  toFun u := (tangentSpaceOpenEquiv (I := 𝓡 3) x).symm
    (stdS3.φ x.1 (tangentSpaceOpenEquiv (I := 𝓡 3) x u))
  map_add' u v := by simp only [map_add]
  map_smul' c u := by simp only [map_smul]; rfl

private theorem contMDiff_upperHemispherePhi_apply
    {X : Π x : upperHemisphereS3, TangentSpace (𝓡 3) x}
    (hX : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ (T% X)) :
    ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (T% fun x ↦ upperHemispherePhi x (X x)) := by
  let hiso := upperHemisphereS3_isLocalRiemannianIsometry
  let e := fun x : upperHemisphereS3 ↦ tangentSpaceOpenEquiv (I := 𝓡 3) x
  have hmp : ∀ (q_fn : Π q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      TangentSpace (𝓡 3) q) (x : upperHemisphereS3),
      mpullback (𝓡 3) (𝓡 3) Subtype.val q_fn x = (e x).symm (q_fn x.1) := by
    intro q_fn x
    apply hiso.mfderiv_injective x
    rw [hiso.mfderiv_apply_mpullback, mfderiv_subtype_val]
    simp only [e, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  let term : Fin 4 → Π x : upperHemisphereS3, TangentSpace (𝓡 3) x := fun i x ↦
    coeffU X i x • mpullback (𝓡 3) (𝓡 3) Subtype.val (fun q ↦ stdS3.φ q (heightGradS3 i q)) x
  have hterm : ∀ i : Fin 4,
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ (T% (term i)) := fun i ↦
    (contMDiff_coeffU hX i).smul_section
      (hiso.contMDiff_mpullback (stdS3.contMDiff_φ_apply (contMDiff_heightGradS3 i)))
  have hφ_eq : (T% fun x ↦ upperHemispherePhi x (X x)) =
      T% (((term 0 + term 1) + term 2) + term 3) := by
    funext x
    congr 1
    conv_lhs => rw [section_eq_sum_heightGradU X x]
    rw [map_sum, Fin.sum_univ_four]
    have hitem : ∀ i : Fin 4,
        upperHemispherePhi x (coeffU X i x • heightGradU i x) = term i x := by
      intro i
      have hei : e x (heightGradU i x) = heightGradS3 i x.1 := by
        have h := hiso.mfderiv_apply_mpullback (heightGradS3 i) x
        rwa [mfderiv_subtype_val] at h
      rw [map_smul]
      congr 1
      change (e x).symm (stdS3.φ x.1 (e x (heightGradU i x))) =
        mpullback (𝓡 3) (𝓡 3) Subtype.val (fun q ↦ stdS3.φ q (heightGradS3 i q)) x
      rw [hei, hmp]
    rw [hitem 0, hitem 1, hitem 2, hitem 3]
    rfl
  rw [hφ_eq]
  exact (((hterm 0).add_section (hterm 1)).add_section (hterm 2)).add_section (hterm 3)

private noncomputable def upperHemisphereXi (x : upperHemisphereS3) : TangentSpace (𝓡 3) x :=
  (tangentSpaceOpenEquiv (I := 𝓡 3) x).symm (stdS3.ξ x.1)

private noncomputable def upperHemisphereEta (x : upperHemisphereS3) :
    Module.Dual ℝ (TangentSpace (𝓡 3) x) where
  toFun u := stdS3.η x.1 (tangentSpaceOpenEquiv (I := 𝓡 3) x u)
  map_add' u v := by simp only [map_add]
  map_smul' c u := by simp only [map_smul]; rfl

private theorem upperHemisphereEta_xi (x : upperHemisphereS3) :
    upperHemisphereEta x (upperHemisphereXi x) = 1 := by
  dsimp only [upperHemisphereEta, upperHemisphereXi]
  rw [LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearEquiv.apply_symm_apply, stdS3.η_ξ]

private theorem upperHemispherePhi_apply_phi (x : upperHemisphereS3)
    (u : TangentSpace (𝓡 3) x) :
    upperHemispherePhi x (upperHemispherePhi x u) =
      -u + upperHemisphereEta x u • upperHemisphereXi x := by
  dsimp only [upperHemispherePhi, upperHemisphereEta, upperHemisphereXi]
  rw [LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearEquiv.apply_symm_apply, stdS3.φ_apply_φ,
    map_add, map_neg, map_smul, ContinuousLinearEquiv.symm_apply_apply]
  simp only [LinearMap.coe_mk, AddHom.coe_mk]

private theorem upperHemispherePhi_inner_phi (x : upperHemisphereS3)
    (u v : TangentSpace (𝓡 3) x) :
    inner ℝ (upperHemispherePhi x u) (upperHemispherePhi x v) =
      inner ℝ u v - upperHemisphereEta x u * upperHemisphereEta x v := by
  let hiso := upperHemisphereS3_isLocalRiemannianIsometry
  have he_inn : ∀ a b : TangentSpace (𝓡 3) x,
      inner ℝ (tangentSpaceOpenEquiv (I := 𝓡 3) x a)
        (tangentSpaceOpenEquiv (I := 𝓡 3) x b) = inner ℝ a b := by
    intro a b
    have h := hiso.inner_mfderiv x a b
    rwa [mfderiv_subtype_val] at h
  rw [← he_inn (upperHemispherePhi x u) (upperHemispherePhi x v), ← he_inn u v]
  dsimp only [upperHemispherePhi, upperHemisphereEta]
  rw [LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  exact stdS3.inner_φ_φ x.1 (tangentSpaceOpenEquiv (I := 𝓡 3) x u)
    (tangentSpaceOpenEquiv (I := 𝓡 3) x v)

private theorem contMDiff_upperHemisphereXi :
    ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (T% upperHemisphereXi) := by
  have hξ_eq : (T% upperHemisphereXi) =
      T% (mpullback (𝓡 3) (𝓡 3) Subtype.val stdS3.ξ) := by
    funext x
    congr 1
    symm
    apply upperHemisphereS3_isLocalRiemannianIsometry.mfderiv_injective x
    rw [upperHemisphereS3_isLocalRiemannianIsometry.mfderiv_apply_mpullback, mfderiv_subtype_val]
    exact (ContinuousLinearEquiv.apply_symm_apply (tangentSpaceOpenEquiv (I := 𝓡 3) x)
      (stdS3.ξ x.1)).symm
  have hξ_cm : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (T% fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↦ stdS3.ξ q) :=
    stdS3.contMDiff_ξ
  rw [hξ_eq]
  exact upperHemisphereS3_isLocalRiemannianIsometry.contMDiff_mpullback (V := stdS3.ξ) hξ_cm

/-- The restricted Sasakian almost contact metric structure on `upperHemisphereS3`. -/
@[nolint defsWithUnderscore]
def upperHemisphereSasakian : AlmostContactMetricStructure (𝓡 3) upperHemisphereS3 where
  toAlmostContact x :=
    { φ := upperHemispherePhi x
      ξ := upperHemisphereXi x
      η := upperHemisphereEta x
      η_ξ := upperHemisphereEta_xi x
      φ_apply_φ := upperHemispherePhi_apply_phi x }
  contMDiff_ξ := contMDiff_upperHemisphereXi
  contMDiff_φ_apply _ hX := contMDiff_upperHemispherePhi_apply hX
  inner_φ_φ := upperHemispherePhi_inner_phi

/-- Unfolding formula for `upperHemisphereSasakian.φ`. -/
theorem upperHemisphereSasakian_φ_eq (x : upperHemisphereS3) (u : TangentSpace (𝓡 3) x) :
    upperHemisphereSasakian.φ x u = (tangentSpaceOpenEquiv (I := 𝓡 3) x).symm
      ((stdSphereSasakianStructure 1).φ x.1 (tangentSpaceOpenEquiv (I := 𝓡 3) x u)) := by rfl

/-- Unfolding formula for `upperHemisphereSasakian.ξ`. -/
theorem upperHemisphereSasakian_ξ_eq (x : upperHemisphereS3) :
    upperHemisphereSasakian.ξ x =
      (tangentSpaceOpenEquiv (I := 𝓡 3) x).symm ((stdSphereSasakianStructure 1).ξ x.1) := by rfl

/-- Unfolding formula for `upperHemisphereSasakian.η`. -/
theorem upperHemisphereSasakian_η_eq (x : upperHemisphereS3) (u : TangentSpace (𝓡 3) x) :
    upperHemisphereSasakian.η x u =
      (stdSphereSasakianStructure 1).η x.1 (tangentSpaceOpenEquiv (I := 𝓡 3) x u) := by rfl

private theorem covDerivPhi_stdS3_eq
    {X Y : Π p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) p}
    (hX : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ (T% X))
    (hY : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ (T% Y))
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    stdS3.covDerivPhi X Y p =
      inner ℝ (X p) (Y p) • stdS3.ξ p - stdS3.η p (Y p) • X p :=
  isSasakian_stdS3.covDerivPhi_eq hX hY p

private theorem upperHemisphere_phi_heightGradU (i : Fin 4) :
    (fun y ↦ upperHemisphereSasakian.φ y (heightGradU i y)) =
      mpullback (𝓡 3) (𝓡 3) Subtype.val (fun q ↦ stdS3.φ q (heightGradS3 i q)) := by
  let hiso := upperHemisphereS3_isLocalRiemannianIsometry
  funext y
  apply hiso.mfderiv_injective y
  rw [hiso.mfderiv_apply_mpullback]
  have hei : tangentSpaceOpenEquiv (I := 𝓡 3) y (heightGradU i y) = heightGradS3 i y.1 := by
    have h := hiso.mfderiv_apply_mpullback (heightGradS3 i) y
    rwa [mfderiv_subtype_val] at h
  change mfderiv (𝓡 3) (𝓡 3) Subtype.val y
      ((tangentSpaceOpenEquiv (I := 𝓡 3) y).symm
        (stdS3.φ y.1 (tangentSpaceOpenEquiv (I := 𝓡 3) y (heightGradU i y)))) = _
  rw [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, hei]

private theorem covDerivPhi_upperHemisphere_heightGradU
    {X : Π x : upperHemisphereS3, TangentSpace (𝓡 3) x}
    (i : Fin 4) (x : upperHemisphereS3) :
    upperHemisphereSasakian.covDerivPhi X (heightGradU i) x =
      inner ℝ (X x) (heightGradU i x) • upperHemisphereSasakian.ξ x -
        upperHemisphereSasakian.η x (heightGradU i x) • X x := by
  let hiso := upperHemisphereS3_isLocalRiemannianIsometry
  obtain ⟨X', hX', hX'x⟩ := FiberBundle.exists_contMDiff_section_eq (𝓡 3)
    (EuclideanSpace ℝ (Fin 3)) ∞ (mfderiv (𝓡 3) (𝓡 3) Subtype.val x (X x))
  have hφG_md : MDifferentiableAt (𝓡 3) (𝓡 3).tangent
      (T% fun q ↦ stdS3.φ q (heightGradS3 i q)) x.1 :=
    (stdS3.contMDiff_φ_apply (contMDiff_heightGradS3 i)).contMDiffAt.mdifferentiableAt (by simp)
  have hG_md : MDifferentiableAt (𝓡 3) (𝓡 3).tangent (T% (heightGradS3 i)) x.1 :=
    (contMDiff_heightGradS3 i).contMDiffAt.mdifferentiableAt (by simp)
  apply hiso.mfderiv_injective x
  rw [AlmostContactMetricStructure.covDerivPhi_def, map_sub, upperHemisphere_phi_heightGradU i,
    hiso.mfderiv_leviCivitaConnection_mpullback hφG_md (X x), ← hX'x]
  have hφ_mf : mfderiv (𝓡 3) (𝓡 3) Subtype.val x
      (upperHemisphereSasakian.φ x (leviCivitaConnection (𝓡 3) upperHemisphereS3
        (heightGradU i) x (X x))) =
      stdS3.φ x.1 (leviCivitaConnection (𝓡 3) _ (heightGradS3 i) x.1 (X' x.1)) := by
    have hsub : mfderiv (𝓡 3) (𝓡 3) Subtype.val x (upperHemisphereSasakian.φ x
        (leviCivitaConnection (𝓡 3) upperHemisphereS3 (heightGradU i) x (X x))) =
        stdS3.φ x.1 (mfderiv (𝓡 3) (𝓡 3) Subtype.val x
          (leviCivitaConnection (𝓡 3) upperHemisphereS3 (heightGradU i) x (X x))) := by
      change mfderiv (𝓡 3) (𝓡 3) Subtype.val x
          ((tangentSpaceOpenEquiv (I := 𝓡 3) x).symm
            (stdS3.φ x.1 (tangentSpaceOpenEquiv (I := 𝓡 3) x _))) = _
      rw [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply]
    rw [hsub, heightGradU, hiso.mfderiv_leviCivitaConnection_mpullback hG_md (X x), ← hX'x]
  rw [hφ_mf, ← stdS3.covDerivPhi_def X' (heightGradS3 i) x.1,
    covDerivPhi_stdS3_eq hX' (contMDiff_heightGradS3 i) x.1]
  have hG_eq : heightGradS3 i x.1 =
      mfderiv (𝓡 3) (𝓡 3) Subtype.val x (heightGradU i x) := by
    rw [heightGradU, hiso.mfderiv_apply_mpullback]
  have hinn : inner ℝ (X' x.1) (heightGradS3 i x.1) = inner ℝ (X x) (heightGradU i x) := by
    rw [hX'x, hG_eq]
    exact upperHemisphereS3_isLocalRiemannianIsometry.inner_mfderiv x (X x) (heightGradU i x)
  have hξ_mf : mfderiv (𝓡 3) (𝓡 3) Subtype.val x (upperHemisphereSasakian.ξ x) =
      stdS3.ξ x.1 := by
    rw [mfderiv_subtype_val]
    exact ContinuousLinearEquiv.apply_symm_apply (tangentSpaceOpenEquiv (I := 𝓡 3) x)
      (stdS3.ξ x.1)
  have hη_mf : upperHemisphereSasakian.η x (heightGradU i x) =
      stdS3.η x.1 (heightGradS3 i x.1) := by
    change stdS3.η x.1 (tangentSpaceOpenEquiv (I := 𝓡 3) x (heightGradU i x)) = _
    have h : tangentSpaceOpenEquiv (I := 𝓡 3) x (heightGradU i x) = heightGradS3 i x.1 := by
      have h1 := hiso.mfderiv_apply_mpullback (heightGradS3 i) x
      rwa [mfderiv_subtype_val] at h1
    rw [h]
  rw [map_sub, map_smul, map_smul, hinn, hξ_mf, hη_mf, hX'x]

private theorem covDerivPhi_upperHemisphere_coeff_heightGradU
    (X : Π x : upperHemisphereS3, TangentSpace (𝓡 3) x)
    {Y : Π x : upperHemisphereS3, TangentSpace (𝓡 3) x}
    (hY : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ (T% Y))
    (i : Fin 4) (x : upperHemisphereS3) :
    upperHemisphereSasakian.covDerivPhi X (coeffU Y i • heightGradU i) x =
      (coeffU Y i x * inner ℝ (X x) (heightGradU i x)) • upperHemisphereSasakian.ξ x -
        (coeffU Y i x * upperHemisphereSasakian.η x (heightGradU i x)) • X x := by
  rw [upperHemisphereSasakian.covDerivPhi_smul_right X (contMDiff_coeffU hY i)
      (contMDiff_heightGradU i) x,
    covDerivPhi_upperHemisphere_heightGradU i x, smul_sub, smul_smul, smul_smul]

private theorem covDerivPhi_upperHemisphere_expand4
    (X : Π x : upperHemisphereS3, TangentSpace (𝓡 3) x)
    {Y : Π x : upperHemisphereS3, TangentSpace (𝓡 3) x}
    (hY : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ (T% Y))
    (x : upperHemisphereS3) :
    upperHemisphereSasakian.covDerivPhi X Y x =
      upperHemisphereSasakian.covDerivPhi X (coeffU Y 0 • heightGradU 0) x +
        upperHemisphereSasakian.covDerivPhi X (coeffU Y 1 • heightGradU 1) x +
        upperHemisphereSasakian.covDerivPhi X (coeffU Y 2 • heightGradU 2) x +
        upperHemisphereSasakian.covDerivPhi X (coeffU Y 3 • heightGradU 3) x := by
  have hY_sec : Y = (coeffU Y 0 • heightGradU 0) + (coeffU Y 1 • heightGradU 1) +
      (coeffU Y 2 • heightGradU 2) + (coeffU Y 3 • heightGradU 3) := by
    funext y
    rw [section_eq_sum_heightGradU Y y, Fin.sum_univ_four]
    rfl
  have hterm_cm : ∀ i : Fin 4, ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (T% (coeffU Y i • heightGradU i)) := fun i ↦
    (contMDiff_coeffU hY i).smul_section (contMDiff_heightGradU i)
  have h01_cm : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (T% (coeffU Y 0 • heightGradU 0 + coeffU Y 1 • heightGradU 1)) :=
    (hterm_cm 0).add_section (hterm_cm 1)
  have h012_cm : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (T% (coeffU Y 0 • heightGradU 0 + coeffU Y 1 • heightGradU 1 +
        coeffU Y 2 • heightGradU 2)) :=
    h01_cm.add_section (hterm_cm 2)
  conv_lhs => rw [hY_sec]
  rw [upperHemisphereSasakian.covDerivPhi_add_right X h012_cm (hterm_cm 3) x,
    upperHemisphereSasakian.covDerivPhi_add_right X h01_cm (hterm_cm 2) x,
    upperHemisphereSasakian.covDerivPhi_add_right X (hterm_cm 0) (hterm_cm 1) x]

private theorem isSasakian_upperHemisphereSasakian :
    upperHemisphereSasakian.IsSasakian := by
  rw [AlmostContactMetricStructure.isSasakian_iff_covDerivPhi]
  intro X Y _ hY x
  have hsum_inner : inner ℝ (X x) (Y x) =
      coeffU Y 0 x * inner ℝ (X x) (heightGradU 0 x) +
        coeffU Y 1 x * inner ℝ (X x) (heightGradU 1 x) +
        coeffU Y 2 x * inner ℝ (X x) (heightGradU 2 x) +
        coeffU Y 3 x * inner ℝ (X x) (heightGradU 3 x) := by
    conv_lhs => rw [section_eq_sum_heightGradU Y x]
    rw [inner_sum, Fin.sum_univ_four]
    simp only [real_inner_smul_right]
  have hsum_eta : upperHemisphereSasakian.η x (Y x) =
      coeffU Y 0 x * upperHemisphereSasakian.η x (heightGradU 0 x) +
        coeffU Y 1 x * upperHemisphereSasakian.η x (heightGradU 1 x) +
        coeffU Y 2 x * upperHemisphereSasakian.η x (heightGradU 2 x) +
        coeffU Y 3 x * upperHemisphereSasakian.η x (heightGradU 3 x) := by
    conv_lhs => rw [section_eq_sum_heightGradU Y x]
    rw [map_sum, Fin.sum_univ_four]
    simp only [map_smul, smul_eq_mul]
  rw [covDerivPhi_upperHemisphere_expand4 X hY x,
    covDerivPhi_upperHemisphere_coeff_heightGradU X hY 0 x,
    covDerivPhi_upperHemisphere_coeff_heightGradU X hY 1 x,
    covDerivPhi_upperHemisphere_coeff_heightGradU X hY 2 x,
    covDerivPhi_upperHemisphere_coeff_heightGradU X hY 3 x,
    hsum_inner, hsum_eta]
  module

/-- The non-constant soliton potential `f(p) = -Real.log p₀` on `upperHemisphereS3`. -/
@[nolint defsWithUnderscore]
def upperHemispherePotential (p : upperHemisphereS3) : ℝ :=
  -Real.log ((p.1 : EuclideanSpace ℝ (Fin 4)) 0)

/-- Unfolding formula for `upperHemispherePotential`. -/
theorem upperHemispherePotential_def (p : upperHemisphereS3) :
    upperHemispherePotential p = -Real.log ((p.1 : EuclideanSpace ℝ (Fin 4)) 0) := by rfl

private theorem scalarCurvature_upperHemisphereS3 (p : upperHemisphereS3) :
    (leviCivitaConnection (𝓡 3) upperHemisphereS3).scalarCurvature p = 6 := by
  rw [← upperHemisphereS3_isLocalRiemannianIsometry.scalarCurvature_map p, scalarCurvature_sphere]
  norm_num

private theorem ricciCommutesPhi_upperHemisphereSasakian :
    RicciCommutesPhi upperHemisphereSasakian := by
  rw [ricciCommutesPhi_def]
  let hiso := upperHemisphereS3_isLocalRiemannianIsometry
  intro x u_vec
  have hric : ricciOperator (𝓡 3) x u_vec = (2 : ℝ) • u_vec := by
    refine ext_inner_right ℝ fun v_vec ↦ ?_
    rw [inner_ricciOperator, ← hiso.ricciTensor_mfderiv, ricciTensor_sphere, hiso.inner_mfderiv,
      inner_smul_left, RCLike.conj_to_real]
    norm_num
  have hricφ : ricciOperator (𝓡 3) x (upperHemisphereSasakian.φ x u_vec) =
      (2 : ℝ) • upperHemisphereSasakian.φ x u_vec := by
    refine ext_inner_right ℝ fun v_vec ↦ ?_
    rw [inner_ricciOperator, ← hiso.ricciTensor_mfderiv, ricciTensor_sphere, hiso.inner_mfderiv,
      inner_smul_left, RCLike.conj_to_real]
    norm_num
  rw [hric, hricφ, map_smul]

private theorem isQuasiYamabeGradientSoliton_upperHemispherePotential :
    IsQuasiYamabeGradientSoliton (𝓡 3) upperHemispherePotential 5 1 := by
  rw [isQuasiYamabeGradientSoliton_def]
  let hiso := upperHemisphereS3_isLocalRiemannianIsometry
  let e₀ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
  let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ :=
    fun p ↦ inner ℝ e₀ (p : EuclideanSpace ℝ (Fin 4))
  let h : ℝ → ℝ := -Real.log
  have hf_eq : upperHemispherePotential = h ∘ u ∘ Subtype.val := by
    funext p
    simp [upperHemispherePotential, h, u, e₀, EuclideanSpace.inner_single_left]
  have hu_pos : ∀ p : upperHemisphereS3, 0 < u p.1 := fun p ↦ by
    change 0 < inner ℝ e₀ (p.1 : EuclideanSpace ℝ (Fin 4))
    rw [EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul]
    exact p.2
  have hu_cm : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ u :=
    (innerSL ℝ e₀).contDiff.contMDiff.comp (contMDiff_coe_sphere.of_le le_top)
  have hf_cm : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ upperHemispherePotential := by
    rw [hf_eq]
    intro p
    exact ((Real.contDiffAt_log.mpr (hu_pos p).ne').neg.contMDiffAt.comp p
      (hu_cm.contMDiffAt.comp p contMDiff_subtype_val.contMDiffAt)).contMDiffWithinAt
  refine ⟨one_ne_zero, hf_cm, fun x v w ↦ ?_⟩
  have hx_pos : 0 < u x.1 := hu_pos x
  have hx_ne : u x.1 ≠ 0 := hx_pos.ne'
  have hh_c2 : ContDiffAt ℝ 2 h (u x.1) := (Real.contDiffAt_log.mpr hx_ne).neg
  have hderiv1 : deriv h (u x.1) = -(u x.1)⁻¹ := by simp [h]
  have hderiv_ev : deriv h =ᶠ[𝓝 (u x.1)] fun t ↦ -t⁻¹ := by
    filter_upwards [isOpen_ne.mem_nhds hx_ne] with t ht
    simp [h]
  have hderiv2 : deriv (deriv h) (u x.1) = (u x.1) ^ (-2 : ℤ) := by
    rw [hderiv_ev.deriv_eq, ((hasDerivAt_inv hx_ne).fun_neg).deriv]
    rw [neg_neg, zpow_neg, zpow_two, sq]
  have h1 := hiso.hessian_comp (x := x) (hu := (hh_c2.contMDiffAt.comp x.1
    (hu_cm.contMDiffAt.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)))) v w
  have h2 := TauCeti.Manifold.hessian_comp (I := 𝓡 3) (h := h) (f := u) (x := x.1)
    hh_c2 (hu_cm.contMDiffAt.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp))
    (mfderiv (𝓡 3) (𝓡 3) Subtype.val x v) (mfderiv (𝓡 3) (𝓡 3) Subtype.val x w)
  have h3 : hessian (𝓡 3) u x.1
      (mfderiv (𝓡 3) (𝓡 3) Subtype.val x v) (mfderiv (𝓡 3) (𝓡 3) Subtype.val x w) =
      -u x.1 * inner ℝ v w := by
    rw [hessian_inner_coe_sphere, hiso.inner_mfderiv]
  have hdm : ∀ z : TangentSpace (𝓡 3) x,
      mvfderiv (𝓡 3) (h ∘ (u ∘ Subtype.val)) x z = -(u x.1)⁻¹ *
        mvfderiv (𝓡 3) u x.1 (mfderiv (𝓡 3) (𝓡 3) Subtype.val x z) := by
    intro z
    have hd_u : mvfderiv (𝓡 3) (u ∘ Subtype.val) x z =
        mvfderiv (𝓡 3) u x.1 (mfderiv (𝓡 3) (𝓡 3) Subtype.val x z) := by
      rw [mvfderiv, mfderiv_comp x ((hu_cm x.1).mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := ∞) x).mdifferentiableAt (by simp))]
      rfl
    have hdh : DifferentiableAt ℝ h ((u ∘ Subtype.val) x) :=
      (Real.differentiableAt_log hx_ne).neg
    have hdu : MDifferentiableAt (𝓡 3) 𝓘(ℝ) (u ∘ Subtype.val) x :=
      (hu_cm.comp contMDiff_subtype_val).mdifferentiableAt (by simp)
    rw [← inner_mgradient, mgradient_comp_deriv hdh hdu, real_inner_smul_left, inner_mgradient]
    dsimp only [Function.comp_apply]
    rw [hderiv1, hd_u]
  have hhess : hessian (𝓡 3) upperHemispherePotential x v w =
      inner ℝ v w +
        mvfderiv (𝓡 3) upperHemispherePotential x v *
          mvfderiv (𝓡 3) upperHemispherePotential x w := by
    rw [hf_eq]
    change hessian (𝓡 3) ((h ∘ u) ∘ Subtype.val) x v w = _
    rw [h1, h2, h3, hderiv1, hderiv2, hdm v, hdm w]
    have hinv2 : (u x.1) ^ (-2 : ℤ) = (u x.1)⁻¹ * (u x.1)⁻¹ := by
      rw [zpow_neg, zpow_two, mul_inv]
    rw [hinv2]
    field_simp [hx_ne]
  rw [hhess, scalarCurvature_upperHemisphereS3 x, show (6 : ℝ) - 5 = 1 by norm_num,
    inv_one, one_mul, one_mul]

/-- **Counterexample to Remark 3.3 (`484.tex:231-233`) for finite `m`**:
on the connected open upper hemisphere `upperHemisphereS3 = {p ∈ S³ | 0 < p₀}` equipped with
`upperHemisphereSasakian`, the manifold is a connected `3`-dimensional contact metric manifold
with `Q φ = φ Q` and constant scalar curvature `r = 6`, and `upperHemispherePotential`
(`f(p) = -Real.log p₀`) satisfies the quasi Yamabe gradient soliton equation
`Hess f = (r - 5) g + 1⁻¹ df ⊗ df` (`λ = 5`, `m = 1`), yet `upperHemisphereS3` is non-flat
(`R ≠ 0`) and `f` is non-constant (`tr l = 2 = 2(r - λ)/m` and `r = 6 = 3 tr l`). -/
theorem counterexample_remark_upperHemisphere :
    PreconnectedSpace upperHemisphereS3 ∧
      upperHemisphereSasakian.IsContactMetric ∧
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 ∧
      RicciCommutesPhi upperHemisphereSasakian ∧
      IsQuasiYamabeGradientSoliton (𝓡 3) upperHemispherePotential 5 1 ∧
      (∀ x y : upperHemisphereS3,
        (leviCivitaConnection (𝓡 3) upperHemisphereS3).scalarCurvature x =
          (leviCivitaConnection (𝓡 3) upperHemisphereS3).scalarCurvature y) ∧
      ¬ ((∀ x : upperHemisphereS3,
          (leviCivitaConnection (𝓡 3) upperHemisphereS3).curvatureTensor x = 0) ∨
        (∀ x y : upperHemisphereS3,
          upperHemispherePotential x = upperHemispherePotential y)) := by
  let hiso := upperHemisphereS3_isLocalRiemannianIsometry
  let e₀ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
  have hp1_mem : (⟨e₀, by simp [e₀]⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
      upperHemisphereS3 := by
    change 0 < e₀ 0
    simp [e₀]
  let p₁ : upperHemisphereS3 := ⟨⟨e₀, by simp [e₀]⟩, hp1_mem⟩
  refine ⟨preconnectedSpace_upperHemisphereS3, isSasakian_upperHemisphereSasakian.1,
    finrank_euclideanSpace_fin, ricciCommutesPhi_upperHemisphereSasakian,
    isQuasiYamabeGradientSoliton_upperHemispherePotential,
    fun x y ↦ by rw [scalarCurvature_upperHemisphereS3 x, scalarCurvature_upperHemisphereS3 y], ?_⟩
  rintro (hflat | hconst)
  · have hR := hflat p₁
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
    obtain ⟨b, _, _, _, _⟩ := upperHemisphereSasakian.exists_phiOrthonormalBasis hdim p₁
    have hR0 := congrArg (fun T ↦ T (b 0) (b 1) (b 1)) hR
    have hmf := hiso.mfderiv_curvatureTensor p₁ (b 0) (b 1) (b 1)
    rw [hR0, LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply, map_zero,
      curvatureTensor_sphere, hiso.inner_mfderiv, hiso.inner_mfderiv,
      b.inner_eq_one, one_smul, b.inner_eq_zero (by decide : (0 : Fin 3) ≠ 1), zero_smul,
      sub_zero] at hmf
    have hb0 : b 0 ≠ 0 := by
      intro h0
      have h1 := b.inner_eq_one 0
      rw [h0, inner_zero_left] at h1
      exact zero_ne_one h1
    exact hb0 (hiso.mfderiv_injective p₁ (hmf.symm.trans (map_zero _).symm))
  · let v₂ : EuclideanSpace ℝ (Fin 4) :=
      WithLp.toLp 2 ![3 / 5, 4 / 5, 0, 0]
    have hv₂_norm : ‖v₂‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]
      norm_num [v₂]
    have hp2_mem : (⟨v₂, mem_sphere_zero_iff_norm.mpr hv₂_norm⟩ :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ upperHemisphereS3 := by
      change 0 < v₂ 0
      norm_num [v₂]
    let p₂ : upperHemisphereS3 := ⟨⟨v₂, mem_sphere_zero_iff_norm.mpr hv₂_norm⟩, hp2_mem⟩
    have heq := hconst p₁ p₂
    have hf1 : upperHemispherePotential p₁ = 0 := by
      simp [upperHemispherePotential, p₁, e₀]
    have hf2 : upperHemispherePotential p₂ = -Real.log (3 / 5) := by
      simp [upperHemispherePotential, p₂, v₂]
    rw [hf1, hf2] at heq
    have hlog_neg : Real.log (3 / 5) < 0 := Real.log_neg (by norm_num) (by norm_num)
    linarith

/-- Nonzero non-collapse witness for `IsQuasiYamabeSoliton` (`m ≠ 0`): on `upperHemisphereS3`,
the gradient vector field `mgradient (𝓡 3) upperHemispherePotential` is a non-zero quasi Yamabe
soliton (`λ = 5`, `m = 1`). -/
theorem witness_isQuasiYamabeSoliton_upperHemisphere :
    IsQuasiYamabeSoliton (𝓡 3) (mgradient (𝓡 3) upperHemispherePotential) 5 1 ∧
      mgradient (𝓡 3) upperHemispherePotential ≠ 0 := by
  have hgrad := isQuasiYamabeGradientSoliton_upperHemispherePotential
  have hcm : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ upperHemispherePotential :=
    ((isQuasiYamabeGradientSoliton_def (𝓡 3) upperHemispherePotential 5 1).mp hgrad).2.1
  have hsol : IsQuasiYamabeSoliton (𝓡 3) (mgradient (𝓡 3) upperHemispherePotential) 5 1 :=
    (isQuasiYamabeGradientSoliton_iff_isQuasiYamabeSoliton (𝓡 3) hcm 5 1).1 hgrad
  refine ⟨hsol, fun h0 ↦ ?_⟩
  have hmd : MDifferentiable (𝓡 3) 𝓘(ℝ) upperHemispherePotential :=
    hcm.mdifferentiable (by simp)
  have hzero : ∀ x : upperHemisphereS3,
      mfderiv (𝓡 3) 𝓘(ℝ) upperHemispherePotential x = 0 := by
    intro x
    refine TauCeti.mvfderiv_eq_zero_iff.mp ?_
    ext u
    rw [zero_apply, ← inner_mgradient, h0, Pi.zero_apply, inner_zero_left]
  have hconst : ∀ x y : upperHemisphereS3,
      upperHemispherePotential x = upperHemispherePotential y :=
    let _ := preconnectedSpace_upperHemisphereS3
    fun x y ↦ hmd.apply_eq_of_mfderiv_eq_zero hzero x y
  exact counterexample_remark_upperHemisphere.2.2.2.2.2.2 (Or.inr hconst)

end RemarkCounterexample

end Papers.arxiv_2206_04898
