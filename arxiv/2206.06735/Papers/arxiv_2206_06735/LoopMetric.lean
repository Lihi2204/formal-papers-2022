module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Urs Frauenfelder, "V-shaped action
   functional with delay", arXiv:2206.06735v1, https://arxiv.org/abs/2206.06735, DOI:
   https://doi.org/10.1134/s1560354723510020. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Contact.SFTAlmostComplex
public import Papers.arxiv_2206_06735.Defs
public import TauCeti.Geometry.Manifold.VectorBundle.Scalar
public import TauCeti.Geometry.Manifold.VectorBundle.Translate

/-!
# Loop Tangent Vectors, `L²`-Metric, and Action Gradient

Tangent spaces $T_v \mathcal{L} = \Gamma(v^* T(\mathbb{R} \times M))$, Floer's $L^2$-metric
$g_J$, and the $L^2$-gradient $\nabla \mathcal{A}_\theta$ from Section 2 (lines 238–241, 296–335)
of Urs Frauenfelder's *V-shaped action functional with delay* (`arXiv:2206.06735v1`):

1. **Loop tangent vectors**: `LoopTangentVector I v`, `AddCommGroup` and `Module ℝ` instances,
   the velocity vector field `loopVelocity` ($\partial_t v$), and the extended Reeb vector field
   `loopReeb` ($R(v)$).
2. **$L^2$-metric $g_J$**: `l2Metric α J v ξ η` induced by an $S^1$-family $J$ of SFT-like almost
   complex structures, with bilinearity, symmetry (`l2Metric_symm`), nonnegativity
   (`l2Metric_self_nonneg`), and positive definiteness (`l2Metric_self_eq_zero_iff`).
3. **$L^2$-gradient**: `actionThetaGrad α hα J θ v`, the pointwise candidate for
   $\nabla \mathcal{A}_\theta(v)$.

## Main declarations

- `Papers.arxiv_2206_06735.LoopTangentVector`, `Papers.arxiv_2206_06735.loopVelocity`,
  `Papers.arxiv_2206_06735.loopVelocity_coe_eq_curveVelocity`,
  `Papers.arxiv_2206_06735.loopReeb`.
- `Papers.arxiv_2206_06735.l2Metric`, `Papers.arxiv_2206_06735.l2Metric_symm`,
  `Papers.arxiv_2206_06735.l2Metric_self_nonneg`,
  `Papers.arxiv_2206_06735.l2Metric_self_eq_zero_iff`.
- `Papers.arxiv_2206_06735.actionThetaGrad`.

## Source correspondence

- `main.tex` (`arXiv:2206.06735v1`, Section 2):
  - Lines 238–241: `LoopTangentVector`, `loopVelocity`, `loopReeb`.
  - Lines 314–327: `l2Metric` ($g = g_J$), `actionThetaGrad` ($\nabla \mathcal{A}_\theta$).

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace Papers.arxiv_2206_06735

section LoopTangentVectors

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]

/-- A tangent vector $\widehat{v} \in T_v \mathcal{L} = \Gamma(v^* T(\mathbb{R} \times M))$
along a symplectization loop $v \in \mathcal{L}$. -/
@[ext]
structure LoopTangentVector (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] (v : SymplectizationLoop I M) where
  /-- The pointwise tangent vector field along $v$. -/
  toFun : (t : AddCircle (1 : ℝ)) → TangentSpace (𝓘(ℝ).prod I) (v t)
  /-- Smoothness of the lifted map into $T(\mathbb{R} \times M)$. -/
  contMDiff_toFun :
    ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod I).tangent ∞ (fun t ↦ TotalSpace.mk' (ℝ × E) (v t) (toFun t))

variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

namespace LoopTangentVector

variable {v : SymplectizationLoop I M}

instance : CoeFun (LoopTangentVector I v)
    (fun _ ↦ (t : AddCircle (1 : ℝ)) → TangentSpace (𝓘(ℝ).prod I) (v t)) :=
  ⟨fun ξ ↦ ξ.toFun⟩

/-- Pointwise extensionality for loop tangent vectors. -/
theorem ext_apply {ξ η : LoopTangentVector I v} (h : ∀ t, ξ t = η t) : ξ = η :=
  LoopTangentVector.ext (funext h)

instance : Zero (LoopTangentVector I v) where
  zero :=
    { toFun := fun _ ↦ 0
      contMDiff_toFun :=
        (contMDiff_zeroSection ℝ
          (TangentSpace (𝓘(ℝ).prod I) : ℝ × M → Type _)).comp v.contMDiff }

@[simp]
theorem coe_zero (t : AddCircle (1 : ℝ)) : (0 : LoopTangentVector I v) t = 0 := (rfl)

instance : Add (LoopTangentVector I v) where
  add ξ η :=
    { toFun := fun t ↦ ξ t + η t
      contMDiff_toFun := ContMDiff.add_sectionAlong ξ.contMDiff_toFun η.contMDiff_toFun }

@[simp]
theorem coe_add (ξ η : LoopTangentVector I v) (t : AddCircle (1 : ℝ)) :
    (ξ + η) t = ξ t + η t := (rfl)

instance : Neg (LoopTangentVector I v) where
  neg ξ :=
    { toFun := fun t ↦ -ξ t
      contMDiff_toFun :=
        (ContMDiff.smul_totalSpace (contMDiff_const (c := (-1 : ℝ))) ξ.contMDiff_toFun).congr
          fun t ↦ by simp }

@[simp]
theorem coe_neg (ξ : LoopTangentVector I v) (t : AddCircle (1 : ℝ)) : (-ξ) t = -ξ t := (rfl)

instance : Sub (LoopTangentVector I v) where
  sub ξ η :=
    { toFun := fun t ↦ ξ t - η t
      contMDiff_toFun := ContMDiff.sub_sectionAlong ξ.contMDiff_toFun η.contMDiff_toFun }

@[simp]
theorem coe_sub (ξ η : LoopTangentVector I v) (t : AddCircle (1 : ℝ)) :
    (ξ - η) t = ξ t - η t := (rfl)

instance : SMul ℝ (LoopTangentVector I v) where
  smul c ξ :=
    { toFun := fun t ↦ c • ξ t
      contMDiff_toFun := ContMDiff.smul_totalSpace (contMDiff_const (c := c)) ξ.contMDiff_toFun }

@[simp]
theorem coe_smul (c : ℝ) (ξ : LoopTangentVector I v) (t : AddCircle (1 : ℝ)) :
    (c • ξ) t = c • ξ t := (rfl)

instance : AddCommGroup (LoopTangentVector I v) where
  add_assoc a b c := ext_apply fun t ↦ by simp [add_assoc]
  zero_add a := ext_apply fun t ↦ by simp
  add_zero a := ext_apply fun t ↦ by simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := ext_apply fun t ↦ by simp
  add_comm a b := ext_apply fun t ↦ by simp [add_comm]
  sub_eq_add_neg a b := ext_apply fun t ↦ by simp [sub_eq_add_neg]

instance : Module ℝ (LoopTangentVector I v) where
  one_smul a := ext_apply fun t ↦ by simp
  mul_smul c d a := ext_apply fun t ↦ by simp [mul_smul]
  smul_zero c := ext_apply fun t ↦ by simp
  smul_add c a b := ext_apply fun t ↦ by simp [smul_add]
  add_smul c d a := ext_apply fun t ↦ by simp [add_smul]
  zero_smul a := ext_apply fun t ↦ by simp

end LoopTangentVector

/-- The velocity tangent field $\partial_t v \in T_v \mathcal{L}$ along a symplectization loop.
-/
def loopVelocity (v : SymplectizationLoop I M) : LoopTangentVector I v where
  toFun t := mfderiv 𝓘(ℝ) (𝓘(ℝ).prod I) v t (1 : ℝ)
  contMDiff_toFun := by
    have htv : ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent ∞
        (fun t : AddCircle (1 : ℝ) ↦
          (⟨t, AddCircle.timeVectorField 1 t⟩ : TangentBundle 𝓘(ℝ) (AddCircle (1 : ℝ)))) :=
      AddCircle.contMDiff_timeVectorField 1
    refine ((v.contMDiff.contMDiff_tangentMap le_rfl).comp htv).congr fun t ↦ ?_
    simp [tangentMap]

theorem loopVelocity_def (v : SymplectizationLoop I M) :
    (loopVelocity v : (t : AddCircle (1 : ℝ)) → TangentSpace (𝓘(ℝ).prod I) (v t)) =
      fun t ↦ mfderiv 𝓘(ℝ) (𝓘(ℝ).prod I) v t (1 : ℝ) := (rfl)

@[simp, grind =]
theorem loopVelocity_apply (v : SymplectizationLoop I M) (t : AddCircle (1 : ℝ)) :
    loopVelocity v t = mfderiv 𝓘(ℝ) (𝓘(ℝ).prod I) v t (1 : ℝ) := (rfl)

/-- Evaluated at `[t]`, `loopVelocity v` agrees with the curve velocity of `loopLift v`. -/
theorem loopVelocity_coe_eq_curveVelocity (v : SymplectizationLoop I M) (t : ℝ) :
    loopVelocity v (t : AddCircle (1 : ℝ)) =
      Manifold.curveVelocity (𝓘(ℝ).prod I) (loopLift v) t := by
  rw [loopVelocity_apply, Manifold.curveVelocity_apply,
    ← AddCircle.mfderiv_comp_coe (p := (1 : ℝ)), loopLift_def]
  rfl

end LoopTangentVectors

section LoopGeometry

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The extended Reeb vector field $R(v) \in T_v \mathcal{L}$ along a symplectization loop $v$. -/
def loopReeb [FiniteDimensional ℝ E] (α : SmoothForm I M ℝ 1) (hα : α.IsContactForm)
    (v : SymplectizationLoop I M) : LoopTangentVector I v where
  toFun t := SmoothForm.symplectizationReebField α (v t)
  contMDiff_toFun :=
    (hα.contMDiff_symplectizationReebField.comp v.contMDiff).congr fun _ ↦ rfl

theorem loopReeb_def [FiniteDimensional ℝ E] (α : SmoothForm I M ℝ 1) (hα : α.IsContactForm)
    (v : SymplectizationLoop I M) :
    (loopReeb α hα v : (t : AddCircle (1 : ℝ)) → TangentSpace (𝓘(ℝ).prod I) (v t)) =
      fun t ↦ SmoothForm.symplectizationReebField α (v t) := (rfl)

@[simp, grind =]
theorem loopReeb_apply [FiniteDimensional ℝ E] (α : SmoothForm I M ℝ 1) (hα : α.IsContactForm)
    (v : SymplectizationLoop I M) (t : AddCircle (1 : ℝ)) :
    loopReeb α hα v t = SmoothForm.symplectizationReebField α (v t) := (rfl)

private theorem contMDiff_freezeSmooth_apply
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤)
    {v : SymplectizationLoop I M} (η : LoopTangentVector I v) :
    ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod I).tangent ∞
      (fun t ↦ TotalSpace.mk' (ℝ × E) (v t) (J.freezeSmooth t (v t) (η t))) := by
  have hJ : ContMDiff 𝓘(ℝ) ((𝓘(ℝ).prod I).prod 𝓘(ℝ, (ℝ × E) →L[ℝ] (ℝ × E))) ∞
      (fun t : AddCircle (1 : ℝ) ↦ TotalSpace.mk' ((ℝ × E) →L[ℝ] (ℝ × E)) (v t)
        (J.tangentEndomorphism (t, v t))) :=
    ((J.contMDiff_tangentEndomorphism.of_le le_rfl).comp
      (contMDiff_id.prodMk v.contMDiff)).congr fun _ ↦ rfl
  refine (hJ.clm_bundle_apply η.contMDiff_toFun).congr fun t ↦ ?_
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  have hfa : (J.freezeSmooth t) (v t) (η t) = J.tangentEndomorphism (t, v t) (η t) := by
    have he := DFunLike.congr_fun
      (ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism J t) (v t)
    exact (DFunLike.congr_fun he (η t)).trans (J.freeze_apply t (v t) (η t))
  exact hfa

private theorem continuous_l2Metric_integrand (α : SmoothForm I M ℝ 1)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤)
    {v : SymplectizationLoop I M} (ξ η : LoopTangentVector I v) :
    Continuous fun t : AddCircle (1 : ℝ) ↦
      (SmoothForm.symplectizationForm α).eval₂ (v t) (ξ t) (J.freezeSmooth t (v t) (η t)) := by
  have hJη := contMDiff_freezeSmooth_apply J η
  have hω : IsSmoothForm (𝓘(ℝ).prod I) 0 (SmoothForm.symplectizationForm α).1 :=
    (SmoothForm.symplectizationForm α).isSmoothForm.of_le bot_le
  rw [continuous_iff_continuousAt]
  intro t₀
  simp_rw [SmoothBundleForm.eval₂_apply]
  exact hω.tendsto_apply (l := nhds t₀) (x := fun t ↦ v t) (x₀ := v t₀)
    (v := fun t i ↦ ![ξ t, J.freezeSmooth t (v t) (η t)] i)
    (v₀ := ![ξ t₀, J.freezeSmooth t₀ (v t₀) (η t₀)])
    v.contMDiff.continuous.continuousAt
    (fun j ↦ by
      fin_cases j
      · exact ξ.contMDiff_toFun.continuous.continuousAt
      · exact hJη.continuous.continuousAt)

private theorem intervalIntegrable_l2Metric_integrand (α : SmoothForm I M ℝ 1)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤)
    {v : SymplectizationLoop I M} (ξ η : LoopTangentVector I v) :
    IntervalIntegrable (fun t : ℝ ↦
      (SmoothForm.symplectizationForm α).eval₂ (v (t : AddCircle (1 : ℝ)))
        (ξ (t : AddCircle (1 : ℝ)))
        (J.freezeSmooth (t : AddCircle (1 : ℝ)) (v (t : AddCircle (1 : ℝ)))
          (η (t : AddCircle (1 : ℝ)))))
      volume 0 1 :=
  ((continuous_l2Metric_integrand α J ξ η).comp
    (AddCircle.contMDiff_coe (1 : ℝ) 0).continuous).intervalIntegrable 0 1

/-- The $L^2$-metric $g_J(\widehat{v}_1, \widehat{v}_2) =
\int_0^1 \omega(\widehat{v}_1(t), J_t(v(t)) \widehat{v}_2(t))\,dt$ on $T_v \mathcal{L}$. -/
def l2Metric (α : SmoothForm I M ℝ 1)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤)
    (v : SymplectizationLoop I M) (ξ η : LoopTangentVector I v) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    (SmoothForm.symplectizationForm α).eval₂ (v (t : AddCircle (1 : ℝ)))
      (ξ (t : AddCircle (1 : ℝ)))
      (J.freezeSmooth (t : AddCircle (1 : ℝ)) (v (t : AddCircle (1 : ℝ)))
        (η (t : AddCircle (1 : ℝ))))

theorem l2Metric_def (α : SmoothForm I M ℝ 1)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤)
    (v : SymplectizationLoop I M) (ξ η : LoopTangentVector I v) :
    l2Metric α J v ξ η =
      ∫ t in (0 : ℝ)..1,
        (SmoothForm.symplectizationForm α).eval₂ (v (t : AddCircle (1 : ℝ)))
          (ξ (t : AddCircle (1 : ℝ)))
          (J.freezeSmooth (t : AddCircle (1 : ℝ)) (v (t : AddCircle (1 : ℝ)))
            (η (t : AddCircle (1 : ℝ)))) := (rfl)

/-- Additivity of `l2Metric` in its first vector argument. -/
theorem l2Metric_add_left (α : SmoothForm I M ℝ 1)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤)
    (v : SymplectizationLoop I M) (ξ₁ ξ₂ η : LoopTangentVector I v) :
    l2Metric α J v (ξ₁ + ξ₂) η = l2Metric α J v ξ₁ η + l2Metric α J v ξ₂ η := by
  simp only [l2Metric_def, LoopTangentVector.coe_add, SmoothBundleForm.eval₂_add_left]
  exact intervalIntegral.integral_add (intervalIntegrable_l2Metric_integrand α J ξ₁ η)
    (intervalIntegrable_l2Metric_integrand α J ξ₂ η)

/-- Homogeneity of `l2Metric` in its first vector argument. -/
theorem l2Metric_smul_left (α : SmoothForm I M ℝ 1)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤)
    (v : SymplectizationLoop I M) (c : ℝ) (ξ η : LoopTangentVector I v) :
    l2Metric α J v (c • ξ) η = c * l2Metric α J v ξ η := by
  simp only [l2Metric_def, LoopTangentVector.coe_smul, SmoothBundleForm.eval₂_smul_left]
  exact intervalIntegral.integral_const_mul c _

/-- Additivity of `l2Metric` in its second vector argument. -/
theorem l2Metric_add_right (α : SmoothForm I M ℝ 1)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤)
    (v : SymplectizationLoop I M) (ξ η₁ η₂ : LoopTangentVector I v) :
    l2Metric α J v ξ (η₁ + η₂) = l2Metric α J v ξ η₁ + l2Metric α J v ξ η₂ := by
  simp only [l2Metric_def, LoopTangentVector.coe_add, map_add, SmoothBundleForm.eval₂_add_right]
  exact intervalIntegral.integral_add (intervalIntegrable_l2Metric_integrand α J ξ η₁)
    (intervalIntegrable_l2Metric_integrand α J ξ η₂)

/-- Homogeneity of `l2Metric` in its second vector argument. -/
theorem l2Metric_smul_right (α : SmoothForm I M ℝ 1)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤)
    (v : SymplectizationLoop I M) (c : ℝ) (ξ η : LoopTangentVector I v) :
    l2Metric α J v ξ (c • η) = c * l2Metric α J v ξ η := by
  simp only [l2Metric_def, LoopTangentVector.coe_smul, map_smul, SmoothBundleForm.eval₂_smul_right]
  exact intervalIntegral.integral_const_mul c _

@[simp]
theorem l2Metric_zero_left (α : SmoothForm I M ℝ 1)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤)
    (v : SymplectizationLoop I M) (η : LoopTangentVector I v) :
    l2Metric α J v 0 η = 0 := by
  rw [← zero_smul ℝ (0 : LoopTangentVector I v), l2Metric_smul_left, zero_mul]

@[simp]
theorem l2Metric_zero_right (α : SmoothForm I M ℝ 1)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤)
    (v : SymplectizationLoop I M) (ξ : LoopTangentVector I v) :
    l2Metric α J v ξ 0 = 0 := by
  rw [← zero_smul ℝ (0 : LoopTangentVector I v), l2Metric_smul_right, zero_mul]

/-- Symmetry of the $L^2$-metric $g_J$ for an SFT-like family $J$ on a finite-dimensional contact
manifold. -/
theorem l2Metric_symm [FiniteDimensional ℝ E] {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm)
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    (hJ : α.IsSFTLikeAlmostComplexFamily J) (v : SymplectizationLoop I M)
    (ξ η : LoopTangentVector I v) : l2Metric α J v ξ η = l2Metric α J v η ξ := by
  simp only [l2Metric_def]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  let s : AddCircle (1 : ℝ) := (t : AddCircle (1 : ℝ))
  have hcomp := (hJ.compatible_symplectization hα s).invariant.apply (v s) (ξ s)
    ((J.freezeSmooth s) (v s) (η s))
  rw [(J.freezeSmooth s).apply_apply, SmoothBundleForm.eval₂_neg_right,
    SmoothBundleForm.eval₂_swap (SmoothForm.symplectizationForm α) (v s) _ (η s), neg_neg] at hcomp
  exact hcomp.symm

/-- Nonnegativity of `l2Metric α J v ξ ξ` for an SFT-like family $J$. -/
theorem l2Metric_self_nonneg [FiniteDimensional ℝ E] {α : SmoothForm I M ℝ 1}
    (hα : α.IsContactForm)
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    (hJ : α.IsSFTLikeAlmostComplexFamily J) (v : SymplectizationLoop I M)
    (ξ : LoopTangentVector I v) : 0 ≤ l2Metric α J v ξ ξ :=
  intervalIntegral.integral_nonneg zero_le_one fun t _ ↦
    (hJ.freezeSmooth (t : AddCircle (1 : ℝ))).eval₂_symplectization_apply_self_nonneg hα _ _

/-- Positive definiteness of `l2Metric α J v`: $g_J(\xi, \xi) = 0$ if and only if $\xi = 0$. -/
theorem l2Metric_self_eq_zero_iff [FiniteDimensional ℝ E] {α : SmoothForm I M ℝ 1}
    (hα : α.IsContactForm)
    {J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤}
    (hJ : α.IsSFTLikeAlmostComplexFamily J) (v : SymplectizationLoop I M)
    (ξ : LoopTangentVector I v) : l2Metric α J v ξ ξ = 0 ↔ ξ = 0 := by
  refine ⟨fun h0 ↦ LoopTangentVector.ext_apply fun s ↦ ?_, fun h ↦ by rw [h, l2Metric_zero_left]⟩
  let g : AddCircle (1 : ℝ) → ℝ := fun u ↦
    (SmoothForm.symplectizationForm α).eval₂ (v u) (ξ u) (J.freezeSmooth u (v u) (ξ u))
  have hg_cont : Continuous fun t : ℝ ↦ g (t : AddCircle (1 : ℝ)) :=
    (continuous_l2Metric_integrand α J ξ ξ).comp (AddCircle.contMDiff_coe (1 : ℝ) 0).continuous
  have hg_nonneg : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ g (t : AddCircle (1 : ℝ)) := fun t _ ↦
    (hJ.freezeSmooth (t : AddCircle (1 : ℝ))).eval₂_symplectization_apply_self_nonneg hα _ _
  have hs_mem : s ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Ico (0 : ℝ) (0 + 1) := by
    rw [AddCircle.coe_image_Ico_eq (1 : ℝ) 0]
    exact Set.mem_univ s
  obtain ⟨t, ht, rfl⟩ := hs_mem
  by_contra hne
  have hpos : 0 < g (t : AddCircle (1 : ℝ)) :=
    (hJ.freezeSmooth (t : AddCircle (1 : ℝ))).eval₂_symplectization_apply_self_pos hα
      (v (t : AddCircle (1 : ℝ))) hne
  have hint_pos : 0 < ∫ u in (0 : ℝ)..1, g (u : AddCircle (1 : ℝ)) :=
    intervalIntegral.integral_pos zero_lt_one hg_cont.continuousOn hg_nonneg
      ⟨t, ⟨ht.1, by linarith [ht.2]⟩, hpos⟩
  exact hint_pos.ne' h0

/-- The $L^2$-gradient $\nabla \mathcal{A}_\theta(v) \in T_v \mathcal{L}$ given by
$J_t(v(t))(\partial_t v(t) - \tau_\theta(v, t) R(v(t)))$. -/
def actionThetaGrad [FiniteDimensional ℝ E] (α : SmoothForm I M ℝ 1) (hα : α.IsContactForm)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤)
    (θ : ℝ) (v : SymplectizationLoop I M) : LoopTangentVector I v where
  toFun t :=
    J.freezeSmooth t (v t)
      (loopVelocity v t - tauTheta θ v t • SmoothForm.symplectizationReebField α (v t))
  contMDiff_toFun := by
    let η : LoopTangentVector I v :=
      { toFun := fun t ↦
          loopVelocity v t - tauTheta θ v t • SmoothForm.symplectizationReebField α (v t)
        contMDiff_toFun :=
          ContMDiff.sub_sectionAlong (loopVelocity v).contMDiff_toFun
            ((contMDiff_tauTheta θ v).smul_totalSpace (loopReeb α hα v).contMDiff_toFun) }
    exact contMDiff_freezeSmooth_apply J η

theorem actionThetaGrad_def [FiniteDimensional ℝ E] (α : SmoothForm I M ℝ 1)
    (hα : α.IsContactForm)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤)
    (θ : ℝ) (v : SymplectizationLoop I M) :
    (actionThetaGrad α hα J θ v : (t : AddCircle (1 : ℝ)) → TangentSpace (𝓘(ℝ).prod I) (v t)) =
      fun t ↦ J.freezeSmooth t (v t)
        (loopVelocity v t - tauTheta θ v t • SmoothForm.symplectizationReebField α (v t)) := (rfl)

@[simp, grind =]
theorem actionThetaGrad_apply [FiniteDimensional ℝ E] (α : SmoothForm I M ℝ 1)
    (hα : α.IsContactForm)
    (J : ContMDiffAlmostComplexStructureFamily (𝓘(ℝ).prod I) (ℝ × M) 𝓘(ℝ) (AddCircle (1 : ℝ)) ⊤)
    (θ : ℝ) (v : SymplectizationLoop I M) (t : AddCircle (1 : ℝ)) :
    actionThetaGrad α hα J θ v t =
      J.freezeSmooth t (v t)
        (loopVelocity v t - tauTheta θ v t • SmoothForm.symplectizationReebField α (v t)) := (rfl)

end LoopGeometry

end Papers.arxiv_2206_06735
