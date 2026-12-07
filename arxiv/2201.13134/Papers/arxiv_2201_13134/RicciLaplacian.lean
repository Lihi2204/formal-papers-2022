module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Pal, P. Kumar, "Characterization of
   Einstein Poisson warped product space", arXiv:2201.13134v3, https://arxiv.org/abs/2201.13134v3.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_13134.Preliminaries

/-!
# Contravariant Ricci Curvature, Scalar Curvature, Hessian, and Laplacian

This module continues the formalization of Section 2 of B. Pal and P. Kumar, *Characterization of
Einstein Poisson warped product space* (`arXiv:2201.13134v3`), defining:

1. **Contravariant Ricci tensor and scalar curvature** (`ricciTensor`, `scalarCurvature`, and their
   pseudo-orthonormal coframe expansions `(2.7)` and `(2.8)`).
2. **Pseudo-Riemannian Poisson manifolds** (`IsPseudoRiemannianPoisson`, defined by `D Π = 0` in
   Equation `(2.4)`, and its equivalence `isPseudoRiemannianPoisson_iff_comm` with `D J = 0`).
3. **Contravariant Hessian, Laplacian, and Casimir functions** (`contravariantHessian`,
   `contravariantLaplacian`, `IsCasimir`, `isCasimir_iff_fieldEndomorphismForm_mextDeriv_eq_zero`,
   and `IsCasimir.contravariantLaplacian_eq_zero`).

## Main declarations

- `Papers.arxiv_2201_13134.ricciTensor`,
  `Papers.arxiv_2201_13134.ricciTensor_eq_sum_pseudoOrthonormal`,
  `Papers.arxiv_2201_13134.scalarCurvature`,
  `Papers.arxiv_2201_13134.scalarCurvature_eq_sum_pseudoOrthonormal`.
- `Papers.arxiv_2201_13134.IsPseudoRiemannianPoisson`,
  `Papers.arxiv_2201_13134.isPseudoRiemannianPoisson_iff_comm`.
- `Papers.arxiv_2201_13134.contravariantHessian`,
  `Papers.arxiv_2201_13134.contravariantLaplacian`,
  `Papers.arxiv_2201_13134.IsCasimir`,
  `Papers.arxiv_2201_13134.isCasimir_iff_fieldEndomorphismForm_mextDeriv_eq_zero`,
  `Papers.arxiv_2201_13134.IsCasimir.contravariantLaplacian_eq_zero`.

## Source correspondence

- `main.tex` (`arXiv:2201.13134v3`, Section 2):
  - Equation `(2.4)`: `IsPseudoRiemannianPoisson`, `isPseudoRiemannianPoisson_iff_comm`.
  - Equation `(2.6)`: `contravariantHessian`, `contravariantLaplacian`.
  - Equation `(2.7)` (`\label{e27}`): `ricciTensor`, `ricciTensor_eq_sum_pseudoOrthonormal`.
  - Equation `(2.8)` (`\label{e270}`): `scalarCurvature`,
    `scalarCurvature_eq_sum_pseudoOrthonormal`.
-/

public section

noncomputable section

open Bundle Filter Manifold VectorField TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2201_13134

section RicciAndLaplacian

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}

/-- Auxiliary bilinear map `(w₁, w₂) ↦ g_x(R_x(u, w₁) w₂, v)` traced to form `ricciTensor`. -/
@[expose]
def ricciIntegrand (hB : B.IsPoissonBracket) (g : CotangentNondegenerateMetric I M)
    (conn : ContravariantConnection hB) (x : M) (u v : TangentSpace I x →L[ℝ] ℝ) :
    LinearMap.BilinForm ℝ (TangentSpace I x →L[ℝ] ℝ) :=
  LinearMap.mk₂ ℝ
    (fun w₁ w₂ ↦ g x (curvatureAt hB conn x u w₁ w₂) v)
    (fun a b c ↦ by rw [curvatureAt_add_right, map_add, add_apply])
    (fun c a b ↦ by
      rw [curvatureAt_smul_right, map_smul, smul_apply, smul_eq_mul])
    (fun a b c ↦ by rw [curvatureAt_add_section, map_add, add_apply])
    (fun c a b ↦ by
      rw [curvatureAt_smul_section, map_smul, smul_apply, smul_eq_mul])

/-- Evaluation formula for `ricciIntegrand`. -/
@[simp, grind =]
theorem ricciIntegrand_apply (hB : B.IsPoissonBracket) (g : CotangentNondegenerateMetric I M)
    (conn : ContravariantConnection hB) (x : M) (u v w₁ w₂ : TangentSpace I x →L[ℝ] ℝ) :
    ricciIntegrand hB g conn x u v w₁ w₂ = g x (curvatureAt hB conn x u w₁ w₂) v := rfl

/-- Pointwise contravariant Ricci tensor `Ric_x(u, v) = tr_g (w₁, w₂ ↦ g_x(R_x(u, w₁) w₂, v))`
(Equation `(2.7)` / `\label{e27}`). -/
def ricciTensor (hB : B.IsPoissonBracket) (g : CotangentNondegenerateMetric I M)
    (conn : ContravariantConnection hB) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x →L[ℝ] ℝ) :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ g.metricTrace x (ricciIntegrand hB g conn x u v))
    (fun u₁ u₂ v ↦ by
      have hB_add : ricciIntegrand hB g conn x (u₁ + u₂) v =
          ricciIntegrand hB g conn x u₁ v + ricciIntegrand hB g conn x u₂ v := by
        ext w₁ w₂; simp [ricciIntegrand, curvatureAt_add_left, map_add]
      rw [hB_add, g.metricTrace_add])
    (fun c u v ↦ by
      have hB_smul : ricciIntegrand hB g conn x (c • u) v =
          c • ricciIntegrand hB g conn x u v := by
        ext w₁ w₂; simp [ricciIntegrand, curvatureAt_smul_left, map_smul]
      rw [hB_smul, g.metricTrace_smul, smul_eq_mul])
    (fun u v₁ v₂ ↦ by
      have hB_add : ricciIntegrand hB g conn x u (v₁ + v₂) =
          ricciIntegrand hB g conn x u v₁ + ricciIntegrand hB g conn x u v₂ := by
        ext w₁ w₂; simp [ricciIntegrand, map_add]
      rw [hB_add, g.metricTrace_add])
    (fun c u v ↦ by
      have hB_smul : ricciIntegrand hB g conn x u (c • v) =
          c • ricciIntegrand hB g conn x u v := by
        ext w₁ w₂; simp [ricciIntegrand, map_smul]
      rw [hB_smul, g.metricTrace_smul, smul_eq_mul])

/-- Evaluation formula for `ricciTensor`. -/
theorem ricciTensor_apply (hB : B.IsPoissonBracket) (g : CotangentNondegenerateMetric I M)
    (conn : ContravariantConnection hB) (x : M) (u v : TangentSpace I x →L[ℝ] ℝ) :
    ricciTensor hB g conn x u v = g.metricTrace x (ricciIntegrand hB g conn x u v) := by
  simp [ricciTensor]

/-- Pseudo-orthonormal coframe expansion for `ricciTensor` (Equation `(2.7)` / `\label{e27}`). -/
theorem ricciTensor_eq_sum_pseudoOrthonormal (hB : B.IsPoissonBracket)
    (g : CotangentNondegenerateMetric I M) (conn : ContravariantConnection hB) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x →L[ℝ] ℝ)) (ε : ι → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1) (hb : ∀ i j, g x (b i) (b j) = if i = j then ε i else 0)
    (u v : TangentSpace I x →L[ℝ] ℝ) :
    ricciTensor hB g conn x u v = ∑ i, ε i * g x (curvatureAt hB conn x u (b i) (b i)) v :=
  g.metricTrace_eq_sum_pseudoOrthonormal x _ b ε hε hb

/-- Pointwise contravariant scalar curvature `S_x = tr_g (Ric_x)` (Equation `(2.8)` /
`\label{e270}`). -/
def scalarCurvature (hB : B.IsPoissonBracket) (g : CotangentNondegenerateMetric I M)
    (conn : ContravariantConnection hB) (x : M) : ℝ :=
  g.metricTrace x (ricciTensor hB g conn x)

/-- Evaluation formula for `scalarCurvature`. -/
theorem scalarCurvature_apply (hB : B.IsPoissonBracket) (g : CotangentNondegenerateMetric I M)
    (conn : ContravariantConnection hB) (x : M) :
    scalarCurvature hB g conn x = g.metricTrace x (ricciTensor hB g conn x) := by
  simp [scalarCurvature]

/-- Pseudo-orthonormal coframe expansion for `scalarCurvature` (Equation `(2.8)` /
`\label{e270}`). -/
theorem scalarCurvature_eq_sum_pseudoOrthonormal (hB : B.IsPoissonBracket)
    (g : CotangentNondegenerateMetric I M) (conn : ContravariantConnection hB) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x →L[ℝ] ℝ)) (ε : ι → ℝ)
    (hε : ∀ i, ε i ^ 2 = 1) (hb : ∀ i j, g x (b i) (b j) = if i = j then ε i else 0) :
    scalarCurvature hB g conn x = ∑ i, ε i * ricciTensor hB g conn x (b i) (b i) :=
  g.metricTrace_eq_sum_pseudoOrthonormal x _ b ε hε hb

/-- A triple `(M, g, Π)` is a pseudo-Riemannian Poisson manifold when `D Π = 0`, i.e.,
`♯_Π(α)(Π(β, γ)) - Π(D_α β, γ) - Π(β, D_α γ) = 0` for all smooth one-forms `α, β, γ`
(Equation `(2.4)`). -/
@[expose]
def IsPseudoRiemannianPoisson (hB : B.IsPoissonBracket) (_g : CotangentNondegenerateMetric I M)
    (conn : ContravariantConnection hB) : Prop :=
  ∀ α β γ : SmoothForm I M ℝ 1,
    anchorDeriv hB α (hB.oneFormPairing β γ) -
      hB.oneFormPairing (covDeriv conn α β) γ -
      hB.oneFormPairing β (covDeriv conn α γ) = 0

/-- Equivalence `D Π = 0 ↔ D J = 0` (`D_α (J β) = J (D_α β)`) for a metric-compatible
contravariant connection on `(M, g, Π)`. -/
theorem isPseudoRiemannianPoisson_iff_comm (hB : B.IsPoissonBracket)
    (g : CotangentNondegenerateMetric I M) {conn : ContravariantConnection hB}
    (hm : IsMetricCompatible hB g conn) :
    IsPseudoRiemannianPoisson hB g conn ↔
      ∀ α β : SmoothForm I M ℝ 1,
        covDeriv conn α (fieldEndomorphismForm hB g β) =
          fieldEndomorphismForm hB g (covDeriv conn α β) := by
  constructor
  · intro hp α β
    apply SmoothForm.degreeOneEquiv.injective
    refine ContMDiffSection.ext fun x ↦ ?_
    refine sub_eq_zero.mp ((g.nondegenerate x).1 _ fun v ↦ ?_)
    rw [ContinuousLinearMap.toBilinForm_apply, map_sub]
    let γ := extendOneForm x v
    have hpx := congrArg (· x) (hp α β γ)
    have h1 : g.eval (fieldEndomorphismForm hB g β) γ = hB.oneFormPairing β γ :=
      eval_fieldEndomorphismForm_left hB g β γ
    have h2 : g.eval (fieldEndomorphismForm hB g (covDeriv conn α β)) γ =
        hB.oneFormPairing (covDeriv conn α β) γ :=
      eval_fieldEndomorphismForm_left hB g (covDeriv conn α β) γ
    have h3 : g.eval (fieldEndomorphismForm hB g β) (covDeriv conn α γ) =
        hB.oneFormPairing β (covDeriv conn α γ) :=
      eval_fieldEndomorphismForm_left hB g β (covDeriv conn α γ)
    have hmx := congrArg (· x) (hm α (fieldEndomorphismForm hB g β) γ)
    rw [h1, h3] at hmx
    have h2x := congrArg (· x) h2
    simp only [γ, sub_apply, ContMDiffMap.coe_zero, Pi.zero_apply,
      ContMDiffMap.coe_sub, ContMDiffMap.coe_add, Pi.sub_apply, Pi.add_apply,
      CotangentNondegenerateMetric.eval_apply, extendOneForm_apply_self] at hpx hmx h2x ⊢
    linarith
  · intro hcomm α β γ
    have h1 := eval_fieldEndomorphismForm_left hB g β γ
    have h2 := eval_fieldEndomorphismForm_left hB g (covDeriv conn α β) γ
    have h3 := eval_fieldEndomorphismForm_left hB g β (covDeriv conn α γ)
    have hmx := hm α (fieldEndomorphismForm hB g β) γ
    rw [h1, h3, hcomm α β, h2] at hmx
    rw [hmx]
    ring

/-- Contravariant Hessian `H_Π^f(α, β) = -g(D_α(J df), β)` of a smooth function `f`
(Equation `(2.6)`). -/
def contravariantHessian (hB : B.IsPoissonBracket) (g : CotangentNondegenerateMetric I M)
    (conn : ContravariantConnection hB) (f : C^∞⟮I, M; ℝ⟯)
    (α β : SmoothForm I M ℝ 1) : C^∞⟮I, M; ℝ⟯ :=
  -g.eval (covDeriv conn α (fieldEndomorphismForm hB g
    (mextDerivₗ I 0 (SmoothForm.ofFunction f)))) β

/-- Pointwise contravariant Laplacian `Δ^D(f)(x) = tr_g (u, v ↦ g_x((D_u(J df))_x, v))`
(Equation `(2.6)`). -/
def contravariantLaplacian (hB : B.IsPoissonBracket) (g : CotangentNondegenerateMetric I M)
    (conn : ContravariantConnection hB) (f : C^∞⟮I, M; ℝ⟯) (x : M) : ℝ :=
  g.metricTrace x
    (LinearMap.mk₂ ℝ
      (fun u v ↦ g x
        (SmoothForm.degreeOneEquiv
          (covDeriv conn (extendOneForm x u)
            (fieldEndomorphismForm hB g (mextDerivₗ I 0 (SmoothForm.ofFunction f)))) x) v)
      (fun u₁ u₂ v ↦ by
        have h_add : SmoothForm.degreeOneEquiv
            (covDeriv conn (extendOneForm x (u₁ + u₂))
              (fieldEndomorphismForm hB g (mextDerivₗ I 0 (SmoothForm.ofFunction f)))) x =
            SmoothForm.degreeOneEquiv
              (covDeriv conn (extendOneForm x u₁ + extendOneForm x u₂)
                (fieldEndomorphismForm hB g (mextDerivₗ I 0 (SmoothForm.ofFunction f)))) x := by
          let L : SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] SmoothForm I M ℝ 1 :=
            { toFun := fun ξ ↦ covDeriv conn ξ
                (fieldEndomorphismForm hB g (mextDerivₗ I 0 (SmoothForm.ofFunction f)))
              map_add' := fun a b ↦ covDeriv_add_left conn a b _
              map_smul' := fun r a ↦ covDeriv_smul_left conn r a _ }
          have hz := smoothOneForm_cinftyLinear_apply_eq_zero_of_apply_eq_zero L
            (α := extendOneForm x (u₁ + u₂) - (extendOneForm x u₁ + extendOneForm x u₂))
            (x₀ := x) (by simp)
          have hsub : L (extendOneForm x (u₁ + u₂) - (extendOneForm x u₁ + extendOneForm x u₂)) =
              L (extendOneForm x (u₁ + u₂)) - L (extendOneForm x u₁ + extendOneForm x u₂) :=
            map_sub _ _ _
          rw [hsub, map_sub, ContMDiffSection.coe_sub, Pi.sub_apply, sub_eq_zero] at hz
          exact hz
        rw [h_add, covDeriv_add_left, map_add, ContMDiffSection.coe_add, Pi.add_apply, map_add,
          add_apply])
      (fun c u v ↦ by
        have h_smul : SmoothForm.degreeOneEquiv
            (covDeriv conn (extendOneForm x (c • u))
              (fieldEndomorphismForm hB g (mextDerivₗ I 0 (SmoothForm.ofFunction f)))) x =
            SmoothForm.degreeOneEquiv
              (covDeriv conn (c • extendOneForm x u)
                (fieldEndomorphismForm hB g (mextDerivₗ I 0 (SmoothForm.ofFunction f)))) x := by
          let L : SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] SmoothForm I M ℝ 1 :=
            { toFun := fun ξ ↦ covDeriv conn ξ
                (fieldEndomorphismForm hB g (mextDerivₗ I 0 (SmoothForm.ofFunction f)))
              map_add' := fun a b ↦ covDeriv_add_left conn a b _
              map_smul' := fun r a ↦ covDeriv_smul_left conn r a _ }
          have hz := smoothOneForm_cinftyLinear_apply_eq_zero_of_apply_eq_zero L
            (α := extendOneForm x (c • u) - c • extendOneForm x u)
            (x₀ := x) (by simp)
          have hsub : L (extendOneForm x (c • u) - c • extendOneForm x u) =
              L (extendOneForm x (c • u)) - L (c • extendOneForm x u) :=
            map_sub _ _ _
          rw [hsub, map_sub, ContMDiffSection.coe_sub, Pi.sub_apply, sub_eq_zero] at hz
          exact hz
        rw [h_smul, covDeriv_real_smul_left, map_smul, ContMDiffSection.coe_smul, Pi.smul_apply,
          map_smul, smul_apply, smul_eq_mul])
      (fun _ _ _ ↦ map_add _ _ _)
      (fun _ _ _ ↦ map_smul _ _ _))

/-- Characterization of `contravariantLaplacian` as the metric trace of any bilinear form
evaluating to `g_x((D_u(J df))_x, v)`. -/
theorem contravariantLaplacian_eq_metricTrace (hB : B.IsPoissonBracket)
    (g : CotangentNondegenerateMetric I M) (conn : ContravariantConnection hB)
    (f : C^∞⟮I, M; ℝ⟯) (x : M)
    (T : LinearMap.BilinForm ℝ (TangentSpace I x →L[ℝ] ℝ))
    (hT : ∀ u v, T u v = g x
      (SmoothForm.degreeOneEquiv
        (covDeriv conn (extendOneForm x u)
          (fieldEndomorphismForm hB g (mextDerivₗ I 0 (SmoothForm.ofFunction f)))) x) v) :
    contravariantLaplacian hB g conn f x = g.metricTrace x T := by
  simp only [contravariantLaplacian]
  congr 1
  ext u v
  rw [LinearMap.mk₂_apply, hT]

/-- A smooth function `f` on `(M, B)` is a Casimir function when it lies in the Poisson center
(`∀ g, B f g = 0`, equivalently `J df = 0`). -/
@[expose]
def IsCasimir (hB : B.IsPoissonBracket) (f : C^∞⟮I, M; ℝ⟯) : Prop :=
  f ∈ hB.poissonCenter

/-- Characterization of a Casimir function via vanishing of `fieldEndomorphismForm hB g (df)`. -/
theorem isCasimir_iff_fieldEndomorphismForm_mextDeriv_eq_zero (hB : B.IsPoissonBracket)
    (g : CotangentNondegenerateMetric I M) (f : C^∞⟮I, M; ℝ⟯) :
    IsCasimir hB f ↔
      fieldEndomorphismForm hB g (mextDerivₗ I 0 (SmoothForm.ofFunction f)) = 0 := by
  rw [IsCasimir, hB.mem_poissonCenter_iff_hamiltonianVectorField_eq_zero]
  constructor
  · intro hf
    apply SmoothForm.degreeOneEquiv.injective
    refine ContMDiffSection.ext fun x ↦ ?_
    rw [fieldEndomorphismForm_apply, map_zero, ContMDiffSection.coe_zero, Pi.zero_apply]
    refine (g.nondegenerate x).1 _ fun v ↦ ?_
    rw [ContinuousLinearMap.toBilinForm_apply, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction,
      cometric_fieldEndomorphism_mvfderiv, hB.sharpAt_skew, hB.sharpAt_mvfderiv, hf]
    simp
  · intro hJ
    ext x
    apply tangentToPointDerivation_injective x
    ext (k : C^∞⟮I, M; ℝ⟯)
    rw [tangentToPointDerivation_apply, tangentToPointDerivation_apply,
      hB.mvfderiv_hamiltonianVectorField, ContMDiffSection.coe_zero, Pi.zero_apply, map_zero,
      hB.skew f k, ContMDiffMap.coe_neg, Pi.neg_apply]
    have hkx := congrArg (· x)
      (eval_fieldEndomorphismForm_mextDeriv hB g f (mextDerivₗ I 0 (SmoothForm.ofFunction k)))
    rw [hJ, CotangentNondegenerateMetric.eval_apply] at hkx
    simp only [map_zero, ContMDiffSection.coe_zero, Pi.zero_apply, zero_apply,
      ContMDiffMap.coe_neg, Pi.neg_apply, anchorDeriv_mextDeriv_ofFunction] at hkx
    linarith

/-- If `f` is a Casimir function, its contravariant Laplacian vanishes everywhere. -/
theorem IsCasimir.contravariantLaplacian_eq_zero {hB : B.IsPoissonBracket}
    (g : CotangentNondegenerateMetric I M) (conn : ContravariantConnection hB)
    {f : C^∞⟮I, M; ℝ⟯} (hf : IsCasimir hB f) (x : M) :
    contravariantLaplacian hB g conn f x = 0 := by
  have hJ : fieldEndomorphismForm hB g (mextDerivₗ I 0 (SmoothForm.ofFunction f)) = 0 :=
    (isCasimir_iff_fieldEndomorphismForm_mextDeriv_eq_zero hB g f).mp hf
  rw [contravariantLaplacian, ← g.metricTrace_zero x]
  congr 1
  ext u v
  simp [hJ]

end RicciAndLaplacian

end Papers.arxiv_2201_13134

end
