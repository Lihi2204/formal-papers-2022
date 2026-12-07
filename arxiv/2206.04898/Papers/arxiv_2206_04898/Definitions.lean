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

public import PaperLib.Geometry.Contact.AlmostContactMetric
public import PaperLib.Geometry.Contact.TransSasakianCurvature
public import PaperLib.Geometry.DifferentialGeometry.RicciSolitonCalculus
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar

/-!
# Definitions for Quasi Yamabe Solitons on Contact Metric Manifolds

Core definitions for Yamabe solitons, Yamabe gradient solitons, quasi Yamabe solitons, quasi
Yamabe gradient solitons, the contact metric structure operators `h = (1 / 2) 𝓛_ξ φ` and
`l = R(·, ξ) ξ`, and the Ricci-operator commutativity condition `Q φ = φ Q`, built on
`TauCeti.Manifold.lieDerivMetric`, `hessian`, and `mgradient`.

## Main declarations
- `Papers.arxiv_2206_04898.IsYamabeSoliton`: Yamabe soliton equation `(1 / 2) 𝓛_V g = (r - λ) g`.
- `Papers.arxiv_2206_04898.IsYamabeGradientSoliton`: Yamabe gradient soliton equation
  `Hess f = (r - λ) g`.
- `Papers.arxiv_2206_04898.IsQuasiYamabeSoliton`: quasi Yamabe soliton equation
  `(1 / 2) 𝓛_V g = (r - λ) g + m⁻¹ V^♭ ⊗ V^♭` (`m ≠ 0`).
- `Papers.arxiv_2206_04898.IsQuasiYamabeGradientSoliton`: quasi Yamabe gradient soliton equation
  `Hess f = (r - λ) g + m⁻¹ df ⊗ df` (`m ≠ 0`).
- `Papers.arxiv_2206_04898.hOp`, `Papers.arxiv_2206_04898.lOp`: fundamental contact metric
  endomorphisms `h = (1 / 2) 𝓛_ξ φ` and `l = R(·, ξ) ξ`.
- `Papers.arxiv_2206_04898.RicciCommutesPhi`: commutativity `Q φ = φ Q` of the Ricci operator
  with the structure tensor `φ`.

## Source correspondence
- `484.tex` (`arXiv:2206.04898v2`):
  - Section 1: `IsYamabeSoliton`, `IsYamabeGradientSoliton`,
    `IsQuasiYamabeSoliton`, `IsQuasiYamabeGradientSoliton`.
  - Section 2 (Eq. (6), `484.tex:81`, `Q φ = φ Q`): `hOp`, `lOp`,
    `RicciCommutesPhi`.

## Formalization Notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_04898

open Bundle CovariantDerivative TauCeti.Manifold
open scoped ContDiff Manifold

section Solitons

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A smooth vector field `V` with constant `λ : ℝ` defines a *Yamabe soliton* on `(M, g)` if
`(1 / 2) (𝓛_V g)_x(u, v) = (r(x) - λ) ⟪u, v⟫` at every point `x : M`, where `r` is the scalar
curvature of `(M, g)`. -/
@[nolint defsWithUnderscore]
def IsYamabeSoliton (V : Π x : M, TangentSpace I x) (lam : ℝ) : Prop :=
  CMDiff ∞ (T% V) ∧ ∀ (x : M) (u v : TangentSpace I x),
    (1 / 2 : ℝ) * lieDerivMetric I V x u v =
      ((leviCivitaConnection I M).scalarCurvature x - lam) * inner ℝ u v

/-- Unfolding lemma for `IsYamabeSoliton`. -/
theorem isYamabeSoliton_def (V : Π x : M, TangentSpace I x) (lam : ℝ) :
    IsYamabeSoliton I V lam ↔ CMDiff ∞ (T% V) ∧ ∀ (x : M) (u v : TangentSpace I x),
      (1 / 2 : ℝ) * lieDerivMetric I V x u v =
        ((leviCivitaConnection I M).scalarCurvature x - lam) * inner ℝ u v :=
  Iff.rfl

/-- A smooth function `f : M → ℝ` with constant `λ : ℝ` defines a *Yamabe gradient soliton* on
`(M, g)` (`m = ∞`) if `Hess f(u, v) = (r(x) - λ) ⟪u, v⟫` at every point `x : M`. -/
@[nolint defsWithUnderscore]
def IsYamabeGradientSoliton (f : M → ℝ) (lam : ℝ) : Prop :=
  ContMDiff I 𝓘(ℝ) ∞ f ∧ ∀ (x : M) (u v : TangentSpace I x),
    hessian I f x u v = ((leviCivitaConnection I M).scalarCurvature x - lam) * inner ℝ u v

/-- Unfolding lemma for `IsYamabeGradientSoliton`. -/
theorem isYamabeGradientSoliton_def (f : M → ℝ) (lam : ℝ) :
    IsYamabeGradientSoliton I f lam ↔
      ContMDiff I 𝓘(ℝ) ∞ f ∧ ∀ (x : M) (u v : TangentSpace I x),
        hessian I f x u v =
          ((leviCivitaConnection I M).scalarCurvature x - lam) * inner ℝ u v :=
  Iff.rfl

/-- Equivalence between the Hessian equation of a Yamabe gradient soliton and the covariant
derivative equation `∇_u (grad f) = (r(x) - λ) u`. -/
theorem isYamabeGradientSoliton_iff_covDeriv (f : M → ℝ) (lam : ℝ) :
    IsYamabeGradientSoliton I f lam ↔
      ContMDiff I 𝓘(ℝ) ∞ f ∧ ∀ (x : M) (u : TangentSpace I x),
        leviCivitaConnection I M (mgradient I f) x u =
          ((leviCivitaConnection I M).scalarCurvature x - lam) • u := by
  refine ⟨fun ⟨hf, h⟩ ↦ ⟨hf, fun x u ↦ ext_inner_right ℝ fun v ↦ ?_⟩,
    fun ⟨hf, h⟩ ↦ ⟨hf, fun x u v ↦ ?_⟩⟩
  · have hx := h x u v
    rw [hessian_def] at hx
    rw [hx, inner_smul_left, RCLike.conj_to_real]
  · have hx := congrArg (fun w ↦ inner ℝ w v) (h x u)
    simpa only [← hessian_def, inner_smul_left, RCLike.conj_to_real] using hx

/-- A smooth function `f : M → ℝ` is a Yamabe gradient soliton if and only if its gradient
vector field `mgradient I f` is a Yamabe soliton. -/
theorem isYamabeGradientSoliton_iff_isYamabeSoliton
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (lam : ℝ) :
    IsYamabeGradientSoliton I f lam ↔ IsYamabeSoliton I (mgradient I f) lam := by
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hgrad : CMDiff ∞ (T% (mgradient I f)) :=
    contMDiff_mgradient (I := I) (f := f) (n := ∞) (by simpa using hf)
  rw [isYamabeGradientSoliton_def, isYamabeSoliton_def]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨hgrad, fun x u v ↦ ?_⟩, fun ⟨_, h⟩ ↦ ⟨hf, fun x u v ↦ ?_⟩⟩
  · rw [lieDerivMetric_mgradient_eq_two_mul_hessian hf x u v, h x u v]; ring
  · have hx := h x u v
    rw [lieDerivMetric_mgradient_eq_two_mul_hessian hf x u v] at hx
    linarith

/-- A smooth vector field `V` with constants `λ, m : ℝ` (`m ≠ 0`) defines a *quasi Yamabe soliton*
on `(M, g)` if `(1 / 2) (𝓛_V g)_x(u, v) = (r(x) - λ) ⟪u, v⟫ + m⁻¹ ⟪V(x), u⟫ ⟪V(x), v⟫` at every
point `x : M`. -/
@[nolint defsWithUnderscore]
def IsQuasiYamabeSoliton (V : Π x : M, TangentSpace I x) (lam m : ℝ) : Prop :=
  m ≠ 0 ∧ CMDiff ∞ (T% V) ∧ ∀ (x : M) (u v : TangentSpace I x),
    (1 / 2 : ℝ) * lieDerivMetric I V x u v =
      ((leviCivitaConnection I M).scalarCurvature x - lam) * inner ℝ u v +
        m⁻¹ * inner ℝ (V x) u * inner ℝ (V x) v

/-- Unfolding lemma for `IsQuasiYamabeSoliton`. -/
theorem isQuasiYamabeSoliton_def (V : Π x : M, TangentSpace I x) (lam m : ℝ) :
    IsQuasiYamabeSoliton I V lam m ↔ m ≠ 0 ∧ CMDiff ∞ (T% V) ∧ ∀ (x : M) (u v : TangentSpace I x),
      (1 / 2 : ℝ) * lieDerivMetric I V x u v =
        ((leviCivitaConnection I M).scalarCurvature x - lam) * inner ℝ u v +
          m⁻¹ * inner ℝ (V x) u * inner ℝ (V x) v :=
  Iff.rfl

/-- A smooth function `f : M → ℝ` with constants `λ, m : ℝ` (`m ≠ 0`) defines a *quasi Yamabe
gradient soliton* on `(M, g)` if `Hess f(u, v) = (r(x) - λ) ⟪u, v⟫ + m⁻¹ df(u) df(v)` at every
point `x : M`. -/
@[nolint defsWithUnderscore]
def IsQuasiYamabeGradientSoliton (f : M → ℝ) (lam m : ℝ) : Prop :=
  m ≠ 0 ∧ ContMDiff I 𝓘(ℝ) ∞ f ∧ ∀ (x : M) (u v : TangentSpace I x),
    hessian I f x u v =
      ((leviCivitaConnection I M).scalarCurvature x - lam) * inner ℝ u v +
        m⁻¹ * mvfderiv I f x u * mvfderiv I f x v

/-- Unfolding lemma for `IsQuasiYamabeGradientSoliton`. -/
theorem isQuasiYamabeGradientSoliton_def (f : M → ℝ) (lam m : ℝ) :
    IsQuasiYamabeGradientSoliton I f lam m ↔
      m ≠ 0 ∧ ContMDiff I 𝓘(ℝ) ∞ f ∧ ∀ (x : M) (u v : TangentSpace I x),
        hessian I f x u v =
          ((leviCivitaConnection I M).scalarCurvature x - lam) * inner ℝ u v +
            m⁻¹ * mvfderiv I f x u * mvfderiv I f x v :=
  Iff.rfl

/-- Equivalence between the Hessian equation of a quasi Yamabe gradient soliton and the covariant
derivative equation `∇_u (grad f) = (r(x) - λ) u + m⁻¹ ⟪u, grad f⟫ grad f`. -/
theorem isQuasiYamabeGradientSoliton_iff_covDeriv (f : M → ℝ) (lam m : ℝ) :
    IsQuasiYamabeGradientSoliton I f lam m ↔
      m ≠ 0 ∧ ContMDiff I 𝓘(ℝ) ∞ f ∧ ∀ (x : M) (u : TangentSpace I x),
        leviCivitaConnection I M (mgradient I f) x u =
          ((leviCivitaConnection I M).scalarCurvature x - lam) • u +
            (m⁻¹ * inner ℝ u (mgradient I f x)) • mgradient I f x := by
  refine ⟨fun ⟨hm, hf, h⟩ ↦ ⟨hm, hf, fun x u ↦ ext_inner_right ℝ fun v ↦ ?_⟩,
    fun ⟨hm, hf, h⟩ ↦ ⟨hm, hf, fun x u v ↦ ?_⟩⟩
  · have hx := h x u v
    rw [hessian_def, ← inner_mgradient_right (I := I) u, ← inner_mgradient (I := I) v] at hx
    rw [hx, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real]
  · have hx := congrArg (fun w ↦ inner ℝ w v) (h x u)
    simp only [← hessian_def, inner_add_left, inner_smul_left, RCLike.conj_to_real] at hx
    rw [inner_mgradient_right (I := I) u, inner_mgradient (I := I) v] at hx
    exact hx

/-- A smooth function `f : M → ℝ` is a quasi Yamabe gradient soliton if and only if its gradient
vector field `mgradient I f` is a quasi Yamabe soliton. -/
theorem isQuasiYamabeGradientSoliton_iff_isQuasiYamabeSoliton
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (lam m : ℝ) :
    IsQuasiYamabeGradientSoliton I f lam m ↔ IsQuasiYamabeSoliton I (mgradient I f) lam m := by
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hgrad : CMDiff ∞ (T% (mgradient I f)) :=
    contMDiff_mgradient (I := I) (f := f) (n := ∞) (by simpa using hf)
  rw [isQuasiYamabeGradientSoliton_def, isQuasiYamabeSoliton_def]
  refine ⟨fun ⟨hm, _, h⟩ ↦ ⟨hm, hgrad, fun x u v ↦ ?_⟩,
    fun ⟨hm, _, h⟩ ↦ ⟨hm, hf, fun x u v ↦ ?_⟩⟩
  · rw [lieDerivMetric_mgradient_eq_two_mul_hessian hf x u v, h x u v,
      inner_mgradient (I := I) u, inner_mgradient (I := I) v]
    ring
  · have hx := h x u v
    rw [lieDerivMetric_mgradient_eq_two_mul_hessian hf x u v,
      inner_mgradient (I := I) u, inner_mgradient (I := I) v] at hx
    linarith

end Solitons

section ContactHOp

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The fundamental contact metric `(1, 1)`-tensor field `h = (1 / 2) 𝓛_ξ φ`, realized pointwise as
`h_x(u) = φ_x(∇_u ξ) + φ_x(φ_x(u))` so that `∇_u ξ = -φ_x(u) - φ_x(h_x(u))`. -/
@[expose, nolint defsWithUnderscore] def hOp (S : AlmostContactMetricStructure I M) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x where
  toFun u := S.φ x (leviCivitaConnection I M S.ξ x u) + S.φ x (S.φ x u)
  map_add' u v := by simp only [map_add]; abel
  map_smul' c u := by simp only [map_smul, RingHom.id_apply, smul_add]

/-- Unfolding lemma for `hOp`. -/
theorem hOp_def (S : AlmostContactMetricStructure I M) (x : M) (u : TangentSpace I x) :
    hOp S x u = S.φ x (leviCivitaConnection I M S.ξ x u) + S.φ x (S.φ x u) := rfl

end ContactHOp

section ContactCurvatureOps

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The Jacobi-type operator `l_x(u) = R_x(u, ξ_x) ξ_x` along the Reeb vector field `ξ`. -/
@[expose, nolint defsWithUnderscore] def lOp (S : AlmostContactMetricStructure I M) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x where
  toFun u := (leviCivitaConnection I M).curvatureTensor x u (S.ξ x) (S.ξ x)
  map_add' u v := by simp only [map_add, LinearMap.add_apply]
  map_smul' c u := by simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply]

/-- Unfolding lemma for `lOp`. -/
theorem lOp_def (S : AlmostContactMetricStructure I M) (x : M) (u : TangentSpace I x) :
    lOp S x u = (leviCivitaConnection I M).curvatureTensor x u (S.ξ x) (S.ξ x) := rfl

/-- Commutativity `Q φ = φ Q` of the Ricci operator `Q` with the structure endomorphism `φ` at
every point of `M`. -/
@[nolint defsWithUnderscore]
def RicciCommutesPhi (S : AlmostContactMetricStructure I M) : Prop :=
  ∀ (x : M) (u : TangentSpace I x), ricciOperator I x (S.φ x u) = S.φ x (ricciOperator I x u)

/-- Unfolding lemma for `RicciCommutesPhi`. -/
theorem ricciCommutesPhi_def (S : AlmostContactMetricStructure I M) :
    RicciCommutesPhi S ↔
      ∀ (x : M) (u : TangentSpace I x), ricciOperator I x (S.φ x u) = S.φ x (ricciOperator I x u) :=
  Iff.rfl

end ContactCurvatureOps

end Papers.arxiv_2206_04898
