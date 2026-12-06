module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaojun Dong, Fengyu Le, Meng Zhang,
   Si-Jing Tao, Chao Wang, Yong-Jian Han, Guo-Ping Guo, "Generalization to the Natural Gradient
   Descent", arXiv:2210.02764, https://arxiv.org/abs/2210.02764. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.Multivariate.Basic
public import PaperLib.Optimization.FirstOrder.PullbackNaturalGradient.Euclidean
public import PaperLib.Optimization.FirstOrder.PullbackNaturalGradient.Manifold
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Generalization to the Natural Gradient Descent: Core Theory & Algorithm

Formalization of Sections 1–3 and Figures 1 and 3 from Shaojun Dong, Fengyu Le, Meng Zhang,
Si-Jing Tao, Chao Wang, Yong-Jian Han, and Guo-Ping Guo, *Generalization to the Natural Gradient
Descent* (`arXiv:2210.02764`).

## Main declarations

* **Section 1 (Gradient Descent, Natural Gradient Descent & Fisher Information)**:
  `gdUpdate`, `ngdUpdate`, `ngdUpdate_one`, `fisherInfoMatrix`, `paramFisherInfoMatrix`,
  `paramFisherInfoMatrix_eq_score_div`, `fisherInfoMatrix_eq_pullbackMetric`, and
  `fisherInfoMatrix_eq_horizon_fisherMatrix` (Eqs. (1)–(3)).
* **Section 2 (Steepest Descent, Lagrange Multipliers & Pullback Metric)**:
  `manifoldNgdUpdate`, `steepestDescentDir`, `steepestDescent_firstOrder_min`,
  `steepestDescent_firstOrder_unique`, `ngdDirection_riesz_iff`, `ngdDirection_descent`,
  `coordGrad`, `coordGrad_eq_gradient`, `withMetric_neg_mgradient_coord`, `coordGrad_comp`,
  `coordSteepestDescent_lagrange_iff`, `coordSteepestDescent_eq_neg_inv_mulVec`,
  `pullbackMetric`, `pullbackMetric_posDef_iff`, and `pullbackMetric_manifold_eq`
  (Eqs. (4), (7), (9); Fig. 1).
* **Section 3 (Generalized NGD Algorithm & Reference Metrics)**:
  `euclidRefMetric`, `regHessianRefMetric`, `hessianRefMetric`, `hessianPullbackMetric`,
  `hessianPullbackMetric_isSymm`, `hessianPullbackMetric_posSemidef`,
  `hessianPullbackMetric_posDef_minEigenvalue_add_tenth`,
  `hessianPullbackMetric_pushforward_proj`,
  `hessianPullbackMetric_coordGrad_pushforward_proj`,
  `generalizedNgdDirection`, `generalizedNgdStep`, `IsNgdDirection`,
  `isNgdDirection_generalizedNgdDirection`, and `generalizedNgdDirection_descent`
  (Eqs. (12)–(14); Fig. 3).
-/

public section

namespace Papers.arxiv_2210_02764

open Bundle Filter Manifold MeasureTheory Optimization.NaturalGradient Set TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix RealInnerProductSpace Topology

noncomputable section

/-! ### 1. Section 1: Gradient Descent, Natural Gradient Descent & Fisher Information -/

section CoreUpdatesAndMetrics

/-- Euclidean gradient descent parameter update `x - η • gradL`. -/
@[nolint defsWithUnderscore]
def gdUpdate {m : ℕ} (x gradL : EuclideanSpace ℝ (Fin m)) (η : ℝ) : EuclideanSpace ℝ (Fin m) :=
  x - η • gradL

/-- Definitional unfolding of `gdUpdate`. -/
theorem gdUpdate_def {m : ℕ} (x gradL : EuclideanSpace ℝ (Fin m)) (η : ℝ) :
    gdUpdate x gradL η = x - η • gradL := by rw [gdUpdate]

/-- Coordinate evaluation of `gdUpdate`. -/
@[simp, grind =]
theorem gdUpdate_apply {m : ℕ} (x gradL : EuclideanSpace ℝ (Fin m)) (η : ℝ) (i : Fin m) :
    gdUpdate x gradL η i = x i - η * gradL i := by rw [gdUpdate_def]; rfl

/-- A zero step size in `gdUpdate` leaves the parameter vector unchanged. -/
@[simp]
theorem gdUpdate_zero {m : ℕ} (x gradL : EuclideanSpace ℝ (Fin m)) : gdUpdate x gradL 0 = x := by
  rw [gdUpdate_def, zero_smul, sub_zero]

/-- Natural gradient descent parameter update `x - η • (G⁻¹ *ᵥ gradL)` for a metric matrix `G`. -/
@[nolint defsWithUnderscore]
def ngdUpdate {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ)
    (x gradL : EuclideanSpace ℝ (Fin m)) (η : ℝ) : EuclideanSpace ℝ (Fin m) :=
  x - η • (WithLp.equiv 2 (Fin m → ℝ)).symm (G⁻¹ *ᵥ gradL.ofLp)

/-- Definitional unfolding of `ngdUpdate`. -/
theorem ngdUpdate_def {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ)
    (x gradL : EuclideanSpace ℝ (Fin m)) (η : ℝ) :
    ngdUpdate G x gradL η =
      x - η • (WithLp.equiv 2 (Fin m → ℝ)).symm (G⁻¹ *ᵥ gradL.ofLp) := by
  rw [ngdUpdate]

/-- Coordinate evaluation of `ngdUpdate`. -/
@[simp, grind =]
theorem ngdUpdate_apply {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ)
    (x gradL : EuclideanSpace ℝ (Fin m)) (η : ℝ) (i : Fin m) :
    ngdUpdate G x gradL η i = x i - η * (G⁻¹ *ᵥ gradL.ofLp) i := by rw [ngdUpdate_def]; rfl

/-- A zero step size in `ngdUpdate` leaves the parameter vector unchanged. -/
@[simp]
theorem ngdUpdate_zero {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ)
    (x gradL : EuclideanSpace ℝ (Fin m)) : ngdUpdate G x gradL 0 = x := by
  rw [ngdUpdate_def, zero_smul, sub_zero]

/-- Under `G = 1`, natural gradient descent coincides with standard gradient descent. -/
@[simp]
theorem ngdUpdate_one {m : ℕ} (x gradL : EuclideanSpace ℝ (Fin m)) (η : ℝ) :
    ngdUpdate (1 : Matrix (Fin m) (Fin m) ℝ) x gradL η = gdUpdate x gradL η := by
  rw [ngdUpdate_def, inv_one, Matrix.one_mulVec]; rfl

/-- Empirical Fisher information matrix `G^{FI}_{i,j} = ∑ s, p s * dlogp s i * dlogp s j`. -/
@[nolint defsWithUnderscore]
def fisherInfoMatrix {α : Type*} {m : ℕ} (p : α → ℝ) (dlogp : α → Fin m → ℝ)
    [Fintype α] : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ ∑ s : α, p s * dlogp s i * dlogp s j

/-- Definitional unfolding of `fisherInfoMatrix`. -/
theorem fisherInfoMatrix_def {α : Type*} {m : ℕ} (p : α → ℝ) (dlogp : α → Fin m → ℝ)
    [Fintype α] :
    fisherInfoMatrix p dlogp = Matrix.of fun i j ↦ ∑ s : α, p s * dlogp s i * dlogp s j := by
  rw [fisherInfoMatrix]

/-- Entrywise coordinate formula for `fisherInfoMatrix`. -/
@[simp, grind =]
theorem fisherInfoMatrix_apply {α : Type*} {m : ℕ} (p : α → ℝ) (dlogp : α → Fin m → ℝ)
    [Fintype α] (i j : Fin m) :
    fisherInfoMatrix p dlogp i j = ∑ s : α, p s * dlogp s i * dlogp s j := by
  rw [fisherInfoMatrix_def]; rfl

/-- Symmetry of `fisherInfoMatrix p dlogp`. -/
theorem fisherInfoMatrix_isSymm {α : Type*} {m : ℕ} (p : α → ℝ) (dlogp : α → Fin m → ℝ)
    [Fintype α] : (fisherInfoMatrix p dlogp).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, fisherInfoMatrix_apply]
  exact Finset.sum_congr rfl fun s _ ↦ by ring

/-- Positive semidefiniteness of `fisherInfoMatrix p dlogp` for nonnegative weights `p s`. -/
theorem fisherInfoMatrix_posSemidef {α : Type*} {m : ℕ} (p : α → ℝ) (dlogp : α → Fin m → ℝ)
    [Fintype α] (hp : ∀ s : α, 0 ≤ p s) : (fisherInfoMatrix p dlogp).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fisherInfoMatrix_isSymm p dlogp, fun v ↦ ?_⟩
  change 0 ≤ v ⬝ᵥ (fisherInfoMatrix p dlogp *ᵥ v)
  have h1 : v ⬝ᵥ (fisherInfoMatrix p dlogp *ᵥ v) =
      ∑ i : Fin m, ∑ s : α, ∑ j : Fin m, v i * (p s * dlogp s i * dlogp s j) * v j := by
    simp only [dotProduct, Matrix.mulVec, fisherInfoMatrix_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm
      (f := fun (j : Fin m) (s : α) ↦ v i * (p s * dlogp s i * dlogp s j * v j))]
    exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : (∑ s : α, p s * (∑ i : Fin m, v i * dlogp s i) ^ 2) =
      ∑ s : α, ∑ i : Fin m, ∑ j : Fin m, v i * (p s * dlogp s i * dlogp s j) * v j := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, Finset.sum_comm, ← h2]
  exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (hp s) (sq_nonneg _)

/-- Bridge from `fisherInfoMatrix p dlogp` to `InformationTheory.fisherMatrix` on the weighted
counting measure `Measure.count.withDensity (fun s ↦ ENNReal.ofReal (p s))`. -/
theorem fisherInfoMatrix_eq_horizon_fisherMatrix {α : Type*} [Fintype α] {m : ℕ}
    (p : α → ℝ) (dlogp : α → Fin m → ℝ) (hp : ∀ s : α, 0 ≤ p s) :
    let _ : MeasurableSpace α := ⊤
    ∃ S : (Fin m → ℝ) →L[ℝ]
      Lp ℝ 2 (Measure.count.withDensity (fun s ↦ ENNReal.ofReal (p s))),
      fisherInfoMatrix p dlogp = InformationTheory.fisherMatrix S := by
  let _ : MeasurableSpace α := ⊤
  let μ : Measure α := Measure.count.withDensity (fun s ↦ ENNReal.ofReal (p s))
  have hfin : IsFiniteMeasure μ := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, lintegral_count, tsum_fintype]
    exact ENNReal.sum_lt_top.2 fun s _ ↦ ENNReal.ofReal_lt_top
  have hmem : ∀ k : Fin m, MemLp (fun s : α ↦ dlogp s k) 2 μ := fun k ↦
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable (∑ t : α, ‖dlogp t k‖)
      (Eventually.of_forall fun s ↦
        Finset.single_le_sum (fun t _ ↦ norm_nonneg (dlogp t k)) (Finset.mem_univ s))
  let L : (Fin m → ℝ) →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := fun v ↦ ∑ k : Fin m, v k • (hmem k).toLp (fun s : α ↦ dlogp s k)
      map_add' := fun u v ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  refine ⟨L.toContinuousLinearMap, ?_⟩
  ext i j
  rw [fisherInfoMatrix_apply, InformationTheory.fisherMatrix_apply_eq_integral]
  have hS : ∀ k : Fin m,
      (L.toContinuousLinearMap (Pi.single k (1 : ℝ))) =ᵐ[μ] fun s : α ↦ dlogp s k := fun k ↦ by
    have heq : L.toContinuousLinearMap (Pi.single k (1 : ℝ)) =
        (hmem k).toLp (fun s : α ↦ dlogp s k) := by simp [L, Pi.single_apply]
    rw [heq]; exact (hmem k).coeFn_toLp
  have hae : (fun s : α ↦ (L.toContinuousLinearMap (Pi.single i (1 : ℝ))) s *
      (L.toContinuousLinearMap (Pi.single j (1 : ℝ))) s) =ᵐ[μ]
      fun s : α ↦ dlogp s i * dlogp s j :=
    (hS i).mp ((hS j).mono fun s hjs his ↦ congrArg₂ (· * ·) his hjs)
  rw [integral_congr_ae hae]
  have hμ : μ = Measure.count.withDensity (fun s : α ↦ (Real.toNNReal (p s) : ℝ≥0∞)) := rfl
  rw [hμ, integral_withDensity_eq_integral_smul
    (Measurable.of_discrete : Measurable fun s : α ↦ Real.toNNReal (p s)), integral_count]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [NNReal.smul_def, Real.coe_toNNReal (p s) (hp s), smul_eq_mul]; ring

/-- Parameterized Fisher information matrix (`NG.tex` Eq. (3), `NG.tex:107`). -/
@[nolint defsWithUnderscore]
def paramFisherInfoMatrix {α : Type*} [Fintype α] {m : ℕ}
    (p : EuclideanSpace ℝ (Fin m) → α → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ ∑ s : α, p x s *
    fderiv ℝ (fun z ↦ Real.log (p z s)) x (EuclideanSpace.single i 1) *
    fderiv ℝ (fun z ↦ Real.log (p z s)) x (EuclideanSpace.single j 1)

/-- Definitional unfolding of `paramFisherInfoMatrix`. -/
theorem paramFisherInfoMatrix_def {α : Type*} [Fintype α] {m : ℕ}
    (p : EuclideanSpace ℝ (Fin m) → α → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    paramFisherInfoMatrix p x = Matrix.of fun i j ↦ ∑ s : α, p x s *
      fderiv ℝ (fun z ↦ Real.log (p z s)) x (EuclideanSpace.single i 1) *
      fderiv ℝ (fun z ↦ Real.log (p z s)) x (EuclideanSpace.single j 1) := by
  rw [paramFisherInfoMatrix]

/-- Entrywise coordinate formula for `paramFisherInfoMatrix`. -/
@[simp, grind =]
theorem paramFisherInfoMatrix_apply {α : Type*} [Fintype α] {m : ℕ}
    (p : EuclideanSpace ℝ (Fin m) → α → ℝ) (x : EuclideanSpace ℝ (Fin m)) (i j : Fin m) :
    paramFisherInfoMatrix p x i j = ∑ s : α, p x s *
      fderiv ℝ (fun z ↦ Real.log (p z s)) x (EuclideanSpace.single i 1) *
      fderiv ℝ (fun z ↦ Real.log (p z s)) x (EuclideanSpace.single j 1) := by
  rw [paramFisherInfoMatrix_def]; rfl

/-- `paramFisherInfoMatrix p x` equals `fisherInfoMatrix (p x)` on the coordinate log-scores. -/
theorem paramFisherInfoMatrix_eq_fisherInfoMatrix {α : Type*} [Fintype α] {m : ℕ}
    (p : EuclideanSpace ℝ (Fin m) → α → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    paramFisherInfoMatrix p x = fisherInfoMatrix (p x)
      (fun s i ↦ fderiv ℝ (fun z ↦ Real.log (p z s)) x (EuclideanSpace.single i 1)) := by
  rw [paramFisherInfoMatrix_def, fisherInfoMatrix_def]

/-- Symmetry of `paramFisherInfoMatrix p x`. -/
theorem paramFisherInfoMatrix_isSymm {α : Type*} [Fintype α] {m : ℕ}
    (p : EuclideanSpace ℝ (Fin m) → α → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    (paramFisherInfoMatrix p x).IsSymm := fisherInfoMatrix_isSymm _ _

/-- Positive semidefiniteness of `paramFisherInfoMatrix p x` when `0 ≤ p x s` for all `s`. -/
theorem paramFisherInfoMatrix_posSemidef {α : Type*} [Fintype α] {m : ℕ}
    (p : EuclideanSpace ℝ (Fin m) → α → ℝ) (x : EuclideanSpace ℝ (Fin m))
    (hp : ∀ s : α, 0 ≤ p x s) : (paramFisherInfoMatrix p x).PosSemidef :=
  fisherInfoMatrix_posSemidef _ _ hp

/-- For positive differentiable probabilities `p z s`, `paramFisherInfoMatrix p x` equals
`∑ s, (∂_{x^i} p(x, s) * ∂_{x^j} p(x, s)) / p(x, s)`. -/
theorem paramFisherInfoMatrix_eq_score_div {α : Type*} [Fintype α] {m : ℕ}
    (p : EuclideanSpace ℝ (Fin m) → α → ℝ) (x : EuclideanSpace ℝ (Fin m))
    (hp : ∀ s : α, 0 < p x s) (hdiff : ∀ s : α, DifferentiableAt ℝ (fun z ↦ p z s) x) :
    paramFisherInfoMatrix p x = Matrix.of fun i j ↦ ∑ s : α,
      fderiv ℝ (fun z ↦ p z s) x (EuclideanSpace.single i 1) *
        fderiv ℝ (fun z ↦ p z s) x (EuclideanSpace.single j 1) / p x s := by
  ext i j
  simp only [paramFisherInfoMatrix_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hlog : fderiv ℝ (fun z ↦ Real.log (p z s)) x =
      (p x s)⁻¹ • fderiv ℝ (fun z ↦ p z s) x := by
    simpa [Function.comp_def] using
      ((Real.hasDerivAt_log (hp s).ne').comp_hasFDerivAt x (hdiff s).hasFDerivAt).fderiv
  simp only [hlog, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  field_simp [(hp s).ne']

/-- Pullback metric matrix `Jᵀ * G_Y * J` induced by Jacobian `J` and ambient metric `G_Y`. -/
@[nolint defsWithUnderscore, expose] def pullbackMetric {n m : ℕ} (J : Matrix (Fin n) (Fin m) ℝ)
    (G_Y : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Optimization.NaturalGradient.pullbackMetricMatrix J G_Y

/-- Definitional unfolding of `pullbackMetric`. -/
theorem pullbackMetric_def {n m : ℕ} (J : Matrix (Fin n) (Fin m) ℝ)
    (G_Y : Matrix (Fin n) (Fin n) ℝ) : pullbackMetric J G_Y = Jᵀ * G_Y * J :=
  Optimization.NaturalGradient.pullbackMetricMatrix_def J G_Y

/-- Entrywise coordinate formula for `pullbackMetric J G_Y`. -/
@[simp, grind =]
theorem pullbackMetric_apply {n m : ℕ} (J : Matrix (Fin n) (Fin m) ℝ)
    (G_Y : Matrix (Fin n) (Fin n) ℝ) (i j : Fin m) :
    pullbackMetric J G_Y i j = ∑ α : Fin n, ∑ β : Fin n, J α i * G_Y α β * J β j :=
  Optimization.NaturalGradient.pullbackMetricMatrix_apply J G_Y i j

/-- Symmetry of `pullbackMetric J G_Y` when `G_Y` is symmetric. -/
theorem pullbackMetric_isSymm {n m : ℕ} (J : Matrix (Fin n) (Fin m) ℝ)
    {G_Y : Matrix (Fin n) (Fin n) ℝ} (hG : G_Y.IsSymm) : (pullbackMetric J G_Y).IsSymm :=
  Optimization.NaturalGradient.isSymm_pullbackMetricMatrix J hG

/-- Positive semidefiniteness of `pullbackMetric J G_Y` when `G_Y` is positive semidefinite. -/
theorem pullbackMetric_posSemidef {n m : ℕ} (J : Matrix (Fin n) (Fin m) ℝ)
    {G_Y : Matrix (Fin n) (Fin n) ℝ} (hG : G_Y.PosSemidef) : (pullbackMetric J G_Y).PosSemidef :=
  Optimization.NaturalGradient.posSemidef_pullbackMetricMatrix J hG

/-- When `G_Y` is positive definite, `pullbackMetric J G_Y` is positive definite iff `J.mulVecLin`
is injective. -/
theorem pullbackMetric_posDef_iff {n m : ℕ} {J : Matrix (Fin n) (Fin m) ℝ}
    {G_Y : Matrix (Fin n) (Fin n) ℝ} (hG : G_Y.PosDef) :
    (pullbackMetric J G_Y).PosDef ↔ Function.Injective J.mulVecLin :=
  Optimization.NaturalGradient.posDef_pullbackMetricMatrix_iff hG

/-- Positive definiteness of `pullbackMetric J G_Y` when `G_Y.PosDef` and `J.mulVecLin` is
injective. -/
theorem pullbackMetric_posDef {n m : ℕ} {J : Matrix (Fin n) (Fin m) ℝ}
    {G_Y : Matrix (Fin n) (Fin n) ℝ} (hG : G_Y.PosDef) (hJ : Function.Injective J.mulVecLin) :
    (pullbackMetric J G_Y).PosDef :=
  Optimization.NaturalGradient.posDef_pullbackMetricMatrix hG hJ

/-- `fisherInfoMatrix p dlogp` on `Fin n` is the pullback of `Matrix.diagonal p` along
`Matrix.of dlogp`. -/
theorem fisherInfoMatrix_eq_pullbackMetric {n m : ℕ} (p : Fin n → ℝ) (dlogp : Fin n → Fin m → ℝ) :
    fisherInfoMatrix p dlogp = pullbackMetric (Matrix.of dlogp) (Matrix.diagonal p) := by
  ext i j
  simp only [fisherInfoMatrix_apply, pullbackMetric_apply, Matrix.of_apply, Matrix.diagonal_apply,
    mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun s _ ↦ by ring

end CoreUpdatesAndMetrics

/-! ### 2. Section 2: Manifold Steepest Descent, Lagrange Multipliers & Pullback Metric -/

section ManifoldSteepestDescent

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

variable (I) in
/-- Geodesic natural gradient update `exp_x(η • dx)` on a smooth Riemannian manifold `X`. -/
@[nolint defsWithUnderscore]
def manifoldNgdUpdate [RiemannianBundle (fun x : X ↦ TangentSpace I x)] [IsManifold I ∞ X]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : X ↦ TangentSpace I x)]
    (x : X) (η : ℝ) (dx : TangentSpace I x) : X :=
  Optimization.NaturalGradient.ngdStep I x η dx

/-- Definitional unfolding of `manifoldNgdUpdate`. -/
theorem manifoldNgdUpdate_def [RiemannianBundle (fun x : X ↦ TangentSpace I x)] [IsManifold I ∞ X]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : X ↦ TangentSpace I x)]
    (x : X) (η : ℝ) (dx : TangentSpace I x) :
    manifoldNgdUpdate I x η dx = riemannianExp I X x (η • dx) := by rw [manifoldNgdUpdate]; rfl

/-- A zero step size in `manifoldNgdUpdate` leaves the base point unchanged. -/
@[simp]
theorem manifoldNgdUpdate_zero [I.Boundaryless] [T2Space X]
    [RiemannianBundle (fun x : X ↦ TangentSpace I x)] [IsManifold I ∞ X]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : X ↦ TangentSpace I x)]
    (x : X) (dx : TangentSpace I x) : manifoldNgdUpdate I x 0 dx = x :=
  Optimization.NaturalGradient.ngdStep_zero x dx

variable (I) in
/-- Normalized steepest descent direction `-(ε / ‖grad L x‖) • grad L x` of Riemannian norm `ε`. -/
@[nolint defsWithUnderscore]
def steepestDescentDir [IsManifold I 1 X] [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
    (L : X → ℝ) (x : X) (ε : ℝ) : TangentSpace I x :=
  Optimization.NaturalGradient.steepestDescentUnitDir I L x ε

/-- Definitional unfolding of `steepestDescentDir`. -/
theorem steepestDescentDir_def [IsManifold I 1 X]
    [RiemannianBundle (fun x : X ↦ TangentSpace I x)] (L : X → ℝ) (x : X) (ε : ℝ) :
    steepestDescentDir I L x ε = -(ε / ‖mgradient I L x‖) • mgradient I L x := by
  rw [steepestDescentDir]; rfl

/-- At a non-stationary point with `0 ≤ ε`, `steepestDescentDir I L x ε` has Riemannian norm `ε`. -/
theorem norm_steepestDescentDir [IsManifold I 1 X]
    [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
    {L : X → ℝ} {x : X} {ε : ℝ} (hg : mgradient I L x ≠ 0) (hε : 0 ≤ ε) :
    ‖steepestDescentDir I L x ε‖ = ε :=
  Optimization.NaturalGradient.norm_steepestDescentUnitDir hg hε

/-- First-order constrained steepest-descent optimality over `{dx | ‖dx‖ = ε}`. -/
theorem steepestDescent_firstOrder_min [IsManifold I 1 X]
    [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
    {L : X → ℝ} {x : X} {ε : ℝ} (hg : mgradient I L x ≠ 0) (hε : 0 < ε)
    {dx : TangentSpace I x} (hdx : ‖dx‖ = ε) :
    mvfderiv I L x (steepestDescentDir I L x ε) ≤ mvfderiv I L x dx :=
  Optimization.NaturalGradient.mvfderiv_steepestDescentUnitDir_le hg hε hdx

/-- Uniqueness of the first-order constrained steepest-descent direction on `{dx | ‖dx‖ = ε}`. -/
theorem steepestDescent_firstOrder_unique [IsManifold I 1 X]
    [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
    {L : X → ℝ} {x : X} {ε : ℝ} (hg : mgradient I L x ≠ 0) (hε : 0 < ε)
    {dx : TangentSpace I x} (hdx : ‖dx‖ = ε) :
    mvfderiv I L x (steepestDescentDir I L x ε) = mvfderiv I L x dx ↔
      dx = steepestDescentDir I L x ε :=
  Optimization.NaturalGradient.mvfderiv_steepestDescentUnitDir_eq_iff hg hε hdx

/-- Riesz duality characterization of the natural gradient direction `-mgradient I L x`. -/
theorem ngdDirection_riesz_iff [IsManifold I 1 X]
    [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
    {L : X → ℝ} {x : X} {dx : TangentSpace I x} :
    (∀ v : TangentSpace I x, inner ℝ dx v = -mvfderiv I L x v) ↔ dx = -mgradient I L x :=
  Optimization.NaturalGradient.eq_neg_mgradient_iff_forall_inner

/-- First-order decrease of the objective along `-mgradient I L x`. -/
theorem ngdDirection_descent [IsManifold I 1 X]
    [RiemannianBundle (fun x : X ↦ TangentSpace I x)] (L : X → ℝ) (x : X) :
    mvfderiv I L x (-mgradient I L x) = -‖mgradient I L x‖ ^ 2 :=
  Optimization.NaturalGradient.mvfderiv_neg_mgradient L x

/-- Coordinate gradient vector `i ↦ fderiv ℝ L x (EuclideanSpace.single i 1)`. -/
@[nolint defsWithUnderscore]
def coordGrad {m : ℕ} (L : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  (WithLp.equiv 2 (Fin m → ℝ)).symm fun i ↦ fderiv ℝ L x (EuclideanSpace.single i 1)

/-- Definitional unfolding of `coordGrad`. -/
theorem coordGrad_def {m : ℕ} (L : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    coordGrad L x =
      (WithLp.equiv 2 (Fin m → ℝ)).symm fun i ↦ fderiv ℝ L x (EuclideanSpace.single i 1) := by
  rw [coordGrad]

/-- Coordinate evaluation of `coordGrad`. -/
@[simp, grind =]
theorem coordGrad_apply {m : ℕ} (L : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    coordGrad L x i = fderiv ℝ L x (EuclideanSpace.single i 1) := by rw [coordGrad_def]; rfl

/-- At a differentiable point `x`, `coordGrad L x` agrees with Mathlib's `gradient L x`. -/
theorem coordGrad_eq_gradient {m : ℕ} {L : EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} (hL : DifferentiableAt ℝ L x) :
    coordGrad L x = gradient L x := by
  ext i
  simp only [coordGrad_apply, HasFDerivAt.fderiv hL.hasGradientAt,
    InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right, one_mul,
    starRingEnd_apply, star_trivial]

/-- On `WithMetric (matrixRiemannianMetric G_X hG_smooth hG_pos)`, `-mgradient` in coordinates
equals `-(G_X x)⁻¹ *ᵥ coordGrad L x`. -/
theorem withMetric_neg_mgradient_coord {m : ℕ} {k : ℕ∞ω}
    {G_X : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {hG_smooth : ∀ i j, ContDiff ℝ k (fun x ↦ G_X x i j)}
    {hG_pos : ∀ x, (G_X x).PosDef}
    (L : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    let p := WithMetric.toWithMetric (matrixRiemannianMetric G_X hG_smooth hG_pos) x
    tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) p
        (-mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) (L ∘ WithMetric.ofWithMetric) p) =
      (WithLp.equiv 2 (Fin m → ℝ)).symm (-(G_X x)⁻¹ *ᵥ (coordGrad L x).ofLp) := by
  intro p; ext i
  rw [map_neg, PiLp.neg_apply, mgradient_withMetric_matrixRiemannianMetric_coord]
  simp only [WithLp.equiv_symm_apply, Matrix.neg_mulVec, Pi.neg_apply, Matrix.mulVec, dotProduct,
    coordGrad_apply]

/-- Chain rule for `coordGrad`: `coordGrad (Lbar ∘ f) x = Jᵀ *ᵥ coordGrad Lbar (f x)`. -/
theorem coordGrad_comp {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {Lbar : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin m)}
    (hf : DifferentiableAt ℝ f x) (hLbar : DifferentiableAt ℝ Lbar (f x)) :
    coordGrad (Lbar ∘ f) x = (WithLp.equiv 2 (Fin m → ℝ)).symm
      ((coordJacobianMatrix f x)ᵀ *ᵥ (coordGrad Lbar (f x)).ofLp) := by
  ext i
  rw [coordGrad_apply, fderiv_comp x hLbar hf, ContinuousLinearMap.comp_apply]
  have hsum : fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) =
      ∑ α : Fin n,
        (fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))) α • EuclideanSpace.single α (1 : ℝ) := by
    ext β; simp [EuclideanSpace.single, Pi.single_apply]
  conv_lhs => rw [hsum]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, WithLp.equiv_symm_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, coordGrad_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [fderiv_apply_eq_coordJacobianMatrix_mulVec hf (EuclideanSpace.single i 1) α]
  simp [Matrix.mulVec, dotProduct, EuclideanSpace.single, mul_comm]

private theorem coordSteepestDescent_tfae {m : ℕ}
    {G_X : Matrix (Fin m) (Fin m) ℝ} (hG : G_X.PosDef)
    {g : Fin m → ℝ} (hg : g ≠ 0) {ε : ℝ} (hε : 0 < ε)
    {dx : Fin m → ℝ} (hdx : dx ⬝ᵥ (G_X *ᵥ dx) = ε ^ 2) :
    ((∀ v : Fin m → ℝ, v ⬝ᵥ (G_X *ᵥ v) = ε ^ 2 → g ⬝ᵥ dx ≤ g ⬝ᵥ v) ↔
      dx = -(ε / Real.sqrt (g ⬝ᵥ (G_X⁻¹ *ᵥ g))) • (G_X⁻¹ *ᵥ g)) ∧
    ((∃ lam : ℝ, lam < 0 ∧ g = lam • (G_X *ᵥ dx)) ↔
      dx = -(ε / Real.sqrt (g ⬝ᵥ (G_X⁻¹ *ᵥ g))) • (G_X⁻¹ *ᵥ g)) := by
  have hG_inv : G_X * G_X⁻¹ = 1 :=
    Matrix.mul_nonsing_inv G_X ((Matrix.isUnit_iff_isUnit_det G_X).1 hG.isUnit)
  have hG_inv' : G_X⁻¹ * G_X = 1 :=
    Matrix.nonsing_inv_mul G_X ((Matrix.isUnit_iff_isUnit_det G_X).1 hG.isUnit)
  have hsym : ∀ u v : Fin m → ℝ, u ⬝ᵥ (G_X *ᵥ v) = v ⬝ᵥ (G_X *ᵥ u) := fun u v ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hG.1.isSymm.eq, dotProduct_comm]
  have hc_pos : 0 < g ⬝ᵥ (G_X⁻¹ *ᵥ g) := by simpa using hG.inv.dotProduct_mulVec_pos hg
  set c : ℝ := g ⬝ᵥ (G_X⁻¹ *ᵥ g); set r : ℝ := Real.sqrt c
  have hr_pos : 0 < r := Real.sqrt_pos.2 hc_pos
  have hr_sq : r ^ 2 = c := Real.sq_sqrt hc_pos.le
  set dx₀ : Fin m → ℝ := -(ε / r) • (G_X⁻¹ *ᵥ g)
  have hGdx₀ : G_X *ᵥ dx₀ = -(ε / r) • g := by
    simp only [dx₀, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hG_inv, Matrix.one_mulVec]
  have hdx₀_norm : dx₀ ⬝ᵥ (G_X *ᵥ dx₀) = ε ^ 2 := by
    rw [hGdx₀]; simp only [dx₀, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm (G_X⁻¹ *ᵥ g) g]
    change -(ε / r) * (-(ε / r) * c) = ε ^ 2; rw [← hr_sq]; field_simp [hr_pos.ne']
  have hgdx₀ : g ⬝ᵥ dx₀ = -(ε / r) * c := by simp only [dx₀, dotProduct_smul, smul_eq_mul]; rfl
  have hmin₀ : ∀ v : Fin m → ℝ, v ⬝ᵥ (G_X *ᵥ v) = ε ^ 2 →
      g ⬝ᵥ dx₀ ≤ g ⬝ᵥ v ∧ (g ⬝ᵥ v = g ⬝ᵥ dx₀ → v = dx₀) := by
    intro v hv
    have hquad : (v - dx₀) ⬝ᵥ (G_X *ᵥ (v - dx₀)) = 2 * ε ^ 2 + 2 * (ε / r) * (g ⬝ᵥ v) := by
      have hexp : (v - dx₀) ⬝ᵥ (G_X *ᵥ (v - dx₀)) =
          v ⬝ᵥ (G_X *ᵥ v) - 2 * (dx₀ ⬝ᵥ (G_X *ᵥ v)) + dx₀ ⬝ᵥ (G_X *ᵥ dx₀) := by
        rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsym v dx₀]; ring
      have hcross : dx₀ ⬝ᵥ (G_X *ᵥ v) = -(ε / r) * (g ⬝ᵥ v) := by
        rw [hsym dx₀ v, hGdx₀, dotProduct_smul, smul_eq_mul, dotProduct_comm v g]
      rw [hexp, hv, hdx₀_norm, hcross]; ring
    have hnonneg : 0 ≤ (v - dx₀) ⬝ᵥ (G_X *ᵥ (v - dx₀)) := by
      by_cases h0 : v - dx₀ = 0
      · simp [h0]
      · exact (hG.dotProduct_mulVec_pos h0).le
    rw [hquad] at hnonneg
    have hle : g ⬝ᵥ dx₀ ≤ g ⬝ᵥ v := by
      have hscaled : 0 ≤ (r / (2 * ε)) * (2 * ε ^ 2 + 2 * (ε / r) * (g ⬝ᵥ v)) :=
        mul_nonneg (by positivity) hnonneg
      have hsimp : (r / (2 * ε)) * (2 * ε ^ 2 + 2 * (ε / r) * (g ⬝ᵥ v)) =
          g ⬝ᵥ v + ε * r := by field_simp [hε.ne', hr_pos.ne']; ring
      rw [hgdx₀, ← hr_sq]
      have hdx₀_simp : -(ε / r) * r ^ 2 = -(ε * r) := by field_simp [hr_pos.ne']
      linarith
    refine ⟨hle, fun heq ↦ ?_⟩
    by_contra hne
    have hpos : 0 < (v - dx₀) ⬝ᵥ (G_X *ᵥ (v - dx₀)) :=
      hG.dotProduct_mulVec_pos (sub_ne_zero.2 hne)
    rw [hquad, heq, hgdx₀, ← hr_sq] at hpos
    have hzero : 2 * ε ^ 2 + 2 * (ε / r) * (-(ε / r) * r ^ 2) = 0 := by
      field_simp [hr_pos.ne']; ring
    linarith
  refine ⟨⟨fun hmin ↦ (hmin₀ dx hdx).2 (le_antisymm (hmin dx₀ hdx₀_norm) (hmin₀ dx hdx).1),
    fun heq v hv ↦ heq ▸ (hmin₀ v hv).1⟩, ?_⟩
  refine ⟨?_, fun heq ↦ ⟨-(r / ε), neg_lt_zero.2 (div_pos hr_pos hε), ?_⟩⟩
  · rintro ⟨lam, hlam, hglam⟩
    have hdx_lam : dx = lam⁻¹ • (G_X⁻¹ *ᵥ g) := by
      rw [hglam, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hG_inv', Matrix.one_mulVec,
        smul_smul, inv_mul_cancel₀ hlam.ne, one_smul]
    have hc_eq : c = lam ^ 2 * ε ^ 2 := by
      change g ⬝ᵥ (G_X⁻¹ *ᵥ g) = lam ^ 2 * ε ^ 2
      rw [hglam, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hG_inv', Matrix.one_mulVec,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm (G_X *ᵥ dx) dx,
        hdx]; ring
    have hr_eq : r = -(lam * ε) := by
      have hsq' : r ^ 2 = (-(lam * ε)) ^ 2 := by rw [hr_sq, hc_eq]; ring
      nlinarith [mul_neg_of_neg_of_pos hlam hε]
    rw [hdx_lam]; congr 1; rw [hr_eq]; field_simp [hlam.ne, hε.ne']
  · rw [heq, hGdx₀, smul_smul]
    have h1 : -(r / ε) * -(ε / r) = 1 := by field_simp [hr_pos.ne', hε.ne']
    rw [h1, one_smul]

/-- Constrained steepest-descent optimality on `{v | v ⬝ᵥ (G_X *ᵥ v) = ε ^ 2}` holds iff
`g = lam • (G_X *ᵥ dx)` for some `lam < 0`. -/
theorem coordSteepestDescent_lagrange_iff {m : ℕ}
    {G_X : Matrix (Fin m) (Fin m) ℝ} (hG : G_X.PosDef)
    {g : Fin m → ℝ} (hg : g ≠ 0) {ε : ℝ} (hε : 0 < ε)
    {dx : Fin m → ℝ} (hdx : dx ⬝ᵥ (G_X *ᵥ dx) = ε ^ 2) :
    (∀ v : Fin m → ℝ, v ⬝ᵥ (G_X *ᵥ v) = ε ^ 2 → g ⬝ᵥ dx ≤ g ⬝ᵥ v) ↔
      ∃ lam : ℝ, lam < 0 ∧ g = lam • (G_X *ᵥ dx) :=
  (coordSteepestDescent_tfae hG hg hε hdx).1.trans (coordSteepestDescent_tfae hG hg hε hdx).2.symm

/-- On `{dx | dx ⬝ᵥ (G_X *ᵥ dx) = ε ^ 2}`, `∃ lam < 0, g = lam • (G_X *ᵥ dx)` holds iff
`dx = -(ε / √(g ⬝ᵥ (G_X⁻¹ *ᵥ g))) • (G_X⁻¹ *ᵥ g)` (`NG.tex` Eq. (7)). -/
theorem coordSteepestDescent_eq_neg_inv_mulVec {m : ℕ}
    {G_X : Matrix (Fin m) (Fin m) ℝ} (hG : G_X.PosDef)
    {g : Fin m → ℝ} (hg : g ≠ 0) {ε : ℝ} (hε : 0 < ε)
    {dx : Fin m → ℝ} (hdx : dx ⬝ᵥ (G_X *ᵥ dx) = ε ^ 2) :
    (∃ lam : ℝ, lam < 0 ∧ g = lam • (G_X *ᵥ dx)) ↔
      dx = -(ε / Real.sqrt (g ⬝ᵥ (G_X⁻¹ *ᵥ g))) • (G_X⁻¹ *ᵥ g) :=
  (coordSteepestDescent_tfae hG hg hε hdx).2

/-- Identification of the pullback `ContMDiffRiemannianMetric` along `f` with
`matrixRiemannianMetric` of `z ↦ pullbackMetric (coordJacobianMatrix f z) (G_Y (f z))`. -/
theorem pullbackMetric_manifold_eq {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ ∞ f)
    (hinj : ∀ x, Function.Injective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f x))
    {G_Y : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hG_smooth : ∀ α β, ContDiff ℝ ∞ (fun y ↦ G_Y y α β)) (hG_pos : ∀ y, (G_Y y).PosDef) :
    (matrixRiemannianMetric G_Y hG_smooth hG_pos).pullback f
        (hf.contMDiff.of_le (by simp)) hinj =
      matrixRiemannianMetric
        (fun z ↦ pullbackMetric (coordJacobianMatrix f z) (G_Y (f z)))
        (contDiff_pullbackMetricMatrix hf hG_smooth)
        (posDef_pullbackMetricMatrix_of_mfderiv_injective hf hG_pos hinj) :=
  Optimization.NaturalGradient.pullback_matrixRiemannianMetric_eq hf hinj hG_smooth hG_pos

/-- Fiberwise Riemannian inner product on `WithMetric` for the pullback of a matrix metric. -/
theorem pullbackMetric_manifold_inner {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ ∞ f)
    (hinj : ∀ x, Function.Injective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) f x))
    {G_Y : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hG_smooth : ∀ α β, ContDiff ℝ ∞ (fun y ↦ G_Y y α β)) (hG_pos : ∀ y, (G_Y y).PosDef)
    (p : WithMetric ((matrixRiemannianMetric G_Y hG_smooth hG_pos).pullback f
      (hf.contMDiff.of_le (by simp)) hinj))
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) p) :
    inner ℝ v w =
      ∑ i : Fin m, ∑ j : Fin m,
        pullbackMetric (coordJacobianMatrix f p.ofWithMetric) (G_Y (f p.ofWithMetric)) i j *
          (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) p v) i *
          (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) p w) j :=
  Optimization.NaturalGradient.withMetric_pullback_matrixRiemannianMetric_inner
    hf hinj hG_smooth hG_pos p v w

end ManifoldSteepestDescent

/-! ### 3. Section 3: Algorithm, Hessian Reference Metrics & Linear Solve -/

section AlgorithmAndReferenceMetrics

/-- Euclidean reference metric `G^I_Y = I` on `ℝ^n`. -/
@[nolint defsWithUnderscore]
def euclidRefMetric {n : ℕ} : Matrix (Fin n) (Fin n) ℝ := 1

/-- Definitional unfolding of `euclidRefMetric`. -/
theorem euclidRefMetric_def {n : ℕ} : (euclidRefMetric : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  rw [euclidRefMetric]

/-- Coordinate evaluation of `euclidRefMetric`. -/
@[simp, grind =]
theorem euclidRefMetric_apply {n : ℕ} (i j : Fin n) :
    (euclidRefMetric : Matrix (Fin n) (Fin n) ℝ) i j = if i = j then 1 else 0 := Matrix.one_apply

/-- The Euclidean reference metric `euclidRefMetric` is positive definite. -/
theorem euclidRefMetric_posDef (n : ℕ) : (euclidRefMetric : Matrix (Fin n) (Fin n) ℝ).PosDef :=
  Matrix.PosDef.one

/-- Pulling back `euclidRefMetric` along `J` gives `Jᵀ * J`. -/
@[simp, grind =]
theorem pullbackMetric_euclidRefMetric {n m : ℕ} (J : Matrix (Fin n) (Fin m) ℝ) :
    pullbackMetric J euclidRefMetric = Jᵀ * J :=
  Optimization.NaturalGradient.pullbackMetricMatrix_one_right J

/-- Regularized Hessian reference metric `G^H_Y = H + ε • 1` on `ℝ^n`. -/
@[nolint defsWithUnderscore]
def regHessianRefMetric {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := Optimization.NaturalGradient.regHessianMatrix H ε

/-- Definitional unfolding of `regHessianRefMetric`. -/
theorem regHessianRefMetric_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) :
    regHessianRefMetric H ε = H + ε • 1 := Optimization.NaturalGradient.regHessianMatrix_def H ε

/-- Coordinate evaluation of `regHessianRefMetric`. -/
@[simp, grind =]
theorem regHessianRefMetric_apply {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) (i j : Fin n) :
    regHessianRefMetric H ε i j = H i j + if i = j then ε else 0 :=
  Optimization.NaturalGradient.regHessianMatrix_apply H ε i j

/-- Symmetry of `regHessianRefMetric H ε` when `H` is symmetric. -/
theorem regHessianRefMetric_isSymm {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) (ε : ℝ) : (regHessianRefMetric H ε).IsSymm :=
  Optimization.NaturalGradient.isSymm_regHessianMatrix hH ε

/-- Positive definiteness of `regHessianRefMetric H ε` when every eigenvalue exceeds `-ε`. -/
theorem regHessianRefMetric_posDef_of_eigenvalues {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) {ε : ℝ}
    (hε : ∀ i : Fin n, -(Matrix.IsHermitian.eigenvalues (hH : H.IsHermitian) i) < ε) :
    (regHessianRefMetric H ε).PosDef :=
  Optimization.NaturalGradient.posDef_regHessianMatrix_of_eigenvalues hH hε

/-- Positive definiteness of `regHessianRefMetric H (|lamMin| + 1 / 10)` from a lower eigenvalue
bound `lamMin`. -/
theorem regHessianRefMetric_posDef_abs_add_tenth {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) {lamMin : ℝ}
    (hmin : ∀ i : Fin n, lamMin ≤ Matrix.IsHermitian.eigenvalues (hH : H.IsHermitian) i) :
    (regHessianRefMetric H (|lamMin| + (1 / 10 : ℝ))).PosDef := by
  have hlow := Optimization.NaturalGradient.dotProduct_mulVec_ge_of_forall_eigenvalues_ge hH hmin
  exact Optimization.NaturalGradient.posDef_regHessianMatrix_abs_add_pos hH hlow (by norm_num)

/-- Positive definiteness of `regHessianRefMetric H (|λ_min| + 1 / 10)` using the minimal
eigenvalue of `H`. -/
theorem regHessianRefMetric_posDef_minEigenvalue_add_tenth {n : ℕ} [NeZero n]
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) :
    let lamMin : ℝ :=
      Finset.univ.inf' Finset.univ_nonempty (Matrix.IsHermitian.eigenvalues (hH : H.IsHermitian))
    (regHessianRefMetric H (|lamMin| + (1 / 10 : ℝ))).PosDef := by
  intro lamMin
  refine regHessianRefMetric_posDef_abs_add_tenth hH fun i ↦ ?_
  exact Finset.inf'_le (Matrix.IsHermitian.eigenvalues (hH : H.IsHermitian)) (Finset.mem_univ i)

/-- Regularized Hessian reference metric `∇² Lbar(y) + ε • 1` (`NG.tex` Eq. (13)). -/
@[nolint defsWithUnderscore]
def hessianRefMetric {n : ℕ} (Lbar : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  regHessianRefMetric (Optimization.hessianMatrix Lbar y) ε

/-- Definitional unfolding of `hessianRefMetric`. -/
theorem hessianRefMetric_def {n : ℕ} (Lbar : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    hessianRefMetric Lbar ε y = regHessianRefMetric (Optimization.hessianMatrix Lbar y) ε := by
  rw [hessianRefMetric]

/-- Symmetry of `hessianRefMetric Lbar ε y` when `Lbar` is `C²` at `y`. -/
theorem hessianRefMetric_isSymm {n : ℕ} {Lbar : EuclideanSpace ℝ (Fin n) → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hLbar : ContDiffAt ℝ 2 Lbar y) (ε : ℝ) :
    (hessianRefMetric Lbar ε y).IsSymm :=
  regHessianRefMetric_isSymm (Optimization.hessianMatrix_isSymm hLbar) ε

/-- Positive definiteness of `hessianRefMetric Lbar (|λ_min| + 1 / 10) y` for `C²` `Lbar`. -/
theorem hessianRefMetric_posDef_minEigenvalue_add_tenth {n : ℕ} [NeZero n]
    {Lbar : EuclideanSpace ℝ (Fin n) → ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hLbar : ContDiffAt ℝ 2 Lbar y) :
    let hH : (Optimization.hessianMatrix Lbar y).IsSymm :=
      Optimization.hessianMatrix_isSymm hLbar
    let lamMin : ℝ :=
      Finset.univ.inf' Finset.univ_nonempty
        (Matrix.IsHermitian.eigenvalues (hH : (Optimization.hessianMatrix Lbar y).IsHermitian))
    (hessianRefMetric Lbar (|lamMin| + (1 / 10 : ℝ)) y).PosDef :=
  regHessianRefMetric_posDef_minEigenvalue_add_tenth (Optimization.hessianMatrix_isSymm hLbar)

/-- Pullback of `hessianRefMetric Lbar ε (f x)` along the coordinate Jacobian of `f`. -/
@[nolint defsWithUnderscore]
def hessianPullbackMetric {n m : ℕ} (Lbar : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  pullbackMetric (coordJacobianMatrix f x) (hessianRefMetric Lbar ε (f x))

/-- Definitional unfolding of `hessianPullbackMetric`. -/
theorem hessianPullbackMetric_def {n m : ℕ} (Lbar : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    hessianPullbackMetric Lbar f ε x =
      pullbackMetric (coordJacobianMatrix f x) (hessianRefMetric Lbar ε (f x)) := by
  rw [hessianPullbackMetric]

/-- Generalized NGD linear-system direction `dx = (Jᵀ * G_Y * J)⁻¹ *ᵥ gradL`. -/
@[nolint defsWithUnderscore]
def generalizedNgdDirection {n m : ℕ} (J : Matrix (Fin n) (Fin m) ℝ)
    (G_Y : Matrix (Fin n) (Fin n) ℝ) (gradL : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  (WithLp.equiv 2 (Fin m → ℝ)).symm ((pullbackMetric J G_Y)⁻¹ *ᵥ gradL.ofLp)

/-- Definitional unfolding of `generalizedNgdDirection`. -/
theorem generalizedNgdDirection_def {n m : ℕ} (J : Matrix (Fin n) (Fin m) ℝ)
    (G_Y : Matrix (Fin n) (Fin n) ℝ) (gradL : EuclideanSpace ℝ (Fin m)) :
    generalizedNgdDirection J G_Y gradL =
      (WithLp.equiv 2 (Fin m → ℝ)).symm ((pullbackMetric J G_Y)⁻¹ *ᵥ gradL.ofLp) := by
  rw [generalizedNgdDirection]

/-- Coordinate evaluation of `generalizedNgdDirection`. -/
@[simp, grind =]
theorem generalizedNgdDirection_apply {n m : ℕ} (J : Matrix (Fin n) (Fin m) ℝ)
    (G_Y : Matrix (Fin n) (Fin n) ℝ) (gradL : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    generalizedNgdDirection J G_Y gradL i = ((pullbackMetric J G_Y)⁻¹ *ᵥ gradL.ofLp) i := by
  rw [generalizedNgdDirection_def]; rfl

/-- Generalized NGD parameter update `x - η • generalizedNgdDirection J G_Y gradL`. -/
@[nolint defsWithUnderscore]
def generalizedNgdStep {n m : ℕ} (J : Matrix (Fin n) (Fin m) ℝ)
    (G_Y : Matrix (Fin n) (Fin n) ℝ) (x gradL : EuclideanSpace ℝ (Fin m)) (η : ℝ) :
    EuclideanSpace ℝ (Fin m) := x - η • generalizedNgdDirection J G_Y gradL

/-- Definitional unfolding of `generalizedNgdStep`. -/
theorem generalizedNgdStep_def {n m : ℕ} (J : Matrix (Fin n) (Fin m) ℝ)
    (G_Y : Matrix (Fin n) (Fin n) ℝ) (x gradL : EuclideanSpace ℝ (Fin m)) (η : ℝ) :
    generalizedNgdStep J G_Y x gradL η = x - η • generalizedNgdDirection J G_Y gradL := by
  rw [generalizedNgdStep]

/-- Coordinate evaluation of `generalizedNgdStep`. -/
@[simp, grind =]
theorem generalizedNgdStep_apply {n m : ℕ} (J : Matrix (Fin n) (Fin m) ℝ)
    (G_Y : Matrix (Fin n) (Fin n) ℝ) (x gradL : EuclideanSpace ℝ (Fin m)) (η : ℝ) (i : Fin m) :
    generalizedNgdStep J G_Y x gradL η i =
      x i - η * ((pullbackMetric J G_Y)⁻¹ *ᵥ gradL.ofLp) i := by
  rw [generalizedNgdStep_def]; rfl

/-- `generalizedNgdStep` coincides with `ngdUpdate (pullbackMetric J G_Y)`. -/
theorem generalizedNgdStep_eq_ngdUpdate {n m : ℕ} (J : Matrix (Fin n) (Fin m) ℝ)
    (G_Y : Matrix (Fin n) (Fin n) ℝ) (x gradL : EuclideanSpace ℝ (Fin m)) (η : ℝ) :
    generalizedNgdStep J G_Y x gradL η = ngdUpdate (pullbackMetric J G_Y) x gradL η := by
  rw [generalizedNgdStep_def, generalizedNgdDirection_def, ngdUpdate_def]

/-- Under `J = 1` and `euclidRefMetric`, `generalizedNgdStep` reduces to `gdUpdate`. -/
@[simp]
theorem generalizedNgdStep_euclidRef_eq_gdUpdate {n : ℕ}
    (x gradL : EuclideanSpace ℝ (Fin n)) (η : ℝ) :
    generalizedNgdStep (1 : Matrix (Fin n) (Fin n) ℝ) euclidRefMetric x gradL η =
      gdUpdate x gradL η := by
  rw [generalizedNgdStep_eq_ngdUpdate, pullbackMetric_euclidRefMetric, Matrix.transpose_one,
    Matrix.one_mul, ngdUpdate_one]

/-- Linear-system relation `G *ᵥ dx = gradL` (`NG.tex` Eq. (14)). -/
@[nolint defsWithUnderscore]
def IsNgdDirection {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ)
    (gradL dx : EuclideanSpace ℝ (Fin m)) : Prop := G *ᵥ dx.ofLp = gradL.ofLp

/-- Definitional unfolding of `IsNgdDirection`. -/
theorem isNgdDirection_def {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ)
    (gradL dx : EuclideanSpace ℝ (Fin m)) :
    IsNgdDirection G gradL dx = (G *ᵥ dx.ofLp = gradL.ofLp) := by rw [IsNgdDirection]

/-- Characterization of `IsNgdDirection G gradL dx`. -/
@[simp, grind =]
theorem isNgdDirection_iff {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ}
    {gradL dx : EuclideanSpace ℝ (Fin m)} :
    IsNgdDirection G gradL dx ↔ G *ᵥ dx.ofLp = gradL.ofLp := by rw [isNgdDirection_def]

/-- When `G_Y.PosDef` and `Function.Injective J.mulVecLin`, `generalizedNgdDirection` solves
`pullbackMetric J G_Y *ᵥ dx = gradL`. -/
theorem pullbackMetric_mulVec_generalizedNgdDirection {n m : ℕ}
    {J : Matrix (Fin n) (Fin m) ℝ} {G_Y : Matrix (Fin n) (Fin n) ℝ}
    (hG : G_Y.PosDef) (hJ : Function.Injective J.mulVecLin)
    (gradL : EuclideanSpace ℝ (Fin m)) :
    pullbackMetric J G_Y *ᵥ (generalizedNgdDirection J G_Y gradL).ofLp = gradL.ofLp := by
  have hpos : (pullbackMetric J G_Y).PosDef := pullbackMetric_posDef hG hJ
  have hmul : pullbackMetric J G_Y * (pullbackMetric J G_Y)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hpos.isUnit)
  change pullbackMetric J G_Y *ᵥ ((pullbackMetric J G_Y)⁻¹ *ᵥ gradL.ofLp) = gradL.ofLp
  rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]

/-- When `G_Y.PosDef` and `Function.Injective J.mulVecLin`, `generalizedNgdDirection` satisfies
`IsNgdDirection (pullbackMetric J G_Y)`. -/
theorem isNgdDirection_generalizedNgdDirection {n m : ℕ}
    {J : Matrix (Fin n) (Fin m) ℝ} {G_Y : Matrix (Fin n) (Fin n) ℝ}
    (hG : G_Y.PosDef) (hJ : Function.Injective J.mulVecLin)
    (gradL : EuclideanSpace ℝ (Fin m)) :
    IsNgdDirection (pullbackMetric J G_Y) gradL (generalizedNgdDirection J G_Y gradL) :=
  pullbackMetric_mulVec_generalizedNgdDirection hG hJ gradL

/-- First-order descent property of `-generalizedNgdDirection` when `G_Y.PosDef`,
`Function.Injective J.mulVecLin`, and `gradL ≠ 0`. -/
theorem generalizedNgdDirection_descent {n m : ℕ}
    {J : Matrix (Fin n) (Fin m) ℝ} {G_Y : Matrix (Fin n) (Fin n) ℝ}
    (hG : G_Y.PosDef) (hJ : Function.Injective J.mulVecLin)
    {gradL : EuclideanSpace ℝ (Fin m)} (hgrad : gradL ≠ 0) :
    gradL.ofLp ⬝ᵥ (-(generalizedNgdDirection J G_Y gradL).ofLp) < 0 := by
  have hpos_inv : (pullbackMetric J G_Y)⁻¹.PosDef := (pullbackMetric_posDef hG hJ).inv
  have hne : (gradL.ofLp : Fin m → ℝ) ≠ 0 := fun h0 ↦ hgrad (PiLp.ext fun i ↦ congrFun h0 i)
  have hdot : 0 < star gradL.ofLp ⬝ᵥ ((pullbackMetric J G_Y)⁻¹ *ᵥ gradL.ofLp) :=
    hpos_inv.dotProduct_mulVec_pos hne
  change 0 < gradL.ofLp ⬝ᵥ ((pullbackMetric J G_Y)⁻¹ *ᵥ gradL.ofLp) at hdot
  change gradL.ofLp ⬝ᵥ (-((pullbackMetric J G_Y)⁻¹ *ᵥ gradL.ofLp)) < 0
  rw [dotProduct_neg]; linarith

/-- Symmetry of `hessianPullbackMetric Lbar f ε x` when `Lbar` is `C²` at `f x`. -/
theorem hessianPullbackMetric_isSymm {n m : ℕ} {Lbar : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin m)}
    (hLbar : ContDiffAt ℝ 2 Lbar (f x)) (ε : ℝ) :
    (hessianPullbackMetric Lbar f ε x).IsSymm :=
  pullbackMetric_isSymm (coordJacobianMatrix f x) (hessianRefMetric_isSymm hLbar ε)

/-- Positive semidefiniteness of `hessianPullbackMetric Lbar f ε x` when
`hessianRefMetric Lbar ε (f x)` is positive semidefinite. -/
theorem hessianPullbackMetric_posSemidef {n m : ℕ} {Lbar : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} {ε : ℝ}
    {x : EuclideanSpace ℝ (Fin m)} (hG : (hessianRefMetric Lbar ε (f x)).PosSemidef) :
    (hessianPullbackMetric Lbar f ε x).PosSemidef :=
  pullbackMetric_posSemidef (coordJacobianMatrix f x) hG

/-- Positive definiteness of `hessianPullbackMetric Lbar f (|λ_min| + 1 / 10) x` for `C²`
`Lbar` when `coordJacobianMatrix f x` has injective `mulVecLin`. -/
theorem hessianPullbackMetric_posDef_minEigenvalue_add_tenth {n m : ℕ} [NeZero n]
    {Lbar : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin m)}
    (hLbar : ContDiffAt ℝ 2 Lbar (f x))
    (hJ : Function.Injective (coordJacobianMatrix f x).mulVecLin) :
    let hH : (Optimization.hessianMatrix Lbar (f x)).IsSymm :=
      Optimization.hessianMatrix_isSymm hLbar
    let lamMin : ℝ :=
      Finset.univ.inf' Finset.univ_nonempty
        (Matrix.IsHermitian.eigenvalues
          (hH : (Optimization.hessianMatrix Lbar (f x)).IsHermitian))
    (hessianPullbackMetric Lbar f (|lamMin| + (1 / 10 : ℝ)) x).PosDef :=
  pullbackMetric_posDef (hessianRefMetric_posDef_minEigenvalue_add_tenth hLbar) hJ

/-- Pushforward projection identity for `hessianPullbackMetric`: when `Lbar` is `C²` at `f x`
and `coordJacobianMatrix f x` has injective `mulVecLin`, pushing forward `-generalizedNgdDirection`
under `coordJacobianMatrix f x` with `G_Y := hessianRefMetric Lbar (|λ_min| + 1 / 10) (f x)`
gives `-metricOrthProjMatrix (coordJacobianMatrix f x) G_Y *ᵥ (G_Y⁻¹ *ᵥ g_Lbar)`. -/
theorem hessianPullbackMetric_pushforward_proj {n m : ℕ} [NeZero n]
    {Lbar : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin m)}
    (hLbar : ContDiffAt ℝ 2 Lbar (f x))
    (hJ : Function.Injective (coordJacobianMatrix f x).mulVecLin) (g_Lbar : Fin n → ℝ) :
    let hH : (Optimization.hessianMatrix Lbar (f x)).IsSymm :=
      Optimization.hessianMatrix_isSymm hLbar
    let lamMin : ℝ :=
      Finset.univ.inf' Finset.univ_nonempty
        (Matrix.IsHermitian.eigenvalues
          (hH : (Optimization.hessianMatrix Lbar (f x)).IsHermitian))
    coordJacobianMatrix f x *ᵥ
        (-(generalizedNgdDirection (coordJacobianMatrix f x)
            (hessianRefMetric Lbar (|lamMin| + (1 / 10 : ℝ)) (f x))
            ((WithLp.equiv 2 (Fin m → ℝ)).symm
              ((coordJacobianMatrix f x)ᵀ *ᵥ g_Lbar))).ofLp) =
      -metricOrthProjMatrix (coordJacobianMatrix f x)
          (hessianRefMetric Lbar (|lamMin| + (1 / 10 : ℝ)) (f x)) *ᵥ
        ((hessianRefMetric Lbar (|lamMin| + (1 / 10 : ℝ)) (f x))⁻¹ *ᵥ g_Lbar) := by
  intro hH lamMin
  have hG : (hessianRefMetric Lbar (|lamMin| + (1 / 10 : ℝ)) (f x)).PosDef :=
    hessianRefMetric_posDef_minEigenvalue_add_tenth hLbar
  have hvec :
      (generalizedNgdDirection (coordJacobianMatrix f x)
          (hessianRefMetric Lbar (|lamMin| + (1 / 10 : ℝ)) (f x))
          ((WithLp.equiv 2 (Fin m → ℝ)).symm
            ((coordJacobianMatrix f x)ᵀ *ᵥ g_Lbar))).ofLp =
        (pullbackMetric (coordJacobianMatrix f x)
            (hessianRefMetric Lbar (|lamMin| + (1 / 10 : ℝ)) (f x)))⁻¹ *ᵥ
          ((coordJacobianMatrix f x)ᵀ *ᵥ g_Lbar) := rfl
  rw [hvec, ← Matrix.neg_mulVec]
  exact Optimization.NaturalGradient.mulVec_neg_inv_pullbackMetricMatrix hG hJ g_Lbar

/-- Coordinate-gradient form of `hessianPullbackMetric_pushforward_proj` using `coordGrad_comp`
for `L = Lbar ∘ f` at a differentiable point `x` of `f`. -/
theorem hessianPullbackMetric_coordGrad_pushforward_proj {n m : ℕ} [NeZero n]
    {Lbar : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin m)}
    (hf : DifferentiableAt ℝ f x) (hLbar : ContDiffAt ℝ 2 Lbar (f x))
    (hJ : Function.Injective (coordJacobianMatrix f x).mulVecLin) :
    let hH := Optimization.hessianMatrix_isSymm hLbar
    let lamMin : ℝ := Finset.univ.inf' Finset.univ_nonempty
      (Matrix.IsHermitian.eigenvalues (hH : (Optimization.hessianMatrix Lbar (f x)).IsHermitian))
    let G_Y := hessianRefMetric Lbar (|lamMin| + (1 / 10 : ℝ)) (f x)
    coordJacobianMatrix f x *ᵥ
        (-(generalizedNgdDirection (coordJacobianMatrix f x) G_Y
            (coordGrad (Lbar ∘ f) x)).ofLp) =
      -metricOrthProjMatrix (coordJacobianMatrix f x) G_Y *ᵥ
        (G_Y⁻¹ *ᵥ (coordGrad Lbar (f x)).ofLp) := by
  intro hH lamMin G_Y
  rw [coordGrad_comp hf (hLbar.differentiableAt (by simp))]
  exact hessianPullbackMetric_pushforward_proj hLbar hJ (coordGrad Lbar (f x)).ofLp

end AlgorithmAndReferenceMetrics

end

end Papers.arxiv_2210_02764
