module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patricia Díaz de Alba, Luisa Fermo,
   Federica Pes, Giuseppe Rodriguez, "Regularized minimal-norm solution of an overdetermined
   system of first kind integral equations", arXiv:2201.12054, https://arxiv.org/abs/2201.12054,
   DOI: https://doi.org/10.1007/s11075-022-01282-2. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.FiniteRieszSystem
public import PaperLib.Analysis.Sobolev.DirichletCurvature.IntegralRiesz
public import PaperLib.Analysis.Sobolev.DirichletCurvature.ReproducingKernel
public import PaperLib.NumericalAnalysis.Approximation.HolladayMinimumCurvature

/-!
# Problem Statement, Function Spaces, and Riesz Collocation Setup

Formalization of Sections 1 and 2 (`sec:introduction`, `sec:preliminaries`) of
*Regularized minimal-norm solution of an overdetermined system of first kind integral equations*
(P. Díaz de Alba, L. Fermo, F. Pes, G. Rodriguez, `arXiv:2201.12054v1`).

## Main declarations

* Single-equation $L^2([a, b])$ collocation and finite-data non-uniqueness (`sec:introduction`):
  `Papers.arxiv_2201_12054.integralSliceOpL2`,
  `Papers.arxiv_2201_12054.collocationOpL2`,
  `Papers.arxiv_2201_12054.exists_orthonormalBasis_span_collocationKernels`,
  `Papers.arxiv_2201_12054.exists_nonzero_orthogonal_perturbation_L2`,
  `Papers.arxiv_2201_12054.exists_nonzero_ker_perturbation_W`,
  `Papers.arxiv_2201_12054.IsContinuousSystemSolution`,
  `Papers.arxiv_2201_12054.IsDiscreteSystemSolution`.
* Affine boundary homogenization and Remarks 2.1–2.2 (`sec:statement`):
  `Papers.arxiv_2201_12054.homogenizer`,
  `Papers.arxiv_2201_12054.homogenizedRhs`,
  `Papers.arxiv_2201_12054.integral_eq_iff_homogenized`,
  `Papers.arxiv_2201_12054.isDiscreteSystemSolution_iff_homogenized`,
  `Papers.arxiv_2201_12054.integral_deriv2_sq_eq_homogenized`,
  `Papers.arxiv_2201_12054.existsUnique_minCurvature_leastSquares`,
  `Papers.arxiv_2201_12054.naturalCubicSpline_minimizes_curvature`,
  `Papers.arxiv_2201_12054.naturalCubicSpline_eq_iff_curvature_eq`.
* Function space $W([a, b])$, norm definiteness, and RKHS evaluation (`sec:funcspac`):
  `Papers.arxiv_2201_12054.eqOn_affineBoundaryInterp_of_deriv2_ae_zero`,
  `Papers.arxiv_2201_12054.integral_deriv2_sq_eq_zero_iff_affine`,
  `Papers.arxiv_2201_12054.norm_dirichletCurvatureSpace_eq_zero_iff`,
  `Papers.arxiv_2201_12054.apply_eq_inner_reproducingElem`,
  `Papers.arxiv_2201_12054.apply_eq_integral_greenSecondKernel_deriv2`,
  `Papers.arxiv_2201_12054.reproducingKernel_eq_integral_greenSecondKernel`.
* Lexicographical block indexing, stacked collocation operator, Riesz representers, and Lemma 2.3
  (`sec:rieszth`, ):
  `Papers.arxiv_2201_12054.prefixCount`,
  `Papers.arxiv_2201_12054.totalCount`,
  `Papers.arxiv_2201_12054.lexIndexEquiv`,
  `Papers.arxiv_2201_12054.eqCollocationOp`,
  `Papers.arxiv_2201_12054.blockIntegralOp`,
  `Papers.arxiv_2201_12054.blockRiesz`,
  `Papers.arxiv_2201_12054.rieszRepresenter_blockIntegralOp`,
  `Papers.arxiv_2201_12054.adjoint_blockIntegralOp_apply`,
  `Papers.arxiv_2201_12054.ker_orthogonal_eq_range_adjoint_and_span_rieszRepresenters`,
  `Papers.arxiv_2201_12054.ker_orthogonal_eq_range_adjoint_and_span_blockRiesz`.

## Source correspondence

From `paperarxiv2.tex` (`arXiv:2201.12054v1`):
*  (`\eqref{equationFirstkind}`–`\eqref{equationDiscrete}`,
  Gram--Schmidt non-uniqueness lines 162–177, `\eqref{model}`–`\eqref{model2}`):
  `integralSliceOpL2`, `collocationOpL2`,
  `exists_orthonormalBasis_span_collocationKernels`,
  `exists_nonzero_orthogonal_perturbation_L2`, `exists_nonzero_ker_perturbation_W`,
  `IsContinuousSystemSolution`, `IsDiscreteSystemSolution`.
*  (`\eqref{gamma}`–`\eqref{minfs}`, Remarks 2.1–2.2):
  `homogenizer`, `homogenizedRhs`, `integral_eq_iff_homogenized`,
  `isDiscreteSystemSolution_iff_homogenized`, `integral_deriv2_sq_eq_homogenized`,
  `existsUnique_minCurvature_leastSquares`,
  `naturalCubicSpline_minimizes_curvature`, `naturalCubicSpline_eq_iff_curvature_eq`.
*  (`\eqref{normW}`, `\eqref{f}`):
  `eqOn_affineBoundaryInterp_of_deriv2_ae_zero`,
  `integral_deriv2_sq_eq_zero_iff_affine`,
  `norm_dirichletCurvatureSpace_eq_zero_iff`,
  `apply_eq_inner_reproducingElem`,
  `apply_eq_integral_greenSecondKernel_deriv2`,
  `reproducingKernel_eq_integral_greenSecondKernel`.
*  (`\eqref{Kfj}`–`\eqref{propadjoint}`, ):
  `prefixCount`, `totalCount`, `lexIndexEquiv`, `eqCollocationOp`, `blockIntegralOp`, `blockRiesz`,
  `rieszRepresenter_blockIntegralOp`, `adjoint_blockIntegralOp_apply`,
  `ker_orthogonal_eq_range_adjoint_and_span_rieszRepresenters`,
  `ker_orthogonal_eq_range_adjoint_and_span_blockRiesz`.
-/

public noncomputable section

open MeasureTheory Set Filter DirichletCurvature
open scoped InnerProductSpace Real

namespace Papers.arxiv_2201_12054

/-! ### Section 1: Single-equation collocation on $L^2([a, b])$ and finite-data non-uniqueness -/

section SingleEquationL2

variable {a b : ℝ}

/-- Integral functional `(K f)(x) = ∫ t in a..b, k x t * f t` on `L²([a, b])` for a kernel slice
`kSlice ∈ L²([a, b])` (`\eqref{equationFirstkind}`). -/
def integralSliceOpL2 (a b : ℝ) (kSlice : Lp ℝ 2 (volume.restrict (Icc a b))) :
    Lp ℝ 2 (volume.restrict (Icc a b)) →L[ℝ] ℝ :=
  innerSL ℝ kSlice

theorem integralSliceOpL2_def (a b : ℝ) (kSlice : Lp ℝ 2 (volume.restrict (Icc a b))) :
    integralSliceOpL2 a b kSlice = innerSL ℝ kSlice := by rfl

@[simp]
theorem integralSliceOpL2_apply (hab : a < b)
    (kSlice f : Lp ℝ 2 (volume.restrict (Icc a b))) :
    integralSliceOpL2 a b kSlice f = ∫ t in a..b, kSlice t * f t := by
  change ⟪kSlice, f⟫_ℝ = _
  rw [L2.inner_def]
  have hcongr : (fun t ↦ ⟪kSlice t, f t⟫_ℝ) =ᵐ[volume.restrict (Icc a b)]
      fun t ↦ kSlice t * f t :=
    Eventually.of_forall fun t ↦ by simp [mul_comm]
  rw [integral_congr_ae hcongr, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab.le]

/-- Discrete collocation operator `f ↦ (∫ t in a..b, k_i(t) f(t) dt)_{i=1}^n` from `L²([a, b])`
into `EuclideanSpace ℝ (Fin n)` (`\eqref{equationDiscrete}`). -/
def collocationOpL2 (a b : ℝ) {n : ℕ}
    (k : Fin n → Lp ℝ 2 (volume.restrict (Icc a b))) :
    Lp ℝ 2 (volume.restrict (Icc a b)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦ integralSliceOpL2 a b (k i))

@[simp]
theorem collocationOpL2_apply (hab : a < b) {n : ℕ}
    (k : Fin n → Lp ℝ 2 (volume.restrict (Icc a b)))
    (f : Lp ℝ 2 (volume.restrict (Icc a b))) (i : Fin n) :
    collocationOpL2 a b k f i = ∫ t in a..b, (k i) t * f t := by
  simp [collocationOpL2, hab]

/-- Gram--Schmidt orthonormalization of `span {k_1, ..., k_n}` in `L²([a, b])` (Section 1,
lines 163–168): there exists an orthonormal basis `φ` of `S = span (Set.range k)` indexed by
`Fin (Module.finrank ℝ S)` with `Module.finrank ℝ S ≤ n`. -/
theorem exists_orthonormalBasis_span_collocationKernels {n : ℕ}
    (k : Fin n → Lp ℝ 2 (volume.restrict (Icc a b))) :
    let S : Submodule ℝ (Lp ℝ 2 (volume.restrict (Icc a b))) := Submodule.span ℝ (Set.range k)
    Module.finrank ℝ S ≤ n ∧
      ∃ φ : OrthonormalBasis (Fin (Module.finrank ℝ S)) ℝ S,
        Submodule.span ℝ (Set.range (fun j ↦ (φ j : Lp ℝ 2 (volume.restrict (Icc a b))))) = S := by
  classical
  intro S
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range k)
  have hfin : Module.finrank ℝ S ≤ n := by
    have hle := finrank_span_le_card (R := ℝ) (Set.range k)
    have hcard : (Set.range k).toFinset.card ≤ n := by
      rw [Set.toFinset_range]
      exact Finset.card_image_le.trans (by simp)
    exact hle.trans hcard
  let φ := stdOrthonormalBasis ℝ S
  refine ⟨hfin, φ, le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact (φ j).2
  · intro x hx
    have hx_sub : (⟨x, hx⟩ : S) = ∑ j, ⟪φ j, (⟨x, hx⟩ : S)⟫_ℝ • φ j := (φ.sum_repr' ⟨x, hx⟩).symm
    have hx_amb :
        x = ∑ j, ⟪φ j, (⟨x, hx⟩ : S)⟫_ℝ • (φ j : Lp ℝ 2 (volume.restrict (Icc a b))) := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using congrArg Subtype.val hx_sub
    rw [hx_amb]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Finite-data non-uniqueness in `L²([a, b])` (Section 1, lines 169–177): given any orthonormal
basis `φ` of `S = span {k_1, ..., k_n}` and any `ψ ∉ S`, the residual
`φ_next = ψ - ∑ j, ⟪ψ, φ j⟫_ℝ • φ j` is nonzero, orthogonal to `S`, and satisfies
`collocationOpL2 a b k (f + α • φ_next) = collocationOpL2 a b k f` for every `f` and `α : ℝ`. -/
theorem exists_nonzero_orthogonal_perturbation_L2 (hab : a < b) {n : ℕ}
    (k : Fin n → Lp ℝ 2 (volume.restrict (Icc a b)))
    {mBar : ℕ}
    (φ : OrthonormalBasis (Fin mBar) ℝ (Submodule.span ℝ (Set.range k)))
    {ψ : Lp ℝ 2 (volume.restrict (Icc a b))}
    (hψ : ψ ∉ Submodule.span ℝ (Set.range k)) :
    let S : Submodule ℝ (Lp ℝ 2 (volume.restrict (Icc a b))) := Submodule.span ℝ (Set.range k)
    let φNext : Lp ℝ 2 (volume.restrict (Icc a b)) :=
      ψ - ∑ j : Fin mBar, ⟪ψ, (φ j).1⟫_ℝ • (φ j).1
    φNext ≠ 0 ∧ φNext ∈ Sᗮ ∧
      ∀ (f : Lp ℝ 2 (volume.restrict (Icc a b))) (α : ℝ),
        collocationOpL2 a b k (f + α • φNext) = collocationOpL2 a b k f := by
  classical
  intro S φNext
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range k)
  have : CompleteSpace S := (Submodule.isClosed_of_finiteDimensional S).completeSpace_coe
  have hproj : S.starProjection ψ = ∑ j : Fin mBar, ⟪ψ, (φ j).1⟫_ℝ • (φ j).1 := by
    apply Submodule.eq_starProjection_of_mem_orthogonal
    · exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (φ j).2
    · rw [Submodule.mem_orthogonal]
      intro v hv
      have hv_eq : v = ∑ j : Fin mBar, ⟪φ j, (⟨v, hv⟩ : S)⟫_ℝ • (φ j).1 := by
        simpa only [Submodule.coe_sum, SetLike.val_smul] using
          congrArg Subtype.val (φ.sum_repr' ⟨v, hv⟩).symm
      rw [hv_eq, sum_inner]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [inner_smul_left, RCLike.conj_to_real]
      have hsub : ⟪(φ i).1, ψ - ∑ j : Fin mBar, ⟪ψ, (φ j).1⟫_ℝ • (φ j).1⟫_ℝ = 0 := by
        rw [inner_sub_right, inner_sum]
        have hortho : ∀ j : Fin mBar,
            ⟪(φ i).1, ⟪ψ, (φ j).1⟫_ℝ • (φ j).1⟫_ℝ =
              if i = j then ⟪ψ, (φ i).1⟫_ℝ else 0 := fun j ↦ by
          rw [inner_smul_right]
          have hij : ⟪(φ i).1, (φ j).1⟫_ℝ = if i = j then 1 else 0 :=
            orthonormal_iff_ite.mp φ.orthonormal i j
          rw [hij]
          split_ifs with h
          · subst h; ring
          · ring
        rw [Finset.sum_congr rfl (fun j _ ↦ hortho j), Finset.sum_ite_eq,
          ite_eq_left (Finset.mem_univ i), real_inner_comm, sub_self]
      rw [hsub, mul_zero]
  have hmem_orth : φNext ∈ Sᗮ := by
    change ψ - ∑ j : Fin mBar, ⟪ψ, (φ j).1⟫_ℝ • (φ j).1 ∈ Sᗮ
    rw [← hproj]
    exact S.sub_starProjection_mem_orthogonal ψ
  have hne : φNext ≠ 0 := fun h0 ↦ by
    change ψ - ∑ j : Fin mBar, ⟪ψ, (φ j).1⟫_ℝ • (φ j).1 = 0 at h0
    rw [← hproj] at h0
    exact hψ ((sub_eq_zero.mp h0).symm ▸ S.starProjection_apply_mem ψ)
  refine ⟨hne, hmem_orth, fun f α ↦ ?_⟩
  ext i
  rw [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hki : collocationOpL2 a b k φNext i = 0 := by
    rw [collocationOpL2_apply hab]
    have hinner : ⟪k i, φNext⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal S φNext).mp hmem_orth (k i) (Submodule.subset_span ⟨i, rfl⟩)
    rw [L2.inner_def] at hinner
    have hcongr : (fun t ↦ ⟪(k i) t, φNext t⟫_ℝ) =ᵐ[volume.restrict (Icc a b)]
        fun t ↦ (k i) t * φNext t :=
      Eventually.of_forall fun t ↦ by simp [mul_comm]
    rw [integral_congr_ae hcongr, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab.le] at hinner
    exact hinner
  rw [hki, mul_zero, add_zero]

/-- Finite-data underdetermination in `DirichletCurvatureSpace a b hab`: for any finite collocation
operator `K : DirichletCurvatureSpace a b hab →L[ℝ] EuclideanSpace ℝ (Fin N)`, any `ψ` outside the
span of the Riesz representers induces a nonzero kernel perturbation `φ ∈ ker K` satisfying
`K (f + α • φ) = K f` for all `f` and `α : ℝ`. -/
theorem exists_nonzero_ker_perturbation_W {a b : ℝ} {hab : a < b} {N : ℕ}
    (K : DirichletCurvatureSpace a b hab →L[ℝ] EuclideanSpace ℝ (Fin N))
    {ψ : DirichletCurvatureSpace a b hab}
    (hψ : ψ ∉ Submodule.span ℝ (Set.range K.rieszRepresenter)) :
    ∃ φ : DirichletCurvatureSpace a b hab, φ ≠ 0 ∧
      φ ∈ LinearMap.ker (K : DirichletCurvatureSpace a b hab →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) ∧
      ∀ (f : DirichletCurvatureSpace a b hab) (α : ℝ), K (f + α • φ) = K f :=
  K.exists_nonzero_ker_of_not_mem_span_rieszRepresenters hψ

/-- Solution predicate for the continuous overdetermined system of `m` first-kind Fredholm integral
equations with endpoint boundary constraints `f a = f₀, f b = f₁` (`\eqref{model}`). -/
def IsContinuousSystemSolution {m : ℕ} (a b f₀ f₁ : ℝ)
    (c d : Fin m → ℝ) (k : Fin m → ℝ → ℝ → ℝ) (g : Fin m → ℝ → ℝ) (f : ℝ → ℝ) : Prop :=
  f a = f₀ ∧ f b = f₁ ∧
    ∀ (ℓ : Fin m) (x : ℝ), x ∈ Icc (c ℓ) (d ℓ) → (∫ t in a..b, k ℓ x t * f t) = g ℓ x

@[simp]
theorem isContinuousSystemSolution_iff {m : ℕ} {a b f₀ f₁ : ℝ}
    {c d : Fin m → ℝ} {k : Fin m → ℝ → ℝ → ℝ} {g : Fin m → ℝ → ℝ} {f : ℝ → ℝ} :
    IsContinuousSystemSolution a b f₀ f₁ c d k g f ↔
      f a = f₀ ∧ f b = f₁ ∧
        ∀ (ℓ : Fin m) (x : ℝ), x ∈ Icc (c ℓ) (d ℓ) → (∫ t in a..b, k ℓ x t * f t) = g ℓ x :=
  Iff.rfl

/-- Solution predicate for the discrete-data overdetermined system of `m` first-kind integral
equations collocated at nodes `x ℓ i` with boundary values `f a = f₀, f b = f₁`
(`\eqref{model2}`). -/
def IsDiscreteSystemSolution {m : ℕ} {n : Fin m → ℕ} (a b f₀ f₁ : ℝ)
    (k : Fin m → ℝ → ℝ → ℝ) (x : (ℓ : Fin m) → Fin (n ℓ) → ℝ)
    (g : Fin m → ℝ → ℝ) (f : ℝ → ℝ) : Prop :=
  f a = f₀ ∧ f b = f₁ ∧
    ∀ (ℓ : Fin m) (i : Fin (n ℓ)), (∫ t in a..b, k ℓ (x ℓ i) t * f t) = g ℓ (x ℓ i)

@[simp]
theorem isDiscreteSystemSolution_iff {m : ℕ} {n : Fin m → ℕ} {a b f₀ f₁ : ℝ}
    {k : Fin m → ℝ → ℝ → ℝ} {x : (ℓ : Fin m) → Fin (n ℓ) → ℝ}
    {g : Fin m → ℝ → ℝ} {f : ℝ → ℝ} :
    IsDiscreteSystemSolution a b f₀ f₁ k x g f ↔
      f a = f₀ ∧ f b = f₁ ∧
        ∀ (ℓ : Fin m) (i : Fin (n ℓ)), (∫ t in a..b, k ℓ (x ℓ i) t * f t) = g ℓ (x ℓ i) :=
  Iff.rfl

end SingleEquationL2

/-! ### Section 2.1: Affine boundary homogenization and Remarks 2.1–2.2 -/

section HomogenizationAndSplines

/-- Affine boundary homogenizer `γ(t) = ((b - t) / (b - a)) f₀ + ((t - a) / (b - a)) f₁`
(`\eqref{gamma}`). -/
def homogenizer (a b f₀ f₁ t : ℝ) : ℝ :=
  (f₀ * (b - t) + f₁ * (t - a)) / (b - a)

theorem homogenizer_def (a b f₀ f₁ t : ℝ) :
    homogenizer a b f₀ f₁ t = (f₀ * (b - t) + f₁ * (t - a)) / (b - a) := by rfl

@[simp]
theorem homogenizer_left {a b : ℝ} (hab : a ≠ b) (f₀ f₁ : ℝ) :
    homogenizer a b f₀ f₁ a = f₀ := by
  simp [homogenizer, sub_ne_zero.mpr hab.symm]

@[simp]
theorem homogenizer_right {a b : ℝ} (hab : a ≠ b) (f₀ f₁ : ℝ) :
    homogenizer a b f₀ f₁ b = f₁ := by
  simp [homogenizer, sub_ne_zero.mpr hab.symm]

/-- Identification of `homogenizer a b f₀ f₁` with `affineBoundaryInterp a b F` when
`F a = f₀` and `F b = f₁`. -/
theorem homogenizer_eq_affineBoundaryInterp_of_eq (a b : ℝ) {F : ℝ → ℝ} {f₀ f₁ : ℝ}
    (ha : F a = f₀) (hb : F b = f₁) :
    homogenizer a b f₀ f₁ = affineBoundaryInterp a b F := by
  ext t; rw [homogenizer_def, affineBoundaryInterp_def, ha, hb]

/-- Classical derivative of `homogenizer a b f₀ f₁`. -/
theorem hasDerivAt_homogenizer (a b f₀ f₁ t : ℝ) :
    HasDerivAt (homogenizer a b f₀ f₁) ((f₁ - f₀) / (b - a)) t := by
  have h3 : HasDerivAt (fun x ↦ (f₀ * (b - x) + f₁ * (x - a)) / (b - a))
      ((f₀ * (-1) + f₁ * 1) / (b - a)) t :=
    ((((hasDerivAt_id t).const_sub b).const_mul f₀).add
      (((hasDerivAt_id t).sub_const a).const_mul f₁)).div_const (b - a)
  rwa [show (fun x ↦ (f₀ * (b - x) + f₁ * (x - a)) / (b - a)) = homogenizer a b f₀ f₁ from rfl,
    show (f₀ * (-1) + f₁ * 1) / (b - a) = (f₁ - f₀) / (b - a) by ring] at h3

/-- `homogenizer a b f₀ f₁` belongs to `HasCurvatureSobolev a b` whenever `a < b`. -/
theorem hasCurvatureSobolev_homogenizer {a b : ℝ} (hab : a < b) (f₀ f₁ : ℝ) :
    HasCurvatureSobolev a b (homogenizer a b f₀ f₁) := by
  have heq : homogenizer a b f₀ f₁ =
      affineBoundaryInterp a b (fun t ↦ if t = a then f₀ else f₁) :=
    homogenizer_eq_affineBoundaryInterp_of_eq a b (ite_eq_left rfl) (ite_eq_right hab.ne')
  rw [heq]
  exact hasCurvatureSobolev_affineBoundaryInterp hab _

/-- Homogenized right-hand side `φ_ℓ(x) = g_ℓ(x) - ∫ t in a..b, k_ℓ x t * γ t` (`\eqref{xi}`). -/
def homogenizedRhs (a b f₀ f₁ : ℝ) (k : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  g x - ∫ t in a..b, k x t * homogenizer a b f₀ f₁ t

theorem homogenizedRhs_def (a b f₀ f₁ : ℝ) (k : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (x : ℝ) :
    homogenizedRhs a b f₀ f₁ k g x = g x - ∫ t in a..b, k x t * homogenizer a b f₀ f₁ t := by rfl

/-- Equivalence between an integral equation with boundary constraints `f a = f₀, f b = f₁` and its
homogenized counterpart for `ξ = f - γ` (`\eqref{model}`–`\eqref{xi}`). -/
theorem integral_eq_iff_homogenized {a b : ℝ} (hab : a < b) (f₀ f₁ : ℝ)
    {k : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {f : ℝ → ℝ} {x : ℝ}
    (hkf : IntervalIntegrable (fun t ↦ k x t * f t) volume a b)
    (hkγ : IntervalIntegrable (fun t ↦ k x t * homogenizer a b f₀ f₁ t) volume a b) :
    (f a = f₀ ∧ f b = f₁ ∧ (∫ t in a..b, k x t * f t) = g x) ↔
      ((f - homogenizer a b f₀ f₁) a = 0 ∧ (f - homogenizer a b f₀ f₁) b = 0 ∧
        (∫ t in a..b, k x t * (f - homogenizer a b f₀ f₁) t) = homogenizedRhs a b f₀ f₁ k g x) := by
  have hsub : (fun t ↦ k x t * (f - homogenizer a b f₀ f₁) t) =
      fun t ↦ k x t * f t - k x t * homogenizer a b f₀ f₁ t := by
    ext t; simp [mul_sub]
  rw [hsub, intervalIntegral.integral_sub hkf hkγ, homogenizedRhs_def]
  simp only [Pi.sub_apply, homogenizer_left hab.ne, homogenizer_right hab.ne]
  constructor
  · rintro ⟨ha, hb, hint⟩
    refine ⟨sub_eq_zero.mpr ha, sub_eq_zero.mpr hb, by linarith⟩
  · rintro ⟨ha, hb, hint⟩
    refine ⟨sub_eq_zero.mp ha, sub_eq_zero.mp hb, by linarith⟩

/-- System-level equivalence between solving the inhomogeneous discrete-data system `\eqref{model2}`
and solving the homogenized zero-boundary discrete system for `ξ = f - γ` (`\eqref{model3}`). -/
theorem isDiscreteSystemSolution_iff_homogenized {m : ℕ} {n : Fin m → ℕ}
    {a b : ℝ} (hab : a < b) (f₀ f₁ : ℝ)
    {k : Fin m → ℝ → ℝ → ℝ} {x : (ℓ : Fin m) → Fin (n ℓ) → ℝ}
    {g : Fin m → ℝ → ℝ} {f : ℝ → ℝ}
    (hkf : ∀ (ℓ : Fin m) (i : Fin (n ℓ)),
      IntervalIntegrable (fun t ↦ k ℓ (x ℓ i) t * f t) volume a b)
    (hkγ : ∀ (ℓ : Fin m) (i : Fin (n ℓ)),
      IntervalIntegrable (fun t ↦ k ℓ (x ℓ i) t * homogenizer a b f₀ f₁ t) volume a b) :
    IsDiscreteSystemSolution a b f₀ f₁ k x g f ↔
      IsDiscreteSystemSolution a b 0 0 k x
        (fun ℓ ↦ homogenizedRhs a b f₀ f₁ (k ℓ) (g ℓ)) (f - homogenizer a b f₀ f₁) := by
  simp only [isDiscreteSystemSolution_iff, Pi.sub_apply, homogenizer_left hab.ne,
    homogenizer_right hab.ne]
  constructor
  · rintro ⟨ha, hb, hsys⟩
    refine ⟨sub_eq_zero.mpr ha, sub_eq_zero.mpr hb, fun ℓ i ↦ ?_⟩
    exact ((integral_eq_iff_homogenized hab f₀ f₁ (hkf ℓ i) (hkγ ℓ i)).mp ⟨ha, hb, hsys ℓ i⟩).2.2
  · rintro ⟨ha, hb, hsys⟩
    have ha' : f a = f₀ := sub_eq_zero.mp ha
    have hb' : f b = f₁ := sub_eq_zero.mp hb
    refine ⟨ha', hb', fun ℓ i ↦ ?_⟩
    refine ((integral_eq_iff_homogenized hab f₀ f₁ (hkf ℓ i) (hkγ ℓ i)).mpr ⟨?_, ?_, hsys ℓ i⟩).2.2
    · simp [hab.ne, ha']
    · simp [hab.ne, hb']

/-- Curvature energy invariance under affine boundary homogenization (Section 2.1, Remark 2.1): if
`f` satisfies `HasCurvatureSobolev a b f` with `f a = f₀` and `f b = f₁`, then `ξ = f - γ`
satisfies `HasDirichletCurvature a b ξ` and
`∫ t in a..b, (D² f t) ^ 2 = ∫ t in a..b, (D² ξ t) ^ 2 = ‖ξ_W‖ ^ 2`. -/
theorem integral_deriv2_sq_eq_homogenized {a b : ℝ} (hab : a < b) {f₀ f₁ : ℝ} {f : ℝ → ℝ}
    (hf : HasCurvatureSobolev a b f) (ha : f a = f₀) (hb : f b = f₁) :
    let ξ := f - homogenizer a b f₀ f₁
    ∃ hξ : HasDirichletCurvature a b ξ,
      (∫ t in a..b, (derivWithin (derivWithin f (Icc a b)) (Icc a b) t) ^ 2) =
        (∫ t in a..b, (derivWithin (derivWithin ξ (Icc a b)) (Icc a b) t) ^ 2) ∧
      (∫ t in a..b, (derivWithin (derivWithin ξ (Icc a b)) (Icc a b) t) ^ 2) =
        ‖DirichletCurvatureSpace.ofHasDirichletCurvature (hab := hab) hξ‖ ^ 2 := by
  have hγ : homogenizer a b f₀ f₁ = affineBoundaryInterp a b f :=
    homogenizer_eq_affineBoundaryInterp_of_eq a b ha hb
  obtain ⟨hξ, hD2⟩ := hasDirichletCurvature_sub_affineBoundaryInterp hab hf
  have hξ' : HasDirichletCurvature a b (f - homogenizer a b f₀ f₁) := hγ ▸ hξ
  refine ⟨hξ', ?_, ?_⟩
  · refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hab.le] at ht
    rw [hγ, hD2 t ht]
  · have hlp := DirichletCurvatureSpace.secondDerivLp_ofHasDirichletCurvature (hab := hab) hξ'
    have hnorm : ‖DirichletCurvatureSpace.ofHasDirichletCurvature (hab := hab) hξ'‖ ^ 2 =
        ∫ t in a..b,
          (derivWithin (derivWithin (f - homogenizer a b f₀ f₁) (Icc a b)) (Icc a b) t) ^ 2 := by
      rw [← DirichletCurvatureSpace.norm_secondDerivLp, hlp, ← real_inner_self_eq_norm_sq,
        L2.inner_def]
      have hcongr : (fun t ↦ ⟪(hξ'.2.2.2.2.toLp _) t, (hξ'.2.2.2.2.toLp _) t⟫_ℝ)
          =ᵐ[volume.restrict (Icc a b)]
          fun t ↦ (derivWithin (derivWithin (f - homogenizer a b f₀ f₁) (Icc a b))
            (Icc a b) t) ^ 2 := by
        filter_upwards [hξ'.2.2.2.2.coeFn_toLp] with t ht
        rw [RCLike.inner_apply, conj_trivial, ht, sq]
      rw [integral_congr_ae hcongr, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hab.le]
    exact hnorm.symm

/-- Existence and uniqueness of the minimal-curvature least-squares solution in `W([a, b])`
(Section 2.1, `\eqref{leastsquare}`–`\eqref{minfs}`). -/
theorem existsUnique_minCurvature_leastSquares {a b : ℝ} (hab : a < b)
    {N : ℕ} (K : DirichletCurvatureSpace a b hab →L[ℝ] EuclideanSpace ℝ (Fin N))
    (g : EuclideanSpace ℝ (Fin N)) :
    ∃! ξ : DirichletCurvatureSpace a b hab,
      (∀ z : DirichletCurvatureSpace a b hab, ‖K ξ - g‖ ≤ ‖K z - g‖) ∧
        ∀ ξ' : DirichletCurvatureSpace a b hab,
          (∀ z : DirichletCurvatureSpace a b hab, ‖K ξ' - g‖ ≤ ‖K z - g‖) →
          (∫ t in a..b, (ξ.deriv2 t) ^ 2) ≤ ∫ t in a..b, (ξ'.deriv2 t) ^ 2 := by
  have hex := K.existsUnique_minNorm_leastSquares K.isClosed_range_fin g
  rcases hex with ⟨ξ, ⟨hleast, hmin⟩, huniq⟩
  refine ⟨ξ, ⟨hleast, fun ξ' hleast' ↦ ?_⟩,
    fun ξ' ⟨hleast', hmin'⟩ ↦ huniq ξ' ⟨hleast', fun ξ'' hleast'' ↦ ?_⟩⟩
  · have hnorm : ‖ξ‖ ^ 2 ≤ ‖ξ'‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hmin ξ' hleast') 2
    rwa [DirichletCurvatureSpace.norm_sq_eq, DirichletCurvatureSpace.norm_sq_eq] at hnorm
  · have hsq : ‖ξ'‖ ^ 2 ≤ ‖ξ''‖ ^ 2 := by
      rw [DirichletCurvatureSpace.norm_sq_eq, DirichletCurvatureSpace.norm_sq_eq]
      exact hmin' ξ'' hleast''
    nlinarith [norm_nonneg ξ', norm_nonneg ξ'']

/-- Holladay's natural cubic spline minimum-curvature optimality (Section 2.1, Remark 2.2): on a
strict partition `a = x 0 < x 1 < ⋯ < x n = b` (`1 ≤ n`), an interpolating natural cubic spline `s`
minimizes `∫ t in a..b, (D² F t) ^ 2` over all `HasCurvatureSobolev a b` interpolants `F`. -/
theorem naturalCubicSpline_minimizes_curvature {n : ℕ} (hn : 1 ≤ n) {a b : ℝ}
    {x : Fin (n + 1) → ℝ} (hx0 : x 0 = a) (hxn : x (Fin.last n) = b) (hx_strict : StrictMono x)
    {s F : ℝ → ℝ} (hs : IsNaturalCubicSpline a b x s) (hF : HasCurvatureSobolev a b F)
    (h_interp : ∀ i : Fin (n + 1), F (x i) = s (x i)) :
    (∫ t in a..b, (derivWithin (derivWithin s (Icc a b)) (Icc a b) t) ^ 2) ≤
      ∫ t in a..b, (derivWithin (derivWithin F (Icc a b)) (Icc a b) t) ^ 2 :=
  integral_deriv2_sq_le_of_isNaturalCubicSpline hn hx0 hxn hx_strict hs hF h_interp

/-- Uniqueness of the natural cubic spline curvature minimizer (Section 2.1, Remark 2.2): equality
holds in `naturalCubicSpline_minimizes_curvature` iff `F` agrees with `s` everywhere on `[a, b]`. -/
theorem naturalCubicSpline_eq_iff_curvature_eq {n : ℕ} (hn : 1 ≤ n) {a b : ℝ}
    {x : Fin (n + 1) → ℝ} (hx0 : x 0 = a) (hxn : x (Fin.last n) = b) (hx_strict : StrictMono x)
    {s F : ℝ → ℝ} (hs : IsNaturalCubicSpline a b x s) (hF : HasCurvatureSobolev a b F)
    (h_interp : ∀ i : Fin (n + 1), F (x i) = s (x i)) :
    (∫ t in a..b, (derivWithin (derivWithin s (Icc a b)) (Icc a b) t) ^ 2) =
      (∫ t in a..b, (derivWithin (derivWithin F (Icc a b)) (Icc a b) t) ^ 2) ↔
      EqOn F s (Icc a b) :=
  integral_deriv2_sq_eq_iff_eqOn_of_isNaturalCubicSpline hn hx0 hxn hx_strict hs hF h_interp

end HomogenizationAndSplines

/-! ### Section 2.2: Function space $W([a, b])$, norm definiteness, and RKHS evaluation -/

section FuncSpace

/-- A function `F` with `HasCurvatureSobolev a b F` (`a < b`) whose second derivative vanishes a.e.
on `[a, b]` agrees with its affine boundary interpolant on `[a, b]` (Section 2.2, lines 475–477). -/
theorem eqOn_affineBoundaryInterp_of_deriv2_ae_zero {a b : ℝ} (hab : a < b) {F : ℝ → ℝ}
    (hF : HasCurvatureSobolev a b F)
    (hD2 : derivWithin (derivWithin F (Icc a b)) (Icc a b) =ᵐ[volume.restrict (Icc a b)] 0) :
    EqOn F (affineBoundaryInterp a b F) (Icc a b) := by
  obtain ⟨hDir, hD2_sub⟩ := hasDirichletCurvature_sub_affineBoundaryInterp hab hF
  let f₀ : DirichletCurvatureSpace a b hab := DirichletCurvatureSpace.ofHasDirichletCurvature hDir
  have hf₀_zero : f₀ = 0 := by
    apply DirichletCurvatureSpace.secondDerivLp_injective
    rw [DirichletCurvatureSpace.secondDerivLp_ofHasDirichletCurvature,
      DirichletCurvatureSpace.secondDerivLp_zero]
    apply Lp.ext
    refine hDir.2.2.2.2.coeFn_toLp.trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 2 (volume.restrict (Icc a b))).symm
    filter_upwards [ae_restrict_mem measurableSet_Icc, hD2] with x hx hx0
    rw [hD2_sub x hx, hx0, Pi.zero_apply]
  intro x hx
  have hval : f₀ ⟨x, hx⟩ = 0 := by rw [hf₀_zero]; rfl
  exact sub_eq_zero.mp hval

/-- Curvature-seminorm nullity equivalence (Section 2.2, lines 475–477): for `a < b` and
`HasCurvatureSobolev a b F`, `∫ t in a..b, (D² F t) ^ 2 = 0` iff `F` agrees on `[a, b]` with an
affine function `t ↦ α * t + β`. -/
theorem integral_deriv2_sq_eq_zero_iff_affine {a b : ℝ} (hab : a < b) {F : ℝ → ℝ}
    (hF : HasCurvatureSobolev a b F) :
    (∫ t in a..b, (derivWithin (derivWithin F (Icc a b)) (Icc a b) t) ^ 2) = 0 ↔
      ∃ α β : ℝ, EqOn F (fun t ↦ α * t + β) (Icc a b) := by
  constructor
  · intro hzero
    obtain ⟨hξ, hEq, hnorm⟩ := integral_deriv2_sq_eq_homogenized hab hF rfl rfl
    let f₀ : DirichletCurvatureSpace a b hab := DirichletCurvatureSpace.ofHasDirichletCurvature hξ
    have hnorm0 : ‖f₀‖ = 0 := sq_eq_zero_iff.mp (hnorm.symm.trans (hEq.symm.trans hzero))
    have hf₀ : f₀ = 0 := norm_eq_zero.mp hnorm0
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    refine ⟨(F b - F a) / (b - a), (F a * b - F b * a) / (b - a), fun t ht ↦ ?_⟩
    have hval : f₀ ⟨t, ht⟩ = 0 := by rw [hf₀]; rfl
    have hsub0 : F t - homogenizer a b (F a) (F b) t = 0 := hval
    rw [sub_eq_zero.mp hsub0, homogenizer_def]
    field_simp [hba]; ring
  · rintro ⟨α, β, hEq⟩
    have hD1 : EqOn (derivWithin F (Icc a b)) (fun _ ↦ α) (Icc a b) := fun t ht ↦ by
      rw [derivWithin_congr hEq (hEq ht)]
      have hd : HasDerivAt (fun s : ℝ ↦ α * s + β) α t := by
        simpa using ((hasDerivAt_id' t).const_mul α).add_const β
      exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht)
    have hD2 : EqOn (derivWithin (derivWithin F (Icc a b)) (Icc a b)) (fun _ ↦ 0) (Icc a b) :=
      fun t ht ↦ by
        rw [derivWithin_congr hD1 (hD1 ht)]
        exact (hasDerivWithinAt_const t (Icc a b) α).derivWithin (uniqueDiffOn_Icc hab t ht)
    have hcongr : EqOn (fun t ↦ (derivWithin (derivWithin F (Icc a b)) (Icc a b) t) ^ 2)
        (fun _ ↦ (0 : ℝ)) (uIcc a b) := fun t ht ↦ by
      rw [uIcc_of_le hab.le] at ht
      dsimp only
      rw [hD2 ht, zero_pow two_ne_zero]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]

/-- Norm definiteness `‖f‖_W = 0 ↔ f = 0` in `DirichletCurvatureSpace a b hab` (Section 2.2,
lines 475–477). -/
theorem norm_dirichletCurvatureSpace_eq_zero_iff {a b : ℝ} {hab : a < b}
    (f : DirichletCurvatureSpace a b hab) : ‖f‖ = 0 ↔ f = 0 :=
  norm_eq_zero

/-- Reproducing kernel evaluation identity `f(y) = ⟪G_y, f⟫_W` (`\eqref{f}`). -/
theorem apply_eq_inner_reproducingElem {a b : ℝ} (hab : a < b)
    (f : DirichletCurvatureSpace a b hab) (y : Icc a b) :
    f y = ⟪DirichletCurvatureSpace.reproducingElem a b hab y, f⟫_ℝ :=
  (DirichletCurvatureSpace.inner_reproducingElem y f).symm

/-- Green second-derivative representation `f(y) = ∫_a^b G_y''(z) f''(z) dz` (Section 2.2,
line 501). -/
theorem apply_eq_integral_greenSecondKernel_deriv2 {a b : ℝ} (hab : a < b)
    (f : DirichletCurvatureSpace a b hab) (y : Icc a b) :
    f y = ∫ z in a..b, greenSecondKernel a b y z * f.deriv2 z :=
  DirichletCurvatureSpace.apply_eq_integral_greenSecondKernel f y

/-- Integral formula `G(x, y) = ∫_a^b G_x''(z) G_y''(z) dz` for the reproducing kernel on
`[a, b] × [a, b]` (Section 2.2, line 490). -/
theorem reproducingKernel_eq_integral_greenSecondKernel {a b : ℝ} (hab : a < b)
    (x y : Icc a b) :
    reproducingKernel a b x y =
      ∫ z in a..b, greenSecondKernel a b x z * greenSecondKernel a b y z :=
  DirichletCurvatureSpace.reproducingKernel_eq_integral hab x y

end FuncSpace

/-! ### Section 2.3: Lexicographical indexing, block collocation operator, and Lemma 2.3 -/

section RieszTheory

/-- Partial sum `N_r = ∑_{k < r} n_k` of collocation counts (`\eqref{Kfj}`). -/
def prefixCount {m : ℕ} (n : Fin m → ℕ) (r : ℕ) : ℕ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.val < r), n k

theorem prefixCount_def {m : ℕ} (n : Fin m → ℕ) (r : ℕ) :
    prefixCount n r = ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ k.val < r), n k := by rfl

/-- Total number of collocation equations `N_m = ∑_{k=0}^{m-1} n_k` (`\eqref{Kfj}`). -/
def totalCount {m : ℕ} (n : Fin m → ℕ) : ℕ :=
  ∑ k : Fin m, n k

theorem totalCount_def {m : ℕ} (n : Fin m → ℕ) :
    totalCount n = ∑ k : Fin m, n k := by rfl

@[simp]
theorem prefixCount_zero {m : ℕ} (n : Fin m → ℕ) : prefixCount n 0 = 0 := by
  simp [prefixCount]

theorem prefixCount_succ {m : ℕ} (n : Fin m → ℕ) {r : ℕ} (hr : r < m) :
    prefixCount n (r + 1) = prefixCount n r + n ⟨r, hr⟩ := by
  rw [prefixCount, prefixCount]
  have hsplit : Finset.univ.filter (fun k : Fin m ↦ k.val < r + 1) =
      insert ⟨r, hr⟩ (Finset.univ.filter (fun k : Fin m ↦ k.val < r)) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]
    omega
  have hnot : (⟨r, hr⟩ : Fin m) ∉ Finset.univ.filter (fun k : Fin m ↦ k.val < r) := by
    simp
  rw [hsplit, Finset.sum_insert hnot, add_comm]

theorem prefixCount_eq_totalCount {m : ℕ} (n : Fin m → ℕ) :
    prefixCount n m = totalCount n := by
  rw [prefixCount, totalCount]
  congr 1; ext k; simp

private lemma prefixCount_strict_add {m : ℕ} (n : Fin m → ℕ) {ℓ₁ ℓ₂ : Fin m} (hlt : ℓ₁ < ℓ₂) :
    prefixCount n ℓ₁.val + n ℓ₁ ≤ prefixCount n ℓ₂.val := by
  rw [← prefixCount_succ n ℓ₁.isLt]
  refine Finset.sum_le_sum_of_subset (fun k hk ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact lt_of_lt_of_le hk (Nat.succ_le_of_lt hlt)

theorem lexIndex_lt_totalCount {m : ℕ} (n : Fin m → ℕ) (ℓ : Fin m) (i : Fin (n ℓ)) :
    i.val + prefixCount n ℓ.val < totalCount n := by
  have h1 : i.val + prefixCount n ℓ.val < prefixCount n (ℓ.val + 1) := by
    rw [prefixCount_succ n ℓ.isLt, Fin.eta, add_comm (prefixCount n ℓ.val) (n ℓ)]
    exact Nat.add_lt_add_right i.isLt (prefixCount n ℓ.val)
  have h2 : prefixCount n (ℓ.val + 1) ≤ prefixCount n m := by
    refine Finset.sum_le_sum_of_subset (fun k hk ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    omega
  rw [prefixCount_eq_totalCount] at h2
  exact lt_of_lt_of_le h1 h2

private lemma lexIndex_injective {m : ℕ} (n : Fin m → ℕ) :
    Function.Injective (fun p : (Σ ℓ : Fin m, Fin (n ℓ)) ↦
      (⟨p.2.val + prefixCount n p.1.val, lexIndex_lt_totalCount n p.1 p.2⟩ :
        Fin (totalCount n))) := by
  rintro ⟨ℓ₁, i₁⟩ ⟨ℓ₂, i₂⟩ heq
  have hval : i₁.val + prefixCount n ℓ₁.val = i₂.val + prefixCount n ℓ₂.val :=
    congrArg Fin.val heq
  rcases lt_trichotomy ℓ₁ ℓ₂ with hlt | rfl | hgt
  · have hbound := prefixCount_strict_add n hlt
    omega
  · have hi : i₁ = i₂ := Fin.ext (by omega)
    subst hi; rfl
  · have hbound := prefixCount_strict_add n hgt
    omega

/-- Lexicographical equivalence `(Σ ℓ : Fin m, Fin (n ℓ)) ≃ Fin (totalCount n)` corresponding to
`j = i + N_{ℓ - 1}` (`\eqref{Kfj}`). -/
def lexIndexEquiv {m : ℕ} (n : Fin m → ℕ) : (Σ ℓ : Fin m, Fin (n ℓ)) ≃ Fin (totalCount n) :=
  Equiv.ofBijective
    (fun p ↦ ⟨p.2.val + prefixCount n p.1.val, lexIndex_lt_totalCount n p.1 p.2⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨lexIndex_injective n, by rw [Fintype.card_sigma, Fintype.card_fin, totalCount]; simp⟩)

@[simp]
theorem lexIndexEquiv_apply_val {m : ℕ} (n : Fin m → ℕ) (ℓ : Fin m) (i : Fin (n ℓ)) :
    (lexIndexEquiv n ⟨ℓ, i⟩).val = i.val + prefixCount n ℓ.val := by rfl

/-- Single-equation collocation operator `K_ℓ : W([a, b]) →L[ℝ] EuclideanSpace ℝ (Fin (n ℓ))`
sending `f` to `(∫ t in a..b, k_ℓ x_{ℓ, i} t * f t)_{i=0}^{n_ℓ - 1}` (`\eqref{operator}`,
`\eqref{Kfg}`). -/
def eqCollocationOp (a b : ℝ) (hab : a < b) {n : ℕ}
    (k : ℝ → ℝ → ℝ) (x : Fin n → ℝ) (hk : ∀ i : Fin n, IntegrableOn (k (x i)) (Icc a b)) :
    DirichletCurvatureSpace a b hab →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦
      DirichletCurvatureSpace.weightedIntegralFunctional a b hab (hk i))

@[simp]
theorem eqCollocationOp_apply {a b : ℝ} (hab : a < b) {n : ℕ}
    (k : ℝ → ℝ → ℝ) (x : Fin n → ℝ) (hk : ∀ i : Fin n, IntegrableOn (k (x i)) (Icc a b))
    (f : DirichletCurvatureSpace a b hab) (i : Fin n) :
    eqCollocationOp a b hab k x hk f i = ∫ t in a..b, k (x i) t * zeroExtend a b f t := by
  simp [eqCollocationOp]

/-- Block integral collocation operator `K : W([a, b]) →L[ℝ] EuclideanSpace ℝ (Fin (totalCount n))`
defined by `(K f)_j = ∫ t in a..b, k_ℓ x_{ℓ, i} t * f t` under `j = lexIndexEquiv n ⟨ℓ, i⟩`
(`\eqref{modeloperator}`, `\eqref{Kfg}`, `\eqref{Kfj}`). -/
def blockIntegralOp (a b : ℝ) (hab : a < b) {m : ℕ} {n : Fin m → ℕ}
    (k : Fin m → ℝ → ℝ → ℝ) (x : (ℓ : Fin m) → Fin (n ℓ) → ℝ)
    (hk : ∀ (ℓ : Fin m) (i : Fin (n ℓ)), IntegrableOn (k ℓ (x ℓ i)) (Icc a b)) :
    DirichletCurvatureSpace a b hab →L[ℝ] EuclideanSpace ℝ (Fin (totalCount n)) :=
  (WithLp.linearEquiv 2 ℝ (Fin (totalCount n) → ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j ↦
      let p := (lexIndexEquiv n).symm j
      DirichletCurvatureSpace.weightedIntegralFunctional a b hab (hk p.1 p.2))

@[simp]
theorem blockIntegralOp_apply {a b : ℝ} (hab : a < b) {m : ℕ} {n : Fin m → ℕ}
    (k : Fin m → ℝ → ℝ → ℝ) (x : (ℓ : Fin m) → Fin (n ℓ) → ℝ)
    (hk : ∀ (ℓ : Fin m) (i : Fin (n ℓ)), IntegrableOn (k ℓ (x ℓ i)) (Icc a b))
    (f : DirichletCurvatureSpace a b hab) (ℓ : Fin m) (i : Fin (n ℓ)) :
    blockIntegralOp a b hab k x hk f (lexIndexEquiv n ⟨ℓ, i⟩) =
      ∫ t in a..b, k ℓ (x ℓ i) t * zeroExtend a b f t := by
  change (ContinuousLinearMap.pi fun j ↦
      DirichletCurvatureSpace.weightedIntegralFunctional a b hab
        (hk ((lexIndexEquiv n).symm j).1 ((lexIndexEquiv n).symm j).2)) f
      (lexIndexEquiv n ⟨ℓ, i⟩) = _
  rw [ContinuousLinearMap.pi_apply, Equiv.symm_apply_apply]
  rfl

/-- Compatibility between `blockIntegralOp` and the per-equation operators `eqCollocationOp`. -/
theorem blockIntegralOp_apply_eq_eqCollocationOp {a b : ℝ} (hab : a < b) {m : ℕ} {n : Fin m → ℕ}
    (k : Fin m → ℝ → ℝ → ℝ) (x : (ℓ : Fin m) → Fin (n ℓ) → ℝ)
    (hk : ∀ (ℓ : Fin m) (i : Fin (n ℓ)), IntegrableOn (k ℓ (x ℓ i)) (Icc a b))
    (f : DirichletCurvatureSpace a b hab) (ℓ : Fin m) (i : Fin (n ℓ)) :
    blockIntegralOp a b hab k x hk f (lexIndexEquiv n ⟨ℓ, i⟩) =
      eqCollocationOp a b hab (k ℓ) (x ℓ) (hk ℓ) f i := by
  simp

/-- The `(ℓ, i)`-th Riesz representer `η_{ℓ, i} ∈ W([a, b])` of `blockIntegralOp`
(`\eqref{Riesz}`). -/
def blockRiesz (a b : ℝ) (hab : a < b) {m : ℕ} {n : Fin m → ℕ}
    (k : Fin m → ℝ → ℝ → ℝ) (x : (ℓ : Fin m) → Fin (n ℓ) → ℝ)
    (hk : ∀ (ℓ : Fin m) (i : Fin (n ℓ)), IntegrableOn (k ℓ (x ℓ i)) (Icc a b))
    (ℓ : Fin m) (i : Fin (n ℓ)) : DirichletCurvatureSpace a b hab :=
  DirichletCurvatureSpace.weightedIntegralRiesz a b hab (hk ℓ i)

theorem blockRiesz_def (a b : ℝ) (hab : a < b) {m : ℕ} {n : Fin m → ℕ}
    (k : Fin m → ℝ → ℝ → ℝ) (x : (ℓ : Fin m) → Fin (n ℓ) → ℝ)
    (hk : ∀ (ℓ : Fin m) (i : Fin (n ℓ)), IntegrableOn (k ℓ (x ℓ i)) (Icc a b))
    (ℓ : Fin m) (i : Fin (n ℓ)) :
    blockRiesz a b hab k x hk ℓ i =
      DirichletCurvatureSpace.weightedIntegralRiesz a b hab (hk ℓ i) := by rfl

/-- Identification of `(blockIntegralOp ...).rieszRepresenter (lexIndexEquiv n ⟨ℓ, i⟩)` with
`blockRiesz ... ℓ i` (`\eqref{Riesz}`). -/
@[simp]
theorem rieszRepresenter_blockIntegralOp {a b : ℝ} (hab : a < b) {m : ℕ} {n : Fin m → ℕ}
    (k : Fin m → ℝ → ℝ → ℝ) (x : (ℓ : Fin m) → Fin (n ℓ) → ℝ)
    (hk : ∀ (ℓ : Fin m) (i : Fin (n ℓ)), IntegrableOn (k ℓ (x ℓ i)) (Icc a b))
    (ℓ : Fin m) (i : Fin (n ℓ)) :
    (blockIntegralOp a b hab k x hk).rieszRepresenter (lexIndexEquiv n ⟨ℓ, i⟩) =
      blockRiesz a b hab k x hk ℓ i := by
  apply ext_inner_right ℝ
  intro f
  rw [ContinuousLinearMap.inner_rieszRepresenter_eq, blockIntegralOp_apply, blockRiesz,
    DirichletCurvatureSpace.inner_weightedIntegralRiesz]

/-- Riesz identity `((blockIntegralOp ...) f)_{ℓ, i} = ⟪η_{ℓ, i}, f⟫_W` (`\eqref{Riesz}`). -/
theorem blockIntegralOp_apply_eq_inner_blockRiesz {a b : ℝ} (hab : a < b) {m : ℕ} {n : Fin m → ℕ}
    (k : Fin m → ℝ → ℝ → ℝ) (x : (ℓ : Fin m) → Fin (n ℓ) → ℝ)
    (hk : ∀ (ℓ : Fin m) (i : Fin (n ℓ)), IntegrableOn (k ℓ (x ℓ i)) (Icc a b))
    (f : DirichletCurvatureSpace a b hab) (ℓ : Fin m) (i : Fin (n ℓ)) :
    blockIntegralOp a b hab k x hk f (lexIndexEquiv n ⟨ℓ, i⟩) =
      ⟪blockRiesz a b hab k x hk ℓ i, f⟫_ℝ := by
  rw [← rieszRepresenter_blockIntegralOp, ContinuousLinearMap.inner_rieszRepresenter_eq]

/-- Explicit double-sum formula for the Hilbert adjoint `(blockIntegralOp ...).adjoint g`
(proof of Lemma 2.3, lines 566–585). -/
theorem adjoint_blockIntegralOp_apply {a b : ℝ} (hab : a < b) {m : ℕ} {n : Fin m → ℕ}
    (k : Fin m → ℝ → ℝ → ℝ) (x : (ℓ : Fin m) → Fin (n ℓ) → ℝ)
    (hk : ∀ (ℓ : Fin m) (i : Fin (n ℓ)), IntegrableOn (k ℓ (x ℓ i)) (Icc a b))
    (g : EuclideanSpace ℝ (Fin (totalCount n))) :
    (blockIntegralOp a b hab k x hk).adjoint g =
      ∑ ℓ : Fin m, ∑ i : Fin (n ℓ),
        g (lexIndexEquiv n ⟨ℓ, i⟩) • blockRiesz a b hab k x hk ℓ i := by
  rw [ContinuousLinearMap.adjoint_apply_eq_sum_rieszRepresenter]
  rw [← (lexIndexEquiv n).sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [rieszRepresenter_blockIntegralOp]

/-- Orthogonal complement of the kernel of a bounded linear operator into a finite-dimensional
Euclidean space (, general form): `ker Kᗮ = range K* = span {η_1, ..., η_N}`. -/
theorem ker_orthogonal_eq_range_adjoint_and_span_rieszRepresenters
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {N : ℕ}
    (K : H →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    (LinearMap.ker (K : H →ₗ[ℝ] EuclideanSpace ℝ (Fin N)))ᗮ =
        LinearMap.range (K.adjoint : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] H) ∧
      (LinearMap.ker (K : H →ₗ[ℝ] EuclideanSpace ℝ (Fin N)))ᗮ =
        Submodule.span ℝ (Set.range K.rieszRepresenter) :=
  ⟨K.ker_orthogonal_eq_range_adjoint, K.ker_orthogonal_eq_span_rieszRepresenters⟩

/-- Orthogonal complement of `ker K` for the stacked block integral operator:
`ker Kᗮ = range K* = span {η_{ℓ, i} | ℓ, i}` for `K = blockIntegralOp a b hab k x hk`. -/
theorem ker_orthogonal_eq_range_adjoint_and_span_blockRiesz {a b : ℝ} (hab : a < b)
    {m : ℕ} {n : Fin m → ℕ}
    (k : Fin m → ℝ → ℝ → ℝ) (x : (ℓ : Fin m) → Fin (n ℓ) → ℝ)
    (hk : ∀ (ℓ : Fin m) (i : Fin (n ℓ)), IntegrableOn (k ℓ (x ℓ i)) (Icc a b)) :
    let K := blockIntegralOp a b hab k x hk
    (LinearMap.ker (K : DirichletCurvatureSpace a b hab →ₗ[ℝ]
          EuclideanSpace ℝ (Fin (totalCount n))))ᗮ =
        LinearMap.range (K.adjoint : EuclideanSpace ℝ (Fin (totalCount n)) →ₗ[ℝ]
          DirichletCurvatureSpace a b hab) ∧
      (LinearMap.ker (K : DirichletCurvatureSpace a b hab →ₗ[ℝ]
          EuclideanSpace ℝ (Fin (totalCount n))))ᗮ =
        Submodule.span ℝ {η | ∃ ℓ i, η = blockRiesz a b hab k x hk ℓ i} := by
  intro K
  refine ⟨K.ker_orthogonal_eq_range_adjoint, ?_⟩
  rw [K.ker_orthogonal_eq_span_rieszRepresenters]
  congr 1; ext η
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨((lexIndexEquiv n).symm j).1, ((lexIndexEquiv n).symm j).2, ?_⟩
    rw [← rieszRepresenter_blockIntegralOp, Equiv.apply_symm_apply]
  · rintro ⟨ℓ, i, rfl⟩
    exact ⟨lexIndexEquiv n ⟨ℓ, i⟩, rieszRepresenter_blockIntegralOp hab k x hk ℓ i⟩

end RieszTheory

end Papers.arxiv_2201_12054
