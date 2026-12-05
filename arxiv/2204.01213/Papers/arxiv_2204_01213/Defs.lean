module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Hagemeyer, "Learning Linear
   Symmetries in Data Using Moment Matching", arXiv:2204.01213 (v1),
   https://arxiv.org/abs/2204.01213. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.Moments.CovarianceBilin

/-!
# Basic Definitions, Covariance Invariance, and Normal Finite-Order Symmetries

This module formalizes Section 2 (Basic Definitions), Proposition 2 and Assumption 1 of
Section 4.1 (Identifying Symmetries in the Covariance Matrix), and the algebraic covariance
invariance identities of Sections 4.4–4.5 from Colin Hagemeyer, *Learning Linear Symmetries in
Data Using Moment Matching* (`arXiv:2204.01213v1`).
-/

public section

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_2204_01213

section Section2

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- **Definition 1** (`arXiv:2204.01213v1`, Section 2): A continuous self-map `f : X → X` on a
complete Hausdorff Borel probability space `(X, μ)` is a *symmetry* of `(X, μ)` (equivalently,
`X` is `f`-invariant) if `f` preserves `μ`. -/
def IsSymmetry (μ : Measure X) (f : X → X) : Prop :=
  Continuous f ∧ MeasurePreserving f μ μ

@[simp]
lemma isSymmetry_iff (μ : Measure X) (f : X → X) :
    IsSymmetry μ f ↔ Continuous f ∧ MeasurePreserving f μ μ :=
  Iff.rfl

lemma IsSymmetry.measure_preimage {μ : Measure X} {f : X → X}
    (hf : IsSymmetry μ f) {Z : Set X} (hZ : MeasurableSet Z) :
    μ (f ⁻¹' Z) = μ Z :=
  hf.2.measure_preimage hZ.nullMeasurableSet

/-- **Definition 2** (`arXiv:2204.01213v1`, Section 2): A group `G` acting on `(X, μ)` by
continuous maps is a *symmetry group* of `(X, μ)` (equivalently, `X` is `G`-invariant) if every
`g : G` acts by a measure-preserving map. -/
def IsSymmetryGroup (μ : Measure X)
    (G : Type*) [Group G] [MulAction G X] : Prop :=
  ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ

omit [TopologicalSpace X] in
@[simp]
lemma isSymmetryGroup_iff (μ : Measure X)
    (G : Type*) [Group G] [MulAction G X] :
    IsSymmetryGroup μ G ↔ ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ :=
  Iff.rfl

lemma IsSymmetryGroup.isSymmetry {μ : Measure X}
    {G : Type*} [Group G] [MulAction G X] [ContinuousConstSMul G X]
    (hG : IsSymmetryGroup μ G) (g : G) :
    IsSymmetry μ (fun x : X => g • x) :=
  ⟨continuous_const_smul g, hG g⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- **Definition 3 (part 1)** (`arXiv:2204.01213v1`, Section 2): A *linear symmetry* of a Borel
probability distribution `μ` on a finite-dimensional real vector space `E` is an `ℝ`-linear map
`A : E →ₗ[ℝ] E` that preserves `μ`. -/
def IsLinearSymmetry (μ : Measure E) (A : E →ₗ[ℝ] E) : Prop :=
  MeasurePreserving A μ μ

@[simp]
lemma isLinearSymmetry_iff (μ : Measure E) (A : E →ₗ[ℝ] E) :
    IsLinearSymmetry μ A ↔ MeasurePreserving A μ μ :=
  Iff.rfl

lemma isLinearSymmetry_iff_isSymmetry [FiniteDimensional ℝ E]
    (μ : Measure E) (A : E →ₗ[ℝ] E) :
    IsLinearSymmetry μ A ↔ IsSymmetry μ A :=
  ⟨fun h => ⟨A.continuous_of_finiteDimensional, h⟩, fun h => h.2⟩

/-- **Definition 3 (part 2)** (`arXiv:2204.01213v1`, Section 2): An *affine symmetry* of a Borel
probability distribution `μ` on a finite-dimensional real vector space `E` is an `ℝ`-affine map
`f : E →ᵃ[ℝ] E` (of the form `x ↦ A x + b`) that preserves `μ`. -/
def IsAffineSymmetry (μ : Measure E) (f : E →ᵃ[ℝ] E) : Prop :=
  MeasurePreserving f μ μ

@[simp]
lemma isAffineSymmetry_iff (μ : Measure E) (f : E →ᵃ[ℝ] E) :
    IsAffineSymmetry μ f ↔ MeasurePreserving f μ μ :=
  Iff.rfl

lemma isAffineSymmetry_iff_isSymmetry [FiniteDimensional ℝ E]
    (μ : Measure E) (f : E →ᵃ[ℝ] E) :
    IsAffineSymmetry μ f ↔ IsSymmetry μ f := by
  have hcont : Continuous f := by
    have hlin : Continuous f.linear := f.linear.continuous_of_finiteDimensional
    have heq : (f : E → E) = fun x => f.linear x + f 0 := by
      ext x
      simpa [add_comm] using congrFun f.decomp x
    rw [heq]
    exact hlin.add continuous_const
  exact ⟨fun h => ⟨hcont, h⟩, fun h => h.2⟩

lemma isLinearSymmetry_id (μ : Measure E) :
    IsLinearSymmetry μ LinearMap.id :=
  MeasurePreserving.id μ

lemma IsLinearSymmetry.comp {μ : Measure E} {A B : E →ₗ[ℝ] E}
    (hA : IsLinearSymmetry μ A) (hB : IsLinearSymmetry μ B) :
    IsLinearSymmetry μ (A.comp B) :=
  MeasurePreserving.comp (g := A) (f := B) hA hB

end Section2

section MomentsAndCovariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Population mean `𝔼_μ[X] = ∫ x, x ∂μ` of a probability distribution on a finite-dimensional
inner product space. -/
noncomputable def distMean (μ : Measure E) : E :=
  ∫ x, x ∂μ

/-- Centered covariance operator `Sigma : E →L[ℝ] E` representing
`ProbabilityTheory.covarianceBilin μ` via
`⟪centeredCovarianceOperator μ x, y⟫ = covarianceBilin μ x y`. -/
noncomputable def centeredCovarianceOperator (μ : Measure E) : E →L[ℝ] E :=
  continuousLinearMapOfBilin (ProbabilityTheory.covarianceBilin μ)

lemma centeredCovarianceOperator_inner (μ : Measure E) (x y : E) :
    ⟪centeredCovarianceOperator μ x, y⟫ = ProbabilityTheory.covarianceBilin μ x y :=
  continuousLinearMapOfBilin_apply (ProbabilityTheory.covarianceBilin μ) x y

lemma centeredCovarianceOperator_isSymmetric (μ : Measure E) :
    (centeredCovarianceOperator μ).toLinearMap.IsSymmetric := by
  intro x y
  exact (centeredCovarianceOperator_inner μ x y).trans
    ((ProbabilityTheory.covarianceBilin_comm x y).trans
      ((centeredCovarianceOperator_inner μ y x).symm.trans (real_inner_comm _ _)))

lemma centeredCovarianceOperator_isPositive (μ : Measure E) :
    (centeredCovarianceOperator μ).toLinearMap.IsPositive := by
  refine ⟨centeredCovarianceOperator_isSymmetric μ, fun x => ?_⟩
  simp only [ContinuousLinearMap.coe_coe, centeredCovarianceOperator_inner, RCLike.re_to_real]
  exact ProbabilityTheory.covarianceBilin_self_nonneg x

/-- **Proposition 2 (part 1)** (`arXiv:2204.01213v1`, Section 4.1): If `A` is a linear symmetry of
`μ` with finite first moment, then `A (𝔼_μ[X]) = 𝔼_μ[X]`. -/
theorem prop_linearSymmetry_mean_fixed {μ : Measure E}
    (hμ : Integrable id μ) {A : E →ₗ[ℝ] E} (hA : IsLinearSymmetry μ A) :
    A (distMean μ) = distMean μ := by
  let AL : E →L[ℝ] E := A.toContinuousLinearMap
  have hmap : μ.map AL = μ := hA.map_eq
  have hint : AL (∫ x, x ∂μ) = ∫ x, AL x ∂μ := (AL.integral_comp_comm hμ).symm
  have hmap_int : ∫ x, x ∂(μ.map AL) = ∫ x, AL x ∂μ :=
    integral_map AL.measurable.aemeasurable aestronglyMeasurable_id
  calc
    A (distMean μ) = AL (∫ x, x ∂μ) := rfl
    _ = ∫ x, AL x ∂μ := hint
    _ = ∫ x, x ∂(μ.map AL) := hmap_int.symm
    _ = distMean μ := by rw [hmap, distMean]

/-- **Proposition 2 (part 2, operator form)** (`arXiv:2204.01213v1`, Section 4.1): If `A` is a
linear symmetry of `μ` with finite second moment, then `A ∘ Sigma ∘ Aᵀ = Sigma`, expressed via
`AL.adjoint` as
`AL ∘L centeredCovarianceOperator μ ∘L AL.adjoint = centeredCovarianceOperator μ`. -/
theorem prop_linearSymmetry_covOp_conj {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {A : E →ₗ[ℝ] E} (hA : IsLinearSymmetry μ A) :
    A.toContinuousLinearMap ∘L centeredCovarianceOperator μ ∘L A.toContinuousLinearMap.adjoint =
      centeredCovarianceOperator μ := by
  let AL : E →L[ℝ] E := A.toContinuousLinearMap
  have hmap : μ.map AL = μ := hA.map_eq
  ext x
  refine unique_continuousLinearMapOfBilin (ProbabilityTheory.covarianceBilin μ) fun y => ?_
  calc
    ⟪(AL ∘L centeredCovarianceOperator μ ∘L AL.adjoint) x, y⟫
        = ⟪centeredCovarianceOperator μ (AL.adjoint x), AL.adjoint y⟫ := by
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    _ = ProbabilityTheory.covarianceBilin μ (AL.adjoint x) (AL.adjoint y) :=
          centeredCovarianceOperator_inner μ _ _
    _ = ProbabilityTheory.covarianceBilin (μ.map AL) x y :=
          (ProbabilityTheory.covarianceBilin_map hμ AL x y).symm
    _ = ProbabilityTheory.covarianceBilin μ x y := by rw [hmap]

/-- Coordinate matrix form of **Proposition 2 (part 2)**: for any orthonormal basis `b` of `E`,
letting `Sigma` and `M` be the matrices of `centeredCovarianceOperator μ` and `A` in `b`, we have
`M * Sigma * Mᵀ = Sigma`. -/
theorem prop_linearSymmetry_covMatrix_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    (b : OrthonormalBasis ι ℝ E) {A : E →ₗ[ℝ] E} (hA : IsLinearSymmetry μ A) :
    let M := LinearMap.toMatrix b.toBasis b.toBasis A
    let Sigma := LinearMap.toMatrix b.toBasis b.toBasis (centeredCovarianceOperator μ).toLinearMap
    M * Sigma * Mᵀ = Sigma := by
  intro M Sigma
  have hconj := prop_linearSymmetry_covOp_conj hμ hA
  ext i j
  have hij : ⟪(centeredCovarianceOperator μ) (A.toContinuousLinearMap.adjoint (b j)),
      A.toContinuousLinearMap.adjoint (b i)⟫ = ⟪(centeredCovarianceOperator μ) (b j), b i⟫ := by
    have h0 := congrArg (fun T : E →L[ℝ] E => ⟪T (b j), b i⟫) hconj
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right] using h0
  have hentry : ∀ (T : E →ₗ[ℝ] E) (p q : ι),
      LinearMap.toMatrix b.toBasis b.toBasis T p q = ⟪T (b q), b p⟫ := by
    intro T p q
    rw [LinearMap.toMatrix_apply, b.coe_toBasis]
    change (b.repr (T (b q))) p = ⟪T (b q), b p⟫
    rw [b.repr_apply_apply, real_inner_comm]
  have hM_adj : ∀ p q : ι,
      ⟪A.toContinuousLinearMap.adjoint (b p), b q⟫ = M p q := by
    intro p q
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
    exact (hentry A p q).symm
  dsimp only [Matrix.mul_apply, Matrix.transpose_apply]
  calc
    ∑ k : ι, (∑ l : ι, M i l * Sigma l k) * M j k
        = ∑ k : ι, ∑ l : ι, M i l * (Sigma l k * M j k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ l : ι, M i l * ∑ k : ι, Sigma l k * M j k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]
    _ = ∑ l : ι, ⟪A.toContinuousLinearMap.adjoint (b i), b l⟫ *
          ⟪(centeredCovarianceOperator μ) (A.toContinuousLinearMap.adjoint (b j)), b l⟫ := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hM_adj i l]
          congr 1
          have hvec : A.toContinuousLinearMap.adjoint (b j) = ∑ k : ι, M j k • b k := by
            rw [← b.sum_repr (A.toContinuousLinearMap.adjoint (b j))]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [b.repr_apply_apply, real_inner_comm, hM_adj j k]
          rw [hvec, map_sum, sum_inner]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_smul, real_inner_smul_left]
          have hsig : Sigma l k = ⟪(centeredCovarianceOperator μ) (b k), b l⟫ :=
            hentry _ l k
          rw [hsig, mul_comm]
    _ = ⟪(centeredCovarianceOperator μ) (A.toContinuousLinearMap.adjoint (b j)),
          A.toContinuousLinearMap.adjoint (b i)⟫ := by
          rw [real_inner_comm, ← b.sum_inner_mul_inner]
          refine Finset.sum_congr rfl fun l _ => ?_
          congr 1
          exact real_inner_comm _ _
    _ = Sigma i j := by
          rw [hij]
          exact (hentry _ i j).symm

/-- **Assumption 1** (`arXiv:2204.01213v1`, Section 4.1): `A` is a normal linear symmetry of
`μ` of finite order (`A ^ m = 1` for some `m ≥ 1`). -/
structure IsNormalFiniteOrderSymmetry (μ : Measure E) [IsProbabilityMeasure μ]
    (A : E →ₗ[ℝ] E) : Prop where
  isSymmetry : IsLinearSymmetry μ A
  isNormal : Commute A.toContinuousLinearMap.adjoint A.toContinuousLinearMap
  order_pos : ∃ m : ℕ, 0 < m ∧ A ^ m = 1

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Section 4.1 observation** (`arXiv:2204.01213v1`, line 384): Every normal linear operator of
finite order on a finite-dimensional real inner product space is orthogonal (`Aᵀ A = I`, i.e.,
preserves the inner product `⟪A x, A y⟫ = ⟪x, y⟫`). -/
theorem isOrthogonal_of_normal_finiteOrder {A : E →ₗ[ℝ] E}
    (hnorm : Commute A.toContinuousLinearMap.adjoint A.toContinuousLinearMap)
    {m : ℕ} (hm : 0 < m) (hord : A ^ m = 1) :
    ∀ x y : E, ⟪A x, A y⟫ = ⟪x, y⟫ := by
  let AL : E →L[ℝ] E := A.toContinuousLinearMap
  let P : E →ₗ[ℝ] E := (AL.adjoint ∘L AL).toLinearMap
  have hPsym : P.IsSymmetric := by
    intro x y
    simp [P, ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  have hPpow : P ^ m = 1 := by
    have hALpow : AL ^ m = 1 := by
      have hpow_apply : ∀ (k : ℕ) (x : E), (AL ^ k) x = (A ^ k) x := by
        intro k
        induction k with
        | zero => intro x; rfl
        | succ k ih =>
          intro x
          rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
          rfl
      ext x
      rw [hpow_apply m x, hord, one_apply_eq_self, one_apply_eq_self]
    have hadj_pow : ∀ k : ℕ, AL.adjoint ^ k = (AL ^ k).adjoint := by
      intro k
      induction k with
      | zero =>
        rw [pow_zero, pow_zero, ContinuousLinearMap.adjoint_one]
      | succ k ih =>
        rw [pow_succ', pow_succ, ih]
        exact (ContinuousLinearMap.adjoint_comp (AL ^ k) AL).symm
    have hPclm : (AL.adjoint * AL) ^ m = 1 := by
      rw [hnorm.mul_pow, hadj_pow m, hALpow, ContinuousLinearMap.adjoint_one, one_mul]
    have hP_apply : ∀ (k : ℕ) (x : E), (P ^ k) x = ((AL.adjoint * AL) ^ k) x := by
      intro k
      induction k with
      | zero => intro x; rfl
      | succ k ih =>
        intro x
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
        rfl
    ext x
    rw [hP_apply m x, hPclm, one_apply_eq_self, one_apply_eq_self]
  set n := Module.finrank ℝ E
  set b := hPsym.eigenvectorBasis rfl
  set ev : Fin n → ℝ := fun i => (hPsym.eigenvalues rfl i : ℝ)
  have hev_one : ∀ i : Fin n, ev i = 1 := by
    intro i
    have h1 : P (b i) = ev i • b i := hPsym.apply_eigenvectorBasis rfl i
    have hnonneg : 0 ≤ ev i := by
      have h2 : ⟪P (b i), b i⟫ = ev i := by
        rw [h1, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow,
          mul_one]
      have h3 : ⟪P (b i), b i⟫ = ⟪AL (b i), AL (b i)⟫ := by
        simp [P, ContinuousLinearMap.adjoint_inner_left]
      rw [← h2, h3]
      exact real_inner_self_nonneg
    have hpow_i : ∀ k : ℕ, (P ^ k) (b i) = (ev i) ^ k • b i := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul, h1, smul_smul, mul_comm, ← pow_succ']
    have hpow_m := hpow_i m
    rw [hPpow, one_apply_eq_self] at hpow_m
    have hscalar : (ev i) ^ m = 1 := by
      have := congrArg (fun v => ⟪v, b i⟫) hpow_m
      simpa [real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i] using this.symm
    rcases pow_eq_one_iff_cases.mp hscalar with h0 | h1 | ⟨hneg, _⟩
    · omega
    · exact h1
    · linarith
  have hPid : P = 1 := by
    apply b.toBasis.ext
    intro i
    have h1 : P (b i) = ev i • b i := hPsym.apply_eigenvectorBasis rfl i
    rw [b.coe_toBasis, h1, hev_one i, one_smul, one_apply_eq_self]
  intro x y
  calc
    ⟪A x, A y⟫ = ⟪AL x, AL y⟫ := rfl
    _ = ⟪P x, y⟫ := by simp [P, ContinuousLinearMap.adjoint_inner_left]
    _ = ⟪(1 : E →ₗ[ℝ] E) x, y⟫ := by rw [hPid]
    _ = ⟪x, y⟫ := by rw [one_apply_eq_self]

omit [BorelSpace E] in
lemma IsNormalFiniteOrderSymmetry.isOrthogonal {μ : Measure E} [IsProbabilityMeasure μ]
    {A : E →ₗ[ℝ] E} (hA : IsNormalFiniteOrderSymmetry μ A) :
    ∀ x y : E, ⟪A x, A y⟫ = ⟪x, y⟫ := by
  obtain ⟨m, hm, hord⟩ := hA.order_pos
  exact isOrthogonal_of_normal_finiteOrder hA.isNormal hm hord

lemma IsNormalFiniteOrderSymmetry.covOp_commute {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {A : E →ₗ[ℝ] E} (hA : IsNormalFiniteOrderSymmetry μ A) :
    Commute A (centeredCovarianceOperator μ).toLinearMap := by
  have horth := hA.isOrthogonal
  have hconj := prop_linearSymmetry_covOp_conj hμ hA.isSymmetry
  have hadj_comp : A.toContinuousLinearMap.adjoint ∘L A.toContinuousLinearMap = 1 := by
    ext x
    refine ext_inner_right ℝ fun y => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left, one_apply_eq_self]
    exact horth x y
  ext x
  have hx := DFunLike.congr_fun hconj (A x)
  simp only [ContinuousLinearMap.comp_apply] at hx
  have hadj_x : A.toContinuousLinearMap.adjoint (A x) = x := by
    simpa using DFunLike.congr_fun hadj_comp x
  rw [hadj_x] at hx
  exact hx

/-- **Section 4.4** (`arXiv:2204.01213v1`, line 500): When `A` is invertible and preserves an
inner product isomorphism `Φ : E →L[ℝ] E` (`AL.adjoint ∘L Φ ∘L AL = Φ`, equivalently
`Φ ∘L AinvL = AL.adjoint ∘L Φ`), the operator `Sigma ∘L Φ` transforms by conjugation:
`AL ∘L Sigma ∘L Φ ∘L AinvL = Sigma ∘L Φ`. -/
theorem nonorthogonal_invariantForm_commute {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (Φ : E →L[ℝ] E) {A : E ≃ₗ[ℝ] E}
    (hAsym : IsLinearSymmetry μ A.toLinearMap)
    (hΦ : A.toLinearMap.toContinuousLinearMap.adjoint ∘L Φ ∘L
      A.toLinearMap.toContinuousLinearMap = Φ) :
    let Sigma := centeredCovarianceOperator μ
    let AL := A.toLinearMap.toContinuousLinearMap
    let AinvL := A.symm.toLinearMap.toContinuousLinearMap
    AL ∘L Sigma ∘L Φ ∘L AinvL = Sigma ∘L Φ := by
  intro Sigma AL AinvL
  have hconj : AL ∘L Sigma ∘L AL.adjoint = Sigma := prop_linearSymmetry_covOp_conj hμ hAsym
  ext x
  have h1 : AinvL x = A.symm x := rfl
  have h2 : Φ (A.symm x) = AL.adjoint (Φ (AL (A.symm x))) :=
    (DFunLike.congr_fun hΦ (A.symm x)).symm
  have h3 : AL (A.symm x) = x := A.apply_symm_apply x
  simp only [ContinuousLinearMap.comp_apply, h1]
  rw [h2, h3]
  exact DFunLike.congr_fun hconj (Φ x)

/-- **Section 4.5** (`arXiv:2204.01213v1`, line 507): In the supervised/labeled setting with
class-conditional distributions `μ_c` for `c : C`, an orthogonal linear symmetry `A` preserving
every class-conditional distribution commutes with every class covariance operator `Sigma_c`. -/
theorem labeled_covOp_commute {C : Type*} {μ_c : C → Measure E}
    [∀ c, IsProbabilityMeasure (μ_c c)] (hμ_c : ∀ c, MemLp id 2 (μ_c c))
    {A : E →ₗ[ℝ] E} (horth : ∀ x y : E, ⟪A x, A y⟫ = ⟪x, y⟫)
    (hAsym : ∀ c, IsLinearSymmetry (μ_c c) A) (c : C) :
    Commute A (centeredCovarianceOperator (μ_c c)).toLinearMap := by
  have hconj := prop_linearSymmetry_covOp_conj (hμ_c c) (hAsym c)
  have hadj_comp : A.toContinuousLinearMap.adjoint ∘L A.toContinuousLinearMap = 1 := by
    ext x
    refine ext_inner_right ℝ fun y => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left, one_apply_eq_self]
    exact horth x y
  ext x
  have hx := DFunLike.congr_fun hconj (A x)
  simp only [ContinuousLinearMap.comp_apply] at hx
  have hadj_x : A.toContinuousLinearMap.adjoint (A x) = x := by
    simpa using DFunLike.congr_fun hadj_comp x
  rw [hadj_x] at hx
  exact hx

end MomentsAndCovariance

end Papers.arxiv_2204_01213
