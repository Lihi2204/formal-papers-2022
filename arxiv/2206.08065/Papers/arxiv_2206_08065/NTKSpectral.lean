module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Favaro, Sandra Fortini, Stefano
   Peluchetti, "Large-width asymptotics for ReLU neural networks with $\alpha$-Stable
   initializations", arXiv:2206.08065 (v3), https://arxiv.org/abs/2206.08065. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.MultivariateStable
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Papers.arxiv_2206_08065.Defs
public import Papers.arxiv_2206_08065.Initialization
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# NTK Activation Regions, Pattern Matrices, and Limiting Spectral Measures

This module defines the conic activation-region partition, first- and second-layer NTK pattern
matrices, and the exact limiting $(\alpha/2)$-stable spectral measures $\Gamma_1^\ast$,
$\Gamma_2^\ast$, and $\Gamma_{\mathrm{joint}}^\ast$ from Section 3.1 (`\label{grad_asy}`, eqs.
`\eqref{spectral_1}`, `\eqref{spectral2}`) and Appendix B.2 of Favaro,
Fortini, and Peluchetti (`arXiv:2206.08065v3`).

It also provides scoped Frobenius topological-measure-space compatibility instances
(`BorelSpace`, `SecondCountableTopology`, `HasOuterApproxClosed`) on finite real matrices for
downstream NTK convergence modules.

## Main declarations

* `Papers.arxiv_2206_08065.activationRegion`: conic activation partition $B_u$.
* `Papers.arxiv_2206_08065.ntkPatternOne`, `Papers.arxiv_2206_08065.ntkOneTerm`,
  `Papers.arxiv_2206_08065.reluOuterMat`, `Papers.arxiv_2206_08065.unitDiracMat`,
  `Papers.arxiv_2206_08065.canonicalFirstLayerLaw`.
* `Papers.arxiv_2206_08065.ntkSpectralMeasureOne`,
  `Papers.arxiv_2206_08065.ntkSpectralMeasureTwo`,
  `Papers.arxiv_2206_08065.ntkSpectralMeasureJoint`.
* `Papers.arxiv_2206_08065.ntkSpectralMeasureTwo_eq_sum_activationRegion`: equivalence with
  the activation-region sum `\eqref{spectral2}`.

## Source correspondence

* Section 3.1 (`\label{grad_asy}`, eqs. `\eqref{spectral_1}`, `\eqref{spectral2}`) and
  Appendix B.2: `activationRegion`, `ntkPatternOne`, `reluOuterMat`,
  `ntkSpectralMeasureOne`, `ntkSpectralMeasureTwo`, `ntkSpectralMeasureTwo_eq_sum_activationRegion`.

## Formalization Notes

* Equations `\eqref{spectral_1}` (`grad_asy_1`) and `\eqref{spectral2}` (`grad_asy_2`) print the
  leading constant `C_{α/2}` instead of `C_α / C_{α/2}` (in `\eqref{spectral_1}`) and
  `C_α / (2 * C_{α/2})` (in `\eqref{spectral2}`); `ntkSpectralMeasureOne` and
  `ntkSpectralMeasureTwo` formalize the true constants.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_08065

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal
open scoped RealInnerProductSpace Topology

scoped instance instBorelSpaceMatrixFrobenius {m n : Type*} [Fintype m] [Fintype n] :
    @BorelSpace (Matrix m n ℝ)
      (@Matrix.frobeniusNormedAddCommGroup m n ℝ _ _ _).toUniformSpace.toTopologicalSpace
      inferInstance :=
  (Matrix.instBorelSpaceOfCountableOfSecondCountableTopology m n ℝ :
    @BorelSpace (Matrix m n ℝ) instTopologicalSpaceMatrix _)

scoped instance instSecondCountableTopologyMatrixFrobenius {m n : Type*} [Fintype m] [Fintype n] :
    @SecondCountableTopology (Matrix m n ℝ)
      (@Matrix.frobeniusNormedAddCommGroup m n ℝ _ _ _).toUniformSpace.toTopologicalSpace :=
  (inferInstanceAs (@SecondCountableTopology (m → n → ℝ) _) :
    @SecondCountableTopology (Matrix m n ℝ) instTopologicalSpaceMatrix)

scoped instance instHasOuterApproxClosedMatrixFrobenius {m n : Type*} [Fintype m] [Fintype n] :
    @HasOuterApproxClosed (Matrix m n ℝ)
      (@Matrix.frobeniusNormedAddCommGroup m n ℝ _ _ _).toUniformSpace.toTopologicalSpace :=
  let _ := @Matrix.frobeniusNormedAddCommGroup m n ℝ _ _ _
  inferInstance

/-- Scalar multiplication from `Matrix.frobeniusInnerProductSpace.toNormedSpace` agrees
propositionally with standard entrywise `Matrix` scalar multiplication `c • A`. -/
theorem frobeniusInnerProductSpace_smul_eq {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (A : Matrix m n ℝ) :
    @HSMul.hSMul ℝ (Matrix m n ℝ) (Matrix m n ℝ)
      (@instHSMul ℝ (Matrix m n ℝ)
        (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := m) (n := n)
          ).toNormedSpace.toModule.toMulAction.toSMul) c A = c • A := by
  let S_inner : ℝ → Matrix m n ℝ → Matrix m n ℝ := fun r M ↦
    @HSMul.hSMul ℝ (Matrix m n ℝ) (Matrix m n ℝ)
      (@instHSMul ℝ (Matrix m n ℝ)
        (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := m) (n := n)
          ).toNormedSpace.toModule.toMulAction.toSMul) r M
  change S_inner c A = c • A
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
  have h1 : ⟪S_inner c A, S_inner c A - c • A⟫_ℝ = c * ⟪A, S_inner c A - c • A⟫_ℝ := by
    simpa [S_inner, conj_trivial] using
      (inner_smul_left (𝕜 := ℝ) A (S_inner c A - c • A) c)
  have h2 : ⟪c • A, S_inner c A - c • A⟫_ℝ = c * ⟪A, S_inner c A - c • A⟫_ℝ := by
    simpa [conj_trivial] using Matrix.frobenius_inner_smul_left c A (S_inner c A - c • A)
  rw [inner_sub_left, h1, h2, sub_self]

scoped instance instFiniteMatrixFrobenius {m n : Type*} [Fintype m] [Fintype n] :
    @Module.Finite ℝ (Matrix m n ℝ) _ _
      (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := m) (n := n)
        ).toNormedSpace.toModule := by
  let _ : SeminormedAddCommGroup (Matrix m n ℝ) := Matrix.frobeniusSeminormedAddCommGroup
  let _ : Module ℝ (Matrix m n ℝ) :=
    (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := ℝ) (m := m) (n := n)).toNormedSpace.toModule
  let f : (m × n → ℝ) →ₗ[ℝ] Matrix m n ℝ :=
    { toFun := fun v ↦ Matrix.of fun i j ↦ v (i, j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c v ↦
        (frobeniusInnerProductSpace_smul_eq c (Matrix.of fun i j ↦ v (i, j))).symm }
  exact Module.Finite.of_surjective f fun A ↦ ⟨fun p : m × n ↦ A p.1 p.2, rfl⟩

/-! ### Conic Activation Partition, Pattern Matrices, and Spectral Measures -/

/-- Conic activation region `B_u` associated with a sign pattern `u : Fin k → Bool` and inputs
`X : Fin k → EuclideanSpace ℝ (Fin d)`. -/
def activationRegion {d k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d))
    (u : Fin k → Bool) : Set (EuclideanSpace ℝ (Fin d)) :=
  {v | ∀ j, if u j then 0 < ⟪v, X j⟫_ℝ else ⟪v, X j⟫_ℝ ≤ 0}

/-- Unapplied definition of `activationRegion`. -/
theorem activationRegion_def {d k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d))
    (u : Fin k → Bool) :
    activationRegion X u =
      {v | ∀ j, if u j then 0 < ⟪v, X j⟫_ℝ else ⟪v, X j⟫_ℝ ≤ 0} := by
  rfl

/-- Membership characterization for `activationRegion`. -/
@[simp, grind =]
theorem mem_activationRegion_iff {d k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d))
    (u : Fin k → Bool) (v : EuclideanSpace ℝ (Fin d)) :
    v ∈ activationRegion X u ↔ ∀ j, if u j then 0 < ⟪v, X j⟫_ℝ else ⟪v, X j⟫_ℝ ≤ 0 := by
  rfl

/-- Each activation region `activationRegion X u` is Borel measurable. -/
theorem measurableSet_activationRegion {d k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d))
    (u : Fin k → Bool) :
    MeasurableSet (activationRegion X u) := by
  have heq : activationRegion X u =
      ⋂ j : Fin k, {v : EuclideanSpace ℝ (Fin d) |
        if u j then 0 < ⟪v, X j⟫_ℝ else ⟪v, X j⟫_ℝ ≤ 0} := by
    ext v
    simp
  rw [heq]
  refine MeasurableSet.iInter fun j ↦ ?_
  have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪v, X j⟫_ℝ) :=
    continuous_id.inner continuous_const
  cases hj : u j
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (isClosed_le hcont continuous_const).measurableSet
  · simp only [↓reduceIte]
    exact (isOpen_lt continuous_const hcont).measurableSet

/-- Distinct sign patterns have disjoint activation regions. -/
theorem disjoint_activationRegion_of_ne {d k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d))
    {u u' : Fin k → Bool} (h : u ≠ u') :
    Disjoint (activationRegion X u) (activationRegion X u') := by
  rw [Set.disjoint_left]
  intro v hvu hvu'
  have hj : ∃ j, u j ≠ u' j := by
    by_contra hall
    apply h
    ext j
    by_contra hjne
    exact hall ⟨j, hjne⟩
  rcases hj with ⟨j, hj⟩
  have h1 := hvu j
  have h2 := hvu' j
  cases hu : u j <;> cases hu' : u' j <;> simp_all [not_lt.mpr]

/-- The activation regions `activationRegion X u` cover the whole space `EuclideanSpace ℝ (Fin d)`.
-/
theorem iUnion_activationRegion {d k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    (⋃ u : Fin k → Bool, activationRegion X u) = Set.univ := by
  ext v
  simp only [Set.mem_iUnion, mem_activationRegion_iff, Set.mem_univ, iff_true]
  refine ⟨fun j ↦ decide (0 < ⟪v, X j⟫_ℝ), fun j ↦ ?_⟩
  by_cases hj : 0 < ⟪v, X j⟫_ℝ
  · simp [hj]
  · simp [hj, le_of_not_gt hj]

/-- Gram-masked matrix `[⟪X j, X j'⟫_ℝ * u_j * u_{j'}]` for a sign pattern `u : Fin k → Bool`.
-/
def ntkPatternOne {d k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d))
    (u : Fin k → Bool) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun j j' ↦ if u j && u j' then ⟪X j, X j'⟫_ℝ else 0

/-- Unapplied definition of `ntkPatternOne`. -/
theorem ntkPatternOne_def {d k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d))
    (u : Fin k → Bool) :
    ntkPatternOne X u = Matrix.of fun j j' ↦ if u j && u j' then ⟪X j, X j'⟫_ℝ else 0 := by
  rfl

/-- Entrywise formula for `ntkPatternOne`. -/
@[simp]
theorem ntkPatternOne_apply {d k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d))
    (u : Fin k → Bool) (j j' : Fin k) :
    ntkPatternOne X u j j' = if u j && u j' then ⟪X j, X j'⟫_ℝ else 0 := by
  rfl

/-- Squared Frobenius norm of `ntkPatternOne X u`. -/
theorem norm_ntkPatternOne_sq {d k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d))
    (u : Fin k → Bool) :
    ‖ntkPatternOne X u‖ ^ 2 =
      ∑ j : Fin k, ∑ j' : Fin k, if u j && u j' then ⟪X j, X j'⟫_ℝ ^ 2 else 0 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
  by_cases h : u j && u j'
  · simp [h, sq]
  · simp [h]

/-- Single-neuron first-layer NTK matrix `w ^ 2 • [⟪X j, X j'⟫ I(⟪v, X j⟫ > 0) I(⟪v, X j'⟫ > 0)]`.
-/
def ntkOneTerm {d k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (w : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun j j' ↦ w ^ 2 * ⟪X j, X j'⟫_ℝ *
    (if 0 < ⟪v, X j⟫_ℝ then (1 : ℝ) else 0) *
    (if 0 < ⟪v, X j'⟫_ℝ then (1 : ℝ) else 0)

/-- Unapplied definition of `ntkOneTerm`. -/
theorem ntkOneTerm_def {d k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    @ntkOneTerm d k X = fun v w ↦ Matrix.of fun j j' ↦ w ^ 2 * ⟪X j, X j'⟫_ℝ *
      (if 0 < ⟪v, X j⟫_ℝ then (1 : ℝ) else 0) *
      (if 0 < ⟪v, X j'⟫_ℝ then (1 : ℝ) else 0) := by
  rfl

/-- Entrywise formula for `ntkOneTerm`. -/
@[simp]
theorem ntkOneTerm_apply {d k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (w : ℝ) (j j' : Fin k) :
    ntkOneTerm X v w j j' = w ^ 2 * ⟪X j, X j'⟫_ℝ *
      (if 0 < ⟪v, X j⟫_ℝ then (1 : ℝ) else 0) *
      (if 0 < ⟪v, X j'⟫_ℝ then (1 : ℝ) else 0) := by
  rfl

/-- Measurability of `(v, w) ↦ ntkOneTerm X v w`. -/
@[fun_prop]
theorem measurable_ntkOneTerm {d k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ntkOneTerm X p.1 p.2) := by
  refine Measurable.of_eval_matrix _ fun j j' ↦ ?_
  simp only [ntkOneTerm_apply]
  have hind (x : EuclideanSpace ℝ (Fin d)) :
      Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        if 0 < ⟪p.1, x⟫_ℝ then (1 : ℝ) else 0) :=
    Measurable.ite
      (measurableSet_lt measurable_const
        ((continuous_fst.inner continuous_const).measurable))
      measurable_const measurable_const
  exact (((measurable_snd.pow_const 2).mul measurable_const).mul (hind (X j))).mul
    (hind (X j'))

/-- On `v ∈ activationRegion X u`, `ntkOneTerm X v w` simplifies to `w ^ 2 • ntkPatternOne X u`. -/
theorem ntkOneTerm_eq_smul_ntkPatternOne {d k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d))
    {u : Fin k → Bool} {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ activationRegion X u)
    (w : ℝ) :
    ntkOneTerm X v w = (w ^ 2) • ntkPatternOne X u := by
  ext j j'
  simp only [ntkOneTerm_apply, Matrix.smul_apply, smul_eq_mul, ntkPatternOne_apply]
  have hj := hv j
  have hj' := hv j'
  cases hu : u j <;> cases hu' : u j'
  · have h1 : ¬ (0 < ⟪v, X j⟫_ℝ) := not_lt_of_ge (by simpa [hu] using hj)
    simp [h1]
  · have h1 : ¬ (0 < ⟪v, X j⟫_ℝ) := not_lt_of_ge (by simpa [hu] using hj)
    simp [h1]
  · have h2 : ¬ (0 < ⟪v, X j'⟫_ℝ) := not_lt_of_ge (by simpa [hu'] using hj')
    simp [h2]
  · have h1 : 0 < ⟪v, X j⟫_ℝ := by simpa [hu] using hj
    have h2 : 0 < ⟪v, X j'⟫_ℝ := by simpa [hu'] using hj'
    simp [h1, h2]

/-- Single-neuron second-layer ReLU outer product matrix `[relu ⟪v, X j⟫ * relu ⟪v, X j'⟫]`. -/
def reluOuterMat {d k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun j j' ↦ relu ⟪v, X j⟫_ℝ * relu ⟪v, X j'⟫_ℝ

/-- Unapplied definition of `reluOuterMat`. -/
theorem reluOuterMat_def {d k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    @reluOuterMat d k X = fun v ↦ Matrix.of fun j j' ↦ relu ⟪v, X j⟫_ℝ * relu ⟪v, X j'⟫_ℝ := by
  rfl

/-- Entrywise formula for `reluOuterMat`. -/
@[simp]
theorem reluOuterMat_apply {d k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (j j' : Fin k) :
    reluOuterMat X v j j' = relu ⟪v, X j⟫_ℝ * relu ⟪v, X j'⟫_ℝ := by
  rfl

/-- Continuity of `reluOuterMat X`. -/
@[fun_prop]
theorem continuous_reluOuterMat {d k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    Continuous (reluOuterMat X) := by
  refine continuous_pi fun j ↦ continuous_pi fun j' ↦ ?_
  exact (continuous_relu.comp (continuous_id.inner continuous_const)).mul
    (continuous_relu.comp (continuous_id.inner continuous_const))

/-- Measurability of `reluOuterMat X`. -/
@[fun_prop]
theorem measurable_reluOuterMat {d k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    Measurable (reluOuterMat X) :=
  (continuous_reluOuterMat X).measurable

/-- Degree-2 positive homogeneity of `reluOuterMat X`. -/
theorem reluOuterMat_smul_nonneg {d k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d))
    {c : ℝ} (hc : 0 ≤ c) (v : EuclideanSpace ℝ (Fin d)) :
    reluOuterMat X (c • v) = (c ^ 2) • reluOuterMat X v := by
  ext j j'
  simp only [reluOuterMat_apply, real_inner_smul_left, relu_mul_of_nonneg hc,
    Matrix.smul_apply, smul_eq_mul]
  ring

/-- Frobenius norm of the rank-one matrix `reluOuterMat X v`. -/
theorem norm_reluOuterMat {d k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖reluOuterMat X v‖ = ∑ j : Fin k, (relu ⟪v, X j⟫_ℝ) ^ 2 := by
  have hnn : 0 ≤ ∑ j : Fin k, (relu ⟪v, X j⟫_ℝ) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq : ‖reluOuterMat X v‖ ^ 2 = (∑ j : Fin k, (relu ⟪v, X j⟫_ℝ) ^ 2) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    calc
      ∑ j : Fin k, ∑ j' : Fin k, reluOuterMat X v j j' * reluOuterMat X v j j'
          = ∑ j : Fin k, (relu ⟪v, X j⟫_ℝ) ^ 2 * ∑ j' : Fin k, (relu ⟪v, X j'⟫_ℝ) ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j' _ ↦ ?_
            simp only [reluOuterMat_apply]
            ring
      _ = (∑ j : Fin k, (relu ⟪v, X j⟫_ℝ) ^ 2) ^ 2 := by
            rw [← Finset.sum_mul, sq]
  exact (sq_eq_sq₀ (norm_nonneg _) hnn).mp hsq

/-- Guarded unit Dirac measure at `‖M‖⁻¹ • M`, returning `0` when `M = 0`. -/
def unitDiracMat {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) :
    Measure (Matrix (Fin k) (Fin k) ℝ) := by
  classical
  exact if M = 0 then 0 else Measure.dirac (‖M‖⁻¹ • M)

/-- Unapplied definition of `unitDiracMat`. -/
theorem unitDiracMat_def {k : ℕ} :
    @unitDiracMat k = fun M ↦ by
      classical
      exact if M = 0 then 0 else Measure.dirac (‖M‖⁻¹ • M) := by
  rfl

/-- `unitDiracMat 0` vanishes. -/
@[simp]
theorem unitDiracMat_zero {k : ℕ} : unitDiracMat (0 : Matrix (Fin k) (Fin k) ℝ) = 0 := by
  classical
  simp [unitDiracMat]

/-- Explicit formula for `unitDiracMat M` when `M ≠ 0`. -/
theorem unitDiracMat_of_ne_zero {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M ≠ 0) :
    unitDiracMat M = Measure.dirac (‖M‖⁻¹ • M) := by
  classical
  simp [unitDiracMat, hM]

/-- Every `unitDiracMat M` is a spectral measure on `Matrix (Fin k) (Fin k) ℝ`. -/
theorem isAmbientSpectralMeasure_unitDiracMat {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) :
    IsAmbientSpectralMeasure (unitDiracMat M) := by
  classical
  by_cases hM : M = 0
  · rw [hM, unitDiracMat_zero]
    exact isAmbientSpectralMeasure_zero
  · rw [unitDiracMat_of_ne_zero hM]
    refine ProbabilityTheory.isAmbientSpectralMeasure_dirac ?_
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hM)]

/-- Canonical `d`-dimensional product symmetric `α`-stable law of a first-layer neuron weight
vector `wᵢ⁽⁰⁾(0)`. -/
def canonicalFirstLayerLaw (α : ℝ) (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi (fun _ : Fin d ↦ TauCeti.Probability.stableMeasure α 0 1 0)).map (WithLp.toLp 2)

/-- Unapplied definition of `canonicalFirstLayerLaw`. -/
theorem canonicalFirstLayerLaw_def (α : ℝ) (d : ℕ) :
    canonicalFirstLayerLaw α d =
      (Measure.pi (fun _ : Fin d ↦ TauCeti.Probability.stableMeasure α 0 1 0)).map
        (WithLp.toLp 2) := by
  rfl

/-- `canonicalFirstLayerLaw α d` is a probability measure for `α ∈ (0, 2]`. -/
theorem isProbabilityMeasure_canonicalFirstLayerLaw {α : ℝ} (hα : α ∈ Set.Ioc 0 2) (d : ℕ) :
    IsProbabilityMeasure (canonicalFirstLayerLaw α d) := by
  have _hprob := TauCeti.Probability.isProbabilityMeasure_stableMeasure (β := 0) hα
    (by norm_num) 1 0
  rw [canonicalFirstLayerLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (WithLp.measurable_toLp 2 _).aemeasurable).mpr inferInstance

/-- Every `AlphaStableInit` has first-layer neuron weight vectors distributed as
`canonicalFirstLayerLaw α d`. -/
theorem AlphaStableInit.hasLaw_w0_canonical {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℝ} {d m : ℕ} (init : AlphaStableInit P α d m) (i : Fin m) :
    HasLaw (fun ω ↦ (init.W0 ω).w0 i) (canonicalFirstLayerLaw α d) P :=
  init.hasLaw_w0 i

/-- Spectral measure `Γ₁*` of the limiting first-layer NTK component `\tilde H₁*(α)`
(with Erratum #1 corrected leading constant `C_α / C_{α/2}`). -/
def ntkSpectralMeasureOne {d k : ℕ} (α : ℝ) (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    Measure (Matrix (Fin k) (Fin k) ℝ) :=
  ENNReal.ofReal (twoSidedStableTailConst α / twoSidedStableTailConst (α / 2)) •
    ∑ u : Fin k → Bool,
      ENNReal.ofReal
        ((canonicalFirstLayerLaw α d).real (activationRegion X u) *
          ‖ntkPatternOne X u‖ ^ (α / 2)) •
        unitDiracMat (ntkPatternOne X u)

/-- Unapplied definition of `ntkSpectralMeasureOne`. -/
theorem ntkSpectralMeasureOne_def {d k : ℕ} (α : ℝ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    ntkSpectralMeasureOne α X =
      ENNReal.ofReal (twoSidedStableTailConst α / twoSidedStableTailConst (α / 2)) •
        ∑ u : Fin k → Bool,
          ENNReal.ofReal
            ((canonicalFirstLayerLaw α d).real (activationRegion X u) *
              ‖ntkPatternOne X u‖ ^ (α / 2)) •
            unitDiracMat (ntkPatternOne X u) := by
  rfl

/-- `ntkSpectralMeasureOne` expressed via any random variable `w0` having the canonical first-layer
law. -/
theorem ntkSpectralMeasureOne_eq_of_hasLaw {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    {d k : ℕ} (α : ℝ) (X : Fin k → EuclideanSpace ℝ (Fin d))
    {w0 : Ω₀ → EuclideanSpace ℝ (Fin d)} (hw0 : HasLaw w0 (canonicalFirstLayerLaw α d) P₀) :
    ntkSpectralMeasureOne α X =
      ENNReal.ofReal (twoSidedStableTailConst α / twoSidedStableTailConst (α / 2)) •
        ∑ u : Fin k → Bool,
          ENNReal.ofReal
            (P₀.real {ω | w0 ω ∈ activationRegion X u} *
              ‖ntkPatternOne X u‖ ^ (α / 2)) •
            unitDiracMat (ntkPatternOne X u) := by
  rw [ntkSpectralMeasureOne_def]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hreal : P₀.real {ω | w0 ω ∈ activationRegion X u} =
      (canonicalFirstLayerLaw α d).real (activationRegion X u) := by
    change P₀.real (w0 ⁻¹' activationRegion X u) = _
    rw [measureReal_def, measureReal_def, ← hw0.map_eq,
      Measure.map_apply_of_aemeasurable hw0.aemeasurable (measurableSet_activationRegion X u)]
  rw [hreal]

/-- `ntkSpectralMeasureOne` expressed via the first-layer weights `(init.W0 ω).w0 i` of any
`AlphaStableInit`. -/
theorem ntkSpectralMeasureOne_eq_alphaStableInit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℝ} {d k m : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d))
    (init : AlphaStableInit P α d m) (i : Fin m) :
    ntkSpectralMeasureOne α X =
      ENNReal.ofReal (twoSidedStableTailConst α / twoSidedStableTailConst (α / 2)) •
        ∑ u : Fin k → Bool,
          ENNReal.ofReal
            (P.real {ω | (init.W0 ω).w0 i ∈ activationRegion X u} *
              ‖ntkPatternOne X u‖ ^ (α / 2)) •
            unitDiracMat (ntkPatternOne X u) :=
  ntkSpectralMeasureOne_eq_of_hasLaw α X (init.hasLaw_w0_canonical i)

private lemma isAmbientSpectralMeasure_finset_sum {E ι : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (s : Finset ι) (μ : ι → Measure E)
    (hμ : ∀ i ∈ s, IsAmbientSpectralMeasure (μ i)) :
    IsAmbientSpectralMeasure (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty]
    exact isAmbientSpectralMeasure_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hμ a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hμ i (Finset.mem_insert_of_mem hi))

private lemma isAmbientSpectralMeasure_ofReal_smul {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (c : ℝ) {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) :
    IsAmbientSpectralMeasure (ENNReal.ofReal c • Γ) := by
  simpa [ENNReal.ofReal] using hΓ.smul (Real.toNNReal c)

/-- `ntkSpectralMeasureOne α X` is a spectral measure on `Matrix (Fin k) (Fin k) ℝ`. -/
theorem isAmbientSpectralMeasure_ntkSpectralMeasureOne {d k : ℕ} (α : ℝ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    IsAmbientSpectralMeasure (ntkSpectralMeasureOne α X) := by
  rw [ntkSpectralMeasureOne_def]
  refine isAmbientSpectralMeasure_ofReal_smul _
    (isAmbientSpectralMeasure_finset_sum Finset.univ _ fun u _ ↦ ?_)
  exact isAmbientSpectralMeasure_ofReal_smul _ (isAmbientSpectralMeasure_unitDiracMat _)

/-- Spectral measure `Γ₂*` of the limiting second-layer NTK component `\tilde H₂*(α)`
(with Erratum #1b / #2 corrected leading constant `C_α / (2 * C_{α/2})`). -/
def ntkSpectralMeasureTwo {d k : ℕ} (α : ℝ) (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    Measure (Matrix (Fin k) (Fin k) ℝ) :=
  ENNReal.ofReal (twoSidedStableTailConst α / (2 * twoSidedStableTailConst (α / 2))) •
    ∑ i : Fin d,
      (ENNReal.ofReal (‖reluOuterMat X (EuclideanSpace.single i (1 : ℝ))‖ ^ (α / 2)) •
          unitDiracMat (reluOuterMat X (EuclideanSpace.single i (1 : ℝ))) +
        ENNReal.ofReal (‖reluOuterMat X (-EuclideanSpace.single i (1 : ℝ))‖ ^ (α / 2)) •
          unitDiracMat (reluOuterMat X (-EuclideanSpace.single i (1 : ℝ))))

/-- Unapplied definition of `ntkSpectralMeasureTwo`. -/
theorem ntkSpectralMeasureTwo_def {d k : ℕ} (α : ℝ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    ntkSpectralMeasureTwo α X =
      ENNReal.ofReal (twoSidedStableTailConst α / (2 * twoSidedStableTailConst (α / 2))) •
        ∑ i : Fin d,
          (ENNReal.ofReal (‖reluOuterMat X (EuclideanSpace.single i (1 : ℝ))‖ ^ (α / 2)) •
              unitDiracMat (reluOuterMat X (EuclideanSpace.single i (1 : ℝ))) +
            ENNReal.ofReal (‖reluOuterMat X (-EuclideanSpace.single i (1 : ℝ))‖ ^ (α / 2)) •
              unitDiracMat (reluOuterMat X (-EuclideanSpace.single i (1 : ℝ)))) := by
  rfl

/-- `ntkSpectralMeasureTwo α X` is a spectral measure on `Matrix (Fin k) (Fin k) ℝ`. -/
theorem isAmbientSpectralMeasure_ntkSpectralMeasureTwo {d k : ℕ} (α : ℝ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    IsAmbientSpectralMeasure (ntkSpectralMeasureTwo α X) := by
  rw [ntkSpectralMeasureTwo_def]
  refine isAmbientSpectralMeasure_ofReal_smul _
    (isAmbientSpectralMeasure_finset_sum Finset.univ _ fun i _ ↦ ?_)
  exact (isAmbientSpectralMeasure_ofReal_smul _ (isAmbientSpectralMeasure_unitDiracMat _)).add
    (isAmbientSpectralMeasure_ofReal_smul _ (isAmbientSpectralMeasure_unitDiracMat _))

private lemma inner_single_one_left {d : ℕ} (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪EuclideanSpace.single i (1 : ℝ), x⟫_ℝ = x i := by
  simp [EuclideanSpace.inner_single_left]

private lemma reluOuterMat_basis_eq {d k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d))
    {u : Fin k → Bool} {i : Fin d} {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hmem : s • EuclideanSpace.single i (1 : ℝ) ∈ activationRegion X u) :
    reluOuterMat X (s • EuclideanSpace.single i (1 : ℝ)) =
      Matrix.of fun j j' ↦ if u j && u j' then X j i * X j' i else 0 := by
  ext j j'
  simp only [reluOuterMat_apply, real_inner_smul_left, inner_single_one_left, Matrix.of_apply]
  have hj := hmem j
  have hj' := hmem j'
  rw [real_inner_smul_left, inner_single_one_left] at hj hj'
  cases hu : u j <;> cases hu' : u j'
  · have h1 : s * X j i ≤ 0 := by simpa [hu] using hj
    simp [relu_of_nonpos h1]
  · have h1 : s * X j i ≤ 0 := by simpa [hu] using hj
    simp [relu_of_nonpos h1]
  · have h2 : s * X j' i ≤ 0 := by simpa [hu'] using hj'
    simp [relu_of_nonpos h2]
  · have h1 : 0 < s * X j i := by simpa [hu] using hj
    have h2 : 0 < s * X j' i := by simpa [hu'] using hj'
    simp only [Bool.and_self, ↓reduceIte, relu_of_nonneg h1.le, relu_of_nonneg h2.le]
    rcases hs with rfl | rfl <;> ring

private lemma norm_reluOuterMat_basis_eq {d k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d))
    {u : Fin k → Bool} {i : Fin d} {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hmem : s • EuclideanSpace.single i (1 : ℝ) ∈ activationRegion X u) :
    ‖reluOuterMat X (s • EuclideanSpace.single i (1 : ℝ))‖ =
      ∑ j : Fin k, if u j then (X j i) ^ 2 else 0 := by
  rw [norm_reluOuterMat]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, inner_single_one_left]
  have hj := hmem j
  rw [real_inner_smul_left, inner_single_one_left] at hj
  cases hu : u j
  · have h1 : s * X j i ≤ 0 := by simpa [hu] using hj
    simp [relu_of_nonpos h1]
  · have h1 : 0 < s * X j i := by simpa [hu] using hj
    simp only [↓reduceIte, relu_of_nonneg h1.le]
    rcases hs with rfl | rfl <;> ring

/-- Coordinate axes `i : Fin d` such that `e_i ∈ activationRegion X u` or
`-e_i ∈ activationRegion X u`. -/
def activationAxisSet {d k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d))
    (u : Fin k → Bool) : Finset (Fin d) := by
  classical
  exact (Finset.univ : Finset (Fin d)).filter
    (fun i ↦ EuclideanSpace.single i (1 : ℝ) ∈ activationRegion X u ∨
      -EuclideanSpace.single i (1 : ℝ) ∈ activationRegion X u)

/-- Unapplied definition of `activationAxisSet`. -/
theorem activationAxisSet_def {d k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    @activationAxisSet d k X = fun u ↦ by
      classical
      exact (Finset.univ : Finset (Fin d)).filter
        (fun i ↦ EuclideanSpace.single i (1 : ℝ) ∈ activationRegion X u ∨
          -EuclideanSpace.single i (1 : ℝ) ∈ activationRegion X u) := by
  rfl

/-- Membership characterization for `activationAxisSet`. -/
@[simp]
theorem mem_activationAxisSet_iff {d k : ℕ} (X : Fin k → EuclideanSpace ℝ (Fin d))
    (u : Fin k → Bool) (i : Fin d) :
    i ∈ activationAxisSet X u ↔
      EuclideanSpace.single i (1 : ℝ) ∈ activationRegion X u ∨
        -EuclideanSpace.single i (1 : ℝ) ∈ activationRegion X u := by
  classical
  simp [activationAxisSet]

/-- Equivalence between `ntkSpectralMeasureTwo α X` and the activation-region formula
`\eqref{spectral2}` (with the corrected leading constant `C_α / (2 * C_{α/2})`). -/
theorem ntkSpectralMeasureTwo_eq_sum_activationRegion {d k : ℕ} (α : ℝ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    ntkSpectralMeasureTwo α X =
      ENNReal.ofReal (twoSidedStableTailConst α / (2 * twoSidedStableTailConst (α / 2))) •
        ∑ u : Fin k → Bool,
          ∑ i ∈ activationAxisSet X u,
            ENNReal.ofReal ((∑ j : Fin k, if u j then (X j i) ^ 2 else 0) ^ (α / 2)) •
              unitDiracMat (Matrix.of fun j j' ↦ if u j && u j' then X j i * X j' i else 0) := by
  classical
  rw [ntkSpectralMeasureTwo_def]
  simp only [activationAxisSet_def]
  congr 1
  let term : (Fin k → Bool) → Fin d → Measure (Matrix (Fin k) (Fin k) ℝ) := fun u i ↦
    ENNReal.ofReal ((∑ j : Fin k, if u j then (X j i) ^ 2 else 0) ^ (α / 2)) •
      unitDiracMat (Matrix.of fun j j' ↦ if u j && u j' then X j i * X j' i else 0)
  have hzero : ∀ u i,
      EuclideanSpace.single i (1 : ℝ) ∈ activationRegion X u →
      -EuclideanSpace.single i (1 : ℝ) ∈ activationRegion X u →
      term u i = 0 := by
    intro u i hp hn
    have hu_false : ∀ j : Fin k, u j = false := by
      intro j
      by_contra htrue
      have hj : u j = true := Bool.eq_true_of_not_eq_false htrue
      have h1 : 0 < X j i := by simpa [hj, inner_single_one_left] using hp j
      have h2 : 0 < -X j i := by simpa [hj, inner_neg_left, inner_single_one_left] using hn j
      linarith
    have hmat : (Matrix.of fun j j' ↦ if u j && u j' then X j i * X j' i else 0) = 0 := by
      ext j j'
      simp [hu_false j]
    dsimp only [term]
    rw [hmat, unitDiracMat_zero, smul_zero]
  have hpart : ∀ v : EuclideanSpace ℝ (Fin d), ∃! u : Fin k → Bool, v ∈ activationRegion X u := by
    intro v
    have hv : v ∈ ⋃ u, activationRegion X u := by rw [iUnion_activationRegion]; exact Set.mem_univ v
    rcases Set.mem_iUnion.mp hv with ⟨u, hu⟩
    refine ⟨u, hu, fun u' hu' ↦ ?_⟩
    by_contra hne
    exact Set.disjoint_left.mp (disjoint_activationRegion_of_ne X hne) hu' hu
  have hcol : ∀ i : Fin d,
      (ENNReal.ofReal (‖reluOuterMat X (EuclideanSpace.single i (1 : ℝ))‖ ^ (α / 2)) •
          unitDiracMat (reluOuterMat X (EuclideanSpace.single i (1 : ℝ))) +
        ENNReal.ofReal (‖reluOuterMat X (-EuclideanSpace.single i (1 : ℝ))‖ ^ (α / 2)) •
          unitDiracMat (reluOuterMat X (-EuclideanSpace.single i (1 : ℝ)))) =
      ∑ u : Fin k → Bool,
        if EuclideanSpace.single i (1 : ℝ) ∈ activationRegion X u ∨
            -EuclideanSpace.single i (1 : ℝ) ∈ activationRegion X u
        then term u i else 0 := by
    intro i
    obtain ⟨u₁, hu₁, hu₁_uniq⟩ := hpart (EuclideanSpace.single i (1 : ℝ))
    obtain ⟨u₂, hu₂, hu₂_uniq⟩ := hpart (-EuclideanSpace.single i (1 : ℝ))
    have hpos_eq :
        ENNReal.ofReal (‖reluOuterMat X (EuclideanSpace.single i (1 : ℝ))‖ ^ (α / 2)) •
            unitDiracMat (reluOuterMat X (EuclideanSpace.single i (1 : ℝ))) = term u₁ i := by
      have hm := reluOuterMat_basis_eq X (u := u₁) (i := i) (s := 1) (Or.inl rfl)
        (by simpa using hu₁)
      have hn := norm_reluOuterMat_basis_eq X (u := u₁) (i := i) (s := 1) (Or.inl rfl)
        (by simpa using hu₁)
      simp only [one_smul] at hm hn
      dsimp only [term]
      rw [hn, hm]
    have hneg_eq :
        ENNReal.ofReal (‖reluOuterMat X (-EuclideanSpace.single i (1 : ℝ))‖ ^ (α / 2)) •
            unitDiracMat (reluOuterMat X (-EuclideanSpace.single i (1 : ℝ))) = term u₂ i := by
      have hm := reluOuterMat_basis_eq X (u := u₂) (i := i) (s := -1) (Or.inr rfl)
        (by simpa [neg_one_smul] using hu₂)
      have hn := norm_reluOuterMat_basis_eq X (u := u₂) (i := i) (s := -1) (Or.inr rfl)
        (by simpa [neg_one_smul] using hu₂)
      simp only [neg_one_smul] at hm hn
      dsimp only [term]
      rw [hn, hm]
    rw [hpos_eq, hneg_eq]
    by_cases h12 : u₁ = u₂
    · subst h12
      have hz := hzero u₁ i hu₁ hu₂
      rw [hz, add_zero]
      symm
      calc
        (∑ u : Fin k → Bool,
            if EuclideanSpace.single i (1 : ℝ) ∈ activationRegion X u ∨
                -EuclideanSpace.single i (1 : ℝ) ∈ activationRegion X u
            then term u i else 0)
            = if EuclideanSpace.single i (1 : ℝ) ∈ activationRegion X u₁ ∨
                -EuclideanSpace.single i (1 : ℝ) ∈ activationRegion X u₁
              then term u₁ i else 0 := by
              refine Finset.sum_eq_single u₁ (fun u _ hu_ne ↦ ?_)
                fun hmem ↦ (hmem (Finset.mem_univ u₁)).elim
              have hnot1 : EuclideanSpace.single i (1 : ℝ) ∉ activationRegion X u :=
                fun hmem ↦ hu_ne (hu₁_uniq u hmem)
              have hnot2 : -EuclideanSpace.single i (1 : ℝ) ∉ activationRegion X u :=
                fun hmem ↦ hu_ne (hu₂_uniq u hmem)
              simp [hnot1, hnot2]
        _ = term u₁ i := by simp [hu₁]
        _ = 0 := hz
    · have hpair : ∀ u : Fin k → Bool,
          (if EuclideanSpace.single i (1 : ℝ) ∈ activationRegion X u ∨
              -EuclideanSpace.single i (1 : ℝ) ∈ activationRegion X u then term u i else 0) =
          (if u = u₁ then term u₁ i else 0) + (if u = u₂ then term u₂ i else 0) := by
        intro u
        by_cases hA : u = u₁
        · subst hA
          simp [hu₁, h12]
        · by_cases hB : u = u₂
          · subst hB
            simp [hu₂, Ne.symm h12]
          · have hnot1 : EuclideanSpace.single i (1 : ℝ) ∉ activationRegion X u :=
              fun hmem ↦ hA (hu₁_uniq u hmem)
            have hnot2 : -EuclideanSpace.single i (1 : ℝ) ∉ activationRegion X u :=
              fun hmem ↦ hB (hu₂_uniq u hmem)
            simp [hnot1, hnot2, hA, hB]
      simp only [hpair, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hcol]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_filter]

/-- Joint spectral measure of `(rescaledNTKOne, rescaledNTKTwo)` on
`WithLp 2 (Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ)`. -/
def ntkSpectralMeasureJoint {d k : ℕ} (α : ℝ) (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    Measure (WithLp 2 (Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ)) :=
  (ntkSpectralMeasureOne α X).map (fun A ↦ WithLp.toLp 2 (A, (0 : Matrix (Fin k) (Fin k) ℝ))) +
    (ntkSpectralMeasureTwo α X).map (fun B ↦ WithLp.toLp 2 ((0 : Matrix (Fin k) (Fin k) ℝ), B))

/-- Unapplied definition of `ntkSpectralMeasureJoint`. -/
theorem ntkSpectralMeasureJoint_def {d k : ℕ} (α : ℝ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    ntkSpectralMeasureJoint α X =
      (ntkSpectralMeasureOne α X).map
          (fun A ↦ WithLp.toLp 2 (A, (0 : Matrix (Fin k) (Fin k) ℝ))) +
        (ntkSpectralMeasureTwo α X).map
          (fun B ↦ WithLp.toLp 2 ((0 : Matrix (Fin k) (Fin k) ℝ), B)) := by
  rfl

private lemma isAmbientSpectralMeasure_map_isometry {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [MeasurableSpace E] [MeasurableSpace F] [OpensMeasurableSpace F]
    {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) (f : E → F) (hf_meas : Measurable f)
    (hf_norm : ∀ x, ‖f x‖ = ‖x‖) :
    IsAmbientSpectralMeasure (Γ.map f) := by
  have := hΓ.isFiniteMeasure
  refine isAmbientSpectralMeasure_iff.mpr
    ⟨(Measure.isFiniteMeasure_map_iff hf_meas.aemeasurable).mpr inferInstance, ?_⟩
  have hclosed : MeasurableSet (Metric.sphere (0 : F) 1)ᶜ :=
    (Metric.isClosed_sphere (x := (0 : F)) (ε := 1)).measurableSet.compl
  rw [Measure.map_apply hf_meas hclosed]
  have hpre : f ⁻¹' (Metric.sphere (0 : F) 1)ᶜ = (Metric.sphere (0 : E) 1)ᶜ := by
    ext x
    simp [hf_norm x]
  rw [hpre, hΓ.measure_compl_sphere]

/-- `ntkSpectralMeasureJoint α X` is a spectral measure on the L2 product matrix space. -/
theorem isAmbientSpectralMeasure_ntkSpectralMeasureJoint {d k : ℕ} (α : ℝ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    IsAmbientSpectralMeasure (ntkSpectralMeasureJoint α X) := by
  rw [ntkSpectralMeasureJoint_def]
  refine IsAmbientSpectralMeasure.add ?_ ?_
  · refine isAmbientSpectralMeasure_map_isometry
      (isAmbientSpectralMeasure_ntkSpectralMeasureOne α X)
      (fun A ↦ WithLp.toLp 2 (A, (0 : Matrix (Fin k) (Fin k) ℝ))) ?_ fun A ↦ ?_
    · exact (WithLp.measurable_toLp 2 _).comp (measurable_id.prodMk measurable_const)
    · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        WithLp.prod_inner_apply]
      simp only [inner_zero_right, add_zero]
      exact real_inner_self_eq_norm_sq A
  · refine isAmbientSpectralMeasure_map_isometry
      (isAmbientSpectralMeasure_ntkSpectralMeasureTwo α X)
      (fun B ↦ WithLp.toLp 2 ((0 : Matrix (Fin k) (Fin k) ℝ), B)) ?_ fun B ↦ ?_
    · exact (WithLp.measurable_toLp 2 _).comp (measurable_const.prodMk measurable_id)
    · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        WithLp.prod_inner_apply]
      simp only [inner_zero_left, zero_add]
      exact real_inner_self_eq_norm_sq B

end Papers.arxiv_2206_08065
