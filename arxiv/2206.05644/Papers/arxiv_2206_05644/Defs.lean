module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ildebrando Magnani, "Monte Carlo with Soft
   Constraints: the Surface Augmented Sampler", arXiv:2206.05644 (v1),
   https://arxiv.org/abs/2206.05644. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Definitions for the Surface Augmented Sampler

Core definitions for Ildebrando Magnani's *Surface Augmented Sampler* (`arXiv:2206.05644v1`):
constraint surfaces, soft-constraint potential and densities, two-regime augmented measures,
label proposal probabilities, Metropolis-Hastings acceptance ratios, tangent and normal
subspaces, SVD-based normal pseudoinverse transposes, and proposal densities for the Hard, Off,
On, and Soft moves.

## Main declarations

* `Papers.arxiv_2206_05644.constraintSurface`, `offConstraintSet`, `onConstraintSet`:
  the hard constraint manifold $S = \{x \in \mathbb{R}^{d_a} \mid q(x) = 0\}$ and partition
  $\Omega_1 = S^c$, $\Omega_2 = S$.
* `Papers.arxiv_2206_05644.softPotential`, `softDensity`, `jacobianTranspose`,
  `regimeOneDensity`, `regimeTwoDensity`: soft potential $U(x) = \|q(x)\|^2$, transposed
  Jacobian $\nabla q(x)$, and unnormalized regime densities $f_1, f_2$.
* `Papers.arxiv_2206_05644.unnormAugmentedMeasure`, `augmentedNormalizingConst`,
  `augmentedMeasure`: the augmented target measure
  $\rho(dx) \propto f_1(x)\mu_1(dx) + f_2(x)\mu_2(dx)$ and its normalizing constant
  $Z = \int_{\Omega_1} f_1\,\mathrm{d}\mu_1 + \int_{\Omega_2} f_2\,\mathrm{d}\mu_2$.
* `Papers.arxiv_2206_05644.LabelProbs`, `labelWeight`, `labelWeight_nonneg`,
  `labelWeight_le_one`, `labelWeight_sum_eq_one`, `mhAccept`: label proposal probabilities
  $\lambda_{ij}(x)$ and Metropolis-Hastings acceptance probability $a_{ij}(x, y)$.
* `Papers.arxiv_2206_05644.tangentSubspace`, `normalSubspace`, `IsOrthonormalTangentBasis`,
  `normalPseudoinverseFromSVD`: tangent space $\mathcal{T}_x$, normal space $\mathcal{N}_x$,
  orthonormal tangent frames $T_x$, and pseudoinverse transpose $N_x = U \Sigma^{-1} V^T$.
* `Papers.arxiv_2206_05644.hardProposalDensity`, `offNormalDensityCov`,
  `offNormalDensityGram`, `offNormalDensityCoord`, `offTangentDensity`, `offProposalDensity`,
  `onProposalDensity`, `softProposalDensity`: point proposal densities $h_{ij}(x, y)$.

## Source correspondence

* `arXiv:2206.05644v1`, Section 1 (Equations (1.1)–(1.6)), Section 2 (Equations (2.1)–(2.16)),
  and Section 5 (Verifying the Invariant Measure, Equation (5.1)).
-/

public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2206_05644

/-! ### 1. Constraint Surface, Soft Potential, and Augmented Target Measure -/

/-- The hard constraint surface $S = \{x \in \mathbb{R}^{d_a} \mid q(x) = 0\}$
(Equation (1.1)). -/
def constraintSurface {d_a m : ℕ}
    (q : EuclideanSpace ℝ (Fin d_a) → EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin d_a)) :=
  {x | q x = 0}

theorem constraintSurface_def {d_a m : ℕ}
    (q : EuclideanSpace ℝ (Fin d_a) → EuclideanSpace ℝ (Fin m)) :
    constraintSurface q = {x | q x = 0} := by
  rw [constraintSurface]

@[simp]
theorem mem_constraintSurface_iff {d_a m : ℕ}
    (q : EuclideanSpace ℝ (Fin d_a) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d_a)) :
    x ∈ constraintSurface q ↔ q x = 0 := by
  rw [constraintSurface, Set.mem_ofPred_eq]

/-- Regime 1 state set $\Omega_1 = S^c = \mathbb{R}^{d_a} \setminus S$. -/
def offConstraintSet {d_a m : ℕ}
    (q : EuclideanSpace ℝ (Fin d_a) → EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin d_a)) :=
  (constraintSurface q)ᶜ

theorem offConstraintSet_def {d_a m : ℕ}
    (q : EuclideanSpace ℝ (Fin d_a) → EuclideanSpace ℝ (Fin m)) :
    offConstraintSet q = (constraintSurface q)ᶜ := by
  rw [offConstraintSet]

@[simp]
theorem mem_offConstraintSet_iff {d_a m : ℕ}
    (q : EuclideanSpace ℝ (Fin d_a) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d_a)) :
    x ∈ offConstraintSet q ↔ q x ≠ 0 := by
  rw [offConstraintSet, Set.mem_compl_iff, mem_constraintSurface_iff]

/-- Regime 2 state set $\Omega_2 = S$. -/
def onConstraintSet {d_a m : ℕ}
    (q : EuclideanSpace ℝ (Fin d_a) → EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin d_a)) :=
  constraintSurface q

theorem onConstraintSet_def {d_a m : ℕ}
    (q : EuclideanSpace ℝ (Fin d_a) → EuclideanSpace ℝ (Fin m)) :
    onConstraintSet q = constraintSurface q := by
  rw [onConstraintSet]

@[simp]
theorem mem_onConstraintSet_iff {d_a m : ℕ}
    (q : EuclideanSpace ℝ (Fin d_a) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d_a)) :
    x ∈ onConstraintSet q ↔ q x = 0 := by
  rw [onConstraintSet, mem_constraintSurface_iff]

/-- Soft-constraint potential energy $U(x) = \|q(x)\|^2 = \sum_{i=1}^m q_i(x)^2$
(Equation (1.2)). -/
noncomputable def softPotential {d_a m : ℕ}
    (q : EuclideanSpace ℝ (Fin d_a) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d_a)) : ℝ :=
  ‖q x‖ ^ 2

theorem softPotential_def {d_a m : ℕ}
    (q : EuclideanSpace ℝ (Fin d_a) → EuclideanSpace ℝ (Fin m)) :
    softPotential q = fun x ↦ ‖q x‖ ^ 2 := by
  ext x; rw [softPotential]

@[simp]
theorem softPotential_apply {d_a m : ℕ}
    (q : EuclideanSpace ℝ (Fin d_a) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d_a)) :
    softPotential q x = ‖q x‖ ^ 2 := by
  rw [softPotential]

/-- Unnormalized soft Boltzmann weight $\exp(-U(x) / (2\varepsilon^2))$ (Equation (1.2)). -/
noncomputable def softDensity {d_a m : ℕ}
    (q : EuclideanSpace ℝ (Fin d_a) → EuclideanSpace ℝ (Fin m))
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin d_a)) : ℝ :=
  Real.exp (-softPotential q x / (2 * ε ^ 2))

theorem softDensity_def {d_a m : ℕ}
    (q : EuclideanSpace ℝ (Fin d_a) → EuclideanSpace ℝ (Fin m)) (ε : ℝ) :
    softDensity q ε = fun x ↦ Real.exp (-softPotential q x / (2 * ε ^ 2)) := by
  ext x; rw [softDensity]

@[simp]
theorem softDensity_apply {d_a m : ℕ}
    (q : EuclideanSpace ℝ (Fin d_a) → EuclideanSpace ℝ (Fin m))
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin d_a)) :
    softDensity q ε x = Real.exp (-softPotential q x / (2 * ε ^ 2)) := by
  rw [softDensity]

/-- Transposed Jacobian matrix $\nabla q(x) \in \mathbb{R}^{d_a \times m}$ whose columns are the
gradients $\{\nabla q_i(x)\}_{i=1}^m$: entry $(j, i)$ is $\partial_{x_j} q_i(x)$. -/
noncomputable def jacobianTranspose {d_a m : ℕ}
    (q : EuclideanSpace ℝ (Fin d_a) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d_a)) : Matrix (Fin d_a) (Fin m) ℝ :=
  Matrix.of fun j i ↦ (fderiv ℝ q x (EuclideanSpace.single j 1)).ofLp i

theorem jacobianTranspose_def {d_a m : ℕ}
    (q : EuclideanSpace ℝ (Fin d_a) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d_a)) :
    jacobianTranspose q x =
      Matrix.of fun j i ↦ (fderiv ℝ q x (EuclideanSpace.single j 1)).ofLp i := by
  rw [jacobianTranspose]

@[simp]
theorem jacobianTranspose_apply {d_a m : ℕ}
    (q : EuclideanSpace ℝ (Fin d_a) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin d_a)) (j : Fin d_a) (i : Fin m) :
    jacobianTranspose q x j i = (fderiv ℝ q x (EuclideanSpace.single j 1)).ofLp i := by
  rw [jacobianTranspose, Matrix.of_apply]

/-- Off-surface unnormalized density $f_1(x) = k_1 \exp(-U(x) / (2\varepsilon^2))$
(Equation (2.1)). -/
noncomputable def regimeOneDensity {d_a m : ℕ}
    (q : EuclideanSpace ℝ (Fin d_a) → EuclideanSpace ℝ (Fin m))
    (ε k₁ : ℝ) (x : EuclideanSpace ℝ (Fin d_a)) : ℝ :=
  k₁ * softDensity q ε x

theorem regimeOneDensity_def {d_a m : ℕ}
    (q : EuclideanSpace ℝ (Fin d_a) → EuclideanSpace ℝ (Fin m)) (ε k₁ : ℝ) :
    regimeOneDensity q ε k₁ = fun x ↦ k₁ * softDensity q ε x := by
  ext x; rw [regimeOneDensity]

@[simp]
theorem regimeOneDensity_apply {d_a m : ℕ}
    (q : EuclideanSpace ℝ (Fin d_a) → EuclideanSpace ℝ (Fin m))
    (ε k₁ : ℝ) (x : EuclideanSpace ℝ (Fin d_a)) :
    regimeOneDensity q ε k₁ x = k₁ * softDensity q ε x := by
  rw [regimeOneDensity]

/-- On-surface unnormalized density $f_2(x) = k_2 \det(\nabla q(x)^T \nabla q(x))^{-1/2}$
(Equations (1.5) and (2.1)). -/
noncomputable def regimeTwoDensity {d_a m : ℕ}
    (q : EuclideanSpace ℝ (Fin d_a) → EuclideanSpace ℝ (Fin m))
    (k₂ : ℝ) (x : EuclideanSpace ℝ (Fin d_a)) : ℝ :=
  k₂ * (Matrix.det ((jacobianTranspose q x)ᵀ * jacobianTranspose q x)) ^ (-(1 / 2 : ℝ))

theorem regimeTwoDensity_def {d_a m : ℕ}
    (q : EuclideanSpace ℝ (Fin d_a) → EuclideanSpace ℝ (Fin m)) (k₂ : ℝ) :
    regimeTwoDensity q k₂ = fun x ↦
      k₂ * (Matrix.det ((jacobianTranspose q x)ᵀ * jacobianTranspose q x)) ^ (-(1 / 2 : ℝ)) := by
  ext x; rw [regimeTwoDensity]

@[simp]
theorem regimeTwoDensity_apply {d_a m : ℕ}
    (q : EuclideanSpace ℝ (Fin d_a) → EuclideanSpace ℝ (Fin m))
    (k₂ : ℝ) (x : EuclideanSpace ℝ (Fin d_a)) :
    regimeTwoDensity q k₂ x =
      k₂ * (Matrix.det ((jacobianTranspose q x)ᵀ * jacobianTranspose q x)) ^ (-(1 / 2 : ℝ)) := by
  rw [regimeTwoDensity]

/-- Unnormalized two-regime augmented measure $f_1(x)\mu_1(dx) + f_2(x)\mu_2(dx)$ restricted to
$\Omega_1$ and $\Omega_2$ (Equations (2.1) and (5.1)). -/
noncomputable def unnormAugmentedMeasure {Ω : Type*} [MeasurableSpace Ω]
    (Ω₁ Ω₂ : Set Ω) (μ₁ μ₂ : Measure Ω) (f₁ f₂ : Ω → ℝ) : Measure Ω :=
  (μ₁.restrict Ω₁).withDensity (fun x ↦ ENNReal.ofReal (f₁ x)) +
    (μ₂.restrict Ω₂).withDensity (fun x ↦ ENNReal.ofReal (f₂ x))

theorem unnormAugmentedMeasure_def {Ω : Type*} [MeasurableSpace Ω]
    (Ω₁ Ω₂ : Set Ω) (μ₁ μ₂ : Measure Ω) (f₁ f₂ : Ω → ℝ) :
    unnormAugmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ =
      (μ₁.restrict Ω₁).withDensity (fun x ↦ ENNReal.ofReal (f₁ x)) +
        (μ₂.restrict Ω₂).withDensity (fun x ↦ ENNReal.ofReal (f₂ x)) := by
  rw [unnormAugmentedMeasure]

@[simp]
theorem unnormAugmentedMeasure_apply {Ω : Type*} [MeasurableSpace Ω]
    (Ω₁ Ω₂ : Set Ω) (μ₁ μ₂ : Measure Ω) (f₁ f₂ : Ω → ℝ) (A : Set Ω) :
    unnormAugmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ A =
      (μ₁.restrict Ω₁).withDensity (fun x ↦ ENNReal.ofReal (f₁ x)) A +
        (μ₂.restrict Ω₂).withDensity (fun x ↦ ENNReal.ofReal (f₂ x)) A := by
  rw [unnormAugmentedMeasure, add_apply]

/-- Normalized two-regime augmented probability measure
$\rho(dx) = Z^{-1}[f_1(x)\mu_1(dx) + f_2(x)\mu_2(dx)]$ (Equations (2.1) and (5.1)). -/
noncomputable def augmentedMeasure {Ω : Type*} [MeasurableSpace Ω]
    (Ω₁ Ω₂ : Set Ω) (μ₁ μ₂ : Measure Ω) (f₁ f₂ : Ω → ℝ) (Z : ℝ) : Measure Ω :=
  (ENNReal.ofReal Z⁻¹) • unnormAugmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂

theorem augmentedMeasure_def {Ω : Type*} [MeasurableSpace Ω]
    (Ω₁ Ω₂ : Set Ω) (μ₁ μ₂ : Measure Ω) (f₁ f₂ : Ω → ℝ) (Z : ℝ) :
    augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z =
      (ENNReal.ofReal Z⁻¹) • unnormAugmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ := by
  rw [augmentedMeasure]

@[simp]
theorem augmentedMeasure_apply {Ω : Type*} [MeasurableSpace Ω]
    (Ω₁ Ω₂ : Set Ω) (μ₁ μ₂ : Measure Ω) (f₁ f₂ : Ω → ℝ) (Z : ℝ) (A : Set Ω) :
    augmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ Z A =
      ENNReal.ofReal Z⁻¹ * unnormAugmentedMeasure Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ A := by
  rw [augmentedMeasure, smul_apply, smul_eq_mul]

/-- Normalizing constant
$Z = \int_{\Omega_1} f_1(x)\,\mu_1(dx) + \int_{\Omega_2} f_2(x)\,\mu_2(dx)$ of the augmented
target measure (Equation (2.1)). -/
noncomputable def augmentedNormalizingConst {Ω : Type*} [MeasurableSpace Ω]
    (Ω₁ Ω₂ : Set Ω) (μ₁ μ₂ : Measure Ω) (f₁ f₂ : Ω → ℝ) : ℝ :=
  (∫ x in Ω₁, f₁ x ∂μ₁) + ∫ x in Ω₂, f₂ x ∂μ₂

theorem augmentedNormalizingConst_def {Ω : Type*} [MeasurableSpace Ω]
    (Ω₁ Ω₂ : Set Ω) (μ₁ μ₂ : Measure Ω) (f₁ f₂ : Ω → ℝ) :
    augmentedNormalizingConst Ω₁ Ω₂ μ₁ μ₂ f₁ f₂ =
      (∫ x in Ω₁, f₁ x ∂μ₁) + ∫ x in Ω₂, f₂ x ∂μ₂ := by
  rw [augmentedNormalizingConst]

/-! ### 2. Label Proposals and Metropolis-Hastings Acceptance Ratio -/

/-- Row-stochastic $2 \times 2$ label transition probabilities $(\lambda_{ij})_{i,j \in \{1, 2\}}$
for the four move types: Soft (`0, 0`), On (`0, 1`), Off (`1, 0`), Hard (`1, 1`)
(Section 2.1). -/
@[ext]
structure LabelProbs where
  /-- Probability $\lambda_{11}$ of proposing a Soft move from $\Omega_1$. -/
  lam11 : ℝ
  /-- Probability $\lambda_{12}$ of proposing an On move from $\Omega_1$. -/
  lam12 : ℝ
  /-- Probability $\lambda_{21}$ of proposing an Off move from $\Omega_2$. -/
  lam21 : ℝ
  /-- Probability $\lambda_{22}$ of proposing a Hard move from $\Omega_2$. -/
  lam22 : ℝ
  lam11_nonneg : 0 ≤ lam11
  lam12_nonneg : 0 ≤ lam12
  lam21_nonneg : 0 ≤ lam21
  lam22_nonneg : 0 ≤ lam22
  row1_sum : lam11 + lam12 = 1
  row2_sum : lam21 + lam22 = 1

/-- Entry $\lambda_{ij}$ indexed by `Fin 2 × Fin 2` (`0` corresponds to regime `1`, `1` to `2`). -/
def LabelProbs.prob (L : LabelProbs) (i j : Fin 2) : ℝ :=
  if i = 0 then (if j = 0 then L.lam11 else L.lam12)
  else (if j = 0 then L.lam21 else L.lam22)

@[simp] theorem LabelProbs.prob_zero_zero (L : LabelProbs) : L.prob 0 0 = L.lam11 := by
  rw [LabelProbs.prob]; simp

@[simp] theorem LabelProbs.prob_zero_one (L : LabelProbs) : L.prob 0 1 = L.lam12 := by
  rw [LabelProbs.prob]; simp

@[simp] theorem LabelProbs.prob_one_zero (L : LabelProbs) : L.prob 1 0 = L.lam21 := by
  rw [LabelProbs.prob]; simp

@[simp] theorem LabelProbs.prob_one_one (L : LabelProbs) : L.prob 1 1 = L.lam22 := by
  rw [LabelProbs.prob]; simp

theorem LabelProbs.prob_nonneg (L : LabelProbs) (i j : Fin 2) : 0 ≤ L.prob i j := by
  fin_cases i <;> fin_cases j <;> simp [L.lam11_nonneg, L.lam12_nonneg, L.lam21_nonneg,
    L.lam22_nonneg]

/-- State-dependent label proposal probability
$\lambda_{ij}(x) = \lambda_{ij} \mathbf{1}_{\Omega_i}(x)$ (Section 2.1). -/
noncomputable def labelWeight {Ω : Type*} (L : LabelProbs) (Ω₁ Ω₂ : Set Ω)
    (i j : Fin 2) (x : Ω) : ℝ :=
  L.prob i j * (if i = 0 then Ω₁ else Ω₂).indicator 1 x

theorem labelWeight_def {Ω : Type*} (L : LabelProbs) (Ω₁ Ω₂ : Set Ω)
    (i j : Fin 2) :
    labelWeight L Ω₁ Ω₂ i j =
      fun x ↦ L.prob i j * (if i = 0 then Ω₁ else Ω₂).indicator 1 x := by
  ext x; rw [labelWeight]

@[simp]
theorem labelWeight_apply {Ω : Type*} (L : LabelProbs) (Ω₁ Ω₂ : Set Ω)
    (i j : Fin 2) (x : Ω) :
    labelWeight L Ω₁ Ω₂ i j x =
      L.prob i j * (if i = 0 then Ω₁ else Ω₂).indicator 1 x := by
  rw [labelWeight]

/-- Each state-dependent label proposal weight
$\lambda_{ij}(x) = \lambda_{ij} \mathbf{1}_{\Omega_i}(x)$ is nonnegative. -/
theorem labelWeight_nonneg {Ω : Type*} (L : LabelProbs) (Ω₁ Ω₂ : Set Ω)
    (i j : Fin 2) (x : Ω) :
    0 ≤ labelWeight L Ω₁ Ω₂ i j x := by
  rw [labelWeight_apply]
  exact mul_nonneg (L.prob_nonneg i j) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)

/-- Each state-dependent label proposal weight $\lambda_{ij}(x)$ is at most $1$. -/
theorem labelWeight_le_one {Ω : Type*} (L : LabelProbs) (Ω₁ Ω₂ : Set Ω)
    (i j : Fin 2) (x : Ω) :
    labelWeight L Ω₁ Ω₂ i j x ≤ 1 := by
  have h1 : L.prob i j ≤ 1 := by
    fin_cases i <;> fin_cases j <;> simp <;>
      linarith [L.lam11_nonneg, L.lam12_nonneg, L.lam21_nonneg, L.lam22_nonneg,
        L.row1_sum, L.row2_sum]
  rw [labelWeight_apply]
  calc
    L.prob i j * (if i = 0 then Ω₁ else Ω₂).indicator 1 x
      ≤ 1 * 1 := mul_le_mul h1 (Set.indicator_le_self' (fun _ _ ↦ zero_le_one) x)
        (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x) zero_le_one
    _ = 1 := mul_one 1

/-- For disjoint state sets $\Omega_1, \Omega_2$ covering $\Omega$, the state-dependent label
proposal weights $\lambda_{ij}(x) = \lambda_{ij} \mathbf{1}_{\Omega_i}(x)$ sum to $1$ at every
state $x \in \Omega$ (Section 2.1). -/
theorem labelWeight_sum_eq_one {Ω : Type*} (L : LabelProbs) {Ω₁ Ω₂ : Set Ω}
    (h_disj : Disjoint Ω₁ Ω₂) (h_union : Ω₁ ∪ Ω₂ = Set.univ) (x : Ω) :
    ∑ i : Fin 2, ∑ j : Fin 2, labelWeight L Ω₁ Ω₂ i j x = 1 := by
  simp only [Fin.sum_univ_two, labelWeight_apply, LabelProbs.prob_zero_zero,
    LabelProbs.prob_zero_one, LabelProbs.prob_one_zero, LabelProbs.prob_one_one, ↓reduceIte,
    one_ne_zero]
  have hx : x ∈ Ω₁ ∪ Ω₂ := h_union ▸ Set.mem_univ x
  rcases hx with hx₁ | hx₂
  · have hx₂ : x ∉ Ω₂ := Set.disjoint_left.mp h_disj hx₁
    simp [Set.indicator_of_mem hx₁, Set.indicator_of_notMem hx₂, L.row1_sum]
  · have hx₁ : x ∉ Ω₁ := Set.disjoint_right.mp h_disj hx₂
    simp [Set.indicator_of_notMem hx₁, Set.indicator_of_mem hx₂, L.row2_sum]

/-- Metropolis-Hastings acceptance probability
$a_{ij}(x, y) = \min\{1, (f_j(y)\lambda_{ji}(y)h_{ji}(y,x)) / (f_i(x)\lambda_{ij}(x)h_{ij}(x,y))\}$
(Equation (2.2)). -/
noncomputable def mhAccept {Ω : Type*}
    (f : Fin 2 → Ω → ℝ) (w : Fin 2 → Fin 2 → Ω → ℝ)
    (h : Fin 2 → Fin 2 → Ω → Ω → ℝ) (i j : Fin 2) (x y : Ω) : ℝ :=
  min 1 ((f j y * w j i y * h j i y x) / (f i x * w i j x * h i j x y))

theorem mhAccept_def {Ω : Type*}
    (f : Fin 2 → Ω → ℝ) (w : Fin 2 → Fin 2 → Ω → ℝ)
    (h : Fin 2 → Fin 2 → Ω → Ω → ℝ) (i j : Fin 2) (x y : Ω) :
    mhAccept f w h i j x y =
      min 1 ((f j y * w j i y * h j i y x) / (f i x * w i j x * h i j x y)) := by
  rw [mhAccept]

@[simp]
theorem mhAccept_apply {Ω : Type*}
    (f : Fin 2 → Ω → ℝ) (w : Fin 2 → Fin 2 → Ω → ℝ)
    (h : Fin 2 → Fin 2 → Ω → Ω → ℝ) (i j : Fin 2) (x y : Ω) :
    mhAccept f w h i j x y =
      min 1 ((f j y * w j i y * h j i y x) / (f i x * w i j x * h i j x y)) := by
  rw [mhAccept]

/-! ### 3. Tangent and Normal Subspaces and Pseudoinverse Transpose -/

/-- Tangent subspace $\mathcal{T}_x = \ker(\nabla q(x)^T) \subseteq \mathbb{R}^{d_a}$
(Section 2.2). -/
noncomputable def tangentSubspace {d_a m : ℕ}
    (G : Matrix (Fin d_a) (Fin m) ℝ) : Submodule ℝ (EuclideanSpace ℝ (Fin d_a)) :=
  LinearMap.ker
    ((WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap.comp
      (Gᵀ.mulVecLin.comp (WithLp.linearEquiv 2 ℝ (Fin d_a → ℝ)).toLinearMap))

theorem tangentSubspace_def {d_a m : ℕ} (G : Matrix (Fin d_a) (Fin m) ℝ) :
    tangentSubspace G =
      LinearMap.ker
        ((WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap.comp
          (Gᵀ.mulVecLin.comp (WithLp.linearEquiv 2 ℝ (Fin d_a → ℝ)).toLinearMap)) := by
  rw [tangentSubspace]

@[simp]
theorem mem_tangentSubspace_iff {d_a m : ℕ}
    (G : Matrix (Fin d_a) (Fin m) ℝ) (v : EuclideanSpace ℝ (Fin d_a)) :
    v ∈ tangentSubspace G ↔ Gᵀ *ᵥ v.ofLp = 0 := by
  rw [tangentSubspace, LinearMap.mem_ker]
  simp [← Matrix.mulVec_transpose]

/-- Normal subspace $\mathcal{N}_x = \mathcal{T}_x^\perp \subseteq \mathbb{R}^{d_a}$
(Section 2.2). -/
noncomputable def normalSubspace {d_a m : ℕ}
    (G : Matrix (Fin d_a) (Fin m) ℝ) : Submodule ℝ (EuclideanSpace ℝ (Fin d_a)) :=
  (tangentSubspace G)ᗮ

theorem normalSubspace_def {d_a m : ℕ} (G : Matrix (Fin d_a) (Fin m) ℝ) :
    normalSubspace G = (tangentSubspace G)ᗮ := by
  rw [normalSubspace]

/-- Predicate that $T \in \mathbb{R}^{d_a \times d}$ has orthonormal columns spanning the
tangent space $\ker(G^T)$ (Section 2.2). -/
def IsOrthonormalTangentBasis {d_a m d : ℕ}
    (G : Matrix (Fin d_a) (Fin m) ℝ) (T : Matrix (Fin d_a) (Fin d) ℝ) : Prop :=
  Tᵀ * T = 1 ∧ Gᵀ * T = 0

theorem isOrthonormalTangentBasis_def {d_a m d : ℕ}
    (G : Matrix (Fin d_a) (Fin m) ℝ) (T : Matrix (Fin d_a) (Fin d) ℝ) :
    IsOrthonormalTangentBasis G T ↔ Tᵀ * T = 1 ∧ Gᵀ * T = 0 := by
  rw [IsOrthonormalTangentBasis]

@[simp]
theorem isOrthonormalTangentBasis_iff {d_a m d : ℕ}
    (G : Matrix (Fin d_a) (Fin m) ℝ) (T : Matrix (Fin d_a) (Fin d) ℝ) :
    IsOrthonormalTangentBasis G T ↔ Tᵀ * T = 1 ∧ Gᵀ * T = 0 := by
  rw [IsOrthonormalTangentBasis]

/-- Transpose of the Moore-Penrose pseudoinverse
$N_x = U \Sigma^{-1} V^T \in \mathbb{R}^{d_a \times m}$ constructed from a thin SVD
$\nabla q(x) = U \Sigma V^T$ (Section 2.2). -/
noncomputable def normalPseudoinverseFromSVD {d_a m : ℕ}
    (D : Matrix.CompactSVD d_a m m) : Matrix (Fin d_a) (Fin m) ℝ :=
  D.U * Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * D.Vᵀ

theorem normalPseudoinverseFromSVD_def {d_a m : ℕ}
    (D : Matrix.CompactSVD d_a m m) :
    normalPseudoinverseFromSVD D =
      D.U * Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * D.Vᵀ := by
  rw [normalPseudoinverseFromSVD]

@[simp]
theorem normalPseudoinverseFromSVD_apply {d_a m : ℕ}
    (D : Matrix.CompactSVD d_a m m) (j : Fin d_a) (i : Fin m) :
    normalPseudoinverseFromSVD D j i = ∑ k : Fin m, D.U j k * (D.s k)⁻¹ * D.V i k := by
  rw [normalPseudoinverseFromSVD, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]

/-! ### 4. Proposal Densities for Hard, Off, On, and Soft Moves -/

/-- Tangent Gaussian density $p_{\mathrm{hrd}}(v)$ (Equation (2.3)). -/
noncomputable def tangentGaussianDensity (d : ℕ) (σ : ℝ) (vSqNorm : ℝ) : ℝ :=
  ((2 * Real.pi) ^ ((d : ℝ) / 2) * σ ^ d)⁻¹ * Real.exp (-vSqNorm / (2 * σ ^ 2))

theorem tangentGaussianDensity_def (d : ℕ) (σ vSqNorm : ℝ) :
    tangentGaussianDensity d σ vSqNorm =
      ((2 * Real.pi) ^ ((d : ℝ) / 2) * σ ^ d)⁻¹ * Real.exp (-vSqNorm / (2 * σ ^ 2)) := by
  rw [tangentGaussianDensity]

@[simp]
theorem tangentGaussianDensity_apply (d : ℕ) (σ vSqNorm : ℝ) :
    tangentGaussianDensity d σ vSqNorm =
      ((2 * Real.pi) ^ ((d : ℝ) / 2) * σ ^ d)⁻¹ * Real.exp (-vSqNorm / (2 * σ ^ 2)) := by
  rw [tangentGaussianDensity]

/-- Hard-move point proposal density $h_{22}(x, y) = p_{\mathrm{hrd}}(v) \det(T_x^T T_y)$
(Equation (2.5)). -/
noncomputable def hardProposalDensity {d_a d : ℕ}
    (σ_hrd : ℝ) (v : Fin d_a → ℝ) (T_x T_y : Matrix (Fin d_a) (Fin d) ℝ) : ℝ :=
  tangentGaussianDensity d σ_hrd (dotProduct v v) * Matrix.det (T_xᵀ * T_y)

theorem hardProposalDensity_def {d_a d : ℕ}
    (σ_hrd : ℝ) (v : Fin d_a → ℝ) (T_x T_y : Matrix (Fin d_a) (Fin d) ℝ) :
    hardProposalDensity σ_hrd v T_x T_y =
      tangentGaussianDensity d σ_hrd (dotProduct v v) * Matrix.det (T_xᵀ * T_y) := by
  rw [hardProposalDensity]

@[simp]
theorem hardProposalDensity_apply {d_a d : ℕ}
    (σ_hrd : ℝ) (v : Fin d_a → ℝ) (T_x T_y : Matrix (Fin d_a) (Fin d) ℝ) :
    hardProposalDensity σ_hrd v T_x T_y =
      tangentGaussianDensity d σ_hrd (dotProduct v v) * Matrix.det (T_xᵀ * T_y) := by
  rw [hardProposalDensity]

/-- Degenerate normal covariance $C = \sigma_{\mathrm{prp}}^2 N_x N_x^T$ (Equation (2.7)). -/
def offNormalCov {d_a m : ℕ}
    (σ_prp : ℝ) (N_x : Matrix (Fin d_a) (Fin m) ℝ) : Matrix (Fin d_a) (Fin d_a) ℝ :=
  (σ_prp ^ 2) • (N_x * N_xᵀ)

theorem offNormalCov_def {d_a m : ℕ}
    (σ_prp : ℝ) (N_x : Matrix (Fin d_a) (Fin m) ℝ) :
    offNormalCov σ_prp N_x = (σ_prp ^ 2) • (N_x * N_xᵀ) := by
  rw [offNormalCov]

@[simp]
theorem offNormalCov_apply {d_a m : ℕ}
    (σ_prp : ℝ) (N_x : Matrix (Fin d_a) (Fin m) ℝ) (i j : Fin d_a) :
    offNormalCov σ_prp N_x i j = σ_prp ^ 2 * (N_x * N_xᵀ) i j := by
  rw [offNormalCov, Matrix.smul_apply, smul_eq_mul]

/-- Off-move normal density via pseudo-determinant and pseudoinverse (Equation (2.8)). -/
noncomputable def offNormalDensityCov {d_a : ℕ}
    (m : ℕ) (pdetC : ℝ) (Cplus : Matrix (Fin d_a) (Fin d_a) ℝ) (v_n : Fin d_a → ℝ) : ℝ :=
  (Real.sqrt ((2 * Real.pi) ^ m * pdetC))⁻¹ *
    Real.exp (-(1 / 2 : ℝ) * dotProduct v_n (Cplus *ᵥ v_n))

theorem offNormalDensityCov_def {d_a : ℕ}
    (m : ℕ) (pdetC : ℝ) (Cplus : Matrix (Fin d_a) (Fin d_a) ℝ) (v_n : Fin d_a → ℝ) :
    offNormalDensityCov m pdetC Cplus v_n =
      (Real.sqrt ((2 * Real.pi) ^ m * pdetC))⁻¹ *
        Real.exp (-(1 / 2 : ℝ) * dotProduct v_n (Cplus *ᵥ v_n)) := by
  rw [offNormalDensityCov]

@[simp]
theorem offNormalDensityCov_apply {d_a : ℕ}
    (m : ℕ) (pdetC : ℝ) (Cplus : Matrix (Fin d_a) (Fin d_a) ℝ) (v_n : Fin d_a → ℝ) :
    offNormalDensityCov m pdetC Cplus v_n =
      (Real.sqrt ((2 * Real.pi) ^ m * pdetC))⁻¹ *
        Real.exp (-(1 / 2 : ℝ) * dotProduct v_n (Cplus *ᵥ v_n)) := by
  rw [offNormalDensityCov]

/-- Off-move normal density via Gram determinant $\det(\nabla q(x)^T \nabla q(x))^{1/2}$
(Equation (2.9)). -/
noncomputable def offNormalDensityGram {d_a m : ℕ}
    (σ_prp : ℝ) (G : Matrix (Fin d_a) (Fin m) ℝ) (v_n : Fin d_a → ℝ) : ℝ :=
  (Real.sqrt (Matrix.det (Gᵀ * G)) / ((2 * Real.pi) ^ ((m : ℝ) / 2) * σ_prp ^ m)) *
    Real.exp (-dotProduct v_n ((G * Gᵀ) *ᵥ v_n) / (2 * σ_prp ^ 2))

theorem offNormalDensityGram_def {d_a m : ℕ}
    (σ_prp : ℝ) (G : Matrix (Fin d_a) (Fin m) ℝ) (v_n : Fin d_a → ℝ) :
    offNormalDensityGram σ_prp G v_n =
      (Real.sqrt (Matrix.det (Gᵀ * G)) / ((2 * Real.pi) ^ ((m : ℝ) / 2) * σ_prp ^ m)) *
        Real.exp (-dotProduct v_n ((G * Gᵀ) *ᵥ v_n) / (2 * σ_prp ^ 2)) := by
  rw [offNormalDensityGram]

@[simp]
theorem offNormalDensityGram_apply {d_a m : ℕ}
    (σ_prp : ℝ) (G : Matrix (Fin d_a) (Fin m) ℝ) (v_n : Fin d_a → ℝ) :
    offNormalDensityGram σ_prp G v_n =
      (Real.sqrt (Matrix.det (Gᵀ * G)) / ((2 * Real.pi) ^ ((m : ℝ) / 2) * σ_prp ^ m)) *
        Real.exp (-dotProduct v_n ((G * Gᵀ) *ᵥ v_n) / (2 * σ_prp ^ 2)) := by
  rw [offNormalDensityGram]

/-- Off-move normal density in singular-value coordinates $r_n \in \mathbb{R}^m$
(Equation (2.10)). -/
noncomputable def offNormalDensityCoord {m : ℕ}
    (σ_prp : ℝ) (s : Fin m → ℝ) (r_n : Fin m → ℝ) : ℝ :=
  ((∏ i : Fin m, s i) / ((2 * Real.pi) ^ ((m : ℝ) / 2) * σ_prp ^ m)) *
    Real.exp (-dotProduct r_n r_n / (2 * σ_prp ^ 2))

theorem offNormalDensityCoord_def {m : ℕ}
    (σ_prp : ℝ) (s : Fin m → ℝ) (r_n : Fin m → ℝ) :
    offNormalDensityCoord σ_prp s r_n =
      ((∏ i : Fin m, s i) / ((2 * Real.pi) ^ ((m : ℝ) / 2) * σ_prp ^ m)) *
        Real.exp (-dotProduct r_n r_n / (2 * σ_prp ^ 2)) := by
  rw [offNormalDensityCoord]

@[simp]
theorem offNormalDensityCoord_apply {m : ℕ}
    (σ_prp : ℝ) (s : Fin m → ℝ) (r_n : Fin m → ℝ) :
    offNormalDensityCoord σ_prp s r_n =
      ((∏ i : Fin m, s i) / ((2 * Real.pi) ^ ((m : ℝ) / 2) * σ_prp ^ m)) *
        Real.exp (-dotProduct r_n r_n / (2 * σ_prp ^ 2)) := by
  rw [offNormalDensityCoord]

/-- Off-move tangent density $p_{\mathrm{off}}^{\|}(v_t)$ (Equation (2.11)). -/
noncomputable def offTangentDensity {d_a : ℕ}
    (d : ℕ) (σ_tan : ℝ) (v_t : Fin d_a → ℝ) : ℝ :=
  tangentGaussianDensity d σ_tan (dotProduct v_t v_t)

theorem offTangentDensity_def {d_a : ℕ}
    (d : ℕ) (σ_tan : ℝ) (v_t : Fin d_a → ℝ) :
    offTangentDensity d σ_tan v_t = tangentGaussianDensity d σ_tan (dotProduct v_t v_t) := by
  rw [offTangentDensity]

@[simp]
theorem offTangentDensity_apply {d_a : ℕ}
    (d : ℕ) (σ_tan : ℝ) (v_t : Fin d_a → ℝ) :
    offTangentDensity d σ_tan v_t = tangentGaussianDensity d σ_tan (dotProduct v_t v_t) := by
  rw [offTangentDensity]

/-- Combined Off-move point proposal density $h_{21}(x, y) = p_{\mathrm{off}}^\perp(v_n)
p_{\mathrm{off}}^{\|}(v_t)$ (Equation (2.13)). -/
noncomputable def offProposalDensity {d_a m : ℕ}
    (d : ℕ) (σ_prp σ_tan : ℝ) (G : Matrix (Fin d_a) (Fin m) ℝ)
    (v_n v_t : Fin d_a → ℝ) : ℝ :=
  offNormalDensityGram σ_prp G v_n * offTangentDensity d σ_tan v_t

theorem offProposalDensity_def {d_a m : ℕ}
    (d : ℕ) (σ_prp σ_tan : ℝ) (G : Matrix (Fin d_a) (Fin m) ℝ)
    (v_n v_t : Fin d_a → ℝ) :
    offProposalDensity d σ_prp σ_tan G v_n v_t =
      offNormalDensityGram σ_prp G v_n * offTangentDensity d σ_tan v_t := by
  rw [offProposalDensity]

@[simp]
theorem offProposalDensity_apply {d_a m : ℕ}
    (d : ℕ) (σ_prp σ_tan : ℝ) (G : Matrix (Fin d_a) (Fin m) ℝ)
    (v_n v_t : Fin d_a → ℝ) :
    offProposalDensity d σ_prp σ_tan G v_n v_t =
      offNormalDensityGram σ_prp G v_n * offTangentDensity d σ_tan v_t := by
  rw [offProposalDensity]

/-- On-move point proposal density $h_{12}(x, y) = p_{\mathrm{on}}(v) \det(T_{x_s}^T T_y)$
(Equation (2.15)). -/
noncomputable def onProposalDensity {d_a d : ℕ}
    (σ_on : ℝ) (v : Fin d_a → ℝ) (T_xs T_y : Matrix (Fin d_a) (Fin d) ℝ) : ℝ :=
  tangentGaussianDensity d σ_on (dotProduct v v) * Matrix.det (T_xsᵀ * T_y)

theorem onProposalDensity_def {d_a d : ℕ}
    (σ_on : ℝ) (v : Fin d_a → ℝ) (T_xs T_y : Matrix (Fin d_a) (Fin d) ℝ) :
    onProposalDensity σ_on v T_xs T_y =
      tangentGaussianDensity d σ_on (dotProduct v v) * Matrix.det (T_xsᵀ * T_y) := by
  rw [onProposalDensity]

@[simp]
theorem onProposalDensity_apply {d_a d : ℕ}
    (σ_on : ℝ) (v : Fin d_a → ℝ) (T_xs T_y : Matrix (Fin d_a) (Fin d) ℝ) :
    onProposalDensity σ_on v T_xs T_y =
      tangentGaussianDensity d σ_on (dotProduct v v) * Matrix.det (T_xsᵀ * T_y) := by
  rw [onProposalDensity]

/-- Soft-move isotropic ambient Gaussian proposal density $h_{11}(x, y)$ (Equation (2.16)). -/
noncomputable def softProposalDensity {d_a : ℕ}
    (σ_sft : ℝ) (v : Fin d_a → ℝ) : ℝ :=
  tangentGaussianDensity d_a σ_sft (dotProduct v v)

theorem softProposalDensity_def {d_a : ℕ}
    (σ_sft : ℝ) (v : Fin d_a → ℝ) :
    softProposalDensity σ_sft v = tangentGaussianDensity d_a σ_sft (dotProduct v v) := by
  rw [softProposalDensity]

@[simp]
theorem softProposalDensity_apply {d_a : ℕ}
    (σ_sft : ℝ) (v : Fin d_a → ℝ) :
    softProposalDensity σ_sft v = tangentGaussianDensity d_a σ_sft (dotProduct v v) := by
  rw [softProposalDensity]

end Papers.arxiv_2206_05644
