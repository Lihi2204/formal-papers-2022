module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isin M. Balci, Efstathios Bakolas, "Exact
   SDP Formulation for Discrete-Time Covariance Steering with Wasserstein Terminal Cost",
   arXiv:2205.10740, https://arxiv.org/abs/2205.10740. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.GaussianBures
public import PaperLib.Probability.Moments.SecondMomentMatrix
public import TauCeti.Probability.Distributions.Gaussian.Affine

import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Problem Formulation, Gaussian Noise Space, and Causal Policies

Formalizes Section 2 of Balci–Bakolas (`arXiv:2205.10740v1`): the squared quadratic Wasserstein
identity for Gaussians, the discrete-time stochastic linear system
`x_{k+1} = A_k x_k + B_k u_k + w_k`, the canonical Gaussian probability space supporting `x₀`,
independent white-noise disturbances `w_k`, and auxiliary randomization `z_k`, the class `Π₀` of
causal policies (`CausalPolicy`), state/control rollout, and Problem 1's `ℝ≥0∞` and real-valued
objectives.

## Main declarations

- `NoiseIdx`, `CovarianceSteeringProblem`: canonical noise index type and problem data.
- `noiseMean`, `noiseCov`, `noiseMeasure`: canonical joint Gaussian measure for `(x₀, w, z)`.
- `initStateRV`, `disturbanceRV`, `auxNoiseRV`: Gaussian projections and independence/moment API.
- `CausalPolicy`, `IsDeterministicCausal`, `stateSeq`, `controlSeq`: admissible policy class `Π₀`
  and discrete-time rollout.
- `objective`, `realRunningCost`, `realTerminalCost`, `realObjective`, `objective_eq_ofReal`,
  `realRunningCost_eq_sum_moment`, `gaussian_wasserstein_sq_formula`: Problem 1 objective and
  Givens–Shortt bridge.
- `map_affine_noiseMeasure`, `covMatrix_affine_noiseMeasure`, `crossCovMatrix_affine_noiseMeasure`,
  `integral_quadratic_of_memLp`, `integral_quadratic_affine_noiseMeasure`: exact law and
  second-moment lemmas.

## Source correspondence

- `main.tex` (`\label{s:problem-formulation}`, lines 98–156):
  - Eq. `\eqref{eq:Wasserstein-definition}`, `\eqref{eq:Wasserstein-Gaussian}`:
    `gaussian_wasserstein_sq_formula`.
  - Eq. `\eqref{eq:system-dynamics}`: `stateSeq_zero`, `stateSeq_succ`, `controlSeq_eq`.
  - Problem 1:
    `CovarianceSteeringProblem`, `CausalPolicy`, `objective`, `realObjective`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal InnerProductSpace MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2205_10740

/-! ### 1. Problem Data and Canonical Gaussian Noise Space -/

/-- Canonical index type for the joint Gaussian noise space `(x₀, w₀..w_{N-1}, z₀..z_{N-1})`,
supporting the initial state (`ι`), process disturbances (`ι × Fin N`), and auxiliary
randomization (`κ × Fin N`). -/
abbrev NoiseIdx (N : ℕ) (ι κ : Type*) : Type _ :=
  ι ⊕ (ι × Fin N) ⊕ (κ × Fin N)

/-- Discrete-time linear-quadratic covariance steering problem data with Wasserstein terminal cost
on state dimension `ι`, control dimension `κ`, and horizon `N`. Positivity assumptions on
`S₀`, `Sd`, `W`, `R`, and `lam` are stated explicitly in downstream theorems. -/
@[ext]
structure CovarianceSteeringProblem (N : ℕ) (ι κ : Type*) where
  /-- State transition matrices `A_k`. -/
  A : Fin N → Matrix ι ι ℝ
  /-- Control input matrices `B_k`. -/
  B : Fin N → Matrix ι κ ℝ
  /-- Disturbance covariance matrices `W_k`. -/
  W : Fin N → Matrix ι ι ℝ
  /-- Running control cost weight matrices `R_k`. -/
  R : Fin N → Matrix κ κ ℝ
  /-- Initial state mean `μ₀`. -/
  μ₀ : EuclideanSpace ℝ ι
  /-- Initial state covariance `Σ₀`. -/
  S₀ : Matrix ι ι ℝ
  /-- Desired terminal mean `μ_d`. -/
  μd : EuclideanSpace ℝ ι
  /-- Desired terminal covariance `Σ_d`. -/
  Sd : Matrix ι ι ℝ
  /-- Terminal Wasserstein penalty weight `λ`. -/
  lam : ℝ

section NoiseMeanAndRVs

variable {N : ℕ} {ι κ : Type*}

/-- Joint mean vector on `NoiseIdx N ι κ`: `μ₀` on `x₀` and `0` on disturbances and auxiliary
randomization. -/
def noiseMean (μ₀ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ (NoiseIdx N ι κ) :=
  WithLp.toLp 2 (Sum.elim μ₀.ofLp (Sum.elim (fun _ ↦ 0) (fun _ ↦ 0)))

lemma noiseMean_def (μ₀ : EuclideanSpace ℝ ι) :
    noiseMean (N := N) (κ := κ) μ₀ =
      WithLp.toLp 2 (Sum.elim μ₀.ofLp (Sum.elim (fun _ ↦ 0) (fun _ ↦ 0))) := by
  rfl

@[simp]
lemma noiseMean_inl (μ₀ : EuclideanSpace ℝ ι) (i : ι) :
    noiseMean (N := N) (κ := κ) μ₀ (Sum.inl i) = μ₀ i := by
  rfl

@[simp]
lemma noiseMean_inr_inl (μ₀ : EuclideanSpace ℝ ι) (p : ι × Fin N) :
    noiseMean (N := N) (κ := κ) μ₀ (Sum.inr (Sum.inl p)) = 0 := by
  rfl

@[simp]
lemma noiseMean_inr_inr (μ₀ : EuclideanSpace ℝ ι) (q : κ × Fin N) :
    noiseMean (N := N) (κ := κ) μ₀ (Sum.inr (Sum.inr q)) = 0 := by
  rfl

/-- Initial state projection `x₀(ω)` on the canonical noise space. -/
def initStateRV (ω : EuclideanSpace ℝ (NoiseIdx N ι κ)) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ ω (Sum.inl i)

/-- Process disturbance projection `w_k(ω)` at step `k : Fin N`. -/
def disturbanceRV (k : Fin N) (ω : EuclideanSpace ℝ (NoiseIdx N ι κ)) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ ω (Sum.inr (Sum.inl (i, k)))

/-- Auxiliary randomization projection `z_k(ω)` at step `k : Fin N`. -/
def auxNoiseRV (k : Fin N) (ω : EuclideanSpace ℝ (NoiseIdx N ι κ)) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 fun j ↦ ω (Sum.inr (Sum.inr (j, k)))

@[simp]
lemma initStateRV_apply (ω : EuclideanSpace ℝ (NoiseIdx N ι κ)) (i : ι) :
    initStateRV ω i = ω (Sum.inl i) := by
  rfl

@[simp]
lemma disturbanceRV_apply (k : Fin N) (ω : EuclideanSpace ℝ (NoiseIdx N ι κ)) (i : ι) :
    disturbanceRV k ω i = ω (Sum.inr (Sum.inl (i, k))) := by
  rfl

@[simp]
lemma auxNoiseRV_apply (k : Fin N) (ω : EuclideanSpace ℝ (NoiseIdx N ι κ)) (j : κ) :
    auxNoiseRV k ω j = ω (Sum.inr (Sum.inr (j, k))) := by
  rfl

@[fun_prop]
lemma measurable_initStateRV :
    Measurable (initStateRV : EuclideanSpace ℝ (NoiseIdx N ι κ) → EuclideanSpace ℝ ι) :=
  (WithLp.measurable_toLp 2 (ι → ℝ)).comp
    (measurable_pi_iff.mpr fun i ↦
      (measurable_pi_apply (Sum.inl i)).comp (WithLp.measurable_ofLp 2 _))

@[fun_prop]
lemma measurable_disturbanceRV (k : Fin N) :
    Measurable (disturbanceRV k : EuclideanSpace ℝ (NoiseIdx N ι κ) → EuclideanSpace ℝ ι) :=
  (WithLp.measurable_toLp 2 (ι → ℝ)).comp
    (measurable_pi_iff.mpr fun i ↦
      (measurable_pi_apply (Sum.inr (Sum.inl (i, k)))).comp (WithLp.measurable_ofLp 2 _))

@[fun_prop]
lemma measurable_auxNoiseRV (k : Fin N) :
    Measurable (auxNoiseRV k : EuclideanSpace ℝ (NoiseIdx N ι κ) → EuclideanSpace ℝ κ) :=
  (WithLp.measurable_toLp 2 (κ → ℝ)).comp
    (measurable_pi_iff.mpr fun j ↦
      (measurable_pi_apply (Sum.inr (Sum.inr (j, k)))).comp (WithLp.measurable_ofLp 2 _))

end NoiseMeanAndRVs

section NoiseMeasureDefs

variable {N : ℕ} {ι κ : Type*}

/-- Joint block-diagonal covariance matrix on `NoiseIdx N ι κ`: `S₀` for `x₀`,
`blockDiagonal W` for `(w₀, ..., w_{N-1})`, and `1` for auxiliary randomization
`(z₀, ..., z_{N-1})`. -/
def noiseCov [DecidableEq κ]
    (S₀ : Matrix ι ι ℝ) (W : Fin N → Matrix ι ι ℝ) :
    Matrix (NoiseIdx N ι κ) (NoiseIdx N ι κ) ℝ :=
  Matrix.fromBlocks S₀ 0 0 (Matrix.fromBlocks (Matrix.blockDiagonal W) 0 0 (1 : Matrix _ _ ℝ))

lemma noiseCov_def [DecidableEq κ]
    (S₀ : Matrix ι ι ℝ) (W : Fin N → Matrix ι ι ℝ) :
    noiseCov (κ := κ) S₀ W =
      Matrix.fromBlocks S₀ 0 0
        (Matrix.fromBlocks (Matrix.blockDiagonal W) 0 0 (1 : Matrix _ _ ℝ)) := by
  rfl

private lemma posSemidef_blockDiagonal {o m : Type*} [Finite o] [DecidableEq o] [Finite m]
    {M : o → Matrix m m ℝ} (hM : ∀ k, (M k).PosSemidef) :
    (Matrix.blockDiagonal M).PosSemidef := by
  have := Fintype.ofFinite o
  have := Fintype.ofFinite m
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.blockDiagonal_transpose]
    congr 1; funext k; exact (hM k).isHermitian.eq
  · have hsum : star x ⬝ᵥ Matrix.blockDiagonal M *ᵥ x =
        ∑ k : o, (fun i ↦ x (i, k)) ⬝ᵥ M k *ᵥ (fun i ↦ x (i, k)) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.blockDiagonal_apply,
        Fintype.sum_prod_type, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      exact Finset.sum_comm
    rw [hsum]
    exact Finset.sum_nonneg fun k _ ↦ by
      simpa only [star_trivial] using (hM k).dotProduct_mulVec_nonneg (fun i ↦ x (i, k))

private lemma posSemidef_fromBlocks_diag {m n : Type*} [Finite m] [Finite n]
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.fromBlocks A 0 0 B).PosSemidef := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · have hAt : Aᵀ = A := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
    have hBt : Bᵀ = B := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hB.isHermitian.eq
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
    simp only [Matrix.fromBlocks_transpose, Matrix.transpose_zero, hAt, hBt]
  · have hquad : star x ⬝ᵥ Matrix.fromBlocks A 0 0 B *ᵥ x =
        (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) + (x ∘ Sum.inr) ⬝ᵥ (B *ᵥ (x ∘ Sum.inr)) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
        add_zero, zero_add, Function.comp_apply]
    rw [hquad]
    exact add_nonneg
      (by simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg (x ∘ Sum.inl))
      (by simpa only [star_trivial] using hB.dotProduct_mulVec_nonneg (x ∘ Sum.inr))

/-- `noiseCov S₀ W` is positive semidefinite whenever `S₀` and each `W k` are. -/
theorem posSemidef_noiseCov [DecidableEq κ] [Finite ι] [Finite κ]
    {S₀ : Matrix ι ι ℝ} {W : Fin N → Matrix ι ι ℝ}
    (hS₀ : S₀.PosSemidef) (hW : ∀ k, (W k).PosSemidef) :
    (noiseCov (κ := κ) S₀ W).PosSemidef := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  rw [noiseCov_def]
  exact posSemidef_fromBlocks_diag hS₀
    (posSemidef_fromBlocks_diag (posSemidef_blockDiagonal hW) Matrix.PosSemidef.one)

/-- Canonical probability measure on `EuclideanSpace ℝ (NoiseIdx N ι κ)`. -/
def noiseMeasure [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (P : CovarianceSteeringProblem N ι κ) :
    Measure (EuclideanSpace ℝ (NoiseIdx N ι κ)) :=
  multivariateGaussian (noiseMean P.μ₀) (noiseCov P.S₀ P.W)

lemma noiseMeasure_def [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (P : CovarianceSteeringProblem N ι κ) :
    noiseMeasure P = multivariateGaussian (noiseMean P.μ₀) (noiseCov P.S₀ P.W) := by
  rfl

instance instIsProbabilityMeasureNoiseMeasure [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (P : CovarianceSteeringProblem N ι κ) :
    IsProbabilityMeasure (noiseMeasure P) := by
  rw [noiseMeasure_def]; infer_instance

instance instIsGaussianNoiseMeasure [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (P : CovarianceSteeringProblem N ι κ) :
    IsGaussian (noiseMeasure P) := by
  rw [noiseMeasure_def]; infer_instance

/-- Matrix representing the linear projection `initStateRV`. -/
def initStateProjMat [DecidableEq ι] : Matrix ι (NoiseIdx N ι κ) ℝ :=
  Matrix.of fun i idx ↦ match idx with | Sum.inl i' => if i = i' then 1 else 0 | _ => 0

/-- Matrix representing the linear projection `disturbanceRV k`. -/
def disturbanceProjMat [DecidableEq ι] (k : Fin N) : Matrix ι (NoiseIdx N ι κ) ℝ :=
  Matrix.of fun i idx ↦
    match idx with
    | Sum.inr (Sum.inl (i', k')) => if i = i' ∧ k = k' then 1 else 0
    | _ => 0

/-- Matrix representing the linear projection `auxNoiseRV k`. -/
def auxNoiseProjMat [DecidableEq κ] (k : Fin N) : Matrix κ (NoiseIdx N ι κ) ℝ :=
  Matrix.of fun j idx ↦
    match idx with
    | Sum.inr (Sum.inr (j', k')) => if j = j' ∧ k = k' then 1 else 0
    | _ => 0

@[simp]
lemma initStateProjMat_apply [DecidableEq ι] (i : ι) (idx : NoiseIdx N ι κ) :
    initStateProjMat (N := N) (κ := κ) i idx =
      match idx with | Sum.inl i' => if i = i' then 1 else 0 | _ => 0 := by
  rfl

@[simp]
lemma disturbanceProjMat_apply [DecidableEq ι] (k : Fin N) (i : ι) (idx : NoiseIdx N ι κ) :
    disturbanceProjMat (N := N) (ι := ι) (κ := κ) k i idx =
      match idx with
      | Sum.inr (Sum.inl (i', k')) => if i = i' ∧ k = k' then 1 else 0
      | _ => 0 := by
  rfl

@[simp]
lemma auxNoiseProjMat_apply [DecidableEq κ] (k : Fin N) (j : κ) (idx : NoiseIdx N ι κ) :
    auxNoiseProjMat (N := N) (ι := ι) (κ := κ) k j idx =
      match idx with
      | Sum.inr (Sum.inr (j', k')) => if j = j' ∧ k = k' then 1 else 0
      | _ => 0 := by
  rfl

end NoiseMeasureDefs

section ProjMatAPI

variable {N : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma toEuclideanLin_initStateProjMat (ω : EuclideanSpace ℝ (NoiseIdx N ι κ)) :
    (initStateProjMat (N := N) (κ := κ)).toEuclideanLin ω = initStateRV ω := by
  ext i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, initStateProjMat, Matrix.of_apply,
    initStateRV_apply, Fintype.sum_sum_type, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero]

lemma toEuclideanLin_disturbanceProjMat (k : Fin N) (ω : EuclideanSpace ℝ (NoiseIdx N ι κ)) :
    (disturbanceProjMat (N := N) (ι := ι) (κ := κ) k).toEuclideanLin ω = disturbanceRV k ω := by
  ext i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, disturbanceProjMat, Matrix.of_apply,
    disturbanceRV_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, zero_mul,
    Finset.sum_const_zero, zero_add, add_zero]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'; simp [Ne.symm hk']
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun k' _ ↦ ?_
    simp [Ne.symm hi']
  · intro hi; exact (hi (Finset.mem_univ i)).elim

lemma toEuclideanLin_auxNoiseProjMat (k : Fin N) (ω : EuclideanSpace ℝ (NoiseIdx N ι κ)) :
    (auxNoiseProjMat (N := N) (ι := ι) (κ := κ) k).toEuclideanLin ω = auxNoiseRV k ω := by
  ext j
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, auxNoiseProjMat, Matrix.of_apply,
    auxNoiseRV_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, zero_mul,
    Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'; simp [Ne.symm hk']
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  · intro j' _ hj'
    refine Finset.sum_eq_zero fun k' _ ↦ ?_
    simp [Ne.symm hj']
  · intro hj; exact (hj (Finset.mem_univ j)).elim

lemma toEuclideanLin_initStateProjMat_noiseMean (μ₀ : EuclideanSpace ℝ ι) :
    (initStateProjMat (N := N) (κ := κ)).toEuclideanLin (noiseMean μ₀) = μ₀ := by
  rw [toEuclideanLin_initStateProjMat]; ext i; simp

lemma toEuclideanLin_disturbanceProjMat_noiseMean (k : Fin N) (μ₀ : EuclideanSpace ℝ ι) :
    (disturbanceProjMat (N := N) (ι := ι) (κ := κ) k).toEuclideanLin (noiseMean μ₀) = 0 := by
  rw [toEuclideanLin_disturbanceProjMat]; ext i; simp

lemma toEuclideanLin_auxNoiseProjMat_noiseMean (k : Fin N) (μ₀ : EuclideanSpace ℝ ι) :
    (auxNoiseProjMat (N := N) (ι := ι) (κ := κ) k).toEuclideanLin (noiseMean μ₀) = 0 := by
  rw [toEuclideanLin_auxNoiseProjMat]; ext j; simp

private lemma initStateProjMat_mul_noiseCov_mul_transpose
    (S₀ : Matrix ι ι ℝ) (W : Fin N → Matrix ι ι ℝ) :
    (initStateProjMat (N := N) (κ := κ)) * noiseCov S₀ W *
        (initStateProjMat (N := N) (κ := κ))ᵀ = S₀ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, initStateProjMat, Matrix.of_apply,
    noiseCov_def, Fintype.sum_sum_type, mul_ite, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_const_zero, add_zero, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.zero_apply]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_one]

private lemma disturbanceProjMat_mul_noiseCov_mul_transpose
    (S₀ : Matrix ι ι ℝ) (W : Fin N → Matrix ι ι ℝ) (k l : Fin N) :
    (disturbanceProjMat (N := N) (ι := ι) (κ := κ) k) * noiseCov S₀ W *
        (disturbanceProjMat (N := N) (ι := ι) (κ := κ) l)ᵀ =
      if k = l then W k else 0 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, disturbanceProjMat, Matrix.of_apply,
    noiseCov_def, Fintype.sum_sum_type, Fintype.sum_prod_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply, Matrix.blockDiagonal_apply, mul_zero, zero_mul, Finset.sum_const_zero,
    zero_add, add_zero]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single l]
    · simp only [true_and, ↓reduceIte, mul_one]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single k]
        · simp only [true_and, ↓reduceIte, one_mul]
          by_cases hkl : k = l <;> simp [hkl]
        · intro k' _ hk'; simp [Ne.symm hk']
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      · intro i' _ hi'; refine Finset.sum_eq_zero fun k' _ ↦ ?_; simp [Ne.symm hi']
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · intro l' _ hl'; simp [Ne.symm hl']
    · intro hl; exact (hl (Finset.mem_univ l)).elim
  · intro j' _ hj'; refine Finset.sum_eq_zero fun l' _ ↦ ?_; simp [Ne.symm hj']
  · intro hj; exact (hj (Finset.mem_univ j)).elim

omit [DecidableEq ι] in
private lemma auxNoiseProjMat_mul_noiseCov_mul_transpose
    (S₀ : Matrix ι ι ℝ) (W : Fin N → Matrix ι ι ℝ) (k l : Fin N) :
    (auxNoiseProjMat (N := N) (ι := ι) (κ := κ) k) * noiseCov S₀ W *
        (auxNoiseProjMat (N := N) (ι := ι) (κ := κ) l)ᵀ =
      if k = l then (1 : Matrix κ κ ℝ) else 0 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, auxNoiseProjMat, Matrix.of_apply,
    noiseCov_def, Fintype.sum_sum_type, Fintype.sum_prod_type, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply, mul_zero, zero_mul,
    Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single l]
    · simp only [true_and, ↓reduceIte, mul_one]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single k]
        · simp only [true_and, ↓reduceIte, one_mul]
          by_cases hkl : k = l <;> simp [hkl, Matrix.one_apply]
        · intro k' _ hk'; simp [Ne.symm hk']
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      · intro i' _ hi'; refine Finset.sum_eq_zero fun k' _ ↦ ?_; simp [Ne.symm hi']
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · intro l' _ hl'; simp [Ne.symm hl']
    · intro hl; exact (hl (Finset.mem_univ l)).elim
  · intro j' _ hj'; refine Finset.sum_eq_zero fun l' _ ↦ ?_; simp [Ne.symm hj']
  · intro hj; exact (hj (Finset.mem_univ j)).elim

private lemma initStateProjMat_mul_noiseCov_mul_disturbanceProjMat_transpose
    (S₀ : Matrix ι ι ℝ) (W : Fin N → Matrix ι ι ℝ) (k : Fin N) :
    (initStateProjMat (N := N) (κ := κ)) * noiseCov S₀ W *
        (disturbanceProjMat (N := N) (ι := ι) (κ := κ) k)ᵀ = (0 : Matrix ι ι ℝ) := by
  ext i j
  simp [Matrix.mul_apply, initStateProjMat, disturbanceProjMat, noiseCov_def]

private lemma initStateProjMat_mul_noiseCov_mul_auxNoiseProjMat_transpose
    (S₀ : Matrix ι ι ℝ) (W : Fin N → Matrix ι ι ℝ) (k : Fin N) :
    (initStateProjMat (N := N) (κ := κ)) * noiseCov S₀ W *
        (auxNoiseProjMat (N := N) (ι := ι) (κ := κ) k)ᵀ = (0 : Matrix ι κ ℝ) := by
  ext i j
  simp [Matrix.mul_apply, initStateProjMat, auxNoiseProjMat, noiseCov_def]

private lemma disturbanceProjMat_mul_noiseCov_mul_auxNoiseProjMat_transpose
    (S₀ : Matrix ι ι ℝ) (W : Fin N → Matrix ι ι ℝ) (k l : Fin N) :
    (disturbanceProjMat (N := N) (ι := ι) (κ := κ) k) * noiseCov S₀ W *
        (auxNoiseProjMat (N := N) (ι := ι) (κ := κ) l)ᵀ = (0 : Matrix ι κ ℝ) := by
  ext i j
  simp [Matrix.mul_apply, disturbanceProjMat, auxNoiseProjMat, noiseCov_def]

end ProjMatAPI

/-! ### 2. Gaussian Affine Map Moment & Law API -/

section AffineMoments

variable {N : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Pushforward of `noiseMeasure P` under an affine map `ω ↦ M ω + c` is multivariate Gaussian. -/
theorem map_affine_noiseMeasure {α : Type*} [Fintype α] [DecidableEq α]
    (P : CovarianceSteeringProblem N ι κ) (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef)
    (M : Matrix α (NoiseIdx N ι κ) ℝ) (c : EuclideanSpace ℝ α) :
    (noiseMeasure P).map (fun ω ↦ M.toEuclideanLin ω + c) =
      multivariateGaussian (M.toEuclideanLin (noiseMean P.μ₀) + c)
        (M * noiseCov P.S₀ P.W * Mᵀ) := by
  rw [noiseMeasure_def]
  exact TauCeti.Probability.map_affine_multivariateGaussian (noiseMean P.μ₀)
    (posSemidef_noiseCov hS₀ hW) M c

/-- Every affine map of `noiseMeasure P` is `MemLp 2`. -/
theorem memLp_affine_noiseMeasure {α : Type*} [Fintype α]
    (P : CovarianceSteeringProblem N ι κ)
    (M : Matrix α (NoiseIdx N ι κ) ℝ) (c : EuclideanSpace ℝ α) :
    MemLp (fun ω ↦ M.toEuclideanLin ω + c) 2 (noiseMeasure P) := by
  classical
  have hc : MemLp (fun _ : EuclideanSpace ℝ (NoiseIdx N ι κ) ↦ c) 2 (noiseMeasure P) :=
    memLp_const c
  have hl : MemLp (fun ω ↦ M.toEuclideanLin ω) 2 (noiseMeasure P) := by
    have h := M.toEuclideanLin.toContinuousLinearMap.comp_memLp'
      (IsGaussian.memLp_two_id (μ := noiseMeasure P))
    simpa only [Function.comp_def, ContinuousLinearMap.coe_coe,
      LinearMap.coe_toContinuousLinearMap', id_eq] using h
  exact hl.add hc

/-- Mean of an affine map on the canonical noise space. -/
theorem integral_affine_noiseMeasure {α : Type*} [Fintype α]
    (P : CovarianceSteeringProblem N ι κ) (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef)
    (M : Matrix α (NoiseIdx N ι κ) ℝ) (c : EuclideanSpace ℝ α) :
    ∫ ω, M.toEuclideanLin ω + c ∂(noiseMeasure P) =
      M.toEuclideanLin (noiseMean P.μ₀) + c := by
  classical
  have hm : AEMeasurable (fun ω ↦ M.toEuclideanLin ω + c) (noiseMeasure P) := by fun_prop
  have hlaw : HasLaw (fun ω ↦ M.toEuclideanLin ω + c)
      (multivariateGaussian (M.toEuclideanLin (noiseMean P.μ₀) + c)
        (M * noiseCov P.S₀ P.W * Mᵀ))
      (noiseMeasure P) :=
    ⟨hm, map_affine_noiseMeasure P hS₀ hW M c⟩
  exact TauCeti.Probability.integral_of_hasLaw_multivariateGaussian hlaw

/-- Covariance matrix of an affine map on the canonical noise space. -/
theorem covMatrix_affine_noiseMeasure {α : Type*} [Finite α]
    (P : CovarianceSteeringProblem N ι κ) (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef)
    (M : Matrix α (NoiseIdx N ι κ) ℝ) (c : EuclideanSpace ℝ α) :
    TauCeti.covMatrix ((noiseMeasure P).map (fun ω ↦ M.toEuclideanLin ω + c)) =
      M * noiseCov P.S₀ P.W * Mᵀ := by
  have := Fintype.ofFinite α
  classical
  rw [map_affine_noiseMeasure P hS₀ hW M c, TauCeti.Probability.covMatrix_multivariateGaussian]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_noiseCov hS₀ hW).mul_mul_conjTranspose_same M

/-- Cross-covariance matrix of two affine maps on the canonical noise space. -/
theorem crossCovMatrix_affine_noiseMeasure {α β : Type*}
    [Finite α] [Finite β]
    (P : CovarianceSteeringProblem N ι κ) (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef)
    (M₁ : Matrix α (NoiseIdx N ι κ) ℝ) (c₁ : EuclideanSpace ℝ α)
    (M₂ : Matrix β (NoiseIdx N ι κ) ℝ) (c₂ : EuclideanSpace ℝ β) :
    crossCovMatrix (noiseMeasure P)
        (fun ω ↦ M₁.toEuclideanLin ω + c₁) (fun ω ↦ M₂.toEuclideanLin ω + c₂) =
      M₁ * noiseCov P.S₀ P.W * M₂ᵀ := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  classical
  ext i j
  rw [crossCovMatrix_apply]
  have hf1 : (fun ω ↦ (M₁.toEuclideanLin ω + c₁) i) =
      (fun ω ↦ ⟪EuclideanSpace.basisFun α ℝ i, M₁.toEuclideanLin ω⟫_ℝ + c₁ i) := by
    funext ω; simp [PiLp.inner_apply, EuclideanSpace.basisFun_apply]
  have hf2 : (fun ω ↦ (M₂.toEuclideanLin ω + c₂) j) =
      (fun ω ↦ ⟪EuclideanSpace.basisFun β ℝ j, M₂.toEuclideanLin ω⟫_ℝ + c₂ j) := by
    funext ω; simp [PiLp.inner_apply, EuclideanSpace.basisFun_apply]
  have hm1 : Integrable (fun ω ↦ M₁.toEuclideanLin ω) (noiseMeasure P) := by
    simpa only [add_zero] using (memLp_affine_noiseMeasure P M₁ 0).integrable one_le_two
  have hm2 : Integrable (fun ω ↦ M₂.toEuclideanLin ω) (noiseMeasure P) := by
    simpa only [add_zero] using (memLp_affine_noiseMeasure P M₂ 0).integrable one_le_two
  have hi1 : Integrable (fun ω ↦ ⟪EuclideanSpace.basisFun α ℝ i, M₁.toEuclideanLin ω⟫_ℝ)
      (noiseMeasure P) :=
    (innerSL ℝ (EuclideanSpace.basisFun α ℝ i)).integrable_comp hm1
  have hi2 : Integrable (fun ω ↦ ⟪EuclideanSpace.basisFun β ℝ j, M₂.toEuclideanLin ω⟫_ℝ)
      (noiseMeasure P) :=
    (innerSL ℝ (EuclideanSpace.basisFun β ℝ j)).integrable_comp hm2
  rw [hf1, hf2, covariance_add_const_left hi1, covariance_add_const_right hi2, noiseMeasure_def]
  rw [TauCeti.Probability.covariance_inner_matrix_multivariateGaussian
    (noiseMean P.μ₀) (posSemidef_noiseCov hS₀ hW) M₁ M₂]
  simp [EuclideanSpace.basisFun_apply, Matrix.mulVec_single, dotProduct]

/-- Expected quadratic form `E[⟪X, R X⟫]` for any square-integrable random vector `X` on a
probability space expressed in terms of its mean and covariance matrix. -/
theorem integral_quadratic_of_memLp {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype α] [DecidableEq α]
    {X : Ω → EuclideanSpace ℝ α} (hX : MemLp X 2 μ) (R : Matrix α α ℝ) :
    ∫ ω, ⟪X ω, R.toEuclideanLin (X ω)⟫_ℝ ∂μ =
      ⟪∫ ω, X ω ∂μ, R.toEuclideanLin (∫ ω, X ω ∂μ)⟫_ℝ +
        (R * TauCeti.covMatrix (μ.map X)).trace := by
  let m := ∫ ω, X ω ∂μ
  have hid := integral_inner_toEuclideanLin_eq_trace_crossSecondMoment hX hX 1 R
  have h1 : ∀ ω, (1 : Matrix α α ℝ).toEuclideanLin (X ω) = X ω := fun ω ↦ by simp
  simp_rw [h1, Matrix.transpose_one, Matrix.one_mul,
    ← secondMomentMatrix_eq_crossSecondMomentMatrix_self,
    secondMomentMatrix_eq_covMatrix_add_outer hX, Matrix.mul_add, Matrix.trace_add] at hid
  rw [hid]
  have hout : (R * Matrix.vecMulVec m.ofLp m.ofLp).trace = ⟪m, R.toEuclideanLin m⟫_ℝ := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hout]; ring

/-- Expected quadratic form `E[⟪X, R X⟫]` for an affine Gaussian vector `X = M ω + c`. -/
theorem integral_quadratic_affine_noiseMeasure {α : Type*} [Fintype α] [DecidableEq α]
    (P : CovarianceSteeringProblem N ι κ) (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef)
    (M : Matrix α (NoiseIdx N ι κ) ℝ) (c : EuclideanSpace ℝ α) (R : Matrix α α ℝ) :
    ∫ ω, ⟪M.toEuclideanLin ω + c, R.toEuclideanLin (M.toEuclideanLin ω + c)⟫_ℝ
        ∂(noiseMeasure P) =
      ⟪M.toEuclideanLin (noiseMean P.μ₀) + c,
          R.toEuclideanLin (M.toEuclideanLin (noiseMean P.μ₀) + c)⟫_ℝ +
        (R * (M * noiseCov P.S₀ P.W * Mᵀ)).trace := by
  rw [integral_quadratic_of_memLp (memLp_affine_noiseMeasure P M c) R,
    integral_affine_noiseMeasure P hS₀ hW M c,
    covMatrix_affine_noiseMeasure P hS₀ hW M c]

end AffineMoments

section NoiseLaws

variable {N : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Marginal law of the initial state `x₀` under `noiseMeasure P`. -/
theorem map_initStateRV_noiseMeasure (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef) :
    (noiseMeasure P).map initStateRV = multivariateGaussian P.μ₀ P.S₀ := by
  have hfun : (initStateRV : EuclideanSpace ℝ (NoiseIdx N ι κ) → EuclideanSpace ℝ ι) =
      fun ω ↦ (initStateProjMat (N := N) (κ := κ)).toEuclideanLin ω + 0 := by
    funext ω; rw [add_zero, toEuclideanLin_initStateProjMat]
  rw [hfun, map_affine_noiseMeasure P hS₀ hW, add_zero,
    toEuclideanLin_initStateProjMat_noiseMean, initStateProjMat_mul_noiseCov_mul_transpose]

/-- Marginal law of disturbance `w_k` under `noiseMeasure P`. -/
theorem map_disturbanceRV_noiseMeasure (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef) (k : Fin N) :
    (noiseMeasure P).map (disturbanceRV k) = multivariateGaussian 0 (P.W k) := by
  have hfun : (disturbanceRV k : EuclideanSpace ℝ (NoiseIdx N ι κ) → EuclideanSpace ℝ ι) =
      fun ω ↦ (disturbanceProjMat (N := N) (ι := ι) (κ := κ) k).toEuclideanLin ω + 0 := by
    funext ω; rw [add_zero, toEuclideanLin_disturbanceProjMat]
  rw [hfun, map_affine_noiseMeasure P hS₀ hW, add_zero,
    toEuclideanLin_disturbanceProjMat_noiseMean, disturbanceProjMat_mul_noiseCov_mul_transpose]
  simp

/-- Marginal law of auxiliary randomization `z_k` under `noiseMeasure P`. -/
theorem map_auxNoiseRV_noiseMeasure (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef) (k : Fin N) :
    (noiseMeasure P).map (auxNoiseRV k) = multivariateGaussian 0 1 := by
  have hfun : (auxNoiseRV k : EuclideanSpace ℝ (NoiseIdx N ι κ) → EuclideanSpace ℝ κ) =
      fun ω ↦ (auxNoiseProjMat (N := N) (ι := ι) (κ := κ) k).toEuclideanLin ω + 0 := by
    funext ω; rw [add_zero, toEuclideanLin_auxNoiseProjMat]
  rw [hfun, map_affine_noiseMeasure P hS₀ hW, add_zero,
    toEuclideanLin_auxNoiseProjMat_noiseMean, auxNoiseProjMat_mul_noiseCov_mul_transpose]
  simp

theorem integral_initStateRV (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef) :
    ∫ ω, initStateRV ω ∂(noiseMeasure P) = P.μ₀ := by
  have hlaw : HasLaw initStateRV (multivariateGaussian P.μ₀ P.S₀) (noiseMeasure P) :=
    ⟨measurable_initStateRV.aemeasurable, map_initStateRV_noiseMeasure P hS₀ hW⟩
  exact TauCeti.Probability.integral_of_hasLaw_multivariateGaussian hlaw

theorem integral_disturbanceRV (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef) (k : Fin N) :
    ∫ ω, disturbanceRV k ω ∂(noiseMeasure P) = 0 := by
  have hlaw : HasLaw (disturbanceRV k) (multivariateGaussian 0 (P.W k)) (noiseMeasure P) :=
    ⟨(measurable_disturbanceRV k).aemeasurable, map_disturbanceRV_noiseMeasure P hS₀ hW k⟩
  exact TauCeti.Probability.integral_of_hasLaw_multivariateGaussian hlaw

theorem integral_auxNoiseRV (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef) (k : Fin N) :
    ∫ ω, auxNoiseRV k ω ∂(noiseMeasure P) = 0 := by
  have hlaw : HasLaw (auxNoiseRV k) (multivariateGaussian 0 1) (noiseMeasure P) :=
    ⟨(measurable_auxNoiseRV k).aemeasurable, map_auxNoiseRV_noiseMeasure P hS₀ hW k⟩
  exact TauCeti.Probability.integral_of_hasLaw_multivariateGaussian hlaw

theorem crossCovMatrix_initState_disturbance (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef) (k : Fin N) :
    crossCovMatrix (noiseMeasure P) initStateRV (disturbanceRV k) = 0 := by
  have h1 : (initStateRV : EuclideanSpace ℝ (NoiseIdx N ι κ) → EuclideanSpace ℝ ι) =
      fun ω ↦ (initStateProjMat (N := N) (κ := κ)).toEuclideanLin ω + 0 := by
    funext ω; rw [add_zero, toEuclideanLin_initStateProjMat]
  have h2 : (disturbanceRV k : EuclideanSpace ℝ (NoiseIdx N ι κ) → EuclideanSpace ℝ ι) =
      fun ω ↦ (disturbanceProjMat (N := N) (ι := ι) (κ := κ) k).toEuclideanLin ω + 0 := by
    funext ω; rw [add_zero, toEuclideanLin_disturbanceProjMat]
  rw [h1, h2, crossCovMatrix_affine_noiseMeasure P hS₀ hW,
    initStateProjMat_mul_noiseCov_mul_disturbanceProjMat_transpose]

theorem crossCovMatrix_disturbance_disturbance (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef) (k l : Fin N) :
    crossCovMatrix (noiseMeasure P) (disturbanceRV k) (disturbanceRV l) =
      if k = l then P.W k else 0 := by
  have h1 : (disturbanceRV k : EuclideanSpace ℝ (NoiseIdx N ι κ) → EuclideanSpace ℝ ι) =
      fun ω ↦ (disturbanceProjMat (N := N) (ι := ι) (κ := κ) k).toEuclideanLin ω + 0 := by
    funext ω; rw [add_zero, toEuclideanLin_disturbanceProjMat]
  have h2 : (disturbanceRV l : EuclideanSpace ℝ (NoiseIdx N ι κ) → EuclideanSpace ℝ ι) =
      fun ω ↦ (disturbanceProjMat (N := N) (ι := ι) (κ := κ) l).toEuclideanLin ω + 0 := by
    funext ω; rw [add_zero, toEuclideanLin_disturbanceProjMat]
  rw [h1, h2, crossCovMatrix_affine_noiseMeasure P hS₀ hW,
    disturbanceProjMat_mul_noiseCov_mul_transpose]

theorem crossCovMatrix_initState_auxNoise (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef) (k : Fin N) :
    crossCovMatrix (noiseMeasure P) initStateRV (auxNoiseRV k) = 0 := by
  have h1 : (initStateRV : EuclideanSpace ℝ (NoiseIdx N ι κ) → EuclideanSpace ℝ ι) =
      fun ω ↦ (initStateProjMat (N := N) (κ := κ)).toEuclideanLin ω + 0 := by
    funext ω; rw [add_zero, toEuclideanLin_initStateProjMat]
  have h2 : (auxNoiseRV k : EuclideanSpace ℝ (NoiseIdx N ι κ) → EuclideanSpace ℝ κ) =
      fun ω ↦ (auxNoiseProjMat (N := N) (ι := ι) (κ := κ) k).toEuclideanLin ω + 0 := by
    funext ω; rw [add_zero, toEuclideanLin_auxNoiseProjMat]
  rw [h1, h2, crossCovMatrix_affine_noiseMeasure P hS₀ hW,
    initStateProjMat_mul_noiseCov_mul_auxNoiseProjMat_transpose]

theorem crossCovMatrix_disturbance_auxNoise (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosSemidef) (hW : ∀ k, (P.W k).PosSemidef) (k l : Fin N) :
    crossCovMatrix (noiseMeasure P) (disturbanceRV k) (auxNoiseRV l) = 0 := by
  have h1 : (disturbanceRV k : EuclideanSpace ℝ (NoiseIdx N ι κ) → EuclideanSpace ℝ ι) =
      fun ω ↦ (disturbanceProjMat (N := N) (ι := ι) (κ := κ) k).toEuclideanLin ω + 0 := by
    funext ω; rw [add_zero, toEuclideanLin_disturbanceProjMat]
  have h2 : (auxNoiseRV l : EuclideanSpace ℝ (NoiseIdx N ι κ) → EuclideanSpace ℝ κ) =
      fun ω ↦ (auxNoiseProjMat (N := N) (ι := ι) (κ := κ) l).toEuclideanLin ω + 0 := by
    funext ω; rw [add_zero, toEuclideanLin_auxNoiseProjMat]
  rw [h1, h2, crossCovMatrix_affine_noiseMeasure P hS₀ hW,
    disturbanceProjMat_mul_noiseCov_mul_auxNoiseProjMat_transpose]

end NoiseLaws

/-! ### 3. Causal Policies (`Π₀`), State/Control Rollout, and Problem 1 Objective -/

section CausalPolicies

/-- Space `Π₀` of admissible causal control policies `{m_0(X^0, z^0), ..., m_{N-1}(X^{N-1},
z^{N-1})}`. Deterministic state-history policies depend only on the state sequence `X^k`, while
randomized state-feedback policies also use the independent auxiliary Gaussian sequence `z^k`. -/
@[ext]
structure CausalPolicy (N : ℕ) (ι κ : Type*) where
  /-- Measurable causal control law at step `k : Fin N`. -/
  law : ∀ k : Fin N,
    (Fin (k + 1) → EuclideanSpace ℝ ι) → (Fin (k + 1) → EuclideanSpace ℝ κ) →
      EuclideanSpace ℝ κ
  /-- Joint measurability of `law k` in state history and auxiliary randomization. -/
  measurable_law : ∀ k : Fin N,
    Measurable (fun p : (Fin (k + 1) → EuclideanSpace ℝ ι) ×
        (Fin (k + 1) → EuclideanSpace ℝ κ) ↦ law k p.1 p.2)

/-- Predicate characterizing deterministic causal policies depending solely on state history
`X^k`. -/
def IsDeterministicCausal {N : ℕ} {ι κ : Type*} (π : CausalPolicy N ι κ) : Prop :=
  ∀ k : Fin N, ∀ x z₁ z₂, π.law k x z₁ = π.law k x z₂

@[simp]
lemma isDeterministicCausal_iff {N : ℕ} {ι κ : Type*} (π : CausalPolicy N ι κ) :
    IsDeterministicCausal π ↔ ∀ k : Fin N, ∀ x z₁ z₂, π.law k x z₁ = π.law k x z₂ := by
  rfl

section Rollout

variable {N : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private def statePrefix (P : CovarianceSteeringProblem N ι κ) (π : CausalPolicy N ι κ)
    (ω : EuclideanSpace ℝ (NoiseIdx N ι κ)) :
    ∀ k : ℕ, k ≤ N → Fin (k + 1) → EuclideanSpace ℝ ι
  | 0, _ => fun _ ↦ initStateRV ω
  | m + 1, hm =>
    let prev := statePrefix P π ω m (Nat.le_of_succ_le hm)
    let kIdx : Fin N := ⟨m, hm⟩
    let zHist : Fin (m + 1) → EuclideanSpace ℝ κ := fun τ ↦
      auxNoiseRV ⟨τ.1, Nat.lt_of_lt_of_le τ.2 hm⟩ ω
    let u := π.law kIdx prev zHist
    let xNext := (P.A kIdx).toEuclideanLin (prev (Fin.last m)) +
      (P.B kIdx).toEuclideanLin u + disturbanceRV kIdx ω
    Fin.snoc prev xNext

private lemma statePrefix_restrict (P : CovarianceSteeringProblem N ι κ) (π : CausalPolicy N ι κ)
    (ω : EuclideanSpace ℝ (NoiseIdx N ι κ)) :
    ∀ {k : ℕ} (hk : k ≤ N) {m : ℕ} (hm : m ≤ k) (τ : Fin (m + 1)),
      statePrefix P π ω k hk ⟨τ.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ τ.2) hm)⟩ =
        statePrefix P π ω m (Nat.le_trans hm hk) τ
  | 0, hk, m, hm, τ => by
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    have hτ : τ = 0 := Fin.eq_zero τ
    subst hτ; rfl
  | k + 1, hk, m, hm, τ => by
    rcases eq_or_lt_of_le hm with rfl | hm_lt
    · rfl
    · have hm_le : m ≤ k := Nat.lt_succ_iff.mp hm_lt
      have hidx : (⟨τ.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ τ.2) hm)⟩ :
          Fin (k + 2)) = Fin.castSucc ⟨τ.1, Nat.lt_succ_of_le
            (Nat.le_trans (Nat.le_of_lt_succ τ.2) hm_le)⟩ := by
        ext; rfl
      rw [hidx, statePrefix, Fin.snoc_castSucc]
      exact statePrefix_restrict P π ω (Nat.le_of_succ_le hk) hm_le τ

/-- State trajectory `x₀, ..., x_N` generated by system Eq. `\eqref{eq:system-dynamics}` under
policy `π`. -/
def stateSeq (P : CovarianceSteeringProblem N ι κ) (π : CausalPolicy N ι κ)
    (ω : EuclideanSpace ℝ (NoiseIdx N ι κ)) : Fin (N + 1) → EuclideanSpace ℝ ι :=
  statePrefix P π ω N le_rfl

/-- Control trajectory `u₀, ..., u_{N-1}` generated by policy `π` along `stateSeq P π ω`. -/
def controlSeq (P : CovarianceSteeringProblem N ι κ) (π : CausalPolicy N ι κ)
    (ω : EuclideanSpace ℝ (NoiseIdx N ι κ)) (k : Fin N) : EuclideanSpace ℝ κ :=
  π.law k
    (fun τ ↦ stateSeq P π ω (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt k.2)) τ))
    (fun τ ↦ auxNoiseRV ⟨τ.1, Nat.lt_of_lt_of_le τ.2 k.2⟩ ω)

/-- Initial condition `x₀(ω) = initStateRV ω`. -/
@[simp]
theorem stateSeq_zero (P : CovarianceSteeringProblem N ι κ) (π : CausalPolicy N ι κ)
    (ω : EuclideanSpace ℝ (NoiseIdx N ι κ)) :
    stateSeq P π ω 0 = initStateRV ω := by
  have h := statePrefix_restrict P π ω le_rfl (Nat.zero_le N) 0
  simpa [stateSeq, statePrefix] using h

/-- Evaluates `controlSeq P π ω k` directly from causal law `π.law k`. -/
theorem controlSeq_eq (P : CovarianceSteeringProblem N ι κ) (π : CausalPolicy N ι κ)
    (ω : EuclideanSpace ℝ (NoiseIdx N ι κ)) (k : Fin N) :
    controlSeq P π ω k =
      π.law k
        (fun τ ↦ stateSeq P π ω (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt k.2)) τ))
        (fun τ ↦ auxNoiseRV ⟨τ.1, Nat.lt_of_lt_of_le τ.2 k.2⟩ ω) := by
  rfl

/-- Discrete-time state dynamics Eq. `\eqref{eq:system-dynamics}`:
`x_{k+1} = A_k x_k + B_k u_k + w_k`. -/
@[simp]
theorem stateSeq_succ (P : CovarianceSteeringProblem N ι κ) (π : CausalPolicy N ι κ)
    (ω : EuclideanSpace ℝ (NoiseIdx N ι κ)) (k : Fin N) :
    stateSeq P π ω k.succ =
      (P.A k).toEuclideanLin (stateSeq P π ω k.castSucc) +
        (P.B k).toEuclideanLin (controlSeq P π ω k) + disturbanceRV k ω := by
  have hkSucc : k.1 + 1 ≤ N := k.2
  have hlast : stateSeq P π ω k.succ =
      statePrefix P π ω (k.1 + 1) hkSucc (Fin.last (k.1 + 1)) := by
    have h := statePrefix_restrict P π ω le_rfl hkSucc (Fin.last (k.1 + 1))
    have hidx : (⟨(Fin.last (k.1 + 1)).1,
        Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ (Fin.last (k.1 + 1)).2) hkSucc)⟩ :
        Fin (N + 1)) = k.succ := by
      ext; simp
    rw [hidx] at h
    simpa [stateSeq] using h
  rw [hlast, statePrefix, Fin.snoc_last]
  have hprev : statePrefix P π ω k.1 (Nat.le_of_succ_le k.2) =
      fun τ : Fin (k.1 + 1) ↦
        stateSeq P π ω (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt k.2)) τ) := by
    funext τ
    have h := statePrefix_restrict P π ω le_rfl (Nat.le_of_succ_le k.2) τ
    simpa [stateSeq, Fin.castLE] using h.symm
  have hcast : statePrefix P π ω k.1 (Nat.le_of_succ_le k.2) (Fin.last k.1) =
      stateSeq P π ω k.castSucc := by
    rw [hprev]
    congr 1
  rw [hcast, controlSeq_eq, hprev]

private lemma measurable_statePrefix (P : CovarianceSteeringProblem N ι κ)
    (π : CausalPolicy N ι κ) :
    ∀ (k : ℕ) (hk : k ≤ N),
      Measurable (fun ω ↦ statePrefix P π ω k hk)
  | 0, _ => measurable_pi_iff.mpr fun _ ↦ measurable_initStateRV
  | m + 1, hm => by
    have ih := measurable_statePrefix P π m (Nat.le_of_succ_le hm)
    let kIdx : Fin N := ⟨m, hm⟩
    have hz : Measurable (fun (ω : EuclideanSpace ℝ (NoiseIdx N ι κ)) (τ : Fin (m + 1)) ↦
        auxNoiseRV ⟨τ.1, Nat.lt_of_lt_of_le τ.2 hm⟩ ω) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_auxNoiseRV _
    have hu : Measurable (fun ω ↦
        π.law kIdx (statePrefix P π ω m (Nat.le_of_succ_le hm))
          (fun τ ↦ auxNoiseRV ⟨τ.1, Nat.lt_of_lt_of_le τ.2 hm⟩ ω)) :=
      (π.measurable_law kIdx).comp (ih.prodMk hz)
    have hxLast : Measurable (fun ω ↦ statePrefix P π ω m (Nat.le_of_succ_le hm) (Fin.last m)) :=
      (measurable_pi_apply (Fin.last m)).comp ih
    have hNext : Measurable (fun ω ↦
        (P.A kIdx).toEuclideanLin (statePrefix P π ω m (Nat.le_of_succ_le hm) (Fin.last m)) +
          (P.B kIdx).toEuclideanLin (π.law kIdx (statePrefix P π ω m (Nat.le_of_succ_le hm))
            (fun τ ↦ auxNoiseRV ⟨τ.1, Nat.lt_of_lt_of_le τ.2 hm⟩ ω)) +
          disturbanceRV kIdx ω) :=
      (((P.A kIdx).toEuclideanLin.toContinuousLinearMap.measurable.comp hxLast).add
        ((P.B kIdx).toEuclideanLin.toContinuousLinearMap.measurable.comp hu)).add
        (measurable_disturbanceRV kIdx)
    refine measurable_pi_iff.mpr fun i ↦ ?_
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa [statePrefix, Fin.snoc_last] using hNext
    · simp only [statePrefix, Fin.snoc_castSucc]
      exact (measurable_pi_apply j).comp ih

@[fun_prop]
lemma measurable_stateSeq (P : CovarianceSteeringProblem N ι κ) (π : CausalPolicy N ι κ)
    (k : Fin (N + 1)) :
    Measurable (fun ω ↦ stateSeq P π ω k) :=
  (measurable_pi_apply k).comp (measurable_statePrefix P π N le_rfl)

@[fun_prop]
lemma measurable_controlSeq (P : CovarianceSteeringProblem N ι κ) (π : CausalPolicy N ι κ)
    (k : Fin N) :
    Measurable (fun ω ↦ controlSeq P π ω k) := by
  have h1 : Measurable (fun (ω : EuclideanSpace ℝ (NoiseIdx N ι κ)) (τ : Fin (k.1 + 1)) ↦
      stateSeq P π ω (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt k.2)) τ)) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_stateSeq P π _
  have h2 : Measurable (fun (ω : EuclideanSpace ℝ (NoiseIdx N ι κ)) (τ : Fin (k.1 + 1)) ↦
      auxNoiseRV ⟨τ.1, Nat.lt_of_lt_of_le τ.2 k.2⟩ ω) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_auxNoiseRV _
  exact (π.measurable_law k).comp (h1.prodMk h2)

/-- Givens–Shortt squared Wasserstein formula Eq. `\eqref{eq:Wasserstein-Gaussian}` bridged
from `PaperLib.MeasureTheory.OptimalTransport.GaussianBures`. -/
theorem gaussian_wasserstein_sq_formula
    (m₁ m₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    TauCeti.wassersteinEDist 2 (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) ^
        (2 : ℝ) =
      ENNReal.ofReal (TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂) :=
  MeasureTheory.wassersteinEDist_two_multivariateGaussian_rpow_two_of_posSemidef hS₁ hS₂ m₁ m₂

/-- `ℝ≥0∞`-valued Problem 1 objective Eq. `\eqref{eq:infinite-dim-problem-objective}`:
`E[∑_{k=0}^{N-1} u_kᵀ R_k u_k] + λ W₂²(ρ_N, ρ_d)`. Using Lebesgue integrals and `wassersteinEDist`
avoids totalization artifacts for non-square-integrable causal policies. -/
def objective (P : CovarianceSteeringProblem N ι κ) (π : CausalPolicy N ι κ) : ℝ≥0∞ :=
  (∑ k : Fin N, ∫⁻ ω, ENNReal.ofReal
      ⟪controlSeq P π ω k, (P.R k).toEuclideanLin (controlSeq P π ω k)⟫_ℝ ∂(noiseMeasure P)) +
    ENNReal.ofReal P.lam *
      TauCeti.wassersteinEDist 2 ((noiseMeasure P).map fun ω ↦ stateSeq P π ω (Fin.last N))
        (multivariateGaussian P.μd P.Sd) ^ (2 : ℝ)

lemma objective_def (P : CovarianceSteeringProblem N ι κ) (π : CausalPolicy N ι κ) :
    objective P π =
      (∑ k : Fin N, ∫⁻ ω, ENNReal.ofReal
          ⟪controlSeq P π ω k, (P.R k).toEuclideanLin (controlSeq P π ω k)⟫_ℝ ∂(noiseMeasure P)) +
        ENNReal.ofReal P.lam *
          TauCeti.wassersteinEDist 2 ((noiseMeasure P).map fun ω ↦ stateSeq P π ω (Fin.last N))
            (multivariateGaussian P.μd P.Sd) ^ (2 : ℝ) := by
  rfl

/-- Real-valued running quadratic control cost `∑_{k=0}^{N-1} E[u_kᵀ R_k u_k]`. -/
def realRunningCost (P : CovarianceSteeringProblem N ι κ) (π : CausalPolicy N ι κ) : ℝ :=
  ∑ k : Fin N, ∫ ω, ⟪controlSeq P π ω k, (P.R k).toEuclideanLin (controlSeq P π ω k)⟫_ℝ
    ∂(noiseMeasure P)

lemma realRunningCost_def (P : CovarianceSteeringProblem N ι κ) (π : CausalPolicy N ι κ) :
    realRunningCost P π =
      ∑ k : Fin N, ∫ ω, ⟪controlSeq P π ω k, (P.R k).toEuclideanLin (controlSeq P π ω k)⟫_ℝ
        ∂(noiseMeasure P) := by
  rfl

/-- Real-valued terminal Wasserstein cost `λ W₂²(ρ_N, ρ_d)`. -/
def realTerminalCost (P : CovarianceSteeringProblem N ι κ) (π : CausalPolicy N ι κ) : ℝ :=
  P.lam * (TauCeti.wassersteinEDist 2
    ((noiseMeasure P).map fun ω ↦ stateSeq P π ω (Fin.last N))
    (multivariateGaussian P.μd P.Sd)).toReal ^ 2

lemma realTerminalCost_def (P : CovarianceSteeringProblem N ι κ) (π : CausalPolicy N ι κ) :
    realTerminalCost P π =
      P.lam * (TauCeti.wassersteinEDist 2
        ((noiseMeasure P).map fun ω ↦ stateSeq P π ω (Fin.last N))
        (multivariateGaussian P.μd P.Sd)).toReal ^ 2 := by
  rfl

/-- Real-valued Problem 1 objective `J(π)` for square-integrable policies. -/
def realObjective (P : CovarianceSteeringProblem N ι κ) (π : CausalPolicy N ι κ) : ℝ :=
  realRunningCost P π + realTerminalCost P π

lemma realObjective_def (P : CovarianceSteeringProblem N ι κ) (π : CausalPolicy N ι κ) :
    realObjective P π = realRunningCost P π + realTerminalCost P π := by
  rfl

private lemma inner_toEuclideanLin_nonneg_of_posSemidef {α : Type*} [Fintype α] [DecidableEq α]
    {R : Matrix α α ℝ} (hR : R.PosSemidef) (x : EuclideanSpace ℝ α) :
    0 ≤ ⟪x, R.toEuclideanLin x⟫_ℝ := by
  have hpos := Matrix.isPositive_toEuclideanLin_iff.mpr hR
  rw [real_inner_comm]
  simpa only [RCLike.re_to_real] using hpos.re_inner_nonneg_left x

private lemma integrable_inner_toEuclideanLin {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype α] [DecidableEq α] {X : Ω → EuclideanSpace ℝ α} (hX : MemLp X 2 μ)
    (R : Matrix α α ℝ) :
    Integrable (fun ω ↦ ⟪X ω, R.toEuclideanLin (X ω)⟫_ℝ) μ := by
  have hRX : MemLp (fun ω ↦ R.toEuclideanLin (X ω)) 2 μ := by
    have h := R.toEuclideanLin.toContinuousLinearMap.comp_memLp' hX
    simpa only [Function.comp_def, ContinuousLinearMap.coe_coe,
      LinearMap.coe_toContinuousLinearMap'] using h
  refine (hX.norm.integrable_mul hRX.norm).mono' ?_ ?_
  · exact hX.aestronglyMeasurable.inner hRX.aestronglyMeasurable
  · exact Eventually.of_forall fun ω ↦ by
      simpa only [Real.norm_eq_abs, Pi.mul_apply] using abs_real_inner_le_norm (X ω) _

/-- Under `L²` integrability of controls and terminal state, `objective P π` equals
`ENNReal.ofReal (realObjective P π)`. -/
theorem objective_eq_ofReal (P : CovarianceSteeringProblem N ι κ) (π : CausalPolicy N ι κ)
    (hR : ∀ k, (P.R k).PosSemidef) (hlam : 0 ≤ P.lam)
    (hu : ∀ k, MemLp (fun ω ↦ controlSeq P π ω k) 2 (noiseMeasure P))
    (hxN : MemLp (fun ω ↦ stateSeq P π ω (Fin.last N)) 2 (noiseMeasure P)) :
    objective P π = ENNReal.ofReal (realObjective P π) := by
  have hrun_eq : (∑ k : Fin N, ∫⁻ ω, ENNReal.ofReal
      ⟪controlSeq P π ω k, (P.R k).toEuclideanLin (controlSeq P π ω k)⟫_ℝ ∂(noiseMeasure P)) =
      ENNReal.ofReal (realRunningCost P π) := by
    have hterm (k : Fin N) :
        (∫⁻ ω, ENNReal.ofReal
          ⟪controlSeq P π ω k, (P.R k).toEuclideanLin (controlSeq P π ω k)⟫_ℝ ∂(noiseMeasure P)) =
          ENNReal.ofReal (∫ ω,
            ⟪controlSeq P π ω k, (P.R k).toEuclideanLin (controlSeq P π ω k)⟫_ℝ
            ∂(noiseMeasure P)) := by
      refine (ofReal_integral_eq_lintegral_ofReal
        (integrable_inner_toEuclideanLin (hu k) (P.R k))
        (Eventually.of_forall fun ω ↦ inner_toEuclideanLin_nonneg_of_posSemidef (hR k) _)).symm
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg]
    · rfl
    · intro k _
      exact integral_nonneg fun ω ↦ inner_toEuclideanLin_nonneg_of_posSemidef (hR k) _
  have hxN_map : MemLp (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2
      ((noiseMeasure P).map fun ω ↦ stateSeq P π ω (Fin.last N)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id
      (measurable_stateSeq P π (Fin.last N)).aemeasurable).mpr
      (by simpa only [Function.comp_def, id_eq] using hxN)
  have hne : TauCeti.wassersteinEDist 2
      ((noiseMeasure P).map fun ω ↦ stateSeq P π ω (Fin.last N))
      (multivariateGaussian P.μd P.Sd) ≠ ⊤ :=
    MeasureTheory.wassersteinEDist_two_ne_top_of_memLp hxN_map IsGaussian.memLp_two_id
  have hterm_eq : ENNReal.ofReal P.lam *
      TauCeti.wassersteinEDist 2 ((noiseMeasure P).map fun ω ↦ stateSeq P π ω (Fin.last N))
        (multivariateGaussian P.μd P.Sd) ^ (2 : ℝ) =
      ENNReal.ofReal (realTerminalCost P π) := by
    rw [← ENNReal.ofReal_toReal hne, ENNReal.rpow_two,
      ← ENNReal.ofReal_pow ENNReal.toReal_nonneg 2, ← ENNReal.ofReal_mul hlam]
    rfl
  rw [objective_def, hrun_eq, hterm_eq, ← ENNReal.ofReal_add]
  · rfl
  · exact Finset.sum_nonneg fun k _ ↦
      integral_nonneg fun ω ↦ inner_toEuclideanLin_nonneg_of_posSemidef (hR k) _
  · exact mul_nonneg hlam (sq_nonneg _)

/-- Moment expansion of the running cost Eq. `\eqref{eq:running-costk}`:
`∑_k (ū_kᵀ R_k ū_k + tr(R_k U_k))`. -/
theorem realRunningCost_eq_sum_moment (P : CovarianceSteeringProblem N ι κ)
    (π : CausalPolicy N ι κ) (hu : ∀ k, MemLp (fun ω ↦ controlSeq P π ω k) 2 (noiseMeasure P)) :
    realRunningCost P π =
      ∑ k : Fin N,
        (⟪∫ ω, controlSeq P π ω k ∂(noiseMeasure P),
            (P.R k).toEuclideanLin (∫ ω, controlSeq P π ω k ∂(noiseMeasure P))⟫_ℝ +
          (P.R k * TauCeti.covMatrix ((noiseMeasure P).map fun ω ↦ controlSeq P π ω k)).trace) := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact integral_quadratic_of_memLp (hu k) (P.R k)

/-- Terminal Wasserstein cost for a Gaussian terminal state `x_N ~ N(μ_N, S_N)`. -/
theorem realTerminalCost_of_gaussian (P : CovarianceSteeringProblem N ι κ)
    (π : CausalPolicy N ι κ) (μN : EuclideanSpace ℝ ι) {SN : Matrix ι ι ℝ}
    (hSN : SN.PosSemidef) (hSd : P.Sd.PosSemidef)
    (hlaw : (noiseMeasure P).map (fun ω ↦ stateSeq P π ω (Fin.last N)) =
      multivariateGaussian μN SN) :
    realTerminalCost P π = P.lam * TauCeti.gaussianWassersteinSq μN P.μd SN P.Sd := by
  rw [realTerminalCost, hlaw,
    MeasureTheory.wassersteinEDist_two_multivariateGaussian_toReal_sq_of_posSemidef hSN hSd]

end Rollout

end CausalPolicies

end Papers.arxiv_2205_10740
