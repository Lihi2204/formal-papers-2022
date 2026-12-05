module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerald Gebhardt, Hamideh Saadabadi, Herbert
   Werner, "Event-Triggered l2-Optimal Formation Control with State-Estimation for Agents
   Modeled as LPV Systems", arXiv:2209.01888 (v1), https://arxiv.org/abs/2209.01888. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.ModalLaplacian
public import PaperLib.Optimization.Control.SchurLMI
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Polytopic LPV Multi-Agent Plant, Formation Error, and Closed-Loop Network Dynamics

This module formalizes Sections II, III-A, and III-B of Gebhardt, Saadabadi, and Werner
(`arXiv:2209.01888v1`):

1. **Signals, Kronecker products, and graph Laplacians**: Euclidean vector norm squared
   `vecNormSq`, stacked agent norm squared `agentVecNormSq`, discrete-time $\ell_2$ energy
   `signalL2EnergySq`, summable signal predicate `IsL2Signal`, $\ell_2$-norm `signalL2Norm`, and
   the Kronecker identity product `kronEye M n` ($M_{(n)} = M \otimes I_n$).
2. **Polytopic LPV agent model**: vertex state-space realization `PolytopicLPVAgent`, simplex
   coordinates `IsSimplexCoord`, polytopic parameter set `InParameterPolytope`, affine
   parameter-varying matrix evaluation `evalA`, `evalBw`, `evalBu`, `evalCy`, and stacked MAS
   block-diagonal matrices `stackedA`, `stackedBw`, `stackedBu`, `stackedCy`.
3. **Event-triggered formation control and stacked closed-loop dynamics**: local estimated
   formation error `estFormationError` ($\hat{\eta}_k^i$), event-trigger condition
   `SatisfiesEventTrigger` ($(e_k^i)^\top e_k^i \le \sigma (\hat{\eta}_k^i)^\top \hat{\eta}_k^i$),
   integral formation error `zetaNext`, gain-scheduled state feedback `GainScheduledController`,
   first-order performance filter $W_z(z) = \beta_z / (z + \alpha_z)$ with convolution equivalence
   `perfOutput_eq_filterConvolution`, and the stacked closed-loop block system
   `closedLoopBigMatrix` (`closedLoopStep_eq_bigMatrix`, `stackedACL_eq_add_mul`).

## Main declarations

- `vecNormSq`, `agentVecNormSq`, `signalL2EnergySq`, `IsL2Signal`, `signalL2Norm`, `kronEye`.
- `PolytopicLPVAgent`, `IsSimplexCoord`, `InParameterPolytope`, `IsAffineParamMatrix`,
  `blockDiagAgent`.
- `estFormationError`, `estError`, `SatisfiesEventTrigger`, `GainScheduledController`,
  `filterImpulse`, `filterConvolution`, `perfOutput`, `perfOutput_eq_filterConvolution`.
- `ClosedLoopTrajectory`, `stackedAOL`, `stackedBF`, `stackedF`, `stackedACL`,
  `closedLoopBigMatrix`, `stackedACL_eq_add_mul`, `closedLoopStep_eq_bigMatrix`.

## Source correspondence

Corresponds to `sample.tex` (`arXiv:2209.01888v1`), Section II,
Section III-A, and Section III-B.

## Formalization Notes

None in this module; closed-loop estimation and synthesis LMI discrepancies in Sections III-C and
IV are documented in `README.md#formalization-notes`.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2209_01888

/-! ### 1. Signal Norms, Kronecker Products, and Connected Graph Laplacians -/

section SignalsAndKronecker

/-- Squared Euclidean 2-norm $\|v\|_2^2 = v^\top v$ on $\mathbb{R}^d$. -/
def vecNormSq {d : Type*} [Fintype d] (v : d → ℝ) : ℝ :=
  v ⬝ᵥ v

/-- Definitional unfolding of `vecNormSq`. -/
theorem vecNormSq_def {d : Type*} [Fintype d] (v : d → ℝ) :
    vecNormSq v = v ⬝ᵥ v :=
  by rfl

/-- Coordinate sum formula for `vecNormSq`. -/
theorem vecNormSq_eq_sum_sq {d : Type*} [Fintype d] (v : d → ℝ) :
    vecNormSq v = ∑ j : d, v j ^ 2 := by
  simp [vecNormSq, dotProduct, sq]

/-- Nonnegativity of `vecNormSq`. -/
theorem vecNormSq_nonneg {d : Type*} [Fintype d] (v : d → ℝ) : 0 ≤ vecNormSq v := by
  rw [vecNormSq_eq_sum_sq]
  exact Finset.sum_nonneg fun j _ ↦ sq_nonneg (v j)

/-- Zero characterization for `vecNormSq`. -/
@[simp]
theorem vecNormSq_eq_zero_iff {d : Type*} [Fintype d] (v : d → ℝ) :
    vecNormSq v = 0 ↔ v = 0 := by
  rw [vecNormSq_eq_sum_sq, Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (v j))]
  simp [funext_iff]

/-- Stacked squared Euclidean norm $\sum_{v \in V} \|x^v\|_2^2$ across all agents $v \in V$. -/
def agentVecNormSq {V d : Type*} [Fintype V] [Fintype d] (x : V → d → ℝ) : ℝ :=
  ∑ v : V, vecNormSq (x v)

/-- Definitional unfolding of `agentVecNormSq`. -/
theorem agentVecNormSq_def {V d : Type*} [Fintype V] [Fintype d] (x : V → d → ℝ) :
    agentVecNormSq x = ∑ v : V, vecNormSq (x v) :=
  by rfl

/-- Coordinate sum expansion of `agentVecNormSq`. -/
theorem agentVecNormSq_eq_sum_sq {V d : Type*} [Fintype V] [Fintype d] (x : V → d → ℝ) :
    agentVecNormSq x = ∑ v : V, ∑ j : d, x v j ^ 2 := by
  simp [agentVecNormSq, vecNormSq_eq_sum_sq]

/-- Equivalence between `agentVecNormSq x` and `vecNormSq (Function.uncurry x)`. -/
theorem agentVecNormSq_eq_uncurry {V d : Type*} [Fintype V] [Fintype d] (x : V → d → ℝ) :
    agentVecNormSq x = vecNormSq (Function.uncurry x) := by
  rw [agentVecNormSq_eq_sum_sq, vecNormSq_eq_sum_sq, ← Fintype.sum_prod_type']
  rfl

/-- Nonnegativity of `agentVecNormSq`. -/
theorem agentVecNormSq_nonneg {V d : Type*} [Fintype V] [Fintype d] (x : V → d → ℝ) :
    0 ≤ agentVecNormSq x :=
  Finset.sum_nonneg fun v _ ↦ vecNormSq_nonneg (x v)

/-- Discrete-time signal $\ell_2$ energy squared $\sum_{k=0}^\infty \|x_k\|_2^2$. -/
noncomputable def signalL2EnergySq {d : Type*} [Fintype d] (x : ℕ → d → ℝ) : ℝ :=
  ∑' k : ℕ, vecNormSq (x k)

/-- Definitional unfolding of `signalL2EnergySq`. -/
theorem signalL2EnergySq_def {d : Type*} [Fintype d] (x : ℕ → d → ℝ) :
    signalL2EnergySq x = ∑' k : ℕ, vecNormSq (x k) :=
  by rfl

/-- Predicate stating that a discrete-time signal `x : ℕ → d → ℝ` lies in $\ell_2$. -/
def IsL2Signal {d : Type*} [Fintype d] (x : ℕ → d → ℝ) : Prop :=
  Summable (fun k : ℕ ↦ vecNormSq (x k))

/-- Definitional unfolding of `IsL2Signal`. -/
theorem isL2Signal_def {d : Type*} [Fintype d] (x : ℕ → d → ℝ) :
    IsL2Signal x ↔ Summable (fun k : ℕ ↦ vecNormSq (x k)) :=
  by rfl

/-- Discrete-time signal $\ell_2$-norm $\|x\|_{\ell_2} = \sqrt{\sum_{k=0}^\infty \|x_k\|_2^2}$. -/
noncomputable def signalL2Norm {d : Type*} [Fintype d] (x : ℕ → d → ℝ) : ℝ :=
  √(signalL2EnergySq x)

/-- Definitional unfolding of `signalL2Norm`. -/
theorem signalL2Norm_def {d : Type*} [Fintype d] (x : ℕ → d → ℝ) :
    signalL2Norm x = √(signalL2EnergySq x) :=
  by rfl

/-- Nonnegativity of `signalL2EnergySq`. -/
theorem signalL2EnergySq_nonneg {d : Type*} [Fintype d] (x : ℕ → d → ℝ) :
    0 ≤ signalL2EnergySq x :=
  tsum_nonneg fun k ↦ vecNormSq_nonneg (x k)

/-- Nonnegativity of `signalL2Norm`. -/
theorem signalL2Norm_nonneg {d : Type*} [Fintype d] (x : ℕ → d → ℝ) :
    0 ≤ signalL2Norm x :=
  Real.sqrt_nonneg _

/-- Squared $\ell_2$-norm identity `signalL2Norm x ^ 2 = signalL2EnergySq x`. -/
@[simp]
theorem signalL2Norm_sq {d : Type*} [Fintype d] (x : ℕ → d → ℝ) :
    signalL2Norm x ^ 2 = signalL2EnergySq x :=
  Real.sq_sqrt (signalL2EnergySq_nonneg x)

/-- Uniform partial-sum bound implies $\ell_2$-summability and energy bound. -/
theorem isL2Signal_and_energy_le_of_partial_sum_le {d : Type*} [Fintype d]
    (x : ℕ → d → ℝ) {B : ℝ}
    (hB : ∀ K : ℕ, ∑ k ∈ Finset.range K, vecNormSq (x k) ≤ B) :
    IsL2Signal x ∧ signalL2EnergySq x ≤ B := by
  have hsum : Summable (fun k : ℕ ↦ vecNormSq (x k)) :=
    summable_of_sum_range_le (fun k ↦ vecNormSq_nonneg (x k)) hB
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hB⟩

/-- Comparison bound on `signalL2Norm` from `signalL2EnergySq`. -/
theorem signalL2Norm_le_mul_of_energySq_le {d₁ d₂ : Type*} [Fintype d₁] [Fintype d₂]
    (z : ℕ → d₁ → ℝ) (f : ℕ → d₂ → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hle : signalL2EnergySq z ≤ γ ^ 2 * signalL2EnergySq f) :
    signalL2Norm z ≤ γ * signalL2Norm f := by
  rw [signalL2Norm_def, signalL2Norm_def, ← Real.sqrt_sq hγ,
    ← Real.sqrt_mul (sq_nonneg γ)]
  exact Real.sqrt_le_sqrt hle

/-- Kronecker product $M_{(n)} = M \otimes I_n$ of a matrix $M \in \mathbb{R}^{V \times V}$ with
the $n \times n$ identity matrix. -/
def kronEye {V : Type*} (M : Matrix V V ℝ) (n : ℕ) :
    Matrix (V × Fin n) (V × Fin n) ℝ :=
  Matrix.kroneckerMap (· * ·) M (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Entrywise evaluation of `kronEye`. -/
@[simp]
theorem kronEye_apply {V : Type*} (M : Matrix V V ℝ) (n : ℕ) (v u : V) (i j : Fin n) :
    kronEye M n (v, i) (u, j) = if i = j then M v u else 0 := by
  simp [kronEye, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- Transpose identity $(M_{(n)})^\top = (M^\top)_{(n)}$. -/
@[simp]
theorem kronEye_transpose {V : Type*} (M : Matrix V V ℝ) (n : ℕ) :
    (kronEye M n)ᵀ = kronEye Mᵀ n := by
  ext ⟨v, i⟩ ⟨u, j⟩
  simp [eq_comm]

/-- Multiplicative compatibility $M_{(n)} N_{(n)} = (MN)_{(n)}$. -/
theorem kronEye_mul {V : Type*} [Fintype V] (M N : Matrix V V ℝ) (n : ℕ) :
    kronEye M n * kronEye N n = kronEye (M * N) n := by
  ext ⟨v, i⟩ ⟨u, j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have h1 : ∀ w : V, (∑ k : Fin n, kronEye M n (v, i) (w, k) * kronEye N n (w, k) (u, j)) =
      if i = j then M v w * N w u else 0 := by
    intro w
    by_cases hij : i = j
    · subst hij
      have hterm : ∀ k : Fin n, kronEye M n (v, i) (w, k) * kronEye N n (w, k) (u, i) =
          if i = k then M v w * N w u else 0 := fun k ↦ by
        by_cases h : i = k <;> simp [kronEye_apply, h, eq_comm]
      rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_ite_eq]
      simp
    · have hterm : ∀ k : Fin n, kronEye M n (v, i) (w, k) * kronEye N n (w, k) (u, j) = 0 := by
        intro k
        simp only [kronEye_apply, mul_ite, ite_mul, zero_mul, mul_zero,
          ite_eq_right_iff, mul_eq_zero]
        rintro hkj hik
        exact False.elim (hij (hik.trans hkj))
      rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_const_zero]
      simp [hij]
  rw [Finset.sum_congr rfl fun w _ ↦ h1 w]
  by_cases hij : i = j
  · simp [hij, Matrix.mul_apply]
  · simp [hij]

/-- Action of `kronEye M n` on a stacked agent vector `Function.uncurry x`. -/
theorem kronEye_mulVec_uncurry {V : Type*} [Fintype V] (M : Matrix V V ℝ) (n : ℕ)
    (x : V → Fin n → ℝ) (v : V) (j : Fin n) :
    (kronEye M n *ᵥ Function.uncurry x) (v, j) = ∑ u : V, M v u * x u j := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have h1 : ∀ u : V, (∑ i : Fin n, kronEye M n (v, j) (u, i) * Function.uncurry x (u, i)) =
      M v u * x u j := by
    intro u
    have hterm : ∀ i : Fin n, kronEye M n (v, j) (u, i) * Function.uncurry x (u, i) =
        if j = i then M v u * x u j else 0 := fun i ↦ by
      by_cases h : j = i <;> simp [kronEye_apply, h]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_ite_eq]
    split_ifs with hm
    · rfl
    · exact absurd (Finset.mem_univ j) hm
  rw [Finset.sum_congr rfl fun u _ ↦ h1 u]

/-- Action of $(q_i^\top M)_{(n)}$ on `Function.uncurry x`, matching the $i$-th block row of
`kronEye M n`. -/
theorem unitVec_kronEye_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (n : ℕ) (i : V) (x : V → Fin n → ℝ) (c : Fin n) :
    ((Matrix.kroneckerMap (· * ·) (Matrix.replicateRow (Fin 1) (Pi.single i (1 : ℝ)) * M)
      (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ Function.uncurry x) (0, c) =
      ∑ u : V, M i u * x u c := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hterm : ∀ u : V, (∑ j : Fin n,
      Matrix.kroneckerMap (· * ·) (Matrix.replicateRow (Fin 1) (Pi.single i (1 : ℝ)) * M)
        (1 : Matrix (Fin n) (Fin n) ℝ) (0, c) (u, j) * x u j) = M i u * x u c := by
    intro u
    have hrow : (Matrix.replicateRow (Fin 1) (Pi.single i (1 : ℝ)) * M) 0 u = M i u := by
      rw [Matrix.mul_apply]
      have hs : ∀ w : V, Matrix.replicateRow (Fin 1) (Pi.single i (1 : ℝ)) 0 w * M w u =
          if i = w then M i u else 0 := fun w ↦ by
        rw [Matrix.replicateRow_apply]
        by_cases h : i = w <;> simp [h, eq_comm]
      rw [Finset.sum_congr rfl fun w _ ↦ hs w, Finset.sum_ite_eq]
      split_ifs with hm
      · rfl
      · exact absurd (Finset.mem_univ i) hm
    have hcol : ∀ j : Fin n,
        Matrix.kroneckerMap (· * ·) (Matrix.replicateRow (Fin 1) (Pi.single i (1 : ℝ)) * M)
          (1 : Matrix (Fin n) (Fin n) ℝ) (0, c) (u, j) * x u j =
          if c = j then M i u * x u c else 0 := fun j ↦ by
      rw [Matrix.kroneckerMap_apply, hrow]
      by_cases h : c = j <;> simp [Matrix.one_apply, h]
    rw [Finset.sum_congr rfl fun j _ ↦ hcol j, Finset.sum_ite_eq]
    split_ifs with hm
    · rfl
    · exact absurd (Finset.mem_univ c) hm
  simp_rw [Function.uncurry_apply_pair, hterm]

end SignalsAndKronecker

/-! ### 2. Polytopic LPV Agent Model and Stacked MAS Matrices -/

section PolytopicAgent

/-- Vertex state-space realization of a discrete-time polytopic LPV agent:
$x_{k+1}^i = A(\theta_k^i) x_k^i + B_w(\theta_k^i) w_k^i + B_u(\theta_k^i) u_k^i$,
$y_k^i = C_y(\theta_k^i) x_k^i$. -/
@[ext]
structure PolytopicLPVAgent (nθ nx nw nu ny s : ℕ) where
  /-- Polytope vertex parameter vectors $\theta_1, \dots, \theta_s \in \mathbb{R}^{n_\theta}$. -/
  vertices : Fin s → (Fin nθ → ℝ)
  /-- Vertex state matrices $A^l \in \mathbb{R}^{n_x \times n_x}$. -/
  A : Fin s → Matrix (Fin nx) (Fin nx) ℝ
  /-- Vertex disturbance input matrices $B_w^l \in \mathbb{R}^{n_x \times n_w}$. -/
  Bw : Fin s → Matrix (Fin nx) (Fin nw) ℝ
  /-- Vertex control input matrices $B_u^l \in \mathbb{R}^{n_x \times n_u}$. -/
  Bu : Fin s → Matrix (Fin nx) (Fin nu) ℝ
  /-- Vertex output matrices $C_y^l \in \mathbb{R}^{n_y \times n_x}$. -/
  Cy : Fin s → Matrix (Fin ny) (Fin nx) ℝ

/-- Convex simplex coordinate predicate: $\alpha_l \ge 0$ for all $l$ and $\sum_l \alpha_l = 1$. -/
def IsSimplexCoord {s : ℕ} (α : Fin s → ℝ) : Prop :=
  (∀ l : Fin s, 0 ≤ α l) ∧ (∑ l : Fin s, α l = 1)

/-- Definitional unfolding of `IsSimplexCoord`. -/
theorem isSimplexCoord_def {s : ℕ} (α : Fin s → ℝ) :
    IsSimplexCoord α ↔ (∀ l : Fin s, 0 ≤ α l) ∧ (∑ l : Fin s, α l = 1) :=
  by rfl

/-- Membership $\theta \in \Theta$ in the polytope spanned by `vertices`. -/
def InParameterPolytope {nθ s : ℕ} (vertices : Fin s → (Fin nθ → ℝ))
    (θ : Fin nθ → ℝ) : Prop :=
  ∃ α : Fin s → ℝ, IsSimplexCoord α ∧ θ = ∑ l : Fin s, α l • vertices l

/-- Every vertex $\theta_l$ belongs to the parameter polytope when `0 < s`. -/
theorem mem_inParameterPolytope_vertex {nθ s : ℕ} (vertices : Fin s → (Fin nθ → ℝ))
    (l₀ : Fin s) : InParameterPolytope vertices (vertices l₀) := by
  classical
  refine ⟨Pi.single l₀ (1 : ℝ), ⟨fun l ↦ ?_, ?_⟩, ?_⟩
  · by_cases h : l = l₀ <;> simp [h]
  · simp
  · simp

/-- Predicate stating that a matrix family `M : (Fin nθ → ℝ) → Matrix (Fin p) (Fin q) ℝ`
depends affinely on $\theta \in \mathbb{R}^{n_\theta}$. -/
def IsAffineParamMatrix {nθ p q : ℕ} (M : (Fin nθ → ℝ) → Matrix (Fin p) (Fin q) ℝ) : Prop :=
  ∃ (M₀ : Matrix (Fin p) (Fin q) ℝ) (Mdir : Fin nθ → Matrix (Fin p) (Fin q) ℝ),
    ∀ θ : Fin nθ → ℝ, M θ = M₀ + ∑ r : Fin nθ, θ r • Mdir r

/-- Any affine matrix family evaluates on $\theta = \sum_{l=1}^s \alpha_l \theta_l$ as the convex
combination $\sum_{l=1}^s \alpha_l M(\theta_l)$. -/
theorem affineParamMatrix_eval_eq {nθ p q s : ℕ} {M : (Fin nθ → ℝ) → Matrix (Fin p) (Fin q) ℝ}
    (hM : IsAffineParamMatrix M) (vertices : Fin s → (Fin nθ → ℝ))
    {α : Fin s → ℝ} (hα : IsSimplexCoord α) :
    M (∑ l : Fin s, α l • vertices l) = ∑ l : Fin s, α l • M (vertices l) := by
  rcases hM with ⟨M₀, Mdir, hM_eq⟩
  ext a b
  simp only [hM_eq, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_apply, Pi.smul_apply, mul_add, Finset.sum_add_distrib]
  have hconst : ∑ l : Fin s, α l * M₀ a b = M₀ a b := by
    rw [← Finset.sum_mul, hα.2, one_mul]
  rw [hconst]
  congr 1
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  ring

/-- Parameter-evaluated state matrix $A(\theta) = \sum_{l=1}^s \alpha_l A^l$. -/
def PolytopicLPVAgent.evalA {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s) (α : Fin s → ℝ) :
    Matrix (Fin nx) (Fin nx) ℝ :=
  ∑ l : Fin s, α l • plant.A l

/-- Definitional unfolding of `PolytopicLPVAgent.evalA`. -/
theorem PolytopicLPVAgent.evalA_def {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s) (α : Fin s → ℝ) :
    plant.evalA α = ∑ l : Fin s, α l • plant.A l :=
  by rfl

@[simp]
theorem PolytopicLPVAgent.evalA_apply {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s) (α : Fin s → ℝ) (i j : Fin nx) :
    plant.evalA α i j = ∑ l : Fin s, α l * plant.A l i j := by
  simp [PolytopicLPVAgent.evalA, Matrix.sum_apply]

/-- Parameter-evaluated disturbance matrix $B_w(\theta) = \sum_{l=1}^s \alpha_l B_w^l$. -/
def PolytopicLPVAgent.evalBw {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s) (α : Fin s → ℝ) :
    Matrix (Fin nx) (Fin nw) ℝ :=
  ∑ l : Fin s, α l • plant.Bw l

/-- Definitional unfolding of `PolytopicLPVAgent.evalBw`. -/
theorem PolytopicLPVAgent.evalBw_def {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s) (α : Fin s → ℝ) :
    plant.evalBw α = ∑ l : Fin s, α l • plant.Bw l :=
  by rfl

@[simp]
theorem PolytopicLPVAgent.evalBw_apply {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s) (α : Fin s → ℝ) (i : Fin nx) (j : Fin nw) :
    plant.evalBw α i j = ∑ l : Fin s, α l * plant.Bw l i j := by
  simp [PolytopicLPVAgent.evalBw, Matrix.sum_apply]

/-- Parameter-evaluated control matrix $B_u(\theta) = \sum_{l=1}^s \alpha_l B_u^l$. -/
def PolytopicLPVAgent.evalBu {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s) (α : Fin s → ℝ) :
    Matrix (Fin nx) (Fin nu) ℝ :=
  ∑ l : Fin s, α l • plant.Bu l

/-- Definitional unfolding of `PolytopicLPVAgent.evalBu`. -/
theorem PolytopicLPVAgent.evalBu_def {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s) (α : Fin s → ℝ) :
    plant.evalBu α = ∑ l : Fin s, α l • plant.Bu l :=
  by rfl

@[simp]
theorem PolytopicLPVAgent.evalBu_apply {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s) (α : Fin s → ℝ) (i : Fin nx) (j : Fin nu) :
    plant.evalBu α i j = ∑ l : Fin s, α l * plant.Bu l i j := by
  simp [PolytopicLPVAgent.evalBu, Matrix.sum_apply]

/-- Parameter-evaluated output matrix $C_y(\theta) = \sum_{l=1}^s \alpha_l C_y^l$. -/
def PolytopicLPVAgent.evalCy {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s) (α : Fin s → ℝ) :
    Matrix (Fin ny) (Fin nx) ℝ :=
  ∑ l : Fin s, α l • plant.Cy l

/-- Definitional unfolding of `PolytopicLPVAgent.evalCy`. -/
theorem PolytopicLPVAgent.evalCy_def {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s) (α : Fin s → ℝ) :
    plant.evalCy α = ∑ l : Fin s, α l • plant.Cy l :=
  by rfl

@[simp]
theorem PolytopicLPVAgent.evalCy_apply {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s) (α : Fin s → ℝ) (i : Fin ny) (j : Fin nx) :
    plant.evalCy α i j = ∑ l : Fin s, α l * plant.Cy l i j := by
  simp [PolytopicLPVAgent.evalCy, Matrix.sum_apply]

@[simp]
theorem PolytopicLPVAgent.evalA_single {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s) (l : Fin s) :
    plant.evalA (Pi.single l 1) = plant.A l := by
  ext i j
  simp [PolytopicLPVAgent.evalA_apply, Pi.single_apply]

@[simp]
theorem PolytopicLPVAgent.evalBw_single {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s) (l : Fin s) :
    plant.evalBw (Pi.single l 1) = plant.Bw l := by
  ext i j
  simp [PolytopicLPVAgent.evalBw_apply, Pi.single_apply]

@[simp]
theorem PolytopicLPVAgent.evalBu_single {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s) (l : Fin s) :
    plant.evalBu (Pi.single l 1) = plant.Bu l := by
  ext i j
  simp [PolytopicLPVAgent.evalBu_apply, Pi.single_apply]

@[simp]
theorem PolytopicLPVAgent.evalCy_single {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s) (l : Fin s) :
    plant.evalCy (Pi.single l 1) = plant.Cy l := by
  ext i j
  simp [PolytopicLPVAgent.evalCy_apply, Pi.single_apply]

/-- Block-diagonal matrix $\mathrm{diag}(M_1, \dots, M_N)$ on `V × Fin p → V × Fin q`. -/
def blockDiagAgent {V : Type*} [DecidableEq V] {p q : ℕ}
    (M : V → Matrix (Fin p) (Fin q) ℝ) :
    Matrix (V × Fin p) (V × Fin q) ℝ :=
  Matrix.of fun (v, i) (u, j) ↦ if v = u then M v i j else 0

/-- Entrywise evaluation of `blockDiagAgent`. -/
@[simp]
theorem blockDiagAgent_apply {V : Type*} [DecidableEq V] {p q : ℕ}
    (M : V → Matrix (Fin p) (Fin q) ℝ) (v u : V) (i : Fin p) (j : Fin q) :
    blockDiagAgent M (v, i) (u, j) = if v = u then M v i j else 0 :=
  by rfl

/-- Action of `blockDiagAgent M` on a stacked vector `Function.uncurry x`. -/
theorem blockDiagAgent_mulVec_uncurry {V : Type*} [Fintype V] [DecidableEq V] {p q : ℕ}
    (M : V → Matrix (Fin p) (Fin q) ℝ) (x : V → Fin q → ℝ) (v : V) (i : Fin p) :
    (blockDiagAgent M *ᵥ Function.uncurry x) (v, i) = (M v *ᵥ x v) i := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp_rw [Function.uncurry_apply_pair]
  have hterm : ∀ u : V, (∑ j : Fin q, blockDiagAgent M (v, i) (u, j) * x u j) =
      if v = u then (M v *ᵥ x v) i else 0 := by
    intro u
    by_cases hvu : v = u
    · subst hvu
      simp [Matrix.mulVec, dotProduct]
    · simp [hvu]
  rw [Finset.sum_congr rfl fun u _ ↦ hterm u, Finset.sum_ite_eq]
  split_ifs with hm
  · rfl
  · exact absurd (Finset.mem_univ v) hm

/-- Stacked block-diagonal state matrix $\check{A}(\theta_k)$. -/
def stackedA {V : Type*} [DecidableEq V] {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s) (α : V → Fin s → ℝ) :
    Matrix (V × Fin nx) (V × Fin nx) ℝ :=
  blockDiagAgent (fun v ↦ plant.evalA (α v))

/-- Definitional unfolding of `stackedA`. -/
theorem stackedA_def {V : Type*} [DecidableEq V] {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s) (α : V → Fin s → ℝ) :
    stackedA plant α = blockDiagAgent (fun v ↦ plant.evalA (α v)) :=
  by rfl

/-- Stacked block-diagonal disturbance matrix $\check{B}_w(\theta_k)$. -/
def stackedBw {V : Type*} [DecidableEq V] {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s) (α : V → Fin s → ℝ) :
    Matrix (V × Fin nx) (V × Fin nw) ℝ :=
  blockDiagAgent (fun v ↦ plant.evalBw (α v))

/-- Definitional unfolding of `stackedBw`. -/
theorem stackedBw_def {V : Type*} [DecidableEq V] {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s) (α : V → Fin s → ℝ) :
    stackedBw plant α = blockDiagAgent (fun v ↦ plant.evalBw (α v)) :=
  by rfl

/-- Stacked block-diagonal control input matrix $\check{B}_u(\theta_k)$. -/
def stackedBu {V : Type*} [DecidableEq V] {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s) (α : V → Fin s → ℝ) :
    Matrix (V × Fin nx) (V × Fin nu) ℝ :=
  blockDiagAgent (fun v ↦ plant.evalBu (α v))

/-- Definitional unfolding of `stackedBu`. -/
theorem stackedBu_def {V : Type*} [DecidableEq V] {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s) (α : V → Fin s → ℝ) :
    stackedBu plant α = blockDiagAgent (fun v ↦ plant.evalBu (α v)) :=
  by rfl

/-- Stacked block-diagonal output matrix $\check{C}_y(\theta_k)$. -/
def stackedCy {V : Type*} [DecidableEq V] {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s) (α : V → Fin s → ℝ) :
    Matrix (V × Fin ny) (V × Fin nx) ℝ :=
  blockDiagAgent (fun v ↦ plant.evalCy (α v))

/-- Definitional unfolding of `stackedCy`. -/
theorem stackedCy_def {V : Type*} [DecidableEq V] {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s) (α : V → Fin s → ℝ) :
    stackedCy plant α = blockDiagAgent (fun v ↦ plant.evalCy (α v)) :=
  by rfl

/-- Construct a `PolytopicLPVAgent` from affine parameter-dependent matrix families evaluated at
vertices $\theta_1, \dots, \theta_s$. -/
def PolytopicLPVAgent.ofAffine {nθ nx nw nu ny s : ℕ}
    (vertices : Fin s → (Fin nθ → ℝ))
    (A : (Fin nθ → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (Bw : (Fin nθ → ℝ) → Matrix (Fin nx) (Fin nw) ℝ)
    (Bu : (Fin nθ → ℝ) → Matrix (Fin nx) (Fin nu) ℝ)
    (Cy : (Fin nθ → ℝ) → Matrix (Fin ny) (Fin nx) ℝ) :
    PolytopicLPVAgent nθ nx nw nu ny s where
  vertices := vertices
  A := fun l ↦ A (vertices l)
  Bw := fun l ↦ Bw (vertices l)
  Bu := fun l ↦ Bu (vertices l)
  Cy := fun l ↦ Cy (vertices l)

/-- Exact recovery of $A(\theta)$ from convex coordinates in `PolytopicLPVAgent.ofAffine`. -/
theorem PolytopicLPVAgent.evalA_ofAffine {nθ nx nw nu ny s : ℕ}
    (vertices : Fin s → (Fin nθ → ℝ))
    {A : (Fin nθ → ℝ) → Matrix (Fin nx) (Fin nx) ℝ} (hA : IsAffineParamMatrix A)
    (Bw : (Fin nθ → ℝ) → Matrix (Fin nx) (Fin nw) ℝ)
    (Bu : (Fin nθ → ℝ) → Matrix (Fin nx) (Fin nu) ℝ)
    (Cy : (Fin nθ → ℝ) → Matrix (Fin ny) (Fin nx) ℝ)
    {α : Fin s → ℝ} (hα : IsSimplexCoord α) :
    (PolytopicLPVAgent.ofAffine vertices A Bw Bu Cy).evalA α =
      A (∑ l : Fin s, α l • vertices l) :=
  (affineParamMatrix_eval_eq hA vertices hα).symm

/-- Exact recovery of $B_w(\theta)$ from convex coordinates in `PolytopicLPVAgent.ofAffine`. -/
theorem PolytopicLPVAgent.evalBw_ofAffine {nθ nx nw nu ny s : ℕ}
    (vertices : Fin s → (Fin nθ → ℝ))
    (A : (Fin nθ → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    {Bw : (Fin nθ → ℝ) → Matrix (Fin nx) (Fin nw) ℝ} (hBw : IsAffineParamMatrix Bw)
    (Bu : (Fin nθ → ℝ) → Matrix (Fin nx) (Fin nu) ℝ)
    (Cy : (Fin nθ → ℝ) → Matrix (Fin ny) (Fin nx) ℝ)
    {α : Fin s → ℝ} (hα : IsSimplexCoord α) :
    (PolytopicLPVAgent.ofAffine vertices A Bw Bu Cy).evalBw α =
      Bw (∑ l : Fin s, α l • vertices l) :=
  (affineParamMatrix_eval_eq hBw vertices hα).symm

/-- Exact recovery of $B_u(\theta)$ from convex coordinates in `PolytopicLPVAgent.ofAffine`. -/
theorem PolytopicLPVAgent.evalBu_ofAffine {nθ nx nw nu ny s : ℕ}
    (vertices : Fin s → (Fin nθ → ℝ))
    (A : (Fin nθ → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (Bw : (Fin nθ → ℝ) → Matrix (Fin nx) (Fin nw) ℝ)
    {Bu : (Fin nθ → ℝ) → Matrix (Fin nx) (Fin nu) ℝ} (hBu : IsAffineParamMatrix Bu)
    (Cy : (Fin nθ → ℝ) → Matrix (Fin ny) (Fin nx) ℝ)
    {α : Fin s → ℝ} (hα : IsSimplexCoord α) :
    (PolytopicLPVAgent.ofAffine vertices A Bw Bu Cy).evalBu α =
      Bu (∑ l : Fin s, α l • vertices l) :=
  (affineParamMatrix_eval_eq hBu vertices hα).symm

/-- Exact recovery of $C_y(\theta)$ from convex coordinates in `PolytopicLPVAgent.ofAffine`. -/
theorem PolytopicLPVAgent.evalCy_ofAffine {nθ nx nw nu ny s : ℕ}
    (vertices : Fin s → (Fin nθ → ℝ))
    (A : (Fin nθ → ℝ) → Matrix (Fin nx) (Fin nx) ℝ)
    (Bw : (Fin nθ → ℝ) → Matrix (Fin nx) (Fin nw) ℝ)
    (Bu : (Fin nθ → ℝ) → Matrix (Fin nx) (Fin nu) ℝ)
    {Cy : (Fin nθ → ℝ) → Matrix (Fin ny) (Fin nx) ℝ} (hCy : IsAffineParamMatrix Cy)
    {α : Fin s → ℝ} (hα : IsSimplexCoord α) :
    (PolytopicLPVAgent.ofAffine vertices A Bw Bu Cy).evalCy α =
      Cy (∑ l : Fin s, α l • vertices l) :=
  (affineParamMatrix_eval_eq hCy vertices hα).symm

end PolytopicAgent

/-! ### 3. Formation Error, Event-Trigger Condition, Performance Filter, and Closed-Loop MAS -/

section ClosedLoopSystem

/-- Local estimated formation error for agent $i$:
$\hat{\eta}_k^i = \sum_{j \in \mathcal{N}_i} ((r_k^i - \hat{y}_k^i) - (r_k^j - \hat{y}_k^j))$. -/
def estFormationError {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {ny : ℕ} (r yhat : V → Fin ny → ℝ) (i : V) : Fin ny → ℝ :=
  fun c ↦ ∑ j ∈ G.neighborFinset i, ((r i c - yhat i c) - (r j c - yhat j c))

/-- Definitional unfolding of `estFormationError`. -/
theorem estFormationError_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {ny : ℕ} (r yhat : V → Fin ny → ℝ) (i : V) (c : Fin ny) :
    estFormationError G r yhat i c =
      ∑ j ∈ G.neighborFinset i, ((r i c - yhat i c) - (r j c - yhat j c)) :=
  by rfl

/-- True formation error $\eta_k = \mathcal{L}_{(n_y)} (r_k - y_k)$. -/
def trueFormationError {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {ny : ℕ} (r y : V → Fin ny → ℝ) : V → Fin ny → ℝ :=
  estFormationError G r y

/-- Kronecker Laplacian identity for `estFormationError`:
$\hat{\eta}_k = \mathcal{L}_{(n_y)}(r_k - \hat{y}_k)$. -/
theorem estFormationError_eq_kronEye_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ny : ℕ} (r yhat : V → Fin ny → ℝ) :
    Function.uncurry (estFormationError G r yhat) =
      kronEye (G.lapMatrix ℝ) ny *ᵥ Function.uncurry (r - yhat) := by
  ext ⟨i, c⟩
  rw [Function.uncurry_apply_pair, estFormationError_def, kronEye_mulVec_uncurry]
  simp only [Pi.sub_apply]
  have hrow := G.lapMatrix_mulVec_apply (R := ℝ) i (fun u ↦ r u c - yhat u c)
  simp only [Matrix.mulVec, dotProduct] at hrow
  rw [hrow, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rfl

/-- Block-row Kronecker formula
$\hat{\eta}_k^i = (q_i^\top \mathcal{L})_{(n_y)} (r_k - \hat{y}_k)$. -/
theorem estFormationError_eq_unitVec_kron {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ny : ℕ} (r yhat : V → Fin ny → ℝ)
    (i : V) (c : Fin ny) :
    estFormationError G r yhat i c =
      ((Matrix.kroneckerMap (· * ·)
        (Matrix.replicateRow (Fin 1) (Pi.single i (1 : ℝ)) * G.lapMatrix ℝ)
        (1 : Matrix (Fin ny) (Fin ny) ℝ)) *ᵥ Function.uncurry (r - yhat)) (0, c) := by
  rw [unitVec_kronEye_mulVec]
  have h := congr_fun (estFormationError_eq_kronEye_mulVec G r yhat) (i, c)
  rw [Function.uncurry_apply_pair, kronEye_mulVec_uncurry] at h
  exact h

/-- Output estimation error $e_k^i = \hat{y}_k^i - y_k^i$. -/
def estError {V : Type*} {ny : ℕ} (yhat y : V → Fin ny → ℝ) : V → Fin ny → ℝ :=
  yhat - y

/-- Entrywise evaluation of `estError`. -/
@[simp]
theorem estError_apply {V : Type*} {ny : ℕ} (yhat y : V → Fin ny → ℝ) (i : V) (c : Fin ny) :
    estError yhat y i c = yhat i c - y i c :=
  by rfl

/-- Local event-trigger condition
$(e_k^i)^\top e_k^i \le \sigma (\hat{\eta}_k^i)^\top \hat{\eta}_k^i$ for every agent $i \in V$. -/
def SatisfiesEventTrigger {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {ny : ℕ} (σ : ℝ) (r y yhat : V → Fin ny → ℝ) : Prop :=
  ∀ i : V, vecNormSq (estError yhat y i) ≤ σ * vecNormSq (estFormationError G r yhat i)

/-- Stacked quadratic event-trigger bound
$e_k^\top e_k \le \sigma \hat{\eta}_k^\top \hat{\eta}_k$. -/
theorem agentVecNormSq_estError_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ny : ℕ} {σ : ℝ} {r y yhat : V → Fin ny → ℝ}
    (het : SatisfiesEventTrigger G σ r y yhat) :
    agentVecNormSq (estError yhat y) ≤ σ * agentVecNormSq (estFormationError G r yhat) := by
  rw [agentVecNormSq_def, agentVecNormSq_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ het i

/-- Gain-scheduled vertex state-feedback controller $(F_x^l, F_\zeta^l)$ for $l = 1, \dots, s$. -/
@[ext]
structure GainScheduledController (nx nu ny s : ℕ) where
  /-- Vertex state feedback matrices $F_x^l \in \mathbb{R}^{n_u \times n_x}$. -/
  Fx : Fin s → Matrix (Fin nu) (Fin nx) ℝ
  /-- Vertex integrator feedback matrices $F_\zeta^l \in \mathbb{R}^{n_u \times n_y}$. -/
  Fzeta : Fin s → Matrix (Fin nu) (Fin ny) ℝ

/-- Scheduled state feedback gain $F_x(\theta_k^i) = \sum_{l=1}^s \alpha_l(\theta_k^i) F_x^l$. -/
def GainScheduledController.evalFx {nx nu ny s : ℕ}
    (ctrl : GainScheduledController nx nu ny s) (α : Fin s → ℝ) :
    Matrix (Fin nu) (Fin nx) ℝ :=
  ∑ l : Fin s, α l • ctrl.Fx l

/-- Definitional unfolding of `GainScheduledController.evalFx`. -/
theorem GainScheduledController.evalFx_def {nx nu ny s : ℕ}
    (ctrl : GainScheduledController nx nu ny s) (α : Fin s → ℝ) :
    ctrl.evalFx α = ∑ l : Fin s, α l • ctrl.Fx l :=
  by rfl

@[simp]
theorem GainScheduledController.evalFx_apply {nx nu ny s : ℕ}
    (ctrl : GainScheduledController nx nu ny s) (α : Fin s → ℝ) (i : Fin nu) (j : Fin nx) :
    ctrl.evalFx α i j = ∑ l : Fin s, α l * ctrl.Fx l i j := by
  simp [GainScheduledController.evalFx, Matrix.sum_apply]

/-- Scheduled integrator feedback gain
$F_\zeta(\theta_k^i) = \sum_{l=1}^s \alpha_l(\theta_k^i) F_\zeta^l$. -/
def GainScheduledController.evalFzeta {nx nu ny s : ℕ}
    (ctrl : GainScheduledController nx nu ny s) (α : Fin s → ℝ) :
    Matrix (Fin nu) (Fin ny) ℝ :=
  ∑ l : Fin s, α l • ctrl.Fzeta l

/-- Definitional unfolding of `GainScheduledController.evalFzeta`. -/
theorem GainScheduledController.evalFzeta_def {nx nu ny s : ℕ}
    (ctrl : GainScheduledController nx nu ny s) (α : Fin s → ℝ) :
    ctrl.evalFzeta α = ∑ l : Fin s, α l • ctrl.Fzeta l :=
  by rfl

@[simp]
theorem GainScheduledController.evalFzeta_apply {nx nu ny s : ℕ}
    (ctrl : GainScheduledController nx nu ny s) (α : Fin s → ℝ) (i : Fin nu) (j : Fin ny) :
    ctrl.evalFzeta α i j = ∑ l : Fin s, α l * ctrl.Fzeta l i j := by
  simp [GainScheduledController.evalFzeta, Matrix.sum_apply]

@[simp]
theorem GainScheduledController.evalFx_single {nx nu ny s : ℕ}
    (ctrl : GainScheduledController nx nu ny s) (l : Fin s) :
    ctrl.evalFx (Pi.single l 1) = ctrl.Fx l := by
  ext i j
  simp [GainScheduledController.evalFx_apply, Pi.single_apply]

@[simp]
theorem GainScheduledController.evalFzeta_single {nx nu ny s : ℕ}
    (ctrl : GainScheduledController nx nu ny s) (l : Fin s) :
    ctrl.evalFzeta (Pi.single l 1) = ctrl.Fzeta l := by
  ext i j
  simp [GainScheduledController.evalFzeta_apply, Pi.single_apply]

/-- Local control input $u_k^i = F_\zeta(\theta_k^i)\zeta_k^i + F_x(\theta_k^i)x_k^i$. -/
def agentControlInput {nx nu ny s : ℕ} (ctrl : GainScheduledController nx nu ny s)
    (α : Fin s → ℝ) (x : Fin nx → ℝ) (zeta : Fin ny → ℝ) : Fin nu → ℝ :=
  ctrl.evalFzeta α *ᵥ zeta + ctrl.evalFx α *ᵥ x

/-- Definitional unfolding of `agentControlInput`. -/
theorem agentControlInput_def {nx nu ny s : ℕ} (ctrl : GainScheduledController nx nu ny s)
    (α : Fin s → ℝ) (x : Fin nx → ℝ) (zeta : Fin ny → ℝ) :
    agentControlInput ctrl α x zeta = ctrl.evalFzeta α *ᵥ zeta + ctrl.evalFx α *ᵥ x :=
  by rfl

/-- Impulse response $w_z(k)$ of the strictly proper first-order filter
$W_z(z) = \frac{\beta_z}{z + \alpha_z}$: $w_z(0) = 0$ and $w_z(m+1) = (-\alpha_z)^m \beta_z$. -/
def filterImpulse (αz βz : ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => (-αz) ^ m * βz

/-- Discrete convolution $(w_z * \eta)_k = \sum_{j=0}^{k-1} (-\alpha_z)^{k-1-j} \beta_z \eta_j$. -/
def filterConvolution {V : Type*} {ny : ℕ} (αz βz : ℝ)
    (η : ℕ → V → Fin ny → ℝ) (k : ℕ) (v : V) (c : Fin ny) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), filterImpulse αz βz (k - j) * η j v c

/-- State-space update of the local filter state:
$\tilde{z}_{k+1} = -\alpha_z \tilde{z}_k + \beta_z r_k - \beta_z y_k$. -/
def filterStateNext {V : Type*} {ny : ℕ} (αz βz : ℝ)
    (ztilde r y : V → Fin ny → ℝ) (v : V) : Fin ny → ℝ :=
  (-αz) • ztilde v + βz • r v - βz • y v

/-- Definitional unfolding of `filterStateNext`. -/
theorem filterStateNext_def {V : Type*} {ny : ℕ} (αz βz : ℝ)
    (ztilde r y : V → Fin ny → ℝ) (v : V) :
    filterStateNext αz βz ztilde r y v = (-αz) • ztilde v + βz • r v - βz • y v :=
  by rfl

/-- Performance output $z_k = \mathcal{L}_{(n_y)} \tilde{z}_k$. -/
def perfOutput {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ny : ℕ} (ztilde : V → Fin ny → ℝ) : V → Fin ny → ℝ :=
  Function.curry (kronEye (G.lapMatrix ℝ) ny *ᵥ Function.uncurry ztilde)

/-- Definitional unfolding of `perfOutput`. -/
theorem perfOutput_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ny : ℕ} (ztilde : V → Fin ny → ℝ) :
    perfOutput G ztilde =
      Function.curry (kronEye (G.lapMatrix ℝ) ny *ᵥ Function.uncurry ztilde) :=
  by rfl

/-- Closed-form recursion for $\tilde{z}_k$ when $\tilde{z}_0 = 0$. -/
private theorem filterState_eq_sum {V : Type*} {ny : ℕ} (αz βz : ℝ)
    (ztilde r y : ℕ → V → Fin ny → ℝ) (hz0 : ztilde 0 = 0)
    (hstep : ∀ k, ztilde (k + 1) = filterStateNext αz βz (ztilde k) (r k) (y k))
    (k : ℕ) (v : V) (c : Fin ny) :
    ztilde k v c =
      ∑ j ∈ Finset.range k, (-αz) ^ (k - 1 - j) * βz * (r j v c - y j v c) := by
  induction k with
  | zero => simp [hz0]
  | succ k ih =>
    rw [hstep k, filterStateNext]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ih]
    have hkk : k + 1 - 1 - k = 0 := by omega
    rw [Finset.sum_range_succ, hkk, pow_zero, one_mul, Finset.mul_sum]
    have hshift : ∀ j ∈ Finset.range k,
        (-αz) * ((-αz) ^ (k - 1 - j) * βz * (r j v c - y j v c)) =
          (-αz) ^ (k - j) * βz * (r j v c - y j v c) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hexp : k - j = (k - 1 - j) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    have hrhs : ∀ j ∈ Finset.range k,
        (-αz) ^ (k + 1 - 1 - j) * βz * (r j v c - y j v c) =
          (-αz) ^ (k - j) * βz * (r j v c - y j v c) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hexp : k + 1 - 1 - j = k - j := by omega
      rw [hexp]
    rw [Finset.sum_congr rfl hshift, Finset.sum_congr rfl hrhs]
    ring

/-- Equivalence between the state-space filter realization
$\tilde{z}_{k+1} = -\alpha_z \tilde{z}_k + \beta_z r_k - \beta_z y_k$,
$z_k = \mathcal{L}_{(n_y)} \tilde{z}_k$ and the discrete convolution
$z_k = w_z(k) * \mathcal{L}_{(n_y)}(r_k - y_k)$. -/
theorem perfOutput_eq_filterConvolution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ny : ℕ} (αz βz : ℝ)
    (ztilde r y : ℕ → V → Fin ny → ℝ) (hz0 : ztilde 0 = 0)
    (hstep : ∀ k, ztilde (k + 1) = filterStateNext αz βz (ztilde k) (r k) (y k))
    (k : ℕ) (v : V) (c : Fin ny) :
    perfOutput G (ztilde k) v c =
      filterConvolution αz βz (fun j ↦ trueFormationError G (r j) (y j)) k v c := by
  rw [perfOutput, Function.curry_apply, kronEye_mulVec_uncurry]
  simp_rw [filterState_eq_sum αz βz ztilde r y hz0 hstep k _ c, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [filterConvolution, Finset.sum_range_succ, Nat.sub_self, filterImpulse, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hexp : k - j = (k - 1 - j) + 1 := by omega
  rw [hexp, filterImpulse]
  have heta := congr_fun (estFormationError_eq_kronEye_mulVec G (r j) (y j)) (v, c)
  rw [Function.uncurry_apply_pair, kronEye_mulVec_uncurry] at heta
  rw [trueFormationError, heta, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [Pi.sub_apply]
  ring

/-- Index type for the stacked closed-loop state vector
$\psi_k = [x_k^\top \;\; \zeta_k^\top \;\; \tilde{z}_k^\top]^\top$. -/
abbrev StateIdx (V : Type*) (nx ny : ℕ) :=
  (V × Fin nx) ⊕ (V × Fin ny) ⊕ (V × Fin ny)

/-- Index type for the stacked exogenous input vector
$f_k = [r_k^\top \;\; w_k^\top]^\top$. -/
abbrev ExogIdx (V : Type*) (ny nw : ℕ) :=
  (V × Fin ny) ⊕ (V × Fin nw)

/-- Pack agent state $x$, integrator state $\zeta$, and filter state $\tilde{z}$ into a single
stacked vector $\psi_k : \mathrm{StateIdx}\;V\;n_x\;n_y \to \mathbb{R}$. -/
def packState {V : Type*} {nx ny : ℕ}
    (x : V → Fin nx → ℝ) (zeta ztilde : V → Fin ny → ℝ) : StateIdx V nx ny → ℝ :=
  Sum.elim (Function.uncurry x) (Sum.elim (Function.uncurry zeta) (Function.uncurry ztilde))

/-- Definitional unfolding of `packState`. -/
theorem packState_def {V : Type*} {nx ny : ℕ}
    (x : V → Fin nx → ℝ) (zeta ztilde : V → Fin ny → ℝ) :
    packState x zeta ztilde =
      Sum.elim (Function.uncurry x)
        (Sum.elim (Function.uncurry zeta) (Function.uncurry ztilde)) :=
  by rfl

@[simp]
theorem packState_inl {V : Type*} {nx ny : ℕ}
    (x : V → Fin nx → ℝ) (zeta ztilde : V → Fin ny → ℝ) (p : V × Fin nx) :
    packState x zeta ztilde (Sum.inl p) = Function.uncurry x p :=
  by rfl

@[simp]
theorem packState_inr_inl {V : Type*} {nx ny : ℕ}
    (x : V → Fin nx → ℝ) (zeta ztilde : V → Fin ny → ℝ) (p : V × Fin ny) :
    packState x zeta ztilde (Sum.inr (Sum.inl p)) = Function.uncurry zeta p :=
  by rfl

@[simp]
theorem packState_inr_inr {V : Type*} {nx ny : ℕ}
    (x : V → Fin nx → ℝ) (zeta ztilde : V → Fin ny → ℝ) (p : V × Fin ny) :
    packState x zeta ztilde (Sum.inr (Sum.inr p)) = Function.uncurry ztilde p :=
  by rfl

/-- Pack reference $r$ and disturbance $w$ into a single stacked exogenous vector
$f_k : \mathrm{ExogIdx}\;V\;n_y\;n_w \to \mathbb{R}$. -/
def packExog {V : Type*} {ny nw : ℕ}
    (r : V → Fin ny → ℝ) (w : V → Fin nw → ℝ) : ExogIdx V ny nw → ℝ :=
  Sum.elim (Function.uncurry r) (Function.uncurry w)

/-- Definitional unfolding of `packExog`. -/
theorem packExog_def {V : Type*} {ny nw : ℕ}
    (r : V → Fin ny → ℝ) (w : V → Fin nw → ℝ) :
    packExog r w = Sum.elim (Function.uncurry r) (Function.uncurry w) :=
  by rfl

/-- Stacked open-loop state matrix $\bar{A}_{\text{OL}}(\theta_k)$ in eq. (15) (`e:INny`). -/
def stackedAOL {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s) (α : V → Fin s → ℝ) (αz βz : ℝ) :
    Matrix (StateIdx V nx ny) (StateIdx V nx ny) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | Sum.inl v, Sum.inl u => stackedA plant α v u
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr (Sum.inl v), Sum.inl u => -(kronEye (G.lapMatrix ℝ) ny * stackedCy plant α) v u
    | Sum.inr (Sum.inl v), Sum.inr (Sum.inl u) => if v = u then 1 else 0
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => 0
    | Sum.inr (Sum.inr v), Sum.inl u => (-βz) * stackedCy plant α v u
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr v), Sum.inr (Sum.inr u) => if v = u then -αz else 0

/-- Stacked control input matrix
$\bar{B}_F(\theta_k) = [\check{B}_u(\theta_k)^\top \;\; 0 \;\; 0]^\top$ in eq. (15) (`e:INny`).
-/
def stackedBF {V : Type*} [DecidableEq V] {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s) (α : V → Fin s → ℝ) :
    Matrix (StateIdx V nx ny) (V × Fin nu) ℝ :=
  Matrix.of fun r c ↦ match r with
    | Sum.inl v => stackedBu plant α v c
    | Sum.inr _ => 0

/-- Stacked state-feedback gain matrix
$\bar{F}(\theta_k) = [\check{F}_x(\theta_k) \;\; \check{F}_\zeta(\theta_k) \;\; 0]$ in eq. (15)
(`e:INny`). -/
def stackedF {V : Type*} [DecidableEq V] {nx nu ny s : ℕ}
    (ctrl : GainScheduledController nx nu ny s) (α : V → Fin s → ℝ) :
    Matrix (V × Fin nu) (StateIdx V nx ny) ℝ :=
  Matrix.of fun r c ↦ match c with
    | Sum.inl v => blockDiagAgent (fun a ↦ ctrl.evalFx (α a)) r v
    | Sum.inr (Sum.inl v) => blockDiagAgent (fun a ↦ ctrl.evalFzeta (α a)) r v
    | Sum.inr (Sum.inr _) => 0

/-- Stacked closed-loop state matrix $\bar{A}_{\text{CL}}(\theta_k)$ in eq. (13) (`e:Dynbig`)
and eq. (15) (`e:INny`). -/
def stackedACL {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s)
    (ctrl : GainScheduledController nx nu ny s) (α : V → Fin s → ℝ) (αz βz : ℝ) :
    Matrix (StateIdx V nx ny) (StateIdx V nx ny) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | Sum.inl v, Sum.inl u =>
        (stackedA plant α + stackedBu plant α * blockDiagAgent (fun a ↦ ctrl.evalFx (α a))) v u
    | Sum.inl v, Sum.inr (Sum.inl u) =>
        (stackedBu plant α * blockDiagAgent (fun a ↦ ctrl.evalFzeta (α a))) v u
    | Sum.inl _, Sum.inr (Sum.inr _) => 0
    | Sum.inr (Sum.inl v), Sum.inl u => -(kronEye (G.lapMatrix ℝ) ny * stackedCy plant α) v u
    | Sum.inr (Sum.inl v), Sum.inr (Sum.inl u) => if v = u then 1 else 0
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => 0
    | Sum.inr (Sum.inr v), Sum.inl u => (-βz) * stackedCy plant α v u
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr v), Sum.inr (Sum.inr u) => if v = u then -αz else 0

/-- Equivalence $\bar{A}_{\text{CL}}(\theta_k) = \bar{A}_{\text{OL}}(\theta_k) +
\bar{B}_F(\theta_k)\bar{F}(\theta_k)$ (eq. 15, `e:INny`). -/
theorem stackedACL_eq_add_mul {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s)
    (ctrl : GainScheduledController nx nu ny s) (α : V → Fin s → ℝ) (αz βz : ℝ) :
    stackedACL G plant ctrl α αz βz =
      stackedAOL G plant α αz βz + stackedBF plant α * stackedF ctrl α := by
  ext r c
  rcases r with r | (r | r) <;> rcases c with c | (c | c)
  · simp [stackedACL, stackedAOL, stackedBF, stackedF, Matrix.mul_apply]
  · simp [stackedACL, stackedAOL, stackedBF, stackedF, Matrix.mul_apply]
  · simp [stackedACL, stackedAOL, stackedBF, stackedF, Matrix.mul_apply]
  · simp [stackedACL, stackedAOL, stackedBF, stackedF, Matrix.mul_apply]
  · simp [stackedACL, stackedAOL, stackedBF, stackedF, Matrix.mul_apply]
  · simp [stackedACL, stackedAOL, stackedBF, stackedF, Matrix.mul_apply]
  · simp [stackedACL, stackedAOL, stackedBF, stackedF, Matrix.mul_apply]
  · simp [stackedACL, stackedAOL, stackedBF, stackedF, Matrix.mul_apply]
  · simp [stackedACL, stackedAOL, stackedBF, stackedF, Matrix.mul_apply]

/-- Stacked estimation-error input matrix $\bar{B}_e = [0 \;\; -\mathcal{L}_{(n_y)} \;\; 0]^\top$.
-/
def stackedBe {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (nx ny : ℕ) :
    Matrix (StateIdx V nx ny) (V × Fin ny) ℝ :=
  Matrix.of fun r c ↦ match r with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl v) => -(kronEye (G.lapMatrix ℝ) ny v c)
    | Sum.inr (Sum.inr _) => 0

/-- Stacked exogenous input matrix $\bar{B}_f(\theta_k)$ in eqs. (13)–(14)
(`e:Dynbig`–`e:Dynsmll`). -/
def stackedBf {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s) (α : V → Fin s → ℝ) (βz : ℝ) :
    Matrix (StateIdx V nx ny) (ExogIdx V ny nw) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | Sum.inl _, Sum.inl _ => 0
    | Sum.inl v, Sum.inr w => stackedBw plant α v w
    | Sum.inr (Sum.inl v), Sum.inl u => kronEye (G.lapMatrix ℝ) ny v u
    | Sum.inr (Sum.inl _), Sum.inr _ => 0
    | Sum.inr (Sum.inr v), Sum.inl u => if v = u then βz else 0
    | Sum.inr (Sum.inr _), Sum.inr _ => 0

/-- Stacked output matrix $\bar{C}_{\hat{\eta}}(\theta_k) =
[-\mathcal{L}_{(n_y)}\check{C}_y(\theta_k) \;\; 0 \;\; 0]$. -/
def stackedCeta {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s) (α : V → Fin s → ℝ) :
    Matrix (V × Fin ny) (StateIdx V nx ny) ℝ :=
  Matrix.of fun r c ↦ match c with
    | Sum.inl v => -(kronEye (G.lapMatrix ℝ) ny * stackedCy plant α) r v
    | Sum.inr _ => 0

/-- Stacked feedthrough matrix $\bar{D}_{\hat{\eta} e} = -\mathcal{L}_{(n_y)}$. -/
def stackedDetae {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ny : ℕ) :
    Matrix (V × Fin ny) (V × Fin ny) ℝ :=
  -kronEye (G.lapMatrix ℝ) ny

/-- Stacked feedthrough matrix $\bar{D}_{\hat{\eta} f} = [\mathcal{L}_{(n_y)} \;\; 0]$. -/
def stackedDetaf {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ny nw : ℕ) :
    Matrix (V × Fin ny) (ExogIdx V ny nw) ℝ :=
  Matrix.of fun r c ↦ match c with
    | Sum.inl u => kronEye (G.lapMatrix ℝ) ny r u
    | Sum.inr _ => 0

/-- Stacked performance output matrix $\bar{C}_z = [0 \;\; 0 \;\; \mathcal{L}_{(n_y)}]$. -/
def stackedCz {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (nx ny : ℕ) :
    Matrix (V × Fin ny) (StateIdx V nx ny) ℝ :=
  Matrix.of fun r c ↦ match c with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr v) => kronEye (G.lapMatrix ℝ) ny r v

/-- Combined closed-loop system matrix $\bar{H}(\theta_k)$ in eqs. (13)–(14)
(`e:Dynbig`–`e:Dynsmll`). -/
def closedLoopBigMatrix {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s)
    (ctrl : GainScheduledController nx nu ny s) (α : V → Fin s → ℝ) (αz βz : ℝ) :
    Matrix (StateIdx V nx ny) (StateIdx V nx ny) ℝ ×
      Matrix (StateIdx V nx ny) (V × Fin ny) ℝ ×
      Matrix (StateIdx V nx ny) (ExogIdx V ny nw) ℝ ×
      Matrix (V × Fin ny) (StateIdx V nx ny) ℝ ×
      Matrix (V × Fin ny) (V × Fin ny) ℝ ×
      Matrix (V × Fin ny) (ExogIdx V ny nw) ℝ ×
      Matrix (V × Fin ny) (StateIdx V nx ny) ℝ :=
  (stackedACL G plant ctrl α αz βz,
   stackedBe G nx ny,
   stackedBf G plant α βz,
   stackedCeta G plant α,
   stackedDetae G ny,
   stackedDetaf G ny nw,
   stackedCz G nx ny)

/-- Discrete-time closed-loop trajectory of the $N$-agent polytopic LPV MAS governed by
eqs. (1), (4), (6), (7), and (11). -/
structure ClosedLoopTrajectory (V : Type*) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {nθ nx nw nu ny s : ℕ} (plant : PolytopicLPVAgent nθ nx nw nu ny s)
    (ctrl : GainScheduledController nx nu ny s) (αz βz : ℝ) where
  /-- Simplex coordinates $\alpha_l(\theta_k^i)$ at step $k$ and agent $i$. -/
  alpha : ℕ → V → Fin s → ℝ
  /-- Simplex validity at every step and agent. -/
  alpha_simplex : ∀ k v, IsSimplexCoord (alpha k v)
  /-- Agent state trajectory $x_k^i \in \mathbb{R}^{n_x}$. -/
  x : ℕ → V → Fin nx → ℝ
  /-- Integrated formation error $\zeta_k^i \in \mathbb{R}^{n_y}$. -/
  zeta : ℕ → V → Fin ny → ℝ
  /-- Performance filter state $\tilde{z}_k^i \in \mathbb{R}^{n_y}$. -/
  ztilde : ℕ → V → Fin ny → ℝ
  /-- Estimated output $\hat{y}_k^i \in \mathbb{R}^{n_y}$. -/
  yhat : ℕ → V → Fin ny → ℝ
  /-- Reference trajectory $r_k^i \in \mathbb{R}^{n_y}$. -/
  r : ℕ → V → Fin ny → ℝ
  /-- Disturbance trajectory $w_k^i \in \mathbb{R}^{n_w}$. -/
  w : ℕ → V → Fin nw → ℝ
  /-- State transition $x_{k+1}^i = A(\theta_k^i)x_k^i + B_w(\theta_k^i)w_k^i +
  B_u(\theta_k^i)u_k^i$. -/
  x_step : ∀ k v, x (k + 1) v =
    plant.evalA (alpha k v) *ᵥ x k v + plant.evalBw (alpha k v) *ᵥ w k v +
      plant.evalBu (alpha k v) *ᵥ agentControlInput ctrl (alpha k v) (x k v) (zeta k v)
  /-- Integrator transition $\zeta_{k+1}^i = \zeta_k^i + \hat{\eta}_k^i$. -/
  zeta_step : ∀ k v, zeta (k + 1) v =
    zeta k v + estFormationError G (r k) (yhat k) v
  /-- Performance filter transition
  $\tilde{z}_{k+1}^i = -\alpha_z \tilde{z}_k^i + \beta_z r_k^i - \beta_z y_k^i$. -/
  ztilde_step : ∀ k v, ztilde (k + 1) v =
    filterStateNext αz βz (ztilde k) (r k) (fun u ↦ plant.evalCy (alpha k u) *ᵥ x k u) v

/-- Output signal $y_k^i = C_y(\theta_k^i) x_k^i$ along a `ClosedLoopTrajectory`. -/
def ClosedLoopTrajectory.y {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {nθ nx nw nu ny s : ℕ} {plant : PolytopicLPVAgent nθ nx nw nu ny s}
    {ctrl : GainScheduledController nx nu ny s} {αz βz : ℝ}
    (traj : ClosedLoopTrajectory V G plant ctrl αz βz) (k : ℕ) (v : V) : Fin ny → ℝ :=
  plant.evalCy (traj.alpha k v) *ᵥ traj.x k v

/-- Definitional unfolding of `ClosedLoopTrajectory.y`. -/
theorem ClosedLoopTrajectory.y_def {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ} {plant : PolytopicLPVAgent nθ nx nw nu ny s}
    {ctrl : GainScheduledController nx nu ny s} {αz βz : ℝ}
    (traj : ClosedLoopTrajectory V G plant ctrl αz βz) (k : ℕ) (v : V) :
    traj.y k v = plant.evalCy (traj.alpha k v) *ᵥ traj.x k v :=
  by rfl

/-- Estimated formation error $\hat{\eta}_k$ along a `ClosedLoopTrajectory`. -/
def ClosedLoopTrajectory.etaHat {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ} {plant : PolytopicLPVAgent nθ nx nw nu ny s}
    {ctrl : GainScheduledController nx nu ny s} {αz βz : ℝ}
    (traj : ClosedLoopTrajectory V G plant ctrl αz βz) (k : ℕ) : V → Fin ny → ℝ :=
  estFormationError G (traj.r k) (traj.yhat k)

/-- Definitional unfolding of `ClosedLoopTrajectory.etaHat`. -/
theorem ClosedLoopTrajectory.etaHat_def {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ} {plant : PolytopicLPVAgent nθ nx nw nu ny s}
    {ctrl : GainScheduledController nx nu ny s} {αz βz : ℝ}
    (traj : ClosedLoopTrajectory V G plant ctrl αz βz) (k : ℕ) :
    traj.etaHat k = estFormationError G (traj.r k) (traj.yhat k) :=
  by rfl

/-- Output estimation error $e_k = \hat{y}_k - y_k$ along a `ClosedLoopTrajectory`. -/
def ClosedLoopTrajectory.err {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ} {plant : PolytopicLPVAgent nθ nx nw nu ny s}
    {ctrl : GainScheduledController nx nu ny s} {αz βz : ℝ}
    (traj : ClosedLoopTrajectory V G plant ctrl αz βz) (k : ℕ) : V → Fin ny → ℝ :=
  estError (traj.yhat k) (traj.y k)

/-- Definitional unfolding of `ClosedLoopTrajectory.err`. -/
theorem ClosedLoopTrajectory.err_def {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ} {plant : PolytopicLPVAgent nθ nx nw nu ny s}
    {ctrl : GainScheduledController nx nu ny s} {αz βz : ℝ}
    (traj : ClosedLoopTrajectory V G plant ctrl αz βz) (k : ℕ) :
    traj.err k = estError (traj.yhat k) (traj.y k) :=
  by rfl

/-- Performance output $z_k = \mathcal{L}_{(n_y)} \tilde{z}_k$ along a `ClosedLoopTrajectory`. -/
def ClosedLoopTrajectory.z {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ} {plant : PolytopicLPVAgent nθ nx nw nu ny s}
    {ctrl : GainScheduledController nx nu ny s} {αz βz : ℝ}
    (traj : ClosedLoopTrajectory V G plant ctrl αz βz) (k : ℕ) : V → Fin ny → ℝ :=
  perfOutput G (traj.ztilde k)

/-- Definitional unfolding of `ClosedLoopTrajectory.z`. -/
theorem ClosedLoopTrajectory.z_def {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ} {plant : PolytopicLPVAgent nθ nx nw nu ny s}
    {ctrl : GainScheduledController nx nu ny s} {αz βz : ℝ}
    (traj : ClosedLoopTrajectory V G plant ctrl αz βz) (k : ℕ) :
    traj.z k = perfOutput G (traj.ztilde k) :=
  by rfl

private lemma mul_blockDiagAgent_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    {p q r : ℕ} (M : Matrix (V × Fin p) (V × Fin q) ℝ)
    (D : V → Matrix (Fin q) (Fin r) ℝ) (x : V → Fin r → ℝ) (v : V) (i : Fin p) :
    ((M * blockDiagAgent D) *ᵥ Function.uncurry x) (v, i) =
      (M *ᵥ Function.uncurry (fun u ↦ D u *ᵥ x u)) (v, i) := by
  rw [← Matrix.mulVec_mulVec]
  congr 1
  ext ⟨u, j⟩
  rw [Function.uncurry_apply_pair, blockDiagAgent_mulVec_uncurry]

private lemma kronEye_mul_stackedCy_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ}
    (plant : PolytopicLPVAgent nθ nx nw nu ny s) (α : V → Fin s → ℝ)
    (x : V → Fin nx → ℝ) (v : V) (c : Fin ny) :
    ((kronEye (G.lapMatrix ℝ) ny * stackedCy plant α) *ᵥ Function.uncurry x) (v, c) =
      ∑ u : V, (G.lapMatrix ℝ) v u * (plant.evalCy (α u) *ᵥ x u) c := by
  rw [stackedCy, mul_blockDiagAgent_mulVec]
  exact kronEye_mulVec_uncurry (G.lapMatrix ℝ) ny (fun u ↦ plant.evalCy (α u) *ᵥ x u) v c

/-- Exact block-matrix equivalence (eqs. 13–14, `e:Dynbig`–`e:Dynsmll`) for every
`ClosedLoopTrajectory`:
$\psi_{k+1} = \bar{A}_{\text{CL}}\psi_k + \bar{B}_e e_k + \bar{B}_f f_k$,
$\hat{\eta}_k = \bar{C}_{\hat{\eta}}\psi_k + \bar{D}_{\hat{\eta} e} e_k +
\bar{D}_{\hat{\eta} f} f_k$,
and $z_k = \bar{C}_z \psi_k$. -/
theorem closedLoopStep_eq_bigMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {nθ nx nw nu ny s : ℕ}
    {plant : PolytopicLPVAgent nθ nx nw nu ny s}
    {ctrl : GainScheduledController nx nu ny s} {αz βz : ℝ}
    (traj : ClosedLoopTrajectory V G plant ctrl αz βz) (k : ℕ) :
    let ψ := packState (traj.x k) (traj.zeta k) (traj.ztilde k)
    let e := Function.uncurry (traj.err k)
    let f := packExog (traj.r k) (traj.w k)
    packState (traj.x (k + 1)) (traj.zeta (k + 1)) (traj.ztilde (k + 1)) =
        stackedACL G plant ctrl (traj.alpha k) αz βz *ᵥ ψ +
          stackedBe G nx ny *ᵥ e +
          stackedBf G plant (traj.alpha k) βz *ᵥ f ∧
      Function.uncurry (traj.etaHat k) =
        stackedCeta G plant (traj.alpha k) *ᵥ ψ +
          stackedDetae G ny *ᵥ e +
          stackedDetaf G ny nw *ᵥ f ∧
      Function.uncurry (traj.z k) =
        stackedCz G nx ny *ᵥ ψ := by
  intro ψ e f
  have heta_decomp : ∀ v c, traj.etaHat k v c =
      ∑ u : V, (G.lapMatrix ℝ) v u *
        (traj.r k u c - (plant.evalCy (traj.alpha k u) *ᵥ traj.x k u) c - traj.err k u c) := by
    intro v c
    have h := congr_fun (estFormationError_eq_kronEye_mulVec G (traj.r k) (traj.yhat k)) (v, c)
    rw [Function.uncurry_apply_pair, kronEye_mulVec_uncurry] at h
    rw [ClosedLoopTrajectory.etaHat, h]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [Pi.sub_apply, ClosedLoopTrajectory.err, estError_apply, ClosedLoopTrajectory.y]
    ring
  refine ⟨?_, ?_, ?_⟩
  · ext idx
    rcases idx with ⟨v, c⟩ | (⟨v, c⟩ | ⟨v, c⟩)
    · simp only [packState, Sum.elim_inl, Function.uncurry_apply_pair, traj.x_step k v,
        Pi.add_apply, agentControlInput, Matrix.mulVec_add]
      have hA : (stackedA plant (traj.alpha k) *ᵥ Function.uncurry (traj.x k)) (v, c) =
          (plant.evalA (traj.alpha k v) *ᵥ traj.x k v) c :=
        blockDiagAgent_mulVec_uncurry (fun a ↦ plant.evalA (traj.alpha k a)) (traj.x k) v c
      have hBuFx : ((stackedBu plant (traj.alpha k) *
          blockDiagAgent (fun a ↦ ctrl.evalFx (traj.alpha k a))) *ᵥ
          Function.uncurry (traj.x k)) (v, c) =
          (plant.evalBu (traj.alpha k v) *ᵥ (ctrl.evalFx (traj.alpha k v) *ᵥ traj.x k v)) c := by
        rw [stackedBu, mul_blockDiagAgent_mulVec]
        exact blockDiagAgent_mulVec_uncurry (fun a ↦ plant.evalBu (traj.alpha k a))
          (fun a ↦ ctrl.evalFx (traj.alpha k a) *ᵥ traj.x k a) v c
      have hBuFz : ((stackedBu plant (traj.alpha k) *
          blockDiagAgent (fun a ↦ ctrl.evalFzeta (traj.alpha k a))) *ᵥ
          Function.uncurry (traj.zeta k)) (v, c) =
          (plant.evalBu (traj.alpha k v) *ᵥ
            (ctrl.evalFzeta (traj.alpha k v) *ᵥ traj.zeta k v)) c := by
        rw [stackedBu, mul_blockDiagAgent_mulVec]
        exact blockDiagAgent_mulVec_uncurry (fun a ↦ plant.evalBu (traj.alpha k a))
          (fun a ↦ ctrl.evalFzeta (traj.alpha k a) *ᵥ traj.zeta k a) v c
      have hBw : (stackedBw plant (traj.alpha k) *ᵥ Function.uncurry (traj.w k)) (v, c) =
          (plant.evalBw (traj.alpha k v) *ᵥ traj.w k v) c :=
        blockDiagAgent_mulVec_uncurry (fun a ↦ plant.evalBw (traj.alpha k a)) (traj.w k) v c
      simp only [Matrix.mulVec, dotProduct] at hA hBuFx hBuFz hBw
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, stackedACL, stackedBe, stackedBf,
        ψ, e, f, packState, packExog, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, zero_mul,
        Finset.sum_const_zero, add_zero, zero_add]
      have h1 : (∑ x_1 : V × Fin nx,
          (stackedA plant (traj.alpha k) +
            stackedBu plant (traj.alpha k) *
              blockDiagAgent (fun a ↦ ctrl.evalFx (traj.alpha k a))) (v, c) x_1 *
          Function.uncurry (traj.x k) x_1) =
          (plant.evalA (traj.alpha k v) *ᵥ traj.x k v) c +
            (plant.evalBu (traj.alpha k v) *ᵥ
              (ctrl.evalFx (traj.alpha k v) *ᵥ traj.x k v)) c := by
        simp_rw [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
        rw [hA, hBuFx]
        simp only [Matrix.mulVec, dotProduct]
      rw [h1, hBuFz, hBw]
      simp only [Matrix.mulVec, dotProduct]
      ring
    · simp only [packState, Sum.elim_inr, Sum.elim_inl, Function.uncurry_apply_pair,
        traj.zeta_step k v, Pi.add_apply]
      change traj.zeta k v c + traj.etaHat k v c = _
      rw [heta_decomp v c]
      have hLCy := kronEye_mul_stackedCy_mulVec G plant (traj.alpha k) (traj.x k) v c
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, stackedACL, stackedBe, stackedBf,
        ψ, e, f, packState, packExog, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, zero_mul,
        Finset.sum_const_zero, add_zero]
      have h1 : (∑ x_1 : V × Fin nx,
          -(kronEye (G.lapMatrix ℝ) ny * stackedCy plant (traj.alpha k)) (v, c) x_1 *
          Function.uncurry (traj.x k) x_1) =
          -(∑ u : V, (G.lapMatrix ℝ) v u *
            (plant.evalCy (traj.alpha k u) *ᵥ traj.x k u) c) := by
        rw [← hLCy, Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x_1 _ ↦ by ring
      have h2 : (∑ x_1 : V × Fin ny,
          (if (v, c) = x_1 then (1 : ℝ) else 0) * Function.uncurry (traj.zeta k) x_1) =
          traj.zeta k v c := by
        simp
      have h3 : (∑ x_1 : V × Fin ny,
          -kronEye (G.lapMatrix ℝ) ny (v, c) x_1 * Function.uncurry (traj.err k) x_1) =
          -(∑ u : V, (G.lapMatrix ℝ) v u * traj.err k u c) := by
        have hk := kronEye_mulVec_uncurry (G.lapMatrix ℝ) ny (traj.err k) v c
        rw [Matrix.mulVec, dotProduct] at hk
        rw [← hk, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x_1 _ ↦ by ring
      have h4 : (∑ x_1 : V × Fin ny,
          kronEye (G.lapMatrix ℝ) ny (v, c) x_1 * Function.uncurry (traj.r k) x_1) =
          ∑ u : V, (G.lapMatrix ℝ) v u * traj.r k u c :=
        kronEye_mulVec_uncurry (G.lapMatrix ℝ) ny (traj.r k) v c
      rw [h1, h2, h3, h4]
      simp only [Matrix.mulVec, dotProduct]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      ring
    · simp only [packState, Sum.elim_inr, Function.uncurry_apply_pair, traj.ztilde_step k v,
        filterStateNext, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hCy : (stackedCy plant (traj.alpha k) *ᵥ Function.uncurry (traj.x k)) (v, c) =
          (plant.evalCy (traj.alpha k v) *ᵥ traj.x k v) c :=
        blockDiagAgent_mulVec_uncurry (fun a ↦ plant.evalCy (traj.alpha k a)) (traj.x k) v c
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, stackedACL, stackedBe, stackedBf,
        ψ, e, f, packState, packExog, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, zero_mul,
        Finset.sum_const_zero, add_zero, zero_add]
      have h1 : (∑ x_1 : V × Fin nx,
          (-βz * stackedCy plant (traj.alpha k) (v, c) x_1) *
          Function.uncurry (traj.x k) x_1) =
          -βz * (plant.evalCy (traj.alpha k v) *ᵥ traj.x k v) c := by
        rw [← hCy, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x_1 _ ↦ by ring
      have h2 : (∑ x_1 : V × Fin ny,
          (if (v, c) = x_1 then -αz else 0) *
          Function.uncurry (traj.ztilde k) x_1) = -αz * traj.ztilde k v c := by
        simp
      have h3 : (∑ x_1 : V × Fin ny,
          (if (v, c) = x_1 then βz else 0) * Function.uncurry (traj.r k) x_1) =
          βz * traj.r k v c := by
        simp
      rw [h1, h2, h3]
      simp only [Matrix.mulVec, dotProduct]
      ring
  · ext ⟨v, c⟩
    rw [Function.uncurry_apply_pair, heta_decomp v c]
    have hLCy := kronEye_mul_stackedCy_mulVec G plant (traj.alpha k) (traj.x k) v c
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, stackedCeta,
      stackedDetae, stackedDetaf, ψ, e, f, packState, packExog, Matrix.of_apply, Matrix.neg_apply,
      Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero]
    have h1 : (∑ x_1 : V × Fin nx,
        -(kronEye (G.lapMatrix ℝ) ny * stackedCy plant (traj.alpha k)) (v, c) x_1 *
        Function.uncurry (traj.x k) x_1) =
        -(∑ u : V, (G.lapMatrix ℝ) v u *
          (plant.evalCy (traj.alpha k u) *ᵥ traj.x k u) c) := by
      rw [← hLCy, Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x_1 _ ↦ by ring
    have h2 : (∑ x_1 : V × Fin ny,
        -kronEye (G.lapMatrix ℝ) ny (v, c) x_1 * Function.uncurry (traj.err k) x_1) =
        -(∑ u : V, (G.lapMatrix ℝ) v u * traj.err k u c) := by
      have hk := kronEye_mulVec_uncurry (G.lapMatrix ℝ) ny (traj.err k) v c
      rw [Matrix.mulVec, dotProduct] at hk
      rw [← hk, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x_1 _ ↦ by ring
    have h3 : (∑ x_1 : V × Fin ny,
        kronEye (G.lapMatrix ℝ) ny (v, c) x_1 * Function.uncurry (traj.r k) x_1) =
        ∑ u : V, (G.lapMatrix ℝ) v u * traj.r k u c :=
      kronEye_mulVec_uncurry (G.lapMatrix ℝ) ny (traj.r k) v c
    rw [h1, h2, h3]
    simp only [Matrix.mulVec, dotProduct]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    ring
  · ext ⟨v, c⟩
    rw [Function.uncurry_apply_pair, ClosedLoopTrajectory.z, perfOutput, Function.curry_apply,
      kronEye_mulVec_uncurry]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, stackedCz, Matrix.of_apply,
      ψ, packState, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add]
    exact (kronEye_mulVec_uncurry (G.lapMatrix ℝ) ny (traj.ztilde k) v c).symm

end ClosedLoopSystem

end Papers.arxiv_2209_01888

