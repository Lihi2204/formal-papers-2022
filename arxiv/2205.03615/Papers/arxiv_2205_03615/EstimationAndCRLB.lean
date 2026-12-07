module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Lu, Linglong Dai, "Near-Field Channel
   Estimation in Mixed LoS/NLoS Environments for Extremely Large-Scale MIMO Systems",
   arXiv:2205.03615 (v2), https://arxiv.org/abs/2205.03615, DOI:
   https://doi.org/10.1109/TCOMM.2023.3260242. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_03615.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Fintype.Prod

/-!
# Two-Stage Near-Field XL-MIMO Channel Estimation and Cramér-Rao Lower Bound

This module formalizes Section V of Yu Lu and Linglong Dai, *Near-Field Channel Estimation in
Mixed LoS/NLoS Environments for Extremely Large-Scale MIMO Systems* (`arXiv:2205.03615v2`):

1. **Stage 1: LoS path component estimation (Section V-A, Eqs. (28)–(31), Algorithm 1)** —
   column-wise and trace-quadratic expansions of the Frobenius least-squares objective, the
   3D parameter search grid $\Xi$, coarse grid minimization, and coordinate-wise gradient
   refinement with monotone objective decrease.
2. **Stage 2: NLoS path components estimation (Section V-B, Eqs. (32)–(34), Algorithm 2)** —
   residual extraction after LoS cancellation, 1D-to-2D polar support index equivalence,
   transmitter and receiver sensing matrices, matrix-based orthogonal matching pursuit (OMP),
   and combined channel reconstruction $\hat{\mathbf{H}} = \hat{\mathbf{H}}_{\mathrm{LoS}} +
   \hat{\mathbf{H}}_{\mathrm{NLoS}}$.
3. **Cramér-Rao lower bound derivation (Section V-C, Eqs. (35)–(45))** — Kronecker
   vectorization identity (`vec_mul_mul_eq_kronecker_mulVec`), real/imaginary system decoupling
   (`real_sensing_split`), Gaussian Fisher information matrix via second-order directional
   derivatives (`gaussianLogLik_neg_hessian_eq_fisher`), Kronecker Gramian inversion and trace
   factorization (`kronecker_gramian_eq`, `kronecker_gramian_inv`,
   `trace_kronecker_gramian_inv`), spectral lower bound for $\mathrm{Tr}(\mathbf{A}^{-1})$ of
   positive-definite Hermitian matrices (`posDef_trace_inv_ge`), and the closed-form CRLB with
   equality characterization (`crlb_lower_bound`, `crlb_eq_iff_orthogonal`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2205_03615

open scoped Matrix Kronecker ComplexConjugate Matrix.Norms.Frobenius ComplexOrder

public section

/-! ### Section V-A: Stage 1 LoS Path Component Estimation -/

private theorem frobenius_norm_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) : ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := by
  have hnonneg : 0 ≤ ∑ i : m, ∑ j : n, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Real.rpow_nonneg (norm_nonneg _) _
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
  norm_num

/-- Column-wise Frobenius objective expansion
$G(\mathbf{H}) = \sum_{m=1}^{M} \|\mathbf{y}_m - \mathbf{W}\mathbf{H}\mathbf{p}_m\|_2^2$
(Section V-A, Eq. (29)). -/
theorem losObjective_eq_sum_col_normSq {NrRF N₁ N₂ M : ℕ}
    (Y : Matrix (Fin NrRF) (Fin M) ℂ) (W : Matrix (Fin NrRF) (Fin N₂) ℂ)
    (H : Matrix (Fin N₂) (Fin N₁) ℂ) (P : Matrix (Fin N₁) (Fin M) ℂ) :
    losObjective Y W H P =
      ∑ m : Fin M, ∑ r : Fin NrRF, ‖Y r m - (W * H * P) r m‖ ^ 2 := by
  rw [losObjective_def, frobenius_norm_sq, Finset.sum_comm]
  simp only [Matrix.sub_apply]

private theorem complex_normSq_sub_eq (z w : ℂ) :
    ‖z - w‖ ^ 2 = Complex.re (star w * w) + ‖z‖ ^ 2 - 2 * Complex.re (star w * z) := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub]
  have h1 : Complex.normSq w = (star w * w).re := by simp [Complex.normSq_apply]
  have h2 : (z * star w).re = (star w * z).re := by rw [mul_comm]
  change Complex.normSq z + Complex.normSq w - 2 * (z * star w).re = _
  linarith

private lemma re_trace_conj_mul_eq {NrRF N₁ N₂ M : ℕ}
    (W : Matrix (Fin NrRF) (Fin N₂) ℂ) (H : Matrix (Fin N₂) (Fin N₁) ℂ)
    (P : Matrix (Fin N₁) (Fin M) ℂ) (Z : Matrix (Fin NrRF) (Fin M) ℂ) :
    Complex.re (((W * H * P)ᴴ * Z).trace) =
      ∑ m : Fin M, ∑ r : Fin NrRF, Complex.re (star ((W * H * P) r m) * Z r m) := by
  have htr : ((W * H * P)ᴴ * Z).trace =
      ∑ m : Fin M, ∑ r : Fin NrRF, star ((W * H * P) r m) * Z r m := by
    simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Matrix.mul_apply]
    simp [Matrix.conjTranspose_apply]
  rw [htr, Complex.re_sum]
  exact Finset.sum_congr rfl fun m _ => Complex.re_sum _ _

/-- Quadratic trace expansion of the LoS least-squares objective
$G(\mathbf{H}) = \mathrm{Re}\,\mathrm{Tr}(\mathbf{P}^H\mathbf{H}^H\mathbf{W}^H\mathbf{W}
\mathbf{H}\mathbf{P}) + \|\mathbf{Y}\|_F^2 -
2\,\mathrm{Re}\,\mathrm{Tr}(\mathbf{P}^H\mathbf{H}^H\mathbf{W}^H\mathbf{Y})$
(Section V-A, Eqs. (29)–(30)). -/
theorem losObjective_eq_quadratic {NrRF N₁ N₂ M : ℕ}
    (Y : Matrix (Fin NrRF) (Fin M) ℂ) (W : Matrix (Fin NrRF) (Fin N₂) ℂ)
    (H : Matrix (Fin N₂) (Fin N₁) ℂ) (P : Matrix (Fin N₁) (Fin M) ℂ) :
    losObjective Y W H P =
      Complex.re ((Pᴴ * Hᴴ * Wᴴ * W * H * P).trace) + ‖Y‖ ^ 2 -
        2 * Complex.re ((Pᴴ * Hᴴ * Wᴴ * Y).trace) := by
  have h1 : Pᴴ * Hᴴ * Wᴴ * W * H * P = (W * H * P)ᴴ * (W * H * P) := by
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have h2 : Pᴴ * Hᴴ * Wᴴ * Y = (W * H * P)ᴴ * Y := by
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [losObjective_eq_sum_col_normSq, h1, h2, re_trace_conj_mul_eq, re_trace_conj_mul_eq,
    frobenius_norm_sq, Finset.sum_comm (f := fun i j => ‖Y i j‖ ^ 2)]
  simp_rw [complex_normSq_sub_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- One-dimensional uniform grid $\{x_{\min} + k \frac{x_{\max} - x_{\min}}{S} :
0 \le k \le S\}$ for coarse parameter search (Section V-A, Eq. (28) and Algorithm 1). -/
noncomputable def axisGrid (lo hi : ℝ) (steps : ℕ) : Finset ℝ :=
  (Finset.range (steps + 1)).image fun k : ℕ => lo + (k : ℝ) * ((hi - lo) / (steps : ℝ))

theorem axisGrid_nonempty (lo hi : ℝ) (steps : ℕ) : (axisGrid lo hi steps).Nonempty :=
  ⟨lo, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ steps), by simp⟩⟩

/-- Three-dimensional coarse parameter search grid $\Xi$ over $(r, \theta, \varphi)$
(Section V-A, Eq. (28)). -/
noncomputable def parameterGrid (rMin rMax θMin θMax φMin φMax : ℝ)
    (rSteps θSteps φSteps : ℕ) : Finset (ℝ × ℝ × ℝ) :=
  axisGrid rMin rMax rSteps ×ˢ (axisGrid θMin θMax θSteps ×ˢ axisGrid φMin φMax φSteps)

theorem parameterGrid_nonempty (rMin rMax θMin θMax φMin φMax : ℝ)
    (rSteps θSteps φSteps : ℕ) :
    (parameterGrid rMin rMax θMin θMax φMin φMax rSteps θSteps φSteps).Nonempty :=
  (axisGrid_nonempty rMin rMax rSteps).product
    ((axisGrid_nonempty θMin θMax θSteps).product (axisGrid_nonempty φMin φMax φSteps))

/-- LoS objective evaluated at geometric parameters $(r, \theta, \varphi)$
(Section V-A, Eq. (28)). -/
noncomputable def losParamObjective {NrRF N₁ N₂ M : ℕ}
    (Y : Matrix (Fin NrRF) (Fin M) ℂ) (W : Matrix (Fin NrRF) (Fin N₂) ℂ)
    (P : Matrix (Fin N₁) (Fin M) ℂ) (d lam r θ φ : ℝ) : ℝ :=
  losObjective Y W (losChannelMatrix N₁ N₂ r θ φ d lam) P

theorem losParamObjective_def {NrRF N₁ N₂ M : ℕ}
    (Y : Matrix (Fin NrRF) (Fin M) ℂ) (W : Matrix (Fin NrRF) (Fin N₂) ℂ)
    (P : Matrix (Fin N₁) (Fin M) ℂ) (d lam r θ φ : ℝ) :
    losParamObjective Y W P d lam r θ φ =
      losObjective Y W (losChannelMatrix N₁ N₂ r θ φ d lam) P := by
  unfold losParamObjective; rfl

/-- Coarse on-grid parameter minimizer $(r^{\mathrm{int}}, \theta^{\mathrm{int}},
\varphi^{\mathrm{int}}) \in \Xi$ minimizing $G(r, \theta, \varphi)$ over a nonempty grid $\Xi$
(Section V-A, Algorithm 1, Steps 1–4). -/
noncomputable def coarseGridSearch {NrRF N₁ N₂ M : ℕ}
    (Y : Matrix (Fin NrRF) (Fin M) ℂ) (W : Matrix (Fin NrRF) (Fin N₂) ℂ)
    (P : Matrix (Fin N₁) (Fin M) ℂ) (d lam : ℝ)
    (Ξ : Finset (ℝ × ℝ × ℝ)) (hΞ : Ξ.Nonempty) : ℝ × ℝ × ℝ :=
  Classical.choose
    (Finset.exists_min_image Ξ (fun p => losParamObjective Y W P d lam p.1 p.2.1 p.2.2) hΞ)

theorem coarseGridSearch_mem {NrRF N₁ N₂ M : ℕ}
    (Y : Matrix (Fin NrRF) (Fin M) ℂ) (W : Matrix (Fin NrRF) (Fin N₂) ℂ)
    (P : Matrix (Fin N₁) (Fin M) ℂ) (d lam : ℝ)
    (Ξ : Finset (ℝ × ℝ × ℝ)) (hΞ : Ξ.Nonempty) :
    coarseGridSearch Y W P d lam Ξ hΞ ∈ Ξ :=
  (Classical.choose_spec
    (Finset.exists_min_image Ξ (fun p => losParamObjective Y W P d lam p.1 p.2.1 p.2.2) hΞ)).1

theorem coarseGridSearch_le {NrRF N₁ N₂ M : ℕ}
    (Y : Matrix (Fin NrRF) (Fin M) ℂ) (W : Matrix (Fin NrRF) (Fin N₂) ℂ)
    (P : Matrix (Fin N₁) (Fin M) ℂ) (d lam : ℝ)
    (Ξ : Finset (ℝ × ℝ × ℝ)) (hΞ : Ξ.Nonempty) (p : ℝ × ℝ × ℝ) (hp : p ∈ Ξ) :
    let q := coarseGridSearch Y W P d lam Ξ hΞ
    losObjective Y W (losChannelMatrix N₁ N₂ q.1 q.2.1 q.2.2 d lam) P ≤
      losObjective Y W (losChannelMatrix N₁ N₂ p.1 p.2.1 p.2.2 d lam) P :=
  (Classical.choose_spec
    (Finset.exists_min_image Ξ
      (fun q => losParamObjective Y W P d lam q.1 q.2.1 q.2.2) hΞ)).2 p hp

/-- Single coordinate-wise gradient descent refinement step updating $(r, \theta, \varphi)$
with step sizes $(\eta_r, \eta_\theta, \eta_\varphi)$ (Section V-A, Eqs. (31a)–(31c) and
Algorithm 1, Steps 6–8). -/
noncomputable def losCoordRefineStep {NrRF N₁ N₂ M : ℕ}
    (Y : Matrix (Fin NrRF) (Fin M) ℂ) (W : Matrix (Fin NrRF) (Fin N₂) ℂ)
    (P : Matrix (Fin N₁) (Fin M) ℂ) (d lam ηr ηθ ηφ : ℝ)
    (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let (r, θ, φ) := p
  (r - ηr * deriv (fun r' => losParamObjective Y W P d lam r' θ φ) r,
   θ - ηθ * deriv (fun θ' => losParamObjective Y W P d lam r θ' φ) θ,
   φ - ηφ * deriv (fun φ' => losParamObjective Y W P d lam r θ φ') φ)

/-- $I$-step iterative coordinate-wise gradient descent refinement starting from initial
parameter estimate $p_0$ (Section V-A, Algorithm 1, Steps 5–14). -/
noncomputable def losCoordRefineIter {NrRF N₁ N₂ M : ℕ}
    (Y : Matrix (Fin NrRF) (Fin M) ℂ) (W : Matrix (Fin NrRF) (Fin N₂) ℂ)
    (P : Matrix (Fin N₁) (Fin M) ℂ) (d lam ηr ηθ ηφ : ℝ) :
    ℕ → (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ
  | 0, p => p
  | k + 1, p =>
      losCoordRefineStep Y W P d lam ηr ηθ ηφ (losCoordRefineIter Y W P d lam ηr ηθ ηφ k p)

/-- Monotone non-increasing objective value across $I$ refinement iterations under the
step-size descent condition of Section V-A. -/
theorem losCoordRefineIter_le {NrRF N₁ N₂ M : ℕ}
    (Y : Matrix (Fin NrRF) (Fin M) ℂ) (W : Matrix (Fin NrRF) (Fin N₂) ℂ)
    (P : Matrix (Fin N₁) (Fin M) ℂ) (d lam ηr ηθ ηφ : ℝ)
    (p₀ : ℝ × ℝ × ℝ) (I : ℕ)
    (hstep : ∀ k < I,
      let q := losCoordRefineIter Y W P d lam ηr ηθ ηφ k p₀
      let q' := losCoordRefineStep Y W P d lam ηr ηθ ηφ q
      losParamObjective Y W P d lam q'.1 q'.2.1 q'.2.2 ≤
        losParamObjective Y W P d lam q.1 q.2.1 q.2.2) :
    let pI := losCoordRefineIter Y W P d lam ηr ηθ ηφ I p₀
    losParamObjective Y W P d lam pI.1 pI.2.1 pI.2.2 ≤
      losParamObjective Y W P d lam p₀.1 p₀.2.1 p₀.2.2 := by
  induction I with
  | zero => exact le_rfl
  | succ k ih =>
      exact le_trans (hstep k (Nat.lt_succ_self k)) (ih fun j hj => hstep j (Nat.lt_succ_of_lt hj))

/-! ### Section V-B: Stage 2 NLoS Path Components Estimation -/

/-- Residual received pilot matrix $\mathbf{Y}_{\mathrm{NLoS}} = \mathbf{Y} -
\mathbf{W}\hat{\mathbf{H}}_{\mathrm{LoS}}\mathbf{P}$ after subtracting the estimated LoS
component (Section V-B, Eq. (32)). -/
def nlosResidual {NrRF N₁ N₂ M : ℕ}
    (Y : Matrix (Fin NrRF) (Fin M) ℂ) (W : Matrix (Fin NrRF) (Fin N₂) ℂ)
    (HLoS : Matrix (Fin N₂) (Fin N₁) ℂ) (P : Matrix (Fin N₁) (Fin M) ℂ) :
    Matrix (Fin NrRF) (Fin M) ℂ :=
  Y - W * HLoS * P

theorem nlosResidual_def {NrRF N₁ N₂ M : ℕ}
    (Y : Matrix (Fin NrRF) (Fin M) ℂ) (W : Matrix (Fin NrRF) (Fin N₂) ℂ)
    (HLoS : Matrix (Fin N₂) (Fin N₁) ℂ) (P : Matrix (Fin N₁) (Fin M) ℂ) :
    nlosResidual Y W HLoS P = Y - W * HLoS * P := by
  unfold nlosResidual; rfl

/-- When the LoS estimate is exact, the residual equals
$\mathbf{W}\mathbf{H}_{\mathrm{NLoS}}\mathbf{P} + \mathbf{N}$ (Section V-B, Eq. (33)). -/
theorem nlosResidual_of_exact {NrRF N₁ N₂ M : ℕ}
    {Y N : Matrix (Fin NrRF) (Fin M) ℂ} {W : Matrix (Fin NrRF) (Fin N₂) ℂ}
    {HLoS HNLoS : Matrix (Fin N₂) (Fin N₁) ℂ} {P : Matrix (Fin N₁) (Fin M) ℂ}
    (hY : Y = W * (HLoS + HNLoS) * P + N) :
    nlosResidual Y W HLoS P = W * HNLoS * P + N := by
  rw [nlosResidual_def, hY, Matrix.mul_add, Matrix.add_mul]
  abel

/-- Equivalence between 2D polar grid support pairs $\mathrm{Fin}\,S_1 \times \mathrm{Fin}\,S_2$
and flattened 1D support indices $\mathrm{Fin}(S_1 S_2)$ (Section V-B, Algorithm 2, Step 3). -/
def supportIndexEquiv (S₁ S₂ : ℕ) : Fin S₁ × Fin S₂ ≃ Fin (S₁ * S₂) :=
  finProdFinEquiv

/-- Transmitter-side polar sensing matrix $\mathbf{A}_t = \mathbf{D}_t^H \mathbf{P}$
(Section V-B, Algorithm 2 Initialization). -/
def ompTxSensingMatrix {N₁ S₁ M : ℕ}
    (Dt : Matrix (Fin N₁) (Fin S₁) ℂ) (P : Matrix (Fin N₁) (Fin M) ℂ) :
    Matrix (Fin S₁) (Fin M) ℂ :=
  Dtᴴ * P

/-- Receiver-side polar sensing matrix $\mathbf{A}_r = \mathbf{W} \mathbf{D}_r$
(Section V-B, Algorithm 2 Initialization). -/
def ompRxSensingMatrix {NrRF N₂ S₂ : ℕ}
    (W : Matrix (Fin NrRF) (Fin N₂) ℂ) (Dr : Matrix (Fin N₂) (Fin S₂) ℂ) :
    Matrix (Fin NrRF) (Fin S₂) ℂ :=
  W * Dr

/-- Vectorized rank-one dictionary atom $\mathbf{a}_t(s_1, :)^T \otimes \mathbf{a}_r(:, s_2)$
for support index $(s_1, s_2) \in \mathrm{Fin}\,S_1 \times \mathrm{Fin}\,S_2$
(Section V-B, Algorithm 2, Step 5). -/
def ompAtom {NrRF S₁ S₂ M : ℕ}
    (Ar : Matrix (Fin NrRF) (Fin S₂) ℂ) (At : Matrix (Fin S₁) (Fin M) ℂ)
    (ω : Fin S₁ × Fin S₂) : Fin M × Fin NrRF → ℂ :=
  vectorize (Matrix.of fun r m => Ar r ω.2 * At ω.1 m)

/-- Active dictionary submatrix restricted to the selected support set $\Omega$
(Section V-B, Algorithm 2, Step 5). -/
def ompSubDict {NrRF S₁ S₂ M : ℕ}
    (Ar : Matrix (Fin NrRF) (Fin S₂) ℂ) (At : Matrix (Fin S₁) (Fin M) ℂ)
    (Ω : Finset (Fin S₁ × Fin S₂)) : Matrix (Fin M × Fin NrRF) Ω ℂ :=
  fun idx ω => ompAtom Ar At ω.1 idx

/-- Least-squares polar-domain estimate $\hat{\mathbf{H}}_A$ supported on $\Omega$
(Section V-B, Algorithm 2, Steps 6–7). -/
noncomputable def ompLeastSquares {NrRF S₁ S₂ M : ℕ}
    (YNLoS : Matrix (Fin NrRF) (Fin M) ℂ)
    (Ar : Matrix (Fin NrRF) (Fin S₂) ℂ) (At : Matrix (Fin S₁) (Fin M) ℂ)
    (Ω : Finset (Fin S₁ × Fin S₂)) : Matrix (Fin S₂) (Fin S₁) ℂ :=
  let AΩ := ompSubDict Ar At Ω
  let hΩ : Ω → ℂ := (AΩᴴ * AΩ)⁻¹ *ᵥ (AΩᴴ *ᵥ vectorize YNLoS)
  fun s₂ s₁ => if h : (s₁, s₂) ∈ Ω then hΩ ⟨(s₁, s₂), h⟩ else 0

/-- Single OMP iteration updating the support set $\Omega$, least-squares sparse matrix
$\hat{\mathbf{H}}_A$, and residual $\mathbf{R}$ (Section V-B, Algorithm 2, Steps 2–8). -/
noncomputable def ompStep {NrRF S₁ S₂ M : ℕ}
    (YNLoS : Matrix (Fin NrRF) (Fin M) ℂ)
    (Ar : Matrix (Fin NrRF) (Fin S₂) ℂ) (At : Matrix (Fin S₁) (Fin M) ℂ)
    (state : Finset (Fin S₁ × Fin S₂) × Matrix (Fin S₂) (Fin S₁) ℂ ×
      Matrix (Fin NrRF) (Fin M) ℂ) :
    Finset (Fin S₁ × Fin S₂) × Matrix (Fin S₂) (Fin S₁) ℂ ×
      Matrix (Fin NrRF) (Fin M) ℂ :=
  let (Ω, HA, R) := state
  if hne : (Finset.univ : Finset (Fin S₁ × Fin S₂)).Nonempty then
    let C := Arᴴ * R * Atᴴ
    let ωStar := Classical.choose
      (Finset.exists_max_image Finset.univ (fun ω : Fin S₁ × Fin S₂ => ‖C ω.2 ω.1‖ ^ 2) hne)
    let Ω' := insert ωStar Ω
    let HA' := ompLeastSquares YNLoS Ar At Ω'
    (Ω', HA', YNLoS - Ar * HA' * At)
  else
    (Ω, HA, R)

/-- Matrix-based OMP algorithm for NLoS channel estimation over $L$ iterations
(Section V-B, Algorithm 2, Steps 1–10). -/
noncomputable def ompEstimate {NrRF N₁ N₂ S₁ S₂ M : ℕ}
    (YNLoS : Matrix (Fin NrRF) (Fin M) ℂ) (P : Matrix (Fin N₁) (Fin M) ℂ)
    (W : Matrix (Fin NrRF) (Fin N₂) ℂ) (Dr : Matrix (Fin N₂) (Fin S₂) ℂ)
    (Dt : Matrix (Fin N₁) (Fin S₁) ℂ) (L : ℕ) : Matrix (Fin N₂) (Fin N₁) ℂ :=
  let Ar := ompRxSensingMatrix W Dr
  let At := ompTxSensingMatrix Dt P
  let init : Finset (Fin S₁ × Fin S₂) × Matrix (Fin S₂) (Fin S₁) ℂ ×
      Matrix (Fin NrRF) (Fin M) ℂ := (∅, 0, YNLoS)
  polarMIMOChannel Dr Dt (Nat.iterate (ompStep YNLoS Ar At) L init).2.1

theorem ompEstimate_zero {NrRF N₁ N₂ S₁ S₂ M : ℕ}
    (YNLoS : Matrix (Fin NrRF) (Fin M) ℂ) (P : Matrix (Fin N₁) (Fin M) ℂ)
    (W : Matrix (Fin NrRF) (Fin N₂) ℂ) (Dr : Matrix (Fin N₂) (Fin S₂) ℂ)
    (Dt : Matrix (Fin N₁) (Fin S₁) ℂ) :
    ompEstimate YNLoS P W Dr Dt 0 = 0 := by
  simp [ompEstimate, polarMIMOChannel_def]

/-- Combined two-stage channel estimate
$\hat{\mathbf{H}} = \hat{\mathbf{H}}_{\mathrm{LoS}} + \hat{\mathbf{H}}_{\mathrm{NLoS}}$
(Section V-B, Eq. (34)). -/
def combinedChannelEstimate {N₁ N₂ : ℕ}
    (hatHLoS hatHNLoS : Matrix (Fin N₂) (Fin N₁) ℂ) : Matrix (Fin N₂) (Fin N₁) ℂ :=
  hatHLoS + hatHNLoS

theorem combinedChannelEstimate_def {N₁ N₂ : ℕ}
    (hatHLoS hatHNLoS : Matrix (Fin N₂) (Fin N₁) ℂ) :
    combinedChannelEstimate hatHLoS hatHNLoS = hatHLoS + hatHNLoS := by
  unfold combinedChannelEstimate; rfl

/-! ### Section V-C: Cramér-Rao Lower Bound -/

/-- Kronecker vectorization identity
$\mathrm{vec}(\mathbf{W}\mathbf{H}\mathbf{P}) = (\mathbf{P}^T \otimes \mathbf{W})
\mathrm{vec}(\mathbf{H})$ over any commutative semiring (Section V-C, Eq. (35)). -/
theorem vec_mul_mul_eq_kronecker_mulVec {R : Type*} [CommSemiring R]
    {l m n p : Type*} [Fintype m] [Fintype n]
    (W : Matrix l m R) (H : Matrix m n R) (P : Matrix n p R) :
    vectorize (W * H * P) = (Pᵀ ⊗ₖ W) *ᵥ vectorize H := by
  ext ⟨j, i⟩
  simp only [vectorize_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Matrix.kroneckerMap_apply, Matrix.transpose_apply]
  have hrhs : ∑ x : n × m, P x.1 j * W i x.2 * vectorize H x =
      ∑ r : n, ∑ k : m, P r j * W i k * H k r := by
    rw [Fintype.sum_prod_type (f := fun x : n × m => P x.1 j * W i x.2 * vectorize H x)]
    simp only [vectorize_apply]
  rw [hrhs]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Real and imaginary decoupling of $\mathbf{y} = \mathbf{Q}\mathbf{h} + \mathbf{n}$
when $\mathbf{Q}$ has real entries (Section V-C, Eq. (36)). -/
theorem real_sensing_split {NrRF N₁ N₂ M : ℕ}
    {Y N : Matrix (Fin NrRF) (Fin M) ℂ} {H : Matrix (Fin N₂) (Fin N₁) ℂ}
    (Q : Matrix (Fin M × Fin NrRF) (Fin N₁ × Fin N₂) ℝ)
    (hY : vectorize Y = (Q.map Complex.ofReal) *ᵥ vectorize H + vectorize N) :
    (Complex.re ∘ vectorize Y =
        Q *ᵥ (Complex.re ∘ vectorize H) + (Complex.re ∘ vectorize N)) ∧
      (Complex.im ∘ vectorize Y =
        Q *ᵥ (Complex.im ∘ vectorize H) + (Complex.im ∘ vectorize N)) := by
  constructor
  · ext i
    have hi := congr_arg Complex.re (congr_fun hY i)
    simpa [Matrix.mulVec, dotProduct, Complex.re_sum, Complex.re_ofReal_mul] using hi
  · ext i
    have hi := congr_arg Complex.im (congr_fun hY i)
    simpa [Matrix.mulVec, dotProduct, Complex.im_sum, Complex.im_ofReal_mul] using hi

/-- Decomposition of squared complex estimation error into real and imaginary squared errors
$\|\hat{\mathbf{h}} - \mathbf{h}\|^2 = \|\hat{\mathbf{h}}_u - \mathbf{h}_u\|^2 +
\|\hat{\mathbf{h}}_v - \mathbf{h}_v\|^2$ (Section V-C, Eq. (37)). -/
theorem complex_err_normSq_eq_re_add_im {ι : Type*} [Fintype ι] (hHat h : ι → ℂ) :
    ∑ i : ι, ‖hHat i - h i‖ ^ 2 =
      ∑ i : ι, (hHat i - h i).re ^ 2 + ∑ i : ι, (hHat i - h i).im ^ 2 := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]

/-- Real multivariate Gaussian log-likelihood
$\ell(\mathbf{h}) = -\frac{d}{2}\ln(2\pi\sigma^2) -
\frac{1}{2\sigma^2} \|\mathbf{y} - \mathbf{Q}\mathbf{h}\|^2$ (Section V-C, Eq. (38)). -/
noncomputable def gaussianLogLik {d p : ℕ} (σsq : ℝ) (y : Fin d → ℝ)
    (Q : Matrix (Fin d) (Fin p) ℝ) (h : Fin p → ℝ) : ℝ :=
  -((d : ℝ) / 2) * Real.log (2 * Real.pi * σsq) -
    (1 / (2 * σsq)) * ∑ k : Fin d, (y k - (Q *ᵥ h) k) ^ 2

theorem gaussianLogLik_def {d p : ℕ} (σsq : ℝ) (y : Fin d → ℝ)
    (Q : Matrix (Fin d) (Fin p) ℝ) (h : Fin p → ℝ) :
    gaussianLogLik σsq y Q h =
      -((d : ℝ) / 2) * Real.log (2 * Real.pi * σsq) -
        (1 / (2 * σsq)) * ∑ k : Fin d, (y k - (Q *ᵥ h) k) ^ 2 := by
  unfold gaussianLogLik; rfl

private lemma mulVec_add_smul_single {d p : ℕ} (Q : Matrix (Fin d) (Fin p) ℝ)
    (h : Fin p → ℝ) (m : Fin p) (t : ℝ) (k : Fin d) :
    (Q *ᵥ (h + t • Pi.single m 1)) k = (Q *ᵥ h) k + t * Q k m := by
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  ring

private lemma hasDerivAt_sub_mulVec_single {d p : ℕ} (y : Fin d → ℝ)
    (Q : Matrix (Fin d) (Fin p) ℝ) (h : Fin p → ℝ) (m : Fin p) (k : Fin d) :
    HasDerivAt (fun t : ℝ => y k - (Q *ᵥ (h + t • Pi.single m 1)) k) (-Q k m) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => (y k - (Q *ᵥ h) k) - Q k m * t) (-(Q k m * 1)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_mul (Q k m)).const_sub (y k - (Q *ᵥ h) k)
  convert h1 using 1
  · ext t; rw [mulVec_add_smul_single]; ring
  · ring

/-- Second-order directional derivative computation of the negative Hessian of the Gaussian
log-likelihood, yielding the Fisher information matrix
$[\mathbf{J}]_{m,n} = -\frac{\partial^2 \ell}{\partial h_m \partial h_n} =
\frac{1}{\sigma^2}[\mathbf{Q}^T\mathbf{Q}]_{m,n}$ (Section V-C, Eqs. (38)–(39)). -/
theorem gaussianLogLik_neg_hessian_eq_fisher {d p : ℕ} {σsq : ℝ} (hσ : σsq ≠ 0)
    (y : Fin d → ℝ) (Q : Matrix (Fin d) (Fin p) ℝ) (h : Fin p → ℝ) (m n : Fin p) :
    (∀ h' : Fin p → ℝ,
      HasDerivAt (fun t : ℝ => gaussianLogLik σsq y Q (h' + t • Pi.single m 1))
        ((1 / σsq) * ∑ k : Fin d, Q k m * (y k - (Q *ᵥ h') k)) 0) ∧
    HasDerivAt
      (fun s : ℝ => -((1 / σsq) * ∑ k : Fin d,
        Q k m * (y k - (Q *ᵥ (h + s • Pi.single n 1)) k)))
      ((1 / σsq) * (Qᵀ * Q) m n) 0 := by
  constructor
  · intro h'
    have hpt : ∀ k : Fin d, HasDerivAt
        (fun t : ℝ => (y k - (Q *ᵥ (h' + t • Pi.single m 1)) k) ^ 2)
        (2 * (y k - (Q *ᵥ h') k) * (-Q k m)) 0 := fun k => by
      convert (hasDerivAt_sub_mulVec_single y Q h' m k).pow 2 using 1
      simp [zero_smul, add_zero]
    have hsum : HasDerivAt
        (fun t : ℝ => ∑ k : Fin d, (y k - (Q *ᵥ (h' + t • Pi.single m 1)) k) ^ 2)
        (∑ k : Fin d, 2 * (y k - (Q *ᵥ h') k) * (-Q k m)) 0 := by
      simpa using HasDerivAt.fun_sum (u := Finset.univ) fun k _ => hpt k
    have hfull : HasDerivAt
        (fun t : ℝ => -((d : ℝ) / 2) * Real.log (2 * Real.pi * σsq) -
          (1 / (2 * σsq)) * ∑ k : Fin d, (y k - (Q *ᵥ (h' + t • Pi.single m 1)) k) ^ 2)
        (0 - (1 / (2 * σsq)) * ∑ k : Fin d, 2 * (y k - (Q *ᵥ h') k) * (-Q k m)) 0 := by
      convert (hasDerivAt_const (0 : ℝ) (-((d : ℝ) / 2) * Real.log (2 * Real.pi * σsq))).sub
        (hsum.const_mul (1 / (2 * σsq))) using 1
    have heqfn : (fun t : ℝ => gaussianLogLik σsq y Q (h' + t • Pi.single m 1)) =
        (fun t : ℝ => -((d : ℝ) / 2) * Real.log (2 * Real.pi * σsq) -
          (1 / (2 * σsq)) * ∑ k : Fin d, (y k - (Q *ᵥ (h' + t • Pi.single m 1)) k) ^ 2) := by
      ext t; rw [gaussianLogLik_def]
    rw [heqfn]
    convert hfull using 1
    have hterm : ∑ k : Fin d, 2 * (y k - (Q *ᵥ h') k) * (-Q k m) =
        (-2) * ∑ k : Fin d, Q k m * (y k - (Q *ᵥ h') k) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [hterm]; field_simp [hσ]; ring
  · have hsum2 : HasDerivAt
        (fun s : ℝ => ∑ k : Fin d, Q k m * (y k - (Q *ᵥ (h + s • Pi.single n 1)) k))
        (∑ k : Fin d, Q k m * (-Q k n)) 0 := by
      simpa using HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
        (hasDerivAt_sub_mulVec_single y Q h n k).const_mul (Q k m)
    have hfull2 : HasDerivAt
        (fun s : ℝ => -((1 / σsq) * ∑ k : Fin d,
          Q k m * (y k - (Q *ᵥ (h + s • Pi.single n 1)) k)))
        (-((1 / σsq) * ∑ k : Fin d, Q k m * (-Q k n))) 0 := by
      convert (hsum2.const_mul (1 / σsq)).neg using 1
    convert hfull2 using 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring

private lemma kronecker_conjTranspose {m n p q : Type*}
    (A : Matrix m n ℂ) (B : Matrix p q ℂ) :
    (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
  ext ⟨j, l⟩ ⟨i, k⟩
  simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul, mul_comm]

/-- Kronecker Gramian identity
$(\mathbf{P}^T \otimes \mathbf{W})^H (\mathbf{P}^T \otimes \mathbf{W}) =
(\mathbf{P}\mathbf{P}^H)^T \otimes (\mathbf{W}^H\mathbf{W})$ (Section V-C, Eq. (40)). -/
theorem kronecker_gramian_eq {NrRF N₁ N₂ M : ℕ}
    (W : Matrix (Fin NrRF) (Fin N₂) ℂ) (P : Matrix (Fin N₁) (Fin M) ℂ) :
    (Pᵀ ⊗ₖ W)ᴴ * (Pᵀ ⊗ₖ W) = (P * Pᴴ)ᵀ ⊗ₖ (Wᴴ * W) := by
  rw [kronecker_conjTranspose, ← Matrix.mul_kronecker_mul, Matrix.transpose_mul]
  rfl

/-- Inverse of the Kronecker Gramian
$((\mathbf{P}^T \otimes \mathbf{W})^H (\mathbf{P}^T \otimes \mathbf{W}))^{-1} =
((\mathbf{P}\mathbf{P}^H)^{-1})^T \otimes (\mathbf{W}^H\mathbf{W})^{-1}$ (Section V-C,
Eq. (40)). -/
theorem kronecker_gramian_inv {NrRF N₁ N₂ M : ℕ}
    {W : Matrix (Fin NrRF) (Fin N₂) ℂ} {P : Matrix (Fin N₁) (Fin M) ℂ}
    (hP : IsUnit (P * Pᴴ)) (hW : IsUnit (Wᴴ * W)) :
    ((Pᵀ ⊗ₖ W)ᴴ * (Pᵀ ⊗ₖ W))⁻¹ = ((P * Pᴴ)⁻¹)ᵀ ⊗ₖ (Wᴴ * W)⁻¹ := by
  rw [kronecker_gramian_eq]
  have hPdet : IsUnit (P * Pᴴ).det := (Matrix.isUnit_iff_isUnit_det _).mp hP
  have hWdet : IsUnit (Wᴴ * W).det := (Matrix.isUnit_iff_isUnit_det _).mp hW
  refine Matrix.inv_eq_right_inv ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hPdet,
    Matrix.mul_nonsing_inv _ hWdet, Matrix.transpose_one, Matrix.one_kronecker_one]

/-- Trace factorization of the inverse Kronecker Gramian
$\mathrm{Tr}(((\mathbf{P}^T \otimes \mathbf{W})^H (\mathbf{P}^T \otimes \mathbf{W}))^{-1}) =
\mathrm{Tr}((\mathbf{P}\mathbf{P}^H)^{-1})\,\mathrm{Tr}((\mathbf{W}^H\mathbf{W})^{-1})$
(Section V-C, Eq. (41)). -/
theorem trace_kronecker_gramian_inv {NrRF N₁ N₂ M : ℕ}
    {W : Matrix (Fin NrRF) (Fin N₂) ℂ} {P : Matrix (Fin N₁) (Fin M) ℂ}
    (hP : IsUnit (P * Pᴴ)) (hW : IsUnit (Wᴴ * W)) :
    ((Pᵀ ⊗ₖ W)ᴴ * (Pᵀ ⊗ₖ W))⁻¹.trace = (P * Pᴴ)⁻¹.trace * (Wᴴ * W)⁻¹.trace := by
  rw [kronecker_gramian_inv hP hW, Matrix.trace_kronecker, Matrix.trace_transpose]

private lemma sum_sq_div_prod_eq {N : ℕ} {lam : Fin N → ℝ} (hpos : ∀ i, 0 < lam i) :
    ∑ i : Fin N, ∑ j : Fin N, (lam i - lam j) ^ 2 / (lam i * lam j) =
      2 * ((∑ i : Fin N, (lam i)⁻¹) * (∑ i : Fin N, lam i) - (N : ℝ) ^ 2) := by
  have hterm : ∀ i j : Fin N,
      (lam i - lam j) ^ 2 / (lam i * lam j) = lam i * (lam j)⁻¹ + (lam i)⁻¹ * lam j - 2 := by
    intro i j; field_simp [(hpos i).ne', (hpos j).ne']; ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- Cauchy-Schwarz reciprocal sum bound
$\left(\sum_{i=1}^N \lambda_i^{-1}\right)\left(\sum_{i=1}^N \lambda_i\right) \ge N^2$
for positive real numbers $\lambda_i > 0$ (Section V-C, Eq. (41)). -/
theorem sum_inv_ge_sq_div_sum {N : ℕ} {lam : Fin N → ℝ} (hpos : ∀ i, 0 < lam i) :
    (N : ℝ) ^ 2 ≤ (∑ i : Fin N, (lam i)⁻¹) * (∑ i : Fin N, lam i) := by
  have hnonneg : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, (lam i - lam j) ^ 2 / (lam i * lam j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      div_nonneg (sq_nonneg _) (mul_pos (hpos i) (hpos j)).le
  rw [sum_sq_div_prod_eq hpos] at hnonneg
  linarith

/-- Equality holds in `sum_inv_ge_sq_div_sum` if and only if all $\lambda_i$ are equal
(Section V-C, Eq. (41)). -/
theorem sum_inv_eq_sq_div_sum_iff {N : ℕ} {lam : Fin N → ℝ} (hpos : ∀ i, 0 < lam i) :
    (∑ i : Fin N, (lam i)⁻¹) * (∑ i : Fin N, lam i) = (N : ℝ) ^ 2 ↔
      ∀ i j : Fin N, lam i = lam j := by
  have hiff : ∑ i : Fin N, ∑ j : Fin N, (lam i - lam j) ^ 2 / (lam i * lam j) = 0 ↔
      ∀ i j : Fin N, lam i = lam j := by
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ =>
      div_nonneg (sq_nonneg _) (mul_pos (hpos i) (hpos j)).le)]
    simp only [Finset.mem_univ, forall_true_left]
    constructor
    · intro h i j
      have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ =>
        div_nonneg (sq_nonneg _) (mul_pos (hpos i) (hpos j')).le)).mp (h i) j (Finset.mem_univ j)
      have hnum : (lam i - lam j) ^ 2 = 0 :=
        (div_eq_zero_iff.mp hij).resolve_right (mul_pos (hpos i) (hpos j)).ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hnum)
    · intro h i; exact Finset.sum_eq_zero fun j _ => by simp [h i j]
  rw [← hiff, sum_sq_div_prod_eq hpos]
  constructor <;> intro h <;> linarith

private lemma posDef_spectral_traces {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.PosDef) :
    Complex.re A.trace = ∑ i : Fin N, hA.1.eigenvalues i ∧
      Complex.re (A⁻¹.trace) = ∑ i : Fin N, (hA.1.eigenvalues i)⁻¹ ∧
      Complex.im (A⁻¹.trace) = 0 := by
  let U : Matrix (Fin N) (Fin N) ℂ := (hA.1.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
  let D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun i => (hA.1.eigenvalues i : ℂ))
  let Dinv : Matrix (Fin N) (Fin N) ℂ :=
    Matrix.diagonal (fun i => ((hA.1.eigenvalues i)⁻¹ : ℂ))
  have hspec : A = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, Function.comp_def] using hA.1.spectral_theorem
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self hA.1.eigenvectorUnitary
  have hU2 : U * star U = 1 := Unitary.coe_mul_star_self hA.1.eigenvectorUnitary
  have hDDinv : D * Dinv = 1 := by
    ext i j; by_cases hij : i = j
    · subst hij
      have hne : (hA.1.eigenvalues i : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (hA.eigenvalues_pos i).ne'
      simp [D, Dinv, mul_inv_cancel₀ hne]
    · simp [D, Dinv, hij]
  have hAinv : A⁻¹ = U * Dinv * star U := by
    refine Matrix.inv_eq_right_inv ?_
    calc
      A * (U * Dinv * star U) = U * (D * ((star U * U) * Dinv)) * star U := by
        rw [hspec]; simp [Matrix.mul_assoc]
      _ = U * (D * Dinv) * star U := by rw [hU1, Matrix.one_mul]
      _ = 1 := by rw [hDDinv, Matrix.mul_one, hU2]
  have htr_conj : ∀ (E : Matrix (Fin N) (Fin N) ℂ), (U * E * star U).trace = E.trace := fun E => by
    calc
      (U * E * star U).trace = (U * (E * star U)).trace := by rw [Matrix.mul_assoc]
      _ = (E * star U * U).trace := Matrix.trace_mul_comm U (E * star U)
      _ = (E * (star U * U)).trace := by rw [Matrix.mul_assoc]
      _ = E.trace := by rw [hU1, Matrix.mul_one]
  have htrA : A.trace = ∑ i : Fin N, (hA.1.eigenvalues i : ℂ) := by
    conv_lhs => rw [hspec]
    rw [htr_conj]; simp [D, Matrix.trace]
  have htrAinv : A⁻¹.trace = ∑ i : Fin N, ((hA.1.eigenvalues i)⁻¹ : ℂ) := by
    conv_lhs => rw [hAinv]
    rw [htr_conj]; simp [Dinv, Matrix.trace]
  exact ⟨by rw [htrA, Complex.re_sum]; simp,
    by rw [htrAinv, Complex.re_sum]; simp,
    by rw [htrAinv, Complex.im_sum]; simp⟩

/-- Spectral trace-inverse lower bound
$\mathrm{Re}\,\mathrm{Tr}(\mathbf{A}^{-1}) \ge \frac{N^2}{\mathrm{Re}\,\mathrm{Tr}(\mathbf{A})}$
for any Hermitian positive-definite matrix $\mathbf{A} \in \mathbb{C}^{N \times N}$, with
equality if and only if $\mathbf{A} = \frac{\mathrm{Re}\,\mathrm{Tr}(\mathbf{A})}{N}
\mathbf{I}_N$ (Section V-C, Eqs. (41)–(42)). -/
theorem posDef_trace_inv_ge {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.PosDef) :
    (N : ℝ) ^ 2 / Complex.re A.trace ≤ Complex.re (A⁻¹.trace) ∧
      (Complex.re (A⁻¹.trace) = (N : ℝ) ^ 2 / Complex.re A.trace ↔
        A = ((Complex.re A.trace / (N : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
  rcases eq_or_ne N 0 with rfl | hN
  · exact ⟨by simp, ⟨fun _ => Subsingleton.elim _ _, fun _ => by simp⟩⟩
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
    obtain ⟨htr, htrInv, _⟩ := posDef_spectral_traces hA
    have htrPos : 0 < Complex.re A.trace := by
      rw [htr]
      exact Finset.sum_pos (fun i _ => hA.eigenvalues_pos i) ⟨⟨0, hNpos⟩, Finset.mem_univ _⟩
    have hcs := sum_inv_ge_sq_div_sum (fun i => hA.eigenvalues_pos i)
    rw [← htrInv, ← htr] at hcs
    refine ⟨(div_le_iff₀ htrPos).mpr hcs, ?_⟩
    conv_lhs =>
      rw [eq_div_iff htrPos.ne', htrInv, htr,
        sum_inv_eq_sq_div_sum_iff (fun i => hA.eigenvalues_pos i)]
    let U : Matrix (Fin N) (Fin N) ℂ := (hA.1.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
    let D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun i => (hA.1.eigenvalues i : ℂ))
    have hspec : A = U * D * star U := by
      simpa [U, D, Unitary.conjStarAlgAut_apply, Function.comp_def] using hA.1.spectral_theorem
    have hU1 : star U * U = 1 := Unitary.coe_star_mul_self hA.1.eigenvectorUnitary
    have hU2 : U * star U = 1 := Unitary.coe_mul_star_self hA.1.eigenvectorUnitary
    constructor
    · intro heq
      let i₀ : Fin N := ⟨0, hNpos⟩
      have htrVal : Complex.re A.trace = (N : ℝ) * hA.1.eigenvalues i₀ := by
        rw [htr]; simp_rw [fun i => heq i i₀]; simp
      have hc : Complex.re A.trace / (N : ℝ) = hA.1.eigenvalues i₀ := by
        rw [htrVal, mul_div_cancel_left₀ _ hNreal.ne']
      have hD : D = ((Complex.re A.trace / (N : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
        ext i j; by_cases hij : i = j
        · subst hij; simp [D, hc, heq i i₀]
        · simp [D, hij]
      exact hspec.trans (by rw [hD, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU2])
    · intro hAeq i j
      have hD : D = ((Complex.re A.trace / (N : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
        calc
          D = (star U * U) * D * (star U * U) := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
          _ = star U * (U * D * star U) * U := by simp [Matrix.mul_assoc]
          _ = star U * A * U := by rw [← hspec]
          _ = star U * (((Complex.re A.trace / (N : ℝ) : ℝ) : ℂ) • 1) * U := by
              conv_lhs => rw [hAeq]
          _ = ((Complex.re A.trace / (N : ℝ) : ℝ) : ℂ) • 1 := by simp [hU1]
      have hi : (hA.1.eigenvalues i : ℂ) = ((Complex.re A.trace / (N : ℝ) : ℝ) : ℂ) := by
        simpa [D] using congr_fun (congr_fun hD i) i
      have hj : (hA.1.eigenvalues j : ℂ) = ((Complex.re A.trace / (N : ℝ) : ℝ) : ℂ) := by
        simpa [D] using congr_fun (congr_fun hD j) j
      exact Complex.ofReal_injective (hi.trans hj.symm)

private lemma posDef_isUnit {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.PosDef) :
    IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det]
  exact IsUnit.mk0 _ hA.det_pos.ne'

private lemma posDef_trace_inv_ge_ratio {N K : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.PosDef) (hK : 0 < K) (htr : Complex.re A.trace = (N : ℝ) * (K : ℝ)) :
    (N : ℝ) / (K : ℝ) ≤ Complex.re (A⁻¹.trace) := by
  have h1 := (posDef_trace_inv_ge hA).1
  rw [htr] at h1
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have heq : (N : ℝ) ^ 2 / ((N : ℝ) * (K : ℝ)) = (N : ℝ) / (K : ℝ) := by
      field_simp [Nat.cast_ne_zero.mpr hN, (Nat.cast_pos.mpr hK).ne']
    rwa [heq] at h1

private lemma posDef_trace_inv_eq_ratio_iff {N K : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.PosDef) (hN : 0 < N) (hK : 0 < K)
    (htr : Complex.re A.trace = (N : ℝ) * (K : ℝ)) :
    Complex.re (A⁻¹.trace) = (N : ℝ) / (K : ℝ) ↔
      A = (K : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  have h1 := (posDef_trace_inv_ge hA).2
  rw [htr] at h1
  have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hnum : (N : ℝ) ^ 2 / ((N : ℝ) * (K : ℝ)) = (N : ℝ) / (K : ℝ) := by
    field_simp [hNne, (Nat.cast_pos.mpr hK).ne']
  have hsc : (((N : ℝ) * (K : ℝ) / (N : ℝ) : ℝ) : ℂ) = (K : ℂ) := by
    rw [mul_div_cancel_left₀ _ hNne, Complex.ofReal_natCast]
  rwa [hnum, hsc] at h1

private lemma kronecker_gramian_inv_trace_re {NrRF N₁ N₂ M : ℕ}
    {W : Matrix (Fin NrRF) (Fin N₂) ℂ} {P : Matrix (Fin N₁) (Fin M) ℂ}
    (hP : (P * Pᴴ).PosDef) (hW : (Wᴴ * W).PosDef) :
    Complex.re (((Pᵀ ⊗ₖ W)ᴴ * (Pᵀ ⊗ₖ W))⁻¹.trace) =
      Complex.re ((P * Pᴴ)⁻¹.trace) * Complex.re ((Wᴴ * W)⁻¹.trace) := by
  rw [trace_kronecker_gramian_inv (posDef_isUnit hP) (posDef_isUnit hW), Complex.mul_re]
  obtain ⟨_, _, himP⟩ := posDef_spectral_traces hP
  obtain ⟨_, _, himW⟩ := posDef_spectral_traces hW
  rw [himP, himW]; ring

/-- Cramér-Rao lower bound inequality: for positive-definite $\mathbf{P}\mathbf{P}^H$ and
$\mathbf{W}^H\mathbf{W}$ with traces $N_1 M$ and $N_2 N_{\mathrm{r}}^{\mathrm{RF}}$, the
per-quadrature CRLB satisfies $\sigma^2 \mathrm{Re}\,\mathrm{Tr}(((\mathbf{P}^T \otimes
\mathbf{W})^H (\mathbf{P}^T \otimes \mathbf{W}))^{-1}) \ge \sigma^2 \frac{N_1 N_2}{M
N_{\mathrm{r}}^{\mathrm{RF}}}$ and the total complex CRLB is at least
$\mathrm{CRLB} = 2\sigma^2 \frac{N_1 N_2}{M N_{\mathrm{r}}^{\mathrm{RF}}}$
(Section V-C, Eqs. (43)–(45)). -/
theorem crlb_lower_bound {NrRF N₁ N₂ M : ℕ} {σsq : ℝ}
    {W : Matrix (Fin NrRF) (Fin N₂) ℂ} {P : Matrix (Fin N₁) (Fin M) ℂ}
    (hσ : 0 < σsq) (hM : 0 < M) (hNrRF : 0 < NrRF)
    (hP : (P * Pᴴ).PosDef) (hW : (Wᴴ * W).PosDef)
    (htrP : Complex.re (P * Pᴴ).trace = (N₁ : ℝ) * (M : ℝ))
    (htrW : Complex.re (Wᴴ * W).trace = (N₂ : ℝ) * (NrRF : ℝ)) :
    σsq * ((N₁ : ℝ) * (N₂ : ℝ) / ((M : ℝ) * (NrRF : ℝ))) ≤
        σsq * Complex.re (((Pᵀ ⊗ₖ W)ᴴ * (Pᵀ ⊗ₖ W))⁻¹.trace) ∧
      crlbClosedForm σsq N₁ N₂ M NrRF ≤
        2 * (σsq * Complex.re (((Pᵀ ⊗ₖ W)ᴴ * (Pᵀ ⊗ₖ W))⁻¹.trace)) := by
  have hgeP := posDef_trace_inv_ge_ratio hP hM htrP
  have hgeW := posDef_trace_inv_ge_ratio hW hNrRF htrW
  have hprod : ((N₁ : ℝ) * (N₂ : ℝ)) / ((M : ℝ) * (NrRF : ℝ)) ≤
      Complex.re (((Pᵀ ⊗ₖ W)ᴴ * (Pᵀ ⊗ₖ W))⁻¹.trace) := by
    rw [kronecker_gramian_inv_trace_re hP hW, ← div_mul_div_comm]
    exact mul_le_mul hgeP hgeW
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (le_trans (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hgeP)
  have hquad := mul_le_mul_of_nonneg_left hprod hσ.le
  refine ⟨hquad, ?_⟩
  rw [crlbClosedForm_def]
  linarith

/-- Equality holds in `crlb_lower_bound` if and only if $\mathbf{P}\mathbf{P}^H = M\mathbf{I}$
and $\mathbf{W}^H\mathbf{W} = N_{\mathrm{r}}^{\mathrm{RF}}\mathbf{I}$, i.e., the rows of
$\mathbf{P}$ and columns of $\mathbf{W}$ are mutually orthogonal with uniform energy
(Section V-C, Eq. (44)). -/
theorem crlb_eq_iff_orthogonal {NrRF N₁ N₂ M : ℕ} {σsq : ℝ}
    {W : Matrix (Fin NrRF) (Fin N₂) ℂ} {P : Matrix (Fin N₁) (Fin M) ℂ}
    (hσ : 0 < σsq) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hM : 0 < M) (hNrRF : 0 < NrRF)
    (hP : (P * Pᴴ).PosDef) (hW : (Wᴴ * W).PosDef)
    (htrP : Complex.re (P * Pᴴ).trace = (N₁ : ℝ) * (M : ℝ))
    (htrW : Complex.re (Wᴴ * W).trace = (N₂ : ℝ) * (NrRF : ℝ)) :
    (2 * (σsq * Complex.re (((Pᵀ ⊗ₖ W)ᴴ * (Pᵀ ⊗ₖ W))⁻¹.trace)) =
        crlbClosedForm σsq N₁ N₂ M NrRF) ↔
      (P * Pᴴ = (M : ℂ) • (1 : Matrix (Fin N₁) (Fin N₁) ℂ) ∧
        Wᴴ * W = (NrRF : ℂ) • (1 : Matrix (Fin N₂) (Fin N₂) ℂ)) := by
  have hgeP := posDef_trace_inv_ge_ratio hP hM htrP
  have hgeW := posDef_trace_inv_ge_ratio hW hNrRF htrW
  rw [crlbClosedForm_def, kronecker_gramian_inv_trace_re hP hW,
    ← posDef_trace_inv_eq_ratio_iff hP hN₁ hM htrP,
    ← posDef_trace_inv_eq_ratio_iff hW hN₂ hNrRF htrW]
  set a := Complex.re ((P * Pᴴ)⁻¹.trace)
  set b := Complex.re ((Wᴴ * W)⁻¹.trace)
  set a₀ := (N₁ : ℝ) / (M : ℝ)
  set b₀ := (N₂ : ℝ) / (NrRF : ℝ)
  have ha₀ : 0 < a₀ := div_pos (Nat.cast_pos.mpr hN₁) (Nat.cast_pos.mpr hM)
  have hb₀ : 0 < b₀ := div_pos (Nat.cast_pos.mpr hN₂) (Nat.cast_pos.mpr hNrRF)
  constructor
  · intro heq
    have hab : a * b = a₀ * b₀ := by
      have hdiv : a * b = ((N₁ : ℝ) * (N₂ : ℝ)) / ((M : ℝ) * (NrRF : ℝ)) := by nlinarith [hσ]
      rw [hdiv]; dsimp [a₀, b₀]; rw [div_mul_div_comm]
    have hdiff : (a - a₀) * b + a₀ * (b - b₀) = 0 := by linarith
    have ht1 : 0 ≤ (a - a₀) * b := mul_nonneg (sub_nonneg.mpr hgeP) (lt_of_lt_of_le hb₀ hgeW).le
    have ht2 : 0 ≤ a₀ * (b - b₀) := mul_nonneg ha₀.le (sub_nonneg.mpr hgeW)
    have h1 : (a - a₀) * b = 0 := by linarith
    have h2 : a₀ * (b - b₀) = 0 := by linarith
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right (lt_of_lt_of_le hb₀ hgeW).ne'),
      sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left ha₀.ne')⟩
  · rintro ⟨ha, hb⟩
    rw [ha, hb]; dsimp [a₀, b₀]; rw [div_mul_div_comm]; ring

end

end Papers.arxiv_2205_03615
