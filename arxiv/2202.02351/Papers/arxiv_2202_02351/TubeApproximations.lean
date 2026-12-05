module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anilkumar Parsi, Andrea Iannelli, Roy S.
   Smith, "An explicit dual control approach for constrained reference tracking of uncertain
   linear systems", arXiv:2202.02351 (v1), https://arxiv.org/abs/2202.02351. Original paper
   copyright (c) 2022 Anilkumar Parsi, Andrea Iannelli, Roy S. Smith, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02351.RobustTubeTerminal
public import Papers.arxiv_2202_02351.PredictedTubeCost

/-!
# Vertex-Free Tube Inclusion Approximations

This module formalizes under standard Lean axioms Section IV.C of Parsi, Iannelli, and Smith
(`arXiv:2202.02351v1`): precomputed vertex Lagrange multipliers and vertex-free parameterizations
limiting online variable and constraint growth for the robust, terminal, and predicted state tubes.

## Main declarations

- **Coupled regressor & nominal matrices**: `coupledNominalMat`, `coupledBasisMat`,
  `coupledRegressorMat`, `stackedTubeVec`, `tubeRegressorVertex_eq_coupledRegressorMat_add`,
  `tubeResidualVertex_eq_coupledNominalMat_sub_add`,
  `terminalRegressorVertex_eq_coupledRegressorMat_add`,
  `terminalResidualVertex_eq_coupledNominalMat_sub_add`.
- **Precomputed vertex multipliers**: `IsPrecomputedVertexMultiplier`,
  `exists_precomputedVertexMultiplier`, `minVertexMultiplier`, `maxVertexBound`,
  `precomputedMultiplierObj`, `SatisfiesPrecomputedMultiplierOpt`,
  `satisfiesPrecomputedMultiplierOpt_maxVertexBound`.
- **Sufficient tube-inclusion approximations**: `SatisfiesApproxTubeStep`,
  `approxTubeStep_implies_robustTubeVertexLP`, `approxTubeStep_implies_satisfiesRobustTubeLP`,
  `SatisfiesApproxTerminalLP`, `SatisfiesLiteralApproxTerminalLP`,
  `approxTerminalLP_implies_onlineTerminalLP`, `SatisfiesApproxPredictedStep`,
  `approxPredictedStep_implies_predTubeVertexLP`,
  `approxPredictedStep_implies_satisfiesPredictedTubeLP`.

## Source correspondence

- Section IV.C (`Sec:TubeIncl_apx`, `eq:Lambdaj_apx`–`eq:Lambda_Opt`, Proposition
  `Prop:Lambda_apx`, `main.tex` lines 959–1052): `coupledNominalMat` through
  `approxPredictedStep_implies_satisfiesPredictedTubeLP`.

## Formalization Notes

- In Section IV.C (`eq:LambdaN_approx1` and `eq:LambdaN_approx3`, `main.tex` lines 1004–1012 of
  `arXiv:2202.02351v1`), $\alpha_{N|k}$ (and $-\alpha_{l+1|k}\mathbf{1}$) appears in place of
  $\tilde{\alpha}_{N|k}$ (`SatisfiesLiteralApproxTerminalLP`; counterexample
  `twoState_erratum_literalApproxTerminalLP` in `Benchmarks.lean`).
- In Section IV.C (`eq:Lambda_hat_approx2`, `main.tex` line 1032 of `arXiv:2202.02351v1`),
  $\hat{e}_{N|k}$ appears in place of $\hat{e}_{l|k}$ (`SatisfiesApproxPredictedStep`;
  counterexample `twoState_erratum_literalApproxPredictedStep` in `Benchmarks.lean`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2202_02351

/-! ### 1. Tube inclusion approximations (Section IV.C) -/

section TubeInclusionApprox

variable {n m p n_y n_θ n_w n_c n_x q : ℕ}

private lemma predTubeRegressorVertex_eq_tubeRegressorVertex
    (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c) (X0 : TubePolytope n n_x q)
    (K : Matrix (Fin m) (Fin n) ℝ) (z x_bar : Fin n → ℝ) (α : ℝ) (v : Fin m → ℝ) (j : Fin q) :
    predTubeRegressorVertex sys X0 K z x_bar α v j =
      tubeRegressorVertex sys X0 K z x_bar α v j := by
  rw [predTubeRegressorVertex_def, tubeRegressorVertex_def, predTubeInputVertex_def,
    tubeInputVertex_def, predTubeVertex_def, tubeVertex_def]

private lemma predTubeResidualVertex_eq_tubeResidualVertex
    (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c) (X0 : TubePolytope n n_x q)
    (K : Matrix (Fin m) (Fin n) ℝ) (z_cur z_next x_bar : Fin n → ℝ) (α_cur : ℝ)
    (v : Fin m → ℝ) (j : Fin q) :
    predTubeResidualVertex sys X0 K z_cur z_next x_bar α_cur v j =
      tubeResidualVertex sys X0 K z_cur z_next x_bar α_cur v j := by
  rw [predTubeResidualVertex_def, tubeResidualVertex_def, predTubeInputVertex_def,
    tubeInputVertex_def, predTubeVertex_def, tubeVertex_def]

/-- Coupled nominal block matrix $E_0 = \begin{bmatrix} A_0 + B_0 K & -B_0 K & B_0 \end{bmatrix}$.
-/
def coupledNominalMat (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (K : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin n) ((Fin n ⊕ Fin n) ⊕ Fin m) ℝ :=
  Matrix.fromCols (Matrix.fromCols (sys.A0 + sys.B0 * K) (-(sys.B0 * K))) sys.B0

lemma coupledNominalMat_def (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (K : Matrix (Fin m) (Fin n) ℝ) : coupledNominalMat sys K =
      Matrix.fromCols (Matrix.fromCols (sys.A0 + sys.B0 * K) (-(sys.B0 * K))) sys.B0 := rfl

/-- Coupled parametric basis matrix
$E_i = \begin{bmatrix} A_i + B_i K & -B_i K & B_i \end{bmatrix}$ for $i \in \mathbb{N}_1^p$. -/
def coupledBasisMat (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (K : Matrix (Fin m) (Fin n) ℝ) (i : Fin p) : Matrix (Fin n) ((Fin n ⊕ Fin n) ⊕ Fin m) ℝ :=
  Matrix.fromCols (Matrix.fromCols (sys.A_param i + sys.B_param i * K) (-(sys.B_param i * K)))
    (sys.B_param i)

lemma coupledBasisMat_def (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (K : Matrix (Fin m) (Fin n) ℝ) (i : Fin p) : coupledBasisMat sys K i = Matrix.fromCols
      (Matrix.fromCols (sys.A_param i + sys.B_param i * K) (-(sys.B_param i * K)))
      (sys.B_param i) := rfl

/-- Stacked tube regressor matrix $\begin{bmatrix} E_1 & \dots & E_p \end{bmatrix} \otimes e$
with $i$-th column $E_i e$. -/
def coupledRegressorMat (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (K : Matrix (Fin m) (Fin n) ℝ) (e : (Fin n ⊕ Fin n) ⊕ Fin m → ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun row i ↦ (coupledBasisMat sys K i *ᵥ e) row

lemma coupledRegressorMat_def (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (K : Matrix (Fin m) (Fin n) ℝ) (e : (Fin n ⊕ Fin n) ⊕ Fin m → ℝ) :
    coupledRegressorMat sys K e = Matrix.of fun row i ↦ (coupledBasisMat sys K i *ᵥ e) row := rfl

@[simp, grind =] lemma coupledRegressorMat_apply (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (K : Matrix (Fin m) (Fin n) ℝ) (e : (Fin n ⊕ Fin n) ⊕ Fin m → ℝ) (row : Fin n) (i : Fin p) :
    coupledRegressorMat sys K e row i = (coupledBasisMat sys K i *ᵥ e) row := rfl

/-- Stacked tube vector $e = \begin{bmatrix} z^\intercal & \bar{x}^\intercal & v^\intercal
\end{bmatrix}^\intercal \in \mathbb{R}^{2n + m}$. -/
def stackedTubeVec (z x_bar : Fin n → ℝ) (v : Fin m → ℝ) : (Fin n ⊕ Fin n) ⊕ Fin m → ℝ :=
  Sum.elim (Sum.elim z x_bar) v

lemma stackedTubeVec_def (z x_bar : Fin n → ℝ) (v : Fin m → ℝ) :
    stackedTubeVec z x_bar v = Sum.elim (Sum.elim z x_bar) v := rfl

@[simp, grind =] lemma stackedTubeVec_inl_inl (z x_bar : Fin n → ℝ) (v : Fin m → ℝ) (i : Fin n) :
    stackedTubeVec z x_bar v (Sum.inl (Sum.inl i)) = z i := rfl

@[simp, grind =] lemma stackedTubeVec_inl_inr (z x_bar : Fin n → ℝ) (v : Fin m → ℝ) (i : Fin n) :
    stackedTubeVec z x_bar v (Sum.inl (Sum.inr i)) = x_bar i := rfl

@[simp, grind =] lemma stackedTubeVec_inr (z x_bar : Fin n → ℝ) (v : Fin m → ℝ) (i : Fin m) :
    stackedTubeVec z x_bar v (Sum.inr i) = v i := rfl

private lemma coupledNominalMat_mulVec_stackedTubeVec
    (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c) (K : Matrix (Fin m) (Fin n) ℝ)
    (z x_bar : Fin n → ℝ) (v : Fin m → ℝ) : coupledNominalMat sys K *ᵥ stackedTubeVec z x_bar v =
      (sys.A0 + sys.B0 * K) *ᵥ z - (sys.B0 * K) *ᵥ x_bar + sys.B0 *ᵥ v := by
  rw [coupledNominalMat_def, stackedTubeVec_def, Matrix.fromCols_mulVec, Sum.elim_comp_inl,
    Sum.elim_comp_inr, Matrix.fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Matrix.neg_mulVec, ← sub_eq_add_neg]

private lemma coupledBasisMat_mulVec_stackedTubeVec
    (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c) (K : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin p) (z x_bar : Fin n → ℝ) (v : Fin m → ℝ) :
    coupledBasisMat sys K i *ᵥ stackedTubeVec z x_bar v =
      (sys.A_param i + sys.B_param i * K) *ᵥ z - (sys.B_param i * K) *ᵥ x_bar +
        sys.B_param i *ᵥ v := by
  rw [coupledBasisMat_def, stackedTubeVec_def, Matrix.fromCols_mulVec, Sum.elim_comp_inl,
    Sum.elim_comp_inr, Matrix.fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Matrix.neg_mulVec, ← sub_eq_add_neg]

/-- **Vertex-free separation of `tubeRegressorVertex`**: splits $D_{l|k}^j$ into the
decision-dependent coupled regressor term and $\alpha D(x^j, K x^j)$. -/
theorem tubeRegressorVertex_eq_coupledRegressorMat_add
    (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c) (X0 : TubePolytope n n_x q)
    (K : Matrix (Fin m) (Fin n) ℝ) (z x_bar : Fin n → ℝ) (α : ℝ) (v : Fin m → ℝ) (j : Fin q) :
    tubeRegressorVertex sys X0 K z x_bar α v j = coupledRegressorMat sys K
      (stackedTubeVec z x_bar v) + α • sys.regressorMat (X0.vertices j) (K *ᵥ X0.vertices j) := by
  ext row col
  rw [tubeRegressorVertex_apply, Matrix.add_apply, coupledRegressorMat_apply,
    coupledBasisMat_mulVec_stackedTubeVec, Matrix.smul_apply, smul_eq_mul, sys.regressorMat_apply]
  have h1 : (sys.A_param col *ᵥ tubeVertex X0 z α j) row =
      (sys.A_param col *ᵥ z) row + α * (sys.A_param col *ᵥ X0.vertices j) row := by
    rw [tubeVertex_def, Matrix.mulVec_add, Matrix.mulVec_smul]; rfl
  have h2 : (sys.B_param col *ᵥ tubeInputVertex X0 K z x_bar α v j) row =
      (sys.B_param col *ᵥ (K *ᵥ z)) row - (sys.B_param col *ᵥ (K *ᵥ x_bar)) row +
        (sys.B_param col *ᵥ v) row + α * (sys.B_param col *ᵥ (K *ᵥ X0.vertices j)) row := by
    rw [tubeInputVertex_apply, tubeVertex_def]
    have hsub : z + α • X0.vertices j - x_bar = (z - x_bar) + α • X0.vertices j := by abel
    rw [hsub]; simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [h1, h2]; simp only [Pi.add_apply, Pi.sub_apply, Matrix.add_mulVec, Matrix.mulVec_mulVec]; ring

/-- **Vertex-free separation of `tubeResidualVertex`**: splits $d_{l|k}^j$ into
$E_0 e_{l|k} - z_{\mathrm{next}}$ and $\alpha (A_0 + B_0 K) x^j$. -/
theorem tubeResidualVertex_eq_coupledNominalMat_sub_add
    (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c) (X0 : TubePolytope n n_x q)
    (K : Matrix (Fin m) (Fin n) ℝ) (z z_next x_bar : Fin n → ℝ) (α : ℝ) (v : Fin m → ℝ)
    (j : Fin q) : tubeResidualVertex sys X0 K z z_next x_bar α v j = coupledNominalMat sys K *ᵥ
      stackedTubeVec z x_bar v - z_next + α • ((sys.A0 + sys.B0 * K) *ᵥ X0.vertices j) := by
  ext row
  rw [tubeResidualVertex_apply, Pi.add_apply, Pi.sub_apply, coupledNominalMat_mulVec_stackedTubeVec,
    Pi.smul_apply, smul_eq_mul]
  have h1 : (sys.A0 *ᵥ tubeVertex X0 z α j) row =
      (sys.A0 *ᵥ z) row + α * (sys.A0 *ᵥ X0.vertices j) row := by
    rw [tubeVertex_def, Matrix.mulVec_add, Matrix.mulVec_smul]; rfl
  have h2 : (sys.B0 *ᵥ tubeInputVertex X0 K z x_bar α v j) row =
      (sys.B0 *ᵥ (K *ᵥ z)) row - (sys.B0 *ᵥ (K *ᵥ x_bar)) row + (sys.B0 *ᵥ v) row +
        α * (sys.B0 *ᵥ (K *ᵥ X0.vertices j)) row := by
    rw [tubeInputVertex_apply, tubeVertex_def]
    have hsub : z + α • X0.vertices j - x_bar = (z - x_bar) + α • X0.vertices j := by abel
    rw [hsub]; simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [h1, h2]; simp only [Pi.add_apply, Pi.sub_apply, Matrix.add_mulVec, Matrix.mulVec_mulVec]; ring

/-- Vertex-free separation of `terminalRegressorVertex`. -/
theorem terminalRegressorVertex_eq_coupledRegressorMat_add
    (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c) (X0 : TubePolytope n n_x q)
    (K : Matrix (Fin m) (Fin n) ℝ) (x_tilde_N : Fin n → ℝ) (u_tilde_N : Fin m → ℝ)
    (α_tilde_N : ℝ) (j : Fin q) : terminalRegressorVertex sys X0 K x_tilde_N u_tilde_N α_tilde_N j =
      coupledRegressorMat sys K (stackedTubeVec x_tilde_N x_tilde_N u_tilde_N) +
        α_tilde_N • sys.regressorMat (X0.vertices j) (K *ᵥ X0.vertices j) := by
  have heq : terminalRegressorVertex sys X0 K x_tilde_N u_tilde_N α_tilde_N j =
      tubeRegressorVertex sys X0 K x_tilde_N x_tilde_N α_tilde_N u_tilde_N j := by
    rw [terminalRegressorVertex_def, tubeRegressorVertex_def, terminalVertex_def,
      terminalInputVertex_def, tubeInputVertex_def]
  rw [heq]; exact tubeRegressorVertex_eq_coupledRegressorMat_add sys X0 K _ _ _ _ j

/-- Vertex-free separation of `terminalResidualVertex`. -/
theorem terminalResidualVertex_eq_coupledNominalMat_sub_add
    (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c) (X0 : TubePolytope n n_x q)
    (K : Matrix (Fin m) (Fin n) ℝ) (x_tilde_N : Fin n → ℝ) (u_tilde_N : Fin m → ℝ)
    (α_tilde_N : ℝ) (j : Fin q) : terminalResidualVertex sys X0 K x_tilde_N u_tilde_N α_tilde_N j =
      coupledNominalMat sys K *ᵥ stackedTubeVec x_tilde_N x_tilde_N u_tilde_N - x_tilde_N +
        α_tilde_N • ((sys.A0 + sys.B0 * K) *ᵥ X0.vertices j) := by
  have heq : terminalResidualVertex sys X0 K x_tilde_N u_tilde_N α_tilde_N j =
      tubeResidualVertex sys X0 K x_tilde_N x_tilde_N x_tilde_N α_tilde_N u_tilde_N j := by
    rw [terminalResidualVertex_def, tubeResidualVertex_def, terminalVertex_def,
      terminalInputVertex_def, tubeInputVertex_def]
  rw [heq]; exact tubeResidualVertex_eq_coupledNominalMat_sub_add sys X0 K _ _ _ _ _ j

/-- Precomputation equality $\Lambda_k^j H_\theta = H_x D(x^j, K x^j)$ for all base polytope
vertices $j \in \mathbb{N}_1^q$. -/
def IsPrecomputedVertexMultiplier (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ)
    (Λ_k : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ) : Prop :=
  ∀ j : Fin q, Λ_k j * sys.H_θ = X0.H_x * sys.regressorMat (X0.vertices j) (K *ᵥ X0.vertices j)

lemma isPrecomputedVertexMultiplier_def (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ)
    (Λ_k : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ) : IsPrecomputedVertexMultiplier sys X0 K Λ_k =
      (∀ j : Fin q, Λ_k j * sys.H_θ =
        X0.H_x * sys.regressorMat (X0.vertices j) (K *ᵥ X0.vertices j)) := rfl

@[simp, grind =] lemma isPrecomputedVertexMultiplier_iff
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    {K : Matrix (Fin m) (Fin n) ℝ} {Λ_k : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ} :
    IsPrecomputedVertexMultiplier sys X0 K Λ_k ↔ ∀ j : Fin q,
      Λ_k j * sys.H_θ = X0.H_x * sys.regressorMat (X0.vertices j) (K *ᵥ X0.vertices j) := Iff.rfl

/-- **Existence of precomputed vertex multipliers**: whenever `sys.paramSet` is nonempty and
compact, there exists `Λ_k` satisfying `IsPrecomputedVertexMultiplier sys X0 K Λ_k`. -/
theorem exists_precomputedVertexMultiplier {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c}
    (hne : sys.paramSet.Nonempty) (hcomp : IsCompact sys.paramSet)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) :
    ∃ Λ_k : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ, IsPrecomputedVertexMultiplier sys X0 K Λ_k := by
  have hj : ∀ j : Fin q, ∃ Λ_j : Matrix (Fin n_x) (Fin n_θ) ℝ, Λ_j * sys.H_θ =
      X0.H_x * sys.regressorMat (X0.vertices j) (K *ᵥ X0.vertices j) := fun j ↦
    sys.exists_left_mul_H_θ_of_isCompact hne hcomp n_x
      (X0.H_x * sys.regressorMat (X0.vertices j) (K *ᵥ X0.vertices j))
  choose Λ_k hΛ_k using hj; exact ⟨Λ_k, hΛ_k⟩

/-- Elementwise minimum matrix $\underline{\Lambda}_k = \min_{j} \Lambda_k^j$. -/
def minVertexMultiplier (hq : 0 < q) (Λ_k : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ) :
    Matrix (Fin n_x) (Fin n_θ) ℝ :=
  Matrix.of fun r c ↦ Finset.univ.inf' ⟨⟨0, hq⟩, Finset.mem_univ _⟩ (fun j ↦ Λ_k j r c)

lemma minVertexMultiplier_def (hq : 0 < q) (Λ_k : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ) :
    minVertexMultiplier hq Λ_k = Matrix.of fun r c ↦
      Finset.univ.inf' ⟨⟨0, hq⟩, Finset.mem_univ _⟩ (fun j ↦ Λ_k j r c) := rfl

@[simp, grind =] lemma minVertexMultiplier_apply (hq : 0 < q)
    (Λ_k : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ) (r : Fin n_x) (c : Fin n_θ) :
    minVertexMultiplier hq Λ_k r c =
      Finset.univ.inf' ⟨⟨0, hq⟩, Finset.mem_univ _⟩ (fun j ↦ Λ_k j r c) := rfl

/-- Entrywise lower bound `minVertexMultiplier hq Λ_k r c ≤ Λ_k j r c`. -/
theorem minVertexMultiplier_le (hq : 0 < q) (Λ_k : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ)
    (j : Fin q) (r : Fin n_x) (c : Fin n_θ) : minVertexMultiplier hq Λ_k r c ≤ Λ_k j r c :=
  Finset.inf'_le (fun j ↦ Λ_k j r c) (Finset.mem_univ j)

/-- Elementwise vertex supremum vector
$\bar{\lambda}_k = \max_j (\Lambda_k^j h_{\theta_k} + H_x (A_0 + B_0 K) x^j)$. -/
def maxVertexBound (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) (hq : 0 < q)
    (h_θ_k : Fin n_θ → ℝ) (Λ_k : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ) : Fin n_x → ℝ :=
  fun r ↦ Finset.univ.sup' ⟨⟨0, hq⟩, Finset.mem_univ _⟩
    (fun j ↦ (Λ_k j *ᵥ h_θ_k + X0.H_x *ᵥ ((sys.A0 + sys.B0 * K) *ᵥ X0.vertices j)) r)

lemma maxVertexBound_def (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) (hq : 0 < q)
    (h_θ_k : Fin n_θ → ℝ) (Λ_k : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ) :
    maxVertexBound sys X0 K hq h_θ_k Λ_k = fun r ↦ Finset.univ.sup' ⟨⟨0, hq⟩, Finset.mem_univ _⟩
      (fun j ↦ (Λ_k j *ᵥ h_θ_k + X0.H_x *ᵥ ((sys.A0 + sys.B0 * K) *ᵥ X0.vertices j)) r) := rfl

@[simp, grind =] lemma maxVertexBound_apply (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) (hq : 0 < q)
    (h_θ_k : Fin n_θ → ℝ) (Λ_k : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ) (r : Fin n_x) :
    maxVertexBound sys X0 K hq h_θ_k Λ_k r = Finset.univ.sup' ⟨⟨0, hq⟩, Finset.mem_univ _⟩
      (fun j ↦ (Λ_k j *ᵥ h_θ_k + X0.H_x *ᵥ ((sys.A0 + sys.B0 * K) *ᵥ X0.vertices j)) r) := rfl

/-- Entrywise upper bound by `maxVertexBound`. -/
theorem le_maxVertexBound (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) (hq : 0 < q)
    (h_θ_k : Fin n_θ → ℝ) (Λ_k : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ) (j : Fin q) :
    Λ_k j *ᵥ h_θ_k + X0.H_x *ᵥ ((sys.A0 + sys.B0 * K) *ᵥ X0.vertices j) ≤
      maxVertexBound sys X0 K hq h_θ_k Λ_k := fun r ↦ Finset.le_sup'
  (f := fun j ↦ (Λ_k j *ᵥ h_θ_k + X0.H_x *ᵥ ((sys.A0 + sys.B0 * K) *ᵥ X0.vertices j)) r)
  (Finset.mem_univ j)

/-- Precomputation optimization objective
$\|\bar{\lambda}_k\|_2 + \mu_\theta \|\Lambda_k\|_{\max}$. -/
noncomputable def precomputedMultiplierObj (μ_θ : ℝ) (lam_bar : Fin n_x → ℝ)
    (Λ_k : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ) : ℝ :=
  ‖WithLp.toLp 2 lam_bar‖ + μ_θ * sSup (insert (0 : ℝ)
    (Set.range fun idx : Fin q × Fin n_x × Fin n_θ ↦ |Λ_k idx.1 idx.2.1 idx.2.2|))

lemma precomputedMultiplierObj_def (μ_θ : ℝ) (lam_bar : Fin n_x → ℝ)
    (Λ_k : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ) :
    precomputedMultiplierObj μ_θ lam_bar Λ_k = ‖WithLp.toLp 2 lam_bar‖ + μ_θ * sSup (insert (0 : ℝ)
      (Set.range fun idx : Fin q × Fin n_x × Fin n_θ ↦ |Λ_k idx.1 idx.2.1 idx.2.2|)) := rfl

/-- Constraint feasibility predicate for the precomputed vertex-multiplier optimization problem. -/
def SatisfiesPrecomputedMultiplierOpt (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) (h_θ_k : Fin n_θ → ℝ)
    (lam_bar : Fin n_x → ℝ) (Λ_k : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ) : Prop :=
  IsPrecomputedVertexMultiplier sys X0 K Λ_k ∧
    ∀ j : Fin q, Λ_k j *ᵥ h_θ_k + X0.H_x *ᵥ ((sys.A0 + sys.B0 * K) *ᵥ X0.vertices j) ≤ lam_bar

lemma satisfiesPrecomputedMultiplierOpt_def (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) (h_θ_k : Fin n_θ → ℝ)
    (lam_bar : Fin n_x → ℝ) (Λ_k : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ) :
    SatisfiesPrecomputedMultiplierOpt sys X0 K h_θ_k lam_bar Λ_k =
      (IsPrecomputedVertexMultiplier sys X0 K Λ_k ∧ ∀ j : Fin q,
        Λ_k j *ᵥ h_θ_k + X0.H_x *ᵥ ((sys.A0 + sys.B0 * K) *ᵥ X0.vertices j) ≤ lam_bar) := rfl

@[simp, grind =] lemma satisfiesPrecomputedMultiplierOpt_iff
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    {K : Matrix (Fin m) (Fin n) ℝ} {h_θ_k : Fin n_θ → ℝ} {lam_bar : Fin n_x → ℝ}
    {Λ_k : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ} :
    SatisfiesPrecomputedMultiplierOpt sys X0 K h_θ_k lam_bar Λ_k ↔
      IsPrecomputedVertexMultiplier sys X0 K Λ_k ∧ ∀ j : Fin q,
        Λ_k j *ᵥ h_θ_k + X0.H_x *ᵥ ((sys.A0 + sys.B0 * K) *ᵥ X0.vertices j) ≤ lam_bar := Iff.rfl

/-- Any precomputed family `Λ_k` satisfying `IsPrecomputedVertexMultiplier` pairs with
`maxVertexBound` to satisfy `SatisfiesPrecomputedMultiplierOpt`. -/
theorem satisfiesPrecomputedMultiplierOpt_maxVertexBound
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    {K : Matrix (Fin m) (Fin n) ℝ} (hq : 0 < q) (h_θ_k : Fin n_θ → ℝ)
    {Λ_k : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ}
    (hmult : IsPrecomputedVertexMultiplier sys X0 K Λ_k) :
    SatisfiesPrecomputedMultiplierOpt sys X0 K h_θ_k (maxVertexBound sys X0 K hq h_θ_k Λ_k) Λ_k :=
  ⟨hmult, fun j ↦ le_maxVertexBound sys X0 K hq h_θ_k Λ_k j⟩

/-- Stagewise vertex-free sufficient conditions for the robust state tube. -/
def SatisfiesApproxTubeStep (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) (hq : 0 < q)
    (h_θ_k : Fin n_θ → ℝ) (z_cur z_next x_bar_cur : Fin n → ℝ) (α_cur α_next : ℝ)
    (v_cur : Fin m → ℝ) (Λ_k : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ)
    (Λ_base : Matrix (Fin n_x) (Fin n_θ) ℝ) : Prop :=
  (∀ r c, 0 ≤ Λ_base r c + α_cur * minVertexMultiplier hq Λ_k r c) ∧
    Λ_base * sys.H_θ = X0.H_x * coupledRegressorMat sys K (stackedTubeVec z_cur x_bar_cur v_cur) ∧
    Λ_base *ᵥ h_θ_k + α_cur • maxVertexBound sys X0 K hq h_θ_k Λ_k +
      X0.H_x *ᵥ (coupledNominalMat sys K *ᵥ stackedTubeVec z_cur x_bar_cur v_cur) -
      X0.H_x *ᵥ z_next - α_next • 1 ≤ -supportWBar sys X0

lemma satisfiesApproxTubeStep_def (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) (hq : 0 < q)
    (h_θ_k : Fin n_θ → ℝ) (z_cur z_next x_bar_cur : Fin n → ℝ) (α_cur α_next : ℝ)
    (v_cur : Fin m → ℝ) (Λ_k : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ)
    (Λ_base : Matrix (Fin n_x) (Fin n_θ) ℝ) :
    SatisfiesApproxTubeStep sys X0 K hq h_θ_k z_cur z_next x_bar_cur α_cur α_next v_cur Λ_k
        Λ_base = ((∀ r c, 0 ≤ Λ_base r c + α_cur * minVertexMultiplier hq Λ_k r c) ∧
      Λ_base * sys.H_θ = X0.H_x * coupledRegressorMat sys K (stackedTubeVec z_cur x_bar_cur v_cur) ∧
      Λ_base *ᵥ h_θ_k + α_cur • maxVertexBound sys X0 K hq h_θ_k Λ_k +
        X0.H_x *ᵥ (coupledNominalMat sys K *ᵥ stackedTubeVec z_cur x_bar_cur v_cur) -
        X0.H_x *ᵥ z_next - α_next • 1 ≤ -supportWBar sys X0) := rfl

@[simp, grind =] lemma satisfiesApproxTubeStep_iff
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    {K : Matrix (Fin m) (Fin n) ℝ} {hq : 0 < q} {h_θ_k : Fin n_θ → ℝ}
    {z_cur z_next x_bar_cur : Fin n → ℝ} {α_cur α_next : ℝ} {v_cur : Fin m → ℝ}
    {Λ_k : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ} {Λ_base : Matrix (Fin n_x) (Fin n_θ) ℝ} :
    SatisfiesApproxTubeStep sys X0 K hq h_θ_k z_cur z_next x_bar_cur α_cur α_next v_cur Λ_k
        Λ_base ↔ (∀ r c, 0 ≤ Λ_base r c + α_cur * minVertexMultiplier hq Λ_k r c) ∧
      Λ_base * sys.H_θ = X0.H_x * coupledRegressorMat sys K (stackedTubeVec z_cur x_bar_cur v_cur) ∧
      Λ_base *ᵥ h_θ_k + α_cur • maxVertexBound sys X0 K hq h_θ_k Λ_k +
        X0.H_x *ᵥ (coupledNominalMat sys K *ᵥ stackedTubeVec z_cur x_bar_cur v_cur) -
        X0.H_x *ᵥ z_next - α_next • 1 ≤ -supportWBar sys X0 := Iff.rfl

/-- **Stagewise sufficiency of the tube inclusion approximation**: if `0 ≤ α_cur`, `Λ_k`
satisfies `IsPrecomputedVertexMultiplier`, and `Λ_base` satisfies `SatisfiesApproxTubeStep`, then
`Λ_j j := Λ_base + α_cur • Λ_k j` is entrywise nonnegative and satisfies the robust tube vertex
inequality and equality for all `j : Fin q`. -/
theorem approxTubeStep_implies_robustTubeVertexLP
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    {K : Matrix (Fin m) (Fin n) ℝ} {hq : 0 < q} {h_θ_k : Fin n_θ → ℝ}
    {z_cur z_next x_bar_cur : Fin n → ℝ} {α_cur α_next : ℝ} {v_cur : Fin m → ℝ}
    {Λ_k : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ} {Λ_base : Matrix (Fin n_x) (Fin n_θ) ℝ}
    (hα : 0 ≤ α_cur) (hmult : IsPrecomputedVertexMultiplier sys X0 K Λ_k)
    (happrox : SatisfiesApproxTubeStep sys X0 K hq h_θ_k z_cur z_next x_bar_cur α_cur α_next v_cur
      Λ_k Λ_base) :
    (∀ j : Fin q, ∀ r : Fin n_x, ∀ c : Fin n_θ, 0 ≤ (Λ_base + α_cur • Λ_k j) r c) ∧
      (∀ j : Fin q, (Λ_base + α_cur • Λ_k j) *ᵥ h_θ_k +
        X0.H_x *ᵥ tubeResidualVertex sys X0 K z_cur z_next x_bar_cur α_cur v_cur j -
        α_next • 1 ≤ -supportWBar sys X0) ∧
      (∀ j : Fin q, X0.H_x * tubeRegressorVertex sys X0 K z_cur x_bar_cur α_cur v_cur j =
        (Λ_base + α_cur • Λ_k j) * sys.H_θ) := by
  rcases happrox with ⟨hnn, heq, hineq⟩
  refine ⟨fun j r c ↦ ?_, fun j r ↦ ?_, fun j ↦ ?_⟩
  · have h1 := hnn r c
    have h2 := mul_le_mul_of_nonneg_left (minVertexMultiplier_le hq Λ_k j r c) hα
    change 0 ≤ Λ_base r c + α_cur * Λ_k j r c; linarith
  · rw [tubeResidualVertex_eq_coupledNominalMat_sub_add]
    have hmax := mul_le_mul_of_nonneg_left (le_maxVertexBound sys X0 K hq h_θ_k Λ_k j r) hα
    have hr := hineq r
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub,
      Matrix.mulVec_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hmax hr ⊢
    linarith
  · rw [tubeRegressorVertex_eq_coupledRegressorMat_add, Matrix.mul_add, Matrix.mul_smul, ← heq,
      ← hmult j, Matrix.add_mul, Matrix.smul_mul]

/-- Horizon-level corollary of stagewise tube approximation producing `SatisfiesRobustTubeLP`. -/
theorem approxTubeStep_implies_satisfiesRobustTubeLP
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    {K : Matrix (Fin m) (Fin n) ℝ} {hq : 0 < q} {N : ℕ} {x_k : Fin n → ℝ}
    {h_θ_k : Fin n_θ → ℝ} {x_bar z : Fin (N + 1) → Fin n → ℝ} {α : Fin (N + 1) → ℝ}
    {v : Fin N → Fin m → ℝ} {Λ_k : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ}
    {Λ_base : Fin N → Matrix (Fin n_x) (Fin n_θ) ℝ}
    (hα : ∀ l : Fin N, 0 ≤ α l.castSucc) (hmult : IsPrecomputedVertexMultiplier sys X0 K Λ_k)
    (hc : ∀ l : Fin N, (sys.F + sys.G * K) *ᵥ z l.castSucc + sys.G *ᵥ v l -
      (sys.G * K) *ᵥ x_bar l.castSucc + α l.castSucc • supportFBar sys X0 K ≤ 1)
    (hx0 : -X0.H_x *ᵥ z 0 - α 0 • 1 ≤ -X0.H_x *ᵥ x_k)
    (happrox : ∀ l : Fin N, SatisfiesApproxTubeStep sys X0 K hq h_θ_k (z l.castSucc) (z l.succ)
      (x_bar l.castSucc) (α l.castSucc) (α l.succ) (v l) Λ_k (Λ_base l)) :
    SatisfiesRobustTubeLP sys X0 K N x_k h_θ_k x_bar z α v
      (fun l j ↦ Λ_base l + α l.castSucc • Λ_k j) := by
  have hstep := fun l : Fin N ↦ approxTubeStep_implies_robustTubeVertexLP (hα l) hmult (happrox l)
  rw [satisfiesRobustTubeLP_iff]
  exact ⟨fun l ↦ (hstep l).1, hc, hx0, fun l ↦ (hstep l).2.1, fun l ↦ (hstep l).2.2⟩

/-- Repaired vertex-free terminal approximation using $\tilde{\alpha}_{N|k}$. -/
def SatisfiesApproxTerminalLP (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) (hq : 0 < q)
    (h_θ_k : Fin n_θ → ℝ) (x_tilde_N : Fin n → ℝ) (u_tilde_N : Fin m → ℝ) (α_tilde_N : ℝ)
    (Λ_k : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ)
    (Λ_tilde_base : Matrix (Fin n_x) (Fin n_θ) ℝ) : Prop :=
  (∀ r c, 0 ≤ Λ_tilde_base r c + α_tilde_N * minVertexMultiplier hq Λ_k r c) ∧
    Λ_tilde_base * sys.H_θ =
      X0.H_x * coupledRegressorMat sys K (stackedTubeVec x_tilde_N x_tilde_N u_tilde_N) ∧
    Λ_tilde_base *ᵥ h_θ_k + α_tilde_N • maxVertexBound sys X0 K hq h_θ_k Λ_k +
      X0.H_x *ᵥ (coupledNominalMat sys K *ᵥ stackedTubeVec x_tilde_N x_tilde_N u_tilde_N) -
      X0.H_x *ᵥ x_tilde_N - α_tilde_N • 1 ≤ -supportWBar sys X0

lemma satisfiesApproxTerminalLP_def (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) (hq : 0 < q)
    (h_θ_k : Fin n_θ → ℝ) (x_tilde_N : Fin n → ℝ) (u_tilde_N : Fin m → ℝ) (α_tilde_N : ℝ)
    (Λ_k : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ)
    (Λ_tilde_base : Matrix (Fin n_x) (Fin n_θ) ℝ) :
    SatisfiesApproxTerminalLP sys X0 K hq h_θ_k x_tilde_N u_tilde_N α_tilde_N Λ_k Λ_tilde_base =
      ((∀ r c, 0 ≤ Λ_tilde_base r c + α_tilde_N * minVertexMultiplier hq Λ_k r c) ∧
        Λ_tilde_base * sys.H_θ =
          X0.H_x * coupledRegressorMat sys K (stackedTubeVec x_tilde_N x_tilde_N u_tilde_N) ∧
        Λ_tilde_base *ᵥ h_θ_k + α_tilde_N • maxVertexBound sys X0 K hq h_θ_k Λ_k +
          X0.H_x *ᵥ (coupledNominalMat sys K *ᵥ stackedTubeVec x_tilde_N x_tilde_N u_tilde_N) -
          X0.H_x *ᵥ x_tilde_N - α_tilde_N • 1 ≤ -supportWBar sys X0) := rfl

@[simp, grind =] lemma satisfiesApproxTerminalLP_iff
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    {K : Matrix (Fin m) (Fin n) ℝ} {hq : 0 < q} {h_θ_k : Fin n_θ → ℝ} {x_tilde_N : Fin n → ℝ}
    {u_tilde_N : Fin m → ℝ} {α_tilde_N : ℝ} {Λ_k : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ}
    {Λ_tilde_base : Matrix (Fin n_x) (Fin n_θ) ℝ} :
    SatisfiesApproxTerminalLP sys X0 K hq h_θ_k x_tilde_N u_tilde_N α_tilde_N Λ_k Λ_tilde_base ↔
      (∀ r c, 0 ≤ Λ_tilde_base r c + α_tilde_N * minVertexMultiplier hq Λ_k r c) ∧
        Λ_tilde_base * sys.H_θ =
          X0.H_x * coupledRegressorMat sys K (stackedTubeVec x_tilde_N x_tilde_N u_tilde_N) ∧
        Λ_tilde_base *ᵥ h_θ_k + α_tilde_N • maxVertexBound sys X0 K hq h_θ_k Λ_k +
          X0.H_x *ᵥ (coupledNominalMat sys K *ᵥ stackedTubeVec x_tilde_N x_tilde_N u_tilde_N) -
          X0.H_x *ᵥ x_tilde_N - α_tilde_N • 1 ≤ -supportWBar sys X0 := Iff.rfl

/-- Literal printed terminal approximation using $\alpha_{N|k}$ in place of
$\tilde{\alpha}_{N|k}$. -/
def SatisfiesLiteralApproxTerminalLP (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) (hq : 0 < q)
    (h_θ_k : Fin n_θ → ℝ) (x_tilde_N : Fin n → ℝ) (u_tilde_N : Fin m → ℝ) (α_N : ℝ)
    (Λ_k : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ)
    (Λ_tilde_base : Matrix (Fin n_x) (Fin n_θ) ℝ) : Prop :=
  (∀ r c, 0 ≤ Λ_tilde_base r c + α_N * minVertexMultiplier hq Λ_k r c) ∧
    Λ_tilde_base * sys.H_θ =
      X0.H_x * coupledRegressorMat sys K (stackedTubeVec x_tilde_N x_tilde_N u_tilde_N) ∧
    Λ_tilde_base *ᵥ h_θ_k + α_N • maxVertexBound sys X0 K hq h_θ_k Λ_k +
      X0.H_x *ᵥ (coupledNominalMat sys K *ᵥ stackedTubeVec x_tilde_N x_tilde_N u_tilde_N) -
      X0.H_x *ᵥ x_tilde_N - α_N • 1 ≤ -supportWBar sys X0

lemma satisfiesLiteralApproxTerminalLP_def (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) (hq : 0 < q)
    (h_θ_k : Fin n_θ → ℝ) (x_tilde_N : Fin n → ℝ) (u_tilde_N : Fin m → ℝ) (α_N : ℝ)
    (Λ_k : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ)
    (Λ_tilde_base : Matrix (Fin n_x) (Fin n_θ) ℝ) :
    SatisfiesLiteralApproxTerminalLP sys X0 K hq h_θ_k x_tilde_N u_tilde_N α_N Λ_k Λ_tilde_base =
      ((∀ r c, 0 ≤ Λ_tilde_base r c + α_N * minVertexMultiplier hq Λ_k r c) ∧
        Λ_tilde_base * sys.H_θ =
          X0.H_x * coupledRegressorMat sys K (stackedTubeVec x_tilde_N x_tilde_N u_tilde_N) ∧
        Λ_tilde_base *ᵥ h_θ_k + α_N • maxVertexBound sys X0 K hq h_θ_k Λ_k +
          X0.H_x *ᵥ (coupledNominalMat sys K *ᵥ stackedTubeVec x_tilde_N x_tilde_N u_tilde_N) -
          X0.H_x *ᵥ x_tilde_N - α_N • 1 ≤ -supportWBar sys X0) := rfl

@[simp, grind =] lemma satisfiesLiteralApproxTerminalLP_iff
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    {K : Matrix (Fin m) (Fin n) ℝ} {hq : 0 < q} {h_θ_k : Fin n_θ → ℝ} {x_tilde_N : Fin n → ℝ}
    {u_tilde_N : Fin m → ℝ} {α_N : ℝ} {Λ_k : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ}
    {Λ_tilde_base : Matrix (Fin n_x) (Fin n_θ) ℝ} :
    SatisfiesLiteralApproxTerminalLP sys X0 K hq h_θ_k x_tilde_N u_tilde_N α_N Λ_k Λ_tilde_base ↔
      (∀ r c, 0 ≤ Λ_tilde_base r c + α_N * minVertexMultiplier hq Λ_k r c) ∧
        Λ_tilde_base * sys.H_θ =
          X0.H_x * coupledRegressorMat sys K (stackedTubeVec x_tilde_N x_tilde_N u_tilde_N) ∧
        Λ_tilde_base *ᵥ h_θ_k + α_N • maxVertexBound sys X0 K hq h_θ_k Λ_k +
          X0.H_x *ᵥ (coupledNominalMat sys K *ᵥ stackedTubeVec x_tilde_N x_tilde_N u_tilde_N) -
          X0.H_x *ᵥ x_tilde_N - α_N • 1 ≤ -supportWBar sys X0 := Iff.rfl

/-- **Sufficiency of the vertex-free terminal approximation**: `SatisfiesApproxTerminalLP` plus
`0 ≤ α_tilde_N` and the terminal constraint implies `SatisfiesOnlineTerminalLP` with
`Λ_tilde j := Λ_tilde_base + α_tilde_N • Λ_k j`. -/
theorem approxTerminalLP_implies_onlineTerminalLP
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    {K : Matrix (Fin m) (Fin n) ℝ} {hq : 0 < q} {h_θ_k : Fin n_θ → ℝ} {x_tilde_N : Fin n → ℝ}
    {u_tilde_N : Fin m → ℝ} {α_tilde_N : ℝ} {Λ_k : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ}
    {Λ_tilde_base : Matrix (Fin n_x) (Fin n_θ) ℝ} (hα : 0 ≤ α_tilde_N)
    (hopt9 : sys.F *ᵥ x_tilde_N + sys.G *ᵥ u_tilde_N + α_tilde_N • supportFBar sys X0 K ≤ 1)
    (hmult : IsPrecomputedVertexMultiplier sys X0 K Λ_k)
    (happrox : SatisfiesApproxTerminalLP sys X0 K hq h_θ_k x_tilde_N u_tilde_N α_tilde_N Λ_k
      Λ_tilde_base) :
    SatisfiesOnlineTerminalLP sys X0 K h_θ_k x_tilde_N u_tilde_N α_tilde_N
      (fun j ↦ Λ_tilde_base + α_tilde_N • Λ_k j) := by
  have hstep := approxTubeStep_implies_robustTubeVertexLP hα hmult
    (satisfiesApproxTubeStep_iff.mpr (satisfiesApproxTerminalLP_iff.mp happrox))
  rw [satisfiesOnlineTerminalLP_iff]
  refine ⟨hα, hstep.1, hopt9, fun j ↦ ?_, fun j ↦ ?_⟩
  · have hres : terminalResidualVertex sys X0 K x_tilde_N u_tilde_N α_tilde_N j =
        tubeResidualVertex sys X0 K x_tilde_N x_tilde_N x_tilde_N α_tilde_N u_tilde_N j := by
      rw [terminalResidualVertex_def, tubeResidualVertex_def, terminalVertex_def,
        terminalInputVertex_def, tubeInputVertex_def]
    rw [hres]; exact hstep.2.1 j
  · have hreg : terminalRegressorVertex sys X0 K x_tilde_N u_tilde_N α_tilde_N j =
        tubeRegressorVertex sys X0 K x_tilde_N x_tilde_N α_tilde_N u_tilde_N j := by
      rw [terminalRegressorVertex_def, tubeRegressorVertex_def, terminalVertex_def,
        terminalInputVertex_def, tubeInputVertex_def]
    rw [hreg]; exact hstep.2.2 j

/-- Repaired stagewise predicted-tube approximation using
`stackedTubeVec z_hat_cur x_bar_cur v_cur`. -/
def SatisfiesApproxPredictedStep (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) (hq : 0 < q) {N : ℕ} (s : ℕ)
    (x_k : Fin n → ℝ) (h_θ_k : Fin n_θ → ℝ) (θ_bar_k : Fin p → ℝ)
    (x_bar : Fin (N + 1) → Fin n → ℝ) (v : Fin N → Fin m → ℝ)
    (z_hat_cur z_hat_next x_bar_cur : Fin n → ℝ) (α_hat_cur α_hat_next : ℝ) (v_cur : Fin m → ℝ)
    (Λ_k : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ) (Λ_hat_base : Matrix (Fin n_x) (Fin n_θ) ℝ)
    (Λ_hat_delta : Matrix (Fin n_x) (Fin s × Fin n_w) ℝ) : Prop :=
  (∀ r c, 0 ≤ Λ_hat_base r c + α_hat_cur * minVertexMultiplier hq Λ_k r c) ∧
    (∀ r c, 0 ≤ Λ_hat_delta r c) ∧
    Matrix.fromCols Λ_hat_base Λ_hat_delta * predictedParamMat sys K θ_bar_k x_k x_bar v s =
      X0.H_x * coupledRegressorMat sys K (stackedTubeVec z_hat_cur x_bar_cur v_cur) ∧
    Matrix.fromCols Λ_hat_base Λ_hat_delta *ᵥ
        predictedParamRhs sys h_θ_k K θ_bar_k x_k x_bar v s +
      α_hat_cur • maxVertexBound sys X0 K hq h_θ_k Λ_k +
      X0.H_x *ᵥ (coupledNominalMat sys K *ᵥ stackedTubeVec z_hat_cur x_bar_cur v_cur) -
      X0.H_x *ᵥ z_hat_next - α_hat_next • 1 ≤ -supportWBar sys X0

lemma satisfiesApproxPredictedStep_def (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ) (hq : 0 < q) {N : ℕ} (s : ℕ)
    (x_k : Fin n → ℝ) (h_θ_k : Fin n_θ → ℝ) (θ_bar_k : Fin p → ℝ)
    (x_bar : Fin (N + 1) → Fin n → ℝ) (v : Fin N → Fin m → ℝ)
    (z_hat_cur z_hat_next x_bar_cur : Fin n → ℝ) (α_hat_cur α_hat_next : ℝ) (v_cur : Fin m → ℝ)
    (Λ_k : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ) (Λ_hat_base : Matrix (Fin n_x) (Fin n_θ) ℝ)
    (Λ_hat_delta : Matrix (Fin n_x) (Fin s × Fin n_w) ℝ) :
    SatisfiesApproxPredictedStep sys X0 K hq s x_k h_θ_k θ_bar_k x_bar v z_hat_cur z_hat_next
        x_bar_cur α_hat_cur α_hat_next v_cur Λ_k Λ_hat_base Λ_hat_delta =
      ((∀ r c, 0 ≤ Λ_hat_base r c + α_hat_cur * minVertexMultiplier hq Λ_k r c) ∧
        (∀ r c, 0 ≤ Λ_hat_delta r c) ∧
        Matrix.fromCols Λ_hat_base Λ_hat_delta * predictedParamMat sys K θ_bar_k x_k x_bar v s =
          X0.H_x * coupledRegressorMat sys K (stackedTubeVec z_hat_cur x_bar_cur v_cur) ∧
        Matrix.fromCols Λ_hat_base Λ_hat_delta *ᵥ
            predictedParamRhs sys h_θ_k K θ_bar_k x_k x_bar v s +
          α_hat_cur • maxVertexBound sys X0 K hq h_θ_k Λ_k +
          X0.H_x *ᵥ (coupledNominalMat sys K *ᵥ stackedTubeVec z_hat_cur x_bar_cur v_cur) -
          X0.H_x *ᵥ z_hat_next - α_hat_next • 1 ≤ -supportWBar sys X0) := rfl

@[simp, grind =] lemma satisfiesApproxPredictedStep_iff
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    {K : Matrix (Fin m) (Fin n) ℝ} {hq : 0 < q} {N s : ℕ} {x_k : Fin n → ℝ}
    {h_θ_k : Fin n_θ → ℝ} {θ_bar_k : Fin p → ℝ} {x_bar : Fin (N + 1) → Fin n → ℝ}
    {v : Fin N → Fin m → ℝ} {z_hat_cur z_hat_next x_bar_cur : Fin n → ℝ}
    {α_hat_cur α_hat_next : ℝ} {v_cur : Fin m → ℝ}
    {Λ_k : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ} {Λ_hat_base : Matrix (Fin n_x) (Fin n_θ) ℝ}
    {Λ_hat_delta : Matrix (Fin n_x) (Fin s × Fin n_w) ℝ} :
    SatisfiesApproxPredictedStep sys X0 K hq s x_k h_θ_k θ_bar_k x_bar v z_hat_cur z_hat_next
        x_bar_cur α_hat_cur α_hat_next v_cur Λ_k Λ_hat_base Λ_hat_delta ↔
      (∀ r c, 0 ≤ Λ_hat_base r c + α_hat_cur * minVertexMultiplier hq Λ_k r c) ∧
        (∀ r c, 0 ≤ Λ_hat_delta r c) ∧
        Matrix.fromCols Λ_hat_base Λ_hat_delta * predictedParamMat sys K θ_bar_k x_k x_bar v s =
          X0.H_x * coupledRegressorMat sys K (stackedTubeVec z_hat_cur x_bar_cur v_cur) ∧
        Matrix.fromCols Λ_hat_base Λ_hat_delta *ᵥ
            predictedParamRhs sys h_θ_k K θ_bar_k x_k x_bar v s +
          α_hat_cur • maxVertexBound sys X0 K hq h_θ_k Λ_k +
          X0.H_x *ᵥ (coupledNominalMat sys K *ᵥ stackedTubeVec z_hat_cur x_bar_cur v_cur) -
          X0.H_x *ᵥ z_hat_next - α_hat_next • 1 ≤ -supportWBar sys X0 := Iff.rfl

/-- **Stagewise sufficiency of the predicted-tube approximation**: if `0 ≤ α_hat_cur`, `Λ_k`
satisfies `IsPrecomputedVertexMultiplier`, and `SatisfiesApproxPredictedStep` holds, then
`Matrix.fromCols (Λ_hat_base + α_hat_cur • Λ_k j) Λ_hat_delta` is entrywise nonnegative and
satisfies the vertex predicted-tube LP inequality and equality for all `j : Fin q`. -/
theorem approxPredictedStep_implies_predTubeVertexLP
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    {K : Matrix (Fin m) (Fin n) ℝ} {hq : 0 < q} {N : ℕ} {s : ℕ} {x_k : Fin n → ℝ}
    {h_θ_k : Fin n_θ → ℝ} {θ_bar_k : Fin p → ℝ} {x_bar : Fin (N + 1) → Fin n → ℝ}
    {v : Fin N → Fin m → ℝ} {z_hat_cur z_hat_next x_bar_cur : Fin n → ℝ}
    {α_hat_cur α_hat_next : ℝ} {v_cur : Fin m → ℝ}
    {Λ_k : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ} {Λ_hat_base : Matrix (Fin n_x) (Fin n_θ) ℝ}
    {Λ_hat_delta : Matrix (Fin n_x) (Fin s × Fin n_w) ℝ}
    (hα : 0 ≤ α_hat_cur) (hmult : IsPrecomputedVertexMultiplier sys X0 K Λ_k)
    (happrox : SatisfiesApproxPredictedStep sys X0 K hq s x_k h_θ_k θ_bar_k x_bar v
      z_hat_cur z_hat_next x_bar_cur α_hat_cur α_hat_next v_cur Λ_k Λ_hat_base Λ_hat_delta) :
    (∀ j : Fin q, ∀ r : Fin n_x, ∀ c : Fin n_θ ⊕ (Fin s × Fin n_w),
        0 ≤ Matrix.fromCols (Λ_hat_base + α_hat_cur • Λ_k j) Λ_hat_delta r c) ∧
      (∀ j : Fin q, Matrix.fromCols (Λ_hat_base + α_hat_cur • Λ_k j) Λ_hat_delta *ᵥ
          predictedParamRhs sys h_θ_k K θ_bar_k x_k x_bar v s +
        X0.H_x *ᵥ predTubeResidualVertex sys X0 K z_hat_cur z_hat_next x_bar_cur α_hat_cur
          v_cur j - α_hat_next • 1 ≤ -supportWBar sys X0) ∧
      (∀ j : Fin q, X0.H_x * predTubeRegressorVertex sys X0 K z_hat_cur x_bar_cur α_hat_cur
          v_cur j = Matrix.fromCols (Λ_hat_base + α_hat_cur • Λ_k j) Λ_hat_delta *
          predictedParamMat sys K θ_bar_k x_k x_bar v s) := by
  rcases happrox with ⟨hnn_base, hnn_delta, heq, hineq⟩
  refine ⟨fun j r c ↦ ?_, fun j r ↦ ?_, fun j ↦ ?_⟩
  · cases c with
    | inl c₁ =>
      have h1 := hnn_base r c₁
      have h2 := mul_le_mul_of_nonneg_left (minVertexMultiplier_le hq Λ_k j r c₁) hα
      change 0 ≤ Λ_hat_base r c₁ + α_hat_cur * Λ_k j r c₁; linarith
    | inr c₂ => exact hnn_delta r c₂
  · have hmulVec_split :
        Matrix.fromCols (Λ_hat_base + α_hat_cur • Λ_k j) Λ_hat_delta *ᵥ
            predictedParamRhs sys h_θ_k K θ_bar_k x_k x_bar v s =
          Matrix.fromCols Λ_hat_base Λ_hat_delta *ᵥ
              predictedParamRhs sys h_θ_k K θ_bar_k x_k x_bar v s +
            α_hat_cur • (Λ_k j *ᵥ h_θ_k) := by
      ext row; rw [predictedParamRhs_def]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromCols_apply_inl,
        Matrix.fromCols_apply_inr, Sum.elim_inl, Sum.elim_inr, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, Pi.add_apply, Pi.smul_apply]
      simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; ring
    rw [hmulVec_split, predTubeResidualVertex_eq_tubeResidualVertex,
      tubeResidualVertex_eq_coupledNominalMat_sub_add]
    have hmax := mul_le_mul_of_nonneg_left (le_maxVertexBound sys X0 K hq h_θ_k Λ_k j r) hα
    have hr := hineq r
    simp only [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hmax hr ⊢
    linarith
  · have hmul_split :
        Matrix.fromCols (Λ_hat_base + α_hat_cur • Λ_k j) Λ_hat_delta *
            predictedParamMat sys K θ_bar_k x_k x_bar v s =
          Matrix.fromCols Λ_hat_base Λ_hat_delta *
              predictedParamMat sys K θ_bar_k x_k x_bar v s +
            α_hat_cur • (Λ_k j * sys.H_θ) := by
      ext row col; rw [predictedParamMat_def]
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromCols_apply_inl,
        Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; ring
    rw [hmul_split, predTubeRegressorVertex_eq_tubeRegressorVertex,
      tubeRegressorVertex_eq_coupledRegressorMat_add, Matrix.mul_add, Matrix.mul_smul, ← heq,
      ← hmult j]

/-- Horizon-level corollary of `approxPredictedStep_implies_predTubeVertexLP` producing
`SatisfiesPredictedTubeLP`. -/
theorem approxPredictedStep_implies_satisfiesPredictedTubeLP
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    {K : Matrix (Fin m) (Fin n) ℝ} {hq : 0 < q} {N N_θ : ℕ} {x_k : Fin n → ℝ}
    {h_θ_k : Fin n_θ → ℝ} {θ_bar_k : Fin p → ℝ} {x_bar z_hat : Fin (N + 1) → Fin n → ℝ}
    {α_hat : Fin (N + 1) → ℝ} {v : Fin N → Fin m → ℝ}
    {Λ_k : Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ}
    {Λ_hat_base : Fin N → Matrix (Fin n_x) (Fin n_θ) ℝ}
    {Λ_hat_delta : ∀ l : Fin N, Matrix (Fin n_x) (Fin (min l.val N_θ) × Fin n_w) ℝ}
    (hα : ∀ l : Fin N, 0 ≤ α_hat l.castSucc) (hmult : IsPrecomputedVertexMultiplier sys X0 K Λ_k)
    (hx0 : -X0.H_x *ᵥ z_hat 0 - α_hat 0 • 1 ≤ -X0.H_x *ᵥ x_k)
    (happrox : ∀ l : Fin N, SatisfiesApproxPredictedStep sys X0 K hq (min l.val N_θ) x_k h_θ_k
      θ_bar_k x_bar v (z_hat l.castSucc) (z_hat l.succ) (x_bar l.castSucc) (α_hat l.castSucc)
      (α_hat l.succ) (v l) Λ_k (Λ_hat_base l) (Λ_hat_delta l)) :
    SatisfiesPredictedTubeLP sys X0 K N N_θ x_k h_θ_k θ_bar_k x_bar z_hat α_hat v
      (fun l j ↦ Matrix.fromCols (Λ_hat_base l + α_hat l.castSucc • Λ_k j) (Λ_hat_delta l)) := by
  have hstep := fun l : Fin N ↦
    approxPredictedStep_implies_predTubeVertexLP (hα l) hmult (happrox l)
  rw [satisfiesPredictedTubeLP_iff]
  exact ⟨fun l ↦ (hstep l).1, hx0, fun l ↦ (hstep l).2.1, fun l ↦ (hstep l).2.2⟩

end TubeInclusionApprox

end Papers.arxiv_2202_02351
