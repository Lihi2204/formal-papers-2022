module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sachin Shivakumar, Amritam Das, and Matthew M. Peet, "Representation of linear PDEs with spatial
integral terms as Partial Integral Equations", arXiv:2212.08119 (v1),
https://arxiv.org/abs/2212.08119. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2212_08119.PIOperators

/-!
# Parametric PDEs with Spatial Integral Terms and Boundary Admissibility

This module formalizes parametric one-dimensional linear PDEs with spatial integral terms,
boundary conditions defining the generator domain $X$, PDE solutions, and the boundary
admissibility condition $\det(B_T) \ne 0$.

## Main declarations

- **Block matrices**: `block2x1`, `block1x2`, `block2x2` and Euclidean action lemmas.
- **State dimensions and trace/derivative vectors**: `nxDim`, `nsDim`, `xbDim`, `xdDim`,
  `SobolevState.contTrace`, `SobolevState.contTraceAt`, `SobolevState.boundaryVec`,
  `SobolevState.allDerivs`.
- **PDE parameters, domain, and solutions**: `BoundaryParams`, `BoundaryParams.biL2`,
  `PDEDynamicsParams`, `inPDEDomain`, `pdeRHS`, `IsPDESolution`, `SatisfiesPDE`,
  `HasPDEDomainDeriv`, `SatisfiesRegularPDE`, `IsClassicalPDESolution`,
  `HasEverywherePDEDomainDeriv`.
- **Boundary admissibility and Appendix matrices**: `shiftTMatrix`, `shiftQMatrix`,
  `liftU1Matrix`, `liftU2Matrix`, `projStateMatrix`, `injectStateMatrix`, `boundaryTCLM`,
  `boundaryTMatrix`, `IsAdmissibleBC`, `boundaryInvCLM`, `isAdmissibleBC_iff_det`.

## Source correspondence

- `integral_representation_acc2023.tex` (`arXiv:2212.08119v1`):
  - Section IV, Eqs. `\eqref{eq:odepde_bc}`, `\eqref{eq:odepde_b}`,
    `\eqref{eq:odepde_general_domain}`, `\eqref{eq:BC-parms}`, `\eqref{eq:general_pde_}`,
    `\eqref{eq:pde-parms}` and Definition 4: parametric PDE model and
    generator domain $X$.
  - Subsection V.A, Definition 5 (`\eqref{as:invertible}`):
    admissible boundary conditions via invertibility of $B_T$.
  - Appendix: block matrices $T, Q, U_1, U_2$.

## Formalization notes

1. `BoundaryParams.BI` uses `IntervalLinfty` ($L_\infty$) rather than `IntervalL2Matrix` ($L_2$) as
   written in Section IV, because $B_I \in L_\infty$ is required for $B_Q, G_1, G_2 \in L_\infty$
   and $\mathcal{T}, \mathcal{A} \in [\Pi_3]$ (see `Papers/arxiv_2212_08119/README.md`,
   `## Formalization Notes`).
2. `shiftTMatrix` and `shiftQMatrix` parameterize the shift argument $\tau$ so that
   $T_{\text{shift}}(0) = I_{n_S}$ even when $a \ne 0$ (see `Papers/arxiv_2212_08119/README.md`,
   `## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2212_08119

open scoped ENNReal Matrix
open MeasureTheory

/-! ### Block matrix constructors and Euclidean actions -/

/-- Vertical block concatenation $\begin{bmatrix} A \\ B \end{bmatrix}$ of matrices of dimensions
$m_1 \times k$ and $m_2 \times k$. -/
@[expose] def block2x1 {m₁ m₂ k : ℕ} (A : Matrix (Fin m₁) (Fin k) ℝ)
    (B : Matrix (Fin m₂) (Fin k) ℝ) : Matrix (Fin (m₁ + m₂)) (Fin k) ℝ :=
  Matrix.of fun i j ↦ Sum.elim (fun i₁ ↦ A i₁ j) (fun i₂ ↦ B i₂ j) (finSumFinEquiv.symm i)

/-- Unfolding identity for `block2x1`. -/
theorem block2x1_def {m₁ m₂ k : ℕ} (A : Matrix (Fin m₁) (Fin k) ℝ)
    (B : Matrix (Fin m₂) (Fin k) ℝ) :
    block2x1 A B =
      Matrix.of fun i j ↦ Sum.elim (fun i₁ ↦ A i₁ j) (fun i₂ ↦ B i₂ j) (finSumFinEquiv.symm i) := by
  rfl

/-- Horizontal block concatenation $\begin{bmatrix} A & B \end{bmatrix}$ of matrices of dimensions
$m \times k_1$ and $m \times k_2$. -/
@[expose] def block1x2 {m k₁ k₂ : ℕ} (A : Matrix (Fin m) (Fin k₁) ℝ)
    (B : Matrix (Fin m) (Fin k₂) ℝ) : Matrix (Fin m) (Fin (k₁ + k₂)) ℝ :=
  Matrix.of fun i j ↦ Sum.elim (fun j₁ ↦ A i j₁) (fun j₂ ↦ B i j₂) (finSumFinEquiv.symm j)

/-- Unfolding identity for `block1x2`. -/
theorem block1x2_def {m k₁ k₂ : ℕ} (A : Matrix (Fin m) (Fin k₁) ℝ)
    (B : Matrix (Fin m) (Fin k₂) ℝ) :
    block1x2 A B =
      Matrix.of fun i j ↦ Sum.elim (fun j₁ ↦ A i j₁) (fun j₂ ↦ B i j₂) (finSumFinEquiv.symm j) := by
  rfl

/-- Two-by-two block matrix $\begin{bmatrix} A & B \\ C & D \end{bmatrix}$ of dimension
$(m_1 + m_2) \times (k_1 + k_2)$. -/
@[expose] def block2x2 {m₁ m₂ k₁ k₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin k₁) ℝ) (B : Matrix (Fin m₁) (Fin k₂) ℝ)
    (C : Matrix (Fin m₂) (Fin k₁) ℝ) (D : Matrix (Fin m₂) (Fin k₂) ℝ) :
    Matrix (Fin (m₁ + m₂)) (Fin (k₁ + k₂)) ℝ :=
  block2x1 (block1x2 A B) (block1x2 C D)

/-- Unfolding identity for `block2x2`. -/
theorem block2x2_def {m₁ m₂ k₁ k₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin k₁) ℝ) (B : Matrix (Fin m₁) (Fin k₂) ℝ)
    (C : Matrix (Fin m₂) (Fin k₁) ℝ) (D : Matrix (Fin m₂) (Fin k₂) ℝ) :
    block2x2 A B C D = block2x1 (block1x2 A B) (block1x2 C D) := by
  rfl

@[simp]
theorem block1x2_mul_block2x1 {m k₁ k₂ n : ℕ}
    (A : Matrix (Fin m) (Fin k₁) ℝ) (B : Matrix (Fin m) (Fin k₂) ℝ)
    (C : Matrix (Fin k₁) (Fin n) ℝ) (D : Matrix (Fin k₂) (Fin n) ℝ) :
    block1x2 A B * block2x1 C D = A * C + B * D := by
  ext i j
  simp only [block1x2, block2x1, Matrix.mul_apply, Matrix.of_apply, Matrix.add_apply]
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp

@[simp]
theorem block2x2_mul_block2x1 {m₁ m₂ k₁ k₂ n : ℕ}
    (A : Matrix (Fin m₁) (Fin k₁) ℝ) (B : Matrix (Fin m₁) (Fin k₂) ℝ)
    (C : Matrix (Fin m₂) (Fin k₁) ℝ) (D : Matrix (Fin m₂) (Fin k₂) ℝ)
    (E : Matrix (Fin k₁) (Fin n) ℝ) (F : Matrix (Fin k₂) (Fin n) ℝ) :
    block2x2 A B C D * block2x1 E F = block2x1 (A * E + B * F) (C * E + D * F) := by
  ext i j
  rcases finSumFinEquiv.surjective i with ⟨i₁ | i₂, rfl⟩
  · have h := congrFun (congrFun (block1x2_mul_block2x1 A B E F) i₁) j
    simpa [block2x2, block2x1, Matrix.mul_apply] using h
  · have h := congrFun (congrFun (block1x2_mul_block2x1 C D E F) i₂) j
    simpa [block2x2, block2x1, Matrix.mul_apply] using h

@[simp]
theorem block1x2_mul_block2x2 {m k₁ k₂ n₁ n₂ : ℕ}
    (A : Matrix (Fin m) (Fin k₁) ℝ) (B : Matrix (Fin m) (Fin k₂) ℝ)
    (E : Matrix (Fin k₁) (Fin n₁) ℝ) (F : Matrix (Fin k₁) (Fin n₂) ℝ)
    (G : Matrix (Fin k₂) (Fin n₁) ℝ) (H : Matrix (Fin k₂) (Fin n₂) ℝ) :
    block1x2 A B * block2x2 E F G H = block1x2 (A * E + B * G) (A * F + B * H) := by
  ext i j
  rcases finSumFinEquiv.surjective j with ⟨j₁ | j₂, rfl⟩
  · have h := congrFun (congrFun (block1x2_mul_block2x1 A B E G) i) j₁
    simp only [block2x2, block2x1, block1x2, Matrix.mul_apply, Matrix.of_apply,
      Equiv.symm_apply_apply, Sum.elim_inl] at h ⊢
    exact h
  · have h := congrFun (congrFun (block1x2_mul_block2x1 A B F H) i) j₂
    simp only [block2x2, block2x1, block1x2, Matrix.mul_apply, Matrix.of_apply,
      Equiv.symm_apply_apply, Sum.elim_inr] at h ⊢
    exact h

@[simp]
theorem block2x2_mul_block2x2 {m₁ m₂ k₁ k₂ n₁ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin k₁) ℝ) (B : Matrix (Fin m₁) (Fin k₂) ℝ)
    (C : Matrix (Fin m₂) (Fin k₁) ℝ) (D : Matrix (Fin m₂) (Fin k₂) ℝ)
    (E : Matrix (Fin k₁) (Fin n₁) ℝ) (F : Matrix (Fin k₁) (Fin n₂) ℝ)
    (G : Matrix (Fin k₂) (Fin n₁) ℝ) (H : Matrix (Fin k₂) (Fin n₂) ℝ) :
    block2x2 A B C D * block2x2 E F G H =
      block2x2 (A * E + B * G) (A * F + B * H) (C * E + D * G) (C * F + D * H) := by
  ext i j
  rcases finSumFinEquiv.surjective i with ⟨i₁ | i₂, rfl⟩
  · have h := congrFun (congrFun (block1x2_mul_block2x2 A B E F G H) i₁) j
    simpa [block2x2, block2x1, Matrix.mul_apply] using h
  · have h := congrFun (congrFun (block1x2_mul_block2x2 C D E F G H) i₂) j
    simpa [block2x2, block2x1, Matrix.mul_apply] using h

@[simp]
theorem matrixToEuclideanCLM_block2x1_apply {m₁ m₂ k : ℕ}
    (A : Matrix (Fin m₁) (Fin k) ℝ) (B : Matrix (Fin m₂) (Fin k) ℝ)
    (v : EuclideanSpace ℝ (Fin k)) :
    matrixToEuclideanCLM (block2x1 A B) v =
      euclidInclLeft (matrixToEuclideanCLM A v) + euclidInclRight (matrixToEuclideanCLM B v) := by
  ext i
  rcases finSumFinEquiv.surjective i with ⟨i₁ | i₂, rfl⟩
  · simp [block2x1, matrixToEuclideanCLM_apply, Matrix.mulVec, dotProduct]
  · simp [block2x1, matrixToEuclideanCLM_apply, Matrix.mulVec, dotProduct]

@[simp]
theorem matrixToEuclideanCLM_block1x2_apply {m k₁ k₂ : ℕ}
    (A : Matrix (Fin m) (Fin k₁) ℝ) (B : Matrix (Fin m) (Fin k₂) ℝ)
    (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin k₂)) :
    matrixToEuclideanCLM (block1x2 A B) (euclidInclLeft x + euclidInclRight y) =
      matrixToEuclideanCLM A x + matrixToEuclideanCLM B y := by
  ext i
  simp only [block1x2, matrixToEuclideanCLM_apply, Matrix.mulVec, dotProduct, PiLp.add_apply,
    Matrix.of_apply]
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp

@[simp]
theorem matrixToEuclideanCLM_block2x2_apply {m₁ m₂ k₁ k₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin k₁) ℝ) (B : Matrix (Fin m₁) (Fin k₂) ℝ)
    (C : Matrix (Fin m₂) (Fin k₁) ℝ) (D : Matrix (Fin m₂) (Fin k₂) ℝ)
    (x : EuclideanSpace ℝ (Fin k₁)) (y : EuclideanSpace ℝ (Fin k₂)) :
    matrixToEuclideanCLM (block2x2 A B C D) (euclidInclLeft x + euclidInclRight y) =
      euclidInclLeft (matrixToEuclideanCLM A x + matrixToEuclideanCLM B y) +
        euclidInclRight (matrixToEuclideanCLM C x + matrixToEuclideanCLM D y) := by
  rw [block2x2, matrixToEuclideanCLM_block2x1_apply, matrixToEuclideanCLM_block1x2_apply,
    matrixToEuclideanCLM_block1x2_apply]

/-! ### Continuity dimensions, state trace vectors $\mathbf{x}_c, x_b, \mathbf{x}_D$,
and PDE model -/

/-- Total PDE state dimension $n_{\mathbf{x}} = n_0 + n_1 + n_2$. -/
abbrev nxDim (n₀ n₁ n₂ : ℕ) : ℕ :=
  n₀ + n₁ + n₂

/-- Unfolding identity for `nxDim`. -/
theorem nxDim_def (n₀ n₁ n₂ : ℕ) : nxDim n₀ n₁ n₂ = n₀ + n₁ + n₂ :=
  rfl

/-- Total boundary-trace dimension $n_S = n_1 + 2 n_2 = n_1 + n_2 + n_2$. -/
abbrev nsDim (n₁ n₂ : ℕ) : ℕ :=
  n₁ + n₂ + n₂

/-- Unfolding identity for `nsDim`. -/
theorem nsDim_def (n₁ n₂ : ℕ) : nsDim n₁ n₂ = n₁ + n₂ + n₂ :=
  rfl

/-- Full boundary-value vector dimension $2 n_S = n_S + n_S$. -/
abbrev xbDim (n₁ n₂ : ℕ) : ℕ :=
  nsDim n₁ n₂ + nsDim n₁ n₂

/-- Unfolding identity for `xbDim`. -/
theorem xbDim_def (n₁ n₂ : ℕ) : xbDim n₁ n₂ = nsDim n₁ n₂ + nsDim n₁ n₂ :=
  rfl

/-- Full spatial-derivative vector dimension $n_{\mathbf{x}} + n_S$. -/
abbrev xdDim (n₀ n₁ n₂ : ℕ) : ℕ :=
  nxDim n₀ n₁ n₂ + nsDim n₁ n₂

/-- Unfolding identity for `xdDim`. -/
theorem xdDim_def (n₀ n₁ n₂ : ℕ) : xdDim n₀ n₁ n₂ = nxDim n₀ n₁ n₂ + nsDim n₁ n₂ :=
  rfl

/-- Lifted left binary block inclusion $L_2^{m_1}[a, b] \to L_2^{m_1 + m_2}[a, b]$. -/
def IntervalL2.inclLeft {a b : ℝ} {m₁ m₂ : ℕ} :
    IntervalL2 a b m₁ →L[ℝ] IntervalL2 a b (m₁ + m₂) :=
  (euclidInclLeft (m₁ := m₁) (m₂ := m₂)).compLpL 2 (volume.restrict (Set.Ioo a b))

/-- Unfolding identity for `IntervalL2.inclLeft`. -/
theorem IntervalL2.inclLeft_def {a b : ℝ} {m₁ m₂ : ℕ} :
    IntervalL2.inclLeft (a := a) (b := b) (m₁ := m₁) (m₂ := m₂) =
      (euclidInclLeft (m₁ := m₁) (m₂ := m₂)).compLpL 2 (volume.restrict (Set.Ioo a b)) := by
  unfold IntervalL2.inclLeft
  rfl

/-- Lifted right binary block inclusion $L_2^{m_2}[a, b] \to L_2^{m_1 + m_2}[a, b]$. -/
def IntervalL2.inclRight {a b : ℝ} {m₁ m₂ : ℕ} :
    IntervalL2 a b m₂ →L[ℝ] IntervalL2 a b (m₁ + m₂) :=
  (euclidInclRight (m₁ := m₁) (m₂ := m₂)).compLpL 2 (volume.restrict (Set.Ioo a b))

/-- Unfolding identity for `IntervalL2.inclRight`. -/
theorem IntervalL2.inclRight_def {a b : ℝ} {m₁ m₂ : ℕ} :
    IntervalL2.inclRight (a := a) (b := b) (m₁ := m₁) (m₂ := m₂) =
      (euclidInclRight (m₁ := m₁) (m₂ := m₂)).compLpL 2 (volume.restrict (Set.Ioo a b)) := by
  unfold IntervalL2.inclRight
  rfl

/-- Lifted left binary block projection $L_2^{m_1 + m_2}[a, b] \to L_2^{m_1}[a, b]$. -/
def IntervalL2.projLeft {a b : ℝ} {m₁ m₂ : ℕ} :
    IntervalL2 a b (m₁ + m₂) →L[ℝ] IntervalL2 a b m₁ :=
  (euclidProjLeft (m₁ := m₁) (m₂ := m₂)).compLpL 2 (volume.restrict (Set.Ioo a b))

/-- Unfolding identity for `IntervalL2.projLeft`. -/
theorem IntervalL2.projLeft_def {a b : ℝ} {m₁ m₂ : ℕ} :
    IntervalL2.projLeft (a := a) (b := b) (m₁ := m₁) (m₂ := m₂) =
      (euclidProjLeft (m₁ := m₁) (m₂ := m₂)).compLpL 2 (volume.restrict (Set.Ioo a b)) := by
  unfold IntervalL2.projLeft
  rfl

/-- Lifted right binary block projection $L_2^{m_1 + m_2}[a, b] \to L_2^{m_2}[a, b]$. -/
def IntervalL2.projRight {a b : ℝ} {m₁ m₂ : ℕ} :
    IntervalL2 a b (m₁ + m₂) →L[ℝ] IntervalL2 a b m₂ :=
  (euclidProjRight (m₁ := m₁) (m₂ := m₂)).compLpL 2 (volume.restrict (Set.Ioo a b))

/-- Unfolding identity for `IntervalL2.projRight`. -/
theorem IntervalL2.projRight_def {a b : ℝ} {m₁ m₂ : ℕ} :
    IntervalL2.projRight (a := a) (b := b) (m₁ := m₁) (m₂ := m₂) =
      (euclidProjRight (m₁ := m₁) (m₂ := m₂)).compLpL 2 (volume.restrict (Set.Ioo a b)) := by
  unfold IntervalL2.projRight
  rfl

/-- Almost-everywhere evaluation of `IntervalL2.inclLeft u` on `(a, b)`. -/
theorem IntervalL2.coeFn_inclLeft {a b : ℝ} {m₁ m₂ : ℕ} (u : IntervalL2 a b m₁) :
    (IntervalL2.inclLeft (m₂ := m₂) u : ℝ → EuclideanSpace ℝ (Fin (m₁ + m₂))) =ᵐ[
      volume.restrict (Set.Ioo a b)] fun s ↦ euclidInclLeft (u s) :=
  (euclidInclLeft (m₁ := m₁) (m₂ := m₂)).coeFn_compLpL u

/-- Almost-everywhere evaluation of `IntervalL2.inclRight v` on `(a, b)`. -/
theorem IntervalL2.coeFn_inclRight {a b : ℝ} {m₁ m₂ : ℕ} (v : IntervalL2 a b m₂) :
    (IntervalL2.inclRight (m₁ := m₁) v : ℝ → EuclideanSpace ℝ (Fin (m₁ + m₂))) =ᵐ[
      volume.restrict (Set.Ioo a b)] fun s ↦ euclidInclRight (v s) :=
  (euclidInclRight (m₁ := m₁) (m₂ := m₂)).coeFn_compLpL v

/-- Almost-everywhere evaluation of `IntervalL2.projLeft w` on `(a, b)`. -/
theorem IntervalL2.coeFn_projLeft {a b : ℝ} {m₁ m₂ : ℕ} (w : IntervalL2 a b (m₁ + m₂)) :
    (IntervalL2.projLeft (m₂ := m₂) w : ℝ → EuclideanSpace ℝ (Fin m₁)) =ᵐ[
      volume.restrict (Set.Ioo a b)] fun s ↦ euclidProjLeft (w s) :=
  (euclidProjLeft (m₁ := m₁) (m₂ := m₂)).coeFn_compLpL w

/-- Almost-everywhere evaluation of `IntervalL2.projRight w` on `(a, b)`. -/
theorem IntervalL2.coeFn_projRight {a b : ℝ} {m₁ m₂ : ℕ} (w : IntervalL2 a b (m₁ + m₂)) :
    (IntervalL2.projRight (m₁ := m₁) w : ℝ → EuclideanSpace ℝ (Fin m₂)) =ᵐ[
      volume.restrict (Set.Ioo a b)] fun s ↦ euclidProjRight (w s) :=
  (euclidProjRight (m₁ := m₁) (m₂ := m₂)).coeFn_compLpL w

/-- Vector of continuous spatial derivatives $\mathbf{x}_c =
\mathrm{col}(\mathbf{x}_1, \mathbf{x}_2, \partial_s \mathbf{x}_2) \in L_2^{n_S}[a, b]$. -/
@[expose] def SobolevState.contTrace {a b : ℝ} {n₀ n₁ n₂ : ℕ}
    (x : SobolevState a b n₀ n₁ n₂) : IntervalL2 a b (nsDim n₁ n₂) :=
  IntervalL2.incl30 (IntervalH1.value x.x1) + IntervalL2.incl31 (IntervalH2.value x.x2) +
    IntervalL2.incl32 (IntervalH2.deriv x.x2)

/-- Unfolding identity for `SobolevState.contTrace`. -/
theorem SobolevState.contTrace_def {a b : ℝ} {n₀ n₁ n₂ : ℕ}
    (x : SobolevState a b n₀ n₁ n₂) :
    SobolevState.contTrace x =
      IntervalL2.incl30 (IntervalH1.value x.x1) + IntervalL2.incl31 (IntervalH2.value x.x2) +
        IntervalL2.incl32 (IntervalH2.deriv x.x2) :=
  rfl

/-- Pointwise evaluation of the continuous representative $\mathbf{x}_c(s) \in \mathbb{R}^{n_S}$
for $s \in [a, b]$. -/
@[expose] def SobolevState.contTraceAt {a b : ℝ} {n₀ n₁ n₂ : ℕ}
    (x : SobolevState a b n₀ n₁ n₂) (s : ℝ) : EuclideanSpace ℝ (Fin (nsDim n₁ n₂)) :=
  euclidIncl30 (IntervalH1.contRep x.x1 s) +
    euclidIncl31 (IntervalH1.contRep (IntervalH2.lowerOrder x.x2) s) +
    euclidIncl32 (IntervalH1.contRep (IntervalH2.derivH1 x.x2) s)

/-- Unfolding identity for `SobolevState.contTraceAt`. -/
theorem SobolevState.contTraceAt_def {a b : ℝ} {n₀ n₁ n₂ : ℕ}
    (x : SobolevState a b n₀ n₁ n₂) (s : ℝ) :
    SobolevState.contTraceAt x s =
      euclidIncl30 (IntervalH1.contRep x.x1 s) +
        euclidIncl31 (IntervalH1.contRep (IntervalH2.lowerOrder x.x2) s) +
        euclidIncl32 (IntervalH1.contRep (IntervalH2.derivH1 x.x2) s) :=
  rfl

/-- Full boundary-value vector $x_b = \mathrm{col}(\mathbf{x}_c(a), \mathbf{x}_c(b))
\in \mathbb{R}^{2 n_S}$. -/
@[expose] def SobolevState.boundaryVec {a b : ℝ} {n₀ n₁ n₂ : ℕ}
    (x : SobolevState a b n₀ n₁ n₂) : EuclideanSpace ℝ (Fin (xbDim n₁ n₂)) :=
  euclidInclLeft (SobolevState.contTraceAt x a) + euclidInclRight (SobolevState.contTraceAt x b)

/-- Unfolding identity for `SobolevState.boundaryVec`. -/
theorem SobolevState.boundaryVec_def {a b : ℝ} {n₀ n₁ n₂ : ℕ}
    (x : SobolevState a b n₀ n₁ n₂) :
    SobolevState.boundaryVec x =
      euclidInclLeft (SobolevState.contTraceAt x a) +
        euclidInclRight (SobolevState.contTraceAt x b) :=
  rfl

/-- Vector of all well-defined spatial derivatives $\mathbf{x}_D =
\mathrm{col}(\mathbf{x}_0, \mathbf{x}_1, \mathbf{x}_2, \partial_s \mathbf{x}_1,
\partial_s \mathbf{x}_2, \partial_s^2 \mathbf{x}_2) \in L_2^{n_{\mathbf{x}} + n_S}[a, b]$. -/
@[expose] def SobolevState.allDerivs {a b : ℝ} {n₀ n₁ n₂ : ℕ}
    (x : SobolevState a b n₀ n₁ n₂) : IntervalL2 a b (xdDim n₀ n₁ n₂) :=
  IntervalL2.inclLeft (SobolevState.toL2 x) +
    IntervalL2.inclRight
      (IntervalL2.incl30 (IntervalH1.deriv x.x1) +
        IntervalL2.incl31 (IntervalH2.deriv x.x2) +
        IntervalL2.incl32 (IntervalH2.deriv2 x.x2))

/-- Unfolding identity for `SobolevState.allDerivs`. -/
theorem SobolevState.allDerivs_def {a b : ℝ} {n₀ n₁ n₂ : ℕ}
    (x : SobolevState a b n₀ n₁ n₂) :
    SobolevState.allDerivs x =
      IntervalL2.inclLeft (SobolevState.toL2 x) +
        IntervalL2.inclRight
          (IntervalL2.incl30 (IntervalH1.deriv x.x1) +
            IntervalL2.incl31 (IntervalH2.deriv x.x2) +
            IntervalL2.incl32 (IntervalH2.deriv2 x.x2)) :=
  rfl

/-- Boundary-condition parameter tuple $\mathbf{G}_b = \{B, B_I\}$. -/
structure BoundaryParams (a b : ℝ) (n₀ n₁ n₂ nBC : ℕ) : Type where
  /-- Boundary matrix $B \in \mathbb{R}^{n_{BC} \times 2 n_S}$. -/
  B : Matrix (Fin nBC) (Fin (xbDim n₁ n₂)) ℝ
  /-- Integral boundary weight $B_I \in L_\infty^{n_{BC} \times (n_{\mathbf{x}} + n_S)}[a, b]$. -/
  BI : IntervalLinfty a b nBC (xdDim n₀ n₁ n₂)

/-- Views `Gb.BI` in the ambient square-integrable matrix space
$L_2^{n_{BC} \times (n_{\mathbf{x}} + n_S)}[a, b]$. -/
def BoundaryParams.biL2 {a b : ℝ} {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC) :
    IntervalL2Matrix a b nBC (xdDim n₀ n₁ n₂) :=
  IntervalLinfty.toL2Matrix a b Gb.BI

/-- Unfolding identity for `BoundaryParams.biL2`. -/
theorem BoundaryParams.biL2_def {a b : ℝ} {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC) :
    Gb.biL2 = IntervalLinfty.toL2Matrix a b Gb.BI := by
  unfold BoundaryParams.biL2
  rfl

/-- PDE in-domain dynamics parameter tuple $\mathbf{G}_p = \{A_0, A_1, A_2\}$. -/
structure PDEDynamicsParams (a b : ℝ) (n₀ n₁ n₂ : ℕ) : Type where
  /-- Local coefficient $A_0 \in L_\infty^{n_{\mathbf{x}} \times (n_{\mathbf{x}} + n_S)}[a, b]$. -/
  A0 : IntervalLinfty a b (nxDim n₀ n₁ n₂) (xdDim n₀ n₁ n₂)
  /-- Lower Volterra kernel
  $A_1 \in L_\infty^{n_{\mathbf{x}} \times (n_{\mathbf{x}} + n_S)}([a, b]^2)$. -/
  A1 : IntervalLinfty2 a b (nxDim n₀ n₁ n₂) (xdDim n₀ n₁ n₂)
  /-- Upper Volterra kernel
  $A_2 \in L_\infty^{n_{\mathbf{x}} \times (n_{\mathbf{x}} + n_S)}([a, b]^2)$. -/
  A2 : IntervalLinfty2 a b (nxDim n₀ n₁ n₂) (xdDim n₀ n₁ n₂)

/-- Domain $X$ of the infinitesimal generator: $\mathbf{x} \in W^n[a, b]$ satisfying
$B x_b = \int_a^b B_I(s)\mathbf{x}_D(s)\,ds$. -/
@[expose] def inPDEDomain {a b : ℝ} {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC) (x : SobolevState a b n₀ n₁ n₂) : Prop :=
  matrixToEuclideanCLM Gb.B (SobolevState.boundaryVec x) =
    ∫ s in a..b, Gb.BI s (SobolevState.allDerivs x s)

/-- Unfolding equivalence for `inPDEDomain`. -/
theorem inPDEDomain_iff {a b : ℝ} {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC) (x : SobolevState a b n₀ n₁ n₂) :
    inPDEDomain Gb x ↔
      matrixToEuclideanCLM Gb.B (SobolevState.boundaryVec x) =
        ∫ s in a..b, Gb.BI s (SobolevState.allDerivs x s) :=
  Iff.rfl

/-- Spatial right-hand side of the PDE:
$A_0(s)\mathbf{x}_D(s) + \int_a^s A_1(s, \theta)\mathbf{x}_D(\theta)\,d\theta +
\int_s^b A_2(s, \theta)\mathbf{x}_D(\theta)\,d\theta$. -/
@[expose] def pdeRHS {a b : ℝ} {n₀ n₁ n₂ : ℕ}
    (Gp : PDEDynamicsParams a b n₀ n₁ n₂) (x : SobolevState a b n₀ n₁ n₂) :
    IntervalL2 a b (nxDim n₀ n₁ n₂) :=
  threePIOp Gp.A0 Gp.A1 Gp.A2 (SobolevState.allDerivs x)

/-- Unfolding identity for `pdeRHS`. -/
theorem pdeRHS_def {a b : ℝ} {n₀ n₁ n₂ : ℕ}
    (Gp : PDEDynamicsParams a b n₀ n₁ n₂) (x : SobolevState a b n₀ n₁ n₂) :
    pdeRHS Gp x = threePIOp Gp.A0 Gp.A1 Gp.A2 (SobolevState.allDerivs x) :=
  rfl

/-- Solution pair $(\mathbf{x}, \dot{\mathbf{x}})$ to the PDE defined by
$\{n, \mathbf{G}_b, \mathbf{G}_p\}$ with initial condition $\mathbf{x}^0 \in X$, where
$\dot{\mathbf{x}}(t) \in L_2^{n_{\mathbf{x}}}[a, b]$ is the almost-everywhere $L_2$-Fréchet
time derivative. -/
structure IsPDESolution {a b : ℝ} {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC)
    (Gp : PDEDynamicsParams a b n₀ n₁ n₂)
    (x0 : SobolevState a b n₀ n₁ n₂)
    (x : ℝ → SobolevState a b n₀ n₁ n₂)
    (dx : ℝ → IntervalL2 a b (nxDim n₀ n₁ n₂)) : Prop where
  /-- Domain membership $\mathbf{x}(t) \in X$ for all $t \ge 0$. -/
  in_domain : ∀ t : ℝ, 0 ≤ t → inPDEDomain Gb (x t)
  /-- Initial condition $\mathbf{x}(0) = \mathbf{x}^0$. -/
  ic : x 0 = x0
  /-- Almost-everywhere $L_2$-differentiability on $\mathbb{R}_+ = [0, \infty)$. -/
  ae_diff : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
    HasDerivAt (fun τ ↦ SobolevState.toL2 (x τ)) (dx t) t
  /-- Almost-everywhere PDE identity on $\mathbb{R}_+ = [0, \infty)$. -/
  ae_eq : ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
    dx t = pdeRHS Gp (x t)

/-- Existence form of `IsPDESolution`: $\mathbf{x}$ satisfies the PDE defined by
$\{n, \mathbf{G}_b, \mathbf{G}_p\}$ with initial condition $\mathbf{x}^0$. -/
def SatisfiesPDE {a b : ℝ} {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC)
    (Gp : PDEDynamicsParams a b n₀ n₁ n₂)
    (x0 : SobolevState a b n₀ n₁ n₂)
    (x : ℝ → SobolevState a b n₀ n₁ n₂) : Prop :=
  ∃ dx : ℝ → IntervalL2 a b (nxDim n₀ n₁ n₂), IsPDESolution Gb Gp x0 x dx

/-- Unfolding equivalence for `SatisfiesPDE`. -/
theorem satisfiesPDE_iff {a b : ℝ} {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC)
    (Gp : PDEDynamicsParams a b n₀ n₁ n₂)
    (x0 : SobolevState a b n₀ n₁ n₂)
    (x : ℝ → SobolevState a b n₀ n₁ n₂) :
    SatisfiesPDE Gb Gp x0 x ↔
      ∃ dx : ℝ → IntervalL2 a b (nxDim n₀ n₁ n₂), IsPDESolution Gb Gp x0 x dx :=
  Iff.rfl

/-- Almost-everywhere generator-domain regularity of an $L_2$-valued time derivative
$\dot{\mathbf{x}} : \mathbb{R} \to L_2^{n_{\mathbf{x}}}[a, b]$, expressing that
$\dot{\mathbf{x}}(t)$ admits a representative in $X$ almost everywhere on $\mathbb{R}_+$. -/
def HasPDEDomainDeriv {a b : ℝ} {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC)
    (dx : ℝ → IntervalL2 a b (nxDim n₀ n₁ n₂)) : Prop :=
  ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
    ∃ dxt : SobolevState a b n₀ n₁ n₂, inPDEDomain Gb dxt ∧ SobolevState.toL2 dxt = dx t

/-- Unfolding equivalence for `HasPDEDomainDeriv`. -/
theorem hasPDEDomainDeriv_iff {a b : ℝ} {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC)
    (dx : ℝ → IntervalL2 a b (nxDim n₀ n₁ n₂)) :
    HasPDEDomainDeriv Gb dx ↔
      ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)),
        ∃ dxt : SobolevState a b n₀ n₁ n₂, inPDEDomain Gb dxt ∧ SobolevState.toL2 dxt = dx t := by
  unfold HasPDEDomainDeriv
  rfl

/-- Existence form of a PDE solution whose $L_2$ time derivative lies almost everywhere in
$X$. -/
def SatisfiesRegularPDE {a b : ℝ} {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC)
    (Gp : PDEDynamicsParams a b n₀ n₁ n₂)
    (x0 : SobolevState a b n₀ n₁ n₂)
    (x : ℝ → SobolevState a b n₀ n₁ n₂) : Prop :=
  ∃ dx : ℝ → IntervalL2 a b (nxDim n₀ n₁ n₂),
    IsPDESolution Gb Gp x0 x dx ∧ HasPDEDomainDeriv Gb dx

/-- Unfolding equivalence for `SatisfiesRegularPDE`. -/
theorem satisfiesRegularPDE_iff {a b : ℝ} {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC)
    (Gp : PDEDynamicsParams a b n₀ n₁ n₂)
    (x0 : SobolevState a b n₀ n₁ n₂)
    (x : ℝ → SobolevState a b n₀ n₁ n₂) :
    SatisfiesRegularPDE Gb Gp x0 x ↔
      ∃ dx : ℝ → IntervalL2 a b (nxDim n₀ n₁ n₂),
        IsPDESolution Gb Gp x0 x dx ∧ HasPDEDomainDeriv Gb dx := by
  unfold SatisfiesRegularPDE
  rfl

/-- Classical (everywhere $L_2$-differentiable within $[0, \infty)$) PDE solution used in
Lyapunov stability analysis. -/
structure IsClassicalPDESolution {a b : ℝ} {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC)
    (Gp : PDEDynamicsParams a b n₀ n₁ n₂)
    (x0 : SobolevState a b n₀ n₁ n₂)
    (x : ℝ → SobolevState a b n₀ n₁ n₂)
    (dx : ℝ → IntervalL2 a b (nxDim n₀ n₁ n₂)) : Prop where
  /-- Domain membership $\mathbf{x}(t) \in X$ for all $t \ge 0$. -/
  in_domain : ∀ t : ℝ, 0 ≤ t → inPDEDomain Gb (x t)
  /-- Initial condition $\mathbf{x}(0) = \mathbf{x}^0$. -/
  ic : x 0 = x0
  /-- Everywhere $L_2$-differentiability within $[0, \infty)$ on $[0, \infty)$. -/
  everywhere_diff : ∀ t : ℝ, 0 ≤ t →
    HasDerivWithinAt (fun τ ↦ SobolevState.toL2 (x τ)) (dx t) (Set.Ici (0 : ℝ)) t
  /-- Everywhere PDE identity on $[0, \infty)$. -/
  everywhere_eq : ∀ t : ℝ, 0 ≤ t → dx t = pdeRHS Gp (x t)

/-- Everywhere generator-domain regularity of an $L_2$-valued time derivative
$\dot{\mathbf{x}} : \mathbb{R} \to L_2^{n_{\mathbf{x}}}[a, b]$ on $[0, \infty)$. -/
def HasEverywherePDEDomainDeriv {a b : ℝ} {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC)
    (dx : ℝ → IntervalL2 a b (nxDim n₀ n₁ n₂)) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    ∃ dxt : SobolevState a b n₀ n₁ n₂, inPDEDomain Gb dxt ∧ SobolevState.toL2 dxt = dx t

/-- Unfolding equivalence for `HasEverywherePDEDomainDeriv`. -/
theorem hasEverywherePDEDomainDeriv_iff {a b : ℝ} {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC)
    (dx : ℝ → IntervalL2 a b (nxDim n₀ n₁ n₂)) :
    HasEverywherePDEDomainDeriv Gb dx ↔
      ∀ t : ℝ, 0 ≤ t →
        ∃ dxt : SobolevState a b n₀ n₁ n₂, inPDEDomain Gb dxt ∧ SobolevState.toL2 dxt = dx t := by
  unfold HasEverywherePDEDomainDeriv
  rfl

/-! ### Block matrices and boundary admissibility -/

/-- Shift-parameterized Taylor propagation matrix
$T_{\text{shift}}(\tau) = \begin{bmatrix} I_{n_1} & 0 & 0 \\ 0 & I_{n_2} & \tau I_{n_2} \\
0 & 0 & I_{n_2} \end{bmatrix} \in \mathbb{R}^{n_S \times n_S}$. -/
@[expose] def shiftTMatrix (n₁ n₂ : ℕ) (τ : ℝ) :
    Matrix (Fin (nsDim n₁ n₂)) (Fin (nsDim n₁ n₂)) ℝ :=
  block2x2 (block2x2 1 0 0 1) (block2x1 0 (τ • 1)) 0 1

/-- Unfolding identity for `shiftTMatrix`. -/
theorem shiftTMatrix_def (n₁ n₂ : ℕ) (τ : ℝ) :
    shiftTMatrix n₁ n₂ τ = block2x2 (block2x2 1 0 0 1) (block2x1 0 (τ • 1)) 0 1 :=
  rfl

/-- Shift-parameterized Volterra-Taylor matrix
$Q_{\text{shift}}(\tau) = \begin{bmatrix} 0 & I_{n_1} & 0 \\ 0 & 0 & \tau I_{n_2} \\
0 & 0 & I_{n_2} \end{bmatrix} \in \mathbb{R}^{n_S \times n_{\mathbf{x}}}$. -/
@[expose] def shiftQMatrix (n₀ n₁ n₂ : ℕ) (τ : ℝ) :
    Matrix (Fin (nsDim n₁ n₂)) (Fin (nxDim n₀ n₁ n₂)) ℝ :=
  block2x2 (block2x2 0 1 0 0) (block2x1 0 (τ • 1)) 0 (1 : Matrix (Fin n₂) (Fin n₂) ℝ)

/-- Unfolding identity for `shiftQMatrix`. -/
theorem shiftQMatrix_def (n₀ n₁ n₂ : ℕ) (τ : ℝ) :
    shiftQMatrix n₀ n₁ n₂ τ =
      block2x2 (block2x2 0 1 0 0) (block2x1 0 (τ • 1)) 0 (1 : Matrix (Fin n₂) (Fin n₂) ℝ) :=
  rfl

/-- Lifting matrix $U_1 \in \mathbb{R}^{(n_{\mathbf{x}} + n_S) \times n_{\mathbf{x}}}$ mapping
$\mathcal{D}\mathbf{x}$ into $\mathbf{x}_D$. -/
@[expose] def liftU1Matrix (n₀ n₁ n₂ : ℕ) :
    Matrix (Fin (xdDim n₀ n₁ n₂)) (Fin (nxDim n₀ n₁ n₂)) ℝ :=
  block2x1 (block2x2 (block2x2 1 0 0 0) 0 0 0)
    (block2x2 (block2x2 0 1 0 0) 0 0 (1 : Matrix (Fin n₂) (Fin n₂) ℝ))

/-- Unfolding identity for `liftU1Matrix`. -/
theorem liftU1Matrix_def (n₀ n₁ n₂ : ℕ) :
    liftU1Matrix n₀ n₁ n₂ =
      block2x1 (block2x2 (block2x2 1 0 0 0) 0 0 0)
        (block2x2 (block2x2 0 1 0 0) 0 0 (1 : Matrix (Fin n₂) (Fin n₂) ℝ)) :=
  rfl

/-- Lifting matrix $U_2 \in \mathbb{R}^{(n_{\mathbf{x}} + n_S) \times n_S}$ mapping
$\mathbf{x}_c$ into $\mathbf{x}_D$. -/
@[expose] def liftU2Matrix (n₀ n₁ n₂ : ℕ) :
    Matrix (Fin (xdDim n₀ n₁ n₂)) (Fin (nsDim n₁ n₂)) ℝ :=
  block2x1 (block2x2 (block2x2 0 0 1 0) 0 (block1x2 0 1) 0)
    (block2x2 0 (block2x1 0 1) 0 0)

/-- Unfolding identity for `liftU2Matrix`. -/
theorem liftU2Matrix_def (n₀ n₁ n₂ : ℕ) :
    liftU2Matrix n₀ n₁ n₂ =
      block2x1 (block2x2 (block2x2 0 0 1 0) 0 (block1x2 0 1) 0)
        (block2x2 0 (block2x1 0 1) 0 0) :=
  rfl

/-- Projection matrix $P_{\text{state}} = \begin{bmatrix} I_{n_1 + n_2} & 0 \end{bmatrix} \in
\mathbb{R}^{(n_1 + n_2) \times n_S}$ dropping $\partial_s \mathbf{x}_2$. -/
@[expose] def projStateMatrix (n₁ n₂ : ℕ) :
    Matrix (Fin (n₁ + n₂)) (Fin (nsDim n₁ n₂)) ℝ :=
  block1x2 1 0

/-- Unfolding identity for `projStateMatrix`. -/
theorem projStateMatrix_def (n₁ n₂ : ℕ) : projStateMatrix n₁ n₂ = block1x2 1 0 :=
  rfl

/-- Injection matrix $E_{\text{state}} = \begin{bmatrix} 0 \\ I_{n_1 + n_2} \end{bmatrix} \in
\mathbb{R}^{n_{\mathbf{x}} \times (n_1 + n_2)}$ mapping $\mathrm{col}(\mathbf{x}_1,
\mathbf{x}_2)$ into $\mathrm{col}(0, \mathbf{x}_1, \mathbf{x}_2) \in
\mathbb{R}^{(n_0 + n_1) + n_2}$. -/
@[expose] def injectStateMatrix (n₀ n₁ n₂ : ℕ) :
    Matrix (Fin (nxDim n₀ n₁ n₂)) (Fin (n₁ + n₂)) ℝ :=
  block2x2 (block2x1 (0 : Matrix (Fin n₀) (Fin n₁) ℝ) (1 : Matrix (Fin n₁) (Fin n₁) ℝ))
    0 0 (1 : Matrix (Fin n₂) (Fin n₂) ℝ)

/-- Unfolding identity for `injectStateMatrix`. -/
theorem injectStateMatrix_def (n₀ n₁ n₂ : ℕ) :
    injectStateMatrix n₀ n₁ n₂ =
      block2x2 (block2x1 (0 : Matrix (Fin n₀) (Fin n₁) ℝ) (1 : Matrix (Fin n₁) (Fin n₁) ℝ))
        0 0 (1 : Matrix (Fin n₂) (Fin n₂) ℝ) :=
  rfl

/-- Boundary operator $B_T : \mathbb{R}^{n_S} \to \mathbb{R}^{n_{BC}}$:
$B_T = B \begin{bmatrix} T_{\text{shift}}(0) \\ T_{\text{shift}}(b - a) \end{bmatrix} -
\int_a^b B_I(s) U_2 T_{\text{shift}}(s - a)\,ds$. -/
@[expose] def boundaryTCLM {a b : ℝ} {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC) :
    EuclideanSpace ℝ (Fin (nsDim n₁ n₂)) →L[ℝ] EuclideanSpace ℝ (Fin nBC) :=
  (matrixToEuclideanCLM Gb.B).comp
    (matrixToEuclideanCLM (block2x1 (shiftTMatrix n₁ n₂ 0) (shiftTMatrix n₁ n₂ (b - a)))) -
  ∫ s in a..b, (Gb.BI s).comp
    ((matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂)).comp
      (matrixToEuclideanCLM (shiftTMatrix n₁ n₂ (s - a))))

/-- Unfolding identity for `boundaryTCLM`. -/
theorem boundaryTCLM_def {a b : ℝ} {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC) :
    boundaryTCLM Gb =
      (matrixToEuclideanCLM Gb.B).comp
        (matrixToEuclideanCLM (block2x1 (shiftTMatrix n₁ n₂ 0) (shiftTMatrix n₁ n₂ (b - a)))) -
      ∫ s in a..b, (Gb.BI s).comp
        ((matrixToEuclideanCLM (liftU2Matrix n₀ n₁ n₂)).comp
          (matrixToEuclideanCLM (shiftTMatrix n₁ n₂ (s - a)))) :=
  rfl

/-- Boundary matrix $B_T \in \mathbb{R}^{n_{BC} \times n_S}$. -/
@[expose] def boundaryTMatrix (a b : ℝ) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC) :
    Matrix (Fin nBC) (Fin (nsDim n₁ n₂)) ℝ :=
  matrixToEuclideanCLM.symm (boundaryTCLM Gb)

/-- Unfolding identity for `boundaryTMatrix`. -/
theorem boundaryTMatrix_def (a b : ℝ) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC) :
    boundaryTMatrix a b Gb = matrixToEuclideanCLM.symm (boundaryTCLM Gb) :=
  rfl

/-- Boundary admissibility condition: $n_{BC} = n_S$ and $B_T$ is invertible. -/
def IsAdmissibleBC (a b : ℝ) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC) : Prop :=
  ∃ inv : EuclideanSpace ℝ (Fin nBC) →L[ℝ] EuclideanSpace ℝ (Fin (nsDim n₁ n₂)),
    (boundaryTCLM Gb).comp inv = ContinuousLinearMap.id ℝ _ ∧
    inv.comp (boundaryTCLM Gb) = ContinuousLinearMap.id ℝ _

/-- Canonical two-sided inverse of `boundaryTCLM Gb` when `IsAdmissibleBC a b Gb` holds
(and `0` otherwise). -/
def boundaryInvCLM (a b : ℝ) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC) :
    EuclideanSpace ℝ (Fin nBC) →L[ℝ] EuclideanSpace ℝ (Fin (nsDim n₁ n₂)) := by
  classical
  exact if h : IsAdmissibleBC a b Gb then Classical.choose h else 0

/-- Right-inverse identity $B_T B_T^{-1} = I$ under `IsAdmissibleBC`. -/
theorem boundaryTCLM_comp_boundaryInvCLM {a b : ℝ} {n₀ n₁ n₂ nBC : ℕ}
    {Gb : BoundaryParams a b n₀ n₁ n₂ nBC} (h : IsAdmissibleBC a b Gb) :
    (boundaryTCLM Gb).comp (boundaryInvCLM a b Gb) = ContinuousLinearMap.id ℝ _ := by
  classical
  simp only [boundaryInvCLM, h, ↓reduceDIte]
  exact (Classical.choose_spec h).1

/-- Left-inverse identity $B_T^{-1} B_T = I$ under `IsAdmissibleBC`. -/
theorem boundaryInvCLM_comp_boundaryTCLM {a b : ℝ} {n₀ n₁ n₂ nBC : ℕ}
    {Gb : BoundaryParams a b n₀ n₁ n₂ nBC} (h : IsAdmissibleBC a b Gb) :
    (boundaryInvCLM a b Gb).comp (boundaryTCLM Gb) = ContinuousLinearMap.id ℝ _ := by
  classical
  simp only [boundaryInvCLM, h, ↓reduceDIte]
  exact (Classical.choose_spec h).2

/-- Equivalence between `IsAdmissibleBC` and $n_{BC} = n_S \wedge \det(B_T) \ne 0$. -/
theorem isAdmissibleBC_iff_det (a b : ℝ) {n₀ n₁ n₂ nBC : ℕ}
    (Gb : BoundaryParams a b n₀ n₁ n₂ nBC) :
    IsAdmissibleBC a b Gb ↔
      ∃ hBC : nBC = nsDim n₁ n₂,
        (hBC ▸ boundaryTMatrix a b Gb :
          Matrix (Fin (nsDim n₁ n₂)) (Fin (nsDim n₁ n₂)) ℝ).det ≠ 0 := by
  constructor
  · rintro ⟨inv, hri, hli⟩
    have hbij : Function.Bijective (boundaryTCLM Gb) :=
      Function.bijective_iff_has_inverse.mpr ⟨inv, fun y ↦ DFunLike.congr_fun hli y,
        fun x ↦ DFunLike.congr_fun hri x⟩
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (nsDim n₁ n₂))) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin nBC)) :=
      (LinearEquiv.ofBijective (boundaryTCLM Gb).toLinearMap hbij).finrank_eq
    simp only [finrank_euclideanSpace_fin] at hfin
    subst hfin
    refine ⟨rfl, ?_⟩
    rw [← isUnit_matrixToEuclideanCLM_iff_det, boundaryTMatrix, LinearEquiv.apply_symm_apply,
      isUnit_euclideanCLM_iff_bijective]
    exact hbij
  · rintro ⟨hBC, hdet⟩
    subst hBC
    have hunit : IsUnit (boundaryTCLM Gb) := by
      have h1 := (isUnit_matrixToEuclideanCLM_iff_det (boundaryTMatrix a b Gb)).mpr hdet
      simpa [boundaryTMatrix] using h1
    rcases hunit with ⟨u, hu⟩
    refine ⟨u.inv, ?_, ?_⟩
    · apply ContinuousLinearMap.ext
      intro x
      have hval := DFunLike.congr_fun u.val_inv x
      simpa [ContinuousLinearMap.mul_def, hu] using hval
    · apply ContinuousLinearMap.ext
      intro x
      have hinv := DFunLike.congr_fun u.inv_val x
      simpa [ContinuousLinearMap.mul_def, hu] using hinv

end Papers.arxiv_2212_08119
