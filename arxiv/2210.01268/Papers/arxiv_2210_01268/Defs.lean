module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiliang Wu, Wen Li, Hehui Wang, "The
   perturbation bound of the extended vertical linear complementarity problem",
   arXiv:2210.01268, https://arxiv.org/abs/2210.01268. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01268.ModelsAndNorms

/-!
# Extended Vertical Linear Complementarity Problem: Perturbation Constants and Section 2 Lemmas

This module defines the $p$-norm perturbation constants, special matrix classes ($H_+$-matrices,
irreducible diagonally dominant matrices), computable comparison matrices and bounds ($\gamma_\ell$,
$\tilde{\gamma}_\ell$, $\delta_\ell$, $\tilde{\delta}_\ell$), and the preliminary algebraic and
convex-combination lemmas from Section 2 of Wu, Li, and Wang (`arXiv:2210.01268v1`).

## Main declarations

* `Papers.arxiv_2210_01268.cConst`, `Papers.arxiv_2210_01268.betaConst`,
  `Papers.arxiv_2210_01268.alphaConst`, `Papers.arxiv_2210_01268.tauConst`,
  `Papers.arxiv_2210_01268.tildeAlphaConst`, `Papers.arxiv_2210_01268.tildeTauConst`:
  perturbation constants $c(M)$, $\beta_p(M)$, $\alpha_i(\mathbf{M})$, $\tau_i(\mathbf{M})$,
  $\tilde{\alpha}_i(\mathbf{M})$, and $\tilde{\tau}_i(\mathbf{M})$.
* `Papers.arxiv_2210_01268.gammaMatrix`, `Papers.arxiv_2210_01268.tildeGammaConst`,
  `Papers.arxiv_2210_01268.deltaConst`, `Papers.arxiv_2210_01268.tildeDeltaConst`: computable
  upper bound quantities $\gamma_\ell$, $\tilde{\gamma}_\ell$, $\delta_\ell$, and
  $\tilde{\delta}_\ell$.
* `Papers.arxiv_2210_01268.lemma_2_1`, `Papers.arxiv_2210_01268.lemma_2_2`,
  `Papers.arxiv_2210_01268.lemma_2_3`, `Papers.arxiv_2210_01268.lemma_2_4`: Section 2 lemmas.
-/

public section

namespace Papers.arxiv_2210_01268

open Matrix Complementarity
open scoped ENNReal NNReal BigOperators

/-! ### Perturbation Constants and Special Matrix Quantities -/

section Constants

variable {ι : Type*}

/-- The diagonal part $\Lambda = \mathrm{diag}(A_{11}, \dots, A_{nn})$ of a matrix $A$. -/
def diagPart [DecidableEq ι] (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (Matrix.diag A)

theorem diagPart_def [DecidableEq ι] (A : Matrix ι ι ℝ) :
    diagPart A = Matrix.diagonal (Matrix.diag A) := by rfl

@[simp]
theorem diagPart_apply_self [DecidableEq ι] (A : Matrix ι ι ℝ) (s : ι) :
    diagPart A s s = A s s := by
  simp [diagPart_def]

@[simp]
theorem diagPart_apply_ne [DecidableEq ι] (A : Matrix ι ι ℝ) {s t : ι} (h : s ≠ t) :
    diagPart A s t = 0 := by
  simp [diagPart_def, h]

/-- The off-diagonal negation $C = \Lambda - A$ so that $A = \Lambda - C$. -/
def offDiagNegPart [DecidableEq ι] (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  diagPart A - A

theorem offDiagNegPart_def [DecidableEq ι] (A : Matrix ι ι ℝ) :
    offDiagNegPart A = diagPart A - A := by rfl

@[simp]
theorem offDiagNegPart_apply_self [DecidableEq ι] (A : Matrix ι ι ℝ) (s : ι) :
    offDiagNegPart A s s = 0 := by
  simp [offDiagNegPart_def]

@[simp]
theorem offDiagNegPart_apply_ne [DecidableEq ι] (A : Matrix ι ι ℝ) {s t : ι} (h : s ≠ t) :
    offDiagNegPart A s t = -A s t := by
  simp [offDiagNegPart_def, h]

theorem diagPart_sub_offDiagNegPart [DecidableEq ι] (A : Matrix ι ι ℝ) :
    diagPart A - offDiagNegPart A = A := by
  rw [offDiagNegPart_def]
  exact sub_sub_self (diagPart A) A

/-- Entrywise maximum $\max_{0 \le i \le m} A_i$ of a nonempty family of matrices. -/
def entrywiseMaxMatrix {m : ℕ} (A : Fin (m + 1) → Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun s t ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ A i s t)

theorem entrywiseMaxMatrix_def {m : ℕ} (A : Fin (m + 1) → Matrix ι ι ℝ) :
    entrywiseMaxMatrix A =
      Matrix.of fun s t ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ A i s t) := by rfl

@[simp]
theorem entrywiseMaxMatrix_apply {m : ℕ} (A : Fin (m + 1) → Matrix ι ι ℝ) (s t : ι) :
    entrywiseMaxMatrix A s t = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ A i s t) := by rfl

theorem le_entrywiseMaxMatrix {m : ℕ} (A : Fin (m + 1) → Matrix ι ι ℝ)
    (i : Fin (m + 1)) (s t : ι) :
    A i s t ≤ entrywiseMaxMatrix A s t := by
  rw [entrywiseMaxMatrix_apply]
  exact Finset.le_sup' (fun j : Fin (m + 1) ↦ A j s t) (Finset.mem_univ i)

end Constants

section FintypeConstants

variable {ι : Type*} [Fintype ι]

/-- The constant $c(M) := \inf_{\|x\|_\infty = 1} \max_i x_i (M x)_i$ for a $P$-matrix $M$. -/
noncomputable def cConst [Nonempty ι] (M : Matrix ι ι ℝ) : ℝ :=
  sInf ((fun x : ι → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty (fun s ↦ x s * (M *ᵥ x) s)) ''
    {x : ι → ℝ | ‖x‖ = 1})

theorem cConst_def [Nonempty ι] (M : Matrix ι ι ℝ) :
    cConst M =
      sInf ((fun x : ι → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty (fun s ↦ x s * (M *ᵥ x) s)) ''
        {x : ι → ℝ | ‖x‖ = 1}) := by rfl

variable [DecidableEq ι]

/-- The strictly diagonally dominant row-margin bound
$\delta_\ell = \frac{1}{\min_{s \in N} (\langle M_\ell \rangle e)_s}$. -/
noncomputable def deltaConst [Nonempty ι] {k : ℕ} (M : Fin (k + 1) → Matrix ι ι ℝ)
    (l : Fin (k + 1)) : ℝ :=
  (Finset.univ.inf' Finset.univ_nonempty
    (fun s ↦ ((M l).comparisonMatrix *ᵥ onesVec ι) s))⁻¹

theorem deltaConst_def [Nonempty ι] {k : ℕ} (M : Fin (k + 1) → Matrix ι ι ℝ)
    (l : Fin (k + 1)) :
    deltaConst M l =
      (Finset.univ.inf' Finset.univ_nonempty
        (fun s ↦ ((M l).comparisonMatrix *ᵥ onesVec ι) s))⁻¹ := by rfl

/-- The VLCP strictly diagonally dominant row-margin bound
$\tilde{\delta}_\ell = \frac{1}{\min_{s \in N} (\langle M_\ell \rangle e)_s}$. -/
noncomputable def tildeDeltaConst [Nonempty ι] {k : ℕ} (M : Fin k → Matrix ι ι ℝ)
    (l : Fin k) : ℝ :=
  (Finset.univ.inf' Finset.univ_nonempty
    (fun s ↦ ((M l).comparisonMatrix *ᵥ onesVec ι) s))⁻¹

theorem tildeDeltaConst_def [Nonempty ι] {k : ℕ} (M : Fin k → Matrix ι ι ℝ) (l : Fin k) :
    tildeDeltaConst M l =
      (Finset.univ.inf' Finset.univ_nonempty
        (fun s ↦ ((M l).comparisonMatrix *ᵥ onesVec ι) s))⁻¹ := by rfl

/-- The Chen–Xiang constant $\beta_p(M) := \sup_{d \in [0, 1]^n} \|(I - D + D M)^{-1} D\|_p$. -/
noncomputable def betaConst (p : ℝ≥0∞) [Fact (1 ≤ p)] (M : Matrix ι ι ℝ) : ℝ :=
  sSup ((fun d : ι → ℝ ↦
    matLpNorm p ((1 - Matrix.diagonal d + Matrix.diagonal d * M)⁻¹ * Matrix.diagonal d)) ''
    {d : ι → ℝ | ∀ s, d s ∈ Set.Icc (0 : ℝ) 1})

theorem betaConst_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (M : Matrix ι ι ℝ) :
    betaConst p M =
      sSup ((fun d : ι → ℝ ↦
        matLpNorm p ((1 - Matrix.diagonal d + Matrix.diagonal d * M)⁻¹ * Matrix.diagonal d)) ''
        {d : ι → ℝ | ∀ s, d s ∈ Set.Icc (0 : ℝ) 1}) := by rfl

/-- The EVLCP perturbation quantity
$\alpha_i(\mathbf{M}) = \sup_{D \in \mathcal{D}} \|S_{\mathbf{M}}(D)^{-1} D_i\|_p$. -/
noncomputable def alphaConst (p : ℝ≥0∞) [Fact (1 ≤ p)] {k : ℕ}
    (M : Fin (k + 1) → Matrix ι ι ℝ) (i : Fin (k + 1)) : ℝ :=
  sSup ((fun D ↦ matLpNorm p ((weightedSumMatrix M D)⁻¹ * D i)) '' diagPartitionSet ι k)

theorem alphaConst_def (p : ℝ≥0∞) [Fact (1 ≤ p)] {k : ℕ}
    (M : Fin (k + 1) → Matrix ι ι ℝ) (i : Fin (k + 1)) :
    alphaConst p M i =
      sSup ((fun D ↦ matLpNorm p ((weightedSumMatrix M D)⁻¹ * D i)) '' diagPartitionSet ι k) := by
  rfl

/-- The $\ell_\infty$-norm EVLCP perturbation quantity $(\alpha_i(\mathbf{M}))_\infty$. -/
noncomputable def alphaInftyConst {k : ℕ} (M : Fin (k + 1) → Matrix ι ι ℝ)
    (i : Fin (k + 1)) : ℝ :=
  alphaConst ⊤ M i

theorem alphaInftyConst_def {k : ℕ} (M : Fin (k + 1) → Matrix ι ι ℝ) (i : Fin (k + 1)) :
    alphaInftyConst M i = alphaConst ⊤ M i := by rfl

/-- The rescaled perturbation bound constant
$\tau_i(\mathbf{M}) = \frac{1}{1 - \eta} \alpha_i(\mathbf{M})$. -/
noncomputable def tauConst (p : ℝ≥0∞) [Fact (1 ≤ p)] {k : ℕ}
    (M : Fin (k + 1) → Matrix ι ι ℝ) (η : ℝ) (i : Fin (k + 1)) : ℝ :=
  (1 - η)⁻¹ * alphaConst p M i

theorem tauConst_def (p : ℝ≥0∞) [Fact (1 ≤ p)] {k : ℕ}
    (M : Fin (k + 1) → Matrix ι ι ℝ) (η : ℝ) (i : Fin (k + 1)) :
    tauConst p M η i = (1 - η)⁻¹ * alphaConst p M i := by rfl

/-- The perturbation neighborhood
$\mathfrak{M}_\eta := \{\mathbf{A} \mid
\sum_{i=0}^k \alpha_i(\mathbf{M}) \|A_i - M_i\|_p \le \eta\}$. -/
def perturbationNeighborhood (p : ℝ≥0∞) [Fact (1 ≤ p)] {k : ℕ}
    (M : Fin (k + 1) → Matrix ι ι ℝ) (η : ℝ) : Set (Fin (k + 1) → Matrix ι ι ℝ) :=
  {A | ∑ i : Fin (k + 1), alphaConst p M i * matLpNorm p (A i - M i) ≤ η}

theorem perturbationNeighborhood_def (p : ℝ≥0∞) [Fact (1 ≤ p)] {k : ℕ}
    (M : Fin (k + 1) → Matrix ι ι ℝ) (η : ℝ) :
    perturbationNeighborhood p M η =
      {A | ∑ i : Fin (k + 1), alphaConst p M i * matLpNorm p (A i - M i) ≤ η} := by rfl

@[simp]
theorem mem_perturbationNeighborhood_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] {k : ℕ}
    {M A : Fin (k + 1) → Matrix ι ι ℝ} {η : ℝ} :
    A ∈ perturbationNeighborhood p M η ↔
      ∑ i : Fin (k + 1), alphaConst p M i * matLpNorm p (A i - M i) ≤ η := by rfl

/-- The VLCP perturbation quantity
$\tilde{\alpha}_i(\mathbf{M}) = \sup_{D \in \mathcal{D}} \|(S_{\mathbf{M}}^v)^{-1} D_i\|_p$
for $\mathbf{M} = (I, M_1, \dots, M_k)$ and $i \in \{1, \dots, k\}$. -/
noncomputable def tildeAlphaConst (p : ℝ≥0∞) [Fact (1 ≤ p)] {k : ℕ}
    (M : Fin k → Matrix ι ι ℝ) (i : Fin k) : ℝ :=
  alphaConst p (vlcpBlockMatrix M) i.succ

theorem tildeAlphaConst_def (p : ℝ≥0∞) [Fact (1 ≤ p)] {k : ℕ}
    (M : Fin k → Matrix ι ι ℝ) (i : Fin k) :
    tildeAlphaConst p M i = alphaConst p (vlcpBlockMatrix M) i.succ := by rfl

/-- The $\ell_\infty$-norm VLCP perturbation quantity $(\tilde{\alpha}_i(\mathbf{M}))_\infty$. -/
noncomputable def tildeAlphaInftyConst {k : ℕ} (M : Fin k → Matrix ι ι ℝ) (i : Fin k) : ℝ :=
  tildeAlphaConst ⊤ M i

theorem tildeAlphaInftyConst_def {k : ℕ} (M : Fin k → Matrix ι ι ℝ) (i : Fin k) :
    tildeAlphaInftyConst M i = tildeAlphaConst ⊤ M i := by rfl

/-- The rescaled VLCP perturbation constant
$\tilde{\tau}_i(\mathbf{M}) = \frac{1}{1 - \eta} \tilde{\alpha}_i(\mathbf{M})$. -/
noncomputable def tildeTauConst (p : ℝ≥0∞) [Fact (1 ≤ p)] {k : ℕ}
    (M : Fin k → Matrix ι ι ℝ) (η : ℝ) (i : Fin k) : ℝ :=
  (1 - η)⁻¹ * tildeAlphaConst p M i

theorem tildeTauConst_def (p : ℝ≥0∞) [Fact (1 ≤ p)] {k : ℕ}
    (M : Fin k → Matrix ι ι ℝ) (η : ℝ) (i : Fin k) :
    tildeTauConst p M η i = (1 - η)⁻¹ * tildeAlphaConst p M i := by rfl

/-- The VLCP perturbation neighborhood
$\tilde{\mathfrak{M}}_\eta := \{A \mid
\sum_{i=1}^k \tilde{\alpha}_i(\mathbf{M}) \|A_i - M_i\|_p \le \eta\}$. -/
def vlcpPerturbationNeighborhood (p : ℝ≥0∞) [Fact (1 ≤ p)] {k : ℕ}
    (M : Fin k → Matrix ι ι ℝ) (η : ℝ) : Set (Fin k → Matrix ι ι ℝ) :=
  {A | ∑ i : Fin k, tildeAlphaConst p M i * matLpNorm p (A i - M i) ≤ η}

theorem vlcpPerturbationNeighborhood_def (p : ℝ≥0∞) [Fact (1 ≤ p)] {k : ℕ}
    (M : Fin k → Matrix ι ι ℝ) (η : ℝ) :
    vlcpPerturbationNeighborhood p M η =
      {A | ∑ i : Fin k, tildeAlphaConst p M i * matLpNorm p (A i - M i) ≤ η} := by rfl

@[simp]
theorem mem_vlcpPerturbationNeighborhood_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] {k : ℕ}
    {M A : Fin k → Matrix ι ι ℝ} {η : ℝ} :
    A ∈ vlcpPerturbationNeighborhood p M η ↔
      ∑ i : Fin k, tildeAlphaConst p M i * matLpNorm p (A i - M i) ≤ η := by rfl

/-- An $H_+$-matrix is an $H$-matrix whose diagonal entries are all strictly positive. -/
def IsHPlusMatrix (A : Matrix ι ι ℝ) : Prop :=
  A.IsHMatrix ∧ ∀ s : ι, 0 < A s s

theorem isHPlusMatrix_def (A : Matrix ι ι ℝ) :
    IsHPlusMatrix A ↔ A.IsHMatrix ∧ ∀ s : ι, 0 < A s s := by rfl

@[simp]
theorem isHPlusMatrix_iff {A : Matrix ι ι ℝ} :
    IsHPlusMatrix A ↔ A.IsHMatrix ∧ ∀ s : ι, 0 < A s s := by rfl

/-- An irreducible diagonally dominant (idd) matrix is a block-irreducible row diagonally dominant
matrix with at least one strictly diagonally dominant row. -/
def IsIrreducibleDiagDominant (A : Matrix ι ι ℝ) : Prop :=
  A.IsBlockIrreducible ∧ A.IsRowDiagDominant ∧ ∃ s : ι, A.offDiagRowSum s < ‖A s s‖

theorem isIrreducibleDiagDominant_def (A : Matrix ι ι ℝ) :
    IsIrreducibleDiagDominant A ↔
      A.IsBlockIrreducible ∧ A.IsRowDiagDominant ∧ ∃ s : ι, A.offDiagRowSum s < ‖A s s‖ := by
  rfl

/-- The matrix $W = \max_{0 \le i \le m} \{\Lambda_i^{-1} |C_i|\}$ for a family of matrices
$\mathbf{M} = (M_0, \dots, M_m)$. -/
noncomputable def maxNormalizedOffDiag {m : ℕ} (M : Fin (m + 1) → Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  entrywiseMaxMatrix (fun i ↦ (diagPart (M i))⁻¹ * (offDiagNegPart (M i)).entrywiseAbs)

theorem maxNormalizedOffDiag_def {m : ℕ} (M : Fin (m + 1) → Matrix ι ι ℝ) :
    maxNormalizedOffDiag M =
      entrywiseMaxMatrix (fun i ↦ (diagPart (M i))⁻¹ * (offDiagNegPart (M i)).entrywiseAbs) := by
  rfl

/-- The computable comparison matrix
$\gamma_\ell = \left(I - \max_{0 \le i \le k} \{\Lambda_i^{-1} |C_i|\}\right)^{-1}
\Lambda_\ell^{-1}$. -/
noncomputable def gammaMatrix {k : ℕ} (M : Fin (k + 1) → Matrix ι ι ℝ)
    (l : Fin (k + 1)) : Matrix ι ι ℝ :=
  (1 - maxNormalizedOffDiag M)⁻¹ * (diagPart (M l))⁻¹

theorem gammaMatrix_def {k : ℕ} (M : Fin (k + 1) → Matrix ι ι ℝ) (l : Fin (k + 1)) :
    gammaMatrix M l = (1 - maxNormalizedOffDiag M)⁻¹ * (diagPart (M l))⁻¹ := by rfl

/-- The VLCP computable upper bound
$\tilde{\gamma}_\ell = \left\|\left(I - \max_{1 \le i \le k} \{\Lambda_i^{-1} |C_i|\}\right)^{-1}
\Lambda_\ell^{-1}\right\|_p$. -/
noncomputable def tildeGammaConst (p : ℝ≥0∞) [Fact (1 ≤ p)] {k : ℕ}
    (M : Fin (k + 1) → Matrix ι ι ℝ) (l : Fin (k + 1)) : ℝ :=
  matLpNorm p (gammaMatrix M l)

theorem tildeGammaConst_def (p : ℝ≥0∞) [Fact (1 ≤ p)] {k : ℕ}
    (M : Fin (k + 1) → Matrix ι ι ℝ) (l : Fin (k + 1)) :
    tildeGammaConst p M l = matLpNorm p (gammaMatrix M l) := by rfl

end FintypeConstants

/-! ### Section 2: Basic Lemmas -/

section Section2Lemmas

/-- **Section 2, first lemma**: for any two tuples $a, b : \kappa \to \mathbb{R}$
over a finite nonempty index type $\kappa$, there exist convex weights $\lambda_i \in [0, 1]$ with
$\sum_i \lambda_i = 1$ such that
$\min_i a_i - \min_i b_i = \sum_i \lambda_i (a_i - b_i)$. -/
theorem lemma_2_1 {κ : Type*} [Fintype κ] [Nonempty κ] (a b : κ → ℝ) :
    ∃ lam : κ → ℝ,
      (∀ i, lam i ∈ Set.Icc (0 : ℝ) 1) ∧
      ∑ i : κ, lam i = 1 ∧
      Finset.univ.inf' Finset.univ_nonempty a - Finset.univ.inf' Finset.univ_nonempty b =
        ∑ i : κ, lam i * (a i - b i) := by
  classical
  obtain ⟨ia, _, hia⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty a
  obtain ⟨ib, _, hib⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty b
  set Δ : ℝ := Finset.univ.inf' Finset.univ_nonempty a - Finset.univ.inf' Finset.univ_nonempty b
  have hlo : a ia - b ia ≤ Δ := by
    dsimp [Δ]
    rw [← hia]
    linarith [Finset.inf'_le b (Finset.mem_univ ia)]
  have hhi : Δ ≤ a ib - b ib := by
    dsimp [Δ]
    rw [← hib]
    linarith [Finset.inf'_le a (Finset.mem_univ ib)]
  by_cases hdenom : a ib - b ib = a ia - b ia
  · refine ⟨fun i ↦ if i = ia then 1 else 0, fun i ↦ ?_, by simp, ?_⟩
    · by_cases hi : i = ia <;> simp [hi]
    · have hΔ : Δ = a ia - b ia := le_antisymm (hhi.trans_eq hdenom) hlo
      simp [hΔ]
  · have hpos : 0 < (a ib - b ib) - (a ia - b ia) :=
      lt_of_le_of_ne (sub_nonneg.mpr (hlo.trans hhi)) (Ne.symm (sub_ne_zero.mpr hdenom))
    let t : ℝ := (Δ - (a ia - b ia)) / ((a ib - b ib) - (a ia - b ia))
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlo) hpos.le
    have ht1 : t ≤ 1 := (div_le_one hpos).mpr (by linarith)
    have hne_idx : ia ≠ ib := fun h ↦ hdenom (by rw [h])
    let lam : κ → ℝ := fun i ↦
      (if i = ia then 1 - t else 0) + (if i = ib then t else 0)
    refine ⟨lam, fun i ↦ ?_, ?_, ?_⟩
    · by_cases h1 : i = ia
      · subst h1; simp [lam, hne_idx, ht0, ht1]
      · by_cases h2 : i = ib
        · subst h2; simp [lam, Ne.symm hne_idx, ht0, ht1]
        · simp [lam, h1, h2]
    · simp [lam, Finset.sum_add_distrib]
    · simp only [lam, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      have hmul : t * ((a ib - b ib) - (a ia - b ia)) = Δ - (a ia - b ia) :=
        div_mul_cancel₀ _ hpos.ne'
      linarith

/-- Helper: a real number $0$ lies between $\min_i v_i \le 0$ and $0 \le \max_i v_i$ if and only if
some convex combination of the $v_i$ vanishes. -/
private lemma zero_mem_Icc_inf_sup_iff_exists_convex {κ : Type*} [Fintype κ] [Nonempty κ]
    (v : κ → ℝ) :
    (Finset.univ.inf' Finset.univ_nonempty v ≤ 0 ∧
      0 ≤ Finset.univ.sup' Finset.univ_nonempty v) ↔
    ∃ lam : κ → ℝ,
      (∀ i, lam i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i : κ, lam i = 1 ∧ ∑ i : κ, lam i * v i = 0 := by
  classical
  constructor
  · rintro ⟨hinf, hsup⟩
    obtain ⟨imin, _, himin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty v
    obtain ⟨imax, _, himax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty v
    have hmin : v imin ≤ 0 := himin ▸ hinf
    have hmax : 0 ≤ v imax := himax ▸ hsup
    by_cases hgap : v imax = v imin
    · have h0 : v imin = 0 := le_antisymm hmin (hgap ▸ hmax)
      refine ⟨fun i ↦ if i = imin then 1 else 0, fun i ↦ ?_, by simp, by simp [h0]⟩
      by_cases hi : i = imin <;> simp [hi]
    · have hpos : 0 < v imax - v imin :=
        lt_of_le_of_ne (sub_nonneg.mpr (hmin.trans hmax)) (Ne.symm (sub_ne_zero.mpr hgap))
      let t : ℝ := -v imin / (v imax - v imin)
      have ht0 : 0 ≤ t := div_nonneg (neg_nonneg.mpr hmin) hpos.le
      have ht1 : t ≤ 1 := (div_le_one hpos).mpr (by linarith)
      have hne_idx : imin ≠ imax := fun h ↦ hgap (by rw [h])
      let lam : κ → ℝ := fun i ↦
        (if i = imin then 1 - t else 0) + (if i = imax then t else 0)
      refine ⟨lam, fun i ↦ ?_, ?_, ?_⟩
      · by_cases h1 : i = imin
        · subst h1; simp [lam, hne_idx, ht0, ht1]
        · by_cases h2 : i = imax
          · subst h2; simp [lam, Ne.symm hne_idx, ht0, ht1]
          · simp [lam, h1, h2]
      · simp [lam, Finset.sum_add_distrib]
      · simp only [lam, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        have hmul : t * (v imax - v imin) = -v imin := div_mul_cancel₀ _ hpos.ne'
        linarith
  · rintro ⟨lam, hlam, hsum, hzero⟩
    constructor
    · by_contra hgt; push Not at hgt
      have hpos : 0 < ∑ i : κ, lam i * v i := by
        calc
          0 < Finset.univ.inf' Finset.univ_nonempty v := hgt
          _ = (∑ i : κ, lam i) * Finset.univ.inf' Finset.univ_nonempty v := by rw [hsum, one_mul]
          _ = ∑ i : κ, lam i * Finset.univ.inf' Finset.univ_nonempty v := Finset.sum_mul _ _ _
          _ ≤ ∑ i : κ, lam i * v i := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (Finset.inf'_le v (Finset.mem_univ i)) (hlam i).1
      exact hpos.ne' hzero
    · by_contra hlt; push Not at hlt
      have hneg : ∑ i : κ, lam i * v i < 0 := by
        calc
          ∑ i : κ, lam i * v i ≤ ∑ i : κ, lam i * Finset.univ.sup' Finset.univ_nonempty v :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (Finset.le_sup' v (Finset.mem_univ i)) (hlam i).1
          _ = (∑ i : κ, lam i) * Finset.univ.sup' Finset.univ_nonempty v :=
            (Finset.sum_mul _ _ _).symm
          _ = Finset.univ.sup' Finset.univ_nonempty v := by rw [hsum, one_mul]
          _ < 0 := hlt
      exact hneg.ne hzero

/-- **Section 2, second lemma**: a block matrix $\mathbf{M} = (M_0, \dots, M_k)$ has the row
$\mathcal{W}$-property if and only if $S_{\mathbf{M}}(D) = \sum_{i=0}^k D_i M_i$ is nonsingular for
every $(D_0, \dots, D_k) \in \mathcal{D}$. -/
theorem lemma_2_2 {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (M : Fin (k + 1) → Matrix ι ι ℝ) :
    HasRowWProperty M ↔ ∀ D ∈ diagPartitionSet ι k, IsUnit (weightedSumMatrix M D) := by
  rw [hasRowWProperty_def]
  constructor
  · intro hW D hD
    obtain ⟨d, hd, rfl⟩ := mem_diagPartitionSet_iff_exists_weights.mp hD
    rw [mem_weightSimplexSet_iff] at hd
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro x y hxy
    have h0 : weightedSumMatrix M (diagOfWeights d) *ᵥ (x - y) = 0 := by
      rw [mulVec_sub, hxy, sub_self]
    have hcoord : ∀ s, ∑ i : Fin (k + 1), d i s * (M i *ᵥ (x - y)) s = 0 := fun s ↦ by
      have hs := congrFun h0 s
      simpa [weightedSumMatrix_def, diagOfWeights_def, sum_mulVec, ← mulVec_mulVec,
        mulVec_diagonal] using hs
    have hminmax : ∀ s,
        vecMin (fun i ↦ M i *ᵥ (x - y)) s ≤ 0 ∧ 0 ≤ vecMax (fun i ↦ M i *ᵥ (x - y)) s :=
      fun s ↦ by
        rw [vecMin_apply, vecMax_apply]
        exact (zero_mem_Icc_inf_sup_iff_exists_convex (fun i ↦ (M i *ᵥ (x - y)) s)).mpr
          ⟨fun i ↦ d i s, fun i ↦ hd.1 i s, hd.2 s, hcoord s⟩
    exact sub_eq_zero.mp (hW (x - y) (fun s ↦ (hminmax s).1) (fun s ↦ (hminmax s).2))
  · intro hUnit x hmin hmax
    have hex : ∀ s : ι, ∃ lam : Fin (k + 1) → ℝ,
        (∀ i, lam i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i : Fin (k + 1), lam i = 1 ∧
        ∑ i : Fin (k + 1), lam i * (M i *ᵥ x) s = 0 := fun s ↦ by
      have hmin_s := hmin s
      have hmax_s := hmax s
      rw [vecMin_apply] at hmin_s
      rw [vecMax_apply] at hmax_s
      exact (zero_mem_Icc_inf_sup_iff_exists_convex (fun i ↦ (M i *ᵥ x) s)).mp ⟨hmin_s, hmax_s⟩
    choose lam hlam_Icc hlam_sum hlam_zero using hex
    let d : Fin (k + 1) → (ι → ℝ) := fun i s ↦ lam s i
    have hd : d ∈ weightSimplexSet ι k := by
      rw [mem_weightSimplexSet_iff]
      exact ⟨fun i s ↦ hlam_Icc s i, fun s ↦ hlam_sum s⟩
    have hD : diagOfWeights d ∈ diagPartitionSet ι k := diagOfWeights_mem_diagPartitionSet hd
    have hSx : weightedSumMatrix M (diagOfWeights d) *ᵥ x = 0 := by
      ext s
      simpa [weightedSumMatrix_def, diagOfWeights_def, sum_mulVec, ← mulVec_mulVec,
        mulVec_diagonal, d] using hlam_zero s
    have hinj := Matrix.mulVec_injective_of_isUnit (hUnit (diagOfWeights d) hD)
    exact hinj (hSx.trans (mulVec_zero _).symm)

/-- **Section 2, third lemma**: for real numbers $a_i > 0$, $b_i \in \mathbb{R}$, and convex weights
$t_i \in [0, 1]$ with $\sum_i t_i = 1$,
$\frac{|\sum_i t_i b_i|}{\sum_i t_i a_i} \le \max_i \frac{|b_i|}{a_i}$. -/
theorem lemma_2_3_abs {κ : Type*} [Fintype κ] [Nonempty κ] {a b t : κ → ℝ}
    (ha : ∀ i, 0 < a i) (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1) (hsum : ∑ i : κ, t i = 1) :
    |∑ i : κ, t i * b i| / (∑ i : κ, t i * a i) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |b i| / a i) := by
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |b i| / a i)
  have hden_pos : 0 < ∑ i : κ, t i * a i := by
    let amin : ℝ := Finset.univ.inf' Finset.univ_nonempty a
    have hamin : 0 < amin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ ha i
    calc
      0 < amin := hamin
      _ = (∑ i : κ, t i) * amin := by rw [hsum, one_mul]
      _ = ∑ i : κ, t i * amin := Finset.sum_mul _ _ _
      _ ≤ ∑ i : κ, t i * a i := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (Finset.inf'_le a (Finset.mem_univ i)) (ht i).1
  rw [div_le_iff₀ hden_pos]
  calc
    |∑ i : κ, t i * b i| ≤ ∑ i : κ, |t i * b i| :=
      Finset.abs_sum_le_sum_abs (fun i ↦ t i * b i) Finset.univ
    _ = ∑ i : κ, t i * |b i| := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (ht i).1]
    _ ≤ ∑ i : κ, t i * (M * a i) := by
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (ht i).1
      rw [← div_le_iff₀ (ha i)]
      exact Finset.le_sup' (fun j : κ ↦ |b j| / a j) (Finset.mem_univ i)
    _ = M * ∑ i : κ, t i * a i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Section 2, third lemma**: for real numbers $a_i > 0$, $b_i \in \mathbb{R}$, and convex weights
$t_i \in [0, 1]$ with $\sum_i t_i = 1$,
$\frac{\sum_i t_i b_i}{\sum_i t_i a_i} \le \max_i \frac{|b_i|}{a_i}$. -/
theorem lemma_2_3 {κ : Type*} [Fintype κ] [Nonempty κ] {a b t : κ → ℝ}
    (ha : ∀ i, 0 < a i) (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1) (hsum : ∑ i : κ, t i = 1) :
    (∑ i : κ, t i * b i) / (∑ i : κ, t i * a i) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |b i| / a i) := by
  have hden_pos : 0 < ∑ i : κ, t i * a i := by
    let amin : ℝ := Finset.univ.inf' Finset.univ_nonempty a
    have hamin : 0 < amin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ ha i
    calc
      0 < amin := hamin
      _ = (∑ i : κ, t i) * amin := by rw [hsum, one_mul]
      _ = ∑ i : κ, t i * amin := Finset.sum_mul _ _ _
      _ ≤ ∑ i : κ, t i * a i := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (Finset.inf'_le a (Finset.mem_univ i)) (ht i).1
  exact (div_le_div_of_nonneg_right (le_abs_self _) hden_pos.le).trans (lemma_2_3_abs ha ht hsum)

/-- **Section 2, fourth lemma**: for $a > 0$, $b \ge 0$, and $t \in [0, 1]$,
$\frac{t}{t a + (1 - t) b} \le \frac{1}{a}$. -/
theorem lemma_2_4 {a b t : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t / (t * a + (1 - t) * b) ≤ 1 / a := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp [ha.le]
  · have hden : 0 < t * a + (1 - t) * b :=
      add_pos_of_pos_of_nonneg (mul_pos ht_pos ha) (mul_nonneg (sub_nonneg.mpr ht.2) hb)
    rw [div_le_div_iff₀ hden ha]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) hb]

end Section2Lemmas

end Papers.arxiv_2210_01268
