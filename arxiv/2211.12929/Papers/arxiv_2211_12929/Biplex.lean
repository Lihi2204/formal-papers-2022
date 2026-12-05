module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gonzalo Contreras-Aso, Regino Criado,
Miguel Romance, "Can the PageRank centrality be manipulated to obtain any desired ranking?",
arXiv:2211.12929v2, https://arxiv.org/abs/2211.12929, DOI: 10.1063/5.0156226,
Chaos 33, 083152 (2023). Original paper copyright (c) 2022 Gonzalo Contreras-Aso,
Regino Criado, Miguel Romance, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2211_12929.Preliminaries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Biplex PageRank Centrality and Personalization Constraints

Formalization of Definition 4.1, Equations (IV.1)–(IV.4), and Theorem 4.2 of
Gonzalo Contreras-Aso, Regino Criado, and Miguel Romance, *Can the PageRank centrality be
manipulated to obtain any desired ranking?* (`arXiv:2211.12929v2`).

In the biplex PageRank model of Pedroche et al. (2016, 2018), a network with row-normalized
adjacency matrix $P \in \mathbb{R}^{n \times n}$, damping factor $\beta \in (0, 1)$, and
personalization vector $v \in \Delta_n$ induces a $2n \times 2n$ block row-stochastic transition
matrix
$$M_{\mathrm{BPR}} =
  \begin{pmatrix} \beta P & (1 - \beta) I_n \\ \beta I_n & (1 - \beta) e v^T \end{pmatrix},$$
whose unique normalized positive left eigenvector $[\pi_u^T, \pi_d^T] \in \mathbb{R}_+^{2n}$
satisfies $\pi_u^T e = \beta$ and $\pi_d^T e = 1 - \beta$ and yields the aggregated biplex
PageRank vector $\pi_{\mathrm{BPR}} = \pi_u + \pi_d \in \Delta_n$ with closed-form expression
$$\pi_{\mathrm{BPR}}^T = (1 - \beta)^2 v^T (\beta I_n + Y) Z^{-1},$$
where $Y = I_n - \beta P$, $\gamma = 1 - \beta(1 - \beta)$, and $Z = \gamma I_n - \beta P$.

We formalize the auxiliary resolvent matrices $Y$, $Z$, and
$\mathcal{P} = (2 - \beta)(\beta I_n + Y)^{-1}$, existence and uniqueness of the positive
normalized left eigenvector $[\pi_u^T, \pi_d^T]$ of $M_{\mathrm{BPR}}$ and of the biplex
PageRank vector $\pi_{\mathrm{BPR}}$, the closed-form inversion formula for $v$, and the
characterization of achievable biplex PageRank centralities.

## Main declarations

- `Papers.arxiv_2211_12929.biplexY`, `Papers.arxiv_2211_12929.biplexGamma`,
  `Papers.arxiv_2211_12929.biplexZ`, `Papers.arxiv_2211_12929.biplexCalP`,
  `Papers.arxiv_2211_12929.isUnit_biplexZ`, `Papers.arxiv_2211_12929.inv_biplexZ_mulVec_one`,
  `Papers.arxiv_2211_12929.isUnit_add_biplexY`,
  `Papers.arxiv_2211_12929.inv_add_biplexY_mem_rowStochastic`,
  `Papers.arxiv_2211_12929.biplexCalP_eq_div_smul_inv`,
  `Papers.arxiv_2211_12929.biplexZ_mul_inv_add_biplexY`,
  `Papers.arxiv_2211_12929.add_biplexY_mul_biplexZ_comm`.
- `Papers.arxiv_2211_12929.biplexMatrix`,
  `Papers.arxiv_2211_12929.biplexMatrix_mem_rowStochastic`,
  `Papers.arxiv_2211_12929.biplexUpperVec`, `Papers.arxiv_2211_12929.biplexLowerVec`,
  `Papers.arxiv_2211_12929.biplexPageRankVec`,
  `Papers.arxiv_2211_12929.isPosVec_biplexUpperVec`,
  `Papers.arxiv_2211_12929.isPosVec_biplexLowerVec`,
  `Papers.arxiv_2211_12929.isPosProbVec_sumElim_biplexUpperVec_biplexLowerVec`,
  `Papers.arxiv_2211_12929.sum_biplexUpperVec_eq`,
  `Papers.arxiv_2211_12929.sum_biplexLowerVec_eq`,
  `Papers.arxiv_2211_12929.biplexPageRankVec_eq_closedForm`,
  `Papers.arxiv_2211_12929.sumElim_biplexUpperVec_biplexLowerVec_vecMul_biplexMatrix`,
  `Papers.arxiv_2211_12929.IsBiplexEigenvector`,
  `Papers.arxiv_2211_12929.isBiplexEigenvector_iff`,
  `Papers.arxiv_2211_12929.existsUnique_isBiplexEigenvector`,
  `Papers.arxiv_2211_12929.IsBiplexPageRankVec`,
  `Papers.arxiv_2211_12929.isBiplexPageRankVec_iff_eq_biplexPageRankVec`,
  `Papers.arxiv_2211_12929.existsUnique_isBiplexPageRankVec`,
  `Papers.arxiv_2211_12929.isPosProbVec_biplexPageRankVec`.
- `Papers.arxiv_2211_12929.biplexPersonalizationVec`,
  `Papers.arxiv_2211_12929.biplexPersonalizationVec_eq_sub_biplexCalP`,
  `Papers.arxiv_2211_12929.biplexPersonalizationVec_apply`,
  `Papers.arxiv_2211_12929.sum_biplexPersonalizationVec_eq_one`,
  `Papers.arxiv_2211_12929.biplexPageRankVec_biplexPersonalizationVec`,
  `Papers.arxiv_2211_12929.biplexPersonalizationVec_biplexPageRankVec`,
  `Papers.arxiv_2211_12929.exists_isPosProbVec_biplexPageRankVec_eq_iff`,
  `Papers.arxiv_2211_12929.exists_isPosProbVec_biplexPageRankVec_eq_iff_dotProduct_single`,
  `Papers.arxiv_2211_12929.exists_isPosProbVec_isBiplexPageRankVec_iff`.

## Source correspondence

- Section 4 (`main.tex` and `biplex.tex`):
  - Definition 4.1, Eq. (IV.1)–(IV.2), layer-sum relations, and Eq. (IV.3): `biplexY`,
    `biplexGamma`, `biplexZ`, `biplexMatrix`, `biplexUpperVec`, `biplexLowerVec`,
    `biplexPageRankVec`, `biplexPageRankVec_eq_closedForm`,
    `sumElim_biplexUpperVec_biplexLowerVec_vecMul_biplexMatrix`, `IsBiplexEigenvector`,
    `existsUnique_isBiplexEigenvector`, `IsBiplexPageRankVec`, `existsUnique_isBiplexPageRankVec`.
  - Eq. (IV.4) and Theorem 4.2: `biplexCalP`, `biplexZ_mul_inv_add_biplexY`,
    `biplexPersonalizationVec`, `sum_biplexPersonalizationVec_eq_one`,
    `exists_isPosProbVec_biplexPageRankVec_eq_iff`,
    `exists_isPosProbVec_biplexPageRankVec_eq_iff_dotProduct_single`,
    `exists_isPosProbVec_isBiplexPageRankVec_iff`.
-/

namespace Papers.arxiv_2211_12929

open Matrix

@[expose] public section

/-! ### 1. Biplex Auxiliary Matrices `Y`, `γ`, `Z`, and `𝒫` -/

section BiplexAuxMatrices

variable {V : Type*}

/-- The auxiliary matrix $Y = I_n - \beta P$ in the biplex PageRank formula. -/
def biplexY [DecidableEq V] (P : Matrix V V ℝ) (β : ℝ) : Matrix V V ℝ :=
  (1 : Matrix V V ℝ) - β • P

/-- Definitional formula for `biplexY`. -/
theorem biplexY_def [DecidableEq V] (P : Matrix V V ℝ) (β : ℝ) :
    biplexY P β = (1 : Matrix V V ℝ) - β • P :=
  rfl

/-- The scalar parameter $\gamma(\beta) = 1 - \beta(1 - \beta)$ in the biplex PageRank formula. -/
def biplexGamma (β : ℝ) : ℝ :=
  1 - β * (1 - β)

/-- Definitional formula for `biplexGamma`. -/
theorem biplexGamma_def (β : ℝ) : biplexGamma β = 1 - β * (1 - β) :=
  rfl

/-- Algebraic identity $\gamma(\beta) - \beta = (1 - \beta)^2$. -/
theorem biplexGamma_sub_self (β : ℝ) : biplexGamma β - β = (1 - β) ^ 2 := by
  rw [biplexGamma_def]
  ring

/-- For $\beta \in (0, 1)$, $\gamma(\beta) = 1 - \beta(1 - \beta) > 0$. -/
theorem biplexGamma_pos {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1) : 0 < biplexGamma β := by
  have hsq : 0 < (1 - β) ^ 2 := sq_pos_of_pos (sub_pos.mpr hβ_lt)
  linarith [biplexGamma_sub_self β]

/-- For $\beta \in (0, 1)$, the effective damping ratio $\beta / \gamma(\beta)$ is strictly less
than $1$. -/
theorem div_biplexGamma_lt_one {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1) :
    β / biplexGamma β < 1 := by
  rw [div_lt_one (biplexGamma_pos hβ_pos hβ_lt)]
  have hsq : 0 < (1 - β) ^ 2 := sq_pos_of_pos (sub_pos.mpr hβ_lt)
  linarith [biplexGamma_sub_self β]

/-- The auxiliary resolvent matrix $Z = \gamma I_n - \beta P$ in the biplex PageRank formula. -/
def biplexZ [DecidableEq V] (P : Matrix V V ℝ) (β : ℝ) : Matrix V V ℝ :=
  biplexGamma β • (1 : Matrix V V ℝ) - β • P

/-- Definitional formula for `biplexZ`. -/
theorem biplexZ_def [DecidableEq V] (P : Matrix V V ℝ) (β : ℝ) :
    biplexZ P β = biplexGamma β • (1 : Matrix V V ℝ) - β • P :=
  rfl

/-- Factorization of $Z$ as a scalar multiple of a standard damped resolvent:
$Z = \gamma (I_n - (\beta / \gamma) P)$. -/
theorem biplexZ_eq_smul_one_sub {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1) [DecidableEq V]
    (P : Matrix V V ℝ) :
    biplexZ P β = biplexGamma β • ((1 : Matrix V V ℝ) - (β / biplexGamma β) • P) := by
  have hγ : biplexGamma β ≠ 0 := (biplexGamma_pos hβ_pos hβ_lt).ne'
  rw [biplexZ_def, smul_sub, smul_smul, mul_div_cancel₀ _ hγ]

/-- Unconditional expansion $\beta I_n + Y = (1 + \beta) I_n - \beta P$. -/
theorem add_biplexY_eq [DecidableEq V] (P : Matrix V V ℝ) (β : ℝ) :
    β • (1 : Matrix V V ℝ) + biplexY P β = (1 + β) • (1 : Matrix V V ℝ) - β • P := by
  rw [biplexY_def, add_smul, one_smul, add_comm (1 : Matrix V V ℝ), add_sub_assoc]

/-- Factorization $\beta I_n + Y = (1 + \beta)(I_n - \frac{\beta}{1 + \beta} P)$ for
$\beta \ge 0$. -/
theorem add_biplexY_eq_smul_one_sub [DecidableEq V] (P : Matrix V V ℝ) {β : ℝ}
    (hβ_nn : 0 ≤ β) :
    β • (1 : Matrix V V ℝ) + biplexY P β =
      (1 + β) • ((1 : Matrix V V ℝ) - (β / (1 + β)) • P) := by
  have h1β : 1 + β ≠ 0 := by linarith
  rw [add_biplexY_eq, smul_sub, smul_smul, mul_div_cancel₀ _ h1β]

/-- Linear decomposition of $Z$ in terms of $\beta I_n + Y$:
$Z = (\beta I_n + Y) - \beta(2 - \beta) I_n$. -/
theorem biplexZ_eq_add_biplexY_sub [DecidableEq V] (P : Matrix V V ℝ) (β : ℝ) :
    biplexZ P β =
      (β • (1 : Matrix V V ℝ) + biplexY P β) - (β * (2 - β)) • (1 : Matrix V V ℝ) := by
  rw [biplexZ_def, biplexY_def, biplexGamma_def]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

variable [Fintype V]

/-- Scalar multiplication inversion identity `(c • M)⁻¹ = c⁻¹ • M⁻¹` for square real matrices. -/
private lemma inv_smul_matrix [DecidableEq V] (c : ℝ) (M : Matrix V V ℝ) :
    (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  by_cases hc : c = 0
  · subst hc
    simp
  · by_cases hM : IsUnit M.det
    · refine inv_eq_right_inv ?_
      rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, mul_nonsing_inv M hM, one_smul]
    · have hnot_cM : ¬ IsUnit (c • M).det := by
        rw [det_smul]
        intro hunit
        exact hM (isUnit_of_mul_isUnit_right hunit)
      rw [nonsing_inv_apply_not_isUnit _ hnot_cM, nonsing_inv_apply_not_isUnit _ hM, smul_zero]

/-- A non-zero scalar multiple of an invertible matrix is invertible. -/
private lemma isUnit_smul_of_ne_zero [DecidableEq V] {c : ℝ} (hc : c ≠ 0) {M : Matrix V V ℝ}
    (hM : IsUnit M) : IsUnit (c • M) := by
  have hdet : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM
  refine ⟨⟨c • M, c⁻¹ • M⁻¹, ?_, ?_⟩, rfl⟩
  · rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, mul_nonsing_inv M hdet, one_smul]
  · rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, nonsing_inv_mul M hdet, one_smul]

/-- Action of $Y = I_n - \beta P$ on the all-ones vector $e = 1$ for row-stochastic $P$:
$Y e = (1 - \beta) e$. -/
theorem biplexY_mulVec_one [DecidableEq V] {P : Matrix V V ℝ} (hP : P ∈ rowStochastic ℝ V)
    (β : ℝ) : biplexY P β *ᵥ (1 : V → ℝ) = (1 - β) • (1 : V → ℝ) := by
  rw [biplexY_def, sub_mulVec, one_mulVec, smul_mulVec, one_vecMul_of_mem_rowStochastic hP,
    sub_smul, one_smul]

/-- For $P \in \mathrm{rowStochastic}(\mathbb{R}, V)$ and $\beta \in (0, 1)$, the matrix
$Z = \gamma I_n - \beta P$ is invertible. -/
theorem isUnit_biplexZ [DecidableEq V] {P : Matrix V V ℝ} (hP : P ∈ rowStochastic ℝ V)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1) : IsUnit (biplexZ P β) := by
  have hγ_pos : 0 < biplexGamma β := biplexGamma_pos hβ_pos hβ_lt
  rw [biplexZ_eq_smul_one_sub hβ_pos hβ_lt P]
  exact isUnit_smul_of_ne_zero hγ_pos.ne'
    (isUnit_one_sub_smul_of_mem_rowStochastic (div_nonneg hβ_pos.le hγ_pos.le)
      (div_biplexGamma_lt_one hβ_pos hβ_lt) hP)

/-- Action of $Z = \gamma I_n - \beta P$ on the all-ones vector $e = 1$ for row-stochastic $P$:
$Z e = (1 - \beta)^2 e$. -/
theorem biplexZ_mulVec_one [DecidableEq V] {P : Matrix V V ℝ} (hP : P ∈ rowStochastic ℝ V)
    (β : ℝ) : biplexZ P β *ᵥ (1 : V → ℝ) = (1 - β) ^ 2 • (1 : V → ℝ) := by
  rw [biplexZ_def, sub_mulVec, smul_mulVec, one_mulVec, smul_mulVec,
    one_vecMul_of_mem_rowStochastic hP, ← sub_smul, biplexGamma_sub_self]

/-- Action of $Z^{-1}$ on the all-ones vector $e = 1$ for row-stochastic $P$ and $\beta \in (0, 1)$:
$Z^{-1} e = (1 - \beta)^{-2} e$. -/
theorem inv_biplexZ_mulVec_one [DecidableEq V] {P : Matrix V V ℝ} (hP : P ∈ rowStochastic ℝ V)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1) :
    (biplexZ P β)⁻¹ *ᵥ (1 : V → ℝ) = ((1 - β) ^ 2)⁻¹ • (1 : V → ℝ) := by
  set Z : Matrix V V ℝ := biplexZ P β
  have hdet : IsUnit Z.det := Z.isUnit_iff_isUnit_det.mp (isUnit_biplexZ hP hβ_pos hβ_lt)
  have hZ1 : Z *ᵥ (1 : V → ℝ) = (1 - β) ^ 2 • (1 : V → ℝ) := biplexZ_mulVec_one hP β
  have hinv : Z⁻¹ *ᵥ (Z *ᵥ (1 : V → ℝ)) = (1 : V → ℝ) := by
    rw [mulVec_mulVec, nonsing_inv_mul Z hdet, one_mulVec]
  rw [hZ1, mulVec_smul] at hinv
  have hsq_ne : (1 - β) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hβ_lt.ne')
  calc
    Z⁻¹ *ᵥ (1 : V → ℝ) = ((1 - β) ^ 2)⁻¹ • ((1 - β) ^ 2 • (Z⁻¹ *ᵥ (1 : V → ℝ))) := by
      rw [smul_smul, inv_mul_cancel₀ hsq_ne, one_smul]
    _ = ((1 - β) ^ 2)⁻¹ • (1 : V → ℝ) := by rw [hinv]

/-- Entrywise nonnegativity of $Z^{-1}$ for row-stochastic $P$ and $\beta \in (0, 1)$. -/
theorem nonneg_inv_biplexZ [DecidableEq V] {P : Matrix V V ℝ} (hP : P ∈ rowStochastic ℝ V)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1) (i j : V) :
    0 ≤ (biplexZ P β)⁻¹ i j := by
  have hγ_pos : 0 < biplexGamma β := biplexGamma_pos hβ_pos hβ_lt
  rw [biplexZ_eq_smul_one_sub hβ_pos hβ_lt P, inv_smul_matrix, Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr hγ_pos.le)
    (nonneg_inv_one_sub_smul_of_mem_rowStochastic (div_nonneg hβ_pos.le hγ_pos.le)
      (div_biplexGamma_lt_one hβ_pos hβ_lt) hP i j)

/-- For $P \in \mathrm{rowStochastic}(\mathbb{R}, V)$ and $\beta \ge 0$, the matrix
$\beta I_n + Y = (1 + \beta) I_n - \beta P$ is invertible. -/
theorem isUnit_add_biplexY [DecidableEq V] {P : Matrix V V ℝ} (hP : P ∈ rowStochastic ℝ V)
    {β : ℝ} (hβ_nn : 0 ≤ β) : IsUnit (β • (1 : Matrix V V ℝ) + biplexY P β) := by
  have h1β_pos : 0 < 1 + β := by linarith
  have hdiv_nn : 0 ≤ β / (1 + β) := div_nonneg hβ_nn h1β_pos.le
  have hdiv_lt : β / (1 + β) < 1 := (div_lt_one h1β_pos).mpr (by linarith)
  rw [add_biplexY_eq_smul_one_sub P hβ_nn]
  exact isUnit_smul_of_ne_zero h1β_pos.ne'
    (isUnit_one_sub_smul_of_mem_rowStochastic hdiv_nn hdiv_lt hP)

/-- For $P \in \mathrm{rowStochastic}(\mathbb{R}, V)$ and $\beta \ge 0$, the inverse matrix
$(\beta I_n + Y)^{-1}$ is itself row-stochastic. -/
theorem inv_add_biplexY_mem_rowStochastic [DecidableEq V] {P : Matrix V V ℝ}
    (hP : P ∈ rowStochastic ℝ V) {β : ℝ} (hβ_nn : 0 ≤ β) :
    (β • (1 : Matrix V V ℝ) + biplexY P β)⁻¹ ∈ rowStochastic ℝ V := by
  have h1β_pos : 0 < 1 + β := by linarith
  have hdiv_nn : 0 ≤ β / (1 + β) := div_nonneg hβ_nn h1β_pos.le
  have hdiv_lt : β / (1 + β) < 1 := (div_lt_one h1β_pos).mpr (by linarith)
  have hcoeff : (1 + β)⁻¹ = 1 - β / (1 + β) := by
    have hne : 1 + β ≠ 0 := h1β_pos.ne'
    field_simp
    ring
  rw [add_biplexY_eq_smul_one_sub P hβ_nn, inv_smul_matrix, hcoeff]
  exact smul_inv_one_sub_smul_mem_rowStochastic hdiv_nn hdiv_lt hP

/-- The biplex kernel matrix $\mathcal{P} = (2 - \beta)(\beta I_n + Y)^{-1}$. -/
noncomputable def biplexCalP [DecidableEq V] (P : Matrix V V ℝ) (β : ℝ) : Matrix V V ℝ :=
  (2 - β) • (β • (1 : Matrix V V ℝ) + biplexY P β)⁻¹

/-- Definitional formula for `biplexCalP`. -/
theorem biplexCalP_def [DecidableEq V] (P : Matrix V V ℝ) (β : ℝ) :
    biplexCalP P β = (2 - β) • (β • (1 : Matrix V V ℝ) + biplexY P β)⁻¹ :=
  rfl

/-- Resolvent factorization of $\mathcal{P}$:
$\mathcal{P} = \frac{2 - \beta}{1 + \beta} (I_n - \frac{\beta}{1 + \beta} P)^{-1}$. -/
theorem biplexCalP_eq_div_smul_inv [DecidableEq V] (P : Matrix V V ℝ) {β : ℝ}
    (hβ_nn : 0 ≤ β) :
    biplexCalP P β =
      ((2 - β) / (1 + β)) • ((1 : Matrix V V ℝ) - (β / (1 + β)) • P)⁻¹ := by
  rw [biplexCalP_def, add_biplexY_eq_smul_one_sub P hβ_nn, inv_smul_matrix, smul_smul,
    ← div_eq_mul_inv]

/-- Entrywise nonnegativity of $\mathcal{P}$ for $P \in \mathrm{rowStochastic}(\mathbb{R}, V)$ and
$0 \le \beta \le 2$. -/
theorem nonneg_biplexCalP [DecidableEq V] {P : Matrix V V ℝ} (hP : P ∈ rowStochastic ℝ V)
    {β : ℝ} (hβ_nn : 0 ≤ β) (hβ_le : β ≤ 2) (i j : V) :
    0 ≤ biplexCalP P β i j := by
  rw [biplexCalP_def, Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (by linarith)
    (nonneg_of_mem_rowStochastic (inv_add_biplexY_mem_rowStochastic hP hβ_nn))

/-- Action of $\mathcal{P}$ on the all-ones vector $e = 1$: $\mathcal{P} e = (2 - \beta) e$. -/
theorem biplexCalP_mulVec_one [DecidableEq V] {P : Matrix V V ℝ} (hP : P ∈ rowStochastic ℝ V)
    {β : ℝ} (hβ_nn : 0 ≤ β) :
    biplexCalP P β *ᵥ (1 : V → ℝ) = (2 - β) • (1 : V → ℝ) := by
  rw [biplexCalP_def, smul_mulVec,
    one_vecMul_of_mem_rowStochastic (inv_add_biplexY_mem_rowStochastic hP hβ_nn)]

/-- Resolvent identity $Z (\beta I_n + Y)^{-1} = I_n - \beta \mathcal{P}$. -/
theorem biplexZ_mul_inv_add_biplexY [DecidableEq V] {P : Matrix V V ℝ}
    (hP : P ∈ rowStochastic ℝ V) {β : ℝ} (hβ_nn : 0 ≤ β) :
    biplexZ P β * (β • (1 : Matrix V V ℝ) + biplexY P β)⁻¹ =
      (1 : Matrix V V ℝ) - β • biplexCalP P β := by
  set A : Matrix V V ℝ := β • (1 : Matrix V V ℝ) + biplexY P β
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp (isUnit_add_biplexY hP hβ_nn)
  rw [biplexZ_eq_add_biplexY_sub, sub_mul, mul_nonsing_inv A hdet, smul_mul_assoc,
    Matrix.one_mul, biplexCalP_def, smul_smul]

/-- Commutativity of $\beta I_n + Y$ and $Z$:
$(\beta I_n + Y) Z = Z (\beta I_n + Y)$. -/
theorem add_biplexY_mul_biplexZ_comm [DecidableEq V] (P : Matrix V V ℝ) (β : ℝ) :
    (β • (1 : Matrix V V ℝ) + biplexY P β) * biplexZ P β =
      biplexZ P β * (β • (1 : Matrix V V ℝ) + biplexY P β) := by
  have h : β • (1 : Matrix V V ℝ) + biplexY P β =
      biplexZ P β + (β * (2 - β)) • (1 : Matrix V V ℝ) := by
    rw [biplexZ_eq_add_biplexY_sub, sub_add_cancel]
  rw [h, add_mul, mul_add, smul_mul_assoc, Matrix.one_mul, mul_smul_comm, Matrix.mul_one]

end BiplexAuxMatrices

/-! ### 2. Biplex Block Matrix `M_BPR`, Eigenvector Uniqueness, and Biplex PageRank Vector -/

section BiplexPageRank

variable {V : Type*}

/-- The $2n \times 2n$ biplex PageRank block transition matrix
$M_{\mathrm{BPR}} =
\begin{pmatrix} \beta P & (1 - \beta) I_n \\ \beta I_n & (1 - \beta) e v^T \end{pmatrix}$. -/
def biplexMatrix [DecidableEq V] (P : Matrix V V ℝ) (β : ℝ) (v : V → ℝ) :
    Matrix (V ⊕ V) (V ⊕ V) ℝ :=
  Matrix.fromBlocks (β • P) ((1 - β) • (1 : Matrix V V ℝ))
    (β • (1 : Matrix V V ℝ)) ((1 - β) • vecMulVec (1 : V → ℝ) v)

/-- Definitional formula for `biplexMatrix`. -/
theorem biplexMatrix_def [DecidableEq V] (P : Matrix V V ℝ) (β : ℝ) (v : V → ℝ) :
    biplexMatrix P β v =
      Matrix.fromBlocks (β • P) ((1 - β) • (1 : Matrix V V ℝ))
        (β • (1 : Matrix V V ℝ)) ((1 - β) • vecMulVec (1 : V → ℝ) v) :=
  rfl

variable [Fintype V]

/-- For $P \in \mathrm{rowStochastic}(\mathbb{R}, V)$, $\beta \in [0, 1]$, and a probability vector
$v$, the $2n \times 2n$ biplex block matrix $M_{\mathrm{BPR}}$ is row-stochastic. -/
theorem biplexMatrix_mem_rowStochastic [DecidableEq V] {P : Matrix V V ℝ}
    (hP : P ∈ rowStochastic ℝ V) {β : ℝ} (hβ_nn : 0 ≤ β) (hβ_le : β ≤ 1)
    {v : V → ℝ} (hv : IsProbVec v) :
    biplexMatrix P β v ∈ rowStochastic ℝ (V ⊕ V) := by
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rcases i with i | i <;> rcases j with j | j
    · simp only [biplexMatrix_def, fromBlocks_apply₁₁, Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg hβ_nn (nonneg_of_mem_rowStochastic hP)
    · simp only [biplexMatrix_def, fromBlocks_apply₁₂, Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg (by linarith) (zero_le_one_elem i j)
    · simp only [biplexMatrix_def, fromBlocks_apply₂₁, Matrix.smul_apply, smul_eq_mul]
      exact mul_nonneg hβ_nn (zero_le_one_elem i j)
    · simp only [biplexMatrix_def, fromBlocks_apply₂₂, Matrix.smul_apply, vecMulVec_apply,
        Pi.one_apply, one_mul, smul_eq_mul]
      exact mul_nonneg (by linarith) (hv.nonneg j)
  · rcases i with i | i
    · rw [Fintype.sum_sum_type]
      simp only [biplexMatrix_def, fromBlocks_apply₁₁, fromBlocks_apply₁₂, Matrix.smul_apply,
        smul_eq_mul, ← Finset.mul_sum, sum_row_of_mem_rowStochastic hP i, Matrix.one_apply,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_one, add_sub_cancel]
    · rw [Fintype.sum_sum_type]
      simp only [biplexMatrix_def, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.smul_apply,
        vecMulVec_apply, Pi.one_apply, one_mul, smul_eq_mul, ← Finset.mul_sum, hv.sum_eq_one,
        Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_one, add_sub_cancel]

/-- The upper layer stationary component $\pi_u^T = \beta (1 - \beta)^2 v^T Z^{-1}$ of the biplex
PageRank eigenvector. -/
noncomputable def biplexUpperVec [DecidableEq V] (P : Matrix V V ℝ) (β : ℝ) (v : V → ℝ) :
    V → ℝ :=
  (β * (1 - β) ^ 2) • (v ᵥ* (biplexZ P β)⁻¹)

/-- Definitional formula for `biplexUpperVec`. -/
theorem biplexUpperVec_def [DecidableEq V] (P : Matrix V V ℝ) (β : ℝ) (v : V → ℝ) :
    biplexUpperVec P β v = (β * (1 - β) ^ 2) • (v ᵥ* (biplexZ P β)⁻¹) :=
  rfl

/-- Total mass of the upper layer stationary component: $\pi_u^T e = \beta$ whenever
$v^T e = 1$. -/
theorem sum_biplexUpperVec_eq [DecidableEq V] {P : Matrix V V ℝ} (hP : P ∈ rowStochastic ℝ V)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1) {v : V → ℝ} (hv : ∑ i, v i = 1) :
    ∑ i, biplexUpperVec P β v i = β := by
  have hdot : ∑ i, (v ᵥ* (biplexZ P β)⁻¹) i = (v ᵥ* (biplexZ P β)⁻¹) ⬝ᵥ (1 : V → ℝ) := by
    simp [dotProduct]
  rw [biplexUpperVec_def]
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [hdot, ← dotProduct_mulVec, inv_biplexZ_mulVec_one hP hβ_pos hβ_lt, dotProduct_smul,
    dotProduct_one, hv, smul_eq_mul, mul_one]
  have hsq_ne : (1 - β) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hβ_lt.ne')
  rw [mul_assoc, mul_inv_cancel₀ hsq_ne, mul_one]

/-- Strict positivity of the upper layer component $\pi_u$ for $v \in \Delta_n$ and
$\beta \in (0, 1)$. -/
theorem isPosVec_biplexUpperVec [DecidableEq V] {P : Matrix V V ℝ} (hP : P ∈ rowStochastic ℝ V)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1) {v : V → ℝ} (hv : IsPosProbVec v) :
    IsPosVec (biplexUpperVec P β v) := by
  have hγ_pos : 0 < biplexGamma β := biplexGamma_pos hβ_pos hβ_lt
  have hdiv_nn : 0 ≤ β / biplexGamma β := div_nonneg hβ_pos.le hγ_pos.le
  have hdiv_lt : β / biplexGamma β < 1 := div_biplexGamma_lt_one hβ_pos hβ_lt
  have hprob := isPosProbVec_smul_vecMul_inv_one_sub_smul_of_mem_rowStochastic hdiv_nn hdiv_lt hP hv
  intro j
  rw [biplexUpperVec_def, biplexZ_eq_smul_one_sub hβ_pos hβ_lt P, inv_smul_matrix, vecMul_smul,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have hpos_j : 0 < (v ᵥ* ((1 : Matrix V V ℝ) - (β / biplexGamma β) • P)⁻¹) j := by
    have h := hprob.pos j
    simp only [Pi.smul_apply, smul_eq_mul] at h
    exact pos_of_mul_pos_right h (by linarith)
  have hcoeff : 0 < β * (1 - β) ^ 2 :=
    mul_pos hβ_pos (sq_pos_of_pos (sub_pos.mpr hβ_lt))
  exact mul_pos hcoeff (mul_pos (inv_pos.mpr hγ_pos) hpos_j)

/-- The lower layer stationary component $\pi_d^T = (1 - \beta)^2 v^T Z^{-1} Y$ of the biplex
PageRank eigenvector. -/
noncomputable def biplexLowerVec [DecidableEq V] (P : Matrix V V ℝ) (β : ℝ) (v : V → ℝ) :
    V → ℝ :=
  (1 - β) ^ 2 • (v ᵥ* ((biplexZ P β)⁻¹ * biplexY P β))

/-- Definitional formula for `biplexLowerVec`. -/
theorem biplexLowerVec_def [DecidableEq V] (P : Matrix V V ℝ) (β : ℝ) (v : V → ℝ) :
    biplexLowerVec P β v = (1 - β) ^ 2 • (v ᵥ* ((biplexZ P β)⁻¹ * biplexY P β)) :=
  rfl

/-- Total mass of the lower layer stationary component: $\pi_d^T e = 1 - \beta$ whenever
$v^T e = 1$. -/
theorem sum_biplexLowerVec_eq [DecidableEq V] {P : Matrix V V ℝ} (hP : P ∈ rowStochastic ℝ V)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1) {v : V → ℝ} (hv : ∑ i, v i = 1) :
    ∑ i, biplexLowerVec P β v i = 1 - β := by
  have hdot :
      ∑ i, (v ᵥ* ((biplexZ P β)⁻¹ * biplexY P β)) i =
        (v ᵥ* ((biplexZ P β)⁻¹ * biplexY P β)) ⬝ᵥ (1 : V → ℝ) := by
    simp [dotProduct]
  rw [biplexLowerVec_def]
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [hdot, ← dotProduct_mulVec, ← mulVec_mulVec, biplexY_mulVec_one hP β, mulVec_smul,
    inv_biplexZ_mulVec_one hP hβ_pos hβ_lt, smul_smul, dotProduct_smul, dotProduct_one, hv,
    smul_eq_mul, mul_one]
  have hsq_ne : (1 - β) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hβ_lt.ne')
  rw [← mul_assoc, mul_comm ((1 - β) ^ 2) (1 - β), mul_assoc, mul_inv_cancel₀ hsq_ne, mul_one]

/-- Linear relation $\pi_d = (1 - \beta) \pi_u + (1 - \beta)^2 v$ expressing the lower biplex
eigenvector block directly as a positive combination of $\pi_u$ and $v$. -/
theorem biplexLowerVec_eq_smul_biplexUpperVec_add [DecidableEq V] {P : Matrix V V ℝ}
    (hP : P ∈ rowStochastic ℝ V) {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1) (v : V → ℝ) :
    biplexLowerVec P β v = (1 - β) • biplexUpperVec P β v + (1 - β) ^ 2 • v := by
  set Z : Matrix V V ℝ := biplexZ P β
  have hdetZ : IsUnit Z.det := Z.isUnit_iff_isUnit_det.mp (isUnit_biplexZ hP hβ_pos hβ_lt)
  have hZY : biplexY P β = (β * (1 - β)) • (1 : Matrix V V ℝ) + Z := by
    ext i j
    simp only [biplexY_def, biplexZ_def, biplexGamma_def, Z, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]
    ring
  rw [biplexLowerVec_def, hZY, mul_add, mul_smul_comm, Matrix.mul_one, nonsing_inv_mul Z hdetZ,
    vecMul_add, vecMul_smul, vecMul_one, smul_add, smul_smul, biplexUpperVec_def, smul_smul]
  congr 2
  ring

/-- Strict positivity of the lower layer component $\pi_d$ for $v \in \Delta_n$ and
$\beta \in (0, 1)$. -/
theorem isPosVec_biplexLowerVec [DecidableEq V] {P : Matrix V V ℝ} (hP : P ∈ rowStochastic ℝ V)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1) {v : V → ℝ} (hv : IsPosProbVec v) :
    IsPosVec (biplexLowerVec P β v) := by
  have hu_pos := isPosVec_biplexUpperVec hP hβ_pos hβ_lt hv
  intro j
  rw [biplexLowerVec_eq_smul_biplexUpperVec_add hP hβ_pos hβ_lt v, Pi.add_apply, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  exact add_pos (mul_pos (sub_pos.mpr hβ_lt) (hu_pos j))
    (mul_pos (sq_pos_of_pos (sub_pos.mpr hβ_lt)) (hv.pos j))

/-- The concatenated $2n$-vector $[\pi_u^T, \pi_d^T]$ is a strictly positive probability vector
on `V ⊕ V`. -/
theorem isPosProbVec_sumElim_biplexUpperVec_biplexLowerVec [DecidableEq V] {P : Matrix V V ℝ}
    (hP : P ∈ rowStochastic ℝ V) {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1)
    {v : V → ℝ} (hv : IsPosProbVec v) :
    IsPosProbVec (Sum.elim (biplexUpperVec P β v) (biplexLowerVec P β v)) := by
  have hu_pos := isPosVec_biplexUpperVec hP hβ_pos hβ_lt hv
  have hd_pos := isPosVec_biplexLowerVec hP hβ_pos hβ_lt hv
  refine ⟨fun i ↦ ?_, ?_⟩
  · rcases i with i | i
    · exact hu_pos i
    · exact hd_pos i
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr,
      sum_biplexUpperVec_eq hP hβ_pos hβ_lt hv.sum_eq_one,
      sum_biplexLowerVec_eq hP hβ_pos hβ_lt hv.sum_eq_one, add_sub_cancel]

/-- The biplex PageRank vector $\pi_{\mathrm{BPR}} = \pi_u + \pi_d$. -/
noncomputable def biplexPageRankVec [DecidableEq V] (P : Matrix V V ℝ) (β : ℝ) (v : V → ℝ) :
    V → ℝ :=
  biplexUpperVec P β v + biplexLowerVec P β v

/-- Definitional formula for `biplexPageRankVec`. -/
theorem biplexPageRankVec_def [DecidableEq V] (P : Matrix V V ℝ) (β : ℝ) (v : V → ℝ) :
    biplexPageRankVec P β v = biplexUpperVec P β v + biplexLowerVec P β v :=
  rfl

/-- Closed-form formula for the biplex PageRank vector:
$\pi_{\mathrm{BPR}}^T = (1 - \beta)^2 v^T (\beta I_n + Y) Z^{-1}$. -/
theorem biplexPageRankVec_eq_closedForm [DecidableEq V] {P : Matrix V V ℝ}
    (hP : P ∈ rowStochastic ℝ V) {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1) (v : V → ℝ) :
    biplexPageRankVec P β v =
      (1 - β) ^ 2 • (v ᵥ* ((β • (1 : Matrix V V ℝ) + biplexY P β) * (biplexZ P β)⁻¹)) := by
  set Z : Matrix V V ℝ := biplexZ P β
  set A : Matrix V V ℝ := β • (1 : Matrix V V ℝ) + biplexY P β
  have hdetZ : IsUnit Z.det := Z.isUnit_iff_isUnit_det.mp (isUnit_biplexZ hP hβ_pos hβ_lt)
  have hcomm_inv : Z⁻¹ * A = A * Z⁻¹ := by
    calc
      Z⁻¹ * A = Z⁻¹ * (A * (Z * Z⁻¹)) := by rw [mul_nonsing_inv Z hdetZ, Matrix.mul_one]
      _ = Z⁻¹ * ((A * Z) * Z⁻¹) := by rw [Matrix.mul_assoc]
      _ = Z⁻¹ * ((Z * A) * Z⁻¹) := by rw [add_biplexY_mul_biplexZ_comm]
      _ = (Z⁻¹ * Z) * (A * Z⁻¹) := by simp only [Matrix.mul_assoc]
      _ = A * Z⁻¹ := by rw [nonsing_inv_mul Z hdetZ, Matrix.one_mul]
  have hupper :
      biplexUpperVec P β v = (1 - β) ^ 2 • (v ᵥ* (Z⁻¹ * (β • (1 : Matrix V V ℝ)))) := by
    rw [biplexUpperVec_def, mul_smul_comm, Matrix.mul_one, vecMul_smul, smul_smul,
      mul_comm ((1 - β) ^ 2) β]
  rw [biplexPageRankVec_def, hupper, biplexLowerVec_def, ← smul_add, ← vecMul_add, ← mul_add,
    show Z⁻¹ * (β • (1 : Matrix V V ℝ) + biplexY P β) = Z⁻¹ * A from rfl, hcomm_inv]

/-- Block expansion of left-multiplication by $M_{\mathrm{BPR}}$. -/
private lemma vecMul_biplexMatrix_sumElim [DecidableEq V] (P : Matrix V V ℝ) (β : ℝ)
    (v u w : V → ℝ) :
    Sum.elim u w ᵥ* biplexMatrix P β v =
      Sum.elim (u ᵥ* (β • P) + w ᵥ* (β • (1 : Matrix V V ℝ)))
        (u ᵥ* ((1 - β) • (1 : Matrix V V ℝ)) +
          w ᵥ* ((1 - β) • vecMulVec (1 : V → ℝ) v)) := by
  ext (j | j) <;> simp [biplexMatrix_def, vecMul, dotProduct, Fintype.sum_sum_type]

/-- The concatenated vector $[\pi_u^T, \pi_d^T]$ is a left eigenvector of $M_{\mathrm{BPR}}$ with
eigenvalue $1$. -/
theorem sumElim_biplexUpperVec_biplexLowerVec_vecMul_biplexMatrix [DecidableEq V]
    {P : Matrix V V ℝ} (hP : P ∈ rowStochastic ℝ V) {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1)
    {v : V → ℝ} (hv : ∑ i, v i = 1) :
    Sum.elim (biplexUpperVec P β v) (biplexLowerVec P β v) ᵥ* biplexMatrix P β v =
      Sum.elim (biplexUpperVec P β v) (biplexLowerVec P β v) := by
  set Z : Matrix V V ℝ := biplexZ P β
  set Y : Matrix V V ℝ := biplexY P β
  set u : V → ℝ := biplexUpperVec P β v
  set w : V → ℝ := biplexLowerVec P β v
  have hdetZ : IsUnit Z.det := Z.isUnit_iff_isUnit_det.mp (isUnit_biplexZ hP hβ_pos hβ_lt)
  rw [vecMul_biplexMatrix_sumElim]
  have h1 : u ᵥ* (β • P) + w ᵥ* (β • (1 : Matrix V V ℝ)) = u := by
    have huP : u ᵥ* (β • P) = (β * (1 - β) ^ 2) • (v ᵥ* (Z⁻¹ * (β • P))) := by
      dsimp [u, Z]
      rw [biplexUpperVec_def, smul_vecMul, vecMul_vecMul]
    have hw1 : w ᵥ* (β • (1 : Matrix V V ℝ)) = (β * (1 - β) ^ 2) • (v ᵥ* (Z⁻¹ * Y)) := by
      dsimp [w, Z, Y]
      rw [biplexLowerVec_def, vecMul_smul, vecMul_one, smul_smul]
    have hPY : β • P + Y = (1 : Matrix V V ℝ) := by
      dsimp [Y]
      rw [biplexY_def, add_sub_cancel]
    rw [huP, hw1, ← smul_add, ← vecMul_add, ← mul_add, hPY, Matrix.mul_one]
    rfl
  have h2 :
      u ᵥ* ((1 - β) • (1 : Matrix V V ℝ)) + w ᵥ* ((1 - β) • vecMulVec (1 : V → ℝ) v) = w := by
    have hu1 :
        u ᵥ* ((1 - β) • (1 : Matrix V V ℝ)) =
          (1 - β) ^ 2 • (v ᵥ* (Z⁻¹ * ((β * (1 - β)) • (1 : Matrix V V ℝ)))) := by
      dsimp [u, Z]
      rw [biplexUpperVec_def, vecMul_smul, vecMul_one, mul_smul_comm, Matrix.mul_one,
        vecMul_smul, smul_smul, smul_smul]
      congr 1
      ring
    have hw_vecMulVec : w ᵥ* vecMulVec (1 : V → ℝ) v = (1 - β) • v := by
      ext j
      simp only [vecMul, dotProduct, vecMulVec_apply, Pi.one_apply, one_mul, ← Finset.sum_mul,
        sum_biplexLowerVec_eq hP hβ_pos hβ_lt hv, Pi.smul_apply, smul_eq_mul, w]
    have hwD :
        w ᵥ* ((1 - β) • vecMulVec (1 : V → ℝ) v) = (1 - β) ^ 2 • (v ᵥ* (Z⁻¹ * Z)) := by
      rw [vecMul_smul, hw_vecMulVec, smul_smul, ← sq, nonsing_inv_mul Z hdetZ, vecMul_one]
    have hZY : (β * (1 - β)) • (1 : Matrix V V ℝ) + Z = Y := by
      dsimp [Z, Y]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, biplexZ_def, biplexY_def,
        biplexGamma_def, smul_eq_mul]
      ring
    rw [hu1, hwD, ← smul_add, ← vecMul_add, ← mul_add, hZY]
    rfl
  rw [h1, h2]

/-- Specification of a normalized positive left eigenvector
$x = [\pi_u^T, \pi_d^T] \in \mathbb{R}_+^{2n}$ of $M_{\mathrm{BPR}}$ with eigenvalue $1$. -/
def IsBiplexEigenvector [DecidableEq V] (P : Matrix V V ℝ) (β : ℝ) (v : V → ℝ)
    (x : V ⊕ V → ℝ) : Prop :=
  IsPosProbVec x ∧ x ᵥ* biplexMatrix P β v = x

/-- Definitional unfolding of `IsBiplexEigenvector`. -/
theorem isBiplexEigenvector_def [DecidableEq V] (P : Matrix V V ℝ) (β : ℝ) (v : V → ℝ)
    (x : V ⊕ V → ℝ) :
    IsBiplexEigenvector P β v x ↔ IsPosProbVec x ∧ x ᵥ* biplexMatrix P β v = x :=
  Iff.rfl

@[simp, grind =]
theorem isBiplexEigenvector_iff_def [DecidableEq V] {P : Matrix V V ℝ} {β : ℝ} {v : V → ℝ}
    {x : V ⊕ V → ℝ} :
    IsBiplexEigenvector P β v x ↔ IsPosProbVec x ∧ x ᵥ* biplexMatrix P β v = x :=
  Iff.rfl

/-- Any normalized left eigenvector $x = [\pi_u^T, \pi_d^T]$ of $M_{\mathrm{BPR}}$ satisfies
$\pi_u^T e = \beta$ and $\pi_d^T e = 1 - \beta$. -/
theorem sum_left_and_right_of_vecMul_biplexMatrix [DecidableEq V] {P : Matrix V V ℝ}
    (hP : P ∈ rowStochastic ℝ V) {β : ℝ} {v : V → ℝ} {x : V ⊕ V → ℝ}
    (hsum : ∑ i, x i = 1) (heig : x ᵥ* biplexMatrix P β v = x) :
    (∑ i : V, x (Sum.inl i) = β) ∧ (∑ i : V, x (Sum.inr i) = 1 - β) := by
  let u : V → ℝ := fun i ↦ x (Sum.inl i)
  let w : V → ℝ := fun i ↦ x (Sum.inr i)
  have hx_eq : x = Sum.elim u w := by
    ext (i | i) <;> rfl
  rw [hx_eq, vecMul_biplexMatrix_sumElim] at heig
  have h1 : u ᵥ* (β • P) + w ᵥ* (β • (1 : Matrix V V ℝ)) = u := by
    ext j
    simpa [Sum.elim_inl] using congr_fun heig (Sum.inl j)
  have hsum_uw : (∑ i : V, u i) + (∑ i : V, w i) = 1 := by
    simpa [u, w, Fintype.sum_sum_type] using hsum
  have hsumP : ∑ j : V, (u ᵥ* P) j = ∑ i : V, u i := by
    have hdot : (u ᵥ* P) ⬝ᵥ (1 : V → ℝ) = u ⬝ᵥ (1 : V → ℝ) := by
      rw [← dotProduct_mulVec, one_vecMul_of_mem_rowStochastic hP]
    simpa [dotProduct] using hdot
  have hsum1 : β * (∑ i : V, u i) + β * (∑ i : V, w i) = ∑ i : V, u i := by
    have h := congr_arg (fun f : V → ℝ ↦ ∑ j : V, f j) h1
    simp only [Pi.add_apply, Finset.sum_add_distrib, vecMul_smul, vecMul_one, Pi.smul_apply,
      smul_eq_mul, ← Finset.mul_sum, hsumP] at h
    exact h
  have hu : ∑ i : V, u i = β := by
    rw [← mul_add, hsum_uw, mul_one] at hsum1
    exact hsum1.symm
  exact ⟨hu, by linarith⟩

/-- Uniqueness characterization of the biplex eigenvector: $x$ satisfies
`IsBiplexEigenvector P β v x` if and only if
$x = \mathrm{Sum.elim}\,(\mathrm{biplexUpperVec}\,P\,\beta\,v)\,
(\mathrm{biplexLowerVec}\,P\,\beta\,v)$. -/
theorem isBiplexEigenvector_iff [DecidableEq V] {P : Matrix V V ℝ} (hP : P ∈ rowStochastic ℝ V)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1) {v : V → ℝ} (hv : IsPosProbVec v)
    (x : V ⊕ V → ℝ) :
    IsBiplexEigenvector P β v x ↔
      x = Sum.elim (biplexUpperVec P β v) (biplexLowerVec P β v) := by
  constructor
  · rintro ⟨hx_pos, heig⟩
    have ⟨_, hsum_w⟩ :=
      sum_left_and_right_of_vecMul_biplexMatrix hP hx_pos.sum_eq_one heig
    let u : V → ℝ := fun i ↦ x (Sum.inl i)
    let w : V → ℝ := fun i ↦ x (Sum.inr i)
    have hx_eq : x = Sum.elim u w := by
      ext (i | i) <;> rfl
    rw [hx_eq, vecMul_biplexMatrix_sumElim] at heig
    have h1 : u ᵥ* (β • P) + w ᵥ* (β • (1 : Matrix V V ℝ)) = u := by
      ext j
      simpa [Sum.elim_inl] using congr_fun heig (Sum.inl j)
    have h2 :
        u ᵥ* ((1 - β) • (1 : Matrix V V ℝ)) + w ᵥ* ((1 - β) • vecMulVec (1 : V → ℝ) v) = w := by
      ext j
      simpa [Sum.elim_inr] using congr_fun heig (Sum.inr j)
    have hw_eq : w = (1 - β) • u + (1 - β) ^ 2 • v := by
      have hw_vv : w ᵥ* vecMulVec (1 : V → ℝ) v = (1 - β) • v := by
        ext j
        simp only [vecMul, dotProduct, vecMulVec_apply, Pi.one_apply, one_mul, ← Finset.sum_mul,
          w, hsum_w, Pi.smul_apply, smul_eq_mul]
      rw [vecMul_smul, vecMul_one, vecMul_smul, hw_vv, smul_smul, ← sq] at h2
      exact h2.symm
    have huZ : u ᵥ* biplexZ P β = (β * (1 - β) ^ 2) • v := by
      rw [vecMul_smul, vecMul_smul, vecMul_one, hw_eq, smul_add, smul_smul, smul_smul] at h1
      ext j
      have hj := congr_fun h1 j
      simp only [biplexZ_def, biplexGamma_def, vecMul_sub, vecMul_smul, vecMul_one,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
      linarith
    have hdetZ : IsUnit (biplexZ P β).det :=
      (biplexZ P β).isUnit_iff_isUnit_det.mp (isUnit_biplexZ hP hβ_pos hβ_lt)
    have hu_eq : u = biplexUpperVec P β v := by
      have hmul := congr_arg (· ᵥ* (biplexZ P β)⁻¹) huZ
      rw [vecMul_vecMul, mul_nonsing_inv _ hdetZ, vecMul_one, smul_vecMul,
        ← biplexUpperVec_def] at hmul
      exact hmul
    have hd_eq : w = biplexLowerVec P β v := by
      rw [hw_eq, hu_eq, biplexLowerVec_eq_smul_biplexUpperVec_add hP hβ_pos hβ_lt v]
    rw [hx_eq, hu_eq, hd_eq]
  · rintro rfl
    exact ⟨isPosProbVec_sumElim_biplexUpperVec_biplexLowerVec hP hβ_pos hβ_lt hv,
      sumElim_biplexUpperVec_biplexLowerVec_vecMul_biplexMatrix hP hβ_pos hβ_lt hv.sum_eq_one⟩

/-- Existence and uniqueness of the normalized positive left eigenvector of $M_{\mathrm{BPR}}$. -/
theorem existsUnique_isBiplexEigenvector [DecidableEq V] {P : Matrix V V ℝ}
    (hP : P ∈ rowStochastic ℝ V) {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1)
    {v : V → ℝ} (hv : IsPosProbVec v) :
    ∃! x : V ⊕ V → ℝ, IsBiplexEigenvector P β v x :=
  ⟨Sum.elim (biplexUpperVec P β v) (biplexLowerVec P β v),
    (isBiplexEigenvector_iff hP hβ_pos hβ_lt hv _).mpr rfl,
    fun x hx ↦ (isBiplexEigenvector_iff hP hβ_pos hβ_lt hv x).mp hx⟩

/-- Specification of the biplex PageRank vector $\pi_{\mathrm{BPR}} = \pi_u + \pi_d$ via the
normalized positive left eigenvector $[\pi_u^T, \pi_d^T]$ of $M_{\mathrm{BPR}}$. -/
def IsBiplexPageRankVec [DecidableEq V] (P : Matrix V V ℝ) (β : ℝ) (v π : V → ℝ) : Prop :=
  ∃ x : V ⊕ V → ℝ, IsBiplexEigenvector P β v x ∧ π = fun i ↦ x (Sum.inl i) + x (Sum.inr i)

/-- Definitional unfolding of `IsBiplexPageRankVec`. -/
theorem isBiplexPageRankVec_def [DecidableEq V] (P : Matrix V V ℝ) (β : ℝ) (v π : V → ℝ) :
    IsBiplexPageRankVec P β v π ↔
      ∃ x : V ⊕ V → ℝ, IsBiplexEigenvector P β v x ∧
        π = fun i ↦ x (Sum.inl i) + x (Sum.inr i) :=
  Iff.rfl

/-- A vector $\pi$ satisfies `IsBiplexPageRankVec P β v π` if and only if
$\pi = \mathrm{biplexPageRankVec}\, P\, \beta\, v$. -/
theorem isBiplexPageRankVec_iff_eq_biplexPageRankVec [DecidableEq V] {P : Matrix V V ℝ}
    (hP : P ∈ rowStochastic ℝ V) {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1)
    {v : V → ℝ} (hv : IsPosProbVec v) (π : V → ℝ) :
    IsBiplexPageRankVec P β v π ↔ π = biplexPageRankVec P β v := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [(isBiplexEigenvector_iff hP hβ_pos hβ_lt hv x).mp hx]
    rfl
  · rintro rfl
    exact ⟨Sum.elim (biplexUpperVec P β v) (biplexLowerVec P β v),
      (isBiplexEigenvector_iff hP hβ_pos hβ_lt hv _).mpr rfl, rfl⟩

/-- Existence and uniqueness of the biplex PageRank vector $\pi_{\mathrm{BPR}}(P, \beta, v)$. -/
theorem existsUnique_isBiplexPageRankVec [DecidableEq V] {P : Matrix V V ℝ}
    (hP : P ∈ rowStochastic ℝ V) {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1)
    {v : V → ℝ} (hv : IsPosProbVec v) :
    ∃! π : V → ℝ, IsBiplexPageRankVec P β v π :=
  ⟨biplexPageRankVec P β v,
    (isBiplexPageRankVec_iff_eq_biplexPageRankVec hP hβ_pos hβ_lt hv _).mpr rfl,
    fun π hπ ↦ (isBiplexPageRankVec_iff_eq_biplexPageRankVec hP hβ_pos hβ_lt hv π).mp hπ⟩

/-- For $P \in \mathrm{rowStochastic}(\mathbb{R}, V)$, $\beta \in (0, 1)$, and a strictly positive
probability vector $v \in \Delta_n$, the biplex PageRank vector $\pi_{\mathrm{BPR}}(P, \beta, v)$
is a strictly positive probability vector. -/
theorem isPosProbVec_biplexPageRankVec [DecidableEq V] {P : Matrix V V ℝ}
    (hP : P ∈ rowStochastic ℝ V) {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1)
    {v : V → ℝ} (hv : IsPosProbVec v) :
    IsPosProbVec (biplexPageRankVec P β v) := by
  have hu_pos := isPosVec_biplexUpperVec hP hβ_pos hβ_lt hv
  have hd_pos := isPosVec_biplexLowerVec hP hβ_pos hβ_lt hv
  refine ⟨fun j ↦ add_pos (hu_pos j) (hd_pos j), ?_⟩
  simp only [biplexPageRankVec_def, Pi.add_apply, Finset.sum_add_distrib,
    sum_biplexUpperVec_eq hP hβ_pos hβ_lt hv.sum_eq_one,
    sum_biplexLowerVec_eq hP hβ_pos hβ_lt hv.sum_eq_one, add_sub_cancel]

/-- For $P \in \mathrm{rowStochastic}(\mathbb{R}, V)$, $\beta \in (0, 1)$, and a probability vector
$v$, `biplexPageRankVec P β v` is a probability vector. -/
theorem isProbVec_biplexPageRankVec [DecidableEq V] {P : Matrix V V ℝ}
    (hP : P ∈ rowStochastic ℝ V) {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1)
    {v : V → ℝ} (hv : IsProbVec v) :
    IsProbVec (biplexPageRankVec P β v) := by
  refine ⟨fun j ↦ ?_, ?_⟩
  · have hu_nn : 0 ≤ biplexUpperVec P β v j := by
      rw [biplexUpperVec_def, Pi.smul_apply, smul_eq_mul]
      refine mul_nonneg (mul_nonneg hβ_pos.le (sq_nonneg _)) ?_
      exact Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hv.nonneg i) (nonneg_inv_biplexZ hP hβ_pos hβ_lt i j)
    rw [biplexPageRankVec_def, biplexLowerVec_eq_smul_biplexUpperVec_add hP hβ_pos hβ_lt v]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg hu_nn
      (add_nonneg (mul_nonneg (by linarith) hu_nn) (mul_nonneg (sq_nonneg _) (hv.nonneg j)))
  · simp only [biplexPageRankVec_def, Pi.add_apply, Finset.sum_add_distrib,
      sum_biplexUpperVec_eq hP hβ_pos hβ_lt hv.sum_eq_one,
      sum_biplexLowerVec_eq hP hβ_pos hβ_lt hv.sum_eq_one, add_sub_cancel]

end BiplexPageRank

/-! ### 3. Biplex Personalization Inversion and Achievability Characterization -/

section BiplexPersonalization

variable {V : Type*} [Fintype V]

/-- The inverse personalization vector formula:
$v^T = (1 - \beta)^{-2} \pi_0^T Z (\beta I_n + Y)^{-1}$. -/
noncomputable def biplexPersonalizationVec [DecidableEq V] (P : Matrix V V ℝ) (β : ℝ)
    (π₀ : V → ℝ) : V → ℝ :=
  ((1 - β) ^ 2)⁻¹ • (π₀ ᵥ* (biplexZ P β * (β • (1 : Matrix V V ℝ) + biplexY P β)⁻¹))

/-- Definitional formula for `biplexPersonalizationVec`. -/
theorem biplexPersonalizationVec_def [DecidableEq V] (P : Matrix V V ℝ) (β : ℝ) (π₀ : V → ℝ) :
    biplexPersonalizationVec P β π₀ =
      ((1 - β) ^ 2)⁻¹ • (π₀ ᵥ* (biplexZ P β * (β • (1 : Matrix V V ℝ) + biplexY P β)⁻¹)) :=
  rfl

/-- Representation of `biplexPersonalizationVec` in terms of $\mathcal{P}$:
$v^T = (1 - \beta)^{-2} \pi_0^T (I_n - \beta \mathcal{P})$. -/
theorem biplexPersonalizationVec_eq_sub_biplexCalP [DecidableEq V] {P : Matrix V V ℝ}
    (hP : P ∈ rowStochastic ℝ V) {β : ℝ} (hβ_nn : 0 ≤ β) (π₀ : V → ℝ) :
    biplexPersonalizationVec P β π₀ =
      ((1 - β) ^ 2)⁻¹ • (π₀ ᵥ* ((1 : Matrix V V ℝ) - β • biplexCalP P β)) := by
  rw [biplexPersonalizationVec_def, biplexZ_mul_inv_add_biplexY hP hβ_nn]

/-- Coordinate evaluation of `biplexPersonalizationVec`:
$v_j = (1 - \beta)^{-2} ((\pi_0)_j - \beta (\pi_0^T \mathcal{P})_j)$. -/
@[simp, grind =]
theorem biplexPersonalizationVec_apply [DecidableEq V] {P : Matrix V V ℝ}
    (hP : P ∈ rowStochastic ℝ V) {β : ℝ} (hβ_nn : 0 ≤ β) (π₀ : V → ℝ) (j : V) :
    biplexPersonalizationVec P β π₀ j =
      ((1 - β) ^ 2)⁻¹ * (π₀ j - β * (π₀ ᵥ* biplexCalP P β) j) := by
  rw [biplexPersonalizationVec_eq_sub_biplexCalP hP hβ_nn, Pi.smul_apply, vecMul_sub,
    vecMul_one, vecMul_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]

/-- The personalization vector `biplexPersonalizationVec P β π₀` has coordinate sum equal to $1$
whenever $\sum_i (\pi_0)_i = 1$ and $\beta \ne 1$. -/
theorem sum_biplexPersonalizationVec_eq_one [DecidableEq V] {P : Matrix V V ℝ}
    (hP : P ∈ rowStochastic ℝ V) {β : ℝ} (hβ_nn : 0 ≤ β) (hβ_ne : β ≠ 1) {π₀ : V → ℝ}
    (hπ₀ : ∑ i, π₀ i = 1) :
    ∑ j, biplexPersonalizationVec P β π₀ j = 1 := by
  have hsum_calP : ∑ j, (π₀ ᵥ* biplexCalP P β) j = 2 - β := by
    have hdot : ∑ j, (π₀ ᵥ* biplexCalP P β) j = (π₀ ᵥ* biplexCalP P β) ⬝ᵥ (1 : V → ℝ) := by
      simp [dotProduct]
    rw [hdot, ← dotProduct_mulVec, biplexCalP_mulVec_one hP hβ_nn, dotProduct_smul,
      dotProduct_one, hπ₀, smul_eq_mul, mul_one]
  simp only [biplexPersonalizationVec_apply hP hβ_nn, ← Finset.mul_sum, Finset.sum_sub_distrib,
    hπ₀, hsum_calP]
  have hsq : 1 - β * (2 - β) = (1 - β) ^ 2 := by ring
  have hsq_ne : (1 - β) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hβ_ne.symm)
  rw [hsq, inv_mul_cancel₀ hsq_ne]

/-- Right-inverse identity: applying `biplexPageRankVec` to `biplexPersonalizationVec P β π₀`
recovers $\pi_0$. -/
theorem biplexPageRankVec_biplexPersonalizationVec [DecidableEq V] {P : Matrix V V ℝ}
    (hP : P ∈ rowStochastic ℝ V) {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1) (π₀ : V → ℝ) :
    biplexPageRankVec P β (biplexPersonalizationVec P β π₀) = π₀ := by
  set Z : Matrix V V ℝ := biplexZ P β
  set A : Matrix V V ℝ := β • (1 : Matrix V V ℝ) + biplexY P β
  have hdetZ : IsUnit Z.det := Z.isUnit_iff_isUnit_det.mp (isUnit_biplexZ hP hβ_pos hβ_lt)
  have hdetA : IsUnit A.det := A.isUnit_iff_isUnit_det.mp (isUnit_add_biplexY hP hβ_pos.le)
  have hsq_ne : (1 - β) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hβ_lt.ne')
  rw [biplexPageRankVec_eq_closedForm hP hβ_pos hβ_lt, biplexPersonalizationVec_def,
    smul_vecMul, smul_smul, mul_inv_cancel₀ hsq_ne, one_smul, vecMul_vecMul]
  have hmul : (Z * A⁻¹) * (A * Z⁻¹) = (1 : Matrix V V ℝ) := by
    calc
      (Z * A⁻¹) * (A * Z⁻¹) = Z * ((A⁻¹ * A) * Z⁻¹) := by simp only [Matrix.mul_assoc]
      _ = Z * Z⁻¹ := by rw [nonsing_inv_mul A hdetA, Matrix.one_mul]
      _ = 1 := mul_nonsing_inv Z hdetZ
  rw [hmul, vecMul_one]

/-- Left-inverse identity: applying `biplexPersonalizationVec` to `biplexPageRankVec P β v`
recovers $v$. -/
theorem biplexPersonalizationVec_biplexPageRankVec [DecidableEq V] {P : Matrix V V ℝ}
    (hP : P ∈ rowStochastic ℝ V) {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1) (v : V → ℝ) :
    biplexPersonalizationVec P β (biplexPageRankVec P β v) = v := by
  set Z : Matrix V V ℝ := biplexZ P β
  set A : Matrix V V ℝ := β • (1 : Matrix V V ℝ) + biplexY P β
  have hdetZ : IsUnit Z.det := Z.isUnit_iff_isUnit_det.mp (isUnit_biplexZ hP hβ_pos hβ_lt)
  have hdetA : IsUnit A.det := A.isUnit_iff_isUnit_det.mp (isUnit_add_biplexY hP hβ_pos.le)
  have hsq_ne : (1 - β) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hβ_lt.ne')
  rw [biplexPersonalizationVec_def, biplexPageRankVec_eq_closedForm hP hβ_pos hβ_lt,
    smul_vecMul, smul_smul, inv_mul_cancel₀ hsq_ne, one_smul, vecMul_vecMul]
  have hmul : (A * Z⁻¹) * (Z * A⁻¹) = (1 : Matrix V V ℝ) := by
    calc
      (A * Z⁻¹) * (Z * A⁻¹) = A * ((Z⁻¹ * Z) * A⁻¹) := by simp only [Matrix.mul_assoc]
      _ = A * A⁻¹ := by rw [nonsing_inv_mul Z hdetZ, Matrix.one_mul]
      _ = 1 := mul_nonsing_inv A hdetA
  rw [hmul, vecMul_one]

/-- Characterization of achievable biplex PageRank centralities: given
$P \in \mathrm{rowStochastic}(\mathbb{R}, V)$, $\beta \in (0, 1)$, and $\pi_0 \in \Delta_n$,
there exists a personalization vector $v \in \Delta_n$ such that
$\pi_{\mathrm{BPR}}(P, \beta, v) = \pi_0$ if and only if
$\beta (\pi_0^T \mathcal{P})_j < (\pi_0)_j$ for every node $j \in V$. -/
theorem exists_isPosProbVec_biplexPageRankVec_eq_iff [DecidableEq V] {P : Matrix V V ℝ}
    (hP : P ∈ rowStochastic ℝ V) {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1)
    {π₀ : V → ℝ} (hπ₀ : IsPosProbVec π₀) :
    (∃ v : V → ℝ, IsPosProbVec v ∧ biplexPageRankVec P β v = π₀) ↔
      ∀ j : V, β * (π₀ ᵥ* biplexCalP P β) j < π₀ j := by
  have hsq_inv_pos : 0 < ((1 - β) ^ 2)⁻¹ :=
    inv_pos.mpr (sq_pos_of_pos (sub_pos.mpr hβ_lt))
  constructor
  · rintro ⟨v, hv, rfl⟩ j
    have hv_eq : biplexPersonalizationVec P β (biplexPageRankVec P β v) = v :=
      biplexPersonalizationVec_biplexPageRankVec hP hβ_pos hβ_lt v
    have hpos : 0 < biplexPersonalizationVec P β (biplexPageRankVec P β v) j := by
      rw [hv_eq]
      exact hv.pos j
    rw [biplexPersonalizationVec_apply hP hβ_pos.le] at hpos
    exact sub_pos.mp (pos_of_mul_pos_right hpos hsq_inv_pos.le)
  · intro hcond
    refine ⟨biplexPersonalizationVec P β π₀, ?_,
      biplexPageRankVec_biplexPersonalizationVec hP hβ_pos hβ_lt π₀⟩
    rw [isPosProbVec_iff]
    refine ⟨fun j ↦ ?_,
      sum_biplexPersonalizationVec_eq_one hP hβ_pos.le hβ_lt.ne hπ₀.sum_eq_one⟩
    rw [biplexPersonalizationVec_apply hP hβ_pos.le]
    exact mul_pos hsq_inv_pos (sub_pos.mpr (hcond j))

/-- Inner-product formulation of the biplex personalization-vector existence theorem matching
$\langle \pi_0, e_j \rangle > \beta \pi_0^T \mathcal{P} e_j$. -/
theorem exists_isPosProbVec_biplexPageRankVec_eq_iff_dotProduct_single [DecidableEq V]
    {P : Matrix V V ℝ} (hP : P ∈ rowStochastic ℝ V) {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1)
    {π₀ : V → ℝ} (hπ₀ : IsPosProbVec π₀) :
    (∃ v : V → ℝ, IsPosProbVec v ∧ biplexPageRankVec P β v = π₀) ↔
      ∀ j : V, β * (π₀ ⬝ᵥ (biplexCalP P β *ᵥ Pi.single j 1)) < π₀ ⬝ᵥ Pi.single j 1 := by
  rw [exists_isPosProbVec_biplexPageRankVec_eq_iff hP hβ_pos hβ_lt hπ₀]
  refine forall_congr' fun j ↦ ?_
  rw [dotProduct_mulVec, dotProduct_single, dotProduct_single, mul_one, mul_one]

/-- Eigenvector-specification formulation of the biplex personalization-vector existence theorem
in terms of `IsBiplexPageRankVec`. -/
theorem exists_isPosProbVec_isBiplexPageRankVec_iff [DecidableEq V] {P : Matrix V V ℝ}
    (hP : P ∈ rowStochastic ℝ V) {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1)
    {π₀ : V → ℝ} (hπ₀ : IsPosProbVec π₀) :
    (∃ v : V → ℝ, IsPosProbVec v ∧ IsBiplexPageRankVec P β v π₀) ↔
      ∀ j : V, β * (π₀ ᵥ* biplexCalP P β) j < π₀ j := by
  rw [← exists_isPosProbVec_biplexPageRankVec_eq_iff hP hβ_pos hβ_lt hπ₀]
  refine exists_congr fun v ↦ and_congr_right fun hv ↦ ?_
  rw [isBiplexPageRankVec_iff_eq_biplexPageRankVec hP hβ_pos hβ_lt hv, eq_comm]

end BiplexPersonalization

end

end Papers.arxiv_2211_12929
