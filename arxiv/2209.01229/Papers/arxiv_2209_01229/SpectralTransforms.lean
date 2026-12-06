module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Casey Garner, Gilad Lerman, Shuzhong Zhang,
   "Cubic-Regularized Newton for Spectral Constrained Matrix Optimization and its Application to
   Fairness", arXiv:2209.01229 (v1), https://arxiv.org/abs/2209.01229. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01229.MatrixFunctions
public import Papers.arxiv_2209_01229.MatrixPolynomials
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Spectral Constraint Transformations and Matrix-Function Chain Rules

This module formalizes under standard Lean axioms the constrained-to-unconstrained spectral
optimization framework and the matrix-function chain rule identities on the real symmetric matrix
space $\mathcal{S}^{n \times n}$ (`Papers.arxiv_2209_01229.symmSubmodule n`):

1. **General spectral-constraint reduction engine**: the eigenvalue constraint locus
   `spectralConstraintSet n I` ($\{X \in \mathcal{S}^{n \times n} \mid \forall j,\,
   \lambda_j(X) \in I\}$), the exact surjectivity identity
   `Set.range (matrixFun g) = spectralConstraintSet n I` whenever `Set.range g = I`, and the
   equivalence between constrained global minimizers on `spectralConstraintSet n I` and
   unconstrained global minimizers of $F \circ G$ on $\mathcal{S}^{n \times n}$.
2. **All seven interval spectral transformations**: explicit definitions, nonsingularity of
   $I_n + X^2$ on $\mathcal{S}^{n \times n}$, primary matrix-function bridge identities, $C^2$
   smoothness, exact image characterizations, and individual and combined unconstrained
   reformulation theorems for $(\alpha, +\infty)$, $(-\infty, \alpha)$, $[\alpha, +\infty)$,
   $(-\infty, \alpha]$, $(\alpha, \beta]$, $[\alpha, \beta)$, and $(\alpha, \beta)$.
3. **Power-series bridge and second-order matrix-function chain rules**: convergence of finite
   symmetric matrix polynomials `symmMatPoly a d X` and infinite matrix power series
   $\sum_{i=0}^\infty a_i X^i$ to `matrixFun g X` when $\sum_{i=0}^\infty a_i x^i = g(x)$ on the
   spectrum of $X$, together with the first- and second-order directional chain rules for analytic
   and $C^2$ scalar matrix functions and their explicit spectral divided-difference expansions.

## Main declarations

- `Papers.arxiv_2209_01229.spectralConstraintSet`,
  `Papers.arxiv_2209_01229.mem_spectralConstraintSet_iff`,
  `Papers.arxiv_2209_01229.range_matrixFun_eq_spectralConstraintSet`,
  `Papers.arxiv_2209_01229.exists_unconstrained_min_matrixFun`,
  `Papers.arxiv_2209_01229.isMinOn_spectralConstraintSet_matrixFun`.
- `Papers.arxiv_2209_01229.isUnit_one_add_sq_symm`,
  `Papers.arxiv_2209_01229.inv_one_add_sq_symm_eq_matrixFun`,
  `Papers.arxiv_2209_01229.specTransform₁`, `Papers.arxiv_2209_01229.specTransform₂`,
  `Papers.arxiv_2209_01229.specTransform₃`, `Papers.arxiv_2209_01229.specTransform₄`,
  `Papers.arxiv_2209_01229.specTransform₅`, `Papers.arxiv_2209_01229.specTransform₆`,
  `Papers.arxiv_2209_01229.specTransform₇`.
- `Papers.arxiv_2209_01229.transform_problem_Ioi`,
  `Papers.arxiv_2209_01229.transform_problem_Iio`,
  `Papers.arxiv_2209_01229.transform_problem_Ici`,
  `Papers.arxiv_2209_01229.transform_problem_Iic`,
  `Papers.arxiv_2209_01229.transform_problem_Ioc`,
  `Papers.arxiv_2209_01229.transform_problem_Ico`,
  `Papers.arxiv_2209_01229.transform_problem_Ioo`,
  `Papers.arxiv_2209_01229.transform_problem`.
- `Papers.arxiv_2209_01229.hasSum_matrixFun_of_hasSum`,
  `Papers.arxiv_2209_01229.tendsto_symmMatPoly_matrixFun`,
  `Papers.arxiv_2209_01229.chain_rule_matrixFun`,
  `Papers.arxiv_2209_01229.chain_rule_matrixFun_analytic`,
  `Papers.arxiv_2209_01229.chain_rule_matrixFun_contDiff_omega`,
  `Papers.arxiv_2209_01229.symmSpecFirstDeriv`,
  `Papers.arxiv_2209_01229.symmSpecSecondDeriv`,
  `Papers.arxiv_2209_01229.chain_rule_matrixFun_spectral`,
  `Papers.arxiv_2209_01229.chain_rule_matrixFun_spectral_inner`.

## Source correspondence

Anchored to `arxiv_main.tex` (`arXiv:2209.01229v1`):

- Section 1 (Equations (1)–(2), lines 160–170) & Section 2.1 (Theorem 2, lines 226–260):
  `spectralConstraintSet`, `range_matrixFun_eq_spectralConstraintSet`,
  `exists_unconstrained_min_matrixFun`, `isMinOn_spectralConstraintSet_matrixFun`,
  `isUnit_one_add_sq_symm`, `specTransform₁`–`specTransform₇`,
  `transform_problem_Ioi`–`transform_problem_Ioo`, `transform_problem`.
- Section 3 (Theorem 4, Equations (11)–(12), lines 338–347) & Appendix B (Theorem 8,
  Equations (29)–(30), lines 929–950): `hasSum_matrixFun_of_hasSum`,
  `tendsto_symmMatPoly_matrixFun`, `chain_rule_matrixFun`, `chain_rule_matrixFun_analytic`,
  `chain_rule_matrixFun_contDiff_omega`, `chain_rule_matrixFun_spectral`,
  `chain_rule_matrixFun_spectral_inner`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ContDiff Matrix Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_2209_01229

/-! ### Private Orthogonal and Scalar Range Helpers -/

private lemma mem_orthogonalGroup_real_iff {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} :
    Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ↔ Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma orthogonal_transpose_mul_self {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Qᵀ * Q = 1 :=
  (mem_orthogonalGroup_real_iff.mp hQ).1

private lemma orthogonal_mul_transpose_self {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Q * Qᵀ = 1 :=
  (mem_orthogonalGroup_real_iff.mp hQ).2

private lemma orthogonal_conj_diagonal_pow {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (lam : Fin n → ℝ) (m : ℕ) :
    (Q * Matrix.diagonal lam * Qᵀ) ^ m = Q * Matrix.diagonal (fun j ↦ lam j ^ m) * Qᵀ := by
  induction m with
  | zero => simp [orthogonal_mul_transpose_self hQ]
  | succ m ih =>
    have hdiag : Matrix.diagonal (fun j ↦ lam j ^ m) * Matrix.diagonal lam =
        Matrix.diagonal (fun j ↦ lam j ^ (m + 1)) := by
      ext i j; by_cases hij : i = j <;> simp [hij, pow_succ]
    rw [pow_succ, ih]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Qᵀ Q, orthogonal_transpose_mul_self hQ, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal _), hdiag]

private lemma diagonal_one_add_sq_mul_inv {n : ℕ} (d : Fin n → ℝ) :
    Matrix.diagonal (fun j ↦ 1 + d j ^ 2) * Matrix.diagonal (fun j ↦ (1 + d j ^ 2)⁻¹) = 1 := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [mul_inv_cancel₀ (by positivity : 1 + d i ^ 2 ≠ 0)]
  · simp [hij]

private lemma diagonal_inv_mul_one_add_sq {n : ℕ} (d : Fin n → ℝ) :
    Matrix.diagonal (fun j ↦ (1 + d j ^ 2)⁻¹) * Matrix.diagonal (fun j ↦ 1 + d j ^ 2) = 1 := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [inv_mul_cancel₀ (by positivity : 1 + d i ^ 2 ≠ 0)]
  · simp [hij]

private lemma range_exp_add (α : ℝ) : Set.range (fun x : ℝ ↦ Real.exp x + α) = Set.Ioi α := by
  ext y; simp only [Set.mem_range, Set.mem_Ioi]; constructor
  · rintro ⟨x, rfl⟩; linarith [Real.exp_pos x]
  · intro hy; exact ⟨Real.log (y - α), by rw [Real.exp_log (sub_pos.mpr hy), sub_add_cancel]⟩

private lemma range_neg_exp_add (α : ℝ) : Set.range (fun x : ℝ ↦ -Real.exp x + α) = Set.Iio α := by
  ext y; simp only [Set.mem_range, Set.mem_Iio]; constructor
  · rintro ⟨x, rfl⟩; linarith [Real.exp_pos x]
  · intro hy; exact ⟨Real.log (α - y), by rw [Real.exp_log (sub_pos.mpr hy)]; ring⟩

private lemma range_sq_add (α : ℝ) : Set.range (fun x : ℝ ↦ x ^ 2 + α) = Set.Ici α := by
  ext y; simp only [Set.mem_range, Set.mem_Ici]; constructor
  · rintro ⟨x, rfl⟩; linarith [sq_nonneg x]
  · intro hy; exact ⟨Real.sqrt (y - α), by rw [Real.sq_sqrt (sub_nonneg.mpr hy), sub_add_cancel]⟩

private lemma range_neg_sq_add (α : ℝ) : Set.range (fun x : ℝ ↦ -x ^ 2 + α) = Set.Iic α := by
  ext y; simp only [Set.mem_range, Set.mem_Iic]; constructor
  · rintro ⟨x, rfl⟩; linarith [sq_nonneg x]
  · intro hy; exact ⟨Real.sqrt (α - y), by rw [Real.sq_sqrt (sub_nonneg.mpr hy)]; ring⟩

private lemma range_inv_one_add_sq_Ioc {α β : ℝ} (hαβ : α < β) :
    Set.range (fun x : ℝ ↦ (β - α) * (1 + x ^ 2)⁻¹ + α) = Set.Ioc α β := by
  have hba : 0 < β - α := sub_pos.mpr hαβ
  ext y; simp only [Set.mem_range, Set.mem_Ioc]; constructor
  · rintro ⟨x, rfl⟩
    have hinv_pos : 0 < (1 + x ^ 2)⁻¹ := inv_pos.mpr (by positivity)
    have hinv_le : (1 + x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg x])
    exact ⟨by linarith [mul_pos hba hinv_pos],
      by linarith [mul_le_mul_of_nonneg_left hinv_le hba.le]⟩
  · rintro ⟨hyα, hyβ⟩
    have hya : 0 < y - α := sub_pos.mpr hyα
    have hquot : 1 ≤ (β - α) / (y - α) := (one_le_div hya).mpr (by linarith)
    refine ⟨Real.sqrt ((β - α) / (y - α) - 1), ?_⟩
    rw [Real.sq_sqrt (sub_nonneg.mpr hquot),
      show 1 + ((β - α) / (y - α) - 1) = (β - α) / (y - α) by ring, inv_div]
    field_simp [hba.ne']; ring

private lemma range_inv_one_add_sq_Ico {α β : ℝ} (hαβ : α < β) :
    Set.range (fun x : ℝ ↦ (α - β) * (1 + x ^ 2)⁻¹ + β) = Set.Ico α β := by
  have hba : 0 < β - α := sub_pos.mpr hαβ
  ext y; simp only [Set.mem_range, Set.mem_Ico]; constructor
  · rintro ⟨x, rfl⟩
    have hinv_pos : 0 < (1 + x ^ 2)⁻¹ := inv_pos.mpr (by positivity)
    have hinv_le : (1 + x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg x])
    have hmul_le := mul_le_mul_of_nonneg_left hinv_le hba.le
    have hmul_pos := mul_pos hba hinv_pos
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hyα, hyβ⟩
    have hby : 0 < β - y := sub_pos.mpr hyβ
    have hquot : 1 ≤ (β - α) / (β - y) := (one_le_div hby).mpr (by linarith)
    refine ⟨Real.sqrt ((β - α) / (β - y) - 1), ?_⟩
    rw [Real.sq_sqrt (sub_nonneg.mpr hquot),
      show 1 + ((β - α) / (β - y) - 1) = (β - α) / (β - y) by ring, inv_div]
    field_simp [hba.ne']; ring

private lemma range_arctan_Ioo {α β : ℝ} (hαβ : α < β) :
    Set.range (fun x : ℝ ↦ ((β - α) / Real.pi) * Real.arctan x + (β + α) / 2) = Set.Ioo α β := by
  have hba : 0 < β - α := sub_pos.mpr hαβ
  have hpi : 0 < Real.pi := Real.pi_pos
  have hscale : 0 < (β - α) / Real.pi := div_pos hba hpi
  ext y; simp only [Set.mem_range, Set.mem_Ioo]; constructor
  · rintro ⟨x, rfl⟩
    have hlo := mul_lt_mul_of_pos_left (Real.neg_pi_div_two_lt_arctan x) hscale
    have hhi := mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two x) hscale
    have hlo_eq : ((β - α) / Real.pi) * (-(Real.pi / 2)) + (β + α) / 2 = α := by
      field_simp [hpi.ne']; ring
    have hhi_eq : ((β - α) / Real.pi) * (Real.pi / 2) + (β + α) / 2 = β := by
      field_simp [hpi.ne']; ring
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hyα, hyβ⟩
    let θ : ℝ := Real.pi * (y - (β + α) / 2) / (β - α)
    have hθ_lo : -(Real.pi / 2) < θ := by
      dsimp only [θ]; rw [lt_div_iff₀ hba]
      linarith [mul_lt_mul_of_pos_left (show -(β - α) / 2 < y - (β + α) / 2 by linarith) hpi]
    have hθ_hi : θ < Real.pi / 2 := by
      dsimp only [θ]; rw [div_lt_iff₀ hba]
      linarith [mul_lt_mul_of_pos_left (show y - (β + α) / 2 < (β - α) / 2 by linarith) hpi]
    refine ⟨Real.tan θ, ?_⟩
    rw [Real.arctan_tan hθ_lo hθ_hi]; dsimp only [θ]; field_simp [hpi.ne', hba.ne']; ring

/-! ### Spectral Constraint Sets and General Unconstrained Reduction Engine -/

/-- The spectral constraint set $\{X \in \mathcal{S}^{n \times n} \mid \forall j,\,
\lambda_j(X) \in I\}$ of real symmetric $n \times n$ matrices whose ordered eigenvalues all lie in
$I \subseteq \mathbb{R}$. -/
@[expose, nolint defsWithUnderscore]
def spectralConstraintSet (n : ℕ) (I : Set ℝ) : Set (symmSubmodule n) :=
  {X : symmSubmodule n | ∀ j : Fin n, symmEigenvalues X j ∈ I}

/-- Unfolding identity for `spectralConstraintSet`. -/
theorem spectralConstraintSet_def (n : ℕ) (I : Set ℝ) :
    spectralConstraintSet n I =
      {X : symmSubmodule n | ∀ j : Fin n, symmEigenvalues X j ∈ I} := rfl

/-- Membership characterization for `spectralConstraintSet`. -/
@[simp, grind =]
theorem mem_spectralConstraintSet_iff {n : ℕ} {I : Set ℝ} {X : symmSubmodule n} :
    X ∈ spectralConstraintSet n I ↔ ∀ j : Fin n, symmEigenvalues X j ∈ I := Iff.rfl

/-- Membership in `spectralConstraintSet n I` is equivalent to the real spectrum of $X$ being
contained in $I$. -/
theorem mem_spectralConstraintSet_iff_spectrum_subset {n : ℕ} {I : Set ℝ} {X : symmSubmodule n} :
    X ∈ spectralConstraintSet n I ↔ spectrum ℝ (X : Matrix (Fin n) (Fin n) ℝ) ⊆ I := by
  rw [mem_spectralConstraintSet_iff, forall_symmEigenvalues_mem_iff_spectrum_subset]

/-- With the unconstrained interval `Set.univ`, `spectralConstraintSet n Set.univ` is the entire
symmetric matrix space. -/
@[simp, grind =]
theorem spectralConstraintSet_univ (n : ℕ) : spectralConstraintSet n Set.univ = Set.univ := by
  ext X; simp

/-- Monotonicity of `spectralConstraintSet` in the eigenvalue constraint set $I$. -/
theorem spectralConstraintSet_mono {n : ℕ} {I₁ I₂ : Set ℝ} (h : I₁ ⊆ I₂) :
    spectralConstraintSet n I₁ ⊆ spectralConstraintSet n I₂ :=
  fun _ hX j ↦ h (hX j)

/-- Whenever $I \subseteq \mathbb{R}$ is nonempty, `spectralConstraintSet n I` is nonempty. -/
theorem spectralConstraintSet_nonempty_of_nonempty (n : ℕ) {I : Set ℝ} (hI : I.Nonempty) :
    (spectralConstraintSet n I).Nonempty := by
  obtain ⟨c, hc⟩ := hI
  exact ⟨matrixFun (fun _ ↦ c) 0, fun j ↦ symmEigenvalues_matrixFun_mem_of_forall (fun _ ↦ hc) 0 j⟩

/-- If $g : \mathbb{R} \to \mathbb{R}$ maps into $I$, then `matrixFun g` maps every symmetric
matrix into `spectralConstraintSet n I`. -/
theorem matrixFun_mem_spectralConstraintSet {n : ℕ} {g : ℝ → ℝ} {I : Set ℝ}
    (hg : ∀ x : ℝ, g x ∈ I) (U : symmSubmodule n) :
    matrixFun g U ∈ spectralConstraintSet n I :=
  fun j ↦ symmEigenvalues_matrixFun_mem_of_forall hg U j

/-- If $I \subseteq \mathrm{range}(g)$, every $X \in \mathrm{spectralConstraintSet}\, n\, I$ has a
symmetric preimage $U \in \mathcal{S}^{n \times n}$ satisfying $\mathrm{matrixFun}\, g\, U = X$. -/
theorem exists_matrixFun_eq_of_mem_spectralConstraintSet {n : ℕ} {g : ℝ → ℝ} {I : Set ℝ}
    (hg : ∀ y ∈ I, ∃ x : ℝ, g x = y) {X : symmSubmodule n}
    (hX : X ∈ spectralConstraintSet n I) :
    ∃ U : symmSubmodule n, matrixFun g U = X := by
  obtain ⟨Q, hQ, hX_diag⟩ := exists_orthogonal_conj_symmEigenvalues X
  choose u hu using fun j : Fin n ↦ hg (symmEigenvalues X j) (mem_spectralConstraintSet_iff.mp hX j)
  let U : symmSubmodule n :=
    ⟨Q * Matrix.diagonal u * Qᵀ, by
      rw [mem_symmSubmodule_iff, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]⟩
  refine ⟨U, Subtype.ext ?_⟩
  rw [matrixFun_eq_orthogonal_conj_diagonal g U hQ u rfl,
    show g ∘ u = symmEigenvalues X from funext hu, ← hX_diag]

/-- Exact spectral range identity: for any scalar map $g : \mathbb{R} \to \mathbb{R}$ and subset
$I \subseteq \mathbb{R}$ with $\mathrm{range}(g) = I$, the range of `matrixFun g` on
$\mathcal{S}^{n \times n}$ equals `spectralConstraintSet n I`. -/
theorem range_matrixFun_eq_spectralConstraintSet (n : ℕ) {g : ℝ → ℝ} {I : Set ℝ}
    (hg : Set.range g = I) :
    Set.range (matrixFun (n := n) g) = spectralConstraintSet n I := by
  ext X; simp only [Set.mem_range]; constructor
  · rintro ⟨U, rfl⟩; exact matrixFun_mem_spectralConstraintSet (fun x ↦ hg ▸ Set.mem_range_self x) U
  · exact exists_matrixFun_eq_of_mem_spectralConstraintSet (fun y hy ↦ by rwa [← hg] at hy)

/-- The range of `matrixFun g` on $\mathcal{S}^{n \times n}$ is the spectral constraint set of
`Set.range g`. -/
theorem range_matrixFun (n : ℕ) (g : ℝ → ℝ) :
    Set.range (matrixFun (n := n) g) = spectralConstraintSet n (Set.range g) :=
  range_matrixFun_eq_spectralConstraintSet n rfl

/-- Abstract constrained-to-unconstrained global minimization reduction along any map
$G : \mathcal{S}^{n \times n} \to \mathcal{S}^{n \times n}$ with range equal to
`spectralConstraintSet n I`. -/
theorem exists_isMinOn_univ_comp_of_range_eq {n : ℕ} {F : symmSubmodule n → ℝ}
    {G : symmSubmodule n → symmSubmodule n} {I : Set ℝ}
    (hrange : Set.range G = spectralConstraintSet n I) {X_star : symmSubmodule n}
    (hX_mem : X_star ∈ spectralConstraintSet n I)
    (hX_min : IsMinOn F (spectralConstraintSet n I) X_star) :
    ∃ U_star : symmSubmodule n,
      G U_star = X_star ∧ IsMinOn (F ∘ G) Set.univ U_star ∧ F X_star = F (G U_star) := by
  obtain ⟨U_star, hU_eq⟩ : X_star ∈ Set.range G := hrange.symm ▸ hX_mem
  refine ⟨U_star, hU_eq, ?_, congrArg F hU_eq.symm⟩
  rw [isMinOn_iff] at hX_min ⊢
  intro U _; simp only [Function.comp_apply, hU_eq]
  exact hX_min (G U) (hrange ▸ Set.mem_range_self U)

/-- Converse unconstrained-to-constrained global minimization reduction: any unconstrained
minimizer of $F \circ G$ on $\mathcal{S}^{n \times n}$ maps under $G$ to a global minimizer of $F$
on `spectralConstraintSet n I`. -/
theorem isMinOn_spectralConstraintSet_of_isMinOn_univ_comp {n : ℕ} {F : symmSubmodule n → ℝ}
    {G : symmSubmodule n → symmSubmodule n} {I : Set ℝ}
    (hrange : Set.range G = spectralConstraintSet n I) {U_star : symmSubmodule n}
    (hU_min : IsMinOn (F ∘ G) Set.univ U_star) :
    G U_star ∈ spectralConstraintSet n I ∧ IsMinOn F (spectralConstraintSet n I) (G U_star) := by
  refine ⟨hrange ▸ Set.mem_range_self U_star, ?_⟩
  rw [isMinOn_iff] at hU_min ⊢
  intro X hX; obtain ⟨U, rfl⟩ : X ∈ Set.range G := hrange.symm ▸ hX
  exact hU_min U (Set.mem_univ U)

/-- If $F \in C^2(\mathcal{S}^{n \times n})$ and $g \in C^2(\mathbb{R})$, then the unconstrained
composite objective $F \circ \mathrm{matrixFun}\, g$ is $C^2$ on $\mathcal{S}^{n \times n}$. -/
theorem contDiff_two_comp_matrixFun {n : ℕ} {F : symmSubmodule n → ℝ} {g : ℝ → ℝ}
    (hF : ContDiff ℝ 2 F) (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 2 (F ∘ matrixFun (n := n) g) :=
  hF.comp (contDiff_two_matrixFun hg)

/-- General constrained-to-unconstrained minimization theorem via primary matrix functions: if
$F \in C^2(\mathcal{S}^{n \times n})$, $g \in C^2(\mathbb{R})$ satisfies $\mathrm{range}(g) = I$,
and $X^* \in \mathrm{spectralConstraintSet}\, n\, I$ minimizes $F$ over
`spectralConstraintSet n I`, then $F \circ \mathrm{matrixFun}\, g$ is $C^2$ and admits an
unconstrained global minimizer $U^* \in \mathcal{S}^{n \times n}$ with
$\mathrm{matrixFun}\, g\, U^* = X^*$ and $F(X^*) = F(\mathrm{matrixFun}\, g\, U^*)$. -/
theorem exists_unconstrained_min_matrixFun {n : ℕ} {F : symmSubmodule n → ℝ}
    (hF : ContDiff ℝ 2 F) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {I : Set ℝ}
    (hrange : Set.range g = I) {X_star : symmSubmodule n}
    (hX_mem : X_star ∈ spectralConstraintSet n I)
    (hX_min : IsMinOn F (spectralConstraintSet n I) X_star) :
    ContDiff ℝ 2 (F ∘ matrixFun (n := n) g) ∧
      ∃ U_star : symmSubmodule n,
        matrixFun g U_star = X_star ∧
        IsMinOn (F ∘ matrixFun g) Set.univ U_star ∧
        F X_star = F (matrixFun g U_star) :=
  ⟨contDiff_two_comp_matrixFun hF hg,
    exists_isMinOn_univ_comp_of_range_eq (range_matrixFun_eq_spectralConstraintSet n hrange)
      hX_mem hX_min⟩

/-- Converse minimization theorem for `matrixFun g`: if $\mathrm{range}(g) = I$ and $U^*$
minimizes $F \circ \mathrm{matrixFun}\, g$ on $\mathcal{S}^{n \times n}$, then
$\mathrm{matrixFun}\, g\, U^*$ belongs to `spectralConstraintSet n I` and minimizes $F$ over
`spectralConstraintSet n I`. -/
theorem isMinOn_spectralConstraintSet_matrixFun {n : ℕ} {F : symmSubmodule n → ℝ}
    {g : ℝ → ℝ} {I : Set ℝ} (hrange : Set.range g = I) {U_star : symmSubmodule n}
    (hU_min : IsMinOn (F ∘ matrixFun g) Set.univ U_star) :
    matrixFun g U_star ∈ spectralConstraintSet n I ∧
      IsMinOn F (spectralConstraintSet n I) (matrixFun g U_star) :=
  isMinOn_spectralConstraintSet_of_isMinOn_univ_comp
    (range_matrixFun_eq_spectralConstraintSet n hrange) hU_min

/-! ### Nonsingularity of $I + X^2$ and the Seven Spectral Matrix Transformations -/

/-- Functional-calculus representation of $I_n + X^2$ on $\mathcal{S}^{n \times n}$. -/
theorem one_add_sq_symm_eq_matrixFun {n : ℕ} (X : symmSubmodule n) :
    1 + (X : Matrix (Fin n) (Fin n) ℝ) ^ 2 =
      (matrixFun (fun x ↦ 1 + x ^ 2) X : Matrix (Fin n) (Fin n) ℝ) := by
  rw [matrixFun_add, Submodule.coe_add, matrixFun_const, one_smul, matrixFun_pow]

private lemma mul_matrixFun_inv_one_add_sq {n : ℕ} (X : symmSubmodule n) :
    (1 + (X : Matrix (Fin n) (Fin n) ℝ) ^ 2) *
        (matrixFun (fun x ↦ (1 + x ^ 2)⁻¹) X : Matrix (Fin n) (Fin n) ℝ) = 1 ∧
      (matrixFun (fun x ↦ (1 + x ^ 2)⁻¹) X : Matrix (Fin n) (Fin n) ℝ) *
        (1 + (X : Matrix (Fin n) (Fin n) ℝ) ^ 2) = 1 := by
  obtain ⟨Q, hQ, hX⟩ := exists_orthogonal_conj_symmEigenvalues X
  rw [one_add_sq_symm_eq_matrixFun,
    matrixFun_eq_orthogonal_conj_diagonal (fun x ↦ 1 + x ^ 2) X hQ (symmEigenvalues X) hX,
    matrixFun_eq_orthogonal_conj_diagonal (fun x ↦ (1 + x ^ 2)⁻¹) X hQ (symmEigenvalues X) hX]
  constructor
  · change (Q * Matrix.diagonal (fun j ↦ 1 + symmEigenvalues X j ^ 2) * Qᵀ) *
        (Q * Matrix.diagonal (fun j ↦ (1 + symmEigenvalues X j ^ 2)⁻¹) * Qᵀ) = 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Qᵀ Q, orthogonal_transpose_mul_self hQ, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal _), diagonal_one_add_sq_mul_inv, Matrix.one_mul,
      orthogonal_mul_transpose_self hQ]
  · change (Q * Matrix.diagonal (fun j ↦ (1 + symmEigenvalues X j ^ 2)⁻¹) * Qᵀ) *
        (Q * Matrix.diagonal (fun j ↦ 1 + symmEigenvalues X j ^ 2) * Qᵀ) = 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Qᵀ Q, orthogonal_transpose_mul_self hQ, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal _), diagonal_inv_mul_one_add_sq, Matrix.one_mul,
      orthogonal_mul_transpose_self hQ]

/-- Every symmetric matrix $X \in \mathcal{S}^{n \times n}$ satisfies that $I_n + X^2$ is an
invertible unit in the matrix ring $M_n(\mathbb{R})$. -/
theorem isUnit_one_add_sq_symm {n : ℕ} (X : symmSubmodule n) :
    IsUnit (1 + (X : Matrix (Fin n) (Fin n) ℝ) ^ 2) :=
  ⟨⟨1 + (X : Matrix (Fin n) (Fin n) ℝ) ^ 2,
    (matrixFun (fun x ↦ (1 + x ^ 2)⁻¹) X : Matrix (Fin n) (Fin n) ℝ),
    (mul_matrixFun_inv_one_add_sq X).1, (mul_matrixFun_inv_one_add_sq X).2⟩, rfl⟩

/-- The determinant of $I_n + X^2$ is a unit for every $X \in \mathcal{S}^{n \times n}$. -/
theorem isUnit_det_one_add_sq_symm {n : ℕ} (X : symmSubmodule n) :
    IsUnit (1 + (X : Matrix (Fin n) (Fin n) ℝ) ^ 2).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_sq_symm X)

/-- Right-inverse identity $(I_n + X^2)(I_n + X^2)^{-1} = I_n$ on $\mathcal{S}^{n \times n}$. -/
theorem mul_inv_one_add_sq_symm {n : ℕ} (X : symmSubmodule n) :
    (1 + (X : Matrix (Fin n) (Fin n) ℝ) ^ 2) *
      (1 + (X : Matrix (Fin n) (Fin n) ℝ) ^ 2)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_det_one_add_sq_symm X)

/-- Left-inverse identity $(I_n + X^2)^{-1}(I_n + X^2) = I_n$ on $\mathcal{S}^{n \times n}$. -/
theorem inv_one_add_sq_symm_mul {n : ℕ} (X : symmSubmodule n) :
    (1 + (X : Matrix (Fin n) (Fin n) ℝ) ^ 2)⁻¹ *
      (1 + (X : Matrix (Fin n) (Fin n) ℝ) ^ 2) = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_det_one_add_sq_symm X)

/-- The nonsingular matrix inverse $(I_n + X^2)^{-1}$ coincides with the primary spectral matrix
function `matrixFun (fun x ↦ (1 + x ^ 2)⁻¹) X`. -/
theorem inv_one_add_sq_symm_eq_matrixFun {n : ℕ} (X : symmSubmodule n) :
    (1 + (X : Matrix (Fin n) (Fin n) ℝ) ^ 2)⁻¹ =
      (matrixFun (fun x ↦ (1 + x ^ 2)⁻¹) X : Matrix (Fin n) (Fin n) ℝ) := by
  calc
    (1 + (X : Matrix (Fin n) (Fin n) ℝ) ^ 2)⁻¹ =
        (1 + (X : Matrix (Fin n) (Fin n) ℝ) ^ 2)⁻¹ *
          ((1 + (X : Matrix (Fin n) (Fin n) ℝ) ^ 2) *
            (matrixFun (fun x ↦ (1 + x ^ 2)⁻¹) X : Matrix (Fin n) (Fin n) ℝ)) := by
      rw [(mul_matrixFun_inv_one_add_sq X).1, Matrix.mul_one]
    _ = ((1 + (X : Matrix (Fin n) (Fin n) ℝ) ^ 2)⁻¹ *
          (1 + (X : Matrix (Fin n) (Fin n) ℝ) ^ 2)) *
          (matrixFun (fun x ↦ (1 + x ^ 2)⁻¹) X : Matrix (Fin n) (Fin n) ℝ) := by
      rw [Matrix.mul_assoc]
    _ = (matrixFun (fun x ↦ (1 + x ^ 2)⁻¹) X : Matrix (Fin n) (Fin n) ℝ) := by
      rw [inv_one_add_sq_symm_mul X, Matrix.one_mul]

/-- Spectral matrix transformation $G_1(X) = e^X + \alpha I_n$ mapping $\mathcal{S}^{n \times n}$
onto matrices with eigenvalues strictly greater than $\alpha$ (`Set.Ioi α`). -/
@[expose, nolint defsWithUnderscore]
def specTransform₁ {n : ℕ} (α : ℝ) (X : symmSubmodule n) : symmSubmodule n :=
  ⟨NormedSpace.exp (X : Matrix (Fin n) (Fin n) ℝ) + α • (1 : Matrix (Fin n) (Fin n) ℝ), by
    have hexp : NormedSpace.exp (X : Matrix (Fin n) (Fin n) ℝ) ∈ symmSubmodule n :=
      matrixFun_exp X ▸ (matrixFun Real.exp X).2
    exact Submodule.add_mem _ hexp
      (Submodule.smul_mem _ α (mem_symmSubmodule_iff.mpr Matrix.isSymm_one))⟩

/-- Unfolding identity for `specTransform₁`. -/
theorem specTransform₁_def {n : ℕ} (α : ℝ) (X : symmSubmodule n) :
    (specTransform₁ α X : Matrix (Fin n) (Fin n) ℝ) =
      NormedSpace.exp (X : Matrix (Fin n) (Fin n) ℝ) + α • 1 := rfl

/-- Ambient matrix coercion of `specTransform₁`. -/
@[simp, grind =]
theorem coe_specTransform₁ {n : ℕ} (α : ℝ) (X : symmSubmodule n) :
    (specTransform₁ α X : Matrix (Fin n) (Fin n) ℝ) =
      NormedSpace.exp (X : Matrix (Fin n) (Fin n) ℝ) + α • 1 := rfl

/-- `specTransform₁ α` agrees with the primary matrix function
`matrixFun (fun x ↦ Real.exp x + α)`. -/
theorem specTransform₁_eq_matrixFun {n : ℕ} (α : ℝ) (X : symmSubmodule n) :
    specTransform₁ α X = matrixFun (fun x ↦ Real.exp x + α) X := by
  apply Subtype.ext
  rw [coe_specTransform₁, matrixFun_add, Submodule.coe_add, matrixFun_exp, matrixFun_const]

/-- `specTransform₁ α` is $C^2$ on $\mathcal{S}^{n \times n}$. -/
theorem contDiff_two_specTransform₁ {n : ℕ} (α : ℝ) :
    ContDiff ℝ 2 (specTransform₁ (n := n) α) := by
  rw [show specTransform₁ (n := n) α = matrixFun (fun x ↦ Real.exp x + α) from
    funext (specTransform₁_eq_matrixFun α)]
  exact contDiff_two_matrixFun (Real.contDiff_exp.add contDiff_const)

/-- The range of `specTransform₁ α` equals `spectralConstraintSet n (Set.Ioi α)`. -/
theorem range_specTransform₁ (n : ℕ) (α : ℝ) :
    Set.range (specTransform₁ (n := n) α) = spectralConstraintSet n (Set.Ioi α) := by
  rw [show specTransform₁ (n := n) α = matrixFun (fun x ↦ Real.exp x + α) from
    funext (specTransform₁_eq_matrixFun α)]
  exact range_matrixFun_eq_spectralConstraintSet n (range_exp_add α)

/-- Every image `specTransform₁ α X` belongs to `spectralConstraintSet n (Set.Ioi α)`. -/
theorem specTransform₁_mem_spectralConstraintSet {n : ℕ} (α : ℝ) (X : symmSubmodule n) :
    specTransform₁ α X ∈ spectralConstraintSet n (Set.Ioi α) :=
  range_specTransform₁ n α ▸ Set.mem_range_self X

/-- Spectral matrix transformation $G_2(X) = -e^X + \alpha I_n$ mapping $\mathcal{S}^{n \times n}$
onto matrices with eigenvalues strictly less than $\alpha$ (`Set.Iio α`). -/
@[expose, nolint defsWithUnderscore]
def specTransform₂ {n : ℕ} (α : ℝ) (X : symmSubmodule n) : symmSubmodule n :=
  ⟨-NormedSpace.exp (X : Matrix (Fin n) (Fin n) ℝ) + α • (1 : Matrix (Fin n) (Fin n) ℝ), by
    have hexp : NormedSpace.exp (X : Matrix (Fin n) (Fin n) ℝ) ∈ symmSubmodule n :=
      matrixFun_exp X ▸ (matrixFun Real.exp X).2
    exact Submodule.add_mem _ (Submodule.neg_mem _ hexp)
      (Submodule.smul_mem _ α (mem_symmSubmodule_iff.mpr Matrix.isSymm_one))⟩

/-- Unfolding identity for `specTransform₂`. -/
theorem specTransform₂_def {n : ℕ} (α : ℝ) (X : symmSubmodule n) :
    (specTransform₂ α X : Matrix (Fin n) (Fin n) ℝ) =
      -NormedSpace.exp (X : Matrix (Fin n) (Fin n) ℝ) + α • 1 := rfl

/-- Ambient matrix coercion of `specTransform₂`. -/
@[simp, grind =]
theorem coe_specTransform₂ {n : ℕ} (α : ℝ) (X : symmSubmodule n) :
    (specTransform₂ α X : Matrix (Fin n) (Fin n) ℝ) =
      -NormedSpace.exp (X : Matrix (Fin n) (Fin n) ℝ) + α • 1 := rfl

/-- `specTransform₂ α` agrees with the primary matrix function
`matrixFun (fun x ↦ -Real.exp x + α)`. -/
theorem specTransform₂_eq_matrixFun {n : ℕ} (α : ℝ) (X : symmSubmodule n) :
    specTransform₂ α X = matrixFun (fun x ↦ -Real.exp x + α) X := by
  apply Subtype.ext
  have hfun : (fun x : ℝ ↦ -Real.exp x + α) = (fun x : ℝ ↦ (-1 : ℝ) * Real.exp x + α) := by
    ext x; ring
  rw [coe_specTransform₂, hfun, matrixFun_add, Submodule.coe_add, matrixFun_smul,
    Submodule.coe_smul, matrixFun_exp, matrixFun_const, neg_one_smul]

/-- `specTransform₂ α` is $C^2$ on $\mathcal{S}^{n \times n}$. -/
theorem contDiff_two_specTransform₂ {n : ℕ} (α : ℝ) :
    ContDiff ℝ 2 (specTransform₂ (n := n) α) := by
  rw [show specTransform₂ (n := n) α = matrixFun (fun x ↦ -Real.exp x + α) from
    funext (specTransform₂_eq_matrixFun α)]
  exact contDiff_two_matrixFun (Real.contDiff_exp.neg.add contDiff_const)

/-- The range of `specTransform₂ α` equals `spectralConstraintSet n (Set.Iio α)`. -/
theorem range_specTransform₂ (n : ℕ) (α : ℝ) :
    Set.range (specTransform₂ (n := n) α) = spectralConstraintSet n (Set.Iio α) := by
  rw [show specTransform₂ (n := n) α = matrixFun (fun x ↦ -Real.exp x + α) from
    funext (specTransform₂_eq_matrixFun α)]
  exact range_matrixFun_eq_spectralConstraintSet n (range_neg_exp_add α)

/-- Every image `specTransform₂ α X` belongs to `spectralConstraintSet n (Set.Iio α)`. -/
theorem specTransform₂_mem_spectralConstraintSet {n : ℕ} (α : ℝ) (X : symmSubmodule n) :
    specTransform₂ α X ∈ spectralConstraintSet n (Set.Iio α) :=
  range_specTransform₂ n α ▸ Set.mem_range_self X

/-- Spectral matrix transformation $G_3(X) = X^2 + \alpha I_n$ mapping $\mathcal{S}^{n \times n}$
onto matrices with eigenvalues in $[\alpha, +\infty)$ (`Set.Ici α`). -/
@[expose, nolint defsWithUnderscore]
def specTransform₃ {n : ℕ} (α : ℝ) (X : symmSubmodule n) : symmSubmodule n :=
  ⟨(X : Matrix (Fin n) (Fin n) ℝ) ^ 2 + α • (1 : Matrix (Fin n) (Fin n) ℝ), by
    have hsq : (X : Matrix (Fin n) (Fin n) ℝ) ^ 2 ∈ symmSubmodule n := by
      rw [mem_symmSubmodule_iff, Matrix.IsSymm, Matrix.transpose_pow,
        (mem_symmSubmodule_iff.mp X.2).eq]
    exact Submodule.add_mem _ hsq
      (Submodule.smul_mem _ α (mem_symmSubmodule_iff.mpr Matrix.isSymm_one))⟩

/-- Unfolding identity for `specTransform₃`. -/
theorem specTransform₃_def {n : ℕ} (α : ℝ) (X : symmSubmodule n) :
    (specTransform₃ α X : Matrix (Fin n) (Fin n) ℝ) =
      (X : Matrix (Fin n) (Fin n) ℝ) ^ 2 + α • 1 := rfl

/-- Ambient matrix coercion of `specTransform₃`. -/
@[simp, grind =]
theorem coe_specTransform₃ {n : ℕ} (α : ℝ) (X : symmSubmodule n) :
    (specTransform₃ α X : Matrix (Fin n) (Fin n) ℝ) =
      (X : Matrix (Fin n) (Fin n) ℝ) ^ 2 + α • 1 := rfl

/-- `specTransform₃ α` agrees with the primary matrix function `matrixFun (fun x ↦ x ^ 2 + α)`. -/
theorem specTransform₃_eq_matrixFun {n : ℕ} (α : ℝ) (X : symmSubmodule n) :
    specTransform₃ α X = matrixFun (fun x ↦ x ^ 2 + α) X := by
  apply Subtype.ext
  rw [coe_specTransform₃, matrixFun_add, Submodule.coe_add, matrixFun_pow, matrixFun_const]

/-- `specTransform₃ α` also coincides with the quadratic symmetric matrix polynomial
$G(X) = \alpha I_n + 0 X + 1 X^2$. -/
theorem specTransform₃_eq_symmMatPoly {n : ℕ} (α : ℝ) (X : symmSubmodule n) :
    specTransform₃ α X =
      symmMatPoly (fun i ↦ if i = 0 then α else if i = 2 then 1 else 0) 2 X := by
  apply Subtype.ext; rw [coe_specTransform₃, coe_symmMatPoly, matPoly_two]; simp [add_comm]

/-- `specTransform₃ α` is $C^2$ on $\mathcal{S}^{n \times n}$. -/
theorem contDiff_two_specTransform₃ {n : ℕ} (α : ℝ) :
    ContDiff ℝ 2 (specTransform₃ (n := n) α) := by
  rw [show specTransform₃ (n := n) α = matrixFun (fun x ↦ x ^ 2 + α) from
    funext (specTransform₃_eq_matrixFun α)]
  exact contDiff_two_matrixFun ((contDiff_id.pow 2).add contDiff_const)

/-- The range of `specTransform₃ α` equals `spectralConstraintSet n (Set.Ici α)`. -/
theorem range_specTransform₃ (n : ℕ) (α : ℝ) :
    Set.range (specTransform₃ (n := n) α) = spectralConstraintSet n (Set.Ici α) := by
  rw [show specTransform₃ (n := n) α = matrixFun (fun x ↦ x ^ 2 + α) from
    funext (specTransform₃_eq_matrixFun α)]
  exact range_matrixFun_eq_spectralConstraintSet n (range_sq_add α)

/-- Every image `specTransform₃ α X` belongs to `spectralConstraintSet n (Set.Ici α)`. -/
theorem specTransform₃_mem_spectralConstraintSet {n : ℕ} (α : ℝ) (X : symmSubmodule n) :
    specTransform₃ α X ∈ spectralConstraintSet n (Set.Ici α) :=
  range_specTransform₃ n α ▸ Set.mem_range_self X

/-- Explicit first directional derivative $DG_3(X)[H] = X H + H X$ for `specTransform₃ α`. -/
theorem matDirDeriv_specTransform₃ {n : ℕ} (α : ℝ) (X H : symmSubmodule n) :
    ((matDirDeriv (specTransform₃ α) X H : symmSubmodule n) : Matrix (Fin n) (Fin n) ℝ) =
      (X : Matrix (Fin n) (Fin n) ℝ) * (H : Matrix (Fin n) (Fin n) ℝ) +
        (H : Matrix (Fin n) (Fin n) ℝ) * (X : Matrix (Fin n) (Fin n) ℝ) := by
  rw [show specTransform₃ (n := n) α =
    symmMatPoly (fun i ↦ if i = 0 then α else if i = 2 then 1 else 0) 2 from
    funext (specTransform₃_eq_symmMatPoly α), coe_matDirDeriv_symmMatPoly, matDirDeriv_matPoly_two]
  simp

/-- Explicit second directional derivative $\frac{1}{2} D^2 G_3(X)[H, H] = H^2$ for
`specTransform₃ α`. -/
theorem vecDirDeriv2_specTransform₃ {n : ℕ} (α : ℝ) (X H : symmSubmodule n) :
    (((1 / 2 : ℝ) • vecDirDeriv2 (specTransform₃ α) X H : symmSubmodule n) :
        Matrix (Fin n) (Fin n) ℝ) =
      (H : Matrix (Fin n) (Fin n) ℝ) ^ 2 := by
  rw [show specTransform₃ (n := n) α =
    symmMatPoly (fun i ↦ if i = 0 then α else if i = 2 then 1 else 0) 2 from
    funext (specTransform₃_eq_symmMatPoly α), Submodule.coe_smul, coe_vecDirDeriv2_symmMatPoly,
    vecDirDeriv2_matPoly_two]
  simp

/-- Spectral matrix transformation $G_4(X) = -X^2 + \alpha I_n$ mapping $\mathcal{S}^{n \times n}$
onto matrices with eigenvalues in $(-\infty, \alpha]$ (`Set.Iic α`). -/
@[expose, nolint defsWithUnderscore]
def specTransform₄ {n : ℕ} (α : ℝ) (X : symmSubmodule n) : symmSubmodule n :=
  ⟨-(X : Matrix (Fin n) (Fin n) ℝ) ^ 2 + α • (1 : Matrix (Fin n) (Fin n) ℝ), by
    have hsq : (X : Matrix (Fin n) (Fin n) ℝ) ^ 2 ∈ symmSubmodule n := by
      rw [mem_symmSubmodule_iff, Matrix.IsSymm, Matrix.transpose_pow,
        (mem_symmSubmodule_iff.mp X.2).eq]
    exact Submodule.add_mem _ (Submodule.neg_mem _ hsq)
      (Submodule.smul_mem _ α (mem_symmSubmodule_iff.mpr Matrix.isSymm_one))⟩

/-- Unfolding identity for `specTransform₄`. -/
theorem specTransform₄_def {n : ℕ} (α : ℝ) (X : symmSubmodule n) :
    (specTransform₄ α X : Matrix (Fin n) (Fin n) ℝ) =
      -(X : Matrix (Fin n) (Fin n) ℝ) ^ 2 + α • 1 := rfl

/-- Ambient matrix coercion of `specTransform₄`. -/
@[simp, grind =]
theorem coe_specTransform₄ {n : ℕ} (α : ℝ) (X : symmSubmodule n) :
    (specTransform₄ α X : Matrix (Fin n) (Fin n) ℝ) =
      -(X : Matrix (Fin n) (Fin n) ℝ) ^ 2 + α • 1 := rfl

/-- `specTransform₄ α` agrees with the primary matrix function `matrixFun (fun x ↦ -x ^ 2 + α)`. -/
theorem specTransform₄_eq_matrixFun {n : ℕ} (α : ℝ) (X : symmSubmodule n) :
    specTransform₄ α X = matrixFun (fun x ↦ -x ^ 2 + α) X := by
  apply Subtype.ext
  have hfun : (fun x : ℝ ↦ -x ^ 2 + α) = (fun x : ℝ ↦ (-1 : ℝ) * x ^ 2 + α) := by ext x; ring
  rw [coe_specTransform₄, hfun, matrixFun_add, Submodule.coe_add, matrixFun_smul,
    Submodule.coe_smul, matrixFun_pow, matrixFun_const, neg_one_smul]

/-- `specTransform₄ α` is $C^2$ on $\mathcal{S}^{n \times n}$. -/
theorem contDiff_two_specTransform₄ {n : ℕ} (α : ℝ) :
    ContDiff ℝ 2 (specTransform₄ (n := n) α) := by
  rw [show specTransform₄ (n := n) α = matrixFun (fun x ↦ -x ^ 2 + α) from
    funext (specTransform₄_eq_matrixFun α)]
  exact contDiff_two_matrixFun ((contDiff_id.pow 2).neg.add contDiff_const)

/-- The range of `specTransform₄ α` equals `spectralConstraintSet n (Set.Iic α)`. -/
theorem range_specTransform₄ (n : ℕ) (α : ℝ) :
    Set.range (specTransform₄ (n := n) α) = spectralConstraintSet n (Set.Iic α) := by
  rw [show specTransform₄ (n := n) α = matrixFun (fun x ↦ -x ^ 2 + α) from
    funext (specTransform₄_eq_matrixFun α)]
  exact range_matrixFun_eq_spectralConstraintSet n (range_neg_sq_add α)

/-- Every image `specTransform₄ α X` belongs to `spectralConstraintSet n (Set.Iic α)`. -/
theorem specTransform₄_mem_spectralConstraintSet {n : ℕ} (α : ℝ) (X : symmSubmodule n) :
    specTransform₄ α X ∈ spectralConstraintSet n (Set.Iic α) :=
  range_specTransform₄ n α ▸ Set.mem_range_self X

/-- Spectral matrix transformation $G_5(X) = (\beta - \alpha)(I_n + X^2)^{-1} + \alpha I_n$ mapping
$\mathcal{S}^{n \times n}$ onto matrices with eigenvalues in $(\alpha, \beta]$ (`Set.Ioc α β`) when
$\alpha < \beta$. -/
@[expose, nolint defsWithUnderscore]
def specTransform₅ {n : ℕ} (α β : ℝ) (X : symmSubmodule n) : symmSubmodule n :=
  ⟨(β - α) • (1 + (X : Matrix (Fin n) (Fin n) ℝ) ^ 2)⁻¹ +
      α • (1 : Matrix (Fin n) (Fin n) ℝ), by
    have hinv : (1 + (X : Matrix (Fin n) (Fin n) ℝ) ^ 2)⁻¹ ∈ symmSubmodule n := by
      rw [mem_symmSubmodule_iff, Matrix.IsSymm, Matrix.transpose_nonsing_inv, Matrix.transpose_add,
        Matrix.transpose_one, Matrix.transpose_pow, (mem_symmSubmodule_iff.mp X.2).eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ (β - α) hinv)
      (Submodule.smul_mem _ α (mem_symmSubmodule_iff.mpr Matrix.isSymm_one))⟩

/-- Unfolding identity for `specTransform₅`. -/
theorem specTransform₅_def {n : ℕ} (α β : ℝ) (X : symmSubmodule n) :
    (specTransform₅ α β X : Matrix (Fin n) (Fin n) ℝ) =
      (β - α) • (1 + (X : Matrix (Fin n) (Fin n) ℝ) ^ 2)⁻¹ + α • 1 := rfl

/-- Ambient matrix coercion of `specTransform₅`. -/
@[simp, grind =]
theorem coe_specTransform₅ {n : ℕ} (α β : ℝ) (X : symmSubmodule n) :
    (specTransform₅ α β X : Matrix (Fin n) (Fin n) ℝ) =
      (β - α) • (1 + (X : Matrix (Fin n) (Fin n) ℝ) ^ 2)⁻¹ + α • 1 := rfl

/-- `specTransform₅ α β` agrees with the primary matrix function
`matrixFun (fun x ↦ (β - α) * (1 + x ^ 2)⁻¹ + α)`. -/
theorem specTransform₅_eq_matrixFun {n : ℕ} (α β : ℝ) (X : symmSubmodule n) :
    specTransform₅ α β X = matrixFun (fun x ↦ (β - α) * (1 + x ^ 2)⁻¹ + α) X := by
  apply Subtype.ext
  rw [coe_specTransform₅, inv_one_add_sq_symm_eq_matrixFun, matrixFun_add, Submodule.coe_add,
    matrixFun_smul, Submodule.coe_smul, matrixFun_const]

/-- `specTransform₅ α β` is $C^2$ on $\mathcal{S}^{n \times n}$. -/
theorem contDiff_two_specTransform₅ {n : ℕ} (α β : ℝ) :
    ContDiff ℝ 2 (specTransform₅ (n := n) α β) := by
  rw [show specTransform₅ (n := n) α β = matrixFun (fun x ↦ (β - α) * (1 + x ^ 2)⁻¹ + α) from
    funext (specTransform₅_eq_matrixFun α β)]
  have hinv : ContDiff ℝ 2 (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) :=
    (contDiff_const.add (contDiff_id.pow 2)).inv fun x ↦ by positivity
  exact contDiff_two_matrixFun ((contDiff_const.mul hinv).add contDiff_const)

/-- For $\alpha < \beta$, the range of `specTransform₅ α β` equals
`spectralConstraintSet n (Set.Ioc α β)`. -/
theorem range_specTransform₅ (n : ℕ) {α β : ℝ} (hαβ : α < β) :
    Set.range (specTransform₅ (n := n) α β) = spectralConstraintSet n (Set.Ioc α β) := by
  rw [show specTransform₅ (n := n) α β = matrixFun (fun x ↦ (β - α) * (1 + x ^ 2)⁻¹ + α) from
    funext (specTransform₅_eq_matrixFun α β)]
  exact range_matrixFun_eq_spectralConstraintSet n (range_inv_one_add_sq_Ioc hαβ)

/-- For $\alpha < \beta$, every image `specTransform₅ α β X` belongs to
`spectralConstraintSet n (Set.Ioc α β)`. -/
theorem specTransform₅_mem_spectralConstraintSet {n : ℕ} {α β : ℝ} (hαβ : α < β)
    (X : symmSubmodule n) :
    specTransform₅ α β X ∈ spectralConstraintSet n (Set.Ioc α β) :=
  range_specTransform₅ n hαβ ▸ Set.mem_range_self X

/-- Spectral matrix transformation $G_6(X) = (\alpha - \beta)(I_n + X^2)^{-1} + \beta I_n$ mapping
$\mathcal{S}^{n \times n}$ onto matrices with eigenvalues in $[\alpha, \beta)$ (`Set.Ico α β`) when
$\alpha < \beta$. -/
@[expose, nolint defsWithUnderscore]
def specTransform₆ {n : ℕ} (α β : ℝ) (X : symmSubmodule n) : symmSubmodule n :=
  ⟨(α - β) • (1 + (X : Matrix (Fin n) (Fin n) ℝ) ^ 2)⁻¹ +
      β • (1 : Matrix (Fin n) (Fin n) ℝ), by
    have hinv : (1 + (X : Matrix (Fin n) (Fin n) ℝ) ^ 2)⁻¹ ∈ symmSubmodule n := by
      rw [mem_symmSubmodule_iff, Matrix.IsSymm, Matrix.transpose_nonsing_inv, Matrix.transpose_add,
        Matrix.transpose_one, Matrix.transpose_pow, (mem_symmSubmodule_iff.mp X.2).eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ (α - β) hinv)
      (Submodule.smul_mem _ β (mem_symmSubmodule_iff.mpr Matrix.isSymm_one))⟩

/-- Unfolding identity for `specTransform₆`. -/
theorem specTransform₆_def {n : ℕ} (α β : ℝ) (X : symmSubmodule n) :
    (specTransform₆ α β X : Matrix (Fin n) (Fin n) ℝ) =
      (α - β) • (1 + (X : Matrix (Fin n) (Fin n) ℝ) ^ 2)⁻¹ + β • 1 := rfl

/-- Ambient matrix coercion of `specTransform₆`. -/
@[simp, grind =]
theorem coe_specTransform₆ {n : ℕ} (α β : ℝ) (X : symmSubmodule n) :
    (specTransform₆ α β X : Matrix (Fin n) (Fin n) ℝ) =
      (α - β) • (1 + (X : Matrix (Fin n) (Fin n) ℝ) ^ 2)⁻¹ + β • 1 := rfl

/-- `specTransform₆ α β` agrees with the primary matrix function
`matrixFun (fun x ↦ (α - β) * (1 + x ^ 2)⁻¹ + β)`. -/
theorem specTransform₆_eq_matrixFun {n : ℕ} (α β : ℝ) (X : symmSubmodule n) :
    specTransform₆ α β X = matrixFun (fun x ↦ (α - β) * (1 + x ^ 2)⁻¹ + β) X := by
  apply Subtype.ext
  rw [coe_specTransform₆, inv_one_add_sq_symm_eq_matrixFun, matrixFun_add, Submodule.coe_add,
    matrixFun_smul, Submodule.coe_smul, matrixFun_const]

/-- `specTransform₆ α β` is $C^2$ on $\mathcal{S}^{n \times n}$. -/
theorem contDiff_two_specTransform₆ {n : ℕ} (α β : ℝ) :
    ContDiff ℝ 2 (specTransform₆ (n := n) α β) := by
  rw [show specTransform₆ (n := n) α β = matrixFun (fun x ↦ (α - β) * (1 + x ^ 2)⁻¹ + β) from
    funext (specTransform₆_eq_matrixFun α β)]
  have hinv : ContDiff ℝ 2 (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) :=
    (contDiff_const.add (contDiff_id.pow 2)).inv fun x ↦ by positivity
  exact contDiff_two_matrixFun ((contDiff_const.mul hinv).add contDiff_const)

/-- For $\alpha < \beta$, the range of `specTransform₆ α β` equals
`spectralConstraintSet n (Set.Ico α β)`. -/
theorem range_specTransform₆ (n : ℕ) {α β : ℝ} (hαβ : α < β) :
    Set.range (specTransform₆ (n := n) α β) = spectralConstraintSet n (Set.Ico α β) := by
  rw [show specTransform₆ (n := n) α β = matrixFun (fun x ↦ (α - β) * (1 + x ^ 2)⁻¹ + β) from
    funext (specTransform₆_eq_matrixFun α β)]
  exact range_matrixFun_eq_spectralConstraintSet n (range_inv_one_add_sq_Ico hαβ)

/-- For $\alpha < \beta$, every image `specTransform₆ α β X` belongs to
`spectralConstraintSet n (Set.Ico α β)`. -/
theorem specTransform₆_mem_spectralConstraintSet {n : ℕ} {α β : ℝ} (hαβ : α < β)
    (X : symmSubmodule n) :
    specTransform₆ α β X ∈ spectralConstraintSet n (Set.Ico α β) :=
  range_specTransform₆ n hαβ ▸ Set.mem_range_self X

/-- Spectral matrix transformation $G_7(X)$ induced by
$x \mapsto \frac{\beta - \alpha}{\pi} \arctan(x) + \frac{\beta + \alpha}{2}$, mapping
$\mathcal{S}^{n \times n}$ onto matrices with eigenvalues in $(\alpha, \beta)$ (`Set.Ioo α β`) when
$\alpha < \beta$. -/
@[expose, nolint defsWithUnderscore]
def specTransform₇ {n : ℕ} (α β : ℝ) (X : symmSubmodule n) : symmSubmodule n :=
  matrixFun (fun x ↦ ((β - α) / Real.pi) * Real.arctan x + (β + α) / 2) X

/-- Unfolding identity for `specTransform₇`. -/
theorem specTransform₇_def {n : ℕ} (α β : ℝ) (X : symmSubmodule n) :
    specTransform₇ α β X =
      matrixFun (fun x ↦ ((β - α) / Real.pi) * Real.arctan x + (β + α) / 2) X := rfl

/-- Ambient matrix coercion of `specTransform₇`. -/
@[simp, grind =]
theorem coe_specTransform₇ {n : ℕ} (α β : ℝ) (X : symmSubmodule n) :
    (specTransform₇ α β X : Matrix (Fin n) (Fin n) ℝ) =
      (matrixFun (fun x ↦ ((β - α) / Real.pi) * Real.arctan x + (β + α) / 2) X :
        Matrix (Fin n) (Fin n) ℝ) := rfl

/-- `specTransform₇ α β` equals `matrixFun` of the scaled arctangent map. -/
theorem specTransform₇_eq_matrixFun {n : ℕ} (α β : ℝ) (X : symmSubmodule n) :
    specTransform₇ α β X =
      matrixFun (fun x ↦ ((β - α) / Real.pi) * Real.arctan x + (β + α) / 2) X := rfl

/-- Orthogonal spectral decomposition formula $G_7(X) = Q \, \mathrm{Diag}(G_7(d_1), \dots,
G_7(d_n)) \, Q^\top$ whenever $X = Q \, \mathrm{Diag}(d) \, Q^\top$ with $Q$ orthogonal. -/
theorem specTransform₇_eq_orthogonal_conj_diagonal {n : ℕ} (α β : ℝ) (X : symmSubmodule n)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (d : Fin n → ℝ) (hX : (X : Matrix (Fin n) (Fin n) ℝ) = Q * Matrix.diagonal d * Qᵀ) :
    (specTransform₇ α β X : Matrix (Fin n) (Fin n) ℝ) =
      Q * Matrix.diagonal (fun j ↦ ((β - α) / Real.pi) * Real.arctan (d j) + (β + α) / 2) * Qᵀ :=
  matrixFun_eq_orthogonal_conj_diagonal
    (fun x ↦ ((β - α) / Real.pi) * Real.arctan x + (β + α) / 2) X hQ d hX

/-- `specTransform₇ α β` is $C^2$ on $\mathcal{S}^{n \times n}$. -/
theorem contDiff_two_specTransform₇ {n : ℕ} (α β : ℝ) :
    ContDiff ℝ 2 (specTransform₇ (n := n) α β) :=
  contDiff_two_matrixFun ((contDiff_const.mul Real.contDiff_arctan).add contDiff_const)

/-- For $\alpha < \beta$, the range of `specTransform₇ α β` equals
`spectralConstraintSet n (Set.Ioo α β)`. -/
theorem range_specTransform₇ (n : ℕ) {α β : ℝ} (hαβ : α < β) :
    Set.range (specTransform₇ (n := n) α β) = spectralConstraintSet n (Set.Ioo α β) :=
  range_matrixFun_eq_spectralConstraintSet n (range_arctan_Ioo hαβ)

/-- For $\alpha < \beta$, every image `specTransform₇ α β X` belongs to
`spectralConstraintSet n (Set.Ioo α β)`. -/
theorem specTransform₇_mem_spectralConstraintSet {n : ℕ} {α β : ℝ} (hαβ : α < β)
    (X : symmSubmodule n) :
    specTransform₇ α β X ∈ spectralConstraintSet n (Set.Ioo α β) :=
  range_specTransform₇ n hαβ ▸ Set.mem_range_self X

/-! ### Constrained-to-Unconstrained Minimization Theorems for All Seven Intervals -/

/-- Unconstrained reformulation on $(\alpha, +\infty)$ via $G_1(U) = e^U + \alpha I_n$. -/
theorem transform_problem_Ioi {n : ℕ} {F : symmSubmodule n → ℝ} (hF : ContDiff ℝ 2 F)
    (α : ℝ) {X_star : symmSubmodule n}
    (hX_mem : X_star ∈ spectralConstraintSet n (Set.Ioi α))
    (hX_min : IsMinOn F (spectralConstraintSet n (Set.Ioi α)) X_star) :
    ContDiff ℝ 2 (F ∘ specTransform₁ (n := n) α) ∧
      ∃ U_star : symmSubmodule n,
        specTransform₁ α U_star = X_star ∧
        IsMinOn (F ∘ specTransform₁ α) Set.univ U_star ∧
        F X_star = F (specTransform₁ α U_star) :=
  ⟨hF.comp (contDiff_two_specTransform₁ α),
    exists_isMinOn_univ_comp_of_range_eq (range_specTransform₁ n α) hX_mem hX_min⟩

/-- Converse minimization property on $(\alpha, +\infty)$ for `specTransform₁ α`. -/
theorem isMinOn_Ioi_specTransform₁ {n : ℕ} {F : symmSubmodule n → ℝ} (α : ℝ)
    {U_star : symmSubmodule n} (hU : IsMinOn (F ∘ specTransform₁ α) Set.univ U_star) :
    specTransform₁ α U_star ∈ spectralConstraintSet n (Set.Ioi α) ∧
      IsMinOn F (spectralConstraintSet n (Set.Ioi α)) (specTransform₁ α U_star) :=
  isMinOn_spectralConstraintSet_of_isMinOn_univ_comp (range_specTransform₁ n α) hU

/-- Unconstrained reformulation on $(-\infty, \alpha)$ via $G_2(U) = -e^U + \alpha I_n$. -/
theorem transform_problem_Iio {n : ℕ} {F : symmSubmodule n → ℝ} (hF : ContDiff ℝ 2 F)
    (α : ℝ) {X_star : symmSubmodule n}
    (hX_mem : X_star ∈ spectralConstraintSet n (Set.Iio α))
    (hX_min : IsMinOn F (spectralConstraintSet n (Set.Iio α)) X_star) :
    ContDiff ℝ 2 (F ∘ specTransform₂ (n := n) α) ∧
      ∃ U_star : symmSubmodule n,
        specTransform₂ α U_star = X_star ∧
        IsMinOn (F ∘ specTransform₂ α) Set.univ U_star ∧
        F X_star = F (specTransform₂ α U_star) :=
  ⟨hF.comp (contDiff_two_specTransform₂ α),
    exists_isMinOn_univ_comp_of_range_eq (range_specTransform₂ n α) hX_mem hX_min⟩

/-- Converse minimization property on $(-\infty, \alpha)$ for `specTransform₂ α`. -/
theorem isMinOn_Iio_specTransform₂ {n : ℕ} {F : symmSubmodule n → ℝ} (α : ℝ)
    {U_star : symmSubmodule n} (hU : IsMinOn (F ∘ specTransform₂ α) Set.univ U_star) :
    specTransform₂ α U_star ∈ spectralConstraintSet n (Set.Iio α) ∧
      IsMinOn F (spectralConstraintSet n (Set.Iio α)) (specTransform₂ α U_star) :=
  isMinOn_spectralConstraintSet_of_isMinOn_univ_comp (range_specTransform₂ n α) hU

/-- Unconstrained reformulation on $[\alpha, +\infty)$ via $G_3(U) = U^2 + \alpha I_n$. -/
theorem transform_problem_Ici {n : ℕ} {F : symmSubmodule n → ℝ} (hF : ContDiff ℝ 2 F)
    (α : ℝ) {X_star : symmSubmodule n}
    (hX_mem : X_star ∈ spectralConstraintSet n (Set.Ici α))
    (hX_min : IsMinOn F (spectralConstraintSet n (Set.Ici α)) X_star) :
    ContDiff ℝ 2 (F ∘ specTransform₃ (n := n) α) ∧
      ∃ U_star : symmSubmodule n,
        specTransform₃ α U_star = X_star ∧
        IsMinOn (F ∘ specTransform₃ α) Set.univ U_star ∧
        F X_star = F (specTransform₃ α U_star) :=
  ⟨hF.comp (contDiff_two_specTransform₃ α),
    exists_isMinOn_univ_comp_of_range_eq (range_specTransform₃ n α) hX_mem hX_min⟩

/-- Converse minimization property on $[\alpha, +\infty)$ for `specTransform₃ α`. -/
theorem isMinOn_Ici_specTransform₃ {n : ℕ} {F : symmSubmodule n → ℝ} (α : ℝ)
    {U_star : symmSubmodule n} (hU : IsMinOn (F ∘ specTransform₃ α) Set.univ U_star) :
    specTransform₃ α U_star ∈ spectralConstraintSet n (Set.Ici α) ∧
      IsMinOn F (spectralConstraintSet n (Set.Ici α)) (specTransform₃ α U_star) :=
  isMinOn_spectralConstraintSet_of_isMinOn_univ_comp (range_specTransform₃ n α) hU

/-- Unconstrained reformulation on $(-\infty, \alpha]$ via $G_4(U) = -U^2 + \alpha I_n$. -/
theorem transform_problem_Iic {n : ℕ} {F : symmSubmodule n → ℝ} (hF : ContDiff ℝ 2 F)
    (α : ℝ) {X_star : symmSubmodule n}
    (hX_mem : X_star ∈ spectralConstraintSet n (Set.Iic α))
    (hX_min : IsMinOn F (spectralConstraintSet n (Set.Iic α)) X_star) :
    ContDiff ℝ 2 (F ∘ specTransform₄ (n := n) α) ∧
      ∃ U_star : symmSubmodule n,
        specTransform₄ α U_star = X_star ∧
        IsMinOn (F ∘ specTransform₄ α) Set.univ U_star ∧
        F X_star = F (specTransform₄ α U_star) :=
  ⟨hF.comp (contDiff_two_specTransform₄ α),
    exists_isMinOn_univ_comp_of_range_eq (range_specTransform₄ n α) hX_mem hX_min⟩

/-- Converse minimization property on $(-\infty, \alpha]$ for `specTransform₄ α`. -/
theorem isMinOn_Iic_specTransform₄ {n : ℕ} {F : symmSubmodule n → ℝ} (α : ℝ)
    {U_star : symmSubmodule n} (hU : IsMinOn (F ∘ specTransform₄ α) Set.univ U_star) :
    specTransform₄ α U_star ∈ spectralConstraintSet n (Set.Iic α) ∧
      IsMinOn F (spectralConstraintSet n (Set.Iic α)) (specTransform₄ α U_star) :=
  isMinOn_spectralConstraintSet_of_isMinOn_univ_comp (range_specTransform₄ n α) hU

/-- Unconstrained reformulation on $(\alpha, \beta]$ ($\alpha < \beta$) via
$G_5(U) = (\beta - \alpha)(I_n + U^2)^{-1} + \alpha I_n$. -/
theorem transform_problem_Ioc {n : ℕ} {F : symmSubmodule n → ℝ} (hF : ContDiff ℝ 2 F)
    {α β : ℝ} (hαβ : α < β) {X_star : symmSubmodule n}
    (hX_mem : X_star ∈ spectralConstraintSet n (Set.Ioc α β))
    (hX_min : IsMinOn F (spectralConstraintSet n (Set.Ioc α β)) X_star) :
    ContDiff ℝ 2 (F ∘ specTransform₅ (n := n) α β) ∧
      ∃ U_star : symmSubmodule n,
        specTransform₅ α β U_star = X_star ∧
        IsMinOn (F ∘ specTransform₅ α β) Set.univ U_star ∧
        F X_star = F (specTransform₅ α β U_star) :=
  ⟨hF.comp (contDiff_two_specTransform₅ α β),
    exists_isMinOn_univ_comp_of_range_eq (range_specTransform₅ n hαβ) hX_mem hX_min⟩

/-- Converse minimization property on $(\alpha, \beta]$ ($\alpha < \beta$) for
`specTransform₅ α β`. -/
theorem isMinOn_Ioc_specTransform₅ {n : ℕ} {F : symmSubmodule n → ℝ} {α β : ℝ} (hαβ : α < β)
    {U_star : symmSubmodule n} (hU : IsMinOn (F ∘ specTransform₅ α β) Set.univ U_star) :
    specTransform₅ α β U_star ∈ spectralConstraintSet n (Set.Ioc α β) ∧
      IsMinOn F (spectralConstraintSet n (Set.Ioc α β)) (specTransform₅ α β U_star) :=
  isMinOn_spectralConstraintSet_of_isMinOn_univ_comp (range_specTransform₅ n hαβ) hU

/-- Unconstrained reformulation on $[\alpha, \beta)$ ($\alpha < \beta$) via
$G_6(U) = (\alpha - \beta)(I_n + U^2)^{-1} + \beta I_n$. -/
theorem transform_problem_Ico {n : ℕ} {F : symmSubmodule n → ℝ} (hF : ContDiff ℝ 2 F)
    {α β : ℝ} (hαβ : α < β) {X_star : symmSubmodule n}
    (hX_mem : X_star ∈ spectralConstraintSet n (Set.Ico α β))
    (hX_min : IsMinOn F (spectralConstraintSet n (Set.Ico α β)) X_star) :
    ContDiff ℝ 2 (F ∘ specTransform₆ (n := n) α β) ∧
      ∃ U_star : symmSubmodule n,
        specTransform₆ α β U_star = X_star ∧
        IsMinOn (F ∘ specTransform₆ α β) Set.univ U_star ∧
        F X_star = F (specTransform₆ α β U_star) :=
  ⟨hF.comp (contDiff_two_specTransform₆ α β),
    exists_isMinOn_univ_comp_of_range_eq (range_specTransform₆ n hαβ) hX_mem hX_min⟩

/-- Converse minimization property on $[\alpha, \beta)$ ($\alpha < \beta$) for
`specTransform₆ α β`. -/
theorem isMinOn_Ico_specTransform₆ {n : ℕ} {F : symmSubmodule n → ℝ} {α β : ℝ} (hαβ : α < β)
    {U_star : symmSubmodule n} (hU : IsMinOn (F ∘ specTransform₆ α β) Set.univ U_star) :
    specTransform₆ α β U_star ∈ spectralConstraintSet n (Set.Ico α β) ∧
      IsMinOn F (spectralConstraintSet n (Set.Ico α β)) (specTransform₆ α β U_star) :=
  isMinOn_spectralConstraintSet_of_isMinOn_univ_comp (range_specTransform₆ n hαβ) hU

/-- Unconstrained reformulation on $(\alpha, \beta)$ ($\alpha < \beta$) via the scaled arctangent
matrix transformation $G_7$. -/
theorem transform_problem_Ioo {n : ℕ} {F : symmSubmodule n → ℝ} (hF : ContDiff ℝ 2 F)
    {α β : ℝ} (hαβ : α < β) {X_star : symmSubmodule n}
    (hX_mem : X_star ∈ spectralConstraintSet n (Set.Ioo α β))
    (hX_min : IsMinOn F (spectralConstraintSet n (Set.Ioo α β)) X_star) :
    ContDiff ℝ 2 (F ∘ specTransform₇ (n := n) α β) ∧
      ∃ U_star : symmSubmodule n,
        specTransform₇ α β U_star = X_star ∧
        IsMinOn (F ∘ specTransform₇ α β) Set.univ U_star ∧
        F X_star = F (specTransform₇ α β U_star) :=
  ⟨hF.comp (contDiff_two_specTransform₇ α β),
    exists_isMinOn_univ_comp_of_range_eq (range_specTransform₇ n hαβ) hX_mem hX_min⟩

/-- Converse minimization property on $(\alpha, \beta)$ ($\alpha < \beta$) for
`specTransform₇ α β`. -/
theorem isMinOn_Ioo_specTransform₇ {n : ℕ} {F : symmSubmodule n → ℝ} {α β : ℝ} (hαβ : α < β)
    {U_star : symmSubmodule n} (hU : IsMinOn (F ∘ specTransform₇ α β) Set.univ U_star) :
    specTransform₇ α β U_star ∈ spectralConstraintSet n (Set.Ioo α β) ∧
      IsMinOn F (spectralConstraintSet n (Set.Ioo α β)) (specTransform₇ α β U_star) :=
  isMinOn_spectralConstraintSet_of_isMinOn_univ_comp (range_specTransform₇ n hαβ) hU

/-- Combined constrained-to-unconstrained spectral optimization theorem across all seven intervals
$(\alpha, +\infty)$, $(-\infty, \alpha)$, $[\alpha, +\infty)$, $(-\infty, \alpha]$,
$(\alpha, \beta]$, $[\alpha, \beta)$, and $(\alpha, \beta)$ when
$F \in C^2(\mathcal{S}^{n \times n})$ and $\alpha < \beta$. -/
theorem transform_problem {n : ℕ} {F : symmSubmodule n → ℝ} (hF : ContDiff ℝ 2 F)
    {α β : ℝ} (hαβ : α < β) :
    (ContDiff ℝ 2 (F ∘ specTransform₁ (n := n) α) ∧
      ∀ X_star ∈ spectralConstraintSet n (Set.Ioi α),
        IsMinOn F (spectralConstraintSet n (Set.Ioi α)) X_star →
        ∃ U_star : symmSubmodule n,
          IsMinOn (F ∘ specTransform₁ α) Set.univ U_star ∧
          F X_star = F (specTransform₁ α U_star)) ∧
    (ContDiff ℝ 2 (F ∘ specTransform₂ (n := n) α) ∧
      ∀ X_star ∈ spectralConstraintSet n (Set.Iio α),
        IsMinOn F (spectralConstraintSet n (Set.Iio α)) X_star →
        ∃ U_star : symmSubmodule n,
          IsMinOn (F ∘ specTransform₂ α) Set.univ U_star ∧
          F X_star = F (specTransform₂ α U_star)) ∧
    (ContDiff ℝ 2 (F ∘ specTransform₃ (n := n) α) ∧
      ∀ X_star ∈ spectralConstraintSet n (Set.Ici α),
        IsMinOn F (spectralConstraintSet n (Set.Ici α)) X_star →
        ∃ U_star : symmSubmodule n,
          IsMinOn (F ∘ specTransform₃ α) Set.univ U_star ∧
          F X_star = F (specTransform₃ α U_star)) ∧
    (ContDiff ℝ 2 (F ∘ specTransform₄ (n := n) α) ∧
      ∀ X_star ∈ spectralConstraintSet n (Set.Iic α),
        IsMinOn F (spectralConstraintSet n (Set.Iic α)) X_star →
        ∃ U_star : symmSubmodule n,
          IsMinOn (F ∘ specTransform₄ α) Set.univ U_star ∧
          F X_star = F (specTransform₄ α U_star)) ∧
    (ContDiff ℝ 2 (F ∘ specTransform₅ (n := n) α β) ∧
      ∀ X_star ∈ spectralConstraintSet n (Set.Ioc α β),
        IsMinOn F (spectralConstraintSet n (Set.Ioc α β)) X_star →
        ∃ U_star : symmSubmodule n,
          IsMinOn (F ∘ specTransform₅ α β) Set.univ U_star ∧
          F X_star = F (specTransform₅ α β U_star)) ∧
    (ContDiff ℝ 2 (F ∘ specTransform₆ (n := n) α β) ∧
      ∀ X_star ∈ spectralConstraintSet n (Set.Ico α β),
        IsMinOn F (spectralConstraintSet n (Set.Ico α β)) X_star →
        ∃ U_star : symmSubmodule n,
          IsMinOn (F ∘ specTransform₆ α β) Set.univ U_star ∧
          F X_star = F (specTransform₆ α β U_star)) ∧
    (ContDiff ℝ 2 (F ∘ specTransform₇ (n := n) α β) ∧
      ∀ X_star ∈ spectralConstraintSet n (Set.Ioo α β),
        IsMinOn F (spectralConstraintSet n (Set.Ioo α β)) X_star →
        ∃ U_star : symmSubmodule n,
          IsMinOn (F ∘ specTransform₇ α β) Set.univ U_star ∧
          F X_star = F (specTransform₇ α β U_star)) := by
  refine ⟨⟨hF.comp (contDiff_two_specTransform₁ α), fun X hXm hXmin ↦ ?_⟩,
    ⟨hF.comp (contDiff_two_specTransform₂ α), fun X hXm hXmin ↦ ?_⟩,
    ⟨hF.comp (contDiff_two_specTransform₃ α), fun X hXm hXmin ↦ ?_⟩,
    ⟨hF.comp (contDiff_two_specTransform₄ α), fun X hXm hXmin ↦ ?_⟩,
    ⟨hF.comp (contDiff_two_specTransform₅ α β), fun X hXm hXmin ↦ ?_⟩,
    ⟨hF.comp (contDiff_two_specTransform₆ α β), fun X hXm hXmin ↦ ?_⟩,
    ⟨hF.comp (contDiff_two_specTransform₇ α β), fun X hXm hXmin ↦ ?_⟩⟩
  · obtain ⟨U, _, hUmin, hFeq⟩ := (transform_problem_Ioi hF α hXm hXmin).2; exact ⟨U, hUmin, hFeq⟩
  · obtain ⟨U, _, hUmin, hFeq⟩ := (transform_problem_Iio hF α hXm hXmin).2; exact ⟨U, hUmin, hFeq⟩
  · obtain ⟨U, _, hUmin, hFeq⟩ := (transform_problem_Ici hF α hXm hXmin).2; exact ⟨U, hUmin, hFeq⟩
  · obtain ⟨U, _, hUmin, hFeq⟩ := (transform_problem_Iic hF α hXm hXmin).2; exact ⟨U, hUmin, hFeq⟩
  · obtain ⟨U, _, hUmin, hFeq⟩ := (transform_problem_Ioc hF hαβ hXm hXmin).2; exact ⟨U, hUmin, hFeq⟩
  · obtain ⟨U, _, hUmin, hFeq⟩ := (transform_problem_Ico hF hαβ hXm hXmin).2; exact ⟨U, hUmin, hFeq⟩
  · obtain ⟨U, _, hUmin, hFeq⟩ := (transform_problem_Ioo hF hαβ hXm hXmin).2; exact ⟨U, hUmin, hFeq⟩

/-! ### Power-Series Bridge and Second-Order Chain Rule for Matrix Functions -/

/-- Power-series spectral bridge: if $g : \mathbb{R} \to \mathbb{R}$ and
$a : \mathbb{N} \to \mathbb{R}$ satisfy $\sum_{i=0}^\infty a_i x^i = g(x)$ (`HasSum`) for every
real eigenvalue $x$ in the spectrum of $X \in \mathcal{S}^{n \times n}$, then the matrix power
series $\sum_{i=0}^\infty a_i X^i$ converges (`HasSum`) to `matrixFun g X`. -/
theorem hasSum_matrixFun_of_hasSum {n : ℕ} {g : ℝ → ℝ} {a : ℕ → ℝ} {X : symmSubmodule n}
    (hsum : ∀ x ∈ spectrum ℝ (X : Matrix (Fin n) (Fin n) ℝ),
      HasSum (fun i ↦ a i * x ^ i) (g x)) :
    HasSum (fun i ↦ a i • (X : Matrix (Fin n) (Fin n) ℝ) ^ i)
      (matrixFun g X : Matrix (Fin n) (Fin n) ℝ) := by
  obtain ⟨Q, hQ, hX⟩ := exists_orthogonal_conj_symmEigenvalues X
  have heig_sum : ∀ j : Fin n,
      HasSum (fun i ↦ a i * symmEigenvalues X j ^ i) (g (symmEigenvalues X j)) := fun j ↦
    hsum (symmEigenvalues X j) (range_symmEigenvalues_eq_spectrum X ▸ Set.mem_range_self j)
  have hentry_term : ∀ (i : ℕ) (r s : Fin n),
      (a i • (X : Matrix (Fin n) (Fin n) ℝ) ^ i) r s =
        ∑ j : Fin n, (Q r j * Q s j) * (a i * symmEigenvalues X j ^ i) := by
    intro i r s
    rw [hX, orthogonal_conj_diagonal_pow hQ (symmEigenvalues X) i, Matrix.smul_apply,
      Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]; ring
  have hentry_lim : ∀ r s : Fin n,
      (matrixFun g X : Matrix (Fin n) (Fin n) ℝ) r s =
        ∑ j : Fin n, (Q r j * Q s j) * g (symmEigenvalues X j) := by
    intro r s
    rw [matrixFun_eq_orthogonal_conj_diagonal g X hQ (symmEigenvalues X) hX, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.mul_diagonal, Function.comp_apply, Matrix.transpose_apply]; ring
  have hentry_hasSum : ∀ r s : Fin n,
      HasSum (fun i ↦ (a i • (X : Matrix (Fin n) (Fin n) ℝ) ^ i) r s)
        ((matrixFun g X : Matrix (Fin n) (Fin n) ℝ) r s) := by
    intro r s; simp_rw [hentry_term _ r s, hentry_lim r s]
    exact hasSum_sum fun j _ ↦ (heig_sum j).mul_left (Q r j * Q s j)
  rw [HasSum]
  change Tendsto (fun u : Finset ℕ ↦ fun r s : Fin n ↦
      (∑ b ∈ u, a b • (X : Matrix (Fin n) (Fin n) ℝ) ^ b) r s)
    (SummationFilter.unconditional ℕ).filter
    (𝓝 fun r s : Fin n ↦ (matrixFun g X : Matrix (Fin n) (Fin n) ℝ) r s)
  refine tendsto_pi_nhds.mpr fun r ↦ tendsto_pi_nhds.mpr fun s ↦ ?_
  simp_rw [Matrix.sum_apply]
  exact hentry_hasSum r s

/-- Global power-series specialization of `hasSum_matrixFun_of_hasSum`: if
$\sum_{i=0}^\infty a_i x^i = g(x)$ holds for all $x \in \mathbb{R}$, then
$\sum_{i=0}^\infty a_i X^i$ converges to `matrixFun g X` for every symmetric $X$. -/
theorem hasSum_matrixFun_of_forall_hasSum {n : ℕ} {g : ℝ → ℝ} {a : ℕ → ℝ}
    (hsum : ∀ x : ℝ, HasSum (fun i ↦ a i * x ^ i) (g x)) (X : symmSubmodule n) :
    HasSum (fun i ↦ a i • (X : Matrix (Fin n) (Fin n) ℝ) ^ i)
      (matrixFun g X : Matrix (Fin n) (Fin n) ℝ) :=
  hasSum_matrixFun_of_hasSum (fun x _ ↦ hsum x)

/-- Convergence of finite symmetric matrix polynomials `symmMatPoly a d X` as $d \to \infty$ to
`matrixFun g X` whenever $\sum_{i=0}^\infty a_i x^i = g(x)$ on the spectrum of $X$. -/
theorem tendsto_symmMatPoly_matrixFun {n : ℕ} {g : ℝ → ℝ} {a : ℕ → ℝ} {X : symmSubmodule n}
    (hsum : ∀ x ∈ spectrum ℝ (X : Matrix (Fin n) (Fin n) ℝ),
      HasSum (fun i ↦ a i * x ^ i) (g x)) :
    Tendsto (fun d ↦ symmMatPoly a d X) atTop (𝓝 (matrixFun g X)) := by
  have hmat :=
    (hasSum_matrixFun_of_hasSum hsum).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  refine tendsto_subtype_rng.mpr ?_
  simp_rw [coe_symmMatPoly, matPoly_def]
  exact hmat

/-- Global power-series specialization of `tendsto_symmMatPoly_matrixFun`: if
$\sum_{i=0}^\infty a_i x^i = g(x)$ holds for all $x \in \mathbb{R}$, then `symmMatPoly a d X`
converges to `matrixFun g X` as $d \to \infty$. -/
theorem tendsto_symmMatPoly_matrixFun_of_forall_hasSum {n : ℕ} {g : ℝ → ℝ} {a : ℕ → ℝ}
    (hsum : ∀ x : ℝ, HasSum (fun i ↦ a i * x ^ i) (g x)) (X : symmSubmodule n) :
    Tendsto (fun d ↦ symmMatPoly a d X) atTop (𝓝 (matrixFun g X)) :=
  tendsto_symmMatPoly_matrixFun (fun x _ ↦ hsum x)

/-- First-order directional chain rule for primary symmetric matrix functions:
$D(F \circ \mathrm{matrixFun}\, g)(X)[H] =
DF(\mathrm{matrixFun}\, g\, X)[D(\mathrm{matrixFun}\, g)(X)[H]]$. -/
theorem matDirDeriv_comp_matrixFun {n : ℕ} {F : symmSubmodule n → ℝ} {g : ℝ → ℝ}
    {X : symmSubmodule n} (hF : DifferentiableAt ℝ F (matrixFun g X))
    (hg : ContDiff ℝ 2 g) (H : symmSubmodule n) :
    matDirDeriv (F ∘ matrixFun g) X H =
      matDirDeriv F (matrixFun g X) (matDirDeriv (matrixFun g) X H) :=
  matDirDeriv_comp hF ((contDiff_two_matrixFun hg).differentiable (by decide) X) H

/-- Second-order directional chain rule for primary symmetric matrix functions when
$F \in C^2(\mathcal{S}^{n \times n})$ and $g \in C^2(\mathbb{R})$. -/
theorem matDirDeriv2_comp_matrixFun {n : ℕ} {F : symmSubmodule n → ℝ} {g : ℝ → ℝ}
    (hF : ContDiff ℝ 2 F) (hg : ContDiff ℝ 2 g) (X H : symmSubmodule n) :
    matDirDeriv2 (F ∘ matrixFun g) X H H =
      matDirDeriv2 F (matrixFun g X)
        (matDirDeriv (matrixFun g) X H) (matDirDeriv (matrixFun g) X H) +
      matDirDeriv F (matrixFun g X) (vecDirDeriv2 (matrixFun g) X H) :=
  matDirDeriv2_comp hF (contDiff_two_matrixFun hg) X H

/-- Combined first- and second-order directional chain rule for $F \circ \mathrm{matrixFun}\, g$
on $\mathcal{S}^{n \times n}$ when $F \in C^2(\mathcal{S}^{n \times n})$ and
$g \in C^2(\mathbb{R})$. -/
theorem chain_rule_matrixFun {n : ℕ} {F : symmSubmodule n → ℝ} {g : ℝ → ℝ}
    (hF : ContDiff ℝ 2 F) (hg : ContDiff ℝ 2 g) (X H : symmSubmodule n) :
    matDirDeriv (F ∘ matrixFun g) X H =
        matDirDeriv F (matrixFun g X) (matDirDeriv (matrixFun g) X H) ∧
      matDirDeriv2 (F ∘ matrixFun g) X H H =
        matDirDeriv2 F (matrixFun g X)
          (matDirDeriv (matrixFun g) X H) (matDirDeriv (matrixFun g) X H) +
        matDirDeriv F (matrixFun g X) (vecDirDeriv2 (matrixFun g) X H) :=
  chain_rule_first_and_second_order hF (contDiff_two_matrixFun hg) X H

/-- Combined first- and second-order directional chain rule for $F \circ \mathrm{matrixFun}\, g$
when $F \in C^2(\mathcal{S}^{n \times n})$ and $g : \mathbb{R} \to \mathbb{R}$ is real-analytic on
$\mathbb{R}$ (`AnalyticOnNhd ℝ g Set.univ`). -/
theorem chain_rule_matrixFun_analytic {n : ℕ} {F : symmSubmodule n → ℝ} {g : ℝ → ℝ}
    (hF : ContDiff ℝ 2 F) (hg : AnalyticOnNhd ℝ g Set.univ) (X H : symmSubmodule n) :
    matDirDeriv (F ∘ matrixFun g) X H =
        matDirDeriv F (matrixFun g X) (matDirDeriv (matrixFun g) X H) ∧
      matDirDeriv2 (F ∘ matrixFun g) X H H =
        matDirDeriv2 F (matrixFun g X)
          (matDirDeriv (matrixFun g) X H) (matDirDeriv (matrixFun g) X H) +
        matDirDeriv F (matrixFun g X) (vecDirDeriv2 (matrixFun g) X H) :=
  chain_rule_matrixFun hF hg.contDiff X H

/-- Combined first- and second-order directional chain rule for $F \circ \mathrm{matrixFun}\, g$
when $F \in C^2(\mathcal{S}^{n \times n})$ and $g$ is `ContDiff ℝ ω g`. -/
theorem chain_rule_matrixFun_contDiff_omega {n : ℕ} {F : symmSubmodule n → ℝ} {g : ℝ → ℝ}
    (hF : ContDiff ℝ 2 F) (hg : ContDiff ℝ ω g) (X H : symmSubmodule n) :
    matDirDeriv (F ∘ matrixFun g) X H =
        matDirDeriv F (matrixFun g X) (matDirDeriv (matrixFun g) X H) ∧
      matDirDeriv2 (F ∘ matrixFun g) X H H =
        matDirDeriv2 F (matrixFun g X)
          (matDirDeriv (matrixFun g) X H) (matDirDeriv (matrixFun g) X H) +
        matDirDeriv F (matrixFun g X) (vecDirDeriv2 (matrixFun g) X H) :=
  chain_rule_matrixFun_analytic hF hg.analyticOnNhd X H

/-! ### Explicit Spectral Divided-Difference Second-Order Chain Rule -/

/-- Spectral divided-difference first directional derivative element
$Q \, Dg(\Lambda)[Q^\top H Q] \, Q^\top \in \mathcal{S}^{n \times n}$. -/
@[expose, nolint defsWithUnderscore]
def symmSpecFirstDeriv {n : ℕ} (g : ℝ → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ) (H : symmSubmodule n) : symmSubmodule n :=
  ⟨Q * diagFirstDeriv g lam (Qᵀ * (H : Matrix (Fin n) (Fin n) ℝ) * Q) * Qᵀ, by
    have hK_symm : ∀ i j : Fin n,
        (Qᵀ * (H : Matrix (Fin n) (Fin n) ℝ) * Q) i j =
          (Qᵀ * (H : Matrix (Fin n) (Fin n) ℝ) * Q) j i := by
      intro i j
      have htr : (Qᵀ * (H : Matrix (Fin n) (Fin n) ℝ) * Q)ᵀ =
          Qᵀ * (H : Matrix (Fin n) (Fin n) ℝ) * Q := by
        simp [Matrix.transpose_mul, (mem_symmSubmodule_iff.mp H.2).eq, Matrix.mul_assoc]
      rw [← Matrix.transpose_apply (Qᵀ * (H : Matrix (Fin n) (Fin n) ℝ) * Q) j i, htr]
    rw [mem_symmSubmodule_iff, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, ← Matrix.mul_assoc]
    congr 2; ext i j
    simp only [Matrix.transpose_apply, diagFirstDeriv_apply]
    rw [firstDividedDiff_comm, hK_symm j i]⟩

/-- Unfolding identity for `symmSpecFirstDeriv`. -/
theorem symmSpecFirstDeriv_def {n : ℕ} (g : ℝ → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ) (H : symmSubmodule n) :
    (symmSpecFirstDeriv g Q lam H : Matrix (Fin n) (Fin n) ℝ) =
      Q * diagFirstDeriv g lam (Qᵀ * (H : Matrix (Fin n) (Fin n) ℝ) * Q) * Qᵀ := rfl

/-- Ambient matrix coercion of `symmSpecFirstDeriv`. -/
@[simp, grind =]
theorem coe_symmSpecFirstDeriv {n : ℕ} (g : ℝ → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ) (H : symmSubmodule n) :
    (symmSpecFirstDeriv g Q lam H : Matrix (Fin n) (Fin n) ℝ) =
      Q * diagFirstDeriv g lam (Qᵀ * (H : Matrix (Fin n) (Fin n) ℝ) * Q) * Qᵀ := rfl

/-- Spectral divided-difference second directional derivative element
$2 Q \, D^2 g(\Lambda)[Q^\top H Q, Q^\top H Q] \, Q^\top \in \mathcal{S}^{n \times n}$. -/
@[expose, nolint defsWithUnderscore]
def symmSpecSecondDeriv {n : ℕ} (g : ℝ → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ) (H : symmSubmodule n) : symmSubmodule n :=
  ⟨(2 : ℝ) • (Q * diagSecondDeriv g lam (Qᵀ * (H : Matrix (Fin n) (Fin n) ℝ) * Q) * Qᵀ), by
    refine Submodule.smul_mem _ 2 ?_
    have hK_symm : ∀ i j : Fin n,
        (Qᵀ * (H : Matrix (Fin n) (Fin n) ℝ) * Q) i j =
          (Qᵀ * (H : Matrix (Fin n) (Fin n) ℝ) * Q) j i := by
      intro i j
      have htr : (Qᵀ * (H : Matrix (Fin n) (Fin n) ℝ) * Q)ᵀ =
          Qᵀ * (H : Matrix (Fin n) (Fin n) ℝ) * Q := by
        simp [Matrix.transpose_mul, (mem_symmSubmodule_iff.mp H.2).eq, Matrix.mul_assoc]
      rw [← Matrix.transpose_apply (Qᵀ * (H : Matrix (Fin n) (Fin n) ℝ) * Q) j i, htr]
    rw [mem_symmSubmodule_iff, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, ← Matrix.mul_assoc]
    congr 2; ext i k
    simp only [Matrix.transpose_apply, diagSecondDeriv_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [secondDividedDiff_comm₁₃, hK_symm k j, hK_symm j i]; ring⟩

/-- Unfolding identity for `symmSpecSecondDeriv`. -/
theorem symmSpecSecondDeriv_def {n : ℕ} (g : ℝ → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ) (H : symmSubmodule n) :
    (symmSpecSecondDeriv g Q lam H : Matrix (Fin n) (Fin n) ℝ) =
      (2 : ℝ) • (Q * diagSecondDeriv g lam (Qᵀ * (H : Matrix (Fin n) (Fin n) ℝ) * Q) * Qᵀ) := rfl

/-- Ambient matrix coercion of `symmSpecSecondDeriv`. -/
@[simp, grind =]
theorem coe_symmSpecSecondDeriv {n : ℕ} (g : ℝ → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ) (H : symmSubmodule n) :
    (symmSpecSecondDeriv g Q lam H : Matrix (Fin n) (Fin n) ℝ) =
      (2 : ℝ) • (Q * diagSecondDeriv g lam (Qᵀ * (H : Matrix (Fin n) (Fin n) ℝ) * Q) * Qᵀ) := rfl

/-- In `symmSubmodule n`, `matDirDeriv (matrixFun g) X H` equals `symmSpecFirstDeriv g Q lam H`
for any orthogonal diagonalization $X = Q \, \mathrm{Diag}(\lambda) \, Q^\top$. -/
theorem matDirDeriv_matrixFun_eq_symmSpecFirstDeriv {n : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (X H : symmSubmodule n) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (lam : Fin n → ℝ)
    (hX : (X : Matrix (Fin n) (Fin n) ℝ) = Q * Matrix.diagonal lam * Qᵀ) :
    matDirDeriv (matrixFun g) X H = symmSpecFirstDeriv g Q lam H :=
  Subtype.ext (matDirDeriv_matrixFun hg X H hQ lam hX)

/-- In `symmSubmodule n`, `vecDirDeriv2 (matrixFun g) X H` equals `symmSpecSecondDeriv g Q lam H`
for any orthogonal diagonalization $X = Q \, \mathrm{Diag}(\lambda) \, Q^\top$. -/
theorem vecDirDeriv2_matrixFun_eq_symmSpecSecondDeriv {n : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (X H : symmSubmodule n) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (lam : Fin n → ℝ)
    (hX : (X : Matrix (Fin n) (Fin n) ℝ) = Q * Matrix.diagonal lam * Qᵀ) :
    vecDirDeriv2 (matrixFun g) X H = symmSpecSecondDeriv g Q lam H :=
  Subtype.ext (vecDirDeriv2_matrixFun hg X H hQ lam hX)

/-- Explicit spectral divided-difference first- and second-order chain rule on
$\mathcal{S}^{n \times n}$: for $F \in C^2(\mathcal{S}^{n \times n})$, $g \in C^2(\mathbb{R})$, and
$X = Q \, \mathrm{Diag}(\lambda) \, Q^\top$ with $Q$ orthogonal, the first- and second-order
directional derivatives of $F \circ \mathrm{matrixFun}\, g$ evaluate via `symmSpecFirstDeriv` and
`symmSpecSecondDeriv`. -/
theorem chain_rule_matrixFun_spectral {n : ℕ} {F : symmSubmodule n → ℝ} {g : ℝ → ℝ}
    (hF : ContDiff ℝ 2 F) (hg : ContDiff ℝ 2 g) (X H : symmSubmodule n)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (lam : Fin n → ℝ) (hX : (X : Matrix (Fin n) (Fin n) ℝ) = Q * Matrix.diagonal lam * Qᵀ) :
    matDirDeriv (F ∘ matrixFun g) X H =
        matDirDeriv F (matrixFun g X) (symmSpecFirstDeriv g Q lam H) ∧
      matDirDeriv2 (F ∘ matrixFun g) X H H =
        matDirDeriv2 F (matrixFun g X)
          (symmSpecFirstDeriv g Q lam H) (symmSpecFirstDeriv g Q lam H) +
        matDirDeriv F (matrixFun g X) (symmSpecSecondDeriv g Q lam H) := by
  obtain ⟨h1, h2⟩ := chain_rule_matrixFun hF hg X H
  rw [matDirDeriv_matrixFun_eq_symmSpecFirstDeriv hg X H hQ lam hX] at h1 h2
  rw [vecDirDeriv2_matrixFun_eq_symmSpecSecondDeriv hg X H hQ lam hX] at h2
  exact ⟨h1, h2⟩

/-- Explicit Frobenius inner-product and divided-difference form of the first- and second-order
chain rule for $F \circ \mathrm{matrixFun}\, g$. -/
theorem chain_rule_matrixFun_spectral_inner {n : ℕ} {F : symmSubmodule n → ℝ} {g : ℝ → ℝ}
    (hF : ContDiff ℝ 2 F) (hg : ContDiff ℝ 2 g) (X H : symmSubmodule n)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (lam : Fin n → ℝ) (hX : (X : Matrix (Fin n) (Fin n) ℝ) = Q * Matrix.diagonal lam * Qᵀ) :
    matDirDeriv (F ∘ matrixFun g) X H =
        ⟪(matGrad F (matrixFun g X) : Matrix (Fin n) (Fin n) ℝ),
          Q * diagFirstDeriv g lam (Qᵀ * (H : Matrix (Fin n) (Fin n) ℝ) * Q) * Qᵀ⟫_ℝ ∧
      matDirDeriv2 (F ∘ matrixFun g) X H H =
        ⟪matHessian F (matrixFun g X) (symmSpecFirstDeriv g Q lam H),
          symmSpecFirstDeriv g Q lam H⟫_ℝ +
        2 * ⟪(matGrad F (matrixFun g X) : Matrix (Fin n) (Fin n) ℝ),
          Q * diagSecondDeriv g lam (Qᵀ * (H : Matrix (Fin n) (Fin n) ℝ) * Q) * Qᵀ⟫_ℝ := by
  obtain ⟨h1, h2⟩ := chain_rule_matrixFun_spectral hF hg X H hQ lam hX
  have hF_diff : DifferentiableAt ℝ F (matrixFun g X) :=
    (hF.differentiable (by decide)) (matrixFun g X)
  refine ⟨?_, ?_⟩
  · rw [h1, matDirDeriv_eq_inner_matGrad hF_diff, Submodule.coe_inner, coe_symmSpecFirstDeriv]
  · rw [h2, matDirDeriv2_def]
    congr 1
    rw [matDirDeriv_eq_inner_matGrad hF_diff, Submodule.coe_inner,
      coe_symmSpecSecondDeriv, real_inner_smul_right]

/-! ### Non-Vacuity Witness on $2 \times 2$ Symmetric Matrices -/

private def witnessDiag2 : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 1

private def witnessSymm2 : symmSubmodule 2 :=
  ⟨Matrix.diagonal witnessDiag2, by
    rw [mem_symmSubmodule_iff, Matrix.IsSymm, Matrix.diagonal_transpose]⟩

private def witnessObj2 (X : symmSubmodule 2) : ℝ := ‖X - witnessSymm2‖ ^ 2

/-- Non-degenerate $2 \times 2$ symmetric-matrix witness confirming joint satisfiability of the
spectral constraint locus and constrained-to-unconstrained minimization hypotheses with distinct
eigenvalues inside $(\alpha, \beta) = (0, 3)$. -/
theorem exists_nondegenerate_transform_problem_witness :
    ∃ (F : symmSubmodule 2 → ℝ) (X_star U_star : symmSubmodule 2),
      (X_star : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ≠ (X_star : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ∧
      ContDiff ℝ 2 F ∧
      X_star ∈ spectralConstraintSet 2 (Set.Ioo 0 3) ∧
      IsMinOn F (spectralConstraintSet 2 (Set.Ioo 0 3)) X_star ∧
      ContDiff ℝ 2 (F ∘ specTransform₇ (n := 2) 0 3) ∧
      specTransform₇ 0 3 U_star = X_star ∧
      IsMinOn (F ∘ specTransform₇ 0 3) Set.univ U_star ∧
      F X_star = F (specTransform₇ 0 3 U_star) := by
  have hF : ContDiff ℝ 2 witnessObj2 :=
    ContDiff.norm_sq ℝ ((contDiff_id (𝕜 := ℝ) (E := symmSubmodule 2)).sub contDiff_const)
  have hspec : spectrum ℝ (witnessSymm2 : Matrix (Fin 2) (Fin 2) ℝ) ⊆ Set.Ioo 0 3 := by
    change spectrum ℝ (Matrix.diagonal witnessDiag2) ⊆ Set.Ioo 0 3
    rw [spectrum_diagonal]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change (2 : ℝ) ∈ Set.Ioo 0 3; norm_num
    · change (1 : ℝ) ∈ Set.Ioo 0 3; norm_num
  have hX_mem : witnessSymm2 ∈ spectralConstraintSet 2 (Set.Ioo 0 3) :=
    mem_spectralConstraintSet_iff_spectrum_subset.mpr hspec
  have hX_min : IsMinOn witnessObj2 (spectralConstraintSet 2 (Set.Ioo 0 3)) witnessSymm2 := by
    rw [isMinOn_iff]
    intro X _
    change ‖witnessSymm2 - witnessSymm2‖ ^ 2 ≤ ‖X - witnessSymm2‖ ^ 2
    rw [sub_self, norm_zero, zero_pow two_ne_zero]
    exact sq_nonneg _
  obtain ⟨hCF, U_star, hU_eq, hU_min, hF_eq⟩ :=
    transform_problem_Ioo hF (by norm_num : (0 : ℝ) < 3) hX_mem hX_min
  have hne : (witnessSymm2 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ≠
      (witnessSymm2 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 := by
    change Matrix.diagonal witnessDiag2 0 0 ≠ Matrix.diagonal witnessDiag2 1 1
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    change (2 : ℝ) ≠ 1
    norm_num
  exact ⟨witnessObj2, witnessSymm2, U_star, hne, hF, hX_mem, hX_min, hCF, hU_eq, hU_min, hF_eq⟩

end Papers.arxiv_2209_01229

end
end
