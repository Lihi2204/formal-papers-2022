module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baptiste Goujaud, Adrien Taylor, Aymeric
   Dieuleveut, "Quadratic minimization: from conjugate gradient to an adaptive Heavy-ball method
   with Polyak step-sizes", arXiv:2210.06367 (v1), https://arxiv.org/abs/2210.06367. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2210_06367.Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spectral Polynomial Inner Products and Active Eigenvalues

Weighted polynomial inner products $\langle \cdot, \cdot \rangle_Q$ and
$\langle \cdot, \cdot \rangle_{XQ}$, spectral expansion in an orthonormal eigenbasis,
root-counting positivity on active eigenvalues $\mathrm{Sp}_{e_0}(H)$, and the finite-step
annihilating residual polynomial from `main.tex`
(`arXiv:2210.06367v1`, lines 381–430).

## Main declarations

- `Papers.arxiv_2210_06367.polyInnerQ`, `Papers.arxiv_2210_06367.polyInnerXQ`:
  weighted polynomial inner products $\langle P, R \rangle_Q$ and $\langle P, R \rangle_{XQ}$.
- `Papers.arxiv_2210_06367.inner_aeval_self_eq_sum_eigenvalues`:
  spectral expansion $\langle v, F(H) v \rangle = \sum_i F(\lambda_i) \langle v, v_i \rangle^2$.
- `Papers.arxiv_2210_06367.activeEigenvalues`,
  `Papers.arxiv_2210_06367.polyInnerXQ_self_pos_of_natDegree_lt`:
  root-counting positivity of $\langle P, P \rangle_{XQ}$ for $\deg P < |\mathrm{Sp}_{e_0}(H)|$.
- `Papers.arxiv_2210_06367.annihilatingResidualPoly`:
  normalized annihilating residual polynomial $\prod_{\mu \in \mathrm{Sp}_{e_0}(H)} (1 - X/\mu)$.

## Source correspondence

- Eq. (8), Section 3 (`main.tex` lines 384–403).
- Eqs. (9)–(10), Section 3 (`main.tex` lines 393–430).

## Formalization Notes

None.
-/

public section

open Polynomial

namespace Papers.arxiv_2210_06367

open scoped InnerProductSpace Matrix

section WeightedInnerProducts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inner_toEuclideanLin_symm' {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (u v : EuclideanSpace ℝ ι) :
    ⟪u, H.toEuclideanLin v⟫_ℝ = ⟪H.toEuclideanLin u, v⟫_ℝ := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : H j i = H i j := by
    have := congr_fun (congr_fun hH i) j
    simpa using this
  rw [hij]
  ring

private lemma inner_pow_toEuclideanLin_symm {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (n : ℕ) (u v : EuclideanSpace ℝ ι) :
    ⟪(H.toEuclideanLin ^ n) u, v⟫_ℝ = ⟪u, (H.toEuclideanLin ^ n) v⟫_ℝ := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih =>
    calc ⟪(H.toEuclideanLin ^ (n + 1)) u, v⟫_ℝ
        = ⟪H.toEuclideanLin ((H.toEuclideanLin ^ n) u), v⟫_ℝ := by
          rw [pow_succ', mul_apply_eq_comp]
      _ = ⟪(H.toEuclideanLin ^ n) u, H.toEuclideanLin v⟫_ℝ :=
          (inner_toEuclideanLin_symm' hH _ _).symm
      _ = ⟪u, (H.toEuclideanLin ^ n) (H.toEuclideanLin v)⟫_ℝ := ih _ _
      _ = ⟪u, (H.toEuclideanLin ^ (n + 1)) v⟫_ℝ := by
          rw [pow_succ, mul_apply_eq_comp]

/-- Self-adjointness of polynomial evaluations $P(H)$ for Hermitian $H$. -/
theorem inner_aeval_symm {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (P : ℝ[X])
    (u v : EuclideanSpace ℝ ι) :
    ⟪(Polynomial.aeval H.toEuclideanLin P) u, v⟫_ℝ =
      ⟪u, (Polynomial.aeval H.toEuclideanLin P) v⟫_ℝ := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    simp only [map_add, LinearMap.add_apply, inner_add_left, inner_add_right, ih₁, ih₂]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp,
      LinearMap.smul_apply, one_apply_eq_self, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    rw [inner_pow_toEuclideanLin_symm hH]

/-- Weighted polynomial inner product
$\langle P, R \rangle_Q = \langle e_0, (P Q R)(H) e_0 \rangle$. -/
noncomputable def polyInnerQ (H : Matrix ι ι ℝ) (Q : ℝ[X]) (e₀ : EuclideanSpace ℝ ι)
    (P R : ℝ[X]) : ℝ :=
  ⟪e₀, (Polynomial.aeval H.toEuclideanLin (P * Q * R)) e₀⟫_ℝ

/-- Definitional expansion of `polyInnerQ`. -/
theorem polyInnerQ_def (H : Matrix ι ι ℝ) (Q : ℝ[X]) (e₀ : EuclideanSpace ℝ ι) (P R : ℝ[X]) :
    polyInnerQ H Q e₀ P R = ⟪e₀, (Polynomial.aeval H.toEuclideanLin (P * Q * R)) e₀⟫_ℝ := by
  rfl

/-- Shifted weighted polynomial inner product
$\langle P, R \rangle_{XQ} = \langle e_0, (P X Q R)(H) e_0 \rangle$. -/
noncomputable def polyInnerXQ (H : Matrix ι ι ℝ) (Q : ℝ[X]) (e₀ : EuclideanSpace ℝ ι)
    (P R : ℝ[X]) : ℝ :=
  ⟪e₀, (Polynomial.aeval H.toEuclideanLin (P * X * Q * R)) e₀⟫_ℝ

/-- Definitional expansion of `polyInnerXQ`. -/
theorem polyInnerXQ_def (H : Matrix ι ι ℝ) (Q : ℝ[X]) (e₀ : EuclideanSpace ℝ ι) (P R : ℝ[X]) :
    polyInnerXQ H Q e₀ P R = ⟪e₀, (Polynomial.aeval H.toEuclideanLin (P * X * Q * R)) e₀⟫_ℝ := by
  rfl

/-- Zero on the left of `polyInnerXQ`. -/
@[simp] theorem polyInnerXQ_zero_left (H : Matrix ι ι ℝ) (Q : ℝ[X]) (e₀ : EuclideanSpace ℝ ι)
    (R : ℝ[X]) :
    polyInnerXQ H Q e₀ 0 R = 0 := by
  simp [polyInnerXQ_def]

/-- Zero on the right of `polyInnerXQ`. -/
@[simp] theorem polyInnerXQ_zero_right (H : Matrix ι ι ℝ) (Q : ℝ[X]) (e₀ : EuclideanSpace ℝ ι)
    (P : ℝ[X]) :
    polyInnerXQ H Q e₀ P 0 = 0 := by
  simp [polyInnerXQ_def]

/-- Left additivity of `polyInnerXQ`. -/
theorem polyInnerXQ_add_left (H : Matrix ι ι ℝ) (Q : ℝ[X]) (e₀ : EuclideanSpace ℝ ι)
    (P₁ P₂ R : ℝ[X]) :
    polyInnerXQ H Q e₀ (P₁ + P₂) R = polyInnerXQ H Q e₀ P₁ R + polyInnerXQ H Q e₀ P₂ R := by
  have hpoly : (P₁ + P₂) * X * Q * R = P₁ * X * Q * R + P₂ * X * Q * R := by ring
  simp only [polyInnerXQ_def, hpoly, map_add, LinearMap.add_apply, inner_add_right]

/-- Left scalar homogeneity of `polyInnerXQ`. -/
theorem polyInnerXQ_smul_left (H : Matrix ι ι ℝ) (Q : ℝ[X]) (e₀ : EuclideanSpace ℝ ι)
    (c : ℝ) (P R : ℝ[X]) :
    polyInnerXQ H Q e₀ (c • P) R = c * polyInnerXQ H Q e₀ P R := by
  have hpoly : (c • P) * X * Q * R = c • (P * X * Q * R) := by
    simp only [smul_mul_assoc]
  simp only [polyInnerXQ_def, hpoly, map_smul, LinearMap.smul_apply, inner_smul_right]

/-- Left subtractivity of `polyInnerXQ`. -/
theorem polyInnerXQ_sub_left (H : Matrix ι ι ℝ) (Q : ℝ[X]) (e₀ : EuclideanSpace ℝ ι)
    (P₁ P₂ R : ℝ[X]) :
    polyInnerXQ H Q e₀ (P₁ - P₂) R = polyInnerXQ H Q e₀ P₁ R - polyInnerXQ H Q e₀ P₂ R := by
  have hpoly : (P₁ - P₂) * X * Q * R = P₁ * X * Q * R - P₂ * X * Q * R := by ring
  simp only [polyInnerXQ_def, hpoly, map_sub, LinearMap.sub_apply, inner_sub_right]

/-- Right additivity of `polyInnerXQ`. -/
theorem polyInnerXQ_add_right (H : Matrix ι ι ℝ) (Q : ℝ[X]) (e₀ : EuclideanSpace ℝ ι)
    (P R₁ R₂ : ℝ[X]) :
    polyInnerXQ H Q e₀ P (R₁ + R₂) = polyInnerXQ H Q e₀ P R₁ + polyInnerXQ H Q e₀ P R₂ := by
  have hpoly : P * X * Q * (R₁ + R₂) = P * X * Q * R₁ + P * X * Q * R₂ := by ring
  simp only [polyInnerXQ_def, hpoly, map_add, LinearMap.add_apply, inner_add_right]

/-- Right scalar homogeneity of `polyInnerXQ`. -/
theorem polyInnerXQ_smul_right (H : Matrix ι ι ℝ) (Q : ℝ[X]) (e₀ : EuclideanSpace ℝ ι)
    (c : ℝ) (P R : ℝ[X]) :
    polyInnerXQ H Q e₀ P (c • R) = c * polyInnerXQ H Q e₀ P R := by
  have hpoly : P * X * Q * (c • R) = c • (P * X * Q * R) := by
    simp only [mul_smul_comm]
  simp only [polyInnerXQ_def, hpoly, map_smul, LinearMap.smul_apply, inner_smul_right]

/-- Right subtractivity of `polyInnerXQ`. -/
theorem polyInnerXQ_sub_right (H : Matrix ι ι ℝ) (Q : ℝ[X]) (e₀ : EuclideanSpace ℝ ι)
    (P R₁ R₂ : ℝ[X]) :
    polyInnerXQ H Q e₀ P (R₁ - R₂) = polyInnerXQ H Q e₀ P R₁ - polyInnerXQ H Q e₀ P R₂ := by
  have hpoly : P * X * Q * (R₁ - R₂) = P * X * Q * R₁ - P * X * Q * R₂ := by ring
  simp only [polyInnerXQ_def, hpoly, map_sub, LinearMap.sub_apply, inner_sub_right]

/-- Symmetry of `polyInnerQ`. -/
theorem polyInnerQ_symm (H : Matrix ι ι ℝ) (Q : ℝ[X]) (e₀ : EuclideanSpace ℝ ι) (P R : ℝ[X]) :
    polyInnerQ H Q e₀ P R = polyInnerQ H Q e₀ R P := by
  simp only [polyInnerQ_def]
  congr 2
  ring

/-- Symmetry of `polyInnerXQ`. -/
theorem polyInnerXQ_symm (H : Matrix ι ι ℝ) (Q : ℝ[X]) (e₀ : EuclideanSpace ℝ ι) (P R : ℝ[X]) :
    polyInnerXQ H Q e₀ P R = polyInnerXQ H Q e₀ R P := by
  simp only [polyInnerXQ_def]
  congr 2
  ring

/-- Bilinearity identity $\langle P_1 + P_2, P_1 + P_2 \rangle_Q =
\langle P_1, P_1 \rangle_Q + 2 \langle P_1, P_2 \rangle_Q + \langle P_2, P_2 \rangle_Q$. -/
theorem polyInnerQ_add_self (H : Matrix ι ι ℝ) (Q : ℝ[X]) (e₀ : EuclideanSpace ℝ ι)
    (P₁ P₂ : ℝ[X]) :
    polyInnerQ H Q e₀ (P₁ + P₂) (P₁ + P₂) =
      polyInnerQ H Q e₀ P₁ P₁ + 2 * polyInnerQ H Q e₀ P₁ P₂ + polyInnerQ H Q e₀ P₂ P₂ := by
  have hpoly : (P₁ + P₂) * Q * (P₁ + P₂) =
      P₁ * Q * P₁ + (P₁ * Q * P₂ + P₁ * Q * P₂) + P₂ * Q * P₂ := by ring
  simp only [polyInnerQ_def, hpoly, map_add, LinearMap.add_apply, inner_add_right]
  ring

/-- Shift identity $\langle P, X R \rangle_Q = \langle P, R \rangle_{XQ}$. -/
theorem polyInnerQ_mul_X_right (H : Matrix ι ι ℝ) (Q : ℝ[X]) (e₀ : EuclideanSpace ℝ ι)
    (P R : ℝ[X]) :
    polyInnerQ H Q e₀ P (X * R) = polyInnerXQ H Q e₀ P R := by
  simp only [polyInnerQ_def, polyInnerXQ_def]
  congr 2
  ring

/-- Commutation of multiplication by $X$ across the two slots of `polyInnerXQ`:
$\langle X P, R \rangle_{XQ} = \langle P, X R \rangle_{XQ}$. -/
theorem polyInnerXQ_mul_X_comm (H : Matrix ι ι ℝ) (Q : ℝ[X]) (e₀ : EuclideanSpace ℝ ι)
    (P R : ℝ[X]) :
    polyInnerXQ H Q e₀ (X * P) R = polyInnerXQ H Q e₀ P (X * R) := by
  simp only [polyInnerXQ_def]
  congr 2
  ring

/-- Rewriting $Q$-weighted squared error along $x - x_\star = P(H) e_0$ as
$\langle P, P \rangle_Q$. -/
theorem qWeightedSqError_aeval_eq_polyInnerQ {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (Q : ℝ[X]) (xStar x e₀ : EuclideanSpace ℝ ι) (P : ℝ[X])
    (hx : x - xStar = (Polynomial.aeval H.toEuclideanLin P) e₀) :
    qWeightedSqError H Q xStar x = polyInnerQ H Q e₀ P P := by
  rw [qWeightedSqError_def, hx, polyInnerQ_def, inner_aeval_symm hH]
  congr 1
  have hmul : P * Q * P = P * (Q * P) := by ring
  rw [hmul, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]

end WeightedInnerProducts

section SpectralPositivity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma toEuclideanLin_eigenvectorBasis {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (j : ι) :
    H.toEuclideanLin (hH.eigenvectorBasis j) =
      (hH.eigenvalues j) • hH.eigenvectorBasis j := by
  ext i
  have hvec := congr_fun (hH.mulVec_eigenvectorBasis j) i
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hvec

private lemma pow_toEuclideanLin_eigenvectorBasis {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (n : ℕ) (j : ι) :
    (H.toEuclideanLin ^ n) (hH.eigenvectorBasis j) =
      ((hH.eigenvalues j) ^ n) • hH.eigenvectorBasis j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, toEuclideanLin_eigenvectorBasis hH, map_smul, ih,
      smul_smul, ← pow_succ']

private lemma aeval_toEuclideanLin_eigenvectorBasis {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (F : ℝ[X]) (j : ι) :
    (Polynomial.aeval H.toEuclideanLin F) (hH.eigenvectorBasis j) =
      (F.eval (hH.eigenvalues j)) • hH.eigenvectorBasis j := by
  induction F using Polynomial.induction_on' with
  | add F₁ F₂ ih₁ ih₂ =>
    simp only [map_add, LinearMap.add_apply, Polynomial.eval_add, add_smul, ih₁, ih₂]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp,
      LinearMap.smul_apply, one_apply_eq_self, Polynomial.eval_monomial, mul_smul]
    rw [pow_toEuclideanLin_eigenvectorBasis hH]

/-- Spectral expansion of $\langle v, F(H) v \rangle$ in the orthonormal eigenbasis of a
positive semi-definite matrix $H$. -/
theorem inner_aeval_self_eq_sum_eigenvalues {H : Matrix ι ι ℝ} (hH : H.PosSemidef)
    (v : EuclideanSpace ℝ ι) (F : ℝ[X]) :
    ⟪v, (Polynomial.aeval H.toEuclideanLin F) v⟫_ℝ =
      ∑ i : ι, F.eval (hH.isHermitian.eigenvalues i) *
        (hH.isHermitian.eigenvectorBasis.repr v i) ^ 2 := by
  set b := hH.isHermitian.eigenvectorBasis
  have hv : ∑ j : ι, (b.repr v).ofLp j • b j = v := b.sum_repr v
  conv_lhs => rhs; rw [← hv]
  simp only [map_sum, map_smul, inner_sum, inner_smul_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [aeval_toEuclideanLin_eigenvectorBasis hH.isHermitian, inner_smul_right,
    real_inner_comm, b.repr_apply_apply]
  ring

/-- Spectral expansion of $\langle P, P \rangle_Q$. -/
theorem polyInnerQ_self_eq_sum {H : Matrix ι ι ℝ} (hH : H.PosSemidef)
    (Q : ℝ[X]) (e₀ : EuclideanSpace ℝ ι) (P : ℝ[X]) :
    polyInnerQ H Q e₀ P P =
      ∑ i : ι, Q.eval (hH.isHermitian.eigenvalues i) *
        (P.eval (hH.isHermitian.eigenvalues i)) ^ 2 *
        (hH.isHermitian.eigenvectorBasis.repr e₀ i) ^ 2 := by
  rw [polyInnerQ_def, inner_aeval_self_eq_sum_eigenvalues hH]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Polynomial.eval_mul]
  ring

/-- Spectral expansion of $\langle P, R \rangle_{XQ}$. -/
theorem polyInnerXQ_eq_sum {H : Matrix ι ι ℝ} (hH : H.PosSemidef)
    (Q : ℝ[X]) (e₀ : EuclideanSpace ℝ ι) (P R : ℝ[X]) :
    polyInnerXQ H Q e₀ P R =
      ∑ i : ι, hH.isHermitian.eigenvalues i * Q.eval (hH.isHermitian.eigenvalues i) *
        P.eval (hH.isHermitian.eigenvalues i) * R.eval (hH.isHermitian.eigenvalues i) *
        (hH.isHermitian.eigenvectorBasis.repr e₀ i) ^ 2 := by
  rw [polyInnerXQ_def, inner_aeval_self_eq_sum_eigenvalues hH]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_X]
  ring

/-- Spectral expansion of $\langle P, P \rangle_{XQ}$. -/
theorem polyInnerXQ_self_eq_sum {H : Matrix ι ι ℝ} (hH : H.PosSemidef)
    (Q : ℝ[X]) (e₀ : EuclideanSpace ℝ ι) (P : ℝ[X]) :
    polyInnerXQ H Q e₀ P P =
      ∑ i : ι, hH.isHermitian.eigenvalues i * Q.eval (hH.isHermitian.eigenvalues i) *
        (P.eval (hH.isHermitian.eigenvalues i)) ^ 2 *
        (hH.isHermitian.eigenvectorBasis.repr e₀ i) ^ 2 := by
  rw [polyInnerXQ_eq_sum hH]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma aeval_eq_zero_iff_spectral {H : Matrix ι ι ℝ} (hH : H.PosSemidef)
    (e₀ : EuclideanSpace ℝ ι) (F : ℝ[X]) :
    (Polynomial.aeval H.toEuclideanLin F) e₀ = 0 ↔
      ∀ i : ι, F.eval (hH.isHermitian.eigenvalues i) *
        hH.isHermitian.eigenvectorBasis.repr e₀ i = 0 := by
  set b := hH.isHermitian.eigenvectorBasis
  rw [← b.repr.map_eq_zero_iff]
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · have hi : (b.repr ((Polynomial.aeval H.toEuclideanLin F) e₀)).ofLp i = 0 := by
      rw [h]; rfl
    rw [b.repr_apply_apply, ← inner_aeval_symm hH.isHermitian,
      aeval_toEuclideanLin_eigenvectorBasis hH.isHermitian, inner_smul_left,
      RCLike.conj_to_real] at hi
    rw [b.repr_apply_apply]
    exact hi
  · ext i
    change (b.repr ((Polynomial.aeval H.toEuclideanLin F) e₀)).ofLp i = 0
    rw [b.repr_apply_apply, ← inner_aeval_symm hH.isHermitian,
      aeval_toEuclideanLin_eigenvectorBasis hH.isHermitian, inner_smul_left,
      RCLike.conj_to_real]
    have hi := h i
    rw [b.repr_apply_apply] at hi
    exact hi

/-- Non-negativity of $\langle P, P \rangle_{XQ}$ when $H \succeq 0$ and $Q(\lambda) > 0$ on
$\lambda > 0$. -/
theorem polyInnerXQ_self_nonneg {H : Matrix ι ι ℝ} (hH : H.PosSemidef) {Q : ℝ[X]}
    (hQ : ∀ lam : ℝ, 0 < lam → 0 < Q.eval lam) (e₀ : EuclideanSpace ℝ ι) (P : ℝ[X]) :
    0 ≤ polyInnerXQ H Q e₀ P P := by
  rw [polyInnerXQ_self_eq_sum hH]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  by_cases hμ : hH.isHermitian.eigenvalues i = 0
  · simp [hμ]
  · have hμ_pos : 0 < hH.isHermitian.eigenvalues i :=
      lt_of_le_of_ne (hH.eigenvalues_nonneg i) (Ne.symm hμ)
    have hQ_pos : 0 < Q.eval (hH.isHermitian.eigenvalues i) := hQ _ hμ_pos
    positivity

/-- Kernel characterization of $\langle P, P \rangle_{XQ} = 0$: it holds if and only if
$H P(H) e_0 = 0$. -/
theorem polyInnerXQ_self_eq_zero_iff {H : Matrix ι ι ℝ} (hH : H.PosSemidef) {Q : ℝ[X]}
    (hQ : ∀ lam : ℝ, 0 < lam → 0 < Q.eval lam) (e₀ : EuclideanSpace ℝ ι) (P : ℝ[X]) :
    polyInnerXQ H Q e₀ P P = 0 ↔
      H.toEuclideanLin ((Polynomial.aeval H.toEuclideanLin P) e₀) = 0 := by
  have hlin : H.toEuclideanLin ((Polynomial.aeval H.toEuclideanLin P) e₀) =
      (Polynomial.aeval H.toEuclideanLin (X * P)) e₀ := by
    simp [map_mul]
  rw [hlin, aeval_eq_zero_iff_spectral hH, polyInnerXQ_self_eq_sum hH,
    Finset.sum_eq_zero_iff_of_nonneg]
  · simp only [Finset.mem_univ, forall_true_left, Polynomial.eval_mul, Polynomial.eval_X]
    refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
    · specialize h i
      by_cases hμ : hH.isHermitian.eigenvalues i = 0
      · simp [hμ]
      · have hμ_pos : 0 < hH.isHermitian.eigenvalues i :=
          lt_of_le_of_ne (hH.eigenvalues_nonneg i) (Ne.symm hμ)
        have hQ_ne : Q.eval (hH.isHermitian.eigenvalues i) ≠ 0 := (hQ _ hμ_pos).ne'
        rcases mul_eq_zero.mp h with h1 | hc2
        · rcases mul_eq_zero.mp h1 with h2 | hP2
          · rcases mul_eq_zero.mp h2 with hμ0 | hQ0
            · exact absurd hμ0 hμ
            · exact absurd hQ0 hQ_ne
          · have hP : P.eval (hH.isHermitian.eigenvalues i) = 0 := sq_eq_zero_iff.mp hP2
            simp [hP]
        · have hc : hH.isHermitian.eigenvectorBasis.repr e₀ i = 0 := sq_eq_zero_iff.mp hc2
          simp [hc]
    · have hi := h i
      rcases mul_eq_zero.mp hi with h1 | hc
      · rcases mul_eq_zero.mp h1 with hμ | hP
        · simp [hμ]
        · simp [hP]
      · simp [hc]
  · intro i _
    by_cases hμ : hH.isHermitian.eigenvalues i = 0
    · simp [hμ]
    · have hμ_pos : 0 < hH.isHermitian.eigenvalues i :=
        lt_of_le_of_ne (hH.eigenvalues_nonneg i) (Ne.symm hμ)
      have hQ_pos : 0 < Q.eval (hH.isHermitian.eigenvalues i) := hQ _ hμ_pos
      positivity

/-- Non-negativity of $\langle X R, X R \rangle_Q$ when $H \succeq 0$ and $Q(\lambda) > 0$ on
$\lambda > 0$. -/
theorem polyInnerQ_X_mul_self_nonneg {H : Matrix ι ι ℝ} (hH : H.PosSemidef) {Q : ℝ[X]}
    (hQ : ∀ lam : ℝ, 0 < lam → 0 < Q.eval lam) (e₀ : EuclideanSpace ℝ ι) (R : ℝ[X]) :
    0 ≤ polyInnerQ H Q e₀ (X * R) (X * R) := by
  rw [polyInnerQ_self_eq_sum hH]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  by_cases hμ : hH.isHermitian.eigenvalues i = 0
  · simp [hμ]
  · have hμ_pos : 0 < hH.isHermitian.eigenvalues i :=
      lt_of_le_of_ne (hH.eigenvalues_nonneg i) (Ne.symm hμ)
    have hQ_pos : 0 < Q.eval (hH.isHermitian.eigenvalues i) := hQ _ hμ_pos
    positivity

/-- Kernel characterization of $\langle X R, X R \rangle_Q = 0$: it holds if and only if
$(X R)(H) e_0 = 0$. -/
theorem polyInnerQ_X_mul_self_eq_zero_iff {H : Matrix ι ι ℝ} (hH : H.PosSemidef) {Q : ℝ[X]}
    (hQ : ∀ lam : ℝ, 0 < lam → 0 < Q.eval lam) (e₀ : EuclideanSpace ℝ ι) (R : ℝ[X]) :
    polyInnerQ H Q e₀ (X * R) (X * R) = 0 ↔
      (Polynomial.aeval H.toEuclideanLin (X * R)) e₀ = 0 := by
  have hlin : (Polynomial.aeval H.toEuclideanLin (X * R)) e₀ =
      H.toEuclideanLin ((Polynomial.aeval H.toEuclideanLin R) e₀) := by
    simp [map_mul]
  have hzero_iff : polyInnerQ H Q e₀ (X * R) (X * R) = 0 ↔
      polyInnerXQ H Q e₀ R R = 0 := by
    rw [polyInnerQ_self_eq_sum hH, polyInnerXQ_self_eq_sum hH,
      Finset.sum_eq_zero_iff_of_nonneg, Finset.sum_eq_zero_iff_of_nonneg]
    · simp only [Finset.mem_univ, forall_true_left, Polynomial.eval_mul, Polynomial.eval_X]
      refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
      · have hi := h i
        rcases mul_eq_zero.mp hi with h1 | hc2
        · rcases mul_eq_zero.mp h1 with hQ0 | hXR2
          · simp [hQ0]
          · rcases mul_eq_zero.mp (sq_eq_zero_iff.mp hXR2) with hμ0 | hR0
            · simp [hμ0]
            · simp [hR0]
        · simp [hc2]
      · have hi := h i
        rcases mul_eq_zero.mp hi with h1 | hc2
        · rcases mul_eq_zero.mp h1 with h2 | hR2
          · rcases mul_eq_zero.mp h2 with hμ0 | hQ0
            · simp [hμ0]
            · simp [hQ0]
          · simp [sq_eq_zero_iff.mp hR2]
        · simp [hc2]
    · intro i _
      by_cases hμ : hH.isHermitian.eigenvalues i = 0
      · simp [hμ]
      · have hμ_pos : 0 < hH.isHermitian.eigenvalues i :=
          lt_of_le_of_ne (hH.eigenvalues_nonneg i) (Ne.symm hμ)
        have hQ_pos : 0 < Q.eval (hH.isHermitian.eigenvalues i) := hQ _ hμ_pos
        positivity
    · intro i _
      by_cases hμ : hH.isHermitian.eigenvalues i = 0
      · simp [hμ]
      · have hμ_pos : 0 < hH.isHermitian.eigenvalues i :=
          lt_of_le_of_ne (hH.eigenvalues_nonneg i) (Ne.symm hμ)
        have hQ_pos : 0 < Q.eval (hH.isHermitian.eigenvalues i) := hQ _ hμ_pos
        positivity
  rw [hlin, hzero_iff, polyInnerXQ_self_eq_zero_iff hH hQ]

/-- Set of nonzero eigenvalues of $H$ along which $e_0$ has a nonzero eigenbasis component,
corresponding to $\mathrm{Sp}(H)$ restricted to the Krylov subspace of $e_0$. -/
noncomputable def activeEigenvalues (H : Matrix ι ι ℝ) (hH : H.PosSemidef)
    (e₀ : EuclideanSpace ℝ ι) : Finset ℝ :=
  Finset.image (fun i : ι ↦ hH.isHermitian.eigenvalues i)
    (Finset.univ.filter fun i : ι ↦
      hH.isHermitian.eigenvalues i ≠ 0 ∧ hH.isHermitian.eigenvectorBasis.repr e₀ i ≠ 0)

/-- Definitional expansion of `activeEigenvalues`. -/
theorem activeEigenvalues_def (H : Matrix ι ι ℝ) (hH : H.PosSemidef)
    (e₀ : EuclideanSpace ℝ ι) :
    activeEigenvalues H hH e₀ =
      Finset.image (fun i : ι ↦ hH.isHermitian.eigenvalues i)
        (Finset.univ.filter fun i : ι ↦
          hH.isHermitian.eigenvalues i ≠ 0 ∧ hH.isHermitian.eigenvectorBasis.repr e₀ i ≠ 0) := by
  simp [activeEigenvalues]

/-- The number of active eigenvalues is at most `Fintype.card ι`. -/
theorem activeEigenvalues_card_le (H : Matrix ι ι ℝ) (hH : H.PosSemidef)
    (e₀ : EuclideanSpace ℝ ι) :
    (activeEigenvalues H hH e₀).card ≤ Fintype.card ι := by
  rw [activeEigenvalues_def]
  exact Finset.card_image_le.trans (Finset.card_filter_le _ _)

/-- Non-degeneracy of $\langle \cdot, \cdot \rangle_{XQ}$ on polynomials of degree strictly less
than the number of active eigenvalues. -/
theorem polyInnerXQ_self_pos_of_natDegree_lt {H : Matrix ι ι ℝ} (hH : H.PosSemidef) {Q : ℝ[X]}
    (hQ : ∀ lam : ℝ, 0 < lam → 0 < Q.eval lam) (e₀ : EuclideanSpace ℝ ι) {P : ℝ[X]}
    (hP_ne : P ≠ 0) (hP_deg : P.natDegree < (activeEigenvalues H hH e₀).card) :
    0 < polyInnerXQ H Q e₀ P P := by
  have hnonneg := polyInnerXQ_self_nonneg hH hQ e₀ P
  refine lt_of_le_of_ne hnonneg ?_
  intro hzero
  have hzero' : polyInnerXQ H Q e₀ P P = 0 := hzero.symm
  rw [polyInnerXQ_self_eq_sum hH, Finset.sum_eq_zero_iff_of_nonneg] at hzero'
  · have hsub : activeEigenvalues H hH e₀ ⊆ P.roots.toFinset := by
      intro mu hmu
      rw [activeEigenvalues_def, Finset.mem_image] at hmu
      rcases hmu with ⟨i, hi_mem, rfl⟩
      rw [Finset.mem_filter] at hi_mem
      rcases hi_mem with ⟨_, hμ_ne, hc_ne⟩
      have hterm := hzero' i (Finset.mem_univ i)
      have hμ_pos : 0 < hH.isHermitian.eigenvalues i :=
        lt_of_le_of_ne (hH.eigenvalues_nonneg i) (Ne.symm hμ_ne)
      have hQ_ne : Q.eval (hH.isHermitian.eigenvalues i) ≠ 0 := (hQ _ hμ_pos).ne'
      have hP_eval : P.eval (hH.isHermitian.eigenvalues i) = 0 := by
        rcases mul_eq_zero.mp hterm with h1 | hc2
        · rcases mul_eq_zero.mp h1 with h2 | hP2
          · rcases mul_eq_zero.mp h2 with hμ0 | hQ0
            · exact absurd hμ0 hμ_ne
            · exact absurd hQ0 hQ_ne
          · exact sq_eq_zero_iff.mp hP2
        · exact absurd (sq_eq_zero_iff.mp hc2) hc_ne
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
      exact hP_eval
    have hcard : (activeEigenvalues H hH e₀).card ≤ P.natDegree :=
      (Finset.card_le_card hsub).trans
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P))
    omega
  · intro i _
    by_cases hμ : hH.isHermitian.eigenvalues i = 0
    · simp [hμ]
    · have hμ_pos : 0 < hH.isHermitian.eigenvalues i :=
        lt_of_le_of_ne (hH.eigenvalues_nonneg i) (Ne.symm hμ)
      have hQ_pos : 0 < Q.eval (hH.isHermitian.eigenvalues i) := hQ _ hμ_pos
      positivity

/-- Normalized annihilating residual polynomial
$\prod_{\mu \in \mathrm{Sp}_{e_0}(H)} (1 - X / \mu)$ of degree $|\mathrm{Sp}_{e_0}(H)|$
satisfying $P(0) = 1$ and $P(\mu) = 0$ on all active eigenvalues. -/
noncomputable def annihilatingResidualPoly (H : Matrix ι ι ℝ) (hH : H.PosSemidef)
    (e₀ : EuclideanSpace ℝ ι) : ℝ[X] :=
  let S := activeEigenvalues H hH e₀
  let M := ∏ mu ∈ S, (X - C mu)
  C (M.eval 0)⁻¹ * M

/-- Definitional expansion of `annihilatingResidualPoly`. -/
theorem annihilatingResidualPoly_def (H : Matrix ι ι ℝ) (hH : H.PosSemidef)
    (e₀ : EuclideanSpace ℝ ι) :
    annihilatingResidualPoly H hH e₀ =
      let S := activeEigenvalues H hH e₀
      let M := ∏ mu ∈ S, (X - C mu)
      C (M.eval 0)⁻¹ * M := by
  simp [annihilatingResidualPoly]

private lemma prod_X_sub_C_eval_zero_ne_zero (H : Matrix ι ι ℝ) (hH : H.PosSemidef)
    (e₀ : EuclideanSpace ℝ ι) :
    (∏ mu ∈ activeEigenvalues H hH e₀, (X - C mu)).eval 0 ≠ 0 := by
  rw [Polynomial.eval_prod]
  rw [Finset.prod_ne_zero_iff]
  intro mu hmu
  rw [activeEigenvalues_def, Finset.mem_image] at hmu
  rcases hmu with ⟨i, hi, rfl⟩
  rw [Finset.mem_filter] at hi
  simp [hi.2.1]

/-- The degree of `annihilatingResidualPoly` equals `(activeEigenvalues H hH e₀).card`. -/
theorem annihilatingResidualPoly_natDegree (H : Matrix ι ι ℝ) (hH : H.PosSemidef)
    (e₀ : EuclideanSpace ℝ ι) :
    (annihilatingResidualPoly H hH e₀).natDegree = (activeEigenvalues H hH e₀).card := by
  rw [annihilatingResidualPoly_def]
  dsimp only
  have hM0 : (∏ mu ∈ activeEigenvalues H hH e₀, (X - C mu)).eval 0 ≠ 0 :=
    prod_X_sub_C_eval_zero_ne_zero H hH e₀
  rw [Polynomial.natDegree_C_mul (inv_ne_zero hM0)]
  have hmonic : ∀ mu ∈ activeEigenvalues H hH e₀, (X - C mu : ℝ[X]).Monic :=
    fun mu _ ↦ Polynomial.monic_X_sub_C mu
  rw [Polynomial.natDegree_prod_of_monic _ _ hmonic]
  simp

/-- `annihilatingResidualPoly` evaluates to `1` at `0`. -/
theorem annihilatingResidualPoly_eval_zero (H : Matrix ι ι ℝ) (hH : H.PosSemidef)
    (e₀ : EuclideanSpace ℝ ι) :
    (annihilatingResidualPoly H hH e₀).eval 0 = 1 := by
  rw [annihilatingResidualPoly_def]
  dsimp only
  have hM0 : (∏ mu ∈ activeEigenvalues H hH e₀, (X - C mu)).eval 0 ≠ 0 :=
    prod_X_sub_C_eval_zero_ne_zero H hH e₀
  rw [Polynomial.eval_mul, Polynomial.eval_C, inv_mul_cancel₀ hM0]

/-- `annihilatingResidualPoly` has zero $\langle \cdot, \cdot \rangle_{XQ}$-norm. -/
theorem polyInnerXQ_annihilatingResidualPoly_self {H : Matrix ι ι ℝ} (hH : H.PosSemidef)
    (Q : ℝ[X]) (e₀ : EuclideanSpace ℝ ι) :
    polyInnerXQ H Q e₀ (annihilatingResidualPoly H hH e₀)
      (annihilatingResidualPoly H hH e₀) = 0 := by
  rw [polyInnerXQ_self_eq_sum hH]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hμ : hH.isHermitian.eigenvalues i = 0
  · simp [hμ]
  · by_cases hc : hH.isHermitian.eigenvectorBasis.repr e₀ i = 0
    · simp [hc]
    · have hmem : hH.isHermitian.eigenvalues i ∈ activeEigenvalues H hH e₀ := by
        rw [activeEigenvalues_def, Finset.mem_image]
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hμ, hc⟩, rfl⟩
      have hprod0 :
          (∏ mu ∈ activeEigenvalues H hH e₀, (X - C mu)).eval (hH.isHermitian.eigenvalues i) =
            0 := by
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero hmem (by simp)
      have heval : (annihilatingResidualPoly H hH e₀).eval (hH.isHermitian.eigenvalues i) = 0 := by
        rw [annihilatingResidualPoly_def]
        dsimp only
        rw [Polynomial.eval_mul, hprod0, mul_zero]
      simp [heval]

end SpectralPositivity

end Papers.arxiv_2210_06367
