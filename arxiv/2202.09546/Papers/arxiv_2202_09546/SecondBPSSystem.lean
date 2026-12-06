module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanyang Hu, "Existence and uniqueness of
   solutions to Bogomol'nyi-Prased-Sommerfeld equations on graphs", arXiv:2202.09546,
   https://arxiv.org/abs/2202.09546. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2202_09546.WeightedGraphSobolev

/-!
# The Second BPS Vortex System and Constrained Minimization on Weighted Graphs

This module formalizes the second multi-component Bogomol'nyi-Prasad-Sommerfeld (BPS) vortex
system on connected finite weighted graphs, its upper-triangular Cholesky variational
reformulation, unconstrained and constrained existence and uniqueness theory, and an explicit
benchmark witness on $K_3$ under standard Lean axioms (`arXiv:2202.09546v2`, `BPSairxiv.tex`,
Section 2 and Section 4).

## Main declarations

* `Papers.arxiv_2202_09546.secondCouplingMatrix`,
  `Papers.arxiv_2202_09546.secondCouplingMatrixInv`,
  `Papers.arxiv_2202_09546.secondCouplingMatrix_mul_inv`: gauge-coupling matrix $\hat{A}$ with
  entries $a_{ij} = \frac{1}{N}(\frac{e^2}{2} - \frac{g^2}{2N}) + \delta_{ij}\frac{g^2}{2N}$ and
  its closed-form inverse $\hat{A}^{-1}$ for $e \ne 0$, $g \ne 0$.
* `Papers.arxiv_2202_09546.secondCholeskyMatrix`,
  `Papers.arxiv_2202_09546.secondCholeskyDiag_pos`,
  `Papers.arxiv_2202_09546.transpose_mul_secondCholeskyMatrix`,
  `Papers.arxiv_2202_09546.secondLMatrix`: recursive upper-triangular Cholesky factor $T$
  satisfying $t_{ii} > 0$, $\det T \ne 0$, and $\hat{A} = T^T T$, together with $L = (T^T)^{-1}$.
* `Papers.arxiv_2202_09546.IsSecondBPSSolution`,
  `Papers.arxiv_2202_09546.IsSecondTransformedSolution`,
  `Papers.arxiv_2202_09546.IsSecondCholeskySolution`,
  `Papers.arxiv_2202_09546.secondEnergyFunctional`,
  `Papers.arxiv_2202_09546.secondIntegralConst`: second BPS vortex system, Green-background
  reduction, Cholesky-transformed elliptic system, energy functional $J(\mathbf{v})$, and
  exponential mass constants $q_i$.
* `Papers.arxiv_2202_09546.secondBPS_bound_of_exists_solution`,
  `Papers.arxiv_2202_09546.exists_secondTransformedSolution_of_bound`,
  `Papers.arxiv_2202_09546.exists_secondBPSSolution_of_bound`,
  `Papers.arxiv_2202_09546.secondBPSSolution_unique`,
  `Papers.arxiv_2202_09546.existsUnique_secondBPSSolution_iff`: necessary vortex-number bound,
  variational existence, uniqueness, and sharp characterization for unique solvability.
* `Papers.arxiv_2202_09546.secondConstraintFunctional`,
  `Papers.arxiv_2202_09546.secondConstraintSet`,
  `Papers.arxiv_2202_09546.secondLagrangeMultipliers_eq_zero`,
  `Papers.arxiv_2202_09546.isSecondCholeskySolution_of_lagrangeMultipliers`,
  `Papers.arxiv_2202_09546.meanValue_of_mem_secondConstraintSet`,
  `Papers.arxiv_2202_09546.exists_constrainedMinimizer_secondEnergyFunctional`: constrained
  minimization formulation, automatic vanishing of Lagrange multipliers, mean-value recovery
  formula, and attainment of the constrained infimum.
* `Papers.arxiv_2202_09546.existsUnique_secondBPSSolution_k3_example`: intended-domain
  non-vacuity witness on $K_3$ with $N = 2$, $e = 1$, $g = 2$, $v = 2$, and distinct vortices.

## Source correspondence

* Section 2 second BPS system (Eqs. (4)–(5), `BPSairxiv.tex:122–129`) and Theorem 2.2
  (`BPSairxiv.tex:136–143`): `secondCouplingMatrix`, `IsSecondBPSSolution`,
  `existsUnique_secondBPSSolution_iff`.
* Section 4 background splitting (Eqs. (34)–(37), `BPSairxiv.tex:388–401`), Cholesky factorization
  $H = S^T S$ (Eq. (40), `BPSairxiv.tex:410–428`), Cholesky system (Eqs. (41)–(42),
  `BPSairxiv.tex:431–437`), and functional $J$ (Eq. (43), `BPSairxiv.tex:440–441`):
  `secondBackground`, `IsSecondTransformedSolution`, `secondFVector`, `secondCholeskyAlpha`,
  `secondCholeskyDiag`, `secondCholeskyMatrix`, `secondLMatrix`, `IsSecondCholeskySolution`,
  `secondEnergyFunctional`.
* Section 4 explicit inverse (Eq. (49), `BPSairxiv.tex:468–475`), Lemma 4.1
  (`BPSairxiv.tex:445–450`), and Lemma 4.2 (`BPSairxiv.tex:490–494`):
  `secondCouplingMatrixInv`, `secondIntegralConst`, `graphIntegral_exp_of_isSecondBPSSolution`,
  `secondBPS_bound_of_exists_solution`, `exists_secondTransformedSolution_of_bound`,
  `exists_secondBPSSolution_of_bound`, `secondBPSSolution_unique`.
* Section 4 constrained minimization (Eqs. (65)–(82), `BPSairxiv.tex:567–653`):
  `secondConstraintFunctional`, `secondConstraintSet`, `IsSecondLagrangeCriticalPoint`,
  `secondLagrangeMultipliers_eq_zero`, `isSecondCholeskySolution_of_lagrangeMultipliers`,
  `meanValue_of_mem_secondConstraintSet`, `exists_constrainedMinimizer_secondEnergyFunctional`.

## Formalization Notes

* The hypotheses `he : e ≠ 0` and `hg : g ≠ 0` are made explicit in Theorem 2.2, Lemmas 4.1–4.2,
  and Section 4 results: they are implicitly required in `BPSairxiv.tex` by $(g/e)^2$ in
  Theorem 2.2 (`BPSairxiv.tex:138`), positive definiteness of $H$ (`BPSairxiv.tex:409`), the
  explicit inverse $H^{-1}$ (`BPSairxiv.tex:469`), and $1/g^2, 1/e^2$ (`BPSairxiv.tex:483`).
* The parameter $\theta$ in Eq. (4) and Theorem 2.2 (`BPSairxiv.tex:123, 129, 138`) is
  formalized under the identifier `v`.
-/

public section

namespace Papers.arxiv_2202_09546

open scoped Matrix

/-! ### Coupling matrix $\hat{A}$, closed-form inverse $\hat{A}^{-1}$, and Cholesky factor $T$ -/

/-- Off-diagonal coupling parameter $a = \frac{1}{N}(\frac{e^2}{2} - \frac{g^2}{2N})$. -/
noncomputable def secondOffDiagParam (N : ℕ) (e g : ℝ) : ℝ :=
  (1 / (N : ℝ)) * (e ^ 2 / 2 - g ^ 2 / (2 * (N : ℝ)))

theorem secondOffDiagParam_def (N : ℕ) (e g : ℝ) :
    secondOffDiagParam N e g = (1 / (N : ℝ)) * (e ^ 2 / 2 - g ^ 2 / (2 * (N : ℝ))) := by rfl

/-- Diagonal coupling shift $b = \frac{g^2}{2N}$. -/
noncomputable def secondDiagShift (N : ℕ) (g : ℝ) : ℝ := g ^ 2 / (2 * (N : ℝ))

theorem secondDiagShift_def (N : ℕ) (g : ℝ) :
    secondDiagShift N g = g ^ 2 / (2 * (N : ℝ)) := by rfl

private lemma secondDiagShift_pos {N : ℕ} (hN : 0 < N) {g : ℝ} (hg : g ≠ 0) :
    0 < secondDiagShift N g := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [secondDiagShift_def]; exact div_pos (sq_pos_of_ne_zero hg) (by linarith)

/-- The $N \times N$ coupling matrix $\hat{A} = (a_{ij})$ with entries
$a_{ij} = \frac{1}{N}(\frac{e^2}{2} - \frac{g^2}{2N}) + \delta_{ij}\frac{g^2}{2N}$. -/
noncomputable def secondCouplingMatrix (N : ℕ) (e g : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ (1 / (N : ℝ)) * (e ^ 2 / 2 - g ^ 2 / (2 * (N : ℝ))) +
    (if i = j then 1 else 0) * (g ^ 2 / (2 * (N : ℝ)))

theorem secondCouplingMatrix_def (N : ℕ) (e g : ℝ) :
    secondCouplingMatrix N e g = Matrix.of fun i j ↦
      (1 / (N : ℝ)) * (e ^ 2 / 2 - g ^ 2 / (2 * (N : ℝ))) +
        (if i = j then 1 else 0) * (g ^ 2 / (2 * (N : ℝ))) := by rfl

@[simp, grind =]
theorem secondCouplingMatrix_apply (N : ℕ) (e g : ℝ) (i j : Fin N) :
    secondCouplingMatrix N e g i j = (1 / (N : ℝ)) * (e ^ 2 / 2 - g ^ 2 / (2 * (N : ℝ))) +
      (if i = j then 1 else 0) * (g ^ 2 / (2 * (N : ℝ))) := by rfl

theorem secondCouplingMatrix_apply_eq_params (N : ℕ) (e g : ℝ) (i j : Fin N) :
    secondCouplingMatrix N e g i j =
      secondOffDiagParam N e g + (if i = j then 1 else 0) * secondDiagShift N g := by rfl

@[simp]
theorem secondCouplingMatrix_transpose (N : ℕ) (e g : ℝ) :
    (secondCouplingMatrix N e g).transpose = secondCouplingMatrix N e g := by
  ext i j; simp only [Matrix.transpose_apply, secondCouplingMatrix_apply, eq_comm]

private lemma nat_mul_secondOffDiagParam_add_shift {N : ℕ} (hN : 0 < N) (e g : ℝ) :
    (N : ℝ) * secondOffDiagParam N e g + secondDiagShift N g = e ^ 2 / 2 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [secondOffDiagParam_def, secondDiagShift_def]; field_simp [hN_ne]; ring

/-- Each row of `secondCouplingMatrix N e g` sums to $e^2 / 2$. -/
theorem sum_secondCouplingMatrix_row {N : ℕ} (e g : ℝ) (i : Fin N) :
    ∑ j : Fin N, secondCouplingMatrix N e g i j = e ^ 2 / 2 := by
  have hsum : (∑ j : Fin N, secondCouplingMatrix N e g i j) =
      (N : ℝ) * secondOffDiagParam N e g + secondDiagShift N g := by
    simp only [secondCouplingMatrix_apply_eq_params, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, one_mul]
  rw [hsum, nat_mul_secondOffDiagParam_add_shift i.pos e g]

/-- Explicit closed-form inverse $\hat{A}^{-1}$ of `secondCouplingMatrix N e g`, with entries
$\frac{1}{b(Na + b)}((N - 1)a + b)$ on the diagonal and $\frac{-a}{b(Na + b)}$ off the diagonal. -/
noncomputable def secondCouplingMatrixInv (N : ℕ) (e g : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  let a := secondOffDiagParam N e g
  let b := secondDiagShift N g
  Matrix.of fun i j ↦
    (1 / (b * ((N : ℝ) * a + b))) * if i = j then ((N : ℝ) - 1) * a + b else -a

theorem secondCouplingMatrixInv_def (N : ℕ) (e g : ℝ) :
    secondCouplingMatrixInv N e g = Matrix.of fun i j ↦
      (1 / (secondDiagShift N g * ((N : ℝ) * secondOffDiagParam N e g + secondDiagShift N g))) *
        if i = j then ((N : ℝ) - 1) * secondOffDiagParam N e g + secondDiagShift N g
        else -secondOffDiagParam N e g := by rfl

@[simp, grind =]
theorem secondCouplingMatrixInv_apply (N : ℕ) (e g : ℝ) (i j : Fin N) :
    secondCouplingMatrixInv N e g i j =
      (1 / (secondDiagShift N g * ((N : ℝ) * secondOffDiagParam N e g + secondDiagShift N g))) *
        if i = j then ((N : ℝ) - 1) * secondOffDiagParam N e g + secondDiagShift N g
        else -secondOffDiagParam N e g := by rfl

@[simp]
theorem secondCouplingMatrixInv_transpose (N : ℕ) (e g : ℝ) :
    (secondCouplingMatrixInv N e g).transpose = secondCouplingMatrixInv N e g := by
  ext i j; simp only [Matrix.transpose_apply, secondCouplingMatrixInv_apply, eq_comm]

/-- Right-inverse identity $\hat{A} \hat{A}^{-1} = I_N$ whenever $e \ne 0$ and $g \ne 0$. -/
theorem secondCouplingMatrix_mul_inv {N : ℕ} {e g : ℝ} (he : e ≠ 0) (hg : g ≠ 0) :
    secondCouplingMatrix N e g * secondCouplingMatrixInv N e g = 1 := by
  ext i k
  let a := secondOffDiagParam N e g
  let b := secondDiagShift N g
  have hb_pos : 0 < b := secondDiagShift_pos i.pos hg
  have hNab_pos : 0 < (N : ℝ) * a + b := by
    rw [nat_mul_secondOffDiagParam_add_shift i.pos e g]
    exact div_pos (sq_pos_of_ne_zero he) zero_lt_two
  have hden_ne : b * ((N : ℝ) * a + b) ≠ 0 := (mul_pos hb_pos hNab_pos).ne'
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hrewrite : ∀ j : Fin N,
      secondCouplingMatrix N e g i j * secondCouplingMatrixInv N e g j k =
        (1 / (b * ((N : ℝ) * a + b))) *
          ((if j = k then a * ((N : ℝ) * a + b) else 0) - a ^ 2 +
            (if i = j then (if j = k then b * ((N : ℝ) * a + b) else 0) else 0) -
            (if i = j then b * a else 0)) := fun j ↦ by
    rw [secondCouplingMatrix_apply_eq_params, secondCouplingMatrixInv_apply]
    change (a + (if i = j then 1 else 0) * b) *
      (1 / (b * ((N : ℝ) * a + b)) * if j = k then ((N : ℝ) - 1) * a + b else -a) = _
    split_ifs <;> ring
  simp_rw [hrewrite, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  have hs1 : (∑ j : Fin N, if j = k then a * ((N : ℝ) * a + b) else 0) =
      a * ((N : ℝ) * a + b) := by simp
  have hs2 : (∑ _ : Fin N, a ^ 2) = (N : ℝ) * a ^ 2 := by simp [nsmul_eq_mul]
  have hs3 : (∑ j : Fin N, if i = j then (if j = k then b * ((N : ℝ) * a + b) else 0) else 0) =
      if i = k then b * ((N : ℝ) * a + b) else 0 := by simp
  have hs4 : (∑ j : Fin N, if i = j then b * a else 0) = b * a := by simp
  rw [hs1, hs2, hs3, hs4]
  split_ifs
  · rw [show a * ((N : ℝ) * a + b) - (N : ℝ) * a ^ 2 + b * ((N : ℝ) * a + b) - b * a =
        b * ((N : ℝ) * a + b) by ring]
    exact one_div_mul_cancel hden_ne
  · ring

/-- Left-inverse identity $\hat{A}^{-1} \hat{A} = I_N$ whenever $e \ne 0$ and $g \ne 0$. -/
theorem inv_mul_secondCouplingMatrix {N : ℕ} {e g : ℝ} (he : e ≠ 0) (hg : g ≠ 0) :
    secondCouplingMatrixInv N e g * secondCouplingMatrix N e g = 1 := by
  have htr := congrArg Matrix.transpose (secondCouplingMatrix_mul_inv (N := N) he hg)
  rwa [Matrix.transpose_mul, secondCouplingMatrixInv_transpose, secondCouplingMatrix_transpose,
    Matrix.transpose_one] at htr

/-- Nonsingular inverse formula $(\hat{A})^{-1} = \mathrm{secondCouplingMatrixInv}\,N\,e\,g$. -/
theorem secondCouplingMatrix_inv {N : ℕ} {e g : ℝ} (he : e ≠ 0) (hg : g ≠ 0) :
    (secondCouplingMatrix N e g)⁻¹ = secondCouplingMatrixInv N e g :=
  Matrix.inv_eq_right_inv (secondCouplingMatrix_mul_inv he hg)

/-- Invertibility of the coupling matrix determinant whenever $e \ne 0$ and $g \ne 0$. -/
theorem isUnit_det_secondCouplingMatrix {N : ℕ} {e g : ℝ} (he : e ≠ 0) (hg : g ≠ 0) :
    IsUnit (secondCouplingMatrix N e g).det := by
  have hdet := congrArg Matrix.det (secondCouplingMatrix_mul_inv (N := N) he hg)
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact isUnit_iff_ne_zero.mpr fun h0 ↦ by rw [h0, zero_mul] at hdet; exact zero_ne_one hdet

/-- Recursive off-diagonal row entries $\alpha_k$ of the upper-triangular Cholesky factor $T$ of
`secondCouplingMatrix N e g` for $0$-based row index $k$. -/
noncomputable def secondCholeskyAlpha (N : ℕ) (e g : ℝ) : ℕ → ℝ
  | k =>
    let a := secondOffDiagParam N e g
    let b := secondDiagShift N g
    let s := ∑ r ∈ (Finset.range k).attach, (secondCholeskyAlpha N e g r.1) ^ 2
    (a - s) / Real.sqrt ((a + b) - s)
termination_by k => k
decreasing_by exact Finset.mem_range.mp r.2

theorem secondCholeskyAlpha_eq (N : ℕ) (e g : ℝ) (k : ℕ) :
    secondCholeskyAlpha N e g k =
      (secondOffDiagParam N e g - ∑ r ∈ Finset.range k, (secondCholeskyAlpha N e g r) ^ 2) /
        Real.sqrt ((secondOffDiagParam N e g + secondDiagShift N g) -
          ∑ r ∈ Finset.range k, (secondCholeskyAlpha N e g r) ^ 2) := by
  conv_lhs => rw [secondCholeskyAlpha]
  simp only [Finset.sum_attach (Finset.range k) (fun r ↦ (secondCholeskyAlpha N e g r) ^ 2)]

/-- Diagonal entries $t_{kk} = \sqrt{(a + b) - \sum_{r < k} \alpha_r^2}$ of the Cholesky factor. -/
noncomputable def secondCholeskyDiag (N : ℕ) (e g : ℝ) (k : ℕ) : ℝ :=
  Real.sqrt ((secondOffDiagParam N e g + secondDiagShift N g) -
    ∑ r ∈ Finset.range k, (secondCholeskyAlpha N e g r) ^ 2)

theorem secondCholeskyDiag_def (N : ℕ) (e g : ℝ) (k : ℕ) :
    secondCholeskyDiag N e g k = Real.sqrt ((secondOffDiagParam N e g + secondDiagShift N g) -
      ∑ r ∈ Finset.range k, (secondCholeskyAlpha N e g r) ^ 2) := by rfl

/-- Upper-triangular Cholesky factor $T = (t_{ij})$ of `secondCouplingMatrix N e g`. -/
noncomputable def secondCholeskyMatrix (N : ℕ) (e g : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = j then secondCholeskyDiag N e g i.val
    else if i < j then secondCholeskyAlpha N e g i.val else 0

theorem secondCholeskyMatrix_def (N : ℕ) (e g : ℝ) :
    secondCholeskyMatrix N e g = Matrix.of fun i j ↦
      if i = j then secondCholeskyDiag N e g i.val
      else if i < j then secondCholeskyAlpha N e g i.val else 0 := by rfl

@[simp, grind =]
theorem secondCholeskyMatrix_apply (N : ℕ) (e g : ℝ) (i j : Fin N) :
    secondCholeskyMatrix N e g i j =
      if i = j then secondCholeskyDiag N e g i.val
      else if i < j then secondCholeskyAlpha N e g i.val else 0 := by rfl

/-- The Cholesky factor `secondCholeskyMatrix N e g` is upper triangular. -/
theorem isUpperTriangular_secondCholeskyMatrix (N : ℕ) (e g : ℝ) :
    (secondCholeskyMatrix N e g).IsUpperTriangular := fun i j hij ↦ by
  have hij' : j < i := hij
  simp only [secondCholeskyMatrix_apply, ne_of_gt hij', not_lt_of_gt hij', ↓reduceIte]

private lemma secondDiagShift_add_mul_pos {N : ℕ} (hN : 0 < N) {e g : ℝ} (he : e ≠ 0) (hg : g ≠ 0)
    {m : ℕ} (hm : m ≤ N) :
    0 < secondDiagShift N g + (m : ℝ) * secondOffDiagParam N e g := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hcomb : secondDiagShift N g + (m : ℝ) * secondOffDiagParam N e g =
      (1 - (m : ℝ) / (N : ℝ)) * (g ^ 2 / (2 * (N : ℝ))) + ((m : ℝ) / (N : ℝ)) * (e ^ 2 / 2) := by
    rw [secondDiagShift_def, secondOffDiagParam_def]; field_simp [hN_ne]; ring
  rw [hcomb]
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp only [Nat.cast_zero, zero_div, sub_zero, one_mul, zero_mul, add_zero]
    exact div_pos (sq_pos_of_ne_zero hg) (by linarith)
  · have h1 : 0 ≤ 1 - (m : ℝ) / (N : ℝ) :=
      sub_nonneg.mpr ((div_le_one hN_pos).mpr (Nat.cast_le.mpr hm))
    have h2 := mul_nonneg h1 (div_nonneg (sq_nonneg g) (by linarith : (0 : ℝ) ≤ 2 * (N : ℝ)))
    have h3 := mul_pos (div_pos (Nat.cast_pos.mpr hm_pos) hN_pos)
      (div_pos (sq_pos_of_ne_zero he) zero_lt_two)
    linarith

private lemma secondOffDiagParam_sub_sum_sq_alpha {N : ℕ} (hN : 0 < N) {e g : ℝ}
    (he : e ≠ 0) (hg : g ≠ 0) {k : ℕ} (hk : k ≤ N) :
    secondOffDiagParam N e g - ∑ r ∈ Finset.range k, (secondCholeskyAlpha N e g r) ^ 2 =
      secondOffDiagParam N e g * secondDiagShift N g /
        (secondDiagShift N g + (k : ℝ) * secondOffDiagParam N e g) := by
  let a := secondOffDiagParam N e g
  let b := secondDiagShift N g
  have hb_pos : 0 < b := secondDiagShift_pos hN hg
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, Nat.cast_zero, zero_mul, add_zero]
    exact (mul_div_cancel_right₀ a hb_pos.ne').symm
  | succ k ih =>
    have hk_le : k ≤ N := Nat.le_of_succ_le hk
    have hdk : a - ∑ r ∈ Finset.range k, (secondCholeskyAlpha N e g r) ^ 2 =
        a * b / (b + (k : ℝ) * a) := ih hk_le
    let x : ℝ := b + (k : ℝ) * a
    have hx_pos : 0 < x := secondDiagShift_add_mul_pos hN he hg hk_le
    have hxa_pos : 0 < x + a := by
      have h1 := secondDiagShift_add_mul_pos hN he hg (m := k + 1) hk
      rwa [Nat.cast_add, Nat.cast_one, show b + ((k : ℝ) + 1) * a = x + a by dsimp [x]; ring] at h1
    have hrad_eq : (a + b) - ∑ r ∈ Finset.range k, (secondCholeskyAlpha N e g r) ^ 2 =
        b * (x + a) / x := by
      rw [show (a + b) - ∑ r ∈ Finset.range k, (secondCholeskyAlpha N e g r) ^ 2 =
        b + (a - ∑ r ∈ Finset.range k, (secondCholeskyAlpha N e g r) ^ 2) by ring, hdk]
      change b + a * b / x = b * (x + a) / x
      have hx_ne : x ≠ 0 := hx_pos.ne'; field_simp [hx_ne]
    have hrad_pos : 0 < (a + b) - ∑ r ∈ Finset.range k, (secondCholeskyAlpha N e g r) ^ 2 := by
      rw [hrad_eq]; exact div_pos (mul_pos hb_pos hxa_pos) hx_pos
    rw [Finset.sum_range_succ, ← sub_sub, secondCholeskyAlpha_eq, div_pow,
      Real.sq_sqrt hrad_pos.le]
    change (a - ∑ r ∈ Finset.range k, (secondCholeskyAlpha N e g r) ^ 2) -
        (a - ∑ r ∈ Finset.range k, (secondCholeskyAlpha N e g r) ^ 2) ^ 2 /
          ((a + b) - ∑ r ∈ Finset.range k, (secondCholeskyAlpha N e g r) ^ 2) =
      a * b / (b + ((k + 1 : ℕ) : ℝ) * a)
    rw [hdk, hrad_eq, Nat.cast_add, Nat.cast_one,
      show b + ((k : ℝ) + 1) * a = x + a by dsimp [x]; ring]
    change a * b / x - (a * b / x) ^ 2 / (b * (x + a) / x) = a * b / (x + a)
    have hb_ne := hb_pos.ne'; have hx_ne := hx_pos.ne'; have hxa_ne := hxa_pos.ne'
    field_simp [hb_ne, hx_ne, hxa_ne]; ring

private lemma secondCholeskyRadicand_pos {N : ℕ} (hN : 0 < N) {e g : ℝ}
    (he : e ≠ 0) (hg : g ≠ 0) {k : ℕ} (hk : k < N) :
    0 < (secondOffDiagParam N e g + secondDiagShift N g) -
      ∑ r ∈ Finset.range k, (secondCholeskyAlpha N e g r) ^ 2 := by
  let a := secondOffDiagParam N e g
  let b := secondDiagShift N g
  have hb_pos : 0 < b := secondDiagShift_pos hN hg
  let x : ℝ := b + (k : ℝ) * a
  have hx_pos : 0 < x := secondDiagShift_add_mul_pos hN he hg hk.le
  have hxa_pos : 0 < x + a := by
    have hk1 : k + 1 ≤ N := hk
    have h1 := secondDiagShift_add_mul_pos hN he hg hk1
    rwa [Nat.cast_add, Nat.cast_one, show b + ((k : ℝ) + 1) * a = x + a by dsimp [x]; ring] at h1
  have hrad : (a + b) - ∑ r ∈ Finset.range k, (secondCholeskyAlpha N e g r) ^ 2 =
      b * (x + a) / x := by
    rw [show (a + b) - ∑ r ∈ Finset.range k, (secondCholeskyAlpha N e g r) ^ 2 =
      b + (a - ∑ r ∈ Finset.range k, (secondCholeskyAlpha N e g r) ^ 2) by ring,
      secondOffDiagParam_sub_sum_sq_alpha hN he hg hk.le]
    change b + a * b / x = b * (x + a) / x
    have hx_ne := hx_pos.ne'; field_simp [hx_ne]
  rw [hrad]; exact div_pos (mul_pos hb_pos hxa_pos) hx_pos

/-- Every diagonal entry $t_{ii}$ of `secondCholeskyMatrix N e g` is strictly positive whenever
$e \ne 0$ and $g \ne 0$. -/
theorem secondCholeskyDiag_pos {N : ℕ} {e g : ℝ} (he : e ≠ 0) (hg : g ≠ 0) (i : Fin N) :
    0 < secondCholeskyMatrix N e g i i := by
  simp only [secondCholeskyMatrix_apply, ↓reduceIte, secondCholeskyDiag_def]
  exact Real.sqrt_pos.mpr (secondCholeskyRadicand_pos i.pos he hg i.isLt)

/-- Invertibility of the Cholesky factor determinant whenever $e \ne 0$ and $g \ne 0$. -/
theorem isUnit_det_secondCholeskyMatrix {N : ℕ} {e g : ℝ} (he : e ≠ 0) (hg : g ≠ 0) :
    IsUnit (secondCholeskyMatrix N e g).det := by
  rw [isUnit_iff_ne_zero,
    Matrix.det_of_isUpperTriangular (isUpperTriangular_secondCholeskyMatrix N e g)]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (secondCholeskyDiag_pos he hg i).ne'

private lemma transpose_mul_secondCholeskyMatrix_of_le {N : ℕ} {e g : ℝ}
    (he : e ≠ 0) (hg : g ≠ 0) {i j : Fin N} (hij : i ≤ j) :
    ((secondCholeskyMatrix N e g).transpose * secondCholeskyMatrix N e g) i j =
      secondCouplingMatrix N e g i j := by
  let T := secondCholeskyMatrix N e g
  rw [Matrix.mul_apply]
  have hfilter : (∑ r : Fin N, T.transpose i r * T r j) =
      ∑ r ∈ Finset.univ.filter (· ≤ i), T r i * T r j := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.transpose_apply]; split_ifs with hle
    · rfl
    · dsimp only [T]; rw [isUpperTriangular_secondCholeskyMatrix N e g (lt_of_not_ge hle), zero_mul]
  have hsplit_set : Finset.univ.filter (· ≤ i) = insert i (Finset.univ.filter (· < i)) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      le_iff_lt_or_eq, eq_comm, or_comm]
  rw [hfilter, hsplit_set, Finset.sum_insert (by simp)]
  have hlt_sum : (∑ r ∈ Finset.univ.filter (· < i), T r i * T r j) =
      ∑ r ∈ Finset.range i.val, (secondCholeskyAlpha N e g r) ^ 2 := by
    have hcongr : (∑ r ∈ Finset.univ.filter (· < i), T r i * T r j) =
        ∑ r ∈ Finset.univ.filter (· < i), (secondCholeskyAlpha N e g r.val) ^ 2 :=
      Finset.sum_congr rfl fun r hr ↦ by
        have hri : r < i := (Finset.mem_filter.mp hr).2
        have hrj : r < j := lt_of_lt_of_le hri hij
        simp only [T, secondCholeskyMatrix_apply, hri.ne, hrj.ne, hri, hrj, ↓reduceIte, sq]
    rw [hcongr]
    exact Finset.sum_bij (fun (r : Fin N) _ ↦ r.val)
      (fun r hr ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hr).2) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, lt_trans (Finset.mem_range.mp hm) i.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hlt_sum]
  rcases eq_or_lt_of_le hij with rfl | hlt
  · have hrad_pos := secondCholeskyRadicand_pos i.pos he hg i.isLt
    simp only [T, secondCholeskyMatrix_apply, ↓reduceIte, ← sq, secondCholeskyDiag_def,
      Real.sq_sqrt hrad_pos.le, secondCouplingMatrix_apply_eq_params, one_mul]
    ring
  · have hdiag_pos : 0 < secondCholeskyDiag N e g i.val := by
      simpa only [secondCholeskyMatrix_apply, ↓reduceIte] using secondCholeskyDiag_pos he hg i
    simp only [T, secondCholeskyMatrix_apply, hlt.ne, hlt, ↓reduceIte,
      secondCouplingMatrix_apply_eq_params, zero_mul, add_zero]
    rw [secondCholeskyAlpha_eq, ← secondCholeskyDiag_def, mul_div_cancel₀ _ hdiag_pos.ne']
    ring

/-- Exact Cholesky factorization $T^T T = \hat{A}$ for all $e \ne 0$ and $g \ne 0$. -/
theorem transpose_mul_secondCholeskyMatrix {N : ℕ} {e g : ℝ} (he : e ≠ 0) (hg : g ≠ 0) :
    (secondCholeskyMatrix N e g).transpose * secondCholeskyMatrix N e g =
      secondCouplingMatrix N e g := by
  ext i j
  rcases le_total i j with hij | hji
  · exact transpose_mul_secondCholeskyMatrix_of_le he hg hij
  · have hsymm : ((secondCholeskyMatrix N e g).transpose * secondCholeskyMatrix N e g) i j =
        ((secondCholeskyMatrix N e g).transpose * secondCholeskyMatrix N e g) j i := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
    rw [hsymm, transpose_mul_secondCholeskyMatrix_of_le he hg hji]
    simp only [secondCouplingMatrix_apply, eq_comm]

/-- Lower-triangular inverse transpose $L = (T^T)^{-1}$ of the Cholesky factor $T$. -/
noncomputable def secondLMatrix (N : ℕ) (e g : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  ((secondCholeskyMatrix N e g).transpose)⁻¹

theorem secondLMatrix_def (N : ℕ) (e g : ℝ) :
    secondLMatrix N e g = ((secondCholeskyMatrix N e g).transpose)⁻¹ := by rfl

/-- The matrix $L = (T^T)^{-1}$ is lower triangular whenever $e \ne 0$ and $g \ne 0$. -/
theorem isLowerTriangular_secondLMatrix {N : ℕ} {e g : ℝ} (he : e ≠ 0) (hg : g ≠ 0) :
    (secondLMatrix N e g).IsLowerTriangular := by
  have hdet : IsUnit ((secondCholeskyMatrix N e g).transpose).det := by
    rw [Matrix.det_transpose]; exact isUnit_det_secondCholeskyMatrix he hg
  let _ : Invertible (secondCholeskyMatrix N e g).transpose := Matrix.invertibleOfIsUnitDet _ hdet
  rw [secondLMatrix_def]
  exact Matrix.blockTriangular_inv_of_blockTriangular
    (isUpperTriangular_secondCholeskyMatrix N e g).transpose

theorem secondLMatrix_mul_transpose {N : ℕ} {e g : ℝ} (he : e ≠ 0) (hg : g ≠ 0) :
    secondLMatrix N e g * (secondCholeskyMatrix N e g).transpose = 1 := by
  have hdet : IsUnit ((secondCholeskyMatrix N e g).transpose).det := by
    rw [Matrix.det_transpose]; exact isUnit_det_secondCholeskyMatrix he hg
  exact Matrix.nonsing_inv_mul _ hdet

theorem transpose_mul_secondLMatrix {N : ℕ} {e g : ℝ} (he : e ≠ 0) (hg : g ≠ 0) :
    (secondCholeskyMatrix N e g).transpose * secondLMatrix N e g = 1 := by
  have hdet : IsUnit ((secondCholeskyMatrix N e g).transpose).det := by
    rw [Matrix.det_transpose]; exact isUnit_det_secondCholeskyMatrix he hg
  exact Matrix.mul_nonsing_inv _ hdet

theorem secondCholeskyMatrix_inv_mul_secondLMatrix {N : ℕ} {e g : ℝ} (he : e ≠ 0) (hg : g ≠ 0) :
    (secondCholeskyMatrix N e g)⁻¹ * secondLMatrix N e g = secondCouplingMatrixInv N e g := by
  rw [← secondCouplingMatrix_inv he hg]; symm; refine Matrix.inv_eq_right_inv ?_
  calc
    secondCouplingMatrix N e g * ((secondCholeskyMatrix N e g)⁻¹ * secondLMatrix N e g) =
        (secondCholeskyMatrix N e g).transpose *
          ((secondCholeskyMatrix N e g * (secondCholeskyMatrix N e g)⁻¹) *
            secondLMatrix N e g) := by
      rw [← transpose_mul_secondCholeskyMatrix he hg]; simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [Matrix.mul_nonsing_inv _ (isUnit_det_secondCholeskyMatrix he hg), Matrix.one_mul,
        transpose_mul_secondLMatrix he hg]

/-! ### Second BPS system, Green background splitting, Cholesky system, and integral identity -/

section SecondBPSDefinitions

variable {V : Type*} [Fintype V]

/-- Solution predicate for the second $N$-component BPS vortex system
$\Delta u_i(x) = \sum_{j=1}^N a_{ij}(e^{u_j(x)} - v^2) + 4\pi \sum_{s=1}^{n_i} \delta_{p_{i,s}}(x)$
on a finite weighted graph. -/
def IsSecondBPSSolution (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    {N : ℕ} (e g v : ℝ) (n : Fin N → ℕ) (p : (i : Fin N) → Fin (n i) → V)
    (u : Fin N → V → ℝ) : Prop :=
  ∀ (i : Fin N) (x : V), graphLaplacian G μ w (u i) x =
    (∑ j : Fin N, secondCouplingMatrix N e g i j * (Real.exp (u j x) - v ^ 2)) +
      4 * Real.pi * ∑ s : Fin (n i), diracMass μ (p i s) x

theorem isSecondBPSSolution_def (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    {N : ℕ} (e g v : ℝ) (n : Fin N → ℕ) (p : (i : Fin N) → Fin (n i) → V) (u : Fin N → V → ℝ) :
    IsSecondBPSSolution G μ w e g v n p u = ∀ (i : Fin N) (x : V),
      graphLaplacian G μ w (u i) x =
        (∑ j : Fin N, secondCouplingMatrix N e g i j * (Real.exp (u j x) - v ^ 2)) +
          4 * Real.pi * ∑ s : Fin (n i), diracMass μ (p i s) x := by rfl

@[simp, grind =]
theorem isSecondBPSSolution_iff (G : SimpleGraph V) (μ : V → ℝ) (w : V → V → ℝ)
    {N : ℕ} (e g v : ℝ) (n : Fin N → ℕ) (p : (i : Fin N) → Fin (n i) → V) (u : Fin N → V → ℝ) :
    IsSecondBPSSolution G μ w e g v n p u ↔ ∀ (i : Fin N) (x : V),
      graphLaplacian G μ w (u i) x =
        (∑ j : Fin N, secondCouplingMatrix N e g i j * (Real.exp (u j x) - v ^ 2)) +
          4 * Real.pi * ∑ s : Fin (n i), diracMass μ (p i s) x := Iff.rfl

/-- Constant source vector $\mathbf{F} = (f_1, \dots, f_N)^T$ with entries
$f_i = \frac{4\pi n_i}{|V|} - v^2 \sum_{j=1}^N a_{ij}$. -/
noncomputable def secondFVector (μ : V → ℝ) {N : ℕ} (e g v : ℝ) (n : Fin N → ℕ) (i : Fin N) : ℝ :=
  4 * Real.pi * (n i : ℝ) / graphVolume μ - v ^ 2 * ∑ j : Fin N, secondCouplingMatrix N e g i j

theorem secondFVector_def (μ : V → ℝ) {N : ℕ} (e g v : ℝ) (n : Fin N → ℕ) (i : Fin N) :
    secondFVector μ e g v n i = 4 * Real.pi * (n i : ℝ) / graphVolume μ -
      v ^ 2 * ∑ j : Fin N, secondCouplingMatrix N e g i j := by rfl

theorem secondFVector_eq (μ : V → ℝ) {N : ℕ} (e g v : ℝ) (n : Fin N → ℕ) (i : Fin N) :
    secondFVector μ e g v n i =
      4 * Real.pi * (n i : ℝ) / graphVolume μ - v ^ 2 * (e ^ 2 / 2) := by
  rw [secondFVector_def, sum_secondCouplingMatrix_row]

section ConnectedGraphDefinitions

variable (G : SimpleGraph V) (hG : G.Connected) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
  {w : V → V → ℝ} (hw_symm : ∀ x y, w x y = w y x) (hw_pos : ∀ x y, G.Adj x y → 0 < w x y)

/-- Canonical mean-zero Green background vector $u^0 = (u_1^0, \dots, u_N^0)$ solving
$\Delta u_i^0 = -\frac{4\pi n_i}{|V|} + 4\pi \sum_{s=1}^{n_i} \delta_{p_{i,s}}$ on $V$. -/
noncomputable def secondBackground {N : ℕ} (n : Fin N → ℕ)
    (p : (i : Fin N) → Fin (n i) → V) (i : Fin N) : V → ℝ :=
  greenBackground G hG hμ hw_symm hw_pos (p i)

theorem secondBackground_def {N : ℕ} (n : Fin N → ℕ)
    (p : (i : Fin N) → Fin (n i) → V) (i : Fin N) :
    secondBackground G hG hμ hw_symm hw_pos n p i =
      greenBackground G hG hμ hw_symm hw_pos (p i) := by rfl

@[simp, grind =]
theorem graphIntegral_secondBackground {N : ℕ} (n : Fin N → ℕ)
    (p : (i : Fin N) → Fin (n i) → V) (i : Fin N) :
    graphIntegral μ (secondBackground G hG hμ hw_symm hw_pos n p i) = 0 := by
  rw [secondBackground_def, graphIntegral_greenBackground]

theorem graphLaplacian_secondBackground {N : ℕ} (n : Fin N → ℕ)
    (p : (i : Fin N) → Fin (n i) → V) (i : Fin N) (x : V) :
    graphLaplacian G μ w (secondBackground G hG hμ hw_symm hw_pos n p i) x =
      -(4 * Real.pi * (n i : ℝ) / graphVolume μ) +
        4 * Real.pi * ∑ s : Fin (n i), diracMass μ (p i s) x := by
  rw [secondBackground_def, graphLaplacian_greenBackground, vortexSource_def]; ring

/-- Solution predicate for the Green-background-shifted system
$\Delta U_i(x) = \sum_{j=1}^N a_{ij}(e^{u_j^0(x) + U_j(x)} - v^2) + \frac{4\pi n_i}{|V|}$. -/
def IsSecondTransformedSolution {N : ℕ} (e g v : ℝ) (n : Fin N → ℕ)
    (p : (i : Fin N) → Fin (n i) → V) (U : Fin N → V → ℝ) : Prop :=
  ∀ (i : Fin N) (x : V), graphLaplacian G μ w (U i) x =
    (∑ j : Fin N, secondCouplingMatrix N e g i j *
      (Real.exp (secondBackground G hG hμ hw_symm hw_pos n p j x + U j x) - v ^ 2)) +
      4 * Real.pi * (n i : ℝ) / graphVolume μ

theorem isSecondTransformedSolution_def {N : ℕ} (e g v : ℝ) (n : Fin N → ℕ)
    (p : (i : Fin N) → Fin (n i) → V) (U : Fin N → V → ℝ) :
    IsSecondTransformedSolution G hG hμ hw_symm hw_pos e g v n p U = ∀ (i : Fin N) (x : V),
      graphLaplacian G μ w (U i) x =
        (∑ j : Fin N, secondCouplingMatrix N e g i j *
          (Real.exp (secondBackground G hG hμ hw_symm hw_pos n p j x + U j x) - v ^ 2)) +
          4 * Real.pi * (n i : ℝ) / graphVolume μ := by rfl

@[simp, grind =]
theorem isSecondTransformedSolution_iff {N : ℕ} (e g v : ℝ) (n : Fin N → ℕ)
    (p : (i : Fin N) → Fin (n i) → V) (U : Fin N → V → ℝ) :
    IsSecondTransformedSolution G hG hμ hw_symm hw_pos e g v n p U ↔ ∀ (i : Fin N) (x : V),
      graphLaplacian G μ w (U i) x =
        (∑ j : Fin N, secondCouplingMatrix N e g i j *
          (Real.exp (secondBackground G hG hμ hw_symm hw_pos n p j x + U j x) - v ^ 2)) +
          4 * Real.pi * (n i : ℝ) / graphVolume μ := Iff.rfl

/-- Equivalence between solving the original second BPS system for $u = u^0 + U$ and solving the
transformed regular system for $U$. -/
theorem isSecondBPSSolution_add_iff {N : ℕ} (e g v : ℝ) (n : Fin N → ℕ)
    (p : (i : Fin N) → Fin (n i) → V) (U : Fin N → V → ℝ) :
    IsSecondBPSSolution G μ w e g v n p
        (fun i x ↦ secondBackground G hG hμ hw_symm hw_pos n p i x + U i x) ↔
      IsSecondTransformedSolution G hG hμ hw_symm hw_pos e g v n p U := by
  simp only [isSecondBPSSolution_iff, isSecondTransformedSolution_iff]
  refine ⟨fun h i x ↦ ?_, fun h i x ↦ ?_⟩
  · have hlap := h i x; rw [graphLaplacian_add, graphLaplacian_secondBackground] at hlap; linarith
  · rw [graphLaplacian_add, graphLaplacian_secondBackground, h i x]; ring

/-- Solution predicate for the Cholesky-transformed system $\Delta \mathbf{v} = T \mathbf{G} +
L \mathbf{F}$, where $\mathbf{G}_j(x) = \exp(u_j^0(x) + (T^T \mathbf{v}(x))_j)$ and
$L = (T^T)^{-1}$. -/
def IsSecondCholeskySolution {N : ℕ} (e g v : ℝ) (n : Fin N → ℕ)
    (p : (i : Fin N) → Fin (n i) → V) (v_vec : Fin N → V → ℝ) : Prop :=
  let u₀ := secondBackground G hG hμ hw_symm hw_pos n p
  let T := secondCholeskyMatrix N e g
  ∀ (i : Fin N) (x : V), graphLaplacian G μ w (v_vec i) x =
    (T *ᵥ (fun j ↦ Real.exp (u₀ j x + (T.transpose *ᵥ (fun k ↦ v_vec k x)) j))) i +
      (secondLMatrix N e g *ᵥ secondFVector μ e g v n) i

theorem isSecondCholeskySolution_def {N : ℕ} (e g v : ℝ) (n : Fin N → ℕ)
    (p : (i : Fin N) → Fin (n i) → V) (v_vec : Fin N → V → ℝ) :
    IsSecondCholeskySolution G hG hμ hw_symm hw_pos e g v n p v_vec = ∀ (i : Fin N) (x : V),
      graphLaplacian G μ w (v_vec i) x =
        (secondCholeskyMatrix N e g *ᵥ
          (fun j ↦ Real.exp (secondBackground G hG hμ hw_symm hw_pos n p j x +
            ((secondCholeskyMatrix N e g).transpose *ᵥ (fun k ↦ v_vec k x)) j))) i +
          (secondLMatrix N e g *ᵥ secondFVector μ e g v n) i := by rfl

@[simp, grind =]
theorem isSecondCholeskySolution_iff {N : ℕ} (e g v : ℝ) (n : Fin N → ℕ)
    (p : (i : Fin N) → Fin (n i) → V) (v_vec : Fin N → V → ℝ) :
    IsSecondCholeskySolution G hG hμ hw_symm hw_pos e g v n p v_vec ↔ ∀ (i : Fin N) (x : V),
      graphLaplacian G μ w (v_vec i) x =
        (secondCholeskyMatrix N e g *ᵥ
          (fun j ↦ Real.exp (secondBackground G hG hμ hw_symm hw_pos n p j x +
            ((secondCholeskyMatrix N e g).transpose *ᵥ (fun k ↦ v_vec k x)) j))) i +
          (secondLMatrix N e g *ᵥ secondFVector μ e g v n) i := Iff.rfl

/-- Equivalence between the Cholesky-transformed system for $\mathbf{v}$ and the transformed
system for $\mathbf{U}(x) = T^T \mathbf{v}(x)$ whenever $e \ne 0$ and $g \ne 0$. -/
theorem isSecondTransformedSolution_mulVec_iff {N : ℕ} {e g : ℝ} (he : e ≠ 0) (hg : g ≠ 0)
    (v : ℝ) (n : Fin N → ℕ) (p : (i : Fin N) → Fin (n i) → V) (v_vec : Fin N → V → ℝ) :
    IsSecondTransformedSolution G hG hμ hw_symm hw_pos e g v n p
        (fun i x ↦ ((secondCholeskyMatrix N e g).transpose *ᵥ (fun k ↦ v_vec k x)) i) ↔
      IsSecondCholeskySolution G hG hμ hw_symm hw_pos e g v n p v_vec := by
  let u₀ := secondBackground G hG hμ hw_symm hw_pos n p
  let T := secondCholeskyMatrix N e g
  let L := secondLMatrix N e g
  let F := secondFVector μ e g v n
  let G_exp : V → Fin N → ℝ := fun x j ↦
    Real.exp (u₀ j x + (T.transpose *ᵥ (fun k ↦ v_vec k x)) j)
  have hlap_lin : ∀ (M : Matrix (Fin N) (Fin N) ℝ) (q : Fin N → V → ℝ) (i : Fin N) (x : V),
      graphLaplacian G μ w (fun y ↦ (M *ᵥ (fun k ↦ q k y)) i) x =
        (M *ᵥ (fun k ↦ graphLaplacian G μ w (q k) x)) i := fun M q i x ↦ by
    change graphLaplacian G μ w (fun y ↦ ∑ k : Fin N, M i k * q k y) x =
      ∑ k : Fin N, M i k * graphLaplacian G μ w (q k) x
    rw [graphLaplacian_sum]
    exact Finset.sum_congr rfl fun k _ ↦ graphLaplacian_smul G μ w (M i k) (q k) x
  have hrhs_vec : ∀ (i : Fin N) (x : V),
      (∑ j : Fin N, secondCouplingMatrix N e g i j * (G_exp x j - v ^ 2)) +
          4 * Real.pi * (n i : ℝ) / graphVolume μ =
        (secondCouplingMatrix N e g *ᵥ G_exp x) i + F i := fun i x ↦ by
    dsimp only [F, Matrix.mulVec, dotProduct]; rw [secondFVector_def]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
  simp only [isSecondTransformedSolution_iff, isSecondCholeskySolution_iff]
  refine ⟨fun hU i x ↦ ?_, fun hv i x ↦ ?_⟩
  · have hvec : (T.transpose *ᵥ (fun k ↦ graphLaplacian G μ w (v_vec k) x)) =
        fun j ↦ (secondCouplingMatrix N e g *ᵥ G_exp x) j + F j := funext fun j ↦ by
      rw [← hlap_lin T.transpose v_vec j x, hU j x]; exact hrhs_vec j x
    have hmul := congrArg (fun u ↦ (L *ᵥ u) i) hvec
    have hlhs : (L *ᵥ (T.transpose *ᵥ (fun k ↦ graphLaplacian G μ w (v_vec k) x))) i =
        graphLaplacian G μ w (v_vec i) x := by
      simp only [L, T, Matrix.mulVec_mulVec, secondLMatrix_mul_transpose he hg, Matrix.one_mulVec]
    have hrhs : (L *ᵥ (fun j ↦ (secondCouplingMatrix N e g *ᵥ G_exp x) j + F j)) i =
        (T *ᵥ G_exp x) i + (L *ᵥ F) i := by
      change (L *ᵥ (secondCouplingMatrix N e g *ᵥ G_exp x + F)) i = _; dsimp only [L, T]
      rw [Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_mulVec,
        ← transpose_mul_secondCholeskyMatrix he hg, ← Matrix.mul_assoc,
        secondLMatrix_mul_transpose he hg, Matrix.one_mul]
    exact hlhs.symm.trans (hmul.trans hrhs)
  · rw [hlap_lin T.transpose v_vec i x, hrhs_vec i x]
    rw [show (fun k ↦ graphLaplacian G μ w (v_vec k) x) =
      fun k ↦ (T *ᵥ G_exp x) k + (L *ᵥ F) k from funext fun k ↦ hv k x]
    change (T.transpose *ᵥ (T *ᵥ G_exp x + L *ᵥ F)) i = _; dsimp only [L, T]
    rw [Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      transpose_mul_secondCholeskyMatrix he hg, transpose_mul_secondLMatrix he hg,
      Matrix.one_mulVec]

/-- Energy functional $J(\mathbf{v})$ associated with the Cholesky-transformed second BPS system. -/
noncomputable def secondEnergyFunctional {N : ℕ} (e g v : ℝ) (n : Fin N → ℕ)
    (p : (i : Fin N) → Fin (n i) → V) (v_vec : Fin N → V → ℝ) : ℝ :=
  let u₀ := secondBackground G hG hμ hw_symm hw_pos n p
  let T := secondCholeskyMatrix N e g
  graphIntegral μ (fun x ↦
    (1 / 2 : ℝ) * (∑ i : Fin N, carrDuChamp G μ w (v_vec i) (v_vec i) x) +
      (∑ i : Fin N, Real.exp (u₀ i x + (T.transpose *ᵥ (fun k ↦ v_vec k x)) i)) +
      ∑ i : Fin N, (secondLMatrix N e g *ᵥ secondFVector μ e g v n) i * v_vec i x)

theorem secondEnergyFunctional_def {N : ℕ} (e g v : ℝ) (n : Fin N → ℕ)
    (p : (i : Fin N) → Fin (n i) → V) (v_vec : Fin N → V → ℝ) :
    secondEnergyFunctional G hG hμ hw_symm hw_pos e g v n p v_vec =
      graphIntegral μ (fun x ↦
        (1 / 2 : ℝ) * (∑ i : Fin N, carrDuChamp G μ w (v_vec i) (v_vec i) x) +
          (∑ i : Fin N, Real.exp (secondBackground G hG hμ hw_symm hw_pos n p i x +
            ((secondCholeskyMatrix N e g).transpose *ᵥ (fun k ↦ v_vec k x)) i)) +
          ∑ i : Fin N, (secondLMatrix N e g *ᵥ secondFVector μ e g v n) i * v_vec i x) := by rfl

/-- Identification of `secondEnergyFunctional` as an instance of `choleskyExpFunctional`. -/
theorem secondEnergyFunctional_eq_choleskyExpFunctional {N : ℕ} (e g v : ℝ) (n : Fin N → ℕ)
    (p : (i : Fin N) → Fin (n i) → V) (v_vec : Fin N → V → ℝ) :
    secondEnergyFunctional G hG hμ hw_symm hw_pos e g v n p v_vec =
      choleskyExpFunctional G μ w (secondCholeskyMatrix N e g).transpose
        (secondBackground G hG hμ hw_symm hw_pos n p)
        (-(secondLMatrix N e g *ᵥ secondFVector μ e g v n)) v_vec := by
  rw [secondEnergyFunctional_def, choleskyExpFunctional_def]
  refine congrArg (graphIntegral μ) (funext fun _ ↦ ?_)
  simp only [Pi.neg_apply, neg_mul, sub_neg_eq_add, Finset.sum_add_distrib, add_assoc]

end ConnectedGraphDefinitions

/-- Prescribed exponential mass constant
$q_i = v^2 |V| + 8\pi (\frac{1}{g^2} - \frac{1}{N e^2}) \sum_{j=1}^N n_j - \frac{8\pi N}{g^2} n_i$.
-/
noncomputable def secondIntegralConst (μ : V → ℝ) {N : ℕ} (e g v : ℝ)
    (n : Fin N → ℕ) (i : Fin N) : ℝ :=
  v ^ 2 * graphVolume μ +
    8 * Real.pi * (1 / g ^ 2 - 1 / ((N : ℝ) * e ^ 2)) * (∑ j : Fin N, (n j : ℝ)) -
    (8 * Real.pi * (N : ℝ) / g ^ 2) * (n i : ℝ)

theorem secondIntegralConst_def (μ : V → ℝ) {N : ℕ} (e g v : ℝ) (n : Fin N → ℕ) (i : Fin N) :
    secondIntegralConst μ e g v n i = v ^ 2 * graphVolume μ +
      8 * Real.pi * (1 / g ^ 2 - 1 / ((N : ℝ) * e ^ 2)) * (∑ j : Fin N, (n j : ℝ)) -
      (8 * Real.pi * (N : ℝ) / g ^ 2) * (n i : ℝ) := by rfl

/-- Representation $q_i = v^2 |V| - 4\pi (\hat{A}^{-1} \mathbf{n})_i$ via the explicit inverse. -/
theorem secondIntegralConst_eq_inv_mulVec (μ : V → ℝ) {N : ℕ} {e g : ℝ} (he : e ≠ 0) (hg : g ≠ 0)
    (v : ℝ) (n : Fin N → ℕ) (i : Fin N) :
    secondIntegralConst μ e g v n i = v ^ 2 * graphVolume μ -
      4 * Real.pi * (secondCouplingMatrixInv N e g *ᵥ (fun j ↦ (n j : ℝ))) i := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.pos.ne'
  let a := secondOffDiagParam N e g
  let b := secondDiagShift N g
  have hinv_n : (secondCouplingMatrixInv N e g *ᵥ (fun j ↦ (n j : ℝ))) i =
      (1 / (b * ((N : ℝ) * a + b))) *
        (((N : ℝ) * a + b) * (n i : ℝ) - a * ∑ j : Fin N, (n j : ℝ)) := by
    simp only [Matrix.mulVec, dotProduct, secondCouplingMatrixInv_apply]
    change (∑ j : Fin N, (1 / (b * ((N : ℝ) * a + b)) *
      if i = j then ((N : ℝ) - 1) * a + b else -a) * (n j : ℝ)) = _
    have hterm : ∀ j : Fin N,
        (1 / (b * ((N : ℝ) * a + b)) * if i = j then ((N : ℝ) - 1) * a + b else -a) * (n j : ℝ) =
          (1 / (b * ((N : ℝ) * a + b))) *
            ((if i = j then ((N : ℝ) * a + b) * (n j : ℝ) else 0) - a * (n j : ℝ)) := fun j ↦ by
      split_ifs <;> ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hinv_n, nat_mul_secondOffDiagParam_add_shift i.pos e g, secondIntegralConst_def]
  change _ = v ^ 2 * graphVolume μ - 4 * Real.pi * (1 / (secondDiagShift N g * (e ^ 2 / 2)) *
    (e ^ 2 / 2 * (n i : ℝ) - secondOffDiagParam N e g * ∑ j : Fin N, (n j : ℝ)))
  rw [secondDiagShift_def, secondOffDiagParam_def]; field_simp [he, hg, hN_ne]; ring

/-- Matrix-vector relation $T \mathbf{q} = -|V| L \mathbf{F}$ on nonempty weighted graphs. -/
theorem secondCholeskyMatrix_mulVec_secondIntegralConst [Nonempty V] {μ : V → ℝ}
    (hμ : ∀ x, 0 < μ x) {N : ℕ} {e g : ℝ} (he : e ≠ 0) (hg : g ≠ 0) (v : ℝ)
    (n : Fin N → ℕ) (i : Fin N) :
    (secondCholeskyMatrix N e g *ᵥ secondIntegralConst μ e g v n) i =
      -graphVolume μ * (secondLMatrix N e g *ᵥ secondFVector μ e g v n) i := by
  have hvol_ne : graphVolume μ ≠ 0 := graphVolume_ne_zero hμ
  let one_vec : Fin N → ℝ := fun _ ↦ 1
  let n_vec : Fin N → ℝ := fun k ↦ (n k : ℝ)
  have hq_vec : secondIntegralConst μ e g v n = (v ^ 2 * graphVolume μ) • one_vec -
      (4 * Real.pi) • (secondCouplingMatrixInv N e g *ᵥ n_vec) := funext fun j ↦ by
    rw [secondIntegralConst_eq_inv_mulVec μ he hg v n j]; simp [one_vec, n_vec]
  have hvol_F : (graphVolume μ) • secondFVector μ e g v n = (4 * Real.pi) • n_vec -
      (v ^ 2 * graphVolume μ) • (secondCouplingMatrix N e g *ᵥ one_vec) := funext fun j ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, secondFVector_def, mul_sub,
      mul_div_cancel₀ _ hvol_ne, one_vec, n_vec, Matrix.mulVec, dotProduct, mul_one]; ring
  have hTA_inv : secondCholeskyMatrix N e g * secondCouplingMatrixInv N e g =
      secondLMatrix N e g := by
    rw [← secondCholeskyMatrix_inv_mul_secondLMatrix he hg, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_det_secondCholeskyMatrix he hg), Matrix.one_mul]
  have hLA : secondLMatrix N e g * secondCouplingMatrix N e g = secondCholeskyMatrix N e g := by
    rw [← transpose_mul_secondCholeskyMatrix he hg, ← Matrix.mul_assoc,
      secondLMatrix_mul_transpose he hg, Matrix.one_mul]
  have hrhs_scale : -graphVolume μ * (secondLMatrix N e g *ᵥ secondFVector μ e g v n) i =
      -(secondLMatrix N e g *ᵥ ((graphVolume μ) • secondFVector μ e g v n)) i := by
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, neg_mul]
  rw [hq_vec, hrhs_scale, hvol_F]
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hTA_inv, hLA,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Equivalence between strict positivity $q_i > 0$ and the vortex-number upper bound. -/
theorem secondIntegralConst_pos_iff (μ : V → ℝ) {N : ℕ} {e g : ℝ} (he : e ≠ 0) (hg : g ≠ 0)
    (v : ℝ) (n : Fin N → ℕ) (i : Fin N) :
    0 < secondIntegralConst μ e g v n i ↔
      (n i : ℝ) < (g ^ 2 * v ^ 2 / (8 * Real.pi * (N : ℝ))) * graphVolume μ +
        (1 / (N : ℝ)) * (1 - (1 / (N : ℝ)) * (g / e) ^ 2) * ∑ j : Fin N, (n j : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr i.pos
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hfac_pos : 0 < 8 * Real.pi * (N : ℝ) / g ^ 2 :=
    div_pos (by positivity) (sq_pos_of_ne_zero hg)
  have hfactor : secondIntegralConst μ e g v n i = (8 * Real.pi * (N : ℝ) / g ^ 2) *
      (((g ^ 2 * v ^ 2 / (8 * Real.pi * (N : ℝ))) * graphVolume μ +
        (1 / (N : ℝ)) * (1 - (1 / (N : ℝ)) * (g / e) ^ 2) * ∑ j : Fin N, (n j : ℝ)) -
        (n i : ℝ)) := by
    rw [secondIntegralConst_def]; field_simp [he, hg, hN_ne, hpi_ne]
  rw [hfactor, mul_pos_iff_of_pos_left hfac_pos, sub_pos]

/-- Exact integral identity $\int_V e^{u_i}\,d\mu = q_i$ for every solution $u$ of the second BPS
system whenever $e \ne 0$ and $g \ne 0$. -/
theorem graphIntegral_exp_of_isSecondBPSSolution {G : SimpleGraph V} {μ : V → ℝ}
    (hμ : ∀ x, 0 < μ x) {w : V → V → ℝ} (hw_symm : ∀ x y, w x y = w y x) {N : ℕ}
    {e g : ℝ} (he : e ≠ 0) (hg : g ≠ 0) {v : ℝ} {n : Fin N → ℕ}
    {p : (i : Fin N) → Fin (n i) → V} {u : Fin N → V → ℝ}
    (hu : IsSecondBPSSolution G μ w e g v n p u) (i : Fin N) :
    graphIntegral μ (fun x ↦ Real.exp (u i x)) = secondIntegralConst μ e g v n i := by
  let d : Fin N → ℝ := fun k ↦ graphIntegral μ (fun x ↦ Real.exp (u k x)) - v ^ 2 * graphVolume μ
  have hA_d : secondCouplingMatrix N e g *ᵥ d = fun j ↦ -4 * Real.pi * (n j : ℝ) :=
    funext fun j ↦ by
      have hint := congrArg (graphIntegral μ) (funext fun x ↦ hu j x)
      rw [graphIntegral_graphLaplacian G hμ hw_symm (u j), graphIntegral_add, graphIntegral_sum,
        graphIntegral_const_mul, graphIntegral_sum_diracMass hμ (p j)] at hint
      have hsum : (∑ k : Fin N,
          graphIntegral μ (fun x ↦ secondCouplingMatrix N e g j k * (Real.exp (u k x) - v ^ 2))) =
          (secondCouplingMatrix N e g *ᵥ d) j := by
        simp only [Matrix.mulVec, dotProduct, d]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [graphIntegral_const_mul, graphIntegral_sub, graphIntegral_const]
      rw [hsum] at hint; linarith
  have hd_eq : d i = -(4 * Real.pi * (secondCouplingMatrixInv N e g *ᵥ (fun j ↦ (n j : ℝ))) i) := by
    have hmul := congrArg (fun z ↦ (secondCouplingMatrixInv N e g *ᵥ z) i) hA_d
    simp only [Matrix.mulVec_mulVec, inv_mul_secondCouplingMatrix he hg, Matrix.one_mulVec] at hmul
    rw [hmul]; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [secondIntegralConst_eq_inv_mulVec μ he hg v n i]; dsimp only [d] at hd_eq; linarith

end SecondBPSDefinitions

/-! ### Necessary bound, variational existence, uniqueness, and sharp characterization -/

/-- Necessary condition for solvability of the second BPS system on a nonempty finite weighted
graph with $e \ne 0$ and $g \ne 0$. -/
theorem secondBPS_bound_of_exists_solution {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {w : V → V → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) {e g : ℝ} (he : e ≠ 0) (hg : g ≠ 0) {v : ℝ}
    {N : ℕ} {n : Fin N → ℕ} {p : (i : Fin N) → Fin (n i) → V}
    (hex : ∃ u, IsSecondBPSSolution G μ w e g v n p u) :
    ∀ i : Fin N,
      (n i : ℝ) < (g ^ 2 * v ^ 2 / (8 * Real.pi * (N : ℝ))) * graphVolume μ +
        (1 / (N : ℝ)) * (1 - (1 / (N : ℝ)) * (g / e) ^ 2) * ∑ j : Fin N, (n j : ℝ) := by
  obtain ⟨u, hu⟩ := hex
  intro i
  rw [← secondIntegralConst_pos_iff μ he hg v n i,
    ← graphIntegral_exp_of_isSecondBPSSolution hμ hw_symm he hg hu i]
  exact graphIntegral_pos_of_pos hμ fun x ↦ Real.exp_pos (u i x)

/-- Global existence of a minimizer of `secondEnergyFunctional` under the vortex-count bound. -/
theorem exists_minimizer_secondEnergyFunctional {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {w : V → V → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) (hw_pos : ∀ x y, G.Adj x y → 0 < w x y)
    {e g : ℝ} (he : e ≠ 0) (hg : g ≠ 0) (v : ℝ) {N : ℕ} (n : Fin N → ℕ)
    (p : (i : Fin N) → Fin (n i) → V) (hbound : ∀ i : Fin N,
      (n i : ℝ) < (g ^ 2 * v ^ 2 / (8 * Real.pi * (N : ℝ))) * graphVolume μ +
        (1 / (N : ℝ)) * (1 - (1 / (N : ℝ)) * (g / e) ^ 2) * ∑ j : Fin N, (n j : ℝ)) :
    ∃ v_min : Fin N → V → ℝ, ∀ v_vec : Fin N → V → ℝ,
      secondEnergyFunctional G hG hμ hw_symm hw_pos e g v n p v_min ≤
        secondEnergyFunctional G hG hμ hw_symm hw_pos e g v n p v_vec := by
  have hV : Nonempty V := hG.nonempty
  let T := secondCholeskyMatrix N e g
  let g_src : Fin N → ℝ := -(secondLMatrix N e g *ᵥ secondFVector μ e g v n)
  have hT_tr_det : IsUnit (T.transpose).det := by
    rw [Matrix.det_transpose]; exact isUnit_det_secondCholeskyMatrix he hg
  have hK : ∀ i : Fin N,
      0 < ∑ j : Fin N, graphVolume μ * (((T.transpose).transpose)⁻¹ i j * g_src j) := fun i ↦ by
    have hK_eq : (∑ j : Fin N, graphVolume μ * (((T.transpose).transpose)⁻¹ i j * g_src j)) =
        secondIntegralConst μ e g v n i := by
      rw [Matrix.transpose_transpose]
      have hrel : (graphVolume μ) • g_src = T *ᵥ secondIntegralConst μ e g v n := funext fun k ↦ by
        simp only [g_src, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
        rw [secondCholeskyMatrix_mulVec_secondIntegralConst hμ he hg v n k]; ring
      have hinv := congrArg (fun z ↦ (T⁻¹ *ᵥ z) i) hrel
      simp only [T, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_det_secondCholeskyMatrix he hg),
        Matrix.one_mulVec] at hinv
      rw [← hinv]; simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hK_eq, secondIntegralConst_pos_iff μ he hg v n i]; exact hbound i
  obtain ⟨v_min, hv_min⟩ := exists_minimizer_choleskyExpFunctional hG hμ hw_symm hw_pos
    T.transpose hT_tr_det (secondBackground G hG hμ hw_symm hw_pos n p) g_src hK
  exact ⟨v_min, fun v_vec ↦ by
    rw [secondEnergyFunctional_eq_choleskyExpFunctional,
      secondEnergyFunctional_eq_choleskyExpFunctional]; exact hv_min v_vec⟩

/-- Any global minimizer of `secondEnergyFunctional` solves `IsSecondCholeskySolution`. -/
theorem isSecondCholeskySolution_of_forall_le_secondEnergyFunctional {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {w : V → V → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) (hw_pos : ∀ x y, G.Adj x y → 0 < w x y)
    {N : ℕ} (e g v : ℝ) (n : Fin N → ℕ) (p : (i : Fin N) → Fin (n i) → V) {v_min : Fin N → V → ℝ}
    (hmin : ∀ v_vec, secondEnergyFunctional G hG hμ hw_symm hw_pos e g v n p v_min ≤
      secondEnergyFunctional G hG hμ hw_symm hw_pos e g v n p v_vec) :
    IsSecondCholeskySolution G hG hμ hw_symm hw_pos e g v n p v_min := fun i x ↦ by
  have hmin' : ∀ v_vec, choleskyExpFunctional G μ w (secondCholeskyMatrix N e g).transpose
      (secondBackground G hG hμ hw_symm hw_pos n p)
      (-(secondLMatrix N e g *ᵥ secondFVector μ e g v n)) v_min ≤
    choleskyExpFunctional G μ w (secondCholeskyMatrix N e g).transpose
      (secondBackground G hG hμ hw_symm hw_pos n p)
      (-(secondLMatrix N e g *ᵥ secondFVector μ e g v n)) v_vec := fun v_vec ↦ by
    rw [← secondEnergyFunctional_eq_choleskyExpFunctional,
      ← secondEnergyFunctional_eq_choleskyExpFunctional]; exact hmin v_vec
  simpa only [Matrix.transpose_transpose, Pi.neg_apply, sub_neg_eq_add] using
    graphLaplacian_eq_of_forall_le_choleskyExpFunctional G hμ hw_symm
      (secondCholeskyMatrix N e g).transpose (secondBackground G hG hμ hw_symm hw_pos n p)
      (-(secondLMatrix N e g *ᵥ secondFVector μ e g v n)) hmin' i x

/-- Uniqueness of solutions to the Cholesky-transformed system whenever $e \ne 0$ and $g \ne 0$. -/
theorem isSecondCholeskySolution_unique {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {w : V → V → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) (hw_pos : ∀ x y, G.Adj x y → 0 < w x y)
    {N : ℕ} {e g : ℝ} (he : e ≠ 0) (hg : g ≠ 0) {v : ℝ} {n : Fin N → ℕ}
    {p : (i : Fin N) → Fin (n i) → V} {v₁ v₂ : Fin N → V → ℝ}
    (hv₁ : IsSecondCholeskySolution G hG hμ hw_symm hw_pos e g v n p v₁)
    (hv₂ : IsSecondCholeskySolution G hG hμ hw_symm hw_pos e g v n p v₂) : v₁ = v₂ := by
  have hT_tr_det : IsUnit ((secondCholeskyMatrix N e g).transpose).det := by
    rw [Matrix.det_transpose]; exact isUnit_det_secondCholeskyMatrix he hg
  refine eq_of_graphLaplacian_eq_choleskyExp G hμ hw_symm hw_pos
    (secondCholeskyMatrix N e g).transpose hT_tr_det
    (secondBackground G hG hμ hw_symm hw_pos n p)
    (-(secondLMatrix N e g *ᵥ secondFVector μ e g v n)) (fun i x ↦ ?_) (fun i x ↦ ?_)
  · simpa only [Matrix.transpose_transpose, Pi.neg_apply, sub_neg_eq_add] using hv₁ i x
  · simpa only [Matrix.transpose_transpose, Pi.neg_apply, sub_neg_eq_add] using hv₂ i x

/-- Sufficient condition for solvability of the transformed regular system under the strict
vortex-count bound on a connected finite weighted graph with $e \ne 0$ and $g \ne 0$. -/
theorem exists_secondTransformedSolution_of_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {w : V → V → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) (hw_pos : ∀ x y, G.Adj x y → 0 < w x y)
    {e g : ℝ} (he : e ≠ 0) (hg : g ≠ 0) (v : ℝ) {N : ℕ} (n : Fin N → ℕ)
    (p : (i : Fin N) → Fin (n i) → V) (hbound : ∀ i : Fin N,
      (n i : ℝ) < (g ^ 2 * v ^ 2 / (8 * Real.pi * (N : ℝ))) * graphVolume μ +
        (1 / (N : ℝ)) * (1 - (1 / (N : ℝ)) * (g / e) ^ 2) * ∑ j : Fin N, (n j : ℝ)) :
    ∃ U, IsSecondTransformedSolution G hG hμ hw_symm hw_pos e g v n p U := by
  obtain ⟨v_min, hv_min⟩ :=
    exists_minimizer_secondEnergyFunctional hG hμ hw_symm hw_pos he hg v n p hbound
  have hv_sol := isSecondCholeskySolution_of_forall_le_secondEnergyFunctional
    G hG hμ hw_symm hw_pos e g v n p hv_min
  exact ⟨fun i x ↦ ((secondCholeskyMatrix N e g).transpose *ᵥ (fun k ↦ v_min k x)) i,
    (isSecondTransformedSolution_mulVec_iff G hG hμ hw_symm hw_pos he hg v n p v_min).mpr hv_sol⟩

/-- Sufficient condition for solvability of the second BPS system under the strict vortex-count
bound on a connected finite weighted graph with $e \ne 0$ and $g \ne 0$. -/
theorem exists_secondBPSSolution_of_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {w : V → V → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) (hw_pos : ∀ x y, G.Adj x y → 0 < w x y)
    {e g : ℝ} (he : e ≠ 0) (hg : g ≠ 0) (v : ℝ)
    {N : ℕ} (n : Fin N → ℕ) (p : (i : Fin N) → Fin (n i) → V)
    (hbound : ∀ i : Fin N,
      (n i : ℝ) < (g ^ 2 * v ^ 2 / (8 * Real.pi * (N : ℝ))) * graphVolume μ +
        (1 / (N : ℝ)) * (1 - (1 / (N : ℝ)) * (g / e) ^ 2) * ∑ j : Fin N, (n j : ℝ)) :
    ∃ u, IsSecondBPSSolution G μ w e g v n p u := by
  obtain ⟨U, hU⟩ :=
    exists_secondTransformedSolution_of_bound hG hμ hw_symm hw_pos he hg v n p hbound
  exact ⟨fun i x ↦ secondBackground G hG hμ hw_symm hw_pos n p i x + U i x,
    (isSecondBPSSolution_add_iff G hG hμ hw_symm hw_pos e g v n p U).mpr hU⟩

/-- Uniqueness of solutions to the second BPS system on any finite weighted graph with positive
vertex measure, symmetric positive edge weights, and $e \ne 0$, $g \ne 0$. -/
theorem secondBPSSolution_unique {V : Type*} [Fintype V] {G : SimpleGraph V}
    {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {w : V → V → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) (hw_pos : ∀ x y, G.Adj x y → 0 < w x y)
    {e g : ℝ} (he : e ≠ 0) (hg : g ≠ 0) {v : ℝ}
    {N : ℕ} {n : Fin N → ℕ} {p : (i : Fin N) → Fin (n i) → V} {u₁ u₂ : Fin N → V → ℝ}
    (hu₁ : IsSecondBPSSolution G μ w e g v n p u₁)
    (hu₂ : IsSecondBPSSolution G μ w e g v n p u₂) :
    u₁ = u₂ := by
  let T := secondCholeskyMatrix N e g
  let L := secondLMatrix N e g
  let d : Fin N → V → ℝ := fun k x ↦ (L *ᵥ (fun i ↦ u₁ i x - u₂ i x)) k
  have hLA : L * secondCouplingMatrix N e g = T := by
    dsimp only [L, T]
    rw [← transpose_mul_secondCholeskyMatrix he hg, ← Matrix.mul_assoc,
      secondLMatrix_mul_transpose he hg, Matrix.one_mul]
  have hlap_d : ∀ (k : Fin N) (x : V),
      graphLaplacian G μ w (d k) x =
        (T *ᵥ (fun j ↦ Real.exp (u₁ j x) - Real.exp (u₂ j x))) k := fun k x ↦ by
    change graphLaplacian G μ w (fun y ↦ ∑ i : Fin N, L k i * (u₁ i y - u₂ i y)) x = _
    rw [graphLaplacian_sum]
    have hdiff : ∀ i : Fin N,
        graphLaplacian G μ w (fun y ↦ u₁ i y - u₂ i y) x =
          (secondCouplingMatrix N e g *ᵥ
            (fun j ↦ Real.exp (u₁ j x) - Real.exp (u₂ j x))) i := fun i ↦ by
      rw [graphLaplacian_sub, hu₁ i x, hu₂ i x, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
      simp only [Matrix.mulVec, dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsum : (∑ i : Fin N, graphLaplacian G μ w (fun y ↦ L k i * (u₁ i y - u₂ i y)) x) =
        (L *ᵥ (secondCouplingMatrix N e g *ᵥ
          (fun j ↦ Real.exp (u₁ j x) - Real.exp (u₂ j x)))) k := by
      simp only [Matrix.mulVec, dotProduct]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsm := graphLaplacian_smul G μ w (L k i) (fun y ↦ u₁ i y - u₂ i y) x
      change graphLaplacian G μ w (fun y ↦ L k i * (u₁ i y - u₂ i y)) x = _ at hsm
      rw [hsm, hdiff i]; rfl
    rw [hsum, Matrix.mulVec_mulVec, hLA]
  have hlhs_nonpos : ∑ k : Fin N, graphIntegral μ (fun x ↦ d k x * graphLaplacian G μ w (d k) x) ≤
      0 := Finset.sum_nonpos fun k _ ↦ by
    rw [graphIntegral_mul_graphLaplacian_eq_neg_carrDuChamp G hμ hw_symm]
    exact neg_nonpos.mpr (graphIntegral_nonneg (fun x ↦ (hμ x).le) fun x ↦
      carrDuChamp_self_nonneg G (d k) (hμ x) fun y hy ↦ (hw_pos x y hy).le)
  have heq_rhs : (∑ k : Fin N, graphIntegral μ (fun x ↦ d k x * graphLaplacian G μ w (d k) x)) =
      ∑ x : V, μ x * ∑ j : Fin N, (u₁ j x - u₂ j x) * (Real.exp (u₁ j x) - Real.exp (u₂ j x)) := by
    simp only [graphIntegral_def]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.mul_sum]; congr 1
    rw [show (∑ k : Fin N, d k x * graphLaplacian G μ w (d k) x) =
      ∑ k : Fin N, d k x * (T *ᵥ (fun j ↦ Real.exp (u₁ j x) - Real.exp (u₂ j x))) k from
      Finset.sum_congr rfl fun k _ ↦ by rw [hlap_d k x]]
    have hTd : ∀ j : Fin N, (∑ k : Fin N, T k j * d k x) = u₁ j x - u₂ j x := fun j ↦ by
      change (T.transpose *ᵥ (fun k ↦ d k x)) j = _
      simp only [d, T, L, Matrix.mulVec_mulVec, transpose_mul_secondLMatrix he hg,
        Matrix.one_mulVec]
    calc
      (∑ k : Fin N, d k x * ∑ j : Fin N, T k j * (Real.exp (u₁ j x) - Real.exp (u₂ j x))) =
          ∑ k : Fin N, ∑ j : Fin N, (T k j * d k x) * (Real.exp (u₁ j x) - Real.exp (u₂ j x)) :=
        Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ j : Fin N, (∑ k : Fin N, T k j * d k x) * (Real.exp (u₁ j x) - Real.exp (u₂ j x)) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
      _ = ∑ j : Fin N, (u₁ j x - u₂ j x) * (Real.exp (u₁ j x) - Real.exp (u₂ j x)) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hTd j]
  have hterm_nn : ∀ (j : Fin N) (x : V),
      0 ≤ (u₁ j x - u₂ j x) * (Real.exp (u₁ j x) - Real.exp (u₂ j x)) := fun j x ↦ by
    rcases le_total (u₂ j x) (u₁ j x) with hle | hle
    · exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (Real.exp_le_exp.mpr hle))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
        (sub_nonpos.mpr (Real.exp_le_exp.mpr hle))
  have hrhs_zero : (∑ x : V, μ x *
      ∑ j : Fin N, (u₁ j x - u₂ j x) * (Real.exp (u₁ j x) - Real.exp (u₂ j x))) = 0 :=
    le_antisymm (by linarith [hlhs_nonpos, heq_rhs])
      (Finset.sum_nonneg fun x _ ↦
        mul_nonneg (hμ x).le (Finset.sum_nonneg fun j _ ↦ hterm_nn j x))
  ext j x
  have hx_zero := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
    mul_nonneg (hμ y).le (Finset.sum_nonneg fun j' _ ↦ hterm_nn j' y)).mp
      hrhs_zero x (Finset.mem_univ x)
  have hj_zero := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hterm_nn j' x).mp
    ((mul_eq_zero.mp hx_zero).resolve_left (hμ x).ne') j (Finset.mem_univ j)
  rcases mul_eq_zero.mp hj_zero with hdiff | hexp_diff
  · exact sub_eq_zero.mp hdiff
  · exact Real.exp_injective (sub_eq_zero.mp hexp_diff)

/-- Necessary and sufficient condition for existence and uniqueness of a solution to the second
$N$-component BPS vortex system on a connected finite weighted graph with $e \ne 0$ and
$g \ne 0$. -/
theorem existsUnique_secondBPSSolution_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x) {w : V → V → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) (hw_pos : ∀ x y, G.Adj x y → 0 < w x y)
    {e g : ℝ} (he : e ≠ 0) (hg : g ≠ 0) (v : ℝ)
    {N : ℕ} (n : Fin N → ℕ) (p : (i : Fin N) → Fin (n i) → V) :
    (∃! u, IsSecondBPSSolution G μ w e g v n p u) ↔
      ∀ i : Fin N,
        (n i : ℝ) < (g ^ 2 * v ^ 2 / (8 * Real.pi * (N : ℝ))) * graphVolume μ +
          (1 / (N : ℝ)) * (1 - (1 / (N : ℝ)) * (g / e) ^ 2) * ∑ j : Fin N, (n j : ℝ) := by
  have hV : Nonempty V := hG.nonempty
  refine ⟨fun ⟨u, hu, _⟩ ↦ secondBPS_bound_of_exists_solution hμ hw_symm he hg ⟨u, hu⟩,
    fun hbound ↦ ?_⟩
  obtain ⟨u, hu⟩ := exists_secondBPSSolution_of_bound hG hμ hw_symm hw_pos he hg v n p hbound
  exact ⟨u, hu, fun u' hu' ↦ secondBPSSolution_unique hμ hw_symm hw_pos he hg hu' hu⟩

/-! ### Constrained minimization approach and vanishing of Lagrange multipliers -/

section ConstrainedMinimization

variable {V : Type*} [Fintype V]

/-- Component exponential constraint functional
$I_i(\mathbf{v}) = \int_V e^{u_i^0(x) + (T^T \mathbf{v}(x))_i}\,d\mu$. -/
noncomputable def secondConstraintFunctional (μ : V → ℝ) {N : ℕ} (u₀ : Fin N → V → ℝ) (e g : ℝ)
    (v_vec : Fin N → V → ℝ) (i : Fin N) : ℝ :=
  graphIntegral μ (fun x ↦
    Real.exp (u₀ i x + ((secondCholeskyMatrix N e g).transpose *ᵥ (fun k ↦ v_vec k x)) i))

theorem secondConstraintFunctional_def (μ : V → ℝ) {N : ℕ} (u₀ : Fin N → V → ℝ) (e g : ℝ)
    (v_vec : Fin N → V → ℝ) (i : Fin N) :
    secondConstraintFunctional μ u₀ e g v_vec i = graphIntegral μ (fun x ↦
      Real.exp (u₀ i x + ((secondCholeskyMatrix N e g).transpose *ᵥ (fun k ↦ v_vec k x)) i)) := by
  rfl

/-- Discrete Jensen lower bound $I_i(\hat{\mathbf{v}}) \ge |V| \exp(\bar{u}_i^0)$ on the mean-zero
fluctuation component. -/
theorem secondConstraintFunctional_zeroMeanPart_ge [Nonempty V] {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
    {N : ℕ} (u₀ : Fin N → V → ℝ) (e g : ℝ) (v_vec : Fin N → V → ℝ) (i : Fin N) :
    graphVolume μ * Real.exp (meanValue μ (u₀ i)) ≤
      secondConstraintFunctional μ u₀ e g (fun k ↦ zeroMeanPart μ (v_vec k)) i := by
  have hj := jensen_exp_graphIntegral hμ
    (fun x ↦ u₀ i x + ((secondCholeskyMatrix N e g).transpose *ᵥ
      (fun k ↦ zeroMeanPart μ (v_vec k) x)) i)
  have hzero : graphIntegral μ (fun x ↦ ((secondCholeskyMatrix N e g).transpose *ᵥ
      (fun k ↦ zeroMeanPart μ (v_vec k) x)) i) = 0 := by
    simp only [Matrix.mulVec, dotProduct]; rw [graphIntegral_sum]
    exact Finset.sum_eq_zero fun _ _ ↦ by
      rw [graphIntegral_const_mul, graphIntegral_zeroMeanPart hμ, mul_zero]
  rwa [graphIntegral_add, hzero, add_zero, ← meanValue_def, ← secondConstraintFunctional_def] at hj

section ConstrainedGraphAPI

variable (G : SimpleGraph V) (hG : G.Connected) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
  {w : V → V → ℝ} (hw_symm : ∀ x y, w x y = w y x) (hw_pos : ∀ x y, G.Adj x y → 0 < w x y)

/-- Constraint manifold $\{\mathbf{v} : \mathrm{Fin}\,N \to V \to \mathbb{R} \mid
\forall i,\, I_i(\mathbf{v}) = q_i\}$ for the constrained minimization problem. -/
def secondConstraintSet {N : ℕ} (e g v : ℝ) (n : Fin N → ℕ)
    (p : (i : Fin N) → Fin (n i) → V) : Set (Fin N → V → ℝ) :=
  {v_vec | ∀ i : Fin N,
    secondConstraintFunctional μ (secondBackground G hG hμ hw_symm hw_pos n p) e g v_vec i =
      secondIntegralConst μ e g v n i}

theorem secondConstraintSet_def {N : ℕ} (e g v : ℝ) (n : Fin N → ℕ)
    (p : (i : Fin N) → Fin (n i) → V) :
    secondConstraintSet G hG hμ hw_symm hw_pos e g v n p = {v_vec | ∀ i : Fin N,
      secondConstraintFunctional μ (secondBackground G hG hμ hw_symm hw_pos n p) e g v_vec i =
        secondIntegralConst μ e g v n i} := by rfl

@[simp, grind =]
theorem mem_secondConstraintSet_iff {N : ℕ} (e g v : ℝ) (n : Fin N → ℕ)
    (p : (i : Fin N) → Fin (n i) → V) (v_vec : Fin N → V → ℝ) :
    v_vec ∈ secondConstraintSet G hG hμ hw_symm hw_pos e g v n p ↔ ∀ i : Fin N,
      secondConstraintFunctional μ (secondBackground G hG hμ hw_symm hw_pos n p) e g v_vec i =
        secondIntegralConst μ e g v n i := Iff.rfl

/-- Weak Euler-Lagrange multiplier equation $d_i J(\mathbf{v}) = \sum_{j=1}^N \sigma_j d_i I_j$
tested against arbitrary functions $z_1, \dots, z_N : V \to \mathbb{R}$. -/
def IsSecondLagrangeCriticalPoint {N : ℕ} (e g v : ℝ) (n : Fin N → ℕ)
    (p : (i : Fin N) → Fin (n i) → V) (v_vec : Fin N → V → ℝ) (σ : Fin N → ℝ) : Prop :=
  let u₀ := secondBackground G hG hμ hw_symm hw_pos n p
  let T := secondCholeskyMatrix N e g
  let G_exp : Fin N → V → ℝ := fun j x ↦
    Real.exp (u₀ j x + (T.transpose *ᵥ (fun k ↦ v_vec k x)) j)
  ∀ (i : Fin N) (z : Fin N → V → ℝ),
    graphIntegral μ (fun x ↦ carrDuChamp G μ w (v_vec i) (z i) x +
      ((T *ᵥ (fun j ↦ G_exp j x)) i +
        (secondLMatrix N e g *ᵥ secondFVector μ e g v n) i) * z i x) =
      graphIntegral μ (fun x ↦ (T *ᵥ (fun j ↦ σ j * G_exp j x)) i * z i x)

theorem isSecondLagrangeCriticalPoint_def {N : ℕ} (e g v : ℝ) (n : Fin N → ℕ)
    (p : (i : Fin N) → Fin (n i) → V) (v_vec : Fin N → V → ℝ) (σ : Fin N → ℝ) :
    IsSecondLagrangeCriticalPoint G hG hμ hw_symm hw_pos e g v n p v_vec σ =
      ∀ (i : Fin N) (z : Fin N → V → ℝ),
        graphIntegral μ (fun x ↦ carrDuChamp G μ w (v_vec i) (z i) x +
          ((secondCholeskyMatrix N e g *ᵥ (fun j ↦
            Real.exp (secondBackground G hG hμ hw_symm hw_pos n p j x +
              ((secondCholeskyMatrix N e g).transpose *ᵥ (fun k ↦ v_vec k x)) j))) i +
            (secondLMatrix N e g *ᵥ secondFVector μ e g v n) i) * z i x) =
          graphIntegral μ (fun x ↦ (secondCholeskyMatrix N e g *ᵥ (fun j ↦ σ j *
            Real.exp (secondBackground G hG hμ hw_symm hw_pos n p j x +
              ((secondCholeskyMatrix N e g).transpose *ᵥ (fun k ↦ v_vec k x)) j))) i * z i x) := by
  rfl

@[simp, grind =]
theorem isSecondLagrangeCriticalPoint_iff {N : ℕ} (e g v : ℝ) (n : Fin N → ℕ)
    (p : (i : Fin N) → Fin (n i) → V) (v_vec : Fin N → V → ℝ) (σ : Fin N → ℝ) :
    IsSecondLagrangeCriticalPoint G hG hμ hw_symm hw_pos e g v n p v_vec σ ↔
      ∀ (i : Fin N) (z : Fin N → V → ℝ),
        graphIntegral μ (fun x ↦ carrDuChamp G μ w (v_vec i) (z i) x +
          ((secondCholeskyMatrix N e g *ᵥ (fun j ↦
            Real.exp (secondBackground G hG hμ hw_symm hw_pos n p j x +
              ((secondCholeskyMatrix N e g).transpose *ᵥ (fun k ↦ v_vec k x)) j))) i +
            (secondLMatrix N e g *ᵥ secondFVector μ e g v n) i) * z i x) =
          graphIntegral μ (fun x ↦ (secondCholeskyMatrix N e g *ᵥ (fun j ↦ σ j *
            Real.exp (secondBackground G hG hμ hw_symm hw_pos n p j x +
              ((secondCholeskyMatrix N e g).transpose *ᵥ (fun k ↦ v_vec k x)) j))) i * z i x) :=
  Iff.rfl

end ConstrainedGraphAPI

section ConstrainedTheorems

variable {G : SimpleGraph V} (hG : G.Connected) {μ : V → ℝ} (hμ : ∀ x, 0 < μ x)
  {w : V → V → ℝ} (hw_symm : ∀ x y, w x y = w y x) (hw_pos : ∀ x y, G.Adj x y → 0 < w x y)

/-- Every solution of `IsSecondCholeskySolution` automatically belongs to `secondConstraintSet`. -/
theorem mem_secondConstraintSet_of_isSecondCholeskySolution {N : ℕ} {e g : ℝ}
    (he : e ≠ 0) (hg : g ≠ 0) {v : ℝ} {n : Fin N → ℕ} {p : (i : Fin N) → Fin (n i) → V}
    {v_vec : Fin N → V → ℝ}
    (hv : IsSecondCholeskySolution G hG hμ hw_symm hw_pos e g v n p v_vec) :
    v_vec ∈ secondConstraintSet G hG hμ hw_symm hw_pos e g v n p := by
  have hU_sol :=
    (isSecondTransformedSolution_mulVec_iff G hG hμ hw_symm hw_pos he hg v n p v_vec).mpr hv
  have hu_sol := (isSecondBPSSolution_add_iff G hG hμ hw_symm hw_pos e g v n p _).mpr hU_sol
  exact fun i ↦ graphIntegral_exp_of_isSecondBPSSolution hμ hw_symm he hg hu_sol i

/-- Testing the weak Lagrange multiplier equation with constant functions $z_i \equiv 1$ on
`secondConstraintSet` yields the homogeneous triangular system
$(T (\sigma \odot \mathbf{q}))_i = 0$. -/
theorem secondCholeskyMatrix_mulVec_lagrangeMultipliers_eq_zero {N : ℕ} {e g : ℝ}
    (he : e ≠ 0) (hg : g ≠ 0) {v : ℝ} {n : Fin N → ℕ} {p : (i : Fin N) → Fin (n i) → V}
    {v_vec : Fin N → V → ℝ} {σ : Fin N → ℝ}
    (hv_mem : v_vec ∈ secondConstraintSet G hG hμ hw_symm hw_pos e g v n p)
    (hcrit : IsSecondLagrangeCriticalPoint G hG hμ hw_symm hw_pos e g v n p v_vec σ) (i : Fin N) :
    (secondCholeskyMatrix N e g *ᵥ (fun j ↦ σ j * secondIntegralConst μ e g v n j)) i = 0 := by
  have hV : Nonempty V := hG.nonempty
  let T := secondCholeskyMatrix N e g
  let q := secondIntegralConst μ e g v n
  let G_exp : Fin N → V → ℝ := fun j x ↦
    Real.exp (secondBackground G hG hμ hw_symm hw_pos n p j x +
      (T.transpose *ᵥ (fun k ↦ v_vec k x)) j)
  have htest := hcrit i (fun _ _ ↦ 1)
  have hlhs : graphIntegral μ (fun x ↦ carrDuChamp G μ w (v_vec i) (fun _ ↦ 1) x +
      ((T *ᵥ (fun j ↦ G_exp j x)) i +
        (secondLMatrix N e g *ᵥ secondFVector μ e g v n) i) * 1) = 0 := by
    rw [show (fun x ↦ carrDuChamp G μ w (v_vec i) (fun _ ↦ 1) x +
        ((T *ᵥ (fun j ↦ G_exp j x)) i +
          (secondLMatrix N e g *ᵥ secondFVector μ e g v n) i) * 1) =
      fun x ↦ (∑ j : Fin N, T i j * G_exp j x) +
        (secondLMatrix N e g *ᵥ secondFVector μ e g v n) i from funext fun _ ↦ by
      rw [carrDuChamp_const_right, zero_add, mul_one]; rfl,
      graphIntegral_add, graphIntegral_sum, graphIntegral_const]
    have hTq : (∑ j : Fin N, graphIntegral μ (fun x ↦ T i j * G_exp j x)) = (T *ᵥ q) i := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [graphIntegral_const_mul, ← secondConstraintFunctional_def, hv_mem j]
    rw [hTq, secondCholeskyMatrix_mulVec_secondIntegralConst hμ he hg v n i]; ring
  have hrhs : graphIntegral μ (fun x ↦ (T *ᵥ (fun j ↦ σ j * G_exp j x)) i * 1) =
      (T *ᵥ (fun j ↦ σ j * q j)) i := by
    rw [show (fun x ↦ (T *ᵥ (fun j ↦ σ j * G_exp j x)) i * 1) =
      fun x ↦ ∑ j : Fin N, (T i j * σ j) * G_exp j x from funext fun _ ↦ by
      simp only [mul_one, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring, graphIntegral_sum]
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [graphIntegral_const_mul, ← secondConstraintFunctional_def, hv_mem j, mul_assoc]
  exact hrhs.symm.trans (htest.symm.trans hlhs)

/-- Automatic vanishing of all Lagrange multipliers $\sigma_1 = \dots = \sigma_N = 0$ at any
constrained critical point on `secondConstraintSet` when $q_i > 0$ for all $i$. -/
theorem secondLagrangeMultipliers_eq_zero {N : ℕ} {e g : ℝ} (he : e ≠ 0) (hg : g ≠ 0)
    {v : ℝ} {n : Fin N → ℕ} {p : (i : Fin N) → Fin (n i) → V}
    {v_vec : Fin N → V → ℝ} {σ : Fin N → ℝ}
    (hq : ∀ i : Fin N, 0 < secondIntegralConst μ e g v n i)
    (hv_mem : v_vec ∈ secondConstraintSet G hG hμ hw_symm hw_pos e g v n p)
    (hcrit : IsSecondLagrangeCriticalPoint G hG hμ hw_symm hw_pos e g v n p v_vec σ) :
    σ = 0 := by
  have hvec : secondCholeskyMatrix N e g *ᵥ (fun j ↦ σ j * secondIntegralConst μ e g v n j) = 0 :=
    funext fun i ↦ secondCholeskyMatrix_mulVec_lagrangeMultipliers_eq_zero hG hμ hw_symm hw_pos
      he hg hv_mem hcrit i
  ext j
  have hinv := congrArg (fun u ↦ ((secondCholeskyMatrix N e g)⁻¹ *ᵥ u) j) hvec
  simp only [Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_det_secondCholeskyMatrix he hg),
    Matrix.one_mulVec, Matrix.mulVec_zero, Pi.zero_apply] at hinv
  exact (mul_eq_zero.mp hinv).resolve_right (hq j).ne'

/-- Every constrained critical point satisfying the weak Lagrange multiplier equation solves the
unconstrained Cholesky-transformed PDE system `IsSecondCholeskySolution`. -/
theorem isSecondCholeskySolution_of_lagrangeMultipliers {N : ℕ} {e g : ℝ}
    (he : e ≠ 0) (hg : g ≠ 0) {v : ℝ} {n : Fin N → ℕ} {p : (i : Fin N) → Fin (n i) → V}
    {v_vec : Fin N → V → ℝ} {σ : Fin N → ℝ}
    (hq : ∀ i : Fin N, 0 < secondIntegralConst μ e g v n i)
    (hv_mem : v_vec ∈ secondConstraintSet G hG hμ hw_symm hw_pos e g v n p)
    (hcrit : IsSecondLagrangeCriticalPoint G hG hμ hw_symm hw_pos e g v n p v_vec σ) :
    IsSecondCholeskySolution G hG hμ hw_symm hw_pos e g v n p v_vec := by
  have hσ : σ = 0 :=
    secondLagrangeMultipliers_eq_zero hG hμ hw_symm hw_pos he hg hq hv_mem hcrit
  subst hσ; intro i x
  let rhs : V → ℝ := fun y ↦
    (secondCholeskyMatrix N e g *ᵥ (fun j ↦
      Real.exp (secondBackground G hG hμ hw_symm hw_pos n p j y +
        ((secondCholeskyMatrix N e g).transpose *ᵥ (fun k ↦ v_vec k y)) j))) i +
      (secondLMatrix N e g *ᵥ secondFVector μ e g v n) i
  suffices hzero : ∀ y : V, -graphLaplacian G μ w (v_vec i) y + rhs y = 0 by linarith [hzero x]
  refine (graphIntegral_eq_zero_iff_forall_eq_zero hμ).mp fun ψ ↦ ?_
  have htest := hcrit i (fun _ ↦ ψ)
  have hrhs0 : graphIntegral μ (fun y ↦
      (secondCholeskyMatrix N e g *ᵥ (fun j ↦ (0 : Fin N → ℝ) j *
        Real.exp (secondBackground G hG hμ hw_symm hw_pos n p j y +
          ((secondCholeskyMatrix N e g).transpose *ᵥ (fun k ↦ v_vec k y)) j))) i * ψ y) = 0 := by
    simp [Matrix.mulVec, dotProduct]
  rw [hrhs0, graphIntegral_add,
    ← neg_neg (graphIntegral μ (carrDuChamp G μ w (v_vec i) ψ)),
    ← graphIntegral_graphLaplacian_mul_eq_neg_carrDuChamp G hμ hw_symm (v_vec i) ψ,
    ← graphIntegral_neg, ← graphIntegral_add] at htest
  rwa [show (fun y ↦ -(graphLaplacian G μ w (v_vec i) y * ψ y) + rhs y * ψ y) =
    fun y ↦ (-graphLaplacian G μ w (v_vec i) y + rhs y) * ψ y from funext fun _ ↦ by ring] at htest

/-- Explicit mean-value recovery formula $\bar{v}_i = \sum_j l_{ij}(\log q_j - \log I_j(\hat{v}))$
for any $\mathbf{v} \in \mathrm{secondConstraintSet}$ in terms of its mean-zero fluctuation
$\hat{\mathbf{v}}$. -/
theorem meanValue_of_mem_secondConstraintSet {N : ℕ} {e g : ℝ} (he : e ≠ 0) (hg : g ≠ 0)
    {v : ℝ} {n : Fin N → ℕ} {p : (i : Fin N) → Fin (n i) → V} {v_vec : Fin N → V → ℝ}
    (hq : ∀ j : Fin N, 0 < secondIntegralConst μ e g v n j)
    (hv_mem : v_vec ∈ secondConstraintSet G hG hμ hw_symm hw_pos e g v n p) (i : Fin N) :
    meanValue μ (v_vec i) =
      ∑ j : Fin N, secondLMatrix N e g i j *
        (Real.log (secondIntegralConst μ e g v n j) -
          Real.log (secondConstraintFunctional μ (secondBackground G hG hμ hw_symm hw_pos n p)
            e g (fun k ↦ zeroMeanPart μ (v_vec k)) j)) := by
  have hV : Nonempty V := hG.nonempty
  let u₀ := secondBackground G hG hμ hw_symm hw_pos n p
  let T := secondCholeskyMatrix N e g
  let vbar : Fin N → ℝ := fun k ↦ meanValue μ (v_vec k)
  let vhat : Fin N → V → ℝ := fun k ↦ zeroMeanPart μ (v_vec k)
  have hlog_eq : T.transpose *ᵥ vbar = fun j ↦
      Real.log (secondIntegralConst μ e g v n j) -
        Real.log (secondConstraintFunctional μ u₀ e g vhat j) := funext fun j ↦ by
    have hsplit : secondConstraintFunctional μ u₀ e g v_vec j =
        Real.exp ((T.transpose *ᵥ vbar) j) * secondConstraintFunctional μ u₀ e g vhat j := by
      rw [secondConstraintFunctional_def, secondConstraintFunctional_def, ← graphIntegral_const_mul]
      refine congrArg (graphIntegral μ) (funext fun x ↦ ?_)
      rw [← Real.exp_add]; congr 1; simp only [vbar, vhat, Matrix.mulVec, dotProduct]
      calc
        u₀ j x + ∑ k : Fin N, T.transpose j k * v_vec k x =
            u₀ j x + ∑ k : Fin N, T.transpose j k * (meanValue μ (v_vec k) +
              zeroMeanPart μ (v_vec k) x) := by
          congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [← eq_meanValue_add_zeroMeanPart]
        _ = (∑ k : Fin N, T.transpose j k * meanValue μ (v_vec k)) +
            (u₀ j x + ∑ k : Fin N, T.transpose j k * zeroMeanPart μ (v_vec k) x) := by
          simp only [mul_add, Finset.sum_add_distrib]; ring
    have hIhat_pos : 0 < secondConstraintFunctional μ u₀ e g vhat j := by
      rw [secondConstraintFunctional_def]; exact graphIntegral_pos_of_pos hμ fun _ ↦ Real.exp_pos _
    have hexp_eq : Real.exp ((T.transpose *ᵥ vbar) j) =
        secondIntegralConst μ e g v n j / secondConstraintFunctional μ u₀ e g vhat j :=
      (eq_div_iff hIhat_pos.ne').mpr ((hv_mem j).symm.trans hsplit).symm
    have hlog := congrArg Real.log hexp_eq
    rwa [Real.log_exp, Real.log_div (hq j).ne' hIhat_pos.ne'] at hlog
  have hmul := congrArg (fun z ↦ (secondLMatrix N e g *ᵥ z) i) hlog_eq
  simp only [vbar, T, Matrix.mulVec_mulVec, secondLMatrix_mul_transpose he hg,
    Matrix.one_mulVec] at hmul
  simpa only [u₀, vhat, Matrix.mulVec, dotProduct] using hmul

/-- Coercive lower bound on `secondEnergyFunctional` along `secondConstraintSet`:
$J(\mathbf{v}) - \frac{1}{2}\sum_{i=1}^N \int_V |\nabla \hat{v}_i|^2\,d\mu \ge
\sum_{i=1}^N q_i (\log |V| + 1 - \log q_i)$. -/
theorem secondEnergyFunctional_sub_grad_ge_of_mem_secondConstraintSet {N : ℕ} {e g : ℝ}
    (he : e ≠ 0) (hg : g ≠ 0) {v : ℝ} {n : Fin N → ℕ} {p : (i : Fin N) → Fin (n i) → V}
    {v_vec : Fin N → V → ℝ} (hq : ∀ i : Fin N, 0 < secondIntegralConst μ e g v n i)
    (hv_mem : v_vec ∈ secondConstraintSet G hG hμ hw_symm hw_pos e g v n p) :
    (∑ i : Fin N, secondIntegralConst μ e g v n i *
        (Real.log (graphVolume μ) + 1 - Real.log (secondIntegralConst μ e g v n i))) ≤
      secondEnergyFunctional G hG hμ hw_symm hw_pos e g v n p v_vec -
        (1 / 2 : ℝ) * ∑ i : Fin N,
          graphIntegral μ (fun x ↦ (gradLength G μ w (zeroMeanPart μ (v_vec i)) x) ^ 2) := by
  have hV : Nonempty V := hG.nonempty
  have hvol_pos : 0 < graphVolume μ := graphVolume_pos hμ
  let u₀ := secondBackground G hG hμ hw_symm hw_pos n p
  let T := secondCholeskyMatrix N e g
  let q := secondIntegralConst μ e g v n
  let vbar : Fin N → ℝ := fun k ↦ meanValue μ (v_vec k)
  let vhat : Fin N → V → ℝ := fun k ↦ zeroMeanPart μ (v_vec k)
  let d_log : Fin N → ℝ := fun j ↦
    Real.log (q j) - Real.log (secondConstraintFunctional μ u₀ e g vhat j)
  have hdir : (∑ i : Fin N, graphIntegral μ (carrDuChamp G μ w (v_vec i) (v_vec i))) =
      ∑ i : Fin N, graphIntegral μ (fun x ↦ (gradLength G μ w (vhat i) x) ^ 2) :=
    Finset.sum_congr rfl fun i _ ↦ congrArg (graphIntegral μ) (funext fun x ↦ by
      dsimp only [vhat]
      rw [sq_gradLength G _ (hμ x) fun y hy ↦ (hw_pos x y hy).le, carrDuChamp_zeroMeanPart])
  have hTvbar : T.transpose *ᵥ vbar = d_log := by
    have hvbar_eq : vbar = secondLMatrix N e g *ᵥ d_log := funext fun i ↦
      meanValue_of_mem_secondConstraintSet hG hμ hw_symm hw_pos he hg hq hv_mem i
    rw [hvbar_eq]; dsimp only [T]
    rw [Matrix.mulVec_mulVec, transpose_mul_secondLMatrix he hg, Matrix.one_mulVec]
  have hlin : (∑ i : Fin N,
      graphIntegral μ (fun x ↦ (secondLMatrix N e g *ᵥ secondFVector μ e g v n) i * v_vec i x)) =
      -∑ j : Fin N, q j * d_log j := by
    calc
      (∑ i : Fin N, graphIntegral μ (fun x ↦
          (secondLMatrix N e g *ᵥ secondFVector μ e g v n) i * v_vec i x)) =
          ∑ i : Fin N, (graphVolume μ * (secondLMatrix N e g *ᵥ secondFVector μ e g v n) i) *
            vbar i := Finset.sum_congr rfl fun i _ ↦ by
        rw [graphIntegral_const_mul]; dsimp only [vbar]
        rw [meanValue_def]; field_simp [hvol_pos.ne']
      _ = -∑ i : Fin N, (T *ᵥ q) i * vbar i := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          have hrel := secondCholeskyMatrix_mulVec_secondIntegralConst hμ he hg v n i
          dsimp only [T, q] at *; linarith [congrArg (· * vbar i) hrel]
      _ = -∑ j : Fin N, q j * (T.transpose *ᵥ vbar) j := by
        congr 1; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        calc
          (∑ i : Fin N, (∑ j : Fin N, T i j * q j) * vbar i) =
              ∑ i : Fin N, ∑ j : Fin N, q j * (T i j * vbar i) :=
            Finset.sum_congr rfl fun _ _ ↦ by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = ∑ j : Fin N, q j * ∑ i : Fin N, T i j * vbar i := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ = -∑ j : Fin N, q j * d_log j := by rw [hTvbar]
  rw [secondEnergyFunctional_def, graphIntegral_add, graphIntegral_add, graphIntegral_const_mul,
    graphIntegral_sum, graphIntegral_sum, graphIntegral_sum, hdir, hlin]
  have hexp_q : (∑ i : Fin N, graphIntegral μ (fun x ↦
      Real.exp (u₀ i x + (T.transpose *ᵥ (fun k ↦ v_vec k x)) i))) = ∑ i : Fin N, q i :=
    Finset.sum_congr rfl fun i _ ↦ hv_mem i
  change _ ≤ ((1 / 2 : ℝ) * ∑ i : Fin N,
      graphIntegral μ (fun x ↦ (gradLength G μ w (vhat i) x) ^ 2) +
    ∑ i : Fin N, graphIntegral μ (fun x ↦
      Real.exp (u₀ i x + (T.transpose *ᵥ (fun k ↦ v_vec k x)) i)) + _) - _
  rw [hexp_q]
  have hlog_ge : ∀ i : Fin N, Real.log (graphVolume μ) ≤
      Real.log (secondConstraintFunctional μ u₀ e g vhat i) := fun i ↦ by
    have hj := secondConstraintFunctional_zeroMeanPart_ge hμ u₀ e g v_vec i
    have hmu0 : meanValue μ (u₀ i) = 0 := by
      rw [meanValue_def]; dsimp only [u₀]; rw [graphIntegral_secondBackground, zero_div]
    rw [hmu0, Real.exp_zero, mul_one] at hj
    exact Real.log_le_log hvol_pos hj
  have hsum_le : (∑ i : Fin N, q i * (Real.log (graphVolume μ) + 1 - Real.log (q i))) ≤
      (∑ i : Fin N, q i) - ∑ i : Fin N, q i * d_log i := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun i _ ↦ ?_
    dsimp only [d_log]; linarith [mul_le_mul_of_nonneg_left (hlog_ge i) (hq i).le]
  linarith

/-- Attainment, uniqueness, and PDE solvability for the constrained minimization problem: under the
strict vortex-count upper bound, there exists a unique $\mathbf{w}_\infty \in
\mathrm{secondConstraintSet}$ minimizing `secondEnergyFunctional` over `secondConstraintSet`, and
$\mathbf{w}_\infty$ solves `IsSecondCholeskySolution`. -/
theorem exists_constrainedMinimizer_secondEnergyFunctional {e g : ℝ} (he : e ≠ 0) (hg : g ≠ 0)
    (v : ℝ) {N : ℕ} (n : Fin N → ℕ) (p : (i : Fin N) → Fin (n i) → V)
    (hbound : ∀ i : Fin N,
      (n i : ℝ) < (g ^ 2 * v ^ 2 / (8 * Real.pi * (N : ℝ))) * graphVolume μ +
        (1 / (N : ℝ)) * (1 - (1 / (N : ℝ)) * (g / e) ^ 2) * ∑ j : Fin N, (n j : ℝ)) :
    ∃! w_inf : Fin N → V → ℝ,
      w_inf ∈ secondConstraintSet G hG hμ hw_symm hw_pos e g v n p ∧
        (∀ w_vec ∈ secondConstraintSet G hG hμ hw_symm hw_pos e g v n p,
          secondEnergyFunctional G hG hμ hw_symm hw_pos e g v n p w_inf ≤
            secondEnergyFunctional G hG hμ hw_symm hw_pos e g v n p w_vec) ∧
        IsSecondCholeskySolution G hG hμ hw_symm hw_pos e g v n p w_inf := by
  obtain ⟨w_inf, hw_global⟩ :=
    exists_minimizer_secondEnergyFunctional hG hμ hw_symm hw_pos he hg v n p hbound
  have hw_sol := isSecondCholeskySolution_of_forall_le_secondEnergyFunctional
    G hG hμ hw_symm hw_pos e g v n p hw_global
  have hw_mem := mem_secondConstraintSet_of_isSecondCholeskySolution hG hμ hw_symm hw_pos he hg
    hw_sol
  refine ⟨w_inf, ⟨hw_mem, fun w_vec _ ↦ hw_global w_vec, hw_sol⟩,
    fun w' ⟨_, _, hw'_sol⟩ ↦
      isSecondCholeskySolution_unique hG hμ hw_symm hw_pos he hg hw'_sol hw_sol⟩

/-- Any $\mathbf{w}' \in \mathrm{secondConstraintSet}$ minimizing `secondEnergyFunctional` over
`secondConstraintSet` under the vortex-count bound automatically solves `IsSecondCholeskySolution`
and coincides with the unique global minimizer. -/
theorem isSecondCholeskySolution_of_constrainedMinimizer {e g : ℝ} (he : e ≠ 0) (hg : g ≠ 0)
    (v : ℝ) {N : ℕ} (n : Fin N → ℕ) (p : (i : Fin N) → Fin (n i) → V)
    (hbound : ∀ i : Fin N,
      (n i : ℝ) < (g ^ 2 * v ^ 2 / (8 * Real.pi * (N : ℝ))) * graphVolume μ +
        (1 / (N : ℝ)) * (1 - (1 / (N : ℝ)) * (g / e) ^ 2) * ∑ j : Fin N, (n j : ℝ))
    {w' : Fin N → V → ℝ}
    (hw'_min : ∀ w_vec ∈ secondConstraintSet G hG hμ hw_symm hw_pos e g v n p,
      secondEnergyFunctional G hG hμ hw_symm hw_pos e g v n p w' ≤
        secondEnergyFunctional G hG hμ hw_symm hw_pos e g v n p w_vec) :
    IsSecondCholeskySolution G hG hμ hw_symm hw_pos e g v n p w' := by
  obtain ⟨v_min, hv_global⟩ :=
    exists_minimizer_secondEnergyFunctional hG hμ hw_symm hw_pos he hg v n p hbound
  have hv_sol := isSecondCholeskySolution_of_forall_le_secondEnergyFunctional
    G hG hμ hw_symm hw_pos e g v n p hv_global
  have hv_mem := mem_secondConstraintSet_of_isSecondCholeskySolution hG hμ hw_symm hw_pos he hg
    hv_sol
  exact isSecondCholeskySolution_of_forall_le_secondEnergyFunctional
    G hG hμ hw_symm hw_pos e g v n p fun q ↦ (hw'_min v_min hv_mem).trans (hv_global q)

end ConstrainedTheorems

end ConstrainedMinimization

/-! ### Intended-domain non-vacuity existence and uniqueness witness on $K_3$ -/

/-- Intended-domain non-vacuity witness on the complete graph $K_3 = (\top : \mathrm{SimpleGraph}
(\mathrm{Fin}\,3))$ with $N = 2$ components, $e = 1$, $g = 2$, $v = 2$, positive vortex counts
$n = (2, 1)$, pairwise distinct vortex sites $p_0 = (0, 1)$, $p_1 = (2)$, unit edge weights
$w \equiv 1$, and vertex measure $\mu \equiv 10$ ($|V| = 30$), jointly satisfying all standing
hypotheses and admitting a unique solution to the second BPS system. -/
theorem existsUnique_secondBPSSolution_k3_example :
    let G : SimpleGraph (Fin 3) := ⊤
    let μ : Fin 3 → ℝ := fun _ ↦ 10
    let w : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 1
    let n : Fin 2 → ℕ := ![2, 1]
    let p : (i : Fin 2) → Fin (n i) → Fin 3
      | ⟨0, _⟩ => ![0, 1]
      | ⟨1, _⟩ => ![2]
    G.Connected ∧ (∀ x, 0 < μ x) ∧ (∀ x y, w x y = w y x) ∧ (∀ x y, G.Adj x y → 0 < w x y) ∧
      (∀ i, 0 < n i) ∧ Function.Injective (fun q : Σ i : Fin 2, Fin (n i) ↦ p q.1 q.2) ∧
      graphVolume μ = 30 ∧ ∃! u, IsSecondBPSSolution G μ w 1 2 2 n p u := by
  dsimp only
  let G : SimpleGraph (Fin 3) := ⊤
  let μ : Fin 3 → ℝ := fun _ ↦ 10
  let w : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 1
  let n : Fin 2 → ℕ := ![2, 1]
  let p : (i : Fin 2) → Fin (n i) → Fin 3
    | ⟨0, _⟩ => ![0, 1]
    | ⟨1, _⟩ => ![2]
  have hG : G.Connected :=
    ⟨fun x y ↦ if hxy : x = y then hxy ▸ SimpleGraph.Reachable.refl x
      else SimpleGraph.Adj.reachable hxy⟩
  have hμ : ∀ x, 0 < μ x := fun _ ↦ by norm_num [μ]
  have hw_symm : ∀ x y, w x y = w y x := fun _ _ ↦ rfl
  have hw_pos : ∀ x y, G.Adj x y → 0 < w x y := fun _ _ _ ↦ zero_lt_one
  have hn_pos : ∀ i : Fin 2, 0 < n i := by decide
  have hp_inj : Function.Injective (fun q : Σ i : Fin 2, Fin (n i) ↦ p q.1 q.2) := by
    rintro ⟨i₁, s₁⟩ ⟨i₂, s₂⟩ heq
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases s₁ <;> fin_cases s₂ <;> revert heq <;> decide
  have hvol : graphVolume μ = 30 := by rw [graphVolume_def, Fin.sum_univ_three]; norm_num [μ]
  have hsol : ∃! u, IsSecondBPSSolution G μ w 1 2 2 n p u := by
    rw [existsUnique_secondBPSSolution_iff hG hμ hw_symm hw_pos one_ne_zero two_ne_zero 2 n p]
    have hsum_n : (∑ j : Fin 2, (n j : ℝ)) = 3 := by rw [Fin.sum_univ_two]; norm_num [n]
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hdiv_ge : (15 : ℝ) / 2 ≤ 30 / Real.pi :=
      (le_div_iff₀ hpi_pos).mpr (by linarith [Real.pi_le_four])
    intro i; rw [hvol, hsum_n]
    have hrhs_eq : ((2 : ℝ) ^ 2 * 2 ^ 2 / (8 * Real.pi * (2 : ℕ)) * 30 +
        1 / (2 : ℕ) * (1 - 1 / (2 : ℕ) * (2 / 1) ^ 2) * 3) = 30 / Real.pi - 3 / 2 := by
      push_cast; field_simp [hpi_pos.ne']; ring
    rw [hrhs_eq]
    fin_cases i
    · change ((![2, 1] 0 : ℕ) : ℝ) < _; norm_num; linarith
    · change ((![2, 1] 1 : ℕ) : ℝ) < _; norm_num; linarith
  exact ⟨hG, hμ, hw_symm, hw_pos, hn_pos, hp_inj, hvol, hsol⟩

end Papers.arxiv_2202_09546
