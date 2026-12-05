module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Dun, Mirian Hipolito, Chris Jermaine,
   Dimitrios Dimitriadis, Anastasios Kyrillidis, "Efficient and Light-Weight Federated Learning
   via Asynchronous Distributed Dropout", arXiv:2210.16105 (v1),
   https://arxiv.org/abs/2210.16105. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_16105.Initialization
public import Papers.arxiv_2210_16105.SecondLayerInit
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.Analysis.Matrix.RayleighBound
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Neural Tangent Kernel Spectrum and Perturbation Analysis (`AsyncDrop`)

This module formalizes under standard Lean axioms the Neural Tangent Kernel (NTK) definitions and
spectral lower bound (Lemma D.5) from Appendix D.3 of arXiv:2210.16105 (v1), together with the
flip-set matrix $\mathbf{H}(t)^\perp$ used in the gradient step decomposition of Appendix D.5.

## Main declarations

* `Papers.arxiv_2210_16105.ntkMatrix`, `Papers.arxiv_2210_16105.ntkFlipMatrix`,
  `Papers.arxiv_2210_16105.infNtkPatchMatrix`, and `Papers.arxiv_2210_16105.infNtkMatrix`:
  finite-width NTK matrix $\mathbf{H}(\mathbf{W})$, flip-set perturbation matrix
  $\mathbf{H}(\mathbf{W})^\perp$, per-patch Gram matrix $\hat{\mathbf{H}}(j)^\infty$, and
  infinite-width NTK $\mathbf{H}^\infty$, with symmetry and positive semidefiniteness proofs.
* `Papers.arxiv_2210_16105.abs_inner_toEuclideanLin_ntkFlipMatrix_le`: quadratic-form bound
  $|\langle \mathbf{u}, \mathbf{H}^\perp \mathbf{u} \rangle| \le \frac{n B}{m} \|\mathbf{u}\|_2^2$
  when $|P_{ij}^\perp| \le B$.
* `Papers.arxiv_2210_16105.exists_rawTrainingDataAssump_infNtkMatrix_singular`: concrete
  counterexample ($n = 3, \hat{d} = 1, p = 2, q = 1$) showing that `RawTrainingDataAssump` and
  `PatchingOperator.unitFilter` do not by themselves imply $\lambda_{\min}(\mathbf{H}^\infty) > 0$.
* `Papers.arxiv_2210_16105.prob_abs_ntkMatrix_sub_infNtkMatrix_gt_le` and
  `Papers.arxiv_2210_16105.prob_forall_abs_ntkMatrix_sub_infNtkMatrix_le`: Hoeffding entrywise
  and uniform matrix concentration of $\mathbf{H}(\mathbf{W}_0)$ around $\mathbf{H}^\infty$.
* `Papers.arxiv_2210_16105.abs_ntkMatrix_sub_le_of_forall_card_actFlipSet_le`,
  `Papers.arxiv_2210_16105.prob_eigenvalues₀_last_ntkMatrix_ge`, and
  `Papers.arxiv_2210_16105.prob_eigenvalues₀_last_ntkMatrix_ge_of_width`: Lemma D.5 establishing
  $\lambda_{\min}(\mathbf{H}(\mathbf{W})) \ge \lambda_0 / 2$ uniformly over all weights
  $\|\mathbf{w}_r - \mathbf{w}_{0,r}\|_2 \le R$ with probability at least $1 - \delta$.

## Source correspondence

* Appendix D.3 (`AsyncDrop.tex`, lines 1160–1252): definitions of $\mathbf{H}(t)$,
  $\mathbf{H}^\infty$, $\hat{\mathbf{H}}(j)^\infty$, and Lemma D.5.
* Appendix D.5 (`AsyncDrop.tex`, lines 1387, 1454–1464): definition and Frobenius/quadratic-form
  estimate of $\mathbf{H}(t)^\perp$.

## Formalization Notes

* Appendix C & D.3 (`AsyncDrop.tex`, lines 1049, 1169): pairwise distinct raw samples do not
  imply non-parallel patches or $\lambda_{\min}(\mathbf{H}^\infty) > 0$;
  `exists_rawTrainingDataAssump_infNtkMatrix_singular` exhibits a singular $\mathbf{H}^\infty$,
  so `0 < lam0` is taken as an explicit hypothesis in Lemma D.5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set WithLp Finset Matrix TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

namespace Papers.arxiv_2210_16105

noncomputable section

/-! ### Part 1: Finite-Width NTK, Flip-Set Remainder, and Infinite-Width NTK -/

/-- Finite-width Neural Tangent Kernel (NTK) matrix
$\mathbf{H}(\mathbf{W}) \in \mathbb{R}^{n \times n}$ with entries
$H(\mathbf{W})_{ii'} = \sum_{r=1}^m \sum_{j,j'=1}^p a_{rj} a_{rj'}
\langle \hat{\mathbf{x}}_i^{(j)}, \hat{\mathbf{x}}_{i'}^{(j')} \rangle
\mathbb{I}\{\hat{\mathbf{x}}_i^{(j)}; \mathbf{w}_r\}
\mathbb{I}\{\hat{\mathbf{x}}_{i'}^{(j')}; \mathbf{w}_r\}$. -/
def ntkMatrix {n m p d : ℕ} (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (W : Fin m → EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i i' ↦ ∑ r : Fin m, ∑ j : Fin p, ∑ j' : Fin p,
    a r j * a r j' * ⟪X i j, X i' j'⟫ * actInd (X i j) (W r) * actInd (X i' j') (W r)

theorem ntkMatrix_apply {n m p d : ℕ} (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (i i' : Fin n) :
    ntkMatrix a X W i i' = ∑ r : Fin m, ∑ j : Fin p, ∑ j' : Fin p,
      a r j * a r j' * ⟪X i j, X i' j'⟫ * actInd (X i j) (W r) * actInd (X i' j') (W r) := rfl

theorem ntkMatrix_isHermitian {n m p d : ℕ} (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (W : Fin m → EuclideanSpace ℝ (Fin d)) : (ntkMatrix a X W).IsHermitian := by
  ext i' i
  simp only [Matrix.conjTranspose_apply, star_trivial, ntkMatrix_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
  rw [real_inner_comm]
  ring

private lemma inner_toEuclideanLin_eq_sum {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, B.toEuclideanLin v⟫ = ∑ i : Fin n, ∑ i' : Fin n, v i * B i i' * v i' := by
  simp only [Matrix.toEuclideanLin, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.mulVec, dotProduct, toLpLin_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (∑ x : Fin n, B i x * v x) * v i = ∑ i' : Fin n, v i * B i i' * v i'
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i' _ ↦ by ring

private lemma dotProduct_mulVec_eq_inner_toEuclideanLin {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    star v ⬝ᵥ (B *ᵥ v) = ⟪toLp 2 v, B.toEuclideanLin (toLp 2 v)⟫ := by
  rw [inner_toEuclideanLin_eq_sum]
  simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
  change v i * (B i i' * v i') = v i * B i i' * v i'
  ring

theorem inner_toEuclideanLin_ntkMatrix {n m p d : ℕ} (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, (ntkMatrix a X W).toEuclideanLin v⟫ =
      ∑ r : Fin m, ‖∑ i : Fin n, ∑ j : Fin p,
        (v i * a r j * actInd (X i j) (W r)) • X i j‖ ^ 2 := by
  rw [inner_toEuclideanLin_eq_sum]
  have hnorm : ∀ r : Fin m, ‖∑ i : Fin n, ∑ j : Fin p,
      (v i * a r j * actInd (X i j) (W r)) • X i j‖ ^ 2 =
      ∑ i : Fin n, ∑ i' : Fin n, ∑ j : Fin p, ∑ j' : Fin p,
        v i * v i' * (a r j * a r j' * ⟪X i j, X i' j'⟫ *
          actInd (X i j) (W r) * actInd (X i' j') (W r)) := by
    intro r
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_inner]
    calc
      ∑ j : Fin p, ⟪(v i * a r j * actInd (X i j) (W r)) • X i j,
          ∑ i' : Fin n, ∑ j' : Fin p,
            (v i' * a r j' * actInd (X i' j') (W r)) • X i' j'⟫
        = ∑ j : Fin p, ∑ i' : Fin n, ∑ j' : Fin p,
            v i * v i' * (a r j * a r j' * ⟪X i j, X i' j'⟫ *
              actInd (X i j) (W r) * actInd (X i' j') (W r)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [inner_sum]
            refine Finset.sum_congr rfl fun i' _ ↦ ?_
            rw [inner_sum]
            refine Finset.sum_congr rfl fun j' _ ↦ ?_
            rw [real_inner_smul_left, real_inner_smul_right]
            ring
      _ = ∑ i' : Fin n, ∑ j : Fin p, ∑ j' : Fin p,
            v i * v i' * (a r j * a r j' * ⟪X i j, X i' j'⟫ *
              actInd (X i j) (W r) * actInd (X i' j') (W r)) := Finset.sum_comm
  simp_rw [hnorm]
  conv_rhs =>
    rw [Finset.sum_comm]
    arg 2; ext i; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [ntkMatrix_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j' _ ↦ by ring

theorem ntkMatrix_posSemidef {n m p d : ℕ} (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (W : Fin m → EuclideanSpace ℝ (Fin d)) : (ntkMatrix a X W).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨ntkMatrix_isHermitian a X W, fun v ↦ ?_⟩
  rw [dotProduct_mulVec_eq_inner_toEuclideanLin, inner_toEuclideanLin_ntkMatrix]
  exact Finset.sum_nonneg fun r _ ↦ sq_nonneg _

/-- Activation-flip NTK remainder matrix $\mathbf{H}(\mathbf{W})^\perp \in \mathbb{R}^{n \times n}$
restricted to filter indices $r \in P_{ij}^\perp$, satisfying
$(\mathbf{H}(\mathbf{W}) - \mathbf{H}(\mathbf{W})^\perp)_{ii'} =
\sum_{j,j'=1}^p \sum_{r \in P_{ij}} a_{rj} a_{rj'}
\langle \hat{\mathbf{x}}_i^{(j)}, \hat{\mathbf{x}}_{i'}^{(j')} \rangle
\mathbb{I}\{\hat{\mathbf{x}}_i^{(j)}; \mathbf{w}_r\}
\mathbb{I}\{\hat{\mathbf{x}}_{i'}^{(j')}; \mathbf{w}_r\}$. -/
def ntkFlipMatrix {n m p d : ℕ} (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (W₀ W : Fin m → EuclideanSpace ℝ (Fin d)) (R : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i i' ↦ ∑ j : Fin p, ∑ j' : Fin p, ∑ r ∈ actFlipSet (X i j) R W₀,
    a r j * a r j' * ⟪X i j, X i' j'⟫ * actInd (X i j) (W r) * actInd (X i' j') (W r)

theorem ntkFlipMatrix_apply {n m p d : ℕ} (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (W₀ W : Fin m → EuclideanSpace ℝ (Fin d)) (R : ℝ) (i i' : Fin n) :
    ntkFlipMatrix a X W₀ W R i i' =
      ∑ j : Fin p, ∑ j' : Fin p, ∑ r ∈ actFlipSet (X i j) R W₀,
        a r j * a r j' * ⟪X i j, X i' j'⟫ * actInd (X i j) (W r) * actInd (X i' j') (W r) := rfl

theorem ntkMatrix_sub_ntkFlipMatrix_apply {n m p d : ℕ} (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (W₀ W : Fin m → EuclideanSpace ℝ (Fin d)) (R : ℝ) (i i' : Fin n) :
    (ntkMatrix a X W - ntkFlipMatrix a X W₀ W R) i i' =
      ∑ j : Fin p, ∑ j' : Fin p, ∑ r ∈ actStableSet (X i j) R W₀,
        a r j * a r j' * ⟪X i j, X i' j'⟫ * actInd (X i j) (W r) * actInd (X i' j') (W r) := by
  simp only [Matrix.sub_apply, ntkMatrix_apply, ntkFlipMatrix_apply]
  rw [Finset.sum_comm]
  have hswap : (∑ j : Fin p, ∑ r : Fin m, ∑ j' : Fin p,
        a r j * a r j' * ⟪X i j, X i' j'⟫ * actInd (X i j) (W r) * actInd (X i' j') (W r)) =
      ∑ j : Fin p, ∑ j' : Fin p, ∑ r : Fin m,
        a r j * a r j' * ⟪X i j, X i' j'⟫ * actInd (X i j) (W r) * actInd (X i' j') (W r) :=
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
  rw [hswap, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j' _ ↦ ?_
  have hpart : ∑ r : Fin m,
        a r j * a r j' * ⟪X i j, X i' j'⟫ * actInd (X i j) (W r) * actInd (X i' j') (W r) =
      (∑ r ∈ actStableSet (X i j) R W₀,
        a r j * a r j' * ⟪X i j, X i' j'⟫ * actInd (X i j) (W r) * actInd (X i' j') (W r)) +
      ∑ r ∈ actFlipSet (X i j) R W₀,
        a r j * a r j' * ⟪X i j, X i' j'⟫ * actInd (X i j) (W r) * actInd (X i' j') (W r) := by
    rw [← Finset.sum_union (actStableSet_disjoint_actFlipSet (X i j) R W₀),
      actStableSet_union_actFlipSet]
  linarith

private lemma abs_ntkSummand_le {m p d : ℕ} {a1 a2 c : ℝ}
    (ha1 : |a1| = 1 / ((p : ℝ) * Real.sqrt m)) (ha2 : |a2| = 1 / ((p : ℝ) * Real.sqrt m))
    {x x' : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ 1) (hx' : ‖x'‖ ≤ 1) (hc : |c| ≤ 1) :
    |a1 * a2 * ⟪x, x'⟫ * c| ≤ ((p : ℝ) ^ 2 * m)⁻¹ := by
  rw [abs_mul, abs_mul, abs_mul, ha1, ha2]
  have hin : |⟪x, x'⟫| ≤ 1 :=
    (abs_real_inner_le_norm x x').trans ((mul_le_of_le_one_left (norm_nonneg _) hx).trans hx')
  have hcoef : (1 / ((p : ℝ) * Real.sqrt m)) * (1 / ((p : ℝ) * Real.sqrt m)) =
      ((p : ℝ) ^ 2 * m)⁻¹ := by
    rw [div_mul_div_comm, one_mul, ← sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), one_div]
  rw [hcoef]
  calc
    ((p : ℝ) ^ 2 * m)⁻¹ * |⟪x, x'⟫| * |c| = ((p : ℝ) ^ 2 * m)⁻¹ * (|⟪x, x'⟫| * |c|) := by ring
    _ ≤ ((p : ℝ) ^ 2 * m)⁻¹ * (1 * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hin hc (abs_nonneg _) zero_le_one)
          (inv_nonneg.mpr (by positivity))
    _ = ((p : ℝ) ^ 2 * m)⁻¹ := by ring

/-- Entrywise bound on the flip-set NTK remainder matrix $\mathbf{H}(\mathbf{W})^\perp$:
if $|P_{ij}^\perp| \le B$ for all $i, j$, then
$|H(\mathbf{W})^\perp_{ii'}| \le B / m$. -/
theorem abs_ntkFlipMatrix_entry_le {n m p d : ℕ} {a : Fin m → Fin p → ℝ}
    (ha : IsSecondLayerWeight a) {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1)
    (W₀ W : Fin m → EuclideanSpace ℝ (Fin d)) {R B : ℝ} (hB : 0 ≤ B)
    (hflip : ∀ (i : Fin n) (j : Fin p), ((actFlipSet (X i j) R W₀).card : ℝ) ≤ B)
    (i i' : Fin n) :
    |ntkFlipMatrix a X W₀ W R i i'| ≤ B / m := by
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · have hzero : ntkFlipMatrix a X W₀ W R i i' = 0 := by
      simp [ntkFlipMatrix_apply, Finset.eq_empty_of_isEmpty]
    rw [hzero, abs_zero, Nat.cast_zero, div_zero]
  rcases Nat.eq_zero_or_pos p with rfl | hppos
  · have hzero : ntkFlipMatrix a X W₀ W R i i' = 0 := by simp [ntkFlipMatrix_apply]
    rw [hzero, abs_zero]; exact div_nonneg hB (Nat.cast_nonneg m)
  rw [ntkFlipMatrix_apply]
  have hterm : ∀ (j j' : Fin p) (r : Fin m),
      |a r j * a r j' * ⟪X i j, X i' j'⟫ * actInd (X i j) (W r) * actInd (X i' j') (W r)| ≤
        ((p : ℝ) ^ 2 * m)⁻¹ := by
    intro j j' r
    rw [mul_assoc (a r j * a r j' * ⟪X i j, X i' j'⟫)]
    have hprod : |actInd (X i j) (W r) * actInd (X i' j') (W r)| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_actInd_le_one _ _)).trans
        (abs_actInd_le_one _ _)
    exact abs_ntkSummand_le (ha.abs_eq r j) (ha.abs_eq r j') (hX i j) (hX i' j') hprod
  calc
    |∑ j : Fin p, ∑ j' : Fin p, ∑ r ∈ actFlipSet (X i j) R W₀,
        a r j * a r j' * ⟪X i j, X i' j'⟫ * actInd (X i j) (W r) * actInd (X i' j') (W r)|
      ≤ ∑ j : Fin p, ∑ j' : Fin p, ∑ r ∈ actFlipSet (X i j) R W₀,
          |a r j * a r j' * ⟪X i j, X i' j'⟫ * actInd (X i j) (W r) *
            actInd (X i' j') (W r)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j' _ ↦
            Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ j : Fin p, ∑ _j' : Fin p, ((actFlipSet (X i j) R W₀).card : ℝ) * ((p : ℝ) ^ 2 * m)⁻¹ := by
          refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun j' _ ↦ ?_
          exact (Finset.sum_le_sum fun r _ ↦ hterm j j' r).trans (by simp)
    _ ≤ ∑ _j : Fin p, ∑ _j' : Fin p, B * ((p : ℝ) ^ 2 * m)⁻¹ := by
          refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun _j' _ ↦ ?_
          exact mul_le_mul_of_nonneg_right (hflip i j) (inv_nonneg.mpr (by positivity))
    _ = B / m := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hppos.ne'
          field_simp [hp_ne]

/-- Quadratic-form bound for the flip-set NTK remainder matrix $\mathbf{H}(\mathbf{W})^\perp$:
if $|P_{ij}^\perp| \le B$ for all $i, j$, then for every $\mathbf{u} \in \mathbb{R}^n$,
$|\langle \mathbf{u}, \mathbf{H}(\mathbf{W})^\perp \mathbf{u} \rangle| \le
\frac{n B}{m} \|\mathbf{u}\|_2^2$. -/
theorem abs_inner_toEuclideanLin_ntkFlipMatrix_le {n m p d : ℕ} {a : Fin m → Fin p → ℝ}
    (ha : IsSecondLayerWeight a) {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1)
    (W₀ W : Fin m → EuclideanSpace ℝ (Fin d)) {R B : ℝ} (hB : 0 ≤ B)
    (hflip : ∀ (i : Fin n) (j : Fin p), ((actFlipSet (X i j) R W₀).card : ℝ) ≤ B)
    (u : EuclideanSpace ℝ (Fin n)) :
    |⟪u, (ntkFlipMatrix a X W₀ W R).toEuclideanLin u⟫| ≤ (n : ℝ) * (B / m) * ‖u‖ ^ 2 := by
  have hop := Matrix.norm_toEuclideanLin_le_of_entry_le_square
    (A := ntkFlipMatrix a X W₀ W R) (ε := B / m)
    (fun i i' ↦ by
      rw [Real.norm_eq_abs]
      exact abs_ntkFlipMatrix_entry_le ha hX W₀ W hB hflip i i') u
  simp only [Fintype.card_fin] at hop
  calc
    |⟪u, (ntkFlipMatrix a X W₀ W R).toEuclideanLin u⟫|
      ≤ ‖u‖ * ‖(ntkFlipMatrix a X W₀ W R).toEuclideanLin u‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖u‖ * ((n : ℝ) * (B / m) * ‖u‖) := mul_le_mul_of_nonneg_left hop (norm_nonneg u)
    _ = (n : ℝ) * (B / m) * ‖u‖ ^ 2 := by ring

/-- Per-patch infinite-width NTK matrix $\hat{\mathbf{H}}(j)^\infty \in \mathbb{R}^{n \times n}$:
$\hat{H}(j)^\infty_{ii'} = \langle \hat{\mathbf{x}}_i^{(j)}, \hat{\mathbf{x}}_{i'}^{(j)} \rangle
\mathbb{E}_{\mathbf{w} \sim \mathcal{N}(0, I_d)}
[\mathbb{I}\{\hat{\mathbf{x}}_i^{(j)}; \mathbf{w}\}
\mathbb{I}\{\hat{\mathbf{x}}_{i'}^{(j)}; \mathbf{w}\}]$. -/
def infNtkPatchMatrix {n p d : ℕ} (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (j : Fin p) : Matrix (Fin n) (Fin n) ℝ :=
  fun i i' ↦ ⟪X i j, X i' j⟫ *
    ∫ w : EuclideanSpace ℝ (Fin d), actInd (X i j) w * actInd (X i' j) w
      ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))

theorem infNtkPatchMatrix_apply {n p d : ℕ} (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (j : Fin p) (i i' : Fin n) :
    infNtkPatchMatrix X j i i' = ⟪X i j, X i' j⟫ *
      ∫ w : EuclideanSpace ℝ (Fin d), actInd (X i j) w * actInd (X i' j) w
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := rfl

private lemma measurable_actInd {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun w : EuclideanSpace ℝ (Fin d) ↦ actInd x w) := by
  have heq : (fun w : EuclideanSpace ℝ (Fin d) ↦ actInd x w) =
      ({w : EuclideanSpace ℝ (Fin d) | 0 ≤ ⟪x, w⟫}).indicator (fun _ ↦ (1 : ℝ)) := by
    funext w; by_cases h : 0 ≤ ⟪x, w⟫ <;> simp [actInd_def, h]
  rw [heq]
  exact (measurable_indicator_const_iff 1).mpr
    (measurableSet_le measurable_const (Continuous.inner continuous_const continuous_id).measurable)

theorem infNtkPatchMatrix_isHermitian {n p d : ℕ} (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (j : Fin p) : (infNtkPatchMatrix X j).IsHermitian := by
  ext i' i
  simp only [Matrix.conjTranspose_apply, star_trivial, infNtkPatchMatrix_apply, real_inner_comm]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun w ↦ mul_comm _ _)

theorem inner_toEuclideanLin_infNtkPatchMatrix {n p d : ℕ}
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (j : Fin p)
    (v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, (infNtkPatchMatrix X j).toEuclideanLin v⟫ =
      ∫ w : EuclideanSpace ℝ (Fin d),
        ‖∑ i : Fin n, (v i * actInd (X i j) w) • X i j‖ ^ 2
          ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hint : ∀ i i' : Fin n, Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      v i * v i' * ⟪X i j, X i' j⟫ * (actInd (X i j) w * actInd (X i' j) w)) μ := by
    intro i i'
    have hm : Measurable (fun w : EuclideanSpace ℝ (Fin d) ↦
        v i * v i' * ⟪X i j, X i' j⟫ * (actInd (X i j) w * actInd (X i' j) w)) :=
      ((measurable_actInd (X i j)).mul (measurable_actInd (X i' j))).const_mul _
    refine Integrable.of_bound hm.aestronglyMeasurable |v i * v i' * ⟪X i j, X i' j⟫| ?_
    refine ae_of_all _ fun w ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |actInd (X i j) w * actInd (X i' j) w| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_actInd_le_one _ _)).trans
        (abs_actInd_le_one _ _)
    exact mul_le_of_le_one_right (abs_nonneg _) h1
  have hpw : ∀ w : EuclideanSpace ℝ (Fin d),
      ‖∑ i : Fin n, (v i * actInd (X i j) w) • X i j‖ ^ 2 =
        ∑ i : Fin n, ∑ i' : Fin n,
          v i * v i' * ⟪X i j, X i' j⟫ * (actInd (X i j) w * actInd (X i' j) w) := by
    intro w
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  rw [inner_toEuclideanLin_eq_sum]
  simp_rw [hpw]
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun i' _ ↦
      hint i i']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun i' _ ↦ hint i i']
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [integral_const_mul, infNtkPatchMatrix_apply]
  ring

theorem infNtkPatchMatrix_posSemidef {n p d : ℕ} (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (j : Fin p) : (infNtkPatchMatrix X j).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨infNtkPatchMatrix_isHermitian X j, fun v ↦ ?_⟩
  rw [dotProduct_mulVec_eq_inner_toEuclideanLin, inner_toEuclideanLin_infNtkPatchMatrix]
  exact integral_nonneg fun w ↦ sq_nonneg _

/-- Infinite-width Neural Tangent Kernel matrix $\mathbf{H}^\infty =
\frac{1}{p^2} \sum_{j=1}^p \hat{\mathbf{H}}(j)^\infty \in \mathbb{R}^{n \times n}$. -/
def infNtkMatrix {n p d : ℕ} (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin n) (Fin n) ℝ :=
  ((p : ℝ) ^ 2)⁻¹ • ∑ j : Fin p, infNtkPatchMatrix X j

theorem infNtkMatrix_apply {n p d : ℕ} (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (i i' : Fin n) :
    infNtkMatrix X i i' =
      ((p : ℝ) ^ 2)⁻¹ * ∑ j : Fin p, ⟪X i j, X i' j⟫ *
        ∫ w : EuclideanSpace ℝ (Fin d), actInd (X i j) w * actInd (X i' j) w
          ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  rw [infNtkMatrix, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rfl

theorem infNtkMatrix_isHermitian {n p d : ℕ} (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) :
    (infNtkMatrix X).IsHermitian := by
  rw [infNtkMatrix]
  ext i' i
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    star_trivial]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj := congrFun (congrFun (infNtkPatchMatrix_isHermitian X j).eq i) i'
  simpa [Matrix.conjTranspose_apply, star_trivial] using hj.symm

theorem infNtkMatrix_posSemidef {n p d : ℕ} (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) :
    (infNtkMatrix X).PosSemidef := by
  rw [infNtkMatrix]
  refine PosSemidef.smul ?_ (inv_nonneg.mpr (sq_nonneg _))
  exact Matrix.posSemidef_sum Finset.univ fun j _ ↦ infNtkPatchMatrix_posSemidef X j

theorem inner_toEuclideanLin_infNtkMatrix {n p d : ℕ}
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, (infNtkMatrix X).toEuclideanLin v⟫ =
      ((p : ℝ) ^ 2)⁻¹ * ∑ j : Fin p, ⟪v, (infNtkPatchMatrix X j).toEuclideanLin v⟫ := by
  rw [inner_toEuclideanLin_eq_sum]
  simp only [infNtkMatrix, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have hsum : ∑ i : Fin n, ∑ i' : Fin n,
        v i * (((p : ℝ) ^ 2)⁻¹ * ∑ j : Fin p, infNtkPatchMatrix X j i i') * v i' =
      ((p : ℝ) ^ 2)⁻¹ * ∑ j : Fin p, ∑ i : Fin n, ∑ i' : Fin n,
        v i * infNtkPatchMatrix X j i i' * v i' := by
    calc
      ∑ i : Fin n, ∑ i' : Fin n,
          v i * (((p : ℝ) ^ 2)⁻¹ * ∑ j : Fin p, infNtkPatchMatrix X j i i') * v i'
        = ∑ i : Fin n, ∑ i' : Fin n, ∑ j : Fin p,
            ((p : ℝ) ^ 2)⁻¹ * (v i * infNtkPatchMatrix X j i i' * v i') := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ i : Fin n, ∑ j : Fin p, ∑ i' : Fin n,
            ((p : ℝ) ^ 2)⁻¹ * (v i * infNtkPatchMatrix X j i i' * v i') :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ j : Fin p, ∑ i : Fin n, ∑ i' : Fin n,
            ((p : ℝ) ^ 2)⁻¹ * (v i * infNtkPatchMatrix X j i i' * v i') := Finset.sum_comm
      _ = ((p : ℝ) ^ 2)⁻¹ * ∑ j : Fin p, ∑ i : Fin n, ∑ i' : Fin n,
            v i * infNtkPatchMatrix X j i i' * v i' := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
  rw [hsum]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ (inner_toEuclideanLin_eq_sum _ _).symm

/-- **Source Erratum (Appendix C & D.3)**: pairwise distinct raw samples satisfying
`RawTrainingDataAssump` and patched via `PatchingOperator.unitFilter` do not imply
$\lambda_{\min}(\mathbf{H}^\infty) > 0$. Here $n = 3$, $\hat{d} = 1$, $p = 2$, $q = 1$,
with samples $(1, 0)$, $(3/5, 4/5)$, $(4/5, 3/5)$: all three have unit norm and are pairwise
distinct, yet $\hat{\mathbf{H}}(0)^\infty$ and $\hat{\mathbf{H}}(1)^\infty$ each have rank $1$,
so $\mathbf{H}^\infty$ has rank at most $2 < 3$ and $\lambda_{\min}(\mathbf{H}^\infty) = 0$. -/
theorem exists_rawTrainingDataAssump_infNtkMatrix_singular :
    ∃ (X_raw : Fin 3 → Matrix (Fin 1) (Fin 2) ℝ) (y : EuclideanSpace ℝ (Fin 3)),
      RawTrainingDataAssump 1 0 X_raw y ∧
        (infNtkMatrix_isHermitian
            (fun i ↦ (PatchingOperator.unitFilter 1 2).patch (X_raw i))).eigenvalues₀
          ⟨2, by decide⟩ = 0 := by
  let X_raw : Fin 3 → Matrix (Fin 1) (Fin 2) ℝ :=
    ![!![1, 0], !![(3 / 5 : ℝ), (4 / 5 : ℝ)], !![(4 / 5 : ℝ), (3 / 5 : ℝ)]]
  let y : EuclideanSpace ℝ (Fin 3) := 0
  have hRaw : RawTrainingDataAssump 1 0 X_raw y := by
    refine ⟨one_pos, le_refl 0, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [sampleFrobNormSq_def, X_raw] <;> norm_num
    · intro i; simp [y]
    · intro i₁ i₂ h
      fin_cases i₁ <;> fin_cases i₂ <;>
        first
        | rfl
        | exact absurd (congr_fun (congr_fun h 0) 0) (by norm_num [X_raw])
  refine ⟨X_raw, y, hRaw, ?_⟩
  let X := fun i ↦ (PatchingOperator.unitFilter 1 2).patch (X_raw i)
  let hH := infNtkMatrix_isHermitian X
  have hpsd := infNtkMatrix_posSemidef X
  have hnonneg : 0 ≤ hH.eigenvalues₀ ⟨2, by decide⟩ := hpsd.eigenvalues₀_nonneg _
  let v : EuclideanSpace ℝ (Fin 3) := toLp 2 ![7, 15, -20]
  have hv_sq : ‖v‖ ^ 2 = 674 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, v]
    norm_num
  have hact_pos : ∀ {c : ℝ}, 0 < c → ∀ (w : EuclideanSpace ℝ (Fin 1)),
      actInd (toLp 2 (fun _ : Fin 1 ↦ c)) w = if 0 ≤ w 0 then 1 else 0 := by
    intro c hc w
    rw [actInd_def, PiLp.inner_apply, Fin.sum_univ_one]
    simp only [RCLike.inner_apply, conj_trivial]
    change (if 0 ≤ w 0 * c then (1 : ℝ) else 0) = if 0 ≤ w 0 then 1 else 0
    by_cases hw0 : 0 ≤ w 0
    · simp [hw0, mul_nonneg hw0 hc.le]
    · have hneg : ¬ 0 ≤ w 0 * c := fun h ↦ hw0 ((mul_nonneg_iff_of_pos_right hc).mp h)
      simp [hw0, hneg]
  have hX00 : X 0 0 = toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) := by
    ext c; fin_cases c; simp [X, X_raw]
  have hX10 : X 1 0 = toLp 2 (fun _ : Fin 1 ↦ (3 / 5 : ℝ)) := by
    ext c; fin_cases c; simp [X, X_raw]
  have hX20 : X 2 0 = toLp 2 (fun _ : Fin 1 ↦ (4 / 5 : ℝ)) := by
    ext c; fin_cases c; simp [X, X_raw]
  have hX01 : X 0 1 = 0 := by
    ext c; fin_cases c; simp [X, X_raw]
  have hX11 : X 1 1 = toLp 2 (fun _ : Fin 1 ↦ (4 / 5 : ℝ)) := by
    ext c; fin_cases c; simp [X, X_raw]
  have hX21 : X 2 1 = toLp 2 (fun _ : Fin 1 ↦ (3 / 5 : ℝ)) := by
    ext c; fin_cases c; simp [X, X_raw]
  have hinner0 : ∀ w : EuclideanSpace ℝ (Fin 1),
      ∑ i : Fin 3, (v i * actInd (X i 0) w) • X i 0 = 0 := by
    intro w
    rw [Fin.sum_univ_three, hX00, hX10, hX20, hact_pos (by norm_num),
      hact_pos (by norm_num), hact_pos (by norm_num)]
    ext k; fin_cases k
    change (v 0 * (if 0 ≤ w 0 then 1 else 0)) * 1 +
      (v 1 * (if 0 ≤ w 0 then 1 else 0)) * (3 / 5 : ℝ) +
      (v 2 * (if 0 ≤ w 0 then 1 else 0)) * (4 / 5 : ℝ) = 0
    by_cases hw : 0 ≤ w 0
    · simp [hw, v]; norm_num
    · simp [hw]
  have hinner1 : ∀ w : EuclideanSpace ℝ (Fin 1),
      ∑ i : Fin 3, (v i * actInd (X i 1) w) • X i 1 = 0 := by
    intro w
    rw [Fin.sum_univ_three, hX01, hX11, hX21, smul_zero, zero_add,
      hact_pos (by norm_num), hact_pos (by norm_num)]
    ext k; fin_cases k
    change (v 1 * (if 0 ≤ w 0 then 1 else 0)) * (4 / 5 : ℝ) +
      (v 2 * (if 0 ≤ w 0 then 1 else 0)) * (3 / 5 : ℝ) = 0
    by_cases hw : 0 ≤ w 0
    · simp [hw, v]; norm_num
    · simp [hw]
  have hquad_j : ∀ j : Fin 2, ⟪v, (infNtkPatchMatrix X j).toEuclideanLin v⟫ = 0 := by
    intro j
    rw [inner_toEuclideanLin_infNtkPatchMatrix]
    fin_cases j
    · have hz : ∀ w : EuclideanSpace ℝ (Fin 1),
          ‖∑ i : Fin 3, (v i * actInd (X i 0) w) • X i 0‖ ^ 2 = 0 := fun w ↦ by
        rw [hinner0 w, norm_zero, zero_pow two_ne_zero]
      change ∫ w, ‖∑ i : Fin 3, (v i * actInd (X i 0) w) • X i 0‖ ^ 2 ∂_ = 0
      simp_rw [hz, integral_zero]
    · have hz : ∀ w : EuclideanSpace ℝ (Fin 1),
          ‖∑ i : Fin 3, (v i * actInd (X i 1) w) • X i 1‖ ^ 2 = 0 := fun w ↦ by
        rw [hinner1 w, norm_zero, zero_pow two_ne_zero]
      change ∫ w, ‖∑ i : Fin 3, (v i * actInd (X i 1) w) • X i 1‖ ^ 2 ∂_ = 0
      simp_rw [hz, integral_zero]
  have hquad0 : ⟪v, (infNtkMatrix X).toEuclideanLin v⟫ = 0 := by
    rw [inner_toEuclideanLin_infNtkMatrix]
    simp [hquad_j]
  have hray := hH.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin v
  simp only [Fintype.card_fin] at hray
  rw [hquad0, hv_sq] at hray
  exact le_antisymm (by nlinarith) hnonneg

/-! ### Part 2: Product Row Independence and Initialization Concentration (Lemma D.5) -/

/-- Single-filter row measure on $\mathbb{R}^p$ with independent Rademacher entries scaled by
$\frac{1}{p\sqrt{m}}$. -/
def secondLayerRowMeasure (m p : ℕ) : Measure (Fin p → ℝ) :=
  (Measure.pi fun _ : Fin p ↦ rademacherMeasure).map
    (fun s j ↦ s j / ((p : ℝ) * Real.sqrt m))

theorem secondLayerRowMeasure_def (m p : ℕ) :
    secondLayerRowMeasure m p =
      (Measure.pi fun _ : Fin p ↦ rademacherMeasure).map
        (fun s j ↦ s j / ((p : ℝ) * Real.sqrt m)) := rfl

instance isProbabilityMeasure_secondLayerRowMeasure (m p : ℕ) :
    IsProbabilityMeasure (secondLayerRowMeasure m p) := by
  rw [secondLayerRowMeasure_def]; infer_instance

private lemma measurable_rowScale (m p : ℕ) :
    Measurable (fun (s : Fin p → ℝ) j ↦ s j / ((p : ℝ) * Real.sqrt m)) :=
  measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j).div_const _

private lemma hasLaw_eval_rowRademacherPi (p : ℕ) (j : Fin p) :
    HasLaw (fun s : Fin p → ℝ ↦ s j) rademacherMeasure
      (Measure.pi fun _ : Fin p ↦ rademacherMeasure) :=
  ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval _ j).map_eq⟩

theorem ae_abs_secondLayerRowMeasure (m p : ℕ) :
    ∀ᵐ row ∂(secondLayerRowMeasure m p), ∀ j : Fin p,
      |row j| = 1 / ((p : ℝ) * Real.sqrt m) := by
  rw [secondLayerRowMeasure_def]
  have hae_coord : ∀ j : Fin p,
      ∀ᵐ s ∂(Measure.pi fun _ : Fin p ↦ rademacherMeasure), s j = 1 ∨ s j = -1 := fun j ↦
    ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hasLaw_eval_rowRademacherPi p j).map_eq
  have hae_all : ∀ᵐ s ∂(Measure.pi fun _ : Fin p ↦ rademacherMeasure),
      ∀ j : Fin p, s j = 1 ∨ s j = -1 := ae_all_iff.mpr hae_coord
  have hmeas_set : MeasurableSet {row : Fin p → ℝ |
      ∀ j : Fin p, |row j| = 1 / ((p : ℝ) * Real.sqrt m)} := by
    have heq : {row : Fin p → ℝ | ∀ j : Fin p, |row j| = 1 / ((p : ℝ) * Real.sqrt m)} =
        ⋂ j : Fin p, {row : Fin p → ℝ | |row j| = 1 / ((p : ℝ) * Real.sqrt m)} := by
      ext row; simp
    rw [heq]
    exact MeasurableSet.iInter fun j ↦
      (measurableSet_singleton _).preimage (continuous_abs.comp (continuous_apply j)).measurable
  rw [ae_iff,
    show {row : Fin p → ℝ | ¬ ∀ j : Fin p, |row j| = 1 / ((p : ℝ) * Real.sqrt m)} =
      {row | ∀ j : Fin p, |row j| = 1 / ((p : ℝ) * Real.sqrt m)}ᶜ from rfl,
    Measure.map_apply (measurable_rowScale m p) hmeas_set.compl]
  refine measure_mono_null (fun s hs ↦ ?_) (ae_iff.mp hae_all)
  simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hs ⊢
  rcases hs with ⟨j, hj⟩
  refine ⟨j, fun hval ↦ hj ?_⟩
  rcases hval with h1 | hneg1
  · simp [h1, one_div]
  · simp [hneg1, neg_div, one_div]

theorem integral_secondLayerRowMeasure_mul (m p : ℕ) (j j' : Fin p) :
    ∫ row : Fin p → ℝ, row j * row j' ∂(secondLayerRowMeasure m p) =
      if j = j' then ((p : ℝ) ^ 2 * m)⁻¹ else 0 := by
  rw [secondLayerRowMeasure_def]
  have hm_eval : Measurable (fun row : Fin p → ℝ ↦ row j * row j') := by fun_prop
  rw [integral_map (measurable_rowScale m p).aemeasurable hm_eval.aestronglyMeasurable]
  set P := Measure.pi fun _ : Fin p ↦ rademacherMeasure
  by_cases hjj : j = j'
  · subst hjj
    simp only [ite_true]
    have hpull : (fun s : Fin p → ℝ ↦
          (s j / ((p : ℝ) * Real.sqrt m)) * (s j / ((p : ℝ) * Real.sqrt m))) =
        fun s ↦ ((p : ℝ) ^ 2 * m)⁻¹ * s j ^ 2 := by
      funext s
      rw [← sq, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), div_eq_inv_mul, mul_comm]
    rw [hpull, integral_const_mul,
      show (fun s : Fin p → ℝ ↦ s j ^ 2) = (fun x : ℝ ↦ x ^ 2) ∘ (fun s ↦ s j) from rfl,
      (hasLaw_eval_rowRademacherPi p j).integral_comp (by fun_prop),
      integral_pow_rademacherMeasure 2]
    simp
  · simp only [hjj, ite_false]
    have hindep : IndepFun (fun s : Fin p → ℝ ↦ s j) (fun s : Fin p → ℝ ↦ s j') P :=
      (iIndepFun_pi (X := fun _ : Fin p ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id).indepFun hjj
    have hi1 : Integrable (fun s : Fin p → ℝ ↦ s j) P :=
      (hasLaw_eval_rowRademacherPi p j).integrable (integrable_rademacherMeasure id)
    have hi2 : Integrable (fun s : Fin p → ℝ ↦ s j') P :=
      (hasLaw_eval_rowRademacherPi p j').integrable (integrable_rademacherMeasure id)
    have hprod_id : (fun s : Fin p → ℝ ↦
          (s j / ((p : ℝ) * Real.sqrt m)) * (s j' / ((p : ℝ) * Real.sqrt m))) =
        fun s ↦ (((p : ℝ) * Real.sqrt m) ^ 2)⁻¹ * (s j * s j') := by
      funext s; ring
    rw [hprod_id, integral_const_mul,
      IndepFun.integral_fun_mul_eq_mul_integral hindep hi1.aestronglyMeasurable
        hi2.aestronglyMeasurable,
      (hasLaw_eval_rowRademacherPi p j).integral_eq]
    simp

theorem secondLayerInitMeasure_eq_pi (m p : ℕ) :
    secondLayerInitMeasure m p = Measure.pi (fun _ : Fin m ↦ secondLayerRowMeasure m p) := by
  let ν : Measure (Fin p → ℝ) := Measure.pi fun _ : Fin p ↦ rademacherMeasure
  let Pflat : Measure (Fin m × Fin p → ℝ) := Measure.pi fun _ : Fin m × Fin p ↦ rademacherMeasure
  have hm_inv : Measurable (fun (f : Fin m → Fin p → ℝ) (q : Fin m × Fin p) ↦ f q.1 q.2) :=
    measurable_pi_iff.mpr fun q ↦ (measurable_pi_apply q.2).comp (measurable_pi_apply q.1)
  have hm_dir : Measurable (fun (z : Fin m × Fin p → ℝ) r j ↦ z (r, j)) :=
    measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (r, j)
  have hTinv : (Measure.pi fun _ : Fin m ↦ ν).map
      (fun (f : Fin m → Fin p → ℝ) (q : Fin m × Fin p) ↦ f q.1 q.2) = Pflat := by
    refine Eq.symm (Measure.pi_eq fun s hs ↦ ?_)
    rw [Measure.map_apply hm_inv (MeasurableSet.univ_pi hs)]
    have hpre : (fun (f : Fin m → Fin p → ℝ) (q : Fin m × Fin p) ↦ f q.1 q.2) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun r : Fin m ↦ Set.univ.pi fun j : Fin p ↦ s (r, j)) := by
      ext f; simp [Set.mem_pi, Prod.forall]
    rw [hpre, Measure.pi_pi]
    simp only [ν, Measure.pi_pi, Fintype.prod_prod_type]
  have hP₀ : (Measure.pi fun _ : Fin m ↦ ν) =
      Pflat.map (fun (z : Fin m × Fin p → ℝ) r j ↦ z (r, j)) := by
    rw [← hTinv, Measure.map_map hm_dir hm_inv]
    simp [Function.comp_def]
  have hm_outer : Measurable (fun (f : Fin m → Fin p → ℝ) r ↦
      fun j ↦ f r j / ((p : ℝ) * Real.sqrt m)) :=
    measurable_pi_iff.mpr fun r ↦ (measurable_rowScale m p).comp (measurable_pi_apply r)
  have hpi_map : (Measure.pi fun _ : Fin m ↦ ν).map
        (fun (f : Fin m → Fin p → ℝ) r j ↦ f r j / ((p : ℝ) * Real.sqrt m)) =
      Measure.pi fun _ : Fin m ↦ secondLayerRowMeasure m p := by
    have heq : Measure.pi (fun _ : Fin m ↦ secondLayerRowMeasure m p) =
        Measure.pi (fun _ : Fin m ↦ ν.map (fun x j ↦ x j / ((p : ℝ) * Real.sqrt m))) := rfl
    rw [heq]
    exact Measure.pi_map_pi (f := fun (_ : Fin m) (x : Fin p → ℝ) j ↦
        x j / ((p : ℝ) * Real.sqrt m))
      (μ := fun _ : Fin m ↦ ν) fun _ ↦ (measurable_rowScale m p).aemeasurable
  rw [secondLayerInitMeasure_def, ← hpi_map, hP₀, Measure.map_map hm_outer hm_dir]
  rfl

private lemma measurePreserving_pairPi (m p d : ℕ) (κ : ℝ) :
    MeasurePreserving
      (MeasurableEquiv.arrowProdEquivProdArrow (EuclideanSpace ℝ (Fin d)) (Fin p → ℝ) (Fin m)).symm
      ((weightInitMeasure m d κ).prod (secondLayerInitMeasure m p))
      (Measure.pi fun _ : Fin m ↦ (filterInitMeasure d κ).prod (secondLayerRowMeasure m p)) := by
  rw [weightInitMeasure_def, secondLayerInitMeasure_eq_pi]
  exact (measurePreserving_arrowProdEquivProdArrow (EuclideanSpace ℝ (Fin d)) (Fin p → ℝ) (Fin m)
    (fun _ ↦ filterInitMeasure d κ) (fun _ ↦ secondLayerRowMeasure m p)).symm

private lemma hasLaw_pairEval_initMeasure (m p d : ℕ) (κ : ℝ) (r : Fin m) :
    HasLaw (fun ω : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → Fin p → ℝ) ↦
        (ω.1 r, ω.2 r))
      ((filterInitMeasure d κ).prod (secondLayerRowMeasure m p))
      ((weightInitMeasure m d κ).prod (secondLayerInitMeasure m p)) := by
  have hmp := measurePreserving_pairPi m p d κ
  have heval := measurePreserving_eval
    (fun _ : Fin m ↦ (filterInitMeasure d κ).prod (secondLayerRowMeasure m p)) r
  exact (heval.comp hmp).hasLaw

private lemma iIndepFun_pairComp_initMeasure {m p d : ℕ} (κ : ℝ)
    {g : Fin m → EuclideanSpace ℝ (Fin d) × (Fin p → ℝ) → ℝ}
    (hg : ∀ r, Measurable (g r)) :
    iIndepFun (fun r (ω : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → Fin p → ℝ)) ↦
        g r (ω.1 r, ω.2 r))
      ((weightInitMeasure m d κ).prod (secondLayerInitMeasure m p)) := by
  have hind := iIndepFun_pi (μ := fun _ : Fin m ↦
    (filterInitMeasure d κ).prod (secondLayerRowMeasure m p))
    (X := g) fun r ↦ (hg r).aemeasurable
  have hmp := measurePreserving_pairPi m p d κ
  refine (iIndepFun_iff_map_fun_eq_pi_map (fun r ↦ ?_)).mpr ?_
  · exact ((hg r).comp (((measurable_pi_apply r).comp measurable_fst).prodMk
      ((measurable_pi_apply r).comp measurable_snd))).aemeasurable
  have hL : (fun ω : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → Fin p → ℝ) ↦
      fun r ↦ g r (ω.1 r, ω.2 r)) =
      (fun (z : Fin m → EuclideanSpace ℝ (Fin d) × (Fin p → ℝ)) r ↦ g r (z r)) ∘
        (MeasurableEquiv.arrowProdEquivProdArrow
          (EuclideanSpace ℝ (Fin d)) (Fin p → ℝ) (Fin m)).symm :=
    rfl
  have hm_g : Measurable (fun (z : Fin m → EuclideanSpace ℝ (Fin d) × (Fin p → ℝ)) r ↦
      g r (z r)) := measurable_pi_iff.mpr fun r ↦ (hg r).comp (measurable_pi_apply r)
  have hpi := hind.map_fun_eq_pi_map (fun r ↦ ((hg r).comp (measurable_pi_apply r)).aemeasurable)
  dsimp only [Function.comp_def] at hpi
  rw [hL, ← Measure.map_map hm_g hmp.measurable, hmp.map_eq, hpi]
  congr 1
  funext r
  have hmr : Measurable (fun z : Fin m → EuclideanSpace ℝ (Fin d) × (Fin p → ℝ) ↦ g r (z r)) :=
    (hg r).comp (measurable_pi_apply r)
  have hr : (fun ω : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → Fin p → ℝ) ↦
        g r (ω.1 r, ω.2 r)) =
      (fun (z : Fin m → EuclideanSpace ℝ (Fin d) × (Fin p → ℝ)) ↦ g r (z r)) ∘
        (MeasurableEquiv.arrowProdEquivProdArrow
          (EuclideanSpace ℝ (Fin d)) (Fin p → ℝ) (Fin m)).symm :=
    rfl
  symm
  rw [hr, ← Measure.map_map hmr hmp.measurable, hmp.map_eq]

/-- Per-filter contribution to the finite-width NTK matrix entry
`ntkMatrix a X W i i'`. -/
def ntkFilterTerm {n p d : ℕ} (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (i i' : Fin n) (w : EuclideanSpace ℝ (Fin d)) (row : Fin p → ℝ) : ℝ :=
  ∑ j : Fin p, ∑ j' : Fin p,
    row j * row j' * ⟪X i j, X i' j'⟫ * actInd (X i j) w * actInd (X i' j') w

theorem ntkMatrix_eq_sum_ntkFilterTerm {n m p d : ℕ} (a : Fin m → Fin p → ℝ)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (i i' : Fin n) :
    ntkMatrix a X W i i' = ∑ r : Fin m, ntkFilterTerm X i i' (W r) (a r) := rfl

theorem abs_ntkFilterTerm_le {n m p d : ℕ}
    {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1)
    {w : EuclideanSpace ℝ (Fin d)} {row : Fin p → ℝ}
    (hrow : ∀ j : Fin p, |row j| = 1 / ((p : ℝ) * Real.sqrt m)) (i i' : Fin n) :
    |ntkFilterTerm X i i' w row| ≤ (m : ℝ)⁻¹ := by
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · have hrow0 : ∀ j : Fin p, row j = 0 := fun j ↦ by
      have hj := hrow j
      rw [Nat.cast_zero, Real.sqrt_zero, mul_zero, div_zero, abs_eq_zero] at hj
      exact hj
    have hz : ntkFilterTerm X i i' w row = 0 := by simp [ntkFilterTerm, hrow0]
    rw [hz, abs_zero]; simp
  rcases Nat.eq_zero_or_pos p with rfl | hppos
  · simp [ntkFilterTerm]
  rw [ntkFilterTerm]
  have hterm : ∀ j j' : Fin p,
      |row j * row j' * ⟪X i j, X i' j'⟫ * actInd (X i j) w * actInd (X i' j') w| ≤
        ((p : ℝ) ^ 2 * m)⁻¹ := by
    intro j j'
    rw [mul_assoc (row j * row j' * ⟪X i j, X i' j'⟫)]
    have hprod : |actInd (X i j) w * actInd (X i' j') w| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_actInd_le_one _ _)).trans
        (abs_actInd_le_one _ _)
    exact abs_ntkSummand_le (hrow j) (hrow j') (hX i j) (hX i' j') hprod
  calc
    |∑ j : Fin p, ∑ j' : Fin p,
        row j * row j' * ⟪X i j, X i' j'⟫ * actInd (X i j) w * actInd (X i' j') w|
      ≤ ∑ j : Fin p, ∑ j' : Fin p,
          |row j * row j' * ⟪X i j, X i' j'⟫ * actInd (X i j) w * actInd (X i' j') w| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _j : Fin p, ∑ _j' : Fin p, ((p : ℝ) ^ 2 * m)⁻¹ :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun j' _ ↦ hterm j j'
    _ = (m : ℝ)⁻¹ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hppos.ne'
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmpos.ne'
        field_simp [hp_ne, hm_ne]

theorem integral_actInd_mul_filterInitMeasure {d : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    ∫ w : EuclideanSpace ℝ (Fin d), actInd x w * actInd x' w ∂(filterInitMeasure d κ) =
      ∫ w : EuclideanSpace ℝ (Fin d), actInd x w * actInd x' w
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hm_act : Measurable (fun w : EuclideanSpace ℝ (Fin d) ↦ actInd x w * actInd x' w) :=
    (measurable_actInd x).mul (measurable_actInd x')
  rw [filterInitMeasure_def,
    integral_map (continuous_const_smul κ).measurable.aemeasurable hm_act.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only
  rw [actInd_smul_right_of_pos x w hκ, actInd_smul_right_of_pos x' w hκ]

theorem integral_ntkFilterTerm_pair {n m p d : ℕ}
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) {κ : ℝ} (hκ : 0 < κ) (i i' : Fin n) :
    ∫ q : EuclideanSpace ℝ (Fin d) × (Fin p → ℝ), ntkFilterTerm X i i' q.1 q.2
        ∂((filterInitMeasure d κ).prod (secondLayerRowMeasure m p)) =
      (m : ℝ)⁻¹ * infNtkMatrix X i i' := by
  set μw := filterInitMeasure d κ
  set μr := secondLayerRowMeasure m p
  have hm_term : ∀ j j' : Fin p, Measurable (fun q : EuclideanSpace ℝ (Fin d) × (Fin p → ℝ) ↦
      q.2 j * q.2 j' * ⟪X i j, X i' j'⟫ * actInd (X i j) q.1 * actInd (X i' j') q.1) := by
    intro j j'
    have h1 : Measurable (fun q : EuclideanSpace ℝ (Fin d) × (Fin p → ℝ) ↦ q.2 j * q.2 j') :=
      ((measurable_pi_apply j).comp measurable_snd).mul
        ((measurable_pi_apply j').comp measurable_snd)
    have h2 : Measurable (fun q : EuclideanSpace ℝ (Fin d) × (Fin p → ℝ) ↦
        actInd (X i j) q.1 * actInd (X i' j') q.1) :=
      ((measurable_actInd (X i j)).comp measurable_fst).mul
        ((measurable_actInd (X i' j')).comp measurable_fst)
    have heq : (fun q : EuclideanSpace ℝ (Fin d) × (Fin p → ℝ) ↦
          q.2 j * q.2 j' * ⟪X i j, X i' j'⟫ * actInd (X i j) q.1 * actInd (X i' j') q.1) =
        fun q ↦ (q.2 j * q.2 j' * ⟪X i j, X i' j'⟫) *
          (actInd (X i j) q.1 * actInd (X i' j') q.1) := by funext q; ring
    rw [heq]
    exact (h1.mul_const _).mul h2
  have hint : ∀ j j' : Fin p, Integrable (fun q : EuclideanSpace ℝ (Fin d) × (Fin p → ℝ) ↦
      q.2 j * q.2 j' * ⟪X i j, X i' j'⟫ * actInd (X i j) q.1 * actInd (X i' j') q.1)
      (μw.prod μr) := by
    intro j j'
    have hae : ∀ᵐ q ∂(μw.prod μr),
        ∀ k : Fin p, |q.2 k| = 1 / ((p : ℝ) * Real.sqrt m) :=
      Measure.quasiMeasurePreserving_snd.ae (ae_abs_secondLayerRowMeasure m p)
    refine Integrable.of_bound (hm_term j j').aestronglyMeasurable
      ((1 / ((p : ℝ) * Real.sqrt m)) ^ 2 * |⟪X i j, X i' j'⟫|) ?_
    filter_upwards [hae] with q hq
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, hq j, hq j', ← sq]
    have hact : |actInd (X i j) q.1| * |actInd (X i' j') q.1| ≤ 1 :=
      (mul_le_of_le_one_left (abs_nonneg _) (abs_actInd_le_one _ _)).trans
        (abs_actInd_le_one _ _)
    calc
      (1 / ((p : ℝ) * Real.sqrt m)) ^ 2 * |⟪X i j, X i' j'⟫| *
          |actInd (X i j) q.1| * |actInd (X i' j') q.1|
        = (1 / ((p : ℝ) * Real.sqrt m)) ^ 2 * |⟪X i j, X i' j'⟫| *
            (|actInd (X i j) q.1| * |actInd (X i' j') q.1|) := by ring
      _ ≤ (1 / ((p : ℝ) * Real.sqrt m)) ^ 2 * |⟪X i j, X i' j'⟫| * 1 :=
          mul_le_mul_of_nonneg_left hact (by positivity)
      _ = (1 / ((p : ℝ) * Real.sqrt m)) ^ 2 * |⟪X i j, X i' j'⟫| := mul_one _
  calc
    ∫ q, ntkFilterTerm X i i' q.1 q.2 ∂(μw.prod μr)
      = ∑ j : Fin p, ∑ j' : Fin p, ∫ q, q.2 j * q.2 j' * ⟪X i j, X i' j'⟫ *
          actInd (X i j) q.1 * actInd (X i' j') q.1 ∂(μw.prod μr) := by
          unfold ntkFilterTerm
          rw [integral_finsetSum Finset.univ fun j _ ↦
            integrable_finsetSum Finset.univ fun j' _ ↦ hint j j']
          exact Finset.sum_congr rfl fun j _ ↦
            integral_finsetSum Finset.univ fun j' _ ↦ hint j j'
    _ = ∑ j : Fin p, ∑ j' : Fin p,
          (∫ w, actInd (X i j) w * actInd (X i' j') w ∂μw) *
            ((∫ row, row j * row j' ∂μr) * ⟪X i j, X i' j'⟫) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
          let f : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ actInd (X i j) w * actInd (X i' j') w
          let g : (Fin p → ℝ) → ℝ := fun row ↦ row j * row j' * ⟪X i j, X i' j'⟫
          have hfac : (fun q : EuclideanSpace ℝ (Fin d) × (Fin p → ℝ) ↦
                q.2 j * q.2 j' * ⟪X i j, X i' j'⟫ * actInd (X i j) q.1 * actInd (X i' j') q.1) =
              fun q ↦ f q.1 * g q.2 := by funext q; dsimp [f, g]; ring
          rw [hfac, integral_prod_mul f g]
          dsimp only [f, g]
          rw [integral_mul_const]
    _ = ∑ j : Fin p, ∑ j' : Fin p,
          (∫ w, actInd (X i j) w * actInd (X i' j') w ∂μw) *
            ((if j = j' then ((p : ℝ) ^ 2 * m)⁻¹ else 0) * ⟪X i j, X i' j'⟫) := by
          dsimp only [μr]
          simp_rw [integral_secondLayerRowMeasure_mul]
    _ = ∑ j : Fin p,
          (∫ w, actInd (X i j) w * actInd (X i' j) w ∂μw) *
            (((p : ℝ) ^ 2 * m)⁻¹ * ⟪X i j, X i' j⟫) := by
          refine Finset.sum_congr rfl fun j _ ↦ by simp
    _ = (m : ℝ)⁻¹ * infNtkMatrix X i i' := by
          dsimp only [μw]
          rw [infNtkMatrix_apply]
          simp_rw [integral_actInd_mul_filterInitMeasure hκ]
          have hterm_eq : ∀ j : Fin p,
              (∫ w, actInd (X i j) w * actInd (X i' j) w
                ∂stdGaussian (EuclideanSpace ℝ (Fin d))) *
                (((p : ℝ) ^ 2 * m)⁻¹ * ⟪X i j, X i' j⟫) =
              (m : ℝ)⁻¹ * (((p : ℝ) ^ 2)⁻¹ * (⟪X i j, X i' j⟫ *
                ∫ w, actInd (X i j) w * actInd (X i' j) w
                  ∂stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
            intro j
            rw [_root_.mul_inv_rev]
            ring
          simp_rw [hterm_eq, ← Finset.mul_sum]

theorem abs_infNtkMatrix_le {n p d : ℕ}
    {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1) (i i' : Fin n) :
    |infNtkMatrix X i i'| ≤ 1 := by
  rcases Nat.eq_zero_or_pos p with rfl | hppos
  · simp [infNtkMatrix_apply]
  rw [infNtkMatrix_apply, abs_mul, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  have hterm : ∀ j : Fin p,
      |⟪X i j, X i' j⟫ * ∫ w : EuclideanSpace ℝ (Fin d), actInd (X i j) w * actInd (X i' j) w
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))| ≤ 1 := by
    intro j
    rw [abs_mul]
    have hin : |⟪X i j, X i' j⟫| ≤ 1 :=
      (abs_real_inner_le_norm _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (hX i j)).trans (hX i' j))
    have hint_le : |∫ w : EuclideanSpace ℝ (Fin d), actInd (X i j) w * actInd (X i' j) w
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))| ≤ 1 := by
      have hnonneg : 0 ≤ ∫ w : EuclideanSpace ℝ (Fin d), actInd (X i j) w * actInd (X i' j) w
          ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) :=
        integral_nonneg fun w ↦ mul_nonneg (actInd_nonneg _ _) (actInd_nonneg _ _)
      rw [abs_of_nonneg hnonneg]
      calc
        ∫ w : EuclideanSpace ℝ (Fin d), actInd (X i j) w * actInd (X i' j) w
            ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))
          ≤ ∫ _w : EuclideanSpace ℝ (Fin d), (1 : ℝ)
              ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
            refine integral_mono ?_ (integrable_const 1) fun w ↦
              (mul_le_of_le_one_left (actInd_nonneg _ _) (actInd_le_one _ _)).trans
                (actInd_le_one _ _)
            exact Integrable.of_bound
              ((measurable_actInd _).mul (measurable_actInd _)).aestronglyMeasurable 1
              (ae_of_all _ fun w ↦ by
                rw [Real.norm_eq_abs, abs_mul]
                exact (mul_le_of_le_one_left (abs_nonneg _) (abs_actInd_le_one _ _)).trans
                  (abs_actInd_le_one _ _))
        _ = 1 := by simp [integral_const, probReal_univ]
    exact (mul_le_of_le_one_left (abs_nonneg _) hin).trans hint_le
  calc
    ((p : ℝ) ^ 2)⁻¹ * |∑ j : Fin p, ⟪X i j, X i' j⟫ *
        ∫ w : EuclideanSpace ℝ (Fin d), actInd (X i j) w * actInd (X i' j) w
          ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))|
      ≤ ((p : ℝ) ^ 2)⁻¹ * ∑ j : Fin p, |⟪X i j, X i' j⟫ *
          ∫ w : EuclideanSpace ℝ (Fin d), actInd (X i j) w * actInd (X i' j) w
            ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr (sq_nonneg _))
    _ ≤ ((p : ℝ) ^ 2)⁻¹ * ∑ _j : Fin p, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hterm j)
          (inv_nonneg.mpr (sq_nonneg _))
    _ = (p : ℝ)⁻¹ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hppos.ne'
        field_simp [hp_ne]
    _ ≤ 1 := by
        rw [inv_le_one₀ (Nat.cast_pos.mpr hppos)]
        exact_mod_cast hppos

private lemma measurable_ntkFilterTerm {n p d : ℕ}
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (i i' : Fin n) :
    Measurable (fun q : EuclideanSpace ℝ (Fin d) × (Fin p → ℝ) ↦
      ntkFilterTerm X i i' q.1 q.2) := by
  unfold ntkFilterTerm
  refine Finset.measurable_sum Finset.univ fun j _ ↦
    Finset.measurable_sum Finset.univ fun j' _ ↦ ?_
  have h1 : Measurable (fun q : EuclideanSpace ℝ (Fin d) × (Fin p → ℝ) ↦ q.2 j * q.2 j') :=
    ((measurable_pi_apply j).comp measurable_snd).mul
      ((measurable_pi_apply j').comp measurable_snd)
  have h2 : Measurable (fun q : EuclideanSpace ℝ (Fin d) × (Fin p → ℝ) ↦
      actInd (X i j) q.1 * actInd (X i' j') q.1) :=
    ((measurable_actInd (X i j)).comp measurable_fst).mul
      ((measurable_actInd (X i' j')).comp measurable_fst)
  have heq : (fun q : EuclideanSpace ℝ (Fin d) × (Fin p → ℝ) ↦
        q.2 j * q.2 j' * ⟪X i j, X i' j'⟫ * actInd (X i j) q.1 * actInd (X i' j') q.1) =
      fun q ↦ (q.2 j * q.2 j' * ⟪X i j, X i' j'⟫) *
        (actInd (X i j) q.1 * actInd (X i' j') q.1) := by funext q; ring
  rw [heq]
  exact (h1.mul_const _).mul h2

private lemma measurable_ntkMatrix_entry {n m p d : ℕ}
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (i i' : Fin n) :
    Measurable (fun ω : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → Fin p → ℝ) ↦
      ntkMatrix ω.2 X ω.1 i i') := by
  unfold ntkMatrix
  refine Finset.measurable_sum Finset.univ fun r _ ↦
    Finset.measurable_sum Finset.univ fun j _ ↦
      Finset.measurable_sum Finset.univ fun j' _ ↦ ?_
  have hm1 : Measurable (fun ω : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → Fin p → ℝ) ↦
      ω.2 r j * ω.2 r j' * ⟪X i j, X i' j'⟫) := by fun_prop
  have hm2 : Measurable (fun ω : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → Fin p → ℝ) ↦
      actInd (X i j) (ω.1 r)) :=
    (measurable_actInd (X i j)).comp ((measurable_pi_apply r).comp measurable_fst)
  have hm3 : Measurable (fun ω : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → Fin p → ℝ) ↦
      actInd (X i' j') (ω.1 r)) :=
    (measurable_actInd (X i' j')).comp ((measurable_pi_apply r).comp measurable_fst)
  exact (hm1.mul hm2).mul hm3

/-- Hoeffding entrywise concentration of $\mathbf{H}(\mathbf{W}_0)$ around $\mathbf{H}^\infty$:
for $m > 0$, $\kappa > 0$, $\|\hat{\mathbf{x}}_i^{(j)}\|_2 \le 1$, and $t \ge 0$,
$\mathbb{P}_{\mathbf{W}_0, \mathbf{a}}(|H(\mathbf{W}_0)_{ii'} - H^\infty_{ii'}| \ge t) \le
2 \exp(-m t^2 / 2)$. -/
theorem prob_abs_ntkMatrix_sub_infNtkMatrix_gt_le {n m p d : ℕ} (hm : 0 < m)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1)
    {κ t : ℝ} (hκ : 0 < κ) (ht : 0 ≤ t) (i i' : Fin n) :
    ((weightInitMeasure m d κ).prod (secondLayerInitMeasure m p)).real
        {ω | t ≤ |ntkMatrix ω.2 X ω.1 i i' - infNtkMatrix X i i'|} ≤
      2 * Real.exp (-(m : ℝ) * t ^ 2 / 2) := by
  set P := (weightInitMeasure m d κ).prod (secondLayerInitMeasure m p)
  set μ₀ := infNtkMatrix X i i'
  set g : EuclideanSpace ℝ (Fin d) × (Fin p → ℝ) → ℝ :=
    fun q ↦ (m : ℝ) * ntkFilterTerm X i i' q.1 q.2 - μ₀
  have hg_meas : Measurable g := ((measurable_ntkFilterTerm X i i').const_mul (m : ℝ)).sub_const μ₀
  set Y : Fin m → (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → Fin p → ℝ) → ℝ :=
    fun r ω ↦ g (ω.1 r, ω.2 r)
  have hindep : iIndepFun Y P := iIndepFun_pairComp_initMeasure κ fun _ ↦ hg_meas
  have hae_a : ∀ᵐ ω : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → Fin p → ℝ) ∂P,
      IsSecondLayerWeight ω.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_isSecondLayerWeight_secondLayerInitMeasure m p)
  have hY_subG : ∀ r : Fin m, HasSubgaussianMGF (Y r) 1 P := by
    intro r
    have hlaw := hasLaw_pairEval_initMeasure m p d κ r
    have hm_Yr : AEMeasurable (Y r) P :=
      (hg_meas.comp (((measurable_pi_apply r).comp measurable_fst).prodMk
        ((measurable_pi_apply r).comp measurable_snd))).aemeasurable
    have hae_Y : ∀ᵐ ω ∂P, Y r ω ∈ Set.Icc (-1 - μ₀) (1 - μ₀) := by
      filter_upwards [hae_a] with ω hω
      have hterm := abs_ntkFilterTerm_le hX (w := ω.1 r) (row := ω.2 r)
        (fun j ↦ hω.abs_eq r j) i i'
      have hmul : |(m : ℝ) * ntkFilterTerm X i i' (ω.1 r) (ω.2 r)| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
        calc
          (m : ℝ) * |ntkFilterTerm X i i' (ω.1 r) (ω.2 r)| ≤ (m : ℝ) * (m : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left hterm (Nat.cast_nonneg m)
          _ = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm.ne')
      obtain ⟨hlo, hhi⟩ := abs_le.mp hmul
      exact ⟨by simp only [Y, g]; linarith, by simp only [Y, g]; linarith⟩
    have hmean : P[Y r] = 0 := by
      have hcomp := hlaw.integral_comp hg_meas.aestronglyMeasurable
      change P[Y r] = ∫ q, g q ∂((filterInitMeasure d κ).prod (secondLayerRowMeasure m p)) at hcomp
      rw [hcomp]
      have hint_term : Integrable (fun q : EuclideanSpace ℝ (Fin d) × (Fin p → ℝ) ↦
          (m : ℝ) * ntkFilterTerm X i i' q.1 q.2)
          ((filterInitMeasure d κ).prod (secondLayerRowMeasure m p)) := by
        refine Integrable.of_bound
          ((measurable_ntkFilterTerm X i i').const_mul _).aestronglyMeasurable 1 ?_
        filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_abs_secondLayerRowMeasure m p)]
          with q hq
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
        calc
          (m : ℝ) * |ntkFilterTerm X i i' q.1 q.2| ≤ (m : ℝ) * (m : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left (abs_ntkFilterTerm_le hX hq i i') (Nat.cast_nonneg m)
          _ = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm.ne')
      dsimp only [g]
      rw [integral_sub hint_term (integrable_const μ₀), integral_const_mul,
        integral_ntkFilterTerm_pair X hκ i i', integral_const, smul_eq_mul, probReal_univ, one_mul,
        ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), one_mul, sub_self]
    have hsg := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hm_Yr hae_Y hmean
    have hparam : (‖(1 - μ₀) - (-1 - μ₀)‖₊ / 2 : ℝ≥0) ^ 2 = 1 := by
      ext
      simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs,
        NNReal.coe_ofNat, NNReal.coe_one]
      norm_num
    rwa [hparam] at hsg
  have hpos := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep
    (s := Finset.univ) (fun r _ ↦ hY_subG r) (show 0 ≤ (m : ℝ) * t by positivity)
  have hindep_neg : iIndepFun (fun r ω ↦ -Y r ω) P :=
    hindep.comp (fun _ ↦ (- ·)) fun _ ↦ measurable_neg
  have hneg := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep_neg
    (s := Finset.univ) (fun r _ ↦ (hY_subG r).neg) (show 0 ≤ (m : ℝ) * t by positivity)
  have hexp_eq : -((m : ℝ) * t) ^ 2 / (2 * ↑(∑ _r : Fin m, (1 : ℝ≥0))) =
      -(m : ℝ) * t ^ 2 / 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      NNReal.coe_natCast]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp [hm_ne]
  rw [hexp_eq] at hpos hneg
  have hsum_eq : ∀ ω, ∑ r : Fin m, Y r ω =
      (m : ℝ) * (ntkMatrix ω.2 X ω.1 i i' - infNtkMatrix X i i') := by
    intro ω
    simp only [Y, g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, ← ntkMatrix_eq_sum_ntkFilterTerm]
    ring
  have hsub : {ω : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → Fin p → ℝ) |
        t ≤ |ntkMatrix ω.2 X ω.1 i i' - infNtkMatrix X i i'|} ⊆
      {ω | (m : ℝ) * t ≤ ∑ r : Fin m, Y r ω} ∪
        {ω | (m : ℝ) * t ≤ ∑ r : Fin m, -Y r ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rw [hsum_eq, Finset.sum_neg_distrib, hsum_eq]
    have hmul : (m : ℝ) * t ≤ |(m : ℝ) * (ntkMatrix ω.2 X ω.1 i i' - infNtkMatrix X i i')| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
      exact mul_le_mul_of_nonneg_left hω (Nat.cast_nonneg m)
    rcases le_abs.mp hmul with h1 | h2
    · left; exact h1
    · right; linarith
  calc
    P.real {ω | t ≤ |ntkMatrix ω.2 X ω.1 i i' - infNtkMatrix X i i'|}
      ≤ P.real ({ω | (m : ℝ) * t ≤ ∑ r : Fin m, Y r ω} ∪
          {ω | (m : ℝ) * t ≤ ∑ r : Fin m, -Y r ω}) := measureReal_mono hsub
    _ ≤ P.real {ω | (m : ℝ) * t ≤ ∑ r : Fin m, Y r ω} +
          P.real {ω | (m : ℝ) * t ≤ ∑ r : Fin m, -Y r ω} := measureReal_union_le _ _
    _ ≤ Real.exp (-(m : ℝ) * t ^ 2 / 2) + Real.exp (-(m : ℝ) * t ^ 2 / 2) := add_le_add hpos hneg
    _ = 2 * Real.exp (-(m : ℝ) * t ^ 2 / 2) := by ring

/-- Uniform entrywise Hoeffding concentration of $\mathbf{H}(\mathbf{W}_0)$ around
$\mathbf{H}^\infty$: with probability at least $1 - 2 n^2 \exp(-m t^2 / 2)$ over
$(\mathbf{W}_0, \mathbf{a})$, every entry $(i, i')$ satisfies
$|H(\mathbf{W}_0)_{ii'} - H^\infty_{ii'}| \le t$. -/
theorem prob_forall_abs_ntkMatrix_sub_infNtkMatrix_le {n m p d : ℕ} (hm : 0 < m)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1)
    {κ t : ℝ} (hκ : 0 < κ) (ht : 0 ≤ t) :
    1 - 2 * (n : ℝ) ^ 2 * Real.exp (-(m : ℝ) * t ^ 2 / 2) ≤
      ((weightInitMeasure m d κ).prod (secondLayerInitMeasure m p)).real
        {ω | ∀ i i' : Fin n, |ntkMatrix ω.2 X ω.1 i i' - infNtkMatrix X i i'| ≤ t} := by
  set P := (weightInitMeasure m d κ).prod (secondLayerInitMeasure m p)
  set B : Fin n × Fin n → Set ((Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → Fin p → ℝ)) :=
    fun q ↦ {ω | t < |ntkMatrix ω.2 X ω.1 q.1 q.2 - infNtkMatrix X q.1 q.2|}
  have hcompl : {ω : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → Fin p → ℝ) |
        ∀ i i' : Fin n, |ntkMatrix ω.2 X ω.1 i i' - infNtkMatrix X i i'| ≤ t} =
      (⋃ q : Fin n × Fin n, B q)ᶜ := by
    ext ω; simp [B, Prod.forall]
  have hmeas_B : ∀ q : Fin n × Fin n, MeasurableSet (B q) := fun q ↦
    measurableSet_lt measurable_const
      (continuous_abs.measurable.comp ((measurable_ntkMatrix_entry X q.1 q.2).sub_const _))
  rw [hcompl, probReal_compl_eq_one_sub (MeasurableSet.iUnion hmeas_B)]
  have hunion : P.real (⋃ q : Fin n × Fin n, B q) ≤ ∑ q : Fin n × Fin n, P.real (B q) :=
    measureReal_iUnion_fintype_le B
  have hsum : ∑ q : Fin n × Fin n, P.real (B q) ≤
      2 * (n : ℝ) ^ 2 * Real.exp (-(m : ℝ) * t ^ 2 / 2) := by
    calc
      ∑ q : Fin n × Fin n, P.real (B q)
        ≤ ∑ q : Fin n × Fin n,
            P.real {ω | t ≤ |ntkMatrix ω.2 X ω.1 q.1 q.2 - infNtkMatrix X q.1 q.2|} :=
          Finset.sum_le_sum fun q _ ↦ measureReal_mono fun ω
            (hω : t < |ntkMatrix ω.2 X ω.1 q.1 q.2 - infNtkMatrix X q.1 q.2|) ↦ le_of_lt hω
      _ ≤ ∑ _q : Fin n × Fin n, (2 * Real.exp (-(m : ℝ) * t ^ 2 / 2)) :=
          Finset.sum_le_sum fun q _ ↦
            prob_abs_ntkMatrix_sub_infNtkMatrix_gt_le hm X hX hκ ht q.1 q.2
      _ = 2 * (n : ℝ) ^ 2 * Real.exp (-(m : ℝ) * t ^ 2 / 2) := by
          simp [Fintype.card_prod, sq]; ring
  linarith

/-- Deterministic entrywise perturbation of the finite-width NTK matrix inside the $R$-ball around
$\mathbf{W}_0$: when $|P_{ij}^\perp| \le B$ for all $i, j$ and
$\|\mathbf{w}_r - \mathbf{w}_{0,r}\|_2 \le R$ for all $r$, every entry satisfies
$|H(\mathbf{W})_{ii'} - H(\mathbf{W}_0)_{ii'}| \le 2 B / m$. -/
theorem abs_ntkMatrix_sub_le_of_forall_card_actFlipSet_le {n m p d : ℕ}
    {a : Fin m → Fin p → ℝ} (ha : IsSecondLayerWeight a)
    {X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1)
    {W₀ W : Fin m → EuclideanSpace ℝ (Fin d)} {R B : ℝ} (hB : 0 ≤ B)
    (hW : ∀ r : Fin m, ‖W r - W₀ r‖ ≤ R)
    (hflip : ∀ (i : Fin n) (j : Fin p), ((actFlipSet (X i j) R W₀).card : ℝ) ≤ B)
    (i i' : Fin n) :
    |ntkMatrix a X W i i' - ntkMatrix a X W₀ i i'| ≤ 2 * (B / m) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · have h0 : ntkMatrix a X W i i' = 0 ∧ ntkMatrix a X W₀ i i' = 0 := by
      simp [ntkMatrix_apply, Finset.eq_empty_of_isEmpty]
    rw [h0.1, h0.2, sub_self, abs_zero]
    simp
  rcases Nat.eq_zero_or_pos p with rfl | hppos
  · have h0 : ntkMatrix a X W i i' = 0 ∧ ntkMatrix a X W₀ i i' = 0 := by simp [ntkMatrix_apply]
    rw [h0.1, h0.2, sub_self, abs_zero]
    exact mul_nonneg zero_le_two (div_nonneg hB (Nat.cast_nonneg m))
  have hdiff : ntkMatrix a X W i i' - ntkMatrix a X W₀ i i' =
      ∑ j : Fin p, ∑ j' : Fin p,
        ∑ r ∈ (actFlipSet (X i j) R W₀ ∪ actFlipSet (X i' j') R W₀),
          a r j * a r j' * ⟪X i j, X i' j'⟫ *
            (actInd (X i j) (W r) * actInd (X i' j') (W r) -
              actInd (X i j) (W₀ r) * actInd (X i' j') (W₀ r)) := by
    simp only [ntkMatrix_apply, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    have hswap : (∑ j : Fin p, ∑ r : Fin m, ∑ j' : Fin p,
          (a r j * a r j' * ⟪X i j, X i' j'⟫ * actInd (X i j) (W r) * actInd (X i' j') (W r) -
            a r j * a r j' * ⟪X i j, X i' j'⟫ * actInd (X i j) (W₀ r) *
              actInd (X i' j') (W₀ r))) =
        ∑ j : Fin p, ∑ j' : Fin p, ∑ r : Fin m,
          a r j * a r j' * ⟪X i j, X i' j'⟫ *
            (actInd (X i j) (W r) * actInd (X i' j') (W r) -
              actInd (X i j) (W₀ r) * actInd (X i' j') (W₀ r)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j' _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hswap]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
    refine (Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_).symm
    have hnot1 : ¬ actChangeEvent (X i j) R (W₀ r) := fun h ↦
      hr (Finset.mem_union_left _ (mem_actFlipSet.mpr h))
    have hnot2 : ¬ actChangeEvent (X i' j') R (W₀ r) := fun h ↦
      hr (Finset.mem_union_right _ (mem_actFlipSet.mpr h))
    rw [actInd_eq_of_not_actChangeEvent hnot1 (hW r),
      actInd_eq_of_not_actChangeEvent hnot2 (hW r), sub_self, mul_zero]
  have hterm : ∀ (j j' : Fin p) (r : Fin m),
      |a r j * a r j' * ⟪X i j, X i' j'⟫ *
          (actInd (X i j) (W r) * actInd (X i' j') (W r) -
            actInd (X i j) (W₀ r) * actInd (X i' j') (W₀ r))| ≤ ((p : ℝ) ^ 2 * m)⁻¹ := by
    intro j j' r
    have hprod : |actInd (X i j) (W r) * actInd (X i' j') (W r) -
        actInd (X i j) (W₀ r) * actInd (X i' j') (W₀ r)| ≤ 1 := by
      have hp1 : actInd (X i j) (W r) * actInd (X i' j') (W r) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg (actInd_nonneg _ _) (actInd_nonneg _ _),
          (mul_le_of_le_one_left (actInd_nonneg _ _) (actInd_le_one _ _)).trans
            (actInd_le_one _ _)⟩
      have hp2 : actInd (X i j) (W₀ r) * actInd (X i' j') (W₀ r) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg (actInd_nonneg _ _) (actInd_nonneg _ _),
          (mul_le_of_le_one_left (actInd_nonneg _ _) (actInd_le_one _ _)).trans
            (actInd_le_one _ _)⟩
      exact abs_le.mpr ⟨by linarith [hp1.1, hp2.2], by linarith [hp1.2, hp2.1]⟩
    exact abs_ntkSummand_le (ha.abs_eq r j) (ha.abs_eq r j') (hX i j) (hX i' j') hprod
  rw [hdiff]
  calc
    |∑ j : Fin p, ∑ j' : Fin p,
        ∑ r ∈ (actFlipSet (X i j) R W₀ ∪ actFlipSet (X i' j') R W₀),
          a r j * a r j' * ⟪X i j, X i' j'⟫ *
            (actInd (X i j) (W r) * actInd (X i' j') (W r) -
              actInd (X i j) (W₀ r) * actInd (X i' j') (W₀ r))|
      ≤ ∑ j : Fin p, ∑ j' : Fin p,
          ∑ r ∈ (actFlipSet (X i j) R W₀ ∪ actFlipSet (X i' j') R W₀),
            |a r j * a r j' * ⟪X i j, X i' j'⟫ *
              (actInd (X i j) (W r) * actInd (X i' j') (W r) -
                actInd (X i j) (W₀ r) * actInd (X i' j') (W₀ r))| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
              Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ j : Fin p, ∑ j' : Fin p,
          ((actFlipSet (X i j) R W₀ ∪ actFlipSet (X i' j') R W₀).card : ℝ) *
            ((p : ℝ) ^ 2 * m)⁻¹ := by
          refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun j' _ ↦ ?_
          exact (Finset.sum_le_sum fun r _ ↦ hterm j j' r).trans (by simp)
    _ ≤ ∑ _j : Fin p, ∑ _j' : Fin p, (2 * B) * ((p : ℝ) ^ 2 * m)⁻¹ := by
          refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun j' _ ↦ ?_
          refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (by positivity))
          have hcard : (actFlipSet (X i j) R W₀ ∪ actFlipSet (X i' j') R W₀).card ≤
              (actFlipSet (X i j) R W₀).card + (actFlipSet (X i' j') R W₀).card :=
            Finset.card_union_le _ _
          have hcast : ((actFlipSet (X i j) R W₀ ∪ actFlipSet (X i' j') R W₀).card : ℝ) ≤
              ((actFlipSet (X i j) R W₀).card : ℝ) + ((actFlipSet (X i' j') R W₀).card : ℝ) := by
            exact_mod_cast hcard
          linarith [hflip i j, hflip i' j']
    _ = 2 * (B / m) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hppos.ne'
          field_simp [hp_ne]

private lemma measurableSet_forall_card_actFlipSet_le {n m p d : ℕ}
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (R B : ℝ) :
    MeasurableSet {W₀ : Fin m → EuclideanSpace ℝ (Fin d) | ∀ (i : Fin n) (j : Fin p),
      ((actFlipSet (X i j) R W₀).card : ℝ) ≤ B} := by
  have hcompl : {W₀ : Fin m → EuclideanSpace ℝ (Fin d) | ∀ (i : Fin n) (j : Fin p),
        ((actFlipSet (X i j) R W₀).card : ℝ) ≤ B} =
      (⋃ q : Fin n × Fin p, {W₀ | B < ((actFlipSet (X q.1 q.2) R W₀).card : ℝ)})ᶜ := by
    ext W₀; simp [Prod.forall]
  rw [hcompl]
  refine (MeasurableSet.iUnion fun q ↦ ?_).compl
  have hfun : (fun W₀ : Fin m → EuclideanSpace ℝ (Fin d) ↦
        ((actFlipSet (X q.1 q.2) R W₀).card : ℝ)) =
      fun W₀ ↦ ∑ r : Fin m, ({w₀ | actChangeEvent (X q.1 q.2) R w₀}.indicator
        (fun _ ↦ (1 : ℝ)) (W₀ r)) := by
    funext W₀
    rw [card_actFlipSet_cast]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases h : actChangeEvent (X q.1 q.2) R (W₀ r) <;> simp [h]
  exact measurableSet_lt measurable_const (hfun ▸ Finset.measurable_sum Finset.univ fun r _ ↦
    ((measurable_indicator_const_iff 1).mpr
      (measurableSet_actChangeEvent (X q.1 q.2) R)).comp (measurable_pi_apply r))

private lemma measurableSet_forall_ntkEntryDiff_le {n m p d : ℕ}
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    MeasurableSet {ω : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → Fin p → ℝ) |
      ∀ i i' : Fin n, |ntkMatrix ω.2 X ω.1 i i' - infNtkMatrix X i i'| ≤ t} := by
  have hcompl : {ω : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → Fin p → ℝ) |
        ∀ i i' : Fin n, |ntkMatrix ω.2 X ω.1 i i' - infNtkMatrix X i i'| ≤ t} =
      (⋃ q : Fin n × Fin n,
        {ω | t < |ntkMatrix ω.2 X ω.1 q.1 q.2 - infNtkMatrix X q.1 q.2|})ᶜ := by
    ext ω; simp [Prod.forall]
  rw [hcompl]
  refine (MeasurableSet.iUnion fun q ↦ ?_).compl
  have hm_q : Measurable (fun ω : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → Fin p → ℝ) ↦
      |ntkMatrix ω.2 X ω.1 q.1 q.2 - infNtkMatrix X q.1 q.2|) :=
    continuous_abs.measurable.comp ((measurable_ntkMatrix_entry X q.1 q.2).sub_const _)
  exact measurableSet_lt measurable_const hm_q

/-- **Lemma D.5 (uniform NTK lower bound inside the $R$-ball)**: if $0 < \lambda_0 \le
\lambda_{\min}(\mathbf{H}^\infty)$ and $R \le \frac{\kappa \lambda_0}{24 n}$, then with
probability at least $1 - n p e^{-m \kappa^{-1} R} - 2 n^2 e^{-m (\lambda_0 / (4 n))^2 / 2}$
over initialization $(\mathbf{W}_0, \mathbf{a})$, simultaneously for every $\mathbf{W}$ with
$\|\mathbf{w}_r - \mathbf{w}_{0,r}\|_2 \le R$, we have
$\lambda_{\min}(\mathbf{H}(\mathbf{W})) \ge \lambda_0 / 2$ together with the flip-set bound
$|P_{ij}^\perp| \le 3 m \kappa^{-1} R$. -/
theorem prob_eigenvalues₀_last_ntkMatrix_ge {n m p d : ℕ} (hn : 0 < n) (hm : 0 < m)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1)
    {κ R lam0 : ℝ} (hκ : 0 < κ) (hR₀ : 0 ≤ R) (hlam0 : 0 < lam0)
    (hinf : lam0 ≤ (infNtkMatrix_isHermitian X).eigenvalues₀
      ⟨n - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt hn Nat.one_pos⟩)
    (hR_ub : R ≤ κ * lam0 / (24 * n)) :
    1 - (n * p : ℝ) * Real.exp (-(m : ℝ) * κ⁻¹ * R) -
        2 * (n : ℝ) ^ 2 * Real.exp (-(m : ℝ) * (lam0 / (4 * n)) ^ 2 / 2) ≤
      ((weightInitMeasure m d κ).prod (secondLayerInitMeasure m p)).real
        {ω | IsSecondLayerWeight ω.2 ∧
          (∀ (i : Fin n) (j : Fin p),
            ((actFlipSet (X i j) R ω.1).card : ℝ) ≤ 3 * (m : ℝ) * κ⁻¹ * R) ∧
          ∀ W : Fin m → EuclideanSpace ℝ (Fin d), (∀ r : Fin m, ‖W r - ω.1 r‖ ≤ R) →
            lam0 / 2 ≤ (ntkMatrix_isHermitian ω.2 X W).eigenvalues₀
              ⟨n - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt hn Nat.one_pos⟩} := by
  set μW := weightInitMeasure m d κ
  set μa := secondLayerInitMeasure m p
  set P := μW.prod μa
  set E1 : Set ((Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → Fin p → ℝ)) :=
    {ω | IsSecondLayerWeight ω.2}
  set E2 : Set ((Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → Fin p → ℝ)) :=
    {ω | ∀ (i : Fin n) (j : Fin p),
      ((actFlipSet (X i j) R ω.1).card : ℝ) ≤ 3 * (m : ℝ) * κ⁻¹ * R}
  set E3 : Set ((Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → Fin p → ℝ)) :=
    {ω | ∀ i i' : Fin n,
      |ntkMatrix ω.2 X ω.1 i i' - infNtkMatrix X i i'| ≤ lam0 / (4 * n)}
  have hE1_meas : MeasurableSet E1 := by
    have heq : E1 = ⋂ q : Fin m × Fin p,
        ({ω : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → Fin p → ℝ) |
          ω.2 q.1 q.2 = 1 / ((p : ℝ) * Real.sqrt m)} ∪
        {ω | ω.2 q.1 q.2 = -(1 / ((p : ℝ) * Real.sqrt m))}) := by
      ext ω; simp [E1, isSecondLayerWeight_iff, Prod.forall]
    rw [heq]
    exact MeasurableSet.iInter fun q ↦
      ((measurableSet_singleton _).preimage
        ((measurable_pi_apply q.2).comp ((measurable_pi_apply q.1).comp measurable_snd))).union
      ((measurableSet_singleton _).preimage
        ((measurable_pi_apply q.2).comp ((measurable_pi_apply q.1).comp measurable_snd)))
  have hE1 : P.real E1 = 1 := by
    have hae : ∀ᵐ ω ∂P, ω ∈ E1 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_isSecondLayerWeight_secondLayerInitMeasure m p)
    have hE1_compl : P.real E1ᶜ = 0 := by
      rw [measureReal_eq_zero_iff]
      exact ae_iff.mp hae
    rw [show E1 = E1ᶜᶜ from (compl_compl E1).symm, probReal_compl_eq_one_sub hE1_meas.compl,
      hE1_compl, sub_zero]
  have hmeas_W : MeasurableSet {W₀ : Fin m → EuclideanSpace ℝ (Fin d) |
      ∀ (i : Fin n) (j : Fin p),
        ((actFlipSet (X i j) R W₀).card : ℝ) ≤ 3 * (m : ℝ) * κ⁻¹ * R} :=
    measurableSet_forall_card_actFlipSet_le X R (3 * (m : ℝ) * κ⁻¹ * R)
  have hE2_meas : MeasurableSet E2 := hmeas_W.preimage measurable_fst
  have hE3_meas : MeasurableSet E3 := measurableSet_forall_ntkEntryDiff_le X (lam0 / (4 * n))
  have hE2_lb : 1 - (n * p : ℝ) * Real.exp (-(m : ℝ) * κ⁻¹ * R) ≤ P.real E2 := by
    have hproj := @prob_forall_card_actFlipSet_le n m p d X κ R hκ hR₀
    have hpre : E2 = {W₀ : Fin m → EuclideanSpace ℝ (Fin d) | ∀ (i : Fin n) (j : Fin p),
        ((actFlipSet (X i j) R W₀).card : ℝ) ≤ 3 * (m : ℝ) * κ⁻¹ * R} ×ˢ Set.univ := by
      ext ω; simp [E2]
    have heq : P E2 = μW {W₀ | ∀ (i : Fin n) (j : Fin p),
        ((actFlipSet (X i j) R W₀).card : ℝ) ≤ 3 * (m : ℝ) * κ⁻¹ * R} := by
      rw [hpre, Measure.prod_prod, measure_univ, mul_one]
    simpa [Measure.real, heq] using hproj
  have hE3_lb : 1 - 2 * (n : ℝ) ^ 2 * Real.exp (-(m : ℝ) * (lam0 / (4 * n)) ^ 2 / 2) ≤ P.real E3 :=
    prob_forall_abs_ntkMatrix_sub_infNtkMatrix_le hm X hX hκ (by positivity)
  have hsub : E1 ∩ E2 ∩ E3 ⊆
      {ω : (Fin m → EuclideanSpace ℝ (Fin d)) × (Fin m → Fin p → ℝ) |
        IsSecondLayerWeight ω.2 ∧
        (∀ (i : Fin n) (j : Fin p),
          ((actFlipSet (X i j) R ω.1).card : ℝ) ≤ 3 * (m : ℝ) * κ⁻¹ * R) ∧
        ∀ W : Fin m → EuclideanSpace ℝ (Fin d), (∀ r : Fin m, ‖W r - ω.1 r‖ ≤ R) →
          lam0 / 2 ≤ (ntkMatrix_isHermitian ω.2 X W).eigenvalues₀
            ⟨n - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt hn Nat.one_pos⟩} := by
    intro ω ⟨⟨hω1, hω2⟩, hω3⟩
    refine ⟨hω1, hω2, fun W hW ↦ ?_⟩
    set k : Fin (Fintype.card (Fin n)) :=
      ⟨n - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt hn Nat.one_pos⟩
    have hweyl1 := (ntkMatrix_isHermitian ω.2 X ω.1).abs_eigenvalues₀_sub_le_of_entry_le
      (infNtkMatrix_isHermitian X) (ε := lam0 / (4 * n))
      (fun i i' ↦ by simpa [Real.norm_eq_abs] using hω3 i i') k
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hcard_eps : (Fintype.card (Fin n) : ℝ) * (lam0 / (4 * n)) = lam0 / 4 := by
      rw [Fintype.card_fin]; field_simp [hn_ne]
    rw [hcard_eps] at hweyl1
    have hlam_init : 3 * lam0 / 4 ≤ (ntkMatrix_isHermitian ω.2 X ω.1).eigenvalues₀ k := by
      have hsub1 := (abs_le.mp hweyl1).1
      have hinf' : lam0 ≤ (infNtkMatrix_isHermitian X).eigenvalues₀ k := hinf
      linarith
    have hent_W : ∀ i i' : Fin n, |ntkMatrix ω.2 X W i i' - ntkMatrix ω.2 X ω.1 i i'| ≤
        lam0 / (4 * n) := by
      intro i i'
      have hB0 : 0 ≤ 3 * (m : ℝ) * κ⁻¹ * R := by positivity
      have hdiff := abs_ntkMatrix_sub_le_of_forall_card_actFlipSet_le hω1 hX hB0 hW hω2 i i'
      have h6 : 2 * (3 * (m : ℝ) * κ⁻¹ * R / m) = 6 * κ⁻¹ * R := by
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
        field_simp [hm_ne]; ring
      have hR_le : 6 * κ⁻¹ * R ≤ lam0 / (4 * n) := by
        have hmul := mul_le_mul_of_nonneg_left hR_ub (show 0 ≤ 6 * κ⁻¹ by positivity)
        have hcalc : 6 * κ⁻¹ * (κ * lam0 / (24 * n)) = lam0 / (4 * n) := by
          field_simp [hκ.ne', hn_ne]; norm_num
        linarith
      linarith
    have hweyl2 := (ntkMatrix_isHermitian ω.2 X W).abs_eigenvalues₀_sub_le_of_entry_le
      (ntkMatrix_isHermitian ω.2 X ω.1) (ε := lam0 / (4 * n))
      (fun i i' ↦ by simpa [Real.norm_eq_abs] using hent_W i i') k
    rw [hcard_eps] at hweyl2
    have hsub2 := (abs_le.mp hweyl2).1
    have hge : lam0 / 2 ≤ (ntkMatrix_isHermitian ω.2 X W).eigenvalues₀ k := by linarith
    simpa [k] using hge
  have hcompl_eq : (E1 ∩ E2 ∩ E3)ᶜ = E1ᶜ ∪ E2ᶜ ∪ E3ᶜ := by ext ω; simp
  have hP_inter : P.real (E1 ∩ E2 ∩ E3) ≥
      1 - (n * p : ℝ) * Real.exp (-(m : ℝ) * κ⁻¹ * R) -
        2 * (n : ℝ) ^ 2 * Real.exp (-(m : ℝ) * (lam0 / (4 * n)) ^ 2 / 2) := by
    rw [← compl_compl (E1 ∩ E2 ∩ E3),
      probReal_compl_eq_one_sub ((hE1_meas.inter hE2_meas).inter hE3_meas).compl,
      hcompl_eq]
    have hu1 : P.real (E1ᶜ ∪ E2ᶜ ∪ E3ᶜ) ≤ P.real (E1ᶜ ∪ E2ᶜ) + P.real E3ᶜ :=
      measureReal_union_le _ _
    have hu2 : P.real (E1ᶜ ∪ E2ᶜ) ≤ P.real E1ᶜ + P.real E2ᶜ := measureReal_union_le _ _
    have hc1 : P.real E1ᶜ = 0 := by
      rw [probReal_compl_eq_one_sub hE1_meas, hE1, sub_self]
    have hc2 : P.real E2ᶜ = 1 - P.real E2 := probReal_compl_eq_one_sub hE2_meas
    have hc3 : P.real E3ᶜ = 1 - P.real E3 := probReal_compl_eq_one_sub hE3_meas
    linarith
  exact hP_inter.trans (measureReal_mono hsub)

/-- Width-threshold corollary of Lemma D.5: when $m \ge \kappa R^{-1} \log(2 n p / \delta)$ and
$m \ge 32 n^2 \lambda_0^{-2} \log(4 n^2 / \delta)$ with $0 < R \le \frac{\kappa \lambda_0}{24 n}$,
with probability at least $1 - \delta$ over initialization $(\mathbf{W}_0, \mathbf{a})$,
$\mathbf{a}$ satisfies `IsSecondLayerWeight`, every $|P_{ij}^\perp| \le 3 m \kappa^{-1} R$, and
$\lambda_{\min}(\mathbf{H}(\mathbf{W})) \ge \lambda_0 / 2$ uniformly over $\|\mathbf{w}_r -
\mathbf{w}_{0,r}\|_2 \le R$. -/
theorem prob_eigenvalues₀_last_ntkMatrix_ge_of_width {n m p d : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hp : 0 < p)
    (X : Fin n → Fin p → EuclideanSpace ℝ (Fin d))
    (hX : ∀ (i : Fin n) (j : Fin p), ‖X i j‖ ≤ 1)
    {κ R lam0 δ : ℝ} (hκ : 0 < κ) (hR : 0 < R) (hlam0 : 0 < lam0) (hδ : 0 < δ)
    (hinf : lam0 ≤ (infNtkMatrix_isHermitian X).eigenvalues₀
      ⟨n - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt hn Nat.one_pos⟩)
    (hR_ub : R ≤ κ * lam0 / (24 * n))
    (hm1 : κ * R⁻¹ * Real.log (2 * (n * p : ℝ) / δ) ≤ m)
    (hm2 : 32 * (n : ℝ) ^ 2 * lam0⁻¹ ^ 2 * Real.log (4 * (n : ℝ) ^ 2 / δ) ≤ m) :
    1 - δ ≤
      ((weightInitMeasure m d κ).prod (secondLayerInitMeasure m p)).real
        {ω | IsSecondLayerWeight ω.2 ∧
          (∀ (i : Fin n) (j : Fin p),
            ((actFlipSet (X i j) R ω.1).card : ℝ) ≤ 3 * (m : ℝ) * κ⁻¹ * R) ∧
          ∀ W : Fin m → EuclideanSpace ℝ (Fin d), (∀ r : Fin m, ‖W r - ω.1 r‖ ≤ R) →
            lam0 / 2 ≤ (ntkMatrix_isHermitian ω.2 X W).eigenvalues₀
              ⟨n - 1, by rw [Fintype.card_fin]; exact Nat.sub_lt hn Nat.one_pos⟩} := by
  have hbase := prob_eigenvalues₀_last_ntkMatrix_ge hn hm X hX hκ hR.le hlam0 hinf hR_ub
  have hnp_pos : (0 : ℝ) < n * p := by positivity
  have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have ht1 : (n * p : ℝ) * Real.exp (-(m : ℝ) * κ⁻¹ * R) ≤ δ / 2 := by
    have hlog : Real.log (2 * (n * p : ℝ) / δ) ≤ (m : ℝ) * κ⁻¹ * R := by
      have hmul := mul_le_mul_of_nonneg_right hm1 (mul_nonneg (inv_nonneg.mpr hκ.le) hR.le)
      have hcalc : κ * R⁻¹ * Real.log (2 * (n * p : ℝ) / δ) * (κ⁻¹ * R) =
          Real.log (2 * (n * p : ℝ) / δ) := by field_simp [hκ.ne', hR.ne']
      linarith
    have h2np_pos : 0 < 2 * (n * p : ℝ) / δ := div_pos (by positivity) hδ
    have hexp : 2 * (n * p : ℝ) / δ ≤ Real.exp ((m : ℝ) * κ⁻¹ * R) := by
      rw [← Real.exp_log h2np_pos]
      exact Real.exp_le_exp.mpr hlog
    rw [div_le_iff₀ hδ] at hexp
    have hexp_inv : Real.exp (-(m : ℝ) * κ⁻¹ * R) = (Real.exp ((m : ℝ) * κ⁻¹ * R))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hexp_inv, mul_inv_le_iff₀ (Real.exp_pos _)]
    linarith [mul_comm (Real.exp ((m : ℝ) * κ⁻¹ * R)) (δ / 2)]
  have ht2 : 2 * (n : ℝ) ^ 2 * Real.exp (-(m : ℝ) * (lam0 / (4 * n)) ^ 2 / 2) ≤ δ / 2 := by
    have hlog : Real.log (4 * (n : ℝ) ^ 2 / δ) ≤ (m : ℝ) * (lam0 / (4 * n)) ^ 2 / 2 := by
      have hmul := mul_le_mul_of_nonneg_right hm2
        (div_nonneg (sq_nonneg (lam0 / (4 * n))) zero_le_two)
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hcalc : 32 * (n : ℝ) ^ 2 * lam0⁻¹ ^ 2 * Real.log (4 * (n : ℝ) ^ 2 / δ) *
          ((lam0 / (4 * n)) ^ 2 / 2) = Real.log (4 * (n : ℝ) ^ 2 / δ) := by
        field_simp [hlam0.ne', hn_ne]
        ring
      linarith
    have h4n2_pos : 0 < 4 * (n : ℝ) ^ 2 / δ := div_pos (by positivity) hδ
    have hexp : 4 * (n : ℝ) ^ 2 / δ ≤ Real.exp ((m : ℝ) * (lam0 / (4 * n)) ^ 2 / 2) := by
      rw [← Real.exp_log h4n2_pos]
      exact Real.exp_le_exp.mpr hlog
    rw [div_le_iff₀ hδ] at hexp
    have hexp_inv : Real.exp (-(m : ℝ) * (lam0 / (4 * n)) ^ 2 / 2) =
        (Real.exp ((m : ℝ) * (lam0 / (4 * n)) ^ 2 / 2))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hexp_inv, mul_inv_le_iff₀ (Real.exp_pos _)]
    linarith [mul_comm (Real.exp ((m : ℝ) * (lam0 / (4 * n)) ^ 2 / 2)) (δ / 2)]
  linarith

end

end Papers.arxiv_2210_16105
