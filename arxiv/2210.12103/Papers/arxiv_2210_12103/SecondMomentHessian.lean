module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michelle Delcourt, Reaz Huq, Pawel Pralat,
   "Almost All 9-Regular Graphs Have a Modulo-5 Orientation", arXiv:2210.12103,
   https://arxiv.org/abs/2210.12103, DOI: https://doi.org/10.37236/12513. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.MultivariateGaussianSum
public import Papers.arxiv_2210_12103.SecondMomentOptimization

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Hessian Negative Definiteness, Determinant, Taylor Expansion, and Quadratic Gap on $J$

This module establishes the local and global quadratic analysis of the second-moment exponent
$f(\mathbf{z})$ around its unique global maximizer $\hat{\mathbf{z}}$ on the polytope $J$
(Section 3 of Delcourt–Huq–Prałat, `arXiv:2210.12103`):

1. **Hessian matrix $B = \frac{1}{63} B^*$ (`hessianBStar`, `hessianB`, `negHessianB`)**:
   explicit $9 \times 9$ Hessian matrix at $\hat{\mathbf{z}}$, its orthogonal block decomposition
   into three $2 \times 2$ blocks $C_2$ and one $3 \times 3$ block $C_3$, strict positive
   definiteness of $-B$ (`negHessianB_posDef`), and exact determinant
   $\det(-B) = 23665185138564661248 / 117649 = 2^{39} \cdot 3^{16} / 7^6$ (`det_negHessianB`).
2. **Third-order Taylor expansion at $\hat{\mathbf{z}}$ (`abs_exponentF_sub_quad_le`)**:
   explicit uniform cubic remainder bound
   $|f(\hat{\mathbf{z}} + \mathbf{y}) - (f(\hat{\mathbf{z}}) - \frac{1}{2} \mathbf{y}^\top (-B)
   \mathbf{y})| \le 12{,}000{,}000 \sqrt{\sum_i y_i^2} \sum_{i=0}^8 y_i^2$ for
   $\|\mathbf{y}\|_\infty \le 1/1000$.
3. **Global quadratic upper bound on $J$ (`exists_pos_exponentF_le_sub_sq`)**:
   existence of $c > 0$ such that $f(\mathbf{z}) \le f(\hat{\mathbf{z}}) - c \sum_{i=0}^8
   (z_i - \hat{z}_i)^2$ for all $\mathbf{z} \in J$, powering the tail decay in discrete
   Laplace's method.

## Main declarations

* `Papers.arxiv_2210_12103.hessianBStar`, `Papers.arxiv_2210_12103.hessianB`,
  `Papers.arxiv_2210_12103.negHessianB`.
* `Papers.arxiv_2210_12103.negHessianB_isHermitian`,
  `Papers.arxiv_2210_12103.dotProduct_negHessianB_mulVec_ge`,
  `Papers.arxiv_2210_12103.negHessianB_posDef`,
  `Papers.arxiv_2210_12103.det_negHessianB`.
* `Papers.arxiv_2210_12103.abs_exponentF_sub_quad_le`,
  `Papers.arxiv_2210_12103.exists_pos_exponentF_le_sub_sq`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.12103`, Section 3,
Hessian $B$, negative definiteness, $\det B$, and Taylor expansion around $\hat{\mathbf{z}}$).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Function Matrix Set Topology
open scoped BigOperators Matrix

namespace Papers.arxiv_2210_12103

private lemma sum_univ_nine {M : Type*} [AddCommMonoid M] (f : Fin 9 → M) :
    ∑ i : Fin 9, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc]
  rfl

private lemma sum_univ_twelve {M : Type*} [AddCommMonoid M] (f : Fin 12 → M) :
    ∑ i : Fin 12, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc]
  rfl

/-! ### 1. Hessian Matrix $B = \frac{1}{63} B^*$, Positive Definiteness, and Determinant -/

/-- Integer-scaled Hessian matrix $B^* = 63 B$ of $f$ at $\hat{\mathbf{z}}$ in the coordinate
ordering `(z, z_211, z_111, z_210, z_110, z_201, z_101, z_200, z_100)`. -/
def hessianBStar : Matrix (Fin 9) (Fin 9) ℝ :=
  ![ ![-1672,  544,  488, -544, -488, -544, -488,  544,  488],
     ![  544,-9280, -320, -224, -112, -224, -112,  224,  112],
     ![  488, -320,-1024, -112,  -56, -112,  -56,  112,   56],
     ![ -544, -224, -112,-9280, -320,  224,  112, -224, -112],
     ![ -488, -112,  -56, -320,-1024,  112,   56, -112,  -56],
     ![ -544, -224, -112,  224,  112,-9280, -320, -224, -112],
     ![ -488, -112,  -56,  112,   56, -320,-1024, -112,  -56],
     ![  544,  224,  112, -224, -112, -224, -112,-9280, -320],
     ![  488,  112,   56, -112,  -56, -112,  -56, -320,-1024] ]

/-- The Hessian matrix $B = \frac{1}{63} B^*$ of $f$ at $\hat{\mathbf{z}}$. -/
noncomputable def hessianB : Matrix (Fin 9) (Fin 9) ℝ :=
  (1 / 63 : ℝ) • hessianBStar

/-- The negated Hessian matrix $-B$ at $\hat{\mathbf{z}}$. -/
noncomputable def negHessianB : Matrix (Fin 9) (Fin 9) ℝ :=
  -hessianB

/-- `-B` is real symmetric (`IsHermitian`). -/
theorem negHessianB_isHermitian : negHessianB.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [negHessianB, hessianB, hessianBStar, Matrix.conjTranspose_apply] <;> rfl

/-- Orthogonal block decomposition of the quadratic form $4\,\mathbf{y}^\top (-B^*) \mathbf{y}$
into three copies of the $2 \times 2$ block $C_2$ and one $3 \times 3$ block $C_3$. -/
private lemma four_mul_dotProduct_negHessianBStar_mulVec (y : Fin 9 → ℝ) :
    4 * dotProduct y ((-hessianBStar).mulVec y) =
      2 * (9504 * (y 1 - y 7) ^ 2 + 864 * (y 1 - y 7) * (y 2 - y 8) +
        1080 * (y 2 - y 8) ^ 2) +
      2 * (9504 * (y 3 - y 5) ^ 2 + 864 * (y 3 - y 5) * (y 4 - y 6) +
        1080 * (y 4 - y 6) ^ 2) +
      (9504 * (y 1 + y 3 + y 5 + y 7) ^ 2 +
        864 * (y 1 + y 3 + y 5 + y 7) * (y 2 + y 4 + y 6 + y 8) +
        1080 * (y 2 + y 4 + y 6 + y 8) ^ 2) +
      (6688 * (y 0) ^ 2 - 4352 * (y 0) * (y 1 - y 3 - y 5 + y 7) -
        3904 * (y 0) * (y 2 - y 4 - y 6 + y 8) +
        8608 * (y 1 - y 3 - y 5 + y 7) ^ 2 -
        32 * (y 1 - y 3 - y 5 + y 7) * (y 2 - y 4 - y 6 + y 8) +
        856 * (y 2 - y 4 - y 6 + y 8) ^ 2) := by
  rw [Matrix.neg_mulVec]
  simp [dotProduct, Matrix.mulVec, hessianBStar, sum_univ_nine]
  ring

/-- Quantitative coercivity of `-B`: $\mathbf{y}^\top (-B) \mathbf{y} \ge \frac{25}{63}
\sum_{i=0}^8 y_i^2$ for every $\mathbf{y} \in \mathbb{R}^9$. -/
theorem dotProduct_negHessianB_mulVec_ge (y : Fin 9 → ℝ) :
    (25 / 63 : ℝ) * ∑ i : Fin 9, (y i) ^ 2 ≤ dotProduct y (negHessianB.mulVec y) := by
  have h2 : ∀ u v : ℝ,
      100 * (u ^ 2 + v ^ 2) ≤ 9504 * u ^ 2 + 864 * u * v + 1080 * v ^ 2 := by
    intro u v
    nlinarith [sq_nonneg (u + (54 / 1063 : ℝ) * v), sq_nonneg v]
  have h3 : ∀ a b c : ℝ,
      400 * a ^ 2 + 100 * (b ^ 2 + c ^ 2) ≤
        6688 * a ^ 2 - 4352 * a * b - 3904 * a * c + 8608 * b ^ 2 - 32 * b * c + 856 * c ^ 2 := by
    intro a b c
    nlinarith [sq_nonneg (a - (136 / 393 : ℝ) * b - (122 / 393 : ℝ) * c),
      sq_nonneg (b - (271760 / 3047708 : ℝ) * c), sq_nonneg c]
  have hnorm :
      4 * ∑ i : Fin 9, (y i) ^ 2 =
        2 * ((y 1 - y 7) ^ 2 + (y 2 - y 8) ^ 2) +
        2 * ((y 3 - y 5) ^ 2 + (y 4 - y 6) ^ 2) +
        ((y 1 + y 3 + y 5 + y 7) ^ 2 + (y 2 + y 4 + y 6 + y 8) ^ 2) +
        (4 * (y 0) ^ 2 + (y 1 - y 3 - y 5 + y 7) ^ 2 + (y 2 - y 4 - y 6 + y 8) ^ 2) := by
    simp only [sum_univ_nine]
    ring
  have hdecomp := four_mul_dotProduct_negHessianBStar_mulVec y
  have hq2_1 := mul_le_mul_of_nonneg_left (h2 (y 1 - y 7) (y 2 - y 8)) (by norm_num : (0 : ℝ) ≤ 2)
  have hq2_2 := mul_le_mul_of_nonneg_left (h2 (y 3 - y 5) (y 4 - y 6)) (by norm_num : (0 : ℝ) ≤ 2)
  have hq2_3 := h2 (y 1 + y 3 + y 5 + y 7) (y 2 + y 4 + y 6 + y 8)
  have hq3 := h3 (y 0) (y 1 - y 3 - y 5 + y 7) (y 2 - y 4 - y 6 + y 8)
  have hstar : 100 * ∑ i : Fin 9, (y i) ^ 2 ≤ dotProduct y ((-hessianBStar).mulVec y) := by
    have h4 : 4 * (100 * ∑ i : Fin 9, (y i) ^ 2) ≤ 4 * dotProduct y ((-hessianBStar).mulVec y) := by
      calc 4 * (100 * ∑ i : Fin 9, (y i) ^ 2)
          = 100 * (4 * ∑ i : Fin 9, (y i) ^ 2) := by ring
        _ = 2 * (100 * ((y 1 - y 7) ^ 2 + (y 2 - y 8) ^ 2)) +
              2 * (100 * ((y 3 - y 5) ^ 2 + (y 4 - y 6) ^ 2)) +
              (100 * ((y 1 + y 3 + y 5 + y 7) ^ 2 + (y 2 + y 4 + y 6 + y 8) ^ 2)) +
              (400 * (y 0) ^ 2 + 100 * ((y 1 - y 3 - y 5 + y 7) ^ 2 +
                (y 2 - y 4 - y 6 + y 8) ^ 2)) := by
            rw [hnorm]; ring
        _ ≤ 2 * (9504 * (y 1 - y 7) ^ 2 + 864 * (y 1 - y 7) * (y 2 - y 8) +
                1080 * (y 2 - y 8) ^ 2) +
              2 * (9504 * (y 3 - y 5) ^ 2 + 864 * (y 3 - y 5) * (y 4 - y 6) +
                1080 * (y 4 - y 6) ^ 2) +
              (9504 * (y 1 + y 3 + y 5 + y 7) ^ 2 +
                864 * (y 1 + y 3 + y 5 + y 7) * (y 2 + y 4 + y 6 + y 8) +
                1080 * (y 2 + y 4 + y 6 + y 8) ^ 2) +
              (6688 * (y 0) ^ 2 - 4352 * (y 0) * (y 1 - y 3 - y 5 + y 7) -
                3904 * (y 0) * (y 2 - y 4 - y 6 + y 8) +
                8608 * (y 1 - y 3 - y 5 + y 7) ^ 2 -
                32 * (y 1 - y 3 - y 5 + y 7) * (y 2 - y 4 - y 6 + y 8) +
                856 * (y 2 - y 4 - y 6 + y 8) ^ 2) := by
            exact add_le_add (add_le_add (add_le_add hq2_1 hq2_2) hq2_3) hq3
        _ = 4 * dotProduct y ((-hessianBStar).mulVec y) := by
            rw [hdecomp]
    linarith
  have hB : dotProduct y (negHessianB.mulVec y) =
      (1 / 63 : ℝ) * dotProduct y ((-hessianBStar).mulVec y) := by
    simp only [negHessianB, hessianB, ← smul_neg, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul]
  calc (25 / 63 : ℝ) * ∑ i : Fin 9, (y i) ^ 2
      ≤ (100 / 63 : ℝ) * ∑ i : Fin 9, (y i) ^ 2 := by
        gcongr
        norm_num
    _ = (1 / 63 : ℝ) * (100 * ∑ i : Fin 9, (y i) ^ 2) := by ring
    _ ≤ (1 / 63 : ℝ) * dotProduct y ((-hessianBStar).mulVec y) := by
        gcongr
    _ = dotProduct y (negHessianB.mulVec y) := hB.symm

/-- `-B` is positive definite (`negHessianB.PosDef`), i.e., the Hessian $B$ at $\hat{\mathbf{z}}$
is negative definite. -/
theorem negHessianB_posDef : negHessianB.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨negHessianB_isHermitian, fun y hy ↦ ?_⟩
  have hsum_pos : 0 < ∑ i : Fin 9, (y i) ^ 2 := by
    have hne : ∃ i : Fin 9, y i ≠ 0 := by
      by_contra h
      push Not at h
      exact hy (funext h)
    obtain ⟨i₀, hi₀⟩ := hne
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (y i)) (Finset.mem_univ i₀))
  have hge := dotProduct_negHessianB_mulVec_ge y
  simp only [star_trivial]
  linarith

private def blockBasisPZ : Matrix (Fin 9) (Fin 9) ℤ :=
  ![ ![1, 0, 0,  0,  0,  0,  0,  0,  0],
     ![0, 1, 0, -1,  0, -1,  0,  1,  0],
     ![0, 0, 1,  0, -1,  0, -1,  0,  1],
     ![0, 1, 0,  0,  0,  0,  0, -1,  0],
     ![0, 0, 1,  0,  0,  0,  0,  0, -1],
     ![0, 0, 0,  1,  0, -1,  0,  0,  0],
     ![0, 0, 0,  0,  1,  0, -1,  0,  0],
     ![0, 1, 0,  1,  0,  1,  0,  1,  0],
     ![0, 0, 1,  0,  1,  0,  1,  0,  1] ]

private def blockDiagDZ : Matrix (Fin 9) (Fin 9) ℤ :=
  ![ ![1672, -544, -488,    0,   0,    0,   0,    0,   0],
     ![-544, 2152,   -4,    0,   0,    0,   0,    0,   0],
     ![-488,   -4,  214,    0,   0,    0,   0,    0,   0],
     ![   0,    0,    0, 4752, 216,    0,   0,    0,   0],
     ![   0,    0,    0,  216, 540,    0,   0,    0,   0],
     ![   0,    0,    0,    0,   0, 4752, 216,    0,   0],
     ![   0,    0,    0,    0,   0,  216, 540,    0,   0],
     ![   0,    0,    0,    0,   0,    0,   0, 2376, 108],
     ![   0,    0,    0,    0,   0,    0,   0,  108, 270] ]

private def hessianBStarZ : Matrix (Fin 9) (Fin 9) ℤ :=
  ![ ![-1672,  544,  488, -544, -488, -544, -488,  544,  488],
     ![  544,-9280, -320, -224, -112, -224, -112,  224,  112],
     ![  488, -320,-1024, -112,  -56, -112,  -56,  112,   56],
     ![ -544, -224, -112,-9280, -320,  224,  112, -224, -112],
     ![ -488, -112,  -56, -320,-1024,  112,   56, -112,  -56],
     ![ -544, -224, -112,  224,  112,-9280, -320, -224, -112],
     ![ -488, -112,  -56,  112,   56, -320,-1024, -112,  -56],
     ![  544,  224,  112, -224, -112, -224, -112,-9280, -320],
     ![  488,  112,   56, -112,  -56, -112,  -56, -320,-1024] ]

private def blockBasisP : Matrix (Fin 9) (Fin 9) ℝ :=
  blockBasisPZ.map (Int.castRingHom ℝ)

private noncomputable def blockDiagD : Matrix (Fin 9) (Fin 9) ℝ :=
  blockDiagDZ.map (Int.castRingHom ℝ)

private lemma hessianBStar_eq_map :
    hessianBStar = hessianBStarZ.map (Int.castRingHom ℝ) := by
  ext i j
  simp only [Matrix.map_apply, Int.coe_castRingHom]
  fin_cases i <;> fin_cases j <;>
    simp [hessianBStar, hessianBStarZ]

private lemma transpose_blockBasisP_mul_blockDiagD_mul_blockBasisP :
    blockBasisPᵀ * blockDiagD * blockBasisP = -hessianBStar := by
  have hZ : blockBasisPZᵀ * blockDiagDZ * blockBasisPZ = -hessianBStarZ := by decide
  rw [blockBasisP, blockDiagD, hessianBStar_eq_map]
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.neg_apply,
    Int.coe_castRingHom]
  exact_mod_cast congrFun (congrFun hZ i) j

private lemma det_blockBasisP : blockBasisP.det = 64 := by
  let perm9 : Equiv.Perm (Fin 9) :=
    { toFun := ![0, 1, 5, 2, 6, 3, 7, 4, 8]
      invFun := ![0, 1, 3, 5, 7, 2, 4, 6, 8]
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  let Q4Z : Matrix (Fin 4) (Fin 4) ℤ :=
    ![ ![1, -1, -1,  1],
       ![1,  0,  0, -1],
       ![0,  1, -1,  0],
       ![1,  1,  1,  1] ]
  have hQ4Z : Q4Z.det = -8 := by decide
  let split9 : Fin 9 ≃ Fin 1 ⊕ Fin 4 ⊕ Fin 4 :=
    { toFun := fun i ↦ match i with
        | 0 => Sum.inl 0
        | 1 => Sum.inr (Sum.inl 0)
        | 2 => Sum.inr (Sum.inl 1)
        | 3 => Sum.inr (Sum.inl 2)
        | 4 => Sum.inr (Sum.inl 3)
        | 5 => Sum.inr (Sum.inr 0)
        | 6 => Sum.inr (Sum.inr 1)
        | 7 => Sum.inr (Sum.inr 2)
        | 8 => Sum.inr (Sum.inr 3)
      invFun := fun s ↦ match s with
        | Sum.inl _ => 0
        | Sum.inr (Sum.inl j) => match j with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4
        | Sum.inr (Sum.inr j) => match j with | 0 => 5 | 1 => 6 | 2 => 7 | 3 => 8
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun s ↦ by
        rcases s with i | i | i <;> fin_cases i <;> rfl }
  have hconjZ : Matrix.reindex split9 split9 (Matrix.reindex perm9 perm9 blockBasisPZ) =
      Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℤ) 0 0 (Matrix.fromBlocks Q4Z 0 0 Q4Z) := by
    decide
  have hdetZ : blockBasisPZ.det = 64 := by
    have hdet1 : (Matrix.reindex split9 split9 (Matrix.reindex perm9 perm9 blockBasisPZ)).det =
        blockBasisPZ.det := by
      rw [Matrix.det_reindex_self, Matrix.det_reindex_self]
    rw [← hdet1, hconjZ, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, hQ4Z]
    norm_num
  have hmap : blockBasisP.det = ((blockBasisPZ.det : ℤ) : ℝ) := by
    simpa [blockBasisP] using ((Int.castRingHom ℝ).map_det blockBasisPZ).symm
  rw [hmap, hdetZ]
  norm_num

private lemma det_blockDiagD :
    blockDiagD.det = (3072577536 / 16 : ℝ) * ((10077696 / 4 : ℝ) *
      ((10077696 / 4 : ℝ) * (10077696 / 16 : ℝ))) := by
  let C3Z : Matrix (Fin 3) (Fin 3) ℤ :=
    ![ ![1672, -544, -488],
       ![-544, 2152,   -4],
       ![-488,   -4,  214] ]
  let C2aZ : Matrix (Fin 2) (Fin 2) ℤ := ![![4752, 216], ![216, 540]]
  let C2bZ : Matrix (Fin 2) (Fin 2) ℤ := ![![2376, 108], ![108, 270]]
  have hC3Z : C3Z.det = 192036096 := by decide
  have hC2aZ : C2aZ.det = 2519424 := by decide
  have hC2bZ : C2bZ.det = 629856 := by decide
  let splitD : Fin 9 ≃ Fin 3 ⊕ Fin 2 ⊕ Fin 2 ⊕ Fin 2 :=
    { toFun := fun i ↦ match i with
        | 0 => Sum.inl 0
        | 1 => Sum.inl 1
        | 2 => Sum.inl 2
        | 3 => Sum.inr (Sum.inl 0)
        | 4 => Sum.inr (Sum.inl 1)
        | 5 => Sum.inr (Sum.inr (Sum.inl 0))
        | 6 => Sum.inr (Sum.inr (Sum.inl 1))
        | 7 => Sum.inr (Sum.inr (Sum.inr 0))
        | 8 => Sum.inr (Sum.inr (Sum.inr 1))
      invFun := fun s ↦ match s with
        | Sum.inl j => match j with | 0 => 0 | 1 => 1 | 2 => 2
        | Sum.inr (Sum.inl j) => match j with | 0 => 3 | 1 => 4
        | Sum.inr (Sum.inr (Sum.inl j)) => match j with | 0 => 5 | 1 => 6
        | Sum.inr (Sum.inr (Sum.inr j)) => match j with | 0 => 7 | 1 => 8
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun s ↦ by
        rcases s with j | j | j | j <;> fin_cases j <;> rfl }
  have hblocksZ : Matrix.reindex splitD splitD blockDiagDZ =
      Matrix.fromBlocks C3Z 0 0
        (Matrix.fromBlocks C2aZ 0 0 (Matrix.fromBlocks C2aZ 0 0 C2bZ)) := by
    decide
  have hdetDZ : blockDiagDZ.det = 192036096 * (2519424 * (2519424 * 629856)) := by
    have hdetD : (Matrix.reindex splitD splitD blockDiagDZ).det = blockDiagDZ.det :=
      Matrix.det_reindex_self splitD blockDiagDZ
    rw [← hdetD, hblocksZ, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_fromBlocks_zero₁₂, hC3Z, hC2aZ, hC2bZ]
  have hmap : blockDiagD.det = ((blockDiagDZ.det : ℤ) : ℝ) := by
    simpa [blockDiagD] using ((Int.castRingHom ℝ).map_det blockDiagDZ).symm
  rw [hmap, hdetDZ]
  norm_num

/-- Exact determinant of `-B` (Section 3 of `arXiv:2210.12103`):
$\det(-B) = 23665185138564661248 / 117649 = 2^{39} \cdot 3^{16} / 7^6$. -/
theorem det_negHessianB :
    negHessianB.det = 23665185138564661248 / 117649 := by
  have hstar_det : (-hessianBStar).det =
      64 * ((3072577536 / 16 : ℝ) * ((10077696 / 4 : ℝ) *
        ((10077696 / 4 : ℝ) * (10077696 / 16 : ℝ)))) * 64 := by
    have h := congrArg Matrix.det transpose_blockBasisP_mul_blockDiagD_mul_blockBasisP
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_blockBasisP,
      det_blockDiagD] at h
    exact h.symm
  have hB : negHessianB = (1 / 63 : ℝ) • (-hessianBStar) := by
    simp [negHessianB, hessianB]
  rw [hB, Matrix.det_smul, Fintype.card_fin, hstar_det]
  norm_num

/-! ### 2. Third-Order Taylor Remainder at $\hat{\mathbf{z}}$ and Global Quadratic Gap on $J$ -/

/-- Second-order Taylor bound for $h(x) = x \log x$ around $a > 0$: for $|u| \le a / 2$,
$|h(a + u) - h(a) - (\log a + 1) u - \frac{u^2}{2a}| \le \frac{2 |u|^3}{a^2}$. -/
private lemma abs_entH_taylor_remainder_le {a u : ℝ} (ha : 0 < a) (hu : |u| ≤ a / 2) :
    |entH (a + u) - entH a - (Real.log a + 1) * u - u ^ 2 / (2 * a)| ≤
      2 * |u| ^ 3 / a ^ 2 := by
  let φ : ℝ → ℝ := fun t ↦ entH (a + t) - entH a - (Real.log a + 1) * t - t ^ 2 / (2 * a)
  let φ' : ℝ → ℝ := fun t ↦ Real.log (a + t) - Real.log a - t / a
  have hderiv1 : ∀ t : ℝ, |t| ≤ a / 2 → HasDerivAt φ (φ' t) t := by
    intro t ht
    have hpos : 0 < a + t := by linarith [(abs_le.mp ht).1]
    have h1 : HasDerivAt (fun s ↦ entH (a + s)) (Real.log (a + t) + 1) t := by
      have hc : HasDerivAt (fun s : ℝ ↦ a + s) 1 t := (hasDerivAt_id t).const_add a
      have he := (Real.hasDerivAt_negMulLog hpos.ne').neg
      convert (he.comp t hc) using 1 <;> [ext s; skip] <;> [simp [entH]; ring]
    have h2 : HasDerivAt (fun s : ℝ ↦ (Real.log a + 1) * s) (Real.log a + 1) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.log a + 1)
    have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / (2 * a)) (t / a) t := by
      have hp := ((hasDerivAt_id t).pow 2).div_const (2 * a)
      convert hp using 1
      · ext s; simp
      · simp; field_simp [ha.ne']
    convert ((h1.sub_const (entH a)).sub h2).sub h3 using 1
    dsimp only [φ']
    ring
  have hderiv2 : ∀ t : ℝ, |t| ≤ a / 2 → HasDerivAt φ' (-t / (a * (a + t))) t := by
    intro t ht
    have hpos : 0 < a + t := by linarith [(abs_le.mp ht).1]
    have h1 : HasDerivAt (fun s ↦ Real.log (a + s)) ((a + t)⁻¹) t := by
      have hc : HasDerivAt (fun s : ℝ ↦ a + s) 1 t := (hasDerivAt_id t).const_add a
      convert (Real.hasDerivAt_log hpos.ne').comp t hc using 1
      · ext s; simp
      · ring
    have h2 : HasDerivAt (fun s : ℝ ↦ s / a) (1 / a) t := by
      simpa using (hasDerivAt_id t).div_const a
    convert (h1.sub_const (Real.log a)).sub h2 using 1
    field_simp [ha.ne', hpos.ne']
    ring
  have hbound2 : ∀ t ∈ Set.uIcc (0 : ℝ) u, ‖-t / (a * (a + t))‖ ≤ 2 * |u| / a ^ 2 := by
    intro t ht
    have htu : |t| ≤ |u| := by
      rcases le_total 0 u with hu0 | hu0
      · rw [Set.uIcc_of_le hu0] at ht
        rw [abs_of_nonneg ht.1, abs_of_nonneg hu0]
        exact ht.2
      · rw [Set.uIcc_of_ge hu0] at ht
        rw [abs_of_nonpos ht.2, abs_of_nonpos hu0]
        linarith [ht.1]
    have ht_half : |t| ≤ a / 2 := htu.trans hu
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_mul, abs_of_pos ha]
    have hpos : a / 2 ≤ a + t := by linarith [(abs_le.mp ht_half).1]
    rw [abs_of_pos (by linarith : 0 < a + t)]
    calc |t| / (a * (a + t))
        ≤ |t| / (a * (a / 2)) := by gcongr
      _ = 2 * |t| / a ^ 2 := by field_simp [ha.ne']
      _ ≤ 2 * |u| / a ^ 2 := by gcongr
  have hbound1 : ∀ t ∈ Set.uIcc (0 : ℝ) u, ‖φ' t‖ ≤ 2 * |u| ^ 2 / a ^ 2 := by
    intro t ht
    have hφ'0 : φ' 0 = 0 := by simp [φ']
    have hmv := (convex_uIcc (0 : ℝ) u).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hderiv2 s (by
        rcases le_total 0 u with hu0 | hu0
        · rw [Set.uIcc_of_le hu0] at hs
          rw [abs_of_nonneg hs.1]; exact hs.2.trans ((abs_of_nonneg hu0) ▸ hu)
        · rw [Set.uIcc_of_ge hu0] at hs
          rw [abs_of_nonpos hs.2]; linarith [hs.1, (abs_of_nonpos hu0) ▸ hu])).hasDerivWithinAt)
      hbound2 (Set.left_mem_uIcc) ht
    rw [hφ'0, sub_zero, Real.norm_eq_abs, sub_zero] at hmv
    have htu : |t| ≤ |u| := by
      rcases le_total 0 u with hu0 | hu0
      · rw [Set.uIcc_of_le hu0] at ht
        rw [abs_of_nonneg ht.1, abs_of_nonneg hu0]; exact ht.2
      · rw [Set.uIcc_of_ge hu0] at ht
        rw [abs_of_nonpos ht.2, abs_of_nonpos hu0]; linarith [ht.1]
    calc ‖φ' t‖
        ≤ 2 * |u| / a ^ 2 * |t| := hmv
      _ ≤ 2 * |u| / a ^ 2 * |u| := by gcongr
      _ = 2 * |u| ^ 2 / a ^ 2 := by ring
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hmv0 := (convex_uIcc (0 : ℝ) u).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (hderiv1 s (by
      rcases le_total 0 u with hu0 | hu0
      · rw [Set.uIcc_of_le hu0] at hs
        rw [abs_of_nonneg hs.1]; exact hs.2.trans ((abs_of_nonneg hu0) ▸ hu)
      · rw [Set.uIcc_of_ge hu0] at hs
        rw [abs_of_nonpos hs.2]; linarith [hs.1, (abs_of_nonpos hu0) ▸ hu])).hasDerivWithinAt)
    hbound1 (Set.left_mem_uIcc) (Set.right_mem_uIcc)
  rw [hφ0, sub_zero, Real.norm_eq_abs, sub_zero] at hmv0
  calc |φ u|
      ≤ 2 * |u| ^ 2 / a ^ 2 * |u| := hmv0
    _ = 2 * |u| ^ 3 / a ^ 2 := by ring

/-- Third-order Taylor approximation of `exponentF` around `zHat`: for all `y : Fin 9 → ℝ` with
`∀ i, |y i| ≤ 1 / 1000`,
$$|f(\hat{\mathbf{z}} + \mathbf{y}) - (f(\hat{\mathbf{z}}) - \tfrac{1}{2} \mathbf{y}^\top (-B)
\mathbf{y})| \le 15{,}000{,}000 \sqrt{\sum_{i=0}^8 y_i^2} \sum_{i=0}^8 y_i^2.$$ -/
theorem abs_exponentF_sub_quad_le {y : Fin 9 → ℝ} (hy : ∀ i : Fin 9, |y i| ≤ 1 / 1000) :
    |exponentF (zHat + y) -
        (exponentF zHat - (1 / 2 : ℝ) * dotProduct y (negHessianB.mulVec y))| ≤
      15000000 * Real.sqrt (∑ i : Fin 9, (y i) ^ 2) * ∑ i : Fin 9, (y i) ^ 2 := by
  let S2 : ℝ := ∑ i : Fin 9, (y i) ^ 2
  let r : ℝ := Real.sqrt S2
  have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (y i)
  have hy_le_r : ∀ i : Fin 9, |y i| ≤ r := by
    intro i
    have hsq : (y i) ^ 2 ≤ S2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (y j)) (Finset.mem_univ i)
    calc |y i|
        = Real.sqrt ((y i) ^ 2) := (Real.sqrt_sq_eq_abs (y i)).symm
      _ ≤ Real.sqrt S2 := Real.sqrt_le_sqrt hsq
  let ub : ℝ := y 0 + 2 * y 1 + y 2 - 2 * y 3 - y 4 - 2 * y 5 - y 6 + 2 * y 7 + y 8
  let uw : Fin 12 → ℝ
    | 0 => y 1
    | 1 => y 2
    | 2 => y 0 - y 1 - y 2
    | 3 => y 7
    | 4 => y 8
    | 5 => y 0 - y 7 - y 8
    | 6 => y 3
    | 7 => y 4
    | 8 => -y 0 - y 3 - y 4
    | 9 => y 5
    | 10 => y 6
    | 11 => -y 0 - y 5 - y 6
  have hub_split : bLinear (zHat + y) = 9 / 4 + ub := by
    simp only [bLinear_def, zHat_apply, ub, Pi.add_apply]
    ring
  have hub2_split : 9 / 2 - bLinear (zHat + y) = 9 / 4 + (-ub) := by
    rw [hub_split]
    ring
  have huw_split : ∀ j : Fin 12, groupWeights (zHat + y) j = groupWeights zHat j + uw j := by
    intro j
    fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, groupWeights_apply, zHat_apply,
        Pi.add_apply, uw] <;>
      ring
  have hub_abs_1000 : |ub| ≤ 13 / 1000 := by
    have h0 := abs_le.mp (hy 0); have h1 := abs_le.mp (hy 1); have h2 := abs_le.mp (hy 2)
    have h3 := abs_le.mp (hy 3); have h4 := abs_le.mp (hy 4); have h5 := abs_le.mp (hy 5)
    have h6 := abs_le.mp (hy 6); have h7 := abs_le.mp (hy 7); have h8 := abs_le.mp (hy 8)
    rw [abs_le]
    dsimp only [ub]
    constructor <;> linarith
  have hub_abs_r : |ub| ≤ 13 * r := by
    have h0 := abs_le.mp (hy_le_r 0); have h1 := abs_le.mp (hy_le_r 1)
    have h2 := abs_le.mp (hy_le_r 2); have h3 := abs_le.mp (hy_le_r 3)
    have h4 := abs_le.mp (hy_le_r 4); have h5 := abs_le.mp (hy_le_r 5)
    have h6 := abs_le.mp (hy_le_r 6); have h7 := abs_le.mp (hy_le_r 7)
    have h8 := abs_le.mp (hy_le_r 8)
    rw [abs_le]
    dsimp only [ub]
    constructor <;> linarith
  have huw_abs_1000 : ∀ j : Fin 12, |uw j| ≤ 3 / 1000 := by
    intro j
    have h0 := abs_le.mp (hy 0); have h1 := abs_le.mp (hy 1); have h2 := abs_le.mp (hy 2)
    have h3 := abs_le.mp (hy 3); have h4 := abs_le.mp (hy 4); have h5 := abs_le.mp (hy 5)
    have h6 := abs_le.mp (hy 6); have h7 := abs_le.mp (hy 7); have h8 := abs_le.mp (hy 8)
    fin_cases j <;> rw [abs_le] <;> dsimp only [uw] <;> constructor <;> linarith
  have huw_abs_r : ∀ j : Fin 12, |uw j| ≤ 3 * r := by
    intro j
    have h0 := abs_le.mp (hy_le_r 0); have h1 := abs_le.mp (hy_le_r 1)
    have h2 := abs_le.mp (hy_le_r 2); have h3 := abs_le.mp (hy_le_r 3)
    have h4 := abs_le.mp (hy_le_r 4); have h5 := abs_le.mp (hy_le_r 5)
    have h6 := abs_le.mp (hy_le_r 6); have h7 := abs_le.mp (hy_le_r 7)
    have h8 := abs_le.mp (hy_le_r 8)
    fin_cases j <;> rw [abs_le] <;> dsimp only [uw] <;> constructor <;> linarith
  have hw_zHat_ge : ∀ j : Fin 12, (1 / 144 : ℝ) ≤ groupWeights zHat j := by
    intro j
    fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, groupWeights_apply, zHat_apply] <;>
      norm_num
  -- Taylor remainders of the 14 `entH` terms
  let Rb := entH (9 / 4 + ub) - entH (9 / 4) - (Real.log (9 / 4) + 1) * ub -
    ub ^ 2 / (2 * (9 / 4))
  let Rb' := entH (9 / 4 + (-ub)) - entH (9 / 4) - (Real.log (9 / 4) + 1) * (-ub) -
    (-ub) ^ 2 / (2 * (9 / 4))
  let Rw (j : Fin 12) := entH (groupWeights zHat j + uw j) - entH (groupWeights zHat j) -
    (Real.log (groupWeights zHat j) + 1) * uw j - uw j ^ 2 / (2 * groupWeights zHat j)
  have hRb_bd : |Rb| ≤ 2 * (13 * r) ^ 3 / (9 / 4) ^ 2 := by
    have h := abs_entH_taylor_remainder_le (a := 9 / 4) (u := ub) (by norm_num) (by linarith)
    refine h.trans ?_
    gcongr
  have hRb'_bd : |Rb'| ≤ 2 * (13 * r) ^ 3 / (9 / 4) ^ 2 := by
    have h := abs_entH_taylor_remainder_le (a := 9 / 4) (u := -ub) (by norm_num)
      (by rw [abs_neg]; linarith)
    rw [abs_neg] at h
    refine h.trans ?_
    gcongr
  have hRw_bd : ∀ j : Fin 12, |Rw j| ≤ 2 * (3 * r) ^ 3 / (1 / 144) ^ 2 := by
    intro j
    have hw_pos : 0 < groupWeights zHat j := lt_of_lt_of_le (by norm_num) (hw_zHat_ge j)
    have h := abs_entH_taylor_remainder_le (a := groupWeights zHat j) (u := uw j) hw_pos
      (by linarith [huw_abs_1000 j, hw_zHat_ge j])
    calc |Rw j|
        ≤ 2 * |uw j| ^ 3 / (groupWeights zHat j) ^ 2 := h
      _ ≤ 2 * (3 * r) ^ 3 / (1 / 144) ^ 2 := by
        gcongr
        · exact huw_abs_r j
        · exact hw_zHat_ge j
  -- Exact cancellation of constant, first-order (stationarity at `zHat`), and second-order terms
  have hlog144 : Real.log (1 / 144 : ℝ) = -4 * Real.log 2 - 2 * Real.log 3 := by
    rw [one_div, Real.log_inv, show (144 : ℝ) = 2 ^ (4 : ℕ) * 3 ^ (2 : ℕ) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    norm_num; ring
  have hlog72 : Real.log (7 / 72 : ℝ) = Real.log 7 - 3 * Real.log 2 - 2 * Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (72 : ℝ) = 2 ^ (3 : ℕ) * 3 ^ (2 : ℕ) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    norm_num; ring
  have hlog48 : Real.log (7 / 48 : ℝ) = Real.log 7 - 4 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (48 : ℝ) = 2 ^ (4 : ℕ) * 3 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num; ring
  have hlin_cancel :
      (Real.log (9 / 4) + 1) * ub + (Real.log (9 / 4) + 1) * (-ub) -
        (y 1 + y 7 + y 3 + y 5) * Real.log 7 -
        (y 1 + y 7 + y 3 + y 5 + y 2 + y 8 + y 4 + y 6) * Real.log 3 +
        (y 2 + y 8 + y 4 + y 6) * Real.log 2 -
        ∑ j : Fin 12, (Real.log (groupWeights zHat j) + 1) * uw j = 0 := by
    simp only [sum_univ_twelve, groupWeights_apply, zHat_apply, uw]
    norm_num
    rw [hlog144, hlog72, hlog48]
    ring
  have hquad_eq :
      ub ^ 2 / (2 * (9 / 4)) + (-ub) ^ 2 / (2 * (9 / 4)) -
        ∑ j : Fin 12, uw j ^ 2 / (2 * groupWeights zHat j) =
      -(1 / 2 : ℝ) * dotProduct y (negHessianB.mulVec y) := by
    have hB : dotProduct y (negHessianB.mulVec y) =
        (1 / 63 : ℝ) * dotProduct y ((-hessianBStar).mulVec y) := by
      simp only [negHessianB, hessianB, ← smul_neg, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul]
    have hB' : -(1 / 2 : ℝ) * dotProduct y (negHessianB.mulVec y) =
        -(1 / 504 : ℝ) * (4 * dotProduct y ((-hessianBStar).mulVec y)) := by
      rw [hB]; ring
    rw [hB', four_mul_dotProduct_negHessianBStar_mulVec]
    simp only [sum_univ_twelve, groupWeights_apply, zHat_apply, uw, ub]
    norm_num
    ring
  have hdiff_eq :
      exponentF (zHat + y) -
        (exponentF zHat - (1 / 2 : ℝ) * dotProduct y (negHessianB.mulVec y)) =
      Rb + Rb' - ∑ j : Fin 12, Rw j := by
    have h1 : exponentF (zHat + y) =
        entH (9 / 4 + ub) + entH (9 / 4 + (-ub)) +
          Real.log (9 * 4 * 7 * 3) - (9 / 2 : ℝ) * Real.log 9 -
          ((zHat 1 + y 1) + (zHat 7 + y 7) + (zHat 3 + y 3) + (zHat 5 + y 5)) * Real.log 7 -
          ((zHat 1 + y 1) + (zHat 7 + y 7) + (zHat 3 + y 3) + (zHat 5 + y 5) +
            (zHat 2 + y 2) + (zHat 8 + y 8) + (zHat 4 + y 4) + (zHat 6 + y 6)) * Real.log 3 +
          ((zHat 2 + y 2) + (zHat 8 + y 8) + (zHat 4 + y 4) + (zHat 6 + y 6)) * Real.log 2 -
          ∑ j : Fin 12, entH (groupWeights zHat j + uw j) := by
      simp only [exponentF_def, hub_split, huw_split, Pi.add_apply]
      rw [show (9 / 2 : ℝ) - (9 / 4 + ub) = 9 / 4 + (-ub) by ring]
    have h2 : exponentF zHat =
        entH (9 / 4) + entH (9 / 4) +
          Real.log (9 * 4 * 7 * 3) - (9 / 2 : ℝ) * Real.log 9 -
          (zHat 1 + zHat 7 + zHat 3 + zHat 5) * Real.log 7 -
          (zHat 1 + zHat 7 + zHat 3 + zHat 5 + zHat 2 + zHat 8 + zHat 4 + zHat 6) * Real.log 3 +
          (zHat 2 + zHat 8 + zHat 4 + zHat 6) * Real.log 2 -
          ∑ j : Fin 12, entH (groupWeights zHat j) := by
      simp only [exponentF_def, bLinear_zHat]
      norm_num
    have hsum_Rw : ∑ j : Fin 12, Rw j =
        (∑ j : Fin 12, entH (groupWeights zHat j + uw j)) -
        (∑ j : Fin 12, entH (groupWeights zHat j)) -
        (∑ j : Fin 12, (Real.log (groupWeights zHat j) + 1) * uw j) -
        (∑ j : Fin 12, uw j ^ 2 / (2 * groupWeights zHat j)) := by
      simp only [Rw, Finset.sum_sub_distrib]
    dsimp only [Rb, Rb']
    rw [h1, h2, hsum_Rw]
    linarith [hlin_cancel, hquad_eq]
  rw [hdiff_eq]
  have hr3 : r ^ 3 = r * S2 := by
    have hsq : r ^ 2 = S2 := Real.sq_sqrt hS2_nn
    calc r ^ 3 = r * r ^ 2 := by ring
      _ = r * S2 := by rw [hsq]
  have hsum_Rw_bd : |∑ j : Fin 12, Rw j| ≤ 12 * (2 * (3 * r) ^ 3 / (1 / 144) ^ 2) := by
    calc |∑ j : Fin 12, Rw j|
        ≤ ∑ j : Fin 12, |Rw j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin 12, (2 * (3 * r) ^ 3 / (1 / 144) ^ 2) := Finset.sum_le_sum fun j _ ↦ hRw_bd j
      _ = 12 * (2 * (3 * r) ^ 3 / (1 / 144) ^ 2) := by simp
  have htri := abs_sub_le (Rb + Rb') 0 (∑ j : Fin 12, Rw j)
  simp only [sub_zero, zero_sub, abs_neg] at htri
  have htri2 := abs_add_le Rb Rb'
  have htot :
      2 * (13 * r) ^ 3 / (9 / 4) ^ 2 + 2 * (13 * r) ^ 3 / (9 / 4) ^ 2 +
        12 * (2 * (3 * r) ^ 3 / (1 / 144) ^ 2) ≤ 15000000 * r * S2 := by
    calc 2 * (13 * r) ^ 3 / (9 / 4) ^ 2 + 2 * (13 * r) ^ 3 / (9 / 4) ^ 2 +
          12 * (2 * (3 * r) ^ 3 / (1 / 144) ^ 2)
        = (4 * 13 ^ 3 / (9 / 4) ^ 2 + 24 * 3 ^ 3 / (1 / 144) ^ 2) * (r * S2) := by
            rw [← hr3]; ring
      _ ≤ 15000000 * (r * S2) :=
            mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) hS2_nn)
      _ = 15000000 * r * S2 := by ring
  change |Rb + Rb' - ∑ j : Fin 12, Rw j| ≤ 15000000 * r * S2
  exact htri.trans (by linarith [htri2, hRb_bd, hRb'_bd, hsum_Rw_bd, htot])

/-- **Global quadratic upper bound on $J$**: there exists $c > 0$ such that
$$f(\mathbf{z}) \le f(\hat{\mathbf{z}}) - c \sum_{i=0}^8 (z_i - \hat{z}_i)^2$$
for every $\mathbf{z} \in J$. -/
theorem exists_pos_exponentF_le_sub_sq :
    ∃ c > 0, ∀ z ∈ polytopeJ,
      exponentF z ≤ exponentF zHat - c * ∑ i : Fin 9, (z i - zHat i) ^ 2 := by
  let δ : ℝ := 1 / 1000000000
  let K : Set (Fin 9 → ℝ) :=
    polytopeJ ∩ {z : Fin 9 → ℝ | δ ^ 2 ≤ ∑ i : Fin 9, (z i - zHat i) ^ 2}
  have hK_compact : IsCompact K := by
    refine compact_polytopeJ.inter_right ?_
    refine isClosed_le continuous_const ?_
    continuity
  by_cases hK_emp : K = ∅
  · refine ⟨1 / 20, by norm_num, fun z hz ↦ ?_⟩
    have hlt : ∑ i : Fin 9, (z i - zHat i) ^ 2 < δ ^ 2 := by
      by_contra hge
      push Not at hge
      have : z ∈ K := ⟨hz, hge⟩
      rw [hK_emp] at this
      exact this
    let y : Fin 9 → ℝ := fun i ↦ z i - zHat i
    have hy_bd : ∀ i : Fin 9, |y i| ≤ 1 / 1000 := by
      intro i
      have hsq : (y i) ^ 2 ≤ ∑ j : Fin 9, (y j) ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (y j)) (Finset.mem_univ i)
      have habs : |y i| ≤ δ := by
        calc |y i| = Real.sqrt ((y i) ^ 2) := (Real.sqrt_sq_eq_abs (y i)).symm
          _ ≤ Real.sqrt (δ ^ 2) := Real.sqrt_le_sqrt (hsq.trans hlt.le)
          _ = δ := Real.sqrt_sq (by norm_num [δ])
      exact habs.trans (by norm_num [δ])
    have hr_le : Real.sqrt (∑ i : Fin 9, (y i) ^ 2) ≤ δ := by
      calc Real.sqrt (∑ i : Fin 9, (y i) ^ 2)
          ≤ Real.sqrt (δ ^ 2) := Real.sqrt_le_sqrt hlt.le
        _ = δ := Real.sqrt_sq (by norm_num [δ])
    have htay := (abs_le.mp (abs_exponentF_sub_quad_le hy_bd)).2
    have hquad := dotProduct_negHessianB_mulVec_ge y
    have hzy : zHat + y = z := by
      ext i; simp [y]
    rw [hzy] at htay
    have hS2_nn : 0 ≤ ∑ i : Fin 9, (y i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (y i)
    have hrem_le :
        15000000 * Real.sqrt (∑ i : Fin 9, (y i) ^ 2) * ∑ i : Fin 9, (y i) ^ 2 ≤
          (15 / 1000 : ℝ) * ∑ i : Fin 9, (y i) ^ 2 := by
      have : 15000000 * Real.sqrt (∑ i : Fin 9, (y i) ^ 2) ≤ 15 / 1000 := by
        calc 15000000 * Real.sqrt (∑ i : Fin 9, (y i) ^ 2)
            ≤ 15000000 * δ := by gcongr
          _ = 15 / 1000 := by norm_num [δ]
      nlinarith
    dsimp only [y] at htay hquad hrem_le
    linarith
  · rw [← ne_eq, ← Set.nonempty_iff_ne_empty] at hK_emp
    obtain ⟨z₀, hz₀_mem, hz₀_max⟩ :=
      hK_compact.exists_isMaxOn hK_emp continuous_exponentF.continuousOn
    have hz₀_ne : z₀ ≠ zHat := by
      intro heq
      have h0 := hz₀_mem.2
      subst heq
      simp at h0
      norm_num [δ] at h0
    let m₀ : ℝ := exponentF zHat - exponentF z₀
    have hm₀_pos : 0 < m₀ := sub_pos.mpr (exponentF_lt_of_ne_zHat hz₀_mem.1 hz₀_ne)
    refine ⟨min (1 / 20) (m₀ / 9), lt_min (by norm_num) (by positivity), fun z hz ↦ ?_⟩
    by_cases hlt : ∑ i : Fin 9, (z i - zHat i) ^ 2 < δ ^ 2
    · let y : Fin 9 → ℝ := fun i ↦ z i - zHat i
      have hy_bd : ∀ i : Fin 9, |y i| ≤ 1 / 1000 := by
        intro i
        have hsq : (y i) ^ 2 ≤ ∑ j : Fin 9, (y j) ^ 2 :=
          Finset.single_le_sum (fun j _ ↦ sq_nonneg (y j)) (Finset.mem_univ i)
        have habs : |y i| ≤ δ := by
          calc |y i| = Real.sqrt ((y i) ^ 2) := (Real.sqrt_sq_eq_abs (y i)).symm
            _ ≤ Real.sqrt (δ ^ 2) := Real.sqrt_le_sqrt (hsq.trans hlt.le)
            _ = δ := Real.sqrt_sq (by norm_num [δ])
        exact habs.trans (by norm_num [δ])
      have hr_le : Real.sqrt (∑ i : Fin 9, (y i) ^ 2) ≤ δ := by
        calc Real.sqrt (∑ i : Fin 9, (y i) ^ 2)
            ≤ Real.sqrt (δ ^ 2) := Real.sqrt_le_sqrt hlt.le
          _ = δ := Real.sqrt_sq (by norm_num [δ])
      have htay := (abs_le.mp (abs_exponentF_sub_quad_le hy_bd)).2
      have hquad := dotProduct_negHessianB_mulVec_ge y
      have hzy : zHat + y = z := by
        ext i; simp [y]
      rw [hzy] at htay
      have hS2_nn : 0 ≤ ∑ i : Fin 9, (y i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (y i)
      have hrem_le :
          15000000 * Real.sqrt (∑ i : Fin 9, (y i) ^ 2) * ∑ i : Fin 9, (y i) ^ 2 ≤
            (15 / 1000 : ℝ) * ∑ i : Fin 9, (y i) ^ 2 := by
        have : 15000000 * Real.sqrt (∑ i : Fin 9, (y i) ^ 2) ≤ 15 / 1000 := by
          calc 15000000 * Real.sqrt (∑ i : Fin 9, (y i) ^ 2)
              ≤ 15000000 * δ := by gcongr
            _ = 15 / 1000 := by norm_num [δ]
        nlinarith
      have hc_le : min (1 / 20 : ℝ) (m₀ / 9) ≤ 1 / 20 := min_le_left _ _
      dsimp only [y] at htay hquad hrem_le
      nlinarith
    · push Not at hlt
      have hz_K : z ∈ K := ⟨hz, hlt⟩
      have hle_z₀ : exponentF z ≤ exponentF z₀ := hz₀_max hz_K
      have hsq_le9 : ∑ i : Fin 9, (z i - zHat i) ^ 2 ≤ 9 := by
        have hterm : ∀ i : Fin 9, (z i - zHat i) ^ 2 ≤ 1 := by
          intro i
          have hzi := mem_Icc_of_mem_polytopeJ hz i
          have hzH := mem_Icc_of_mem_polytopeJ zHat_mem_polytopeJ i
          nlinarith [hzi.1, hzi.2, hzH.1, hzH.2]
        calc ∑ i : Fin 9, (z i - zHat i) ^ 2
            ≤ ∑ _ : Fin 9, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hterm i
          _ = 9 := by simp
      have hc_le : min (1 / 20 : ℝ) (m₀ / 9) ≤ m₀ / 9 := min_le_right _ _
      have hS2_nn : 0 ≤ ∑ i : Fin 9, (z i - zHat i) ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ sq_nonneg (z i - zHat i)
      nlinarith

end Papers.arxiv_2210_12103
