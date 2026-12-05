module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Flores-Bazán, Y. García, A. Pérez, "On a
   class of robust nonconvex quadratic optimization problems", arXiv:2210.02369 (v1),
   https://arxiv.org/abs/2210.02369. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.YakubovichSLemma

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Convexity of Images for Homogenized Quadratic Mappings

This module formalizes Section 2 of F. Flores-Bazán, Y. García, and A. Pérez,
*On a class of robust nonconvex quadratic optimization problems* (`arXiv:2210.02369v1`), under
standard Lean axioms.

Given matrices `Aᵢ : Matrix (Fin n) (Fin n) ℝ`, vectors `bᵢ : Fin n → ℝ`, and scalars `cᵢ : ℝ`
for `i : Fin (m + 1)`:
1. **Component and vector-valued quadratic mappings**:
   - `blockMatrix Aᵢ bᵢ cᵢ = Matrix.homogQuadMatrix Aᵢ bᵢ (2 * cᵢ)`, representing
     $M_i = \begin{pmatrix} A_i & b_i \\ b_i^\top & 2 c_i \end{pmatrix}$;
   - `quadLinComp Aᵢ bᵢ x = x ⬝ᵥ Aᵢ *ᵥ x + 2 * (bᵢ ⬝ᵥ x)` ($f_i(x)$) and
     `homogComp Aᵢ x = x ⬝ᵥ Aᵢ *ᵥ x` ($\overline{f}_i(x)$);
   - `liftedQuadComp Aᵢ bᵢ cᵢ y = y ⬝ᵥ blockMatrix Aᵢ bᵢ cᵢ *ᵥ y` and
     `liftedQuadPairComp Aᵢ bᵢ cᵢ (x, t)` ($g_i(x, t)$);
   - vector-valued mappings `quadLinMap A b` ($F$), `homogMap A` ($\overline{F}$),
     `liftedQuadMap A b c` ($G$ on $\mathbb{R}^{n+1}$), and `liftedQuadPairMap A b c`
     ($G$ on $\mathbb{R}^n \times \mathbb{R}$).
2. **Ramana–Goldman recession identity and lifted image convexity**:
   - the midpoint identity
     `(1 / 2 : ℝ) • quadLinMap A b (x + y) + (1 / 2 : ℝ) • quadLinMap A b (x - y) =
       quadLinMap A b x + homogMap A y`
     and the recession sum identity
     `Set.range (quadLinMap A b) + Set.range (homogMap A) = Set.range (quadLinMap A b)` whenever
     `Set.range (quadLinMap A b)` is convex;
   - convexity of `Set.range (liftedQuadMap A b c)` (and `Set.range (liftedQuadPairMap A b c)`)
     whenever `Set.range (quadLinMap A b)` and `Set.range (homogMap A)` are convex. Note that both
     the recession identity and lifted range convexity hold for arbitrary square matrices `A i`
     without requiring `(A i).IsSymm`, slightly generalizing the paper's symmetric hypothesis.
3. **Beck's proportional quadratic range theorem and lifted corollary**:
   - when `m + 1 ≤ n`, `(A 0).PosDef`, and `A i.succ = ρ i • A 0` for all `i : Fin m`, both
     `Set.range (quadLinMap A b)` and `Set.range (homogMap A)` are convex (proved directly via
     rank-nullity under standard Lean axioms), hence `Set.range (liftedQuadMap A b c)` and its
     Minkowski sum with the open positive orthant `{z | ∀ i, 0 < z i}` are convex.

## Main declarations

- `Papers.arxiv_2210_02369.blockMatrix`, `Papers.arxiv_2210_02369.quadLinComp`,
  `Papers.arxiv_2210_02369.homogComp`, `Papers.arxiv_2210_02369.liftedQuadComp`,
  `Papers.arxiv_2210_02369.liftedQuadPairComp`: component block matrices and quadratic forms.
- `Papers.arxiv_2210_02369.quadLinMap`, `Papers.arxiv_2210_02369.homogMap`,
  `Papers.arxiv_2210_02369.liftedQuadMap`, `Papers.arxiv_2210_02369.liftedQuadPairMap`,
  `Papers.arxiv_2210_02369.range_liftedQuadPairMap_eq`: vector-valued quadratic mappings and
  range identification between `Fin n ⊕ Unit → ℝ` and `(Fin n → ℝ) × ℝ`.
- `Papers.arxiv_2210_02369.half_smul_quadLinMap_add_add_sub`,
  `Papers.arxiv_2210_02369.range_quadLinMap_add_range_homogMap_eq`,
  `Papers.arxiv_2210_02369.range_quadLinMap_add_two_smul_subset_range_liftedQuadMap`:
  midpoint identity, Ramana–Goldman recession sum equality $\Lambda + \overline{\Lambda} = \Lambda$,
  and affine shift containment $\Lambda + \overline{\gamma} \subseteq \Omega$.
- `Papers.arxiv_2210_02369.convex_range_liftedQuadMap`,
  `Papers.arxiv_2210_02369.convex_range_liftedQuadPairMap`: convexity of the lifted homogeneous
  image $G(\mathbb{R}^{n+1})$ from convexity of $F(\mathbb{R}^n)$ and $\overline{F}(\mathbb{R}^n)$.
- `Papers.arxiv_2210_02369.convex_range_quadLinMap_of_posDef_smul`,
  `Papers.arxiv_2210_02369.convex_range_homogMap_of_posDef_smul`,
  `Papers.arxiv_2210_02369.convex_range_liftedQuadMap_of_posDef_smul`,
  `Papers.arxiv_2210_02369.convex_range_liftedQuadPairMap_of_posDef_smul`,
  `Papers.arxiv_2210_02369.cor_R_5`,
  `Papers.arxiv_2210_02369.convex_add_posOrthant_of_convex_range`,
  `Papers.arxiv_2210_02369.convex_range_liftedQuadMap_add_posOrthant_of_posDef_smul`:
  Beck's joint-range convexity theorem under proportional quadratic parts and its lifted and
  epigraphical consequences.

## Source correspondence

- Section 2, lines 166–178: `blockMatrix`, `quadLinComp`, `homogComp`,
  `liftedQuadComp`, `liftedQuadPairComp`, `quadLinMap`, `homogMap`, `liftedQuadMap`,
  `liftedQuadPairMap`, `sumElim_dotProduct_blockMatrix_mulVec`.
- Lemma 1 and `\eqref{contain}`, lines 180–232:
  `range_quadLinMap_add_range_homogMap_eq`,
  `range_quadLinMap_add_two_smul_subset_range_liftedQuadMap`, `convex_range_liftedQuadMap`,
  `convex_range_liftedQuadPairMap`.
- Corollary 2, lines 236–246: `convex_range_quadLinMap_of_posDef_smul`,
  `convex_range_homogMap_of_posDef_smul`, `convex_range_liftedQuadMap_of_posDef_smul`,
  `convex_range_liftedQuadPairMap_of_posDef_smul`, `cor_R_5`.

## Formalization Notes

None.
-/

public section

open Set
open scoped Matrix Pointwise

namespace Papers.arxiv_2210_02369

/-! ### Component Block Matrices and Quadratic Functions -/

section Components

variable {n : ℕ}

/-- The `(Fin n ⊕ Unit) × (Fin n ⊕ Unit)` homogenized block matrix
$\begin{pmatrix} A_i & b_i \\ b_i^\top & 2 c_i \end{pmatrix}$ associated with quadratic matrix
`Aᵢ`, linear vector `bᵢ`, and constant scalar `cᵢ` (scaled by `2` in the lower-right entry). -/
def blockMatrix (Aᵢ : Matrix (Fin n) (Fin n) ℝ) (bᵢ : Fin n → ℝ) (cᵢ : ℝ) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  Matrix.homogQuadMatrix Aᵢ bᵢ (2 * cᵢ)

/-- Definitional expansion of `blockMatrix` in terms of `Matrix.homogQuadMatrix`. -/
lemma blockMatrix_def (Aᵢ : Matrix (Fin n) (Fin n) ℝ) (bᵢ : Fin n → ℝ) (cᵢ : ℝ) :
    blockMatrix Aᵢ bᵢ cᵢ = Matrix.homogQuadMatrix Aᵢ bᵢ (2 * cᵢ) := by
  rfl

@[simp, grind =]
lemma blockMatrix_inl_inl (Aᵢ : Matrix (Fin n) (Fin n) ℝ) (bᵢ : Fin n → ℝ) (cᵢ : ℝ)
    (j k : Fin n) :
    blockMatrix Aᵢ bᵢ cᵢ (Sum.inl j) (Sum.inl k) = Aᵢ j k := by
  rw [blockMatrix_def, Matrix.homogQuadMatrix_inl_inl]

@[simp, grind =]
lemma blockMatrix_inl_inr (Aᵢ : Matrix (Fin n) (Fin n) ℝ) (bᵢ : Fin n → ℝ) (cᵢ : ℝ)
    (j : Fin n) (u : Unit) :
    blockMatrix Aᵢ bᵢ cᵢ (Sum.inl j) (Sum.inr u) = bᵢ j := by
  rw [blockMatrix_def, Matrix.homogQuadMatrix_inl_inr]

@[simp, grind =]
lemma blockMatrix_inr_inl (Aᵢ : Matrix (Fin n) (Fin n) ℝ) (bᵢ : Fin n → ℝ) (cᵢ : ℝ)
    (u : Unit) (k : Fin n) :
    blockMatrix Aᵢ bᵢ cᵢ (Sum.inr u) (Sum.inl k) = bᵢ k := by
  rw [blockMatrix_def, Matrix.homogQuadMatrix_inr_inl]

@[simp, grind =]
lemma blockMatrix_inr_inr (Aᵢ : Matrix (Fin n) (Fin n) ℝ) (bᵢ : Fin n → ℝ) (cᵢ : ℝ)
    (u v : Unit) :
    blockMatrix Aᵢ bᵢ cᵢ (Sum.inr u) (Sum.inr v) = 2 * cᵢ := by
  rw [blockMatrix_def, Matrix.homogQuadMatrix_inr_inr]

/-- If `Aᵢ` is symmetric, then `blockMatrix Aᵢ bᵢ cᵢ` is symmetric. -/
theorem IsSymm.blockMatrix {Aᵢ : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵢ.IsSymm) (bᵢ : Fin n → ℝ)
    (cᵢ : ℝ) : (blockMatrix Aᵢ bᵢ cᵢ).IsSymm := by
  rw [blockMatrix_def]
  exact hA.homogQuadMatrix bᵢ (2 * cᵢ)

/-- `blockMatrix Aᵢ bᵢ cᵢ` is symmetric if and only if `Aᵢ` is symmetric. -/
@[simp]
theorem blockMatrix_isSymm_iff {Aᵢ : Matrix (Fin n) (Fin n) ℝ} {bᵢ : Fin n → ℝ} {cᵢ : ℝ} :
    (blockMatrix Aᵢ bᵢ cᵢ).IsSymm ↔ Aᵢ.IsSymm := by
  rw [blockMatrix_def, Matrix.homogQuadMatrix_isSymm_iff]

/-- The quadratic-linear component function `x ↦ x ⬝ᵥ Aᵢ *ᵥ x + 2 * (bᵢ ⬝ᵥ x)` on `Fin n → ℝ`. -/
def quadLinComp (Aᵢ : Matrix (Fin n) (Fin n) ℝ) (bᵢ : Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  x ⬝ᵥ Aᵢ *ᵥ x + 2 * (bᵢ ⬝ᵥ x)

/-- Definitional expansion of `quadLinComp`. -/
lemma quadLinComp_def (Aᵢ : Matrix (Fin n) (Fin n) ℝ) (bᵢ : Fin n → ℝ) :
    quadLinComp Aᵢ bᵢ = fun x ↦ x ⬝ᵥ Aᵢ *ᵥ x + 2 * (bᵢ ⬝ᵥ x) := by
  rfl

@[simp, grind =]
lemma quadLinComp_apply (Aᵢ : Matrix (Fin n) (Fin n) ℝ) (bᵢ : Fin n → ℝ) (x : Fin n → ℝ) :
    quadLinComp Aᵢ bᵢ x = x ⬝ᵥ Aᵢ *ᵥ x + 2 * (bᵢ ⬝ᵥ x) := by
  rfl

/-- Evaluating `quadLinComp` at `0` yields `0`. -/
lemma quadLinComp_zero_right (Aᵢ : Matrix (Fin n) (Fin n) ℝ) (bᵢ : Fin n → ℝ) :
    quadLinComp Aᵢ bᵢ 0 = 0 := by
  simp [quadLinComp_apply]

/-- Bridge between `quadLinComp` and `Matrix.inhomogQuad` with zero constant term. -/
lemma quadLinComp_eq_inhomogQuad (Aᵢ : Matrix (Fin n) (Fin n) ℝ) (bᵢ : Fin n → ℝ)
    (x : Fin n → ℝ) :
    quadLinComp Aᵢ bᵢ x = Matrix.inhomogQuad Aᵢ bᵢ 0 x := by
  rw [Matrix.inhomogQuad_apply, add_zero, quadLinComp_apply]

/-- The homogeneous quadratic component function `x ↦ x ⬝ᵥ Aᵢ *ᵥ x` on `Fin n → ℝ`. -/
def homogComp (Aᵢ : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  x ⬝ᵥ Aᵢ *ᵥ x

/-- Definitional expansion of `homogComp`. -/
lemma homogComp_def (Aᵢ : Matrix (Fin n) (Fin n) ℝ) :
    homogComp Aᵢ = fun x ↦ x ⬝ᵥ Aᵢ *ᵥ x := by
  rfl

@[simp, grind =]
lemma homogComp_apply (Aᵢ : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    homogComp Aᵢ x = x ⬝ᵥ Aᵢ *ᵥ x := by
  rfl

/-- Evaluating `homogComp` at `0` yields `0`. -/
lemma homogComp_zero (Aᵢ : Matrix (Fin n) (Fin n) ℝ) :
    homogComp Aᵢ 0 = 0 := by
  simp [homogComp_apply]

/-- Homogeneous degree-two scaling of `homogComp`. -/
lemma homogComp_smul (Aᵢ : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (x : Fin n → ℝ) :
    homogComp Aᵢ (t • x) = t ^ 2 * homogComp Aᵢ x := by
  simp only [homogComp_apply, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- With zero linear vector, `quadLinComp` coincides with `homogComp`. -/
lemma quadLinComp_zero_eq_homogComp (Aᵢ : Matrix (Fin n) (Fin n) ℝ) :
    quadLinComp Aᵢ 0 = homogComp Aᵢ := by
  ext x
  simp [quadLinComp_apply, homogComp_apply]

/-- The lifted homogeneous quadratic component `y ↦ y ⬝ᵥ blockMatrix Aᵢ bᵢ cᵢ *ᵥ y` on
`Fin n ⊕ Unit → ℝ`. -/
def liftedQuadComp (Aᵢ : Matrix (Fin n) (Fin n) ℝ) (bᵢ : Fin n → ℝ) (cᵢ : ℝ)
    (y : Fin n ⊕ Unit → ℝ) : ℝ :=
  y ⬝ᵥ blockMatrix Aᵢ bᵢ cᵢ *ᵥ y

/-- Definitional expansion of `liftedQuadComp`. -/
lemma liftedQuadComp_def (Aᵢ : Matrix (Fin n) (Fin n) ℝ) (bᵢ : Fin n → ℝ) (cᵢ : ℝ) :
    liftedQuadComp Aᵢ bᵢ cᵢ = fun y ↦ y ⬝ᵥ blockMatrix Aᵢ bᵢ cᵢ *ᵥ y := by
  rfl

@[simp, grind =]
lemma liftedQuadComp_apply (Aᵢ : Matrix (Fin n) (Fin n) ℝ) (bᵢ : Fin n → ℝ) (cᵢ : ℝ)
    (y : Fin n ⊕ Unit → ℝ) :
    liftedQuadComp Aᵢ bᵢ cᵢ y = y ⬝ᵥ blockMatrix Aᵢ bᵢ cᵢ *ᵥ y := by
  rfl

/-- Homogeneous degree-two scaling of `liftedQuadComp`. -/
lemma liftedQuadComp_smul (Aᵢ : Matrix (Fin n) (Fin n) ℝ) (bᵢ : Fin n → ℝ) (cᵢ : ℝ)
    (s : ℝ) (y : Fin n ⊕ Unit → ℝ) :
    liftedQuadComp Aᵢ bᵢ cᵢ (s • y) = s ^ 2 * liftedQuadComp Aᵢ bᵢ cᵢ y := by
  simp only [liftedQuadComp_apply, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
    smul_eq_mul]
  ring

/-- The lifted homogeneous quadratic component on `(Fin n → ℝ) × ℝ`, evaluating `blockMatrix` at
`(p.1 ⊕ᵥ fun _ : Unit ↦ p.2)`. -/
def liftedQuadPairComp (Aᵢ : Matrix (Fin n) (Fin n) ℝ) (bᵢ : Fin n → ℝ) (cᵢ : ℝ)
    (p : (Fin n → ℝ) × ℝ) : ℝ :=
  (p.1 ⊕ᵥ fun _ : Unit ↦ p.2) ⬝ᵥ blockMatrix Aᵢ bᵢ cᵢ *ᵥ (p.1 ⊕ᵥ fun _ : Unit ↦ p.2)

/-- Definitional expansion of `liftedQuadPairComp`. -/
lemma liftedQuadPairComp_def (Aᵢ : Matrix (Fin n) (Fin n) ℝ) (bᵢ : Fin n → ℝ) (cᵢ : ℝ) :
    liftedQuadPairComp Aᵢ bᵢ cᵢ =
      fun p ↦ (p.1 ⊕ᵥ fun _ : Unit ↦ p.2) ⬝ᵥ blockMatrix Aᵢ bᵢ cᵢ *ᵥ
        (p.1 ⊕ᵥ fun _ : Unit ↦ p.2) := by
  rfl

@[simp, grind =]
lemma liftedQuadPairComp_apply (Aᵢ : Matrix (Fin n) (Fin n) ℝ) (bᵢ : Fin n → ℝ) (cᵢ : ℝ)
    (p : (Fin n → ℝ) × ℝ) :
    liftedQuadPairComp Aᵢ bᵢ cᵢ p =
      (p.1 ⊕ᵥ fun _ : Unit ↦ p.2) ⬝ᵥ blockMatrix Aᵢ bᵢ cᵢ *ᵥ (p.1 ⊕ᵥ fun _ : Unit ↦ p.2) := by
  rfl

/-- Bridge expressing `liftedQuadPairComp` via `liftedQuadComp`. -/
lemma liftedQuadPairComp_eq_liftedQuadComp (Aᵢ : Matrix (Fin n) (Fin n) ℝ) (bᵢ : Fin n → ℝ)
    (cᵢ : ℝ) (p : (Fin n → ℝ) × ℝ) :
    liftedQuadPairComp Aᵢ bᵢ cᵢ p = liftedQuadComp Aᵢ bᵢ cᵢ (p.1 ⊕ᵥ fun _ : Unit ↦ p.2) := by
  rfl

/-- Explicit expansion of the quadratic form of `blockMatrix Aᵢ bᵢ cᵢ` at `x ⊕ᵥ fun _ ↦ t`. -/
theorem sumElim_dotProduct_blockMatrix_mulVec (Aᵢ : Matrix (Fin n) (Fin n) ℝ) (bᵢ : Fin n → ℝ)
    (cᵢ : ℝ) (x : Fin n → ℝ) (t : ℝ) :
    (x ⊕ᵥ fun _ : Unit ↦ t) ⬝ᵥ blockMatrix Aᵢ bᵢ cᵢ *ᵥ (x ⊕ᵥ fun _ : Unit ↦ t) =
      x ⬝ᵥ Aᵢ *ᵥ x + 2 * t * (bᵢ ⬝ᵥ x) + 2 * cᵢ * t ^ 2 := by
  rw [blockMatrix_def, Matrix.sumElim_dotProduct_homogQuadMatrix_mulVec]

/-- Explicit expansion of `liftedQuadComp` on a split vector `x ⊕ᵥ fun _ ↦ t`. -/
theorem liftedQuadComp_sumElim (Aᵢ : Matrix (Fin n) (Fin n) ℝ) (bᵢ : Fin n → ℝ) (cᵢ : ℝ)
    (x : Fin n → ℝ) (t : ℝ) :
    liftedQuadComp Aᵢ bᵢ cᵢ (x ⊕ᵥ fun _ : Unit ↦ t) =
      x ⬝ᵥ Aᵢ *ᵥ x + 2 * t * (bᵢ ⬝ᵥ x) + 2 * cᵢ * t ^ 2 :=
  sumElim_dotProduct_blockMatrix_mulVec Aᵢ bᵢ cᵢ x t

/-- Explicit expansion of `liftedQuadPairComp` at `(x, t)`. -/
theorem liftedQuadPairComp_mk (Aᵢ : Matrix (Fin n) (Fin n) ℝ) (bᵢ : Fin n → ℝ) (cᵢ : ℝ)
    (x : Fin n → ℝ) (t : ℝ) :
    liftedQuadPairComp Aᵢ bᵢ cᵢ (x, t) =
      x ⬝ᵥ Aᵢ *ᵥ x + 2 * t * (bᵢ ⬝ᵥ x) + 2 * cᵢ * t ^ 2 :=
  sumElim_dotProduct_blockMatrix_mulVec Aᵢ bᵢ cᵢ x t

/-- Evaluating `liftedQuadComp` at `x ⊕ᵥ fun _ ↦ 1` yields `quadLinComp Aᵢ bᵢ x + 2 * cᵢ`. -/
lemma liftedQuadComp_sumElim_one (Aᵢ : Matrix (Fin n) (Fin n) ℝ) (bᵢ : Fin n → ℝ) (cᵢ : ℝ)
    (x : Fin n → ℝ) :
    liftedQuadComp Aᵢ bᵢ cᵢ (x ⊕ᵥ fun _ : Unit ↦ (1 : ℝ)) = quadLinComp Aᵢ bᵢ x + 2 * cᵢ := by
  rw [liftedQuadComp_sumElim, quadLinComp_apply]
  ring

/-- Evaluating `liftedQuadComp` at `x ⊕ᵥ fun _ ↦ 0` yields `homogComp Aᵢ x`. -/
lemma liftedQuadComp_sumElim_zero (Aᵢ : Matrix (Fin n) (Fin n) ℝ) (bᵢ : Fin n → ℝ) (cᵢ : ℝ)
    (x : Fin n → ℝ) :
    liftedQuadComp Aᵢ bᵢ cᵢ (x ⊕ᵥ fun _ : Unit ↦ (0 : ℝ)) = homogComp Aᵢ x := by
  rw [liftedQuadComp_sumElim, homogComp_apply]
  ring

/-- Perspective identity for `liftedQuadComp` when `t ≠ 0`:
`liftedQuadComp Aᵢ bᵢ cᵢ (x ⊕ᵥ fun _ ↦ t) = t ^ 2 * (quadLinComp Aᵢ bᵢ (t⁻¹ • x) + 2 * cᵢ)`. -/
lemma liftedQuadComp_sumElim_eq_sq_mul (Aᵢ : Matrix (Fin n) (Fin n) ℝ) (bᵢ : Fin n → ℝ) (cᵢ : ℝ)
    (x : Fin n → ℝ) {t : ℝ} (ht : t ≠ 0) :
    liftedQuadComp Aᵢ bᵢ cᵢ (x ⊕ᵥ fun _ : Unit ↦ t) =
      t ^ 2 * (quadLinComp Aᵢ bᵢ (t⁻¹ • x) + 2 * cᵢ) := by
  rw [liftedQuadComp_apply, blockMatrix_def,
    Matrix.sumElim_dotProduct_homogQuadMatrix_mulVec_eq_sq_mul Aᵢ bᵢ (2 * cᵢ) x ht,
    Matrix.inhomogQuad_apply, quadLinComp_apply]

end Components

/-! ### Vector-Valued Quadratic Mappings -/

section VectorMaps

variable {n m : ℕ}

/-- The inhomogeneous quadratic-linear vector mapping
`F : (Fin n → ℝ) → (Fin (m + 1) → ℝ)` with components `quadLinComp (A i) (b i)`. -/
def quadLinMap (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ) (b : Fin (m + 1) → Fin n → ℝ)
    (x : Fin n → ℝ) : Fin (m + 1) → ℝ :=
  fun i ↦ quadLinComp (A i) (b i) x

/-- Definitional expansion of `quadLinMap`. -/
lemma quadLinMap_def (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ) (b : Fin (m + 1) → Fin n → ℝ) :
    quadLinMap A b = fun x i ↦ quadLinComp (A i) (b i) x := by
  rfl

@[simp, grind =]
lemma quadLinMap_apply (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (b : Fin (m + 1) → Fin n → ℝ) (x : Fin n → ℝ) (i : Fin (m + 1)) :
    quadLinMap A b x i = quadLinComp (A i) (b i) x := by
  rfl

/-- The homogeneous quadratic vector mapping
`F̄ : (Fin n → ℝ) → (Fin (m + 1) → ℝ)` with components `homogComp (A i)`. -/
def homogMap (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : Fin (m + 1) → ℝ :=
  fun i ↦ homogComp (A i) x

/-- Definitional expansion of `homogMap`. -/
lemma homogMap_def (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ) :
    homogMap A = fun x i ↦ homogComp (A i) x := by
  rfl

@[simp, grind =]
lemma homogMap_apply (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (i : Fin (m + 1)) :
    homogMap A x i = homogComp (A i) x := by
  rfl

@[simp]
lemma homogMap_zero (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ) :
    homogMap A 0 = 0 := by
  ext i
  simp

/-- Homogeneous degree-two scaling of `homogMap`. -/
lemma homogMap_smul (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (x : Fin n → ℝ) :
    homogMap A (t • x) = (t ^ 2) • homogMap A x := by
  ext i
  exact homogComp_smul (A i) t x

/-- `homogMap A` is the specialization of `quadLinMap A b` to `b = 0`. -/
lemma homogMap_eq_quadLinMap_zero (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ) :
    homogMap A = quadLinMap A 0 := by
  ext x i
  simp [quadLinMap_apply, homogMap_apply, quadLinComp_apply, homogComp_apply]

/-- The lifted homogeneous quadratic vector mapping
`G : (Fin n ⊕ Unit → ℝ) → (Fin (m + 1) → ℝ)` with components `liftedQuadComp (A i) (b i) (c i)`. -/
def liftedQuadMap (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ) (b : Fin (m + 1) → Fin n → ℝ)
    (c : Fin (m + 1) → ℝ) (y : Fin n ⊕ Unit → ℝ) : Fin (m + 1) → ℝ :=
  fun i ↦ liftedQuadComp (A i) (b i) (c i) y

/-- Definitional expansion of `liftedQuadMap`. -/
lemma liftedQuadMap_def (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (b : Fin (m + 1) → Fin n → ℝ) (c : Fin (m + 1) → ℝ) :
    liftedQuadMap A b c = fun y i ↦ liftedQuadComp (A i) (b i) (c i) y := by
  rfl

@[simp, grind =]
lemma liftedQuadMap_apply (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (b : Fin (m + 1) → Fin n → ℝ) (c : Fin (m + 1) → ℝ) (y : Fin n ⊕ Unit → ℝ)
    (i : Fin (m + 1)) :
    liftedQuadMap A b c y i = liftedQuadComp (A i) (b i) (c i) y := by
  rfl

/-- Homogeneous degree-two scaling of `liftedQuadMap`. -/
lemma liftedQuadMap_smul (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (b : Fin (m + 1) → Fin n → ℝ) (c : Fin (m + 1) → ℝ) (s : ℝ) (y : Fin n ⊕ Unit → ℝ) :
    liftedQuadMap A b c (s • y) = (s ^ 2) • liftedQuadMap A b c y := by
  ext i
  exact liftedQuadComp_smul (A i) (b i) (c i) s y

/-- Evaluating `liftedQuadMap` at `x ⊕ᵥ fun _ ↦ 1` yields `quadLinMap A b x + (2 : ℝ) • c`. -/
lemma liftedQuadMap_sumElim_one (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (b : Fin (m + 1) → Fin n → ℝ) (c : Fin (m + 1) → ℝ) (x : Fin n → ℝ) :
    liftedQuadMap A b c (x ⊕ᵥ fun _ : Unit ↦ (1 : ℝ)) = quadLinMap A b x + (2 : ℝ) • c := by
  ext i
  simpa using liftedQuadComp_sumElim_one (A i) (b i) (c i) x

/-- Evaluating `liftedQuadMap` at `x ⊕ᵥ fun _ ↦ 0` yields `homogMap A x`. -/
lemma liftedQuadMap_sumElim_zero (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (b : Fin (m + 1) → Fin n → ℝ) (c : Fin (m + 1) → ℝ) (x : Fin n → ℝ) :
    liftedQuadMap A b c (x ⊕ᵥ fun _ : Unit ↦ (0 : ℝ)) = homogMap A x := by
  ext i
  exact liftedQuadComp_sumElim_zero (A i) (b i) (c i) x

/-- Perspective identity for `liftedQuadMap` when `t ≠ 0`. -/
lemma liftedQuadMap_sumElim_eq_sq_smul (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (b : Fin (m + 1) → Fin n → ℝ) (c : Fin (m + 1) → ℝ) (x : Fin n → ℝ) {t : ℝ} (ht : t ≠ 0) :
    liftedQuadMap A b c (x ⊕ᵥ fun _ : Unit ↦ t) =
      (t ^ 2) • (quadLinMap A b (t⁻¹ • x) + (2 : ℝ) • c) := by
  ext i
  simpa using liftedQuadComp_sumElim_eq_sq_mul (A i) (b i) (c i) x ht

/-- The lifted homogeneous quadratic vector mapping on `(Fin n → ℝ) × ℝ` with components
`liftedQuadPairComp (A i) (b i) (c i)`. -/
def liftedQuadPairMap (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ) (b : Fin (m + 1) → Fin n → ℝ)
    (c : Fin (m + 1) → ℝ) (p : (Fin n → ℝ) × ℝ) : Fin (m + 1) → ℝ :=
  fun i ↦ liftedQuadPairComp (A i) (b i) (c i) p

/-- Definitional expansion of `liftedQuadPairMap`. -/
lemma liftedQuadPairMap_def (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (b : Fin (m + 1) → Fin n → ℝ) (c : Fin (m + 1) → ℝ) :
    liftedQuadPairMap A b c = fun p i ↦ liftedQuadPairComp (A i) (b i) (c i) p := by
  rfl

@[simp, grind =]
lemma liftedQuadPairMap_apply (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (b : Fin (m + 1) → Fin n → ℝ) (c : Fin (m + 1) → ℝ) (p : (Fin n → ℝ) × ℝ)
    (i : Fin (m + 1)) :
    liftedQuadPairMap A b c p i = liftedQuadPairComp (A i) (b i) (c i) p := by
  rfl

/-- Bridge expressing `liftedQuadPairMap` via `liftedQuadMap`. -/
lemma liftedQuadPairMap_eq_liftedQuadMap (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (b : Fin (m + 1) → Fin n → ℝ) (c : Fin (m + 1) → ℝ) (p : (Fin n → ℝ) × ℝ) :
    liftedQuadPairMap A b c p = liftedQuadMap A b c (p.1 ⊕ᵥ fun _ : Unit ↦ p.2) := by
  rfl

/-- The ranges of `liftedQuadPairMap A b c` on `(Fin n → ℝ) × ℝ` and `liftedQuadMap A b c` on
`Fin n ⊕ Unit → ℝ` coincide. -/
@[simp]
theorem range_liftedQuadPairMap_eq (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (b : Fin (m + 1) → Fin n → ℝ) (c : Fin (m + 1) → ℝ) :
    Set.range (liftedQuadPairMap A b c) = Set.range (liftedQuadMap A b c) := by
  ext z
  constructor
  · rintro ⟨⟨x, t⟩, rfl⟩
    exact ⟨x ⊕ᵥ fun _ : Unit ↦ t, rfl⟩
  · rintro ⟨y, rfl⟩
    refine ⟨(y ∘ Sum.inl, y (Sum.inr ())), ?_⟩
    have hy : (y ∘ Sum.inl ⊕ᵥ fun _ : Unit ↦ y (Sum.inr ())) = y := by
      ext (j | ⟨⟩) <;> rfl
    rw [liftedQuadPairMap_eq_liftedQuadMap, hy]

end VectorMaps

/-! ### Ramana–Goldman Recession Identity and Lifted Image Convexity -/

section LiftedConvexity

variable {n m : ℕ}

/-- Parallelogram-type midpoint identity for a single quadratic-linear component: averaging
`quadLinComp Aᵢ bᵢ` at `x + y` and `x - y` yields `quadLinComp Aᵢ bᵢ x + homogComp Aᵢ y`. -/
theorem half_mul_quadLinComp_add_add_sub (Aᵢ : Matrix (Fin n) (Fin n) ℝ) (bᵢ : Fin n → ℝ)
    (x y : Fin n → ℝ) :
    (1 / 2 : ℝ) * quadLinComp Aᵢ bᵢ (x + y) + (1 / 2 : ℝ) * quadLinComp Aᵢ bᵢ (x - y) =
      quadLinComp Aᵢ bᵢ x + homogComp Aᵢ y := by
  simp only [quadLinComp_apply, homogComp_apply, Matrix.mulVec_add, Matrix.mulVec_sub,
    dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct]
  ring

/-- Midpoint identity for vector-valued quadratic-linear mappings:
`(1 / 2 : ℝ) • quadLinMap A b (x + y) + (1 / 2 : ℝ) • quadLinMap A b (x - y) =
  quadLinMap A b x + homogMap A y`. -/
theorem half_smul_quadLinMap_add_add_sub (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ)
    (b : Fin (m + 1) → Fin n → ℝ) (x y : Fin n → ℝ) :
    (1 / 2 : ℝ) • quadLinMap A b (x + y) + (1 / 2 : ℝ) • quadLinMap A b (x - y) =
      quadLinMap A b x + homogMap A y := by
  ext i
  simpa using half_mul_quadLinComp_add_add_sub (A i) (b i) x y

/-- If `Set.range (quadLinMap A b)` is convex, then `quadLinMap A b x + homogMap A y` belongs to
`Set.range (quadLinMap A b)` for all `x, y : Fin n → ℝ`. -/
theorem quadLinMap_add_homogMap_mem_range {A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ}
    {b : Fin (m + 1) → Fin n → ℝ} (hF : Convex ℝ (Set.range (quadLinMap A b)))
    (x y : Fin n → ℝ) :
    quadLinMap A b x + homogMap A y ∈ Set.range (quadLinMap A b) := by
  rw [← half_smul_quadLinMap_add_add_sub A b x y]
  exact hF ⟨x + y, rfl⟩ ⟨x - y, rfl⟩ (by norm_num) (by norm_num) (by norm_num)

/-- **Ramana–Goldman recession sum identity**: if `Set.range (quadLinMap A b)` is convex, then
`Set.range (quadLinMap A b) + Set.range (homogMap A) = Set.range (quadLinMap A b)`. -/
theorem range_quadLinMap_add_range_homogMap_eq {A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ}
    {b : Fin (m + 1) → Fin n → ℝ} (hF : Convex ℝ (Set.range (quadLinMap A b))) :
    Set.range (quadLinMap A b) + Set.range (homogMap A) = Set.range (quadLinMap A b) := by
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
    exact quadLinMap_add_homogMap_mem_range hF x y
  · intro z hz
    refine ⟨z, hz, 0, ⟨0, homogMap_zero A⟩, add_zero z⟩

/-- Affine shift containment `Set.range (quadLinMap A b) + {(2 : ℝ) • c} ⊆
Set.range (liftedQuadMap A b c)` obtained by setting the homogenizing coordinate to `1`. -/
theorem range_quadLinMap_add_two_smul_subset_range_liftedQuadMap
    (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ) (b : Fin (m + 1) → Fin n → ℝ)
    (c : Fin (m + 1) → ℝ) :
    Set.range (quadLinMap A b) + {(2 : ℝ) • c} ⊆ Set.range (liftedQuadMap A b c) := by
  rintro _ ⟨_, ⟨x, rfl⟩, _, rfl, rfl⟩
  exact ⟨x ⊕ᵥ fun _ : Unit ↦ (1 : ℝ), liftedQuadMap_sumElim_one A b c x⟩

/-- Boundary containment `Set.range (homogMap A) ⊆ Set.range (liftedQuadMap A b c)` obtained by
setting the homogenizing coordinate to `0`. -/
theorem range_homogMap_subset_range_liftedQuadMap
    (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ) (b : Fin (m + 1) → Fin n → ℝ)
    (c : Fin (m + 1) → ℝ) :
    Set.range (homogMap A) ⊆ Set.range (liftedQuadMap A b c) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨x ⊕ᵥ fun _ : Unit ↦ (0 : ℝ), liftedQuadMap_sumElim_zero A b c x⟩

/-- Nonnegative cone scaling of `Set.range (liftedQuadMap A b c)`. -/
theorem smul_mem_range_liftedQuadMap {A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ}
    {b : Fin (m + 1) → Fin n → ℝ} {c : Fin (m + 1) → ℝ} {r : ℝ} (hr : 0 ≤ r)
    {z : Fin (m + 1) → ℝ} (hz : z ∈ Set.range (liftedQuadMap A b c)) :
    r • z ∈ Set.range (liftedQuadMap A b c) := by
  rcases hz with ⟨y, rfl⟩
  refine ⟨Real.sqrt r • y, ?_⟩
  rw [liftedQuadMap_smul, Real.sq_sqrt hr]

/-- Nonnegative cone scaling of `Set.range (homogMap A)`. -/
theorem smul_mem_range_homogMap {A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ} {r : ℝ} (hr : 0 ≤ r)
    {z : Fin (m + 1) → ℝ} (hz : z ∈ Set.range (homogMap A)) :
    r • z ∈ Set.range (homogMap A) := by
  rcases hz with ⟨x, rfl⟩
  refine ⟨Real.sqrt r • x, ?_⟩
  rw [homogMap_smul, Real.sq_sqrt hr]

private lemma mixed_convex_comb_mem_range_liftedQuadMap
    {A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ} {b : Fin (m + 1) → Fin n → ℝ}
    (c : Fin (m + 1) → ℝ) (hF : Convex ℝ (Set.range (quadLinMap A b)))
    (x₁ x₂ : Fin n → ℝ) {t₁ α β : ℝ} (ht₁ : t₁ ≠ 0) (hα : 0 < α) (hβ : 0 ≤ β) :
    α • liftedQuadMap A b c (x₁ ⊕ᵥ fun _ : Unit ↦ t₁) +
        β • liftedQuadMap A b c (x₂ ⊕ᵥ fun _ : Unit ↦ (0 : ℝ)) ∈
      Set.range (liftedQuadMap A b c) := by
  have hd : 0 < α * t₁ ^ 2 := mul_pos hα (sq_pos_of_ne_zero ht₁)
  have hscaled :
      (β / (α * t₁ ^ 2)) • homogMap A x₂ ∈ Set.range (homogMap A) :=
    smul_mem_range_homogMap (div_nonneg hβ hd.le) ⟨x₂, rfl⟩
  have hsum_mem :
      quadLinMap A b (t₁⁻¹ • x₁) + (β / (α * t₁ ^ 2)) • homogMap A x₂ ∈
        Set.range (quadLinMap A b) := by
    rw [← range_quadLinMap_add_range_homogMap_eq hF]
    exact ⟨_, ⟨t₁⁻¹ • x₁, rfl⟩, _, hscaled, rfl⟩
  have hshift_mem :
      (quadLinMap A b (t₁⁻¹ • x₁) + (β / (α * t₁ ^ 2)) • homogMap A x₂) + (2 : ℝ) • c ∈
        Set.range (liftedQuadMap A b c) :=
    range_quadLinMap_add_two_smul_subset_range_liftedQuadMap A b c
      ⟨_, hsum_mem, (2 : ℝ) • c, rfl, rfl⟩
  have hcone_mem := smul_mem_range_liftedQuadMap hd.le hshift_mem
  have hEq :
      (α * t₁ ^ 2) •
          ((quadLinMap A b (t₁⁻¹ • x₁) + (β / (α * t₁ ^ 2)) • homogMap A x₂) + (2 : ℝ) • c) =
        α • liftedQuadMap A b c (x₁ ⊕ᵥ fun _ : Unit ↦ t₁) +
          β • liftedQuadMap A b c (x₂ ⊕ᵥ fun _ : Unit ↦ (0 : ℝ)) := by
    rw [liftedQuadMap_sumElim_eq_sq_smul A b c x₁ ht₁, liftedQuadMap_sumElim_zero]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hd_ne : α * t₁ ^ 2 ≠ 0 := hd.ne'
    field_simp [hd_ne]
    ring
  rwa [hEq] at hcone_mem

/-- **Lifted quadratic image convexity on `Fin n ⊕ Unit → ℝ`**: if both
`Set.range (quadLinMap A b)` and `Set.range (homogMap A)` are convex, then
`Set.range (liftedQuadMap A b c)` is convex. -/
theorem convex_range_liftedQuadMap {A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ}
    {b : Fin (m + 1) → Fin n → ℝ} (c : Fin (m + 1) → ℝ)
    (hF : Convex ℝ (Set.range (quadLinMap A b)))
    (hFbar : Convex ℝ (Set.range (homogMap A))) :
    Convex ℝ (Set.range (liftedQuadMap A b c)) := by
  rintro _ ⟨y₁, rfl⟩ _ ⟨y₂, rfl⟩ α β hα hβ hab
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · obtain rfl : β = 1 := by linarith
    simp
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · obtain rfl : α = 1 := by linarith
    simp
  let x₁ : Fin n → ℝ := y₁ ∘ Sum.inl
  let t₁ : ℝ := y₁ (Sum.inr ())
  let x₂ : Fin n → ℝ := y₂ ∘ Sum.inl
  let t₂ : ℝ := y₂ (Sum.inr ())
  have hy₁ : y₁ = (x₁ ⊕ᵥ fun _ : Unit ↦ t₁) := by ext (j | ⟨⟩) <;> rfl
  have hy₂ : y₂ = (x₂ ⊕ᵥ fun _ : Unit ↦ t₂) := by ext (j | ⟨⟩) <;> rfl
  rw [hy₁, hy₂]
  by_cases ht₁ : t₁ = 0
  · by_cases ht₂ : t₂ = 0
    · rw [ht₁, ht₂, liftedQuadMap_sumElim_zero, liftedQuadMap_sumElim_zero]
      exact range_homogMap_subset_range_liftedQuadMap A b c
        (hFbar ⟨x₁, rfl⟩ ⟨x₂, rfl⟩ hα hβ hab)
    · rw [ht₁, add_comm (α • _) (β • _)]
      exact mixed_convex_comb_mem_range_liftedQuadMap c hF x₂ x₁ ht₂ hβ_pos hα
  · by_cases ht₂ : t₂ = 0
    · rw [ht₂]
      exact mixed_convex_comb_mem_range_liftedQuadMap c hF x₁ x₂ ht₁ hα_pos hβ
    · have hd : 0 < α * t₁ ^ 2 + β * t₂ ^ 2 :=
        add_pos (mul_pos hα_pos (sq_pos_of_ne_zero ht₁))
          (mul_pos hβ_pos (sq_pos_of_ne_zero ht₂))
      let d : ℝ := α * t₁ ^ 2 + β * t₂ ^ 2
      have hw₁ : 0 ≤ α * t₁ ^ 2 / d :=
        div_nonneg (mul_nonneg hα (sq_nonneg t₁)) hd.le
      have hw₂ : 0 ≤ β * t₂ ^ 2 / d :=
        div_nonneg (mul_nonneg hβ (sq_nonneg t₂)) hd.le
      have hw_sum : α * t₁ ^ 2 / d + β * t₂ ^ 2 / d = 1 := by
        rw [← add_div, div_self hd.ne']
      have hconv_mem :
          (α * t₁ ^ 2 / d) • quadLinMap A b (t₁⁻¹ • x₁) +
              (β * t₂ ^ 2 / d) • quadLinMap A b (t₂⁻¹ • x₂) ∈
            Set.range (quadLinMap A b) :=
        hF ⟨t₁⁻¹ • x₁, rfl⟩ ⟨t₂⁻¹ • x₂, rfl⟩ hw₁ hw₂ hw_sum
      have hshift_mem :
          ((α * t₁ ^ 2 / d) • quadLinMap A b (t₁⁻¹ • x₁) +
              (β * t₂ ^ 2 / d) • quadLinMap A b (t₂⁻¹ • x₂)) + (2 : ℝ) • c ∈
            Set.range (liftedQuadMap A b c) :=
        range_quadLinMap_add_two_smul_subset_range_liftedQuadMap A b c
          ⟨_, hconv_mem, (2 : ℝ) • c, rfl, rfl⟩
      have hcone_mem := smul_mem_range_liftedQuadMap hd.le hshift_mem
      have hEq :
          d • (((α * t₁ ^ 2 / d) • quadLinMap A b (t₁⁻¹ • x₁) +
              (β * t₂ ^ 2 / d) • quadLinMap A b (t₂⁻¹ • x₂)) + (2 : ℝ) • c) =
            α • liftedQuadMap A b c (x₁ ⊕ᵥ fun _ : Unit ↦ t₁) +
              β • liftedQuadMap A b c (x₂ ⊕ᵥ fun _ : Unit ↦ t₂) := by
        rw [liftedQuadMap_sumElim_eq_sq_smul A b c x₁ ht₁,
          liftedQuadMap_sumElim_eq_sq_smul A b c x₂ ht₂]
        have hd_def : d = α * t₁ ^ 2 + β * t₂ ^ 2 := rfl
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hd_ne : d ≠ 0 := hd.ne'
        calc
          d * (α * t₁ ^ 2 / d * quadLinComp (A i) (b i) (t₁⁻¹ • x₁) +
              β * t₂ ^ 2 / d * quadLinComp (A i) (b i) (t₂⁻¹ • x₂) + 2 * c i)
              = α * t₁ ^ 2 * quadLinComp (A i) (b i) (t₁⁻¹ • x₁) +
                  β * t₂ ^ 2 * quadLinComp (A i) (b i) (t₂⁻¹ • x₂) + d * (2 * c i) := by
                field_simp [hd_ne]
          _ = α * (t₁ ^ 2 * (quadLinComp (A i) (b i) (t₁⁻¹ • x₁) + 2 * c i)) +
                β * (t₂ ^ 2 * (quadLinComp (A i) (b i) (t₂⁻¹ • x₂) + 2 * c i)) := by
                rw [hd_def]; ring
      rwa [hEq] at hcone_mem

/-- **Lifted quadratic image convexity on `(Fin n → ℝ) × ℝ`**: if both
`Set.range (quadLinMap A b)` and `Set.range (homogMap A)` are convex, then
`Set.range (liftedQuadPairMap A b c)` is convex. -/
theorem convex_range_liftedQuadPairMap {A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ}
    {b : Fin (m + 1) → Fin n → ℝ} (c : Fin (m + 1) → ℝ)
    (hF : Convex ℝ (Set.range (quadLinMap A b)))
    (hFbar : Convex ℝ (Set.range (homogMap A))) :
    Convex ℝ (Set.range (liftedQuadPairMap A b c)) := by
  rw [range_liftedQuadPairMap_eq]
  exact convex_range_liftedQuadMap c hF hFbar

end LiftedConvexity

/-! ### Beck's Proportional Quadratic Range Theorem and Lifted Corollary -/

section ProportionalQuadratic

variable {n m : ℕ}

private lemma dotProduct_mulVec_comm {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (x y : Fin n → ℝ) : x ⬝ᵥ Q *ᵥ y = y ⬝ᵥ Q *ᵥ x := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ.eq, dotProduct_comm]

private lemma exists_ne_zero_ortho_family (hn : m + 1 ≤ n) (v : Fin m → Fin n → ℝ) :
    ∃ w : Fin n → ℝ, w ≠ 0 ∧ ∀ j : Fin m, v j ⬝ᵥ w = 0 := by
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun z j ↦ v j ⬝ᵥ z
      map_add' := fun z₁ z₂ ↦ by ext j; exact dotProduct_add (v j) z₁ z₂
      map_smul' := fun r z ↦ by ext j; simp [dotProduct_smul] }
  have hrank := LinearMap.finrank_range_add_finrank_ker L
  have hle : Module.finrank ℝ (LinearMap.range L) ≤ Module.finrank ℝ (Fin m → ℝ) :=
    Submodule.finrank_le (LinearMap.range L)
  rw [Module.finrank_fin_fun ℝ] at hrank hle
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by omega
  have hker_ne_bot : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact lt_irrefl 0 hker_pos
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  refine ⟨w, hw_ne, fun j ↦ ?_⟩
  exact congrFun (LinearMap.mem_ker.mp hw_mem) j

private lemma quadLinComp_convex_defect_eq {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    (b₀ x₁ x₂ : Fin n → ℝ) {α β : ℝ} (hab : α + β = 1) :
    α * quadLinComp Q b₀ x₁ + β * quadLinComp Q b₀ x₂ - quadLinComp Q b₀ (α • x₁ + β • x₂) =
      α * β * ((x₁ - x₂) ⬝ᵥ Q *ᵥ (x₁ - x₂)) := by
  obtain rfl : β = 1 - α := by linarith
  simp only [quadLinComp_apply, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
    dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  rw [dotProduct_mulVec_comm hQ x₂ x₁]
  ring

private lemma quadLinComp_succ_eq_smul_add_reduced {A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ}
    {b : Fin (m + 1) → Fin n → ℝ} {ρ : Fin m → ℝ}
    (hρ : ∀ j : Fin m, A j.succ = ρ j • A 0) (j : Fin m) (x : Fin n → ℝ) :
    quadLinComp (A j.succ) (b j.succ) x =
      ρ j * quadLinComp (A 0) (b 0) x + 2 * ((b j.succ - ρ j • b 0) ⬝ᵥ x) := by
  rw [quadLinComp_apply, quadLinComp_apply, hρ j]
  simp only [Matrix.smul_mulVec, dotProduct_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

/-- Under `(A 0).PosDef` and `A i.succ = ρ i • A 0`, every matrix `A i` is symmetric. -/
theorem isSymm_of_posDef_smul {A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ} {ρ : Fin m → ℝ}
    (hA₀ : (A 0).PosDef) (hρ : ∀ j : Fin m, A j.succ = ρ j • A 0) (i : Fin (m + 1)) :
    (A i).IsSymm := by
  have hA₀_symm : (A 0).IsSymm := Matrix.isHermitian_iff_isSymm.mp hA₀.isHermitian
  refine Fin.cases hA₀_symm (fun j ↦ ?_) i
  rw [hρ j, Matrix.IsSymm, Matrix.transpose_smul, hA₀_symm.eq]

/-- **Beck's proportional quadratic range convexity theorem**: if `m + 1 ≤ n`, `(A 0).PosDef`, and
`A i.succ = ρ i • A 0` for all `i : Fin m`, then `Set.range (quadLinMap A b)` is convex. -/
theorem convex_range_quadLinMap_of_posDef_smul (hn : m + 1 ≤ n)
    (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ) (b : Fin (m + 1) → Fin n → ℝ)
    (ρ : Fin m → ℝ) (hA₀ : (A 0).PosDef) (hρ : ∀ i : Fin m, A i.succ = ρ i • A 0) :
    Convex ℝ (Set.range (quadLinMap A b)) := by
  have hA₀_symm : (A 0).IsSymm := Matrix.isHermitian_iff_isSymm.mp hA₀.isHermitian
  obtain ⟨w, hw_ne, hw_ortho⟩ :=
    exists_ne_zero_ortho_family hn (fun j ↦ b j.succ - ρ j • b 0)
  have hp₂ : 0 < w ⬝ᵥ A 0 *ᵥ w := by
    simpa only [star_trivial] using hA₀.dotProduct_mulVec_pos hw_ne
  rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩ α β hα hβ hab
  let x₀ : Fin n → ℝ := α • x₁ + β • x₂
  let p₂ : ℝ := w ⬝ᵥ A 0 *ᵥ w
  let p₁ : ℝ := w ⬝ᵥ A 0 *ᵥ x₀ + b 0 ⬝ᵥ w
  let Δ : ℝ := α * quadLinComp (A 0) (b 0) x₁ + β * quadLinComp (A 0) (b 0) x₂ -
    quadLinComp (A 0) (b 0) x₀
  have hdiff_nonneg : 0 ≤ (x₁ - x₂) ⬝ᵥ A 0 *ᵥ (x₁ - x₂) := by
    simpa only [star_trivial] using hA₀.posSemidef.dotProduct_mulVec_nonneg (x₁ - x₂)
  have hΔ : 0 ≤ Δ := by
    dsimp [Δ, x₀]
    rw [quadLinComp_convex_defect_eq hA₀_symm (b 0) x₁ x₂ hab]
    exact mul_nonneg (mul_nonneg hα hβ) hdiff_nonneg
  let disc : ℝ := p₁ ^ 2 + p₂ * Δ
  have hdisc : 0 ≤ disc := add_nonneg (sq_nonneg p₁) (mul_nonneg hp₂.le hΔ)
  let s : ℝ := (-p₁ + Real.sqrt disc) / p₂
  have hquad_zero :
      quadLinComp (A 0) (b 0) (x₀ + s • w) =
        α * quadLinComp (A 0) (b 0) x₁ + β * quadLinComp (A 0) (b 0) x₂ := by
    have hray :
        quadLinComp (A 0) (b 0) (x₀ + s • w) =
          p₂ * s ^ 2 + 2 * p₁ * s + quadLinComp (A 0) (b 0) x₀ := by
      simpa only [quadLinComp_eq_inhomogQuad] using
        Matrix.inhomogQuad_add_smul hA₀_symm (b 0) 0 x₀ w s
    have hsq : Real.sqrt disc ^ 2 = p₁ ^ 2 + p₂ * Δ := Real.sq_sqrt hdisc
    have hp₂_ne : p₂ ≠ 0 := hp₂.ne'
    have hroot : p₂ * s ^ 2 + 2 * p₁ * s = Δ := by
      dsimp [s]
      field_simp [hp₂_ne]
      linear_combination hsq
    rw [hray, hroot]
    dsimp [Δ]
    ring
  refine ⟨x₀ + s • w, ?_⟩
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simpa [quadLinMap_apply] using hquad_zero
  · simp only [quadLinMap_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [quadLinComp_succ_eq_smul_add_reduced hρ j (x₀ + s • w),
      quadLinComp_succ_eq_smul_add_reduced hρ j x₁,
      quadLinComp_succ_eq_smul_add_reduced hρ j x₂, hquad_zero]
    dsimp [x₀]
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hw_ortho j, mul_zero, add_zero]
    ring

/-- Homogeneous specialization: if `m + 1 ≤ n`, `(A 0).PosDef`, and `A i.succ = ρ i • A 0` for all
`i : Fin m`, then `Set.range (homogMap A)` is convex. -/
theorem convex_range_homogMap_of_posDef_smul (hn : m + 1 ≤ n)
    (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ) (ρ : Fin m → ℝ)
    (hA₀ : (A 0).PosDef) (hρ : ∀ i : Fin m, A i.succ = ρ i • A 0) :
    Convex ℝ (Set.range (homogMap A)) := by
  rw [homogMap_eq_quadLinMap_zero]
  exact convex_range_quadLinMap_of_posDef_smul hn A 0 ρ hA₀ hρ

/-- If `m + 1 ≤ n`, `(A 0).PosDef`, and `A i.succ = ρ i • A 0` for all `i : Fin m`, then the
lifted homogeneous image `Set.range (liftedQuadMap A b c)` is convex. -/
theorem convex_range_liftedQuadMap_of_posDef_smul (hn : m + 1 ≤ n)
    (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ) (b : Fin (m + 1) → Fin n → ℝ)
    (c : Fin (m + 1) → ℝ) (ρ : Fin m → ℝ)
    (hA₀ : (A 0).PosDef) (hρ : ∀ i : Fin m, A i.succ = ρ i • A 0) :
    Convex ℝ (Set.range (liftedQuadMap A b c)) :=
  convex_range_liftedQuadMap c
    (convex_range_quadLinMap_of_posDef_smul hn A b ρ hA₀ hρ)
    (convex_range_homogMap_of_posDef_smul hn A ρ hA₀ hρ)

/-- Pair-domain version of `convex_range_liftedQuadMap_of_posDef_smul` on `(Fin n → ℝ) × ℝ`. -/
theorem convex_range_liftedQuadPairMap_of_posDef_smul (hn : m + 1 ≤ n)
    (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ) (b : Fin (m + 1) → Fin n → ℝ)
    (c : Fin (m + 1) → ℝ) (ρ : Fin m → ℝ)
    (hA₀ : (A 0).PosDef) (hρ : ∀ i : Fin m, A i.succ = ρ i • A 0) :
    Convex ℝ (Set.range (liftedQuadPairMap A b c)) := by
  rw [range_liftedQuadPairMap_eq]
  exact convex_range_liftedQuadMap_of_posDef_smul hn A b c ρ hA₀ hρ

/-- Combined statement of proportional quadratic range convexity: if `m + 1 ≤ n`, `(A 0).PosDef`,
and `A i.succ = ρ i • A 0` for all `i : Fin m`, then `(a)` both `Set.range (quadLinMap A b)` and
`Set.range (homogMap A)` are convex, and `(b)` `Set.range (liftedQuadMap A b c)` is convex. -/
theorem cor_R_5 (hn : m + 1 ≤ n)
    (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ) (b : Fin (m + 1) → Fin n → ℝ)
    (c : Fin (m + 1) → ℝ) (ρ : Fin m → ℝ)
    (hA₀ : (A 0).PosDef) (hρ : ∀ i : Fin m, A i.succ = ρ i • A 0) :
    (Convex ℝ (Set.range (quadLinMap A b)) ∧ Convex ℝ (Set.range (homogMap A))) ∧
      Convex ℝ (Set.range (liftedQuadMap A b c)) :=
  ⟨⟨convex_range_quadLinMap_of_posDef_smul hn A b ρ hA₀ hρ,
      convex_range_homogMap_of_posDef_smul hn A ρ hA₀ hρ⟩,
    convex_range_liftedQuadMap_of_posDef_smul hn A b c ρ hA₀ hρ⟩

/-- Adding the open positive orthant `{z : Fin k → ℝ | ∀ i, 0 < z i}` preserves convexity of any
set `Set.range f`. -/
theorem convex_add_posOrthant_of_convex_range {α : Type*} {k : ℕ} {f : α → Fin k → ℝ}
    (hf : Convex ℝ (Set.range f)) :
    Convex ℝ (Set.range f + {z : Fin k → ℝ | ∀ i, 0 < z i}) := by
  refine hf.add ?_
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab i
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · obtain rfl : b = 1 := by linarith
    simpa using hz₂ i
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hz₁ i)) (mul_nonneg hb (hz₂ i).le)

/-- Under `m + 1 ≤ n`, `(A 0).PosDef`, and `A i.succ = ρ i • A 0`, the strict epigraphical cone
`Set.range (liftedQuadMap A b c) + {z | ∀ i, 0 < z i}` is convex. -/
theorem convex_range_liftedQuadMap_add_posOrthant_of_posDef_smul (hn : m + 1 ≤ n)
    (A : Fin (m + 1) → Matrix (Fin n) (Fin n) ℝ) (b : Fin (m + 1) → Fin n → ℝ)
    (c : Fin (m + 1) → ℝ) (ρ : Fin m → ℝ)
    (hA₀ : (A 0).PosDef) (hρ : ∀ i : Fin m, A i.succ = ρ i • A 0) :
    Convex ℝ (Set.range (liftedQuadMap A b c) + {z : Fin (m + 1) → ℝ | ∀ i, 0 < z i}) :=
  convex_add_posOrthant_of_convex_range
    (convex_range_liftedQuadMap_of_posDef_smul hn A b c ρ hA₀ hρ)

end ProportionalQuadratic

end Papers.arxiv_2210_02369
