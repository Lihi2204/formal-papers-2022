/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ádám Bácsi, Albert Tihamér Kocsis, "Exactly
   solvable quadratic differential equation systems through generalized inversion",
   arXiv:2206.03728 (v1), https://arxiv.org/abs/2206.03728, DOI:
   https://doi.org/10.1007/s12346-023-00738-7. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2206_03728.Transform

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Matrix.Block

/-!
# Complex-to-Real Reduction for Quadratic Differential Equations

Formalization of the complex-to-real splitting remark in Section 2 (footnote at line 121) of
Ádám Bácsi and Albert Tihamér Kocsis, *Exactly solvable quadratic differential equation systems
through generalized inversion* (`arXiv:2206.03728v1`,
`quadratic.tex`): any complex autonomous quadratic differential
equation system $\dot{z}_i = z^T A_i z + v_i^T z$ with symmetric complex matrices $A_i$ splits
into an equivalent real autonomous quadratic differential equation system on
$\iota \oplus \iota \to \mathbb{R}$ with symmetric real matrices.

## Main declarations

- **Complex QDE vector field and real-imaginary splitting maps**:
  - `Papers.arxiv_2206_03728.complexQdeField`: the complex QDE vector field
    $z \mapsto (z^T A_i z + v_i^T z)_i$.
  - `Papers.arxiv_2206_03728.splitComplexVec`,
    `Papers.arxiv_2206_03728.splitComplexVec_injective`: decomposition of
    $z : \iota \to \mathbb{C}$ into $(\mathrm{Re}\, z, \mathrm{Im}\, z) :
    \iota \oplus \iota \to \mathbb{R}$.
  - `Papers.arxiv_2206_03728.splitComplexMatRe`, `Papers.arxiv_2206_03728.splitComplexMatIm`,
    `Papers.arxiv_2206_03728.splitComplexA`, `Papers.arxiv_2206_03728.splitComplexV`: real
    block matrices and row vectors representing the real and imaginary parts of $z^T A_i z$ and
    $v_i^T z$.
- **Symmetry preservation and ODE equivalence**:
  - `Papers.arxiv_2206_03728.isSymm_splitComplexMatRe`,
    `Papers.arxiv_2206_03728.isSymm_splitComplexMatIm`,
    `Papers.arxiv_2206_03728.isSymm_splitComplexA`: symmetry of $A_i$ implies symmetry of all
    split real coefficient matrices.
  - `Papers.arxiv_2206_03728.quadForm_splitComplexMatRe`,
    `Papers.arxiv_2206_03728.quadForm_splitComplexMatIm`,
    `Papers.arxiv_2206_03728.splitComplexVec_complexQdeField`: exact agreement of the split
    vector field with `Papers.arxiv_2206_03728.qdeField`.
  - `Papers.arxiv_2206_03728.hasDerivAt_complexQde_iff_realQde`: bidirectional `HasDerivAt`
    equivalence between the complex QDE and the split real QDE.
- **Concrete witness**:
  - `Papers.arxiv_2206_03728.complexQde_1d_split_witness`: explicit 1D complex QDE witness on
    `Fin 1` confirming symmetry, the explicit 2D real equations, and `HasDerivAt` equivalence.

## Source correspondence

Corresponds to Section 2, footnote at line 121 ("In case of complex entries, the differential
equations can be split up to their real and imaginary parts.") of
`quadratic.tex` (`arXiv:2206.03728v1`).
-/

public section

namespace Papers.arxiv_2206_03728

open Complex Filter Matrix

section ComplexSplittingDefs

variable {ι : Type*}

/-- Splitting a complex vector `z : ι → ℂ` into its real and imaginary parts
`Sum.elim (fun i ↦ (z i).re) (fun i ↦ (z i).im) : ι ⊕ ι → ℝ`. -/
def splitComplexVec (z : ι → ℂ) : ι ⊕ ι → ℝ :=
  Sum.elim (fun i ↦ (z i).re) (fun i ↦ (z i).im)

/-- Definitional unfolding of `splitComplexVec`. -/
theorem splitComplexVec_def (z : ι → ℂ) :
    splitComplexVec z = Sum.elim (fun i ↦ (z i).re) (fun i ↦ (z i).im) :=
  by rfl

@[simp, grind =]
theorem splitComplexVec_inl (z : ι → ℂ) (i : ι) :
    splitComplexVec z (Sum.inl i) = (z i).re :=
  by rfl

@[simp, grind =]
theorem splitComplexVec_inr (z : ι → ℂ) (i : ι) :
    splitComplexVec z (Sum.inr i) = (z i).im :=
  by rfl

/-- `splitComplexVec` is injective. -/
theorem splitComplexVec_injective : Function.Injective (splitComplexVec (ι := ι)) := by
  intro z₁ z₂ h
  funext i
  exact Complex.ext (congrFun h (Sum.inl i)) (congrFun h (Sum.inr i))

@[simp]
theorem splitComplexVec_inj {z₁ z₂ : ι → ℂ} :
    splitComplexVec z₁ = splitComplexVec z₂ ↔ z₁ = z₂ :=
  splitComplexVec_injective.eq_iff

/-- Real block matrix `[[Re M, -Im M], [-Im M, -Re M]]` representing the real part of the
complex quadratic form `z ↦ z ⬝ᵥ M *ᵥ z`. -/
def splitComplexMatRe (M : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks (M.map Complex.re) (-(M.map Complex.im))
    (-(M.map Complex.im)) (-(M.map Complex.re))

/-- Definitional unfolding of `splitComplexMatRe`. -/
theorem splitComplexMatRe_def (M : Matrix ι ι ℂ) :
    splitComplexMatRe M =
      Matrix.fromBlocks (M.map Complex.re) (-(M.map Complex.im))
        (-(M.map Complex.im)) (-(M.map Complex.re)) :=
  by rfl

@[simp, grind =]
theorem splitComplexMatRe_inl_inl (M : Matrix ι ι ℂ) (i j : ι) :
    splitComplexMatRe M (Sum.inl i) (Sum.inl j) = (M i j).re :=
  by rfl

@[simp, grind =]
theorem splitComplexMatRe_inl_inr (M : Matrix ι ι ℂ) (i j : ι) :
    splitComplexMatRe M (Sum.inl i) (Sum.inr j) = -(M i j).im :=
  by rfl

@[simp, grind =]
theorem splitComplexMatRe_inr_inl (M : Matrix ι ι ℂ) (i j : ι) :
    splitComplexMatRe M (Sum.inr i) (Sum.inl j) = -(M i j).im :=
  by rfl

@[simp, grind =]
theorem splitComplexMatRe_inr_inr (M : Matrix ι ι ℂ) (i j : ι) :
    splitComplexMatRe M (Sum.inr i) (Sum.inr j) = -(M i j).re :=
  by rfl

/-- Real block matrix `[[Im M, Re M], [Re M, -Im M]]` representing the imaginary part of the
complex quadratic form `z ↦ z ⬝ᵥ M *ᵥ z`. -/
def splitComplexMatIm (M : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks (M.map Complex.im) (M.map Complex.re)
    (M.map Complex.re) (-(M.map Complex.im))

/-- Definitional unfolding of `splitComplexMatIm`. -/
theorem splitComplexMatIm_def (M : Matrix ι ι ℂ) :
    splitComplexMatIm M =
      Matrix.fromBlocks (M.map Complex.im) (M.map Complex.re)
        (M.map Complex.re) (-(M.map Complex.im)) :=
  by rfl

@[simp, grind =]
theorem splitComplexMatIm_inl_inl (M : Matrix ι ι ℂ) (i j : ι) :
    splitComplexMatIm M (Sum.inl i) (Sum.inl j) = (M i j).im :=
  by rfl

@[simp, grind =]
theorem splitComplexMatIm_inl_inr (M : Matrix ι ι ℂ) (i j : ι) :
    splitComplexMatIm M (Sum.inl i) (Sum.inr j) = (M i j).re :=
  by rfl

@[simp, grind =]
theorem splitComplexMatIm_inr_inl (M : Matrix ι ι ℂ) (i j : ι) :
    splitComplexMatIm M (Sum.inr i) (Sum.inl j) = (M i j).re :=
  by rfl

@[simp, grind =]
theorem splitComplexMatIm_inr_inr (M : Matrix ι ι ℂ) (i j : ι) :
    splitComplexMatIm M (Sum.inr i) (Sum.inr j) = -(M i j).im :=
  by rfl

/-- Family of real quadratic coefficient matrices obtained by splitting each `A i` into its real
and imaginary parts. -/
def splitComplexA (A : ι → Matrix ι ι ℂ) : ι ⊕ ι → Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Sum.elim (fun i ↦ splitComplexMatRe (A i)) (fun i ↦ splitComplexMatIm (A i))

/-- Definitional unfolding of `splitComplexA`. -/
theorem splitComplexA_def (A : ι → Matrix ι ι ℂ) :
    splitComplexA A =
      Sum.elim (fun i ↦ splitComplexMatRe (A i)) (fun i ↦ splitComplexMatIm (A i)) :=
  by rfl

@[simp, grind =]
theorem splitComplexA_inl (A : ι → Matrix ι ι ℂ) (i : ι) :
    splitComplexA A (Sum.inl i) = splitComplexMatRe (A i) :=
  by rfl

@[simp, grind =]
theorem splitComplexA_inr (A : ι → Matrix ι ι ℂ) (i : ι) :
    splitComplexA A (Sum.inr i) = splitComplexMatIm (A i) :=
  by rfl

/-- Family of real linear coefficient row vectors obtained by splitting each `v i` into its real
and imaginary parts. -/
def splitComplexV (v : ι → (ι → ℂ)) : ι ⊕ ι → (ι ⊕ ι → ℝ) :=
  Sum.elim
    (fun i ↦ Sum.elim (fun j ↦ (v i j).re) (fun j ↦ -(v i j).im))
    (fun i ↦ Sum.elim (fun j ↦ (v i j).im) (fun j ↦ (v i j).re))

/-- Definitional unfolding of `splitComplexV`. -/
theorem splitComplexV_def (v : ι → (ι → ℂ)) :
    splitComplexV v =
      Sum.elim
        (fun i ↦ Sum.elim (fun j ↦ (v i j).re) (fun j ↦ -(v i j).im))
        (fun i ↦ Sum.elim (fun j ↦ (v i j).im) (fun j ↦ (v i j).re)) :=
  by rfl

@[simp, grind =]
theorem splitComplexV_inl_inl (v : ι → (ι → ℂ)) (i j : ι) :
    splitComplexV v (Sum.inl i) (Sum.inl j) = (v i j).re :=
  by rfl

@[simp, grind =]
theorem splitComplexV_inl_inr (v : ι → (ι → ℂ)) (i j : ι) :
    splitComplexV v (Sum.inl i) (Sum.inr j) = -(v i j).im :=
  by rfl

@[simp, grind =]
theorem splitComplexV_inr_inl (v : ι → (ι → ℂ)) (i j : ι) :
    splitComplexV v (Sum.inr i) (Sum.inl j) = (v i j).im :=
  by rfl

@[simp, grind =]
theorem splitComplexV_inr_inr (v : ι → (ι → ℂ)) (i j : ι) :
    splitComplexV v (Sum.inr i) (Sum.inr j) = (v i j).re :=
  by rfl

/-- Symmetry of `M` implies symmetry of `splitComplexMatRe M`. -/
theorem isSymm_splitComplexMatRe {M : Matrix ι ι ℂ} (hM : M.IsSymm) :
    (splitComplexMatRe M).IsSymm := by
  ext r s
  rcases r with i | i <;> rcases s with j | j <;>
    simp only [Matrix.transpose_apply, splitComplexMatRe_inl_inl, splitComplexMatRe_inl_inr,
      splitComplexMatRe_inr_inl, splitComplexMatRe_inr_inr] <;>
    rw [hM.apply]

/-- Symmetry of `M` implies symmetry of `splitComplexMatIm M`. -/
theorem isSymm_splitComplexMatIm {M : Matrix ι ι ℂ} (hM : M.IsSymm) :
    (splitComplexMatIm M).IsSymm := by
  ext r s
  rcases r with i | i <;> rcases s with j | j <;>
    simp only [Matrix.transpose_apply, splitComplexMatIm_inl_inl, splitComplexMatIm_inl_inr,
      splitComplexMatIm_inr_inl, splitComplexMatIm_inr_inr] <;>
    rw [hM.apply]

/-- Symmetry of all `A i` implies symmetry of `splitComplexA A k` for every `k : ι ⊕ ι`. -/
theorem isSymm_splitComplexA {A : ι → Matrix ι ι ℂ} (hA : ∀ i, (A i).IsSymm) (k : ι ⊕ ι) :
    (splitComplexA A k).IsSymm := by
  rcases k with i | i
  · exact isSymm_splitComplexMatRe (hA i)
  · exact isSymm_splitComplexMatIm (hA i)

private lemma isSymm_map_re {M : Matrix ι ι ℂ} (hM : M.IsSymm) :
    (M.map Complex.re).IsSymm := by
  ext j k
  exact congrArg Complex.re (hM.apply j k)

private lemma isSymm_map_im {M : Matrix ι ι ℂ} (hM : M.IsSymm) :
    (M.map Complex.im).IsSymm := by
  ext j k
  exact congrArg Complex.im (hM.apply j k)

end ComplexSplittingDefs

section ComplexQdeEquivalence

/-- The complex quadratic differential equation (QDE) vector field
`z ↦ (z ⬝ᵥ A i *ᵥ z + v i ⬝ᵥ z)_i`. -/
def complexQdeField {ι : Type*} [Fintype ι] (A : ι → Matrix ι ι ℂ) (v : ι → (ι → ℂ))
    (z : ι → ℂ) : ι → ℂ :=
  fun i ↦ z ⬝ᵥ A i *ᵥ z + v i ⬝ᵥ z

/-- Definitional unfolding of `complexQdeField`. -/
theorem complexQdeField_def {ι : Type*} [Fintype ι] (A : ι → Matrix ι ι ℂ) (v : ι → (ι → ℂ))
    (z : ι → ℂ) : complexQdeField A v z = fun i ↦ z ⬝ᵥ A i *ᵥ z + v i ⬝ᵥ z :=
  by rfl

@[simp, grind =]
theorem complexQdeField_apply {ι : Type*} [Fintype ι] (A : ι → Matrix ι ι ℂ) (v : ι → (ι → ℂ))
    (z : ι → ℂ) (i : ι) : complexQdeField A v z i = z ⬝ᵥ A i *ᵥ z + v i ⬝ᵥ z :=
  by rfl

private lemma hasDerivAt_complex_iff_re_im {f : ℝ → ℂ} {w : ℂ} {t : ℝ} :
    HasDerivAt f w t ↔
      HasDerivAt (fun s ↦ (f s).re) w.re t ∧ HasDerivAt (fun s ↦ (f s).im) w.im t := by
  constructor
  · intro h
    exact ⟨HasFDerivAt.comp_hasDerivAt t Complex.reCLM.hasFDerivAt h,
      HasFDerivAt.comp_hasDerivAt t Complex.imCLM.hasFDerivAt h⟩
  · rintro ⟨hre, him⟩
    have h1 : HasDerivAt (fun s ↦ ((f s).re : ℂ)) (w.re : ℂ) t :=
      HasFDerivAt.comp_hasDerivAt t Complex.ofRealCLM.hasFDerivAt hre
    have h2 : HasDerivAt (fun s ↦ ((f s).im : ℂ) * Complex.I) ((w.im : ℂ) * Complex.I) t :=
      (HasFDerivAt.comp_hasDerivAt t Complex.ofRealCLM.hasFDerivAt him).mul_const Complex.I
    have hsum := h1.fun_add h2
    simpa only [Complex.re_add_im] using hsum

private lemma hasDerivAt_iff_hasDerivAt_splitComplexVec {ι : Type*} {z : ℝ → ι → ℂ}
    {z' : ι → ℂ} {t : ℝ} :
    HasDerivAt z z' t ↔
      HasDerivAt (fun s ↦ splitComplexVec (z s)) (splitComplexVec z') t := by
  rw [hasDerivAt_pi, hasDerivAt_pi, Sum.forall]
  simp only [splitComplexVec_inl, splitComplexVec_inr, hasDerivAt_complex_iff_re_im,
    forall_and]

variable {ι : Type*} [Fintype ι]

/-- For symmetric `M`, the real quadratic form of `splitComplexMatRe M` on `splitComplexVec z`
equals `(z ⬝ᵥ M *ᵥ z).re`. -/
theorem quadForm_splitComplexMatRe {M : Matrix ι ι ℂ} (hM : M.IsSymm) (z : ι → ℂ) :
    quadForm (splitComplexMatRe M) (splitComplexVec z) = (z ⬝ᵥ M *ᵥ z).re := by
  let x : ι → ℝ := fun j ↦ (z j).re
  let y : ι → ℝ := fun j ↦ (z j).im
  let P : Matrix ι ι ℝ := M.map Complex.re
  let Q : Matrix ι ι ℝ := M.map Complex.im
  have hQ : Q.IsSymm := isSymm_map_im hM
  have hquad : quadForm (splitComplexMatRe M) (splitComplexVec z) =
      x ⬝ᵥ P *ᵥ x - y ⬝ᵥ P *ᵥ y - 2 * (x ⬝ᵥ Q *ᵥ y) := by
    rw [quadForm_def, splitComplexMatRe_def, splitComplexVec_def, Matrix.fromBlocks_mulVec]
    change Sum.elim x y ⬝ᵥ
      Sum.elim (P *ᵥ x + (-Q) *ᵥ y) ((-Q) *ᵥ x + (-P) *ᵥ y) = _
    simp only [sumElim_dotProduct_sumElim, dotProduct_add, Matrix.neg_mulVec, dotProduct_neg]
    rw [hQ.dotProduct_mulVec_comm (x := y) (y := x)]
    ring
  have hcplx : (z ⬝ᵥ M *ᵥ z).re = x ⬝ᵥ P *ᵥ x - y ⬝ᵥ P *ᵥ y - 2 * (x ⬝ᵥ Q *ᵥ y) := by
    have h1 : (z ⬝ᵥ M *ᵥ z).re =
        ∑ j : ι, ∑ k : ι,
          (x j * (P j k * x k) - y j * (P j k * y k) -
            x j * (Q j k * y k) - y j * (Q j k * x k)) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.re_sum, Complex.mul_re,
        Complex.mul_im, x, y, P, Q, Matrix.map_apply]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have h2 : x ⬝ᵥ P *ᵥ x - y ⬝ᵥ P *ᵥ y - x ⬝ᵥ Q *ᵥ y - y ⬝ᵥ Q *ᵥ x =
        ∑ j : ι, ∑ k : ι,
          (x j * (P j k * x k) - y j * (P j k * y k) -
            x j * (Q j k * y k) - y j * (Q j k * x k)) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [h1, ← h2, hQ.dotProduct_mulVec_comm (x := y) (y := x)]
    ring
  exact hquad.trans hcplx.symm

/-- For symmetric `M`, the real quadratic form of `splitComplexMatIm M` on `splitComplexVec z`
equals `(z ⬝ᵥ M *ᵥ z).im`. -/
theorem quadForm_splitComplexMatIm {M : Matrix ι ι ℂ} (hM : M.IsSymm) (z : ι → ℂ) :
    quadForm (splitComplexMatIm M) (splitComplexVec z) = (z ⬝ᵥ M *ᵥ z).im := by
  let x : ι → ℝ := fun j ↦ (z j).re
  let y : ι → ℝ := fun j ↦ (z j).im
  let P : Matrix ι ι ℝ := M.map Complex.re
  let Q : Matrix ι ι ℝ := M.map Complex.im
  have hP : P.IsSymm := isSymm_map_re hM
  have hquad : quadForm (splitComplexMatIm M) (splitComplexVec z) =
      x ⬝ᵥ Q *ᵥ x - y ⬝ᵥ Q *ᵥ y + 2 * (x ⬝ᵥ P *ᵥ y) := by
    rw [quadForm_def, splitComplexMatIm_def, splitComplexVec_def, Matrix.fromBlocks_mulVec]
    change Sum.elim x y ⬝ᵥ
      Sum.elim (Q *ᵥ x + P *ᵥ y) (P *ᵥ x + (-Q) *ᵥ y) = _
    simp only [sumElim_dotProduct_sumElim, dotProduct_add, Matrix.neg_mulVec, dotProduct_neg]
    rw [hP.dotProduct_mulVec_comm (x := y) (y := x)]
    ring
  have hcplx : (z ⬝ᵥ M *ᵥ z).im = x ⬝ᵥ Q *ᵥ x - y ⬝ᵥ Q *ᵥ y + 2 * (x ⬝ᵥ P *ᵥ y) := by
    have h1 : (z ⬝ᵥ M *ᵥ z).im =
        ∑ j : ι, ∑ k : ι,
          (x j * (Q j k * x k) - y j * (Q j k * y k) +
            x j * (P j k * y k) + y j * (P j k * x k)) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.im_sum, Complex.mul_re,
        Complex.mul_im, x, y, P, Q, Matrix.map_apply]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have h2 : x ⬝ᵥ Q *ᵥ x - y ⬝ᵥ Q *ᵥ y + x ⬝ᵥ P *ᵥ y + y ⬝ᵥ P *ᵥ x =
        ∑ j : ι, ∑ k : ι,
          (x j * (Q j k * x k) - y j * (Q j k * y k) +
            x j * (P j k * y k) + y j * (P j k * x k)) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
    rw [h1, ← h2, hP.dotProduct_mulVec_comm (x := y) (y := x)]
    ring
  exact hquad.trans hcplx.symm

private lemma dotProduct_splitComplexV_inl (u : ι → ℂ) (z : ι → ℂ) :
    Sum.elim (fun j ↦ (u j).re) (fun j ↦ -(u j).im) ⬝ᵥ splitComplexVec z = (u ⬝ᵥ z).re := by
  rw [splitComplexVec_def, sumElim_dotProduct_sumElim]
  simp only [dotProduct, Complex.re_sum, Complex.mul_re, neg_mul, Finset.sum_neg_distrib]
  rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]

private lemma dotProduct_splitComplexV_inr (u : ι → ℂ) (z : ι → ℂ) :
    Sum.elim (fun j ↦ (u j).im) (fun j ↦ (u j).re) ⬝ᵥ splitComplexVec z = (u ⬝ᵥ z).im := by
  rw [splitComplexVec_def, sumElim_dotProduct_sumElim]
  simp only [dotProduct, Complex.im_sum, Complex.mul_im, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Splitting the complex QDE vector field `complexQdeField A v z` equals evaluating the real QDE
vector field `qdeField (splitComplexA A) (splitComplexV v)` on `splitComplexVec z`. -/
theorem splitComplexVec_complexQdeField {A : ι → Matrix ι ι ℂ} (hA : ∀ i, (A i).IsSymm)
    (v : ι → (ι → ℂ)) (z : ι → ℂ) :
    splitComplexVec (complexQdeField A v z) =
      qdeField (splitComplexA A) (splitComplexV v) (splitComplexVec z) := by
  ext k
  rcases k with i | i
  · rw [splitComplexVec_inl, complexQdeField_apply, Complex.add_re, qdeField_apply,
      splitComplexA_inl, ← quadForm_def, quadForm_splitComplexMatRe (hA i),
      splitComplexV_def]
    simp only [Sum.elim_inl]
    rw [dotProduct_splitComplexV_inl]
  · rw [splitComplexVec_inr, complexQdeField_apply, Complex.add_im, qdeField_apply,
      splitComplexA_inr, ← quadForm_def, quadForm_splitComplexMatIm (hA i),
      splitComplexV_def]
    simp only [Sum.elim_inr]
    rw [dotProduct_splitComplexV_inr]

/-- A differentiable curve `z : ℝ → ι → ℂ` solves the complex QDE `z' = complexQdeField A v (z t)`
at `t` if and only if its real-imaginary decomposition `s ↦ splitComplexVec (z s)` solves the
split real QDE `y' = qdeField (splitComplexA A) (splitComplexV v) y` at `t`. -/
theorem hasDerivAt_complexQde_iff_realQde {A : ι → Matrix ι ι ℂ} (hA : ∀ i, (A i).IsSymm)
    (v : ι → (ι → ℂ)) {z : ℝ → ι → ℂ} {t : ℝ} :
    HasDerivAt z (complexQdeField A v (z t)) t ↔
      HasDerivAt (fun s ↦ splitComplexVec (z s))
        (qdeField (splitComplexA A) (splitComplexV v) (splitComplexVec (z t))) t := by
  rw [← splitComplexVec_complexQdeField hA v (z t)]
  exact hasDerivAt_iff_hasDerivAt_splitComplexVec

end ComplexQdeEquivalence

section Witness

/-- Concrete non-vacuity witness on `Fin 1` (`\dot{z} = (1 + i) z^2 + i z`): confirms matrix
symmetry, explicit real 2D equations, `HasDerivAt` equivalence, and a concrete trajectory
solving both systems at `t = 0`. -/
theorem complexQde_1d_split_witness :
    let A : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ !![1 + Complex.I]
    let v : Fin 1 → (Fin 1 → ℂ) := fun _ ↦ ![Complex.I]
    (∀ i, (A i).IsSymm) ∧
    (∀ k, (splitComplexA A k).IsSymm) ∧
    (∀ z : Fin 1 → ℂ,
      qdeField (splitComplexA A) (splitComplexV v) (splitComplexVec z) (Sum.inl 0) =
        (z 0).re ^ 2 - 2 * (z 0).re * (z 0).im - (z 0).im ^ 2 - (z 0).im ∧
      qdeField (splitComplexA A) (splitComplexV v) (splitComplexVec z) (Sum.inr 0) =
        (z 0).re ^ 2 + 2 * (z 0).re * (z 0).im - (z 0).im ^ 2 + (z 0).re) ∧
    (∀ (z : ℝ → Fin 1 → ℂ) (t : ℝ),
      HasDerivAt z (complexQdeField A v (z t)) t ↔
        HasDerivAt (fun s ↦ splitComplexVec (z s))
          (qdeField (splitComplexA A) (splitComplexV v) (splitComplexVec (z t))) t) ∧
    (let z₀ : ℝ → Fin 1 → ℂ := fun t _ ↦ ((1 + t : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I
     HasDerivAt z₀ (complexQdeField A v (z₀ 0)) 0 ∧
     HasDerivAt (fun s ↦ splitComplexVec (z₀ s))
       (qdeField (splitComplexA A) (splitComplexV v) (splitComplexVec (z₀ 0))) 0) := by
  intro A v
  have hA : ∀ i, (A i).IsSymm := fun i ↦ by
    ext j k
    fin_cases j
    fin_cases k
    rfl
  have hsplitSymm : ∀ k, (splitComplexA A k).IsSymm := isSymm_splitComplexA hA
  have heq : ∀ z : Fin 1 → ℂ,
      qdeField (splitComplexA A) (splitComplexV v) (splitComplexVec z) (Sum.inl 0) =
        (z 0).re ^ 2 - 2 * (z 0).re * (z 0).im - (z 0).im ^ 2 - (z 0).im ∧
      qdeField (splitComplexA A) (splitComplexV v) (splitComplexVec z) (Sum.inr 0) =
        (z 0).re ^ 2 + 2 * (z 0).re * (z 0).im - (z 0).im ^ 2 + (z 0).re := by
    intro z
    have hfield := splitComplexVec_complexQdeField hA v z
    have hinl := congrFun hfield (Sum.inl 0)
    have hinr := congrFun hfield (Sum.inr 0)
    rw [splitComplexVec_inl, complexQdeField_apply] at hinl
    rw [splitComplexVec_inr, complexQdeField_apply] at hinr
    constructor
    · rw [← hinl]
      simp [A, v, dotProduct, Matrix.mulVec]
      ring
    · rw [← hinr]
      simp [A, v, dotProduct, Matrix.mulVec]
      ring
  have hderiv : ∀ (z : ℝ → Fin 1 → ℂ) (t : ℝ),
      HasDerivAt z (complexQdeField A v (z t)) t ↔
        HasDerivAt (fun s ↦ splitComplexVec (z s))
          (qdeField (splitComplexA A) (splitComplexV v) (splitComplexVec (z t))) t :=
    fun z t ↦ hasDerivAt_complexQde_iff_realQde hA v
  refine ⟨hA, hsplitSymm, heq, hderiv, ?_⟩
  intro z₀
  have hz₀ : HasDerivAt z₀ (complexQdeField A v (z₀ 0)) 0 := by
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    dsimp
    have h1 : HasDerivAt (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ)) ((1 : ℝ) : ℂ) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) Complex.ofRealCLM.hasFDerivAt
        ((hasDerivAt_id (0 : ℝ)).const_add 1)
    have h2_re : HasDerivAt (fun t : ℝ ↦ 2 * t) (2 * 1) 0 :=
      (hasDerivAt_id (0 : ℝ)).const_mul 2
    rw [mul_one] at h2_re
    have h2 : HasDerivAt (fun t : ℝ ↦ ((2 * t : ℝ) : ℂ) * Complex.I) (((2 : ℝ) : ℂ) * Complex.I)
        0 :=
      (HasFDerivAt.comp_hasDerivAt (0 : ℝ) Complex.ofRealCLM.hasFDerivAt h2_re).mul_const
        Complex.I
    have hsum := h1.fun_add h2
    have hrhs : complexQdeField A v (z₀ 0) 0 = ((1 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I := by
      simp [z₀, A, v, dotProduct, Matrix.mulVec]
      ring
    rwa [hrhs]
  exact ⟨hz₀, (hderiv z₀ 0).mp hz₀⟩

end Witness

end Papers.arxiv_2206_03728
