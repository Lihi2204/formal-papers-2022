module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Graeme W. Milton, Mihai Putinar, "A theory
   of composites perspective on matrix valued Stieltjes functions", arXiv:2206.02926,
   https://arxiv.org/abs/2206.02926, DOI: https://doi.org/10.1016/j.exmath.2022.12.005. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Field.Lemmas

/-!
# The Matrix-Valued Rational Stieltjes Class `𝒢`

Formalizes the first half of Section 3 of Milton and Putinar (`arXiv:2206.02926`), defining the
class `𝒢` of `M_n(ℂ)`-valued rational functions of the form

`f(z) = A z + B - ∑_{j=1}^d C_j / (z + λ_j)`,

where `λ_j > 0` are distinct positive real numbers, `A, B, C_j ≥ 0` are positive semidefinite
matrices, and `f(0) = B - ∑_{j=1}^d C_j / λ_j ≥ 0`.

## Main declarations

* `Papers.«arxiv-2206.02926».hermIm`: Hermitian imaginary part `(1 / (2 i)) (M - Mᴴ)` of a complex
  matrix.
* `Papers.«arxiv-2206.02926».posSemidef_conjTranspose_mul_mul` and
  `Papers.«arxiv-2206.02926».posSemidef_mul_mul_conjTranspose`: congruence invariance of
  `Matrix.PosSemidef`.
* `Papers.«arxiv-2206.02926».ClassGRep`: explicit partial-fraction representation of a matrix-valued
  rational function in `𝒢` (`eq. (3.1)`).
* `Papers.«arxiv-2206.02926».ClassGRep.hasDerivAt_eval_zero` and
  `Papers.«arxiv-2206.02926».ClassGRep.deriv_eval_zero`: analytic identification of `derivZero`
  with the complex derivative `f'(0)`.
* `Papers.«arxiv-2206.02926».IsInClassG`: membership predicate for `𝒢` on `ℂ → Matrix n n ℂ`.
* `Papers.«arxiv-2206.02926».ClassGRep.nevanlinna`: the Nevanlinna property
  `Im f(z) · Im(z) ≥ 0` off the poles.
* `Papers.«arxiv-2206.02926».ClassGRep.posSemidef_of_nonneg`: operator nonnegativity `f(x) ≥ 0` on
  the positive semi-axis `x ≥ 0`.
* `Papers.«arxiv-2206.02926».ClassGRep.partialMcMillanDegree`: the partial McMillan degree
  `δ(f) = ∑_{j=1}^d rank C_j`.
* `Papers.«arxiv-2206.02926».ClassGRep.reflect`,
  `Papers.«arxiv-2206.02926».ClassGRep.reflect_tendsto_div_cocompact`,
  `Papers.«arxiv-2206.02926».ClassGRep.reflect_tendsto_div_atTop`,
  `Papers.«arxiv-2206.02926».isInClassG_reflect`,
  and `Papers.«arxiv-2206.02926».isInClassG_reflect_exists`:
  Lemma 3.1 (reflection invariance `f ↦ z f(1/z)` and asymptotic limit `lim_{z → ∞} g(z)/z = f(0)`).
* `Papers.«arxiv-2206.02926».ClassGRep.translate` and
  `Papers.«arxiv-2206.02926».isInClassG_translate`: Lemma 3.2 (translation invariance).
* `Papers.«arxiv-2206.02926».nevanlinna_not_implies_isInClassG_witness`:
  non-redundancy of `f(0) ≥ 0` via the constant function `z ↦ -1`.

## Source correspondence

* `RationalFunction11.tex`, Section 3 (equation `\eqref{def}`, Lemma 3.1 / `\eqref{flip}`,
  Lemma 3.2, partial McMillan degree `δ(f)`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_02926

open Complex Matrix
open scoped ComplexOrder

/-! ### Hermitian Imaginary Part and Operator Ordering Helpers -/

/-- The Hermitian imaginary part `(1 / (2 i)) • (M - Mᴴ)` of a complex matrix `M`, satisfying
`M - Mᴴ = (2 * I) • hermIm M` and `hermIm (z • P) = z.im • P` for Hermitian `P`. -/
noncomputable def hermIm {n : Type*} (M : Matrix n n ℂ) : Matrix n n ℂ :=
  ((2 * I)⁻¹) • (M - Mᴴ)

theorem hermIm_def {n : Type*} (M : Matrix n n ℂ) :
    hermIm M = ((2 * I)⁻¹) • (M - Mᴴ) :=
  rfl

@[simp]
theorem hermIm_add {n : Type*} (M N : Matrix n n ℂ) :
    hermIm (M + N) = hermIm M + hermIm N := by
  simp only [hermIm, conjTranspose_add]
  rw [add_sub_add_comm, smul_add]

@[simp]
theorem hermIm_sub {n : Type*} (M N : Matrix n n ℂ) :
    hermIm (M - N) = hermIm M - hermIm N := by
  simp only [hermIm, conjTranspose_sub]
  rw [sub_sub_sub_comm, smul_sub]

@[simp]
theorem hermIm_neg {n : Type*} (M : Matrix n n ℂ) :
    hermIm (-M) = -hermIm M := by
  simp only [hermIm, conjTranspose_neg]
  rw [← neg_sub', smul_neg]

@[simp]
theorem hermIm_sum {ι n : Type*} (s : Finset ι) (f : ι → Matrix n n ℂ) :
    hermIm (∑ i ∈ s, f i) = ∑ i ∈ s, hermIm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hermIm]
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- The Hermitian imaginary part of a Hermitian matrix is zero. -/
theorem hermIm_eq_zero_of_isHermitian {n : Type*} {P : Matrix n n ℂ} (hP : P.IsHermitian) :
    hermIm P = 0 := by
  rw [hermIm, hP, sub_self, smul_zero]

/-- For a Hermitian matrix `P` and complex scalar `z`, `hermIm (z • P) = z.im • P`. -/
theorem hermIm_smul_of_isHermitian {n : Type*} {P : Matrix n n ℂ} (hP : P.IsHermitian) (z : ℂ) :
    hermIm (z • P) = (z.im : ℂ) • P := by
  have hsub : z - star z = 2 * I * (z.im : ℂ) := by
    apply Complex.ext
    · simp
    · simp; ring
  rw [hermIm, conjTranspose_smul, hP, ← sub_smul, hsub, smul_smul,
    inv_mul_cancel_left₀ (by simp : (2 : ℂ) * I ≠ 0)]

/-- A Hermitian matrix `H` is positive semidefinite if `0 ≤ star x ⬝ᵥ (H *ᵥ x)` for all vectors
`x : n → ℂ` (bridging to Mathlib's `Finsupp`-based `Matrix.PosSemidef`). -/
theorem posSemidef_of_isHermitian_of_forall_dotProduct {n : Type*} [Fintype n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (hquad : ∀ x : n → ℂ, 0 ≤ star x ⬝ᵥ (H *ᵥ x)) : H.PosSemidef := by
  refine ⟨hH, fun x => ?_⟩
  have h := hquad (fun i => x i)
  simpa [dotProduct, Matrix.mulVec, Finsupp.sum_fintype, Finset.mul_sum, mul_assoc] using h

/-- Conversely, for `H.PosSemidef` and any vector `x : n → ℂ`, `0 ≤ star x ⬝ᵥ (H *ᵥ x)`. -/
theorem posSemidef_dotProduct_mulVec_nonneg {n : Type*} [Fintype n]
    {H : Matrix n n ℂ} (hH : H.PosSemidef) (x : n → ℂ) :
    0 ≤ star x ⬝ᵥ (H *ᵥ x) := by
  classical
  have h := hH.2 (Finsupp.equivFunOnFinite.symm x)
  simpa [dotProduct, Matrix.mulVec, Finsupp.sum_fintype, Finset.mul_sum, mul_assoc] using h

/-- Positive semidefinite matrices are closed under scaling by nonnegative real numbers cast to
`ℂ`. -/
theorem posSemidef_smul_real {n : Type*} {H : Matrix n n ℂ} (hH : H.PosSemidef)
    {r : ℝ} (hr : 0 ≤ r) : ((r : ℂ) • H).PosSemidef := by
  change (r • H).PosSemidef
  exact hH.smul hr

/-- Positive semidefinite matrices are closed under conjugation `Xᴴ * H * X`. -/
theorem posSemidef_conjTranspose_mul_mul {m n : Type*} [Finite m] [Fintype n]
    {H : Matrix n n ℂ} (hH : H.PosSemidef) (X : Matrix n m ℂ) :
    (Xᴴ * H * X).PosSemidef := by
  let := Fintype.ofFinite m
  have hherm : (Xᴴ * H * X).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hH.1, Matrix.mul_assoc]
  refine posSemidef_of_isHermitian_of_forall_dotProduct hherm fun v => ?_
  have hvec : (Xᴴ * H * X) *ᵥ v = Xᴴ *ᵥ (H *ᵥ (X *ᵥ v)) := by
    simp [Matrix.mul_assoc, Matrix.mulVec_mulVec]
  rw [hvec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
  exact posSemidef_dotProduct_mulVec_nonneg hH (X *ᵥ v)

/-- Positive semidefinite matrices are closed under `X * H * Xᴴ`. -/
theorem posSemidef_mul_mul_conjTranspose {m n : Type*} [Finite m] [Fintype n]
    {H : Matrix n n ℂ} (hH : H.PosSemidef) (X : Matrix m n ℂ) :
    (X * H * Xᴴ).PosSemidef := by
  simpa using posSemidef_conjTranspose_mul_mul hH Xᴴ

/-- Rank of a scalar multiple `c • M` by a nonzero scalar `c` equals `rank M`. -/
theorem rank_smul_of_ne_zero {m n : Type*} [Finite m] [Fintype n]
    {c : ℂ} (hc : c ≠ 0) (M : Matrix m n ℂ) :
    (c • M).rank = M.rank := by
  let := Fintype.ofFinite m
  classical
  apply le_antisymm
  · have h : c • M = (c • (1 : Matrix m m ℂ)) * M := by
      rw [Matrix.smul_mul, Matrix.one_mul]
    rw [h]
    exact Matrix.rank_mul_le_right _ _
  · have h : M = (c⁻¹ • (1 : Matrix m m ℂ)) * (c • M) := by
      rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hc, one_smul]
    conv_lhs => rw [h]
    exact Matrix.rank_mul_le_right _ _

/-! ### Representation and Basic Properties of Class `𝒢` -/

/-- A partial-fraction representation of an `M_n(ℂ)`-valued rational function in class `𝒢`
(`RationalFunction11.tex`, eq. `\eqref{def}`):
`f(z) = A z + B - ∑_{j=1}^d C_j / (z + λ_j)`,
where `λ_j > 0` are pairwise distinct, `A, B, C_j ≥ 0`, and `f(0) = B - ∑_j C_j / λ_j ≥ 0`. -/
structure ClassGRep (n : Type*) [Fintype n] (d : ℕ) where
  /-- Linear growth coefficient `A ≥ 0` (residue at infinity). -/
  A : Matrix n n ℂ
  /-- Constant matrix term `B ≥ 0`. -/
  B : Matrix n n ℂ
  /-- Pole locations `-λ_j` with `λ_j > 0`. -/
  lam : Fin d → ℝ
  /-- Positive semidefinite residue weights `C_j ≥ 0`. -/
  C : Fin d → Matrix n n ℂ
  /-- Positivity of pole parameters `λ_j > 0`. -/
  lam_pos : ∀ j, 0 < lam j
  /-- Distinctness of pole parameters `λ_j`. -/
  lam_injective : Function.Injective lam
  /-- Nonnegativity `A ≥ 0`. -/
  A_posSemidef : A.PosSemidef
  /-- Nonnegativity `B ≥ 0`. -/
  B_posSemidef : B.PosSemidef
  /-- Nonnegativity `C_j ≥ 0` for each `j`. -/
  C_posSemidef : ∀ j, (C j).PosSemidef
  /-- Nonnegativity at the origin: `f(0) = B - ∑_j C_j / λ_j ≥ 0`. -/
  at_zero_posSemidef : (B - ∑ j, ((lam j : ℂ)⁻¹) • C j).PosSemidef

namespace ClassGRep

variable {n : Type*} [Fintype n] {d : ℕ} (rep : ClassGRep n d)

/-- Evaluation of a class-`𝒢` representation at `z ∈ ℂ`:
`f(z) = z • A + B - ∑_j (z + λ_j)⁻¹ • C_j`. -/
noncomputable def eval (z : ℂ) : Matrix n n ℂ :=
  z • rep.A + rep.B - ∑ j, ((z + (rep.lam j : ℂ))⁻¹) • rep.C j

theorem eval_def (z : ℂ) :
    rep.eval z = z • rep.A + rep.B - ∑ j, ((z + (rep.lam j : ℂ))⁻¹) • rep.C j :=
  rfl

/-- Value of `rep.eval` at `z = 0`. -/
theorem eval_zero : rep.eval 0 = rep.B - ∑ j, ((rep.lam j : ℂ)⁻¹) • rep.C j := by
  simp [eval]

/-- First derivative at `z = 0`: `f'(0) = A + ∑_j λ_j⁻² • C_j`. -/
noncomputable def derivZero : Matrix n n ℂ :=
  rep.A + ∑ j, (((rep.lam j : ℂ) ^ 2)⁻¹) • rep.C j

theorem derivZero_def :
    rep.derivZero = rep.A + ∑ j, (((rep.lam j : ℂ) ^ 2)⁻¹) • rep.C j :=
  rfl

theorem derivZero_posSemidef : rep.derivZero.PosSemidef := by
  refine rep.A_posSemidef.add (Matrix.posSemidef_sum _ fun j _ => ?_)
  have hsq : 0 ≤ ((rep.lam j) ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
  have h := posSemidef_smul_real (rep.C_posSemidef j) hsq
  simpa only [Complex.ofReal_inv, Complex.ofReal_pow] using h

/-- Entrywise complex derivative of `rep.eval` at `z = 0` equals `rep.derivZero`. -/
theorem hasDerivAt_eval_zero (u v : n) :
    HasDerivAt (fun z : ℂ => rep.eval z u v) (rep.derivZero u v) 0 := by
  have hfun : (fun z : ℂ => rep.eval z u v) =
      fun z => (z * rep.A u v + rep.B u v) -
        ∑ j : Fin d, (z + (rep.lam j : ℂ))⁻¹ * rep.C j u v := by
    ext z
    simp [eval_def, Matrix.sum_apply]
  rw [hfun]
  have hlin : HasDerivAt (fun z : ℂ => z * rep.A u v + rep.B u v) (rep.A u v) 0 := by
    have h := ((hasDerivAt_id' (0 : ℂ)).mul_const (rep.A u v)).add_const (rep.B u v)
    simpa only [one_mul] using h
  have hterm : ∀ j : Fin d,
      HasDerivAt (fun z : ℂ => (z + (rep.lam j : ℂ))⁻¹ * rep.C j u v)
        (-(((rep.lam j : ℂ) ^ 2)⁻¹ * rep.C j u v)) 0 := by
    intro j
    have hl : (0 : ℂ) + (rep.lam j : ℂ) ≠ 0 := by
      simpa using Complex.ofReal_ne_zero.mpr (rep.lam_pos j).ne'
    have hinv := ((hasDerivAt_id' (0 : ℂ)).add_const (rep.lam j : ℂ)).inv hl
    have hmul := hinv.mul_const (rep.C j u v)
    convert hmul using 1
    simp only [zero_add, div_eq_mul_inv, neg_mul, one_mul]
  have hsum : HasDerivAt (fun z : ℂ => ∑ j : Fin d, (z + (rep.lam j : ℂ))⁻¹ * rep.C j u v)
      (∑ j : Fin d, -(((rep.lam j : ℂ) ^ 2)⁻¹ * rep.C j u v)) 0 :=
    HasDerivAt.fun_sum fun j _ => hterm j
  convert hlin.sub hsum using 1
  simp only [derivZero_def, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_neg_distrib, sub_neg_eq_add]

/-- The complex derivative `deriv (fun z => rep.eval z u v) 0` equals `rep.derivZero u v`. -/
theorem deriv_eval_zero (u v : n) :
    deriv (fun z : ℂ => rep.eval z u v) 0 = rep.derivZero u v :=
  (rep.hasDerivAt_eval_zero u v).deriv

/-- Set of finite poles `{-λ_1, ..., -λ_d}` of `rep`. -/
def poleSet : Set ℂ :=
  Set.range fun j => -(rep.lam j : ℂ)

/-- Any point `z` with `z.im ≠ 0` avoids `poleSet`. -/
theorem not_mem_poleSet_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) : z ∉ rep.poleSet := by
  rintro ⟨j, rfl⟩
  simp at hz

/-- Any real `x ≥ 0` avoids `poleSet`. -/
theorem not_mem_poleSet_of_nonneg {x : ℝ} (hx : 0 ≤ x) : (x : ℂ) ∉ rep.poleSet := by
  rintro ⟨j, hj⟩
  have hre := congrArg Complex.re hj
  simp at hre
  linarith [rep.lam_pos j]

/-- Symmetry with respect to conjugation: `(f(conj z))ᴴ = f(z)`. -/
theorem conjTranspose_eval_conj (z : ℂ) : (rep.eval (star z))ᴴ = rep.eval z := by
  simp only [eval, conjTranspose_sub, conjTranspose_add, conjTranspose_smul, conjTranspose_sum,
    star_star]
  rw [rep.A_posSemidef.isHermitian, rep.B_posSemidef.isHermitian]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(rep.C_posSemidef j).isHermitian]
  congr 1
  simp

/-- The Hermitian imaginary part of `f(z)` is
`Im f(z) = Im(z) • (A + ∑_j |z + λ_j|⁻² • C_j)`. -/
theorem hermIm_eval (z : ℂ) :
    hermIm (rep.eval z) =
      (z.im : ℂ) •
        (rep.A + ∑ j, (((Complex.normSq (z + (rep.lam j : ℂ)))⁻¹ : ℝ) : ℂ) • rep.C j) := by
  rw [eval, hermIm_sub, hermIm_add, hermIm_smul_of_isHermitian rep.A_posSemidef.isHermitian z,
    hermIm_eq_zero_of_isHermitian rep.B_posSemidef.isHermitian, add_zero, hermIm_sum]
  rw [smul_add, Finset.smul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hermIm_smul_of_isHermitian (rep.C_posSemidef j).isHermitian, ← neg_smul, smul_smul]
  congr 1
  have him : ((z + (rep.lam j : ℂ))⁻¹).im =
      -(z + (rep.lam j : ℂ)).im / Complex.normSq (z + (rep.lam j : ℂ)) :=
    Complex.inv_im _
  simp only [add_im, ofReal_im, add_zero] at him
  rw [him, ofReal_div, ofReal_neg, ofReal_inv]
  ring

/-- Nevanlinna property (Section 3, line 650): `Im f(z) · Im(z) ≥ 0` for every `z ∈ ℂ`
(and in particular away from the poles `{-λ_1, ..., -λ_d}`). -/
theorem nevanlinna (z : ℂ) : ((z.im : ℂ) • hermIm (rep.eval z)).PosSemidef := by
  rw [rep.hermIm_eval, smul_smul, ← Complex.ofReal_mul]
  refine posSemidef_smul_real (rep.A_posSemidef.add (Matrix.posSemidef_sum _ fun j _ => ?_))
    (mul_self_nonneg z.im)
  exact posSemidef_smul_real (rep.C_posSemidef j) (inv_nonneg.mpr (Complex.normSq_nonneg _))

/-- Positivity on the positive semi-axis (Section 3, line 652): `f(x) ≥ 0` for all `x ≥ 0`. -/
theorem posSemidef_of_nonneg {x : ℝ} (hx : 0 ≤ x) : (rep.eval x).PosSemidef := by
  have heq : rep.eval x =
      (x : ℂ) • rep.A + (rep.B - ∑ j, ((rep.lam j : ℂ)⁻¹) • rep.C j) +
        ∑ j, (((x / (rep.lam j * (x + rep.lam j)) : ℝ)) : ℂ) • rep.C j := by
    rw [eval, add_sub_assoc, add_assoc]
    congr 1
    have hsum : ∑ j, -(((x : ℂ) + (rep.lam j : ℂ))⁻¹ • rep.C j) =
        -(∑ j, ((rep.lam j : ℂ)⁻¹) • rep.C j) +
          ∑ j, (((x / (rep.lam j * (x + rep.lam j)) : ℝ)) : ℂ) • rep.C j := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsc : (-((x : ℂ) + (rep.lam j : ℂ))⁻¹) • rep.C j =
          (-((rep.lam j : ℂ)⁻¹) + (((x / (rep.lam j * (x + rep.lam j)) : ℝ)) : ℂ)) • rep.C j := by
        refine congrArg (· • rep.C j) ?_
        have hl : (rep.lam j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (rep.lam_pos j).ne'
        have hxl : (x : ℂ) + (rep.lam j : ℂ) ≠ 0 := by
          rw [← Complex.ofReal_add]
          exact Complex.ofReal_ne_zero.mpr (by linarith [rep.lam_pos j])
        have hprod : (rep.lam j : ℂ) * ((x : ℂ) + (rep.lam j : ℂ)) ≠ 0 := mul_ne_zero hl hxl
        push_cast
        refine mul_right_cancel₀ hprod ?_
        calc (-((x : ℂ) + (rep.lam j : ℂ))⁻¹) * ((rep.lam j : ℂ) * ((x : ℂ) + (rep.lam j : ℂ)))
            = -(((x : ℂ) + (rep.lam j : ℂ))⁻¹ * ((x : ℂ) + (rep.lam j : ℂ))) * (rep.lam j : ℂ) := by
                ring
          _ = -(1 * (rep.lam j : ℂ)) := by rw [inv_mul_cancel₀ hxl]; ring
          _ = -(1 * ((x : ℂ) + (rep.lam j : ℂ))) + (x : ℂ) := by ring
          _ = -(((rep.lam j : ℂ)⁻¹ * (rep.lam j : ℂ)) * ((x : ℂ) + (rep.lam j : ℂ))) +
                (x : ℂ) / ((rep.lam j : ℂ) * ((x : ℂ) + (rep.lam j : ℂ))) *
                  ((rep.lam j : ℂ) * ((x : ℂ) + (rep.lam j : ℂ))) := by
                rw [inv_mul_cancel₀ hl, div_mul_cancel₀ _ hprod]
          _ = (-((rep.lam j : ℂ)⁻¹) +
                (x : ℂ) / ((rep.lam j : ℂ) * ((x : ℂ) + (rep.lam j : ℂ)))) *
                  ((rep.lam j : ℂ) * ((x : ℂ) + (rep.lam j : ℂ))) := by ring
      simpa [neg_smul, add_smul] using hsc
    simp only [sub_eq_add_neg]
    rw [add_assoc rep.B, ← Finset.sum_neg_distrib, hsum]
  rw [heq]
  refine ((posSemidef_smul_real rep.A_posSemidef hx).add rep.at_zero_posSemidef).add
    (Matrix.posSemidef_sum _ fun j _ => ?_)
  refine posSemidef_smul_real (rep.C_posSemidef j)
    (div_nonneg hx (mul_nonneg (rep.lam_pos j).le ?_))
  linarith [rep.lam_pos j]

/-- Partial McMillan degree `δ(f) = ∑_{j=1}^d rank C_j` (Section 3, line 730). -/
noncomputable def partialMcMillanDegree : ℕ :=
  ∑ j, (rep.C j).rank

theorem partialMcMillanDegree_def :
    rep.partialMcMillanDegree = ∑ j, (rep.C j).rank :=
  rfl

/-- Full McMillan degree `rank A + δ(f)` (Section 3, line 731). -/
noncomputable def mcMillanDegree : ℕ :=
  rep.A.rank + rep.partialMcMillanDegree

theorem mcMillanDegree_def :
    rep.mcMillanDegree = rep.A.rank + rep.partialMcMillanDegree :=
  rfl

private theorem reflect_coeff_cancel (j : Fin d) :
    ((((rep.lam j)⁻¹ : ℝ) : ℂ)⁻¹) * (((rep.lam j : ℂ) ^ 3)⁻¹) = ((rep.lam j : ℂ) ^ 2)⁻¹ := by
  have hl : (rep.lam j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (rep.lam_pos j).ne'
  rw [Complex.ofReal_inv, inv_inv]
  field_simp [hl]

private theorem reflect_scalar_id {z lam : ℂ} (hz : z ≠ 0) (hl : lam ≠ 0)
    (h1 : z⁻¹ + lam ≠ 0) :
    z * (z⁻¹ + lam)⁻¹ = z * lam⁻¹ - (lam ^ 2)⁻¹ + (z + lam⁻¹)⁻¹ * (lam ^ 3)⁻¹ := by
  have h1' : (z⁻¹ + lam) * z = 1 + z * lam := by
    rw [add_mul, inv_mul_cancel₀ hz]
    ring
  have h2' : (z + lam⁻¹) * lam = 1 + z * lam := by
    rw [add_mul, inv_mul_cancel₀ hl]
    ring
  have h12 : 1 + z * lam ≠ 0 := by
    rw [← h1']
    exact mul_ne_zero h1 hz
  have hinv1 : (z⁻¹ + lam)⁻¹ = z * (1 + z * lam)⁻¹ := by
    apply inv_eq_of_mul_eq_one_right
    calc (z⁻¹ + lam) * (z * (1 + z * lam)⁻¹)
        = ((z⁻¹ + lam) * z) * (1 + z * lam)⁻¹ := by ring
      _ = (1 + z * lam) * (1 + z * lam)⁻¹ := by rw [h1']
      _ = 1 := mul_inv_cancel₀ h12
  have hinv2 : (z + lam⁻¹)⁻¹ = lam * (1 + z * lam)⁻¹ := by
    apply inv_eq_of_mul_eq_one_right
    calc (z + lam⁻¹) * (lam * (1 + z * lam)⁻¹)
        = ((z + lam⁻¹) * lam) * (1 + z * lam)⁻¹ := by ring
      _ = (1 + z * lam) * (1 + z * lam)⁻¹ := by rw [h2']
      _ = 1 := mul_inv_cancel₀ h12
  rw [hinv1, hinv2]
  have hpow : lam ^ 3 ≠ 0 := pow_ne_zero 3 hl
  refine mul_right_cancel₀ (mul_ne_zero h12 hpow) ?_
  calc z * (z * (1 + z * lam)⁻¹) * ((1 + z * lam) * lam ^ 3)
      = z ^ 2 * lam ^ 3 * ((1 + z * lam)⁻¹ * (1 + z * lam)) := by ring
    _ = z ^ 2 * lam ^ 3 := by rw [inv_mul_cancel₀ h12, mul_one]
    _ = (z * lam⁻¹ - (lam ^ 2)⁻¹) * ((1 + z * lam) * lam ^ 3) +
          lam * ((1 + z * lam)⁻¹ * (1 + z * lam)) * ((lam ^ 3)⁻¹ * lam ^ 3) := by
          rw [inv_mul_cancel₀ h12, inv_mul_cancel₀ hpow]
          field_simp [hl]
          ring
    _ = (z * lam⁻¹ - (lam ^ 2)⁻¹ + lam * (1 + z * lam)⁻¹ * (lam ^ 3)⁻¹) *
          ((1 + z * lam) * lam ^ 3) := by ring

/-- Reflection transform `R f(z) = z f(1/z)` on representations (`Lemma 3.1`, eq. `\eqref{flip}`):
`g(z) = [B - ∑_j C_j / λ_j] z + [A + ∑_j C_j / λ_j²] - ∑_j (C_j / λ_j³) / (z + 1/λ_j)`. -/
noncomputable def reflect : ClassGRep n d where
  A := rep.B - ∑ j, ((rep.lam j : ℂ)⁻¹) • rep.C j
  B := rep.A + ∑ j, (((rep.lam j : ℂ) ^ 2)⁻¹) • rep.C j
  lam := fun j => (rep.lam j)⁻¹
  C := fun j => (((rep.lam j : ℂ) ^ 3)⁻¹) • rep.C j
  lam_pos := fun j => inv_pos.mpr (rep.lam_pos j)
  lam_injective := fun _ _ hij => rep.lam_injective (inv_inj.mp hij)
  A_posSemidef := rep.at_zero_posSemidef
  B_posSemidef := derivZero_posSemidef rep
  C_posSemidef := fun j => by
    have h := posSemidef_smul_real (rep.C_posSemidef j)
      (inv_nonneg.mpr (pow_nonneg (rep.lam_pos j).le 3))
    simpa only [Complex.ofReal_inv, Complex.ofReal_pow] using h
  at_zero_posSemidef := by
    suffices hsum : ∑ j, (((((rep.lam j)⁻¹ : ℝ) : ℂ)⁻¹) • ((((rep.lam j : ℂ) ^ 3)⁻¹) • rep.C j)) =
        ∑ j, (((rep.lam j : ℂ) ^ 2)⁻¹) • rep.C j by
      rw [hsum, add_sub_cancel_right]
      exact rep.A_posSemidef
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, rep.reflect_coeff_cancel j]

/-- Equation `\eqref{flip}`: for `z ≠ 0` and `z ≠ -1/λ_j`,
`(reflect rep).eval z = z • rep.eval z⁻¹`. -/
theorem reflect_eval_eq {z : ℂ} (hz : z ≠ 0) (hpole : ∀ j, z + ((rep.lam j : ℂ)⁻¹) ≠ 0) :
    rep.reflect.eval z = z • rep.eval z⁻¹ := by
  simp only [reflect, eval, smul_add, smul_sub, smul_smul, Finset.smul_sum]
  rw [mul_inv_cancel₀ hz, one_smul]
  have hsum_eq :
      ∑ j, (z * (z⁻¹ + (rep.lam j : ℂ))⁻¹) • rep.C j =
        ∑ j, (z * (rep.lam j : ℂ)⁻¹) • rep.C j -
          ∑ j, ((rep.lam j : ℂ) ^ 2)⁻¹ • rep.C j +
          ∑ j, ((z + (((rep.lam j)⁻¹ : ℝ) : ℂ))⁻¹ * ((rep.lam j : ℂ) ^ 3)⁻¹) • rep.C j := by
    simp only [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← neg_smul, ← add_smul, ← add_smul]
    congr 1
    have hl : (rep.lam j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (rep.lam_pos j).ne'
    have h1 : z⁻¹ + (rep.lam j : ℂ) ≠ 0 := by
      intro h0
      apply hpole j
      have : z * (z⁻¹ + (rep.lam j : ℂ)) = 0 := by rw [h0, mul_zero]
      rw [mul_add, mul_inv_cancel₀ hz] at this
      calc z + (rep.lam j : ℂ)⁻¹ = (1 + z * (rep.lam j : ℂ)) * (rep.lam j : ℂ)⁻¹ := by
            field_simp [hl]
            ring
        _ = 0 := by rw [this, zero_mul]
    rw [Complex.ofReal_inv]
    exact reflect_scalar_id hz hl h1
  rw [hsum_eq]
  simp only [sub_eq_add_neg]
  abel

/-- Value of the reflected function at `z = 0` equals `A`, so `(R f)(0) = 0` when `A = 0`
(Section 3, line 669). -/
theorem reflect_eval_zero : rep.reflect.eval 0 = rep.A := by
  rw [eval_zero]
  simp only [reflect]
  suffices hsum : ∑ j, (((((rep.lam j)⁻¹ : ℝ) : ℂ)⁻¹) • ((((rep.lam j : ℂ) ^ 3)⁻¹) • rep.C j)) =
      ∑ j, (((rep.lam j : ℂ) ^ 2)⁻¹) • rep.C j by
    rw [hsum, add_sub_cancel_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, rep.reflect_coeff_cancel j]

/-- Asymptotic limit of the reflected function along `cocompact ℂ`:
`lim_{z → ∞} g(z) / z = f(0)` (`RationalFunction11.tex`, Section 3). -/
theorem reflect_tendsto_div_cocompact (u v : n) :
    Filter.Tendsto (fun z : ℂ => (z⁻¹ • rep.reflect.eval z) u v)
      (Filter.cocompact ℂ) (nhds (rep.eval 0 u v)) := by
  have hinv : Filter.Tendsto (fun z : ℂ => z⁻¹) (Filter.cocompact ℂ) (nhds 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact Filter.tendsto_inv₀_cobounded
  have hne : ∀ᶠ z : ℂ in Filter.cocompact ℂ, z ≠ 0 :=
    Filter.mem_cocompact.mpr ⟨{0}, isCompact_singleton, fun _ hz => hz⟩
  have hlim : Filter.Tendsto
      (fun z : ℂ => rep.eval 0 u v + z⁻¹ * rep.derivZero u v -
        ∑ j : Fin d,
          z⁻¹ * ((z + (((rep.lam j)⁻¹ : ℝ) : ℂ))⁻¹ *
            ((((rep.lam j : ℂ) ^ 3)⁻¹) * rep.C j u v)))
      (Filter.cocompact ℂ) (nhds (rep.eval 0 u v)) := by
    have h1 : Filter.Tendsto (fun z : ℂ => rep.eval 0 u v + z⁻¹ * rep.derivZero u v)
        (Filter.cocompact ℂ) (nhds (rep.eval 0 u v + 0 * rep.derivZero u v)) :=
      tendsto_const_nhds.add (hinv.mul tendsto_const_nhds)
    have hsum : ∀ s : Finset (Fin d),
        Filter.Tendsto
          (fun z : ℂ => ∑ j ∈ s,
            z⁻¹ * ((z + (((rep.lam j)⁻¹ : ℝ) : ℂ))⁻¹ *
              ((((rep.lam j : ℂ) ^ 3)⁻¹) * rep.C j u v)))
          (Filter.cocompact ℂ) (nhds 0) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
        simp only [Finset.sum_insert hj]
        have hshift : Filter.Tendsto (fun z : ℂ => z + (((rep.lam j)⁻¹ : ℝ) : ℂ))
            (Filter.cocompact ℂ) (Filter.cocompact ℂ) :=
          (Homeomorph.addRight (((rep.lam j)⁻¹ : ℝ) : ℂ)).isClosedEmbedding.tendsto_cocompact
        have hterm : Filter.Tendsto
            (fun z : ℂ => z⁻¹ * ((z + (((rep.lam j)⁻¹ : ℝ) : ℂ))⁻¹ *
              ((((rep.lam j : ℂ) ^ 3)⁻¹) * rep.C j u v)))
            (Filter.cocompact ℂ) (nhds 0) := by
          simpa using hinv.mul ((hinv.comp hshift).mul tendsto_const_nhds)
        simpa using hterm.add ih
    simpa using h1.sub (hsum Finset.univ)
  refine hlim.congr' ?_
  filter_upwards [hne] with z hz
  rw [eval_zero]
  simp only [eval_def, derivZero_def, reflect, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.add_apply, Matrix.sum_apply, smul_eq_mul]
  conv_rhs => rw [mul_sub, mul_add, ← mul_assoc, inv_mul_cancel₀ hz, one_mul, Finset.mul_sum]

/-- Asymptotic limit of the reflected function along real `x → +∞`:
`lim_{x → +∞} g(x) / x = f(0)`. -/
theorem reflect_tendsto_div_atTop (u v : n) :
    Filter.Tendsto (fun x : ℝ => (((x : ℂ)⁻¹ • rep.reflect.eval (x : ℂ)) u v))
      Filter.atTop (nhds (rep.eval 0 u v)) := by
  have hcoe : Filter.Tendsto (fun x : ℝ => (x : ℂ)) Filter.atTop (Filter.cocompact ℂ) := by
    have h1 : Filter.Tendsto (fun x : ℝ => x) Filter.atTop (Filter.cocompact ℝ) :=
      Filter.tendsto_id.mono_right atTop_le_cocompact
    exact Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact.comp h1
  exact (rep.reflect_tendsto_div_cocompact u v).comp hcoe

/-- Reflection preserves the partial McMillan degree `δ(R f) = δ(f)` (Section 3, line 750). -/
theorem partialMcMillanDegree_reflect :
    rep.reflect.partialMcMillanDegree = rep.partialMcMillanDegree := by
  refine Finset.sum_congr rfl fun j _ => ?_
  have hl : (((rep.lam j : ℂ) ^ 3)⁻¹) ≠ 0 :=
    inv_ne_zero (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr (rep.lam_pos j).ne'))
  exact rank_smul_of_ne_zero hl (rep.C j)

/-- Translation transform `T_S f(z) = f(z) + A₁ z + B₁` (`Lemma 3.2`, lines 672–674), where
`A₁ ≥ 0` and `B₁ = B₁ᴴ ≥ -f(0)` (`(B₁ + f(0)).PosSemidef`). -/
noncomputable def translate {A₁ B₁ : Matrix n n ℂ}
    (hA₁ : A₁.PosSemidef) (hB₁ : (B₁ + rep.eval 0).PosSemidef) : ClassGRep n d where
  A := rep.A + A₁
  B := rep.B + B₁
  lam := rep.lam
  C := rep.C
  lam_pos := rep.lam_pos
  lam_injective := rep.lam_injective
  A_posSemidef := rep.A_posSemidef.add hA₁
  B_posSemidef := by
    have hB : rep.B + B₁ = (B₁ + rep.eval 0) + ∑ j, ((rep.lam j : ℂ)⁻¹) • rep.C j := by
      rw [rep.eval_zero]
      abel
    rw [hB]
    refine hB₁.add (Matrix.posSemidef_sum _ fun j _ => ?_)
    have h := posSemidef_smul_real (rep.C_posSemidef j) (inv_nonneg.mpr (rep.lam_pos j).le)
    simpa only [Complex.ofReal_inv] using h
  C_posSemidef := rep.C_posSemidef
  at_zero_posSemidef := by
    have h0 : (rep.B + B₁) - ∑ j, ((rep.lam j : ℂ)⁻¹) • rep.C j = B₁ + rep.eval 0 := by
      rw [rep.eval_zero]
      abel
    rw [h0]
    exact hB₁

theorem translate_eval {A₁ B₁ : Matrix n n ℂ}
    (hA₁ : A₁.PosSemidef) (hB₁ : (B₁ + rep.eval 0).PosSemidef) (z : ℂ) :
    (rep.translate hA₁ hB₁).eval z = rep.eval z + z • A₁ + B₁ := by
  simp only [translate, eval, smul_add]
  abel

theorem partialMcMillanDegree_translate {A₁ B₁ : Matrix n n ℂ}
    (hA₁ : A₁.PosSemidef) (hB₁ : (B₁ + rep.eval 0).PosSemidef) :
    (rep.translate hA₁ hB₁).partialMcMillanDegree = rep.partialMcMillanDegree :=
  rfl

/-- Addition of two representations with a common pole grid `lam` (convex cone structure on `𝒢`,
Section 3, line 654). -/
noncomputable def addSameGrid (rep₁ rep₂ : ClassGRep n d) (hlam : rep₁.lam = rep₂.lam) :
    ClassGRep n d where
  A := rep₁.A + rep₂.A
  B := rep₁.B + rep₂.B
  lam := rep₁.lam
  C := fun j => rep₁.C j + rep₂.C j
  lam_pos := rep₁.lam_pos
  lam_injective := rep₁.lam_injective
  A_posSemidef := rep₁.A_posSemidef.add rep₂.A_posSemidef
  B_posSemidef := rep₁.B_posSemidef.add rep₂.B_posSemidef
  C_posSemidef := fun j => (rep₁.C_posSemidef j).add (rep₂.C_posSemidef j)
  at_zero_posSemidef := by
    have h1 : (rep₁.eval 0).PosSemidef := by
      rw [eval_zero]
      exact rep₁.at_zero_posSemidef
    have h2 : (rep₂.eval 0).PosSemidef := by
      rw [eval_zero]
      exact rep₂.at_zero_posSemidef
    have h0 : (rep₁.B + rep₂.B) - ∑ j, ((rep₁.lam j : ℂ)⁻¹) • (rep₁.C j + rep₂.C j) =
        rep₁.eval 0 + rep₂.eval 0 := by
      simp only [eval_zero, hlam, smul_add, Finset.sum_add_distrib, sub_eq_add_neg]
      abel
    rw [h0]
    exact h1.add h2

/-- Nonnegative scalar multiplication `r • rep` for `r ≥ 0` (convex cone structure on `𝒢`). -/
noncomputable def smulNonneg {r : ℝ} (hr : 0 ≤ r) : ClassGRep n d where
  A := (r : ℂ) • rep.A
  B := (r : ℂ) • rep.B
  lam := rep.lam
  C := fun j => (r : ℂ) • rep.C j
  lam_pos := rep.lam_pos
  lam_injective := rep.lam_injective
  A_posSemidef := posSemidef_smul_real rep.A_posSemidef hr
  B_posSemidef := posSemidef_smul_real rep.B_posSemidef hr
  C_posSemidef := fun j => posSemidef_smul_real (rep.C_posSemidef j) hr
  at_zero_posSemidef := by
    have h1 : (rep.eval 0).PosSemidef := by
      rw [eval_zero]
      exact rep.at_zero_posSemidef
    have h0 : (r : ℂ) • rep.B - ∑ j, ((rep.lam j : ℂ)⁻¹) • ((r : ℂ) • rep.C j) =
        (r : ℂ) • rep.eval 0 := by
      rw [eval_zero, smul_sub, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, smul_smul, mul_comm]
    rw [h0]
    exact posSemidef_smul_real h1 hr

end ClassGRep

/-- An `M_n(ℂ)`-valued function `f : ℂ → Matrix n n ℂ` belongs to the class `𝒢` if it admits a
representation `ClassGRep n d` agreeing with `f` away from its finite poles. -/
def IsInClassG {n : Type*} [Fintype n] (f : ℂ → Matrix n n ℂ) : Prop :=
  ∃ (d : ℕ) (rep : ClassGRep n d), ∀ z ∉ rep.poleSet, f z = rep.eval z

/-- Lemma 3.1 (`RationalFunction11.tex`, lines 661–670): if `f ∈ 𝒢` has representation `rep`,
the reflection `z ↦ if z = 0 then rep.A else z • f(1/z)` belongs to `𝒢` (in particular, when
`rep.A = 0`, `z ↦ z • f(1/z)` belongs to `𝒢` everywhere). -/
theorem isInClassG_reflect {n : Type*} [Fintype n] {f : ℂ → Matrix n n ℂ}
    {d : ℕ} {rep : ClassGRep n d} (hrep : ∀ z ∉ rep.poleSet, f z = rep.eval z) :
    IsInClassG (fun z => if z = 0 then rep.A else z • f z⁻¹) := by
  refine ⟨d, rep.reflect, fun z hz => ?_⟩
  dsimp only
  have hpole : ∀ j, z + ((rep.lam j : ℂ)⁻¹) ≠ 0 := by
    intro j h0
    apply hz
    refine ⟨j, ?_⟩
    dsimp only [ClassGRep.reflect]
    rw [Complex.ofReal_inv]
    linear_combination -h0
  split_ifs with hz0
  · subst hz0
    exact rep.reflect_eval_zero.symm
  · have hzinv : z⁻¹ ∉ rep.poleSet := by
      rintro ⟨j, hj⟩
      dsimp only at hj
      apply hpole j
      have h1 : z * z⁻¹ = z * -(rep.lam j : ℂ) := congrArg (z * ·) hj.symm
      rw [mul_inv_cancel₀ hz0] at h1
      have hl : (rep.lam j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (rep.lam_pos j).ne'
      calc z + (rep.lam j : ℂ)⁻¹ = (1 + z * (rep.lam j : ℂ)) * (rep.lam j : ℂ)⁻¹ := by
            field_simp [hl]
            ring
        _ = 0 := by
            have : 1 + z * (rep.lam j : ℂ) = 0 := by linear_combination h1
            rw [this, zero_mul]
    rw [hrep z⁻¹ hzinv, ← rep.reflect_eval_eq hz0 hpole]

/-- Reflection invariance of class `𝒢` stated directly in terms of `IsInClassG`: if `f ∈ 𝒢`,
there exists a positive semidefinite matrix `A ≥ 0` such that the reflected function
`z ↦ if z = 0 then A else z • f(1/z)` belongs to `𝒢`. -/
theorem isInClassG_reflect_exists {n : Type*} [Fintype n] {f : ℂ → Matrix n n ℂ}
    (hf : IsInClassG f) :
    ∃ A : Matrix n n ℂ, A.PosSemidef ∧ IsInClassG (fun z => if z = 0 then A else z • f z⁻¹) := by
  obtain ⟨_, rep, hrep⟩ := hf
  exact ⟨rep.A, rep.A_posSemidef, isInClassG_reflect hrep⟩

/-- Lemma 3.2 (`RationalFunction11.tex`, lines 672–674): translation `f ↦ f(z) + A₁ z + B₁`
with `A₁ ≥ 0` and `B₁ + f(0) ≥ 0` maps `𝒢` to itself. -/
theorem isInClassG_translate {n : Type*} [Fintype n] {f : ℂ → Matrix n n ℂ}
    (hf : IsInClassG f) {A₁ B₁ : Matrix n n ℂ}
    (hA₁ : A₁.PosSemidef) (hB₁ : (B₁ + f 0).PosSemidef) :
    IsInClassG (fun z => f z + z • A₁ + B₁) := by
  obtain ⟨d, rep, hrep⟩ := hf
  have hf0 : f 0 = rep.eval 0 := hrep 0 (rep.not_mem_poleSet_of_nonneg le_rfl)
  rw [hf0] at hB₁
  refine ⟨d, rep.translate hA₁ hB₁, fun z hz => ?_⟩
  dsimp only
  have hz' : z ∉ rep.poleSet := by simpa [ClassGRep.translate, ClassGRep.poleSet] using hz
  rw [hrep z hz', ← rep.translate_eval hA₁ hB₁ z]

/-- Non-redundancy remark (Section 3, lines 651–652): the Nevanlinna property with poles on
`(-∞, 0)` alone does not imply `f(0) ≥ 0` — the constant `-1` satisfies `Im f(z) Im(z) = 0 ≥ 0`
everywhere yet fails `f(0) ≥ 0`. -/
theorem not_posSemidef_neg_one : ¬ ((-1 : Matrix (Fin 1) (Fin 1) ℂ)).PosSemidef := by
  intro h
  have h0 := h.diag_nonneg (i := 0)
  simp at h0
  linarith

/-- Non-redundancy witness: the constant matrix-valued function `z ↦ -1` satisfies the Nevanlinna
property `Im(z) • Im f(z) ≥ 0` everywhere on `ℂ`, yet does not belong to `𝒢`. -/
theorem nevanlinna_not_implies_isInClassG_witness :
    (∀ z : ℂ, ((z.im : ℂ) • hermIm (-1 : Matrix (Fin 1) (Fin 1) ℂ)).PosSemidef) ∧
      ¬ IsInClassG (fun _ : ℂ => (-1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
  refine ⟨fun z => ?_, fun ⟨_, rep, hrep⟩ => ?_⟩
  · have hneg : hermIm (-1 : Matrix (Fin 1) (Fin 1) ℂ) = 0 := by
      rw [hermIm_neg, hermIm_eq_zero_of_isHermitian Matrix.isHermitian_one, neg_zero]
    rw [hneg, smul_zero]
    exact Matrix.PosSemidef.zero
  · have h0 : (-1 : Matrix (Fin 1) (Fin 1) ℂ) = rep.eval 0 :=
      hrep 0 (rep.not_mem_poleSet_of_nonneg le_rfl)
    have hpos : (rep.eval 0).PosSemidef := by
      rw [rep.eval_zero]
      exact rep.at_zero_posSemidef
    exact not_posSemidef_neg_one (h0.symm ▸ hpos)

/-! ### General Convex-Cone Closure and `A = 0` Reflection -/

private theorem sum_fiber_smul {n : Type*} [Fintype n] {d : ℕ}
    (rep : ClassGRep n d) {S : Finset ℝ} (hS : Finset.univ.image rep.lam ⊆ S) (φ : ℝ → ℂ) :
    ∑ μ ∈ S, φ μ • (∑ j ∈ Finset.univ.filter (fun j => rep.lam j = μ), rep.C j) =
      ∑ j : Fin d, φ (rep.lam j) • rep.C j := by
  have hzero : ∀ μ ∈ S, μ ∉ Finset.univ.image rep.lam →
      φ μ • (∑ j ∈ Finset.univ.filter (fun j => rep.lam j = μ), rep.C j) = 0 := by
    intro μ _ hμ
    have hemp : Finset.univ.filter (fun j => rep.lam j = μ) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hj
      exact hμ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
    simp [hemp]
  rw [← Finset.sum_subset hS hzero]
  have hterm : ∀ μ ∈ Finset.univ.image rep.lam,
      φ μ • (∑ j ∈ Finset.univ.filter (fun j => rep.lam j = μ), rep.C j) =
        ∑ j ∈ Finset.univ.filter (fun j => rep.lam j = μ), φ (rep.lam j) • rep.C j := by
    intro μ _
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hlam : rep.lam j = μ := (Finset.mem_filter.mp hj).2
    rw [hlam]
  rw [Finset.sum_congr rfl hterm]
  exact Finset.sum_fiberwise_of_maps_to
    (fun j _ => Finset.mem_image_of_mem rep.lam (Finset.mem_univ j))
    (fun j => φ (rep.lam j) • rep.C j)

private theorem sum_mergedPoleSet_smul {n : Type*} [Fintype n] {d₁ d₂ : ℕ}
    (rep₁ : ClassGRep n d₁) (rep₂ : ClassGRep n d₂) (φ : ℝ → ℂ) :
    let S : Finset ℝ := (Finset.univ.image rep₁.lam) ∪ (Finset.univ.image rep₂.lam)
    let iso : Fin S.card ≃o S := S.orderIsoOfFin rfl
    ∑ k : Fin S.card,
        φ (iso k : ℝ) •
          ((∑ j₁ ∈ Finset.univ.filter (fun j₁ => rep₁.lam j₁ = (iso k : ℝ)), rep₁.C j₁) +
            (∑ j₂ ∈ Finset.univ.filter (fun j₂ => rep₂.lam j₂ = (iso k : ℝ)), rep₂.C j₂)) =
      (∑ j₁ : Fin d₁, φ (rep₁.lam j₁) • rep₁.C j₁) +
        (∑ j₂ : Fin d₂, φ (rep₂.lam j₂) • rep₂.C j₂) := by
  intro S iso
  have h1 :
      ∑ k : Fin S.card,
          φ (iso k : ℝ) •
            ((∑ j₁ ∈ Finset.univ.filter (fun j₁ => rep₁.lam j₁ = (iso k : ℝ)), rep₁.C j₁) +
              (∑ j₂ ∈ Finset.univ.filter (fun j₂ => rep₂.lam j₂ = (iso k : ℝ)), rep₂.C j₂)) =
        ∑ μ ∈ S,
          φ μ •
            ((∑ j₁ ∈ Finset.univ.filter (fun j₁ => rep₁.lam j₁ = μ), rep₁.C j₁) +
              (∑ j₂ ∈ Finset.univ.filter (fun j₂ => rep₂.lam j₂ = μ), rep₂.C j₂)) := by
    have hcomp := Equiv.sum_comp iso.toEquiv
      (fun x : S =>
        φ (x : ℝ) •
          ((∑ j₁ ∈ Finset.univ.filter (fun j₁ => rep₁.lam j₁ = (x : ℝ)), rep₁.C j₁) +
            (∑ j₂ ∈ Finset.univ.filter (fun j₂ => rep₂.lam j₂ = (x : ℝ)), rep₂.C j₂)))
    simp only [RelIso.coe_fn_toEquiv] at hcomp
    rw [hcomp]
    exact Finset.sum_coe_sort S (fun μ =>
      φ μ •
        ((∑ j₁ ∈ Finset.univ.filter (fun j₁ => rep₁.lam j₁ = μ), rep₁.C j₁) +
          (∑ j₂ ∈ Finset.univ.filter (fun j₂ => rep₂.lam j₂ = μ), rep₂.C j₂)))
  have hsub₁ : Finset.univ.image rep₁.lam ⊆ S := Finset.subset_union_left
  have hsub₂ : Finset.univ.image rep₂.lam ⊆ S := Finset.subset_union_right
  rw [h1]
  simp only [smul_add, Finset.sum_add_distrib]
  rw [sum_fiber_smul rep₁ hsub₁ φ, sum_fiber_smul rep₂ hsub₂ φ]

/-- General sum of two class-`𝒢` representations with arbitrary pole grids
(`RationalFunction11.tex`, Section 3, line 654), obtained by merging the finite pole sets via
`Finset.orderIsoOfFin` and summing the corresponding positive semidefinite residue matrices. -/
noncomputable def ClassGRep.add {n : Type*} [Fintype n] {d₁ d₂ : ℕ}
    (rep₁ : ClassGRep n d₁) (rep₂ : ClassGRep n d₂) : Σ m : ℕ, ClassGRep n m :=
  let S : Finset ℝ := (Finset.univ.image rep₁.lam) ∪ (Finset.univ.image rep₂.lam)
  let iso : Fin S.card ≃o S := S.orderIsoOfFin rfl
  ⟨S.card,
    { A := rep₁.A + rep₂.A
      B := rep₁.B + rep₂.B
      lam := fun k => (iso k : ℝ)
      C := fun k =>
        (∑ j₁ ∈ Finset.univ.filter (fun j₁ => rep₁.lam j₁ = (iso k : ℝ)), rep₁.C j₁) +
          (∑ j₂ ∈ Finset.univ.filter (fun j₂ => rep₂.lam j₂ = (iso k : ℝ)), rep₂.C j₂)
      lam_pos := fun k => by
        have hk : (iso k : ℝ) ∈ S := (iso k).2
        simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hk
        rcases hk with ⟨j₁, hj₁⟩ | ⟨j₂, hj₂⟩
        · rw [← hj₁]
          exact rep₁.lam_pos j₁
        · rw [← hj₂]
          exact rep₂.lam_pos j₂
      lam_injective := fun k₁ k₂ h => iso.injective (Subtype.ext h)
      A_posSemidef := rep₁.A_posSemidef.add rep₂.A_posSemidef
      B_posSemidef := rep₁.B_posSemidef.add rep₂.B_posSemidef
      C_posSemidef := fun k =>
        (Matrix.posSemidef_sum _ fun j₁ _ => rep₁.C_posSemidef j₁).add
          (Matrix.posSemidef_sum _ fun j₂ _ => rep₂.C_posSemidef j₂)
      at_zero_posSemidef := by
        have hsum := sum_mergedPoleSet_smul rep₁ rep₂ (fun μ => (μ : ℂ)⁻¹)
        dsimp only at hsum
        have h0 :
            (rep₁.B + rep₂.B) -
                ∑ k : Fin S.card,
                  (((iso k : ℝ) : ℂ)⁻¹) •
                    ((∑ j₁ ∈ Finset.univ.filter (fun j₁ => rep₁.lam j₁ = (iso k : ℝ)),
                        rep₁.C j₁) +
                      (∑ j₂ ∈ Finset.univ.filter (fun j₂ => rep₂.lam j₂ = (iso k : ℝ)),
                        rep₂.C j₂)) =
              (rep₁.B - ∑ j₁, ((rep₁.lam j₁ : ℂ)⁻¹) • rep₁.C j₁) +
                (rep₂.B - ∑ j₂, ((rep₂.lam j₂ : ℂ)⁻¹) • rep₂.C j₂) := by
          rw [hsum]
          abel
        rw [h0]
        exact rep₁.at_zero_posSemidef.add rep₂.at_zero_posSemidef }⟩

/-- Evaluation of the merged sum representation `(rep₁.add rep₂).2` agrees with
`rep₁.eval z + rep₂.eval z` everywhere (and in particular off `rep₁.poleSet ∪ rep₂.poleSet`). -/
theorem ClassGRep.add_eval {n : Type*} [Fintype n] {d₁ d₂ : ℕ}
    (rep₁ : ClassGRep n d₁) (rep₂ : ClassGRep n d₂) (z : ℂ) :
    (rep₁.add rep₂).2.eval z = rep₁.eval z + rep₂.eval z := by
  have hsum := sum_mergedPoleSet_smul rep₁ rep₂ (fun μ => (z + (μ : ℂ))⁻¹)
  dsimp only [ClassGRep.add, ClassGRep.eval] at hsum ⊢
  rw [hsum, smul_add]
  abel

private theorem ClassGRep.add_poleSet {n : Type*} [Fintype n] {d₁ d₂ : ℕ}
    (rep₁ : ClassGRep n d₁) (rep₂ : ClassGRep n d₂) :
    (rep₁.add rep₂).2.poleSet = rep₁.poleSet ∪ rep₂.poleSet := by
  let S : Finset ℝ := (Finset.univ.image rep₁.lam) ∪ (Finset.univ.image rep₂.lam)
  let iso : Fin S.card ≃o S := S.orderIsoOfFin rfl
  ext z
  simp only [ClassGRep.add, ClassGRep.poleSet, Set.mem_range, Set.mem_union]
  constructor
  · rintro ⟨k, rfl⟩
    have hk : (iso k : ℝ) ∈ S := (iso k).2
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hk
    rcases hk with ⟨j₁, hj₁⟩ | ⟨j₂, hj₂⟩
    · left
      exact ⟨j₁, by rw [hj₁]⟩
    · right
      exact ⟨j₂, by rw [hj₂]⟩
  · rintro (⟨j₁, rfl⟩ | ⟨j₂, rfl⟩)
    · have hmem : rep₁.lam j₁ ∈ S := by
        simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inl ⟨j₁, rfl⟩
      refine ⟨iso.symm ⟨rep₁.lam j₁, hmem⟩, ?_⟩
      have hcoe : (iso (iso.symm ⟨rep₁.lam j₁, hmem⟩) : ℝ) = rep₁.lam j₁ :=
        congrArg Subtype.val (iso.apply_symm_apply ⟨rep₁.lam j₁, hmem⟩)
      rw [hcoe]
    · have hmem : rep₂.lam j₂ ∈ S := by
        simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inr ⟨j₂, rfl⟩
      refine ⟨iso.symm ⟨rep₂.lam j₂, hmem⟩, ?_⟩
      have hcoe : (iso (iso.symm ⟨rep₂.lam j₂, hmem⟩) : ℝ) = rep₂.lam j₂ :=
        congrArg Subtype.val (iso.apply_symm_apply ⟨rep₂.lam j₂, hmem⟩)
      rw [hcoe]

/-- Closure of class `𝒢` under addition (`RationalFunction11.tex`, Section 3, line 654:
`"Note that \mathcal{G} is a convex cone"`). -/
theorem isInClassG_add {n : Type*} [Fintype n] {f g : ℂ → Matrix n n ℂ}
    (hf : IsInClassG f) (hg : IsInClassG g) :
    IsInClassG (fun z => f z + g z) := by
  obtain ⟨d₁, rep₁, hrep₁⟩ := hf
  obtain ⟨d₂, rep₂, hrep₂⟩ := hg
  refine ⟨(rep₁.add rep₂).1, (rep₁.add rep₂).2, fun z hz => ?_⟩
  dsimp only
  rw [ClassGRep.add_poleSet, Set.mem_union, not_or] at hz
  rw [hrep₁ z hz.1, hrep₂ z hz.2, ← rep₁.add_eval rep₂ z]

/-- Closure of class `𝒢` under scaling by nonnegative real numbers (`RationalFunction11.tex`,
Section 3, line 654: `"Note that \mathcal{G} is a convex cone"`). -/
theorem isInClassG_smul {n : Type*} [Fintype n] {f : ℂ → Matrix n n ℂ}
    {r : ℝ} (hr : 0 ≤ r) (hf : IsInClassG f) :
    IsInClassG (fun z => (r : ℂ) • f z) := by
  obtain ⟨d, rep, hrep⟩ := hf
  refine ⟨d, rep.smulNonneg hr, fun z hz => ?_⟩
  dsimp only
  have hz' : z ∉ rep.poleSet := by simpa [ClassGRep.smulNonneg, ClassGRep.poleSet] using hz
  rw [hrep z hz']
  simp only [ClassGRep.smulNonneg, ClassGRep.eval, smul_add, smul_sub, Finset.smul_sum,
    smul_smul, mul_comm]

/-- Clean `A = 0` case of Lemma 3.1 (`RationalFunction11.tex`, Section 3, line 669:
`"if \mathbf{f}(\infty) is finite (that is \mathbf{A}=0), then \mathbf{g}(0) = 0"`):
when `rep.A = 0`, the unguarded reflection `z ↦ z • f(1/z)` belongs to `𝒢`. -/
theorem isInClassG_reflect_of_A_eq_zero {n : Type*} [Fintype n] {f : ℂ → Matrix n n ℂ}
    {d : ℕ} {rep : ClassGRep n d}
    (hrep : ∀ z ∉ rep.poleSet, f z = rep.eval z) (hA : rep.A = 0) :
    IsInClassG (fun z => z • f z⁻¹) := by
  have hfun :
      (fun z : ℂ => z • f z⁻¹) = (fun z : ℂ => if z = 0 then rep.A else z • f z⁻¹) := by
    ext z
    split_ifs with hz0
    · simp [hz0, hA]
    · rfl
  rw [hfun]
  exact isInClassG_reflect hrep

end Papers.arxiv_2206_02926
