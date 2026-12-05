module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikshapathi Gouda, Italo Atzeni, Antti
   Tölli, "Pilot-Aided Distributed Multi-Group Multicast Precoding Design for Cell-Free Massive
   MIMO", arXiv:2211.07172 (v2), https://arxiv.org/abs/2211.07172. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07172.Defs
public import Papers.arxiv_2211_07172.RealCalculus
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Best-Response Distributed Precoding Design

Formalizes the best-response distributed multi-group multicast precoding designs with user-specific
pilots (Distributed BR) and group-specific pilots (Distributed BR-GS), quadratic-norm steepest
descent, and block-diagonal positive-definite matrix calculus.

## Main declarations

- `quadNormSq`, `quadNorm`, `re_inner_le_quadNorm_mul_quadNorm_inv`, `IsSteepestDescentDir`,
  `neg_inv_mul_isSteepestDescentDir`, `isSteepestDescentDir_unique`,
  `HasRealGrad.exists_strict_decrease_inv_posDef`: quadratic-norm steepest descent API.
- `blockDiagonal_posDef`, `blockDiagonal_inv`, `blockDiagonal_toEuclideanLin_stackBsVec`:
  block-diagonal positive-definite matrix API.
- `crossTerms`, `distBrLocalMatrix`, `distBrPrecoder`, `distBrStep`, `distBrUpdate`,
  `brLocalCovMatrix`, `brBlockCovMatrix`, `lagrangianGradBs`, `lagrangianGradAgg`,
  `hasRealGrad_weightedSumMseLagrangian_bs`,
  `hasRealGrad_weightedSumMseLagrangian_lagrangianGradAgg`,
  `distBrStep_isSteepestDescentDir`, `distBrStep_exists_strict_decrease`, `lagrangianFullHessian`:
  Distributed BR steepest descent and centralized Hessian block structure.
- `brGsLocalCovMatrix`, `brGsLocalCovMatrix_eq_decomp`, `brGsBlockCovMatrix`, `distBrGsStep`,
  `distBrGsStep_isSteepestDescentDir`, `distBrGsStep_exists_strict_decrease`: Distributed BR-GS.

## Source correspondence

Corresponds to Section IV-A (Theorem 1, Remarks 1–2) and Section V-B (`D_b` decomposition,
Theorem 3, and final remark) of `arXiv:2211.07172v2` (`Journal_two_col_final.tex`), using Boyd &
Vandenberghe, *Convex Optimization*, Section 9.4.1.

## Formalization notes

The source defines `Δw_{b,g}^* = w_{b,g}^{(i-1)} - w_{b,g} = +C_b⁻¹ ∇_{w_{b,g}} L` (and
`+D_b⁻¹ ∇_{w_{b,g}} L`), making `+Δw_g^*` a steepest ascent direction when `∇_{w_g} L ≠ 0`;
Theorems 1 and 3 hold for the negated movement direction `-Δw_g^*` (`-Δw_g^{GS,*}`)
(`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2211_07172

open scoped BigOperators ComplexOrder InnerProductSpace Matrix

private lemma toEuclideanLin_ofLp_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (x : EuclideanSpace ℂ n) : (A.toEuclideanLin x).ofLp = A *ᵥ x.ofLp := rfl
private lemma inner_toEuclideanLin_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) (x y : EuclideanSpace ℂ ι) :
    ⟪x, P.toEuclideanLin y⟫_ℂ = star x.ofLp ⬝ᵥ P *ᵥ y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, toEuclideanLin_ofLp_apply, dotProduct_comm]
private lemma mul_toEuclideanLin_apply {m n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] (A : Matrix m n ℂ) (B : Matrix n p ℂ) (x : EuclideanSpace ℂ p) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; rw [congrFun (toEuclideanLin_ofLp_apply (A * B) x) i,
    congrFun (toEuclideanLin_ofLp_apply A (B.toEuclideanLin x)) i,
    toEuclideanLin_ofLp_apply, Matrix.mulVec_mulVec]
private lemma smul_one_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℂ) (x : EuclideanSpace ℂ ι) : (c • (1 : Matrix ι ι ℂ)).toEuclideanLin x = c • x := by
  ext i; rw [congrFun (toEuclideanLin_ofLp_apply _ x) i, Matrix.smul_mulVec, Matrix.one_mulVec]; rfl
private lemma posDef_mul_inv_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P.PosDef) (x : EuclideanSpace ℂ ι) :
    P.toEuclideanLin (P⁻¹.toEuclideanLin x) = x := by
  rw [← mul_toEuclideanLin_apply,
    P.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit)]; simp
private lemma posDef_inv_mul_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P.PosDef) (x : EuclideanSpace ℂ ι) :
    P⁻¹.toEuclideanLin (P.toEuclideanLin x) = x := by
  rw [← mul_toEuclideanLin_apply,
    P.nonsing_inv_mul ((Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit)]; simp

section QuadNormSteepestDescent

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Squared quadratic norm `Re ⟪x, P x⟫_ℂ` induced by `P` on `EuclideanSpace ℂ ι`. -/
noncomputable def quadNormSq (P : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) : ℝ :=
  Complex.re ⟪x, P.toEuclideanLin x⟫_ℂ
/-- Definitional unfolding of `quadNormSq`. -/
theorem quadNormSq_def (P : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    quadNormSq P x = Complex.re ⟪x, P.toEuclideanLin x⟫_ℂ := by rfl
/-- Quadratic norm `(Re ⟪x, P x⟫_ℂ)^{1/2}` induced by `P` on `EuclideanSpace ℂ ι`. -/
noncomputable def quadNorm (P : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) : ℝ :=
  Real.sqrt (quadNormSq P x)
/-- Definitional unfolding of `quadNorm`. -/
theorem quadNorm_def (P : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    quadNorm P x = Real.sqrt (quadNormSq P x) := by rfl

private lemma quadNormSq_add_eq {P : Matrix ι ι ℂ} (hP : P.IsHermitian)
    (x y : EuclideanSpace ℂ ι) : quadNormSq P (x + y) =
      quadNormSq P x + 2 * Complex.re ⟪P.toEuclideanLin x, y⟫_ℂ + quadNormSq P y := by
  have hexp := hermitianQuadratic_add_eq hP 0 x y 0
  simp only [quadNormSq_def, inner_zero_left, Complex.zero_re, mul_zero, sub_zero, add_zero,
    inner_smul_left_eq_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul] at hexp ⊢; linarith
private lemma quadNormSq_neg (P : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    quadNormSq P (-x) = quadNormSq P x := by simp [quadNormSq_def]
private lemma quadNormSq_real_smul (P : Matrix ι ι ℂ) (t : ℝ) (x : EuclideanSpace ℂ ι) :
    quadNormSq P (t • x) = t ^ 2 * quadNormSq P x := by
  rw [quadNormSq_def, quadNormSq_def, LinearMap.map_smul_of_tower, inner_smul_left_eq_smul,
    inner_smul_right_eq_smul]
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]; ring
private lemma quadNormSq_inv_toEuclideanLin {P : Matrix ι ι ℂ} (hP : P.PosDef)
    (g : EuclideanSpace ℂ ι) : quadNormSq P (P⁻¹.toEuclideanLin g) = quadNormSq P⁻¹ g := by
  rw [quadNormSq_def, posDef_mul_inv_toEuclideanLin hP, quadNormSq_def, ← inner_conj_symm,
    Complex.conj_re]

/-- Nonnegativity of `quadNormSq P x` for positive-definite `P`. -/
theorem quadNormSq_nonneg {P : Matrix ι ι ℂ} (hP : P.PosDef) (x : EuclideanSpace ℂ ι) :
    0 ≤ quadNormSq P x := by
  rw [quadNormSq_def, inner_toEuclideanLin_eq]; exact hP.posSemidef.re_dotProduct_nonneg x.ofLp
/-- Strict positivity of `quadNormSq P x` for positive-definite `P` and nonzero `x`. -/
theorem quadNormSq_pos {P : Matrix ι ι ℂ} (hP : P.PosDef) {x : EuclideanSpace ℂ ι} (hx : x ≠ 0) :
    0 < quadNormSq P x := by
  rw [quadNormSq_def, inner_toEuclideanLin_eq]
  exact hP.re_dotProduct_pos fun h0 ↦ hx (by ext i; exact congrFun h0 i)
/-- Nonnegativity of the quadratic norm `quadNorm P x`. -/
theorem quadNorm_nonneg (P : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) : 0 ≤ quadNorm P x := by
  rw [quadNorm_def]; exact Real.sqrt_nonneg _
/-- Strict positivity of `quadNorm P x` for positive-definite `P` and nonzero `x`. -/
theorem quadNorm_pos {P : Matrix ι ι ℂ} (hP : P.PosDef) {x : EuclideanSpace ℂ ι} (hx : x ≠ 0) :
    0 < quadNorm P x := by rw [quadNorm_def]; exact Real.sqrt_pos.mpr (quadNormSq_pos hP hx)
/-- Squaring `quadNorm P x` recovers `quadNormSq P x` when `P` is positive definite. -/
theorem quadNorm_sq {P : Matrix ι ι ℂ} (hP : P.PosDef) (x : EuclideanSpace ℂ ι) :
    quadNorm P x ^ 2 = quadNormSq P x := by
  rw [quadNorm_def]; exact Real.sq_sqrt (quadNormSq_nonneg hP x)

/-- Dual quadratic-norm Cauchy–Schwarz inequality `|Re ⟪g, v⟫_ℂ| ≤ ‖g‖_{P⁻¹} ‖v‖_P`. -/
theorem re_inner_le_quadNorm_mul_quadNorm_inv {P : Matrix ι ι ℂ} (hP : P.PosDef)
    (g v : EuclideanSpace ℂ ι) : |Complex.re ⟪g, v⟫_ℂ| ≤ quadNorm P⁻¹ g * quadNorm P v := by
  by_cases hv : v = 0
  · subst hv; simp [quadNorm_def, quadNormSq_def]
  · have ha : 0 < quadNormSq P v := quadNormSq_pos hP hv
    let t : ℝ := Complex.re ⟪g, v⟫_ℂ / quadNormSq P v
    have hnn := quadNormSq_nonneg hP (-(P⁻¹.toEuclideanLin g) + t • v)
    rw [quadNormSq_add_eq hP.isHermitian, quadNormSq_neg, quadNormSq_inv_toEuclideanLin hP,
      quadNormSq_real_smul, map_neg, posDef_mul_inv_toEuclideanLin hP, inner_neg_left,
      inner_smul_right_eq_smul] at hnn
    simp only [Complex.real_smul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at hnn
    have hsimp : (quadNormSq P⁻¹ g + 2 * -(t * (⟪g, v⟫_ℂ).re) + t ^ 2 * quadNormSq P v) *
        quadNormSq P v = quadNormSq P⁻¹ g * quadNormSq P v - (Complex.re ⟪g, v⟫_ℂ) ^ 2 := by
      dsimp [t]; field_simp [ne_of_gt ha]; ring
    have hsq : (Complex.re ⟪g, v⟫_ℂ) ^ 2 ≤ (quadNorm P⁻¹ g * quadNorm P v) ^ 2 := by
      rw [mul_pow, quadNorm_sq hP.inv g, quadNorm_sq hP v]; linarith [mul_nonneg hnn ha.le]
    exact (abs_of_nonneg (mul_nonneg (quadNorm_nonneg P⁻¹ g) (quadNorm_nonneg P v))) ▸
      sq_le_sq.mp hsq

/-- Unnormalized steepest descent direction `d` for gradient `g` with respect to `‖·‖_P`. -/
def IsSteepestDescentDir (P : Matrix ι ι ℂ) (g d : EuclideanSpace ℂ ι) : Prop :=
  (∀ v, Complex.re ⟪g, d⟫_ℂ + (1 / 2) * quadNormSq P d ≤
      Complex.re ⟪g, v⟫_ℂ + (1 / 2) * quadNormSq P v) ∧
    (∀ v, quadNorm P v ≤ 1 → Complex.re ⟪g, d⟫_ℂ ≤ quadNorm P⁻¹ g * Complex.re ⟪g, v⟫_ℂ)
/-- Characterization of `IsSteepestDescentDir`. -/
theorem isSteepestDescentDir_iff (P : Matrix ι ι ℂ) (g d : EuclideanSpace ℂ ι) :
    IsSteepestDescentDir P g d ↔
      (∀ v, Complex.re ⟪g, d⟫_ℂ + (1 / 2) * quadNormSq P d ≤
          Complex.re ⟪g, v⟫_ℂ + (1 / 2) * quadNormSq P v) ∧
        (∀ v, quadNorm P v ≤ 1 →
          Complex.re ⟪g, d⟫_ℂ ≤ quadNorm P⁻¹ g * Complex.re ⟪g, v⟫_ℂ) := by rfl

private lemma quadModel_diff_eq {P : Matrix ι ι ℂ} (hP : P.PosDef) (g v : EuclideanSpace ℂ ι) :
    (Complex.re ⟪g, v⟫_ℂ + (1 / 2) * quadNormSq P v) -
      (Complex.re ⟪g, -(P⁻¹.toEuclideanLin g)⟫_ℂ +
        (1 / 2) * quadNormSq P (-(P⁻¹.toEuclideanLin g))) =
      (1 / 2) * quadNormSq P (v - -(P⁻¹.toEuclideanLin g)) := by
  let d : EuclideanSpace ℂ ι := -(P⁻¹.toEuclideanLin g)
  have hnorm := by simpa only [add_sub_cancel] using quadNormSq_add_eq hP.isHermitian d (v - d)
  have hPd : P.toEuclideanLin d = -g := by dsimp [d]; rw [map_neg, posDef_mul_inv_toEuclideanLin hP]
  rw [hPd, inner_neg_left, Complex.neg_re, inner_sub_right, Complex.sub_re] at hnorm
  change (Complex.re ⟪g, v⟫_ℂ + (1 / 2) * quadNormSq P v) -
    (Complex.re ⟪g, d⟫_ℂ + (1 / 2) * quadNormSq P d) = (1 / 2) * quadNormSq P (v - d)
  linarith

/-- Quadratic norm of the steepest descent direction `-P⁻¹ g` equals the dual norm `‖g‖_{P⁻¹}`. -/
theorem quadNorm_neg_inv_mul {P : Matrix ι ι ℂ} (hP : P.PosDef) (g : EuclideanSpace ℂ ι) :
    quadNorm P (-(P⁻¹.toEuclideanLin g)) = quadNorm P⁻¹ g := by
  rw [quadNorm_def, quadNorm_def, quadNormSq_neg, quadNormSq_inv_toEuclideanLin hP]
/-- Directional derivative inner product along `-P⁻¹ g` equals `-‖g‖_{P⁻¹}²`. -/
theorem re_inner_neg_inv_mul (P : Matrix ι ι ℂ) (g : EuclideanSpace ℂ ι) :
    Complex.re ⟪g, -(P⁻¹.toEuclideanLin g)⟫_ℂ = -quadNormSq P⁻¹ g := by
  rw [inner_neg_right, Complex.neg_re, quadNormSq_def]
/-- For positive-definite `P`, `-P⁻¹ g` is an unnormalized steepest descent direction for `g`. -/
theorem neg_inv_mul_isSteepestDescentDir {P : Matrix ι ι ℂ} (hP : P.PosDef)
    (g : EuclideanSpace ℂ ι) : IsSteepestDescentDir P g (-(P⁻¹.toEuclideanLin g)) := by
  rw [isSteepestDescentDir_iff]; refine ⟨fun v ↦ ?_, fun v hv ↦ ?_⟩
  · linarith [quadModel_diff_eq hP g v, quadNormSq_nonneg hP (v - -(P⁻¹.toEuclideanLin g))]
  · rw [re_inner_neg_inv_mul P, ← quadNorm_sq hP.inv]
    have hcs := re_inner_le_quadNorm_mul_quadNorm_inv hP g v
    have h1 : -Complex.re ⟪g, v⟫_ℂ ≤ |Complex.re ⟪g, v⟫_ℂ| := neg_le_abs _
    have h2 := mul_le_mul_of_nonneg_left hv (quadNorm_nonneg P⁻¹ g)
    nlinarith [mul_nonneg (quadNorm_nonneg P⁻¹ g)
      (show 0 ≤ Complex.re ⟪g, v⟫_ℂ + quadNorm P⁻¹ g by linarith)]
/-- Uniqueness of the unnormalized steepest descent direction when `P` is positive definite. -/
theorem isSteepestDescentDir_unique {P : Matrix ι ι ℂ} (hP : P.PosDef)
    {g d : EuclideanSpace ℂ ι} (hd : IsSteepestDescentDir P g d) :
    d = -(P⁻¹.toEuclideanLin g) := by
  rw [isSteepestDescentDir_iff] at hd; by_contra hne
  linarith [hd.1 (-(P⁻¹.toEuclideanLin g)), quadModel_diff_eq hP g d,
    quadNormSq_pos hP (sub_ne_zero.mpr hne)]
/-- Moving along `-P⁻¹ g` strictly decreases any `f` with `HasRealGrad f g x` when `g ≠ 0`. -/
theorem HasRealGrad.exists_strict_decrease_inv_posDef {f : EuclideanSpace ℂ ι → ℝ}
    {P : Matrix ι ι ℂ} {g x : EuclideanSpace ℂ ι}
    (hf : HasRealGrad f g x) (hP : P.PosDef) (hg : g ≠ 0) :
    ∃ ε > 0, ∀ t ∈ Set.Ioo (0 : ℝ) ε, f (x - t • P⁻¹.toEuclideanLin g) < f x := by
  have hd : Complex.re ⟪g, -(P⁻¹.toEuclideanLin g)⟫_ℂ < 0 := by
    rw [re_inner_neg_inv_mul P]; linarith [quadNormSq_pos hP.inv hg]
  rcases hf.exists_strict_decrease hd with ⟨ε, hε, hdec⟩
  exact ⟨ε, hε, fun t ht ↦ by rw [sub_eq_add_neg, ← smul_neg]; exact hdec t ht⟩

end QuadNormSteepestDescent

section BlockDiagonalAPI

variable {B M : ℕ}

/-- A block-diagonal matrix over `ℂ` with positive-definite blocks is positive definite. -/
theorem blockDiagonal_posDef {A : Fin B → Matrix (Fin M) (Fin M) ℂ}
    (hA : ∀ b : Fin B, (A b).PosDef) : (Matrix.blockDiagonal A).PosDef := by
  have hHerm : (Matrix.blockDiagonal A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.blockDiagonal_conjTranspose]
    exact congrArg Matrix.blockDiagonal (funext fun b ↦ (hA b).isHermitian.eq)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  have hsplit : star x ⬝ᵥ (Matrix.blockDiagonal A *ᵥ x) =
      ∑ b : Fin B, star (fun m ↦ x (m, b)) ⬝ᵥ (A b *ᵥ fun m ↦ x (m, b)) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.blockDiagonal_apply]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun m _ ↦ congrArg _ ?_
    rw [Fintype.sum_prod_type_right, Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'; simp [hb'.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  obtain ⟨⟨m₀, b₀⟩, hmb₀⟩ := Function.ne_iff.mp hx
  rw [hsplit]; exact Finset.sum_pos' (fun b _ ↦ (hA b).posSemidef.dotProduct_mulVec_nonneg _)
    ⟨b₀, Finset.mem_univ b₀, (hA b₀).dotProduct_mulVec_pos fun h0 ↦ hmb₀ (congrFun h0 m₀)⟩
/-- The inverse of a block-diagonal positive-definite matrix is block-diagonal of the inverses. -/
theorem blockDiagonal_inv {A : Fin B → Matrix (Fin M) (Fin M) ℂ}
    (hA : ∀ b : Fin B, (A b).PosDef) :
    (Matrix.blockDiagonal A)⁻¹ = Matrix.blockDiagonal (fun b ↦ (A b)⁻¹) := by
  apply Matrix.inv_eq_left_inv; rw [← Matrix.blockDiagonal_mul]
  have hmul : (fun b : Fin B ↦ (A b)⁻¹ * A b) = 1 := funext fun b ↦
    (A b).nonsing_inv_mul ((Matrix.isUnit_iff_isUnit_det (A b)).mp (hA b).isUnit)
  rw [hmul, Matrix.blockDiagonal_one]
/-- Action of a block-diagonal matrix on `stackBsVec x` acts blockwise on each BS block. -/
theorem blockDiagonal_toEuclideanLin_stackBsVec (A : Fin B → Matrix (Fin M) (Fin M) ℂ)
    (x : Fin B → EuclideanSpace ℂ (Fin M)) :
    (Matrix.blockDiagonal A).toEuclideanLin (stackBsVec x) =
      stackBsVec fun b ↦ (A b).toEuclideanLin (x b) := by
  ext ⟨m, b⟩
  rw [stackBsVec_apply, congrFun (toEuclideanLin_ofLp_apply _ (stackBsVec x)) (m, b),
    congrFun (toEuclideanLin_ofLp_apply (A b) (x b)) m]
  simp only [Matrix.mulVec, dotProduct, Matrix.blockDiagonal_apply]
  rw [Fintype.sum_prod_type_right, Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'; simp [hb'.symm]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

end BlockDiagonalAPI

private lemma posSemidef_sum_finset {ι κ : Type*} (s : Finset κ)
    (A : κ → Matrix ι ι ℂ) (hA : ∀ i ∈ s, (A i).PosSemidef) : (∑ i ∈ s, A i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hA a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))
private lemma two_smul_inv_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.PosDef) (x : EuclideanSpace ℂ ι) :
    ((2 : ℂ) • M)⁻¹.toEuclideanLin ((-2 : ℂ) • x) = -(M⁻¹.toEuclideanLin x) := by
  have hinv : ((2 : ℂ) • M)⁻¹ = (2⁻¹ : ℂ) • M⁻¹ := Matrix.inv_eq_left_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      M.nonsing_inv_mul ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)]; norm_num)
  rw [hinv]; ext i; simp only [PiLp.neg_apply]
  rw [congrFun (toEuclideanLin_ofLp_apply _ ((-2 : ℂ) • x)) i,
    congrFun (toEuclideanLin_ofLp_apply M⁻¹ x) i]
  simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, Pi.smul_apply, WithLp.ofLp_smul,
    smul_eq_mul]; ring
private lemma sum_update_sub_sum_update {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (W : ι → α) (f : ι → α → ℝ) (i : ι) (u v : α) :
    (∑ j : ι, f j (Function.update W i u j)) - (∑ j : ι, f j (Function.update W i v j)) =
      f i u - f i v := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Function.update_of_ne hj]
  · intro h; exact absurd (Finset.mem_univ _) h

section DistributedBRAndGS

variable {B K G M N : ℕ}
variable (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ) (groupOf : Fin K → Fin G)
variable (ω : Fin K → ℝ) (v : Fin K → EuclideanSpace ℂ (Fin N))
variable (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) (lam : Fin B → ℝ)

/-- Group-specific inter-BS cross terms `ξ_{b,g}` reconstructed at BS `b` for group `g`. -/
noncomputable def crossTerms (b : Fin B) (g : Fin G) : EuclideanSpace ℂ (Fin M) :=
  ∑ b' ∈ Finset.univ.erase b, ∑ k : Fin K,
    (ω k : ℂ) • (⟪effUplinkChannel H v b' k, w b' g⟫_ℂ • effUplinkChannel H v b k)
/-- Definitional unfolding of `crossTerms`. -/
theorem crossTerms_def (b : Fin B) (g : Fin G) :
    crossTerms H ω v w b g = ∑ b' ∈ Finset.univ.erase b, ∑ k : Fin K,
      (ω k : ℂ) • (⟪effUplinkChannel H v b' k, w b' g⟫_ℂ • effUplinkChannel H v b k) := by rfl

/-- Regularized local uplink channel covariance matrix `∑_k ω_k h_{b,k} h_{b,k}ᴴ + λ_b I_M`. -/
noncomputable def distBrLocalMatrix (b : Fin B) : Matrix (Fin M) (Fin M) ℂ :=
  (∑ k : Fin K, (ω k : ℂ) • outerProd (effUplinkChannel H v b k)) + (lam b : ℂ) • 1
/-- Definitional unfolding of `distBrLocalMatrix`. -/
theorem distBrLocalMatrix_def (b : Fin B) : distBrLocalMatrix H ω v lam b =
    (∑ k : Fin K, (ω k : ℂ) • outerProd (effUplinkChannel H v b k)) + (lam b : ℂ) • 1 := by rfl
/-- Positive definiteness of `distBrLocalMatrix` when `ω_k ≥ 0` and `λ_b > 0`. -/
theorem distBrLocalMatrix_posDef (b : Fin B) (hω : ∀ k : Fin K, 0 ≤ ω k) (hlam : 0 < lam b) :
    (distBrLocalMatrix H ω v lam b).PosDef := by
  rw [distBrLocalMatrix_def]
  exact Matrix.PosDef.posSemidef_add (posSemidef_sum_finset Finset.univ _ fun k _ ↦
    (outerProd_posSemidef (effUplinkChannel H v b k)).smul (by exact_mod_cast hω k))
    (Matrix.PosDef.one.smul (by exact_mod_cast hlam))

/-- Best-response precoder at base station `b` for group `g` given fixed cross terms. -/
noncomputable def distBrPrecoder (b : Fin B) (g : Fin G) : EuclideanSpace ℂ (Fin M) :=
  (distBrLocalMatrix H ω v lam b)⁻¹.toEuclideanLin
    (groupEffUplinkChannel H groupOf ω v b g - crossTerms H ω v w b g)
/-- Definitional unfolding of `distBrPrecoder`. -/
theorem distBrPrecoder_def (b : Fin B) (g : Fin G) :
    distBrPrecoder H groupOf ω v w lam b g = (distBrLocalMatrix H ω v lam b)⁻¹.toEuclideanLin
      (groupEffUplinkChannel H groupOf ω v b g - crossTerms H ω v w b g) := by rfl
/-- Distributed best-response step `Δw_{b,g}* = w_{b,g} - w_{b,g}^{BR}` at BS `b` for group `g`. -/
noncomputable def distBrStep (b : Fin B) (g : Fin G) : EuclideanSpace ℂ (Fin M) :=
  w b g - distBrPrecoder H groupOf ω v w lam b g
/-- Definitional unfolding of `distBrStep`. -/
theorem distBrStep_def (b : Fin B) (g : Fin G) :
    distBrStep H groupOf ω v w lam b g = w b g - distBrPrecoder H groupOf ω v w lam b g := by rfl
/-- Closed-form expression for `distBrStep` combining self-terms and cross-terms across all BSs. -/
theorem distBrStep_eq_explicit (b : Fin B) (g : Fin G)
    (hω : ∀ k : Fin K, 0 ≤ ω k) (hlam : 0 < lam b) :
    distBrStep H groupOf ω v w lam b g = -(distBrLocalMatrix H ω v lam b)⁻¹.toEuclideanLin
      (groupEffUplinkChannel H groupOf ω v b g -
        (∑ b' : Fin B, ∑ k : Fin K,
          (ω k : ℂ) • (⟪effUplinkChannel H v b' k, w b' g⟫_ℂ • effUplinkChannel H v b k)) -
        (lam b : ℂ) • w b g) := by
  have hpos := distBrLocalMatrix_posDef H ω v lam b hω hlam
  rw [distBrStep_def, distBrPrecoder_def]
  conv_lhs => rw [← posDef_inv_mul_toEuclideanLin hpos (w b g)]
  rw [← map_sub, ← map_neg]; congr 1
  have hact : (distBrLocalMatrix H ω v lam b).toEuclideanLin (w b g) =
      (∑ k : Fin K, (ω k : ℂ) • (⟪effUplinkChannel H v b k, w b g⟫_ℂ • effUplinkChannel H v b k)) +
        (lam b : ℂ) • w b g := by
    rw [distBrLocalMatrix_def]; simp only [map_add, map_sum, LinearMap.add_apply,
      LinearMap.sum_apply, map_smul, LinearMap.smul_apply, outerProd_toEuclideanLin]; simp
  have hsum := Finset.add_sum_erase Finset.univ (fun b' ↦ ∑ k : Fin K,
    (ω k : ℂ) • (⟪effUplinkChannel H v b' k, w b' g⟫_ℂ • effUplinkChannel H v b k))
    (Finset.mem_univ b)
  rw [hact, crossTerms_def, ← hsum]; abel

/-- Scaled local covariance matrix `C_b = 2 (∑_k ω_k h_{b,k} h_{b,k}ᴴ + λ_b I_M)` at BS `b`. -/
noncomputable def brLocalCovMatrix (b : Fin B) : Matrix (Fin M) (Fin M) ℂ :=
  (2 : ℂ) • distBrLocalMatrix H ω v lam b
/-- Definitional unfolding of `brLocalCovMatrix`. -/
theorem brLocalCovMatrix_def (b : Fin B) :
    brLocalCovMatrix H ω v lam b = (2 : ℂ) • distBrLocalMatrix H ω v lam b := by rfl
/-- Block-diagonal covariance matrix `C = blkdiag(C_1, ..., C_B)` for Distributed BR. -/
noncomputable def brBlockCovMatrix : Matrix (Fin M × Fin B) (Fin M × Fin B) ℂ :=
  Matrix.blockDiagonal (brLocalCovMatrix H ω v lam)
/-- Definitional unfolding of `brBlockCovMatrix`. -/
theorem brBlockCovMatrix_def :
    brBlockCovMatrix H ω v lam = Matrix.blockDiagonal (brLocalCovMatrix H ω v lam) := by rfl
/-- Positive definiteness of `brLocalCovMatrix` when `ω_k ≥ 0` and `λ_b > 0`. -/
theorem brLocalCovMatrix_posDef (b : Fin B) (hω : ∀ k : Fin K, 0 ≤ ω k) (hlam : 0 < lam b) :
    (brLocalCovMatrix H ω v lam b).PosDef := by
  rw [brLocalCovMatrix_def]
  exact (distBrLocalMatrix_posDef H ω v lam b hω hlam).smul (by norm_num : (0 : ℂ) < 2)
/-- Positive definiteness of `brBlockCovMatrix` when `ω_k ≥ 0` and `λ_b > 0` for all `b`. -/
theorem brBlockCovMatrix_posDef (hω : ∀ k : Fin K, 0 ≤ ω k) (hlam : ∀ b : Fin B, 0 < lam b) :
    (brBlockCovMatrix H ω v lam).PosDef := by
  rw [brBlockCovMatrix_def]
  exact blockDiagonal_posDef fun b ↦ brLocalCovMatrix_posDef H ω v lam b hω (hlam b)

/-- Real Euclidean gradient `∇_{w_{b,g}} L` with respect to BS `b`'s precoder `w_{b,g}`. -/
noncomputable def lagrangianGradBs (b : Fin B) (g : Fin G) : EuclideanSpace ℂ (Fin M) :=
  (-2 : ℂ) • (groupEffUplinkChannel H groupOf ω v b g -
    (∑ b' : Fin B, ∑ k : Fin K,
      (ω k : ℂ) • (⟪effUplinkChannel H v b' k, w b' g⟫_ℂ • effUplinkChannel H v b k)) -
    (lam b : ℂ) • w b g)
/-- Definitional unfolding of `lagrangianGradBs`. -/
theorem lagrangianGradBs_def (b : Fin B) (g : Fin G) : lagrangianGradBs H groupOf ω v w lam b g =
    (-2 : ℂ) • (groupEffUplinkChannel H groupOf ω v b g -
      (∑ b' : Fin B, ∑ k : Fin K,
        (ω k : ℂ) • (⟪effUplinkChannel H v b' k, w b' g⟫_ℂ • effUplinkChannel H v b k)) -
      (lam b : ℂ) • w b g) := by rfl
/-- Aggregated real Euclidean gradient `∇_{w_g} L` obtained by stacking BS-specific gradients. -/
noncomputable def lagrangianGradAgg (g : Fin G) : EuclideanSpace ℂ (Fin M × Fin B) :=
  stackBsVec fun b ↦ lagrangianGradBs H groupOf ω v w lam b g
/-- Definitional unfolding of `lagrangianGradAgg`. -/
theorem lagrangianGradAgg_def (g : Fin G) : lagrangianGradAgg H groupOf ω v w lam g =
    stackBsVec fun b ↦ lagrangianGradBs H groupOf ω v w lam b g := by rfl

/-- Local step identity `Δw_{b,g}* = C_b⁻¹ ∇_{w_{b,g}} L` for Distributed BR. -/
theorem distBrStep_eq_inv_grad (b : Fin B) (g : Fin G)
    (hω : ∀ k : Fin K, 0 ≤ ω k) (hlam : 0 < lam b) : distBrStep H groupOf ω v w lam b g =
      (brLocalCovMatrix H ω v lam b)⁻¹.toEuclideanLin
        (lagrangianGradBs H groupOf ω v w lam b g) := by
  rw [distBrStep_eq_explicit H groupOf ω v w lam b g hω hlam, brLocalCovMatrix_def,
    lagrangianGradBs_def]
  exact (two_smul_inv_toEuclideanLin (distBrLocalMatrix_posDef H ω v lam b hω hlam) _).symm
/-- Aggregated step identity `Δw_g* = C⁻¹ ∇_{w_g} L` for Distributed BR. -/
theorem aggDistBrStep_eq_inv_grad (g : Fin G)
    (hω : ∀ k : Fin K, 0 ≤ ω k) (hlam : ∀ b : Fin B, 0 < lam b) :
    stackBsVec (fun b ↦ distBrStep H groupOf ω v w lam b g) =
      (brBlockCovMatrix H ω v lam)⁻¹.toEuclideanLin (lagrangianGradAgg H groupOf ω v w lam g) := by
  rw [brBlockCovMatrix_def,
    blockDiagonal_inv fun b ↦ brLocalCovMatrix_posDef H ω v lam b hω (hlam b),
    lagrangianGradAgg_def, blockDiagonal_toEuclideanLin_stackBsVec]
  congr 1; funext b; exact distBrStep_eq_inv_grad H groupOf ω v w lam b g hω (hlam b)
/-- Aggregated Distributed BR movement direction `-Δw_g*` is steepest descent for `‖·‖_C`. -/
theorem distBrStep_isSteepestDescentDir (g : Fin G)
    (hω : ∀ k : Fin K, 0 ≤ ω k) (hlam : ∀ b : Fin B, 0 < lam b) :
    IsSteepestDescentDir (brBlockCovMatrix H ω v lam) (lagrangianGradAgg H groupOf ω v w lam g)
      (-(stackBsVec fun b ↦ distBrStep H groupOf ω v w lam b g)) := by
  rw [aggDistBrStep_eq_inv_grad H groupOf ω v w lam g hω hlam]
  exact neg_inv_mul_isSteepestDescentDir (brBlockCovMatrix_posDef H ω v lam hω hlam) _

/-- Full centralized Hessian `2 (∑_k ω_k h_k h_kᴴ + ∑_b λ_b E_bᴴ E_b)` with respect to `w_g`. -/
noncomputable def lagrangianFullHessian : Matrix (Fin M × Fin B) (Fin M × Fin B) ℂ :=
  (2 : ℂ) • ((∑ k : Fin K, (ω k : ℂ) • outerProd (aggEffUplinkChannel H v k)) +
    ∑ b : Fin B, (lam b : ℂ) • ((selectionMatrix B M b)ᴴ * selectionMatrix B M b))
/-- Definitional unfolding of `lagrangianFullHessian`. -/
theorem lagrangianFullHessian_def : lagrangianFullHessian H ω v lam =
    (2 : ℂ) • ((∑ k : Fin K, (ω k : ℂ) • outerProd (aggEffUplinkChannel H v k)) +
      ∑ b : Fin B, (lam b : ℂ) • ((selectionMatrix B M b)ᴴ * selectionMatrix B M b)) := by rfl
/-- Each diagonal BS block `(b, b)` of `lagrangianFullHessian` coincides with `brLocalCovMatrix`. -/
theorem lagrangianFullHessian_diag_block (b : Fin B) :
    Matrix.of (fun m₁ m₂ : Fin M ↦ lagrangianFullHessian H ω v lam (m₁, b) (m₂, b)) =
      brLocalCovMatrix H ω v lam b := by
  ext m₁ m₂; rw [Matrix.of_apply, lagrangianFullHessian_def,
    sum_smul_conjTranspose_selectionMatrix_mul, brLocalCovMatrix_def, distBrLocalMatrix_def]
  simp [Matrix.sum_apply, aggEffUplinkChannel_eq_stackBsVec]
/-- Off-diagonal block `(b₁, b₂)` (`b₁ ≠ b₂`) of `lagrangianFullHessian` equals
`2 ∑_k ω_k h_{b₁,k} h_{b₂,k}ᴴ`. -/
theorem lagrangianFullHessian_offDiag_block {b₁ b₂ : Fin B} (hb : b₁ ≠ b₂) :
    Matrix.of (fun m₁ m₂ : Fin M ↦ lagrangianFullHessian H ω v lam (m₁, b₁) (m₂, b₂)) =
      (2 : ℂ) • ∑ k : Fin K, (ω k : ℂ) • Matrix.vecMulVec (effUplinkChannel H v b₁ k).ofLp
        (star (effUplinkChannel H v b₂ k).ofLp) := by
  ext m₁ m₂
  rw [Matrix.of_apply, lagrangianFullHessian_def, sum_smul_conjTranspose_selectionMatrix_mul]
  simp [Matrix.sum_apply, aggEffUplinkChannel_eq_stackBsVec,
    Matrix.blockDiagonal_apply_ne _ _ _ hb, Matrix.vecMulVec_apply]

/-- Group-specific local covariance matrix `D_b = 2 (∑_g f_{b,g} f_{b,g}ᴴ + λ_b I_M)` at BS `b`. -/
noncomputable def brGsLocalCovMatrix (b : Fin B) : Matrix (Fin M) (Fin M) ℂ :=
  (2 : ℂ) • ((∑ g : Fin G, outerProd (groupEffUplinkChannel H groupOf ω v b g)) + (lam b : ℂ) • 1)
/-- Definitional unfolding of `brGsLocalCovMatrix`. -/
theorem brGsLocalCovMatrix_def (b : Fin B) : brGsLocalCovMatrix H groupOf ω v lam b =
    (2 : ℂ) • ((∑ g : Fin G, outerProd (groupEffUplinkChannel H groupOf ω v b g)) +
      (lam b : ℂ) • 1) := by rfl
/-- Decomposition of `brGsLocalCovMatrix` into per-UE self-covariance and intra-group terms. -/
theorem brGsLocalCovMatrix_eq_decomp (b : Fin B) :
    brGsLocalCovMatrix H groupOf ω v lam b =
      (2 : ℂ) • ((∑ k : Fin K, (ω k : ℂ) ^ 2 • outerProd (effUplinkChannel H v b k)) +
        (∑ g : Fin G, ∑ k ∈ groupMembers groupOf g, ∑ k' ∈ (groupMembers groupOf g).erase k,
          ((ω k * ω k' : ℝ) : ℂ) • Matrix.vecMulVec (effUplinkChannel H v b k).ofLp
            (star (effUplinkChannel H v b k').ofLp)) + (lam b : ℂ) • 1) := by
  ext m₁ m₂; rw [brGsLocalCovMatrix_def]
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, outerProd_apply,
    groupEffUplinkChannel_def, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply, Pi.star_apply, Complex.ofReal_mul]
  congr 1; congr 1
  have hgroup (g : Fin G) :
      (∑ k ∈ groupMembers groupOf g, (ω k : ℂ) * effUplinkChannel H v b k m₁) *
        star (∑ k' ∈ groupMembers groupOf g, (ω k' : ℂ) * effUplinkChannel H v b k' m₂) =
      (∑ k ∈ groupMembers groupOf g,
        (ω k : ℂ) ^ 2 * (effUplinkChannel H v b k m₁ * star (effUplinkChannel H v b k m₂))) +
      ∑ k ∈ groupMembers groupOf g, ∑ k' ∈ (groupMembers groupOf g).erase k,
        ((ω k : ℂ) * (ω k' : ℂ)) *
          (effUplinkChannel H v b k m₁ * star (effUplinkChannel H v b k' m₂)) := by
    rw [star_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mul_sum, ← Finset.add_sum_erase (groupMembers groupOf g)
      (fun k' ↦ ((ω k : ℂ) * effUplinkChannel H v b k m₁) *
        star ((ω k' : ℂ) * effUplinkChannel H v b k' m₂)) hk]
    refine congrArg₂ (· + ·) (by simp only [star_mul', Complex.star_def, Complex.conj_ofReal]; ring)
      (Finset.sum_congr rfl fun k' _ ↦ by
        simp only [star_mul', Complex.star_def, Complex.conj_ofReal]; ring)
  rw [Finset.sum_congr rfl fun g (_ : g ∈ Finset.univ) ↦ hgroup g, Finset.sum_add_distrib,
    sum_groupMembers]
/-- Specialization of `brGsLocalCovMatrix` to unit UE weights `ω = 1`. -/
theorem brGsLocalCovMatrix_unit_weights (b : Fin B) :
    brGsLocalCovMatrix H groupOf (fun _ ↦ 1) v lam b =
      (2 : ℂ) • ((∑ k : Fin K, outerProd (effUplinkChannel H v b k)) +
        (∑ g : Fin G, ∑ k ∈ groupMembers groupOf g, ∑ k' ∈ (groupMembers groupOf g).erase k,
          Matrix.vecMulVec (effUplinkChannel H v b k).ofLp
            (star (effUplinkChannel H v b k').ofLp)) + (lam b : ℂ) • 1) := by
  rw [brGsLocalCovMatrix_eq_decomp]; simp

/-- Block-diagonal covariance matrix `D = blkdiag(D_1, ..., D_B)` for Distributed BR-GS. -/
noncomputable def brGsBlockCovMatrix : Matrix (Fin M × Fin B) (Fin M × Fin B) ℂ :=
  Matrix.blockDiagonal (brGsLocalCovMatrix H groupOf ω v lam)
/-- Definitional unfolding of `brGsBlockCovMatrix`. -/
theorem brGsBlockCovMatrix_def : brGsBlockCovMatrix H groupOf ω v lam =
    Matrix.blockDiagonal (brGsLocalCovMatrix H groupOf ω v lam) := by rfl
/-- Positive definiteness of `brGsLocalCovMatrix` whenever `λ_b > 0`. -/
theorem brGsLocalCovMatrix_posDef (b : Fin B) (hlam : 0 < lam b) :
    (brGsLocalCovMatrix H groupOf ω v lam b).PosDef := by
  rw [brGsLocalCovMatrix_def]
  exact (Matrix.PosDef.posSemidef_add (posSemidef_sum_finset Finset.univ _ fun g _ ↦
    outerProd_posSemidef (groupEffUplinkChannel H groupOf ω v b g))
    (Matrix.PosDef.one.smul (by exact_mod_cast hlam))).smul (by norm_num : (0 : ℂ) < 2)
/-- Positive definiteness of `brGsBlockCovMatrix` whenever `λ_b > 0` for all `b`. -/
theorem brGsBlockCovMatrix_posDef (hlam : ∀ b : Fin B, 0 < lam b) :
    (brGsBlockCovMatrix H groupOf ω v lam).PosDef := by
  rw [brGsBlockCovMatrix_def]
  exact blockDiagonal_posDef fun b ↦ brGsLocalCovMatrix_posDef H groupOf ω v lam b (hlam b)
/-- Asymptotic perfect-CSI Distributed BR-GS step `Δw_{b,g}^{GS,*} = D_b⁻¹ ∇_{w_{b,g}} L`. -/
noncomputable def distBrGsStep (b : Fin B) (g : Fin G) : EuclideanSpace ℂ (Fin M) :=
  (brGsLocalCovMatrix H groupOf ω v lam b)⁻¹.toEuclideanLin
    (lagrangianGradBs H groupOf ω v w lam b g)
/-- Definitional unfolding of `distBrGsStep`. -/
theorem distBrGsStep_def (b : Fin B) (g : Fin G) : distBrGsStep H groupOf ω v w lam b g =
    (brGsLocalCovMatrix H groupOf ω v lam b)⁻¹.toEuclideanLin
      (lagrangianGradBs H groupOf ω v w lam b g) := by rfl
/-- Aggregated step identity `Δw_g^{GS,*} = D⁻¹ ∇_{w_g} L` for Distributed BR-GS. -/
theorem aggDistBrGsStep_eq_inv_grad (g : Fin G) (hlam : ∀ b : Fin B, 0 < lam b) :
    stackBsVec (fun b ↦ distBrGsStep H groupOf ω v w lam b g) =
      (brGsBlockCovMatrix H groupOf ω v lam)⁻¹.toEuclideanLin
        (lagrangianGradAgg H groupOf ω v w lam g) := by
  rw [brGsBlockCovMatrix_def,
    blockDiagonal_inv fun b ↦ brGsLocalCovMatrix_posDef H groupOf ω v lam b (hlam b),
    lagrangianGradAgg_def, blockDiagonal_toEuclideanLin_stackBsVec]; rfl
/-- Aggregated Distributed BR-GS direction `-Δw_g^{GS,*}` is steepest descent for `‖·‖_D`. -/
theorem distBrGsStep_isSteepestDescentDir (g : Fin G) (hlam : ∀ b : Fin B, 0 < lam b) :
    IsSteepestDescentDir (brGsBlockCovMatrix H groupOf ω v lam)
      (lagrangianGradAgg H groupOf ω v w lam g)
      (-(stackBsVec fun b ↦ distBrGsStep H groupOf ω v w lam b g)) := by
  rw [aggDistBrGsStep_eq_inv_grad H groupOf ω v w lam g hlam]
  exact neg_inv_mul_isSteepestDescentDir (brGsBlockCovMatrix_posDef H groupOf ω v lam hlam) _

end DistributedBRAndGS

section DistributedBRCalculus

variable {B K G M N : ℕ}

/-- Damped precoder update `w_{b,g} - α • Δw_{b,g}` with step size `α`. -/
noncomputable def distBrUpdate (α : ℝ) (w Δw : Fin B → Fin G → EuclideanSpace ℂ (Fin M))
    (b : Fin B) (g : Fin G) : EuclideanSpace ℂ (Fin M) := w b g - α • Δw b g
/-- Definitional unfolding of `distBrUpdate`. -/
theorem distBrUpdate_def (α : ℝ) (w Δw : Fin B → Fin G → EuclideanSpace ℂ (Fin M))
    (b : Fin B) (g : Fin G) : distBrUpdate α w Δw b g = w b g - α • Δw b g := by rfl
/-- Equivalence between `w_{b,g} - α Δw_{b,g}*` and `(1 - α) w_{b,g} + α w_{b,g}^{BR}`. -/
theorem distBrUpdate_distBrStep_eq (α : ℝ) (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ)
    (groupOf : Fin K → Fin G) (ω : Fin K → ℝ) (v : Fin K → EuclideanSpace ℂ (Fin N))
    (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) (lam : Fin B → ℝ) (b : Fin B) (g : Fin G) :
    distBrUpdate α w (distBrStep H groupOf ω v w lam) b g =
      (1 - α) • w b g + α • distBrPrecoder H groupOf ω v w lam b g := by
  rw [distBrUpdate_def, distBrStep_def, smul_sub, sub_smul, one_smul]; abel

private lemma splitPrecoder_update_aggPrecoder_sub_smul (α : ℝ)
    (w Δw : Fin B → Fin G → EuclideanSpace ℂ (Fin M)) (g : Fin G) :
    splitPrecoder (Function.update (aggPrecoder w) g
      (aggPrecoder w g - α • stackBsVec fun b ↦ Δw b g)) =
      fun b ↦ Function.update (w b) g (distBrUpdate α w Δw b g) := by
  funext b g'; ext m; by_cases hg' : g' = g
  · subst hg'; simp [distBrUpdate_def]
  · simp [Function.update_of_ne hg']

variable (H : Fin B → Fin K → Matrix (Fin M) (Fin N) ℂ) (groupOf : Fin K → Fin G)
variable (σSq ρBs : ℝ) (ω : Fin K → ℝ) (w : Fin B → Fin G → EuclideanSpace ℂ (Fin M))
variable (v : Fin K → EuclideanSpace ℂ (Fin N)) (lam : Fin B → ℝ)

/-- Exact real Euclidean gradient of the weighted sum MSE Lagrangian with respect to `w_g`. -/
theorem hasRealGrad_weightedSumMseLagrangian_lagrangianGradAgg (g : Fin G) :
    HasRealGrad (fun U : EuclideanSpace ℂ (Fin M × Fin B) ↦
      weightedSumMseLagrangian H groupOf σSq ρBs ω
        (splitPrecoder (Function.update (aggPrecoder w) g U)) v lam)
      (lagrangianGradAgg H groupOf ω v w lam g) (aggPrecoder w g) := by
  let Q : Matrix (Fin M × Fin B) (Fin M × Fin B) ℂ :=
    (∑ k : Fin K, (ω k : ℂ) • outerProd (aggEffUplinkChannel H v k)) +
      Matrix.blockDiagonal (fun b ↦ (lam b : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))
  let a : EuclideanSpace ℂ (Fin M × Fin B) :=
    ∑ k ∈ groupMembers groupOf g, (ω k : ℂ) • aggEffUplinkChannel H v k
  let F (U : EuclideanSpace ℂ (Fin M × Fin B)) : ℝ :=
    weightedSumMseLagrangian H groupOf σSq ρBs ω
      (splitPrecoder (Function.update (aggPrecoder w) g U)) v lam
  have hQ : Q.IsHermitian := Matrix.IsHermitian.add
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          (outerProd_isHermitian _).eq])
    (by rw [Matrix.IsHermitian, Matrix.blockDiagonal_conjTranspose]; congr 1; funext b
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          Matrix.conjTranspose_one])
  have hq := hasRealGrad_hermitianQuadratic hQ a (F 0) (aggPrecoder w g)
  have hgrad_eq : (2 : ℝ) • (Q.toEuclideanLin (aggPrecoder w g) - a) =
      lagrangianGradAgg H groupOf ω v w lam g := by
    have hact_Q : Q.toEuclideanLin (aggPrecoder w g) =
        (∑ k : Fin K, (ω k : ℂ) • (⟪aggEffUplinkChannel H v k, aggPrecoder w g⟫_ℂ •
          aggEffUplinkChannel H v k)) + stackBsVec (fun b ↦ (lam b : ℂ) • w b g) := by
      simp only [Q, map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply, map_smul,
        LinearMap.smul_apply, outerProd_toEuclideanLin]
      congr 1; rw [aggPrecoder_def, blockDiagonal_toEuclideanLin_stackBsVec]
      exact congrArg stackBsVec (funext fun b ↦ smul_one_toEuclideanLin (lam b : ℂ) (w b g))
    ext ⟨m, b⟩; rw [hact_Q, lagrangianGradAgg_def, stackBsVec_apply, lagrangianGradBs_def,
      groupEffUplinkChannel_def]
    simp only [a, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum,
      Finset.sum_apply, aggEffUplinkChannel_eq_stackBsVec, aggPrecoder_def, inner_stackBsVec,
      stackBsVec_apply, Complex.real_smul, smul_eq_mul]
    have hdist : (∑ k : Fin K, ↑(ω k) *
          ((∑ x : Fin B, ⟪effUplinkChannel H v x k, w x g⟫_ℂ) * effUplinkChannel H v b k m)) =
        ∑ x : Fin B, ∑ k : Fin K,
          ↑(ω k) * (⟪effUplinkChannel H v x k, w x g⟫_ℂ * effUplinkChannel H v b k m) := by
      rw [← Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Finset.sum_mul, Finset.mul_sum]
    rw [hdist]; push_cast; ring
  rw [hgrad_eq] at hq; refine hq.congr fun U ↦ ?_
  have hQ_re : Complex.re ⟪U, Q.toEuclideanLin U⟫_ℂ =
      (∑ k : Fin K, ω k * ‖⟪aggEffUplinkChannel H v k, U⟫_ℂ‖ ^ 2) +
        ∑ b : Fin B, lam b * ‖unstackBsVec U b‖ ^ 2 := by
    simp only [Q, map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply, map_smul,
      LinearMap.smul_apply, inner_add_right, inner_sum, inner_smul_right, Complex.add_re,
      Complex.re_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        re_inner_outerProd_toEuclideanLin]) ?_
    conv_lhs => rw [← stackBsVec_unstackBsVec U, blockDiagonal_toEuclideanLin_stackBsVec,
      inner_stackBsVec]
    rw [Complex.re_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [smul_one_toEuclideanLin, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact congrArg (lam b * ·) (inner_self_eq_norm_sq (𝕜 := ℂ) (unstackBsVec U b))
  have ha_re : Complex.re ⟪a, U⟫_ℂ =
      ∑ k ∈ groupMembers groupOf g, ω k * Complex.re ⟪aggEffUplinkChannel H v k, U⟫_ℂ := by
    simp only [a, sum_inner, inner_smul_left, Complex.conj_ofReal, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hterm (k : Fin K) :
      ω k * mse H groupOf σSq (splitPrecoder (Function.update (aggPrecoder w) g U)) v k -
        ω k * mse H groupOf σSq (splitPrecoder (Function.update (aggPrecoder w) g 0)) v k =
      ω k * ‖⟪aggEffUplinkChannel H v k, U⟫_ℂ‖ ^ 2 -
        if groupOf k = g then 2 * (ω k * Complex.re ⟪aggEffUplinkChannel H v k, U⟫_ℂ) else 0 := by
    rw [mse_eq_agg_precoder, mse_eq_agg_precoder, ← mul_sub]; simp only [aggPrecoder_splitPrecoder]
    have hs := sum_update_sub_sum_update (aggPrecoder w)
      (fun _ z ↦ ‖⟪aggEffUplinkChannel H v k, z⟫_ℂ‖ ^ 2) g U 0
    rw [inner_zero_right, norm_zero] at hs; by_cases hk : groupOf k = g
    · simp only [hk, ↓reduceIte, Function.update_self, inner_zero_right, Complex.zero_re]
      linarith [congrArg (ω k * ·) hs]
    · simp only [hk, ↓reduceIte, Function.update_of_ne hk, sub_zero]
      linarith [congrArg (ω k * ·) hs]
  have hmse_diff := Finset.sum_congr (s₁ := Finset.univ) rfl fun k _ ↦ hterm k
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_filter, ← groupMembers_def,
    ← Finset.mul_sum] at hmse_diff
  have hpow_term (b : Fin B) :
      lam b * ((∑ g' : Fin G, ‖splitPrecoder (Function.update (aggPrecoder w) g U) b g'‖ ^ 2) -
        ρBs) - lam b *
        ((∑ g' : Fin G, ‖splitPrecoder (Function.update (aggPrecoder w) g 0) b g'‖ ^ 2) - ρBs) =
        lam b * ‖unstackBsVec U b‖ ^ 2 := by
    simp only [splitPrecoder_def]
    have hs := sum_update_sub_sum_update (aggPrecoder w) (fun _ z ↦ ‖unstackBsVec z b‖ ^ 2) g U 0
    have h0 : unstackBsVec (0 : EuclideanSpace ℂ (Fin M × Fin B)) b = 0 := by ext m; simp
    rw [h0, norm_zero] at hs; linarith [congrArg (lam b * ·) hs]
  have hpow_diff := Finset.sum_congr (s₁ := Finset.univ) rfl fun b _ ↦ hpow_term b
  rw [Finset.sum_sub_distrib] at hpow_diff
  have hFU := weightedSumMseLagrangian_def H groupOf σSq ρBs ω
    (splitPrecoder (Function.update (aggPrecoder w) g U)) v lam
  have hF0 := weightedSumMseLagrangian_def H groupOf σSq ρBs ω
    (splitPrecoder (Function.update (aggPrecoder w) g 0)) v lam
  rw [weightedSumMse_def] at hFU hF0; dsimp only [F]
  linarith [hQ_re, ha_re, hmse_diff, hpow_diff, hFU, hF0]

/-- Exact real Euclidean gradient of the weighted sum MSE Lagrangian with respect to `w_{b,g}`. -/
theorem hasRealGrad_weightedSumMseLagrangian_bs (b : Fin B) (g : Fin G) :
    HasRealGrad (fun u : EuclideanSpace ℂ (Fin M) ↦
      weightedSumMseLagrangian H groupOf σSq ρBs ω
        (Function.update w b (Function.update (w b) g u)) v lam)
      (lagrangianGradBs H groupOf ω v w lam b g) (w b g) := by
  let Ec : EuclideanSpace ℂ (Fin M) →L[ℝ] EuclideanSpace ℂ (Fin M × Fin B) :=
    ((selectionMatrix B M b)ᴴ.toEuclideanLin.toContinuousLinearMap).restrictScalars ℝ
  have hEc_apply (u : EuclideanSpace ℂ (Fin M)) (m : Fin M) (b' : Fin B) :
      Ec u (m, b') = if b = b' then u m else 0 := by
    change ((selectionMatrix B M b)ᴴ.toEuclideanLin u).ofLp (m, b') = _
    rw [congrFun (toEuclideanLin_ofLp_apply (selectionMatrix B M b)ᴴ u) (m, b')]
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, selectionMatrix_apply]
    rw [Finset.sum_eq_single m (fun m' _ hm' ↦ by simp [hm'])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    by_cases hbb' : b = b' <;> simp [hbb']
  let φ (u : EuclideanSpace ℂ (Fin M)) : EuclideanSpace ℂ (Fin M × Fin B) :=
    aggPrecoder w g + Ec (u - w b g)
  have hφ_base : φ (w b g) = aggPrecoder w g := by simp [φ]
  have hφ_fderiv : HasFDerivAt φ Ec (w b g) := by
    have hid := (hasFDerivAt_id (𝕜 := ℝ) (w b g)).sub_const (w b g)
    simpa [φ] using (Ec.hasFDerivAt.comp (w b g) hid).const_add (aggPrecoder w g)
  have hagg := hasRealGrad_weightedSumMseLagrangian_lagrangianGradAgg H groupOf σSq ρBs ω w v lam g
  rw [hasRealGrad_iff, ← hφ_base] at hagg
  have hcomp := hagg.comp (w b g) hφ_fderiv
  have hdual : (realInnerDual (lagrangianGradAgg H groupOf ω v w lam g)).comp Ec =
      realInnerDual (lagrangianGradBs H groupOf ω v w lam b g) := by
    ext d; simp only [ContinuousLinearMap.comp_apply, realInnerDual_apply]
    have hadj : ⟪lagrangianGradAgg H groupOf ω v w lam g, Ec d⟫_ℂ =
        ⟪(selectionMatrix B M b).toEuclideanLin
          (lagrangianGradAgg H groupOf ω v w lam g), d⟫_ℂ := by
      change ⟪lagrangianGradAgg H groupOf ω v w lam g,
        (selectionMatrix B M b)ᴴ.toEuclideanLin d⟫_ℂ = _
      rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
    rw [hadj, lagrangianGradAgg_def, selectionMatrix_toEuclideanLin_stackBsVec]
  rw [hdual, ← hasRealGrad_iff] at hcomp
  refine hcomp.congr fun u ↦ ?_; dsimp only [Function.comp_apply]
  have hw_eq : splitPrecoder (Function.update (aggPrecoder w) g (φ u)) =
      Function.update w b (Function.update (w b) g u) := by
    funext b' g'; ext m; by_cases hg' : g' = g
    · subst hg'; rw [splitPrecoder_apply, Function.update_self]
      simp only [φ, PiLp.add_apply, hEc_apply, PiLp.sub_apply, aggPrecoder_apply]
      by_cases hbb' : b = b'
      · subst hbb'; simp
      · simp [hbb', Function.update_of_ne (Ne.symm hbb')]
    · rw [splitPrecoder_apply, Function.update_of_ne hg', aggPrecoder_apply]
      by_cases hbb' : b' = b <;> [subst hbb'; skip] <;> simp [*]
  rw [hw_eq]

private lemma exists_strict_decrease_of_agg_inv_grad (g : Fin G)
    {P : Matrix (Fin M × Fin B) (Fin M × Fin B) ℂ} (hP : P.PosDef)
    {Δw : Fin B → Fin G → EuclideanSpace ℂ (Fin M)}
    (hstep_eq : stackBsVec (fun b ↦ Δw b g) =
      P⁻¹.toEuclideanLin (lagrangianGradAgg H groupOf ω v w lam g))
    (hgrad : lagrangianGradAgg H groupOf ω v w lam g ≠ 0) :
    ∃ ε > 0, ∀ α ∈ Set.Ioo (0 : ℝ) ε,
      weightedSumMseLagrangian H groupOf σSq ρBs ω
        (fun b ↦ Function.update (w b) g (distBrUpdate α w Δw b g)) v lam <
        weightedSumMseLagrangian H groupOf σSq ρBs ω w v lam := by
  rcases (hasRealGrad_weightedSumMseLagrangian_lagrangianGradAgg H groupOf σSq ρBs ω w v lam g
    |>.exists_strict_decrease_inv_posDef hP hgrad) with ⟨ε, hε, hdec⟩
  refine ⟨ε, hε, fun α hα ↦ ?_⟩; have hstep := hdec α hα
  rw [← hstep_eq, splitPrecoder_update_aggPrecoder_sub_smul, Function.update_eq_self] at hstep
  rwa [show splitPrecoder (aggPrecoder w) = w from
    funext fun b' ↦ funext (splitPrecoder_aggPrecoder w b')] at hstep

/-- Distributed BR update strictly decreases `L` for small `α > 0` when `∇_{w_g} L ≠ 0`. -/
theorem distBrStep_exists_strict_decrease (g : Fin G)
    (hω : ∀ k : Fin K, 0 ≤ ω k) (hlam : ∀ b : Fin B, 0 < lam b)
    (hgrad : lagrangianGradAgg H groupOf ω v w lam g ≠ 0) :
    ∃ ε > 0, ∀ α ∈ Set.Ioo (0 : ℝ) ε,
      weightedSumMseLagrangian H groupOf σSq ρBs ω
        (fun b ↦ Function.update (w b) g
          (distBrUpdate α w (distBrStep H groupOf ω v w lam) b g)) v lam <
        weightedSumMseLagrangian H groupOf σSq ρBs ω w v lam :=
  exists_strict_decrease_of_agg_inv_grad H groupOf σSq ρBs ω w v lam g
    (brBlockCovMatrix_posDef H ω v lam hω hlam)
    (aggDistBrStep_eq_inv_grad H groupOf ω v w lam g hω hlam) hgrad

/-- Distributed BR-GS update strictly decreases `L` for small `α > 0` when `∇_{w_g} L ≠ 0`. -/
theorem distBrGsStep_exists_strict_decrease (g : Fin G) (hlam : ∀ b : Fin B, 0 < lam b)
    (hgrad : lagrangianGradAgg H groupOf ω v w lam g ≠ 0) :
    ∃ ε > 0, ∀ α ∈ Set.Ioo (0 : ℝ) ε,
      weightedSumMseLagrangian H groupOf σSq ρBs ω
        (fun b ↦ Function.update (w b) g
          (distBrUpdate α w (distBrGsStep H groupOf ω v w lam) b g)) v lam <
        weightedSumMseLagrangian H groupOf σSq ρBs ω w v lam :=
  exists_strict_decrease_of_agg_inv_grad H groupOf σSq ρBs ω w v lam g
    (brGsBlockCovMatrix_posDef H groupOf ω v lam hlam)
    (aggDistBrGsStep_eq_inv_grad H groupOf ω v w lam g hlam) hgrad

end DistributedBRCalculus

end Papers.arxiv_2211_07172

end
