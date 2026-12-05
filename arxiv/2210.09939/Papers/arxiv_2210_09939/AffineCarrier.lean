module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef Aserrar, Abdellatif Chahbi,
   Elhoucien Elqorachi, "A variant of Wilson's functional equation on semigroups",
   arXiv:2210.09939 (v1), https://arxiv.org/abs/2210.09939. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2210_09939.SemigroupCharacters

import PaperLib.Analysis.FunctionalEquation.ExponentialCauchy
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# The `(ax + b)` Topological Group Carrier and Character Classifications

This module constructs the orientation-preserving affine group `(ax + b)` (`a > 0`, `b ∈ ℝ`)
from Example 4.1 of Aserrar, Chahbi, and Elqorachi (*A variant of Wilson's functional equation on
semigroups*, `arXiv:2210.09939v1`, `youssef2.tex`, lines 438–483)
as the matrix subgroup `Papers.arxiv_2210_09939.affPosSubgroup` of
`Matrix.GeneralLinearGroup (Fin 2) ℝ`, defines its non-involutive automorphism
`Papers.arxiv_2210_09939.affPosSigma` scaling `b` by `2`, and classifies its continuous additive
maps and nonzero continuous multiplicative characters.

## Main declarations

- `Papers.arxiv_2210_09939.affPosMatrix`, `Papers.arxiv_2210_09939.affPosSubgroup`,
  `Papers.arxiv_2210_09939.mem_affPosSubgroup_iff`,
  `Papers.arxiv_2210_09939.affPosSubgroup_ext`, `Papers.arxiv_2210_09939.affPosMat`,
  `Papers.arxiv_2210_09939.affPosMat_apply_00`, `Papers.arxiv_2210_09939.affPosMat_apply_01`,
  `Papers.arxiv_2210_09939.affPosMat_apply_10`, `Papers.arxiv_2210_09939.affPosMat_apply_11`,
  `Papers.arxiv_2210_09939.affPosMat_mul`, `Papers.arxiv_2210_09939.affPosMat_one`,
  `Papers.arxiv_2210_09939.affPosMat_inv`, `Papers.arxiv_2210_09939.affPosMat_eta`,
  `Papers.arxiv_2210_09939.continuous_affPosMat`,
  `Papers.arxiv_2210_09939.continuous_affPosEntry00`,
  `Papers.arxiv_2210_09939.continuous_affPosEntry01`:
  the matrix subgroup carrier, constructors, algebraic operations, and coordinate continuity.
- `Papers.arxiv_2210_09939.affPosSigma`, `Papers.arxiv_2210_09939.affPosSigma_apply`,
  `Papers.arxiv_2210_09939.affPosSigma_symm_apply`,
  `Papers.arxiv_2210_09939.affPosSigma_not_involutive`:
  the non-involutive automorphism `(a, b) ↦ (a, 2 * b)`.
- `Papers.arxiv_2210_09939.ofReal_cpow_eq_cexp_mul_log`,
  `Papers.arxiv_2210_09939.affPos_isMulAdditive_iff_of_continuous`,
  `Papers.arxiv_2210_09939.affPos_isMultiplicative_iff_of_continuous`:
  classification of continuous additive and nonzero continuous multiplicative functions.

## Source correspondence

- `youssef2.tex` (`arXiv:2210.09939v1`, Section 4, Example 4.1,
  lines 438–483).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_09939

section AffPos

/-- The `2 × 2` real matrix `[[a, b], [0, 1]]` representing the affine map `x ↦ a * x + b`. -/
def affPosMatrix (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => 0
    | 1, 1 => 1

private theorem affPosMatrix_mul (a₁ b₁ a₂ b₂ : ℝ) :
    affPosMatrix a₁ b₁ * affPosMatrix a₂ b₂ = affPosMatrix (a₁ * a₂) (a₁ * b₂ + b₁) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, affPosMatrix]

private theorem affPosMatrix_one : affPosMatrix 1 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem continuous_affPosMatrix {X : Type*} [TopologicalSpace X] {fa fb : X → ℝ}
    (ha : Continuous fa) (hb : Continuous fb) :
    Continuous (fun x ↦ affPosMatrix (fa x) (fb x)) := by
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · exact ha
  · exact hb
  · exact continuous_const
  · exact continuous_const

/-- The `(ax + b)` group of orientation-preserving affine transformations of `ℝ`, realized as the
subgroup of `Matrix.GeneralLinearGroup (Fin 2) ℝ` consisting of matrices `[[a, b], [0, 1]]` with
`0 < a` and `b ∈ ℝ`. -/
def affPosSubgroup : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ) where
  carrier := { g | 0 < (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ∧
    (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 ∧
    (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 }
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    rcases hg with ⟨hg00, hg10, hg11⟩
    rcases hh with ⟨hh00, hh10, hh11⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hh10, mul_zero, add_zero]
      exact mul_pos hg00 hh00
    · simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hg10, hg11, hh10]
      ring
    · simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hg10, hg11, hh11]
      ring
  inv_mem' {g} hg := by
    rcases hg with ⟨hg00, hg10, hg11⟩
    have hmul := Units.inv_mul g
    have h00 :
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 *
          (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 := by
      have h := congrFun (congrFun hmul 0) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, hg10, mul_zero,
        add_zero] at h
      exact h
    have h10 :
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by
      have h := congrFun (congrFun hmul 1) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), hg10, mul_zero, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hg00.ne'
    have h11 :
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 := by
      have h := congrFun (congrFun hmul 1) 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, h10, zero_mul, zero_add,
        hg11, mul_one] at h
      exact h
    refine ⟨?_, h10, h11⟩
    nlinarith

/-- Membership characterization for `Papers.arxiv_2210_09939.affPosSubgroup`. -/
@[simp, grind =]
theorem mem_affPosSubgroup_iff {g : Matrix.GeneralLinearGroup (Fin 2) ℝ} :
    g ∈ affPosSubgroup ↔
      0 < (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ∧
      (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 ∧
      (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 :=
  Iff.rfl

/-- Two elements of `Papers.arxiv_2210_09939.affPosSubgroup` are equal if their `(0, 0)` and
`(0, 1)` matrix entries agree. -/
@[ext]
theorem affPosSubgroup_ext {g h : affPosSubgroup}
    (h00 : ((g : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 =
      ((h : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0)
    (h01 : ((g : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 =
      ((h : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1) :
    g = h := by
  have hg := mem_affPosSubgroup_iff.mp g.2
  have hh := mem_affPosSubgroup_iff.mp h.2
  apply Subtype.ext
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact hg.2.1.trans hh.2.1.symm
  · exact hg.2.2.trans hh.2.2.symm

/-- Construct the element `[[a, b], [0, 1]]` of `Papers.arxiv_2210_09939.affPosSubgroup` for
`0 < a` and `b : ℝ`. -/
noncomputable def affPosMat (a : ℝ) (ha : 0 < a) (b : ℝ) : affPosSubgroup :=
  ⟨⟨affPosMatrix a b, affPosMatrix a⁻¹ (-a⁻¹ * b),
    by
      rw [affPosMatrix_mul, mul_inv_cancel₀ ha.ne', ← affPosMatrix_one]
      congr 1
      have hmul : a * (-a⁻¹ * b) = -(a * a⁻¹) * b := by ring
      rw [hmul, mul_inv_cancel₀ ha.ne']
      ring,
    by
      rw [affPosMatrix_mul, inv_mul_cancel₀ ha.ne', ← affPosMatrix_one]
      congr 1
      ring⟩,
   ha, rfl, rfl⟩

@[simp, grind =]
theorem affPosMat_apply_00 (a : ℝ) (ha : 0 < a) (b : ℝ) :
    ((affPosMat a ha b : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 =
      a := by
  rfl

@[simp, grind =]
theorem affPosMat_apply_01 (a : ℝ) (ha : 0 < a) (b : ℝ) :
    ((affPosMat a ha b : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 =
      b := by
  rfl

@[simp, grind =]
theorem affPosMat_apply_10 (a : ℝ) (ha : 0 < a) (b : ℝ) :
    ((affPosMat a ha b : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 =
      0 := by
  rfl

@[simp, grind =]
theorem affPosMat_apply_11 (a : ℝ) (ha : 0 < a) (b : ℝ) :
    ((affPosMat a ha b : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
      1 := by
  rfl

/-- Multiplication formula in `Papers.arxiv_2210_09939.affPosSubgroup`:
`affPosMat a₁ ha₁ b₁ * affPosMat a₂ ha₂ b₂ = affPosMat (a₁ * a₂) _ (a₁ * b₂ + b₁)`. -/
@[simp]
theorem affPosMat_mul (a₁ : ℝ) (ha₁ : 0 < a₁) (b₁ : ℝ) (a₂ : ℝ) (ha₂ : 0 < a₂) (b₂ : ℝ) :
    affPosMat a₁ ha₁ b₁ * affPosMat a₂ ha₂ b₂ =
      affPosMat (a₁ * a₂) (mul_pos ha₁ ha₂) (a₁ * b₂ + b₁) := by
  ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Identity element of `Papers.arxiv_2210_09939.affPosSubgroup` as
`affPosMat 1 one_pos 0`. -/
@[simp]
theorem affPosMat_one : affPosMat 1 one_pos 0 = 1 := by
  ext <;> simp

/-- Inverse formula in `Papers.arxiv_2210_09939.affPosSubgroup`:
`(affPosMat a ha b)⁻¹ = affPosMat a⁻¹ (inv_pos.mpr ha) (-a⁻¹ * b)`. -/
@[simp]
theorem affPosMat_inv (a : ℝ) (ha : 0 < a) (b : ℝ) :
    (affPosMat a ha b)⁻¹ = affPosMat a⁻¹ (inv_pos.mpr ha) (-a⁻¹ * b) := by
  apply mul_left_cancel (a := affPosMat a ha b)
  rw [mul_inv_cancel, affPosMat_mul, ← affPosMat_one]
  ext
  · simp [mul_inv_cancel₀ ha.ne']
  · simp only [affPosMat_apply_01]
    have hmul : a * (-a⁻¹ * b) = -(a * a⁻¹) * b := by ring
    rw [hmul, mul_inv_cancel₀ ha.ne']
    ring

/-- Every element `g : Papers.arxiv_2210_09939.affPosSubgroup` is equal to
`affPosMat g₀₀ _ g₀₁`. -/
theorem affPosMat_eta (g : affPosSubgroup) :
    affPosMat
      (((g : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0)
      (mem_affPosSubgroup_iff.mp g.2).1
      (((g : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1) = g := by
  ext <;> simp

/-- Extracting the `(0, 0)` entry of `Papers.arxiv_2210_09939.affPosSubgroup` is
continuous. -/
theorem continuous_affPosEntry00 :
    Continuous (fun g : affPosSubgroup ↦
      ((g : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0) :=
  (Units.continuous_val.comp continuous_subtype_val).matrix_elem 0 0

/-- Extracting the `(0, 1)` entry of `Papers.arxiv_2210_09939.affPosSubgroup` is
continuous. -/
theorem continuous_affPosEntry01 :
    Continuous (fun g : affPosSubgroup ↦
      ((g : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1) :=
  (Units.continuous_val.comp continuous_subtype_val).matrix_elem 0 1

/-- The parametrization `((a : { a : ℝ // 0 < a }), b) ↦ affPosMat a.1 a.2 b` is continuous. -/
theorem continuous_affPosMat :
    Continuous (fun p : { a : ℝ // 0 < a } × ℝ ↦ affPosMat p.1.1 p.1.2 p.2) := by
  refine Continuous.subtype_mk ?_ _
  rw [Units.continuous_iff]
  have ha : Continuous (fun p : { a : ℝ // 0 < a } × ℝ ↦ p.1.1) :=
    continuous_subtype_val.comp continuous_fst
  have hainv : Continuous (fun p : { a : ℝ // 0 < a } × ℝ ↦ (p.1.1)⁻¹) :=
    Continuous.inv₀ ha fun p ↦ p.1.2.ne'
  refine ⟨continuous_affPosMatrix ha continuous_snd, ?_⟩
  exact continuous_affPosMatrix hainv (hainv.neg.mul continuous_snd)

/-- The automorphism `σ` of `Papers.arxiv_2210_09939.affPosSubgroup` sending `[[a, b], [0, 1]]`
to `[[a, 2 * b], [0, 1]]`. -/
noncomputable def affPosSigma : affPosSubgroup ≃* affPosSubgroup where
  toFun g := affPosMat
    (((g : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0)
    (mem_affPosSubgroup_iff.mp g.2).1
    (2 * ((g : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1)
  invFun g := affPosMat
    (((g : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0)
    (mem_affPosSubgroup_iff.mp g.2).1
    (((g : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 / 2)
  left_inv g := by
    ext <;> simp
  right_inv g := by
    ext
    · simp
    · simp; ring
  map_mul' g h := by
    have hg := mem_affPosSubgroup_iff.mp g.2
    have hh := mem_affPosSubgroup_iff.mp h.2
    ext
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hh.2.1]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hh.2.2]
      ring

/-- Action of `Papers.arxiv_2210_09939.affPosSigma` on `affPosMat a ha b`. -/
@[simp, grind =]
theorem affPosSigma_apply (a : ℝ) (ha : 0 < a) (b : ℝ) :
    affPosSigma (affPosMat a ha b) = affPosMat a ha (2 * b) := by
  rfl

/-- Action of `Papers.arxiv_2210_09939.affPosSigma.symm` on `affPosMat a ha b`. -/
@[simp, grind =]
theorem affPosSigma_symm_apply (a : ℝ) (ha : 0 < a) (b : ℝ) :
    affPosSigma.symm (affPosMat a ha b) = affPosMat a ha (b / 2) := by
  rfl

/-- The automorphism `Papers.arxiv_2210_09939.affPosSigma` is not involutive: applying it twice
to `affPosMat 1 one_pos 1` does not return `affPosMat 1 one_pos 1`. -/
theorem affPosSigma_not_involutive :
    affPosSigma (affPosSigma (affPosMat 1 one_pos 1)) ≠ affPosMat 1 one_pos 1 := by
  intro h
  have h01 := congrArg
    (fun g : affPosSubgroup ↦
      ((g : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1) h
  norm_num at h01

/-- For `0 < a` and `lam : ℂ`, the complex power `(a : ℂ) ^ lam` equals
`Complex.exp (lam * (Real.log a : ℂ))`. -/
theorem ofReal_cpow_eq_cexp_mul_log {a : ℝ} (ha : 0 < a) (lam : ℂ) :
    (a : ℂ) ^ lam = Complex.exp (lam * (Real.log a : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'),
    ← Complex.ofReal_log ha.le, mul_comm]

private theorem affPos_conj_trans (b : ℝ) :
    affPosMat 2 two_pos 0 * affPosMat 1 one_pos b * (affPosMat 2 two_pos 0)⁻¹ =
      affPosMat 1 one_pos (2 * b) := by
  rw [affPosMat_inv, affPosMat_mul, affPosMat_mul]
  ext <;> simp

private theorem continuousOn_Ioi_add_mul_eq_mul_log {f : ℝ → ℂ}
    (hf : ∀ x > 0, ∀ y > 0, f (x * y) = f x + f y)
    (hcont : ContinuousOn f (Set.Ioi 0)) :
    ∃ c : ℂ, ∀ x > 0, f x = c * (Real.log x : ℂ) := by
  let g : ℝ →+ ℂ :=
    { toFun := fun t ↦ f (Real.exp t)
      map_zero' := by
        have h := hf 1 one_pos 1 one_pos
        simp only [mul_one, Real.exp_zero] at h ⊢
        linear_combination -h
      map_add' := fun s t ↦ by
        rw [Real.exp_add]
        exact hf (Real.exp s) (Real.exp_pos s) (Real.exp t) (Real.exp_pos t) }
  have hg_cont : Continuous g :=
    hcont.comp_continuous Real.continuous_exp (fun t ↦ Real.exp_pos t)
  let L : ℝ →L[ℝ] ℂ := g.toRealLinearMap hg_cont
  refine ⟨L 1, fun x hx ↦ ?_⟩
  have hlog : L (Real.log x) = f x := by
    change (g.toRealLinearMap hg_cont) (Real.log x) = f x
    rw [AddMonoidHom.coe_toRealLinearMap]
    change f (Real.exp (Real.log x)) = f x
    rw [Real.exp_log hx]
  have hL : L (Real.log x) = Real.log x • L 1 := by
    calc
      L (Real.log x) = L (Real.log x • (1 : ℝ)) := by simp [smul_eq_mul]
      _ = Real.log x • L 1 := L.map_smul (Real.log x) 1
  rw [← hlog, hL, Complex.real_smul, mul_comm]

private theorem continuousOn_Ioi_mul_eq_exp_log {φ : ℝ → ℂ}
    (hφ : ∀ x > 0, ∀ y > 0, φ (x * y) = φ x * φ y)
    (hne : ∃ x > 0, φ x ≠ 0) (hcont : ContinuousOn φ (Set.Ioi 0)) :
    ∃ c : ℂ, ∀ x > 0, φ x = Complex.exp (c * (Real.log x : ℂ)) := by
  let ψ : ℝ → ℂ := fun t ↦ φ (Real.exp t)
  have hψ_mul : Complex.IsExponentialCauchy ψ := fun s t ↦ by
    dsimp [ψ]
    rw [Real.exp_add]
    exact hφ (Real.exp s) (Real.exp_pos s) (Real.exp t) (Real.exp_pos t)
  have hψ_cont : Continuous ψ :=
    hcont.comp_continuous Real.continuous_exp (fun t ↦ Real.exp_pos t)
  have hψ_ne : ¬ ∀ t : ℝ, ψ t = 0 := by
    obtain ⟨x₀, hx₀_pos, hx₀_ne⟩ := hne
    intro h0
    apply hx₀_ne
    have ht := h0 (Real.log x₀)
    dsimp [ψ] at ht
    rwa [Real.exp_log hx₀_pos] at ht
  have hclass :=
    Complex.IsExponentialCauchy.eq_zero_or_exists_eq_exp_of_continuous hψ_mul hψ_cont
  obtain ⟨c, hc⟩ := hclass.resolve_left hψ_ne
  refine ⟨c, fun x hx ↦ ?_⟩
  have hx_eq := hc (Real.log x)
  dsimp [ψ] at hx_eq
  rwa [Real.exp_log hx] at hx_eq

/-- Classification of continuous additive functions on the `(ax + b)` group: a continuous map
`A : affPosSubgroup → ℂ` satisfies `IsMulAdditive A` if and only if
`A (affPosMat a ha b) = c * (Real.log a : ℂ)` for some constant `c : ℂ`. -/
theorem affPos_isMulAdditive_iff_of_continuous {A : affPosSubgroup → ℂ} (hcont : Continuous A) :
    IsMulAdditive A ↔
      ∃ c : ℂ, ∀ a (ha : 0 < a) b, A (affPosMat a ha b) = c * (Real.log a : ℂ) := by
  constructor
  · intro hA
    have htrans_half : ∀ b : ℝ, A (affPosMat 1 one_pos b) = 0 := by
      intro b
      have hconj := congrArg A (affPos_conj_trans b)
      have hab := hA.isAbelian
      rw [hab.1 _ (affPosMat 2 two_pos 0)⁻¹, ← mul_assoc, inv_mul_cancel, one_mul] at hconj
      have h2 := hA (affPosMat 1 one_pos b) (affPosMat 1 one_pos b)
      have hmat : affPosMat 1 one_pos b * affPosMat 1 one_pos b =
          affPosMat 1 one_pos (2 * b) := by
        rw [affPosMat_mul]
        ext
        · simp
        · simp; ring
      rw [hmat, ← hconj] at h2
      linear_combination -h2
    let f : ℝ → ℂ := fun a ↦ if ha : 0 < a then A (affPosMat a ha 0) else 0
    have hf_mul : ∀ x > 0, ∀ y > 0, f (x * y) = f x + f y := by
      intro x hx y hy
      have hxy : 0 < x * y := mul_pos hx hy
      simp only [f, dite_eq_left hx, dite_eq_left hy, dite_eq_left hxy]
      rw [← hA (affPosMat x hx 0) (affPosMat y hy 0), affPosMat_mul]
      congr 1
      ext <;> simp
    have hf_cont : ContinuousOn f (Set.Ioi 0) := by
      have hsub : Continuous (fun a : Set.Ioi (0 : ℝ) ↦ A (affPosMat a.1 a.2 0)) :=
        hcont.comp (continuous_affPosMat.comp (continuous_id.prodMk continuous_const))
      rw [continuousOn_iff_continuous_domRestrict]
      refine hsub.congr fun a ↦ ?_
      have ha : 0 < a.1 := a.2
      simp only [Set.domRestrict_apply, f, dite_eq_left ha]
    obtain ⟨c, hc⟩ := continuousOn_Ioi_add_mul_eq_mul_log hf_mul hf_cont
    refine ⟨c, fun a ha b ↦ ?_⟩
    have hdecomp : affPosMat a ha b = affPosMat 1 one_pos b * affPosMat a ha 0 := by
      rw [affPosMat_mul]
      ext <;> simp
    rw [hdecomp, hA, htrans_half b, zero_add]
    have hfa := hc a ha
    simpa only [f, dite_eq_left ha] using hfa
  · rintro ⟨c, hc⟩ x y
    have hx := (mem_affPosSubgroup_iff.mp x.2).1
    have hy := (mem_affPosSubgroup_iff.mp y.2).1
    rw [← affPosMat_eta x, ← affPosMat_eta y]
    rw [affPosMat_mul, hc, hc, hc, Real.log_mul hx.ne' hy.ne', Complex.ofReal_add, mul_add]

/-- Classification of nonzero continuous multiplicative functions on the `(ax + b)` group: for a
nonzero continuous map `χ : affPosSubgroup → ℂ`, `IsMultiplicative χ` holds if and only if
`χ (affPosMat a ha b) = (a : ℂ) ^ lam` for some `lam : ℂ`. -/
theorem affPos_isMultiplicative_iff_of_continuous {χ : affPosSubgroup → ℂ}
    (hcont : Continuous χ) (hne : χ ≠ 0) :
    IsMultiplicative χ ↔
      ∃ lam : ℂ, ∀ a (ha : 0 < a) b, χ (affPosMat a ha b) = (a : ℂ) ^ lam := by
  constructor
  · intro hχ
    obtain ⟨g₀, hg₀⟩ := Function.ne_iff.mp hne
    have h1 : χ 1 = 1 := by
      have h : χ g₀ * χ 1 = χ g₀ * 1 := by rw [← hχ g₀ 1, mul_one, mul_one]
      exact mul_left_cancel₀ hg₀ h
    have hne_zero : ∀ g : affPosSubgroup, χ g ≠ 0 := by
      intro g hg
      have h := hχ g g⁻¹
      rw [mul_inv_cancel, h1, hg, zero_mul] at h
      exact one_ne_zero h
    have htrans : ∀ b : ℝ, χ (affPosMat 1 one_pos b) = 1 := by
      intro b
      have hconj := congrArg χ (affPos_conj_trans b)
      have hab := hχ.isAbelian
      rw [hab.1 _ (affPosMat 2 two_pos 0)⁻¹, ← mul_assoc, inv_mul_cancel, one_mul] at hconj
      have h2 := hχ (affPosMat 1 one_pos b) (affPosMat 1 one_pos b)
      have hmat : affPosMat 1 one_pos b * affPosMat 1 one_pos b =
          affPosMat 1 one_pos (2 * b) := by
        rw [affPosMat_mul]
        ext
        · simp
        · simp; ring
      rw [hmat, ← hconj] at h2
      have hcancel : χ (affPosMat 1 one_pos b) * χ (affPosMat 1 one_pos b) =
          χ (affPosMat 1 one_pos b) * 1 := by
        rw [← h2, mul_one]
      exact mul_left_cancel₀ (hne_zero _) hcancel
    let φ : ℝ → ℂ := fun a ↦ if ha : 0 < a then χ (affPosMat a ha 0) else 0
    have hφ_mul : ∀ x > 0, ∀ y > 0, φ (x * y) = φ x * φ y := by
      intro x hx y hy
      have hxy : 0 < x * y := mul_pos hx hy
      simp only [φ, dite_eq_left hx, dite_eq_left hy, dite_eq_left hxy]
      rw [← hχ (affPosMat x hx 0) (affPosMat y hy 0), affPosMat_mul]
      congr 1
      ext <;> simp
    have hφ_ne : ∃ x > 0, φ x ≠ 0 := by
      refine ⟨1, one_pos, ?_⟩
      simp only [φ, dite_eq_left one_pos, affPosMat_one, h1]
      exact one_ne_zero
    have hφ_cont : ContinuousOn φ (Set.Ioi 0) := by
      have hsub : Continuous (fun a : Set.Ioi (0 : ℝ) ↦ χ (affPosMat a.1 a.2 0)) :=
        hcont.comp (continuous_affPosMat.comp (continuous_id.prodMk continuous_const))
      rw [continuousOn_iff_continuous_domRestrict]
      refine hsub.congr fun a ↦ ?_
      have ha : 0 < a.1 := a.2
      simp only [Set.domRestrict_apply, φ, dite_eq_left ha]
    obtain ⟨lam, hlam⟩ := continuousOn_Ioi_mul_eq_exp_log hφ_mul hφ_ne hφ_cont
    refine ⟨lam, fun a ha b ↦ ?_⟩
    have hdecomp : affPosMat a ha b = affPosMat 1 one_pos b * affPosMat a ha 0 := by
      rw [affPosMat_mul]
      ext <;> simp
    rw [hdecomp, hχ, htrans b, one_mul, ofReal_cpow_eq_cexp_mul_log ha lam]
    simpa only [φ, dite_eq_left ha] using hlam a ha
  · rintro ⟨lam, hlam⟩ x y
    have hx := (mem_affPosSubgroup_iff.mp x.2).1
    have hy := (mem_affPosSubgroup_iff.mp y.2).1
    rw [← affPosMat_eta x, ← affPosMat_eta y]
    rw [affPosMat_mul, hlam, hlam, hlam, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg hx.le hy.le lam]

end AffPos

end Papers.arxiv_2210_09939
