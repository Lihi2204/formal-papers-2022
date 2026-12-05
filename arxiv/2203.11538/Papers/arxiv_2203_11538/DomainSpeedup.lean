module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadej Kanduc, "Isoparametric singularity
   extraction technique for 3D potential problems in BEM", arXiv:2203.11538,
   https://arxiv.org/abs/2203.11538, DOI: https://doi.org/10.1016/j.cma.2022.115271. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.BSpline
public import PaperLib.NumericalAnalysis.Quadrature.DuffyTransform
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2203_11538.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Regularization Splittings, Lookup-Table Domain Reductions, and Appendix A FTC

Formalization of Sections 2.3–2.4 and the Appendix A introduction of Kanduč's isoparametric
3D BEM paper (`arXiv:2203.11538`), using standard Lean axioms.

## Main declarations

- `integral_sub_splitting`, `integral_div_splitting`: Subtraction and division splittings.
- `exists_poly_eq_bspline_basis_on_Ico`, `exists_mvPoly_eq_tensorBasis_on_cell`,
  `nurbsSurface`, `nurbsSurface_mem_convexHull`: B-spline polynomial-piece decomposition
  and NURBS surface enclosure (Section 2.3 Remark).
- `rectIntegral`, `formNegB`, `rectIntegral_case_interior`, `rectIntegral_case_edge`,
  `rectIntegral_case_corner`, `rectIntegral_case_aligned_exterior`,
  `rectIntegral_case_general_exterior`, `rectIntegral_unit_square_scaling`: Five-case
  rectangle lookup-table decomposition and unit-square scaling (Section 2.4.1).
- `triIntegral`, `triSignedIntegral`, `triIntegral_eq_setIntegral_openTri`,
  `triSignedIntegral_decomp_origin`, `triIntegral_case_interior`, `triIntegral_case_edge`,
  `triIntegral_case_corner`, `triIntegral_case_exterior_edge`,
  `triIntegral_case_exterior_corner`, `triPullbackForm`, `triIntegral_origin_pullback`,
  `binom_product_expansion`, `eqn_tri_lookup_L1073_disproof`,
  `eqn_tri_lookup_L1073_factor_disproof`, `eqn_tri_lookup_repaired`: Five-case signed-area
  triangle decomposition, pullback, binomial expansion, erratum disproofs, and sharp repair.
- `rectangle_ftc_formula`, `triangle_ftc_formula`: Appendix A rectangle and triangle FTC.
-/

public section

open MeasureTheory
open scoped Polynomial

namespace Papers.arxiv_2203_11538

/-! ### Section 2.3: Singularity Subtraction, Division, and B-Spline Decomposition -/

private lemma ae_ne_zero_real : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by
  rw [MeasureTheory.ae_iff]; simp

/-- Singularity subtraction splitting on `[a₁, b₁] × [a₂, b₂]` (Section 2.3). -/
theorem integral_sub_splitting (K : SingularKernelSeries) (n : ℕ)
    (s : EuclideanSpace ℝ (Fin 2)) (B v : EuclideanSpace ℝ (Fin 2) → ℝ) (a₁ b₁ a₂ b₂ : ℝ)
    (hsub_x : ∀ y ∈ Set.uIoc a₂ b₂, y ≠ 0 →
      IntervalIntegrable (fun x ↦ K.subRegularized n (mkVec2 x y) *
        B (s - mkVec2 x y) * v (s - mkVec2 x y)) volume a₁ b₁)
    (htrunc_x : ∀ y ∈ Set.uIoc a₂ b₂, y ≠ 0 →
      IntervalIntegrable (fun x ↦ K.truncKernel n (mkVec2 x y) *
        B (s - mkVec2 x y) * v (s - mkVec2 x y)) volume a₁ b₁)
    (hsub_y : IntervalIntegrable (fun y ↦ ∫ x in a₁..b₁, K.subRegularized n (mkVec2 x y) *
        B (s - mkVec2 x y) * v (s - mkVec2 x y)) volume a₂ b₂)
    (htrunc_y : IntervalIntegrable (fun y ↦ ∫ x in a₁..b₁, K.truncKernel n (mkVec2 x y) *
        B (s - mkVec2 x y) * v (s - mkVec2 x y)) volume a₂ b₂) :
    (1 / (4 * Real.pi)) * (∫ y in a₂..b₂, ∫ x in a₁..b₁,
        K.fullKernel (mkVec2 x y) * B (s - mkVec2 x y) * v (s - mkVec2 x y)) =
      (1 / (4 * Real.pi)) * (∫ y in a₂..b₂, ∫ x in a₁..b₁,
        K.subRegularized n (mkVec2 x y) * B (s - mkVec2 x y) * v (s - mkVec2 x y)) +
      (1 / (4 * Real.pi)) * (∫ y in a₂..b₂, ∫ x in a₁..b₁,
        K.truncKernel n (mkVec2 x y) * B (s - mkVec2 x y) * v (s - mkVec2 x y)) := by
  rw [← mul_add, ← intervalIntegral.integral_add hsub_y htrunc_y]
  congr 1; refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_ne_zero_real] with y hy0 hy
  rw [← intervalIntegral.integral_add (hsub_x y hy hy0) (htrunc_x y hy hy0)]
  congr 1; ext x
  have hne : mkVec2 x y ≠ 0 := (ne_zero_iff_coords _).mpr (Or.inr (by simpa using hy0))
  rw [K.subRegularized_def, ite_eq_right_iff.mpr (fun h ↦ (hne h).elim)]; ring

/-- Singularity division splitting on `[a₁, b₁] × [a₂, b₂]` (Section 2.3). -/
theorem integral_div_splitting (K : SingularKernelSeries) (n : ℕ)
    (s : EuclideanSpace ℝ (Fin 2)) (B v : EuclideanSpace ℝ (Fin 2) → ℝ) (a₁ b₁ a₂ b₂ : ℝ)
    (htrunc_ne : ∀ y ∈ Set.uIoc a₂ b₂, y ≠ 0 → ∀ x ∈ Set.uIoc a₁ b₁,
      K.truncKernel n (mkVec2 x y) ≠ 0) :
    (1 / (4 * Real.pi)) * (∫ y in a₂..b₂, ∫ x in a₁..b₁,
        K.fullKernel (mkVec2 x y) * B (s - mkVec2 x y) * v (s - mkVec2 x y)) =
      (1 / (4 * Real.pi)) * (∫ y in a₂..b₂, ∫ x in a₁..b₁,
        K.truncKernel n (mkVec2 x y) *
          (B (s - mkVec2 x y) * v (s - mkVec2 x y) * K.divRegularized n (mkVec2 x y))) := by
  congr 1; refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_ne_zero_real] with y hy0 hy
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx ↦ ?_)
  have hne : mkVec2 x y ≠ 0 := (ne_zero_iff_coords _).mpr (Or.inr (by simpa using hy0))
  have ht : K.truncKernel n (mkVec2 x y) ≠ 0 := htrunc_ne y hy hy0 x hx
  rw [K.divRegularized_def, ite_eq_right_iff.mpr (fun h ↦ (hne h).elim)]
  field_simp [ht]

/-- On any knot span `[k j, k (j + 1))` of a monotone knot vector `k`, every B-spline basis
function `BSpline.basis k p i` restricts to a polynomial of degree at most `p`. -/
theorem exists_poly_eq_bspline_basis_on_Ico {k : ℕ → ℝ} (hk : Monotone k) (p i j : ℕ) :
    ∃ P : ℝ[X], P.natDegree ≤ p ∧
      ∀ x ∈ Set.Ico (k j) (k (j + 1)), BSpline.basis k p i x = P.eval x := by
  induction p generalizing i with
  | zero =>
    by_cases hij : i = j
    · subst hij; refine ⟨1, by simp, fun x hx ↦ ?_⟩
      rw [BSpline.basis_zero_apply, ite_eq_left_iff.mpr (fun h ↦ (h ⟨hx.1, hx.2⟩).elim),
        Polynomial.eval_one]
    · refine ⟨0, by simp, fun x hx ↦ ?_⟩
      rw [BSpline.basis_zero_apply, Polynomial.eval_zero, ite_eq_right_iff]
      intro hmem; rcases lt_or_gt_of_ne hij with hlt | hgt
      · linarith [hk (Nat.succ_le_of_lt hlt), hx.1, hmem.2]
      · linarith [hk (Nat.succ_le_of_lt hgt), hx.2, hmem.1]
  | succ p ih =>
    obtain ⟨P₁, hdeg₁, hP₁⟩ := ih i
    obtain ⟨P₂, hdeg₂, hP₂⟩ := ih (i + 1)
    let L₁ : ℝ[X] := if k (i + p + 1) = k i then 0 else
      Polynomial.C (1 / (k (i + p + 1) - k i)) * (Polynomial.X - Polynomial.C (k i))
    let L₂ : ℝ[X] := if k (i + p + 2) = k (i + 1) then 0 else
      Polynomial.C (1 / (k (i + p + 2) - k (i + 1))) * (Polynomial.C (k (i + p + 2)) - Polynomial.X)
    have hL₁ : L₁.natDegree ≤ 1 := by
      dsimp [L₁]; split_ifs
      · simp
      · exact le_trans Polynomial.natDegree_mul_le
          (le_trans (Nat.add_le_add_left (Polynomial.natDegree_sub_le _ _) _) (by simp))
    have hL₂ : L₂.natDegree ≤ 1 := by
      dsimp [L₂]; split_ifs
      · simp
      · exact le_trans Polynomial.natDegree_mul_le
          (le_trans (Nat.add_le_add_left (Polynomial.natDegree_sub_le _ _) _) (by simp))
    refine ⟨L₁ * P₁ + L₂ * P₂, ?_, fun x hx ↦ ?_⟩
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · exact le_trans Polynomial.natDegree_mul_le (by omega)
      · exact le_trans Polynomial.natDegree_mul_le (by omega)
    · rw [BSpline.basis_succ_apply, hP₁ x hx, hP₂ x hx]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, L₁, L₂]
      split_ifs <;> simp [div_eq_mul_inv, mul_comm, mul_assoc]

/-- Tensor-product B-spline basis functions restrict on every knot cell to bivariate polynomials
of total degree at most `p₁ + p₂` (Section 2.3 Remark). -/
theorem exists_mvPoly_eq_tensorBasis_on_cell {k₁ k₂ : ℕ → ℝ} (hk₁ : Monotone k₁)
    (hk₂ : Monotone k₂) (p₁ p₂ i₁ i₂ j₁ j₂ : ℕ) :
    ∃ P : MvPolynomial (Fin 2) ℝ, P.totalDegree ≤ p₁ + p₂ ∧
      ∀ x ∈ Set.Ico (k₁ j₁) (k₁ (j₁ + 1)), ∀ y ∈ Set.Ico (k₂ j₂) (k₂ (j₂ + 1)),
        BSpline.tensorBasis (BSpline.basis k₁ p₁) (BSpline.basis k₂ p₂) (i₁, i₂) (x, y) =
          MvPolynomial.eval ![x, y] P := by
  obtain ⟨P₁, hdeg₁, hP₁⟩ := exists_poly_eq_bspline_basis_on_Ico hk₁ p₁ i₁ j₁
  obtain ⟨P₂, hdeg₂, hP₂⟩ := exists_poly_eq_bspline_basis_on_Ico hk₂ p₂ i₂ j₂
  let Q₁ : MvPolynomial (Fin 2) ℝ := Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) P₁
  let Q₂ : MvPolynomial (Fin 2) ℝ := Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) P₂
  have htd : ∀ (a : Fin 2) (P : ℝ[X]),
      (Polynomial.aeval (MvPolynomial.X a) P : MvPolynomial (Fin 2) ℝ).totalDegree ≤
        P.natDegree := by
    intro a P
    conv_lhs => rw [P.as_sum_support, map_sum]
    have hsum_td : ∀ (s : Finset ℕ) (f : ℕ → MvPolynomial (Fin 2) ℝ) (N : ℕ),
        (∀ d ∈ s, (f d).totalDegree ≤ N) → (∑ d ∈ s, f d).totalDegree ≤ N := by
      intro s f N hN
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert d s hd ih =>
        rw [Finset.sum_insert hd]
        exact le_trans (MvPolynomial.totalDegree_add _ _)
          (max_le (hN d (Finset.mem_insert_self _ _))
            (ih fun d' hd' ↦ hN d' (Finset.mem_insert_of_mem hd')))
    refine hsum_td P.support _ P.natDegree fun d hd ↦ ?_
    rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
    calc (MvPolynomial.C (P.coeff d) * MvPolynomial.X a ^ d).totalDegree
        ≤ (MvPolynomial.C (P.coeff d)).totalDegree + (MvPolynomial.X a ^ d).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
      _ = d := by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow, zero_add]
      _ ≤ P.natDegree := Polynomial.le_natDegree_of_mem_supp d hd
  refine ⟨Q₁ * Q₂, le_trans (MvPolynomial.totalDegree_mul Q₁ Q₂)
    (Nat.add_le_add (le_trans (htd 0 P₁) hdeg₁) (le_trans (htd 1 P₂) hdeg₂)), fun x hx y hy ↦ ?_⟩
  rw [BSpline.tensorBasis_apply, hP₁ x hx, hP₂ y hy, map_mul]
  have hev : ∀ (a : Fin 2) (P : ℝ[X]),
      MvPolynomial.eval ![x, y] (Polynomial.aeval (MvPolynomial.X a) P) = P.eval (![x, y] a) := by
    intro a P
    have h1 := Polynomial.aeval_algHom_apply (MvPolynomial.aeval ![x, y]) (MvPolynomial.X a) P
    simpa [MvPolynomial.aeval_X, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using h1.symm
  rw [hev 0 P₁, hev 1 P₂]; rfl

/-- NURBS parametric surface `σ : ℝ × ℝ → ℝ³` built on clamped tensor-product B-splines. -/
noncomputable def nurbsSurface {n₁ n₂ : ℕ} (k₁ k₂ : ℕ → ℝ) (p₁ p₂ : ℕ)
    (w : Fin (n₁ + 1) × Fin (n₂ + 1) → ℝ)
    (ctrl : Fin (n₁ + 1) × Fin (n₂ + 1) → EuclideanSpace ℝ (Fin 3)) (z : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  NURBS.point w (fun i ↦ BSpline.tensorBasis
    (fun i₁ : Fin (n₁ + 1) ↦ BSpline.clampedBasis k₁ p₁ n₁ i₁)
    (fun i₂ : Fin (n₂ + 1) ↦ BSpline.clampedBasis k₂ p₂ n₂ i₂) i z) ctrl

lemma nurbsSurface_def {n₁ n₂ : ℕ} (k₁ k₂ : ℕ → ℝ) (p₁ p₂ : ℕ)
    (w : Fin (n₁ + 1) × Fin (n₂ + 1) → ℝ)
    (ctrl : Fin (n₁ + 1) × Fin (n₂ + 1) → EuclideanSpace ℝ (Fin 3)) (z : ℝ × ℝ) :
    nurbsSurface k₁ k₂ p₁ p₂ w ctrl z =
      NURBS.point w (fun i ↦ BSpline.tensorBasis
        (fun i₁ : Fin (n₁ + 1) ↦ BSpline.clampedBasis k₁ p₁ n₁ i₁)
        (fun i₂ : Fin (n₂ + 1) ↦ BSpline.clampedBasis k₂ p₂ n₂ i₂) i z) ctrl := by rfl

/-- Every point of a positive-weight NURBS surface on the parameter patch lies in the convex hull
of its control net. -/
theorem nurbsSurface_mem_convexHull {n₁ n₂ p₁ p₂ : ℕ} {k₁ k₂ : ℕ → ℝ}
    (hk₁ : Monotone k₁) (hk₂ : Monotone k₂) (hp₁ : p₁ ≤ n₁) (hp₂ : p₂ ≤ n₂)
    (hlt₁ : k₁ p₁ < k₁ (n₁ + 1)) (hlt₂ : k₂ p₂ < k₂ (n₂ + 1))
    {w : Fin (n₁ + 1) × Fin (n₂ + 1) → ℝ} (hw : ∀ i, 0 < w i)
    (ctrl : Fin (n₁ + 1) × Fin (n₂ + 1) → EuclideanSpace ℝ (Fin 3))
    {z : ℝ × ℝ} (hz₁ : z.1 ∈ Set.Icc (k₁ p₁) (k₁ (n₁ + 1)))
    (hz₂ : z.2 ∈ Set.Icc (k₂ p₂) (k₂ (n₂ + 1))) :
    nurbsSurface k₁ k₂ p₁ p₂ w ctrl z ∈ convexHull ℝ (Set.range ctrl) := by
  rw [nurbsSurface_def]
  have hb : ∀ i, 0 ≤ BSpline.tensorBasis
      (fun i₁ : Fin (n₁ + 1) ↦ BSpline.clampedBasis k₁ p₁ n₁ i₁)
      (fun i₂ : Fin (n₂ + 1) ↦ BSpline.clampedBasis k₂ p₂ n₂ i₂) i z :=
    BSpline.tensorBasis_nonneg (fun i₁ ↦ BSpline.clampedBasis_nonneg hk₁ p₁ n₁ i₁ z.1)
      (fun i₂ ↦ BSpline.clampedBasis_nonneg hk₂ p₂ n₂ i₂ z.2)
  have hsum : ∑ i : Fin (n₁ + 1) × Fin (n₂ + 1), BSpline.tensorBasis
      (fun i₁ : Fin (n₁ + 1) ↦ BSpline.clampedBasis k₁ p₁ n₁ i₁)
      (fun i₂ : Fin (n₂ + 1) ↦ BSpline.clampedBasis k₂ p₂ n₂ i₂) i z = 1 :=
    BSpline.sum_tensorBasis_eq_one
      (BSpline.sum_clampedBasis_fin_eq_one hk₁ hp₁ hlt₁ hz₁)
      (BSpline.sum_clampedBasis_fin_eq_one hk₂ hp₂ hlt₂ hz₂)
  exact NURBS.point_mem_convexHull (fun i ↦ (hw i).le) hb
    (NURBS.weightSum_pos_of_sum_eq_one hw hb hsum).ne' ctrl

/-! ### Section 2.4.1: Rectangle Lookup-Table Reduction -/

/-- Double integral `∫_{y₀}^{y₁} ∫_{x₀}^{x₁} R(x, y)^p x^q y^r dx dy` on `[x₀, x₁] × [y₀, y₁]`. -/
noncomputable def rectIntegral (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ) (q r : ℕ)
    (x₀ x₁ y₀ y₁ : ℝ) : ℝ :=
  ∫ y in y₀..y₁, ∫ x in x₀..x₁, quadR2 Q x y ^ p * x ^ q * y ^ r

lemma rectIntegral_def (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ) (q r : ℕ)
    (x₀ x₁ y₀ y₁ : ℝ) :
    rectIntegral Q p q r x₀ x₁ y₀ y₁ =
      ∫ y in y₀..y₁, ∫ x in x₀..x₁, quadR2 Q x y ^ p * x ^ q * y ^ r := by rfl

/-- Sign-flipped cross-term form `⟨a, -b, c⟩` arising from reflecting `x ↦ -x` or `y ↦ -y`. -/
def formNegB (Q : TauCeti.BinaryQuadraticForm ℝ) : TauCeti.BinaryQuadraticForm ℝ := ⟨Q.a, -Q.b, Q.c⟩

lemma formNegB_def (Q : TauCeti.BinaryQuadraticForm ℝ) : formNegB Q = ⟨Q.a, -Q.b, Q.c⟩ := by rfl

lemma IsPosDefForm.negB {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q) :
    IsPosDefForm (formNegB Q) := by
  rw [isPosDefForm_iff, formNegB_def]
  refine ⟨hQ.a_pos, hQ.c_pos, ?_⟩
  have hd := hQ.discrim_neg
  rw [TauCeti.BinaryQuadraticForm.discrim_def, discrim] at hd ⊢; linarith

/-- Horizontal reflection `x ↦ -x` mapping `[x₀, 0] × [y₀, y₁]` to `[0, -x₀] × [y₀, y₁]`. -/
theorem rectIntegral_neg_x (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ) (q r : ℕ)
    (x₀ y₀ y₁ : ℝ) :
    rectIntegral Q p q r x₀ 0 y₀ y₁ =
      (-1 : ℝ) ^ q * rectIntegral (formNegB Q) p q r 0 (-x₀) y₀ y₁ := by
  rw [rectIntegral_def, rectIntegral_def, ← intervalIntegral.integral_const_mul]
  congr 1; ext y; rw [← intervalIntegral.integral_const_mul]
  have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := -x₀)
    (fun x ↦ quadR2 Q x y ^ p * x ^ q * y ^ r)
  simp only [neg_zero, neg_neg] at h
  rw [← h]; congr 1; ext x
  have hR : quadR2 Q (-x) y = quadR2 (formNegB Q) x y := by
    rw [quadR2_def, quadR2_def, TauCeti.BinaryQuadraticForm.eval_def,
      TauCeti.BinaryQuadraticForm.eval_def, formNegB_def]; congr 1; ring
  rw [hR, neg_eq_neg_one_mul x, mul_pow]; ring

/-- Vertical reflection `y ↦ -y` mapping `[x₀, x₁] × [y₀, 0]` to `[x₀, x₁] × [0, -y₀]`. -/
theorem rectIntegral_neg_y (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ) (q r : ℕ)
    (x₀ x₁ y₀ : ℝ) :
    rectIntegral Q p q r x₀ x₁ y₀ 0 =
      (-1 : ℝ) ^ r * rectIntegral (formNegB Q) p q r x₀ x₁ 0 (-y₀) := by
  rw [rectIntegral_def, rectIntegral_def, ← intervalIntegral.integral_const_mul]
  have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := -y₀)
    (fun y ↦ ∫ x in x₀..x₁, quadR2 Q x y ^ p * x ^ q * y ^ r)
  simp only [neg_zero, neg_neg] at h
  rw [← h]; congr 1; ext y; rw [← intervalIntegral.integral_const_mul]; congr 1; ext x
  have hR : quadR2 Q x (-y) = quadR2 (formNegB Q) x y := by
    rw [quadR2_def, quadR2_def, TauCeti.BinaryQuadraticForm.eval_def,
      TauCeti.BinaryQuadraticForm.eval_def, formNegB_def]; congr 1; ring
  rw [hR, neg_eq_neg_one_mul y, mul_pow]; ring

/-- Combined reflection `(x, y) ↦ (-x, -y)` mapping `[x₀, 0] × [y₀, 0]` to `[0, -x₀] × [0, -y₀]`. -/
theorem rectIntegral_neg_xy (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ) (q r : ℕ) (x₀ y₀ : ℝ) :
    rectIntegral Q p q r x₀ 0 y₀ 0 =
      (-1 : ℝ) ^ (q + r) * rectIntegral Q p q r 0 (-x₀) 0 (-y₀) := by
  rw [rectIntegral_neg_x, rectIntegral_neg_y, show formNegB (formNegB Q) = Q by
    rw [formNegB_def, formNegB_def]; simp, ← mul_assoc, ← pow_add]

/-- Horizontal domain additivity for `rectIntegral` at `xm`. -/
theorem rectIntegral_split_x (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ) (q r : ℕ)
    (x₀ xm x₁ y₀ y₁ : ℝ)
    (hx₁ : ∀ y ∈ Set.uIoc y₀ y₁, y ≠ 0 →
      IntervalIntegrable (fun x ↦ quadR2 Q x y ^ p * x ^ q * y ^ r) volume x₀ xm)
    (hx₂ : ∀ y ∈ Set.uIoc y₀ y₁, y ≠ 0 →
      IntervalIntegrable (fun x ↦ quadR2 Q x y ^ p * x ^ q * y ^ r) volume xm x₁)
    (hy₁ : IntervalIntegrable
      (fun y ↦ ∫ x in x₀..xm, quadR2 Q x y ^ p * x ^ q * y ^ r) volume y₀ y₁)
    (hy₂ : IntervalIntegrable
      (fun y ↦ ∫ x in xm..x₁, quadR2 Q x y ^ p * x ^ q * y ^ r) volume y₀ y₁) :
    rectIntegral Q p q r x₀ x₁ y₀ y₁ =
      rectIntegral Q p q r x₀ xm y₀ y₁ + rectIntegral Q p q r xm x₁ y₀ y₁ := by
  rw [rectIntegral_def, rectIntegral_def, rectIntegral_def,
    ← intervalIntegral.integral_add hy₁ hy₂]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_ne_zero_real] with y hy0 hy
  exact (intervalIntegral.integral_add_adjacent_intervals (hx₁ y hy hy0) (hx₂ y hy hy0)).symm

/-- Vertical domain additivity for `rectIntegral` at `ym`. -/
theorem rectIntegral_split_y (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ) (q r : ℕ)
    (x₀ x₁ y₀ ym y₁ : ℝ)
    (hy₁ : IntervalIntegrable
      (fun y ↦ ∫ x in x₀..x₁, quadR2 Q x y ^ p * x ^ q * y ^ r) volume y₀ ym)
    (hy₂ : IntervalIntegrable
      (fun y ↦ ∫ x in x₀..x₁, quadR2 Q x y ^ p * x ^ q * y ^ r) volume ym y₁) :
    rectIntegral Q p q r x₀ x₁ y₀ y₁ =
      rectIntegral Q p q r x₀ x₁ y₀ ym + rectIntegral Q p q r x₀ x₁ ym y₁ :=
  (intervalIntegral.integral_add_adjacent_intervals hy₁ hy₂).symm

/-- Rectangle Case (a) (interior source point): `D = D₁ + D₂ + D₃ + D₄`. -/
theorem rectIntegral_case_interior (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ) (q r : ℕ)
    (x₀ x₁ y₀ y₁ : ℝ)
    (hx₁ : ∀ y ∈ Set.uIoc y₀ y₁, y ≠ 0 →
      IntervalIntegrable (fun x ↦ quadR2 Q x y ^ p * x ^ q * y ^ r) volume x₀ 0)
    (hx₂ : ∀ y ∈ Set.uIoc y₀ y₁, y ≠ 0 →
      IntervalIntegrable (fun x ↦ quadR2 Q x y ^ p * x ^ q * y ^ r) volume 0 x₁)
    (hy₁ : IntervalIntegrable
      (fun y ↦ ∫ x in x₀..0, quadR2 Q x y ^ p * x ^ q * y ^ r) volume y₀ 0)
    (hy₂ : IntervalIntegrable
      (fun y ↦ ∫ x in x₀..0, quadR2 Q x y ^ p * x ^ q * y ^ r) volume 0 y₁)
    (hy₃ : IntervalIntegrable
      (fun y ↦ ∫ x in (0 : ℝ)..x₁, quadR2 Q x y ^ p * x ^ q * y ^ r) volume y₀ 0)
    (hy₄ : IntervalIntegrable
      (fun y ↦ ∫ x in (0 : ℝ)..x₁, quadR2 Q x y ^ p * x ^ q * y ^ r) volume 0 y₁) :
    rectIntegral Q p q r x₀ x₁ y₀ y₁ =
      rectIntegral Q p q r 0 x₁ 0 y₁ + rectIntegral Q p q r x₀ 0 0 y₁ +
        rectIntegral Q p q r 0 x₁ y₀ 0 + rectIntegral Q p q r x₀ 0 y₀ 0 := by
  rw [rectIntegral_split_x Q p q r x₀ 0 x₁ y₀ y₁ hx₁ hx₂ (hy₁.trans hy₂) (hy₃.trans hy₄),
    rectIntegral_split_y Q p q r x₀ 0 y₀ 0 y₁ hy₁ hy₂,
    rectIntegral_split_y Q p q r 0 x₁ y₀ 0 y₁ hy₃ hy₄]; ring

/-- Rectangle Case (b) (edge source point `x₀ = 0`): `D = D₁ + D₂`. -/
theorem rectIntegral_case_edge (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ) (q r : ℕ)
    (x₁ y₀ y₁ : ℝ)
    (hy₁ : IntervalIntegrable
      (fun y ↦ ∫ x in (0 : ℝ)..x₁, quadR2 Q x y ^ p * x ^ q * y ^ r) volume y₀ 0)
    (hy₂ : IntervalIntegrable
      (fun y ↦ ∫ x in (0 : ℝ)..x₁, quadR2 Q x y ^ p * x ^ q * y ^ r) volume 0 y₁) :
    rectIntegral Q p q r 0 x₁ y₀ y₁ =
      rectIntegral Q p q r 0 x₁ y₀ 0 + rectIntegral Q p q r 0 x₁ 0 y₁ :=
  rectIntegral_split_y Q p q r 0 x₁ y₀ 0 y₁ hy₁ hy₂

/-- Normalized quadratic form `⟨1, (b/a)(y₂/x₂), (c/a)(y₂/x₂)²⟩` for unit-square lookup tables. -/
noncomputable def rectUnitScaleForm (Q : TauCeti.BinaryQuadraticForm ℝ) (x₂ y₂ : ℝ) :
    TauCeti.BinaryQuadraticForm ℝ :=
  ⟨1, (Q.b / Q.a) * (y₂ / x₂), (Q.c / Q.a) * (y₂ / x₂) ^ 2⟩

lemma rectUnitScaleForm_def (Q : TauCeti.BinaryQuadraticForm ℝ) (x₂ y₂ : ℝ) :
    rectUnitScaleForm Q x₂ y₂ = ⟨1, (Q.b / Q.a) * (y₂ / x₂), (Q.c / Q.a) * (y₂ / x₂) ^ 2⟩ := by rfl

lemma IsPosDefForm.rectUnitScale {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q)
    {x₂ y₂ : ℝ} (hx₂ : 0 < x₂) (hy₂ : 0 < y₂) : IsPosDefForm (rectUnitScaleForm Q x₂ y₂) := by
  apply isPosDefForm_of_a_pos_discrim_neg
  · rw [rectUnitScaleForm_def]; norm_num
  · rw [rectUnitScaleForm_def, TauCeti.BinaryQuadraticForm.discrim_def, discrim]
    have hfac : 0 < (y₂ / x₂) ^ 2 / Q.a ^ 2 :=
      div_pos (sq_pos_of_pos (div_pos hy₂ hx₂)) (sq_pos_of_pos hQ.a_pos)
    have hid : ((Q.b / Q.a) * (y₂ / x₂)) ^ 2 - 4 * 1 * ((Q.c / Q.a) * (y₂ / x₂) ^ 2) =
        -((4 * Q.a * Q.c - Q.b ^ 2) * ((y₂ / x₂) ^ 2 / Q.a ^ 2)) := by
      field_simp [hQ.a_pos.ne', hx₂.ne']; ring
    rw [hid]; linarith [mul_pos hQ.four_a_c_sub_b_sq_pos hfac]

/-- Unit-square scaling formula for origin-corner rectangles `[0, x₂] × [0, y₂]` (Section 2.4.1),
proved via `Quadrature.double_integral_affine_pullback_eq`. Also preserves positive definiteness
of `rectUnitScaleForm Q x₂ y₂`. -/
theorem rectIntegral_unit_square_scaling {Q : TauCeti.BinaryQuadraticForm ℝ}
    (hQ : IsPosDefForm Q) (p : ℤ) (q r : ℕ) {x₂ y₂ : ℝ} (hx₂ : 0 < x₂) (hy₂ : 0 < y₂) :
    IsPosDefForm (rectUnitScaleForm Q x₂ y₂) ∧
      rectIntegral Q p q r 0 x₂ 0 y₂ =
        x₂ ^ (p + (q : ℤ) + 1) * y₂ ^ (r + 1) * Q.a ^ ((p : ℝ) / 2) *
          rectIntegral (rectUnitScaleForm Q x₂ y₂) p q r 0 1 0 1 := by
  refine ⟨hQ.rectUnitScale hx₂ hy₂, ?_⟩
  rw [rectIntegral_def, rectIntegral_def, Quadrature.double_integral_affine_pullback_eq]
  simp only [zero_add, sub_zero]
  have ha : 0 < Q.a := hQ.a_pos
  have hsqa_zpow : (Real.sqrt Q.a) ^ p = Q.a ^ ((p : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul ha.le]; congr 1; ring
  have hpoint : ∀ x y : ℝ,
      quadR2 Q (x * x₂) (y * y₂) ^ p * (x * x₂) ^ q * (y * y₂) ^ r =
        (x₂ ^ p * x₂ ^ q * y₂ ^ r * Q.a ^ ((p : ℝ) / 2)) *
          (quadR2 (rectUnitScaleForm Q x₂ y₂) x y ^ p * x ^ q * y ^ r) := by
    intro x y
    have hR : quadR2 Q (x * x₂) (y * y₂) =
        Real.sqrt Q.a * x₂ * quadR2 (rectUnitScaleForm Q x₂ y₂) x y := by
      have hsqx : Real.sqrt (x₂ ^ 2) = x₂ := Real.sqrt_sq hx₂.le
      rw [quadR2_def, quadR2_def, mul_assoc,
        show x₂ * Real.sqrt ((rectUnitScaleForm Q x₂ y₂).eval x y) =
          Real.sqrt (x₂ ^ 2) * Real.sqrt ((rectUnitScaleForm Q x₂ y₂).eval x y) by rw [hsqx],
        ← Real.sqrt_mul (sq_nonneg x₂), ← Real.sqrt_mul ha.le]
      congr 1
      rw [TauCeti.BinaryQuadraticForm.eval_def, TauCeti.BinaryQuadraticForm.eval_def,
        rectUnitScaleForm_def]
      field_simp [ha.ne', hx₂.ne']
    rw [hR, mul_zpow, mul_zpow, hsqa_zpow, mul_pow, mul_pow]; ring
  simp_rw [hpoint, intervalIntegral.integral_const_mul]
  have hx_pow : x₂ ^ (p + (q : ℤ) + 1) = x₂ ^ p * x₂ ^ q * x₂ := by
    rw [zpow_add₀ hx₂.ne', zpow_add₀ hx₂.ne', zpow_natCast, zpow_one]
  rw [hx_pow, pow_succ]; ring

/-- Rectangle Case (c) (corner source point `(0, 0)`): directly equals the scaled unit-square
integral `I₀` with positive-definite normalized form. -/
theorem rectIntegral_case_corner {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q)
    (p : ℤ) (q r : ℕ) {x₁ y₁ : ℝ} (hx₁ : 0 < x₁) (hy₁ : 0 < y₁) :
    IsPosDefForm (rectUnitScaleForm Q x₁ y₁) ∧
      rectIntegral Q p q r 0 x₁ 0 y₁ =
        x₁ ^ (p + (q : ℤ) + 1) * y₁ ^ (r + 1) * Q.a ^ ((p : ℝ) / 2) *
          rectIntegral (rectUnitScaleForm Q x₁ y₁) p q r 0 1 0 1 :=
  rectIntegral_unit_square_scaling hQ p q r hx₁ hy₁

/-- Rectangle Case (d) (aligned exterior source point): `D = D₁ - D₂`. -/
theorem rectIntegral_case_aligned_exterior (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ) (q r : ℕ)
    (x₁ y₀ y₁ : ℝ)
    (hy₁ : IntervalIntegrable
      (fun y ↦ ∫ x in (0 : ℝ)..x₁, quadR2 Q x y ^ p * x ^ q * y ^ r) volume 0 y₀)
    (hy₂ : IntervalIntegrable
      (fun y ↦ ∫ x in (0 : ℝ)..x₁, quadR2 Q x y ^ p * x ^ q * y ^ r) volume y₀ y₁) :
    rectIntegral Q p q r 0 x₁ y₀ y₁ =
      rectIntegral Q p q r 0 x₁ 0 y₁ - rectIntegral Q p q r 0 x₁ 0 y₀ := by
  linarith [rectIntegral_split_y Q p q r 0 x₁ 0 y₀ y₁ hy₁ hy₂]

/-- Rectangle Case (e) (general exterior source point): `D = D₁ - D₂ - D₃ + D₄`. -/
theorem rectIntegral_case_general_exterior (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ) (q r : ℕ)
    (x₀ x₁ y₀ y₁ : ℝ)
    (hx₁ : ∀ y ∈ Set.uIoc y₀ y₁, y ≠ 0 →
      IntervalIntegrable (fun x ↦ quadR2 Q x y ^ p * x ^ q * y ^ r) volume 0 x₀)
    (hx₂ : ∀ y ∈ Set.uIoc y₀ y₁, y ≠ 0 →
      IntervalIntegrable (fun x ↦ quadR2 Q x y ^ p * x ^ q * y ^ r) volume x₀ x₁)
    (hy₁ : IntervalIntegrable
      (fun y ↦ ∫ x in (0 : ℝ)..x₁, quadR2 Q x y ^ p * x ^ q * y ^ r) volume 0 y₀)
    (hy₂ : IntervalIntegrable
      (fun y ↦ ∫ x in (0 : ℝ)..x₁, quadR2 Q x y ^ p * x ^ q * y ^ r) volume y₀ y₁)
    (hy₃ : IntervalIntegrable
      (fun y ↦ ∫ x in (0 : ℝ)..x₀, quadR2 Q x y ^ p * x ^ q * y ^ r) volume 0 y₀)
    (hy₄ : IntervalIntegrable
      (fun y ↦ ∫ x in (0 : ℝ)..x₀, quadR2 Q x y ^ p * x ^ q * y ^ r) volume y₀ y₁)
    (hy₅ : IntervalIntegrable
      (fun y ↦ ∫ x in x₀..x₁, quadR2 Q x y ^ p * x ^ q * y ^ r) volume y₀ y₁) :
    rectIntegral Q p q r x₀ x₁ y₀ y₁ =
      rectIntegral Q p q r 0 x₁ 0 y₁ - rectIntegral Q p q r 0 x₁ 0 y₀ -
        rectIntegral Q p q r 0 x₀ 0 y₁ + rectIntegral Q p q r 0 x₀ 0 y₀ := by
  linarith [rectIntegral_split_y Q p q r 0 x₁ 0 y₀ y₁ hy₁ hy₂,
    rectIntegral_split_y Q p q r 0 x₀ 0 y₀ y₁ hy₃ hy₄,
    rectIntegral_split_x Q p q r 0 x₀ x₁ y₀ y₁ hx₁ hx₂ hy₄ hy₅]

/-! ### Section 2.4.2: Triangle Lookup-Table Reduction and L1073 Erratum -/

/-- 2D cross-product / signed determinant `u₀ v₁ - u₁ v₀`. -/
def det2 (u v : EuclideanSpace ℝ (Fin 2)) : ℝ := u 0 * v 1 - u 1 * v 0

lemma det2_def (u v : EuclideanSpace ℝ (Fin 2)) : det2 u v = u 0 * v 1 - u 1 * v 0 := by rfl

lemma det2_swap (u v : EuclideanSpace ℝ (Fin 2)) : det2 u v = -det2 v u := by
  rw [det2_def, det2_def]; ring

/-- Affine parameterization of the triangle `(v₀, v₁, v₂)` from the reference simplex. -/
noncomputable def triAffine (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2)) (x y : ℝ) :
    EuclideanSpace ℝ (Fin 2) := v₀ + x • (v₁ - v₀) + y • (v₂ - v₀)

lemma triAffine_def (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2)) (x y : ℝ) :
    triAffine v₀ v₁ v₂ x y = v₀ + x • (v₁ - v₀) + y • (v₂ - v₀) := by rfl

/-- Open reference triangle `{(x, y) | 0 < x, 0 < y, x + y < 1}`. -/
def openRefTri : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}

lemma openRefTri_def : openRefTri = {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1} := by rfl

/-- Open triangle with vertices `(v₀, v₁, v₂)` defined by strict signed edge-determinant tests. -/
def openTri (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2)) : Set (ℝ × ℝ) :=
  let D := det2 (v₁ - v₀) (v₂ - v₀)
  {p | 0 < D * det2 (v₁ - v₀) (mkVec2 p.1 p.2 - v₀) ∧
       0 < D * det2 (v₂ - v₁) (mkVec2 p.1 p.2 - v₁) ∧
       0 < D * det2 (v₀ - v₂) (mkVec2 p.1 p.2 - v₂)}

lemma openTri_def (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    openTri v₀ v₁ v₂ =
      {p | 0 < det2 (v₁ - v₀) (v₂ - v₀) * det2 (v₁ - v₀) (mkVec2 p.1 p.2 - v₀) ∧
           0 < det2 (v₁ - v₀) (v₂ - v₀) * det2 (v₂ - v₁) (mkVec2 p.1 p.2 - v₁) ∧
           0 < det2 (v₁ - v₀) (v₂ - v₀) * det2 (v₀ - v₂) (mkVec2 p.1 p.2 - v₂)} := by rfl

/-- Unsigned integral of `f` over the affine triangle `(v₀, v₁, v₂)`. -/
noncomputable def triIntegral (f : ℝ → ℝ → ℝ) (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |det2 (v₁ - v₀) (v₂ - v₀)| *
    ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..(1 - y),
      f ((triAffine v₀ v₁ v₂ x y) 0) ((triAffine v₀ v₁ v₂ x y) 1)

lemma triIntegral_def (f : ℝ → ℝ → ℝ) (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    triIntegral f v₀ v₁ v₂ =
      |det2 (v₁ - v₀) (v₂ - v₀)| *
        ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..(1 - y),
          f ((triAffine v₀ v₁ v₂ x y) 0) ((triAffine v₀ v₁ v₂ x y) 1) := by rfl

/-- Oriented (signed) integral of `f` over `(v₀, v₁, v₂)`. -/
noncomputable def triSignedIntegral (f : ℝ → ℝ → ℝ) (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  det2 (v₁ - v₀) (v₂ - v₀) *
    ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..(1 - y),
      f ((triAffine v₀ v₁ v₂ x y) 0) ((triAffine v₀ v₁ v₂ x y) 1)

lemma triSignedIntegral_def (f : ℝ → ℝ → ℝ) (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    triSignedIntegral f v₀ v₁ v₂ =
      det2 (v₁ - v₀) (v₂ - v₀) *
        ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..(1 - y),
          f ((triAffine v₀ v₁ v₂ x y) 0) ((triAffine v₀ v₁ v₂ x y) 1) := by rfl

private lemma measurableSet_openRefTri : MeasurableSet openRefTri := by
  rw [openRefTri_def]
  exact ((isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))).measurableSet

private lemma measurableSet_openTri (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    MeasurableSet (openTri v₀ v₁ v₂) := by
  rw [openTri_def]
  have hc : ∀ (a b : EuclideanSpace ℝ (Fin 2)),
      Continuous (fun p : ℝ × ℝ ↦ det2 a (mkVec2 p.1 p.2 - b)) := fun a b ↦ by
    rw [show (fun p : ℝ × ℝ ↦ det2 a (mkVec2 p.1 p.2 - b)) =
      fun p ↦ a 0 * (p.2 - b 1) - a 1 * (p.1 - b 0) from
      funext fun p ↦ by rw [det2_def]; simp]; fun_prop
  exact ((isOpen_lt continuous_const (continuous_const.mul (hc _ _))).inter
    ((isOpen_lt continuous_const (continuous_const.mul (hc _ _))).inter
      (isOpen_lt continuous_const (continuous_const.mul (hc _ _))))).measurableSet

private lemma integral_openRefTri_eq_iterated {g : ℝ × ℝ → ℝ}
    (hg : IntegrableOn g openRefTri volume) :
    ∫ p in openRefTri, g p = ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..(1 - y), g (x, y) := by
  rw [← integral_indicator measurableSet_openRefTri]
  have hint : Integrable (openRefTri.indicator g) (volume.prod volume) := by
    simpa [Measure.volume_eq_prod] using
      (integrable_indicator_iff measurableSet_openRefTri).mpr hg
  rw [Measure.volume_eq_prod, integral_prod_symm _ hint]
  have hy_eq : (fun y : ℝ ↦ ∫ x : ℝ, openRefTri.indicator g (x, y)) =
      (Set.Ioo (0 : ℝ) 1).indicator (fun y ↦ ∫ x in (0 : ℝ)..(1 - y), g (x, y)) := by
    ext y; by_cases hy : y ∈ Set.Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hy]
      have hslice : (fun x ↦ openRefTri.indicator g (x, y)) =
          (Set.Ioo (0 : ℝ) (1 - y)).indicator (fun x ↦ g (x, y)) := by
        ext x; by_cases hx : x ∈ Set.Ioo (0 : ℝ) (1 - y)
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem]
          rw [openRefTri_def]; exact ⟨hx.1, hy.1, by linarith [hx.2]⟩
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem]
          rw [openRefTri_def]; intro h; exact hx ⟨h.1, by linarith [h.2.2]⟩
      rw [hslice, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [hy.2])]
    · rw [Set.indicator_of_notMem hy]
      have h0 : ∀ x, openRefTri.indicator g (x, y) = 0 := fun x ↦
        Set.indicator_of_notMem
          (fun h ↦ by rw [openRefTri_def] at h; exact hy ⟨h.2.1, by linarith [h.1, h.2.2]⟩) _
      simp_rw [h0, integral_zero]
  rw [hy_eq, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num)]

private lemma det_prodLinearMap (u₀ u₁ w₀ w₁ : ℝ) :
    LinearMap.det (LinearMap.prod
      (u₀ • LinearMap.fst ℝ ℝ ℝ + w₀ • LinearMap.snd ℝ ℝ ℝ)
      (u₁ • LinearMap.fst ℝ ℝ ℝ + w₁ • LinearMap.snd ℝ ℝ ℝ)) = u₀ * w₁ - u₁ * w₀ := by
  let e : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun p ↦ ![p.1, p.2], invFun := fun f ↦ (f 0, f 1)
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ by ext i; fin_cases i <;> simp }
  let L := LinearMap.prod (u₀ • LinearMap.fst ℝ ℝ ℝ + w₀ • LinearMap.snd ℝ ℝ ℝ)
    (u₁ • LinearMap.fst ℝ ℝ ℝ + w₁ • LinearMap.snd ℝ ℝ ℝ)
  have hconj : LinearMap.det L = LinearMap.det
      ((e : (ℝ × ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) ∘ₗ L ∘ₗ (e.symm : (Fin 2 → ℝ) →ₗ[ℝ] (ℝ × ℝ))) :=
    (LinearMap.det_conj L e).symm
  rw [hconj, ← LinearMap.det_toMatrix', Matrix.det_fin_two]
  simp [L, e, LinearMap.toMatrix'_apply]; ring

/-- Change of variables identifying `triIntegral f v₀ v₁ v₂` with the 2D Lebesgue integral over
`openTri v₀ v₁ v₂`. -/
theorem triIntegral_eq_setIntegral_openTri (f : ℝ → ℝ → ℝ) (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2))
    (hf : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (openTri v₀ v₁ v₂) volume) :
    triIntegral f v₀ v₁ v₂ = ∫ p in openTri v₀ v₁ v₂, f p.1 p.2 := by
  by_cases hD : det2 (v₁ - v₀) (v₂ - v₀) = 0
  · rw [triIntegral_def, hD, abs_zero, zero_mul,
      show openTri v₀ v₁ v₂ = ∅ by ext p; rw [openTri_def]; simp [hD], setIntegral_empty]
  · set D := det2 (v₁ - v₀) (v₂ - v₀)
    let u₀ := v₁ 0 - v₀ 0; let u₁ := v₁ 1 - v₀ 1
    let w₀ := v₂ 0 - v₀ 0; let w₁ := v₂ 1 - v₀ 1
    have hD_eq : D = u₀ * w₁ - u₁ * w₀ := by
      simp only [D, det2_def, u₀, u₁, w₀, w₁, PiLp.sub_apply]
    let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      (u₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + w₀ • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (u₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + w₁ • ContinuousLinearMap.snd ℝ ℝ ℝ)
    let φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (v₀ 0, v₀ 1) + L p
    have hLdet : L.det = D := by rw [hD_eq]; exact det_prodLinearMap u₀ u₁ w₀ w₁
    have hφ_eq : ∀ p : ℝ × ℝ, φ p =
        ((triAffine v₀ v₁ v₂ p.1 p.2) 0, (triAffine v₀ v₁ v₂ p.1 p.2) 1) := by
      intro ⟨x, y⟩; ext <;> simp [φ, L, triAffine_def, u₀, u₁, w₀, w₁] <;> ring
    have hdet1 : ∀ p : ℝ × ℝ, det2 (v₁ - v₀) (mkVec2 (φ p).1 (φ p).2 - v₀) = D * p.2 := by
      intro ⟨x, y⟩; simp [φ, L, det2_def, hD_eq, u₀, u₁, w₀, w₁]; ring
    have hdet2 : ∀ p : ℝ × ℝ, det2 (v₂ - v₁) (mkVec2 (φ p).1 (φ p).2 - v₁) =
        D * (1 - p.1 - p.2) := by
      intro ⟨x, y⟩; simp [φ, L, det2_def, hD_eq, u₀, u₁, w₀, w₁]; ring
    have hdet3 : ∀ p : ℝ × ℝ, det2 (v₀ - v₂) (mkVec2 (φ p).1 (φ p).2 - v₂) = D * p.1 := by
      intro ⟨x, y⟩; simp [φ, L, det2_def, hD_eq, u₀, u₁, w₀, w₁]; ring
    have hD2 : 0 < D * D := mul_self_pos.mpr hD
    have himg : φ '' openRefTri = openTri v₀ v₁ v₂ := by
      ext q; constructor
      · rintro ⟨p, hp, rfl⟩
        rw [openTri_def]; change 0 < D * _ ∧ 0 < D * _ ∧ 0 < D * _
        rw [hdet1, hdet2, hdet3]; rw [openRefTri_def] at hp
        exact ⟨by rw [← mul_assoc]; exact mul_pos hD2 hp.2.1,
          by rw [← mul_assoc]; exact mul_pos hD2 (by linarith [hp.2.2]),
          by rw [← mul_assoc]; exact mul_pos hD2 hp.1⟩
      · intro hq; rw [openTri_def] at hq
        let d₁ := det2 (v₁ - v₀) (mkVec2 q.1 q.2 - v₀)
        let d₂ := det2 (v₂ - v₁) (mkVec2 q.1 q.2 - v₁)
        let d₃ := det2 (v₀ - v₂) (mkVec2 q.1 q.2 - v₂)
        have hpos_div : ∀ t : ℝ, 0 < D * t → 0 < t / D := fun t ht ↦ by
          rw [← mul_div_mul_left t D hD]; exact div_pos ht hD2
        refine ⟨(d₃ / D, d₁ / D), ?_, ?_⟩
        · rw [openRefTri_def]
          have hsum : d₁ + d₂ + d₃ = D := by
            simp only [d₁, d₂, d₃, D, det2_def, PiLp.sub_apply, mkVec2_apply_zero,
              mkVec2_apply_one]; ring
          refine ⟨hpos_div d₃ hq.2.2, hpos_div d₁ hq.1, ?_⟩
          have h1 : d₃ / D + d₁ / D = 1 - d₂ / D := by field_simp [hD]; linarith
          linarith [hpos_div d₂ hq.2.1]
        · have hfx : v₀ 0 + (d₃ / D) * u₀ + (d₁ / D) * w₀ = q.1 := by
            simp only [d₁, d₃, det2_def, PiLp.sub_apply, mkVec2_apply_zero, mkVec2_apply_one,
              u₀, w₀]; field_simp [hD]; rw [hD_eq]; simp only [u₀, u₁, w₀, w₁]; ring
          have hfy : v₀ 1 + (d₃ / D) * u₁ + (d₁ / D) * w₁ = q.2 := by
            simp only [d₁, d₃, det2_def, PiLp.sub_apply, mkVec2_apply_zero, mkVec2_apply_one,
              u₁, w₁]; field_simp [hD]; rw [hD_eq]; simp only [u₀, u₁, w₀, w₁]; ring
          exact Prod.ext (by simpa [φ, L, u₀, w₀, add_assoc, mul_comm] using hfx)
            (by simpa [φ, L, u₁, w₁, add_assoc, mul_comm] using hfy)
    have hinj : Set.InjOn φ openRefTri := fun p _ q _ hpq ↦ by
      have h1 := congrArg (fun r ↦ det2 (v₀ - v₂) (mkVec2 r.1 r.2 - v₂)) hpq
      have h2 := congrArg (fun r ↦ det2 (v₁ - v₀) (mkVec2 r.1 r.2 - v₀)) hpq
      rw [hdet3, hdet3] at h1; rw [hdet1, hdet1] at h2
      exact Prod.ext (mul_left_cancel₀ hD h1) (mul_left_cancel₀ hD h2)
    have hf' : ∀ p ∈ openRefTri, HasFDerivWithinAt φ L openRefTri p :=
      fun p _ ↦ (L.hasFDerivAt.const_add (v₀ 0, v₀ 1)).hasFDerivWithinAt
    have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
      Measure.prod.instIsAddHaarMeasure _ _
    have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
      measurableSet_openRefTri hf' hinj (fun q : ℝ × ℝ ↦ f q.1 q.2)
    rw [himg] at hcov
    have hint_ref : IntegrableOn (fun p : ℝ × ℝ ↦ f (φ p).1 (φ p).2) openRefTri volume := by
      have hint_cov := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
        volume measurableSet_openRefTri hf' hinj (g := fun q : ℝ × ℝ ↦ f q.1 q.2)).mp
        (by simpa [himg] using hf)
      refine Integrable.congr (hint_cov.const_mul (|D|⁻¹)) (ae_of_all _ fun p ↦ ?_)
      simp only [hLdet, smul_eq_mul]; field_simp [abs_ne_zero.mpr hD]
    rw [hcov]; simp_rw [hLdet, smul_eq_mul]
    rw [integral_const_mul, integral_openRefTri_eq_iterated hint_ref, triIntegral_def]
    simp_rw [hφ_eq]; rfl

private lemma volume_line_eq_zero {a b c : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    volume {p : ℝ × ℝ | a * p.1 + b * p.2 = c} = 0 := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | a * p.1 + b * p.2 = c} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  rw [Measure.volume_eq_prod]
  rcases hab with ha | hb
  · rw [Measure.prod_apply_symm hmeas]
    have h0 : ∀ y : ℝ,
        volume ((fun x : ℝ ↦ (x, y)) ⁻¹' {p | a * p.1 + b * p.2 = c}) = 0 := fun y ↦ by
      rw [show (fun x : ℝ ↦ (x, y)) ⁻¹' {p | a * p.1 + b * p.2 = c} = {(c - b * y) / a} by
        ext x; exact ⟨fun h ↦ by
          rw [Set.mem_singleton_iff]
          exact eq_div_of_mul_eq ha (by linarith [show a * x + b * y = c from h]),
          fun h ↦ by rw [Set.mem_singleton_iff.mp h]; change a * ((c - b * y) / a) + b * y = c
                     field_simp [ha]; ring⟩, Real.volume_singleton]
    simp_rw [h0, lintegral_zero]
  · rw [Measure.prod_apply hmeas]
    have h0 : ∀ x : ℝ, volume (Prod.mk x ⁻¹' {p | a * p.1 + b * p.2 = c}) = 0 := fun x ↦ by
      rw [show Prod.mk x ⁻¹' {p | a * p.1 + b * p.2 = c} = {(c - a * x) / b} by
        ext y; exact ⟨fun h ↦ by
          rw [Set.mem_singleton_iff]
          exact eq_div_of_mul_eq hb (by linarith [show a * x + b * y = c from h]),
          fun h ↦ by rw [Set.mem_singleton_iff.mp h]; change a * x + b * ((c - a * x) / b) = c
                     field_simp [hb]; ring⟩, Real.volume_singleton]
    simp_rw [h0, lintegral_zero]

private noncomputable def sgnR (t : ℝ) : ℝ := if 0 < t then 1 else if t < 0 then -1 else 0

private lemma sgnR_mul_abs (t : ℝ) : sgnR t * |t| = t := by
  unfold sgnR; rcases lt_trichotomy t 0 with h | rfl | h
  · rw [ite_eq_right_iff.mpr (fun hc ↦ (not_lt.mpr h.le hc).elim),
      ite_eq_left_iff.mpr (fun hc ↦ (hc h).elim), abs_of_neg h]; ring
  · simp
  · rw [ite_eq_left_iff.mpr (fun hc ↦ (hc h).elim), abs_of_pos h]; ring

private lemma sgnR_neg (t : ℝ) : sgnR (-t) = -sgnR t := by
  unfold sgnR; rcases lt_trichotomy t 0 with h | rfl | h
  · rw [ite_eq_left_iff.mpr (fun hc ↦ (hc (neg_pos.mpr h)).elim),
      ite_eq_right_iff.mpr (fun hc ↦ (not_lt.mpr h.le hc).elim),
      ite_eq_left_iff.mpr (fun hc ↦ (hc h).elim)]; ring
  · simp
  · rw [ite_eq_right_iff.mpr (fun hc ↦ (not_lt.mpr (neg_nonpos.mpr h.le) hc).elim),
      ite_eq_left_iff.mpr (fun hc ↦ (hc (neg_lt_zero.mpr h)).elim),
      ite_eq_left_iff.mpr (fun hc ↦ (hc h).elim)]

private noncomputable def triSignedInd (a b c : EuclideanSpace ℝ (Fin 2)) (p : ℝ × ℝ) : ℝ :=
  sgnR (det2 (b - a) (c - a)) * (openTri a b c).indicator (fun _ ↦ (1 : ℝ)) p

private lemma triSignedInd_eq_of_dets (a b c : EuclideanSpace ℝ (Fin 2)) (p : ℝ × ℝ) :
    let e₁ := det2 (b - a) (mkVec2 p.1 p.2 - a)
    let e₂ := det2 (c - b) (mkVec2 p.1 p.2 - b)
    let e₃ := det2 (a - c) (mkVec2 p.1 p.2 - c)
    triSignedInd a b c p =
      if 0 < e₁ ∧ 0 < e₂ ∧ 0 < e₃ then 1
      else if e₁ < 0 ∧ e₂ < 0 ∧ e₃ < 0 then -1 else 0 := by
  intro e₁ e₂ e₃; set D := det2 (b - a) (c - a)
  have hsum : e₁ + e₂ + e₃ = D := by
    simp only [e₁, e₂, e₃, D, det2_def, PiLp.sub_apply, mkVec2_apply_zero, mkVec2_apply_one]; ring
  unfold triSignedInd
  by_cases hpos : 0 < e₁ ∧ 0 < e₂ ∧ 0 < e₃
  · have hD : 0 < D := by linarith [hpos.1, hpos.2.1, hpos.2.2]
    have hmem : p ∈ openTri a b c := by
      rw [openTri_def]; exact ⟨mul_pos hD hpos.1, mul_pos hD hpos.2.1, mul_pos hD hpos.2.2⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hpos).elim), Set.indicator_of_mem hmem, sgnR,
      ite_eq_left_iff.mpr (fun h ↦ (h hD).elim), mul_one]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hpos h).elim)]
    by_cases hneg : e₁ < 0 ∧ e₂ < 0 ∧ e₃ < 0
    · have hD : D < 0 := by linarith [hneg.1, hneg.2.1, hneg.2.2]
      have hmem : p ∈ openTri a b c := by
        rw [openTri_def]
        exact ⟨mul_pos_of_neg_of_neg hD hneg.1, mul_pos_of_neg_of_neg hD hneg.2.1,
          mul_pos_of_neg_of_neg hD hneg.2.2⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hneg).elim), Set.indicator_of_mem hmem, sgnR,
        ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr hD.le h).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hD).elim), mul_one]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hneg h).elim)]
      have hnot : p ∉ openTri a b c := by
        rw [openTri_def]; rintro ⟨h1, h2, h3⟩
        rcases lt_trichotomy D 0 with hD | hD | hD
        · exact hneg ⟨neg_of_mul_pos_right h1 hD.le, neg_of_mul_pos_right h2 hD.le,
            neg_of_mul_pos_right h3 hD.le⟩
        · linarith [show D * e₁ = 0 by rw [hD, zero_mul]]
        · exact hpos ⟨pos_of_mul_pos_right h1 hD.le, pos_of_mul_pos_right h2 hD.le,
            pos_of_mul_pos_right h3 hD.le⟩
      rw [Set.indicator_of_notMem hnot, mul_zero]

private lemma triSignedInd_origin_alg_pos {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (h0 : 0 < a₀) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb₀ : b₀ ≠ 0) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hpl : b₀ * a₀ + b₁ * a₁ + b₂ * a₂ = 0) :
    (if 0 < b₂ ∧ 0 < b₀ ∧ 0 < b₁ then (1 : ℝ)
      else if b₂ < 0 ∧ b₀ < 0 ∧ b₁ < 0 then -1 else 0) =
    ((1 - sgnR a₀ * sgnR a₁) * sgnR b₂ + (1 - sgnR a₁ * sgnR a₂) * sgnR b₀ +
      (1 - sgnR a₂ * sgnR a₀) * sgnR b₁) / 4 := by
  have hs : ∀ {t : ℝ}, 0 < t → sgnR t = 1 := fun ht ↦ by
    unfold sgnR; exact ite_eq_left_iff.mpr (fun h ↦ (h ht).elim)
  have hsn : ∀ {t : ℝ}, t < 0 → sgnR t = -1 := fun ht ↦ by
    unfold sgnR; rw [ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr ht.le h).elim)]
    exact ite_eq_left_iff.mpr (fun h ↦ (h ht).elim)
  rcases lt_or_gt_of_ne ha₁ with h1 | h1 <;> rcases lt_or_gt_of_ne ha₂ with h2 | h2
  · rw [hs h0, hsn h1, hsn h2]
    rcases lt_or_gt_of_ne hb₁ with g1 | g1 <;> rcases lt_or_gt_of_ne hb₂ with g2 | g2
    · have g0 : b₀ < 0 := by nlinarith [mul_pos_of_neg_of_neg g1 h1, mul_pos_of_neg_of_neg g2 h2]
      rw [hsn g1, hsn g2, ite_eq_right_iff.mpr (fun h ↦ by linarith [h.1]),
        ite_eq_left_iff.mpr (fun h ↦ (h ⟨g2, g0, g1⟩).elim)]; ring
    · rw [hsn g1, hs g2, ite_eq_right_iff.mpr (fun h ↦ by linarith [h.2.2]),
        ite_eq_right_iff.mpr (fun h ↦ by linarith [h.1])]; ring
    · rw [hs g1, hsn g2, ite_eq_right_iff.mpr (fun h ↦ by linarith [h.1]),
        ite_eq_right_iff.mpr (fun h ↦ by linarith [h.2.2])]; ring
    · have g0 : 0 < b₀ := by nlinarith [mul_neg_of_pos_of_neg g1 h1, mul_neg_of_pos_of_neg g2 h2]
      rw [hs g1, hs g2, ite_eq_left_iff.mpr (fun h ↦ (h ⟨g2, g0, g1⟩).elim)]; ring
  · rw [hs h0, hsn h1, hs h2]
    rcases lt_or_gt_of_ne hb₀ with g0 | g0 <;> rcases lt_or_gt_of_ne hb₂ with g2 | g2
    · have g1 : b₁ < 0 := by nlinarith [mul_neg_of_neg_of_pos g0 h0, mul_neg_of_neg_of_pos g2 h2]
      rw [hsn g0, hsn g2, ite_eq_right_iff.mpr (fun h ↦ by linarith [h.1]),
        ite_eq_left_iff.mpr (fun h ↦ (h ⟨g2, g0, g1⟩).elim)]; ring
    · rw [hsn g0, hs g2, ite_eq_right_iff.mpr (fun h ↦ by linarith [h.2.1]),
        ite_eq_right_iff.mpr (fun h ↦ by linarith [h.1])]; ring
    · rw [hs g0, hsn g2, ite_eq_right_iff.mpr (fun h ↦ by linarith [h.1]),
        ite_eq_right_iff.mpr (fun h ↦ by linarith [h.2.1])]; ring
    · have g1 : 0 < b₁ := by nlinarith [mul_pos g0 h0, mul_pos g2 h2]
      rw [hs g0, hs g2, ite_eq_left_iff.mpr (fun h ↦ (h ⟨g2, g0, g1⟩).elim)]; ring
  · rw [hs h0, hs h1, hsn h2]
    rcases lt_or_gt_of_ne hb₀ with g0 | g0 <;> rcases lt_or_gt_of_ne hb₁ with g1 | g1
    · have g2 : b₂ < 0 := by nlinarith [mul_neg_of_neg_of_pos g0 h0, mul_neg_of_neg_of_pos g1 h1]
      rw [hsn g0, hsn g1, ite_eq_right_iff.mpr (fun h ↦ by linarith [h.1]),
        ite_eq_left_iff.mpr (fun h ↦ (h ⟨g2, g0, g1⟩).elim)]; ring
    · rw [hsn g0, hs g1, ite_eq_right_iff.mpr (fun h ↦ by linarith [h.2.1]),
        ite_eq_right_iff.mpr (fun h ↦ by linarith [h.2.2])]; ring
    · rw [hs g0, hsn g1, ite_eq_right_iff.mpr (fun h ↦ by linarith [h.2.2]),
        ite_eq_right_iff.mpr (fun h ↦ by linarith [h.2.1])]; ring
    · have g2 : 0 < b₂ := by nlinarith [mul_pos g0 h0, mul_pos g1 h1]
      rw [hs g0, hs g1, ite_eq_left_iff.mpr (fun h ↦ (h ⟨g2, g0, g1⟩).elim)]; ring
  · rw [hs h0, hs h1, hs h2]
    rw [ite_eq_right_iff.mpr (fun h ↦ by
          linarith [mul_pos h.2.1 h0, mul_pos h.2.2 h1, mul_pos h.1 h2]),
      ite_eq_right_iff.mpr (fun h ↦ by
        linarith [mul_neg_of_neg_of_pos h.2.1 h0, mul_neg_of_neg_of_pos h.2.2 h1,
          mul_neg_of_neg_of_pos h.1 h2])]
    ring

private lemma triSignedInd_edge_eq (u v : EuclideanSpace ℝ (Fin 2)) (p : ℝ × ℝ)
    (hu : det2 u (mkVec2 p.1 p.2) ≠ 0) (hv : det2 v (mkVec2 p.1 p.2) ≠ 0)
    (huv : det2 (v - u) (mkVec2 p.1 p.2 - u) ≠ 0) :
    triSignedInd 0 u v p =
      (sgnR (det2 u (mkVec2 p.1 p.2)) - sgnR (det2 v (mkVec2 p.1 p.2))) / 2 *
        (1 + sgnR (det2 u (mkVec2 p.1 p.2)) * sgnR (det2 (v - u) (mkVec2 p.1 p.2 - u))) / 2 := by
  rw [triSignedInd_eq_of_dets]
  have h1 : det2 (u - 0) (mkVec2 p.1 p.2 - 0) = det2 u (mkVec2 p.1 p.2) := by simp
  have h3 : det2 (0 - v) (mkVec2 p.1 p.2 - v) = -det2 v (mkVec2 p.1 p.2) := by
    simp only [det2_def, PiLp.sub_apply, PiLp.zero_apply]; ring
  rw [h1, h3]
  rcases lt_or_gt_of_ne hu with hu' | hu' <;> rcases lt_or_gt_of_ne hv with hv' | hv' <;>
    rcases lt_or_gt_of_ne huv with huv' | huv' <;>
    simp only [sgnR, hu', hv', huv', not_lt.mpr hu'.le, not_lt.mpr hv'.le, not_lt.mpr huv'.le,
      neg_pos, neg_lt_zero, ite_true, ite_false, and_true, and_false] <;> norm_num

private lemma triSignedIntegral_eq_integral_ind (f : ℝ → ℝ → ℝ)
    (a b c : EuclideanSpace ℝ (Fin 2))
    (hf : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (openTri a b c) volume) :
    triSignedIntegral f a b c = ∫ p : ℝ × ℝ, triSignedInd a b c p * f p.1 p.2 := by
  have hsgn : triSignedIntegral f a b c = sgnR (det2 (b - a) (c - a)) * triIntegral f a b c := by
    rw [triSignedIntegral_def, triIntegral_def, ← mul_assoc, sgnR_mul_abs]
  rw [hsgn, triIntegral_eq_setIntegral_openTri f a b c hf, ← integral_const_mul,
    ← integral_indicator (measurableSet_openTri a b c)]
  congr 1; ext p; unfold triSignedInd; by_cases hp : p ∈ openTri a b c <;> simp [hp]

private lemma triSignedIntegral_swap (f : ℝ → ℝ → ℝ) (a b c : EuclideanSpace ℝ (Fin 2))
    (hf : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (openTri a b c) volume) :
    triSignedIntegral f a c b = -triSignedIntegral f a b c := by
  have hop : openTri a c b = openTri a b c := by
    ext p
    have hD : det2 (c - a) (b - a) = -det2 (b - a) (c - a) := det2_swap _ _
    have h1 : det2 (c - a) (mkVec2 p.1 p.2 - a) = -det2 (a - c) (mkVec2 p.1 p.2 - c) := by
      simp only [det2_def, PiLp.sub_apply]; ring
    have h2 : det2 (b - c) (mkVec2 p.1 p.2 - c) = -det2 (c - b) (mkVec2 p.1 p.2 - b) := by
      simp only [det2_def, PiLp.sub_apply]; ring
    have h3 : det2 (a - b) (mkVec2 p.1 p.2 - b) = -det2 (b - a) (mkVec2 p.1 p.2 - a) := by
      simp only [det2_def, PiLp.sub_apply]; ring
    rw [openTri_def, openTri_def]; change (0 < _ ∧ 0 < _ ∧ 0 < _) ↔ (0 < _ ∧ 0 < _ ∧ 0 < _)
    rw [hD, h1, h2, h3]; simp only [neg_mul_neg]; tauto
  rw [triSignedIntegral_eq_integral_ind f a c b (hop.symm ▸ hf),
    triSignedIntegral_eq_integral_ind f a b c hf, ← integral_neg]
  congr 1; ext p; unfold triSignedInd; rw [hop, det2_swap (c - a) (b - a), sgnR_neg]; ring

private lemma triSignedIntegral_cyclic (f : ℝ → ℝ → ℝ) (a b c : EuclideanSpace ℝ (Fin 2))
    (hf : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (openTri a b c) volume) :
    triSignedIntegral f b c a = triSignedIntegral f a b c := by
  have hD : det2 (c - b) (a - b) = det2 (b - a) (c - a) := by
    simp only [det2_def, PiLp.sub_apply]; ring
  have hop : openTri b c a = openTri a b c := by
    ext p; rw [openTri_def, openTri_def, hD]; change (0 < _ ∧ _ ∧ _) ↔ (0 < _ ∧ _ ∧ _); tauto
  rw [triSignedIntegral_eq_integral_ind f b c a (hop.symm ▸ hf),
    triSignedIntegral_eq_integral_ind f a b c hf]
  congr 1; ext p; unfold triSignedInd; rw [hop, hD]

/-- Unified signed-triangle decomposition around the origin:
`triSignedIntegral f v₀ v₁ v₂ = triSignedIntegral f 0 v₀ v₁ + triSignedIntegral f 0 v₁ v₂ +
triSignedIntegral f 0 v₂ v₀`. -/
theorem triSignedIntegral_decomp_origin (f : ℝ → ℝ → ℝ) (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2))
    (hT : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (openTri v₀ v₁ v₂) volume)
    (h01 : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (openTri 0 v₀ v₁) volume)
    (h12 : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (openTri 0 v₁ v₂) volume)
    (h20 : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (openTri 0 v₂ v₀) volume) :
    triSignedIntegral f v₀ v₁ v₂ =
      triSignedIntegral f 0 v₀ v₁ + triSignedIntegral f 0 v₁ v₂ + triSignedIntegral f 0 v₂ v₀ := by
  have hzero_v : ∀ a b : EuclideanSpace ℝ (Fin 2), a = 0 ∨ b = 0 ∨ a = b →
      triSignedIntegral f 0 a b = 0 := fun a b hab ↦ by
    rw [triSignedIntegral_def]
    rcases hab with rfl | rfl | rfl
    · simp [det2_def]
    · simp [det2_def]
    · rw [show det2 (a - 0) (a - 0) = 0 by simp only [det2_def, sub_zero]; ring, zero_mul]
  by_cases hv0 : v₀ = 0
  · subst hv0; rw [hzero_v 0 v₁ (Or.inl rfl), hzero_v v₂ 0 (Or.inr (Or.inl rfl))]; ring
  by_cases hv1 : v₁ = 0
  · subst hv1; rw [hzero_v v₀ 0 (Or.inr (Or.inl rfl)), hzero_v 0 v₂ (Or.inl rfl), zero_add,
      zero_add]; exact (triSignedIntegral_cyclic f v₀ 0 v₂ hT).symm
  by_cases hv2 : v₂ = 0
  · subst hv2; rw [hzero_v v₁ 0 (Or.inr (Or.inl rfl)), hzero_v 0 v₀ (Or.inl rfl), add_zero,
      add_zero]
    have hcyc := triSignedIntegral_cyclic f v₀ v₁ 0 hT
    have hcyc2 := triSignedIntegral_cyclic f v₁ 0 v₀ (by
      have hD : det2 (0 - v₁) (v₀ - v₁) = det2 (v₁ - v₀) (0 - v₀) := by
        simp only [det2_def, PiLp.sub_apply]; ring
      have hop : openTri v₁ 0 v₀ = openTri v₀ v₁ 0 := by
        ext p; rw [openTri_def, openTri_def, hD]; change (0 < _ ∧ _ ∧ _) ↔ (0 < _ ∧ _ ∧ _); tauto
      exact hop.symm ▸ hT)
    linarith
  by_cases h01eq : v₀ = v₁
  · subst h01eq
    rw [triSignedIntegral_def, show det2 (v₀ - v₀) (v₂ - v₀) = 0 by simp [det2_def], zero_mul,
      hzero_v v₀ v₀ (Or.inr (Or.inr rfl)), zero_add, triSignedIntegral_swap f 0 v₀ v₂ h12]; ring
  by_cases h12eq : v₁ = v₂
  · subst h12eq
    rw [triSignedIntegral_def, show det2 (v₁ - v₀) (v₁ - v₀) = 0 by simp only [det2_def]; ring,
      zero_mul, hzero_v v₁ v₁ (Or.inr (Or.inr rfl)), add_zero,
      triSignedIntegral_swap f 0 v₀ v₁ h01]; ring
  by_cases h20eq : v₂ = v₀
  · subst h20eq
    rw [triSignedIntegral_def, show det2 (v₁ - v₂) (v₂ - v₂) = 0 by simp [det2_def], zero_mul,
      hzero_v v₂ v₂ (Or.inr (Or.inr rfl)), add_zero, triSignedIntegral_swap f 0 v₂ v₁ h01]; ring
  have hae_det : ∀ (u w : EuclideanSpace ℝ (Fin 2)), u ≠ 0 →
      ∀ᵐ p : ℝ × ℝ ∂volume, det2 u (mkVec2 p.1 p.2 - w) ≠ 0 := fun u w hu ↦ by
    rw [MeasureTheory.ae_iff]
    have hset : {p : ℝ × ℝ | ¬det2 u (mkVec2 p.1 p.2 - w) ≠ 0} =
        {p : ℝ × ℝ | (-u 1) * p.1 + u 0 * p.2 = u 0 * w 1 - u 1 * w 0} := by
      ext p; simp only [Set.mem_ofPred_eq, not_not, det2_def, PiLp.sub_apply, mkVec2_apply_zero,
        mkVec2_apply_one]; constructor <;> intro h <;> linarith
    rw [hset]
    have hab : -u 1 ≠ 0 ∨ u 0 ≠ 0 := by
      rcases (ne_zero_iff_coords u).mp hu with h | h
      · exact Or.inr h
      · exact Or.inl (neg_ne_zero.mpr h)
    exact volume_line_eq_zero hab
  have hae_orig : ∀ u : EuclideanSpace ℝ (Fin 2), u ≠ 0 →
      ∀ᵐ p : ℝ × ℝ ∂volume, det2 u (mkVec2 p.1 p.2) ≠ 0 := fun u hu ↦ by
    simpa only [sub_zero] using hae_det u 0 hu
  have hint_ind : ∀ a b c : EuclideanSpace ℝ (Fin 2),
      IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (openTri a b c) volume →
      Integrable (fun p : ℝ × ℝ ↦ triSignedInd a b c p * f p.1 p.2) volume := fun a b c h ↦ by
    have h1 := ((integrable_indicator_iff (measurableSet_openTri a b c)).mpr h).const_mul
      (sgnR (det2 (b - a) (c - a)))
    refine h1.congr (Filter.Eventually.of_forall fun p ↦ ?_)
    unfold triSignedInd; by_cases hp : p ∈ openTri a b c <;> simp [hp]
  have hint12 : Integrable (fun p : ℝ × ℝ ↦
      triSignedInd 0 v₀ v₁ p * f p.1 p.2 + triSignedInd 0 v₁ v₂ p * f p.1 p.2) volume :=
    (hint_ind 0 v₀ v₁ h01).add (hint_ind 0 v₁ v₂ h12)
  have hsum12 := integral_add (hint_ind 0 v₀ v₁ h01) (hint_ind 0 v₁ v₂ h12)
  have hsum123 := integral_add hint12 (hint_ind 0 v₂ v₀ h20)
  rw [triSignedIntegral_eq_integral_ind f v₀ v₁ v₂ hT,
    triSignedIntegral_eq_integral_ind f 0 v₀ v₁ h01,
    triSignedIntegral_eq_integral_ind f 0 v₁ v₂ h12,
    triSignedIntegral_eq_integral_ind f 0 v₂ v₀ h20, ← hsum12, ← hsum123]
  refine integral_congr_ae ?_
  filter_upwards [hae_orig v₀ hv0, hae_orig v₁ hv1, hae_orig v₂ hv2,
    hae_det (v₁ - v₀) v₀ (sub_ne_zero.mpr (Ne.symm h01eq)),
    hae_det (v₂ - v₁) v₁ (sub_ne_zero.mpr (Ne.symm h12eq)),
    hae_det (v₀ - v₂) v₂ (sub_ne_zero.mpr (Ne.symm h20eq))]
    with p h0 h1 h2 e01 e12 e20
  have hind : triSignedInd v₀ v₁ v₂ p =
      triSignedInd 0 v₀ v₁ p + triSignedInd 0 v₁ v₂ p + triSignedInd 0 v₂ v₀ p := by
    rw [triSignedInd_edge_eq v₀ v₁ p h0 h1 e01, triSignedInd_edge_eq v₁ v₂ p h1 h2 e12,
      triSignedInd_edge_eq v₂ v₀ p h2 h0 e20, triSignedInd_eq_of_dets]
    have hsq : ∀ {t : ℝ}, t ≠ 0 → sgnR t ^ 2 = 1 := fun ht ↦ by
      unfold sgnR; rcases lt_or_gt_of_ne ht with h | h
      · rw [ite_eq_right_iff.mpr (fun hc ↦ (not_lt.mpr h.le hc).elim),
          ite_eq_left_iff.mpr (fun hc ↦ (hc h).elim)]; norm_num
      · rw [ite_eq_left_iff.mpr (fun hc ↦ (hc h).elim)]; norm_num
    have hsum_eq :
        (sgnR (det2 v₀ (mkVec2 p.1 p.2)) - sgnR (det2 v₁ (mkVec2 p.1 p.2))) / 2 *
          (1 + sgnR (det2 v₀ (mkVec2 p.1 p.2)) * sgnR (det2 (v₁ - v₀) (mkVec2 p.1 p.2 - v₀))) / 2 +
        (sgnR (det2 v₁ (mkVec2 p.1 p.2)) - sgnR (det2 v₂ (mkVec2 p.1 p.2))) / 2 *
          (1 + sgnR (det2 v₁ (mkVec2 p.1 p.2)) * sgnR (det2 (v₂ - v₁) (mkVec2 p.1 p.2 - v₁))) / 2 +
        (sgnR (det2 v₂ (mkVec2 p.1 p.2)) - sgnR (det2 v₀ (mkVec2 p.1 p.2))) / 2 *
          (1 + sgnR (det2 v₂ (mkVec2 p.1 p.2)) * sgnR (det2 (v₀ - v₂) (mkVec2 p.1 p.2 - v₂))) / 2 =
        ((1 - sgnR (det2 v₀ (mkVec2 p.1 p.2)) * sgnR (det2 v₁ (mkVec2 p.1 p.2))) *
            sgnR (det2 (v₁ - v₀) (mkVec2 p.1 p.2 - v₀)) +
          (1 - sgnR (det2 v₁ (mkVec2 p.1 p.2)) * sgnR (det2 v₂ (mkVec2 p.1 p.2))) *
            sgnR (det2 (v₂ - v₁) (mkVec2 p.1 p.2 - v₁)) +
          (1 - sgnR (det2 v₂ (mkVec2 p.1 p.2)) * sgnR (det2 v₀ (mkVec2 p.1 p.2))) *
            sgnR (det2 (v₀ - v₂) (mkVec2 p.1 p.2 - v₂))) / 4 := by
      have s0 := hsq h0; have s1 := hsq h1; have s2 := hsq h2
      linear_combination
        (1 / 4 * sgnR (det2 (v₁ - v₀) (mkVec2 p.1 p.2 - v₀))) * s0 +
        (1 / 4 * sgnR (det2 (v₂ - v₁) (mkVec2 p.1 p.2 - v₁))) * s1 +
        (1 / 4 * sgnR (det2 (v₀ - v₂) (mkVec2 p.1 p.2 - v₂))) * s2
    rw [hsum_eq]
    have hpl : det2 (v₂ - v₁) (mkVec2 p.1 p.2 - v₁) * det2 v₀ (mkVec2 p.1 p.2) +
        det2 (v₀ - v₂) (mkVec2 p.1 p.2 - v₂) * det2 v₁ (mkVec2 p.1 p.2) +
        det2 (v₁ - v₀) (mkVec2 p.1 p.2 - v₀) * det2 v₂ (mkVec2 p.1 p.2) = 0 := by
      simp only [det2_def, PiLp.sub_apply]; ring
    rcases lt_or_gt_of_ne h0 with h0' | h0'
    · have hpl' : det2 (v₂ - v₁) (mkVec2 p.1 p.2 - v₁) * (-det2 v₀ (mkVec2 p.1 p.2)) +
          det2 (v₀ - v₂) (mkVec2 p.1 p.2 - v₂) * (-det2 v₁ (mkVec2 p.1 p.2)) +
          det2 (v₁ - v₀) (mkVec2 p.1 p.2 - v₀) * (-det2 v₂ (mkVec2 p.1 p.2)) = 0 := by linarith
      have halg := triSignedInd_origin_alg_pos (neg_pos.mpr h0') (neg_ne_zero.mpr h1)
        (neg_ne_zero.mpr h2) e12 e20 e01 hpl'
      simpa only [sgnR_neg, neg_mul_neg] using halg
    · exact triSignedInd_origin_alg_pos h0' h1 h2 e12 e20 e01 hpl
  rw [hind]; ring

private lemma triSignedIntegral_eq_triIntegral_of_pos (f : ℝ → ℝ → ℝ)
    {a b c : EuclideanSpace ℝ (Fin 2)} (h : 0 < det2 (b - a) (c - a)) :
    triSignedIntegral f a b c = triIntegral f a b c := by
  rw [triSignedIntegral_def, triIntegral_def, abs_of_pos h]

private lemma triSignedIntegral_eq_neg_triIntegral_of_neg (f : ℝ → ℝ → ℝ)
    {a b c : EuclideanSpace ℝ (Fin 2)} (h : det2 (b - a) (c - a) < 0)
    (hf : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (openTri a c b) volume) :
    triSignedIntegral f a b c = -triIntegral f a c b := by
  have hpos : 0 < det2 (c - a) (b - a) := by rw [det2_swap]; linarith
  have hsw := triSignedIntegral_swap f a c b hf
  rw [triSignedIntegral_eq_triIntegral_of_pos f hpos] at hsw; linarith

/-- Triangle Case (a) (interior source point): `T = T₁ + T₂ + T₃`. -/
theorem triIntegral_case_interior (f : ℝ → ℝ → ℝ) (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2))
    (hpos : 0 < det2 (v₁ - v₀) (v₂ - v₀))
    (h01p : 0 < det2 v₀ v₁) (h12p : 0 < det2 v₁ v₂) (h20p : 0 < det2 v₂ v₀)
    (hT : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (openTri v₀ v₁ v₂) volume)
    (h01 : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (openTri 0 v₀ v₁) volume)
    (h12 : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (openTri 0 v₁ v₂) volume)
    (h20 : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (openTri 0 v₂ v₀) volume) :
    triIntegral f v₀ v₁ v₂ =
      triIntegral f 0 v₀ v₁ + triIntegral f 0 v₁ v₂ + triIntegral f 0 v₂ v₀ := by
  have hd := triSignedIntegral_decomp_origin f v₀ v₁ v₂ hT h01 h12 h20
  rw [triSignedIntegral_eq_triIntegral_of_pos f hpos,
    triSignedIntegral_eq_triIntegral_of_pos f (by simpa using h01p),
    triSignedIntegral_eq_triIntegral_of_pos f (by simpa using h12p),
    triSignedIntegral_eq_triIntegral_of_pos f (by simpa using h20p)] at hd
  exact hd

/-- Triangle Case (b) (edge source point with `det2 v₂ v₀ = 0`): `T = T₁ + T₂`. -/
theorem triIntegral_case_edge (f : ℝ → ℝ → ℝ) (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2))
    (hpos : 0 < det2 (v₁ - v₀) (v₂ - v₀))
    (h01p : 0 < det2 v₀ v₁) (h12p : 0 < det2 v₁ v₂) (h20z : det2 v₂ v₀ = 0)
    (hT : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (openTri v₀ v₁ v₂) volume)
    (h01 : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (openTri 0 v₀ v₁) volume)
    (h12 : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (openTri 0 v₁ v₂) volume)
    (h20 : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (openTri 0 v₂ v₀) volume) :
    triIntegral f v₀ v₁ v₂ = triIntegral f 0 v₀ v₁ + triIntegral f 0 v₁ v₂ := by
  have hd := triSignedIntegral_decomp_origin f v₀ v₁ v₂ hT h01 h12 h20
  rw [triSignedIntegral_eq_triIntegral_of_pos f hpos,
    triSignedIntegral_eq_triIntegral_of_pos f (by simpa using h01p),
    triSignedIntegral_eq_triIntegral_of_pos f (by simpa using h12p),
    triSignedIntegral_def f 0 v₂ v₀, sub_zero, sub_zero, h20z, zero_mul, add_zero] at hd
  exact hd

/-- Triangle Case (c) (corner source point `v₀ = 0`): `T = T₀`. -/
theorem triIntegral_case_corner (f : ℝ → ℝ → ℝ) (v₁ v₂ : EuclideanSpace ℝ (Fin 2))
    (hpos : 0 < det2 v₁ v₂) :
    triIntegral f 0 v₁ v₂ = triSignedIntegral f 0 v₁ v₂ :=
  (triSignedIntegral_eq_triIntegral_of_pos f (by simpa using hpos)).symm

/-- Triangle Case (d) (exterior source point near edge `v₂ v₀`): `T = T₁ + T₂ - T₃`. -/
theorem triIntegral_case_exterior_edge (f : ℝ → ℝ → ℝ) (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2))
    (hpos : 0 < det2 (v₁ - v₀) (v₂ - v₀))
    (h01p : 0 < det2 v₀ v₁) (h12p : 0 < det2 v₁ v₂) (h20n : det2 v₂ v₀ < 0)
    (hT : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (openTri v₀ v₁ v₂) volume)
    (h01 : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (openTri 0 v₀ v₁) volume)
    (h12 : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (openTri 0 v₁ v₂) volume)
    (h20 : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (openTri 0 v₂ v₀) volume)
    (h02 : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (openTri 0 v₀ v₂) volume) :
    triIntegral f v₀ v₁ v₂ =
      triIntegral f 0 v₀ v₁ + triIntegral f 0 v₁ v₂ - triIntegral f 0 v₀ v₂ := by
  have hd := triSignedIntegral_decomp_origin f v₀ v₁ v₂ hT h01 h12 h20
  rw [triSignedIntegral_eq_triIntegral_of_pos f hpos,
    triSignedIntegral_eq_triIntegral_of_pos f (by simpa using h01p),
    triSignedIntegral_eq_triIntegral_of_pos f (by simpa using h12p),
    triSignedIntegral_eq_neg_triIntegral_of_neg f (by simpa using h20n) h02] at hd
  linarith

/-- Triangle Case (e) (exterior source point near corner `v₁`): `T = T₁ - T₂ - T₃`. -/
theorem triIntegral_case_exterior_corner (f : ℝ → ℝ → ℝ) (v₀ v₁ v₂ : EuclideanSpace ℝ (Fin 2))
    (hpos : 0 < det2 (v₁ - v₀) (v₂ - v₀))
    (h01n : det2 v₀ v₁ < 0) (h12n : det2 v₁ v₂ < 0) (h20p : 0 < det2 v₂ v₀)
    (hT : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (openTri v₀ v₁ v₂) volume)
    (h01 : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (openTri 0 v₀ v₁) volume)
    (h12 : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (openTri 0 v₁ v₂) volume)
    (h20 : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (openTri 0 v₂ v₀) volume)
    (h10 : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (openTri 0 v₁ v₀) volume)
    (h21 : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (openTri 0 v₂ v₁) volume) :
    triIntegral f v₀ v₁ v₂ =
      triIntegral f 0 v₂ v₀ - triIntegral f 0 v₁ v₀ - triIntegral f 0 v₂ v₁ := by
  have hd := triSignedIntegral_decomp_origin f v₀ v₁ v₂ hT h01 h12 h20
  rw [triSignedIntegral_eq_triIntegral_of_pos f hpos,
    triSignedIntegral_eq_neg_triIntegral_of_neg f (by simpa using h01n) h10,
    triSignedIntegral_eq_neg_triIntegral_of_neg f (by simpa using h12n) h21,
    triSignedIntegral_eq_triIntegral_of_pos f (by simpa using h20p)] at hd
  linarith

/-- Pulled-back binary quadratic form `Q̄` on the reference triangle for `(0, (x₁,y₁), (x₂,y₂))`. -/
def triPullbackForm (Q : TauCeti.BinaryQuadraticForm ℝ) (x₁ y₁ x₂ y₂ : ℝ) :
    TauCeti.BinaryQuadraticForm ℝ :=
  ⟨Q.eval x₁ y₁, 2 * Q.a * x₁ * x₂ + Q.b * (x₂ * y₁ + x₁ * y₂) + 2 * Q.c * y₁ * y₂, Q.eval x₂ y₂⟩

lemma triPullbackForm_def (Q : TauCeti.BinaryQuadraticForm ℝ) (x₁ y₁ x₂ y₂ : ℝ) :
    triPullbackForm Q x₁ y₁ x₂ y₂ =
      ⟨Q.eval x₁ y₁, 2 * Q.a * x₁ * x₂ + Q.b * (x₂ * y₁ + x₁ * y₂) + 2 * Q.c * y₁ * y₂,
        Q.eval x₂ y₂⟩ := by rfl

lemma triPullbackForm_eval (Q : TauCeti.BinaryQuadraticForm ℝ) (x₁ y₁ x₂ y₂ x y : ℝ) :
    (triPullbackForm Q x₁ y₁ x₂ y₂).eval x y = Q.eval (x₁ * x + x₂ * y) (y₁ * x + y₂ * y) := by
  rw [TauCeti.BinaryQuadraticForm.eval_def, TauCeti.BinaryQuadraticForm.eval_def,
    triPullbackForm_def, TauCeti.BinaryQuadraticForm.eval_def,
    TauCeti.BinaryQuadraticForm.eval_def]; ring

lemma triPullbackForm_discrim (Q : TauCeti.BinaryQuadraticForm ℝ) (x₁ y₁ x₂ y₂ : ℝ) :
    (triPullbackForm Q x₁ y₁ x₂ y₂).discrim = (x₁ * y₂ - x₂ * y₁) ^ 2 * Q.discrim := by
  rw [TauCeti.BinaryQuadraticForm.discrim_def, TauCeti.BinaryQuadraticForm.discrim_def,
    discrim, discrim, triPullbackForm_def, TauCeti.BinaryQuadraticForm.eval_def,
    TauCeti.BinaryQuadraticForm.eval_def]; ring

lemma IsPosDefForm.triPullback {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q)
    {x₁ y₁ x₂ y₂ : ℝ} (hdet : x₁ * y₂ - x₂ * y₁ ≠ 0) :
    IsPosDefForm (triPullbackForm Q x₁ y₁ x₂ y₂) := by
  have h1 : x₁ ≠ 0 ∨ y₁ ≠ 0 := by
    by_contra h; push Not at h; exact hdet (by rw [h.1, h.2]; ring)
  apply isPosDefForm_of_a_pos_discrim_neg
  · rw [triPullbackForm_def]; exact hQ.eval_pos h1
  · rw [triPullbackForm_discrim]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hdet) hQ.discrim_neg

/-- Affine pullback of an origin-vertex triangle integral onto the reference simplex
(Section 2.4.2). -/
theorem triIntegral_origin_pullback (Q : TauCeti.BinaryQuadraticForm ℝ) (p : ℤ) (q r : ℕ)
    {x₁ y₁ x₂ y₂ : ℝ} (hdet : 0 < x₁ * y₂ - x₂ * y₁) :
    triIntegral (fun u v ↦ quadR2 Q u v ^ p * u ^ q * v ^ r)
        0 (mkVec2 x₁ y₁) (mkVec2 x₂ y₂) =
      (x₁ * y₂ - x₂ * y₁) * ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..(1 - y),
        quadR2 (triPullbackForm Q x₁ y₁ x₂ y₂) x y ^ p *
          (x₁ * x + x₂ * y) ^ q * (y₁ * x + y₂ * y) ^ r := by
  rw [triIntegral_def]
  have hd : det2 (mkVec2 x₁ y₁ - 0) (mkVec2 x₂ y₂ - 0) = x₁ * y₂ - x₂ * y₁ := by
    simp [det2_def]; ring
  rw [hd, abs_of_pos hdet]
  congr 1; congr 1; ext y; congr 1; ext x
  have h0 : (triAffine 0 (mkVec2 x₁ y₁) (mkVec2 x₂ y₂) x y) 0 = x₁ * x + x₂ * y := by
    simp [triAffine_def]; ring
  have h1 : (triAffine 0 (mkVec2 x₁ y₁) (mkVec2 x₂ y₂) x y) 1 = y₁ * x + y₂ * y := by
    simp [triAffine_def]; ring
  rw [h0, h1, quadR2_def, quadR2_def, triPullbackForm_eval]

/-- Explicit binomial-convolution coefficients `α_i` in the expansion of
`(x₁ x + x₂ y)^q (y₁ x + y₂ y)^r`. -/
def triBinomCoeff (x₁ y₁ x₂ y₂ : ℝ) (q r i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (q + 1),
    if j ≤ i ∧ i - j ≤ r then
      (Nat.choose q j : ℝ) * (Nat.choose r (i - j) : ℝ) *
        x₁ ^ (q - j) * x₂ ^ j * y₁ ^ (r - (i - j)) * y₂ ^ (i - j)
    else 0

lemma triBinomCoeff_def (x₁ y₁ x₂ y₂ : ℝ) (q r i : ℕ) :
    triBinomCoeff x₁ y₁ x₂ y₂ q r i =
      ∑ j ∈ Finset.range (q + 1),
        if j ≤ i ∧ i - j ≤ r then
          (Nat.choose q j : ℝ) * (Nat.choose r (i - j) : ℝ) *
            x₁ ^ (q - j) * x₂ ^ j * y₁ ^ (r - (i - j)) * y₂ ^ (i - j)
        else 0 := by rfl

/-- Binomial expansion `(x₁ x + x₂ y)^q (y₁ x + y₂ y)^r = ∑_{i=0}^{q+r} α_i x^{q+r-i} y^i`. -/
theorem binom_product_expansion (x₁ y₁ x₂ y₂ x y : ℝ) (q r : ℕ) :
    (x₁ * x + x₂ * y) ^ q * (y₁ * x + y₂ * y) ^ r =
      ∑ i ∈ Finset.range (q + r + 1),
        triBinomCoeff x₁ y₁ x₂ y₂ q r i * x ^ (q + r - i) * y ^ i := by
  rw [add_comm (x₁ * x), add_pow, add_comm (y₁ * x), add_pow, Finset.sum_mul_sum,
    ← Finset.sum_product']
  have hfib := (Finset.sum_fiberwise_of_maps_to
    (s := Finset.range (q + 1) ×ˢ Finset.range (r + 1)) (t := Finset.range (q + r + 1))
    (g := fun jk : ℕ × ℕ ↦ jk.1 + jk.2)
    (fun jk hjk ↦ by
      simp only [Finset.mem_product, Finset.mem_range] at hjk ⊢; omega)
    (fun jk ↦ (x₂ * y) ^ jk.1 * (x₁ * x) ^ (q - jk.1) * (q.choose jk.1 : ℝ) *
      ((y₂ * y) ^ jk.2 * (y₁ * x) ^ (r - jk.2) * (r.choose jk.2 : ℝ)))).symm
  rw [hfib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [triBinomCoeff_def, Finset.sum_mul, Finset.sum_mul]
  trans ∑ j ∈ Finset.range (q + 1) with j ≤ i ∧ i - j ≤ r,
      ((Nat.choose q j : ℝ) * (Nat.choose r (i - j) : ℝ) *
        x₁ ^ (q - j) * x₂ ^ j * y₁ ^ (r - (i - j)) * y₂ ^ (i - j)) *
        x ^ (q + r - i) * y ^ i
  swap
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  refine Finset.sum_bij (fun jk _ ↦ jk.1) ?_ ?_ ?_ ?_
  · intro jk hjk
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hjk ⊢
    exact ⟨hjk.1.1, by omega, by omega⟩
  · intro jk₁ h₁ jk₂ h₂ heq
    simp only [Finset.mem_filter] at h₁ h₂; exact Prod.ext heq (by omega)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    exact ⟨(j, i - j), by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
                          exact ⟨⟨hj.1, by omega⟩, by omega⟩, rfl⟩
  · intro jk hjk
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hjk
    have hk : jk.2 = i - jk.1 := by omega
    rw [hk, mul_pow, mul_pow, mul_pow, mul_pow]
    have hx : x ^ (q - jk.1) * x ^ (r - (i - jk.1)) = x ^ (q + r - i) := by
      rw [← pow_add]; congr 1; omega
    have hy : y ^ jk.1 * y ^ (i - jk.1) = y ^ i := by
      rw [← pow_add]; congr 1; omega
    calc x₂ ^ jk.1 * y ^ jk.1 * (x₁ ^ (q - jk.1) * x ^ (q - jk.1)) * ↑(q.choose jk.1) *
            (y₂ ^ (i - jk.1) * y ^ (i - jk.1) * (y₁ ^ (r - (i - jk.1)) * x ^ (r - (i - jk.1))) *
              ↑(r.choose (i - jk.1)))
        = (↑(q.choose jk.1) * ↑(r.choose (i - jk.1)) * x₁ ^ (q - jk.1) * x₂ ^ jk.1 *
            y₁ ^ (r - (i - jk.1)) * y₂ ^ (i - jk.1)) *
            (x ^ (q - jk.1) * x ^ (r - (i - jk.1))) * (y ^ jk.1 * y ^ (i - jk.1)) := by ring
      _ = _ := by rw [hx, hy]

/-- Normalized reference-triangle quadratic form `⟨1, b̄/ā, c̄/ā⟩`. -/
noncomputable def triNormForm (Q : TauCeti.BinaryQuadraticForm ℝ) (x₁ y₁ x₂ y₂ : ℝ) :
    TauCeti.BinaryQuadraticForm ℝ :=
  let Qb := triPullbackForm Q x₁ y₁ x₂ y₂
  ⟨1, Qb.b / Qb.a, Qb.c / Qb.a⟩

lemma triNormForm_def (Q : TauCeti.BinaryQuadraticForm ℝ) (x₁ y₁ x₂ y₂ : ℝ) :
    triNormForm Q x₁ y₁ x₂ y₂ =
      ⟨1, (triPullbackForm Q x₁ y₁ x₂ y₂).b / (triPullbackForm Q x₁ y₁ x₂ y₂).a,
        (triPullbackForm Q x₁ y₁ x₂ y₂).c / (triPullbackForm Q x₁ y₁ x₂ y₂).a⟩ := by rfl

lemma IsPosDefForm.triNorm {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q)
    {x₁ y₁ x₂ y₂ : ℝ} (hdet : x₁ * y₂ - x₂ * y₁ ≠ 0) :
    IsPosDefForm (triNormForm Q x₁ y₁ x₂ y₂) := by
  have hQb := hQ.triPullback hdet
  apply isPosDefForm_of_a_pos_discrim_neg
  · rw [triNormForm_def]; norm_num
  · rw [triNormForm_def, TauCeti.BinaryQuadraticForm.discrim_def, discrim]
    have ha : (triPullbackForm Q x₁ y₁ x₂ y₂).a ≠ 0 := hQb.a_pos.ne'
    have hdisc : 0 < 4 * (triPullbackForm Q x₁ y₁ x₂ y₂).a * (triPullbackForm Q x₁ y₁ x₂ y₂).c -
        (triPullbackForm Q x₁ y₁ x₂ y₂).b ^ 2 := hQb.four_a_c_sub_b_sq_pos
    have hid : ((triPullbackForm Q x₁ y₁ x₂ y₂).b / (triPullbackForm Q x₁ y₁ x₂ y₂).a) ^ 2 -
        4 * 1 * ((triPullbackForm Q x₁ y₁ x₂ y₂).c / (triPullbackForm Q x₁ y₁ x₂ y₂).a) =
        -((4 * (triPullbackForm Q x₁ y₁ x₂ y₂).a * (triPullbackForm Q x₁ y₁ x₂ y₂).c -
          (triPullbackForm Q x₁ y₁ x₂ y₂).b ^ 2) / (triPullbackForm Q x₁ y₁ x₂ y₂).a ^ 2) := by
      field_simp [ha]; ring
    rw [hid]; linarith [div_pos hdisc (sq_pos_of_pos hQb.a_pos)]

/-- Counterexample disproving the misprinted inner integration limits `∫_0^1 ∫_y^1` in
Section 2.4.2 under all standing hypotheses (`Q = ⟨1, 0, 1⟩` positive definite, `p = -1 ≤ -1`
odd, `q = 1`, `r = 0`): for every `y ∈ (0, 1]`, the true inner integral equals
`√((1 - y)² + y²) - y`, whereas the misprinted integral equals `√(1 + y²) - √2 * y`, yielding
strict inequality on `[0, 1]`. -/
theorem eqn_tri_lookup_L1073_disproof :
    let Q : TauCeti.BinaryQuadraticForm ℝ := ⟨1, 0, 1⟩
    let p : ℤ := -1
    IsPosDefForm Q ∧ p ≤ -1 ∧ Odd p ∧
      (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..(1 - y), quadR2 Q x y ^ p * x ^ 1 * y ^ 0) <
        (∫ y in (0 : ℝ)..1, ∫ x in y..1, quadR2 Q x y ^ p * x ^ 1 * y ^ 0) ∧
      (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..(1 - y), quadR2 Q x y ^ p * x ^ 1 * y ^ 0) ≠
        ∫ y in (0 : ℝ)..1, ∫ x in y..1, quadR2 Q x y ^ p * x ^ 1 * y ^ 0 := by
  intro Q p
  have hQ : IsPosDefForm Q := by
    rw [isPosDefForm_iff, TauCeti.BinaryQuadraticForm.discrim_def, discrim]; norm_num [Q]
  have hp_le : p ≤ -1 := le_rfl
  have hp_odd : Odd p := ⟨-1, by norm_num [p]⟩
  have hfn_eq : ∀ {y : ℝ} (hy : 0 < y),
      (fun x : ℝ ↦ quadR2 Q x y ^ p * x ^ 1 * y ^ 0) =
        fun x ↦ x / Real.sqrt (x ^ 2 + y ^ 2) := by
    intro y _
    ext x
    rw [quadR2_def, TauCeti.BinaryQuadraticForm.eval_def]
    simp [Q, p, div_eq_inv_mul]
  have hderiv : ∀ {y : ℝ} (hy : 0 < y) (x : ℝ),
      HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 + y ^ 2)) (x / Real.sqrt (x ^ 2 + y ^ 2)) x := by
    intro y hy x
    have hpos : x ^ 2 + y ^ 2 ≠ 0 := (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos hy)).ne'
    have hinner : HasDerivAt (fun t : ℝ ↦ t ^ 2 + y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).add_const (y ^ 2)
    refine (hinner.sqrt hpos).congr_deriv ?_
    have hsqrt_ne : Real.sqrt (x ^ 2 + y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr
      (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos hy))).ne'
    field_simp [hsqrt_ne]
  have hint : ∀ {y : ℝ} (hy : 0 < y) (a b : ℝ),
      IntervalIntegrable (fun x : ℝ ↦ x / Real.sqrt (x ^ 2 + y ^ 2)) volume a b := by
    intro y hy a b
    refine (Continuous.intervalIntegrable ?_ a b)
    fun_prop (disch := intro x; exact (Real.sqrt_pos.mpr
      (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos hy))).ne')
  let fTrue : ℝ → ℝ := fun y ↦ Real.sqrt ((1 - y) ^ 2 + y ^ 2) - y
  let fBad : ℝ → ℝ := fun y ↦ Real.sqrt (1 + y ^ 2) - Real.sqrt 2 * y
  have htrue_ae :
      ∀ᵐ y ∂volume, y ∈ Set.uIoc (0 : ℝ) 1 →
        (∫ x in (0 : ℝ)..(1 - y), quadR2 Q x y ^ p * x ^ 1 * y ^ 0) = fTrue y := by
    refine Filter.Eventually.of_forall fun y hy ↦ ?_
    have hy_pos : 0 < y := by
      rcases Set.mem_uIoc.mp hy with h | h <;> linarith [h.1, h.2]
    rw [hfn_eq hy_pos, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hderiv hy_pos x) (hint hy_pos 0 (1 - y))]
    simp [fTrue, Real.sqrt_sq hy_pos.le]
  have hbad_ae :
      ∀ᵐ y ∂volume, y ∈ Set.uIoc (0 : ℝ) 1 →
        (∫ x in y..1, quadR2 Q x y ^ p * x ^ 1 * y ^ 0) = fBad y := by
    refine Filter.Eventually.of_forall fun y hy ↦ ?_
    have hy_pos : 0 < y := by
      rcases Set.mem_uIoc.mp hy with h | h <;> linarith [h.1, h.2]
    rw [hfn_eq hy_pos, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hderiv hy_pos x) (hint hy_pos y 1)]
    have hsq2 : Real.sqrt (y ^ 2 + y ^ 2) = Real.sqrt 2 * y := by
      rw [show y ^ 2 + y ^ 2 = 2 * y ^ 2 by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq hy_pos.le]
    simp [fBad, hsq2]
  have hlt : (∫ y in (0 : ℝ)..1, fTrue y) < ∫ y in (0 : ℝ)..1, fBad y := by
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
      (show Continuous fTrue by fun_prop).continuousOn
      (show Continuous fBad by fun_prop).continuousOn
      ?_ ?_
    · intro y hy
      have hy0 : 0 ≤ y := hy.1.le
      have hy1 : y ≤ 1 := hy.2
      set s := Real.sqrt 2
      have hs_sq : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hs_gt1 : 1 < s := by nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
      set A := Real.sqrt ((1 - y) ^ 2 + y ^ 2)
      have hA_nn : 0 ≤ A := Real.sqrt_nonneg _
      have hA_sq : A ^ 2 = (1 - y) ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
      have haux : (s - 1) * A ≤ 1 - (2 - s) * y := by
        have hrhs_nn : 0 ≤ 1 - (2 - s) * y := by nlinarith
        rw [← Real.sqrt_sq (mul_nonneg (by linarith) hA_nn), ← Real.sqrt_sq hrhs_nn]
        refine Real.sqrt_le_sqrt ?_
        have hid : (1 - (2 - s) * y) ^ 2 - ((s - 1) * A) ^ 2 = 2 * (s - 1) * (1 - y) := by
          nlinarith [hs_sq, hA_sq]
        nlinarith
      have hsq_le : (A + (s - 1) * y) ^ 2 ≤ 1 + y ^ 2 := by
        nlinarith [hs_sq, hA_sq, mul_le_mul_of_nonneg_left haux (by linarith : 0 ≤ 2 * y)]
      have hle_sqrt : A + (s - 1) * y ≤ Real.sqrt (1 + y ^ 2) := by
        rw [← Real.sqrt_sq (by nlinarith : 0 ≤ A + (s - 1) * y)]
        exact Real.sqrt_le_sqrt hsq_le
      dsimp [fTrue, fBad]
      linarith
    · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      have hhalf : Real.sqrt ((1 - (1 / 2 : ℝ)) ^ 2 + (1 / 2) ^ 2) = Real.sqrt 2 / 2 := by
        rw [← Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg 2) (by norm_num : (0 : ℝ) ≤ 2))]
        congr 1; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have hs_gt1 : 1 < Real.sqrt 2 := by
        nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2),
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have hlt_sq : Real.sqrt 2 - 1 / 2 < Real.sqrt (1 + (1 / 2 : ℝ) ^ 2) := by
        refine Real.lt_sqrt_of_sq_lt ?_
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      dsimp [fTrue, fBad]
      rw [hhalf]
      linarith
  rw [intervalIntegral.integral_congr_ae htrue_ae, intervalIntegral.integral_congr_ae hbad_ae]
  exact ⟨hQ, hp_le, hp_odd, hlt, hlt.ne⟩

/-- Counterexample disproving the misprinted scaling factor `a^{p/2}` (instead of `ā^{p/2}`) in
Section 2.4.2: for `Q = ⟨1, 0, 1⟩`, `(x₁, y₁) = (2, 0)`, `(x₂, y₂) = (0, 1)`, `p = -1`, we have
`a^{p/2} = 1 ≠ 1/2 = ā^{p/2}`. -/
theorem eqn_tri_lookup_L1073_factor_disproof :
    let Q : TauCeti.BinaryQuadraticForm ℝ := ⟨1, 0, 1⟩
    IsPosDefForm Q ∧
      Q.a ^ ((-1 : ℤ) / (2 : ℝ)) ≠ (triPullbackForm Q 2 0 0 1).a ^ ((-1 : ℤ) / (2 : ℝ)) := by
  intro Q
  have hQ : IsPosDefForm Q := by
    rw [isPosDefForm_iff, TauCeti.BinaryQuadraticForm.discrim_def, discrim]; norm_num [Q]
  refine ⟨hQ, ?_⟩
  have ha : (triPullbackForm Q 2 0 0 1).a = 4 := by
    rw [triPullbackForm_def, TauCeti.BinaryQuadraticForm.eval_def]; norm_num [Q]
  rw [ha]
  have h4 : (4 : ℝ) ^ ((-1 : ℤ) / (2 : ℝ)) = 1 / 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h4]; norm_num [Q]

/-- Sharp repaired triangle lookup-table formula (Section 2.4.2): uses the true scaling factor
`ā^{p/2}` and true reference-triangle limits `∫_0^1 ∫_0^{1-y}`. -/
theorem eqn_tri_lookup_repaired {Q : TauCeti.BinaryQuadraticForm ℝ} (hQ : IsPosDefForm Q)
    (p : ℤ) (q r : ℕ) {x₁ y₁ x₂ y₂ : ℝ} (hdet : 0 < x₁ * y₂ - x₂ * y₁)
    (hint_x : ∀ y ∈ Set.uIoc (0 : ℝ) 1, ∀ i ∈ Finset.range (q + r + 1),
      IntervalIntegrable (fun x ↦ quadR2 (triNormForm Q x₁ y₁ x₂ y₂) x y ^ p *
        x ^ (q + r - i) * y ^ i) volume 0 (1 - y))
    (hint_y : ∀ i ∈ Finset.range (q + r + 1),
      IntervalIntegrable (fun y ↦ ∫ x in (0 : ℝ)..(1 - y),
        quadR2 (triNormForm Q x₁ y₁ x₂ y₂) x y ^ p * x ^ (q + r - i) * y ^ i) volume 0 1) :
    triIntegral (fun u v ↦ quadR2 Q u v ^ p * u ^ q * v ^ r)
        0 (mkVec2 x₁ y₁) (mkVec2 x₂ y₂) =
      (x₁ * y₂ - x₂ * y₁) * (triPullbackForm Q x₁ y₁ x₂ y₂).a ^ ((p : ℝ) / 2) *
        ∑ i ∈ Finset.range (q + r + 1), triBinomCoeff x₁ y₁ x₂ y₂ q r i *
          ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..(1 - y),
            quadR2 (triNormForm Q x₁ y₁ x₂ y₂) x y ^ p * x ^ (q + r - i) * y ^ i := by
  have hQb := hQ.triPullback hdet.ne'
  have ha : 0 < (triPullbackForm Q x₁ y₁ x₂ y₂).a := hQb.a_pos
  have hsqa_zpow : (Real.sqrt (triPullbackForm Q x₁ y₁ x₂ y₂).a) ^ p =
      (triPullbackForm Q x₁ y₁ x₂ y₂).a ^ ((p : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul ha.le]; congr 1; ring
  have hR : ∀ x y : ℝ, quadR2 (triPullbackForm Q x₁ y₁ x₂ y₂) x y =
      Real.sqrt (triPullbackForm Q x₁ y₁ x₂ y₂).a * quadR2 (triNormForm Q x₁ y₁ x₂ y₂) x y := by
    intro x y
    rw [quadR2_def, quadR2_def, ← Real.sqrt_mul ha.le]
    congr 1
    rw [TauCeti.BinaryQuadraticForm.eval_def, TauCeti.BinaryQuadraticForm.eval_def,
      triNormForm_def]
    field_simp [ha.ne']
  rw [triIntegral_origin_pullback Q p q r hdet, mul_assoc]
  congr 1
  have hinner : ∀ y ∈ Set.uIoc (0 : ℝ) 1,
      (∫ x in (0 : ℝ)..(1 - y), quadR2 (triPullbackForm Q x₁ y₁ x₂ y₂) x y ^ p *
        (x₁ * x + x₂ * y) ^ q * (y₁ * x + y₂ * y) ^ r) =
      (triPullbackForm Q x₁ y₁ x₂ y₂).a ^ ((p : ℝ) / 2) *
        ∑ i ∈ Finset.range (q + r + 1), triBinomCoeff x₁ y₁ x₂ y₂ q r i *
          ∫ x in (0 : ℝ)..(1 - y),
            quadR2 (triNormForm Q x₁ y₁ x₂ y₂) x y ^ p * x ^ (q + r - i) * y ^ i := by
    intro y hy
    have hpt : (fun x ↦ quadR2 (triPullbackForm Q x₁ y₁ x₂ y₂) x y ^ p *
          (x₁ * x + x₂ * y) ^ q * (y₁ * x + y₂ * y) ^ r) =
        fun x ↦ (triPullbackForm Q x₁ y₁ x₂ y₂).a ^ ((p : ℝ) / 2) *
          ∑ i ∈ Finset.range (q + r + 1), triBinomCoeff x₁ y₁ x₂ y₂ q r i *
            (quadR2 (triNormForm Q x₁ y₁ x₂ y₂) x y ^ p * x ^ (q + r - i) * y ^ i) := by
      ext x; rw [hR, mul_zpow, hsqa_zpow, mul_assoc, binom_product_expansion, Finset.mul_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    rw [hpt, intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    · congr 1; refine Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_const_mul _ _
    · intro i hi; exact (hint_x y hy i hi).const_mul _
  rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hinner),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
  · congr 1; refine Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_const_mul _ _
  · intro i hi; exact (hint_y i hi).const_mul _

/-! ### Appendix A Introduction: Rectangle and Triangle FTC Identities -/

/-- Rectangle FTC evaluation identity (Appendix A introduction):
`∫_{y₀}^{y₁} ∫_{x₀}^{x₁} f(x, y) dx dy = F(x₁, y₁) - F(x₀, y₁) - F(x₁, y₀) + F(x₀, y₀)`. -/
theorem rectangle_ftc_formula (f G F : ℝ → ℝ → ℝ) (x₀ x₁ y₀ y₁ : ℝ)
    (hGx : ∀ y ∈ Set.uIcc y₀ y₁, ∀ x ∈ Set.uIcc x₀ x₁, HasDerivAt (fun t ↦ G t y) (f x y) x)
    (hf_int : ∀ y ∈ Set.uIcc y₀ y₁, IntervalIntegrable (fun x ↦ f x y) volume x₀ x₁)
    (hFy : ∀ x ∈ ({x₀, x₁} : Set ℝ), ∀ y ∈ Set.uIcc y₀ y₁, HasDerivAt (fun t ↦ F x t) (G x y) y)
    (hG_int : ∀ x ∈ ({x₀, x₁} : Set ℝ), IntervalIntegrable (fun y ↦ G x y) volume y₀ y₁) :
    ∫ y in y₀..y₁, ∫ x in x₀..x₁, f x y = F x₁ y₁ - F x₀ y₁ - F x₁ y₀ + F x₀ y₀ := by
  have hinner : ∀ y ∈ Set.uIcc y₀ y₁, (∫ x in x₀..x₁, f x y) = G x₁ y - G x₀ y := fun y hy ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt (hGx y hy) (hf_int y hy)
  rw [intervalIntegral.integral_congr hinner,
    intervalIntegral.integral_sub (hG_int x₁ (by simp)) (hG_int x₀ (by simp)),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (hFy x₁ (by simp)) (hG_int x₁ (by simp)),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (hFy x₀ (by simp)) (hG_int x₀ (by simp))]
  ring

/-- Reference-triangle FTC evaluation identity (Appendix A introduction):
`∫_0^1 ∫_0^{1-y} f(x, y) dx dy = F(0, 0) - F(0, 1) + F^{[t]}(1) - F^{[t]}(0)`. -/
theorem triangle_ftc_formula (f G F : ℝ → ℝ → ℝ) (F_t : ℝ → ℝ)
    (hGx : ∀ y ∈ Set.uIcc (0 : ℝ) 1, ∀ x ∈ Set.uIcc (0 : ℝ) (1 - y),
      HasDerivAt (fun t ↦ G t y) (f x y) x)
    (hf_int : ∀ y ∈ Set.uIcc (0 : ℝ) 1, IntervalIntegrable (fun x ↦ f x y) volume 0 (1 - y))
    (hF0 : ∀ y ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t ↦ F 0 t) (G 0 y) y)
    (hFt : ∀ y ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F_t (G (1 - y) y) y)
    (hG0_int : IntervalIntegrable (fun y ↦ G 0 y) volume 0 1)
    (hGt_int : IntervalIntegrable (fun y ↦ G (1 - y) y) volume 0 1) :
    ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..(1 - y), f x y = F 0 0 - F 0 1 + F_t 1 - F_t 0 := by
  have hinner : ∀ y ∈ Set.uIcc (0 : ℝ) 1, (∫ x in (0 : ℝ)..(1 - y), f x y) = G (1 - y) y - G 0 y :=
    fun y hy ↦ intervalIntegral.integral_eq_sub_of_hasDerivAt (hGx y hy) (hf_int y hy)
  rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_sub hGt_int hG0_int,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hFt hGt_int,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF0 hG0_int]
  ring

end Papers.arxiv_2203_11538

end
