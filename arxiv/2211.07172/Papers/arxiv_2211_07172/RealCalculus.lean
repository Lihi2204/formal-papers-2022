module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikshapathi Gouda, Italo Atzeni, Antti
   Tölli, "Pilot-Aided Distributed Multi-Group Multicast Precoding Design for Cell-Free Massive
   MIMO", arXiv:2211.07172 (v1), https://arxiv.org/abs/2211.07172. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Real Euclidean Gradients and Hermitian Quadratic Forms

This module provides a real Fréchet gradient API on complex Euclidean spaces `EuclideanSpace ℂ ι`
matching the Wirtinger gradient convention `∇_x f = 2 ∂f/∂x*` used for real-valued objectives and
Lagrangians throughout the paper, together with exact expansion, gradient, local-descent, and
global-minimization theorems for Hermitian quadratic forms.

## Main declarations

- `realInnerDual`: the continuous `ℝ`-linear functional `d ↦ Re ⟪g, d⟫_ℂ`.
- `HasRealGrad`: predicate asserting that `f : EuclideanSpace ℂ ι → ℝ` has real Euclidean gradient
  `g` at `x`.
- `HasRealGrad.unique`, `HasRealGrad.add`, `HasRealGrad.const_smul`, `hasRealGrad_sum`,
  `HasRealGrad.hasDerivAt_line`, `HasRealGrad.exists_strict_decrease`: calculus and descent API.
- `hermitianQuadratic_add_eq`, `hasRealGrad_hermitianQuadratic`,
  `isGlobalMin_hermitianQuadratic`, `isStrictGlobalMin_hermitianQuadratic`: exact expansion,
  gradient `2 (Q x - a)`, and global optimality for Hermitian (positive semidefinite / definite)
  quadratic forms.

## Source correspondence

Supports the Wirtinger gradient and optimality derivations in Sections III–V (`eq:uebf`,
`eq:bsbf`, `eq:bsbf_mse`, `eq:msegradient`, `eq:BSUd`, `eq:gdEqu`) of `arXiv:2211.07172v2`
(`JournalSC.tex`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_07172

open scoped BigOperators ComplexOrder InnerProductSpace Matrix

section RealGradient

variable {ι : Type*} [Fintype ι]

/-- Continuous `ℝ`-linear functional `d ↦ Re ⟪g, d⟫_ℂ` on `EuclideanSpace ℂ ι`. -/
noncomputable def realInnerDual (g : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι →L[ℝ] ℝ :=
  Complex.reCLM.comp ((innerSL ℂ g).restrictScalars ℝ)

/-- Definitional unfolding of `realInnerDual`. -/
theorem realInnerDual_def (g : EuclideanSpace ℂ ι) :
    realInnerDual g = Complex.reCLM.comp ((innerSL ℂ g).restrictScalars ℝ) := by rfl

/-- Evaluation of `realInnerDual g` on a direction `d`. -/
@[simp]
theorem realInnerDual_apply (g d : EuclideanSpace ℂ ι) :
    realInnerDual g d = Complex.re ⟪g, d⟫_ℂ := by rfl

/-- `HasRealGrad f g x` states that `f : EuclideanSpace ℂ ι → ℝ` is real Fréchet differentiable at
`x` with real Euclidean gradient `g`, i.e., `D_ℝ f(x)(d) = Re ⟪g, d⟫_ℂ`. This coincides with
twice the conjugate Wirtinger derivative `2 ∂f/∂x*` used throughout the paper. -/
def HasRealGrad (f : EuclideanSpace ℂ ι → ℝ) (g x : EuclideanSpace ℂ ι) : Prop :=
  HasFDerivAt f (realInnerDual g) x

/-- Characterization of `HasRealGrad` in terms of `HasFDerivAt`. -/
theorem hasRealGrad_iff (f : EuclideanSpace ℂ ι → ℝ) (g x : EuclideanSpace ℂ ι) :
    HasRealGrad f g x ↔ HasFDerivAt f (realInnerDual g) x := by rfl

/-- Uniqueness of the real Euclidean gradient on `EuclideanSpace ℂ ι`. -/
theorem HasRealGrad.unique {f : EuclideanSpace ℂ ι → ℝ} {g₁ g₂ x : EuclideanSpace ℂ ι}
    (h₁ : HasRealGrad f g₁ x) (h₂ : HasRealGrad f g₂ x) : g₁ = g₂ := by
  have heq : realInnerDual g₁ = realInnerDual g₂ := HasFDerivAt.unique h₁ h₂
  have h0 : Complex.re ⟪g₁ - g₂, g₁ - g₂⟫_ℂ = 0 := by
    have h12 := congrArg (fun L ↦ L (g₁ - g₂)) heq
    simp only [realInnerDual_apply] at h12
    rw [inner_sub_left, Complex.sub_re, h12, sub_self]
  have hnorm : ‖g₁ - g₂‖ ^ 2 = 0 := by
    have hsq := inner_self_eq_norm_sq (𝕜 := ℂ) (g₁ - g₂)
    exact hsq.symm.trans h0
  have : ‖g₁ - g₂‖ = 0 := sq_eq_zero_iff.mp hnorm
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

/-- Constant functions have zero real gradient. -/
theorem hasRealGrad_const (c : ℝ) (x : EuclideanSpace ℂ ι) :
    HasRealGrad (fun _ ↦ c) 0 x := by
  have h0 : realInnerDual (0 : EuclideanSpace ℂ ι) = 0 := by
    ext d; simp
  rw [HasRealGrad, h0]
  exact hasFDerivAt_const c x

/-- Addition rule for real gradients. -/
theorem HasRealGrad.add {f₁ f₂ : EuclideanSpace ℂ ι → ℝ} {g₁ g₂ x : EuclideanSpace ℂ ι}
    (h₁ : HasRealGrad f₁ g₁ x) (h₂ : HasRealGrad f₂ g₂ x) :
    HasRealGrad (fun y ↦ f₁ y + f₂ y) (g₁ + g₂) x := by
  have hdual : realInnerDual (g₁ + g₂) = realInnerDual g₁ + realInnerDual g₂ := by
    ext d; simp [inner_add_left]
  rw [HasRealGrad, hdual]
  exact HasFDerivAt.add h₁ h₂

/-- Real scalar multiplication rule for real gradients. -/
theorem HasRealGrad.const_smul {f : EuclideanSpace ℂ ι → ℝ} {g x : EuclideanSpace ℂ ι}
    (r : ℝ) (h : HasRealGrad f g x) :
    HasRealGrad (fun y ↦ r * f y) (r • g) x := by
  have hdual : realInnerDual (r • g) = r • realInnerDual g := by
    ext d
    simp only [realInnerDual_apply, smul_apply, smul_eq_mul,
      inner_smul_left_eq_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  rw [HasRealGrad, hdual]
  exact HasFDerivAt.const_mul h r

/-- Finite sum rule for real gradients. -/
theorem hasRealGrad_sum {κ : Type*} (s : Finset κ) (f : κ → EuclideanSpace ℂ ι → ℝ)
    (g : κ → EuclideanSpace ℂ ι) (x : EuclideanSpace ℂ ι)
    (h : ∀ i ∈ s, HasRealGrad (f i) (g i) x) :
    HasRealGrad (fun y ↦ ∑ i ∈ s, f i y) (∑ i ∈ s, g i) x := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa using hasRealGrad_const (0 : ℝ) x
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using h1.add h2

/-- Congruence for real gradients. -/
theorem HasRealGrad.congr {f₁ f₂ : EuclideanSpace ℂ ι → ℝ} {g x : EuclideanSpace ℂ ι}
    (h : HasRealGrad f₁ g x) (heq : ∀ y, f₂ y = f₁ y) :
    HasRealGrad f₂ g x := by
  have hfun : f₂ = f₁ := funext heq
  rwa [hfun]

/-- Directional derivative along a real ray `t ↦ x + t • d`. -/
theorem HasRealGrad.hasDerivAt_line {f : EuclideanSpace ℂ ι → ℝ} {g x : EuclideanSpace ℂ ι}
    (h : HasRealGrad f g x) (d : EuclideanSpace ℂ ι) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • d)) (Complex.re ⟪g, d⟫_ℂ) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
    have hd : HasDerivAt (fun t : ℝ ↦ t • d) ((1 : ℝ) • d) 0 :=
      HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) d
    simpa using HasDerivAt.const_add x hd
  have hcomp : HasDerivAt (f ∘ fun t : ℝ ↦ x + t • d) (realInnerDual g d) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq 0 h hline (by simp)
  simpa [Function.comp_def, realInnerDual_apply] using hcomp

/-- Any direction `d` with negative inner product `Re ⟪g, d⟫ < 0` yields strict local decrease
along `x + t • d` for all sufficiently small `t > 0`. -/
theorem HasRealGrad.exists_strict_decrease {f : EuclideanSpace ℂ ι → ℝ}
    {g x d : EuclideanSpace ℂ ι} (h : HasRealGrad f g x)
    (hd : Complex.re ⟪g, d⟫_ℂ < 0) :
    ∃ ε > 0, ∀ t ∈ Set.Ioo (0 : ℝ) ε, f (x + t • d) < f x := by
  have htend := (h.hasDerivAt_line d).tendsto_slope_zero
  have hmem : Set.Iio (0 : ℝ) ∈ nhds (Complex.re ⟪g, d⟫_ℂ) := Iio_mem_nhds hd
  have hev := htend.eventually hmem
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨ε, hε, hball⟩
  refine ⟨ε, hε, fun t ht ↦ ?_⟩
  have ht_ne : t ≠ 0 := ne_of_gt ht.1
  have ht_dist : dist t 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact ht.2
  have hneg : t⁻¹ * (f (x + t • d) - f x) < 0 := by
    simpa [smul_eq_mul] using hball ht_dist (Set.mem_compl_singleton_iff.mpr ht_ne)
  have hsub : f (x + t • d) - f x < 0 := by
    have hmul := mul_lt_mul_of_pos_left hneg ht.1
    rw [mul_zero, ← mul_assoc, mul_inv_cancel₀ ht_ne, one_mul] at hmul
    exact hmul
  linarith

section Quadratic

variable [DecidableEq ι]

private lemma toEuclideanLin_ofLp_eq {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (x : EuclideanSpace ℂ n) :
    (A.toEuclideanLin x).ofLp = A *ᵥ x.ofLp := rfl

/-- Exact quadratic expansion of `x ↦ Re ⟪x, Q x⟫ - 2 Re ⟪a, x⟫ + c` for Hermitian `Q`. -/
theorem hermitianQuadratic_add_eq {Q : Matrix ι ι ℂ} (hQ : Q.IsHermitian)
    (a x d : EuclideanSpace ℂ ι) (c : ℝ) :
    (Complex.re ⟪x + d, Q.toEuclideanLin (x + d)⟫_ℂ - 2 * Complex.re ⟪a, x + d⟫_ℂ + c) -
      (Complex.re ⟪x, Q.toEuclideanLin x⟫_ℂ - 2 * Complex.re ⟪a, x⟫_ℂ + c) =
      Complex.re ⟪(2 : ℝ) • (Q.toEuclideanLin x - a), d⟫_ℂ +
        Complex.re ⟪d, Q.toEuclideanLin d⟫_ℂ := by
  have hsymm : Complex.re ⟪d, Q.toEuclideanLin x⟫_ℂ = Complex.re ⟪Q.toEuclideanLin x, d⟫_ℂ := by
    rw [← inner_conj_symm, Complex.conj_re]
  have hxd : Complex.re ⟪x, Q.toEuclideanLin d⟫_ℂ = Complex.re ⟪Q.toEuclideanLin x, d⟫_ℂ := by
    have hadj : ⟪Q.toEuclideanLin x, d⟫_ℂ = ⟪x, Qᴴ.toEuclideanLin d⟫_ℂ := by
      rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
    rw [hQ.eq] at hadj
    rw [hadj]
  simp only [map_add, inner_add_left, inner_add_right, Complex.add_re,
    inner_smul_left_eq_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, inner_sub_left, Complex.sub_re]
  linarith [hsymm, hxd]

/-- Exact real Euclidean gradient of a Hermitian quadratic form
`f(x) = Re ⟪x, Q x⟫ - 2 Re ⟪a, x⟫ + c`: `∇ f(x) = 2 (Q x - a)`. -/
theorem hasRealGrad_hermitianQuadratic {Q : Matrix ι ι ℂ} (hQ : Q.IsHermitian)
    (a : EuclideanSpace ℂ ι) (c : ℝ) (x : EuclideanSpace ℂ ι) :
    HasRealGrad
      (fun y : EuclideanSpace ℂ ι ↦
        Complex.re ⟪y, Q.toEuclideanLin y⟫_ℂ - 2 * Complex.re ⟪a, y⟫_ℂ + c)
      ((2 : ℝ) • (Q.toEuclideanLin x - a)) x := by
  rw [hasRealGrad_iff, hasFDerivAt_iff_isLittleO_nhds_zero]
  have hrem :
      (fun d : EuclideanSpace ℂ ι ↦
        (Complex.re ⟪x + d, Q.toEuclideanLin (x + d)⟫_ℂ - 2 * Complex.re ⟪a, x + d⟫_ℂ + c) -
          (Complex.re ⟪x, Q.toEuclideanLin x⟫_ℂ - 2 * Complex.re ⟪a, x⟫_ℂ + c) -
          realInnerDual ((2 : ℝ) • (Q.toEuclideanLin x - a)) d) =
        fun d ↦ Complex.re ⟪d, Q.toEuclideanLin d⟫_ℂ := by
    funext d
    rw [hermitianQuadratic_add_eq hQ a x d c, realInnerDual_apply]
    ring
  rw [hrem]
  let L : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι := Q.toEuclideanLin.toContinuousLinearMap
  have hbound :
      ∀ d : EuclideanSpace ℂ ι, ‖Complex.re ⟪d, Q.toEuclideanLin d⟫_ℂ‖ ≤ ‖L‖ * ‖d‖ ^ 2 := by
    intro d
    calc
      ‖Complex.re ⟪d, Q.toEuclideanLin d⟫_ℂ‖ = |Complex.re ⟪d, Q.toEuclideanLin d⟫_ℂ| := rfl
      _ ≤ ‖⟪d, Q.toEuclideanLin d⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖d‖ * ‖Q.toEuclideanLin d‖ := norm_inner_le_norm d _
      _ = ‖d‖ * ‖L d‖ := rfl
      _ ≤ ‖d‖ * (‖L‖ * ‖d‖) := by
          gcongr
          exact L.le_opNorm d
      _ = ‖L‖ * ‖d‖ ^ 2 := by ring
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hpos : 0 < ε / (‖L‖ + 1) := div_pos hε (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℂ ι) hpos] with d hd
  have hd_lt : ‖d‖ < ε / (‖L‖ + 1) := by simpa [Metric.mem_ball, dist_zero_right] using hd
  have h1 : ‖L‖ * ‖d‖ ≤ ε := by
    have hL : ‖L‖ ≤ ‖L‖ + 1 := by linarith
    have h2 : ‖L‖ * ‖d‖ ≤ (‖L‖ + 1) * (ε / (‖L‖ + 1)) := by
      gcongr
    have hne : ‖L‖ + 1 ≠ 0 := by positivity
    simpa [mul_div_cancel₀ _ hne] using h2
  calc
    ‖Complex.re ⟪d, Q.toEuclideanLin d⟫_ℂ‖ ≤ ‖L‖ * ‖d‖ ^ 2 := hbound d
    _ = (‖L‖ * ‖d‖) * ‖d‖ := by ring
    _ ≤ ε * ‖d‖ := by gcongr

/-- Global minimization of a positive semidefinite Hermitian quadratic form at a stationary point
`Q x₀ = a`. -/
theorem isGlobalMin_hermitianQuadratic {Q : Matrix ι ι ℂ} (hQ : Q.PosSemidef)
    (a x₀ : EuclideanSpace ℂ ι) (c : ℝ) (hstat : Q.toEuclideanLin x₀ = a) :
    ∀ x : EuclideanSpace ℂ ι,
      Complex.re ⟪x₀, Q.toEuclideanLin x₀⟫_ℂ - 2 * Complex.re ⟪a, x₀⟫_ℂ + c ≤
        Complex.re ⟪x, Q.toEuclideanLin x⟫_ℂ - 2 * Complex.re ⟪a, x⟫_ℂ + c := by
  intro x
  have hexp := hermitianQuadratic_add_eq hQ.isHermitian a x₀ (x - x₀) c
  rw [add_sub_cancel] at hexp
  have hgrad0 : Complex.re ⟪(2 : ℝ) • (Q.toEuclideanLin x₀ - a), x - x₀⟫_ℂ = 0 := by
    rw [hstat, sub_self, smul_zero, inner_zero_left, Complex.zero_re]
  rw [hgrad0, zero_add] at hexp
  have hnonneg : 0 ≤ Complex.re ⟪x - x₀, Q.toEuclideanLin (x - x₀)⟫_ℂ := by
    have hdot := hQ.re_dotProduct_nonneg (x - x₀).ofLp
    have hEq : ⟪x - x₀, Q.toEuclideanLin (x - x₀)⟫_ℂ =
        star (x - x₀).ofLp ⬝ᵥ Q *ᵥ (x - x₀).ofLp := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, toEuclideanLin_ofLp_eq, dotProduct_comm]
    rw [hEq]
    exact hdot
  linarith

/-- Strict global minimization (uniqueness) of a positive definite Hermitian quadratic form at
`Q x₀ = a`. -/
theorem isStrictGlobalMin_hermitianQuadratic {Q : Matrix ι ι ℂ} (hQ : Q.PosDef)
    (a x₀ : EuclideanSpace ℂ ι) (c : ℝ) (hstat : Q.toEuclideanLin x₀ = a) :
    ∀ x : EuclideanSpace ℂ ι, x ≠ x₀ →
      Complex.re ⟪x₀, Q.toEuclideanLin x₀⟫_ℂ - 2 * Complex.re ⟪a, x₀⟫_ℂ + c <
        Complex.re ⟪x, Q.toEuclideanLin x⟫_ℂ - 2 * Complex.re ⟪a, x⟫_ℂ + c := by
  intro x hx
  have hexp := hermitianQuadratic_add_eq hQ.isHermitian a x₀ (x - x₀) c
  rw [add_sub_cancel] at hexp
  have hgrad0 : Complex.re ⟪(2 : ℝ) • (Q.toEuclideanLin x₀ - a), x - x₀⟫_ℂ = 0 := by
    rw [hstat, sub_self, smul_zero, inner_zero_left, Complex.zero_re]
  rw [hgrad0, zero_add] at hexp
  have hne : (x - x₀).ofLp ≠ 0 := by
    intro h0
    apply hx
    apply sub_eq_zero.mp
    ext i
    exact congrFun h0 i
  have hpos : 0 < Complex.re ⟪x - x₀, Q.toEuclideanLin (x - x₀)⟫_ℂ := by
    have hdot := hQ.re_dotProduct_pos hne
    have hEq : ⟪x - x₀, Q.toEuclideanLin (x - x₀)⟫_ℂ =
        star (x - x₀).ofLp ⬝ᵥ Q *ᵥ (x - x₀).ofLp := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, toEuclideanLin_ofLp_eq, dotProduct_comm]
    rw [hEq]
    exact hdot
  linarith

end Quadratic

end RealGradient

end Papers.arxiv_2211_07172

end
