module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Saha, Chanwook Park,
   Stefan Knapik, Jiachen Guo, Owen Huang, and Wing Kam Liu, "Deep Learning
   Discrete Calculus (DLDC): A Family of Discrete Numerical Methods by Universal
   Approximation for STEM Education to Frontier Research", arXiv:2211.16610 (v1),
   https://arxiv.org/abs/2211.16610. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied.
   See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Two-Dimensional Poisson Dirichlet Benchmark and Error Estimators

Formalization of the two-dimensional homogeneous-Dirichlet Poisson benchmark problem on
$\Omega = [0, 10]^2$ from Section 3.1.1 of Sourav Saha, Chanwook Park, Stefan Knapik,
Jiachen Guo, Owen Huang, and Wing Kam Liu, *Deep Learning Discrete Calculus (DLDC): A Family of
Discrete Numerical Methods by Universal Approximation for STEM Education to Frontier Research*,
`arXiv:2211.16610v1` (`DLDC_paper_new.tex`, lines 318–320, 351–376), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Benchmark geometry, field variable, and boundary/positivity properties**:
  `Papers.arxiv_2211_16610.poissonPt2`,
  `Papers.arxiv_2211_16610.poissonBenchmarkSol`,
  `Papers.arxiv_2211_16610.contDiff_poissonBenchmarkSol`,
  `Papers.arxiv_2211_16610.mem_frontier_poissonSquare_iff`,
  `Papers.arxiv_2211_16610.poissonBenchmarkSol_eq_zero_of_mem_frontier`,
  `Papers.arxiv_2211_16610.poissonBenchmarkSol_pos_of_mem_Ioo`.
* **Differential operators, strong/weak PDE forms, and potential-energy uniqueness**:
  `Papers.arxiv_2211_16610.poissonDx`,
  `Papers.arxiv_2211_16610.poissonDy`,
  `Papers.arxiv_2211_16610.poissonGradNormSq`,
  `Papers.arxiv_2211_16610.laplacian2DFun`,
  `Papers.arxiv_2211_16610.poissonBenchmarkBodyForce`,
  `Papers.arxiv_2211_16610.laplacian2DFun_poissonBenchmarkSol_add_bodyForce`,
  `Papers.arxiv_2211_16610.green_first_identity_poissonSquare`,
  `Papers.arxiv_2211_16610.poissonBenchmarkSol_weak_form`,
  `Papers.arxiv_2211_16610.poissonPotentialEnergy`,
  `Papers.arxiv_2211_16610.poissonBenchmarkSol_minimizes_potentialEnergy`,
  `Papers.arxiv_2211_16610.poissonBenchmarkSol_unique_minimizer_potentialEnergy`,
  `Papers.arxiv_2211_16610.poissonBenchmarkSol_unique_minimizer_potentialEnergy_frontier`.
* **Relative $L^2$ and $H^1$ error estimators**:
  `Papers.arxiv_2211_16610.poissonL2SqIntegral_poissonBenchmarkSol_pos`,
  `Papers.arxiv_2211_16610.poissonH1SqIntegral_poissonBenchmarkSol_pos`,
  `Papers.arxiv_2211_16610.poissonRelL2Error`,
  `Papers.arxiv_2211_16610.poissonRelH1Error`,
  `Papers.arxiv_2211_16610.poissonRelL2Error_eq_zero_iff`,
  `Papers.arxiv_2211_16610.poissonRelL2Error_poissonBenchmarkSol_eq_zero_iff`,
  `Papers.arxiv_2211_16610.poissonRelH1Error_eq_zero_iff`,
  `Papers.arxiv_2211_16610.poissonRelH1Error_poissonBenchmarkSol_eq_zero_iff`,
  `Papers.arxiv_2211_16610.poissonRelErrors_poissonBenchmarkSol_zero_right`.

## Source correspondence

`DLDC_paper_new.tex`, Section 3.1.1:
* Potential-energy variational principle (lines 318–320, 351): `poissonPotentialEnergy`,
  `poissonBenchmarkSol_minimizes_potentialEnergy`,
  `poissonBenchmarkSol_unique_minimizer_potentialEnergy`.
*  and  (lines 353–367): `poissonBenchmarkSol`,
  `contDiff_poissonBenchmarkSol`, `poissonBenchmarkSol_left`, `poissonBenchmarkSol_right`,
  `poissonBenchmarkSol_bottom`, `poissonBenchmarkSol_top`,
  `poissonBenchmarkSol_eq_zero_of_mem_frontier`, `poissonBenchmarkSol_pos_of_mem_Ioo`,
  `laplacian2DFun`, `poissonBenchmarkBodyForce`,
  `laplacian2DFun_poissonBenchmarkSol_add_bodyForce`, `green_first_identity_poissonSquare`,
  `poissonBenchmarkSol_weak_form`.
*  (lines 368–376): `poissonRelL2Error`, `poissonRelH1Error`,
  `poissonL2SqIntegral_poissonBenchmarkSol_pos`, `poissonH1SqIntegral_poissonBenchmarkSol_pos`,
  `poissonRelL2Error_eq_zero_iff`, `poissonRelL2Error_poissonBenchmarkSol_eq_zero_iff`,
  `poissonRelH1Error_eq_zero_iff`, `poissonRelH1Error_poissonBenchmarkSol_eq_zero_iff`,
  `poissonRelErrors_poissonBenchmarkSol_zero_right`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2211_16610

open MeasureTheory Set intervalIntegral
open scoped ContDiff

/-! ### 2D Poisson Dirichlet Benchmark and Relative $L^2$ / $H^1$ Error Estimators -/

section PoissonBenchmark2D

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Coordinate constructor `(x, y) ↦ WithLp.toLp 2 ![x, y]` in `EuclideanSpace ℝ (Fin 2)`. -/
def poissonPt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]
theorem poissonPt2_def (x y : ℝ) : poissonPt2 x y = WithLp.toLp 2 ![x, y] := by rfl
@[simp, grind =] theorem poissonPt2_zero (x y : ℝ) : poissonPt2 x y 0 = x := by rfl
@[simp, grind =] theorem poissonPt2_one (x y : ℝ) : poissonPt2 x y 1 = y := by rfl

/-- Analytical 2D Poisson benchmark field variable on `EuclideanSpace ℝ (Fin 2)`:
`u(x, y) = (1/625)(x² - 10x)(y² - 10y)(2 exp(-2((x-3)²+(y-3)²)) + exp(-2((x-7)²+(y-7)²)))`. -/
noncomputable def poissonBenchmarkSol (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 625 : ℝ) * ((z 0) ^ 2 - 10 * z 0) * ((z 1) ^ 2 - 10 * z 1) *
    (2 * Real.exp (-2 * ((z 0 - 3) ^ 2 + (z 1 - 3) ^ 2)) +
      Real.exp (-2 * ((z 0 - 7) ^ 2 + (z 1 - 7) ^ 2)))
theorem poissonBenchmarkSol_def (z : EuclideanSpace ℝ (Fin 2)) :
    poissonBenchmarkSol z =
      (1 / 625 : ℝ) * ((z 0) ^ 2 - 10 * z 0) * ((z 1) ^ 2 - 10 * z 1) *
        (2 * Real.exp (-2 * ((z 0 - 3) ^ 2 + (z 1 - 3) ^ 2)) +
          Real.exp (-2 * ((z 0 - 7) ^ 2 + (z 1 - 7) ^ 2))) := by rfl

/-- Evaluation of `poissonBenchmarkSol` at the planar point `poissonPt2 x y`. -/
theorem poissonBenchmarkSol_poissonPt2 (x y : ℝ) :
    poissonBenchmarkSol (poissonPt2 x y) =
      (1 / 625 : ℝ) * (x ^ 2 - 10 * x) * (y ^ 2 - 10 * y) *
        (2 * Real.exp (-2 * ((x - 3) ^ 2 + (y - 3) ^ 2)) +
          Real.exp (-2 * ((x - 7) ^ 2 + (y - 7) ^ 2))) := by
  rw [poissonBenchmarkSol_def, poissonPt2_zero, poissonPt2_one]

/-- The analytical benchmark solution `poissonBenchmarkSol` is smooth (`C^∞`) on `ℝ²`. -/
theorem contDiff_poissonBenchmarkSol : ContDiff ℝ ⊤ poissonBenchmarkSol := by
  have heq : poissonBenchmarkSol = fun z : E2 ↦
      (1 / 625 : ℝ) * ((z 0) ^ 2 - 10 * z 0) * ((z 1) ^ 2 - 10 * z 1) *
        (2 * Real.exp (-2 * ((z 0 - 3) ^ 2 + (z 1 - 3) ^ 2)) +
          Real.exp (-2 * ((z 0 - 7) ^ 2 + (z 1 - 7) ^ 2))) :=
    funext poissonBenchmarkSol_def
  rw [heq]
  fun_prop

@[simp, grind =] theorem poissonBenchmarkSol_left (y : ℝ) :
    poissonBenchmarkSol (poissonPt2 0 y) = 0 := by simp [poissonBenchmarkSol_poissonPt2]
@[simp, grind =] theorem poissonBenchmarkSol_right (y : ℝ) :
    poissonBenchmarkSol (poissonPt2 10 y) = 0 := by rw [poissonBenchmarkSol_poissonPt2]; ring
@[simp, grind =] theorem poissonBenchmarkSol_bottom (x : ℝ) :
    poissonBenchmarkSol (poissonPt2 x 0) = 0 := by simp [poissonBenchmarkSol_poissonPt2]
@[simp, grind =] theorem poissonBenchmarkSol_top (x : ℝ) :
    poissonBenchmarkSol (poissonPt2 x 10) = 0 := by rw [poissonBenchmarkSol_poissonPt2]; ring

/-- Characterization of the square boundary `frontier (Icc 0 10 ×ˢ Icc 0 10)`. -/
theorem mem_frontier_poissonSquare_iff {p : ℝ × ℝ} :
    p ∈ frontier (Icc (0 : ℝ) 10 ×ˢ Icc (0 : ℝ) 10) ↔
      p ∈ Icc (0 : ℝ) 10 ×ˢ Icc (0 : ℝ) 10 ∧
        (p.1 = 0 ∨ p.1 = 10 ∨ p.2 = 0 ∨ p.2 = 10) := by
  rw [frontier_eq_closure_inter_closure, (isClosed_Icc.prod isClosed_Icc).closure_eq]
  have hcl : closure (Icc (0 : ℝ) 10 ×ˢ Icc (0 : ℝ) 10)ᶜ =
      (Ioo (0 : ℝ) 10 ×ˢ Ioo (0 : ℝ) 10)ᶜ := by
    simp only [closure_compl, interior_prod_eq, interior_Icc]
  rw [hcl, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_prod, Set.mem_prod,
    Set.mem_Icc, Set.mem_Icc, Set.mem_Ioo, Set.mem_Ioo]
  constructor
  · rintro ⟨⟨hx, hy⟩, hnot⟩
    refine ⟨⟨hx, hy⟩, ?_⟩
    by_contra! hne
    exact hnot ⟨⟨lt_of_le_of_ne hx.1 (Ne.symm hne.1), lt_of_le_of_ne hx.2 hne.2.1⟩,
      ⟨lt_of_le_of_ne hy.1 (Ne.symm hne.2.2.1), lt_of_le_of_ne hy.2 hne.2.2.2⟩⟩
  · rintro ⟨⟨hx, hy⟩, hbed⟩
    refine ⟨⟨hx, hy⟩, fun ⟨hx', hy'⟩ ↦ ?_⟩
    rcases hbed with h | h | h | h <;> linarith [hx'.1, hx'.2, hy'.1, hy'.2, h]

/-- **Unified homogeneous Dirichlet boundary condition** on
`frontier (Icc (0 : ℝ) 10 ×ˢ Icc (0 : ℝ) 10)`. -/
theorem poissonBenchmarkSol_eq_zero_of_mem_frontier {p : ℝ × ℝ}
    (hp : p ∈ frontier (Icc (0 : ℝ) 10 ×ˢ Icc (0 : ℝ) 10)) :
    poissonBenchmarkSol (poissonPt2 p.1 p.2) = 0 := by
  rcases (mem_frontier_poissonSquare_iff.mp hp).2 with h | h | h | h
  · rw [h, poissonBenchmarkSol_left]
  · rw [h, poissonBenchmarkSol_right]
  · rw [h, poissonBenchmarkSol_bottom]
  · rw [h, poissonBenchmarkSol_top]

/-- **Strict interior positivity**: `0 < poissonBenchmarkSol (poissonPt2 x y)` on `(0, 10)²`. -/
theorem poissonBenchmarkSol_pos_of_mem_Ioo {x y : ℝ} (hx : x ∈ Ioo 0 10) (hy : y ∈ Ioo 0 10) :
    0 < poissonBenchmarkSol (poissonPt2 x y) := by
  rw [poissonBenchmarkSol_poissonPt2]
  have hmul : 0 < (x ^ 2 - 10 * x) * (y ^ 2 - 10 * y) :=
    mul_pos_of_neg_of_neg (by nlinarith [hx.1, hx.2]) (by nlinarith [hy.1, hy.2])
  exact mul_pos (by linarith) (by positivity)

/-- First partial derivative `∂u/∂x` of `u : EuclideanSpace ℝ (Fin 2) → ℝ` at `(x, y)`. -/
noncomputable def poissonDx (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun t ↦ u (poissonPt2 t y)) x
theorem poissonDx_def (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x y : ℝ) :
    poissonDx u x y = deriv (fun t ↦ u (poissonPt2 t y)) x := by rfl

/-- First partial derivative `∂u/∂y` of `u : EuclideanSpace ℝ (Fin 2) → ℝ` at `(x, y)`. -/
noncomputable def poissonDy (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun t ↦ u (poissonPt2 x t)) y
theorem poissonDy_def (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x y : ℝ) :
    poissonDy u x y = deriv (fun t ↦ u (poissonPt2 x t)) y := by rfl

/-- Squared Euclidean gradient norm `‖∇u(x, y)‖₂² = (∂_x u)² + (∂_y u)²` at `(x, y)`. -/
noncomputable def poissonGradNormSq (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x y : ℝ) : ℝ :=
  (poissonDx u x y) ^ 2 + (poissonDy u x y) ^ 2
theorem poissonGradNormSq_def (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x y : ℝ) :
    poissonGradNormSq u x y = (poissonDx u x y) ^ 2 + (poissonDy u x y) ^ 2 := by rfl

/-- Two-dimensional Laplacian `Δu(x, y) = ∂²u/∂x² + ∂²u/∂y²` on `EuclideanSpace ℝ (Fin 2) → ℝ`. -/
noncomputable def laplacian2DFun (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun s ↦ deriv (fun t ↦ u (poissonPt2 t y)) s) x +
    deriv (fun s ↦ deriv (fun t ↦ u (poissonPt2 x t)) s) y
theorem laplacian2DFun_def (u : EuclideanSpace ℝ (Fin 2) → ℝ) (x y : ℝ) :
    laplacian2DFun u x y = deriv (fun s ↦ deriv (fun t ↦ u (poissonPt2 t y)) s) x +
      deriv (fun s ↦ deriv (fun t ↦ u (poissonPt2 x t)) s) y := by rfl

/-- Manufactured body force `b_f(x, y) = -Δu(x, y)` associated with `poissonBenchmarkSol`. -/
noncomputable def poissonBenchmarkBodyForce (x y : ℝ) : ℝ :=
  -laplacian2DFun poissonBenchmarkSol x y
theorem poissonBenchmarkBodyForce_def (x y : ℝ) :
    poissonBenchmarkBodyForce x y = -laplacian2DFun poissonBenchmarkSol x y := by rfl

/-- Strong-form 2D Poisson governing equation `∇ · (∇u) + b_f = 0` for `poissonBenchmarkSol`. -/
@[simp, grind =] theorem laplacian2DFun_poissonBenchmarkSol_add_bodyForce (x y : ℝ) :
    laplacian2DFun poissonBenchmarkSol x y + poissonBenchmarkBodyForce x y = 0 := by
  rw [poissonBenchmarkBodyForce_def, add_neg_cancel]

private def basisVec0 : E2 := WithLp.toLp 2 ![1, 0]
private def basisVec1 : E2 := WithLp.toLp 2 ![0, 1]

private lemma poissonPt2_eq_smul_add (x y : ℝ) :
    poissonPt2 x y = x • basisVec0 + y • basisVec1 := by
  ext i; fin_cases i <;> simp [poissonPt2_def, basisVec0, basisVec1]

private lemma contDiff_poissonPt2_prod (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ poissonPt2 p.1 p.2) := by
  refine contDiff_piLp' 2 fun i ↦ ?_; fin_cases i; exacts [contDiff_fst, contDiff_snd]

private lemma continuous_poissonPt2_prod : Continuous (fun p : ℝ × ℝ ↦ poissonPt2 p.1 p.2) :=
  (contDiff_poissonPt2_prod 0).continuous

private lemma hasDerivAt_slice_left {u : E2 → ℝ} (hu : ContDiff ℝ 1 u) (x y : ℝ) :
    HasDerivAt (fun t ↦ u (poissonPt2 t y)) (fderiv ℝ u (poissonPt2 x y) basisVec0) x := by
  have hpt : HasDerivAt (fun t ↦ poissonPt2 t y) basisVec0 x := by
    rw [show (fun t ↦ poissonPt2 t y) = fun t ↦ t • basisVec0 + y • basisVec1 from
      funext fun t ↦ poissonPt2_eq_smul_add t y]
    simpa using ((hasDerivAt_id x).smul_const basisVec0).add_const (y • basisVec1)
  exact (hu.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt x hpt

private lemma hasDerivAt_slice_right {u : E2 → ℝ} (hu : ContDiff ℝ 1 u) (x y : ℝ) :
    HasDerivAt (fun t ↦ u (poissonPt2 x t)) (fderiv ℝ u (poissonPt2 x y) basisVec1) y := by
  have hpt : HasDerivAt (fun t ↦ poissonPt2 x t) basisVec1 y := by
    rw [show (fun t ↦ poissonPt2 x t) = fun t ↦ x • basisVec0 + t • basisVec1 from
      funext fun t ↦ poissonPt2_eq_smul_add x t]
    simpa using ((hasDerivAt_id y).smul_const basisVec1).const_add (x • basisVec0)
  exact (hu.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt y hpt

private lemma contDiff_fderiv_vec {m n : WithTop ℕ∞} {u : E2 → ℝ} (hu : ContDiff ℝ n u)
    (hmn : m + 1 ≤ n) (v : E2) : ContDiff ℝ m (fun z ↦ fderiv ℝ u z v) :=
  (hu.fderiv_right hmn).clm_apply contDiff_const

private lemma contDiff_poissonDx {m n : WithTop ℕ∞} {u : E2 → ℝ} (hu : ContDiff ℝ n u)
    (hmn : m + 1 ≤ n) : ContDiff ℝ m (fun p : ℝ × ℝ ↦ poissonDx u p.1 p.2) := by
  have h1 : ContDiff ℝ 1 u := hu.of_le (le_add_self.trans hmn)
  rw [show (fun p : ℝ × ℝ ↦ poissonDx u p.1 p.2) =
    fun p : ℝ × ℝ ↦ fderiv ℝ u (poissonPt2 p.1 p.2) basisVec0 from
    funext fun p ↦ (hasDerivAt_slice_left h1 p.1 p.2).deriv]
  exact (contDiff_fderiv_vec hu hmn basisVec0).comp (contDiff_poissonPt2_prod m)

private lemma contDiff_poissonDy {m n : WithTop ℕ∞} {u : E2 → ℝ} (hu : ContDiff ℝ n u)
    (hmn : m + 1 ≤ n) : ContDiff ℝ m (fun p : ℝ × ℝ ↦ poissonDy u p.1 p.2) := by
  have h1 : ContDiff ℝ 1 u := hu.of_le (le_add_self.trans hmn)
  rw [show (fun p : ℝ × ℝ ↦ poissonDy u p.1 p.2) =
    fun p : ℝ × ℝ ↦ fderiv ℝ u (poissonPt2 p.1 p.2) basisVec1 from
    funext fun p ↦ (hasDerivAt_slice_right h1 p.1 p.2).deriv]
  exact (contDiff_fderiv_vec hu hmn basisVec1).comp (contDiff_poissonPt2_prod m)

private lemma hasDerivAt_poissonDx_left {u : E2 → ℝ} (hu : ContDiff ℝ 2 u) (x y : ℝ) :
    HasDerivAt (fun s ↦ poissonDx u s y)
      (deriv (fun s ↦ deriv (fun t ↦ u (poissonPt2 t y)) s) x) x := by
  have hd := hasDerivAt_slice_left (contDiff_fderiv_vec hu (by norm_num) basisVec0) x y
  rw [← show (fun s ↦ poissonDx u s y) = fun s ↦ fderiv ℝ u (poissonPt2 s y) basisVec0 from
    funext fun s ↦ (hasDerivAt_slice_left (hu.of_le (by norm_num)) s y).deriv] at hd
  exact hd.deriv ▸ hd

private lemma hasDerivAt_poissonDy_right {u : E2 → ℝ} (hu : ContDiff ℝ 2 u) (x y : ℝ) :
    HasDerivAt (fun s ↦ poissonDy u x s)
      (deriv (fun s ↦ deriv (fun t ↦ u (poissonPt2 x t)) s) y) y := by
  have hd := hasDerivAt_slice_right (contDiff_fderiv_vec hu (by norm_num) basisVec1) x y
  rw [← show (fun s ↦ poissonDy u x s) = fun s ↦ fderiv ℝ u (poissonPt2 x s) basisVec1 from
    funext fun s ↦ (hasDerivAt_slice_right (hu.of_le (by norm_num)) x s).deriv] at hd
  exact hd.deriv ▸ hd

private lemma contDiff_second_left {m n : WithTop ℕ∞} {u : E2 → ℝ} (hu : ContDiff ℝ n u)
    (hmn : m + 1 + 1 ≤ n) :
    ContDiff ℝ m (fun p : ℝ × ℝ ↦ deriv (fun s ↦ deriv (fun t ↦ u (poissonPt2 t p.2)) s) p.1) := by
  let g : E2 → ℝ := fun z ↦ fderiv ℝ u z basisVec0
  have h1 : ContDiff ℝ 1 u := hu.of_le ((le_add_self : (1 : WithTop ℕ∞) ≤ m + 1 + 1).trans hmn)
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ deriv (fun t ↦ u (poissonPt2 t p.2)) s) p.1) =
      fun p : ℝ × ℝ ↦ poissonDx g p.1 p.2 := by
    ext p; rw [show (fun s ↦ deriv (fun t ↦ u (poissonPt2 t p.2)) s) = fun s ↦ g (poissonPt2 s p.2)
      from funext fun s ↦ (hasDerivAt_slice_left h1 s p.2).deriv, poissonDx_def]
  rw [heq]; exact contDiff_poissonDx (contDiff_fderiv_vec hu hmn basisVec0) le_rfl

private lemma contDiff_second_right {m n : WithTop ℕ∞} {u : E2 → ℝ} (hu : ContDiff ℝ n u)
    (hmn : m + 1 + 1 ≤ n) :
    ContDiff ℝ m (fun p : ℝ × ℝ ↦ deriv (fun s ↦ deriv (fun t ↦ u (poissonPt2 p.1 t)) s) p.2) := by
  let g : E2 → ℝ := fun z ↦ fderiv ℝ u z basisVec1
  have h1 : ContDiff ℝ 1 u := hu.of_le ((le_add_self : (1 : WithTop ℕ∞) ≤ m + 1 + 1).trans hmn)
  have heq : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ deriv (fun t ↦ u (poissonPt2 p.1 t)) s) p.2) =
      fun p : ℝ × ℝ ↦ poissonDy g p.1 p.2 := by
    ext p; rw [show (fun s ↦ deriv (fun t ↦ u (poissonPt2 p.1 t)) s) = fun s ↦ g (poissonPt2 p.1 s)
      from funext fun s ↦ (hasDerivAt_slice_right h1 p.1 s).deriv, poissonDy_def]
  rw [heq]; exact contDiff_poissonDy (contDiff_fderiv_vec hu hmn basisVec1) le_rfl

/-- The manufactured body force `poissonBenchmarkBodyForce` is smooth (`C^∞`) on `ℝ × ℝ`. -/
theorem contDiff_poissonBenchmarkBodyForce :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ poissonBenchmarkBodyForce p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ poissonBenchmarkBodyForce p.1 p.2) = fun p : ℝ × ℝ ↦
      -(deriv (fun s ↦ deriv (fun t ↦ poissonBenchmarkSol (poissonPt2 t p.2)) s) p.1 +
        deriv (fun s ↦ deriv (fun t ↦ poissonBenchmarkSol (poissonPt2 p.1 t)) s) p.2) :=
    funext fun p ↦ by rw [poissonBenchmarkBodyForce_def, laplacian2DFun_def]
  rw [heq]
  exact ((contDiff_second_left (m := ⊤) contDiff_poissonBenchmarkSol le_top).add
    (contDiff_second_right (m := ⊤) contDiff_poissonBenchmarkSol le_top)).neg

private lemma intOn_Ioc_2D {F : ℝ × ℝ → ℝ} {a b c d : ℝ}
    (hF : ContinuousOn F (Icc a b ×ˢ Icc c d)) : IntegrableOn F (Ioc a b ×ˢ Ioc c d) :=
  (hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private lemma int_int_eq_prod_2D {F : ℝ → ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hF : ContinuousOn (fun z : ℝ × ℝ ↦ F z.1 z.2) (Icc a b ×ˢ Icc c d)) :
    ∫ x in a..b, ∫ y in c..d, F x y = ∫ z in Ioc a b ×ˢ Ioc c d, F z.1 z.2 := by
  simp_rw [integral_of_le hab, integral_of_le hcd]
  exact (setIntegral_prod (fun z : ℝ × ℝ ↦ F z.1 z.2) (intOn_Ioc_2D hF)).symm

private lemma int_int_swap_2D {F : ℝ → ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hF : ContinuousOn (fun z : ℝ × ℝ ↦ F z.1 z.2) (Icc a b ×ˢ Icc c d)) :
    ∫ x in a..b, ∫ y in c..d, F x y = ∫ y in c..d, ∫ x in a..b, F x y :=
  intervalIntegral_intervalIntegral_swap <| by
    rw [uIoc_of_le hab, uIoc_of_le hcd]; exact intOn_Ioc_2D hF

private lemma int_int_add_2D {F G : ℝ → ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hF : ContinuousOn (fun z : ℝ × ℝ ↦ F z.1 z.2) (Icc a b ×ˢ Icc c d))
    (hG : ContinuousOn (fun z : ℝ × ℝ ↦ G z.1 z.2) (Icc a b ×ˢ Icc c d)) :
    (∫ x in a..b, ∫ y in c..d, (F x y + G x y)) =
      (∫ x in a..b, ∫ y in c..d, F x y) + (∫ x in a..b, ∫ y in c..d, G x y) := by
  rw [int_int_eq_prod_2D hab hcd (hF.add hG), int_int_eq_prod_2D hab hcd hF,
    int_int_eq_prod_2D hab hcd hG]
  exact integral_add (intOn_Ioc_2D hF) (intOn_Ioc_2D hG)

private lemma eqOn_square_of_eqOn_openSquare {F G : ℝ → ℝ → ℝ} {a b c d : ℝ}
    (hab : a < b) (hcd : c < d)
    (hF : ContinuousOn (fun z : ℝ × ℝ ↦ F z.1 z.2) (Icc a b ×ˢ Icc c d))
    (hG : ContinuousOn (fun z : ℝ × ℝ ↦ G z.1 z.2) (Icc a b ×ˢ Icc c d))
    (hopen : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo c d, F x y = G x y) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, F x y = G x y := by
  intro x hx y hy
  obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp (by
    rw [closure_prod_eq, closure_Ioo hab.ne, closure_Ioo hcd.ne]; exact ⟨hx, hy⟩ :
      (x, y) ∈ closure (Ioo a b ×ˢ Ioo c d))
  have hsub : ∀ n, (seq n) ∈ Icc a b ×ˢ Icc c d :=
    fun n ↦ prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self (hseq_mem n)
  have hlimF : Filter.Tendsto (fun n ↦ F (seq n).1 (seq n).2) Filter.atTop (nhds (F x y)) :=
    (hF (x, y) ⟨hx, hy⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
        (Filter.Eventually.of_forall hsub))
  have hlimG : Filter.Tendsto (fun n ↦ G (seq n).1 (seq n).2) Filter.atTop (nhds (G x y)) :=
    (hG (x, y) ⟨hx, hy⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
        (Filter.Eventually.of_forall hsub))
  have heq_seq : (fun n ↦ F (seq n).1 (seq n).2) = fun n ↦ G (seq n).1 (seq n).2 :=
    funext fun n ↦ hopen (seq n).1 (hseq_mem n).1 (seq n).2 (hseq_mem n).2
  exact tendsto_nhds_unique hlimF (heq_seq ▸ hlimG)

private lemma eq_zero_of_int_int_eq_zero_2D {F : ℝ → ℝ → ℝ} {a b c d : ℝ}
    (hab : a < b) (hcd : c < d)
    (hF : ContinuousOn (fun z : ℝ × ℝ ↦ F z.1 z.2) (Icc a b ×ˢ Icc c d))
    (hnn : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, 0 ≤ F x y)
    (hzero : ∫ x in a..b, ∫ y in c..d, F x y = 0) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, F x y = 0 := by
  have hopen_zero : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo c d, F x y = 0 := by
    intro x hx y hy; by_contra hne
    have hpos := lt_of_le_of_ne (hnn x (Ioo_subset_Icc_self hx) y (Ioo_subset_Icc_self hy))
      (Ne.symm hne)
    rw [int_int_eq_prod_2D hab.le hcd.le hF] at hzero
    have hm : MeasurableSet (Ioc a b ×ˢ Ioc c d) := measurableSet_Ioc.prod measurableSet_Ioc
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_forall_mem hm fun p hp ↦
      hnn p.1 (Ioc_subset_Icc_self hp.1) p.2 (Ioc_subset_Icc_self hp.2)) (intOn_Ioc_2D hF)).mp hzero
    have hbox : IsOpen (Ioo a b ×ˢ Ioo c d) := isOpen_Ioo.prod isOpen_Ioo
    have hca : ContinuousAt (fun z : ℝ × ℝ ↦ F z.1 z.2) (x, y) :=
      (hF (x, y) (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self ⟨hx, hy⟩)).continuousAt <|
        Filter.mem_of_superset (hbox.mem_nhds ⟨hx, hy⟩)
          (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    obtain ⟨U, hUs, hUo, hUm⟩ := _root_.mem_nhds_iff.mp
      ((hca.eventually (Ioi_mem_nhds hpos)).and (hbox.mem_nhds ⟨hx, hy⟩))
    have h1 : volume ({p : ℝ × ℝ | F p.1 p.2 ≠ 0} ∩ (Ioc a b ×ˢ Ioc c d)) = 0 := by
      have ha : volume.restrict (Ioc a b ×ˢ Ioc c d) {p : ℝ × ℝ | F p.1 p.2 ≠ 0} = 0 := by
        simpa [Filter.EventuallyEq, ae_iff] using hae0
      rwa [Measure.restrict_apply₀' hm.nullMeasurableSet] at ha
    have hsub : U ⊆ {p : ℝ × ℝ | F p.1 p.2 ≠ 0} ∩ (Ioc a b ×ˢ Ioc c d) := fun p hp ↦
      ⟨(hUs hp).1.ne', prod_mono Ioo_subset_Ioc_self Ioo_subset_Ioc_self (hUs hp).2⟩
    exact (hUo.measure_pos volume ⟨(x, y), hUm⟩).ne' (measure_mono_null hsub h1)
  exact eqOn_square_of_eqOn_openSquare hab hcd hF continuousOn_const hopen_zero

private lemma integral_ibp_zero_ten {f f' g g' : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hg : ∀ t, HasDerivAt g (g' t) t)
    (hc : Continuous (fun t ↦ g t * f' t + f t * g' t)) (hf0 : f 0 = 0) (hf10 : f 10 = 0) :
    (∫ t in (0 : ℝ)..10, (g t * f' t + f t * g' t)) = 0 := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 10, HasDerivAt (fun s ↦ f s * g s)
      (g t * f' t + f t * g' t) t := fun t _ ↦ by convert (hf t).mul (hg t) using 1; ring
  rw [integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 10), hf10, hf0]; ring

/-- **Green's first identity on `[0, 10]²`**: for `C²` `u` and `C¹` `v` vanishing on all four edges
of `[0, 10]²`, `∫_Ω v Δu = -∫_Ω (∂_x u ∂_x v + ∂_y u ∂_y v)`. -/
theorem green_first_identity_poissonSquare {u v : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 1 v)
    (hv_left : ∀ y ∈ Icc 0 10, v (poissonPt2 0 y) = 0)
    (hv_right : ∀ y ∈ Icc 0 10, v (poissonPt2 10 y) = 0)
    (hv_bottom : ∀ x ∈ Icc 0 10, v (poissonPt2 x 0) = 0)
    (hv_top : ∀ x ∈ Icc 0 10, v (poissonPt2 x 10) = 0) :
    (∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10, v (poissonPt2 x y) * laplacian2DFun u x y) =
      -(∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10,
        (poissonDx u x y * poissonDx v x y + poissonDy u x y * poissonDy v x y)) := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hcv : Continuous (fun p : ℝ × ℝ ↦ v (poissonPt2 p.1 p.2)) :=
    hv.continuous.comp continuous_poissonPt2_prod
  have hcux := (contDiff_poissonDx (m := 0) hu1 (by simp)).continuous
  have hcuy := (contDiff_poissonDy (m := 0) hu1 (by simp)).continuous
  have hcvx := (contDiff_poissonDx (m := 0) hv (by simp)).continuous
  have hcvy := (contDiff_poissonDy (m := 0) hv (by simp)).continuous
  have hcuxx := (contDiff_second_left (m := 0) hu (by norm_num)).continuous
  have hcuyy := (contDiff_second_right (m := 0) hu (by norm_num)).continuous
  have h_ibp_x : (∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10, (poissonDx u x y * poissonDx v x y +
      v (poissonPt2 x y) * deriv (fun s ↦ deriv (fun t ↦ u (poissonPt2 t y)) s) x)) = 0 := by
    have hcs : Continuous (fun p : ℝ × ℝ ↦ poissonDx u p.1 p.2 * poissonDx v p.1 p.2 +
        v (poissonPt2 p.1 p.2) * deriv (fun s ↦ deriv (fun t ↦ u (poissonPt2 t p.2)) s) p.1) :=
      (hcux.mul hcvx).add (hcv.mul hcuxx)
    rw [int_int_swap_2D (by norm_num) (by norm_num) hcs.continuousOn]
    have hslice : ∀ y ∈ uIcc (0 : ℝ) 10, (∫ x in (0 : ℝ)..10, (poissonDx u x y * poissonDx v x y +
        v (poissonPt2 x y) * deriv (fun s ↦ deriv (fun t ↦ u (poissonPt2 t y)) s) x)) = 0 := by
      intro y hy; rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 10)] at hy
      refine integral_ibp_zero_ten (fun x ↦ ?_) (fun x ↦ hasDerivAt_poissonDx_left hu x y)
        (hcs.comp (Continuous.prodMk_left y)) (hv_left y hy) (hv_right y hy)
      have hd := hasDerivAt_slice_left hv x y; rwa [poissonDx_def, hd.deriv]
    rw [integral_congr hslice, intervalIntegral.integral_zero]
  have h_ibp_y : (∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10, (poissonDy u x y * poissonDy v x y +
      v (poissonPt2 x y) * deriv (fun s ↦ deriv (fun t ↦ u (poissonPt2 x t)) s) y)) = 0 := by
    have hcs : Continuous (fun p : ℝ × ℝ ↦ poissonDy u p.1 p.2 * poissonDy v p.1 p.2 +
        v (poissonPt2 p.1 p.2) * deriv (fun s ↦ deriv (fun t ↦ u (poissonPt2 p.1 t)) s) p.2) :=
      (hcuy.mul hcvy).add (hcv.mul hcuyy)
    have hslice : ∀ x ∈ uIcc (0 : ℝ) 10, (∫ y in (0 : ℝ)..10, (poissonDy u x y * poissonDy v x y +
        v (poissonPt2 x y) * deriv (fun s ↦ deriv (fun t ↦ u (poissonPt2 x t)) s) y)) = 0 := by
      intro x hx; rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 10)] at hx
      refine integral_ibp_zero_ten (fun y ↦ ?_) (fun y ↦ hasDerivAt_poissonDy_right hu x y)
        (hcs.comp (Continuous.prodMk_right x)) (hv_bottom x hx) (hv_top x hx)
      have hd := hasDerivAt_slice_right hv x y; rwa [poissonDy_def, hd.deriv]
    rw [integral_congr hslice, intervalIntegral.integral_zero]
  have hsplit_lap : (∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10,
      v (poissonPt2 x y) * laplacian2DFun u x y) =
      (∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10,
        v (poissonPt2 x y) * deriv (fun s ↦ deriv (fun t ↦ u (poissonPt2 t y)) s) x) +
      (∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10,
        v (poissonPt2 x y) * deriv (fun s ↦ deriv (fun t ↦ u (poissonPt2 x t)) s) y) := by
    simp_rw [laplacian2DFun_def, mul_add]
    exact int_int_add_2D (by norm_num) (by norm_num)
      (hcv.mul hcuxx).continuousOn (hcv.mul hcuyy).continuousOn
  have hsplit_grad : (∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10,
      (poissonDx u x y * poissonDx v x y + poissonDy u x y * poissonDy v x y)) =
      (∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10, poissonDx u x y * poissonDx v x y) +
      (∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10, poissonDy u x y * poissonDy v x y) :=
    int_int_add_2D (by norm_num) (by norm_num)
      (hcux.mul hcvx).continuousOn (hcuy.mul hcvy).continuousOn
  rw [int_int_add_2D (by norm_num) (by norm_num)
    (hcux.mul hcvx).continuousOn (hcv.mul hcuxx).continuousOn] at h_ibp_x
  rw [int_int_add_2D (by norm_num) (by norm_num)
    (hcuy.mul hcvy).continuousOn (hcv.mul hcuyy).continuousOn] at h_ibp_y
  linarith

/-- **Weak variational formulation of the 2D Poisson benchmark** against any `C¹` test function `v`
vanishing on the four boundary edges of `[0, 10]²`. -/
theorem poissonBenchmarkSol_weak_form {v : EuclideanSpace ℝ (Fin 2) → ℝ} (hv : ContDiff ℝ 1 v)
    (hv_left : ∀ y ∈ Icc 0 10, v (poissonPt2 0 y) = 0)
    (hv_right : ∀ y ∈ Icc 0 10, v (poissonPt2 10 y) = 0)
    (hv_bottom : ∀ x ∈ Icc 0 10, v (poissonPt2 x 0) = 0)
    (hv_top : ∀ x ∈ Icc 0 10, v (poissonPt2 x 10) = 0) :
    (∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10,
      (poissonDx poissonBenchmarkSol x y * poissonDx v x y +
        poissonDy poissonBenchmarkSol x y * poissonDy v x y)) =
      ∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10,
        poissonBenchmarkBodyForce x y * v (poissonPt2 x y) := by
  have hgreen := green_first_identity_poissonSquare
    (contDiff_poissonBenchmarkSol.of_le le_top) hv hv_left hv_right hv_bottom hv_top
  have hrhs : (∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10,
      poissonBenchmarkBodyForce x y * v (poissonPt2 x y)) =
      -(∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10,
        v (poissonPt2 x y) * laplacian2DFun poissonBenchmarkSol x y) := by
    have hcongr : ∀ x y, poissonBenchmarkBodyForce x y * v (poissonPt2 x y) =
        -(v (poissonPt2 x y) * laplacian2DFun poissonBenchmarkSol x y) := fun x y ↦ by
      rw [poissonBenchmarkBodyForce_def]; ring
    simp_rw [hcongr, intervalIntegral.integral_neg]
  linarith

/-- Potential energy loss functional `Π(w) = (1/2) ∫_Ω ‖∇w‖₂² - ∫_Ω b_f w` on `[0, 10]²`. -/
noncomputable def poissonPotentialEnergy (w : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10, poissonGradNormSq w x y) -
    ∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10,
      poissonBenchmarkBodyForce x y * w (poissonPt2 x y)
theorem poissonPotentialEnergy_def (w : EuclideanSpace ℝ (Fin 2) → ℝ) :
    poissonPotentialEnergy w =
      (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10, poissonGradNormSq w x y) -
        ∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10,
          poissonBenchmarkBodyForce x y * w (poissonPt2 x y) := by rfl

/-- **Principle of minimum potential energy**: `poissonBenchmarkSol` minimizes
`poissonPotentialEnergy` over all `C¹` homogeneous-Dirichlet fields on `[0, 10]²`. -/
theorem poissonBenchmarkSol_minimizes_potentialEnergy {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hw : ContDiff ℝ 1 w)
    (hw_left : ∀ y ∈ Icc 0 10, w (poissonPt2 0 y) = 0)
    (hw_right : ∀ y ∈ Icc 0 10, w (poissonPt2 10 y) = 0)
    (hw_bottom : ∀ x ∈ Icc 0 10, w (poissonPt2 x 0) = 0)
    (hw_top : ∀ x ∈ Icc 0 10, w (poissonPt2 x 10) = 0) :
    poissonPotentialEnergy w - poissonPotentialEnergy poissonBenchmarkSol =
      (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10,
        poissonGradNormSq (w - poissonBenchmarkSol) x y) ∧
      poissonPotentialEnergy poissonBenchmarkSol ≤ poissonPotentialEnergy w := by
  let v : E2 → ℝ := w - poissonBenchmarkSol
  have hu1 : ContDiff ℝ 1 poissonBenchmarkSol := contDiff_poissonBenchmarkSol.of_le le_top
  have hv1 : ContDiff ℝ 1 v := hw.sub hu1
  have hweak := poissonBenchmarkSol_weak_form hv1
    (fun y hy ↦ by simp [v, hw_left y hy]) (fun y hy ↦ by simp [v, hw_right y hy])
    (fun x hx ↦ by simp [v, hw_bottom x hx]) (fun x hx ↦ by simp [v, hw_top x hx])
  have hdx_sub : ∀ x y, poissonDx v x y =
      poissonDx w x y - poissonDx poissonBenchmarkSol x y := fun x y ↦
    deriv_sub (hasDerivAt_slice_left hw x y).differentiableAt
      (hasDerivAt_slice_left hu1 x y).differentiableAt
  have hdy_sub : ∀ x y, poissonDy v x y =
      poissonDy w x y - poissonDy poissonBenchmarkSol x y := fun x y ↦
    deriv_sub (hasDerivAt_slice_right hw x y).differentiableAt
      (hasDerivAt_slice_right hu1 x y).differentiableAt
  have hc_ux := (contDiff_poissonDx (m := 0) hu1 (by simp)).continuous
  have hc_uy := (contDiff_poissonDy (m := 0) hu1 (by simp)).continuous
  have hc_vx := (contDiff_poissonDx (m := 0) hv1 (by simp)).continuous
  have hc_vy := (contDiff_poissonDy (m := 0) hv1 (by simp)).continuous
  have hgu : Continuous (fun p : ℝ × ℝ ↦ poissonGradNormSq poissonBenchmarkSol p.1 p.2) :=
    (hc_ux.pow 2).add (hc_uy.pow 2)
  have hgv : Continuous (fun p : ℝ × ℝ ↦ poissonGradNormSq v p.1 p.2) :=
    (hc_vx.pow 2).add (hc_vy.pow 2)
  have hcr : Continuous (fun p : ℝ × ℝ ↦
      2 * (poissonDx poissonBenchmarkSol p.1 p.2 * poissonDx v p.1 p.2 +
        poissonDy poissonBenchmarkSol p.1 p.2 * poissonDy v p.1 p.2)) :=
    continuous_const.mul ((hc_ux.mul hc_vx).add (hc_uy.mul hc_vy))
  have hint_grad : (∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10, poissonGradNormSq w x y) =
      ((∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10, poissonGradNormSq poissonBenchmarkSol x y) +
        2 * (∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10,
          (poissonDx poissonBenchmarkSol x y * poissonDx v x y +
            poissonDy poissonBenchmarkSol x y * poissonDy v x y))) +
      (∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10, poissonGradNormSq v x y) := by
    simp_rw [show ∀ x y, poissonGradNormSq w x y =
      (poissonGradNormSq poissonBenchmarkSol x y +
        2 * (poissonDx poissonBenchmarkSol x y * poissonDx v x y +
          poissonDy poissonBenchmarkSol x y * poissonDy v x y)) + poissonGradNormSq v x y from
      fun x y ↦ by simp only [poissonGradNormSq_def, hdx_sub, hdy_sub]; ring]
    rw [int_int_add_2D (by norm_num) (by norm_num)
      (hgu.add hcr).continuousOn hgv.continuousOn,
      int_int_add_2D (by norm_num) (by norm_num) hgu.continuousOn hcr.continuousOn]
    congr 2; simp_rw [intervalIntegral.integral_const_mul]
  have hbf := contDiff_poissonBenchmarkBodyForce.continuous
  have hint_load : (∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10,
      poissonBenchmarkBodyForce x y * w (poissonPt2 x y)) =
      (∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10,
        poissonBenchmarkBodyForce x y * poissonBenchmarkSol (poissonPt2 x y)) +
      (∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10,
        poissonBenchmarkBodyForce x y * v (poissonPt2 x y)) := by
    simp_rw [show ∀ x y, poissonBenchmarkBodyForce x y * w (poissonPt2 x y) =
      poissonBenchmarkBodyForce x y * poissonBenchmarkSol (poissonPt2 x y) +
        poissonBenchmarkBodyForce x y * v (poissonPt2 x y) from
      fun _ _ ↦ by simp only [v, Pi.sub_apply]; ring]
    exact int_int_add_2D (by norm_num) (by norm_num)
      (hbf.mul (hu1.continuous.comp continuous_poissonPt2_prod)).continuousOn
      (hbf.mul (hv1.continuous.comp continuous_poissonPt2_prod)).continuousOn
  have hexcess : poissonPotentialEnergy w - poissonPotentialEnergy poissonBenchmarkSol =
      (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10, poissonGradNormSq v x y) := by
    rw [poissonPotentialEnergy_def w, poissonPotentialEnergy_def poissonBenchmarkSol,
      hint_grad, hint_load, ← hweak]; ring
  have hnn : 0 ≤ ∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10, poissonGradNormSq v x y :=
    integral_nonneg (by norm_num) fun _ _ ↦ integral_nonneg (by norm_num) fun _ _ ↦ by
      rw [poissonGradNormSq_def]; positivity
  exact ⟨hexcess, by linarith⟩

/-- **Uniqueness of the potential-energy minimizer**: any `C¹` field `w` vanishing on the boundary
of `[0, 10]²` with `poissonPotentialEnergy w = poissonPotentialEnergy poissonBenchmarkSol` agrees
with `poissonBenchmarkSol` on `[0, 10]²`. -/
theorem poissonBenchmarkSol_unique_minimizer_potentialEnergy {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hw : ContDiff ℝ 1 w)
    (hw_left : ∀ y ∈ Icc 0 10, w (poissonPt2 0 y) = 0)
    (hw_right : ∀ y ∈ Icc 0 10, w (poissonPt2 10 y) = 0)
    (hw_bottom : ∀ x ∈ Icc 0 10, w (poissonPt2 x 0) = 0)
    (hw_top : ∀ x ∈ Icc 0 10, w (poissonPt2 x 10) = 0)
    (hmin : poissonPotentialEnergy w = poissonPotentialEnergy poissonBenchmarkSol) :
    ∀ x ∈ Icc 0 10, ∀ y ∈ Icc 0 10,
      w (poissonPt2 x y) = poissonBenchmarkSol (poissonPt2 x y) := by
  let v : E2 → ℝ := w - poissonBenchmarkSol
  have hv1 : ContDiff ℝ 1 v := hw.sub (contDiff_poissonBenchmarkSol.of_le le_top)
  have hexcess := (poissonBenchmarkSol_minimizes_potentialEnergy hw
    hw_left hw_right hw_bottom hw_top).1
  have hint0 : ∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10, poissonGradNormSq v x y = 0 := by
    linarith
  have hc_vx := (contDiff_poissonDx (m := 0) hv1 (by simp)).continuous
  have hc_vy := (contDiff_poissonDy (m := 0) hv1 (by simp)).continuous
  have hgv : Continuous (fun p : ℝ × ℝ ↦ poissonGradNormSq v p.1 p.2) :=
    (hc_vx.pow 2).add (hc_vy.pow 2)
  have hgrad0 : ∀ x ∈ Icc 0 10, ∀ y ∈ Icc 0 10, poissonGradNormSq v x y = 0 :=
    eq_zero_of_int_int_eq_zero_2D (by norm_num) (by norm_num) hgv.continuousOn
      (fun _ _ _ _ ↦ by rw [poissonGradNormSq_def]; positivity) hint0
  have hdx0 : ∀ x ∈ Icc 0 10, ∀ y ∈ Icc 0 10, poissonDx v x y = 0 := fun x hx y hy ↦ by
    have hsq := hgrad0 x hx y hy
    rw [poissonGradNormSq_def] at hsq
    nlinarith [sq_nonneg (poissonDx v x y), sq_nonneg (poissonDy v x y)]
  intro x hx y hy
  have hd : ∀ t ∈ uIcc (0 : ℝ) x, HasDerivAt (fun s ↦ v (poissonPt2 s y)) 0 t := by
    intro t ht
    rw [uIcc_of_le hx.1] at ht
    have ht10 : t ∈ Icc (0 : ℝ) 10 := Icc_subset_Icc_right hx.2 ht
    have hder := hasDerivAt_slice_left hv1 t y
    have hdx_eq : fderiv ℝ v (poissonPt2 t y) basisVec0 = 0 := by
      rw [← hder.deriv, ← poissonDx_def]
      exact hdx0 t ht10 y hy
    exact hdx_eq ▸ hder
  have hint_slice := integral_eq_sub_of_hasDerivAt hd (continuous_const.intervalIntegrable 0 x)
  rw [intervalIntegral.integral_zero] at hint_slice
  have hv0 : v (poissonPt2 0 y) = 0 := by
    simp [v, hw_left y hy, poissonBenchmarkSol_left y]
  have hvx : v (poissonPt2 x y) = 0 := by linarith
  exact sub_eq_zero.mp hvx

/-- Frontier-form uniqueness of the potential-energy minimizer on `[0, 10]²`. -/
theorem poissonBenchmarkSol_unique_minimizer_potentialEnergy_frontier
    {w : EuclideanSpace ℝ (Fin 2) → ℝ} (hw : ContDiff ℝ 1 w)
    (hw_bdry : ∀ p ∈ frontier (Icc (0 : ℝ) 10 ×ˢ Icc (0 : ℝ) 10), w (poissonPt2 p.1 p.2) = 0)
    (hmin : poissonPotentialEnergy w = poissonPotentialEnergy poissonBenchmarkSol) :
    ∀ x ∈ Icc 0 10, ∀ y ∈ Icc 0 10,
      w (poissonPt2 x y) = poissonBenchmarkSol (poissonPt2 x y) := by
  refine poissonBenchmarkSol_unique_minimizer_potentialEnergy hw
    (fun y hy ↦ hw_bdry (0, y) (mem_frontier_poissonSquare_iff.mpr
      ⟨⟨⟨le_rfl, by norm_num⟩, hy⟩, Or.inl rfl⟩))
    (fun y hy ↦ hw_bdry (10, y) (mem_frontier_poissonSquare_iff.mpr
      ⟨⟨⟨by norm_num, le_rfl⟩, hy⟩, Or.inr (Or.inl rfl)⟩))
    (fun x hx ↦ hw_bdry (x, 0) (mem_frontier_poissonSquare_iff.mpr
      ⟨⟨hx, ⟨le_rfl, by norm_num⟩⟩, Or.inr (Or.inr (Or.inl rfl))⟩))
    (fun x hx ↦ hw_bdry (x, 10) (mem_frontier_poissonSquare_iff.mpr
      ⟨⟨hx, ⟨by norm_num, le_rfl⟩⟩, Or.inr (Or.inr (Or.inr rfl))⟩)) hmin

/-! #### Relative $L^2$ and $H^1$ Error Estimators on `[0, 10]²` -/

/-- **Strict positivity of the $L^2$ normalization denominator** for `poissonBenchmarkSol`. -/
theorem poissonL2SqIntegral_poissonBenchmarkSol_pos :
    0 < ∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10,
      (poissonBenchmarkSol (poissonPt2 x y)) ^ 2 := by
  have hnn : 0 ≤ ∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10,
      (poissonBenchmarkSol (poissonPt2 x y)) ^ 2 :=
    integral_nonneg (by norm_num) fun _ _ ↦ integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  refine lt_of_le_of_ne hnn fun hzero ↦ ?_
  have hcont : Continuous (fun p : ℝ × ℝ ↦ (poissonBenchmarkSol (poissonPt2 p.1 p.2)) ^ 2) :=
    (contDiff_poissonBenchmarkSol.continuous.comp continuous_poissonPt2_prod).pow 2
  have h5 := eq_zero_of_int_int_eq_zero_2D (by norm_num) (by norm_num) hcont.continuousOn
    (fun _ _ _ _ ↦ sq_nonneg _) hzero.symm 5 ⟨by norm_num, by norm_num⟩ 5 ⟨by norm_num, by norm_num⟩
  linarith [sq_pos_of_pos (poissonBenchmarkSol_pos_of_mem_Ioo (x := 5) (y := 5)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩)]

/-- **Strict positivity of the $H^1$ normalization denominator** for `poissonBenchmarkSol`. -/
theorem poissonH1SqIntegral_poissonBenchmarkSol_pos :
    0 < (∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10,
          (poissonBenchmarkSol (poissonPt2 x y)) ^ 2) +
        (∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10,
          poissonGradNormSq poissonBenchmarkSol x y) := by
  have hgrad_nn : 0 ≤ ∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10,
      poissonGradNormSq poissonBenchmarkSol x y :=
    integral_nonneg (by norm_num) fun _ _ ↦ integral_nonneg (by norm_num) fun _ _ ↦ by
      rw [poissonGradNormSq_def]; positivity
  linarith [poissonL2SqIntegral_poissonBenchmarkSol_pos]

/-- Relative $L^2$ error estimator `(∫_Ω (u - u_h)²)^{1/2} / (∫_Ω u²)^{1/2}` on `[0, 10]²`. -/
noncomputable def poissonRelL2Error (u u_h : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  Real.sqrt (∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10,
      (u (poissonPt2 x y) - u_h (poissonPt2 x y)) ^ 2) /
    Real.sqrt (∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10, (u (poissonPt2 x y)) ^ 2)
theorem poissonRelL2Error_def (u u_h : EuclideanSpace ℝ (Fin 2) → ℝ) :
    poissonRelL2Error u u_h =
      Real.sqrt (∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10,
          (u (poissonPt2 x y) - u_h (poissonPt2 x y)) ^ 2) /
        Real.sqrt (∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10, (u (poissonPt2 x y)) ^ 2) := by rfl

/-- Relative $H^1$ error estimator
`(∫_Ω (u - u_h)² + ∫_Ω ‖∇u - ∇u_h‖₂²)^{1/2} / (∫_Ω u² + ∫_Ω ‖∇u‖₂²)^{1/2}` on `[0, 10]²`. -/
noncomputable def poissonRelH1Error (u u_h : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  Real.sqrt ((∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10,
        (u (poissonPt2 x y) - u_h (poissonPt2 x y)) ^ 2) +
      (∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10,
        ((poissonDx u x y - poissonDx u_h x y) ^ 2 +
          (poissonDy u x y - poissonDy u_h x y) ^ 2))) /
    Real.sqrt ((∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10, (u (poissonPt2 x y)) ^ 2) +
      (∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10, poissonGradNormSq u x y))
theorem poissonRelH1Error_def (u u_h : EuclideanSpace ℝ (Fin 2) → ℝ) :
    poissonRelH1Error u u_h =
      Real.sqrt ((∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10,
            (u (poissonPt2 x y) - u_h (poissonPt2 x y)) ^ 2) +
          (∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10,
            ((poissonDx u x y - poissonDx u_h x y) ^ 2 +
              (poissonDy u x y - poissonDy u_h x y) ^ 2))) /
        Real.sqrt ((∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10, (u (poissonPt2 x y)) ^ 2) +
          (∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10, poissonGradNormSq u x y)) := by rfl

/-- Nonnegativity of `poissonRelL2Error`. -/
theorem poissonRelL2Error_nonneg (u u_h : EuclideanSpace ℝ (Fin 2) → ℝ) :
    0 ≤ poissonRelL2Error u u_h := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Nonnegativity of `poissonRelH1Error`. -/
theorem poissonRelH1Error_nonneg (u u_h : EuclideanSpace ℝ (Fin 2) → ℝ) :
    0 ≤ poissonRelH1Error u u_h := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

@[simp, grind =] theorem poissonRelL2Error_self (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    poissonRelL2Error u u = 0 := by simp [poissonRelL2Error_def]
@[simp, grind =] theorem poissonRelH1Error_self (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    poissonRelH1Error u u = 0 := by simp [poissonRelH1Error_def]

/-- **Faithfulness of `poissonRelL2Error`**: for continuous `u, u_h` with positive reference $L^2$
integral on `[0, 10]²`, `poissonRelL2Error u u_h = 0` iff `u_h` agrees with `u` on `[0, 10]²`. -/
theorem poissonRelL2Error_eq_zero_iff {u u_h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : Continuous u) (huh : Continuous u_h)
    (hpos : 0 < ∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10, (u (poissonPt2 x y)) ^ 2) :
    poissonRelL2Error u u_h = 0 ↔
      ∀ x ∈ Icc 0 10, ∀ y ∈ Icc 0 10, u_h (poissonPt2 x y) = u (poissonPt2 x y) := by
  rw [poissonRelL2Error_def, div_eq_zero_iff]
  have hden_ne := (Real.sqrt_pos.mpr hpos).ne'
  simp only [hden_ne, or_false]
  have hnum_nn : 0 ≤ ∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10,
      (u (poissonPt2 x y) - u_h (poissonPt2 x y)) ^ 2 :=
    integral_nonneg (by norm_num) fun _ _ ↦ integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  rw [Real.sqrt_eq_zero hnum_nn]
  have hcdiff : Continuous (fun p : ℝ × ℝ ↦
      (u (poissonPt2 p.1 p.2) - u_h (poissonPt2 p.1 p.2)) ^ 2) :=
    ((hu.comp continuous_poissonPt2_prod).sub (huh.comp continuous_poissonPt2_prod)).pow 2
  refine ⟨fun hzero x hx y hy ↦ ?_, fun heq ↦ ?_⟩
  · linarith [sq_eq_zero_iff.mp (eq_zero_of_int_int_eq_zero_2D (by norm_num) (by norm_num)
      hcdiff.continuousOn (fun _ _ _ _ ↦ sq_nonneg _) hzero x hx y hy)]
  · have hslice : ∀ x ∈ uIcc (0 : ℝ) 10,
        (∫ y in (0 : ℝ)..10, (u (poissonPt2 x y) - u_h (poissonPt2 x y)) ^ 2) = 0 := by
      intro x hx; rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 10)] at hx
      have hy0 : ∀ y ∈ uIcc (0 : ℝ) 10, (u (poissonPt2 x y) - u_h (poissonPt2 x y)) ^ 2 = 0 := by
        intro y hy; rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 10)] at hy
        rw [heq x hx y hy, sub_self, sq]; ring
      rw [integral_congr hy0, intervalIntegral.integral_zero]
    rw [integral_congr hslice, intervalIntegral.integral_zero]

/-- Specialization of `poissonRelL2Error_eq_zero_iff` to `poissonBenchmarkSol`. -/
theorem poissonRelL2Error_poissonBenchmarkSol_eq_zero_iff
    {u_h : EuclideanSpace ℝ (Fin 2) → ℝ} (huh : Continuous u_h) :
    poissonRelL2Error poissonBenchmarkSol u_h = 0 ↔
      ∀ x ∈ Icc 0 10, ∀ y ∈ Icc 0 10,
        u_h (poissonPt2 x y) = poissonBenchmarkSol (poissonPt2 x y) :=
  poissonRelL2Error_eq_zero_iff contDiff_poissonBenchmarkSol.continuous huh
    poissonL2SqIntegral_poissonBenchmarkSol_pos

private lemma poissonGrad_eq_on_square_of_eq_on_square {u u_h : E2 → ℝ}
    (hu : ContDiff ℝ 1 u) (huh : ContDiff ℝ 1 u_h)
    (heq : ∀ x ∈ Icc 0 10, ∀ y ∈ Icc 0 10, u_h (poissonPt2 x y) = u (poissonPt2 x y)) :
    ∀ x ∈ Icc 0 10, ∀ y ∈ Icc 0 10,
      poissonDx u_h x y = poissonDx u x y ∧ poissonDy u_h x y = poissonDy u x y := by
  have hdx_open : ∀ x ∈ Ioo 0 10, ∀ y ∈ Ioo 0 10, poissonDx u_h x y = poissonDx u x y := by
    intro x hx y hy
    have hfx : (fun t ↦ u_h (poissonPt2 t y)) =ᶠ[nhds x] fun t ↦ u (poissonPt2 t y) :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun t ht ↦
        heq t (Ioo_subset_Icc_self ht) y (Ioo_subset_Icc_self hy)
    exact hfx.deriv_eq
  have hdy_open : ∀ x ∈ Ioo 0 10, ∀ y ∈ Ioo 0 10, poissonDy u_h x y = poissonDy u x y := by
    intro x hx y hy
    have hfy : (fun t ↦ u_h (poissonPt2 x t)) =ᶠ[nhds y] fun t ↦ u (poissonPt2 x t) :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hy.1 hy.2) fun t ht ↦
        heq x (Ioo_subset_Icc_self hx) t (Ioo_subset_Icc_self ht)
    exact hfy.deriv_eq
  have hdx_sq := eqOn_square_of_eqOn_openSquare (by norm_num) (by norm_num)
    (contDiff_poissonDx (m := 0) huh (by simp)).continuous.continuousOn
    (contDiff_poissonDx (m := 0) hu (by simp)).continuous.continuousOn hdx_open
  have hdy_sq := eqOn_square_of_eqOn_openSquare (by norm_num) (by norm_num)
    (contDiff_poissonDy (m := 0) huh (by simp)).continuous.continuousOn
    (contDiff_poissonDy (m := 0) hu (by simp)).continuous.continuousOn hdy_open
  exact fun x hx y hy ↦ ⟨hdx_sq x hx y hy, hdy_sq x hx y hy⟩

/-- **Faithfulness of `poissonRelH1Error`**: for `C¹` fields `u, u_h` with positive reference $H^1$
integral on `[0, 10]²`, `poissonRelH1Error u u_h = 0` iff `u_h` agrees with `u` on `[0, 10]²`. -/
theorem poissonRelH1Error_eq_zero_iff {u u_h : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ 1 u) (huh : ContDiff ℝ 1 u_h)
    (hpos : 0 < (∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10, (u (poissonPt2 x y)) ^ 2) +
      (∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10, poissonGradNormSq u x y)) :
    poissonRelH1Error u u_h = 0 ↔
      ∀ x ∈ Icc 0 10, ∀ y ∈ Icc 0 10, u_h (poissonPt2 x y) = u (poissonPt2 x y) := by
  rw [poissonRelH1Error_def, div_eq_zero_iff]
  have hden_ne := (Real.sqrt_pos.mpr hpos).ne'
  simp only [hden_ne, or_false]
  have hl2_nn : 0 ≤ ∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10,
      (u (poissonPt2 x y) - u_h (poissonPt2 x y)) ^ 2 :=
    integral_nonneg (by norm_num) fun _ _ ↦ integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  have hh1_nn : 0 ≤ ∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10,
      ((poissonDx u x y - poissonDx u_h x y) ^ 2 +
        (poissonDy u x y - poissonDy u_h x y) ^ 2) :=
    integral_nonneg (by norm_num) fun _ _ ↦ integral_nonneg (by norm_num) fun _ _ ↦ by positivity
  rw [Real.sqrt_eq_zero (add_nonneg hl2_nn hh1_nn)]
  have hcdiff : Continuous (fun p : ℝ × ℝ ↦
      (u (poissonPt2 p.1 p.2) - u_h (poissonPt2 p.1 p.2)) ^ 2) :=
    ((hu.continuous.comp continuous_poissonPt2_prod).sub
      (huh.continuous.comp continuous_poissonPt2_prod)).pow 2
  refine ⟨fun hzero x hx y hy ↦ ?_, fun heq ↦ ?_⟩
  · have hl2_zero : ∫ x in (0 : ℝ)..10, ∫ y in (0 : ℝ)..10,
        (u (poissonPt2 x y) - u_h (poissonPt2 x y)) ^ 2 = 0 := by linarith
    linarith [sq_eq_zero_iff.mp (eq_zero_of_int_int_eq_zero_2D (by norm_num) (by norm_num)
      hcdiff.continuousOn (fun _ _ _ _ ↦ sq_nonneg _) hl2_zero x hx y hy)]
  · have hgrad := poissonGrad_eq_on_square_of_eq_on_square hu huh heq
    have hslice1 : ∀ x ∈ uIcc (0 : ℝ) 10,
        (∫ y in (0 : ℝ)..10, (u (poissonPt2 x y) - u_h (poissonPt2 x y)) ^ 2) = 0 := by
      intro x hx; rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 10)] at hx
      have hy0 : ∀ y ∈ uIcc (0 : ℝ) 10, (u (poissonPt2 x y) - u_h (poissonPt2 x y)) ^ 2 = 0 := by
        intro y hy; rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 10)] at hy
        rw [heq x hx y hy, sub_self, sq]; ring
      rw [integral_congr hy0, intervalIntegral.integral_zero]
    have hslice2 : ∀ x ∈ uIcc (0 : ℝ) 10,
        (∫ y in (0 : ℝ)..10, ((poissonDx u x y - poissonDx u_h x y) ^ 2 +
          (poissonDy u x y - poissonDy u_h x y) ^ 2)) = 0 := by
      intro x hx; rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 10)] at hx
      have hy0 : ∀ y ∈ uIcc (0 : ℝ) 10, ((poissonDx u x y - poissonDx u_h x y) ^ 2 +
          (poissonDy u x y - poissonDy u_h x y) ^ 2) = 0 := by
        intro y hy; rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 10)] at hy
        rw [(hgrad x hx y hy).1, (hgrad x hx y hy).2, sub_self, sub_self]; ring
      rw [integral_congr hy0, intervalIntegral.integral_zero]
    rw [integral_congr hslice1, integral_congr hslice2, intervalIntegral.integral_zero, add_zero]

/-- Specialization of `poissonRelH1Error_eq_zero_iff` to `poissonBenchmarkSol`. -/
theorem poissonRelH1Error_poissonBenchmarkSol_eq_zero_iff
    {u_h : EuclideanSpace ℝ (Fin 2) → ℝ} (huh : ContDiff ℝ 1 u_h) :
    poissonRelH1Error poissonBenchmarkSol u_h = 0 ↔
      ∀ x ∈ Icc 0 10, ∀ y ∈ Icc 0 10,
        u_h (poissonPt2 x y) = poissonBenchmarkSol (poissonPt2 x y) :=
  poissonRelH1Error_eq_zero_iff (contDiff_poissonBenchmarkSol.of_le le_top) huh
    poissonH1SqIntegral_poissonBenchmarkSol_pos

/-- Non-degeneracy witness: against the zero approximant, both `poissonRelL2Error` and
`poissonRelH1Error` of `poissonBenchmarkSol` evaluate to `1`. -/
theorem poissonRelErrors_poissonBenchmarkSol_zero_right :
    poissonRelL2Error poissonBenchmarkSol 0 = 1 ∧
      poissonRelH1Error poissonBenchmarkSol 0 = 1 := by
  have hl2_ne := (Real.sqrt_pos.mpr poissonL2SqIntegral_poissonBenchmarkSol_pos).ne'
  have hh1_ne := (Real.sqrt_pos.mpr poissonH1SqIntegral_poissonBenchmarkSol_pos).ne'
  have hdx0 : ∀ x y, poissonDx (0 : E2 → ℝ) x y = 0 := fun _ _ ↦ by simp [poissonDx_def]
  have hdy0 : ∀ x y, poissonDy (0 : E2 → ℝ) x y = 0 := fun _ _ ↦ by simp [poissonDy_def]
  refine ⟨by simpa [poissonRelL2Error_def] using div_self hl2_ne, ?_⟩
  simp only [poissonRelH1Error_def, Pi.zero_apply, sub_zero, hdx0, hdy0, ← poissonGradNormSq_def]
  exact div_self hh1_ne

end PoissonBenchmark2D

end Papers.arxiv_2211_16610
