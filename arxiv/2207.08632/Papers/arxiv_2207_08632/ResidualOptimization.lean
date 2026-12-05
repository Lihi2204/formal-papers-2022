module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Berx, "Convergence acceleration for
   the BLUES function method", arXiv:2207.08632, https://arxiv.org/abs/2207.08632. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08632.IterativeApproximants

import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Residual Square Error Functional and Polynomial Inner-Product Infrastructure

Time-averaged residual square error $\mathcal{E}(u, x, T)$, spatial factorization, polynomial
residual inner-product spaces for VIM and BLUES at $a = 2, T = 1$ with exact algebraic sum
formulas, 1D/2D quadratic global minimization theorems, and bounds for $\mathrm{e}^{-4}$ from
Jonas Berx, *Convergence acceleration for the BLUES function method* (`arXiv:2207.08632`).
-/

public section

noncomputable section

namespace Papers.arxiv_2207_08632

open Filter MeasureTheory Set

/-! ### 1. Residual Square Error Functional and Spatial Factorization -/

/-- Time-averaged residual square error $\mathcal{E}(u, x, T)$. -/
@[expose] def residualSquareError (a : ℝ) (u : ℝ → ℝ → ℝ) (x T : ℝ) : ℝ :=
  (1 / T) * ∫ s in (0 : ℝ)..T, (nonlinearPDEOp a u x s) ^ 2
/-- Function-level defining formula for `residualSquareError`. -/
theorem residualSquareError_def (a : ℝ) (u : ℝ → ℝ → ℝ) : residualSquareError a u =
    fun x T ↦ (1 / T) * ∫ s in (0 : ℝ)..T, (nonlinearPDEOp a u x s) ^ 2 := rfl
/-- Pointwise evaluation formula for `residualSquareError`. -/
@[simp, grind =] theorem residualSquareError_apply (a : ℝ) (u : ℝ → ℝ → ℝ) (x T : ℝ) :
    residualSquareError a u x T =
      (1 / T) * ∫ s in (0 : ℝ)..T, (nonlinearPDEOp a u x s) ^ 2 := rfl
/-- For $T > 0$, `residualSquareError a u x T` is nonnegative. -/
theorem residualSquareError_nonneg (a : ℝ) (u : ℝ → ℝ → ℝ) (x : ℝ) {T : ℝ} (hT : 0 < T) :
    0 ≤ residualSquareError a u x T :=
  mul_nonneg (one_div_pos.mpr hT).le (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _)
/-- The exact solution `exactSol a` has zero residual square error for all $x \in \mathbb{R}$ and
$T > 0$. -/
theorem residualSquareError_exactSol (a x : ℝ) {T : ℝ} (hT : 0 < T) :
    residualSquareError a (exactSol a) x T = 0 := by
  rw [residualSquareError_apply, mul_eq_zero_iff_left (one_div_ne_zero hT.ne')]
  simp_rw [nonlinearPDEOp_exactSol]; simp

/-- Agreement on $\mathbb{R} \times (0, T)$ ($T > 0$) implies equal residual square error. -/
theorem residualSquareError_congr_on_Ioo (a : ℝ) {u v : ℝ → ℝ → ℝ} (x : ℝ) {T : ℝ} (hT : 0 < T)
    (huv : ∀ y, ∀ s ∈ Set.Ioo (0 : ℝ) T, u y s = v y s) :
    residualSquareError a u x T = residualSquareError a v x T := by
  rw [residualSquareError_apply, residualSquareError_apply]
  congr 1; refine intervalIntegral.integral_congr_ae ?_
  have hmem : Set.Ioo (0 : ℝ) T ∈ ae (volume.restrict (Set.uIoc 0 T)) := by
    rw [Set.uIoc_of_le hT.le, mem_ae_iff, Measure.restrict_apply measurableSet_Ioo.compl,
      Set.inter_comm, show Set.Ioc (0 : ℝ) T ∩ (Set.Ioo (0 : ℝ) T)ᶜ = {T} from by
        ext s; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Ioc, Set.mem_Ioo,
          Set.mem_singleton_iff]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ by_contra fun hne ↦ h3 ⟨h1, lt_of_le_of_ne h2 hne⟩,
          fun h ↦ by subst h; exact ⟨⟨hT, le_rfl⟩, fun hlt ↦ lt_irrefl _ hlt.2⟩⟩,
      measure_singleton]
  filter_upwards [(ae_restrict_iff' measurableSet_uIoc).mp hmem] with s hs hsu
  have hs' := hs hsu
  have hdt := Filter.EventuallyEq.deriv_eq
    (Eventually.mono (Ioo_mem_nhds hs'.1 hs'.2) fun r hr ↦ huv x r hr)
  simp only [nonlinearPDEOp_apply, funext fun y ↦ huv y s hs', hdt, huv x s hs']

/-- Spatial-factor-free temporal residual square error for VIM profiles. -/
@[expose] def vimTempResidualError (a : ℝ) (φ : ℝ → ℝ) (T : ℝ) : ℝ :=
  (1 / T) * ∫ s in (0 : ℝ)..T, (deriv φ s + (a - 1) * φ s) ^ 2
/-- Function-level defining formula for `vimTempResidualError`. -/
theorem vimTempResidualError_def (a : ℝ) (φ : ℝ → ℝ) : vimTempResidualError a φ =
    fun T ↦ (1 / T) * ∫ s in (0 : ℝ)..T, (deriv φ s + (a - 1) * φ s) ^ 2 := rfl
/-- Pointwise evaluation formula for `vimTempResidualError`. -/
@[simp, grind =] theorem vimTempResidualError_apply (a : ℝ) (φ : ℝ → ℝ) (T : ℝ) :
    vimTempResidualError a φ T =
      (1 / T) * ∫ s in (0 : ℝ)..T, (deriv φ s + (a - 1) * φ s) ^ 2 := rfl

/-- Spatial-factor-free temporal residual square error for BLUES profiles. -/
@[expose] def bluesTempResidualError (a : ℝ) (ψ : ℝ → ℝ) (T : ℝ) : ℝ :=
  (1 / T) * ∫ s in (0 : ℝ)..T, (Real.exp (-a * s) * (deriv ψ s - ψ s)) ^ 2
/-- Function-level defining formula for `bluesTempResidualError`. -/
theorem bluesTempResidualError_def (a : ℝ) (ψ : ℝ → ℝ) : bluesTempResidualError a ψ =
    fun T ↦ (1 / T) * ∫ s in (0 : ℝ)..T, (Real.exp (-a * s) * (deriv ψ s - ψ s)) ^ 2 := rfl
/-- Pointwise evaluation formula for `bluesTempResidualError`. -/
@[simp, grind =] theorem bluesTempResidualError_apply (a : ℝ) (ψ : ℝ → ℝ) (T : ℝ) :
    bluesTempResidualError a ψ T =
      (1 / T) * ∫ s in (0 : ℝ)..T, (Real.exp (-a * s) * (deriv ψ s - ψ s)) ^ 2 := rfl

private lemma exp_neg_sq (x : ℝ) : (Real.exp (-x)) ^ 2 = Real.exp (-2 * x) := by
  rw [sq, ← Real.exp_add]; ring_nf

/-- Spatial factorization of `residualSquareError` on VIM profiles differentiable on $[0, T]$
($T > 0$). -/
theorem residualSquareError_separable_vim (a : ℝ) {φ : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hφ : ∀ s ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ φ s) (x : ℝ) :
    residualSquareError a (fun y s ↦ Real.exp (-y) * φ s) x T =
      Real.exp (-2 * x) * vimTempResidualError a φ T := by
  rw [residualSquareError_apply, show (∫ s in (0 : ℝ)..T,
      (nonlinearPDEOp a (fun y r ↦ Real.exp (-y) * φ r) x s) ^ 2) =
      ∫ s in (0 : ℝ)..T, Real.exp (-2 * x) * (deriv φ s + (a - 1) * φ s) ^ 2 from
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le hT.le] at hs
        rw [nonlinearPDEOp_separable a (hφ s hs).hasDerivAt x, mul_pow, exp_neg_sq],
    intervalIntegral.integral_const_mul, vimTempResidualError_apply]; ring

/-- Spatial factorization of `residualSquareError` on BLUES profiles differentiable on $[0, T]$
($T > 0$). -/
theorem residualSquareError_separable_blues (a : ℝ) {ψ : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hψ : ∀ s ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ ψ s) (x : ℝ) :
    residualSquareError a (fun y s ↦ Real.exp (-a * s - y) * ψ s) x T =
      Real.exp (-2 * x) * bluesTempResidualError a ψ T := by
  rw [residualSquareError_apply, show (∫ s in (0 : ℝ)..T,
      (nonlinearPDEOp a (fun y r ↦ Real.exp (-a * r - y) * ψ r) x s) ^ 2) =
      ∫ s in (0 : ℝ)..T, Real.exp (-2 * x) * (Real.exp (-a * s) * (deriv ψ s - ψ s)) ^ 2 from
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le hT.le] at hs
        have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-a * r)) (-a * Real.exp (-a * s)) s := by
          simpa [id, mul_comm] using ((hasDerivAt_id s).const_mul (-a)).exp
        have hmod : HasDerivAt (fun r : ℝ ↦ Real.exp (-a * r) * ψ r)
            (Real.exp (-a * s) * (deriv ψ s - a * ψ s)) s := by
          convert hexp.fun_mul (hψ s hs).hasDerivAt using 1; ring
        rw [show (fun y r ↦ Real.exp (-a * r - y) * ψ r) = fun y r ↦
            Real.exp (-y) * (Real.exp (-a * r) * ψ r) from funext fun y ↦ funext fun r ↦ by
              rw [show -a * r - y = -y + -a * r by ring, Real.exp_add, mul_assoc],
          nonlinearPDEOp_separable a hmod x, show Real.exp (-x) * (Real.exp (-a * s) *
            (deriv ψ s - a * ψ s) + (a - 1) * (Real.exp (-a * s) * ψ s)) =
            Real.exp (-x) * (Real.exp (-a * s) * (deriv ψ s - ψ s)) by ring,
          mul_pow, exp_neg_sq],
    intervalIntegral.integral_const_mul, bluesTempResidualError_apply]; ring

/-- Spatial-coordinate independence of VIM residual comparisons ($T > 0$). -/
theorem residualSquareError_vim_le_iff (a : ℝ) {φ₁ φ₂ : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (h₁ : ∀ s ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ φ₁ s)
    (h₂ : ∀ s ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ φ₂ s) (x : ℝ) :
    residualSquareError a (fun y s ↦ Real.exp (-y) * φ₁ s) x T ≤
      residualSquareError a (fun y s ↦ Real.exp (-y) * φ₂ s) x T ↔
      vimTempResidualError a φ₁ T ≤ vimTempResidualError a φ₂ T := by
  rw [residualSquareError_separable_vim a hT h₁ x, residualSquareError_separable_vim a hT h₂ x]
  exact mul_le_mul_iff_of_pos_left (Real.exp_pos _)

/-- Spatial-coordinate independence of BLUES residual comparisons ($T > 0$). -/
theorem residualSquareError_blues_le_iff (a : ℝ) {ψ₁ ψ₂ : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (h₁ : ∀ s ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ ψ₁ s)
    (h₂ : ∀ s ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ ψ₂ s) (x : ℝ) :
    residualSquareError a (fun y s ↦ Real.exp (-a * s - y) * ψ₁ s) x T ≤
      residualSquareError a (fun y s ↦ Real.exp (-a * s - y) * ψ₂ s) x T ↔
      bluesTempResidualError a ψ₁ T ≤ bluesTempResidualError a ψ₂ T := by
  rw [residualSquareError_separable_blues a hT h₁ x,
    residualSquareError_separable_blues a hT h₂ x]
  exact mul_le_mul_iff_of_pos_left (Real.exp_pos _)

/-- Strict spatial-coordinate independence of VIM residual comparisons ($T > 0$). -/
theorem residualSquareError_vim_lt_iff (a : ℝ) {φ₁ φ₂ : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (h₁ : ∀ s ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ φ₁ s)
    (h₂ : ∀ s ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ φ₂ s) (x : ℝ) :
    residualSquareError a (fun y s ↦ Real.exp (-y) * φ₁ s) x T <
      residualSquareError a (fun y s ↦ Real.exp (-y) * φ₂ s) x T ↔
      vimTempResidualError a φ₁ T < vimTempResidualError a φ₂ T := by
  rw [residualSquareError_separable_vim a hT h₁ x, residualSquareError_separable_vim a hT h₂ x]
  exact mul_lt_mul_iff_of_pos_left (Real.exp_pos _)

/-- Strict spatial-coordinate independence of BLUES residual comparisons ($T > 0$). -/
theorem residualSquareError_blues_lt_iff (a : ℝ) {ψ₁ ψ₂ : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (h₁ : ∀ s ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ ψ₁ s)
    (h₂ : ∀ s ∈ Set.Icc (0 : ℝ) T, DifferentiableAt ℝ ψ₂ s) (x : ℝ) :
    residualSquareError a (fun y s ↦ Real.exp (-a * s - y) * ψ₁ s) x T <
      residualSquareError a (fun y s ↦ Real.exp (-a * s - y) * ψ₂ s) x T ↔
      bluesTempResidualError a ψ₁ T < bluesTempResidualError a ψ₂ T := by
  rw [residualSquareError_separable_blues a hT h₁ x,
    residualSquareError_separable_blues a hT h₂ x]
  exact mul_lt_mul_iff_of_pos_left (Real.exp_pos _)

/-! ### 2. Polynomial Residual Inner-Product Infrastructure ($a = 2, T = 1$) -/

private lemma poly_continuous (P : Polynomial ℝ) : Continuous (fun s : ℝ ↦ P.eval s) :=
  Differentiable.continuous fun s ↦ (P.hasDerivAt s).differentiableAt

/-- VIM polynomial residual operator $P \mapsto P' + P$ for $a = 2$. -/
@[expose] def vimResPoly (P : Polynomial ℝ) : Polynomial ℝ := P.derivative + P
/-- Evaluation equation for `vimResPoly`. -/
@[simp] theorem vimResPoly_apply (P : Polynomial ℝ) : vimResPoly P = P.derivative + P := rfl
/-- Coefficient formula for `vimResPoly`. -/
theorem vimResPoly_coeff (P : Polynomial ℝ) (n : ℕ) :
    (vimResPoly P).coeff n = P.coeff (n + 1) * ((n : ℝ) + 1) + P.coeff n := by
  simp [vimResPoly_apply, Polynomial.coeff_derivative]
/-- Degree bound $\deg(\text{vimResPoly } P) \le \deg P$. -/
theorem natDegree_vimResPoly_le (P : Polynomial ℝ) : (vimResPoly P).natDegree ≤ P.natDegree :=
  (Polynomial.natDegree_add_le _ _).trans
    (max_le ((Polynomial.natDegree_derivative_le P).trans (Nat.sub_le _ 1)) le_rfl)
/-- Additivity of `vimResPoly`. -/
theorem vimResPoly_add (P Q : Polynomial ℝ) : vimResPoly (P + Q) = vimResPoly P + vimResPoly Q := by
  simp only [vimResPoly_apply, Polynomial.derivative_add]; abel
/-- Subtractivity of `vimResPoly`. -/
theorem vimResPoly_sub (P Q : Polynomial ℝ) : vimResPoly (P - Q) = vimResPoly P - vimResPoly Q := by
  simp only [vimResPoly_apply, Polynomial.derivative_sub]; abel
/-- Scalar homogeneity of `vimResPoly`. -/
theorem vimResPoly_smul (c : ℝ) (P : Polynomial ℝ) : vimResPoly (c • P) = c • vimResPoly P := by
  simp only [vimResPoly_apply, Polynomial.derivative_smul, smul_add]
/-- VIM polynomial residual inner product at $a = 2, T = 1$. -/
@[expose] def vimResInner (P Q : Polynomial ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, (vimResPoly P).eval s * (vimResPoly Q).eval s

/-- BLUES polynomial residual operator $Q \mapsto Q' - Q$. -/
@[expose] def bluesResPoly (Q : Polynomial ℝ) : Polynomial ℝ := Q.derivative - Q
/-- Evaluation equation for `bluesResPoly`. -/
@[simp] theorem bluesResPoly_apply (Q : Polynomial ℝ) : bluesResPoly Q = Q.derivative - Q := rfl
/-- Coefficient formula for `bluesResPoly`. -/
theorem bluesResPoly_coeff (Q : Polynomial ℝ) (n : ℕ) :
    (bluesResPoly Q).coeff n = Q.coeff (n + 1) * ((n : ℝ) + 1) - Q.coeff n := by
  simp [bluesResPoly_apply, Polynomial.coeff_derivative]
/-- Degree bound $\deg(\text{bluesResPoly } Q) \le \deg Q$. -/
theorem natDegree_bluesResPoly_le (Q : Polynomial ℝ) : (bluesResPoly Q).natDegree ≤ Q.natDegree :=
  (Polynomial.natDegree_sub_le _ _).trans
    (max_le ((Polynomial.natDegree_derivative_le Q).trans (Nat.sub_le _ 1)) le_rfl)
/-- Additivity of `bluesResPoly`. -/
theorem bluesResPoly_add (P Q : Polynomial ℝ) :
    bluesResPoly (P + Q) = bluesResPoly P + bluesResPoly Q := by
  simp only [bluesResPoly_apply, Polynomial.derivative_add]; abel
/-- Subtractivity of `bluesResPoly`. -/
theorem bluesResPoly_sub (P Q : Polynomial ℝ) :
    bluesResPoly (P - Q) = bluesResPoly P - bluesResPoly Q := by
  simp only [bluesResPoly_apply, Polynomial.derivative_sub]; abel
/-- Scalar homogeneity of `bluesResPoly`. -/
theorem bluesResPoly_smul (c : ℝ) (P : Polynomial ℝ) :
    bluesResPoly (c • P) = c • bluesResPoly P := by
  simp only [bluesResPoly_apply, Polynomial.derivative_smul, smul_sub]

/-- Exponential moments $M_k = \int_0^1 \mathrm{e}^{-4s} s^k\,\mathrm{d}s$. -/
@[expose] def expNegFourMoment : ℕ → ℝ
  | 0 => (1 - Real.exp (-4)) / 4
  | k + 1 => -Real.exp (-4) / 4 + (((k : ℝ) + 1) / 4) * expNegFourMoment k
/-- Zeroth exponential moment $M_0 = (1 - \mathrm{e}^{-4}) / 4$. -/
@[simp] theorem expNegFourMoment_zero : expNegFourMoment 0 = (1 - Real.exp (-4)) / 4 := rfl
/-- Recurrence relation for exponential moments $M_{k+1}$. -/
@[simp] theorem expNegFourMoment_succ (k : ℕ) : expNegFourMoment (k + 1) =
    -Real.exp (-4) / 4 + (((k : ℝ) + 1) / 4) * expNegFourMoment k := rfl
/-- BLUES polynomial residual inner product at $a = 2, T = 1$. -/
@[expose] def bluesResInner (Q₁ Q₂ : Polynomial ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, Real.exp (-4 * s) * ((bluesResPoly Q₁).eval s * (bluesResPoly Q₂).eval s)

private lemma weightedInner_add_left {w : ℝ → ℝ} (hw : Continuous w)
    {L : Polynomial ℝ → Polynomial ℝ} (hL : ∀ P Q, L (P + Q) = L P + L Q) (P₁ P₂ Q : Polynomial ℝ) :
    (∫ s in (0 : ℝ)..1, w s * ((L (P₁ + P₂)).eval s * (L Q).eval s)) =
      (∫ s in (0 : ℝ)..1, w s * ((L P₁).eval s * (L Q).eval s)) +
        ∫ s in (0 : ℝ)..1, w s * ((L P₂).eval s * (L Q).eval s) := by
  have hi : ∀ A B : Polynomial ℝ,
      IntervalIntegrable (fun s : ℝ ↦ w s * (A.eval s * B.eval s)) volume 0 1 :=
    fun A B ↦ (hw.mul ((poly_continuous A).mul (poly_continuous B))).intervalIntegrable 0 1
  rw [show (fun s : ℝ ↦ w s * ((L (P₁ + P₂)).eval s * (L Q).eval s)) = fun s : ℝ ↦
      w s * ((L P₁).eval s * (L Q).eval s) + w s * ((L P₂).eval s * (L Q).eval s) from
      funext fun s ↦ by rw [hL]; simp only [Polynomial.eval_add]; ring,
    intervalIntegral.integral_add (hi _ _) (hi _ _)]

private lemma weightedInner_smul_left (w : ℝ → ℝ) (c : ℝ)
    {L : Polynomial ℝ → Polynomial ℝ} (hL : ∀ P, L (c • P) = c • L P) (P Q : Polynomial ℝ) :
    (∫ s in (0 : ℝ)..1, w s * ((L (c • P)).eval s * (L Q).eval s)) =
      c * ∫ s in (0 : ℝ)..1, w s * ((L P).eval s * (L Q).eval s) := by
  rw [show (fun s : ℝ ↦ w s * ((L (c • P)).eval s * (L Q).eval s)) = fun s : ℝ ↦
      c * (w s * ((L P).eval s * (L Q).eval s)) from
      funext fun s ↦ by rw [hL]; simp only [Polynomial.eval_smul, smul_eq_mul]; ring,
    intervalIntegral.integral_const_mul]

/-- Symmetry of `vimResInner`. -/
theorem vimResInner_symm (P Q : Polynomial ℝ) : vimResInner P Q = vimResInner Q P := by
  simp only [vimResInner, mul_comm]
/-- Left additivity of `vimResInner`. -/
theorem vimResInner_add_left (P₁ P₂ Q : Polynomial ℝ) :
    vimResInner (P₁ + P₂) Q = vimResInner P₁ Q + vimResInner P₂ Q := by
  simpa [vimResInner] using
    weightedInner_add_left (w := fun _ ↦ 1) continuous_const vimResPoly_add P₁ P₂ Q
/-- Right additivity of `vimResInner`. -/
theorem vimResInner_add_right (P Q₁ Q₂ : Polynomial ℝ) :
    vimResInner P (Q₁ + Q₂) = vimResInner P Q₁ + vimResInner P Q₂ := by
  rw [vimResInner_symm, vimResInner_add_left, vimResInner_symm P Q₁, vimResInner_symm P Q₂]
/-- Left scalar homogeneity of `vimResInner`. -/
theorem vimResInner_smul_left (c : ℝ) (P Q : Polynomial ℝ) :
    vimResInner (c • P) Q = c * vimResInner P Q := by
  simpa [vimResInner] using weightedInner_smul_left (fun _ ↦ 1) c (vimResPoly_smul c) P Q
/-- Right scalar homogeneity of `vimResInner`. -/
theorem vimResInner_smul_right (c : ℝ) (P Q : Polynomial ℝ) :
    vimResInner P (c • Q) = c * vimResInner P Q := by
  rw [vimResInner_symm, vimResInner_smul_left, vimResInner_symm P Q]
/-- Positive semidefiniteness of `vimResInner`. -/
theorem vimResInner_self_nonneg (P : Polynomial ℝ) : 0 ≤ vimResInner P P :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ mul_self_nonneg _

/-- Symmetry of `bluesResInner`. -/
theorem bluesResInner_symm (Q₁ Q₂ : Polynomial ℝ) : bluesResInner Q₁ Q₂ = bluesResInner Q₂ Q₁ := by
  simp only [bluesResInner, mul_comm ((bluesResPoly Q₁).eval _)]
/-- Left additivity of `bluesResInner`. -/
theorem bluesResInner_add_left (Q₁ Q₂ R : Polynomial ℝ) :
    bluesResInner (Q₁ + Q₂) R = bluesResInner Q₁ R + bluesResInner Q₂ R :=
  weightedInner_add_left (by fun_prop) bluesResPoly_add Q₁ Q₂ R
/-- Right additivity of `bluesResInner`. -/
theorem bluesResInner_add_right (Q R₁ R₂ : Polynomial ℝ) :
    bluesResInner Q (R₁ + R₂) = bluesResInner Q R₁ + bluesResInner Q R₂ := by
  rw [bluesResInner_symm, bluesResInner_add_left, bluesResInner_symm Q R₁,
    bluesResInner_symm Q R₂]
/-- Left scalar homogeneity of `bluesResInner`. -/
theorem bluesResInner_smul_left (c : ℝ) (Q₁ Q₂ : Polynomial ℝ) :
    bluesResInner (c • Q₁) Q₂ = c * bluesResInner Q₁ Q₂ :=
  weightedInner_smul_left (fun s ↦ Real.exp (-4 * s)) c (bluesResPoly_smul c) Q₁ Q₂
/-- Right scalar homogeneity of `bluesResInner`. -/
theorem bluesResInner_smul_right (c : ℝ) (Q₁ Q₂ : Polynomial ℝ) :
    bluesResInner Q₁ (c • Q₂) = c * bluesResInner Q₁ Q₂ := by
  rw [bluesResInner_symm, bluesResInner_smul_left, bluesResInner_symm Q₁ Q₂]
/-- Positive semidefiniteness of `bluesResInner`. -/
theorem bluesResInner_self_nonneg (Q : Polynomial ℝ) : 0 ≤ bluesResInner Q Q :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
    mul_nonneg (Real.exp_pos _).le (mul_self_nonneg _)

/-- Exact definite integral $\int_0^1 P(s)\,\mathrm{d}s = \sum_{k} c_k / (k + 1)$. -/
theorem integral_poly_eval_zero_one (P : Polynomial ℝ) :
    (∫ s in (0 : ℝ)..1, P.eval s) = P.sum (fun k c ↦ c / ((k : ℝ) + 1)) := by
  rw [show (fun s : ℝ ↦ P.eval s) = fun s : ℝ ↦ ∑ k ∈ P.support, P.coeff k * s ^ k from
      funext fun s ↦ by conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
                        rw [← Polynomial.coe_evalRingHom, map_sum]; simp,
    intervalIntegral.integral_finsetSum, Polynomial.sum_def]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num [div_eq_mul_inv]
  · intro k _; exact (by fun_prop : Continuous fun s : ℝ ↦ P.coeff k * s ^ k).intervalIntegrable 0 1

/-- Definite integral $\int_0^1 P(s)\,\mathrm{d}s$ via the formal antiderivative `polyIntegral`. -/
theorem integral_poly_eval_zero_one_eq_polyIntegral (P : Polynomial ℝ) :
    (∫ s in (0 : ℝ)..1, P.eval s) = (polyIntegral P).eval 1 := by
  rw [integral_poly_eval_zero_one, polyIntegral_def, Polynomial.sum_def, Polynomial.sum_def,
    ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]

/-- Exact algebraic evaluation of `vimResInner P Q` as a polynomial coefficient sum. -/
theorem vimResInner_eq_sum (P Q : Polynomial ℝ) :
    vimResInner P Q = ((vimResPoly P) * (vimResPoly Q)).sum (fun k c ↦ c / ((k : ℝ) + 1)) := by
  rw [vimResInner]; simp_rw [← Polynomial.eval_mul]
  exact integral_poly_eval_zero_one ((vimResPoly P) * (vimResPoly Q))

/-- Finite-range algebraic evaluation of `vimResInner P Q` when `N` exceeds the product degree. -/
theorem vimResInner_eq_sum_range (P Q : Polynomial ℝ) {N : ℕ}
    (hN : ((vimResPoly P) * (vimResPoly Q)).natDegree < N) : vimResInner P Q =
    ∑ k ∈ Finset.range N, ((vimResPoly P) * (vimResPoly Q)).coeff k / ((k : ℝ) + 1) := by
  rw [vimResInner_eq_sum]; exact Polynomial.sum_over_range' _ (fun k ↦ zero_div ((k : ℝ) + 1)) N hN

/-- Degree-bounded double-range algebraic evaluation of `vimResInner P Q`. -/
theorem vimResInner_eq_sum_of_natDegree_le {P Q : Polynomial ℝ} {d₁ d₂ : ℕ}
    (hP : P.natDegree ≤ d₁) (hQ : Q.natDegree ≤ d₂) : vimResInner P Q =
    ∑ k ∈ Finset.range (d₁ + d₂ + 1),
      (∑ i ∈ Finset.range (k + 1), (vimResPoly P).coeff i * (vimResPoly Q).coeff (k - i)) /
        ((k : ℝ) + 1) := by
  rw [vimResInner_eq_sum_range P Q (Nat.lt_succ_of_le (Polynomial.natDegree_mul_le.trans
    (Nat.add_le_add ((natDegree_vimResPoly_le P).trans hP)
      ((natDegree_vimResPoly_le Q).trans hQ))))]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ (vimResPoly P).coeff i * (vimResPoly Q).coeff j)]

/-- Exact integration-by-parts formula $\int_0^1 \mathrm{e}^{-4s} s^k\,\mathrm{d}s = M_k$. -/
theorem integral_exp_neg_four_pow (k : ℕ) :
    (∫ s in (0 : ℝ)..1, Real.exp (-4 * s) * s ^ k) = expNegFourMoment k := by
  have h1 : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ -4 * r) (-4) s := fun s ↦ by
    simpa using (hasDerivAt_id s).const_mul (-4 : ℝ)
  induction k with
  | zero =>
    have hd : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ -Real.exp (-4 * r) / 4)
        (Real.exp (-4 * s) * s ^ 0) s := fun s ↦ by
      convert ((h1 s).exp.neg.div_const 4) using 1; simp only [pow_zero, mul_one]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
      ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-4 * s) * s ^ 0).intervalIntegrable 0 1),
      expNegFourMoment_zero]
    simp only [mul_one, mul_zero, Real.exp_zero]; ring
  | succ k ih =>
    have hd : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ (-Real.exp (-4 * r) / 4) * r ^ (k + 1))
        (Real.exp (-4 * s) * s ^ (k + 1) -
          (((k : ℝ) + 1) / 4) * (Real.exp (-4 * s) * s ^ k)) s := fun s ↦ by
      convert (((h1 s).exp.const_mul (-1 / 4 : ℝ)).fun_mul (hasDerivAt_pow (k + 1) s)) using 1
      · ext r; ring
      · simp only [Nat.add_sub_cancel]; push_cast; ring
    have ha : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-4 * s) * s ^ (k + 1)) volume 0 1 :=
      (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-4 * s) * s ^ (k + 1)).intervalIntegrable 0 1
    have hb : IntervalIntegrable
        (fun s : ℝ ↦ (((k : ℝ) + 1) / 4) * (Real.exp (-4 * s) * s ^ k)) volume 0 1 :=
      (by fun_prop : Continuous fun s : ℝ ↦
        (((k : ℝ) + 1) / 4) * (Real.exp (-4 * s) * s ^ k)).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s) (ha.sub hb)
    rw [intervalIntegral.integral_sub ha hb, intervalIntegral.integral_const_mul, ih] at hftc
    simp only [mul_one, one_pow, zero_pow (Nat.succ_ne_zero k), mul_zero, sub_zero] at hftc
    rw [expNegFourMoment_succ]; linarith

private lemma integral_exp_neg_four_finset (S : Finset ℕ) (f : ℕ → ℝ) :
    (∫ s in (0 : ℝ)..1, Real.exp (-4 * s) * ∑ k ∈ S, f k * s ^ k) =
      ∑ k ∈ S, f k * expNegFourMoment k := by
  rw [show (fun s : ℝ ↦ Real.exp (-4 * s) * ∑ k ∈ S, f k * s ^ k) = fun s : ℝ ↦
      ∑ k ∈ S, f k * (Real.exp (-4 * s) * s ^ k) from
      funext fun s ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring,
    intervalIntegral.integral_finsetSum]
  · exact Finset.sum_congr rfl fun k _ ↦ by
      rw [intervalIntegral.integral_const_mul, integral_exp_neg_four_pow]
  · intro k _; exact (by fun_prop : Continuous fun s : ℝ ↦
      f k * (Real.exp (-4 * s) * s ^ k)).intervalIntegrable 0 1

/-- Linearity of exponentially weighted polynomial moments over `Finset.range N`. -/
theorem integral_exp_neg_four_sum (N : ℕ) (c : ℕ → ℝ) :
    (∫ s in (0 : ℝ)..1, Real.exp (-4 * s) * ∑ k ∈ Finset.range N, c k * s ^ k) =
      ∑ k ∈ Finset.range N, c k * expNegFourMoment k :=
  integral_exp_neg_four_finset (Finset.range N) c

/-- Exact algebraic evaluation of `bluesResInner Q₁ Q₂` as a polynomial moment sum. -/
theorem bluesResInner_eq_sum (Q₁ Q₂ : Polynomial ℝ) : bluesResInner Q₁ Q₂ =
    ((bluesResPoly Q₁) * (bluesResPoly Q₂)).sum (fun k c ↦ c * expNegFourMoment k) := by
  rw [bluesResInner]; set R : Polynomial ℝ := (bluesResPoly Q₁) * (bluesResPoly Q₂)
  rw [show (fun s : ℝ ↦ Real.exp (-4 * s) * ((bluesResPoly Q₁).eval s * (bluesResPoly Q₂).eval s)) =
      fun s : ℝ ↦ Real.exp (-4 * s) * ∑ k ∈ R.support, R.coeff k * s ^ k from funext fun s ↦ by
        rw [← Polynomial.eval_mul]; change Real.exp (-4 * s) * R.eval s = _
        conv_lhs => rw [R.as_sum_support_C_mul_X_pow]
        rw [← Polynomial.coe_evalRingHom, map_sum]
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X],
    integral_exp_neg_four_finset, Polynomial.sum_def]

/-- Finite-range algebraic evaluation of `bluesResInner Q₁ Q₂` when `N` exceeds the product
degree. -/
theorem bluesResInner_eq_sum_range (Q₁ Q₂ : Polynomial ℝ) {N : ℕ}
    (hN : ((bluesResPoly Q₁) * (bluesResPoly Q₂)).natDegree < N) : bluesResInner Q₁ Q₂ =
    ∑ k ∈ Finset.range N, ((bluesResPoly Q₁) * (bluesResPoly Q₂)).coeff k * expNegFourMoment k := by
  rw [bluesResInner_eq_sum]; exact Polynomial.sum_over_range' _ (fun _ ↦ zero_mul _) N hN

/-- Degree-bounded double-range algebraic evaluation of `bluesResInner Q₁ Q₂`. -/
theorem bluesResInner_eq_sum_of_natDegree_le {Q₁ Q₂ : Polynomial ℝ} {d₁ d₂ : ℕ}
    (h₁ : Q₁.natDegree ≤ d₁) (h₂ : Q₂.natDegree ≤ d₂) : bluesResInner Q₁ Q₂ =
    ∑ k ∈ Finset.range (d₁ + d₂ + 1),
      (∑ i ∈ Finset.range (k + 1), (bluesResPoly Q₁).coeff i * (bluesResPoly Q₂).coeff (k - i)) *
        expNegFourMoment k := by
  rw [bluesResInner_eq_sum_range Q₁ Q₂ (Nat.lt_succ_of_le (Polynomial.natDegree_mul_le.trans
    (Nat.add_le_add ((natDegree_bluesResPoly_le Q₁).trans h₁)
      ((natDegree_bluesResPoly_le Q₂).trans h₂))))]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ (bluesResPoly Q₁).coeff i * (bluesResPoly Q₂).coeff j)]

private lemma polyIntegral_coeff_zero (P : Polynomial ℝ) : (polyIntegral P).coeff 0 = 0 := by
  simp [polyIntegral_def, Polynomial.sum_def]
private lemma polyIntegral_coeff_succ (P : Polynomial ℝ) (n : ℕ) :
    (polyIntegral P).coeff (n + 1) = P.coeff n / ((n : ℝ) + 1) := by
  rw [polyIntegral_def, Polynomial.coeff_sum, Polynomial.sum_def]
  simp only [Polynomial.coeff_C_mul_X_pow, Nat.add_right_cancel_iff, Finset.sum_ite_eq]
  split_ifs with hn
  · rfl
  · rw [Polynomial.notMem_support_iff.mp hn, zero_div]

/-- Constant coefficient of `vimPolyStep`. -/
@[simp] theorem vimPolyStep_coeff_zero (a : ℝ) (P : Polynomial ℝ) :
    (vimPolyStep a P).coeff 0 = 1 := by simp [vimPolyStep_def, polyIntegral_coeff_zero]
/-- Higher coefficients of `vimPolyStep`. -/
@[simp] theorem vimPolyStep_coeff_succ (a : ℝ) (P : Polynomial ℝ) (n : ℕ) :
    (vimPolyStep a P).coeff (n + 1) = -(a - 1) * P.coeff n / ((n : ℝ) + 1) := by
  simp [vimPolyStep_def, Polynomial.coeff_one, polyIntegral_coeff_succ]; ring
/-- Constant coefficient of `bluesPolyStep`. -/
@[simp] theorem bluesPolyStep_coeff_zero (Q : Polynomial ℝ) : (bluesPolyStep Q).coeff 0 = 1 := by
  simp [bluesPolyStep_def, polyIntegral_coeff_zero]
/-- Higher coefficients of `bluesPolyStep`. -/
@[simp] theorem bluesPolyStep_coeff_succ (Q : Polynomial ℝ) (n : ℕ) :
    (bluesPolyStep Q).coeff (n + 1) = Q.coeff n / ((n : ℝ) + 1) := by
  simp [bluesPolyStep_def, Polynomial.coeff_one, polyIntegral_coeff_succ]

private lemma natDegree_iters_le {F : Polynomial ℝ → Polynomial ℝ}
    (hF : ∀ P, (F P).natDegree ≤ P.natDegree + 1) (α β : ℕ → ℝ) (lam : ℝ) (n : ℕ) :
    (mannIter α F 1 n).natDegree ≤ n ∧ (ishikawaIter α β F 1 n).natDegree ≤ 2 * n ∧
      (hybridPicardKrasnoselskiiIter lam F 1 n).natDegree ≤ 2 * n := by
  have havg : ∀ c P, (krasnoselskiiAvg c F P).natDegree ≤ P.natDegree + 1 := fun c P ↦ by
    rw [krasnoselskiiAvg_apply]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_smul_le _ _).trans (Nat.le_succ _))
      ((Polynomial.natDegree_smul_le _ _).trans (hF P)))
  induction n with
  | zero => simp
  | succ k ih =>
    refine ⟨?_, ?_, ?_⟩
    · rw [mannIter_succ_eq_krasnoselskiiAvg]; exact (havg (α k) _).trans (by omega)
    · rw [ishikawaIter_succ_eq_mid, ishikawaMid_eq_krasnoselskiiAvg]
      have hM := (havg (β k) _).trans (Nat.add_le_add_right ih.2.1 1)
      exact (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_smul_le _ _).trans (by omega))
        ((Polynomial.natDegree_smul_le _ _).trans ((hF _).trans (by omega))))
    · rw [hybridPicardKrasnoselskiiIter_succ_eq_mid,
        hybridPicardKrasnoselskiiMid_eq_krasnoselskiiAvg]
      have hM := (havg lam _).trans (Nat.add_le_add_right ih.2.2 1)
      exact (hF _).trans (by omega)

private lemma natDegree_polyIntegral_le (P : Polynomial ℝ) :
    (polyIntegral P).natDegree ≤ P.natDegree + 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  rintro (_ | n) hn
  · exact polyIntegral_coeff_zero P
  · rw [polyIntegral_coeff_succ,
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.succ_lt_succ_iff.mp hn), zero_div]

private lemma natDegree_vimStep_le (a : ℝ) (P : Polynomial ℝ) :
    (vimPolyStep a P).natDegree ≤ P.natDegree + 1 :=
  (Polynomial.natDegree_sub_le _ _).trans
    (max_le (by simp) ((Polynomial.natDegree_smul_le _ _).trans (natDegree_polyIntegral_le P)))
private lemma natDegree_bluesStep_le (Q : Polynomial ℝ) :
    (bluesPolyStep Q).natDegree ≤ Q.natDegree + 1 :=
  (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (natDegree_polyIntegral_le Q))

/-- Degree bound $\deg(\text{vimMannPoly}) \le n$. -/
theorem natDegree_vimMannPoly_le (a : ℝ) (α : ℕ → ℝ) (n : ℕ) : (vimMannPoly a α n).natDegree ≤ n :=
  (natDegree_iters_le (natDegree_vimStep_le a) α (fun _ ↦ 0) 0 n).1
/-- Degree bound $\deg(\text{vimIshikawaPoly}) \le 2n$. -/
theorem natDegree_vimIshikawaPoly_le (a : ℝ) (α β : ℕ → ℝ) (n : ℕ) :
    (vimIshikawaPoly a α β n).natDegree ≤ 2 * n :=
  (natDegree_iters_le (natDegree_vimStep_le a) α β 0 n).2.1
/-- Degree bound $\deg(\text{vimHybridPoly}) \le 2n$. -/
theorem natDegree_vimHybridPoly_le (a lam : ℝ) (n : ℕ) :
    (vimHybridPoly a lam n).natDegree ≤ 2 * n :=
  (natDegree_iters_le (natDegree_vimStep_le a) (fun _ ↦ 0) (fun _ ↦ 0) lam n).2.2
/-- Degree bound $\deg(\text{bluesMannPoly}) \le n$. -/
theorem natDegree_bluesMannPoly_le (α : ℕ → ℝ) (n : ℕ) : (bluesMannPoly α n).natDegree ≤ n :=
  (natDegree_iters_le natDegree_bluesStep_le α (fun _ ↦ 0) 0 n).1
/-- Degree bound $\deg(\text{bluesIshikawaPoly}) \le 2n$. -/
theorem natDegree_bluesIshikawaPoly_le (α β : ℕ → ℝ) (n : ℕ) :
    (bluesIshikawaPoly α β n).natDegree ≤ 2 * n :=
  (natDegree_iters_le natDegree_bluesStep_le α β 0 n).2.1
/-- Degree bound $\deg(\text{bluesHybridPoly}) \le 2n$. -/
theorem natDegree_bluesHybridPoly_le (lam : ℝ) (n : ℕ) :
    (bluesHybridPoly lam n).natDegree ≤ 2 * n :=
  (natDegree_iters_le natDegree_bluesStep_le (fun _ ↦ 0) (fun _ ↦ 0) lam n).2.2

/-- Temporal residual square error of a polynomial VIM profile at $a = 2, T = 1$. -/
theorem vimTempResidualError_poly_one (P : Polynomial ℝ) :
    vimTempResidualError 2 (fun s ↦ P.eval s) 1 = vimResInner P P := by
  rw [vimTempResidualError_apply, one_div_one, one_mul, vimResInner]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [(P.hasDerivAt s).deriv]; simp only [vimResPoly_apply, Polynomial.eval_add]; ring

/-- Residual square error of a separable polynomial VIM profile at $a = 2, T = 1$. -/
theorem residualSquareError_vimPoly_one (P : Polynomial ℝ) (x : ℝ) :
    residualSquareError 2 (fun y s ↦ Real.exp (-y) * P.eval s) x 1 =
      Real.exp (-2 * x) * vimResInner P P := by
  rw [residualSquareError_separable_vim 2 zero_lt_one
      (fun s _ ↦ (P.hasDerivAt s).differentiableAt) x,
    vimTempResidualError_poly_one]

/-- Temporal residual square error of a polynomial BLUES profile at $a = 2, T = 1$. -/
theorem bluesTempResidualError_poly_one (Q : Polynomial ℝ) :
    bluesTempResidualError 2 (fun s ↦ Q.eval s) 1 = bluesResInner Q Q := by
  rw [bluesTempResidualError_apply, one_div_one, one_mul, bluesResInner]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [(Q.hasDerivAt s).deriv, mul_pow, ← Real.exp_nat_mul,
    show ((2 : ℕ) : ℝ) * (-2 * s) = -4 * s by norm_num; ring]
  simp only [bluesResPoly_apply, Polynomial.eval_sub]; ring

/-- Residual square error of a modulated polynomial BLUES profile at $a = 2, T = 1$. -/
theorem residualSquareError_bluesPoly_one (Q : Polynomial ℝ) (x : ℝ) :
    residualSquareError 2 (fun y s ↦ Real.exp (-2 * s - y) * Q.eval s) x 1 =
      Real.exp (-2 * x) * bluesResInner Q Q := by
  rw [residualSquareError_separable_blues 2 zero_lt_one
      (fun s _ ↦ (Q.hasDerivAt s).differentiableAt) x,
    bluesTempResidualError_poly_one]

private lemma residualSquareError_vim_eq_of_eq {u : ℝ → ℝ → ℝ} {P : Polynomial ℝ}
    (h : ∀ y s, u y s = Real.exp (-y) * P.eval s) (x : ℝ) :
    residualSquareError 2 u x 1 = Real.exp (-2 * x) * vimResInner P P := by
  rw [show u = fun y s ↦ Real.exp (-y) * P.eval s from funext fun y ↦ funext (h y),
    residualSquareError_vimPoly_one]
private lemma residualSquareError_blues_eq_of_eq {u : ℝ → ℝ → ℝ} {Q : Polynomial ℝ}
    (h : ∀ y s, 0 ≤ s → u y s = Real.exp (-2 * s - y) * Q.eval s) (x : ℝ) :
    residualSquareError 2 u x 1 = Real.exp (-2 * x) * bluesResInner Q Q := by
  rw [residualSquareError_congr_on_Ioo 2 x zero_lt_one (fun y s hs ↦ h y s hs.1.le),
    residualSquareError_bluesPoly_one]

/-- Residual square error bridge for `vimMannSeq` at $a = 2, T = 1$. -/
theorem residualSquareError_vimMannSeq_one (α : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    residualSquareError 2 (vimMannSeq 2 α n) x 1 =
      Real.exp (-2 * x) * vimResInner (vimMannPoly 2 α n) (vimMannPoly 2 α n) :=
  residualSquareError_vim_eq_of_eq (vimMannSeq_eq_poly 2 α n) x
/-- Residual square error bridge for `vimIshikawaSeq` at $a = 2, T = 1$. -/
theorem residualSquareError_vimIshikawaSeq_one (α β : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    residualSquareError 2 (vimIshikawaSeq 2 α β n) x 1 =
      Real.exp (-2 * x) * vimResInner (vimIshikawaPoly 2 α β n) (vimIshikawaPoly 2 α β n) :=
  residualSquareError_vim_eq_of_eq (vimIshikawaSeq_eq_poly 2 α β n) x
/-- Residual square error bridge for `vimHybridSeq` at $a = 2, T = 1$. -/
theorem residualSquareError_vimHybridSeq_one (lam : ℝ) (n : ℕ) (x : ℝ) :
    residualSquareError 2 (vimHybridSeq 2 lam n) x 1 =
      Real.exp (-2 * x) * vimResInner (vimHybridPoly 2 lam n) (vimHybridPoly 2 lam n) :=
  residualSquareError_vim_eq_of_eq (vimHybridSeq_eq_poly 2 lam n) x
/-- Residual square error bridge for `bluesMannSeq` at $a = 2, T = 1$. -/
theorem residualSquareError_bluesMannSeq_one (α : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    residualSquareError 2 (bluesMannSeq 2 α n) x 1 =
      Real.exp (-2 * x) * bluesResInner (bluesMannPoly α n) (bluesMannPoly α n) :=
  residualSquareError_blues_eq_of_eq (fun y _ hs ↦ bluesMannSeq_eq_poly 2 α n y hs) x
/-- Residual square error bridge for `bluesIshikawaSeq` at $a = 2, T = 1$. -/
theorem residualSquareError_bluesIshikawaSeq_one (α β : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    residualSquareError 2 (bluesIshikawaSeq 2 α β n) x 1 =
      Real.exp (-2 * x) * bluesResInner (bluesIshikawaPoly α β n) (bluesIshikawaPoly α β n) :=
  residualSquareError_blues_eq_of_eq (fun y _ hs ↦ bluesIshikawaSeq_eq_poly 2 α β n y hs) x
/-- Residual square error bridge for `bluesHybridSeq` at $a = 2, T = 1$. -/
theorem residualSquareError_bluesHybridSeq_one (lam : ℝ) (n : ℕ) (x : ℝ) :
    residualSquareError 2 (bluesHybridSeq 2 lam n) x 1 =
      Real.exp (-2 * x) * bluesResInner (bluesHybridPoly lam n) (bluesHybridPoly lam n) :=
  residualSquareError_blues_eq_of_eq (fun y _ hs ↦ bluesHybridSeq_eq_poly 2 lam n y hs) x
/-- Residual square error bridge for `vimPicardApprox` at $a = 2, T = 1$. -/
theorem residualSquareError_vimPicardApprox_one (n : ℕ) (x : ℝ) :
    residualSquareError 2 (vimPicardApprox 2 n) x 1 =
      Real.exp (-2 * x) * vimResInner (vimPicardPoly 2 n) (vimPicardPoly 2 n) :=
  residualSquareError_vim_eq_of_eq
    (fun y s ↦ by rw [← picardIter_vimOp_eq_vimPicardApprox, picardIter_vimOp_eq_poly]) x
/-- Residual square error bridge for `bluesPicardApprox` at $a = 2, T = 1$. -/
theorem residualSquareError_bluesPicardApprox_one (n : ℕ) (x : ℝ) :
    residualSquareError 2 (bluesPicardApprox 2 n) x 1 =
      Real.exp (-2 * x) * bluesResInner (bluesPicardPoly n) (bluesPicardPoly n) :=
  residualSquareError_blues_eq_of_eq
    (fun y _ hs ↦ by rw [← picardIter_bluesOp_eq_bluesPicardApprox 2 n y hs,
      picardIter_bluesOp_eq_poly 2 n y hs]) x

/-! ### 3. General 1D and 2D Quadratic Global Minimization Theorems -/

/-- Global minimization of a strictly convex 1D quadratic $c + b \alpha + a \alpha^2$ ($a > 0$). -/
theorem quadratic_1d_global_min {a b c αStar : ℝ} (ha : 0 < a) (hα : αStar = -b / (2 * a))
    (α : ℝ) : c + b * αStar + a * αStar ^ 2 ≤ c + b * α + a * α ^ 2 := by
  have ha0 : a ≠ 0 := ha.ne'
  have hid : (c + b * α + a * α ^ 2) - (c + b * αStar + a * αStar ^ 2) =
      a * (α - αStar) ^ 2 := by rw [hα]; field_simp; ring
  linarith [mul_nonneg ha.le (sq_nonneg (α - αStar))]

/-- Global minimization of a strictly convex 2D quadratic ($a_{11} > 0$,
$a_{11} a_{22} - a_{12}^2 > 0$). -/
theorem quadratic_2d_global_min {a11 a12 a22 b1 b2 c xStar yStar : ℝ} (ha11 : 0 < a11)
    (hdet : 0 < a11 * a22 - a12 ^ 2)
    (hx : xStar = (b1 * a22 - b2 * a12) / (a11 * a22 - a12 ^ 2))
    (hy : yStar = (a11 * b2 - a12 * b1) / (a11 * a22 - a12 ^ 2)) (x y : ℝ) :
    c - 2 * b1 * xStar - 2 * b2 * yStar + a11 * xStar ^ 2 + 2 * a12 * xStar * yStar +
        a22 * yStar ^ 2 ≤
      c - 2 * b1 * x - 2 * b2 * y + a11 * x ^ 2 + 2 * a12 * x * y + a22 * y ^ 2 := by
  have ha0 : a11 ≠ 0 := ha11.ne'
  have hdet0 : a11 * a22 - a12 ^ 2 ≠ 0 := hdet.ne'
  have hid :
      (c - 2 * b1 * x - 2 * b2 * y + a11 * x ^ 2 + 2 * a12 * x * y + a22 * y ^ 2) -
        (c - 2 * b1 * xStar - 2 * b2 * yStar + a11 * xStar ^ 2 + 2 * a12 * xStar * yStar +
          a22 * yStar ^ 2) =
      a11 * ((x - xStar) + (a12 / a11) * (y - yStar)) ^ 2 +
        ((a11 * a22 - a12 ^ 2) / a11) * (y - yStar) ^ 2 := by rw [hx, hy]; field_simp; ring
  linarith [mul_nonneg ha11.le (sq_nonneg ((x - xStar) + (a12 / a11) * (y - yStar))),
    mul_nonneg (div_nonneg hdet.le ha11.le) (sq_nonneg (y - yStar))]

private lemma bilinear_1d_step_min {B : Polynomial ℝ → Polynomial ℝ → ℝ}
    (hsymm : ∀ P Q, B P Q = B Q P) (haddL : ∀ P₁ P₂ Q, B (P₁ + P₂) Q = B P₁ Q + B P₂ Q)
    (hsmulL : ∀ c P Q, B (c • P) Q = c * B P Q) (P D : Polynomial ℝ) {αStar : ℝ}
    (hD : 0 < B D D) (hα : αStar = -B P D / B D D) (α : ℝ) :
    B (P + αStar • D) (P + αStar • D) ≤ B (P + α • D) (P + α • D) := by
  have hexp : ∀ t : ℝ, B (P + t • D) (P + t • D) =
      B P P + (2 * B P D) * t + B D D * t ^ 2 := fun t ↦ by
    simp only [haddL, hsmulL]; rw [hsymm P (P + t • D), hsymm D (P + t • D)]
    simp only [haddL, hsmulL]; rw [hsymm D P]; ring
  rw [hexp αStar, hexp α]; exact quadratic_1d_global_min hD (by rw [hα]; ring) α

private lemma bilinear_2d_step_min {B : Polynomial ℝ → Polynomial ℝ → ℝ}
    (hsymm : ∀ P Q, B P Q = B Q P) (haddL : ∀ P₁ P₂ Q, B (P₁ + P₂) Q = B P₁ Q + B P₂ Q)
    (hsmulL : ∀ c P Q, B (c • P) Q = c * B P Q) (P D₁ D₂ : Polynomial ℝ) {αStar βStar : ℝ}
    (hD₁ : 0 < B D₁ D₁) (hdet : 0 < B D₁ D₁ * B D₂ D₂ - (B D₁ D₂) ^ 2)
    (hα : αStar =
      ((-B P D₁) * B D₂ D₂ - (-B P D₂) * B D₁ D₂) / (B D₁ D₁ * B D₂ D₂ - (B D₁ D₂) ^ 2))
    (hβ : αStar * βStar =
      (B D₁ D₁ * (-B P D₂) - B D₁ D₂ * (-B P D₁)) / (B D₁ D₁ * B D₂ D₂ - (B D₁ D₂) ^ 2))
    (α β : ℝ) :
    B (P + αStar • D₁ + (αStar * βStar) • D₂) (P + αStar • D₁ + (αStar * βStar) • D₂) ≤
      B (P + α • D₁ + (α * β) • D₂) (P + α • D₁ + (α * β) • D₂) := by
  have haddR : ∀ A C₁ C₂, B A (C₁ + C₂) = B A C₁ + B A C₂ :=
    fun A C₁ C₂ ↦ by rw [hsymm, haddL, hsymm C₁ A, hsymm C₂ A]
  have hsmulR : ∀ c A C, B A (c • C) = c * B A C := fun c A C ↦ by rw [hsymm, hsmulL, hsymm C A]
  have hexp : ∀ x y : ℝ, B (P + x • D₁ + y • D₂) (P + x • D₁ + y • D₂) =
      B P P - 2 * (-B P D₁) * x - 2 * (-B P D₂) * y +
        B D₁ D₁ * x ^ 2 + 2 * B D₁ D₂ * x * y + B D₂ D₂ * y ^ 2 :=
    fun x y ↦ by simp only [haddL, haddR, hsmulL, hsmulR, hsymm D₁ P, hsymm D₂ P, hsymm D₂ D₁]; ring
  rw [hexp αStar (αStar * βStar), hexp α (α * β)]
  exact quadratic_2d_global_min hD₁ hdet hα hβ α (α * β)

/-- Global optimality of a 1D Mann step $P + \alpha^* D$ under `vimResInner`. -/
theorem vimResInner_mann_step_min (P D : Polynomial ℝ) {αStar : ℝ}
    (hD : 0 < vimResInner D D) (hα : αStar = -vimResInner P D / vimResInner D D) (α : ℝ) :
    vimResInner (P + αStar • D) (P + αStar • D) ≤ vimResInner (P + α • D) (P + α • D) :=
  bilinear_1d_step_min vimResInner_symm vimResInner_add_left vimResInner_smul_left P D hD hα α

/-- Global optimality of a 2D Ishikawa step $P + \alpha^* D_1 + (\alpha^* \beta^*) D_2$ under
`vimResInner`. -/
theorem vimResInner_ishikawa_step_min (P D₁ D₂ : Polynomial ℝ) {αStar βStar : ℝ}
    (hD₁ : 0 < vimResInner D₁ D₁)
    (hdet : 0 < vimResInner D₁ D₁ * vimResInner D₂ D₂ - (vimResInner D₁ D₂) ^ 2)
    (hα : αStar =
      ((-vimResInner P D₁) * vimResInner D₂ D₂ - (-vimResInner P D₂) * vimResInner D₁ D₂) /
        (vimResInner D₁ D₁ * vimResInner D₂ D₂ - (vimResInner D₁ D₂) ^ 2))
    (hβ : αStar * βStar =
      (vimResInner D₁ D₁ * (-vimResInner P D₂) - vimResInner D₁ D₂ * (-vimResInner P D₁)) /
        (vimResInner D₁ D₁ * vimResInner D₂ D₂ - (vimResInner D₁ D₂) ^ 2)) (α β : ℝ) :
    vimResInner (P + αStar • D₁ + (αStar * βStar) • D₂)
        (P + αStar • D₁ + (αStar * βStar) • D₂) ≤
      vimResInner (P + α • D₁ + (α * β) • D₂) (P + α • D₁ + (α * β) • D₂) :=
  bilinear_2d_step_min vimResInner_symm vimResInner_add_left vimResInner_smul_left
    P D₁ D₂ hD₁ hdet hα hβ α β

/-- Global optimality of a 1D Mann step $Q + \alpha^* D$ under `bluesResInner`. -/
theorem bluesResInner_mann_step_min (Q D : Polynomial ℝ) {αStar : ℝ}
    (hD : 0 < bluesResInner D D) (hα : αStar = -bluesResInner Q D / bluesResInner D D) (α : ℝ) :
    bluesResInner (Q + αStar • D) (Q + αStar • D) ≤ bluesResInner (Q + α • D) (Q + α • D) :=
  bilinear_1d_step_min bluesResInner_symm bluesResInner_add_left bluesResInner_smul_left
    Q D hD hα α

/-- Global optimality of a 2D Ishikawa step $Q + \alpha^* D_1 + (\alpha^* \beta^*) D_2$ under
`bluesResInner`. -/
theorem bluesResInner_ishikawa_step_min (Q D₁ D₂ : Polynomial ℝ) {αStar βStar : ℝ}
    (hD₁ : 0 < bluesResInner D₁ D₁)
    (hdet : 0 < bluesResInner D₁ D₁ * bluesResInner D₂ D₂ - (bluesResInner D₁ D₂) ^ 2)
    (hα : αStar =
      ((-bluesResInner Q D₁) * bluesResInner D₂ D₂ - (-bluesResInner Q D₂) * bluesResInner D₁ D₂) /
        (bluesResInner D₁ D₁ * bluesResInner D₂ D₂ - (bluesResInner D₁ D₂) ^ 2))
    (hβ : αStar * βStar =
      (bluesResInner D₁ D₁ * (-bluesResInner Q D₂) - bluesResInner D₁ D₂ * (-bluesResInner Q D₁)) /
        (bluesResInner D₁ D₁ * bluesResInner D₂ D₂ - (bluesResInner D₁ D₂) ^ 2)) (α β : ℝ) :
    bluesResInner (Q + αStar • D₁ + (αStar * βStar) • D₂)
        (Q + αStar • D₁ + (αStar * βStar) • D₂) ≤
      bluesResInner (Q + α • D₁ + (α * β) • D₂) (Q + α • D₁ + (α * β) • D₂) :=
  bilinear_2d_step_min bluesResInner_symm bluesResInner_add_left bluesResInner_smul_left
    Q D₁ D₂ hD₁ hdet hα hβ α β

/-! ### 4. High-Precision Exponential Bounds -/

/-- High-precision enclosure $0.0183156388887 < \mathrm{e}^{-4} < 0.0183156388888$ proved via
degree-15 Taylor bounds at $1/2$ and eighth powers. -/
theorem exp_neg_four_bounds :
    (183156388887 / 10000000000000 : ℝ) < Real.exp (-4) ∧
      Real.exp (-4) < (183156388888 / 10000000000000 : ℝ) := by
  have hhalf_lo : (16487212707001281 / 10000000000000000 : ℝ) < Real.exp (1 / 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) 16
    norm_num [Finset.sum_range_succ, Nat.factorial] at hsum; linarith
  have hhalf_hi : Real.exp (1 / 2) < (16487212707001282 / 10000000000000000 : ℝ) := by
    have hb := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := 16)
      (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb; linarith
  have h4_eq : Real.exp 4 = (Real.exp (1 / 2)) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
  have h4_lo : (54598150033144 / 1000000000000 : ℝ) < Real.exp 4 := by
    rw [h4_eq]
    have hp := pow_lt_pow_left₀ hhalf_lo (by norm_num) (by norm_num : 8 ≠ 0)
    linarith [show (54598150033144 / 1000000000000 : ℝ) <
      (16487212707001281 / 10000000000000000 : ℝ) ^ 8 by norm_num]
  have h4_hi : Real.exp 4 < (54598150033145 / 1000000000000 : ℝ) := by
    rw [h4_eq]
    have hp := pow_lt_pow_left₀ hhalf_hi (Real.exp_pos (1 / 2)).le (by norm_num : 8 ≠ 0)
    linarith [show (16487212707001282 / 10000000000000000 : ℝ) ^ 8 <
      (54598150033145 / 1000000000000 : ℝ) by norm_num]
  rw [Real.exp_neg]
  exact ⟨(lt_inv_comm₀ (by norm_num) (Real.exp_pos 4)).mpr (by linarith),
    (inv_lt_comm₀ (Real.exp_pos 4) (by norm_num)).mpr (by linarith)⟩

private lemma mul_mem_Icc_bounds {x lo hi : ℝ} (hlo : lo ≤ x) (hhi : x ≤ hi) (c : ℝ) :
    min (c * lo) (c * hi) ≤ c * x ∧ c * x ≤ max (c * lo) (c * hi) := by
  rcases le_total 0 c with hc | hc
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hlo hc),
      (mul_le_mul_of_nonneg_left hhi hc).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hhi hc),
      (mul_le_mul_of_nonpos_left hlo hc).trans (le_max_left _ _)⟩

/-- Positivity of a quadratic expression $c_0 + c_1 \mathrm{e}^{-4} + c_2 \mathrm{e}^{-8}$ certified
by interval arithmetic on `exp_neg_four_bounds`. -/
theorem exp_neg_four_poly2_pos {c₀ c₁ c₂ : ℝ}
    (h : 0 < c₀ +
      min (c₁ * (183156388887 / 10000000000000)) (c₁ * (183156388888 / 10000000000000)) +
      min (c₂ * (183156388887 / 10000000000000) ^ 2)
        (c₂ * (183156388888 / 10000000000000) ^ 2)) :
    0 < c₀ + c₁ * Real.exp (-4) + c₂ * (Real.exp (-4)) ^ 2 := by
  rcases exp_neg_four_bounds with ⟨hlo, hhi⟩
  have h1 := (mul_mem_Icc_bounds hlo.le hhi.le c₁).1
  have h2 := (mul_mem_Icc_bounds
    (sq_le_sq' (by linarith) hlo.le) (sq_le_sq' (by linarith) hhi.le) c₂).1
  linarith

/-- Negativity of a quadratic expression $c_0 + c_1 \mathrm{e}^{-4} + c_2 \mathrm{e}^{-8}$ certified
by interval arithmetic on `exp_neg_four_bounds`. -/
theorem exp_neg_four_poly2_neg {c₀ c₁ c₂ : ℝ}
    (h : c₀ +
      max (c₁ * (183156388887 / 10000000000000)) (c₁ * (183156388888 / 10000000000000)) +
      max (c₂ * (183156388887 / 10000000000000) ^ 2)
        (c₂ * (183156388888 / 10000000000000) ^ 2) < 0) :
    c₀ + c₁ * Real.exp (-4) + c₂ * (Real.exp (-4)) ^ 2 < 0 := by
  rcases exp_neg_four_bounds with ⟨hlo, hhi⟩
  have h1 := (mul_mem_Icc_bounds hlo.le hhi.le c₁).2
  have h2 := (mul_mem_Icc_bounds
    (sq_le_sq' (by linarith) hlo.le) (sq_le_sq' (by linarith) hhi.le) c₂).2
  linarith

/-- Positivity of a cubic expression $c_0 + c_1 \mathrm{e}^{-4} + c_2 \mathrm{e}^{-8} +
c_3 \mathrm{e}^{-12}$ certified by interval arithmetic on `exp_neg_four_bounds`. -/
theorem exp_neg_four_poly3_pos {c₀ c₁ c₂ c₃ : ℝ}
    (h : 0 < c₀ +
      min (c₁ * (183156388887 / 10000000000000)) (c₁ * (183156388888 / 10000000000000)) +
      min (c₂ * (183156388887 / 10000000000000) ^ 2)
        (c₂ * (183156388888 / 10000000000000) ^ 2) +
      min (c₃ * (183156388887 / 10000000000000) ^ 3)
        (c₃ * (183156388888 / 10000000000000) ^ 3)) :
    0 < c₀ + c₁ * Real.exp (-4) + c₂ * (Real.exp (-4)) ^ 2 + c₃ * (Real.exp (-4)) ^ 3 := by
  rcases exp_neg_four_bounds with ⟨hlo, hhi⟩
  have h1 := (mul_mem_Icc_bounds hlo.le hhi.le c₁).1
  have h2 := (mul_mem_Icc_bounds
    (sq_le_sq' (by linarith) hlo.le) (sq_le_sq' (by linarith) hhi.le) c₂).1
  have h3 := (mul_mem_Icc_bounds
    (pow_le_pow_left₀ (by norm_num) hlo.le 3)
    (pow_le_pow_left₀ (Real.exp_pos _).le hhi.le 3) c₃).1
  linarith

/-- Negativity of a cubic expression $c_0 + c_1 \mathrm{e}^{-4} + c_2 \mathrm{e}^{-8} +
c_3 \mathrm{e}^{-12}$ certified by interval arithmetic on `exp_neg_four_bounds`. -/
theorem exp_neg_four_poly3_neg {c₀ c₁ c₂ c₃ : ℝ}
    (h : c₀ +
      max (c₁ * (183156388887 / 10000000000000)) (c₁ * (183156388888 / 10000000000000)) +
      max (c₂ * (183156388887 / 10000000000000) ^ 2)
        (c₂ * (183156388888 / 10000000000000) ^ 2) +
      max (c₃ * (183156388887 / 10000000000000) ^ 3)
        (c₃ * (183156388888 / 10000000000000) ^ 3) < 0) :
    c₀ + c₁ * Real.exp (-4) + c₂ * (Real.exp (-4)) ^ 2 + c₃ * (Real.exp (-4)) ^ 3 < 0 := by
  rcases exp_neg_four_bounds with ⟨hlo, hhi⟩
  have h1 := (mul_mem_Icc_bounds hlo.le hhi.le c₁).2
  have h2 := (mul_mem_Icc_bounds
    (sq_le_sq' (by linarith) hlo.le) (sq_le_sq' (by linarith) hhi.le) c₂).2
  have h3 := (mul_mem_Icc_bounds
    (pow_le_pow_left₀ (by norm_num) hlo.le 3)
    (pow_le_pow_left₀ (Real.exp_pos _).le hhi.le 3) c₃).2
  linarith

end Papers.arxiv_2207_08632
