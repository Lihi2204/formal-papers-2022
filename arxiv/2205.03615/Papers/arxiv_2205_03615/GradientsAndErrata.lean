module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Lu, Linglong Dai, "Near-Field Channel
   Estimation in Mixed LoS/NLoS Environments for Extremely Large-Scale MIMO Systems",
   arXiv:2205.03615 (v1), https://arxiv.org/abs/2205.03615, DOI:
   https://doi.org/10.1109/TCOMM.2023.3260242. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2205_03615.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Appendix A Gradients and Errata Counterexamples for Near-Field XL-MIMO Estimation

This module formalizes Appendix A of Yu Lu and Linglong Dai, *Near-Field Channel Estimation in
Mixed LoS/NLoS Environments for Extremely Large-Scale MIMO Systems* (`arXiv:2205.03615v1`,
Appendix A, Eqs. (`app1`)–(`app8`)), together with explicit counterexamples documenting the two
analytical discrepancies identified in `README.md#formalization-notes`:

1. **Matrix quadratic objective derivative**: proves the directional derivative of
   $G(\mathbf{H}) = \|\mathbf{Y} - \mathbf{W}\mathbf{H}\mathbf{P}\|_F^2$ along any
   differentiable matrix trajectory $t \mapsto \mathbf{H}(t)$, establishing equivalence between the
   trace formula
   $2\,\mathrm{Re}\,\mathrm{tr}(\mathbf{H}'^H\mathbf{W}^H(\mathbf{W}\mathbf{H}\mathbf{P} -
   \mathbf{Y})\mathbf{P}^H)$ and the columnwise sum in Eqs. (`app2`)–(`app4`).
2. **Elementwise LoS partial derivatives**: proves the derivatives of the spherical-wave kernel
   $\frac{1}{x}e^{-jkx}$ with respect to $r$, $\theta$, and $\varphi$ for both the paper's
   expanded squared distance and the exact geometric squared distance, restoring the wavenumber
   factor $k = 2\pi/\lambda$ omitted in Eqs. (`app6`)–(`app8`) and correcting the sign in
   Eq. (`app8`).
3. **Compiling counterexamples**: proves that $\sin(\varphi + \theta)$ in Eq. (13) differs from
   the exact geometric squared distance $\sin(\theta - \varphi)$ at $(r, \theta, \varphi, d_1, d_2)
   = (10, 0, \pi/6, 0, 1)$, and that Eq. (`app8`) has the wrong sign at $(k, r, \theta, \varphi,
   d_1, d_2) = (1, 10, 0, 0, 0, 1)$.
-/

namespace Papers.arxiv_2205_03615

open scoped Matrix ComplexConjugate Matrix.Norms.Frobenius

public section

/-! ## Matrix Quadratic Objective Derivative (Appendix A, Eqs. (`app1`)–(`app4`)) -/

private theorem frobenius_norm_sq_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    ‖A‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, Complex.normSq (A i j) := by
  have hnonneg : 0 ≤ ∑ i : Fin m, ∑ j : Fin n, ‖A i j‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  calc
    ‖A‖ ^ 2 = ((∑ i : Fin m, ∑ j : Fin n, ‖A i j‖ ^ 2) ^ (1 / 2 : ℝ)) ^ 2 := by
      rw [Matrix.frobenius_norm_def]
      congr 1
      norm_num
    _ = ((∑ i : Fin m, ∑ j : Fin n, ‖A i j‖ ^ 2) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
      rw [Real.rpow_two]
    _ = (∑ i : Fin m, ∑ j : Fin n, ‖A i j‖ ^ 2) ^ ((1 / 2 : ℝ) * 2) := by
      rw [← Real.rpow_mul hnonneg]
    _ = ∑ i : Fin m, ∑ j : Fin n, ‖A i j‖ ^ 2 := by norm_num
    _ = ∑ i : Fin m, ∑ j : Fin n, Complex.normSq (A i j) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.normSq_eq_norm_sq]

private theorem hasDerivAt_normSq_comp {z : ℝ → ℂ} {z' : ℂ} {t₀ : ℝ}
    (hz : HasDerivAt z z' t₀) :
    HasDerivAt (fun t => Complex.normSq (z t)) (2 * (star z' * z t₀).re) t₀ := by
  have hre : HasDerivAt (fun t => (z t).re) z'.re t₀ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ hz
  have him : HasDerivAt (fun t => (z t).im) z'.im t₀ :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t₀ hz
  have hsum : HasDerivAt (fun t => (z t).re ^ 2 + (z t).im ^ 2)
      (2 * (z t₀).re * z'.re + 2 * (z t₀).im * z'.im) t₀ := by
    refine ((hre.pow 2).add (him.pow 2)).congr_deriv ?_
    ring
  have hfn : (fun t => Complex.normSq (z t)) = (fun t => (z t).re ^ 2 + (z t).im ^ 2) := by
    ext t
    rw [Complex.normSq_apply]
    ring
  rw [hfn]
  refine hsum.congr_deriv ?_
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem col_left_mul_apply {NrRF N₁ M : ℕ}
    (B : Matrix (Fin NrRF) (Fin N₁) ℂ) (P : Matrix (Fin N₁) (Fin M) ℂ)
    (m : Fin M) (i : Fin NrRF) :
    ((Matrix.replicateCol (Fin 1) (P.col m))ᴴ * Bᴴ) 0 i = star ((B * P) i m) := by
  simp [Matrix.mul_apply, Matrix.col_apply, Matrix.conjTranspose_apply,
    star_sum, star_mul, mul_comm]

private theorem col_right_mul_sub_apply {NrRF N₁ M : ℕ}
    (C : Matrix (Fin NrRF) (Fin N₁) ℂ) (P : Matrix (Fin N₁) (Fin M) ℂ)
    (Y : Matrix (Fin NrRF) (Fin M) ℂ) (m : Fin M) (i : Fin NrRF) :
    (C * Matrix.replicateCol (Fin 1) (P.col m) - Matrix.replicateCol (Fin 1) (Y.col m)) i 0 =
      (C * P - Y) i m := by
  simp [Matrix.mul_apply, Matrix.sub_apply, Matrix.col_apply]

private theorem col_term_eq {NrRF N₁ N₂ M : ℕ}
    (Y : Matrix (Fin NrRF) (Fin M) ℂ) (W : Matrix (Fin NrRF) (Fin N₂) ℂ)
    (H H' : Matrix (Fin N₂) (Fin N₁) ℂ) (P : Matrix (Fin N₁) (Fin M) ℂ) (m : Fin M) :
    (((Matrix.replicateCol (Fin 1) (P.col m))ᴴ * H'ᴴ * Wᴴ *
        (W * H * Matrix.replicateCol (Fin 1) (P.col m) -
          Matrix.replicateCol (Fin 1) (Y.col m))) 0 0 +
      (((Matrix.replicateCol (Fin 1) (P.col m))ᴴ * Hᴴ * Wᴴ -
          (Matrix.replicateCol (Fin 1) (Y.col m))ᴴ) * W * H' *
        Matrix.replicateCol (Fin 1) (P.col m)) 0 0).re =
      2 * (∑ i : Fin NrRF, star ((W * H' * P) i m) * (W * H * P - Y) i m).re := by
  set pₘ : Matrix (Fin N₁) (Fin 1) ℂ := Matrix.replicateCol (Fin 1) (P.col m)
  set yₘ : Matrix (Fin NrRF) (Fin 1) ℂ := Matrix.replicateCol (Fin 1) (Y.col m)
  set z₁ : ℂ := (pₘᴴ * H'ᴴ * Wᴴ * (W * H * pₘ - yₘ)) 0 0
  set z₂ : ℂ := ((pₘᴴ * Hᴴ * Wᴴ - yₘᴴ) * W * H' * pₘ) 0 0
  have hz₁ : z₁ = ∑ i : Fin NrRF, star ((W * H' * P) i m) * (W * H * P - Y) i m := by
    have hmul : pₘᴴ * H'ᴴ * Wᴴ = pₘᴴ * (W * H')ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    dsimp only [z₁]
    rw [hmul, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [col_left_mul_apply (W * H') P m i, col_right_mul_sub_apply (W * H) P Y m i]
  have hz₂ : z₂ = star z₁ := by
    have hsub : pₘᴴ * Hᴴ * Wᴴ - yₘᴴ = (W * H * pₘ - yₘ)ᴴ := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.mul_assoc]
    have hright : (pₘᴴ * Hᴴ * Wᴴ - yₘᴴ) * W * H' * pₘ =
        (W * H * pₘ - yₘ)ᴴ * (W * H' * pₘ) := by
      rw [hsub]
      simp only [Matrix.mul_assoc]
    dsimp only [z₂]
    rw [hright, hz₁, Matrix.mul_apply, star_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ((W * H * pₘ - yₘ)ᴴ) 0 i = star ((W * H * P - Y) i m) := by
      rw [Matrix.conjTranspose_apply, col_right_mul_sub_apply (W * H) P Y m i]
    have h2 : (W * H' * pₘ) i 0 = (W * H' * P) i m := by
      simp [Matrix.mul_apply, pₘ, Matrix.col_apply]
    rw [h1, h2, star_mul, star_star, mul_comm]
  rw [hz₂, ← hz₁]
  simp only [Complex.add_re, Complex.star_def, Complex.conj_re]
  ring

/-- Equivalence between the trace gradient and the columnwise sum form in Appendix A, Eq. (`app2`).
-/
theorem losObjective_grad_trace_eq_colSum {NrRF N₁ N₂ M : ℕ}
    (Y : Matrix (Fin NrRF) (Fin M) ℂ) (W : Matrix (Fin NrRF) (Fin N₂) ℂ)
    (H H' : Matrix (Fin N₂) (Fin N₁) ℂ) (P : Matrix (Fin N₁) (Fin M) ℂ) :
    2 * Complex.re ((H'ᴴ * Wᴴ * (W * H * P - Y) * Pᴴ).trace) =
      ∑ m : Fin M,
        (((Matrix.replicateCol (Fin 1) (P.col m))ᴴ * H'ᴴ * Wᴴ *
            (W * H * Matrix.replicateCol (Fin 1) (P.col m) -
              Matrix.replicateCol (Fin 1) (Y.col m))) 0 0 +
          (((Matrix.replicateCol (Fin 1) (P.col m))ᴴ * Hᴴ * Wᴴ -
              (Matrix.replicateCol (Fin 1) (Y.col m))ᴴ) * W * H' *
            Matrix.replicateCol (Fin 1) (P.col m)) 0 0).re := by
  have htrace :
      (H'ᴴ * Wᴴ * (W * H * P - Y) * Pᴴ).trace =
        ∑ m : Fin M, ∑ i : Fin NrRF, star ((W * H' * P) i m) * (W * H * P - Y) i m := by
    calc
      (H'ᴴ * Wᴴ * (W * H * P - Y) * Pᴴ).trace
        = (Pᴴ * (H'ᴴ * Wᴴ * (W * H * P - Y))).trace := Matrix.trace_mul_comm _ _
      _ = ((W * H' * P)ᴴ * (W * H * P - Y)).trace := by
          congr 1
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = ∑ m : Fin M, ∑ i : Fin NrRF, star ((W * H' * P) i m) * (W * H * P - Y) i m := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Finset.sum_mul, star_sum, star_mul]
  rw [htrace, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [col_term_eq, Complex.re_sum]

private theorem hasDerivAt_double_sum {α β E : Type*} [Fintype α] [Fintype β]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : α → β → ℝ → E} {f' : α → β → E} {t₀ : ℝ}
    (h : ∀ a b, HasDerivAt (f a b) (f' a b) t₀) :
    HasDerivAt (fun t => ∑ a : α, ∑ b : β, f a b t) (∑ a : α, ∑ b : β, f' a b) t₀ := by
  have h1 : ∀ a : α, HasDerivAt (fun t => ∑ b : β, f a b t) (∑ b : β, f' a b) t₀ := by
    intro a
    convert HasDerivAt.sum (u := Finset.univ) fun b _ => h a b using 1
    ext t
    simp
  convert HasDerivAt.sum (u := Finset.univ) fun a _ => h1 a using 1
  ext t
  simp

/-- Derivative of the least-squares Frobenius objective
$G(\mathbf{H}(t)) = \|\mathbf{Y} - \mathbf{W}\mathbf{H}(t)\mathbf{P}\|_F^2$ along a
differentiable matrix curve $\mathbf{H}(t)$ (Appendix A, Eqs. (`app1`)–(`app4`)). -/
theorem hasDerivAt_losObjective {NrRF N₁ N₂ M : ℕ}
    (Y : Matrix (Fin NrRF) (Fin M) ℂ) (W : Matrix (Fin NrRF) (Fin N₂) ℂ)
    (H : ℝ → Matrix (Fin N₂) (Fin N₁) ℂ) (H' : Matrix (Fin N₂) (Fin N₁) ℂ)
    (P : Matrix (Fin N₁) (Fin M) ℂ) (t₀ : ℝ)
    (hH : ∀ n₂ n₁, HasDerivAt (fun t => H t n₂ n₁) (H' n₂ n₁) t₀) :
    HasDerivAt (fun t => losObjective Y W (H t) P)
      (2 * Complex.re ((H'ᴴ * Wᴴ * (W * H t₀ * P - Y) * Pᴴ).trace)) t₀ := by
  have hentry : ∀ (i : Fin NrRF) (m : Fin M),
      HasDerivAt (fun t => (W * H t * P - Y) i m) ((W * H' * P) i m) t₀ := by
    intro i m
    have hsum : HasDerivAt
        (fun t => ∑ n₂ : Fin N₂, ∑ n₁ : Fin N₁, W i n₂ * H t n₂ n₁ * P n₁ m)
        (∑ n₂ : Fin N₂, ∑ n₁ : Fin N₁, W i n₂ * H' n₂ n₁ * P n₁ m) t₀ :=
      hasDerivAt_double_sum fun n₂ n₁ => by
        simpa [mul_assoc] using ((hH n₂ n₁).const_mul (W i n₂)).mul_const (P n₁ m)
    have hfn : (fun t => (W * H t * P - Y) i m) =
        (fun t => (∑ n₂ : Fin N₂, ∑ n₁ : Fin N₁, W i n₂ * H t n₂ n₁ * P n₁ m) - Y i m) := by
      ext t
      simp only [Matrix.sub_apply, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hfn]
    refine (hsum.sub_const (Y i m)).congr_deriv ?_
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hobj : HasDerivAt
      (fun t => ∑ i : Fin NrRF, ∑ m : Fin M, Complex.normSq ((W * H t * P - Y) i m))
      (∑ i : Fin NrRF, ∑ m : Fin M, 2 * (star ((W * H' * P) i m) * (W * H t₀ * P - Y) i m).re)
      t₀ :=
    hasDerivAt_double_sum fun i m => hasDerivAt_normSq_comp (hentry i m)
  have hobjfn : (fun t => losObjective Y W (H t) P) =
      (fun t => ∑ i : Fin NrRF, ∑ m : Fin M, Complex.normSq ((W * H t * P - Y) i m)) := by
    ext t
    rw [losObjective_def, ← norm_neg, neg_sub, frobenius_norm_sq_eq]
  rw [hobjfn]
  refine hobj.congr_deriv ?_
  rw [losObjective_grad_trace_eq_colSum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [col_term_eq, Complex.re_sum, Finset.mul_sum]

/-- Columnwise sum form of the derivative of $G(\mathbf{H}(t))$ (Appendix A, Eq. (`app2`)). -/
theorem hasDerivAt_losObjective_colSum {NrRF N₁ N₂ M : ℕ}
    (Y : Matrix (Fin NrRF) (Fin M) ℂ) (W : Matrix (Fin NrRF) (Fin N₂) ℂ)
    (H : ℝ → Matrix (Fin N₂) (Fin N₁) ℂ) (H' : Matrix (Fin N₂) (Fin N₁) ℂ)
    (P : Matrix (Fin N₁) (Fin M) ℂ) (t₀ : ℝ)
    (hH : ∀ n₂ n₁, HasDerivAt (fun t => H t n₂ n₁) (H' n₂ n₁) t₀) :
    HasDerivAt (fun t => losObjective Y W (H t) P)
      (∑ m : Fin M,
        (((Matrix.replicateCol (Fin 1) (P.col m))ᴴ * H'ᴴ * Wᴴ *
            (W * H t₀ * Matrix.replicateCol (Fin 1) (P.col m) -
              Matrix.replicateCol (Fin 1) (Y.col m))) 0 0 +
          (((Matrix.replicateCol (Fin 1) (P.col m))ᴴ * (H t₀)ᴴ * Wᴴ -
              (Matrix.replicateCol (Fin 1) (Y.col m))ᴴ) * W * H' *
            Matrix.replicateCol (Fin 1) (P.col m)) 0 0).re) t₀ := by
  rw [← losObjective_grad_trace_eq_colSum]
  exact hasDerivAt_losObjective Y W H H' P t₀ hH

/-! ## LoS Kernel and Elementwise Partial Derivatives (Appendix A, Eqs. (`app6`)–(`app8`)) -/

/-- Spherical-wave propagation kernel $\frac{1}{x} e^{-j k x}$ with wavenumber $k = 2\pi/\lambda$
and distance $x$ (Section III-A, Eq. (12); Appendix A, line 914). -/
noncomputable def losKernel (k x : ℝ) : ℂ :=
  ((1 / x : ℝ) : ℂ) * Complex.exp (-Complex.I * ((k * x : ℝ) : ℂ))

theorem losKernel_def (k x : ℝ) :
    losKernel k x = ((1 / x : ℝ) : ℂ) * Complex.exp (-Complex.I * ((k * x : ℝ) : ℂ)) := by
  unfold losKernel; rfl

/-- Cubic-distance phase factor $\Gamma(k, x) = \frac{e^{-j k x}}{x^3}$ generalizing
Appendix A, line 938 from $k = 1$ to arbitrary wavenumber $k = 2\pi/\lambda$. -/
noncomputable def gammaFactor (k x : ℝ) : ℂ :=
  Complex.exp (-Complex.I * ((k * x : ℝ) : ℂ)) / ((x ^ 3 : ℝ) : ℂ)

theorem gammaFactor_def (k x : ℝ) :
    gammaFactor k x = Complex.exp (-Complex.I * ((k * x : ℝ) : ℂ)) / ((x ^ 3 : ℝ) : ℂ) := by
  unfold gammaFactor; rfl

private theorem hasDerivAt_ofReal_real {f : ℝ → ℝ} {f' t₀ : ℝ} (hf : HasDerivAt f f' t₀) :
    HasDerivAt (fun t => (f t : ℂ)) (f' : ℂ) t₀ :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t₀ hf

private theorem hasDerivAt_losKernel {k x₀ : ℝ} (hx₀ : x₀ ≠ 0) :
    HasDerivAt (losKernel k)
      (-(x₀ : ℂ) * (1 + Complex.I * ((k * x₀ : ℝ) : ℂ)) * gammaFactor k x₀) x₀ := by
  have hinv : HasDerivAt (fun x : ℝ => (1 / x : ℝ)) (-(x₀ ^ 2)⁻¹) x₀ := by
    have h1 : HasDerivAt (fun x : ℝ => x⁻¹) (-1 / x₀ ^ 2) x₀ := (hasDerivAt_id x₀).inv hx₀
    have hfn : (fun x : ℝ => (1 / x : ℝ)) = (fun x : ℝ => x⁻¹) := funext fun x => one_div x
    rw [hfn]
    refine h1.congr_deriv ?_
    ring
  have hamp : HasDerivAt (fun x : ℝ => ((1 / x : ℝ) : ℂ)) (((-(x₀ ^ 2)⁻¹ : ℝ) : ℂ)) x₀ :=
    hasDerivAt_ofReal_real hinv
  have harg : HasDerivAt (fun x : ℝ => -Complex.I * ((k * x : ℝ) : ℂ))
      (-Complex.I * (k : ℂ)) x₀ := by
    have hkx : HasDerivAt (fun x : ℝ => k * x) k x₀ := by
      simpa using (hasDerivAt_id x₀).const_mul k
    simpa using (hasDerivAt_ofReal_real hkx).const_mul (-Complex.I)
  have hexp : HasDerivAt (fun x : ℝ => Complex.exp (-Complex.I * ((k * x : ℝ) : ℂ)))
      (Complex.exp (-Complex.I * ((k * x₀ : ℝ) : ℂ)) * (-Complex.I * (k : ℂ))) x₀ :=
    harg.cexp
  have hprod := hamp.mul hexp
  have hx₀c : (x₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx₀
  have hfn : losKernel k =
      (fun x : ℝ => ((1 / x : ℝ) : ℂ) * Complex.exp (-Complex.I * ((k * x : ℝ) : ℂ))) :=
    funext fun x => losKernel_def k x
  rw [hfn]
  refine hprod.congr_deriv ?_
  rw [gammaFactor_def]
  push_cast
  field_simp [hx₀c]
  ring

/-- Chain rule for the spherical-wave kernel composed with $t \mapsto \sqrt{S(t)}$ at a point
$t_0$ where $S(t_0) > 0$. -/
theorem hasDerivAt_losKernel_sqrt {k : ℝ} {S : ℝ → ℝ} {S' t₀ : ℝ}
    (hS : HasDerivAt S S' t₀) (hSpos : 0 < S t₀) :
    HasDerivAt (fun t => losKernel k (Real.sqrt (S t)))
      ((-(S' / 2 : ℝ) : ℂ) * (1 + Complex.I * ((k * Real.sqrt (S t₀) : ℝ) : ℂ)) *
        gammaFactor k (Real.sqrt (S t₀))) t₀ := by
  have hSne : S t₀ ≠ 0 := ne_of_gt hSpos
  have hxpos : 0 < Real.sqrt (S t₀) := Real.sqrt_pos.mpr hSpos
  have hxne : Real.sqrt (S t₀) ≠ 0 := ne_of_gt hxpos
  have hsqrt : HasDerivAt (fun t => Real.sqrt (S t)) (S' / (2 * Real.sqrt (S t₀))) t₀ :=
    hS.sqrt hSne
  have hcomp : HasDerivAt (fun t => losKernel k (Real.sqrt (S t)))
      ((S' / (2 * Real.sqrt (S t₀))) •
        (-(Real.sqrt (S t₀) : ℂ) * (1 + Complex.I * ((k * Real.sqrt (S t₀) : ℝ) : ℂ)) *
          gammaFactor k (Real.sqrt (S t₀)))) t₀ :=
    HasDerivAt.scomp t₀ (hasDerivAt_losKernel hxne) hsqrt
  have hxc : (Real.sqrt (S t₀) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxne
  refine hcomp.congr_deriv ?_
  rw [Complex.real_smul]
  push_cast
  field_simp [hxc]

private theorem hasDerivAt_losDistanceSqExpanded_r (r θ φ d₁ d₂ : ℝ) :
    HasDerivAt (fun r' => losDistanceSqExpanded r' θ φ d₁ d₂)
      (-2 * (d₁ * Real.sin θ - d₂ * Real.sin (θ + φ) - r)) r := by
  have hr2 : HasDerivAt (fun r' : ℝ => r' ^ 2) (2 * r ^ 1) r := hasDerivAt_pow 2 r
  have h1 : HasDerivAt (fun r' : ℝ => r' * d₂ * Real.sin (φ + θ))
      (1 * d₂ * Real.sin (φ + θ)) r :=
    ((hasDerivAt_id r).mul_const d₂).mul_const (Real.sin (φ + θ))
  have h2 : HasDerivAt (fun r' : ℝ => r' * d₁ * Real.sin θ) (1 * d₁ * Real.sin θ) r :=
    ((hasDerivAt_id r).mul_const d₁).mul_const (Real.sin θ)
  have hlin : HasDerivAt
      (fun r' : ℝ => r' * d₂ * Real.sin (φ + θ) - r' * d₁ * Real.sin θ - d₁ * d₂ * Real.cos φ)
      (1 * d₂ * Real.sin (φ + θ) - 1 * d₁ * Real.sin θ) r :=
    (h1.sub h2).sub_const _
  have hfn : (fun r' => losDistanceSqExpanded r' θ φ d₁ d₂) =
      (fun r' => r' ^ 2 + d₁ ^ 2 + d₂ ^ 2 +
        2 * (r' * d₂ * Real.sin (φ + θ) - r' * d₁ * Real.sin θ - d₁ * d₂ * Real.cos φ)) :=
    funext fun r' => losDistanceSqExpanded_def r' θ φ d₁ d₂
  rw [hfn]
  refine (((hr2.add_const (d₁ ^ 2)).add_const (d₂ ^ 2)).add (hlin.const_mul 2)).congr_deriv ?_
  rw [add_comm φ θ]
  ring

private theorem hasDerivAt_losDistanceSqExpanded_theta (r θ φ d₁ d₂ : ℝ) :
    HasDerivAt (fun θ' => losDistanceSqExpanded r θ' φ d₁ d₂)
      (-2 * (r * (d₁ * Real.cos θ - d₂ * Real.cos (θ + φ)))) θ := by
  have h1 : HasDerivAt (fun θ' : ℝ => r * d₂ * Real.sin (φ + θ'))
      (r * d₂ * Real.cos (φ + θ)) θ := by
    have harg : HasDerivAt (fun θ' : ℝ => φ + θ') 1 θ := (hasDerivAt_id θ).const_add φ
    simpa using ((Real.hasDerivAt_sin (φ + θ)).scomp θ harg).const_mul (r * d₂)
  have h2 : HasDerivAt (fun θ' : ℝ => r * d₁ * Real.sin θ') (r * d₁ * Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).const_mul (r * d₁)
  have hlin : HasDerivAt
      (fun θ' : ℝ => r * d₂ * Real.sin (φ + θ') - r * d₁ * Real.sin θ' - d₁ * d₂ * Real.cos φ)
      (r * d₂ * Real.cos (φ + θ) - r * d₁ * Real.cos θ) θ :=
    (h1.sub h2).sub_const _
  have hfn : (fun θ' => losDistanceSqExpanded r θ' φ d₁ d₂) =
      (fun θ' => r ^ 2 + d₁ ^ 2 + d₂ ^ 2 +
        2 * (r * d₂ * Real.sin (φ + θ') - r * d₁ * Real.sin θ' - d₁ * d₂ * Real.cos φ)) :=
    funext fun θ' => losDistanceSqExpanded_def r θ' φ d₁ d₂
  rw [hfn]
  refine ((hlin.const_mul 2).const_add (r ^ 2 + d₁ ^ 2 + d₂ ^ 2)).congr_deriv ?_
  rw [add_comm φ θ]
  ring

private theorem hasDerivAt_losDistanceSqExpanded_phi (r θ φ d₁ d₂ : ℝ) :
    HasDerivAt (fun φ' => losDistanceSqExpanded r θ φ' d₁ d₂)
      (2 * (d₂ * (d₁ * Real.sin φ + r * Real.cos (θ + φ)))) φ := by
  have h1 : HasDerivAt (fun φ' : ℝ => r * d₂ * Real.sin (φ' + θ))
      (r * d₂ * Real.cos (φ + θ)) φ := by
    have harg : HasDerivAt (fun φ' : ℝ => φ' + θ) 1 φ := (hasDerivAt_id φ).add_const θ
    simpa using ((Real.hasDerivAt_sin (φ + θ)).scomp φ harg).const_mul (r * d₂)
  have h2 : HasDerivAt (fun φ' : ℝ => d₁ * d₂ * Real.cos φ')
      (d₁ * d₂ * (-Real.sin φ)) φ :=
    (Real.hasDerivAt_cos φ).const_mul (d₁ * d₂)
  have hlin : HasDerivAt
      (fun φ' : ℝ => r * d₂ * Real.sin (φ' + θ) - r * d₁ * Real.sin θ - d₁ * d₂ * Real.cos φ')
      (r * d₂ * Real.cos (φ + θ) - d₁ * d₂ * (-Real.sin φ)) φ :=
    (h1.sub_const _).sub h2
  have hfn : (fun φ' => losDistanceSqExpanded r θ φ' d₁ d₂) =
      (fun φ' => r ^ 2 + d₁ ^ 2 + d₂ ^ 2 +
        2 * (r * d₂ * Real.sin (φ' + θ) - r * d₁ * Real.sin θ - d₁ * d₂ * Real.cos φ')) :=
    funext fun φ' => losDistanceSqExpanded_def r θ φ' d₁ d₂
  rw [hfn]
  refine ((hlin.const_mul 2).const_add (r ^ 2 + d₁ ^ 2 + d₂ ^ 2)).congr_deriv ?_
  rw [add_comm φ θ]
  ring

/-- Partial derivative with respect to $r$ of the LoS kernel evaluated on the expanded squared
distance expression (Appendix A, Eq. (`app6`), generalized to wavenumber $k = 2\pi/\lambda$). -/
theorem hasDerivAt_losKernel_expanded_r {lam r θ φ d₁ d₂ : ℝ}
    (hpos : 0 < losDistanceSqExpanded r θ φ d₁ d₂) :
    let k := 2 * Real.pi / lam
    let x := Real.sqrt (losDistanceSqExpanded r θ φ d₁ d₂)
    HasDerivAt (fun r' => losKernel k (Real.sqrt (losDistanceSqExpanded r' θ φ d₁ d₂)))
      (((d₁ * Real.sin θ - d₂ * Real.sin (θ + φ) - r : ℝ) : ℂ) *
        (1 + Complex.I * ((k * x : ℝ) : ℂ)) * gammaFactor k x) r := by
  dsimp only
  refine (hasDerivAt_losKernel_sqrt (hasDerivAt_losDistanceSqExpanded_r r θ φ d₁ d₂) hpos
    ).congr_deriv ?_
  congr 2
  push_cast
  ring

/-- Partial derivative with respect to $\theta$ of the LoS kernel evaluated on the expanded
squared distance expression (Appendix A, Eq. (`app7`), generalized to $k = 2\pi/\lambda$). -/
theorem hasDerivAt_losKernel_expanded_theta {lam r θ φ d₁ d₂ : ℝ}
    (hpos : 0 < losDistanceSqExpanded r θ φ d₁ d₂) :
    let k := 2 * Real.pi / lam
    let x := Real.sqrt (losDistanceSqExpanded r θ φ d₁ d₂)
    HasDerivAt (fun θ' => losKernel k (Real.sqrt (losDistanceSqExpanded r θ' φ d₁ d₂)))
      (((r * (d₁ * Real.cos θ - d₂ * Real.cos (θ + φ)) : ℝ) : ℂ) *
        (1 + Complex.I * ((k * x : ℝ) : ℂ)) * gammaFactor k x) θ := by
  dsimp only
  refine (hasDerivAt_losKernel_sqrt (hasDerivAt_losDistanceSqExpanded_theta r θ φ d₁ d₂) hpos
    ).congr_deriv ?_
  congr 2
  push_cast
  ring

/-- Repaired partial derivative with respect to $\varphi$ of the LoS kernel evaluated on the
expanded squared distance expression (Appendix A, Eq. (`app8`), restoring $k = 2\pi/\lambda$ and
correcting the missing overall minus sign). -/
theorem hasDerivAt_losKernel_expanded_phi {lam r θ φ d₁ d₂ : ℝ}
    (hpos : 0 < losDistanceSqExpanded r θ φ d₁ d₂) :
    let k := 2 * Real.pi / lam
    let x := Real.sqrt (losDistanceSqExpanded r θ φ d₁ d₂)
    HasDerivAt (fun φ' => losKernel k (Real.sqrt (losDistanceSqExpanded r θ φ' d₁ d₂)))
      (((-d₂ * (d₁ * Real.sin φ + r * Real.cos (θ + φ)) : ℝ) : ℂ) *
        (1 + Complex.I * ((k * x : ℝ) : ℂ)) * gammaFactor k x) φ := by
  dsimp only
  refine (hasDerivAt_losKernel_sqrt (hasDerivAt_losDistanceSqExpanded_phi r θ φ d₁ d₂) hpos
    ).congr_deriv ?_
  congr 2
  push_cast
  ring

/-- Exact trigonometric expansion of the geometric squared distance
$(r\cos\theta - d_2\sin\varphi)^2 + (r\sin\theta + d_2\cos\varphi - d_1)^2$, showing that the
cross term involves $\sin(\theta - \varphi)$ rather than $\sin(\varphi + \theta)$. -/
theorem losDistanceSqGeom_eq (r θ φ d₁ d₂ : ℝ) :
    losDistanceSqGeom r θ φ d₁ d₂ =
      r ^ 2 + d₁ ^ 2 + d₂ ^ 2 +
        2 * (r * d₂ * Real.sin (θ - φ) - r * d₁ * Real.sin θ - d₁ * d₂ * Real.cos φ) := by
  rw [losDistanceSqGeom_def, Real.sin_sub]
  have hθ : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hφ : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  calc
    (r * Real.cos θ - d₂ * Real.sin φ) ^ 2 + (r * Real.sin θ + d₂ * Real.cos φ - d₁) ^ 2
      = r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) + d₂ ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) +
          d₁ ^ 2 +
          2 * (r * d₂ * (Real.sin θ * Real.cos φ - Real.cos θ * Real.sin φ) -
            r * d₁ * Real.sin θ - d₁ * d₂ * Real.cos φ) := by ring
    _ = r ^ 2 + d₁ ^ 2 + d₂ ^ 2 +
          2 * (r * d₂ * (Real.sin θ * Real.cos φ - Real.cos θ * Real.sin φ) -
            r * d₁ * Real.sin θ - d₁ * d₂ * Real.cos φ) := by rw [hθ, hφ]; ring

private theorem hasDerivAt_losDistanceSqGeom_r (r θ φ d₁ d₂ : ℝ) :
    HasDerivAt (fun r' => losDistanceSqGeom r' θ φ d₁ d₂)
      (-2 * (d₁ * Real.sin θ - d₂ * Real.sin (θ - φ) - r)) r := by
  have hr2 : HasDerivAt (fun r' : ℝ => r' ^ 2) (2 * r ^ 1) r := hasDerivAt_pow 2 r
  have h1 : HasDerivAt (fun r' : ℝ => r' * d₂ * Real.sin (θ - φ))
      (1 * d₂ * Real.sin (θ - φ)) r :=
    ((hasDerivAt_id r).mul_const d₂).mul_const (Real.sin (θ - φ))
  have h2 : HasDerivAt (fun r' : ℝ => r' * d₁ * Real.sin θ) (1 * d₁ * Real.sin θ) r :=
    ((hasDerivAt_id r).mul_const d₁).mul_const (Real.sin θ)
  have hlin : HasDerivAt
      (fun r' : ℝ => r' * d₂ * Real.sin (θ - φ) - r' * d₁ * Real.sin θ - d₁ * d₂ * Real.cos φ)
      (1 * d₂ * Real.sin (θ - φ) - 1 * d₁ * Real.sin θ) r :=
    (h1.sub h2).sub_const _
  have hfn : (fun r' => losDistanceSqGeom r' θ φ d₁ d₂) =
      (fun r' => r' ^ 2 + d₁ ^ 2 + d₂ ^ 2 +
        2 * (r' * d₂ * Real.sin (θ - φ) - r' * d₁ * Real.sin θ - d₁ * d₂ * Real.cos φ)) :=
    funext fun r' => losDistanceSqGeom_eq r' θ φ d₁ d₂
  rw [hfn]
  refine (((hr2.add_const (d₁ ^ 2)).add_const (d₂ ^ 2)).add (hlin.const_mul 2)).congr_deriv ?_
  ring

private theorem hasDerivAt_losDistanceSqGeom_theta (r θ φ d₁ d₂ : ℝ) :
    HasDerivAt (fun θ' => losDistanceSqGeom r θ' φ d₁ d₂)
      (-2 * (r * (d₁ * Real.cos θ - d₂ * Real.cos (θ - φ)))) θ := by
  have h1 : HasDerivAt (fun θ' : ℝ => r * d₂ * Real.sin (θ' - φ))
      (r * d₂ * Real.cos (θ - φ)) θ := by
    have harg : HasDerivAt (fun θ' : ℝ => θ' - φ) 1 θ := (hasDerivAt_id θ).sub_const φ
    simpa using ((Real.hasDerivAt_sin (θ - φ)).scomp θ harg).const_mul (r * d₂)
  have h2 : HasDerivAt (fun θ' : ℝ => r * d₁ * Real.sin θ') (r * d₁ * Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).const_mul (r * d₁)
  have hlin : HasDerivAt
      (fun θ' : ℝ => r * d₂ * Real.sin (θ' - φ) - r * d₁ * Real.sin θ' - d₁ * d₂ * Real.cos φ)
      (r * d₂ * Real.cos (θ - φ) - r * d₁ * Real.cos θ) θ :=
    (h1.sub h2).sub_const _
  have hfn : (fun θ' => losDistanceSqGeom r θ' φ d₁ d₂) =
      (fun θ' => r ^ 2 + d₁ ^ 2 + d₂ ^ 2 +
        2 * (r * d₂ * Real.sin (θ' - φ) - r * d₁ * Real.sin θ' - d₁ * d₂ * Real.cos φ)) :=
    funext fun θ' => losDistanceSqGeom_eq r θ' φ d₁ d₂
  rw [hfn]
  refine ((hlin.const_mul 2).const_add (r ^ 2 + d₁ ^ 2 + d₂ ^ 2)).congr_deriv ?_
  ring

private theorem hasDerivAt_losDistanceSqGeom_phi (r θ φ d₁ d₂ : ℝ) :
    HasDerivAt (fun φ' => losDistanceSqGeom r θ φ' d₁ d₂)
      (-2 * (d₂ * (r * Real.cos (θ - φ) - d₁ * Real.sin φ))) φ := by
  have h1 : HasDerivAt (fun φ' : ℝ => r * d₂ * Real.sin (θ - φ'))
      (r * d₂ * (Real.cos (θ - φ) * (-1))) φ := by
    have harg : HasDerivAt (fun φ' : ℝ => θ - φ') (-1) φ := (hasDerivAt_id φ).const_sub θ
    simpa using ((Real.hasDerivAt_sin (θ - φ)).scomp φ harg).const_mul (r * d₂)
  have h2 : HasDerivAt (fun φ' : ℝ => d₁ * d₂ * Real.cos φ')
      (d₁ * d₂ * (-Real.sin φ)) φ :=
    (Real.hasDerivAt_cos φ).const_mul (d₁ * d₂)
  have hlin : HasDerivAt
      (fun φ' : ℝ => r * d₂ * Real.sin (θ - φ') - r * d₁ * Real.sin θ - d₁ * d₂ * Real.cos φ')
      (r * d₂ * (Real.cos (θ - φ) * (-1)) - d₁ * d₂ * (-Real.sin φ)) φ :=
    (h1.sub_const _).sub h2
  have hfn : (fun φ' => losDistanceSqGeom r θ φ' d₁ d₂) =
      (fun φ' => r ^ 2 + d₁ ^ 2 + d₂ ^ 2 +
        2 * (r * d₂ * Real.sin (θ - φ') - r * d₁ * Real.sin θ - d₁ * d₂ * Real.cos φ')) :=
    funext fun φ' => losDistanceSqGeom_eq r θ φ' d₁ d₂
  rw [hfn]
  refine ((hlin.const_mul 2).const_add (r ^ 2 + d₁ ^ 2 + d₂ ^ 2)).congr_deriv ?_
  ring

/-- Exact partial derivative with respect to $r$ of the LoS kernel under the geometric squared
distance `losDistanceSqGeom`. -/
theorem hasDerivAt_losKernel_geom_r {lam r θ φ d₁ d₂ : ℝ}
    (hpos : 0 < losDistanceSqGeom r θ φ d₁ d₂) :
    let k := 2 * Real.pi / lam
    let x := Real.sqrt (losDistanceSqGeom r θ φ d₁ d₂)
    HasDerivAt (fun r' => losKernel k (Real.sqrt (losDistanceSqGeom r' θ φ d₁ d₂)))
      (((d₁ * Real.sin θ - d₂ * Real.sin (θ - φ) - r : ℝ) : ℂ) *
        (1 + Complex.I * ((k * x : ℝ) : ℂ)) * gammaFactor k x) r := by
  dsimp only
  refine (hasDerivAt_losKernel_sqrt (hasDerivAt_losDistanceSqGeom_r r θ φ d₁ d₂) hpos
    ).congr_deriv ?_
  congr 2
  push_cast
  ring

/-- Exact partial derivative with respect to $\theta$ of the LoS kernel under the geometric squared
distance `losDistanceSqGeom`. -/
theorem hasDerivAt_losKernel_geom_theta {lam r θ φ d₁ d₂ : ℝ}
    (hpos : 0 < losDistanceSqGeom r θ φ d₁ d₂) :
    let k := 2 * Real.pi / lam
    let x := Real.sqrt (losDistanceSqGeom r θ φ d₁ d₂)
    HasDerivAt (fun θ' => losKernel k (Real.sqrt (losDistanceSqGeom r θ' φ d₁ d₂)))
      (((r * (d₁ * Real.cos θ - d₂ * Real.cos (θ - φ)) : ℝ) : ℂ) *
        (1 + Complex.I * ((k * x : ℝ) : ℂ)) * gammaFactor k x) θ := by
  dsimp only
  refine (hasDerivAt_losKernel_sqrt (hasDerivAt_losDistanceSqGeom_theta r θ φ d₁ d₂) hpos
    ).congr_deriv ?_
  congr 2
  push_cast
  ring

/-- Exact partial derivative with respect to $\varphi$ of the LoS kernel under the geometric squared
distance `losDistanceSqGeom`. -/
theorem hasDerivAt_losKernel_geom_phi {lam r θ φ d₁ d₂ : ℝ}
    (hpos : 0 < losDistanceSqGeom r θ φ d₁ d₂) :
    let k := 2 * Real.pi / lam
    let x := Real.sqrt (losDistanceSqGeom r θ φ d₁ d₂)
    HasDerivAt (fun φ' => losKernel k (Real.sqrt (losDistanceSqGeom r θ φ' d₁ d₂)))
      (((d₂ * (r * Real.cos (θ - φ) - d₁ * Real.sin φ) : ℝ) : ℂ) *
        (1 + Complex.I * ((k * x : ℝ) : ℂ)) * gammaFactor k x) φ := by
  dsimp only
  refine (hasDerivAt_losKernel_sqrt (hasDerivAt_losDistanceSqGeom_phi r θ φ d₁ d₂) hpos
    ).congr_deriv ?_
  congr 2
  push_cast
  ring

private theorem losDistanceSqGeom_pos_of_losDistance_pos {N₁ N₂ : ℕ} {r θ φ d : ℝ}
    {n₂ : Fin N₂} {n₁ : Fin N₁} (hpos : 0 < losDistance N₁ N₂ r θ φ d n₂ n₁) :
    0 < losDistanceSqGeom r θ φ (((n₁ : ℝ) + 1) * d) (((n₂ : ℝ) + 1) * d) := by
  by_contra hle
  push Not at hle
  have hzero : losDistance N₁ N₂ r θ φ d n₂ n₁ = 0 := by
    rw [losDistance_def]
    exact Real.sqrt_eq_zero_of_nonpos hle
  linarith

/-- Exact partial derivative of the $(n_2, n_1)$-th entry of `losChannelMatrix` with respect to
$r$. -/
theorem hasDerivAt_losChannelMatrix_r {N₁ N₂ : ℕ} {r θ φ d lam : ℝ}
    (n₂ : Fin N₂) (n₁ : Fin N₁) (hpos : 0 < losDistance N₁ N₂ r θ φ d n₂ n₁) :
    let d₁ := ((n₁ : ℝ) + 1) * d
    let d₂ := ((n₂ : ℝ) + 1) * d
    let k := 2 * Real.pi / lam
    let x := losDistance N₁ N₂ r θ φ d n₂ n₁
    HasDerivAt (fun r' => losChannelMatrix N₁ N₂ r' θ φ d lam n₂ n₁)
      (((d₁ * Real.sin θ - d₂ * Real.sin (θ - φ) - r : ℝ) : ℂ) *
        (1 + Complex.I * ((k * x : ℝ) : ℂ)) * gammaFactor k x) r := by
  dsimp only
  have hfn : (fun r' => losChannelMatrix N₁ N₂ r' θ φ d lam n₂ n₁) =
      (fun r' => losKernel (2 * Real.pi / lam)
        (Real.sqrt (losDistanceSqGeom r' θ φ (((n₁ : ℝ) + 1) * d) (((n₂ : ℝ) + 1) * d)))) := by
    ext r'
    simp only [losChannelMatrix_apply, losDistance_def, losKernel_def]
  rw [hfn, losDistance_def]
  exact hasDerivAt_losKernel_geom_r (lam := lam) (losDistanceSqGeom_pos_of_losDistance_pos hpos)

/-- Exact partial derivative of the $(n_2, n_1)$-th entry of `losChannelMatrix` with respect to
$\theta$. -/
theorem hasDerivAt_losChannelMatrix_theta {N₁ N₂ : ℕ} {r θ φ d lam : ℝ}
    (n₂ : Fin N₂) (n₁ : Fin N₁) (hpos : 0 < losDistance N₁ N₂ r θ φ d n₂ n₁) :
    let d₁ := ((n₁ : ℝ) + 1) * d
    let d₂ := ((n₂ : ℝ) + 1) * d
    let k := 2 * Real.pi / lam
    let x := losDistance N₁ N₂ r θ φ d n₂ n₁
    HasDerivAt (fun θ' => losChannelMatrix N₁ N₂ r θ' φ d lam n₂ n₁)
      (((r * (d₁ * Real.cos θ - d₂ * Real.cos (θ - φ)) : ℝ) : ℂ) *
        (1 + Complex.I * ((k * x : ℝ) : ℂ)) * gammaFactor k x) θ := by
  dsimp only
  have hfn : (fun θ' => losChannelMatrix N₁ N₂ r θ' φ d lam n₂ n₁) =
      (fun θ' => losKernel (2 * Real.pi / lam)
        (Real.sqrt (losDistanceSqGeom r θ' φ (((n₁ : ℝ) + 1) * d) (((n₂ : ℝ) + 1) * d)))) := by
    ext θ'
    simp only [losChannelMatrix_apply, losDistance_def, losKernel_def]
  rw [hfn, losDistance_def]
  exact hasDerivAt_losKernel_geom_theta (lam := lam) (losDistanceSqGeom_pos_of_losDistance_pos hpos)

/-- Exact partial derivative of the $(n_2, n_1)$-th entry of `losChannelMatrix` with respect to
$\varphi$. -/
theorem hasDerivAt_losChannelMatrix_phi {N₁ N₂ : ℕ} {r θ φ d lam : ℝ}
    (n₂ : Fin N₂) (n₁ : Fin N₁) (hpos : 0 < losDistance N₁ N₂ r θ φ d n₂ n₁) :
    let d₁ := ((n₁ : ℝ) + 1) * d
    let d₂ := ((n₂ : ℝ) + 1) * d
    let k := 2 * Real.pi / lam
    let x := losDistance N₁ N₂ r θ φ d n₂ n₁
    HasDerivAt (fun φ' => losChannelMatrix N₁ N₂ r θ φ' d lam n₂ n₁)
      (((d₂ * (r * Real.cos (θ - φ) - d₁ * Real.sin φ) : ℝ) : ℂ) *
        (1 + Complex.I * ((k * x : ℝ) : ℂ)) * gammaFactor k x) φ := by
  dsimp only
  have hfn : (fun φ' => losChannelMatrix N₁ N₂ r θ φ' d lam n₂ n₁) =
      (fun φ' => losKernel (2 * Real.pi / lam)
        (Real.sqrt (losDistanceSqGeom r θ φ' (((n₁ : ℝ) + 1) * d) (((n₂ : ℝ) + 1) * d)))) := by
    ext φ'
    simp only [losChannelMatrix_apply, losDistance_def, losKernel_def]
  rw [hfn, losDistance_def]
  exact hasDerivAt_losKernel_geom_phi (lam := lam) (losDistanceSqGeom_pos_of_losDistance_pos hpos)

/-! ## Compiling Errata Counterexamples (`README.md#formalization-notes`) -/

/-- Counterexample to the second equality in Section III-A, Eq. (13) (line 264): at
$(r, \theta, \varphi, d_1, d_2) = (10, 0, \pi/6, 0, 1)$, the exact geometric squared distance is
$91$ whereas the manuscript's expanded expression with $\sin(\varphi + \theta)$ evaluates to
$111$. -/
theorem erratum1_eq13_counterexample :
    losDistanceSqGeom 10 0 (Real.pi / 6) 0 1 = 91 ∧
      losDistanceSqExpanded 10 0 (Real.pi / 6) 0 1 = 111 ∧
      losDistanceSqGeom 10 0 (Real.pi / 6) 0 1 ≠
        losDistanceSqExpanded 10 0 (Real.pi / 6) 0 1 := by
  have hgeom : losDistanceSqGeom 10 0 (Real.pi / 6) 0 1 = 91 := by
    rw [losDistanceSqGeom_eq]
    have hsin : Real.sin (0 - Real.pi / 6) = -(1 / 2 : ℝ) := by
      rw [zero_sub, Real.sin_neg, Real.sin_pi_div_six]
    rw [hsin]
    norm_num
  have hexp : losDistanceSqExpanded 10 0 (Real.pi / 6) 0 1 = 111 := by
    rw [losDistanceSqExpanded_def, add_zero, Real.sin_pi_div_six]
    norm_num
  refine ⟨hgeom, hexp, ?_⟩
  rw [hgeom, hexp]
  norm_num

/-- Counterexample to the sign in Appendix A, Eq. (`app8`) (line 934): at $k = 1$
($\lambda = 2\pi$), $r = 10$, $d_1 = 0$, $d_2 = 1$, $\theta = 0$, $\varphi = 0$, the true
derivative of $\varphi \mapsto \mathrm{losKernel}(1, \sqrt{\mathrm{losDistanceSqExpanded}(10, 0,
\varphi, 0, 1)})$ at $\varphi = 0$ is $-10 (1 + i\sqrt{101}) \Gamma(1, \sqrt{101})$, whereas
Eq. (`app8`) evaluates to its negative $+10 (1 + i\sqrt{101}) \Gamma(1, \sqrt{101})$. -/
theorem erratum2_app8_counterexample :
    let x := Real.sqrt (losDistanceSqExpanded 10 0 0 0 1)
    let trueDeriv : ℂ :=
      (-10 : ℂ) * (1 + Complex.I * ((x : ℝ) : ℂ)) * gammaFactor 1 x
    let paperFormula : ℂ :=
      Complex.I * (1 : ℂ) * (((0 : ℝ) * Real.sin 0 + 10 * Real.cos (0 + 0) : ℝ) : ℂ) *
        ((x : ℂ) - Complex.I) * gammaFactor 1 x
    HasDerivAt (fun φ => losKernel 1 (Real.sqrt (losDistanceSqExpanded 10 0 φ 0 1))) trueDeriv 0 ∧
      paperFormula = -trueDeriv ∧
      trueDeriv ≠ paperFormula := by
  dsimp only
  have hsq : losDistanceSqExpanded 10 0 0 0 1 = 101 := by
    rw [losDistanceSqExpanded_def]
    norm_num
  have hpos : 0 < losDistanceSqExpanded 10 0 0 0 1 := by
    rw [hsq]
    norm_num
  have hderiv : HasDerivAt (fun φ => losKernel 1 (Real.sqrt (losDistanceSqExpanded 10 0 φ 0 1)))
      ((-10 : ℂ) * (1 + Complex.I * ((Real.sqrt (losDistanceSqExpanded 10 0 0 0 1) : ℝ) : ℂ)) *
        gammaFactor 1 (Real.sqrt (losDistanceSqExpanded 10 0 0 0 1))) 0 := by
    have hk : 2 * Real.pi / (2 * Real.pi) = 1 :=
      div_self (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    have hraw := hasDerivAt_losKernel_expanded_phi (lam := 2 * Real.pi) hpos
    rw [hk] at hraw
    refine hraw.congr_deriv ?_
    rw [hsq]
    norm_num
  have hpaper :
      Complex.I * (1 : ℂ) * (((0 : ℝ) * Real.sin 0 + 10 * Real.cos (0 + 0) : ℝ) : ℂ) *
          (((Real.sqrt (losDistanceSqExpanded 10 0 0 0 1) : ℝ) : ℂ) - Complex.I) *
          gammaFactor 1 (Real.sqrt (losDistanceSqExpanded 10 0 0 0 1)) =
        -((-10 : ℂ) * (1 + Complex.I * ((Real.sqrt (losDistanceSqExpanded 10 0 0 0 1) : ℝ) : ℂ)) *
          gammaFactor 1 (Real.sqrt (losDistanceSqExpanded 10 0 0 0 1))) := by
    simp only [Real.sin_zero, Real.cos_zero, zero_mul, zero_add, mul_one, Complex.ofReal_ofNat]
    calc
      Complex.I * 10 * (((Real.sqrt (losDistanceSqExpanded 10 0 0 0 1) : ℝ) : ℂ) - Complex.I) *
          gammaFactor 1 (Real.sqrt (losDistanceSqExpanded 10 0 0 0 1))
        = (10 : ℂ) *
            (Complex.I * ((Real.sqrt (losDistanceSqExpanded 10 0 0 0 1) : ℝ) : ℂ) -
              Complex.I ^ 2) *
            gammaFactor 1 (Real.sqrt (losDistanceSqExpanded 10 0 0 0 1)) := by ring
      _ = (10 : ℂ) * (1 + Complex.I * ((Real.sqrt (losDistanceSqExpanded 10 0 0 0 1) : ℝ) : ℂ)) *
            gammaFactor 1 (Real.sqrt (losDistanceSqExpanded 10 0 0 0 1)) := by
          rw [Complex.I_sq]
          ring
      _ = -((-10 : ℂ) *
            (1 + Complex.I * ((Real.sqrt (losDistanceSqExpanded 10 0 0 0 1) : ℝ) : ℂ)) *
            gammaFactor 1 (Real.sqrt (losDistanceSqExpanded 10 0 0 0 1))) := by ring
  refine ⟨hderiv, hpaper, ?_⟩
  rw [hpaper, hsq]
  intro heq
  have hzero : (-10 : ℂ) * (1 + Complex.I * ((Real.sqrt 101 : ℝ) : ℂ)) *
      gammaFactor 1 (Real.sqrt 101) = 0 := by
    linear_combination (1 / 2 : ℂ) * heq
  have h1 : (-10 : ℂ) ≠ 0 := by norm_num
  have h2 : (1 + Complex.I * ((Real.sqrt 101 : ℝ) : ℂ)) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
  have h3 : gammaFactor 1 (Real.sqrt 101) ≠ 0 := by
    rw [gammaFactor_def]
    refine div_ne_zero (Complex.exp_ne_zero _) ?_
    exact Complex.ofReal_ne_zero.mpr (pow_ne_zero 3 (Real.sqrt_ne_zero'.mpr (by norm_num)))
  exact mul_ne_zero (mul_ne_zero h1 h2) h3 hzero

end

end Papers.arxiv_2205_03615
