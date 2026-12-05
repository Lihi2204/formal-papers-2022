module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li-Chang Hung, "Generalization of
   Completely Monotone Conjecture for Tsallis entropy", arXiv:2212.09269v1,
   https://arxiv.org/abs/2212.09269. Original paper Copyright (c) 2022 Li-Chang Hung, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_09269.Basic
public import TauCeti.RingTheory.Polynomial.Hermite.Real

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian

/-!
# Hermite Derivative Formula and PDE Evolution for Spatial Derivatives

Section 2 analytic preliminaries for Li-Chang Hung, *"Generalization of Completely Monotone
Conjecture for Tsallis entropy"* (`arXiv:2212.09269v1`): exact Hermite polynomial representation
`iteratedDeriv_heatKernel_half` for higher spatial derivatives of `K_{t/2}`, pointwise heat PDE
evolution `hasDerivAt_iteratedDeriv_heatKernel_half` and `hasDerivAt_iteratedDeriv_heatSolution`,
and polynomial-times-Gaussian tail bounds used in Cheng–Geng derivative estimates.

## Main declarations

* `heatKernel_half_eq`, `abs_eval_poly_le`, `one_add_abs_pow_mul_exp_neg_le`
* `iteratedDeriv_heatKernel_half`, `hasDerivAt_iteratedDeriv_heatKernel_half`,
  `hasDerivAt_iteratedDeriv_heatSolution`

## Source correspondence (`arXiv:2212.09269v1`)

* Section 2 (`main.tex:450-564`): spatial derivative and time-differentiation infrastructure
  supporting Lemma 2.1 and Theorem 2.2 (and higher-order differentiation under the integral sign).

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2212_09269

open Filter MeasureTheory Polynomial Real Set
open scoped Topology

noncomputable section

section HermiteKernel

private lemma derivative_hermite_succ (n : ℕ) :
    Polynomial.derivative (Polynomial.hermite (n + 1)) =
      Polynomial.C ((n + 1 : ℕ) : ℤ) * Polynomial.hermite n := by
  induction n with
  | zero => simp [Polynomial.hermite_succ]
  | succ n ih =>
    rw [Polynomial.hermite_succ (n + 1), map_sub, Polynomial.derivative_mul,
      Polynomial.derivative_X, one_mul, ih, Polynomial.derivative_C_mul]
    have hsucc : Polynomial.C ((n + 1 : ℕ) : ℤ) *
        (Polynomial.X * Polynomial.hermite n - Polynomial.derivative (Polynomial.hermite n)) =
        Polynomial.C ((n + 1 : ℕ) : ℤ) * Polynomial.hermite (n + 1) := by
      rw [Polynomial.hermite_succ n]
    have hcast : Polynomial.C ((n + 2 : ℕ) : ℤ) =
        Polynomial.C ((n + 1 : ℕ) : ℤ) + Polynomial.C (1 : ℤ) := by
      rw [← map_add]; congr 1
    calc Polynomial.hermite (n + 1) +
          Polynomial.X * (Polynomial.C ((n + 1 : ℕ) : ℤ) * Polynomial.hermite n) -
          Polynomial.C ((n + 1 : ℕ) : ℤ) * Polynomial.derivative (Polynomial.hermite n)
        = Polynomial.hermite (n + 1) +
            Polynomial.C ((n + 1 : ℕ) : ℤ) *
              (Polynomial.X * Polynomial.hermite n -
                Polynomial.derivative (Polynomial.hermite n)) := by ring
      _ = Polynomial.hermite (n + 1) +
            Polynomial.C ((n + 1 : ℕ) : ℤ) * Polynomial.hermite (n + 1) := by rw [hsucc]
      _ = Polynomial.C ((n + 2 : ℕ) : ℤ) * Polynomial.hermite (n + 1) := by
          rw [hcast, map_one]; ring

private lemma eval_derivative_hermiteℝ (m : ℕ) (w : ℝ) :
    (Polynomial.derivative (TauCeti.hermiteℝ m)).eval w =
      Polynomial.aeval w (Polynomial.derivative (Polynomial.hermite m)) := by
  let p : ℝ[X] := (Polynomial.hermite m).map (Int.castRingHom ℝ)
  have haeval : ∀ (q : ℤ[X]) (s : ℝ),
      Polynomial.aeval s q = (q.map (Int.castRingHom ℝ)).eval s := fun q s ↦ by
    rw [Polynomial.aeval_def, Polynomial.eval_map]; rfl
  have hp_eq : (fun s : ℝ ↦ (TauCeti.hermiteℝ m).eval s) = fun s : ℝ ↦ p.eval s := by
    funext s
    rw [TauCeti.eval_hermiteℝ, haeval]
  have hd1 : HasDerivAt (fun s : ℝ ↦ (TauCeti.hermiteℝ m).eval s)
      ((Polynomial.derivative (TauCeti.hermiteℝ m)).eval w) w :=
    (TauCeti.hermiteℝ m).hasDerivAt w
  have hd2 : HasDerivAt (fun s : ℝ ↦ p.eval s)
      (Polynomial.aeval w (Polynomial.derivative (Polynomial.hermite m))) w := by
    have h := p.hasDerivAt w
    simpa only [p, Polynomial.derivative_map, ← haeval] using h
  rw [hp_eq] at hd1
  exact hd1.unique hd2

private lemma hermiteℝ_add_two_eq (m : ℕ) (w : ℝ) :
    (TauCeti.hermiteℝ (m + 2)).eval w =
      -((m + 1 - w ^ 2) * (TauCeti.hermiteℝ m).eval w +
        w * (Polynomial.derivative (TauCeti.hermiteℝ m)).eval w) := by
  rw [TauCeti.eval_hermiteℝ, TauCeti.eval_hermiteℝ, eval_derivative_hermiteℝ]
  have h1 : Polynomial.hermite (m + 2) =
      Polynomial.X * Polynomial.hermite (m + 1) -
        Polynomial.C ((m + 1 : ℕ) : ℤ) * Polynomial.hermite m := by
    rw [Polynomial.hermite_succ (m + 1), derivative_hermite_succ m]
  rw [h1, map_sub, map_mul, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, eq_intCast,
    Int.cast_natCast, Nat.cast_add, Nat.cast_one, Polynomial.hermite_succ, map_sub, map_mul,
    Polynomial.aeval_X]
  ring

/-- Explicit scalar formula for the 1D heat kernel `TauCeti.heatKernel (t / 2)` when `t > 0`. -/
theorem heatKernel_half_eq {t : ℝ} (ht : 0 < t) (z : ℝ) :
    TauCeti.heatKernel (t / 2) z =
      (2 * π * t) ^ (-(1 : ℝ) / 2) * Real.exp (-((z / √t) ^ 2 / 2)) := by
  rw [← InformationTheory.isotropicGaussianPDF_of_pos ht,
    InformationTheory.isotropicGaussianPDF_apply ht, Module.finrank_self, Nat.cast_one]
  congr 2
  rw [Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt ht.le]
  field_simp [ht.ne']

/-- Exact Hermite polynomial representation of the `m`-th spatial derivative of `K_{t/2}`. -/
theorem iteratedDeriv_heatKernel_half (m : ℕ) {t : ℝ} (ht : 0 < t) (z : ℝ) :
    iteratedDeriv m (TauCeti.heatKernel (t / 2)) z =
      (-1 : ℝ) ^ m * (√t)⁻¹ ^ m * (TauCeti.hermiteℝ m).eval (z / √t) *
        TauCeti.heatKernel (t / 2) z := by
  have hfun : TauCeti.heatKernel (t / 2) =
      fun y : ℝ ↦ (2 * π * t) ^ (-(1 : ℝ) / 2) *
        (fun w : ℝ ↦ Real.exp (-(w ^ 2 / 2))) ((√t)⁻¹ * y) := by
    funext y
    rw [heatKernel_half_eq ht y, inv_mul_eq_div]
  conv_lhs =>
    rw [hfun]
    rw [iteratedDeriv_const_mul_field]
  have hg_cd : ContDiff ℝ m (fun w : ℝ ↦ Real.exp (-(w ^ 2 / 2))) :=
    Real.contDiff_exp.comp (((contDiff_id.pow 2).div_const 2).neg)
  rw [iteratedDeriv_comp_const_mul hg_cd (√t)⁻¹]
  simp only [iteratedDeriv_eq_iterate, Polynomial.deriv_gaussian_eq_hermite_mul_gaussian,
    inv_mul_eq_div]
  rw [← TauCeti.eval_hermiteℝ m (z / √t)]
  conv_rhs => rw [heatKernel_half_eq ht z]
  ring

/-- Pointwise heat-equation evolution `∂ₜ(∂ₓᵐ K_{t/2}) = (1/2) ∂ₓᵐ⁺² K_{t/2}` for `t > 0`. -/
theorem hasDerivAt_iteratedDeriv_heatKernel_half (m : ℕ) {t : ℝ} (ht : 0 < t) (z : ℝ) :
    HasDerivAt (fun s : ℝ ↦ iteratedDeriv m (TauCeti.heatKernel (s / 2)) z)
      ((1 / 2 : ℝ) * iteratedDeriv (m + 2) (TauCeti.heatKernel (t / 2)) z) t := by
  let c : ℝ := (-1 : ℝ) ^ m * (2 * π) ^ (-(1 : ℝ) / 2)
  let F : ℝ → ℝ := fun s ↦
    c * s ^ (m + 1) * (TauCeti.hermiteℝ m).eval (z * s) * Real.exp (-((z * s) ^ 2 / 2))
  have hF_eq : ∀ s > 0,
      iteratedDeriv m (TauCeti.heatKernel (s / 2)) z = F (s ^ (-(1 : ℝ) / 2)) := by
    intro s hs
    have h2pi : (2 * π * s) ^ (-(1 : ℝ) / 2) =
        (2 * π) ^ (-(1 : ℝ) / 2) * s ^ (-(1 : ℝ) / 2) :=
      Real.mul_rpow (by positivity) hs.le
    have hinv : (√s)⁻¹ = s ^ (-(1 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hs.le]; ring_nf
    rw [iteratedDeriv_heatKernel_half m hs z, heatKernel_half_eq hs z, h2pi,
      show z / √s = z * (√s)⁻¹ from div_eq_mul_inv z (√s), hinv]
    dsimp only [F, c]
    rw [pow_succ]
    ring
  let s₀ : ℝ := t ^ (-(1 : ℝ) / 2)
  have hs₀_deriv : HasDerivAt (fun τ : ℝ ↦ τ ^ (-(1 : ℝ) / 2))
      (-(1 / 2 : ℝ) * t ^ (-(1 : ℝ) / 2 - 1)) t :=
    (hasDerivAt_rpow_const (p := -(1 : ℝ) / 2) (Or.inl ht.ne')).congr_deriv (by ring)
  have hF_deriv : HasDerivAt F
      (c * (m + 1 : ℕ) * s₀ ^ m * (TauCeti.hermiteℝ m).eval (z * s₀) *
          Real.exp (-((z * s₀) ^ 2 / 2)) +
        c * s₀ ^ (m + 1) * (z * (Polynomial.derivative (TauCeti.hermiteℝ m)).eval (z * s₀)) *
          Real.exp (-((z * s₀) ^ 2 / 2)) +
        c * s₀ ^ (m + 1) * (TauCeti.hermiteℝ m).eval (z * s₀) *
          ((-(z ^ 2 * s₀)) * Real.exp (-((z * s₀) ^ 2 / 2)))) s₀ := by
    have hpow : HasDerivAt (fun s : ℝ ↦ c * s ^ (m + 1)) (c * (m + 1 : ℕ) * s₀ ^ m) s₀ := by
      simpa [mul_assoc] using ((hasDerivAt_pow (m + 1) s₀).const_mul c)
    have hpoly : HasDerivAt (fun s : ℝ ↦ (TauCeti.hermiteℝ m).eval (z * s))
        (z * (Polynomial.derivative (TauCeti.hermiteℝ m)).eval (z * s₀)) s₀ := by
      have hp := (TauCeti.hermiteℝ m).hasDerivAt (z * s₀)
      have hz := ((hasDerivAt_id' s₀).const_mul z).congr_deriv (by ring)
      exact (hp.comp s₀ hz).congr_deriv (by ring)
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-((z * s) ^ 2 / 2)))
        ((-(z ^ 2 * s₀)) * Real.exp (-((z * s₀) ^ 2 / 2))) s₀ := by
      have harg : HasDerivAt (fun s : ℝ ↦ -((z * s) ^ 2 / 2)) (-(z ^ 2 * s₀)) s₀ := by
        have hzs := (hasDerivAt_id' s₀).const_mul z
        have hsq := hzs.pow 2
        exact ((hsq.div_const 2).neg).congr_deriv (by ring)
      exact harg.exp.congr_deriv (by ring)
    have hprod := (hpow.mul hpoly).mul hexp
    exact hprod.congr_deriv (by dsimp only [Pi.mul_apply]; ring)
  have hcomp := (hF_deriv.comp t hs₀_deriv).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ hF_eq s hs)
  have ht32 : t ^ (-(1 : ℝ) / 2 - 1) = s₀ ^ 3 := by
    dsimp only [s₀]
    rw [← Real.rpow_natCast (t ^ (-(1 : ℝ) / 2)) 3, ← Real.rpow_mul ht.le]
    congr 1; norm_num
  have htarget : (1 / 2 : ℝ) * iteratedDeriv (m + 2) (TauCeti.heatKernel (t / 2)) z =
      (c * (m + 1 : ℕ) * s₀ ^ m * (TauCeti.hermiteℝ m).eval (z * s₀) *
          Real.exp (-((z * s₀) ^ 2 / 2)) +
        c * s₀ ^ (m + 1) * (z * (Polynomial.derivative (TauCeti.hermiteℝ m)).eval (z * s₀)) *
          Real.exp (-((z * s₀) ^ 2 / 2)) +
        c * s₀ ^ (m + 1) * (TauCeti.hermiteℝ m).eval (z * s₀) *
          ((-(z ^ 2 * s₀)) * Real.exp (-((z * s₀) ^ 2 / 2)))) *
        (-(1 / 2 : ℝ) * t ^ (-(1 : ℝ) / 2 - 1)) := by
    have h2pi : (2 * π * t) ^ (-(1 : ℝ) / 2) = (2 * π) ^ (-(1 : ℝ) / 2) * s₀ :=
      Real.mul_rpow (by positivity) ht.le
    have hinv : (√t)⁻¹ = s₀ := by
      dsimp only [s₀]; rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le]; ring_nf
    rw [iteratedDeriv_heatKernel_half (m + 2) ht z, heatKernel_half_eq ht z, h2pi,
      show z / √t = z * (√t)⁻¹ from div_eq_mul_inv z (√t), hinv,
      hermiteℝ_add_two_eq m (z * s₀), ht32]
    dsimp only [c]
    rw [pow_add (-1 : ℝ) m 2]
    norm_num
    ring
  rwa [htarget]

/-- Elementary polynomial growth bound `|p(x)| ≤ C (1 + |x|)^deg(p)` with `C > 0`. -/
theorem abs_eval_poly_le (p : ℝ[X]) :
    ∃ C > 0, ∀ x : ℝ, |p.eval x| ≤ C * (1 + |x|) ^ p.natDegree := by
  have hpos : 0 < 1 + ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i| := by
    have hnn : 0 ≤ ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  refine ⟨1 + ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i|, hpos, fun x ↦ ?_⟩
  rw [Polynomial.eval_eq_sum_range]
  calc |∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * x ^ i|
      ≤ ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i * x ^ i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i| * |x| ^ i := by
        simp only [abs_mul, abs_pow]
    _ ≤ ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i| * (1 + |x|) ^ p.natDegree := by
        refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hi_le : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        calc |x| ^ i ≤ (1 + |x|) ^ i := pow_le_pow_left₀ (abs_nonneg _) (by linarith) i
          _ ≤ (1 + |x|) ^ p.natDegree := pow_le_pow_right₀ (by linarith [abs_nonneg x]) hi_le
    _ = (∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i|) * (1 + |x|) ^ p.natDegree := by
        rw [← Finset.sum_mul]
    _ ≤ (1 + ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i|) * (1 + |x|) ^ p.natDegree := by
        gcongr; linarith

/-- Gaussian absorption bound `(1 + |z|)^k exp(-a z²) ≤ C exp(-(a / 2) z²)` for `a > 0`. -/
theorem one_add_abs_pow_mul_exp_neg_le {a : ℝ} (ha : 0 < a) (k : ℕ) :
    ∃ C > 0, ∀ z : ℝ,
      (1 + |z|) ^ k * Real.exp (-a * z ^ 2) ≤ C * Real.exp (-(a / 2) * z ^ 2) := by
  refine ⟨(Nat.factorial k : ℝ) * Real.exp (1 + 1 / (2 * a)), by positivity, fun z ↦ ?_⟩
  have hpow : (1 + |z|) ^ k ≤ (Nat.factorial k : ℝ) * Real.exp (1 + |z|) := by
    have := Real.pow_div_factorial_le_exp (1 + |z|) (by positivity) k
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  have hquad : 1 + |z| + (-(a / 2) * z ^ 2) ≤ 1 + 1 / (2 * a) := by
    have hdiff : 1 + 1 / (2 * a) - (1 + |z| + -(a / 2) * z ^ 2) =
        (a / 2) * (|z| - 1 / a) ^ 2 := by
      have habs : |z| ^ 2 = z ^ 2 := sq_abs z
      field_simp [ha.ne']
      rw [← habs]
      ring
    nlinarith [sq_nonneg (|z| - 1 / a)]
  have hexp : Real.exp (-a * z ^ 2) =
      Real.exp (-(a / 2) * z ^ 2) * Real.exp (-(a / 2) * z ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (1 + |z|) ^ k * Real.exp (-a * z ^ 2)
      ≤ ((Nat.factorial k : ℝ) * Real.exp (1 + |z|)) *
          (Real.exp (-(a / 2) * z ^ 2) * Real.exp (-(a / 2) * z ^ 2)) := by
        rw [← hexp]; gcongr
    _ = (Nat.factorial k : ℝ) * (Real.exp (1 + |z|) * Real.exp (-(a / 2) * z ^ 2)) *
          Real.exp (-(a / 2) * z ^ 2) := by ring
    _ = (Nat.factorial k : ℝ) * Real.exp (1 + |z| + -(a / 2) * z ^ 2) *
          Real.exp (-(a / 2) * z ^ 2) := by
        rw [← Real.exp_add]
    _ ≤ (Nat.factorial k : ℝ) * Real.exp (1 + 1 / (2 * a)) * Real.exp (-(a / 2) * z ^ 2) := by
        gcongr

/-- Time-derivative PDE for higher spatial derivatives:
`∂ₜ (∂ₓᵐ heatSolution g t x) = (1 / 2) ∂ₓᵐ⁺² heatSolution g t x` for all `t > 0`. -/
theorem hasDerivAt_iteratedDeriv_heatSolution {g : ℝ → ℝ} {M : ℝ}
    (hg : AEStronglyMeasurable g volume) (hM : ∀ᵐ y ∂volume, |g y| ≤ M)
    (m : ℕ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ iteratedDeriv m (heatSolution g s) x)
      ((1 / 2 : ℝ) * iteratedDeriv (m + 2) (heatSolution g t) x) t := by
  have heq : ∀ᶠ s in 𝓝 t,
      iteratedDeriv m (heatSolution g s) x =
        ∫ z : ℝ, iteratedDeriv m (TauCeti.heatKernel (s / 2)) z * g (x - z) :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ iteratedDeriv_heatSolution hg hM hs m x
  rw [iteratedDeriv_heatSolution hg hM ht (m + 2) x, ← integral_const_mul]
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  let sSet : Set ℝ := Metric.ball t (t / 2)
  have hsSet : sSet ∈ 𝓝 t := Metric.ball_mem_nhds t (half_pos ht)
  obtain ⟨Cp, hCp, hpoly⟩ := abs_eval_poly_le (TauCeti.hermiteℝ (m + 2))
  obtain ⟨Ce, hCe, hexp⟩ := one_add_abs_pow_mul_exp_neg_le (a := (4 * t)⁻¹) (by positivity)
    (TauCeti.hermiteℝ (m + 2)).natDegree
  let invS : ℝ := (√(t / 2))⁻¹
  let d0 : ℝ := max 1 invS
  let Ctot : ℝ := (1 / 2 : ℝ) * invS ^ (m + 2) * (2 * π * (t / 2)) ^ (-(1 : ℝ) / 2) *
    Cp * d0 ^ (TauCeti.hermiteℝ (m + 2)).natDegree * Ce * |M|
  let bound : ℝ → ℝ := fun z ↦ Ctot * Real.exp (-((4 * t)⁻¹ / 2) * z ^ 2)
  have hbound_int : Integrable bound volume :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < (4 * t)⁻¹ / 2)).const_mul Ctot
  have hF_meas : ∀ᶠ s in 𝓝 t,
      AEStronglyMeasurable
        (fun z : ℝ ↦ iteratedDeriv m (TauCeti.heatKernel (s / 2)) z * g (x - z)) volume := by
    refine Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ ?_
    have hcont : Continuous (fun z : ℝ ↦ iteratedDeriv m (TauCeti.heatKernel (s / 2)) z) := by
      simp_rw [iteratedDeriv_heatKernel_half m hs]
      have hK_c : Continuous (TauCeti.heatKernel (s / 2) : ℝ → ℝ) :=
        (TauCeti.contDiff_heatKernel (s / 2) (k := 0)).continuous
      have hP_c : Continuous (fun z : ℝ ↦ (TauCeti.hermiteℝ m).eval (z / √s)) :=
        (TauCeti.hermiteℝ m).continuous.comp (continuous_id.div_const _)
      exact (continuous_const.mul hP_c).mul hK_c
    exact hcont.aestronglyMeasurable.mul
      (hg.comp_measurePreserving (Measure.measurePreserving_sub_left (volume : Measure ℝ) x))
  have hF_int :
      Integrable (fun z : ℝ ↦ iteratedDeriv m (TauCeti.heatKernel (t / 2)) z * g (x - z))
        volume := by
    have hK := (TauCeti.integrable_iteratedFDeriv_heatKernel (E := ℝ) (half_pos ht) m).norm
    refine (hK.mul_const |M|).mono' hF_meas.self_of_nhds ?_
    have hqmp := (Measure.measurePreserving_sub_left (volume : Measure ℝ) x).quasiMeasurePreserving
    filter_upwards [hqmp.ae hM] with z hz
    rw [norm_mul, Real.norm_eq_abs, ← Real.norm_eq_abs (iteratedDeriv _ _ _),
      ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact mul_le_mul_of_nonneg_left (hz.trans (le_abs_self M)) (norm_nonneg _)
  have hF'_meas :
      AEStronglyMeasurable
        (fun z : ℝ ↦ (1 / 2 : ℝ) * iteratedDeriv (m + 2) (TauCeti.heatKernel (t / 2)) z *
          g (x - z))
        volume := by
    have hcont : Continuous
        (fun z : ℝ ↦ (1 / 2 : ℝ) * iteratedDeriv (m + 2) (TauCeti.heatKernel (t / 2)) z) := by
      simp_rw [iteratedDeriv_heatKernel_half (m + 2) ht]
      have hK_c : Continuous (TauCeti.heatKernel (t / 2) : ℝ → ℝ) :=
        (TauCeti.contDiff_heatKernel (t / 2) (k := 0)).continuous
      have hP_c : Continuous (fun z : ℝ ↦ (TauCeti.hermiteℝ (m + 2)).eval (z / √t)) :=
        (TauCeti.hermiteℝ (m + 2)).continuous.comp (continuous_id.div_const _)
      exact continuous_const.mul ((continuous_const.mul hP_c).mul hK_c)
    exact hcont.aestronglyMeasurable.mul
      (hg.comp_measurePreserving (Measure.measurePreserving_sub_left (volume : Measure ℝ) x))
  have hbound_ae :
      ∀ᵐ z ∂volume, ∀ s ∈ sSet,
        ‖(1 / 2 : ℝ) * iteratedDeriv (m + 2) (TauCeti.heatKernel (s / 2)) z * g (x - z)‖ ≤
          bound z := by
    have hqmp := (Measure.measurePreserving_sub_left (volume : Measure ℝ) x).quasiMeasurePreserving
    filter_upwards [hqmp.ae hM] with z hz s hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    have hs_lo : t / 2 < s := by linarith
    have hs_hi : s < 2 * t := by linarith
    have hs_pos : 0 < s := lt_trans (half_pos ht) hs_lo
    rw [iteratedDeriv_heatKernel_half (m + 2) hs_pos z, heatKernel_half_eq hs_pos z]
    have h1 : |(-1 : ℝ) ^ (m + 2) * (√s)⁻¹ ^ (m + 2) *
        (TauCeti.hermiteℝ (m + 2)).eval (z / √s)| ≤
        invS ^ (m + 2) * (Cp * (d0 * (1 + |z|)) ^ (TauCeti.hermiteℝ (m + 2)).natDegree) := by
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_pow, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      have hsqrt_le : (√s)⁻¹ ≤ invS :=
        inv_anti₀ (Real.sqrt_pos.mpr (half_pos ht)) (Real.sqrt_le_sqrt hs_lo.le)
      have hpow_le : (√s)⁻¹ ^ (m + 2) ≤ invS ^ (m + 2) :=
        pow_le_pow_left₀ (by positivity) hsqrt_le _
      have harg_le : 1 + |z / √s| ≤ d0 * (1 + |z|) := by
        rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hs_pos), div_eq_mul_inv, mul_comm]
        have h1 : (√s)⁻¹ * |z| ≤ d0 * |z| :=
          mul_le_mul_of_nonneg_right (hsqrt_le.trans (le_max_right _ _)) (abs_nonneg _)
        have h2 : (1 : ℝ) ≤ d0 * 1 := by
          rw [mul_one]; exact le_max_left (1 : ℝ) invS
        linarith
      have hpoly_le : |(TauCeti.hermiteℝ (m + 2)).eval (z / √s)| ≤
          Cp * (d0 * (1 + |z|)) ^ (TauCeti.hermiteℝ (m + 2)).natDegree :=
        (hpoly _).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) harg_le _) hCp.le)
      exact mul_le_mul hpow_le hpoly_le (abs_nonneg _) (by positivity)
    have h2 : |(2 * π * s) ^ (-(1 : ℝ) / 2) * Real.exp (-((z / √s) ^ 2 / 2))| ≤
        (2 * π * (t / 2)) ^ (-(1 : ℝ) / 2) * Real.exp (-(4 * t)⁻¹ * z ^ 2) := by
      rw [abs_of_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _))]
      have hc_le : (2 * π * s) ^ (-(1 : ℝ) / 2) ≤ (2 * π * (t / 2)) ^ (-(1 : ℝ) / 2) := by
        rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg (by positivity),
          Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_le_rpow (by positivity) (by nlinarith [Real.pi_pos]) (by norm_num))
      have he_le : Real.exp (-((z / √s) ^ 2 / 2)) ≤ Real.exp (-(4 * t)⁻¹ * z ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        rw [div_pow, Real.sq_sqrt hs_pos.le]
        have : (4 * t)⁻¹ * z ^ 2 ≤ z ^ 2 / s / 2 := by
          rw [div_div, mul_comm s 2, ← div_eq_inv_mul,
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_nonneg z]
        linarith
      exact mul_le_mul hc_le he_le (Real.exp_pos _).le (by positivity)
    have hM_abs : |g (x - z)| ≤ |M| := hz.trans (le_abs_self M)
    have hexp_z := hexp z
    calc ‖(1 / 2 : ℝ) * ((-1 : ℝ) ^ (m + 2) * (√s)⁻¹ ^ (m + 2) *
          (TauCeti.hermiteℝ (m + 2)).eval (z / √s) *
          ((2 * π * s) ^ (-(1 : ℝ) / 2) * Real.exp (-((z / √s) ^ 2 / 2)))) * g (x - z)‖
        = (1 / 2 : ℝ) * (|(-1 : ℝ) ^ (m + 2) * (√s)⁻¹ ^ (m + 2) *
            (TauCeti.hermiteℝ (m + 2)).eval (z / √s)| *
            |(2 * π * s) ^ (-(1 : ℝ) / 2) * Real.exp (-((z / √s) ^ 2 / 2))|) * |g (x - z)| := by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      _ ≤ (1 / 2 : ℝ) * (invS ^ (m + 2) * (Cp * (d0 * (1 + |z|)) ^
            (TauCeti.hermiteℝ (m + 2)).natDegree) *
            ((2 * π * (t / 2)) ^ (-(1 : ℝ) / 2) * Real.exp (-(4 * t)⁻¹ * z ^ 2))) * |M| := by
          gcongr
      _ = (1 / 2 : ℝ) * invS ^ (m + 2) * (2 * π * (t / 2)) ^ (-(1 : ℝ) / 2) * Cp *
            d0 ^ (TauCeti.hermiteℝ (m + 2)).natDegree *
            ((1 + |z|) ^ (TauCeti.hermiteℝ (m + 2)).natDegree * Real.exp (-(4 * t)⁻¹ * z ^ 2)) *
            |M| := by
          rw [mul_pow]; ring
      _ ≤ (1 / 2 : ℝ) * invS ^ (m + 2) * (2 * π * (t / 2)) ^ (-(1 : ℝ) / 2) * Cp *
            d0 ^ (TauCeti.hermiteℝ (m + 2)).natDegree *
            (Ce * Real.exp (-((4 * t)⁻¹ / 2) * z ^ 2)) * |M| := by gcongr
      _ = bound z := by dsimp only [bound, Ctot]; ring
  have hdiff_ae :
      ∀ᵐ z ∂volume, ∀ s ∈ sSet,
        HasDerivAt (fun τ ↦ iteratedDeriv m (TauCeti.heatKernel (τ / 2)) z * g (x - z))
          ((1 / 2 : ℝ) * iteratedDeriv (m + 2) (TauCeti.heatKernel (s / 2)) z * g (x - z)) s := by
    filter_upwards with z s hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    have hs_pos : 0 < s := by linarith
    exact ((hasDerivAt_iteratedDeriv_heatKernel_half m hs_pos z).mul_const (g (x - z))).congr_deriv
      (by ring)
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le hsSet hF_meas hF_int hF'_meas
    hbound_ae hbound_int hdiff_ae
  simpa only [mul_assoc] using hres.2

end HermiteKernel

end
end Papers.arxiv_2212_09269
