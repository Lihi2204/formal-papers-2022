module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia G. Berloff, "Complex matter field
   universal models with optimal scaling for solving combinatorial optimization problems",
   arXiv:2201.10595, https://arxiv.org/abs/2201.10595. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_10595.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Auxiliary Fifth-Root & Trigonometric Kernel Lemmas for Figure 3 (`ModularQueens`)

Internal supporting lemmas for `Papers.arxiv_2201_10595.ModularQueens` covering fifth-root
orthogonality, cosine-harmonic expansions and `HasDerivAt` identities for `cfhPairKernel 5`,
and tight rational bounds on `cos(2π/5)`, `sin(2π/5)`, and `sin(4π/5)`.
-/

public section

open scoped BigOperators ComplexConjugate

namespace Papers.arxiv_2201_10595

open PaperLib

/-- Sum of `m`-th powers of the fifth roots of unity vanishes for `1 ≤ m ≤ 4`. -/
theorem sum_fifth_roots_pow (m : ℕ) (hm : 1 ≤ m) (hm4 : m ≤ 4) :
    (∑ r : Fin 5, (SimpleGraph.discretePhase r) ^ m) = 0 := by
  let ζ : ℂ := SimpleGraph.discretePhase (1 : Fin 5)
  have hζ_pow (r : Fin 5) : SimpleGraph.discretePhase r = ζ ^ r.val := by
    simp only [ζ, SimpleGraph.discretePhase_eq_exp, ← Complex.exp_nat_mul]
    congr 1
    simp only [Fin.val_one, Nat.cast_one, mul_one]
    ring
  have hζ5 : (ζ ^ m) ^ 5 = 1 := by
    calc
      (ζ ^ m) ^ 5 = (ζ ^ 5) ^ m := by ring
      _ = 1 ^ m := by rw [SimpleGraph.discretePhase_pow (by decide : 1 ≤ 5)]
      _ = 1 := one_pow m
  have hζm_ne1 : ζ ^ m ≠ 1 := by
    have hm_fin : SimpleGraph.discretePhase (⟨m, by omega⟩ : Fin 5) = ζ ^ m :=
      hζ_pow ⟨m, by omega⟩
    have h0 : (1 : ℂ) = SimpleGraph.discretePhase (0 : Fin 5) :=
      SimpleGraph.discretePhase_zero.symm
    rw [← hm_fin, h0]
    intro heq
    have hval := congrArg Fin.val (SimpleGraph.discretePhase_injective heq)
    dsimp at hval
    omega
  have hsum_eq :
      (∑ r : Fin 5, (SimpleGraph.discretePhase r) ^ m) =
        ∑ r ∈ Finset.range 5, (ζ ^ m) ^ r := by
    have h1 : (∑ r : Fin 5, (SimpleGraph.discretePhase r) ^ m) =
        ∑ r : Fin 5, (ζ ^ m) ^ r.val := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hζ_pow r]
      ring
    rw [h1, Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ (ζ ^ m) ^ r) 5]
  rw [hsum_eq]
  have hmul := geom_sum_mul (ζ ^ m) 5
  rw [hζ5, sub_self] at hmul
  exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hζm_ne1)

/-- Parseval identity for `cfhPairKernel 5` summed over the fifth roots of unity. -/
theorem sum_cfhPairKernel_fifth_roots (z : ℂ) :
    (∑ r : Fin 5, cfhPairKernel 5 z (SimpleGraph.discretePhase r)) =
      5 * ∑ m ∈ Finset.range 5, ‖z‖ ^ (2 * m) := by
  have hnorm_expand (w : ℂ) :
      cfhPairKernel 5 z w =
        (∑ m ∈ Finset.range 5, ∑ n ∈ Finset.range 5,
          z ^ m * star (z ^ n) * (star w) ^ m * w ^ n).re := by
    rw [cfhPairKernel_eq_norm_geom_sum_sq]
    have hsq :
        (‖∑ m ∈ Finset.range 5, (z * star w) ^ m‖ ^ 2 : ℝ) =
          ((∑ m ∈ Finset.range 5, (z * star w) ^ m) *
            star (∑ n ∈ Finset.range 5, (z * star w) ^ n)).re := by
      have hsame :
          star (∑ n ∈ Finset.range 5, (z * star w) ^ n) =
            starRingEnd ℂ (∑ m ∈ Finset.range 5, (z * star w) ^ m) := by
        rw [starRingEnd_apply]
      rw [hsame, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hsq, star_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [star_pow, star_mul', star_star, mul_pow]
    ring
  have hpoint (r : Fin 5) :
      cfhPairKernel 5 z (SimpleGraph.discretePhase r) =
        (∑ m ∈ Finset.range 5, ∑ n ∈ Finset.range 5,
          z ^ m * star (z ^ n) *
            (star (SimpleGraph.discretePhase r)) ^ m * (SimpleGraph.discretePhase r) ^ n).re :=
    hnorm_expand _
  simp_rw [hpoint, ← Complex.re_sum]
  rw [Finset.sum_comm]
  conv_lhs => arg 1; arg 2; ext m; rw [Finset.sum_comm]
  have hunit_r (r : Fin 5) (k : ℕ) :
      (star (SimpleGraph.discretePhase r)) ^ k * (SimpleGraph.discretePhase r) ^ k = 1 := by
    rw [← mul_pow, mul_comm, ← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      SimpleGraph.norm_discretePhase, one_pow, Complex.ofReal_one, one_pow]
  have hinner (m n : ℕ) (hm : m ∈ Finset.range 5) (hn : n ∈ Finset.range 5) :
      (∑ r : Fin 5,
        z ^ m * star (z ^ n) *
          (star (SimpleGraph.discretePhase r)) ^ m * (SimpleGraph.discretePhase r) ^ n) =
        if m = n then 5 * ((‖z‖ ^ (2 * m) : ℝ) : ℂ) else 0 := by
    have hm5 : m < 5 := Finset.mem_range.mp hm
    have hn5 : n < 5 := Finset.mem_range.mp hn
    by_cases hmn : m = n
    · subst hmn
      have hz_norm : z ^ m * star (z ^ m) = ((‖z‖ ^ (2 * m) : ℝ) : ℂ) := by
        rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, ← pow_mul,
          mul_comm 2 m]
      have hterm (r : Fin 5) :
          z ^ m * star (z ^ m) *
              (star (SimpleGraph.discretePhase r)) ^ m * (SimpleGraph.discretePhase r) ^ m =
            ((‖z‖ ^ (2 * m) : ℝ) : ℂ) := by
        calc
          _ = (z ^ m * star (z ^ m)) *
                ((star (SimpleGraph.discretePhase r)) ^ m * (SimpleGraph.discretePhase r) ^ m) := by
              ring
          _ = ((‖z‖ ^ (2 * m) : ℝ) : ℂ) := by rw [hunit_r r m, mul_one, hz_norm]
      simp only [↓reduceIte]
      rw [Finset.sum_congr rfl fun r _ ↦ hterm r]
      simp [Finset.sum_const, nsmul_eq_mul]
    · simp only [hmn, ite_false]
      rcases lt_or_gt_of_ne hmn with hlt | hgt
      · have hdiff (r : Fin 5) :
            (star (SimpleGraph.discretePhase r)) ^ m * (SimpleGraph.discretePhase r) ^ n =
              (SimpleGraph.discretePhase r) ^ (n - m) := by
          conv_lhs => rw [(Nat.add_sub_of_le hlt.le).symm, pow_add]
          calc
            _ = ((star (SimpleGraph.discretePhase r)) ^ m * (SimpleGraph.discretePhase r) ^ m) *
                  (SimpleGraph.discretePhase r) ^ (n - m) := by ring
            _ = (SimpleGraph.discretePhase r) ^ (n - m) := by rw [hunit_r r m, one_mul]
        simp_rw [mul_assoc (z ^ m * star (z ^ n)), hdiff, ← Finset.mul_sum]
        rw [sum_fifth_roots_pow (n - m) (by omega) (by omega), mul_zero]
      · have hdiff (r : Fin 5) :
            (star (SimpleGraph.discretePhase r)) ^ m * (SimpleGraph.discretePhase r) ^ n =
              star ((SimpleGraph.discretePhase r) ^ (m - n)) := by
          conv_lhs => rw [(Nat.add_sub_of_le hgt.le).symm, pow_add]
          calc
            _ = ((star (SimpleGraph.discretePhase r)) ^ n * (SimpleGraph.discretePhase r) ^ n) *
                  (star (SimpleGraph.discretePhase r)) ^ (m - n) := by ring
            _ = star ((SimpleGraph.discretePhase r) ^ (m - n)) := by
                rw [hunit_r r n, one_mul, ← star_pow]
        simp_rw [mul_assoc (z ^ m * star (z ^ n)), hdiff, ← Finset.mul_sum, ← star_sum]
        rw [sum_fifth_roots_pow (m - n) (by omega) (by omega), star_zero, mul_zero]
  have hsum2 :
      (∑ m ∈ Finset.range 5, ∑ n ∈ Finset.range 5,
        ∑ r : Fin 5,
          z ^ m * star (z ^ n) *
            (star (SimpleGraph.discretePhase r)) ^ m * (SimpleGraph.discretePhase r) ^ n) =
        ∑ m ∈ Finset.range 5, 5 * ((‖z‖ ^ (2 * m) : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.sum_congr rfl fun n hn ↦ hinner m n hm hn]
    simp [hm]
  rw [hsum2, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h5 : (5 : ℂ) = ((5 : ℝ) : ℂ) := by norm_num
  rw [h5, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Trigonometric sum-of-squares expansion of `cfhPairKernel 5` at scaled oscillators. -/
theorem cfhPairKernel_oscillator_scaled_root (a₅ b θ : ℝ) (r : Fin 5) :
    cfhPairKernel 5 (complexOscillator a₅ θ) ((b : ℂ) * SimpleGraph.discretePhase r) =
      (∑ m ∈ Finset.range 5,
          (a₅ * b) ^ m * Real.cos ((m : ℝ) * (θ - 2 * Real.pi * r.val / 5))) ^ 2 +
        (∑ m ∈ Finset.range 5,
          (a₅ * b) ^ m * Real.sin ((m : ℝ) * (θ - 2 * Real.pi * r.val / 5))) ^ 2 := by
  rw [cfhPairKernel_eq_norm_geom_sum_sq,
    complexOscillator_eq_mul_exp, SimpleGraph.discretePhase_eq_exp]
  have hbase :
      (a₅ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
          star ((b : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (r.val : ℂ) / ((5 : ℕ) : ℂ))) =
        ((a₅ * b : ℝ) : ℂ) *
          Complex.exp (((θ - 2 * Real.pi * r.val / 5 : ℝ) : ℂ) * Complex.I) := by
    have hconj :
        (starRingEnd ℂ) (Complex.exp (2 * Real.pi * Complex.I * (r.val : ℂ) / ((5 : ℕ) : ℂ))) =
          Complex.exp (-(2 * Real.pi * Complex.I * (r.val : ℂ) / ((5 : ℕ) : ℂ))) := by
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_natCast,
        map_ofNat]
      ring
    rw [← starRingEnd_apply, map_mul, Complex.conj_ofReal, hconj]
    calc
      (a₅ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
          ((b : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (r.val : ℂ) / ((5 : ℕ) : ℂ)))) =
        ((a₅ * b : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (θ : ℂ)) *
            Complex.exp (-(2 * Real.pi * Complex.I * (r.val : ℂ) / ((5 : ℕ) : ℂ)))) := by
        push_cast; ring
      _ = ((a₅ * b : ℝ) : ℂ) *
          Complex.exp (((θ - 2 * Real.pi * r.val / 5 : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 2
        push_cast
        ring
  rw [hbase, Complex.sq_norm, Complex.normSq_apply]
  have hpow (m : ℕ) :
      (((a₅ * b : ℝ) : ℂ) *
          Complex.exp (((θ - 2 * Real.pi * r.val / 5 : ℝ) : ℂ) * Complex.I)) ^ m =
        (((a₅ * b) ^ m : ℝ) : ℂ) *
          Complex.exp ((((m : ℝ) * (θ - 2 * Real.pi * r.val / 5) : ℝ) : ℂ) * Complex.I) := by
    rw [mul_pow, ← Complex.exp_nat_mul]
    push_cast
    congr 2
    ring
  simp_rw [hpow]
  simp only [Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

/-- Cosine-harmonic Fourier expansion of `cfhPairKernel 5` at scaled oscillators. -/
theorem cfhPairKernel_oscillator_scaled_cos (a₅ b θ : ℝ) (r : Fin 5) :
    cfhPairKernel 5 (complexOscillator a₅ θ) ((b : ℂ) * SimpleGraph.discretePhase r) =
      (∑ m ∈ Finset.range 5, (a₅ * b) ^ (2 * m)) +
        2 * (((1 + (a₅ * b) ^ 2 + (a₅ * b) ^ 4 + (a₅ * b) ^ 6) * (a₅ * b)) *
            Real.cos (θ - 2 * Real.pi * r.val / 5) +
          ((1 + (a₅ * b) ^ 2 + (a₅ * b) ^ 4) * (a₅ * b) ^ 2) *
            Real.cos (2 * (θ - 2 * Real.pi * r.val / 5)) +
          ((1 + (a₅ * b) ^ 2) * (a₅ * b) ^ 3) *
            Real.cos (3 * (θ - 2 * Real.pi * r.val / 5)) +
          (a₅ * b) ^ 4 * Real.cos (4 * (θ - 2 * Real.pi * r.val / 5))) := by
  rw [cfhPairKernel_oscillator_scaled_root]
  set c : ℝ := a₅ * b
  set δ : ℝ := θ - 2 * Real.pi * r.val / 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, one_mul,
    Nat.cast_zero, zero_mul, Real.cos_zero, Real.sin_zero, zero_add, Nat.cast_one, pow_one]
  have hc2 : Real.cos (((2 : ℕ) : ℝ) * δ) = 2 * Real.cos δ ^ 2 - 1 := by
    simpa using Real.cos_two_mul δ
  have hs2 : Real.sin (((2 : ℕ) : ℝ) * δ) = 2 * Real.sin δ * Real.cos δ := by
    simpa using Real.sin_two_mul δ
  have hc3 : Real.cos (((3 : ℕ) : ℝ) * δ) = 4 * Real.cos δ ^ 3 - 3 * Real.cos δ := by
    simpa using Real.cos_three_mul δ
  have hs3 : Real.sin (((3 : ℕ) : ℝ) * δ) = 3 * Real.sin δ - 4 * Real.sin δ ^ 3 := by
    simpa using Real.sin_three_mul δ
  have hc4 : Real.cos (((4 : ℕ) : ℝ) * δ) = 2 * (2 * Real.cos δ ^ 2 - 1) ^ 2 - 1 := by
    have h4 : (((4 : ℕ) : ℝ) * δ) = 2 * (2 * δ) := by push_cast; ring
    rw [h4, Real.cos_two_mul, Real.cos_two_mul]
  have hs4 : Real.sin (((4 : ℕ) : ℝ) * δ) =
      4 * Real.sin δ * Real.cos δ * (2 * Real.cos δ ^ 2 - 1) := by
    have h4 : (((4 : ℕ) : ℝ) * δ) = 2 * (2 * δ) := by push_cast; ring
    rw [h4, Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul]
    ring
  have hr2 : Real.cos (2 * δ) = 2 * Real.cos δ ^ 2 - 1 := Real.cos_two_mul δ
  have hr3 : Real.cos (3 * δ) = 4 * Real.cos δ ^ 3 - 3 * Real.cos δ := Real.cos_three_mul δ
  have hr4 : Real.cos (4 * δ) = 2 * (2 * Real.cos δ ^ 2 - 1) ^ 2 - 1 := by
    have h4 : (4 * δ : ℝ) = 2 * (2 * δ) := by ring
    rw [h4, Real.cos_two_mul, Real.cos_two_mul]
  rw [hc2, hs2, hc3, hs3, hc4, hs4, hr2, hr3, hr4]
  have hsc : Real.sin δ ^ 2 = 1 - Real.cos δ ^ 2 := by linarith [Real.sin_sq_add_cos_sq δ]
  have hsin_sq :
      (c * Real.sin δ + c ^ 2 * (2 * Real.sin δ * Real.cos δ) +
        c ^ 3 * (3 * Real.sin δ - 4 * Real.sin δ ^ 3) +
        c ^ 4 * (4 * Real.sin δ * Real.cos δ * (2 * Real.cos δ ^ 2 - 1))) ^ 2 =
      (1 - Real.cos δ ^ 2) *
        (c + 2 * c ^ 2 * Real.cos δ + c ^ 3 * (4 * Real.cos δ ^ 2 - 1) +
          4 * c ^ 4 * Real.cos δ * (2 * Real.cos δ ^ 2 - 1)) ^ 2 := by
    calc
      (c * Real.sin δ + c ^ 2 * (2 * Real.sin δ * Real.cos δ) +
          c ^ 3 * (3 * Real.sin δ - 4 * Real.sin δ ^ 3) +
          c ^ 4 * (4 * Real.sin δ * Real.cos δ * (2 * Real.cos δ ^ 2 - 1))) ^ 2
        = Real.sin δ ^ 2 *
            (c + 2 * c ^ 2 * Real.cos δ + c ^ 3 * (3 - 4 * Real.sin δ ^ 2) +
              4 * c ^ 4 * Real.cos δ * (2 * Real.cos δ ^ 2 - 1)) ^ 2 := by ring
      _ = (1 - Real.cos δ ^ 2) *
            (c + 2 * c ^ 2 * Real.cos δ + c ^ 3 * (4 * Real.cos δ ^ 2 - 1) +
              4 * c ^ 4 * Real.cos δ * (2 * Real.cos δ ^ 2 - 1)) ^ 2 := by
        rw [hsc]; ring
  rw [hsin_sq]
  ring

/-- Phase derivative `HasDerivAt` of `cfhPairKernel 5` at a scaled oscillator. -/
theorem hasDerivAt_cfhPairKernel_oscillator_scaled_cos (a₅ b θ : ℝ) (r : Fin 5) :
    HasDerivAt
      (fun t ↦ cfhPairKernel 5 (complexOscillator a₅ t) ((b : ℂ) * SimpleGraph.discretePhase r))
      (-2 *
        (((1 + (a₅ * b) ^ 2 + (a₅ * b) ^ 4 + (a₅ * b) ^ 6) * (a₅ * b)) *
            Real.sin (θ - 2 * Real.pi * r.val / 5) +
          2 * ((1 + (a₅ * b) ^ 2 + (a₅ * b) ^ 4) * (a₅ * b) ^ 2) *
            Real.sin (2 * (θ - 2 * Real.pi * r.val / 5)) +
          3 * ((1 + (a₅ * b) ^ 2) * (a₅ * b) ^ 3) *
            Real.sin (3 * (θ - 2 * Real.pi * r.val / 5)) +
          4 * (a₅ * b) ^ 4 * Real.sin (4 * (θ - 2 * Real.pi * r.val / 5)))) θ := by
  have hfun :
      (fun t ↦ cfhPairKernel 5 (complexOscillator a₅ t) ((b : ℂ) * SimpleGraph.discretePhase r)) =
        fun t ↦
          (∑ m ∈ Finset.range 5, (a₅ * b) ^ (2 * m)) +
            2 * (((1 + (a₅ * b) ^ 2 + (a₅ * b) ^ 4 + (a₅ * b) ^ 6) * (a₅ * b)) *
                Real.cos (1 * (t - 2 * Real.pi * r.val / 5)) +
              ((1 + (a₅ * b) ^ 2 + (a₅ * b) ^ 4) * (a₅ * b) ^ 2) *
                Real.cos (2 * (t - 2 * Real.pi * r.val / 5)) +
              ((1 + (a₅ * b) ^ 2) * (a₅ * b) ^ 3) *
                Real.cos (3 * (t - 2 * Real.pi * r.val / 5)) +
              (a₅ * b) ^ 4 * Real.cos (4 * (t - 2 * Real.pi * r.val / 5))) := by
    ext t
    rw [cfhPairKernel_oscillator_scaled_cos, one_mul]
  rw [hfun]
  have hd_cos (m : ℝ) :
      HasDerivAt (fun t : ℝ ↦ Real.cos (m * (t - 2 * Real.pi * r.val / 5)))
        (-m * Real.sin (m * (θ - 2 * Real.pi * r.val / 5))) θ := by
    have hlin : HasDerivAt (fun t : ℝ ↦ m * (t - 2 * Real.pi * r.val / 5)) (m * 1) θ :=
      ((hasDerivAt_id θ).sub_const (2 * Real.pi * r.val / 5)).const_mul m
    have hcomp := (Real.hasDerivAt_cos (m * (θ - 2 * Real.pi * r.val / 5))).comp θ hlin
    refine hcomp.congr_deriv ?_
    ring
  have hcomb :=
    (((((hd_cos 1).const_mul ((1 + (a₅ * b) ^ 2 + (a₅ * b) ^ 4 + (a₅ * b) ^ 6) * (a₅ * b))).add
      ((hd_cos 2).const_mul ((1 + (a₅ * b) ^ 2 + (a₅ * b) ^ 4) * (a₅ * b) ^ 2))).add
      ((hd_cos 3).const_mul ((1 + (a₅ * b) ^ 2) * (a₅ * b) ^ 3))).add
      ((hd_cos 4).const_mul ((a₅ * b) ^ 4))).const_mul 2
  convert (hasDerivAt_const θ (∑ m ∈ Finset.range 5, (a₅ * b) ^ (2 * m))).add hcomb using 1
  simp only [one_mul]
  ring

/-- Exact quadratic identity and tight rational enclosure for `cos(2π/5)`, `sin(2π/5)`, and
`sin(4π/5)`. -/
theorem cos_two_pi_div_five_bounds :
    4 * Real.cos (2 * Real.pi / 5) ^ 2 + 2 * Real.cos (2 * Real.pi / 5) - 1 = 0 ∧
      Real.cos (4 * Real.pi / 5) = -Real.cos (2 * Real.pi / 5) - 1 / 2 ∧
      (3090 / 10000 : ℝ) < Real.cos (2 * Real.pi / 5) ∧
      Real.cos (2 * Real.pi / 5) < (3091 / 10000 : ℝ) ∧
      (9510 / 10000 : ℝ) < Real.sin (2 * Real.pi / 5) ∧
      Real.sin (2 * Real.pi / 5) < (9511 / 10000 : ℝ) ∧
      (5876 / 10000 : ℝ) < Real.sin (4 * Real.pi / 5) ∧
      Real.sin (4 * Real.pi / 5) < (5879 / 10000 : ℝ) := by
  set X : ℝ := Real.cos (2 * Real.pi / 5)
  set Y : ℝ := Real.sin (2 * Real.pi / 5)
  set Y₂ : ℝ := Real.sin (4 * Real.pi / 5)
  have hsum_re : (∑ r : Fin 5, (SimpleGraph.discretePhase r).re) = 0 := by
    have hpow1 : (∑ r : Fin 5, SimpleGraph.discretePhase r) =
        ∑ r : Fin 5, (SimpleGraph.discretePhase r) ^ 1 := by
      simp [pow_one]
    rw [← Complex.re_sum, hpow1, sum_fifth_roots_pow 1 (by decide) (by decide), Complex.zero_re]
  have hre (r : Fin 5) :
      (SimpleGraph.discretePhase r).re = Real.cos (2 * Real.pi * r.val / 5) := by
    rw [SimpleGraph.discretePhase_eq_exp]
    have harg : 2 * Real.pi * Complex.I * (r.val : ℂ) / ((5 : ℕ) : ℂ) =
        ((2 * Real.pi * (r.val : ℝ) / 5 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
  rw [Fin.sum_univ_five] at hsum_re
  simp_rw [hre] at hsum_re
  have hcos8 : Real.cos (2 * Real.pi * ((4 : Fin 5).val : ℝ) / 5) = X := by
    have ha : 2 * Real.pi * ((4 : Fin 5).val : ℝ) / 5 = 2 * Real.pi - 2 * Real.pi / 5 := by
      change 2 * Real.pi * ((4 : ℕ) : ℝ) / 5 = _; ring
    rw [ha, Real.cos_two_pi_sub]
  have hcos6 : Real.cos (2 * Real.pi * ((3 : Fin 5).val : ℝ) / 5) = Real.cos (4 * Real.pi / 5) := by
    have ha : 2 * Real.pi * ((3 : Fin 5).val : ℝ) / 5 = 2 * Real.pi - 4 * Real.pi / 5 := by
      change 2 * Real.pi * ((3 : ℕ) : ℝ) / 5 = _; ring
    rw [ha, Real.cos_two_pi_sub]
  have hcos4 : Real.cos (4 * Real.pi / 5) = 2 * X ^ 2 - 1 := by
    have ha : (4 * Real.pi / 5 : ℝ) = 2 * (2 * Real.pi / 5) := by ring
    rw [ha, Real.cos_two_mul]
  have hcos2' :
      Real.cos (2 * Real.pi * ((2 : Fin 5).val : ℝ) / 5) = Real.cos (4 * Real.pi / 5) := by
    congr 1; change 2 * Real.pi * ((2 : ℕ) : ℝ) / 5 = _; ring
  have hcos1' : Real.cos (2 * Real.pi * ((1 : Fin 5).val : ℝ) / 5) = X := by
    congr 1; change 2 * Real.pi * ((1 : ℕ) : ℝ) / 5 = _; ring
  have hcos0' : Real.cos (2 * Real.pi * ((0 : Fin 5).val : ℝ) / 5) = 1 := by
    have ha : 2 * Real.pi * ((0 : Fin 5).val : ℝ) / 5 = 0 := by simp
    rw [ha, Real.cos_zero]
  rw [hcos0', hcos1', hcos2', hcos6, hcos8, hcos4] at hsum_re
  have hpoly : 4 * X ^ 2 + 2 * X - 1 = 0 := by linarith
  have hcos4_eq : Real.cos (4 * Real.pi / 5) = -X - 1 / 2 := by linarith
  have hX_pos : 0 < X :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hX_lo : (3090 / 10000 : ℝ) < X := by nlinarith
  have hX_hi : X < (3091 / 10000 : ℝ) := by nlinarith
  have hY_pos : 0 < Y := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hXY : Y ^ 2 + X ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hY_lo : (9510 / 10000 : ℝ) < Y := by nlinarith
  have hY_hi : Y < (9511 / 10000 : ℝ) := by nlinarith
  have hY2_pos : 0 < Y₂ := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hY2_sq : Y₂ ^ 2 + (-X - 1 / 2) ^ 2 = 1 := by
    rw [← hcos4_eq]
    exact Real.sin_sq_add_cos_sq _
  have hY2_lo : (5876 / 10000 : ℝ) < Y₂ := by nlinarith
  have hY2_hi : Y₂ < (5879 / 10000 : ℝ) := by nlinarith
  exact ⟨hpoly, hcos4_eq, hX_lo, hX_hi, hY_lo, hY_hi, hY2_lo, hY2_hi⟩

/-- Single-root trigonometric reduction separating `sin θ` and `cos θ` Chebyshev polynomials. -/
theorem fig3_root_sin_expand (f₁ f₂ f₃ f₄ θ α c₁ c₂ c₃ c₄ s₁ s₂ s₃ s₄ : ℝ)
    (hc₁ : Real.cos α = c₁) (hs₁ : Real.sin α = s₁)
    (hc₂ : Real.cos (2 * α) = c₂) (hs₂ : Real.sin (2 * α) = s₂)
    (hc₃ : Real.cos (3 * α) = c₃) (hs₃ : Real.sin (3 * α) = s₃)
    (hc₄ : Real.cos (4 * α) = c₄) (hs₄ : Real.sin (4 * α) = s₄) :
    f₁ * Real.sin (θ - α) + f₂ * Real.sin (2 * (θ - α)) +
      f₃ * Real.sin (3 * (θ - α)) + f₄ * Real.sin (4 * (θ - α)) =
    Real.sin θ * (f₁ * c₁ + f₂ * c₂ * (2 * Real.cos θ) +
        f₃ * c₃ * (4 * Real.cos θ ^ 2 - 1) +
        f₄ * c₄ * (8 * Real.cos θ ^ 3 - 4 * Real.cos θ)) -
      (f₁ * s₁ * Real.cos θ + f₂ * s₂ * (2 * Real.cos θ ^ 2 - 1) +
        f₃ * s₃ * (4 * Real.cos θ ^ 3 - 3 * Real.cos θ) +
        f₄ * s₄ * (8 * Real.cos θ ^ 4 - 8 * Real.cos θ ^ 2 + 1)) := by
  have hsub (k : ℝ) :
      Real.sin (k * (θ - α)) =
        Real.sin (k * θ) * Real.cos (k * α) - Real.cos (k * θ) * Real.sin (k * α) := by
    rw [show k * (θ - α) = k * θ - k * α by ring, Real.sin_sub]
  have hs1' : Real.sin (θ - α) = Real.sin θ * c₁ - Real.cos θ * s₁ := by
    rw [Real.sin_sub, hc₁, hs₁]
  have hs2' : Real.sin (2 * (θ - α)) =
      Real.sin (2 * θ) * c₂ - Real.cos (2 * θ) * s₂ := by
    rw [hsub 2, hc₂, hs₂]
  have hs3' : Real.sin (3 * (θ - α)) =
      Real.sin (3 * θ) * c₃ - Real.cos (3 * θ) * s₃ := by
    rw [hsub 3, hc₃, hs₃]
  have hs4' : Real.sin (4 * (θ - α)) =
      Real.sin (4 * θ) * c₄ - Real.cos (4 * θ) * s₄ := by
    rw [hsub 4, hc₄, hs₄]
  have hs2θ : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
  have hc2θ : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
  have hsc : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have hs3θ : Real.sin (3 * θ) = Real.sin θ * (4 * Real.cos θ ^ 2 - 1) := by
    rw [Real.sin_three_mul]; linear_combination -4 * Real.sin θ * hsc
  have hc3θ : Real.cos (3 * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := Real.cos_three_mul θ
  have hs4θ : Real.sin (4 * θ) = Real.sin θ * (8 * Real.cos θ ^ 3 - 4 * Real.cos θ) := by
    have h4 : (4 * θ : ℝ) = 2 * (2 * θ) := by ring
    rw [h4, Real.sin_two_mul, hs2θ, hc2θ]; ring
  have hc4θ : Real.cos (4 * θ) = 8 * Real.cos θ ^ 4 - 8 * Real.cos θ ^ 2 + 1 := by
    have h4 : (4 * θ : ℝ) = 2 * (2 * θ) := by ring
    rw [h4, Real.cos_two_mul, hc2θ]; ring
  rw [hs1', hs2', hs3', hs4', hs2θ, hc2θ, hs3θ, hc3θ, hs4θ, hc4θ]
  ring

/-- First Figure 3 amplitude polynomial `(1 + u² + u⁴ + u⁶) u`. -/
@[expose] def fig3C1 (u : ℝ) : ℝ := (1 + u ^ 2 + u ^ 4 + u ^ 6) * u

/-- Second Figure 3 amplitude polynomial `(1 + u² + u⁴) u²`. -/
@[expose] def fig3C2 (u : ℝ) : ℝ := (1 + u ^ 2 + u ^ 4) * u ^ 2

/-- Third Figure 3 amplitude polynomial `(1 + u²) u³`. -/
@[expose] def fig3C3 (u : ℝ) : ℝ := (1 + u ^ 2) * u ^ 3

/-- Fourth Figure 3 amplitude polynomial `u⁴`. -/
@[expose] def fig3C4 (u : ℝ) : ℝ := u ^ 4

/-- Parameterized `sin θ`-coefficient polynomial for the Figure 3 derivative. -/
@[expose] noncomputable def fig3AVal (X : ℝ) (a : Fin 5 → ℝ) (c : ℝ) : ℝ :=
  let s0 (f : ℝ → ℝ) := f (a 4 * a 0) + 2 * f (a 4 * a 1) + 2 * f (a 4 * a 3)
  let s1 (f : ℝ → ℝ) := 2 * f (a 4 * a 0) + 2 * f (a 4 * a 1) + f (a 4 * a 2)
  let s3 (f : ℝ → ℝ) := f (a 4 * a 1) + 2 * f (a 4 * a 2) + 2 * f (a 4 * a 3)
  let s4 (f : ℝ → ℝ) := 2 * f (a 4 * a 0) + 2 * f (a 4 * a 2) + f (a 4 * a 3)
  (-2 * (s0 fig3C1 + (s1 fig3C1 + s4 fig3C1) * X + s3 fig3C1 * (-X - 1 / 2))) * 1 +
    (-4 * (s0 fig3C2 + (s1 fig3C2 + s4 fig3C2) * (-X - 1 / 2) + s3 fig3C2 * X)) * (2 * c) +
    (-6 * (s0 fig3C3 + (s1 fig3C3 + s4 fig3C3) * (-X - 1 / 2) + s3 fig3C3 * X)) *
      (4 * c ^ 2 - 1) +
    (-8 * (s0 fig3C4 + (s1 fig3C4 + s4 fig3C4) * X + s3 fig3C4 * (-X - 1 / 2))) *
      (8 * c ^ 3 - 4 * c)

/-- Exact `sin θ`-coefficient polynomial evaluated at `cos(2π/5)`. -/
@[expose] noncomputable def fig3A (a : Fin 5 → ℝ) (c : ℝ) : ℝ :=
  fig3AVal (Real.cos (2 * Real.pi / 5)) a c

/-- Linear sensitivity of `fig3AVal` with respect to `X`. -/
@[expose] noncomputable def fig3AX (a : Fin 5 → ℝ) (c : ℝ) : ℝ :=
  let s1 (f : ℝ → ℝ) := 2 * f (a 4 * a 0) + 2 * f (a 4 * a 1) + f (a 4 * a 2)
  let s3 (f : ℝ → ℝ) := f (a 4 * a 1) + 2 * f (a 4 * a 2) + 2 * f (a 4 * a 3)
  let s4 (f : ℝ → ℝ) := 2 * f (a 4 * a 0) + 2 * f (a 4 * a 2) + f (a 4 * a 3)
  (-2 * (s1 fig3C1 + s4 fig3C1 - s3 fig3C1)) +
    4 * (s1 fig3C2 + s4 fig3C2 - s3 fig3C2) * (2 * c) +
    6 * (s1 fig3C3 + s4 fig3C3 - s3 fig3C3) * (4 * c ^ 2 - 1) -
    8 * (s1 fig3C4 + s4 fig3C4 - s3 fig3C4) * (8 * c ^ 3 - 4 * c)

/-- Parameterized constant-in-`sin θ` polynomial for the Figure 3 derivative. -/
@[expose] noncomputable def fig3BVal (Y Y2 : ℝ) (a : Fin 5 → ℝ) (c : ℝ) : ℝ :=
  let s1 (f : ℝ → ℝ) := 2 * f (a 4 * a 0) + 2 * f (a 4 * a 1) + f (a 4 * a 2)
  let s3 (f : ℝ → ℝ) := f (a 4 * a 1) + 2 * f (a 4 * a 2) + 2 * f (a 4 * a 3)
  let s4 (f : ℝ → ℝ) := 2 * f (a 4 * a 0) + 2 * f (a 4 * a 2) + f (a 4 * a 3)
  (2 * ((s1 fig3C1 - s4 fig3C1) * Y - s3 fig3C1 * Y2)) * c +
    (4 * ((s1 fig3C2 - s4 fig3C2) * Y2 + s3 fig3C2 * Y)) * (2 * c ^ 2 - 1) +
    (6 * ((s1 fig3C3 - s4 fig3C3) * (-Y2) - s3 fig3C3 * Y)) * (4 * c ^ 3 - 3 * c) +
    (8 * ((s1 fig3C4 - s4 fig3C4) * (-Y) + s3 fig3C4 * Y2)) * (8 * c ^ 4 - 8 * c ^ 2 + 1)

/-- Exact `fig3BVal` evaluated at `sin(2π/5)` and `sin(4π/5)`. -/
@[expose] noncomputable def fig3B (a : Fin 5 → ℝ) (c : ℝ) : ℝ :=
  fig3BVal (Real.sin (2 * Real.pi / 5)) (Real.sin (4 * Real.pi / 5)) a c

/-- Linear sensitivity of `fig3BVal` with respect to `Y`. -/
@[expose] noncomputable def fig3BY (a : Fin 5 → ℝ) (c : ℝ) : ℝ :=
  let s1 (f : ℝ → ℝ) := 2 * f (a 4 * a 0) + 2 * f (a 4 * a 1) + f (a 4 * a 2)
  let s3 (f : ℝ → ℝ) := f (a 4 * a 1) + 2 * f (a 4 * a 2) + 2 * f (a 4 * a 3)
  let s4 (f : ℝ → ℝ) := 2 * f (a 4 * a 0) + 2 * f (a 4 * a 2) + f (a 4 * a 3)
  2 * (s1 fig3C1 - s4 fig3C1) * c + 4 * s3 fig3C2 * (2 * c ^ 2 - 1) -
    6 * s3 fig3C3 * (4 * c ^ 3 - 3 * c) -
    8 * (s1 fig3C4 - s4 fig3C4) * (8 * c ^ 4 - 8 * c ^ 2 + 1)

/-- Linear sensitivity of `fig3BVal` with respect to `Y2`. -/
@[expose] noncomputable def fig3BY2 (a : Fin 5 → ℝ) (c : ℝ) : ℝ :=
  let s1 (f : ℝ → ℝ) := 2 * f (a 4 * a 0) + 2 * f (a 4 * a 1) + f (a 4 * a 2)
  let s3 (f : ℝ → ℝ) := f (a 4 * a 1) + 2 * f (a 4 * a 2) + 2 * f (a 4 * a 3)
  let s4 (f : ℝ → ℝ) := 2 * f (a 4 * a 0) + 2 * f (a 4 * a 2) + f (a 4 * a 3)
  (-2) * s3 fig3C1 * c + 4 * (s1 fig3C2 - s4 fig3C2) * (2 * c ^ 2 - 1) -
    6 * (s1 fig3C3 - s4 fig3C3) * (4 * c ^ 3 - 3 * c) +
    8 * s3 fig3C4 * (8 * c ^ 4 - 8 * c ^ 2 + 1)

/-- First-order Taylor splitting of `fig3A` around `X₀ = 3090 / 10000`. -/
theorem fig3A_split (a : Fin 5 → ℝ) (c : ℝ) :
    fig3A a c =
      fig3AVal (3090 / 10000) a c + (Real.cos (2 * Real.pi / 5) - 3090 / 10000) * fig3AX a c := by
  dsimp only [fig3A, fig3AVal, fig3AX]
  ring

/-- First-order Taylor splitting of `fig3B` around `Y₀ = 9510 / 10000` and `Y₂₀ = 5876 / 10000`. -/
theorem fig3B_split (a : Fin 5 → ℝ) (c : ℝ) :
    fig3B a c =
      fig3BVal (9510 / 10000) (5876 / 10000) a c +
        (Real.sin (2 * Real.pi / 5) - 9510 / 10000) * fig3BY a c +
        (Real.sin (4 * Real.pi / 5) - 5876 / 10000) * fig3BY2 a c := by
  dsimp only [fig3B, fig3BVal, fig3BY, fig3BY2]
  ring

private lemma prod_abs_le {x y A B : ℝ} (hx : -A ≤ x ∧ x ≤ A) (hy : -B ≤ y ∧ y ≤ B) :
    -(A * B) ≤ x * y ∧ x * y ≤ A * B := by
  constructor <;> nlinarith only [hx.1, hx.2, hy.1, hy.2]

/-- Uniform error-sensitivity bounds on `fig3AX`, `fig3BY`, `fig3BY2` when `a i ∈ [0, 1]`,
`a 4 ≤ 3 / 5`, and `c ∈ [-1, 0]`. -/
theorem fig3_err_bounds_of_le_three_fifths {a : Fin 5 → ℝ}
    (ha_nn : ∀ i, 0 ≤ a i) (ha_le : ∀ i, a i ≤ 1) (ha4 : a 4 ≤ 3 / 5)
    {c : ℝ} (hc_lo : -1 ≤ c) (hc_hi : c ≤ 0) :
    (-250 ≤ fig3AX a c ∧ fig3AX a c ≤ 250) ∧
      (-100 ≤ fig3BY a c ∧ fig3BY a c ≤ 100) ∧
      (-100 ≤ fig3BY2 a c ∧ fig3BY2 a c ≤ 100) := by
  have hv_bd (i : Fin 5) : 0 ≤ a 4 * a i ∧ a 4 * a i ≤ 3 / 5 :=
    ⟨mul_nonneg (ha_nn 4) (ha_nn i), by nlinarith only [ha4, ha_le i, ha_nn i, ha_nn 4]⟩
  have hC1 (i : Fin 5) : 0 ≤ fig3C1 (a 4 * a i) ∧ fig3C1 (a 4 * a i) ≤ 1 := by
    have ⟨hv0, hv1⟩ := hv_bd i
    set v := a 4 * a i
    have hv2 : v ^ 2 ≤ 9 / 25 := by nlinarith
    have hv4 : v ^ 4 ≤ 81 / 625 := by nlinarith
    have hv6 : v ^ 6 ≤ 729 / 15625 := by nlinarith
    exact ⟨by dsimp [fig3C1]; positivity, by dsimp [fig3C1]; nlinarith⟩
  have hC2 (i : Fin 5) : 0 ≤ fig3C2 (a 4 * a i) ∧ fig3C2 (a 4 * a i) ≤ 3 / 5 := by
    have ⟨hv0, hv1⟩ := hv_bd i
    set v := a 4 * a i
    have hv2 : v ^ 2 ≤ 9 / 25 := by nlinarith
    have hv4 : v ^ 4 ≤ 81 / 625 := by nlinarith
    exact ⟨by dsimp [fig3C2]; positivity, by dsimp [fig3C2]; nlinarith⟩
  have hC3 (i : Fin 5) : 0 ≤ fig3C3 (a 4 * a i) ∧ fig3C3 (a 4 * a i) ≤ 1 / 3 := by
    have ⟨hv0, hv1⟩ := hv_bd i
    set v := a 4 * a i
    have hv2 : v ^ 2 ≤ 9 / 25 := by nlinarith
    have hv3 : v ^ 3 ≤ 27 / 125 := by nlinarith
    exact ⟨by dsimp [fig3C3]; positivity, by dsimp [fig3C3]; nlinarith⟩
  have hC4 (i : Fin 5) : 0 ≤ fig3C4 (a 4 * a i) ∧ fig3C4 (a 4 * a i) ≤ 1 / 7 := by
    have ⟨hv0, hv1⟩ := hv_bd i
    set v := a 4 * a i
    have hv2 : v ^ 2 ≤ 9 / 25 := by nlinarith
    have hv4 : v ^ 4 ≤ 81 / 625 := by nlinarith
    exact ⟨by dsimp [fig3C4]; positivity, by dsimp [fig3C4]; linarith⟩
  have hc2 : 0 ≤ c ^ 2 ∧ c ^ 2 ≤ 1 := ⟨sq_nonneg c, by nlinarith⟩
  have hc3 : -1 ≤ c ^ 3 ∧ c ^ 3 ≤ 0 := ⟨by nlinarith, by nlinarith⟩
  have hp1 : -1 ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ 1 := ⟨by norm_num, by norm_num⟩
  have hp2 : -2 ≤ 2 * c ∧ 2 * c ≤ 2 := ⟨by linarith, by linarith⟩
  have hp3 : -3 ≤ 4 * c ^ 2 - 1 ∧ 4 * c ^ 2 - 1 ≤ 3 := ⟨by linarith, by linarith⟩
  have hp4 : -8 ≤ 8 * c ^ 3 - 4 * c ∧ 8 * c ^ 3 - 4 * c ≤ 8 := ⟨by linarith, by linarith⟩
  have hq1 : -1 ≤ c ∧ c ≤ 1 := ⟨hc_lo, by linarith⟩
  have hq2 : -1 ≤ 2 * c ^ 2 - 1 ∧ 2 * c ^ 2 - 1 ≤ 1 := ⟨by linarith, by linarith⟩
  have hq3 : -4 ≤ 4 * c ^ 3 - 3 * c ∧ 4 * c ^ 3 - 3 * c ≤ 4 := ⟨by linarith, by linarith⟩
  have hq4 : -1 ≤ 8 * c ^ 4 - 8 * c ^ 2 + 1 ∧ 8 * c ^ 4 - 8 * c ^ 2 + 1 ≤ 1 := by
    have hsq : 8 * c ^ 4 - 8 * c ^ 2 + 1 = 2 * (2 * c ^ 2 - 1) ^ 2 - 1 := by ring
    have h2 : (2 * c ^ 2 - 1) ^ 2 ≤ 1 := by nlinarith
    have h0 : 0 ≤ (2 * c ^ 2 - 1) ^ 2 := sq_nonneg _
    constructor <;> linarith
  have hs1 (f : ℝ → ℝ) (B : ℝ) (hf : ∀ i, 0 ≤ f (a 4 * a i) ∧ f (a 4 * a i) ≤ B) :
      0 ≤ 2 * f (a 4 * a 0) + 2 * f (a 4 * a 1) + f (a 4 * a 2) ∧
        2 * f (a 4 * a 0) + 2 * f (a 4 * a 1) + f (a 4 * a 2) ≤ 5 * B :=
    ⟨by linarith [(hf 0).1, (hf 1).1, (hf 2).1], by linarith [(hf 0).2, (hf 1).2, (hf 2).2]⟩
  have hs3 (f : ℝ → ℝ) (B : ℝ) (hf : ∀ i, 0 ≤ f (a 4 * a i) ∧ f (a 4 * a i) ≤ B) :
      0 ≤ f (a 4 * a 1) + 2 * f (a 4 * a 2) + 2 * f (a 4 * a 3) ∧
        f (a 4 * a 1) + 2 * f (a 4 * a 2) + 2 * f (a 4 * a 3) ≤ 5 * B :=
    ⟨by linarith [(hf 1).1, (hf 2).1, (hf 3).1], by linarith [(hf 1).2, (hf 2).2, (hf 3).2]⟩
  have hs4 (f : ℝ → ℝ) (B : ℝ) (hf : ∀ i, 0 ≤ f (a 4 * a i) ∧ f (a 4 * a i) ≤ B) :
      0 ≤ 2 * f (a 4 * a 0) + 2 * f (a 4 * a 2) + f (a 4 * a 3) ∧
        2 * f (a 4 * a 0) + 2 * f (a 4 * a 2) + f (a 4 * a 3) ≤ 5 * B :=
    ⟨by linarith [(hf 0).1, (hf 2).1, (hf 3).1], by linarith [(hf 0).2, (hf 2).2, (hf 3).2]⟩
  have mk_a {s1 s3 s4 B : ℝ} (hB : 0 ≤ B) (h1 : 0 ≤ s1 ∧ s1 ≤ 5 * B)
      (h3 : 0 ≤ s3 ∧ s3 ≤ 5 * B) (h4 : 0 ≤ s4 ∧ s4 ≤ 5 * B) :
      -(10 * B) ≤ s1 + s4 - s3 ∧ s1 + s4 - s3 ≤ 10 * B := ⟨by linarith, by linarith⟩
  have mk_d {s1 s4 B : ℝ} (h1 : 0 ≤ s1 ∧ s1 ≤ 5 * B) (h4 : 0 ≤ s4 ∧ s4 ≤ 5 * B) :
      -(5 * B) ≤ s1 - s4 ∧ s1 - s4 ≤ 5 * B := ⟨by linarith, by linarith⟩
  have mk_s {s3 B : ℝ} (hB : 0 ≤ B) (h3 : 0 ≤ s3 ∧ s3 ≤ 5 * B) :
      -(5 * B) ≤ s3 ∧ s3 ≤ 5 * B := ⟨by linarith, h3.2⟩
  have h1_1 := hs1 fig3C1 1 hC1; have h3_1 := hs3 fig3C1 1 hC1; have h4_1 := hs4 fig3C1 1 hC1
  have h1_2 := hs1 fig3C2 (3 / 5) hC2; have h3_2 := hs3 fig3C2 (3 / 5) hC2
  have h4_2 := hs4 fig3C2 (3 / 5) hC2
  have h1_3 := hs1 fig3C3 (1 / 3) hC3; have h3_3 := hs3 fig3C3 (1 / 3) hC3
  have h4_3 := hs4 fig3C3 (1 / 3) hC3
  have h1_4 := hs1 fig3C4 (1 / 7) hC4; have h3_4 := hs3 fig3C4 (1 / 7) hC4
  have h4_4 := hs4 fig3C4 (1 / 7) hC4
  have ha1 := mk_a (by norm_num) h1_1 h3_1 h4_1
  have ha2 := prod_abs_le (mk_a (by norm_num) h1_2 h3_2 h4_2) hp2
  have ha3 := prod_abs_le (mk_a (by norm_num) h1_3 h3_3 h4_3) hp3
  have ha4' := prod_abs_le (mk_a (by norm_num) h1_4 h3_4 h4_4) hp4
  have hb1 := prod_abs_le (mk_d h1_1 h4_1) hq1
  have hb2 := prod_abs_le (mk_s (by norm_num) h3_2) hq2
  have hb3 := prod_abs_le (mk_s (by norm_num) h3_3) hq3
  have hb4 := prod_abs_le (mk_d h1_4 h4_4) hq4
  have hc1' := prod_abs_le (mk_s (by norm_num) h3_1) hq1
  have hc2' := prod_abs_le (mk_d h1_2 h4_2) hq2
  have hc3' := prod_abs_le (mk_d h1_3 h4_3) hq3
  have hc4' := prod_abs_le (mk_s (by norm_num) h3_4) hq4
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [fig3AX]
    exact ⟨by linarith only [ha1.1, ha1.2, ha2.1, ha2.2, ha3.1, ha3.2, ha4'.1, ha4'.2],
      by linarith only [ha1.1, ha1.2, ha2.1, ha2.2, ha3.1, ha3.2, ha4'.1, ha4'.2]⟩
  · dsimp only [fig3BY]
    exact ⟨by linarith only [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hb4.1, hb4.2],
      by linarith only [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2, hb4.1, hb4.2]⟩
  · dsimp only [fig3BY2]
    exact ⟨by linarith only [hc1'.1, hc1'.2, hc2'.1, hc2'.2, hc3'.1, hc3'.2, hc4'.1, hc4'.2],
      by linarith only [hc1'.1, hc1'.2, hc2'.1, hc2'.2, hc3'.1, hc3'.2, hc4'.1, hc4'.2]⟩

/-- Integer-scaled `fig3C1 (n / 200)` multiplied by `200 ^ 7`. -/
@[expose] def fig3C1Z (n : ℤ) : ℤ :=
  (200 ^ 6 + 200 ^ 4 * n ^ 2 + 200 ^ 2 * n ^ 4 + n ^ 6) * n

/-- Integer-scaled `fig3C2 (n / 200)` multiplied by `200 ^ 7`. -/
@[expose] def fig3C2Z (n : ℤ) : ℤ := (200 ^ 4 + 200 ^ 2 * n ^ 2 + n ^ 4) * n ^ 2 * 200

/-- Integer-scaled `fig3C3 (n / 200)` multiplied by `200 ^ 7`. -/
@[expose] def fig3C3Z (n : ℤ) : ℤ := (200 ^ 2 + n ^ 2) * n ^ 3 * 200 ^ 2

/-- Integer-scaled `fig3C4 (n / 200)` multiplied by `200 ^ 7`. -/
@[expose] def fig3C4Z (n : ℤ) : ℤ := n ^ 4 * 200 ^ 3

/-- Exact integer-scaled cubic polynomial coefficients of `fig3AVal (3090 / 10000) a (-u)`. -/
@[expose] def fig3ACoeffsZ (n0 n1 n2 n3 : ℤ) : ℤ × ℤ × ℤ × ℤ :=
  let s0 (f : ℤ → ℤ) := f n0 + 2 * f n1 + 2 * f n3
  let s1 (f : ℤ → ℤ) := 2 * f n0 + 2 * f n1 + f n2
  let s3 (f : ℤ → ℤ) := f n1 + 2 * f n2 + 2 * f n3
  let s4 (f : ℤ → ℤ) := 2 * f n0 + 2 * f n2 + f n3
  let Ac1 := 10000 * s0 fig3C1Z + 3090 * (s1 fig3C1Z + s4 fig3C1Z) - 8090 * s3 fig3C1Z
  let Ac2 := 10000 * s0 fig3C2Z - 8090 * (s1 fig3C2Z + s4 fig3C2Z) + 3090 * s3 fig3C2Z
  let Ac3 := 10000 * s0 fig3C3Z - 8090 * (s1 fig3C3Z + s4 fig3C3Z) + 3090 * s3 fig3C3Z
  let Ac4 := 10000 * s0 fig3C4Z + 3090 * (s1 fig3C4Z + s4 fig3C4Z) - 8090 * s3 fig3C4Z
  (-2 * Ac1 + 6 * Ac3, 8 * Ac2 - 32 * Ac4, -24 * Ac3, 64 * Ac4)

/-- Exact integer-scaled quartic polynomial coefficients of
`-(5876/10000) * fig3AVal (3090/10000) a (-u) + fig3BVal (9510/10000) (5876/10000) a (-u)`. -/
@[expose] def fig3QCoeffsZ (n0 n1 n2 n3 : ℤ) : ℤ × ℤ × ℤ × ℤ × ℤ :=
  let a := fig3ACoeffsZ n0 n1 n2 n3
  let s1 (f : ℤ → ℤ) := 2 * f n0 + 2 * f n1 + f n2
  let s3 (f : ℤ → ℤ) := f n1 + 2 * f n2 + 2 * f n3
  let s4 (f : ℤ → ℤ) := 2 * f n0 + 2 * f n2 + f n3
  let By1 := 9510 * (s1 fig3C1Z - s4 fig3C1Z) - 5876 * s3 fig3C1Z
  let By2 := 5876 * (s1 fig3C2Z - s4 fig3C2Z) + 9510 * s3 fig3C2Z
  let By3 := -5876 * (s1 fig3C3Z - s4 fig3C3Z) - 9510 * s3 fig3C3Z
  let By4 := -9510 * (s1 fig3C4Z - s4 fig3C4Z) + 5876 * s3 fig3C4Z
  let b0 := -4 * By2 + 8 * By4
  let b1 := -2 * By1 + 18 * By3
  let b2 := 8 * By2 - 64 * By4
  let b3 := -24 * By3
  let b4 := 64 * By4
  (-5876 * a.1 + 10000 * b0, -5876 * a.2.1 + 10000 * b1,
    -5876 * a.2.2.1 + 10000 * b2, -5876 * a.2.2.2 + 10000 * b3, 10000 * b4)

/-- Subinterval integer inequality for `Q0 ≥ 3 / 10` on `[27*k/200, 27*(k+1)/200]`. -/
@[expose] def fig3QStepZ (q : ℤ × ℤ × ℤ × ℤ × ℤ) (D k : ℤ) : Prop :=
  3 * 200 ^ 4 * (10000 * D) ≤
    10 * (200 ^ 4 * q.1 + 200 ^ 3 * (27 * k) * q.2.1 +
      200 ^ 2 * (27 * (k + 1)) ^ 2 * q.2.2.1 + 200 * (27 * k) ^ 3 * q.2.2.2.1 +
      (27 * k) ^ 4 * q.2.2.2.2)

instance (q : ℤ × ℤ × ℤ × ℤ × ℤ) (D k : ℤ) : Decidable (fig3QStepZ q D k) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- Computable integer certificate verifying `A0 ≤ -3` and `Q0 ≥ 3 / 10` on `u ∈ [0, 81/100]`. -/
@[expose] def fig3CheckZ (n0 n1 n2 n3 : ℤ) : Bool :=
  let a := fig3ACoeffsZ n0 n1 n2 n3
  let q := fig3QCoeffsZ n0 n1 n2 n3
  let D : ℤ := 10000 * 200 ^ 7
  decide (0 ≤ a.2.2.1 ∧ 0 ≤ a.2.2.2 ∧ a.1 ≤ -3 * D ∧
    1000000 * a.1 + 81 * (10000 * a.2.1 + 8100 * a.2.2.1 + 6561 * a.2.2.2) ≤ -3000000 * D ∧
    0 ≤ q.2.1 ∧ q.2.2.1 ≤ 0 ∧ 0 ≤ q.2.2.2.1 ∧ 0 ≤ q.2.2.2.2 ∧
    ∀ k : Fin 6, fig3QStepZ q D (k : ℤ))

/-- Translates a verified `fig3CheckZ` integer certificate into bounds on `fig3AVal` and `Q0` for
any `u ∈ [0, 81 / 100]`. -/
theorem fig3_A0_Q0_bounds {a : Fin 5 → ℝ} (n0 n1 n2 n3 : ℤ) {u : ℝ}
    (hn0 : a 4 * a 0 = (n0 : ℝ) / 200) (hn1 : a 4 * a 1 = (n1 : ℝ) / 200)
    (hn2 : a 4 * a 2 = (n2 : ℝ) / 200) (hn3 : a 4 * a 3 = (n3 : ℝ) / 200)
    (hchk : fig3CheckZ n0 n1 n2 n3 = true) (hu_nn : 0 ≤ u) (hu_le : u ≤ 81 / 100) :
    fig3AVal (3090 / 10000) a (-u) ≤ -3 ∧
      (3 / 10 : ℝ) ≤ -(5876 / 10000 : ℝ) * fig3AVal (3090 / 10000) a (-u) +
        fig3BVal (9510 / 10000) (5876 / 10000) a (-u) := by
  have hc1Z (n : ℤ) : fig3C1 ((n : ℝ) / 200) = ((fig3C1Z n : ℤ) : ℝ) / 200 ^ 7 := by
    simp only [fig3C1, fig3C1Z]; push_cast; ring
  have hc2Z (n : ℤ) : fig3C2 ((n : ℝ) / 200) = ((fig3C2Z n : ℤ) : ℝ) / 200 ^ 7 := by
    simp only [fig3C2, fig3C2Z]; push_cast; ring
  have hc3Z (n : ℤ) : fig3C3 ((n : ℝ) / 200) = ((fig3C3Z n : ℤ) : ℝ) / 200 ^ 7 := by
    simp only [fig3C3, fig3C3Z]; push_cast; ring
  have hc4Z (n : ℤ) : fig3C4 ((n : ℝ) / 200) = ((fig3C4Z n : ℤ) : ℝ) / 200 ^ 7 := by
    simp only [fig3C4, fig3C4Z]; push_cast; ring
  set ac := fig3ACoeffsZ n0 n1 n2 n3
  set qc := fig3QCoeffsZ n0 n1 n2 n3
  let D : ℝ := 10000 * (200 : ℝ) ^ 7
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hA0_eq : D * fig3AVal (3090 / 10000) a (-u) =
      (ac.1 : ℝ) + (ac.2.1 : ℝ) * u + (ac.2.2.1 : ℝ) * u ^ 2 + (ac.2.2.2 : ℝ) * u ^ 3 := by
    dsimp only [fig3AVal, ac, fig3ACoeffsZ, D]
    simp_rw [hn0, hn1, hn2, hn3, hc1Z, hc2Z, hc3Z, hc4Z]
    push_cast; ring
  have hQ0_eq : (10000 * D) *
      (-(5876 / 10000 : ℝ) * fig3AVal (3090 / 10000) a (-u) +
        fig3BVal (9510 / 10000) (5876 / 10000) a (-u)) =
      (qc.1 : ℝ) + (qc.2.1 : ℝ) * u + (qc.2.2.1 : ℝ) * u ^ 2 +
        (qc.2.2.2.1 : ℝ) * u ^ 3 + (qc.2.2.2.2 : ℝ) * u ^ 4 := by
    dsimp only [fig3AVal, fig3BVal, qc, fig3QCoeffsZ, fig3ACoeffsZ, D]
    simp_rw [hn0, hn1, hn2, hn3, hc1Z, hc2Z, hc3Z, hc4Z]
    push_cast; ring
  simp only [fig3CheckZ, decide_eq_true_eq] at hchk
  rcases hchk with ⟨ha2z, ha3z, ha0z, haLz, hq1z, hq2z, hq3z, hq4z, hqSteps⟩
  have ha2 : (0 : ℝ) ≤ ac.2.2.1 := by exact_mod_cast ha2z
  have ha3 : (0 : ℝ) ≤ ac.2.2.2 := by exact_mod_cast ha3z
  have ha0 : (ac.1 : ℝ) ≤ -3 * D := by
    have h := (Int.cast_le (R := ℝ)).mpr ha0z
    push_cast at h
    exact h.trans_eq (by dsimp [D]; norm_num)
  have haL : (ac.1 : ℝ) + ((ac.2.1 : ℝ) + (ac.2.2.1 : ℝ) * (81 / 100) +
      (ac.2.2.2 : ℝ) * (81 / 100) ^ 2) * (81 / 100) ≤ -3 * D := by
    have h := (Int.cast_le (R := ℝ)).mpr haLz
    push_cast at h
    calc
      (ac.1 : ℝ) + ((ac.2.1 : ℝ) + (ac.2.2.1 : ℝ) * (81 / 100) +
          (ac.2.2.2 : ℝ) * (81 / 100) ^ 2) * (81 / 100) =
          (1000000 * (ac.1 : ℝ) + 81 * (10000 * (ac.2.1 : ℝ) + 8100 * (ac.2.2.1 : ℝ) +
            6561 * (ac.2.2.2 : ℝ))) / 1000000 := by ring
      _ ≤ (-3000000 * ((10000 : ℝ) * 200 ^ 7)) / 1000000 :=
          div_le_div_of_nonneg_right (h.trans_eq (by norm_num)) (by norm_num)
      _ = -3 * D := by dsimp [D]; ring
  have hq1 : (0 : ℝ) ≤ qc.2.1 := by exact_mod_cast hq1z
  have hq2 : (qc.2.2.1 : ℝ) ≤ 0 := by exact_mod_cast hq2z
  have hq3 : (0 : ℝ) ≤ qc.2.2.2.1 := by exact_mod_cast hq3z
  have hq4 : (0 : ℝ) ≤ qc.2.2.2.2 := by exact_mod_cast hq4z
  have hu2_le : u ^ 2 ≤ (81 / 100 : ℝ) ^ 2 := by nlinarith only [hu_nn, hu_le]
  have hA0_scaled : (ac.1 : ℝ) + (ac.2.1 : ℝ) * u + (ac.2.2.1 : ℝ) * u ^ 2 +
      (ac.2.2.2 : ℝ) * u ^ 3 ≤ -3 * D := by
    have hfact : (ac.1 : ℝ) + (ac.2.1 : ℝ) * u + (ac.2.2.1 : ℝ) * u ^ 2 +
        (ac.2.2.2 : ℝ) * u ^ 3 =
        (ac.1 : ℝ) + u * ((ac.2.1 : ℝ) + (ac.2.2.1 : ℝ) * u + (ac.2.2.2 : ℝ) * u ^ 2) := by ring
    have hslope : (ac.2.1 : ℝ) + (ac.2.2.1 : ℝ) * u + (ac.2.2.2 : ℝ) * u ^ 2 ≤
        (ac.2.1 : ℝ) + (ac.2.2.1 : ℝ) * (81 / 100) + (ac.2.2.2 : ℝ) * (81 / 100) ^ 2 := by
      nlinarith only [ha2, ha3, hu_le, hu2_le]
    have h1 := mul_le_mul_of_nonneg_left hslope hu_nn
    rw [hfact]
    by_cases hm : 0 ≤ (ac.2.1 : ℝ) + (ac.2.2.1 : ℝ) * (81 / 100) + (ac.2.2.2 : ℝ) * (81 / 100) ^ 2
    · have h2 := mul_le_mul_of_nonneg_right hu_le hm
      linarith only [h1, h2, haL]
    · have hm' : (ac.2.1 : ℝ) + (ac.2.2.1 : ℝ) * (81 / 100) +
          (ac.2.2.2 : ℝ) * (81 / 100) ^ 2 ≤ 0 := le_of_not_ge hm
      have h2 := mul_nonpos_of_nonneg_of_nonpos hu_nn hm'
      linarith only [h1, h2, ha0]
  have hk_step (k : Fin 6) (hlo : 27 * (k.val : ℝ) / 200 ≤ u)
      (hhi : u ≤ 27 * ((k.val : ℝ) + 1) / 200) :
      (3 / 10 : ℝ) * (10000 * D) ≤
        (qc.1 : ℝ) + (qc.2.1 : ℝ) * u + (qc.2.2.1 : ℝ) * u ^ 2 +
          (qc.2.2.2.1 : ℝ) * u ^ 3 + (qc.2.2.2.2 : ℝ) * u ^ 4 := by
    let lo : ℝ := 27 * (k.val : ℝ) / 200
    let hi : ℝ := 27 * ((k.val : ℝ) + 1) / 200
    have hlo' : lo ≤ u := hlo
    have hhi' : u ≤ hi := hhi
    have hlo_nn : 0 ≤ lo := by dsimp [lo]; positivity
    have hu_sq_hi : u ^ 2 ≤ hi ^ 2 := by nlinarith only [hu_nn, hhi']
    have hlo_cu : lo ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ hlo_nn hlo' 3
    have hlo_qu : lo ^ 4 ≤ u ^ 4 := pow_le_pow_left₀ hlo_nn hlo' 4
    have ht1 : (qc.2.1 : ℝ) * lo ≤ (qc.2.1 : ℝ) * u := by nlinarith only [hq1, hlo']
    have ht2 : (qc.2.2.1 : ℝ) * hi ^ 2 ≤ (qc.2.2.1 : ℝ) * u ^ 2 := by
      nlinarith only [hq2, hu_sq_hi]
    have ht3 : (qc.2.2.2.1 : ℝ) * lo ^ 3 ≤ (qc.2.2.2.1 : ℝ) * u ^ 3 := by
      nlinarith only [hq3, hlo_cu]
    have ht4 : (qc.2.2.2.2 : ℝ) * lo ^ 4 ≤ (qc.2.2.2.2 : ℝ) * u ^ 4 := by
      nlinarith only [hq4, hlo_qu]
    have hstep :
        (3 : ℝ) * 200 ^ 4 * (10000 * ((10000 : ℝ) * 200 ^ 7)) ≤
          10 * (200 ^ 4 * (qc.1 : ℝ) + 200 ^ 3 * (27 * (k.val : ℝ)) * (qc.2.1 : ℝ) +
            200 ^ 2 * (27 * ((k.val : ℝ) + 1)) ^ 2 * (qc.2.2.1 : ℝ) +
            200 * (27 * (k.val : ℝ)) ^ 3 * (qc.2.2.2.1 : ℝ) +
            (27 * (k.val : ℝ)) ^ 4 * (qc.2.2.2.2 : ℝ)) := by
      have h := (Int.cast_le (R := ℝ)).mpr (hqSteps k)
      push_cast at h
      exact le_trans (le_of_eq (by norm_num)) (h.trans_eq (by ring))
    have hlo_eq :
        (3 / 10 : ℝ) * (10000 * D) ≤
          (qc.1 : ℝ) + (qc.2.1 : ℝ) * lo + (qc.2.2.1 : ℝ) * hi ^ 2 +
            (qc.2.2.2.1 : ℝ) * lo ^ 3 + (qc.2.2.2.2 : ℝ) * lo ^ 4 := by
      calc
        (3 / 10 : ℝ) * (10000 * D) =
            (3 * 200 ^ 4 * (10000 * ((10000 : ℝ) * 200 ^ 7))) / (10 * 200 ^ 4) := by
          dsimp [D]; ring
        _ ≤ (10 * (200 ^ 4 * (qc.1 : ℝ) + 200 ^ 3 * (27 * (k.val : ℝ)) * (qc.2.1 : ℝ) +
              200 ^ 2 * (27 * ((k.val : ℝ) + 1)) ^ 2 * (qc.2.2.1 : ℝ) +
              200 * (27 * (k.val : ℝ)) ^ 3 * (qc.2.2.2.1 : ℝ) +
              (27 * (k.val : ℝ)) ^ 4 * (qc.2.2.2.2 : ℝ))) / (10 * 200 ^ 4) :=
            div_le_div_of_nonneg_right hstep (by norm_num)
        _ = (qc.1 : ℝ) + (qc.2.1 : ℝ) * lo + (qc.2.2.1 : ℝ) * hi ^ 2 +
              (qc.2.2.2.1 : ℝ) * lo ^ 3 + (qc.2.2.2.2 : ℝ) * lo ^ 4 := by
          dsimp [lo, hi]; ring
    linarith only [hlo_eq, ht1, ht2, ht3, ht4]
  have hQ0_scaled : (3 / 10 : ℝ) * (10000 * D) ≤
      (qc.1 : ℝ) + (qc.2.1 : ℝ) * u + (qc.2.2.1 : ℝ) * u ^ 2 +
        (qc.2.2.2.1 : ℝ) * u ^ 3 + (qc.2.2.2.2 : ℝ) * u ^ 4 := by
    by_cases h0 : u ≤ 27 / 200
    · exact hk_step 0 (by norm_num; linarith) (by norm_num; linarith)
    · by_cases h1 : u ≤ 54 / 200
      · exact hk_step 1 (by norm_num; linarith) (by norm_num; linarith)
      · by_cases h2 : u ≤ 81 / 200
        · exact hk_step 2 (by norm_num; linarith) (by norm_num; linarith)
        · by_cases h3 : u ≤ 108 / 200
          · exact hk_step 3 (by norm_num; linarith) (by norm_num; linarith)
          · by_cases h4 : u ≤ 135 / 200
            · exact hk_step 4 (by norm_num; linarith) (by norm_num; linarith)
            · exact hk_step 5 (by norm_num; linarith) (by norm_num; linarith)
  constructor
  · have hle : D * fig3AVal (3090 / 10000) a (-u) ≤ D * (-3) := by
      rw [hA0_eq, mul_comm D (-3)]; exact hA0_scaled
    exact le_of_mul_le_mul_left hle hD_pos
  · have hle : (10000 * D) * (3 / 10) ≤ (10000 * D) *
        (-(5876 / 10000 : ℝ) * fig3AVal (3090 / 10000) a (-u) +
          fig3BVal (9510 / 10000) (5876 / 10000) a (-u)) := by
      rw [hQ0_eq, mul_comm (10000 * D) (3 / 10)]; exact hQ0_scaled
    exact le_of_mul_le_mul_left hle (by positivity)

private lemma hasDerivAt_fig3_root_poly (a₅ b θ : ℝ) (r : Fin 5)
    (c₁ c₂ c₃ c₄ s₁ s₂ s₃ s₄ : ℝ)
    (hc₁ : Real.cos (2 * Real.pi * r.val / 5) = c₁)
    (hs₁ : Real.sin (2 * Real.pi * r.val / 5) = s₁)
    (hc₂ : Real.cos (2 * (2 * Real.pi * r.val / 5)) = c₂)
    (hs₂ : Real.sin (2 * (2 * Real.pi * r.val / 5)) = s₂)
    (hc₃ : Real.cos (3 * (2 * Real.pi * r.val / 5)) = c₃)
    (hs₃ : Real.sin (3 * (2 * Real.pi * r.val / 5)) = s₃)
    (hc₄ : Real.cos (4 * (2 * Real.pi * r.val / 5)) = c₄)
    (hs₄ : Real.sin (4 * (2 * Real.pi * r.val / 5)) = s₄) :
    HasDerivAt
      (fun t ↦ cfhPairKernel 5 (complexOscillator a₅ t) ((b : ℂ) * SimpleGraph.discretePhase r))
      (-2 * (Real.sin θ * (fig3C1 (a₅ * b) * c₁ + 2 * fig3C2 (a₅ * b) * c₂ * (2 * Real.cos θ) +
            3 * fig3C3 (a₅ * b) * c₃ * (4 * Real.cos θ ^ 2 - 1) +
            4 * fig3C4 (a₅ * b) * c₄ * (8 * Real.cos θ ^ 3 - 4 * Real.cos θ)) -
          (fig3C1 (a₅ * b) * s₁ * Real.cos θ +
            2 * fig3C2 (a₅ * b) * s₂ * (2 * Real.cos θ ^ 2 - 1) +
            3 * fig3C3 (a₅ * b) * s₃ * (4 * Real.cos θ ^ 3 - 3 * Real.cos θ) +
            4 * fig3C4 (a₅ * b) * s₄ * (8 * Real.cos θ ^ 4 - 8 * Real.cos θ ^ 2 + 1)))) θ := by
  refine (hasDerivAt_cfhPairKernel_oscillator_scaled_cos a₅ b θ r).congr_deriv ?_
  rw [← fig3_root_sin_expand _ _ _ _ θ (2 * Real.pi * r.val / 5) c₁ c₂ c₃ c₄ s₁ s₂ s₃ s₄
    hc₁ hs₁ hc₂ hs₂ hc₃ hs₃ hc₄ hs₄]
  simp only [fig3C1, fig3C2, fig3C3, fig3C4]

/-- Exact derivative of the row-`5` (`fig3Row4Terms`) interaction sum in `fig3QueensSliceFull`. -/
theorem hasDerivAt_fig3_row4_poly (a : Fin 5 → ℝ) (θ : ℝ) :
    HasDerivAt
      (fun t ↦
        let z := complexOscillator (a 4) t
        let term (b : ℝ) (r₀ r₁ r₂ : Fin 5) : ℝ :=
          cfhPairKernel 5 z ((b : ℂ) * SimpleGraph.discretePhase r₀) +
            2 * cfhPairKernel 5 z ((b : ℂ) * SimpleGraph.discretePhase r₁) +
            2 * cfhPairKernel 5 z ((b : ℂ) * SimpleGraph.discretePhase r₂)
        term (a 0) 0 4 1 + term (a 1) 3 1 0 + term (a 2) 1 3 4 + term (a 3) 4 0 3)
      (Real.sin θ * fig3A a (Real.cos θ) + fig3B a (Real.cos θ)) θ := by
  set X := Real.cos (2 * Real.pi / 5)
  set Y := Real.sin (2 * Real.pi / 5)
  set Y2 := Real.sin (4 * Real.pi / 5)
  have h4eq := cos_two_pi_div_five_bounds.2.1
  have hcos_add2pi (x : ℝ) : Real.cos (2 * Real.pi + x) = Real.cos x := by
    rw [Real.cos_add, Real.cos_two_pi, Real.sin_two_pi]; ring
  have hsin_add2pi (x : ℝ) : Real.sin (2 * Real.pi + x) = Real.sin x := by
    rw [Real.sin_add, Real.sin_two_pi, Real.cos_two_pi]; ring
  have ha0 : (2 * Real.pi * ((0 : Fin 5).val : ℝ) / 5 : ℝ) = 0 := by
    change 2 * Real.pi * ((0 : ℕ) : ℝ) / 5 = 0; simp
  have ha1 : (2 * Real.pi * ((1 : Fin 5).val : ℝ) / 5 : ℝ) = 2 * Real.pi / 5 := by
    change 2 * Real.pi * ((1 : ℕ) : ℝ) / 5 = _; ring
  have ha3 : (2 * Real.pi * ((3 : Fin 5).val : ℝ) / 5 : ℝ) = 6 * Real.pi / 5 := by
    change 2 * Real.pi * ((3 : ℕ) : ℝ) / 5 = _; ring
  have ha4 : (2 * Real.pi * ((4 : Fin 5).val : ℝ) / 5 : ℝ) = 8 * Real.pi / 5 := by
    change 2 * Real.pi * ((4 : ℕ) : ℝ) / 5 = _; ring
  have hd0 (b : ℝ) := hasDerivAt_fig3_root_poly (a 4) b θ 0 1 1 1 1 0 0 0 0
    (by rw [ha0, Real.cos_zero]) (by rw [ha0, Real.sin_zero])
    (by rw [ha0, mul_zero, Real.cos_zero]) (by rw [ha0, mul_zero, Real.sin_zero])
    (by rw [ha0, mul_zero, Real.cos_zero]) (by rw [ha0, mul_zero, Real.sin_zero])
    (by rw [ha0, mul_zero, Real.cos_zero]) (by rw [ha0, mul_zero, Real.sin_zero])
  have hd1 (b : ℝ) := hasDerivAt_fig3_root_poly (a 4) b θ 1 X (-X - 1 / 2) (-X - 1 / 2) X
    Y Y2 (-Y2) (-Y)
    (by rw [ha1]) (by rw [ha1])
    (by rw [ha1, show 2 * (2 * Real.pi / 5) = 4 * Real.pi / 5 by ring, h4eq])
    (by rw [ha1, show 2 * (2 * Real.pi / 5) = 4 * Real.pi / 5 by ring])
    (by rw [ha1, show 3 * (2 * Real.pi / 5) = 2 * Real.pi - 4 * Real.pi / 5 by ring,
      Real.cos_two_pi_sub, h4eq])
    (by rw [ha1, show 3 * (2 * Real.pi / 5) = 2 * Real.pi - 4 * Real.pi / 5 by ring,
      Real.sin_two_pi_sub])
    (by rw [ha1, show 4 * (2 * Real.pi / 5) = 2 * Real.pi - 2 * Real.pi / 5 by ring,
      Real.cos_two_pi_sub])
    (by rw [ha1, show 4 * (2 * Real.pi / 5) = 2 * Real.pi - 2 * Real.pi / 5 by ring,
      Real.sin_two_pi_sub])
  have hd3 (b : ℝ) := hasDerivAt_fig3_root_poly (a 4) b θ 3 (-X - 1 / 2) X X (-X - 1 / 2)
    (-Y2) Y (-Y) Y2
    (by rw [ha3, show (6 * Real.pi / 5 : ℝ) = 2 * Real.pi - 4 * Real.pi / 5 by ring,
      Real.cos_two_pi_sub, h4eq])
    (by rw [ha3, show (6 * Real.pi / 5 : ℝ) = 2 * Real.pi - 4 * Real.pi / 5 by ring,
      Real.sin_two_pi_sub])
    (by rw [ha3, show 2 * (6 * Real.pi / 5) = 2 * Real.pi + 2 * Real.pi / 5 by ring,
      hcos_add2pi])
    (by rw [ha3, show 2 * (6 * Real.pi / 5) = 2 * Real.pi + 2 * Real.pi / 5 by ring,
      hsin_add2pi])
    (by rw [ha3, show 3 * (6 * Real.pi / 5) = 2 * Real.pi + (2 * Real.pi - 2 * Real.pi / 5) by ring,
      hcos_add2pi, Real.cos_two_pi_sub])
    (by rw [ha3, show 3 * (6 * Real.pi / 5) = 2 * Real.pi + (2 * Real.pi - 2 * Real.pi / 5) by ring,
      hsin_add2pi, Real.sin_two_pi_sub])
    (by rw [ha3, show 4 * (6 * Real.pi / 5) = 2 * Real.pi + (2 * Real.pi + 4 * Real.pi / 5) by ring,
      hcos_add2pi, hcos_add2pi, h4eq])
    (by rw [ha3, show 4 * (6 * Real.pi / 5) = 2 * Real.pi + (2 * Real.pi + 4 * Real.pi / 5) by ring,
      hsin_add2pi, hsin_add2pi])
  have hd4 (b : ℝ) := hasDerivAt_fig3_root_poly (a 4) b θ 4 X (-X - 1 / 2) (-X - 1 / 2) X
    (-Y) (-Y2) Y2 Y
    (by rw [ha4, show (8 * Real.pi / 5 : ℝ) = 2 * Real.pi - 2 * Real.pi / 5 by ring,
      Real.cos_two_pi_sub])
    (by rw [ha4, show (8 * Real.pi / 5 : ℝ) = 2 * Real.pi - 2 * Real.pi / 5 by ring,
      Real.sin_two_pi_sub])
    (by rw [ha4, show 2 * (8 * Real.pi / 5) = 2 * Real.pi + (2 * Real.pi - 4 * Real.pi / 5) by ring,
      hcos_add2pi, Real.cos_two_pi_sub, h4eq])
    (by rw [ha4, show 2 * (8 * Real.pi / 5) = 2 * Real.pi + (2 * Real.pi - 4 * Real.pi / 5) by ring,
      hsin_add2pi, Real.sin_two_pi_sub])
    (by rw [ha4, show 3 * (8 * Real.pi / 5) = 2 * Real.pi + (2 * Real.pi + 4 * Real.pi / 5) by ring,
      hcos_add2pi, hcos_add2pi, h4eq])
    (by rw [ha4, show 3 * (8 * Real.pi / 5) = 2 * Real.pi + (2 * Real.pi + 4 * Real.pi / 5) by ring,
      hsin_add2pi, hsin_add2pi])
    (by rw [ha4, show 4 * (8 * Real.pi / 5) =
        2 * Real.pi + (2 * Real.pi + (2 * Real.pi + 2 * Real.pi / 5)) by ring,
      hcos_add2pi, hcos_add2pi, hcos_add2pi])
    (by rw [ha4, show 4 * (8 * Real.pi / 5) =
        2 * Real.pi + (2 * Real.pi + (2 * Real.pi + 2 * Real.pi / 5)) by ring,
      hsin_add2pi, hsin_add2pi, hsin_add2pi])
  have ht0 := ((hd0 (a 0)).add ((hd4 (a 0)).const_mul 2)).add ((hd1 (a 0)).const_mul 2)
  have ht1 := ((hd3 (a 1)).add ((hd1 (a 1)).const_mul 2)).add ((hd0 (a 1)).const_mul 2)
  have ht2 := ((hd1 (a 2)).add ((hd3 (a 2)).const_mul 2)).add ((hd4 (a 2)).const_mul 2)
  have ht3 := ((hd4 (a 3)).add ((hd0 (a 3)).const_mul 2)).add ((hd3 (a 3)).const_mul 2)
  refine (((ht0.add ht1).add ht2).add ht3).congr_deriv ?_
  dsimp only [fig3A, fig3B, fig3AVal, fig3BVal, X, Y, Y2]
  ring

end Papers.arxiv_2201_10595
