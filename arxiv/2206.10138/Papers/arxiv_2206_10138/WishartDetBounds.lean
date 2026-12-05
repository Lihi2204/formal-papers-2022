module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armine Bagyan, Donald Richards,
   "Hoffmann-J{\o}rgensen Inequalities for Random Walks on the Cone of Positive Definite
   Matrices", arXiv:2206.10138, https://arxiv.org/abs/2206.10138. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10138.WishartBounds
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Probability.Distributions.Wishart.Congruence
import TauCeti.Probability.Distributions.Wishart.Determinant
import TauCeti.Probability.Distributions.Wishart.Inverse.Moments
import TauCeti.Probability.Distributions.Wishart.Moments
import TauCeti.Probability.Moments.Determinacy

/-!
# Wishart Determinant Stochastic Dominance and Lower Tail Bounds (Proposition 4.5)

This module completes the unconditional formalization of Proposition 4.5 from Bagyan and
Richards (`arXiv:2206.10138v1`), together with
Gordon's (1989) stochastic dominance theorem for the determinant of a standard Wishart matrix,
an `n`-fold Gauss multiplication formula for `Real.Gamma` via Bohr–Mollerup, and a concrete
intended-domain joint non-vacuity witness on a `2 × 2` Wishart random walk.

## Main declarations

* `Papers.arxiv_2206_10138.gauss_mul_Gamma`: `m`-fold Gauss multiplication formula for
  `Real.Gamma` proved via `Real.eq_Gamma_of_log_convex`.
* `Papers.arxiv_2206_10138.stoGe_chiSquared_det_nonsingularWishartMeasure` and
  `Papers.arxiv_2206_10138.probReal_le_chiSquared_of_isWishartStd`: Gordon (1989, Theorem 4)
  stochastic dominance `m (det X)^{1/m} ≥_st χ^2_{(2a - m - 1)m}`.
* `Papers.arxiv_2206_10138.prob_maxWalkDist_le_inf_prod_chiSquared` and
  `Papers.arxiv_2206_10138.prob_maxWalkDist_le_chiSquared`: Proposition 4.5
  (Eqs. `\label{Un_cdf_bound}` and `\label{Un_cdf_bound_j1}`).
* `Papers.arxiv_2206_10138.stdWishartWalk_joint_witness` and
  `Papers.arxiv_2206_10138.stdWishartWalk_witness_two`: concrete intended-domain joint
  non-vacuity witnesses on `(ℕ → TauCeti.PosDefMatrix m)` (`m = 2, a = 2`).

## Source correspondence

* `main.tex`, Section 4, lines 773–837:
  Proposition 4.5, Eq. `\label{Un_cdf_bound}`,
  Eq. `\label{Un_cdf_bound_j1}`, and Gordon (1989, Ann. Statist., Theorem 4).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped MeasureTheory Matrix ENNReal Topology

namespace Papers.arxiv_2206_10138

/-! ### Part 1: `n`-fold Gauss Multiplication for `Real.Gamma` -/

/-- Product of `1 - exp(2π i k / m)` over `1 ≤ k < m` equals `m`. -/
private lemma prod_Ico_one_sub_exp_two_pi_I {m : ℕ} (hm : 0 < m) :
    ∏ k ∈ Finset.Ico 1 m,
        ((1 : ℂ) - Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ))) =
      (m : ℂ) := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  have hm_ne : m ≠ 0 := hm.ne'
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm_ne
  have hsplit := Polynomial.X_pow_sub_one_eq_prod hm hζ
  have hroots : Polynomial.nthRootsFinset m (1 : ℂ) =
      (Finset.range m).image (fun k : ℕ ↦ ζ ^ k) := by
    ext z
    simp only [Polynomial.nthRootsFinset, Finset.mem_image, Finset.mem_range]
    rw [Multiset.mem_toFinset, hζ.nthRoots_eq (one_pow m)]
    simp only [Multiset.mem_map, Multiset.mem_range, mul_one]
  have hprod_range :
      (∏ η ∈ Polynomial.nthRootsFinset m (1 : ℂ), (Polynomial.X - Polynomial.C η)) =
        ∏ k ∈ Finset.range m, (Polynomial.X - Polynomial.C (ζ ^ k)) := by
    rw [hroots, Finset.prod_image]
    intro a ha b hb hab
    exact hζ.injOn_pow ha hb hab
  have hrange : Finset.range m = insert 0 (Finset.Ico 1 m) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hfact : (Polynomial.X - 1 : Polynomial ℂ) *
      ∏ k ∈ Finset.Ico 1 m, (Polynomial.X - Polynomial.C (ζ ^ k)) =
      (Polynomial.X : Polynomial ℂ) ^ m - 1 := by
    rw [hsplit, hprod_range, hrange, Finset.prod_insert (by simp), pow_zero, map_one]
  have hgeom : (Polynomial.X - 1 : Polynomial ℂ) * ∑ j ∈ Finset.range m, Polynomial.X ^ j =
      (Polynomial.X : Polynomial ℂ) ^ m - 1 := by
    rw [mul_comm]
    exact geom_sum_mul (Polynomial.X : Polynomial ℂ) m
  have hne : (Polynomial.X - 1 : Polynomial ℂ) ≠ 0 := by
    simpa using Polynomial.X_sub_C_ne_zero (1 : ℂ)
  have hpoly : ∏ k ∈ Finset.Ico 1 m, (Polynomial.X - Polynomial.C (ζ ^ k)) =
      ∑ j ∈ Finset.range m, Polynomial.X ^ j :=
    mul_left_cancel₀ hne (hfact.trans hgeom.symm)
  have heval := congrArg (Polynomial.eval (1 : ℂ)) hpoly
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_geom_sum, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one] at heval
  have hterm : ∀ k ∈ Finset.Ico 1 m,
      ((1 : ℂ) - Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ))) =
        1 - ζ ^ k := fun k _ ↦ by
    have hexp : ζ ^ k = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ)) := by
      simp only [ζ, ← Complex.exp_nat_mul]
      congr 1
      ring
    rw [hexp]
  rw [Finset.prod_congr rfl hterm]
  exact heval

/-- Chord-length identity `‖1 - exp(θ i)‖ = 2 sin(θ / 2)` on `[0, 2π]`. -/
private lemma norm_one_sub_exp_ofReal_mul_I {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2 * Real.pi) :
    ‖(1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)‖ = 2 * Real.sin (θ / 2) := by
  have hsin : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsq : ‖(1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    have hre : ((1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)).re = 1 - Real.cos θ := by
      simp [Complex.exp_ofReal_mul_I_re]
    have him : ((1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)).im = -Real.sin θ := by
      simp [Complex.exp_ofReal_mul_I_im]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    have hcos := Real.cos_two_mul' (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at hcos
    nlinarith [Real.sin_sq_add_cos_sq θ, Real.sin_sq_add_cos_sq (θ / 2)]
  nlinarith [norm_nonneg ((1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)), hsin]

/-- Sine product `∏_{k=1}^{m-1} sin(π k / m) = m / 2^{m-1}` for `m ≥ 1`. -/
private lemma prod_Ico_sin_pi_div {m : ℕ} (hm : 0 < m) :
    ∏ k ∈ Finset.Ico 1 m, Real.sin (Real.pi * (k : ℝ) / (m : ℝ)) =
      (m : ℝ) / (2 : ℝ) ^ (m - 1) := by
  have hnorm := congrArg norm (prod_Ico_one_sub_exp_two_pi_I hm)
  rw [Complex.norm_natCast, norm_prod] at hnorm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hterm : ∀ k ∈ Finset.Ico 1 m,
      ‖(1 : ℂ) - Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ))‖ =
        2 * Real.sin (Real.pi * (k : ℝ) / (m : ℝ)) := by
    intro k hk
    have hk_mem := Finset.mem_Ico.mp hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hk_le : (k : ℝ) ≤ m := by exact_mod_cast hk_mem.2.le
    have hθ0 : 0 ≤ 2 * Real.pi * (k : ℝ) / (m : ℝ) := by positivity
    have hθ2 : 2 * Real.pi * (k : ℝ) / (m : ℝ) ≤ 2 * Real.pi := by
      rw [div_le_iff₀ hm_pos]
      nlinarith [Real.pi_pos]
    have hcoe : (2 * Real.pi * Complex.I * (k : ℂ) / (m : ℂ)) =
        (((2 * Real.pi * (k : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [hcoe, norm_one_sub_exp_ofReal_mul_I hθ0 hθ2]
    congr 2
    ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
    Nat.card_Ico] at hnorm
  have hpow_ne : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
  exact eq_div_of_mul_eq hpow_ne (by linarith)

/-- Special normalization `∏_{j=0}^{m-1} Γ((j + 1) / m) = (2π)^{(m-1)/2} / √m`. -/
private lemma prod_Gamma_add_div {m : ℕ} (hm : 0 < m) :
    ∏ j : Fin m, Real.Gamma (((j.1 : ℝ) + 1) / (m : ℝ)) =
      (2 * Real.pi) ^ (((m : ℝ) - 1) / 2) / √(m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hreindex : (∏ j : Fin m, Real.Gamma (((j.1 : ℝ) + 1) / (m : ℝ))) =
      ∏ k ∈ Finset.Ico 1 m, Real.Gamma ((k : ℝ) / (m : ℝ)) := by
    rw [Fin.prod_univ_eq_prod_range (fun j ↦ Real.Gamma (((j : ℝ) + 1) / (m : ℝ))) m]
    have h2 : (∏ j ∈ Finset.range m, Real.Gamma (((j : ℝ) + 1) / (m : ℝ))) =
        ∏ k ∈ Finset.Ico 1 (m + 1), Real.Gamma ((k : ℝ) / (m : ℝ)) :=
      Finset.prod_bij (fun j _ ↦ j + 1)
        (fun j hj ↦ Finset.mem_Ico.mpr ⟨Nat.succ_pos j, Nat.succ_lt_succ (Finset.mem_range.mp hj)⟩)
        (fun _ _ _ _ h ↦ Nat.succ.inj h)
        (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega),
          by have := Finset.mem_Ico.mp hk; omega⟩)
        (fun j _ ↦ by push_cast; rfl)
    have hsplit : Finset.Ico 1 (m + 1) = insert m (Finset.Ico 1 m) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [h2, hsplit, Finset.prod_insert (by simp), div_self hm_pos.ne', Real.Gamma_one, one_mul]
  rw [hreindex]
  set P : ℝ := ∏ k ∈ Finset.Ico 1 m, Real.Gamma ((k : ℝ) / (m : ℝ))
  have hP_pos : 0 < P := Finset.prod_pos fun k hk ↦ Real.Gamma_pos_of_pos
    (div_pos (Nat.cast_pos.mpr (Finset.mem_Ico.mp hk).1) hm_pos)
  have hP_symm : P = ∏ k ∈ Finset.Ico 1 m, Real.Gamma (1 - (k : ℝ) / (m : ℝ)) :=
    Finset.prod_bij (fun k _ ↦ m - k)
      (fun k hk ↦ by have := Finset.mem_Ico.mp hk; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      (fun a ha b hb h ↦ by
        have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; omega)
      (fun k hk ↦ ⟨m - k, by
        have := Finset.mem_Ico.mp hk; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
        by have := Finset.mem_Ico.mp hk; omega⟩)
      (fun k hk ↦ by
        rw [Nat.cast_sub (Finset.mem_Ico.mp hk).2.le]
        congr 1; field_simp [hm_pos.ne']; ring)
  have hP_sq : P ^ 2 = (2 * Real.pi) ^ (m - 1) / (m : ℝ) := by
    calc
      P ^ 2 = (∏ k ∈ Finset.Ico 1 m, Real.Gamma ((k : ℝ) / (m : ℝ))) *
          (∏ k ∈ Finset.Ico 1 m, Real.Gamma (1 - (k : ℝ) / (m : ℝ))) := by
        rw [sq]; conv_rhs => rw [← hP_symm]
      _ = ∏ k ∈ Finset.Ico 1 m, (Real.pi / Real.sin (Real.pi * ((k : ℝ) / (m : ℝ)))) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun k _ ↦ Real.Gamma_mul_Gamma_one_sub _
      _ = Real.pi ^ (m - 1) / ((m : ℝ) / (2 : ℝ) ^ (m - 1)) := by
        rw [Finset.prod_div_distrib, Finset.prod_const, Nat.card_Ico, ← prod_Ico_sin_pi_div hm]
        congr 1; exact Finset.prod_congr rfl fun k _ ↦ by ring_nf
      _ = (2 * Real.pi) ^ (m - 1) / (m : ℝ) := by
        rw [mul_pow, div_div_eq_mul_div, mul_comm (Real.pi ^ (m - 1))]
  set R : ℝ := (2 * Real.pi) ^ (((m : ℝ) - 1) / 2) / √(m : ℝ)
  have hR_sq : R ^ 2 = (2 * Real.pi) ^ (m - 1) / (m : ℝ) := by
    have hpi : 0 < 2 * Real.pi := by positivity
    rw [div_pow, Real.sq_sqrt hm_pos.le,
      ← Real.rpow_natCast ((2 * Real.pi) ^ (((m : ℝ) - 1) / 2)) 2,
      ← Real.rpow_mul hpi.le, show (((m : ℝ) - 1) / 2) * (2 : ℕ) = ((m - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub hm, Nat.cast_one]; norm_num, Real.rpow_natCast]
  nlinarith [hP_pos, show 0 < R by positivity, hP_sq, hR_sq]

/-- Auxiliary Bohr–Mollerup function for Gauss multiplication. -/
private def gaussGammaFn (m : ℕ) (x : ℝ) : ℝ :=
  (m : ℝ) ^ (x - 1 / 2) *
    (∏ j : Fin m, Real.Gamma (x / (m : ℝ) + (j.1 : ℝ) / (m : ℝ))) /
    (2 * Real.pi) ^ (((m : ℝ) - 1) / 2)

private lemma gaussGammaFn_pos {m : ℕ} (hm : 0 < m) {y : ℝ} (hy : 0 < y) :
    0 < gaussGammaFn m y := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine div_pos (mul_pos (Real.rpow_pos_of_pos hm_pos _)
    (Finset.prod_pos fun j _ ↦ Real.Gamma_pos_of_pos ?_)) (by positivity)
  have hj : (0 : ℝ) ≤ j.1 := Nat.cast_nonneg _
  positivity

private lemma gaussGammaFn_one {m : ℕ} (hm : 0 < m) : gaussGammaFn m 1 = 1 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hexp : (m : ℝ) ^ ((1 : ℝ) - 1 / 2) = √(m : ℝ) := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, Real.sqrt_eq_rpow]
  have hprod : (∏ j : Fin m, Real.Gamma ((1 : ℝ) / (m : ℝ) + (j.1 : ℝ) / (m : ℝ))) =
      ∏ j : Fin m, Real.Gamma (((j.1 : ℝ) + 1) / (m : ℝ)) :=
    Finset.prod_congr rfl fun j _ ↦ by ring_nf
  rw [gaussGammaFn, hexp, hprod, prod_Gamma_add_div hm]
  have hsqrt_ne : √(m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
  have hpi_ne : (2 * Real.pi) ^ (((m : ℝ) - 1) / 2) ≠ 0 := by positivity
  field_simp

private lemma gaussGammaFn_add_one {m : ℕ} (hm : 0 < m) {y : ℝ} (hy : 0 < y) :
    gaussGammaFn m (y + 1) = y * gaussGammaFn m y := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let M : ℝ := (m'.succ : ℝ)
  have hm_pos : 0 < M := Nat.cast_pos.mpr (Nat.succ_pos m')
  let h : ℕ → ℝ := fun k ↦ Real.Gamma (y / M + (k : ℝ) / M)
  have hprod_eq : (∏ j : Fin m'.succ, Real.Gamma ((y + 1) / M + (j.1 : ℝ) / M)) =
      ∏ j : Fin m'.succ, h (j.1 + 1) :=
    Finset.prod_congr rfl fun j _ ↦ by simp only [h, Nat.cast_add, Nat.cast_one]; congr 1; ring
  have hm1_eq : h (m' + 1) = (y / M) * h 0 := by
    simp only [h, Nat.cast_zero, zero_div, add_zero]
    have hdiv : ((m' + 1 : ℕ) : ℝ) / M = 1 := by
      simp only [M, Nat.succ_eq_add_one]; exact div_self hm_pos.ne'
    rw [hdiv]
    exact Real.Gamma_add_one (div_pos hy hm_pos).ne'
  have hshift : (∏ j : Fin m'.succ, h (j.1 + 1)) = (y / M) * ∏ j : Fin m'.succ, h j.1 := by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ]
    simp only [Fin.val_castSucc, Fin.val_last, Fin.val_zero, Fin.val_succ, hm1_eq]
    ring
  have hpow : M ^ (y + 1 - 1 / 2) = M * M ^ (y - 1 / 2) := by
    rw [show y + 1 - 1 / 2 = (y - 1 / 2) + 1 by ring, Real.rpow_add hm_pos, Real.rpow_one,
      mul_comm]
  change M ^ (y + 1 - 1 / 2) *
      (∏ j : Fin m'.succ, Real.Gamma ((y + 1) / M + (j.1 : ℝ) / M)) /
      (2 * Real.pi) ^ ((M - 1) / 2) =
    y * (M ^ (y - 1 / 2) *
      (∏ j : Fin m'.succ, Real.Gamma (y / M + (j.1 : ℝ) / M)) /
      (2 * Real.pi) ^ ((M - 1) / 2))
  rw [hprod_eq, hshift, hpow]
  dsimp only [h]
  have hM : M ≠ 0 := hm_pos.ne'
  have hpi : (2 * Real.pi) ^ ((M - 1) / 2) ≠ 0 := by positivity
  field_simp

private lemma convexOn_finset_sum {ι : Type*} {s : Set ℝ} (hs : Convex ℝ s) (t : Finset ι)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ t, ConvexOn ℝ s (f i)) :
    ConvexOn ℝ s (fun x ↦ ∑ i ∈ t, f i x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) hs
  | insert a t ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma log_gaussGammaFn_convexOn {m : ℕ} (hm : 0 < m) :
    ConvexOn ℝ (Set.Ioi 0) (Real.log ∘ gaussGammaFn m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have heq : Set.EqOn (Real.log ∘ gaussGammaFn m)
      (fun x : ℝ ↦ (x - 1 / 2) * Real.log (m : ℝ) +
        (∑ j : Fin m, Real.log (Real.Gamma (x / (m : ℝ) + (j.1 : ℝ) / (m : ℝ)))) -
        Real.log ((2 * Real.pi) ^ (((m : ℝ) - 1) / 2)))
      (Set.Ioi 0) := by
    intro x hx
    have hx' : 0 < x := hx
    have harg : ∀ j : Fin m, 0 < x / (m : ℝ) + (j.1 : ℝ) / (m : ℝ) := fun j ↦ by
      have : (0 : ℝ) ≤ j.1 := Nat.cast_nonneg _; positivity
    have hpow_ne : (m : ℝ) ^ (x - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
    have hprod_ne : (∏ j : Fin m, Real.Gamma (x / (m : ℝ) + (j.1 : ℝ) / (m : ℝ))) ≠ 0 :=
      (Finset.prod_pos fun j _ ↦ Real.Gamma_pos_of_pos (harg j)).ne'
    simp only [Function.comp_apply, gaussGammaFn]
    rw [Real.log_div (mul_ne_zero hpow_ne hprod_ne) (by positivity),
      Real.log_mul hpow_ne hprod_ne, Real.log_rpow hm_pos,
      Real.log_prod fun j _ ↦ (Real.Gamma_pos_of_pos (harg j)).ne']
  refine ConvexOn.congr ?_ heq.symm
  have h1 : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ (x - 1 / 2) * Real.log (m : ℝ)) := by
    rw [show (fun x : ℝ ↦ (x - 1 / 2) * Real.log (m : ℝ)) =
        fun x ↦ Real.log (m : ℝ) * x + (-(1 / 2) * Real.log (m : ℝ)) from funext fun _ ↦ by ring]
    exact ((convexOn_id (convex_Ioi (0 : ℝ))).smul (Real.log_natCast_nonneg m)).add_const _
  have h2 : ConvexOn ℝ (Set.Ioi (0 : ℝ))
      (fun x : ℝ ↦ ∑ j : Fin m, Real.log (Real.Gamma (x / (m : ℝ) + (j.1 : ℝ) / (m : ℝ)))) := by
    refine convexOn_finset_sum (convex_Ioi (0 : ℝ)) Finset.univ fun j _ ↦ ?_
    let A : ℝ →ᵃ[ℝ] ℝ := ((1 / (m : ℝ)) • LinearMap.id (R := ℝ) (M := ℝ)).toAffineMap +
      AffineMap.const ℝ ℝ ((j.1 : ℝ) / (m : ℝ))
    have hA : ∀ x : ℝ, A x = x / (m : ℝ) + (j.1 : ℝ) / (m : ℝ) := fun x ↦ by
      simp only [A, FunLike.coe_add, Pi.add_apply, LinearMap.coe_toAffineMap,
        LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul, AffineMap.const_apply]
      ring
    have hpre : A ⁻¹' Set.Ioi 0 = Set.Ioi (-(j.1 : ℝ)) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioi, hA]
      rw [← add_div, lt_div_iff₀ hm_pos, zero_mul]
      constructor <;> intro h <;> linarith
    have hcomp := Real.convexOn_log_Gamma.comp_affineMap A
    rw [hpre] at hcomp
    refine (hcomp.subset (Set.Ioi_subset_Ioi (by linarith [Nat.cast_nonneg (α := ℝ) j.1]))
      (convex_Ioi _)).congr fun x _ ↦ ?_
    simp only [Function.comp_apply, hA]
  exact ((h1.add h2).add_const (-Real.log ((2 * Real.pi) ^ (((m : ℝ) - 1) / 2)))).congr
    fun x _ ↦ by simp only [Pi.add_apply]; ring

/-- **`m`-fold Gauss multiplication formula for `Real.Gamma`** (proved via Bohr–Mollerup
`Real.eq_Gamma_of_log_convex`): for `m ≥ 1` and `z > 0`,
`∏_{j=0}^{m-1} Γ(z + j / m) = (2π)^{(m-1)/2} m^{1/2 - m z} Γ(m z)`. -/
theorem gauss_mul_Gamma {m : ℕ} (hm : 0 < m) {z : ℝ} (hz : 0 < z) :
    ∏ j : Fin m, Real.Gamma (z + (j.1 : ℝ) / (m : ℝ)) =
      (2 * Real.pi) ^ (((m : ℝ) - 1) / 2) * (m : ℝ) ^ ((1 : ℝ) / 2 - (m : ℝ) * z) *
        Real.Gamma ((m : ℝ) * z) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hbm : gaussGammaFn m ((m : ℝ) * z) = Real.Gamma ((m : ℝ) * z) :=
    Real.eq_Gamma_of_log_convex (log_gaussGammaFn_convexOn hm)
      (fun {_} hy ↦ gaussGammaFn_add_one hm hy) (fun {_} hy ↦ gaussGammaFn_pos hm hy)
      (gaussGammaFn_one hm) (mul_pos hm_pos hz)
  have harg : (fun j : Fin m ↦ Real.Gamma (((m : ℝ) * z) / (m : ℝ) + (j.1 : ℝ) / (m : ℝ))) =
      fun j : Fin m ↦ Real.Gamma (z + (j.1 : ℝ) / (m : ℝ)) :=
    funext fun j ↦ by rw [mul_div_cancel_left₀ _ hm_pos.ne']
  rw [gaussGammaFn, harg] at hbm
  have hpi_ne : (2 * Real.pi) ^ (((m : ℝ) - 1) / 2) ≠ 0 := by positivity
  have hbm' := (div_eq_iff hpi_ne).mp hbm
  have hmul := congrArg ((m : ℝ) ^ ((1 : ℝ) / 2 - (m : ℝ) * z) * ·) hbm'
  rw [← mul_assoc, ← Real.rpow_add hm_pos,
    show (1 : ℝ) / 2 - (m : ℝ) * z + ((m : ℝ) * z - 1 / 2) = 0 by ring,
    Real.rpow_zero, one_mul] at hmul
  rw [hmul]
  ring

/-! ### Part 2: Gordon (1989, Theorem 4) Wishart Determinant Stochastic Dominance -/

/-- For independent Gamma-distributed coordinates matching the Gauss-shifted shapes
`β_k = c + k / m` (`c = a - (m + 1)/2 > 0`), the geometric-mean scaling
`m (2^m ∏_{k=0}^{m-1} Y_k)^{1/m}` has law `chiSquaredMeasure ((2a - m - 1)m)`. -/
private lemma map_scaled_prod_pi_gammaMeasure_eq_chiSquared {m : ℕ} (hm : 0 < m)
    {a : ℝ} (ha : ((m : ℝ) + 1) / 2 < a) :
    (Measure.pi fun k : Fin m ↦
        gammaMeasure (a - ((m : ℝ) + 1) / 2 + (k.1 : ℝ) / (m : ℝ)) 1).map
        (fun y : Fin m → ℝ ↦
          (m : ℝ) * ((2 : ℝ) ^ m * ∏ k : Fin m, y k) ^ ((1 : ℝ) / (m : ℝ))) =
      TauCeti.Probability.chiSquaredMeasure ((2 * a - (m : ℝ) - 1) * (m : ℝ)) := by
  let c : ℝ := a - ((m : ℝ) + 1) / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let β : Fin m → ℝ := fun k ↦ c + (k.1 : ℝ) / (m : ℝ)
  have hβ : ∀ k : Fin m, 0 < β k := fun k ↦ by
    have hk : (0 : ℝ) ≤ k.1 := Nat.cast_nonneg _
    exact add_pos_of_pos_of_nonneg hc (div_nonneg hk hm_pos.le)
  let μH : Measure (Fin m → ℝ) := Measure.pi fun k : Fin m ↦ gammaMeasure (β k) 1
  have _ (k : Fin m) : IsProbabilityMeasure (gammaMeasure (β k) 1) :=
    isProbabilityMeasure_gammaMeasure (hβ k) one_pos
  have hpos_ae : ∀ᵐ y ∂μH, ∀ k : Fin m, 0 < y k := Filter.eventually_all.2 fun k ↦
    (Measure.tendsto_eval_ae_ae (i := k)).eventually
      (TauCeti.Probability.ae_pos_gammaMeasure (β k) 1)
  let φ : (Fin m → ℝ) → ℝ := fun y ↦
    Real.log ((m : ℝ) * (∏ k : Fin m, y k) ^ ((1 : ℝ) / (m : ℝ)))
  have hφ_meas : Measurable φ := by fun_prop
  let ν₁ : Measure ℝ := μH.map φ
  let ν₂ : Measure ℝ := (gammaMeasure ((m : ℝ) * c) 1).map Real.log
  have hmc : 0 < (m : ℝ) * c := mul_pos hm_pos hc
  have _ : IsProbabilityMeasure (gammaMeasure ((m : ℝ) * c) 1) :=
    isProbabilityMeasure_gammaMeasure hmc one_pos
  have _ : IsFiniteMeasure ν₁ := Measure.isFiniteMeasure_map μH φ
  have _ : IsFiniteMeasure ν₂ :=
    Measure.isFiniteMeasure_map (gammaMeasure ((m : ℝ) * c) 1) Real.log
  have hae_exp : ∀ s : ℝ,
      (fun u : ℝ ↦ Real.exp (s * Real.log u)) =ᵐ[gammaMeasure ((m : ℝ) * c) 1] fun u ↦ u ^ s :=
    fun s ↦ (TauCeti.Probability.ae_pos_gammaMeasure ((m : ℝ) * c) 1).mono fun u hu ↦ by
      dsimp only; rw [mul_comm s (Real.log u), ← Real.rpow_def_of_pos hu s]
  have hstrip : (0 : ℝ) ∈ interior (integrableExpSet id ν₂) := by
    refine mem_interior.mpr ⟨Set.Ioi (-((m : ℝ) * c)), fun t ht ↦ ?_, isOpen_Ioi, by simp [hmc]⟩
    simp only [integrableExpSet, Set.mem_ofPred_eq, id_eq]
    rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    dsimp only [Function.comp_def]
    rw [integrable_congr (hae_exp t),
      TauCeti.Probability.integrable_rpow_gammaMeasure_iff hmc one_pos]
    exact ht
  have hmgf : mgf id ν₂ =ᶠ[𝓝 (0 : ℝ)] mgf id ν₁ := by
    filter_upwards [isOpen_Ioi.mem_nhds (by simp [hmc] : (0 : ℝ) ∈ Set.Ioi (-((m : ℝ) * c)))] with
      t ht
    have hν₂ : mgf id ν₂ t = Real.Gamma ((m : ℝ) * c + t) / Real.Gamma ((m : ℝ) * c) := by
      rw [mgf, integral_map (by fun_prop) (by fun_prop)]
      simp only [id_eq]
      rw [integral_congr_ae (hae_exp t),
        TauCeti.Probability.integral_rpow_gammaMeasure hmc one_pos (by simpa using ht)]
      simp
    have hν₁ : mgf id ν₁ t = Real.Gamma ((m : ℝ) * c + t) / Real.Gamma ((m : ℝ) * c) := by
      rw [mgf, integral_map hφ_meas.aemeasurable (by fun_prop)]
      simp only [id_eq]
      have hae : (fun y : Fin m → ℝ ↦ Real.exp (t * φ y)) =ᵐ[μH]
          fun y ↦ (m : ℝ) ^ t * ∏ k : Fin m, (y k) ^ (t / (m : ℝ)) := by
        filter_upwards [hpos_ae] with y hy
        have hprod_pos : 0 < ∏ k : Fin m, y k := Finset.prod_pos fun k _ ↦ hy k
        have hbase_pos : 0 < (m : ℝ) * (∏ k : Fin m, y k) ^ ((1 : ℝ) / (m : ℝ)) := by positivity
        simp only [φ]
        rw [mul_comm t (Real.log _), ← Real.rpow_def_of_pos hbase_pos t,
          Real.mul_rpow hm_pos.le (Real.rpow_nonneg hprod_pos.le _), ← Real.rpow_mul hprod_pos.le,
          show ((1 : ℝ) / (m : ℝ)) * t = t / (m : ℝ) by ring,
          Real.finsetProd_rpow _ _ fun k _ ↦ (hy k).le]
      rw [integral_congr_ae hae, integral_const_mul,
        integral_fintype_prod_eq_prod (fun k (x : ℝ) ↦ x ^ (t / (m : ℝ)))]
      have hqt : ∀ k : Fin m, -(β k) < t / (m : ℝ) := fun k ↦ by
        have hk : (0 : ℝ) ≤ (k.1 : ℝ) / (m : ℝ) := div_nonneg (Nat.cast_nonneg _) hm_pos.le
        have hlt : -c < t / (m : ℝ) := by rw [lt_div_iff₀ hm_pos]; linarith [Set.mem_Ioi.mp ht]
        linarith
      have hfac : ∀ k : Fin m,
          (∫ x : ℝ, x ^ (t / (m : ℝ)) ∂gammaMeasure (β k) 1) =
            Real.Gamma (c + t / (m : ℝ) + (k.1 : ℝ) / (m : ℝ)) / Real.Gamma (β k) := fun k ↦ by
        rw [TauCeti.Probability.integral_rpow_gammaMeasure (hβ k) one_pos (hqt k),
          Real.one_rpow, one_mul]
        congr 2; simp only [β]; ring
      simp_rw [hfac]
      rw [Finset.prod_div_distrib]
      have hnum : (∏ k : Fin m, Real.Gamma (c + t / (m : ℝ) + (k.1 : ℝ) / (m : ℝ))) =
          (2 * Real.pi) ^ (((m : ℝ) - 1) / 2) *
            (m : ℝ) ^ ((1 : ℝ) / 2 - ((m : ℝ) * c + t)) *
            Real.Gamma ((m : ℝ) * c + t) := by
        have hcz : 0 < c + t / (m : ℝ) := by
          have h1 : 0 < (m : ℝ) * c + t := by linarith [Set.mem_Ioi.mp ht]
          calc
            0 < ((m : ℝ) * c + t) / (m : ℝ) := div_pos h1 hm_pos
            _ = c + t / (m : ℝ) := by field_simp [hm_pos.ne']
        have hg := gauss_mul_Gamma hm hcz
        rw [show (m : ℝ) * (c + t / (m : ℝ)) = (m : ℝ) * c + t by field_simp [hm_pos.ne']] at hg
        exact hg
      have hden : (∏ k : Fin m, Real.Gamma (β k)) =
          (2 * Real.pi) ^ (((m : ℝ) - 1) / 2) * (m : ℝ) ^ ((1 : ℝ) / 2 - (m : ℝ) * c) *
            Real.Gamma ((m : ℝ) * c) := gauss_mul_Gamma hm hc
      have hm_pow : (m : ℝ) ^ ((1 : ℝ) / 2 - ((m : ℝ) * c + t)) =
          (m : ℝ) ^ (-t) * (m : ℝ) ^ ((1 : ℝ) / 2 - (m : ℝ) * c) := by
        rw [← Real.rpow_add hm_pos]; congr 1; ring
      have hpi_ne : (2 * Real.pi) ^ (((m : ℝ) - 1) / 2) ≠ 0 := by positivity
      have hm_c_ne : (m : ℝ) ^ ((1 : ℝ) / 2 - (m : ℝ) * c) ≠ 0 :=
        (Real.rpow_pos_of_pos hm_pos _).ne'
      have hm_cancel : (m : ℝ) ^ t * (m : ℝ) ^ (-t) = 1 := by
        rw [← Real.rpow_add hm_pos, add_neg_cancel, Real.rpow_zero]
      rw [hnum, hden, hm_pow]
      calc
        (m : ℝ) ^ t * ((2 * Real.pi) ^ (((m : ℝ) - 1) / 2) *
            ((m : ℝ) ^ (-t) * (m : ℝ) ^ ((1 : ℝ) / 2 - (m : ℝ) * c)) *
            Real.Gamma ((m : ℝ) * c + t) / ((2 * Real.pi) ^ (((m : ℝ) - 1) / 2) *
              (m : ℝ) ^ ((1 : ℝ) / 2 - (m : ℝ) * c) * Real.Gamma ((m : ℝ) * c)))
          = ((m : ℝ) ^ t * (m : ℝ) ^ (-t)) *
              (((2 * Real.pi) ^ (((m : ℝ) - 1) / 2) * (m : ℝ) ^ ((1 : ℝ) / 2 - (m : ℝ) * c)) /
                ((2 * Real.pi) ^ (((m : ℝ) - 1) / 2) * (m : ℝ) ^ ((1 : ℝ) / 2 - (m : ℝ) * c))) *
              (Real.Gamma ((m : ℝ) * c + t) / Real.Gamma ((m : ℝ) * c)) := by ring
        _ = Real.Gamma ((m : ℝ) * c + t) / Real.Gamma ((m : ℝ) * c) := by
            rw [hm_cancel, div_self (mul_ne_zero hpi_ne hm_c_ne), one_mul, one_mul]
    rw [hν₂, hν₁]
  have hexp_eq : ν₁.map Real.exp = ν₂.map Real.exp :=
    congrArg (Measure.map Real.exp) (TauCeti.Measure.ext_of_mgf hstrip hmgf).symm
  have hlhs : ν₁.map Real.exp =
      μH.map (fun y : Fin m → ℝ ↦ (m : ℝ) * (∏ k : Fin m, y k) ^ ((1 : ℝ) / (m : ℝ))) := by
    rw [Measure.map_map Real.measurable_exp hφ_meas]
    exact Measure.map_congr (hpos_ae.mono fun y hy ↦ by
      have hprod_pos : 0 < ∏ k : Fin m, y k := Finset.prod_pos fun k _ ↦ hy k
      exact Real.exp_log (by positivity))
  have hrhs : ν₂.map Real.exp = gammaMeasure ((m : ℝ) * c) 1 := by
    rw [Measure.map_map Real.measurable_exp Real.measurable_log]
    conv_rhs => rw [← Measure.map_id (μ := gammaMeasure ((m : ℝ) * c) 1)]
    exact Measure.map_congr
      ((TauCeti.Probability.ae_pos_gammaMeasure ((m : ℝ) * c) 1).mono fun _ hu ↦ Real.exp_log hu)
  have hmul2 := congrArg (Measure.map (2 * ·)) (hlhs.symm.trans (hexp_eq.trans hrhs))
  rw [Measure.map_map (measurable_const_mul 2) (by fun_prop),
    TauCeti.Probability.gammaMeasure_map_const_mul two_pos] at hmul2
  have hchi : gammaMeasure ((m : ℝ) * c) (1 / 2) =
      TauCeti.Probability.chiSquaredMeasure ((2 * a - (m : ℝ) - 1) * (m : ℝ)) := by
    rw [TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure (mul_pos (by linarith) hm_pos)]
    congr 1; simp only [c]; ring
  rw [← hchi, ← hmul2]
  refine Measure.map_congr (hpos_ae.mono fun y hy ↦ ?_)
  have hprod_nn : 0 ≤ ∏ k : Fin m, y k := Finset.prod_nonneg fun k _ ↦ (hy k).le
  have htwo_pow : ((2 : ℝ) ^ m) ^ ((1 : ℝ) / (m : ℝ)) = 2 := by
    rw [← Real.rpow_natCast 2 m, ← Real.rpow_mul zero_le_two, mul_one_div_cancel hm_pos.ne',
      Real.rpow_one]
  simp only [Function.comp_apply]
  rw [Real.mul_rpow (by positivity) hprod_nn, htwo_pow]
  ring

/-- **Gordon (1989, Ann. Statist., Theorem 4)** at measure level: for `m ≥ 1`,
`(m + 1) / 2 < a`, and `X ~ nonsingularWishartMeasure (2 * a) 1`, the scaled determinant
`m (det X)^{1/m}` is stochastically greater than `χ^2_{(2a - m - 1)m}` in `ℝ≥0∞`. -/
theorem stoGe_chiSquared_det_nonsingularWishartMeasure {m : ℕ} (hm : 0 < m)
    {a : ℝ} (ha : ((m : ℝ) + 1) / 2 < a) (t : ℝ) :
    (TauCeti.Probability.nonsingularWishartMeasure (2 * a) (1 : Matrix (Fin m) (Fin m) ℝ)).map
        (fun A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ↦
          (m : ℝ) * (A : Matrix (Fin m) (Fin m) ℝ).det ^ ((1 : ℝ) / (m : ℝ))) (Set.Iic t) ≤
      TauCeti.Probability.chiSquaredMeasure ((2 * a - (m : ℝ) - 1) * (m : ℝ)) (Set.Iic t) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let c : ℝ := a - ((m : ℝ) + 1) / 2
  have hc : 0 < c := by dsimp [c]; linarith
  let β : Fin m → ℝ := fun k ↦ c + (k.1 : ℝ) / (m : ℝ)
  let δ : Fin m → ℝ := fun k ↦ 1 + (k.1 : ℝ) / 2 - (k.1 : ℝ) / (m : ℝ)
  let α : Fin m → ℝ := fun k ↦ a - ((m - 1 - k.1 : ℕ) : ℝ) / 2
  have hβ : ∀ k : Fin m, 0 < β k := fun k ↦
    add_pos_of_pos_of_nonneg hc (div_nonneg (Nat.cast_nonneg _) hm_pos.le)
  have hδ : ∀ k : Fin m, 0 < δ k := fun k ↦ by
    have hdiv : (k.1 : ℝ) / (m : ℝ) < 1 := (div_lt_one hm_pos).mpr (by exact_mod_cast k.2)
    have hk_nn : (0 : ℝ) ≤ (k.1 : ℝ) / 2 := by positivity
    simp only [δ]; linarith
  have hα : ∀ k : Fin m, 0 < α k := fun k ↦ by
    have hk_r : ((m - 1 - k.1 : ℕ) : ℝ) ≤ (m : ℝ) - 1 := by
      have h1 : ((m - 1 - k.1 : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (Nat.sub_le _ _)
      rwa [Nat.cast_sub hm, Nat.cast_one] at h1
    simp only [α]; linarith
  have hβαδ : ∀ k : Fin m, β k + δ k = α k := fun k ↦ by
    have hk_le : k.1 ≤ m - 1 := Nat.le_pred_of_lt k.2
    have hsub : ((m - 1 - k.1 : ℕ) : ℝ) = (m : ℝ) - 1 - (k.1 : ℝ) := by
      rw [Nat.cast_sub hk_le, Nat.cast_sub hm, Nat.cast_one]
    simp only [β, δ, α, c, hsub]; ring
  have _ (k : Fin m) : IsProbabilityMeasure (gammaMeasure (β k) 1) :=
    isProbabilityMeasure_gammaMeasure (hβ k) one_pos
  have _ (k : Fin m) : IsProbabilityMeasure (gammaMeasure (δ k) 1) :=
    isProbabilityMeasure_gammaMeasure (hδ k) one_pos
  have _ (k : Fin m) : IsProbabilityMeasure (gammaMeasure (α k) 1) :=
    isProbabilityMeasure_gammaMeasure (hα k) one_pos
  let μ : Measure (Fin m → ℝ × ℝ) :=
    Measure.pi fun k : Fin m ↦ (gammaMeasure (β k) 1).prod (gammaMeasure (δ k) 1)
  have hpos_ae : ∀ᵐ x ∂μ, ∀ k : Fin m, 0 < (x k).1 ∧ 0 < (x k).2 :=
    Filter.eventually_all.2 fun k ↦
      (Measure.tendsto_eval_ae_ae
        (μ := fun k : Fin m ↦ (gammaMeasure (β k) 1).prod (gammaMeasure (δ k) 1))
        (i := k)).eventually
        (TauCeti.Probability.ae_mem_prod_Ioi_gammaMeasure (a := β k) (r := 1) (b := δ k) (s := 1))
  let H : (Fin m → ℝ × ℝ) → ℝ := fun x ↦
    (m : ℝ) * ((2 : ℝ) ^ m * ∏ k : Fin m, (x k).1) ^ ((1 : ℝ) / (m : ℝ))
  let G : (Fin m → ℝ × ℝ) → ℝ := fun x ↦
    (m : ℝ) * ((2 : ℝ) ^ m * ∏ k : Fin m, ((x k).1 + (x k).2)) ^ ((1 : ℝ) / (m : ℝ))
  have hH_le_G : ∀ᵐ x ∂μ, H x ≤ G x := by
    filter_upwards [hpos_ae] with x hx
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (mul_nonneg (by positivity) (Finset.prod_nonneg fun k _ ↦ (hx k).1.le)) ?_
      (by positivity)) hm_pos.le
    exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun k _ ↦ (hx k).1.le)
      fun k _ ↦ le_add_of_nonneg_right (hx k).2.le) (by positivity)
  have hlaw_H : μ.map H =
      TauCeti.Probability.chiSquaredMeasure ((2 * a - (m : ℝ) - 1) * (m : ℝ)) := by
    have hproj : μ.map (fun (x : Fin m → ℝ × ℝ) (k : Fin m) ↦ (x k).1) =
        Measure.pi fun k : Fin m ↦ gammaMeasure (β k) 1 := by
      rw [Measure.pi_map_pi (f := fun _ ↦ Prod.fst) (fun _ ↦ by fun_prop)]
      congr 1; funext k; rw [Measure.map_fst_prod, measure_univ, one_smul]
    have hH_comp : H = (fun y : Fin m → ℝ ↦
        (m : ℝ) * ((2 : ℝ) ^ m * ∏ k : Fin m, y k) ^ ((1 : ℝ) / (m : ℝ))) ∘
        (fun x k ↦ (x k).1) := rfl
    rw [hH_comp, ← Measure.map_map (by fun_prop) (by fun_prop), hproj]
    exact map_scaled_prod_pi_gammaMeasure_eq_chiSquared hm ha
  have hlaw_G : μ.map G =
      (TauCeti.Probability.nonsingularWishartMeasure (2 * a) (1 : Matrix (Fin m) (Fin m) ℝ)).map
        (fun A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ↦
          (m : ℝ) * (A : Matrix (Fin m) (Fin m) ℝ).det ^ ((1 : ℝ) / (m : ℝ))) := by
    have hdet_eq : (TauCeti.Probability.nonsingularWishartMeasure (2 * a)
        (1 : Matrix (Fin m) (Fin m) ℝ)).map
        (fun A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ↦
          (m : ℝ) * (A : Matrix (Fin m) (Fin m) ℝ).det ^ ((1 : ℝ) / (m : ℝ))) =
        ((TauCeti.Probability.nonsingularWishartMeasure (2 * a)
          (1 : Matrix (Fin m) (Fin m) ℝ)).map
          (fun A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ↦
            (A : Matrix (Fin m) (Fin m) ℝ).det)).map
          (fun d : ℝ ↦ (m : ℝ) * d ^ ((1 : ℝ) / (m : ℝ))) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
    rw [hdet_eq, TauCeti.Probability.map_det_nonsingularWishartMeasure_one (by linarith)]
    have hadd : μ.map (fun (x : Fin m → ℝ × ℝ) (k : Fin m) ↦ (x k).1 + (x k).2) =
        Measure.pi fun k : Fin m ↦ gammaMeasure (α k) 1 := by
      rw [Measure.pi_map_pi (f := fun _ (p : ℝ × ℝ) ↦ p.1 + p.2) (fun _ ↦ by fun_prop)]
      congr 1; funext k
      change (gammaMeasure (β k) 1 ∗ gammaMeasure (δ k) 1) = gammaMeasure (α k) 1
      rw [TauCeti.Probability.gammaMeasure_conv_gammaMeasure (hβ k) (hδ k) one_pos, hβαδ k]
    have hmul2_pi :
        (Measure.pi fun k : Fin m ↦ gammaMeasure (α k) 1).map
          (fun (y : Fin m → ℝ) (k : Fin m) ↦ 2 * y k) =
          Measure.pi fun k : Fin m ↦ TauCeti.Probability.chiSquaredMeasure (2 * α k) := by
      rw [Measure.pi_map_pi (f := fun _ (r : ℝ) ↦ 2 * r) (fun _ ↦ by fun_prop)]
      congr 1; funext k
      rw [TauCeti.Probability.gammaMeasure_map_const_mul two_pos,
        TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure (mul_pos two_pos (hα k)),
        mul_div_cancel_left₀ _ two_ne_zero]
    have hrev_pi :
        (Measure.pi fun k : Fin m ↦ TauCeti.Probability.chiSquaredMeasure (2 * α k)).map
          (fun z : Fin m → ℝ ↦ ∏ k : Fin m, z k) =
          (Measure.pi fun i : Fin m ↦ TauCeti.Probability.chiSquaredMeasure (2 * a - i.1)).map
            (fun z : Fin m → ℝ ↦ ∏ i : Fin m, z i) := by
      let _ (i : Fin m) : IsProbabilityMeasure
          (TauCeti.Probability.chiSquaredMeasure (2 * a - i.1)) :=
        TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (by
          have hi : (i.1 : ℝ) + 1 ≤ m := by exact_mod_cast i.2
          linarith)
      have hα_rev : (fun k : Fin m ↦ TauCeti.Probability.chiSquaredMeasure (2 * α k)) =
          fun k : Fin m ↦ TauCeti.Probability.chiSquaredMeasure (2 * a - (Fin.rev k).1) := by
        funext k
        have hnat : m - 1 - k.1 = (Fin.rev k).1 := by simp [Fin.val_rev]; omega
        simp only [α, ← hnat]
        congr 1; ring
      rw [hα_rev, ← Measure.pi_map_piCongrLeft Fin.revPerm
        (fun i : Fin m ↦ TauCeti.Probability.chiSquaredMeasure (2 * a - i.1)),
        Measure.map_map (by fun_prop) (by fun_prop)]
      congr 1; funext z
      simp only [Function.comp_apply, MeasurableEquiv.coe_piCongrLeft]
      rw [← Equiv.prod_comp (Fin.revPerm : Fin m ≃ Fin m)
        (Equiv.piCongrLeft (fun _ : Fin m ↦ ℝ) Fin.revPerm z)]
      simp only [Equiv.piCongrLeft_apply_apply]
    have hG_comp : G =
        (((fun d : ℝ ↦ (m : ℝ) * d ^ ((1 : ℝ) / (m : ℝ))) ∘
          (fun z : Fin m → ℝ ↦ ∏ k : Fin m, z k)) ∘
          (fun (y : Fin m → ℝ) (k : Fin m) ↦ 2 * y k)) ∘
        (fun (x : Fin m → ℝ × ℝ) (k : Fin m) ↦ (x k).1 + (x k).2) := by
      funext x
      simp only [G, Function.comp_apply, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    rw [hG_comp, ← Measure.map_map (by fun_prop) (by fun_prop), hadd,
      ← Measure.map_map (by fun_prop) (by fun_prop), hmul2_pi,
      ← Measure.map_map (by fun_prop) (by fun_prop), hrev_pi]
  rw [← hlaw_G, ← hlaw_H, Measure.map_apply (by fun_prop) measurableSet_Iic,
    Measure.map_apply (by fun_prop) measurableSet_Iic]
  exact measure_mono_ae (hH_le_G.mono fun x hx hxG ↦ hx.trans hxG)

/-- **Gordon (1989, Theorem 4)** for any `IsWishartStd` random matrix `X`:
`Pr(m (det X)^{1/m} ≤ t) ≤ Pr(χ^2_{(2a - m - 1)m} ≤ t)` for every `t : ℝ`. -/
theorem probReal_le_chiSquared_of_isWishartStd {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} (hm : 0 < m)
    {a : ℝ} (ha : ((m : ℝ) + 1) / 2 < a) {X : Ω → TauCeti.PosDefMatrix m}
    (hX : IsWishartStd P X a) (t : ℝ) :
    P.real {ω | (m : ℝ) * ((X ω : Matrix (Fin m) (Fin m) ℝ).det) ^ ((1 : ℝ) / (m : ℝ)) ≤ t} ≤
      (TauCeti.Probability.chiSquaredMeasure ((2 * a - (m : ℝ) - 1) * (m : ℝ))).real
        (Set.Iic t) := by
  have _ : IsProbabilityMeasure
      (TauCeti.Probability.chiSquaredMeasure ((2 * a - (m : ℝ) - 1) * (m : ℝ))) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure
      (mul_nonneg (by linarith) (Nat.cast_pos.mpr hm).le)
  let f : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) → ℝ :=
    fun A ↦ (m : ℝ) * (A : Matrix (Fin m) (Fin m) ℝ).det ^ ((1 : ℝ) / (m : ℝ))
  have hf_meas : Measurable f := by fun_prop
  have hlaw : P {ω | f (X ω).1 ≤ t} =
      ((TauCeti.Probability.nonsingularWishartMeasure (2 * a)
        (1 : Matrix (Fin m) (Fin m) ℝ)).map f) (Set.Iic t) := by
    rw [((isWishartStd_iff P X a).mp hX).measure_eq (measurableSet_le hf_meas measurable_const),
      Measure.map_apply hf_meas measurableSet_Iic]
    rfl
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  rw [hlaw]
  exact stoGe_chiSquared_det_nonsingularWishartMeasure hm ha t

/-! ### Part 3: Preservation of Stochastic Order Under Products and Proposition 4.5 -/

/-- Two-factor preservation of stochastic dominance under multiplication of independent
positive real random variables. -/
private lemma measure_mul_le_of_stoGe_two {μ₁ μ₂ ν₁ ν₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hpos_μ₂ : ∀ᵐ y ∂μ₂, 0 < y) (hpos_ν₁ : ∀ᵐ x ∂ν₁, 0 < x)
    (h₁ : ∀ t : ℝ, μ₁ (Set.Iic t) ≤ ν₁ (Set.Iic t))
    (h₂ : ∀ t : ℝ, μ₂ (Set.Iic t) ≤ ν₂ (Set.Iic t)) (t : ℝ) :
    (μ₁.prod μ₂) {p : ℝ × ℝ | p.1 * p.2 ≤ t} ≤ (ν₁.prod ν₂) {p : ℝ × ℝ | p.1 * p.2 ≤ t} := by
  let s : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 * p.2 ≤ t}
  have hs : MeasurableSet s := measurableSet_le (measurable_fst.mul measurable_snd) measurable_const
  have hstep1 : (μ₁.prod μ₂) s ≤ (ν₁.prod μ₂) s := by
    rw [Measure.prod_apply_symm hs, Measure.prod_apply_symm hs]
    refine lintegral_mono_ae (hpos_μ₂.mono fun y hy ↦ ?_)
    rw [show (fun x ↦ (x, y)) ⁻¹' s = Set.Iic (t / y) from
      Set.ext fun x ↦ by simp [s, le_div_iff₀ hy]]
    exact h₁ (t / y)
  have hstep2 : (ν₁.prod μ₂) s ≤ (ν₁.prod ν₂) s := by
    rw [Measure.prod_apply hs, Measure.prod_apply hs]
    refine lintegral_mono_ae (hpos_ν₁.mono fun x hx ↦ ?_)
    rw [show Prod.mk x ⁻¹' s = Set.Iic (t / x) from
      Set.ext fun y ↦ by simp [s, mul_comm x y, le_div_iff₀ hx]]
    exact h₂ (t / x)
  exact hstep1.trans hstep2

/-- `n`-fold preservation of stochastic dominance under products of independent positive real
random variables on `Measure.pi`. -/
private lemma measure_pi_prod_le_of_stoGe : ∀ {n : ℕ} {μ ν : Fin n → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)],
    (∀ i, ∀ᵐ x ∂μ i, 0 < x) → (∀ i, ∀ᵐ x ∂ν i, 0 < x) →
    (∀ i t, μ i (Set.Iic t) ≤ ν i (Set.Iic t)) →
    ∀ t : ℝ, (Measure.pi μ) {x : Fin n → ℝ | ∏ i : Fin n, x i ≤ t} ≤
      (Measure.pi ν) {x : Fin n → ℝ | ∏ i : Fin n, x i ≤ t}
  | 0, μ, ν, _, _, _, _, _, t => by
    by_cases ht : 1 ≤ t
    · have h1 : {x : Fin 0 → ℝ | ∏ i : Fin 0, x i ≤ t} = Set.univ := Set.ext fun _ ↦ by simp [ht]
      rw [h1, measure_univ, measure_univ]
    · have h1 : {x : Fin 0 → ℝ | ∏ i : Fin 0, x i ≤ t} = ∅ := Set.ext fun _ ↦ by simp [ht]
      rw [h1, measure_empty, measure_empty]
  | n + 1, μ, ν, _, _, hpos_μ, hpos_ν, hle, t => by
    have hprod_meas : Measurable (fun y : Fin n → ℝ ↦ ∏ j : Fin n, y j) :=
      Finset.measurable_prod _ fun j _ ↦ measurable_pi_apply j
    let μRest : Measure ℝ := (Measure.pi fun j : Fin n ↦ μ j.succ).map (fun y ↦ ∏ j : Fin n, y j)
    let νRest : Measure ℝ := (Measure.pi fun j : Fin n ↦ ν j.succ).map (fun y ↦ ∏ j : Fin n, y j)
    have hRest_pos : ∀ {κ : Fin n → Measure ℝ} [∀ j, IsProbabilityMeasure (κ j)],
        (∀ j, ∀ᵐ x ∂κ j, 0 < x) →
        ∀ᵐ z ∂(Measure.pi κ).map (fun y : Fin n → ℝ ↦ ∏ j : Fin n, y j), 0 < z := by
      intro κ _ hpos_κ
      rw [ae_map_iff hprod_meas.aemeasurable measurableSet_Ioi]
      exact (Filter.eventually_all.2 fun j ↦ Measure.tendsto_eval_ae_ae.eventually (hpos_κ j)).mono
        fun y hy ↦ Finset.prod_pos fun j _ ↦ hy j
    have hRest_le : ∀ s : ℝ, μRest (Set.Iic s) ≤ νRest (Set.Iic s) := fun s ↦ by
      simp only [μRest, νRest, Measure.map_apply hprod_meas measurableSet_Iic]
      change (Measure.pi fun j : Fin n ↦ μ j.succ) {y : Fin n → ℝ | ∏ j : Fin n, y j ≤ s} ≤
        (Measure.pi fun j : Fin n ↦ ν j.succ) {y : Fin n → ℝ | ∏ j : Fin n, y j ≤ s}
      exact measure_pi_prod_le_of_stoGe (fun j ↦ hpos_μ j.succ) (fun j ↦ hpos_ν j.succ)
        (fun j ↦ hle j.succ) s
    have hpi_eq : ∀ (κ : Fin (n + 1) → Measure ℝ) [∀ i, IsProbabilityMeasure (κ i)],
        (Measure.pi κ) {x : Fin (n + 1) → ℝ | ∏ i : Fin (n + 1), x i ≤ t} =
          ((κ 0).prod ((Measure.pi fun j : Fin n ↦ κ j.succ).map
            (fun y ↦ ∏ j : Fin n, y j))) {p : ℝ × ℝ | p.1 * p.2 ≤ t} := by
      intro κ _
      have hmp := (measurePreserving_piFinSuccAbove (fun i ↦ κ i) 0).symm
      let S : Set (Fin (n + 1) → ℝ) := {x | ∏ i : Fin (n + 1), x i ≤ t}
      have hS : MeasurableSet S := measurableSet_le
        (Finset.measurable_prod _ fun i _ ↦ measurable_pi_apply i) measurable_const
      have hpre := hmp.measure_preimage hS.nullMeasurableSet
      simp only [Fin.succAbove_zero] at hmp hpre
      have hmap : (((κ 0).prod (Measure.pi fun j : Fin n ↦ κ j.succ)).map
          (Prod.map id (fun y : Fin n → ℝ ↦ ∏ j : Fin n, y j))) =
          (κ 0).prod ((Measure.pi fun j : Fin n ↦ κ j.succ).map (fun y ↦ ∏ j : Fin n, y j)) := by
        rw [← Measure.map_prod_map (κ 0) (Measure.pi fun j : Fin n ↦ κ j.succ)
          measurable_id hprod_meas, Measure.map_id]
      have hset_meas : MeasurableSet {p : ℝ × ℝ | p.1 * p.2 ≤ t} :=
        measurableSet_le (measurable_fst.mul measurable_snd) measurable_const
      change (Measure.pi κ) S = _
      rw [← hpre, ← hmap, Measure.map_apply (measurable_id.prodMap hprod_meas) hset_meas]
      congr 1; ext q
      simp [S, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.prod_univ_succ]
    rw [hpi_eq μ, hpi_eq ν]
    exact measure_mul_le_of_stoGe_two (hRest_pos fun j ↦ hpos_μ j.succ) (hpos_ν 0) (hle 0)
      hRest_le t

/-- Stochastic dominance for finite products of independent positive random variables
(used in Proposition 4.5, line 815). -/
theorem stoGe_prod_of_iIndepFun {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {Q₁ : ℕ → Ω → ℝ} {Q₂ : ℕ → Ω' → ℝ}
    (hQ₁_meas : ∀ k, Measurable (Q₁ k)) (hQ₂_meas : ∀ k, Measurable (Q₂ k))
    (hQ₁_ind : iIndepFun Q₁ P) (hQ₂_ind : iIndepFun Q₂ P')
    (hQ₁_pos : ∀ k, ∀ᵐ ω ∂P, 0 < Q₁ k ω) (hQ₂_pos : ∀ k, ∀ᵐ ω' ∂P', 0 < Q₂ k ω')
    (hsto : ∀ k t, P {ω | Q₁ k ω ≤ t} ≤ P' {ω' | Q₂ k ω' ≤ t})
    (j : ℕ) (t : ℝ) :
    P.real {ω | (∏ i ∈ Finset.range (j + 1), Q₁ i ω) ≤ t} ≤
      P'.real {ω' | (∏ i ∈ Finset.range (j + 1), Q₂ i ω') ≤ t} := by
  let μ : Fin (j + 1) → Measure ℝ := fun i ↦ P.map (Q₁ i.1)
  let ν : Fin (j + 1) → Measure ℝ := fun i ↦ P'.map (Q₂ i.1)
  have hLaw₁ : HasLaw (fun ω (i : Fin (j + 1)) ↦ Q₁ i.1 ω) (Measure.pi μ) P :=
    (hQ₁_ind.precomp Fin.val_injective).hasLaw_pi fun i ↦
      hasLaw_map (hQ₁_meas i.1).aemeasurable
  have hLaw₂ : HasLaw (fun ω' (i : Fin (j + 1)) ↦ Q₂ i.1 ω') (Measure.pi ν) P' :=
    (hQ₂_ind.precomp Fin.val_injective).hasLaw_pi fun i ↦
      hasLaw_map (hQ₂_meas i.1).aemeasurable
  have hpos_μ : ∀ i : Fin (j + 1), ∀ᵐ x ∂μ i, 0 < x := fun i ↦ by
    rw [ae_map_iff (hQ₁_meas i.1).aemeasurable measurableSet_Ioi]; exact hQ₁_pos i.1
  have hpos_ν : ∀ i : Fin (j + 1), ∀ᵐ x ∂ν i, 0 < x := fun i ↦ by
    rw [ae_map_iff (hQ₂_meas i.1).aemeasurable measurableSet_Ioi]; exact hQ₂_pos i.1
  have hle : ∀ (i : Fin (j + 1)) (s : ℝ), μ i (Set.Iic s) ≤ ν i (Set.Iic s) := fun i s ↦ by
    simp only [μ, ν, Measure.map_apply (hQ₁_meas i.1) measurableSet_Iic,
      Measure.map_apply (hQ₂_meas i.1) measurableSet_Iic]
    exact hsto i.1 s
  have hset₁ : {ω | (∏ i ∈ Finset.range (j + 1), Q₁ i ω) ≤ t} =
      {ω | (∏ i : Fin (j + 1), Q₁ i.1 ω) ≤ t} := Set.ext fun ω ↦ by
    simp only [Set.mem_ofPred_eq]; rw [← Fin.prod_univ_eq_prod_range (fun i ↦ Q₁ i ω) (j + 1)]
  have hset₂ : {ω' | (∏ i ∈ Finset.range (j + 1), Q₂ i ω') ≤ t} =
      {ω' | (∏ i : Fin (j + 1), Q₂ i.1 ω') ≤ t} := Set.ext fun ω' ↦ by
    simp only [Set.mem_ofPred_eq]; rw [← Fin.prod_univ_eq_prod_range (fun i ↦ Q₂ i ω') (j + 1)]
  refine ENNReal.toReal_mono (measure_ne_top P' _) ?_
  rw [hset₁, hset₂, hLaw₁.measure_eq (measurableSet_le (by fun_prop) measurable_const),
    hLaw₂.measure_eq (measurableSet_le (by fun_prop) measurable_const)]
  exact measure_pi_prod_le_of_stoGe hpos_μ hpos_ν hle t

/-- Stepwise bound for **Proposition 4.5**: for any `j ≤ n` and
`t ≥ 0`, `Pr(U_{n+1} ≤ t) ≤ Pr(∏_{i=0}^j R_i ≤ m^{j+1} exp(t / √m))`. -/
theorem prob_maxWalkDist_le_prod_chiSquared {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {m : ℕ} (hm : 0 < m) {a : ℝ} (ha : ((m : ℝ) + 1) / 2 < a)
    {X : ℕ → Ω → TauCeti.PosDefMatrix m}
    (hX : ∀ k, Measurable (X k)) (hX_ind : iIndepFun X P)
    (hX_law : ∀ k, IsWishartStd P (X k) a)
    {R : ℕ → Ω' → ℝ} (hR : ∀ k, Measurable (R k)) (hR_ind : iIndepFun R P')
    (hR_law : ∀ k, HasLaw (R k)
      (TauCeti.Probability.chiSquaredMeasure ((2 * a - (m : ℝ) - 1) * (m : ℝ))) P')
    {j n : ℕ} (hjn : j ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | maxWalkDist (fun k ↦ X k ω) n ≤ t} ≤
      P'.real {ω' | (∏ i ∈ Finset.range (j + 1), R i ω') ≤
        (m : ℝ) ^ (j + 1) * Real.exp (t / √(m : ℝ))} := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hbonf := prob_maxWalkDist_le_le_step (P := P) (X := X) hjn t
  let u : ℝ := (m : ℝ) ^ (j + 1) * Real.exp (t / √(m : ℝ))
  have hdet_step :
      P.real {ω | riemannianDist (posDefOne m) (partialConeProd (fun k ↦ X k ω) j) ≤ t} ≤
        P.real {ω | (m : ℝ) ^ (j + 1) *
          ((partialConeProd (fun k ↦ X k ω) j : Matrix (Fin m) (Fin m) ℝ).det) ^
            ((1 : ℝ) / (m : ℝ)) ≤ u} :=
    measureReal_mono (fun ω hω ↦ det_le_exp_of_riemannianDist_le hm _ ht hω j)
      (measure_ne_top P _)
  let Q₁ : ℕ → Ω → ℝ := fun k ω ↦
    (m : ℝ) * ((X k ω : Matrix (Fin m) (Fin m) ℝ).det) ^ ((1 : ℝ) / (m : ℝ))
  have hQ₁_meas : ∀ k, Measurable (Q₁ k) := fun k ↦
    measurable_const.mul ((Continuous.matrix_det continuous_id).measurable.comp
      (measurable_posDefVal.comp (hX k)) |>.pow_const _)
  have hQ₁_ind : iIndepFun Q₁ P :=
    hX_ind.comp (fun _ (A : TauCeti.PosDefMatrix m) ↦
      (m : ℝ) * (A : Matrix (Fin m) (Fin m) ℝ).det ^ ((1 : ℝ) / (m : ℝ)))
      fun _ ↦ measurable_const.mul ((Continuous.matrix_det continuous_id).measurable.comp
        measurable_posDefVal |>.pow_const _)
  have hQ₁_pos : ∀ k, ∀ᵐ ω ∂P, 0 < Q₁ k ω := fun k ↦
    Filter.Eventually.of_forall fun ω ↦
      mul_pos hm_pos (Real.rpow_pos_of_pos (X k ω).2.det_pos _)
  have hchi_pos : 0 < (2 * a - (m : ℝ) - 1) * (m : ℝ) := mul_pos (by linarith) hm_pos
  have hR_pos : ∀ k, ∀ᵐ ω' ∂P', 0 < R k ω' := fun k ↦ by
    have h := TauCeti.Probability.ae_pos_chiSquaredMeasure hchi_pos
    rwa [← (hR_law k).map_eq, ae_map_iff (hR k).aemeasurable measurableSet_Ioi] at h
  have hprod_eq :
      {ω | (m : ℝ) ^ (j + 1) *
        ((partialConeProd (fun k ↦ X k ω) j : Matrix (Fin m) (Fin m) ℝ).det) ^
          ((1 : ℝ) / (m : ℝ)) ≤ u} =
        {ω | (∏ i ∈ Finset.range (j + 1), Q₁ i ω) ≤ u} := by
    ext ω
    have heq : (m : ℝ) ^ (j + 1) *
        ((partialConeProd (fun k ↦ X k ω) j : Matrix (Fin m) (Fin m) ℝ).det) ^
          ((1 : ℝ) / (m : ℝ)) =
        ∏ i ∈ Finset.range (j + 1), Q₁ i ω := by
      rw [det_partialConeProd (fun k ↦ X k ω) j,
        ← Real.finsetProd_rpow (Finset.range (j + 1))
          (fun i ↦ (X i ω : Matrix (Fin m) (Fin m) ℝ).det)
          (fun i _ ↦ (X i ω).2.det_pos.le) ((1 : ℝ) / (m : ℝ)),
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    simp only [Set.mem_ofPred_eq, heq]
  have hsto : ∀ k s, P {ω | Q₁ k ω ≤ s} ≤ P' {ω' | R k ω' ≤ s} := fun k s ↦ by
    let f : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) → ℝ :=
      fun A ↦ (m : ℝ) * (A : Matrix (Fin m) (Fin m) ℝ).det ^ ((1 : ℝ) / (m : ℝ))
    have hf_meas : Measurable f := by fun_prop
    have hL : P {ω | Q₁ k ω ≤ s} =
        ((TauCeti.Probability.nonsingularWishartMeasure (2 * a)
          (1 : Matrix (Fin m) (Fin m) ℝ)).map f) (Set.Iic s) := by
      change P {ω | f (X k ω).1 ≤ s} = _
      rw [((isWishartStd_iff P (X k) a).mp (hX_law k)).measure_eq
          (measurableSet_le hf_meas measurable_const),
        Measure.map_apply hf_meas measurableSet_Iic]
      rfl
    have hR_eq : P' {ω' | R k ω' ≤ s} =
        TauCeti.Probability.chiSquaredMeasure ((2 * a - (m : ℝ) - 1) * (m : ℝ)) (Set.Iic s) :=
      (hR_law k).measure_eq measurableSet_Iic
    rw [hL, hR_eq]
    exact stoGe_chiSquared_det_nonsingularWishartMeasure hm ha s
  have hsto_prod := stoGe_prod_of_iIndepFun hQ₁_meas hR hQ₁_ind hR_ind hQ₁_pos hR_pos hsto j u
  rw [hprod_eq] at hdet_step
  exact hbonf.trans (hdet_step.trans hsto_prod)

/-- **Proposition 4.5** (`\label{prop_Un_cdf_bound}`, Eq. `\label{Un_cdf_bound}`, lines 775–781):
for `m ≥ 1`, `(m + 1) / 2 < a`, i.i.d. `X_k ~ W_m(a, I_m)`, i.i.d.
`R_i ~ χ^2_{(2a - m - 1)m}`, and `t ≥ 0`,
`Pr(U_{n+1} ≤ t) ≤ min_{0 ≤ j ≤ n} Pr(∏_{i=0}^j R_i ≤ m^{j+1} exp(t / √m))`. -/
theorem prob_maxWalkDist_le_inf_prod_chiSquared {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {m : ℕ} (hm : 0 < m) {a : ℝ} (ha : ((m : ℝ) + 1) / 2 < a)
    {X : ℕ → Ω → TauCeti.PosDefMatrix m}
    (hX : ∀ k, Measurable (X k)) (hX_ind : iIndepFun X P)
    (hX_law : ∀ k, IsWishartStd P (X k) a)
    {R : ℕ → Ω' → ℝ} (hR : ∀ k, Measurable (R k)) (hR_ind : iIndepFun R P')
    (hR_law : ∀ k, HasLaw (R k)
      (TauCeti.Probability.chiSquaredMeasure ((2 * a - (m : ℝ) - 1) * (m : ℝ))) P')
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | maxWalkDist (fun k ↦ X k ω) n ≤ t} ≤
      Finset.inf' (Finset.range (n + 1)) Finset.nonempty_range_add_one fun j ↦
        P'.real {ω' | (∏ i ∈ Finset.range (j + 1), R i ω') ≤
          (m : ℝ) ^ (j + 1) * Real.exp (t / √(m : ℝ))} := by
  refine Finset.le_inf' _ _ fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact prob_maxWalkDist_le_prod_chiSquared hm ha hX hX_ind hX_law hR hR_ind hR_law hjn ht

/-- **Proposition 4.5, single-step specialization** (`\label{Un_cdf_bound_j1}`, lines 783–786):
`Pr(U_{n+1} ≤ t) ≤ Pr(χ^2_{(2a - m - 1)m} ≤ m exp(t / √m))` for all `t ≥ 0`. -/
theorem prob_maxWalkDist_le_chiSquared {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m) {a : ℝ} (ha : ((m : ℝ) + 1) / 2 < a)
    {X : ℕ → Ω → TauCeti.PosDefMatrix m} (hX0 : IsWishartStd P (X 0) a)
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | maxWalkDist (fun k ↦ X k ω) n ≤ t} ≤
      (TauCeti.Probability.chiSquaredMeasure ((2 * a - (m : ℝ) - 1) * (m : ℝ))).real
        (Set.Iic ((m : ℝ) * Real.exp (t / √(m : ℝ)))) := by
  have hbonf := prob_maxWalkDist_le_le_step (P := P) (X := X) (Nat.zero_le n) t
  have hdet_step :
      P.real {ω | riemannianDist (posDefOne m) (partialConeProd (fun k ↦ X k ω) 0) ≤ t} ≤
        P.real {ω | (m : ℝ) * ((X 0 ω : Matrix (Fin m) (Fin m) ℝ).det) ^ ((1 : ℝ) / (m : ℝ)) ≤
          (m : ℝ) * Real.exp (t / √(m : ℝ))} := by
    refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)
    have h0 := det_le_exp_of_riemannianDist_le hm (partialConeProd (fun k ↦ X k ω) 0) ht hω 0
    simpa only [Set.mem_ofPred_eq, partialConeProd_zero, zero_add, pow_one] using h0
  exact hbonf.trans (hdet_step.trans (probReal_le_chiSquared_of_isWishartStd hm ha hX0 _))

/-! ### Part 4: Orthogonal Invariance, Riemannian Distance Integrability, and Joint Witness -/

/-- The trace of the inverse of a positive definite matrix equals the sum of reciprocals of its
eigenvalues. -/
theorem sum_inv_eigenvalues_eq_trace_inv {m : ℕ} (A : TauCeti.PosDefMatrix m) :
    ∑ i : Fin m, (A.2.1.eigenvalues i)⁻¹ = ((A : Matrix (Fin m) (Fin m) ℝ)⁻¹).trace := by
  let Am : Matrix (Fin m) (Fin m) ℝ := (A : Matrix (Fin m) (Fin m) ℝ)
  have hAm : Am.IsHermitian := A.2.1
  let U : Matrix (Fin m) (Fin m) ℝ := (hAm.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
  let D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal (fun i : Fin m ↦ (hAm.eigenvalues i)⁻¹)
  let Λ : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal (RCLike.ofReal ∘ hAm.eigenvalues)
  have hspec : Am = Unitary.conjStarAlgAut ℝ (Matrix (Fin m) (Fin m) ℝ) hAm.eigenvectorUnitary Λ :=
    hAm.spectral_theorem
  have hDΛ : D * Λ = 1 := by
    ext i j
    simp only [D, Λ, Matrix.diagonal_mul_diagonal, Function.comp_apply, RCLike.ofReal_real_eq_id,
      id_eq, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp [(A.2.eigenvalues_pos i).ne']
    · simp [hij]
  have hleft : (Unitary.conjStarAlgAut ℝ (Matrix (Fin m) (Fin m) ℝ) hAm.eigenvectorUnitary D) * Am =
      1 := by
    conv_rhs => rw [← map_one
      (Unitary.conjStarAlgAut ℝ (Matrix (Fin m) (Fin m) ℝ) hAm.eigenvectorUnitary)]
    conv_lhs => rhs; rw [hspec]
    rw [← map_mul, hDΛ]
  have hinv : Am⁻¹ = Unitary.conjStarAlgAut ℝ (Matrix (Fin m) (Fin m) ℝ) hAm.eigenvectorUnitary D :=
    Matrix.inv_eq_left_inv hleft
  have hU_star : star U * U = 1 := by
    simp [U]
  rw [hinv, Unitary.conjStarAlgAut_apply]
  symm
  change (U * D * star U).trace = _
  rw [Matrix.trace_mul_cycle, hU_star, Matrix.one_mul, Matrix.trace_diagonal]

/-- Elementary log bound: `|log x| ≤ x + x⁻¹` for every `x > 0`. -/
private lemma abs_log_le_add_inv {x : ℝ} (hx : 0 < x) : |Real.log x| ≤ x + x⁻¹ := by
  have h1 : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx
  have h2 : Real.log x⁻¹ ≤ x⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h2
  rw [abs_le]
  constructor <;> linarith [inv_pos.mpr hx]

/-- Deterministic Riemannian distance bound `d_R(I_m, A) ≤ tr(A) + tr(A⁻¹)` for every
`A : TauCeti.PosDefMatrix m`. -/
theorem riemannianDist_posDefOne_le_trace_add_trace_inv {m : ℕ} (A : TauCeti.PosDefMatrix m) :
    riemannianDist (posDefOne m) A ≤
      (A : Matrix (Fin m) (Fin m) ℝ).trace + ((A : Matrix (Fin m) (Fin m) ℝ)⁻¹).trace := by
  rw [riemannianDist_posDefOne_left]
  refine (sqrt_sum_sq_log_le_sum_abs_log A.2.1.eigenvalues).trans ?_
  have hsum : ∑ i : Fin m, |Real.log (A.2.1.eigenvalues i)| ≤
      ∑ i : Fin m, (A.2.1.eigenvalues i + (A.2.1.eigenvalues i)⁻¹) :=
    Finset.sum_le_sum fun i _ ↦ abs_log_le_add_inv (A.2.eigenvalues_pos i)
  refine hsum.trans_eq ?_
  have htr := A.2.1.trace_eq_sum_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id_eq] at htr
  rw [Finset.sum_add_distrib, ← htr, sum_inv_eigenvalues_eq_trace_inv A]

private lemma isOrthogonallyInvariant_of_isWishartStd_aux {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ} {a : ℝ} {X : Ω → TauCeti.PosDefMatrix m}
    (hX_meas : Measurable X) (hX : IsWishartStd P X a) :
    IsOrthogonallyInvariant P X := by
  have hX_law := (isWishartStd_iff P X a).mp hX
  intro k
  refine ⟨hX_meas.aemeasurable, ((measurable_orthConj k).comp hX_meas).aemeasurable, ?_⟩
  have hemb : MeasurableEmbedding
      (Subtype.val : TauCeti.PosDefMatrix m →
        selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :=
    MeasurableEmbedding.subtype_coe (TauCeti.measurableSet_posDefMatrix m)
  apply hemb.map_injective
  rw [Measure.map_map measurable_subtype_coe hX_meas]
  change P.map (Subtype.val ∘ X) = (P.map (orthConj k ∘ X)).map Subtype.val
  rw [Measure.map_map measurable_subtype_coe ((measurable_orthConj k).comp hX_meas)]
  have hcomp : (Subtype.val ∘ (orthConj k ∘ X)) =
      (Matrix.GeneralLinearGroup.symmetricCongruence (orthToGL k)) ∘ (Subtype.val ∘ X) := by
    funext ω
    apply Subtype.ext
    simp [coe_orthConj, Matrix.GeneralLinearGroup.coe_symmetricCongruence_apply]
  have hleft : P.map (Subtype.val ∘ X) =
      TauCeti.Probability.nonsingularWishartMeasure (2 * a) (1 : Matrix (Fin m) (Fin m) ℝ) :=
    hX_law.map_eq
  rw [hcomp, ← Measure.map_map
      (Matrix.GeneralLinearGroup.symmetricCongruence (orthToGL k)).continuous.measurable
      (measurable_subtype_coe.comp hX_meas)]
  rw [hleft, TauCeti.Probability.map_symmetricCongruence_nonsingularWishartMeasure]
  congr 1
  have hk_orth : (k : Matrix (Fin m) (Fin m) ℝ) * (k : Matrix (Fin m) (Fin m) ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp k.2
  simp [coe_orthToGL, hk_orth]

/-- For `(m + 1) / 2 < a`, a standard Wishart random matrix `X ~ W_m(a, I_m)` has integrable
Riemannian distance `d_R(I_m, X)` from the identity. -/
theorem integrable_riemannianDist_of_isWishartStd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {a : ℝ} (ha : ((m : ℝ) + 1) / 2 < a) {X : Ω → TauCeti.PosDefMatrix m}
    (hX_meas : Measurable X) (hX : IsWishartStd P X a) :
    Integrable (fun ω ↦ riemannianDist (posDefOne m) (X ω)) P := by
  have hX_law := (isWishartStd_iff P X a).mp hX
  let traceL : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) →L[ℝ] ℝ :=
    (Matrix.traceLinearMap (Fin m) ℝ ℝ).toContinuousLinearMap.comp (Submodule.subtypeL _)
  have htr_int : Integrable (fun ω ↦ (X ω : Matrix (Fin m) (Fin m) ℝ).trace) P := by
    have hid := TauCeti.Probability.integrable_id_nonsingularWishartMeasure
      (1 : Matrix (Fin m) (Fin m) ℝ) (2 * a)
    have htr_w : Integrable (fun A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ↦
        (A : Matrix (Fin m) (Fin m) ℝ).trace)
        (TauCeti.Probability.nonsingularWishartMeasure (2 * a) 1) :=
      traceL.integrable_comp hid
    exact hX_law.integrable_comp htr_w
  have hinv_tr_int : Integrable (fun ω ↦ ((X ω : Matrix (Fin m) (Fin m) ℝ)⁻¹).trace) P := by
    have hid_inv := TauCeti.Probability.integrable_id_inverseWishartMeasure
      (p := m) (n := 2 * a) Matrix.PosDef.one (by linarith)
    have hinv_law : HasLaw (fun ω ↦ TauCeti.symmetricInv (p := m) (X ω).1)
        (TauCeti.Probability.inverseWishartMeasure (2 * a) 1) P := by
      have hm1 : (1 : Matrix (Fin m) (Fin m) ℝ)⁻¹ = 1 :=
        Matrix.inv_eq_right_inv (Matrix.mul_one 1)
      have hsym : HasLaw (TauCeti.symmetricInv (p := m))
          (TauCeti.Probability.inverseWishartMeasure (2 * a) 1)
          (TauCeti.Probability.nonsingularWishartMeasure (2 * a) 1) := by
        refine ⟨(TauCeti.measurable_symmetricInv (p := m)).aemeasurable, ?_⟩
        rw [TauCeti.Probability.inverseWishartMeasure_def, hm1]
      exact hsym.comp hX_law
    have htr_inv_w : Integrable (fun B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) ↦
        (B : Matrix (Fin m) (Fin m) ℝ).trace)
        (TauCeti.Probability.inverseWishartMeasure (2 * a) 1) :=
      traceL.integrable_comp hid_inv
    simpa [Function.comp_def, TauCeti.coe_symmetricInv] using hinv_law.integrable_comp htr_inv_w
  refine (htr_int.add hinv_tr_int).mono'
    ((measurable_riemannianDist.comp (measurable_const.prodMk hX_meas)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (riemannianDist_nonneg _ _)]
  exact riemannianDist_posDefOne_le_trace_add_trace_inv (X ω)

/-- Canonical lifted standard Wishart probability measure on `TauCeti.PosDefMatrix m`. -/
def stdWishartConeMeasure (m : ℕ) (a : ℝ) : Measure (TauCeti.PosDefMatrix m) :=
  (TauCeti.Probability.nonsingularWishartMeasure (2 * a) (1 : Matrix (Fin m) (Fin m) ℝ)).comap
    Subtype.val

theorem isProbabilityMeasure_stdWishartConeMeasure {m : ℕ} {a : ℝ}
    (ha : ((m : ℝ) - 1) / 2 < a) :
    IsProbabilityMeasure (stdWishartConeMeasure m a) := by
  have _ : IsProbabilityMeasure
      (TauCeti.Probability.nonsingularWishartMeasure (2 * a) (1 : Matrix (Fin m) (Fin m) ℝ)) :=
    TauCeti.Probability.isProbabilityMeasure_nonsingularWishartMeasure Matrix.PosDef.one
      (by linarith)
  constructor
  have hmap : (stdWishartConeMeasure m a).map Subtype.val =
      TauCeti.Probability.nonsingularWishartMeasure (2 * a) (1 : Matrix (Fin m) (Fin m) ℝ) :=
    TauCeti.Probability.map_subtype_val_comap_nonsingularWishartMeasure (2 * a) 1
  calc
    stdWishartConeMeasure m a Set.univ
      = ((stdWishartConeMeasure m a).map Subtype.val) Set.univ := by
        rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ]
    _ = 1 := by rw [hmap, measure_univ]

/-- Canonical infinite i.i.d. standard Wishart product space measure on
`ℕ → TauCeti.PosDefMatrix m`. -/
def stdWishartWalkMeasure (m : ℕ) (a : ℝ) : Measure (ℕ → TauCeti.PosDefMatrix m) :=
  Measure.infinitePi (fun _ : ℕ ↦ stdWishartConeMeasure m a)

theorem isProbabilityMeasure_stdWishartWalkMeasure {m : ℕ} {a : ℝ}
    (ha : ((m : ℝ) - 1) / 2 < a) :
    IsProbabilityMeasure (stdWishartWalkMeasure m a) := by
  let _ : IsProbabilityMeasure (stdWishartConeMeasure m a) :=
    isProbabilityMeasure_stdWishartConeMeasure ha
  dsimp [stdWishartWalkMeasure]
  infer_instance

/-- **Joint intended-domain non-vacuity witness (parametric in `m` and `a`)**:
on `Ω = ℕ → TauCeti.PosDefMatrix m` equipped with `P = stdWishartWalkMeasure m a`, for any
`m ≥ 1` and `((m : ℝ) + 1) / 2 < a`, the coordinate projections `X k ω = ω k` simultaneously satisfy
measurability, mutual independence, identical distribution, `IsWishartStd P (X k) a`,
`IsOrthogonallyInvariant P (X k)`, finite expected Riemannian distance `E[d_R(I_m, X_0)] < ∞`,
and the concrete Proposition 4.5 lower-tail inequality. -/
theorem stdWishartWalk_joint_witness {m : ℕ} (hm : 0 < m) {a : ℝ} (ha : ((m : ℝ) + 1) / 2 < a) :
    let P := stdWishartWalkMeasure m a
    let X : ℕ → (ℕ → TauCeti.PosDefMatrix m) → TauCeti.PosDefMatrix m := fun k ω ↦ ω k
    IsProbabilityMeasure P ∧
      (∀ k, Measurable (X k)) ∧
      iIndepFun X P ∧
      (∀ k, IdentDistrib (X k) (X 0) P P) ∧
      (∀ k, IsWishartStd P (X k) a) ∧
      (∀ k, IsOrthogonallyInvariant P (X k)) ∧
      Integrable (fun ω ↦ riemannianDist (posDefOne m) (X 0 ω)) P ∧
      (∀ (n : ℕ) (t : ℝ), 0 ≤ t →
        P.real {ω | maxWalkDist (fun k ↦ X k ω) n ≤ t} ≤
          Finset.inf' (Finset.range (n + 1)) Finset.nonempty_range_add_one fun j ↦
            (Measure.infinitePi fun _ : ℕ ↦
              TauCeti.Probability.chiSquaredMeasure ((2 * a - (m : ℝ) - 1) * (m : ℝ))).real
                {ω' : ℕ → ℝ | (∏ i ∈ Finset.range (j + 1), ω' i) ≤
                  (m : ℝ) ^ (j + 1) * Real.exp (t / √(m : ℝ))}) := by
  intro P X
  have ha' : ((m : ℝ) - 1) / 2 < a := by linarith
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_stdWishartWalkMeasure ha'
  have _ : IsProbabilityMeasure (stdWishartConeMeasure m a) :=
    isProbabilityMeasure_stdWishartConeMeasure ha'
  have hmeas : ∀ k, Measurable (X k) := fun k ↦ measurable_pi_apply k
  have hind : iIndepFun X P :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun (_ : ℕ) (A : TauCeti.PosDefMatrix m) ↦ A)
      fun _ ↦ measurable_id
  have hlaw_cone : ∀ k, HasLaw (X k) (stdWishartConeMeasure m a) P := fun k ↦
    ⟨(hmeas k).aemeasurable, Measure.infinitePi_map_eval _ k⟩
  have hident : ∀ k, IdentDistrib (X k) (X 0) P P := fun k ↦
    (hlaw_cone k).identDistrib (hlaw_cone 0)
  have hwish : ∀ k, IsWishartStd P (X k) a := fun k ↦ by
    rw [isWishartStd_iff]
    refine ⟨(measurable_subtype_coe.comp (hmeas k)).aemeasurable, ?_⟩
    change P.map (Subtype.val ∘ X k) = _
    rw [← Measure.map_map measurable_subtype_coe (hmeas k), (hlaw_cone k).map_eq]
    exact TauCeti.Probability.map_subtype_val_comap_nonsingularWishartMeasure (2 * a) 1
  have hinv : ∀ k, IsOrthogonallyInvariant P (X k) := fun k ↦
    isOrthogonallyInvariant_of_isWishartStd_aux (hmeas k) (hwish k)
  have hint : Integrable (fun ω ↦ riemannianDist (posDefOne m) (X 0 ω)) P :=
    integrable_riemannianDist_of_isWishartStd ha (hmeas 0) (hwish 0)
  have hcdf : ∀ (n : ℕ) (t : ℝ), 0 ≤ t →
      P.real {ω | maxWalkDist (fun k ↦ X k ω) n ≤ t} ≤
        Finset.inf' (Finset.range (n + 1)) Finset.nonempty_range_add_one fun j ↦
          (Measure.infinitePi fun _ : ℕ ↦
            TauCeti.Probability.chiSquaredMeasure ((2 * a - (m : ℝ) - 1) * (m : ℝ))).real
              {ω' : ℕ → ℝ | (∏ i ∈ Finset.range (j + 1), ω' i) ≤
                (m : ℝ) ^ (j + 1) * Real.exp (t / √(m : ℝ))} := by
    intro n t ht
    have hchi_pos : 0 ≤ (2 * a - (m : ℝ) - 1) * (m : ℝ) :=
      mul_nonneg (by linarith) (Nat.cast_nonneg m)
    have _ : IsProbabilityMeasure
        (TauCeti.Probability.chiSquaredMeasure ((2 * a - (m : ℝ) - 1) * (m : ℝ))) :=
      TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hchi_pos
    let P' := Measure.infinitePi fun _ : ℕ ↦
      TauCeti.Probability.chiSquaredMeasure ((2 * a - (m : ℝ) - 1) * (m : ℝ))
    let R : ℕ → (ℕ → ℝ) → ℝ := fun k ω' ↦ ω' k
    have hR_meas : ∀ k, Measurable (R k) := fun k ↦ measurable_pi_apply k
    have hR_ind : iIndepFun R P' :=
      ProbabilityTheory.iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) ↦ x) fun _ ↦ measurable_id
    have hR_law : ∀ k, HasLaw (R k)
        (TauCeti.Probability.chiSquaredMeasure ((2 * a - (m : ℝ) - 1) * (m : ℝ))) P' := fun k ↦
      ⟨(hR_meas k).aemeasurable, Measure.infinitePi_map_eval _ k⟩
    exact prob_maxWalkDist_le_inf_prod_chiSquared hm ha hmeas hind hwish hR_meas hR_ind hR_law n ht
  exact ⟨hP, hmeas, hind, hident, hwish, hinv, hint, hcdf⟩

/-- **Concrete `2 × 2` intended-domain joint witness** (`m = 2`, `a = 2`, `(2a - m - 1)m = 2`):
jointly satisfies every hypothesis of Proposition 4.5, orthogonal invariance, and finite first
Riemannian distance on `ℕ → TauCeti.PosDefMatrix 2`. -/
theorem stdWishartWalk_witness_two :
    (0 : ℕ) < 2 ∧ (((2 : ℝ) + 1) / 2 < 2) ∧
    (let P := stdWishartWalkMeasure 2 2
     let X : ℕ → (ℕ → TauCeti.PosDefMatrix 2) → TauCeti.PosDefMatrix 2 := fun k ω ↦ ω k
     IsProbabilityMeasure P ∧
       (∀ k, Measurable (X k)) ∧
       iIndepFun X P ∧
       (∀ k, IdentDistrib (X k) (X 0) P P) ∧
       (∀ k, IsWishartStd P (X k) 2) ∧
       (∀ k, IsOrthogonallyInvariant P (X k)) ∧
       Integrable (fun ω ↦ riemannianDist (posDefOne 2) (X 0 ω)) P ∧
       (∀ (n : ℕ) (t : ℝ), 0 ≤ t →
         P.real {ω | maxWalkDist (fun k ↦ X k ω) n ≤ t} ≤
           Finset.inf' (Finset.range (n + 1)) Finset.nonempty_range_add_one fun j ↦
             (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.chiSquaredMeasure 2).real
               {ω' : ℕ → ℝ | (∏ i ∈ Finset.range (j + 1), ω' i) ≤
                 (2 : ℝ) ^ (j + 1) * Real.exp (t / √(2 : ℝ))})) := by
  have hm : (0 : ℕ) < 2 := by norm_num
  have ha : (((2 : ℝ) + 1) / 2 < 2) := by norm_num
  refine ⟨hm, ha, ?_⟩
  have hw := stdWishartWalk_joint_witness hm ha
  simpa only [Nat.cast_ofNat, show (2 * (2 : ℝ) - 2 - 1) * 2 = 2 by norm_num] using hw

end Papers.arxiv_2206_10138
