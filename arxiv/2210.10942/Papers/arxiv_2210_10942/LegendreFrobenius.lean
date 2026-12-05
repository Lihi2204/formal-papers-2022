module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. M. S. Lima, "Lecture notes on Legendre
   polynomials: their origin and main properties", arXiv:2210.10942 (v2),
   https://arxiv.org/abs/2210.10942. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Frobenius Series Method and Explicit Legendre Polynomials

This module formalizes the Frobenius power series solution of Legendre's differential equation,
termination and parity separation, the repaired downward Frobenius recurrence and binomial
coefficient normalization, ODE uniqueness and the explicit finite sum formula for classical
Legendre polynomials `Polynomial.legendre`, low-degree explicit expressions, 2-adic
integrality of `2 ^ padicValNat 2 (n !) * Polynomial.legendre n`, and Legendre's `p`-adic
valuation formula for factorials.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2210_10942

open scoped BigOperators ENNReal Nat Polynomial Topology
open Filter

/-!
## Frobenius Power Series Recurrence, Parity, and Termination
-/

private lemma hasFPowerSeriesOnBall_of_hasSum_Ioo {R : ℝ} (hR : 0 < R) {y : ℝ → ℝ}
    {c : ℕ → ℝ} (hy : ∀ x ∈ Set.Ioo (-R) R, HasSum (fun k : ℕ ↦ c k * x ^ k) (y x)) :
    HasFPowerSeriesOnBall y (FormalMultilinearSeries.ofScalars ℝ c) 0 (ENNReal.ofReal R) := by
  let p := FormalMultilinearSeries.ofScalars ℝ c
  have hrad : ENNReal.ofReal R ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hrR : (r : ℝ) < R := (ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top).mp hr
    have htend : Tendsto (fun k : ℕ ↦ c k * (r : ℝ) ^ k) atTop (𝓝 0) :=
      (hy (r : ℝ) ⟨by linarith [r.coe_nonneg], hrR⟩).summable.tendsto_atTop_zero
    have hnorm : Tendsto (fun k : ℕ ↦ ‖p k‖ * (r : ℝ) ^ k) atTop (𝓝 0) := by
      refine (htend.norm.congr fun k ↦ ?_).trans (by simp)
      simp [p, Real.norm_eq_abs]
    exact p.le_radius_of_tendsto hnorm
  refine ⟨hrad, ENNReal.ofReal_pos.mpr hR, fun {z} hz ↦ ?_⟩
  rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero,
    ENNReal.ofReal_lt_ofReal_iff hR] at hz
  simpa [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add,
    mul_comm (c _)] using hy z (abs_lt.mp hz)

private lemma iteratedDeriv_zero_of_hasSum_Ioo {R : ℝ} (hR : 0 < R) {y : ℝ → ℝ}
    {c : ℕ → ℝ} (hy : ∀ x ∈ Set.Ioo (-R) R, HasSum (fun k : ℕ ↦ c k * x ^ k) (y x))
    (m : ℕ) : iteratedDeriv m y 0 = (m ! : ℝ) * c m := by
  have hf := hasFPowerSeriesOnBall_of_hasSum_Ioo hR hy
  have h := hf.iteratedDeriv_eq_tsum_descFactorial_mul_pow (y := (0 : ℝ))
    (by simpa [eNorm_zero] using ENNReal.ofReal_pos.mpr hR) m
  rw [h, tsum_eq_single m]
  · simp [Nat.descFactorial_self]
  · intro k hk
    rcases hk.lt_or_gt with hlt | hgt
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
    · simp [zero_pow (Nat.sub_ne_zero_of_lt hgt)]

private lemma iteratedDeriv_one_sub_sq_zero (k : ℕ) :
    iteratedDeriv k (fun x : ℝ ↦ 1 - x ^ 2) 0 =
      if k = 0 then 1 else if k = 2 then -2 else 0 := by
  have h1 : ContDiffAt ℝ k (fun _ : ℝ ↦ (1 : ℝ)) 0 := contDiffAt_const
  have h2 : ContDiffAt ℝ k (fun x : ℝ ↦ x ^ 2) 0 := (contDiff_id.pow 2).contDiffAt
  change iteratedDeriv k ((fun _ : ℝ ↦ (1 : ℝ)) - fun x : ℝ ↦ x ^ 2) 0 = _
  rw [iteratedDeriv_sub h1 h2, iteratedDeriv_const, iteratedDeriv_fun_pow_zero]
  rcases k with _ | _ | _ | k <;> simp

private lemma iteratedDeriv_two_mul_id_zero (k : ℕ) :
    iteratedDeriv k (fun x : ℝ ↦ 2 * x) 0 = if k = 1 then 2 else 0 := by
  rw [iteratedDeriv_const_mul_field (2 : ℝ) (fun x : ℝ ↦ x), iteratedDeriv_fun_id_zero]
  split_ifs <;> norm_num

/-- Frobenius recurrence relation: if a power series `y(x) = ∑' k, c k * x ^ k` (`HasSum` on
`(-R, R)` for `R > 0`) solves `(1 - x^2) y'' - 2 x y' + lam * y = 0` on `(-R, R)`, then
`((k : ℝ) + 1) * (k + 2) * c (k + 2) + (lam - k * (k + 1)) * c k = 0`. -/
theorem frobenius_recurrence {R lam : ℝ} (hR : 0 < R) {y : ℝ → ℝ} {c : ℕ → ℝ}
    (hy : ∀ x ∈ Set.Ioo (-R) R, HasSum (fun k : ℕ ↦ c k * x ^ k) (y x))
    (hode : ∀ x ∈ Set.Ioo (-R) R,
      (1 - x ^ 2) * iteratedDeriv 2 y x - 2 * x * deriv y x + lam * y x = 0)
    (k : ℕ) :
    ((k : ℝ) + 1) * (k + 2) * c (k + 2) + (lam - k * (k + 1)) * c k = 0 := by
  have hy_an : AnalyticAt ℝ y 0 := (hasFPowerSeriesOnBall_of_hasSum_Ioo hR hy).analyticAt
  have hy_cd : ∀ m : ℕ, ContDiffAt ℝ k (iteratedDeriv m y) 0 := fun m ↦ by
    rw [iteratedDeriv_eq_iterate]; exact (hy_an.iterated_deriv m).contDiffAt
  have hy0 : ContDiffAt ℝ k y 0 := by simpa using hy_cd 0
  have hy1 : ContDiffAt ℝ k (deriv y) 0 := by simpa [iteratedDeriv_one] using hy_cd 1
  have hy2 : ContDiffAt ℝ k (iteratedDeriv 2 y) 0 := hy_cd 2
  have hu : ContDiffAt ℝ k (fun x : ℝ ↦ 1 - x ^ 2) 0 :=
    contDiffAt_const.sub (contDiff_id.pow 2).contDiffAt
  have hv : ContDiffAt ℝ k (fun x : ℝ ↦ 2 * x) 0 := contDiffAt_const.mul contDiffAt_id
  let f1 : ℝ → ℝ := fun x ↦ (1 - x ^ 2) * iteratedDeriv 2 y x
  let f2 : ℝ → ℝ := fun x ↦ 2 * x * deriv y x
  let f3 : ℝ → ℝ := fun x ↦ lam * y x
  have hf1 : ContDiffAt ℝ k f1 0 := hu.mul hy2
  have hf2 : ContDiffAt ℝ k f2 0 := hv.mul hy1
  have hf3 : ContDiffAt ℝ k f3 0 := contDiffAt_const.mul hy0
  have hf12 : ContDiffAt ℝ k (f1 - f2) 0 := hf1.sub hf2
  have hF0 : iteratedDeriv k ((f1 - f2) + f3) 0 = 0 := by
    have heq : ((f1 - f2) + f3) =ᶠ[𝓝 0] 0 := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hR) hR] with x hx
      exact hode x hx
    rw [heq.iteratedDeriv_eq, iteratedDeriv_const_zero]
  have hiter : ∀ m : ℕ, iteratedDeriv m (iteratedDeriv 2 y) 0 = ((m + 2)! : ℝ) * c (m + 2) := by
    intro m
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
      add_comm, ← iteratedDeriv_eq_iterate, iteratedDeriv_zero_of_hasSum_Ioo hR hy]
  have h1 : iteratedDeriv k f1 0 =
      ((k + 2)! : ℝ) * c (k + 2) - (k : ℝ) * (k - 1) * (k ! : ℝ) * c k := by
    change iteratedDeriv k ((fun x : ℝ ↦ 1 - x ^ 2) * iteratedDeriv 2 y) 0 = _
    rw [iteratedDeriv_mul hu hy2]
    rcases le_or_gt 2 k with hk2 | hk2
    · have h2mem : 2 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
      have h0mem : 0 ∈ (Finset.range (k + 1)).erase 2 :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
      rw [← Finset.sum_erase_add _ _ h2mem, ← Finset.sum_erase_add _ _ h0mem]
      have hrest : ∑ i ∈ ((Finset.range (k + 1)).erase 2).erase 0,
          (k.choose i : ℝ) * iteratedDeriv i (fun x : ℝ ↦ 1 - x ^ 2) 0 *
            iteratedDeriv (k - i) (iteratedDeriv 2 y) 0 = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
        have hi2 : i ≠ 2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        simp [iteratedDeriv_one_sub_sq_zero, hi0, hi2]
      rw [hrest, zero_add, Nat.sub_zero, iteratedDeriv_one_sub_sq_zero 0,
        iteratedDeriv_one_sub_sq_zero 2, hiter k, hiter (k - 2), Nat.choose_zero_right,
        Nat.choose_two_right, show k - 2 + 2 = k by omega]
      have hch : (((k * (k - 1) / 2 : ℕ) : ℝ)) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
        rw [Nat.cast_div (Nat.even_mul_pred_self k).two_dvd (by norm_num), Nat.cast_mul,
          Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; norm_num
      simp only [↓reduceIte, Nat.cast_one, mul_one, one_mul, hch]; norm_num; ring
    · rw [Finset.sum_eq_single 0]
      · simp only [iteratedDeriv_one_sub_sq_zero 0, ↓reduceIte, Nat.choose_zero_right,
          Nat.cast_one, mul_one, one_mul, Nat.sub_zero, hiter k]
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp
      · intro i hi hi0
        have hi2 : i ≠ 2 := by have := Finset.mem_range.mp hi; omega
        simp [iteratedDeriv_one_sub_sq_zero, hi0, hi2]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ k)) h0
  have h2 : iteratedDeriv k f2 0 = 2 * (k : ℝ) * (k ! : ℝ) * c k := by
    change iteratedDeriv k ((fun x : ℝ ↦ 2 * x) * deriv y) 0 = _
    rw [iteratedDeriv_mul hv hy1]
    rcases k with _ | k
    · simp [iteratedDeriv_two_mul_id_zero]
    · rw [Finset.sum_eq_single 1]
      · have hd1 : iteratedDeriv k (deriv y) 0 = (((k + 1)! : ℝ) * c (k + 1)) := by
          rw [← iteratedDeriv_succ', iteratedDeriv_zero_of_hasSum_Ioo hR hy]
        simp only [iteratedDeriv_two_mul_id_zero, ↓reduceIte, Nat.choose_one_right,
          Nat.add_one_sub_one, hd1, Nat.cast_add, Nat.cast_one]; ring
      · intro i _ hi1; simp [iteratedDeriv_two_mul_id_zero, hi1]
      · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1
  have h3 : iteratedDeriv k f3 0 = lam * (k ! : ℝ) * c k := by
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_zero_of_hasSum_Ioo hR hy]; ring
  rw [iteratedDeriv_add hf12 hf3, iteratedDeriv_sub hf1 hf2, h1, h2, h3] at hF0
  have hfac : ((k + 2)! : ℝ) = ((k : ℝ) + 1) * (k + 2) * (k ! : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hprod : (k ! : ℝ) * (((k : ℝ) + 1) * (k + 2) * c (k + 2) +
      (lam - (k : ℝ) * ((k : ℝ) + 1)) * c k) = 0 := by rw [hfac] at hF0; linear_combination hF0
  exact (mul_eq_zero.mp hprod).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))

/-- Rationalized form of the Frobenius recurrence solving for `c (k + 2)` in terms of `c k`. -/
theorem frobenius_recurrence_eq {R lam : ℝ} (hR : 0 < R) {y : ℝ → ℝ} {c : ℕ → ℝ}
    (hy : ∀ x ∈ Set.Ioo (-R) R, HasSum (fun k : ℕ ↦ c k * x ^ k) (y x))
    (hode : ∀ x ∈ Set.Ioo (-R) R,
      (1 - x ^ 2) * iteratedDeriv 2 y x - 2 * x * deriv y x + lam * y x = 0)
    (k : ℕ) :
    c (k + 2) = -((lam - (k : ℝ) * (k + 1)) / (((k : ℝ) + 1) * (k + 2))) * c k := by
  have h := frobenius_recurrence hR hy hode k
  have hden : ((k : ℝ) + 1) * (k + 2) ≠ 0 := by positivity
  field_simp [hden]; linarith

/-- If a sequence satisfies the Frobenius recurrence and `c 0 = 0`, then all even-index
coefficients vanish. -/
theorem frobenius_even_zero {lam : ℝ} {c : ℕ → ℝ}
    (hrec : ∀ k : ℕ, ((k : ℝ) + 1) * (k + 2) * c (k + 2) + (lam - k * (k + 1)) * c k = 0)
    (hc0 : c 0 = 0) (m : ℕ) : c (2 * m) = 0 := by
  induction m with
  | zero => simpa using hc0
  | succ m ih =>
    have h := hrec (2 * m)
    rw [ih, mul_zero, add_zero] at h
    have hpos : (((2 * m : ℕ) : ℝ) + 1) * ((2 * m : ℕ) + 2) ≠ 0 := by positivity
    simpa [Nat.mul_succ] using (mul_eq_zero.mp h).resolve_left hpos

/-- If a sequence satisfies the Frobenius recurrence and `c 1 = 0`, then all odd-index
coefficients vanish. -/
theorem frobenius_odd_zero {lam : ℝ} {c : ℕ → ℝ}
    (hrec : ∀ k : ℕ, ((k : ℝ) + 1) * (k + 2) * c (k + 2) + (lam - k * (k + 1)) * c k = 0)
    (hc1 : c 1 = 0) (m : ℕ) : c (2 * m + 1) = 0 := by
  induction m with
  | zero => simpa using hc1
  | succ m ih =>
    have h := hrec (2 * m + 1)
    rw [ih, mul_zero, add_zero] at h
    have hpos : (((2 * m + 1 : ℕ) : ℝ) + 1) * ((2 * m + 1 : ℕ) + 2) ≠ 0 := by positivity
    simpa [Nat.mul_succ, add_assoc] using (mul_eq_zero.mp h).resolve_left hpos

private lemma frobenius_vanish_step_even {lam : ℝ} {c : ℕ → ℝ} {n : ℕ}
    (hrec : ∀ k : ℕ, ((k : ℝ) + 1) * (k + 2) * c (k + 2) + (lam - k * (k + 1)) * c k = 0)
    (hc2 : c (n + 2) = 0) : ∀ m : ℕ, 1 ≤ m → c (n + 2 * m) = 0 := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simpa using hc2
    · have him : c (n + 2 * (m + 1)) = 0 := ih (by omega)
      have h := hrec (n + 2 * (m + 1))
      rw [him, mul_zero, add_zero] at h
      have hpos : (((n + 2 * (m + 1) : ℕ) : ℝ) + 1) * ((n + 2 * (m + 1) : ℕ) + 2) ≠ 0 := by
        positivity
      simpa [Nat.mul_succ, add_assoc] using (mul_eq_zero.mp h).resolve_left hpos

/-- Under the Frobenius recurrence with `c n ≠ 0`, the vanishing of `c (n + 2)` occurs if and
only if `lam = n * (n + 1)`. -/
theorem frobenius_termination_iff {lam : ℝ} {c : ℕ → ℝ} {n : ℕ}
    (hrec : ∀ k : ℕ, ((k : ℝ) + 1) * (k + 2) * c (k + 2) + (lam - k * (k + 1)) * c k = 0)
    (hcn : c n ≠ 0) : c (n + 2) = 0 ↔ lam = (n : ℝ) * (n + 1) := by
  have h := hrec n
  constructor
  · intro hc2; rw [hc2, mul_zero, zero_add] at h
    linarith [(mul_eq_zero.mp h).resolve_right hcn]
  · intro hlam; rw [hlam, sub_self, zero_mul, add_zero] at h
    have hpos : ((n : ℝ) + 1) * (n + 2) ≠ 0 := by positivity
    exact (mul_eq_zero.mp h).resolve_left hpos

/-- Termination of the Frobenius series: if `c` satisfies the Frobenius recurrence with `c n ≠ 0`
and `c (n + 2) = 0`, then `lam = n * (n + 1)` and `c (n + 2 * m) = 0` for all `m ≥ 1`. -/
theorem frobenius_termination {lam : ℝ} {c : ℕ → ℝ} {n : ℕ}
    (hrec : ∀ k : ℕ, ((k : ℝ) + 1) * (k + 2) * c (k + 2) + (lam - k * (k + 1)) * c k = 0)
    (hcn : c n ≠ 0) (hc2 : c (n + 2) = 0) :
    lam = (n : ℝ) * (n + 1) ∧ ∀ m : ℕ, 1 ≤ m → c (n + 2 * m) = 0 :=
  ⟨(frobenius_termination_iff hrec hcn).mp hc2, frobenius_vanish_step_even hrec hc2⟩

/-- When a terminating Frobenius series for `lam = n * (n + 1)` also vanishes at the opposite
parity seed (`c 1 = 0` for even `n`, `c 0 = 0` for odd `n`), every coefficient with `k > n` or
with opposite parity vanishes. -/
theorem frobenius_poly_coeff_zero {c : ℕ → ℝ} {n : ℕ}
    (hrec : ∀ k : ℕ,
      ((k : ℝ) + 1) * (k + 2) * c (k + 2) + ((n : ℝ) * (n + 1) - k * (k + 1)) * c k = 0)
    (hc2 : c (n + 2) = 0) (heven : Even n → c 1 = 0) (hodd : Odd n → c 0 = 0)
    {k : ℕ} (hk : n < k ∨ k % 2 ≠ n % 2) : c k = 0 := by
  have hvan := frobenius_vanish_step_even hrec hc2
  rcases Nat.even_or_odd n with hn | hn
  · rcases Nat.even_or_odd k with hk_par | hk_par
    · obtain ⟨a, rfl⟩ := hn; obtain ⟨b, rfl⟩ := hk_par
      have : a + a < b + b := hk.resolve_right (by omega)
      simpa [show a + a + 2 * (b - a) = b + b by omega] using hvan (b - a) (by omega)
    · obtain ⟨b, rfl⟩ := hk_par; exact frobenius_odd_zero hrec (heven hn) b
  · rcases Nat.even_or_odd k with hk_par | hk_par
    · obtain ⟨b, rfl⟩ := hk_par; simpa [two_mul] using frobenius_even_zero hrec (hodd hn) b
    · obtain ⟨a, rfl⟩ := hn; obtain ⟨b, rfl⟩ := hk_par
      have : 2 * a + 1 < 2 * b + 1 := hk.resolve_right (by omega)
      simpa [show 2 * a + 1 + 2 * (b - a) = 2 * b + 1 by omega] using hvan (b - a) (by omega)

/-!
## Downward Frobenius Recurrence and Normalization
-/

/-- First downward step of the Frobenius recurrence for `lam = n * (n + 1)` and `2 ≤ n`. -/
theorem frobenius_downward_step {c : ℕ → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hrec : ∀ k : ℕ,
      ((k : ℝ) + 1) * (k + 2) * c (k + 2) + ((n : ℝ) * (n + 1) - k * (k + 1)) * c k = 0) :
    2 * (2 * (n : ℝ) - 1) * c (n - 2) = -((n : ℝ) * ((n : ℝ) - 1)) * c n := by
  have h := hrec (n - 2)
  have hsub : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by push_cast [hn]; ring
  rw [Nat.sub_add_cancel hn, hsub] at h; linarith

/-- Repaired downward Frobenius recurrence for `2 * k ≤ n` (with `2 ^ k` prefactor). -/
theorem frobenius_downward_repaired {c : ℕ → ℝ} {n : ℕ}
    (hrec : ∀ k : ℕ,
      ((k : ℝ) + 1) * (k + 2) * c (k + 2) + ((n : ℝ) * (n + 1) - k * (k + 1)) * c k = 0)
    {k : ℕ} (hk : 2 * k ≤ n) :
    c (n - 2 * k) *
        ((2 : ℝ) ^ k * (k ! : ℝ) * ∏ i ∈ Finset.range k, ((2 * n - 2 * i - 1 : ℕ) : ℝ)) =
      (-1 : ℝ) ^ k * (n.descFactorial (2 * k) : ℝ) * c n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_le : 2 * k ≤ n := by omega
    have hm_le : 2 * k + 2 ≤ n := by omega
    have ih' := ih hk_le
    set m : ℕ := n - 2 * (k + 1)
    have hrec_m := hrec m
    have hm_cast : (m : ℝ) = (n : ℝ) - 2 * (k : ℝ) - 2 := by
      rw [show m = n - (2 * k + 2) by omega]; push_cast [hm_le]; ring
    rw [show m + 2 = n - 2 * k by omega, hm_cast] at hrec_m
    have hsub : ((2 * n - 2 * k - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 2 * (k : ℝ) - 1 := by
      rw [show 2 * n - 2 * k - 1 = 2 * n - (2 * k + 1) by omega]
      push_cast [show 2 * k + 1 ≤ 2 * n by omega]; ring
    have hstep : 2 * ((k : ℝ) + 1) * ((2 * n - 2 * k - 1 : ℕ) : ℝ) * c m =
        -(((n : ℝ) - 2 * (k : ℝ)) * ((n : ℝ) - 2 * (k : ℝ) - 1)) * c (n - 2 * k) := by
      rw [hsub]; linarith
    have hdesc : (n.descFactorial (2 * (k + 1)) : ℝ) = (n.descFactorial (2 * k) : ℝ) *
        ((n : ℝ) - 2 * (k : ℝ)) * ((n : ℝ) - 2 * (k : ℝ) - 1) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.descFactorial_succ,
        Nat.descFactorial_succ]
      push_cast [hk_le, show 2 * k + 1 ≤ n by omega]; ring
    set P : ℝ := ∏ i ∈ Finset.range k, ((2 * n - 2 * i - 1 : ℕ) : ℝ)
    rw [Finset.prod_range_succ, Nat.factorial_succ, pow_succ, hdesc]
    push_cast
    have hlhs : c (n - 2 * (k + 1)) * ((2 : ℝ) ^ k * 2 * (((k : ℝ) + 1) * (k ! : ℝ)) *
        (P * ((2 * n - 2 * k - 1 : ℕ) : ℝ))) =
        (2 * ((k : ℝ) + 1) * ((2 * n - 2 * k - 1 : ℕ) : ℝ) * c m) *
          ((2 : ℝ) ^ k * (k ! : ℝ) * P) := by ring
    rw [hlhs, hstep]
    linear_combination -(((n : ℝ) - 2 * (k : ℝ)) * ((n : ℝ) - 2 * (k : ℝ) - 1)) * ih'

private lemma two_mul_factorial_eq (n : ℕ) :
    (2 * n)! = 2 ^ n * n ! * ∏ i ∈ Finset.range n, (2 * i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ,
      ih, Finset.prod_range_succ, Nat.factorial_succ, pow_succ]; ring

/-- Equivalence of the two standard leading-coefficient normalizations:
`((2 * n).choose n : ℝ) / 2 ^ n = (∏ i ∈ range n, (2 * i + 1)) / n !`. -/
theorem choose_two_mul_div_pow_eq_prod_odd (n : ℕ) :
    ((2 * n).choose n : ℝ) / (2 : ℝ) ^ n =
      (∏ i ∈ Finset.range n, ((2 * i + 1 : ℕ) : ℝ)) / (n ! : ℝ) := by
  have hnat : (2 * n).choose n * n ! * n ! = (2 * n)! := by
    simpa [two_mul, mul_assoc] using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left n n)
  rw [two_mul_factorial_eq] at hnat
  have hnat' : (2 * n).choose n * n ! = 2 ^ n * ∏ i ∈ Finset.range n, (2 * i + 1) :=
    Nat.mul_right_cancel (Nat.factorial_pos n) (by linear_combination hnat)
  have hreal : ((2 * n).choose n : ℝ) * (n ! : ℝ) =
      (2 : ℝ) ^ n * ∏ i ∈ Finset.range n, ((2 * i + 1 : ℕ) : ℝ) := by
    simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod] using congr_arg (Nat.cast : ℕ → ℝ) hnat'
  rw [div_eq_div_iff (by positivity) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), hreal]
  ring

/-- Explicit closed form of `c (n - 2 * k)` under the standard normalization
`c n = (2n choose n) / 2^n` and `2 * k ≤ n`. -/
theorem frobenius_cnk {c : ℕ → ℝ} {n : ℕ}
    (hrec : ∀ k : ℕ,
      ((k : ℝ) + 1) * (k + 2) * c (k + 2) + ((n : ℝ) * (n + 1) - k * (k + 1)) * c k = 0)
    (hcn : c n = ((2 * n).choose n : ℝ) / (2 : ℝ) ^ n) {k : ℕ} (hk : 2 * k ≤ n) :
    c (n - 2 * k) =
      (-1 : ℝ) ^ k / ((2 : ℝ) ^ n * (k ! : ℝ)) *
        (((2 * n - 2 * k)! : ℝ) / (((n - 2 * k)! : ℝ) * ((n - k)! : ℝ))) := by
  have hrepaired := frobenius_downward_repaired hrec hk
  have hprod_split :
      ∏ j ∈ Finset.range n, ((2 * j + 1 : ℕ) : ℝ) =
        (∏ j ∈ Finset.range (n - k), ((2 * j + 1 : ℕ) : ℝ)) *
          ∏ i ∈ Finset.range k, ((2 * n - 2 * i - 1 : ℕ) : ℝ) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : k ≤ n), Finset.prod_range_add]
    congr 1
    rw [← Finset.prod_range_reflect (fun i ↦ ((2 * (n - k + i) + 1 : ℕ) : ℝ)) k]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have := Finset.mem_range.mp hi; congr 1; omega
  have h2nk_fac : ((2 * n - 2 * k)! : ℝ) =
      (2 : ℝ) ^ (n - k) * ((n - k)! : ℝ) * ∏ j ∈ Finset.range (n - k), ((2 * j + 1 : ℕ) : ℝ) := by
    have hnat : (2 * n - 2 * k)! =
        2 ^ (n - k) * (n - k)! * ∏ j ∈ Finset.range (n - k), (2 * j + 1) := by
      simpa [show 2 * (n - k) = 2 * n - 2 * k by omega] using two_mul_factorial_eq (n - k)
    simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod] using congr_arg (Nat.cast : ℕ → ℝ) hnat
  have hdesc_fac : (n.descFactorial (2 * k) : ℝ) * ((n - 2 * k)! : ℝ) = (n ! : ℝ) := by
    have hnat : n.descFactorial (2 * k) * (n - 2 * k)! = n ! := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      linear_combination Nat.choose_mul_factorial_mul_factorial hk
    simpa [Nat.cast_mul] using congr_arg (Nat.cast : ℕ → ℝ) hnat
  have hprod_ne : (∏ i ∈ Finset.range k, ((2 * n - 2 * i - 1 : ℕ) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi ↦
      Nat.cast_ne_zero.mpr (by have := Finset.mem_range.mp hi; omega : 2 * n - 2 * i - 1 ≠ 0)
  have hfac_n : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2pow : (2 : ℝ) ^ k * (2 : ℝ) ^ (n - k) = (2 : ℝ) ^ n := by
    rw [← pow_add, show k + (n - k) = n by omega]
  rw [hcn, choose_two_mul_div_pow_eq_prod_odd, hprod_split] at hrepaired
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 2 * k)),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))]
  refine mul_right_cancel₀ hprod_ne ?_
  calc
    c (n - 2 * k) * (2 : ℝ) ^ n * (k ! : ℝ) * ((n - 2 * k)! : ℝ) * ((n - k)! : ℝ) *
        (∏ i ∈ Finset.range k, ((2 * n - 2 * i - 1 : ℕ) : ℝ))
      = (c (n - 2 * k) * ((2 : ℝ) ^ k * (k ! : ℝ) *
          ∏ i ∈ Finset.range k, ((2 * n - 2 * i - 1 : ℕ) : ℝ))) *
          ((2 : ℝ) ^ (n - k) * ((n - 2 * k)! : ℝ) * ((n - k)! : ℝ)) := by rw [← h2pow]; ring
    _ = (-1 : ℝ) ^ k * (((n.descFactorial (2 * k) : ℝ) * ((n - 2 * k)! : ℝ)) / (n ! : ℝ)) *
          ((2 : ℝ) ^ (n - k) * ((n - k)! : ℝ) *
            ∏ j ∈ Finset.range (n - k), ((2 * j + 1 : ℕ) : ℝ)) *
          (∏ i ∈ Finset.range k, ((2 * n - 2 * i - 1 : ℕ) : ℝ)) := by rw [hrepaired]; ring
    _ = (-1 : ℝ) ^ k * ((2 * n - 2 * k)! : ℝ) *
          (∏ i ∈ Finset.range k, ((2 * n - 2 * i - 1 : ℕ) : ℝ)) := by
        rw [hdesc_fac, h2nk_fac, div_self hfac_n, mul_one]

/-!
## Uniqueness, Explicit Sum Formula, and Low-Degree Polynomials
-/

private lemma polynomial_ode_coeff_recurrence {p : ℝ[X]} {lam : ℝ}
    (hode : (1 - Polynomial.X ^ 2) * Polynomial.derivative^[2] p -
      Polynomial.C (2 : ℝ) * Polynomial.X * Polynomial.derivative p + Polynomial.C lam * p = 0)
    (k : ℕ) :
    ((k : ℝ) + 1) * (k + 2) * p.coeff (k + 2) + (lam - k * (k + 1)) * p.coeff k = 0 := by
  have hc := congr_arg (fun q : ℝ[X] ↦ q.coeff k) hode
  have hX (q : ℝ[X]) :
      (Polynomial.X * q).coeff k = if 1 ≤ k then q.coeff (k - 1) else 0 := by
    rw [← pow_one (Polynomial.X : ℝ[X]), Polynomial.coeff_X_pow_mul']
  have hX2 (q : ℝ[X]) :
      (Polynomial.X ^ 2 * q).coeff k = if 2 ≤ k then q.coeff (k - 2) else 0 :=
    Polynomial.coeff_X_pow_mul' q 2 k
  have hd2 (m : ℕ) :
      (Polynomial.derivative^[2] p).coeff m =
        p.coeff (m + 2) * ((m : ℝ) + 2) * ((m : ℝ) + 1) := by
    rw [Function.iterate_succ_apply', Function.iterate_one, Polynomial.coeff_derivative,
      Polynomial.coeff_derivative]
    simp only [add_assoc, Nat.cast_add, Nat.cast_one]; ring
  rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_zero, sub_mul, one_mul,
    Polynomial.coeff_sub, hX2, mul_assoc (Polynomial.C (2 : ℝ)), Polynomial.coeff_C_mul, hX,
    Polynomial.coeff_C_mul] at hc
  rcases k with _ | _ | k
  · rw [hd2] at hc; simp only [Nat.cast_zero, zero_add] at hc ⊢
    norm_num at hc; linear_combination hc
  · rw [hd2] at hc
    simp only [le_refl, ↓reduceIte, Nat.sub_self, Polynomial.coeff_derivative, Nat.cast_zero,
      zero_add, Nat.cast_one] at hc ⊢
    norm_num at hc; linear_combination hc
  · rw [hd2, hd2] at hc
    simp only [show 1 ≤ k + 2 by omega, show 2 ≤ k + 2 by omega, ↓reduceIte,
      show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega,
      Polynomial.coeff_derivative] at hc
    push_cast at hc ⊢; linear_combination hc

/-- Uniqueness of polynomial solutions to Legendre's ODE: any polynomial solving
`(1 - X^2) p'' - 2 X p' + n(n+1) p = 0` is `C (p.eval 1) * Polynomial.legendre n`. -/
theorem legendre_unique_of_ode {n : ℕ} {p : ℝ[X]}
    (hode : (1 - Polynomial.X ^ 2) * Polynomial.derivative^[2] p -
      Polynomial.C (2 : ℝ) * Polynomial.X * Polynomial.derivative p +
      Polynomial.C ((n : ℝ) * (n + 1)) * p = 0) :
    p = Polynomial.C (p.eval 1) * Polynomial.legendre n := by
  have hnatdeg : ∀ q : ℝ[X],
      (1 - Polynomial.X ^ 2) * Polynomial.derivative^[2] q -
        Polynomial.C (2 : ℝ) * Polynomial.X * Polynomial.derivative q +
        Polynomial.C ((n : ℝ) * (n + 1)) * q = 0 →
      q ≠ 0 → q.natDegree = n := by
    intro q hqode hqne
    have hrec := polynomial_ode_coeff_recurrence hqode q.natDegree
    have hhi : q.coeff (q.natDegree + 2) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hlead : q.coeff q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hqne
    rw [hhi, mul_zero, zero_add] at hrec
    have heq : (n : ℝ) * (n + 1) = (q.natDegree : ℝ) * (q.natDegree + 1) := by
      linarith [(mul_eq_zero.mp hrec).resolve_right hlead]
    have heqN : n * (n + 1) = q.natDegree * (q.natDegree + 1) := by exact_mod_cast heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
  let a : ℝ := (Polynomial.legendre n).coeff n
  let b : ℝ := p.coeff n
  let r : ℝ[X] := Polynomial.C a * p - Polynomial.C b * Polynomial.legendre n
  have hrode : (1 - Polynomial.X ^ 2) * Polynomial.derivative^[2] r -
      Polynomial.C (2 : ℝ) * Polynomial.X * Polynomial.derivative r +
      Polynomial.C ((n : ℝ) * (n + 1)) * r = 0 := by
    have hd1 : Polynomial.derivative r =
        Polynomial.C a * Polynomial.derivative p -
          Polynomial.C b * Polynomial.derivative (Polynomial.legendre n) := by simp [r]
    have hd2 : Polynomial.derivative^[2] r =
        Polynomial.C a * Polynomial.derivative^[2] p -
          Polynomial.C b * Polynomial.derivative^[2] (Polynomial.legendre n) := by
      simp [Function.iterate_succ_apply', hd1]
    rw [hd2, hd1]
    linear_combination Polynomial.C a * hode - Polynomial.C b * Polynomial.legendre_ode n
  have hr_zero : r = 0 := by
    by_contra hr_ne
    have hdeg := hnatdeg r hrode hr_ne
    have hlead : r.coeff n ≠ 0 := by
      rw [← hdeg]; exact Polynomial.leadingCoeff_ne_zero.mpr hr_ne
    exact hlead (by simp only [r, Polynomial.coeff_sub, Polynomial.coeff_C_mul, a, b]; ring)
  have ha_ne : a ≠ 0 := by
    have h := Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.legendre_ne_zero n)
    rwa [Polynomial.leadingCoeff, Polynomial.natDegree_legendre] at h
  have hp_eq : p = Polynomial.C (b / a) * Polynomial.legendre n := by
    have hc := congr_arg (Polynomial.C a⁻¹ * ·) (sub_eq_zero.mp hr_zero)
    rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ ha_ne, map_one, one_mul,
      ← mul_assoc, ← Polynomial.C_mul, ← div_eq_inv_mul] at hc
    exact hc
  have heval1 : p.eval 1 = b / a := by
    have he := congr_arg (Polynomial.eval 1) hp_eq
    simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.legendre_eval_one, mul_one]
      using he
  rwa [← heval1] at hp_eq

/-- Normalized uniqueness of polynomial solutions to Legendre's ODE: a polynomial solving
Legendre's ODE with `p.eval 1 = 1` equals `Polynomial.legendre n`. -/
theorem legendre_eq_of_ode_of_eval_one {n : ℕ} {p : ℝ[X]}
    (hode : (1 - Polynomial.X ^ 2) * Polynomial.derivative^[2] p -
      Polynomial.C (2 : ℝ) * Polynomial.X * Polynomial.derivative p +
      Polynomial.C ((n : ℝ) * (n + 1)) * p = 0)
    (h1 : p.eval 1 = 1) : p = Polynomial.legendre n := by
  simpa [h1] using legendre_unique_of_ode hode

private lemma iterate_derivative_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (m : ℕ) :
    Polynomial.derivative^[m] (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.derivative^[m] (f i) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply', ih, map_sum]

private lemma rodrigues_legendre_real (n : ℕ) :
    Polynomial.C ((2 : ℝ) ^ n * (n ! : ℝ)) * Polynomial.legendre n =
      Polynomial.derivative^[n] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n) := by
  let q : ℝ[X] := Polynomial.C (-1 / 2 : ℝ) * Polynomial.X + Polynomial.C (1 / 2 : ℝ)
  have hq : Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X) = q := by
    apply Polynomial.funext; intro x; simp [q]; ring
  have hbase : (Polynomial.X * (1 - Polynomial.X) : ℝ[X]).comp q =
      Polynomial.C (-1 / 4 : ℝ) * (Polynomial.X ^ 2 - 1) := by
    apply Polynomial.funext; intro x; simp [q]; ring
  have hpow : ((Polynomial.X ^ n * (1 - Polynomial.X) ^ n : ℝ[X])).comp q =
      Polynomial.C ((-1 / 4 : ℝ) ^ n) * (Polynomial.X ^ 2 - 1) ^ n := by
    rw [← mul_pow, Polynomial.pow_comp, hbase, mul_pow, ← Polynomial.C_pow]
  have hcomp : Polynomial.derivative^[n]
      ((Polynomial.X ^ n * (1 - Polynomial.X) ^ n : ℝ[X]).comp q) =
      Polynomial.C ((-1 / 2 : ℝ) ^ n) *
        (Polynomial.derivative^[n] (Polynomial.X ^ n * (1 - Polynomial.X) ^ n : ℝ[X])).comp q :=
    Polynomial.iterate_derivative_comp_C_mul_X_add_C _ (-1 / 2) (1 / 2) n
  have hshift : Polynomial.C (n ! : ℝ) * (Polynomial.shiftedLegendre n).map (algebraMap ℤ ℝ) =
      Polynomial.derivative^[n] (Polynomial.X ^ n * (1 - Polynomial.X) ^ n : ℝ[X]) := by
    have hs := congr_arg (Polynomial.map (algebraMap ℤ ℝ))
      (Polynomial.factorial_mul_shiftedLegendre_eq n)
    rw [Polynomial.map_mul, Polynomial.map_natCast, ← Polynomial.C_eq_natCast,
      ← Polynomial.iterate_derivative_map, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X] at hs
    exact hs
  rw [hpow, Polynomial.iterate_derivative_C_mul, ← hshift, Polynomial.mul_comp, Polynomial.C_comp,
    ← hq, ← Polynomial.legendre_def] at hcomp
  have hscale := congr_arg (Polynomial.C ((-4 : ℝ) ^ n) * ·) hcomp
  have hl : (-4 : ℝ) ^ n * (-1 / 4 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  have hr : (-4 : ℝ) ^ n * (-1 / 2 : ℝ) ^ n = (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
  rw [← mul_assoc, ← Polynomial.C_mul, hl, map_one, one_mul,
    ← mul_assoc, ← Polynomial.C_mul, hr, ← mul_assoc, ← Polynomial.C_mul] at hscale
  exact hscale.symm

/-- Explicit finite sum formula for classical Legendre polynomials:
`P_n(x) = (1 / 2^n) * ∑ k = 0..⌊n/2⌋, (-1)^k * C(n, k) * C(2n - 2k, n) * x^(n - 2k)`. -/
theorem legendre_eq_explicit_sum (n : ℕ) :
    Polynomial.legendre n =
      Polynomial.C (1 / (2 : ℝ) ^ n) *
        ∑ k ∈ Finset.range (n / 2 + 1),
          Polynomial.C ((-1 : ℝ) ^ k * (n.choose k : ℝ) * ((2 * n - 2 * k).choose n : ℝ)) *
            Polynomial.X ^ (n - 2 * k) := by
  have hrod := rodrigues_legendre_real n
  have hbin : (Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((-1 : ℝ) ^ k * (n.choose k : ℝ)) * Polynomial.X ^ (2 * n - 2 * k) := by
    rw [show (Polynomial.X ^ 2 - 1 : ℝ[X]) = -1 + Polynomial.X ^ 2 by ring, add_pow]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show (-1 : ℝ[X]) ^ k = Polynomial.C ((-1 : ℝ) ^ k) by simp, ← pow_mul,
      show 2 * (n - k) = 2 * n - 2 * k by omega, Polynomial.C_mul]
    simp [mul_comm, mul_assoc]
  have hderiv_sum :
      Polynomial.derivative^[n] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n) =
        ∑ k ∈ Finset.range (n + 1),
          Polynomial.C ((-1 : ℝ) ^ k * (n.choose k : ℝ) *
            ((2 * n - 2 * k).descFactorial n : ℝ)) * Polynomial.X ^ (n - 2 * k) := by
    rw [hbin, iterate_derivative_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Polynomial.iterate_derivative_C_mul, Polynomial.iterate_derivative_X_pow_eq_C_mul,
      ← mul_assoc, ← Polynomial.C_mul]
    rcases le_or_gt (2 * k) n with hle | hgt
    · rw [show 2 * n - 2 * k - n = n - 2 * k by omega]
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : 2 * n - 2 * k < n)]
  have hsub : Finset.range (n / 2 + 1) ⊆ Finset.range (n + 1) :=
    Finset.range_mono (by omega)
  have hzero : ∀ k ∈ Finset.range (n + 1), k ∉ Finset.range (n / 2 + 1) →
      Polynomial.C ((-1 : ℝ) ^ k * (n.choose k : ℝ) *
        ((2 * n - 2 * k).descFactorial n : ℝ)) * Polynomial.X ^ (n - 2 * k) = 0 := by
    intro k hk hk_not
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Finset.mem_range] at hk_not
    simp [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : 2 * n - 2 * k < n)]
  have hsum_eq :
      Polynomial.derivative^[n] ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ n) =
        Polynomial.C (n ! : ℝ) * ∑ k ∈ Finset.range (n / 2 + 1),
          Polynomial.C ((-1 : ℝ) ^ k * (n.choose k : ℝ) * ((2 * n - 2 * k).choose n : ℝ)) *
            Polynomial.X ^ (n - 2 * k) := by
    rw [hderiv_sum, ← Finset.sum_subset hsub hzero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.descFactorial_eq_factorial_mul_choose]; push_cast
    rw [← mul_assoc (Polynomial.C (n ! : ℝ)), ← Polynomial.C_mul]; congr 2; ring
  have hscale : Polynomial.C ((2 : ℝ) ^ n * (n ! : ℝ)) * Polynomial.legendre n =
      Polynomial.C ((2 : ℝ) ^ n * (n ! : ℝ)) * (Polynomial.C (1 / (2 : ℝ) ^ n) *
        ∑ k ∈ Finset.range (n / 2 + 1),
          Polynomial.C ((-1 : ℝ) ^ k * (n.choose k : ℝ) * ((2 * n - 2 * k).choose n : ℝ)) *
            Polynomial.X ^ (n - 2 * k)) := by
    rw [hrod, hsum_eq, ← mul_assoc, ← Polynomial.C_mul]
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    congr 2; field_simp [h2n]
  exact mul_left_cancel₀ (by simp [Nat.factorial_ne_zero]) hscale

/-- Leading coefficient of `Polynomial.legendre n` is `(2n choose n) / 2 ^ n`. -/
theorem leadingCoeff_legendre (n : ℕ) :
    (Polynomial.legendre n).leadingCoeff = ((2 * n).choose n : ℝ) / (2 : ℝ) ^ n := by
  rw [Polynomial.leadingCoeff, Polynomial.natDegree_legendre, legendre_eq_explicit_sum n,
    Polynomial.coeff_C_mul, ← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single 0]
  · rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp [div_eq_mul_inv, mul_comm]
  · intro k hk hk0
    have hk_le : 2 * k ≤ n := by rw [Finset.mem_range] at hk; omega
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      ite_eq_right_iff.mpr fun h ↦ by omega, mul_zero]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h0

/-- Explicit expression `P_0(X) = 1`. -/
theorem legendre_zero : Polynomial.legendre 0 = 1 := Polynomial.legendre_zero

/-- Explicit expression `P_1(X) = X`. -/
theorem legendre_one : Polynomial.legendre 1 = Polynomial.X := Polynomial.legendre_one

/-- Explicit expression `P_2(X) = (1 / 2) * (3 * X ^ 2 - 1)`. -/
theorem legendre_two :
    Polynomial.legendre 2 = Polynomial.C (1 / 2 : ℝ) * (3 * Polynomial.X ^ 2 - 1) := by
  apply Polynomial.funext; intro x
  rw [Polynomial.legendre_two]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]; ring

/-- Explicit expression `P_3(X) = (1 / 2) * (5 * X ^ 3 - 3 * X)`. -/
theorem legendre_three :
    Polynomial.legendre 3 =
      Polynomial.C (1 / 2 : ℝ) * (5 * Polynomial.X ^ 3 - 3 * Polynomial.X) := by
  apply Polynomial.funext; intro x
  rw [legendre_eq_explicit_sum 3]
  simp [Finset.sum_range_succ, Nat.choose]; ring

/-- Explicit expression `P_4(X) = (1 / 8) * (35 * X ^ 4 - 30 * X ^ 2 + 3)`. -/
theorem legendre_four :
    Polynomial.legendre 4 =
      Polynomial.C (1 / 8 : ℝ) * (35 * Polynomial.X ^ 4 - 30 * Polynomial.X ^ 2 + 3) := by
  apply Polynomial.funext; intro x
  rw [legendre_eq_explicit_sum 4]
  simp [Finset.sum_range_succ, Nat.choose]; ring

/-- Explicit expression `P_5(X) = (1 / 8) * (63 * X ^ 5 - 70 * X ^ 3 + 15 * X)`. -/
theorem legendre_five :
    Polynomial.legendre 5 =
      Polynomial.C (1 / 8 : ℝ) *
        (63 * Polynomial.X ^ 5 - 70 * Polynomial.X ^ 3 + 15 * Polynomial.X) := by
  apply Polynomial.funext; intro x
  rw [legendre_eq_explicit_sum 5]
  simp [Finset.sum_range_succ, Nat.choose]; ring

/-!
## Two-Adic Integrality and Legendre's `p`-Adic Valuation Formula
-/

private lemma two_not_dvd_prod_odd (m : ℕ) : ¬2 ∣ ∏ i ∈ Finset.range m, (2 * i + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.prod_range_succ, Nat.Prime.dvd_mul Nat.prime_two]
    rintro (h | h)
    · exact ih h
    · omega

private lemma multiplicity_two_prod_odd (m : ℕ) :
    multiplicity 2 (∏ i ∈ Finset.range m, (2 * i + 1)) = 0 :=
  multiplicity_eq_zero_of_not_dvd (two_not_dvd_prod_odd m)

private lemma pow_sub_padicValNat_dvd_choose_mul {n k : ℕ} (hk : 2 * k ≤ n) :
    2 ^ (n - padicValNat 2 (n !)) ∣ n.choose k * (2 * n - 2 * k).choose n := by
  let A : ℕ := n.choose k * (2 * n - 2 * k).choose n
  have hA_pos : 0 < A := Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  have h1 : n.choose k * (k ! * (n - k)!) = n ! := by
    simpa [mul_assoc] using Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n)
  have h2 : (2 * n - 2 * k).choose n * (n ! * (n - 2 * k)!) = (2 * n - 2 * k)! := by
    simpa [show 2 * n - 2 * k - n = n - 2 * k by omega, mul_assoc] using
      Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n - 2 * k)
  have hA_eq : A * k ! * (n - 2 * k)! * (n - k)! = (2 * n - 2 * k)! := by
    rw [show A * k ! * (n - 2 * k)! * (n - k)! =
        (n.choose k * (k ! * (n - k)!)) * (2 * n - 2 * k).choose n * (n - 2 * k)! by ring, h1]
    linear_combination h2
  have htwo_nk : (2 * n - 2 * k)! =
      2 ^ (n - k) * (n - k)! * ∏ i ∈ Finset.range (n - k), (2 * i + 1) := by
    simpa [show 2 * (n - k) = 2 * n - 2 * k by omega] using two_mul_factorial_eq (n - k)
  rw [htwo_nk] at hA_eq
  have hA_simp : A * k ! * (n - 2 * k)! =
      2 ^ (n - k) * ∏ i ∈ Finset.range (n - k), (2 * i + 1) :=
    Nat.mul_right_cancel (Nat.factorial_pos (n - k)) (by linear_combination hA_eq)
  have hval_lhs :
      multiplicity 2 (A * k ! * (n - 2 * k)!) =
        multiplicity 2 A + multiplicity 2 (k !) + multiplicity 2 ((n - 2 * k)!) := by
    rw [Nat.multiplicity_mul (mul_ne_zero hA_pos.ne' (Nat.factorial_ne_zero k))
        (Nat.factorial_ne_zero _),
      Nat.multiplicity_mul hA_pos.ne' (Nat.factorial_ne_zero k)]
  have hval_rhs :
      multiplicity 2 (2 ^ (n - k) * ∏ i ∈ Finset.range (n - k), (2 * i + 1)) = n - k := by
    rw [Nat.multiplicity_mul (pow_ne_zero _ (by norm_num)) (Finset.prod_ne_zero_iff.mpr
        fun i _ ↦ by omega),
      multiplicity_base_pow (by norm_num) (n - k), multiplicity_two_prod_odd, add_zero]
  have hval_eq :
      multiplicity 2 A + multiplicity 2 (k !) + multiplicity 2 ((n - 2 * k)!) = n - k :=
    hval_lhs.symm.trans ((congr_arg (multiplicity 2) hA_simp).trans hval_rhs)
  have hdvd_fac : (2 * k)! * (n - 2 * k)! ∣ n ! :=
    ⟨n.choose (2 * k), by linear_combination (Nat.choose_mul_factorial_mul_factorial hk).symm⟩
  have hm_le : multiplicity 2 ((2 * k)! * (n - 2 * k)!) ≤ multiplicity 2 (n !) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact (multiplicity_dvd_iff_le (Nat.factorial_ne_zero n)).mp
      (dvd_trans (pow_multiplicity_dvd 2 _) hdvd_fac)
  have h2k_val : multiplicity 2 ((2 * k)!) = k + multiplicity 2 (k !) := by
    rw [two_mul_factorial_eq, Nat.multiplicity_mul
        (mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.factorial_ne_zero k))
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ by omega),
      Nat.multiplicity_mul (pow_ne_zero _ (by norm_num)) (Nat.factorial_ne_zero k),
      multiplicity_base_pow (by norm_num) k, multiplicity_two_prod_odd, add_zero]
  have hm_sum :
      k + multiplicity 2 (k !) + multiplicity 2 ((n - 2 * k)!) ≤ multiplicity 2 (n !) := by
    rwa [Nat.multiplicity_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
      h2k_val] at hm_le
  have hval_le : n - padicValNat 2 (n !) ≤ multiplicity 2 A := by
    rw [Nat.padicValNat_def]; omega
  exact (Nat.pow_dvd_iff_le_multiplicity (by norm_num) hA_pos.ne').mpr hval_le

/-- Clearing denominators by `2 ^ padicValNat 2 (n !)` makes `Polynomial.legendre n` an
integer polynomial. -/
theorem legendre_padicVal_two_integral (n : ℕ) :
    ∃ q : ℤ[X],
      q.map (algebraMap ℤ ℝ) =
        Polynomial.C ((2 ^ padicValNat 2 (n !) : ℕ) : ℝ) * Polynomial.legendre n := by
  let v : ℕ := padicValNat 2 (n !)
  have hv_le : v ≤ n := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    simpa [v, Nat.padicValNat_def] using multiplicity_factorial_le (p := 2) n
  let q : ℤ[X] := ∑ k ∈ Finset.range (n / 2 + 1),
    Polynomial.C ((-1 : ℤ) ^ k *
      (((n.choose k * (2 * n - 2 * k).choose n) / 2 ^ (n - v) : ℕ) : ℤ)) *
      Polynomial.X ^ (n - 2 * k)
  refine ⟨q, ?_⟩
  rw [legendre_eq_explicit_sum n, ← mul_assoc, ← Polynomial.C_mul]
  have hscale :
      ((2 ^ v : ℕ) : ℝ) * (1 / (2 : ℝ) ^ n) = 1 / ((2 ^ (n - v) : ℕ) : ℝ) := by
    have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ v * (2 : ℝ) ^ (n - v) := by
      rw [← pow_add, Nat.add_sub_cancel' hv_le]
    push_cast; rw [hpow]
    field_simp
  rw [hscale, Finset.mul_sum]
  simp only [q, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : 2 * k ≤ n := by rw [Finset.mem_range] at hk; omega
  have hdiv : ((n.choose k * (2 * n - 2 * k).choose n / 2 ^ (n - v) : ℕ) : ℝ) =
      (n.choose k : ℝ) * ((2 * n - 2 * k).choose n : ℝ) / ((2 ^ (n - v) : ℕ) : ℝ) := by
    rw [Nat.cast_div (pow_sub_padicValNat_dvd_choose_mul hk_le) (by positivity), Nat.cast_mul]
  rw [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast,
    hdiv, ← mul_assoc (Polynomial.C _), ← Polynomial.C_mul]
  congr 2; ring

/-- Legendre's `p`-adic valuation formula for factorials: for prime `p` and natural `n`,
`padicValNat p (n !) = ∑ k ∈ Finset.Icc 1 (Nat.log p n), n / p ^ k`. -/
theorem padicValNat_factorial_eq_sum_log {p n : ℕ} (hp : p.Prime) :
    padicValNat p (n !) = ∑ k ∈ Finset.Icc 1 (Nat.log p n), n / p ^ k := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.padicValNat_def, multiplicity_factorial (Nat.lt_add_one (Nat.log p n)),
    ← Order.succ_eq_add_one, Finset.Ico_succ_right_eq_Icc]

/-- Infinite-series form of Legendre's `p`-adic valuation formula for factorials: for prime `p`
and natural `n`, `HasSum (fun k : ℕ ↦ n / p ^ (k + 1)) (padicValNat p (n !))`. -/
theorem hasSum_div_pow_padicValNat_factorial {p n : ℕ} (hp : p.Prime) :
    HasSum (fun k : ℕ ↦ n / p ^ (k + 1)) (padicValNat p (n !)) := by
  have hsum : ∑ k ∈ Finset.range (Nat.log p n), n / p ^ (k + 1) = padicValNat p (n !) := by
    rw [padicValNat_factorial_eq_sum_log hp, ← Finset.Ico_succ_right_eq_Icc,
      Order.succ_eq_add_one, Finset.sum_Ico_eq_sum_range]
    simp [add_comm]
  rw [← hsum]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  exact Nat.div_eq_of_lt ((Nat.lt_pow_succ_log_self hp.one_lt n).trans_le
    (Nat.pow_le_pow_right hp.pos (Nat.add_le_add_right hk 1)))

end Papers.arxiv_2210_10942
