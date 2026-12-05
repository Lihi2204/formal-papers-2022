module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vutha Vichhea Chea, Luc Vinet, Meri Zaimi,
   Alexei Zhedanov, "An algebraic treatment of the Pastro polynomials on the real line",
   arXiv:2210.15260v1, https://arxiv.org/abs/2210.15260, DOI: https://doi.org/10.1090/proc/16458.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Papers.arxiv_2210_15260.BaxterSystem

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination

/-!
# Baxter Normalization and Zhedanov Quadrature Biorthogonality

This module develops Zhedanov's finite-grid quadrature biorthogonality theorem for Baxter
polynomial systems over arbitrary commutative rings and fields under standard Lean axioms.

We define the Baxter normalization constants `Papers.arxiv_2210_15260.baxterNorm` and discrete
quadrature weights `Papers.arxiv_2210_15260.baxterWeight`, establish root nonvanishing, linear
factorization, simplicity, and nonvanishing of the partner evaluations and weights under Zhedanov's
truncation conditions, and prove finite-grid discrete biorthogonality via a polynomial
Christoffel–Darboux telescoping identity and square-matrix inverse commutativity.

## Main declarations

* `Papers.arxiv_2210_15260.baxterNorm`, `Papers.arxiv_2210_15260.baxterNorm_def`,
  `Papers.arxiv_2210_15260.baxterNorm_zero`, `Papers.arxiv_2210_15260.baxterNorm_succ`:
  Baxter normalization constants and recurrence identities.
* `Papers.arxiv_2210_15260.baxterWeight`, `Papers.arxiv_2210_15260.baxterWeight_def`:
  discrete quadrature weights at truncation order `N`.
* `Papers.arxiv_2210_15260.baxterNorm_mul_pred_eq_one`,
  `Papers.arxiv_2210_15260.baxterNorm_coeff_pred_left_ne_zero`,
  `Papers.arxiv_2210_15260.baxterNorm_coeff_pred_right_ne_zero`,
  `Papers.arxiv_2210_15260.SatisfiesBaxterRecurrence.root_ne_zero`,
  `Papers.arxiv_2210_15260.SatisfiesBaxterRecurrence.eq_prod_X_sub_C`,
  `Papers.arxiv_2210_15260.SatisfiesBaxterRecurrence.derivative_eval_ne_zero`,
  `Papers.arxiv_2210_15260.SatisfiesBaxterRecurrence.eval_inv_pred_ne_zero`,
  `Papers.arxiv_2210_15260.SatisfiesBaxterRecurrence.baxterWeight_ne_zero`: root nonvanishing,
  factorization, simplicity, and nonvanishing of partner evaluations and quadrature weights.
* `Papers.arxiv_2210_15260.baxter_quadrature_biorthogonality_fin`,
  `Papers.arxiv_2210_15260.baxter_quadrature_biorthogonality`,
  `Papers.arxiv_2210_15260.sum_baxterWeight_eq_one`: Zhedanov's finite discrete biorthogonality
  theorem and weight normalization.

## Source correspondence

* `main.tex` (`arXiv:2210.15260v1`, Subsection `\label{ssec:Baxter}`,
  under standard Lean axioms):
  * `\label{norm h}`: `Papers.arxiv_2210_15260.baxterNorm`,
    `Papers.arxiv_2210_15260.baxterNorm_def`, `Papers.arxiv_2210_15260.baxterNorm_zero`,
    `Papers.arxiv_2210_15260.baxterNorm_succ`.
  * `\label{cond 1}`, `\label{cond 2}`:
    `Papers.arxiv_2210_15260.baxterNorm_mul_pred_eq_one`,
    `Papers.arxiv_2210_15260.baxterNorm_coeff_pred_left_ne_zero`,
    `Papers.arxiv_2210_15260.baxterNorm_coeff_pred_right_ne_zero`,
    `Papers.arxiv_2210_15260.SatisfiesBaxterRecurrence.root_ne_zero`,
    `Papers.arxiv_2210_15260.SatisfiesBaxterRecurrence.eq_prod_X_sub_C`,
    `Papers.arxiv_2210_15260.SatisfiesBaxterRecurrence.derivative_eval_ne_zero`,
    `Papers.arxiv_2210_15260.SatisfiesBaxterRecurrence.eval_inv_pred_ne_zero`,
    `Papers.arxiv_2210_15260.SatisfiesBaxterRecurrence.baxterWeight_ne_zero`.
  * `\label{rel biorth}`, `\label{eq weight}`: `Papers.arxiv_2210_15260.baxterWeight`,
    `Papers.arxiv_2210_15260.baxterWeight_def`,
    `Papers.arxiv_2210_15260.baxter_quadrature_biorthogonality_fin`,
    `Papers.arxiv_2210_15260.baxter_quadrature_biorthogonality`,
    `Papers.arxiv_2210_15260.sum_baxterWeight_eq_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_15260

open Polynomial

/-! ### 1. Baxter Normalization Constants -/

section BaxterNorm

variable {R : Type*} [CommRing R]

/-- The Baxter normalization constant `h_n = ∏ k ∈ Finset.range n, (1 - α k * β k)`. -/
def baxterNorm (α β : ℕ → R) (n : ℕ) : R :=
  ∏ k ∈ Finset.range n, (1 - α k * β k)

/-- Unfolded product formula for `baxterNorm`. -/
theorem baxterNorm_def (α β : ℕ → R) (n : ℕ) :
    baxterNorm α β n = ∏ k ∈ Finset.range n, (1 - α k * β k) := rfl

/-- Initial value `baxterNorm α β 0 = 1`. -/
@[simp, grind =]
theorem baxterNorm_zero (α β : ℕ → R) : baxterNorm α β 0 = 1 := rfl

/-- Multiplicative step `baxterNorm α β (n + 1) = baxterNorm α β n * (1 - α n * β n)`. -/
@[grind =]
theorem baxterNorm_succ (α β : ℕ → R) (n : ℕ) :
    baxterNorm α β (n + 1) = baxterNorm α β n * (1 - α n * β n) :=
  Finset.prod_range_succ _ n

end BaxterNorm

/-! ### 2. Quadrature Weights, Root Simplicity, and Zhedanov Biorthogonality -/

section QuadratureBiorthogonality

variable {K : Type*} [Field K]

/-- Discrete quadrature weight `w(x) = h_{N - 1} / (P_N'(x) Q_{N - 1}(x⁻¹))` associated with
Baxter's recurrence at truncation order `N`. -/
noncomputable def baxterWeight (P Q : ℕ → K[X]) (α β : ℕ → K) (N : ℕ) (x : K) : K :=
  baxterNorm α β (N - 1) / ((Polynomial.derivative (P N)).eval x * (Q (N - 1)).eval x⁻¹)

/-- Unfolded quotient formula for `baxterWeight`. -/
theorem baxterWeight_def (P Q : ℕ → K[X]) (α β : ℕ → K) (N : ℕ) (x : K) :
    baxterWeight P Q α β N x =
      baxterNorm α β (N - 1) / ((Polynomial.derivative (P N)).eval x * (Q (N - 1)).eval x⁻¹) :=
  rfl

/-- Under Zhedanov's truncation condition (`baxterNorm α β n ≠ 0` for `n < N` and
`baxterNorm α β N = 0` with `0 < N`), the terminal recurrence coefficients satisfy
`α (N - 1) * β (N - 1) = 1`. -/
theorem baxterNorm_mul_pred_eq_one {α β : ℕ → K} {N : ℕ} (hN : 0 < N)
    (hh_ne : ∀ n < N, baxterNorm α β n ≠ 0) (hh_zero : baxterNorm α β N = 0) :
    α (N - 1) * β (N - 1) = 1 := by
  have hsucc : baxterNorm α β N = baxterNorm α β (N - 1) * (1 - α (N - 1) * β (N - 1)) := by
    conv_lhs => rw [← Nat.sub_add_cancel hN, baxterNorm_succ]
  rw [hh_zero, eq_comm, mul_eq_zero] at hsucc
  rcases hsucc with hpred | hsub
  · exact absurd hpred (hh_ne (N - 1) (Nat.sub_lt hN zero_lt_one))
  · linear_combination -hsub

/-- Under Zhedanov's truncation condition, `α (N - 1) ≠ 0`. -/
theorem baxterNorm_coeff_pred_left_ne_zero {α β : ℕ → K} {N : ℕ} (hN : 0 < N)
    (hh_ne : ∀ n < N, baxterNorm α β n ≠ 0) (hh_zero : baxterNorm α β N = 0) :
    α (N - 1) ≠ 0 :=
  left_ne_zero_of_mul_eq_one (baxterNorm_mul_pred_eq_one hN hh_ne hh_zero)

/-- Under Zhedanov's truncation condition, `β (N - 1) ≠ 0`. -/
theorem baxterNorm_coeff_pred_right_ne_zero {α β : ℕ → K} {N : ℕ} (hN : 0 < N)
    (hh_ne : ∀ n < N, baxterNorm α β n ≠ 0) (hh_zero : baxterNorm α β N = 0) :
    β (N - 1) ≠ 0 :=
  right_ne_zero_of_mul_eq_one (baxterNorm_mul_pred_eq_one hN hh_ne hh_zero)

/-- Every root `x s` of `P N` is nonzero under Zhedanov's truncation condition, since
`(P N).eval 0 = -α (N - 1) ≠ 0`. -/
theorem SatisfiesBaxterRecurrence.root_ne_zero {P Q : ℕ → K[X]} {α β : ℕ → K} {N : ℕ}
    {x : Fin N → K} (hB : SatisfiesBaxterRecurrence P Q α β) (hN : 0 < N)
    (hh_ne : ∀ n < N, baxterNorm α β n ≠ 0) (hh_zero : baxterNorm α β N = 0)
    (hx_root : ∀ s : Fin N, (P N).eval (x s) = 0) (s : Fin N) :
    x s ≠ 0 := by
  intro hs0
  have hev0 : (P N).eval 0 = -α (N - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hN]
    exact hB.eval_zero_succ_left (N - 1)
  have h0 : (P N).eval 0 = 0 := hs0 ▸ hx_root s
  exact baxterNorm_coeff_pred_left_ne_zero hN hh_ne hh_zero (neg_eq_zero.mp (hev0.symm.trans h0))

private lemma prod_X_sub_C_dvd_of_eval_eq_zero {p : K[X]} {ι : Type*} {x : ι → K}
    (hx_inj : Function.Injective x) (S : Finset ι) (hroot : ∀ s ∈ S, p.eval (x s) = 0) :
    (∏ s ∈ S, (X - C (x s))) ∣ p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S' ha ih =>
    rw [Finset.prod_insert ha]
    obtain ⟨q, hq⟩ := ih fun s hs ↦ hroot s (Finset.mem_insert_of_mem hs)
    have ha_eval : p.eval (x a) = 0 := hroot a (Finset.mem_insert_self a S')
    rw [hq, eval_mul, eval_prod] at ha_eval
    have hprod_ne : (∏ s ∈ S', (X - C (x s)).eval (x a)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro s hs
      rw [eval_sub, eval_X, eval_C, sub_ne_zero]
      exact hx_inj.ne fun h_eq ↦ ha (h_eq ▸ hs)
    have hq_root : q.IsRoot (x a) := (mul_eq_zero.mp ha_eval).resolve_left hprod_ne
    obtain ⟨r, hr⟩ := dvd_iff_isRoot.mpr hq_root
    exact ⟨r, by rw [hq, hr]; ring⟩

/-- When `x : Fin N → K` injectively enumerates `N` roots of `P N`, `P N` factors completely as
`∏ s : Fin N, (X - C (x s))`. -/
theorem SatisfiesBaxterRecurrence.eq_prod_X_sub_C {P Q : ℕ → K[X]} {α β : ℕ → K} {N : ℕ}
    {x : Fin N → K} (hB : SatisfiesBaxterRecurrence P Q α β)
    (hx_inj : Function.Injective x) (hx_root : ∀ s : Fin N, (P N).eval (x s) = 0) :
    P N = ∏ s : Fin N, (X - C (x s)) := by
  obtain ⟨r, hr⟩ :=
    prod_X_sub_C_dvd_of_eval_eq_zero hx_inj Finset.univ fun s _ ↦ hx_root s
  have hPm : (P N).Monic := hB.monic_left N
  have hPd : (P N).natDegree = N := hB.natDegree_left N
  set g : K[X] := ∏ s : Fin N, (X - C (x s))
  have hgm : g.Monic := monic_prod_of_monic _ _ fun s _ ↦ monic_X_sub_C (x s)
  have hgd : g.natDegree = N := by
    rw [natDegree_prod_of_monic _ _ fun s _ ↦ monic_X_sub_C (x s)]
    simp
  have hr_ne : r ≠ 0 := right_ne_zero_of_mul (hr ▸ hPm.ne_zero)
  have hrd : r.natDegree = 0 := by
    have hmul_deg := natDegree_mul hgm.ne_zero hr_ne
    rw [← hr, hPd, hgd] at hmul_deg
    omega
  rw [eq_C_of_natDegree_eq_zero hrd] at hr
  have hc1 : r.coeff 0 = 1 := by
    have hlc := congrArg leadingCoeff hr
    rw [hPm.leadingCoeff, leadingCoeff_mul, hgm.leadingCoeff, one_mul, leadingCoeff_C] at hlc
    exact hlc.symm
  rw [hr, hc1, C_1, mul_one]

/-- When `x : Fin N → K` injectively enumerates `N` roots of `P N`, every `x s` is a simple root:
`(Polynomial.derivative (P N)).eval (x s) ≠ 0`. -/
theorem SatisfiesBaxterRecurrence.derivative_eval_ne_zero {P Q : ℕ → K[X]} {α β : ℕ → K}
    {N : ℕ} {x : Fin N → K} (hB : SatisfiesBaxterRecurrence P Q α β)
    (hx_inj : Function.Injective x) (hx_root : ∀ s : Fin N, (P N).eval (x s) = 0) (s : Fin N) :
    (Polynomial.derivative (P N)).eval (x s) ≠ 0 := by
  classical
  have hfac : P N = (X - C (x s)) * ∏ t ∈ Finset.univ.erase s, (X - C (x t)) := by
    rw [hB.eq_prod_X_sub_C hx_inj hx_root, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
  rw [hfac, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
    eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero, eval_prod,
    Finset.prod_ne_zero_iff]
  intro t ht
  rw [eval_sub, eval_X, eval_C, sub_ne_zero]
  exact hx_inj.ne (Finset.ne_of_mem_erase ht).symm

/-- Polynomial Christoffel–Darboux telescoping identity for a Baxter recurrence at any nonzero
point `y : K` when `baxterNorm α β k ≠ 0` for all `k < N` (`0 < N`). -/
private lemma SatisfiesBaxterRecurrence.christoffel_darboux_telescope
    {P Q : ℕ → K[X]} {α β : ℕ → K} (hB : SatisfiesBaxterRecurrence P Q α β)
    {N : ℕ} (hN : 0 < N) (hh_ne : ∀ n < N, baxterNorm α β n ≠ 0)
    {y : K} (hy : y ≠ 0) :
    (1 - C y⁻¹ * X) * ∑ k ∈ Finset.range N,
        C ((Q k).eval y⁻¹ / baxterNorm α β k) * P k =
      C (baxterNorm α β (N - 1))⁻¹ *
        (C ((y ^ (N - 1))⁻¹ * (P (N - 1)).eval y) * (Q (N - 1)).reflect (N - 1) -
          C (y⁻¹ * (Q (N - 1)).eval y⁻¹) * X * P (N - 1)) := by
  let Phat : ℕ → K := fun k ↦ (y ^ k)⁻¹ * (P k).eval y
  let Qhat : ℕ → K := fun k ↦ (Q k).eval y⁻¹
  let Qstar : ℕ → K[X] := fun k ↦ (Q k).reflect k
  let F : ℕ → K[X] := fun k ↦
    C (baxterNorm α β k)⁻¹ * (C (Phat k) * Qstar k - C (Qhat k) * P k)
  have hPhat_succ : ∀ k, Phat (k + 1) = Phat k - α k * y⁻¹ * Qhat k := fun k ↦ by
    have hyk : y ^ k ≠ 0 := pow_ne_zero k hy
    dsimp only [Phat, Qhat]; rw [hB.eval_succ_left k hy, pow_succ, mul_inv]; field_simp [hy, hyk]
  have hQhat_succ : ∀ k, Qhat (k + 1) = y⁻¹ * Qhat k - β k * Phat k := fun k ↦ by
    dsimp only [Phat, Qhat]; rw [hB.eval_succ_right k (inv_ne_zero hy), inv_inv, inv_pow]; ring
  have hCD : ∀ k, C (Phat (k + 1)) * Qstar (k + 1) - C (Qhat (k + 1)) * P (k + 1) =
      C (1 - α k * β k) * (C (Phat k) * Qstar k - C (y⁻¹ * Qhat k) * X * P k) := fun k ↦ by
    dsimp only [Qstar]
    rw [hPhat_succ k, hQhat_succ k, hB.reflect_succ_right k, hB.succ_left k]
    simp only [map_sub, map_mul, map_one]; ring
  have hstep : ∀ k < N - 1,
      (1 - C y⁻¹ * X) * (C (Qhat k / baxterNorm α β k) * P k) = F (k + 1) - F k := by
    intro k hk
    have hhk : baxterNorm α β k ≠ 0 := hh_ne k (by omega)
    have hhk1 : baxterNorm α β (k + 1) ≠ 0 := hh_ne (k + 1) (by omega)
    have hinv : (baxterNorm α β (k + 1))⁻¹ * (1 - α k * β k) = (baxterNorm α β k)⁻¹ := by
      rw [baxterNorm_succ] at hhk1 ⊢
      have hfac : 1 - α k * β k ≠ 0 := right_ne_zero_of_mul hhk1
      field_simp [hhk, hfac]
    have hF_succ : F (k + 1) =
        C (baxterNorm α β k)⁻¹ * (C (Phat k) * Qstar k - C (y⁻¹ * Qhat k) * X * P k) := by
      dsimp only [F]; rw [hCD k, ← mul_assoc, ← C_mul, hinv]
    rw [hF_succ]; dsimp only [F]; rw [div_eq_mul_inv]; simp only [map_mul]; ring
  have hF0 : F 0 = 0 := by simp [F, Phat, Qhat, Qstar, hB.zero_left, hB.zero_right]
  have hsum_init :
      ∑ k ∈ Finset.range (N - 1), (1 - C y⁻¹ * X) * (C (Qhat k / baxterNorm α β k) * P k) =
        F (N - 1) := by
    rw [Finset.sum_congr rfl fun k hk ↦ hstep k (Finset.mem_range.mp hk),
      Finset.sum_range_sub F (N - 1), hF0, sub_zero]
  conv_lhs => rw [← Nat.sub_add_cancel hN, Finset.sum_range_succ, mul_add, Finset.mul_sum]
  change (∑ k ∈ Finset.range (N - 1), (1 - C y⁻¹ * X) * (C (Qhat k / baxterNorm α β k) * P k)) +
      (1 - C y⁻¹ * X) * (C (Qhat (N - 1) / baxterNorm α β (N - 1)) * P (N - 1)) =
    C (baxterNorm α β (N - 1))⁻¹ *
      (C (Phat (N - 1)) * Qstar (N - 1) - C (y⁻¹ * Qhat (N - 1)) * X * P (N - 1))
  rw [hsum_init]; dsimp only [F]; rw [div_eq_mul_inv]; simp only [map_mul]; ring

/-- Polynomial Lagrange-interpolator identity at root `x t` of `P N`:
`(X - C (x t)) * ∑ k : Fin N, C ((Q k).eval (x t)⁻¹ / baxterNorm α β k) * P k =
  C ((Q (N - 1)).eval (x t)⁻¹ / baxterNorm α β (N - 1)) * P N`. -/
private lemma SatisfiesBaxterRecurrence.mul_X_sub_C_sum_eq_P_N
    {P Q : ℕ → K[X]} {α β : ℕ → K} {N : ℕ} {x : Fin N → K}
    (hB : SatisfiesBaxterRecurrence P Q α β) (hN : 0 < N)
    (hh_ne : ∀ n < N, baxterNorm α β n ≠ 0) (hh_zero : baxterNorm α β N = 0)
    (hx_root : ∀ s : Fin N, (P N).eval (x s) = 0) (t : Fin N) :
    (X - C (x t)) * ∑ k : Fin N, C ((Q k).eval (x t)⁻¹ / baxterNorm α β k) * P k =
      C ((Q (N - 1)).eval (x t)⁻¹ / baxterNorm α β (N - 1)) * P N := by
  have hxt : x t ≠ 0 := hB.root_ne_zero hN hh_ne hh_zero hx_root t
  have hCD := hB.christoffel_darboux_telescope hN hh_ne hxt
  have hPN_eval : (P ((N - 1) + 1)).eval (x t) = 0 := by
    rw [Nat.sub_add_cancel hN]; exact hx_root t
  have hPhat_pred :
      ((x t) ^ (N - 1))⁻¹ * (P (N - 1)).eval (x t) =
        α (N - 1) * (x t)⁻¹ * (Q (N - 1)).eval (x t)⁻¹ := by
    have hstep := hB.eval_succ_left (N - 1) hxt
    rw [hPN_eval] at hstep
    have hxt_pow : (x t) ^ (N - 1) ≠ 0 := pow_ne_zero (N - 1) hxt
    apply mul_left_cancel₀ (mul_ne_zero hxt hxt_pow)
    calc
      x t * (x t) ^ (N - 1) * (((x t) ^ (N - 1))⁻¹ * (P (N - 1)).eval (x t))
        = x t * (((x t) ^ (N - 1) * ((x t) ^ (N - 1))⁻¹) * (P (N - 1)).eval (x t)) := by ring
      _ = x t * (P (N - 1)).eval (x t) := by rw [mul_inv_cancel₀ hxt_pow, one_mul]
      _ = α (N - 1) * (x t) ^ (N - 1) * (Q (N - 1)).eval (x t)⁻¹ := by linear_combination -hstep
      _ = α (N - 1) * (x t * (x t)⁻¹) * (x t) ^ (N - 1) * (Q (N - 1)).eval (x t)⁻¹ := by
          rw [mul_inv_cancel₀ hxt, mul_one]
      _ = x t * (x t) ^ (N - 1) * (α (N - 1) * (x t)⁻¹ * (Q (N - 1)).eval (x t)⁻¹) := by ring
  have hPN_poly :
      C (α (N - 1)) * (Q (N - 1)).reflect (N - 1) - X * P (N - 1) = -P N := by
    have hstep := hB.succ_left (N - 1); rw [Nat.sub_add_cancel hN] at hstep
    linear_combination hstep
  rw [hPhat_pred] at hCD
  have hrhs :
      C (baxterNorm α β (N - 1))⁻¹ *
          (C (α (N - 1) * (x t)⁻¹ * (Q (N - 1)).eval (x t)⁻¹) * (Q (N - 1)).reflect (N - 1) -
            C ((x t)⁻¹ * (Q (N - 1)).eval (x t)⁻¹) * X * P (N - 1)) =
        -C (x t)⁻¹ * C ((Q (N - 1)).eval (x t)⁻¹ / baxterNorm α β (N - 1)) * P N := by
    calc
      C (baxterNorm α β (N - 1))⁻¹ *
          (C (α (N - 1) * (x t)⁻¹ * (Q (N - 1)).eval (x t)⁻¹) * (Q (N - 1)).reflect (N - 1) -
            C ((x t)⁻¹ * (Q (N - 1)).eval (x t)⁻¹) * X * P (N - 1))
        = C (x t)⁻¹ * C ((Q (N - 1)).eval (x t)⁻¹ / baxterNorm α β (N - 1)) *
            (C (α (N - 1)) * (Q (N - 1)).reflect (N - 1) - X * P (N - 1)) := by
          rw [div_eq_mul_inv]; simp only [map_mul]; ring
      _ = -C (x t)⁻¹ * C ((Q (N - 1)).eval (x t)⁻¹ / baxterNorm α β (N - 1)) * P N := by
          rw [hPN_poly]; ring
  rw [hrhs, ← Fin.sum_univ_eq_sum_range] at hCD
  have hmul : -C (x t) * ((1 - C (x t)⁻¹ * X) *
      ∑ k : Fin N, C ((Q k).eval (x t)⁻¹ / baxterNorm α β k) * P k) =
      -C (x t) * (-C (x t)⁻¹ * C ((Q (N - 1)).eval (x t)⁻¹ / baxterNorm α β (N - 1)) * P N) :=
    congrArg (fun p : K[X] ↦ -C (x t) * p) hCD
  have hlhs : -C (x t) * (1 - C (x t)⁻¹ * X) = X - C (x t) := by
    calc
      -C (x t) * (1 - C (x t)⁻¹ * X) = C (x t * (x t)⁻¹) * X - C (x t) := by rw [C_mul]; ring
      _ = X - C (x t) := by rw [mul_inv_cancel₀ hxt, C_1, one_mul]
  have hrhs2 :
      -C (x t) * (-C (x t)⁻¹ * C ((Q (N - 1)).eval (x t)⁻¹ / baxterNorm α β (N - 1)) * P N) =
        C ((Q (N - 1)).eval (x t)⁻¹ / baxterNorm α β (N - 1)) * P N := by
    calc
      -C (x t) * (-C (x t)⁻¹ * C ((Q (N - 1)).eval (x t)⁻¹ / baxterNorm α β (N - 1)) * P N)
        = C (x t * (x t)⁻¹) * C ((Q (N - 1)).eval (x t)⁻¹ / baxterNorm α β (N - 1)) * P N := by
          rw [C_mul]; ring
      _ = C ((Q (N - 1)).eval (x t)⁻¹ / baxterNorm α β (N - 1)) * P N := by
          rw [mul_inv_cancel₀ hxt, C_1, one_mul]
  rw [← mul_assoc, hlhs, hrhs2] at hmul
  exact hmul

private lemma SatisfiesBaxterRecurrence.eq_zero_of_sum_C_mul_eq_zero
    {P Q : ℕ → K[X]} {α β : ℕ → K} (hB : SatisfiesBaxterRecurrence P Q α β) (c : ℕ → K) :
    ∀ n, ∑ k ∈ Finset.range n, C (c k) * P k = 0 → ∀ k < n, c k = 0
  | 0, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | n + 1, hsum, k, hk => by
    have hcoeff := congrArg (fun p : K[X] ↦ p.coeff n) hsum
    rw [finsetSum_coeff, coeff_zero, Finset.sum_range_succ, coeff_C_mul,
      hB.coeff_self_left n, mul_one] at hcoeff
    have hinit_zero : ∑ j ∈ Finset.range n, (C (c j) * P j).coeff n = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [coeff_C_mul, coeff_eq_zero_of_degree_lt
        ((hB.degree_le_left j).trans_lt (Nat.cast_lt.mpr hj)), mul_zero]
    rw [hinit_zero, zero_add] at hcoeff
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · rw [Finset.sum_range_succ, hcoeff, C_0, zero_mul, add_zero] at hsum
      exact hB.eq_zero_of_sum_C_mul_eq_zero c n hsum k hlt
    · exact hcoeff

/-- Under Zhedanov's quadrature hypotheses, `(Q (N - 1)).eval (x s)⁻¹ ≠ 0` at every root `x s` of
`P N`. -/
theorem SatisfiesBaxterRecurrence.eval_inv_pred_ne_zero {P Q : ℕ → K[X]} {α β : ℕ → K}
    {N : ℕ} {x : Fin N → K} (hB : SatisfiesBaxterRecurrence P Q α β) (hN : 0 < N)
    (hh_ne : ∀ n < N, baxterNorm α β n ≠ 0) (hh_zero : baxterNorm α β N = 0)
    (hx_root : ∀ s : Fin N, (P N).eval (x s) = 0) (s : Fin N) :
    (Q (N - 1)).eval (x s)⁻¹ ≠ 0 := by
  intro hQ0
  have hlag := hB.mul_X_sub_C_sum_eq_P_N hN hh_ne hh_zero hx_root s
  rw [hQ0, zero_div, C_0, zero_mul] at hlag
  have hsum0 : ∑ k : Fin N, C ((Q k).eval (x s)⁻¹ / baxterNorm α β k) * P k = 0 :=
    (mul_eq_zero.mp hlag).resolve_left (X_sub_C_ne_zero (x s))
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ C ((Q k).eval (x s)⁻¹ / baxterNorm α β k) * P k)] at hsum0
  have hc0 := hB.eq_zero_of_sum_C_mul_eq_zero
    (fun k ↦ (Q k).eval (x s)⁻¹ / baxterNorm α β k) N hsum0 0 hN
  rw [hB.zero_right, eval_one, baxterNorm_zero, div_one] at hc0
  exact one_ne_zero hc0

/-- Under Zhedanov's quadrature hypotheses, every quadrature weight
`baxterWeight P Q α β N (x s)` is nonzero. -/
theorem SatisfiesBaxterRecurrence.baxterWeight_ne_zero {P Q : ℕ → K[X]} {α β : ℕ → K}
    {N : ℕ} {x : Fin N → K} (hB : SatisfiesBaxterRecurrence P Q α β) (hN : 0 < N)
    (hh_ne : ∀ n < N, baxterNorm α β n ≠ 0) (hh_zero : baxterNorm α β N = 0)
    (hx_inj : Function.Injective x) (hx_root : ∀ s : Fin N, (P N).eval (x s) = 0)
    (s : Fin N) :
    baxterWeight P Q α β N (x s) ≠ 0 := by
  rw [baxterWeight_def]
  exact div_ne_zero (hh_ne (N - 1) (Nat.sub_lt hN zero_lt_one))
    (mul_ne_zero (hB.derivative_eval_ne_zero hx_inj hx_root s)
      (hB.eval_inv_pred_ne_zero hN hh_ne hh_zero hx_root s))

/-- Zhedanov's finite-grid quadrature biorthogonality theorem (`Fin N`-indexed form): if `(P, Q)`
satisfies Baxter's recurrence with `baxterNorm α β n ≠ 0` for `n < N`, `baxterNorm α β N = 0`
(`0 < N`), and `x : Fin N → K` injectively enumerates the roots of `P N`, then for all
`n m : Fin N`,
`∑ s : Fin N, baxterWeight P Q α β N (x s) * (P n).eval (x s) * (Q m).eval (x s)⁻¹ =
  if (n : ℕ) = m then baxterNorm α β n else 0`. -/
theorem baxter_quadrature_biorthogonality_fin
    {P Q : ℕ → K[X]} {α β : ℕ → K} {N : ℕ} {x : Fin N → K}
    (hB : SatisfiesBaxterRecurrence P Q α β) (hN : 0 < N)
    (hh_ne : ∀ n < N, baxterNorm α β n ≠ 0)
    (hh_zero : baxterNorm α β N = 0)
    (hx_inj : Function.Injective x)
    (hx_root : ∀ s : Fin N, (P N).eval (x s) = 0)
    (n m : Fin N) :
    ∑ s : Fin N, baxterWeight P Q α β N (x s) * (P n).eval (x s) * (Q m).eval (x s)⁻¹ =
      if (n : ℕ) = m then baxterNorm α β n else 0 := by
  let A : Matrix (Fin N) (Fin N) K :=
    Matrix.of fun k s ↦ baxterWeight P Q α β N (x s) * (P k).eval (x s)
  let B : Matrix (Fin N) (Fin N) K :=
    Matrix.of fun t k ↦ (Q k).eval (x t)⁻¹ / baxterNorm α β k
  have hBA : B * A = 1 := by
    ext t s
    rw [Matrix.mul_apply, Matrix.one_apply]
    dsimp only [A, B, Matrix.of_apply]
    let Spoly : K[X] := ∑ k : Fin N, C ((Q k).eval (x t)⁻¹ / baxterNorm α β k) * P k
    have hS_eval : ∀ u : K, Spoly.eval u =
        ∑ k : Fin N, ((Q k).eval (x t)⁻¹ / baxterNorm α β k) * (P k).eval u := by
      intro u; dsimp only [Spoly]; rw [eval_finsetSum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [eval_mul, eval_C]
    have hsum_eq :
        ∑ k : Fin N,
            ((Q k).eval (x t)⁻¹ / baxterNorm α β k) *
              (baxterWeight P Q α β N (x s) * (P k).eval (x s)) =
          baxterWeight P Q α β N (x s) * Spoly.eval (x s) := by
      rw [hS_eval (x s), Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum_eq]
    have hlag : (X - C (x t)) * Spoly =
        C ((Q (N - 1)).eval (x t)⁻¹ / baxterNorm α β (N - 1)) * P N :=
      hB.mul_X_sub_C_sum_eq_P_N hN hh_ne hh_zero hx_root t
    by_cases hts : t = s
    · subst hts
      have hder : (Polynomial.derivative ((X - C (x t)) * Spoly)).eval (x t) =
          (Polynomial.derivative
            (C ((Q (N - 1)).eval (x t)⁻¹ / baxterNorm α β (N - 1)) * P N)).eval (x t) :=
        congrArg (fun p : K[X] ↦ (Polynomial.derivative p).eval (x t)) hlag
      rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
        derivative_C_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul,
        add_zero, eval_mul, eval_C] at hder
      rw [ite_eq_left rfl, hder, baxterWeight_def]
      have hhN1 : baxterNorm α β (N - 1) ≠ 0 := hh_ne (N - 1) (Nat.sub_lt hN zero_lt_one)
      have hdN : (Polynomial.derivative (P N)).eval (x t) ≠ 0 :=
        hB.derivative_eval_ne_zero hx_inj hx_root t
      have hQN1 : (Q (N - 1)).eval (x t)⁻¹ ≠ 0 :=
        hB.eval_inv_pred_ne_zero hN hh_ne hh_zero hx_root t
      field_simp [hhN1, hdN, hQN1]
    · rw [ite_eq_right hts]
      have hev : ((X - C (x t)) * Spoly).eval (x s) =
          (C ((Q (N - 1)).eval (x t)⁻¹ / baxterNorm α β (N - 1)) * P N).eval (x s) :=
        congrArg (fun p : K[X] ↦ p.eval (x s)) hlag
      rw [eval_mul, eval_sub, eval_X, eval_C, eval_mul, eval_C, hx_root s, mul_zero] at hev
      have hxs_ne : x s - x t ≠ 0 := sub_ne_zero.mpr (hx_inj.ne (Ne.symm hts))
      rw [(mul_eq_zero.mp hev).resolve_left hxs_ne, mul_zero]
  have hAB : A * B = 1 := mul_eq_one_comm.mp hBA
  have hentry := congr_fun (congr_fun hAB n) m
  rw [Matrix.mul_apply, Matrix.one_apply] at hentry
  dsimp only [A, B, Matrix.of_apply] at hentry
  have hhm : baxterNorm α β m ≠ 0 := hh_ne m m.isLt
  have hmul : (∑ s : Fin N,
      baxterWeight P Q α β N (x s) * (P n).eval (x s) *
        ((Q m).eval (x s)⁻¹ / baxterNorm α β m)) * baxterNorm α β m =
      (if n = m then (1 : K) else 0) * baxterNorm α β m :=
    congrArg (fun z : K ↦ z * baxterNorm α β m) hentry
  rw [Finset.sum_mul] at hmul
  have hlhs :
      ∑ s : Fin N,
          baxterWeight P Q α β N (x s) * (P n).eval (x s) *
            ((Q m).eval (x s)⁻¹ / baxterNorm α β m) * baxterNorm α β m =
        ∑ s : Fin N, baxterWeight P Q α β N (x s) * (P n).eval (x s) * (Q m).eval (x s)⁻¹ :=
    Finset.sum_congr rfl fun _ _ ↦ by field_simp [hhm]
  rw [hlhs] at hmul
  rw [hmul]
  split_ifs with hnm hval hval
  · rw [one_mul, ← hnm]
  · exact absurd (congrArg Fin.val hnm) hval
  · exact absurd (Fin.ext hval) hnm
  · exact zero_mul _

/-- Zhedanov's finite-grid quadrature biorthogonality theorem (`ℕ`-indexed form): if `(P, Q)`
satisfies Baxter's recurrence with `baxterNorm α β k ≠ 0` for `k < N`, `baxterNorm α β N = 0`
(`0 < N`), and `x : Fin N → K` injectively enumerates the roots of `P N`, then for all
`m < N` and `n < N`,
`∑ s : Fin N, baxterWeight P Q α β N (x s) * (P n).eval (x s) * (Q m).eval (x s)⁻¹ =
  if n = m then baxterNorm α β n else 0`. -/
theorem baxter_quadrature_biorthogonality
    {P Q : ℕ → K[X]} {α β : ℕ → K} {N : ℕ} {x : Fin N → K}
    (hB : SatisfiesBaxterRecurrence P Q α β) (hN : 0 < N)
    (hh_ne : ∀ k < N, baxterNorm α β k ≠ 0)
    (hh_zero : baxterNorm α β N = 0)
    (hx_inj : Function.Injective x)
    (hx_root : ∀ s : Fin N, (P N).eval (x s) = 0)
    {m n : ℕ} (hm : m < N) (hn : n < N) :
    ∑ s : Fin N, baxterWeight P Q α β N (x s) * (P n).eval (x s) * (Q m).eval (x s)⁻¹ =
      if n = m then baxterNorm α β n else 0 :=
  baxter_quadrature_biorthogonality_fin hB hN hh_ne hh_zero hx_inj hx_root ⟨n, hn⟩ ⟨m, hm⟩

/-- Normalization of the Baxter quadrature weights: under Zhedanov's quadrature hypotheses,
`∑ s : Fin N, baxterWeight P Q α β N (x s) = 1`. -/
theorem sum_baxterWeight_eq_one
    {P Q : ℕ → K[X]} {α β : ℕ → K} {N : ℕ} {x : Fin N → K}
    (hB : SatisfiesBaxterRecurrence P Q α β) (hN : 0 < N)
    (hh_ne : ∀ k < N, baxterNorm α β k ≠ 0)
    (hh_zero : baxterNorm α β N = 0)
    (hx_inj : Function.Injective x)
    (hx_root : ∀ s : Fin N, (P N).eval (x s) = 0) :
    ∑ s : Fin N, baxterWeight P Q α β N (x s) = 1 := by
  simpa [hB.zero_left, hB.zero_right] using
    baxter_quadrature_biorthogonality hB hN hh_ne hh_zero hx_inj hx_root hN hN

end QuadratureBiorthogonality

end Papers.arxiv_2210_15260
