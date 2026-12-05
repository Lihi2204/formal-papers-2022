module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Walter Van Assche, Thomas Wolfs, "Multiple orthogonal polynomials associated with the exponential
integral", arXiv:2211.04858, https://arxiv.org/abs/2211.04858 (Stud. Appl. Math. 151 (2023),
no. 2, 411-449, DOI: 10.1111/sapm.12608). Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
public import PaperLib.Analysis.OrthogonalPolynomials.MultipleOrthogonal
public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Type I Multiple Laguerre Polynomials of the First Kind

Formalizes the type I multiple Laguerre polynomials of the first kind (`L_{n,m}^{(I | α, β)}`)
needed for mixed-type multiple orthogonal polynomials associated with the exponential integral
(`arXiv:2211.04858`):

* Explicit polynomials `C_{n,m}`, `D_{n,m}` and type I function
  `L_{n,m}^{(I | α, β)}(x) = C_{n,m}(x) x^α + D_{n,m}(x) x^β`.
* Parameter-index swap symmetry `D_{n,m}^{α,β} = C_{m,n}^{β,α}` and exact degrees `n - 1` and
  `m - 1`.
* Orthogonality, normalization, and uniqueness via Euler–Lagrange interpolation.
* Nearest-neighbor connection formula and terminating `${}_2F_2$` hypergeometric representations.
* Canonical `MultipleOrthogonal` bridges connecting `(multiLaguerreIC, multiLaguerreID)` and
  `multiLaguerreIFun` to `Polynomial.IsTypeIMultipleOrthogonalOn` and
  `Polynomial.IsNormalTypeIOn` on `(0, ∞)` with weights
  `![fun x ↦ x ^ α * Real.exp (-x), fun x ↦ x ^ β * Real.exp (-x)]`.

## Main declarations

* `multiLaguerreINormConst`, `multiLaguerreIC`,
  `multiLaguerreID`, `multiLaguerreIFun`,
  `multiLaguerreID_eq_swap`, `multiLaguerreIFun_swap`,
  `natDegree_multiLaguerreIC`, `natDegree_multiLaguerreID`,
  `integrableOn_multiLaguerreIFun_mul_pow_exp_neg`,
  `multiLaguerreIFun_orth`, `multiLaguerreIFun_norm`,
  `multiLaguerreIFun_unique`,
  `multiLaguerreIC_connection`,
  `multiLaguerreIFun_connection`,
  `multiLaguerreIC_eq_2F2`, `multiLaguerreID_eq_2F2`,
  `typeILinearForm_multiLaguerre_weights`, `typeILinearForm_multiLaguerreI`,
  `isNormalTypeIOn_multiLaguerreI`, `isTypeIMultipleOrthogonalOn_multiLaguerreI`,
  `isNormalTypeIOn_multiLaguerre_iff`.

## Source correspondence

* `MOP_ExpInt_Rev.tex` (`arXiv:2211.04858`):
  - Section 4.2.1, `\eqref{defLI}`–`\eqref{MLaguerreI_2}` & hypergeometric formulas
    (lines 968–1019): `multiLaguerreINormConst`, `multiLaguerreIC`, `multiLaguerreID`,
    `multiLaguerreIFun`, `multiLaguerreID_eq_swap`, `natDegree_multiLaguerreIC`,
    `natDegree_multiLaguerreID`, `multiLaguerreIFun_orth`, `multiLaguerreIFun_norm`,
    `multiLaguerreIFun_unique`, `multiLaguerreIFun_connection`, `multiLaguerreIC_eq_2F2`,
    `multiLaguerreID_eq_2F2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_04858

open Finset MeasureTheory Polynomial
open scoped Nat Topology

/-! ### Private Algebraic and Analytic Helpers -/

section Helpers

private lemma neg_one_pow_sq (n : ℕ) : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

private lemma neg_one_pow_sub_eq {k n : ℕ} (hk : k ≤ n) :
    (-1 : ℝ) ^ (n - k) = (-1 : ℝ) ^ n * (-1 : ℝ) ^ k := by
  have h1 : (-1 : ℝ) ^ (n - k) * (-1 : ℝ) ^ k = (-1 : ℝ) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  linear_combination (-1 : ℝ) ^ k * h1 - (-1 : ℝ) ^ (n - k) * neg_one_pow_sq k

private lemma factorial_mul_choose_eq_ascPochhammer (r : ℝ) (n : ℕ) :
    (n ! : ℝ) * Ring.choose (r + n - 1) n = (ascPochhammer ℝ n).eval r := by
  have h1 : (n ! : ℝ) * Ring.multichoose r n = (ascPochhammer ℕ n).smeval r := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer r n
  rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1

private lemma ascPochhammer_eval_add (r : ℝ) (a b : ℕ) :
    (ascPochhammer ℝ (a + b)).eval r =
      (ascPochhammer ℝ a).eval r * (ascPochhammer ℝ b).eval (r + a) := by
  have h := congrArg (Polynomial.eval r) (ascPochhammer_mul ℝ a b)
  rw [eval_mul, show (X + (a : ℝ[X])) = (X + (a : ℕ[X])).map (algebraMap ℕ ℝ) by simp,
    ascPochhammer_eval_comp, eval₂_add, eval₂_X, eval₂_natCast] at h
  exact h.symm

private lemma choose_succ_mul_eq (r : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * Ring.choose r (k + 1) = (r - k) * Ring.choose r k := by
  have h := Ring.choose_smul_choose r (show k ≤ k + 1 from Nat.le_succ k)
  rw [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at h
  linear_combination h

private lemma ascPochhammer_eval_neg_eq_choose (r : ℝ) (k : ℕ) :
    (ascPochhammer ℝ k).eval (-r) = (-1 : ℝ) ^ k * (k ! : ℝ) * Ring.choose r k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, pow_succ, Nat.factorial_succ, Nat.cast_mul]
    have hstep := choose_succ_mul_eq r k
    push_cast; linear_combination (-1 : ℝ) ^ k * (k ! : ℝ) * hstep

private lemma ascPochhammer_eval_neg_natCast_of_le {n k : ℕ} (hk : k ≤ n) :
    (ascPochhammer ℝ k).eval (-(n : ℝ)) = (-1 : ℝ) ^ k * (n ! : ℝ) / ((n - k)! : ℝ) := by
  rw [ascPochhammer_eval_neg_eq_choose (n : ℝ) k, Ring.choose_natCast]
  have hbin : (n.choose k : ℝ) * (k ! : ℝ) * ((n - k)! : ℝ) = (n ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero)]
  linear_combination (-1 : ℝ) ^ k * hbin

private lemma ascPochhammer_eval_ne_zero_of_forall {r : ℝ} (hr : ∀ k : ℕ, r + (k : ℝ) ≠ 0)
    (n : ℕ) : (ascPochhammer ℝ n).eval r ≠ 0 := by
  rw [ne_eq, ascPochhammer_eval_eq_zero_iff]; rintro ⟨k, -, hk⟩; exact hr k (by linarith)

private lemma ascPochhammer_eval_ne_zero_of_not_int {a : ℝ} (ha : ∀ k : ℤ, a ≠ k)
    (m : ℤ) (n : ℕ) : (ascPochhammer ℝ n).eval (a + m) ≠ 0 :=
  ascPochhammer_eval_ne_zero_of_forall
    (fun k hk ↦ ha (-(m + (k : ℤ))) (by push_cast; linarith)) n

private lemma not_int_sub_symm {α β : ℝ} (hαβ : ∀ k : ℤ, α - β ≠ k) :
    ∀ k : ℤ, β - α ≠ k := fun k hk ↦ hαβ (-k) (by push_cast; linarith)

private lemma mul_ring_choose_eq_mul_pred (a : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * Ring.choose (a + 1) (k + 1) = (a + 1) * Ring.choose a k := by
  have h := Ring.choose_smul_choose (a + 1) (show 1 ≤ k + 1 from Nat.succ_le_succ k.zero_le)
  rw [Nat.choose_one_right, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, Ring.choose_one_right,
    add_sub_cancel_right, Nat.add_sub_cancel] at h
  exact h

private lemma sub_mul_ring_choose_succ (a : ℝ) (k : ℕ) :
    (a + 1 - k) * Ring.choose (a + 1) k = (a + 1) * Ring.choose a k := by
  cases k with
  | zero => simp
  | succ k =>
    have h1 := mul_ring_choose_eq_mul_pred a k; have h3 := choose_succ_mul_eq a k
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    have h4 : ((k : ℝ) + 1) * ((a + 1 - ((k + 1 : ℕ) : ℝ)) * Ring.choose (a + 1) (k + 1) -
        (a + 1) * Ring.choose a (k + 1)) = 0 := by
      push_cast; linear_combination (a - k) * h1 - (a + 1) * h3
    exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left hk)

private lemma natCast_add_injective (c : ℝ) : Function.Injective (fun k : ℕ ↦ (k : ℝ) + c) :=
  fun _ _ h ↦ Nat.cast_injective (add_right_cancel h)

private lemma disjoint_natCast_add_image {α β : ℝ} (hαβ : ∀ k : ℤ, α - β ≠ k) (n m : ℕ) :
    Disjoint ((range n).image (fun i : ℕ ↦ (i : ℝ) + α))
      ((range m).image (fun l : ℕ ↦ (l : ℝ) + β)) := by
  rw [disjoint_left]; intro x hx1 hx2
  obtain ⟨i, -, rfl⟩ := mem_image.mp hx1; obtain ⟨l, -, heq⟩ := mem_image.mp hx2
  exact hαβ ((l : ℤ) - (i : ℤ)) (by push_cast; linarith)

private lemma card_natCast_add_image_union {α β : ℝ} (hαβ : ∀ k : ℤ, α - β ≠ k) (n m : ℕ) :
    (((range n).image (fun i : ℕ ↦ (i : ℝ) + α)) ∪
      ((range m).image (fun l : ℕ ↦ (l : ℝ) + β))).card = n + m := by
  rw [card_union_of_disjoint (disjoint_natCast_add_image hαβ n m),
    card_image_of_injective _ (natCast_add_injective α),
    card_image_of_injective _ (natCast_add_injective β), card_range, card_range]

private lemma monic_ascPochhammer_comp_X_add_one (j : ℕ) :
    ((ascPochhammer ℝ j).comp (X + 1)).Monic :=
  (monic_ascPochhammer ℝ j).comp (by rw [← C_1]; exact monic_X_add_C 1)
    (by rw [← C_1, natDegree_X_add_C]; norm_num)

private lemma natDegree_ascPochhammer_comp_X_add_one (j : ℕ) :
    ((ascPochhammer ℝ j).comp (X + 1)).natDegree = j := by
  rw [natDegree_comp, ascPochhammer_natDegree, ← C_1, natDegree_X_add_C, mul_one]

private lemma integrableOn_poly_mul_exp_neg_rpow (P : ℝ[X]) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x : ℝ ↦ P.eval x * Real.exp (-x) * x ^ (s - 1)) (Set.Ioi 0) :=
  (Polynomial.integrableOn_poly_mul_laguerreWeight (α := s - 1) (by linarith) P).congr_fun
    (fun _ _ ↦ by dsimp only; ring) measurableSet_Ioi

private lemma integrableOn_pow_mul_exp_neg_rpow (k : ℕ) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x : ℝ ↦ x ^ k * Real.exp (-x) * x ^ (s - 1)) (Set.Ioi 0) := by
  simpa using integrableOn_poly_mul_exp_neg_rpow (X ^ k) hs

private lemma integral_pow_mul_exp_neg_rpow (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ k * Real.exp (-x) * x ^ (s - 1) = Real.Gamma (s + k) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := s + k) (r := 1) (by linarith [Nat.cast_nonneg (α := ℝ) k]) one_pos
  rw [div_one, Real.one_rpow, one_mul] at h; rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  rw [one_mul, show s + (k : ℝ) - 1 = (s - 1) + (k : ℝ) by ring,
    Real.rpow_add hx, Real.rpow_natCast]; ring

private lemma Gamma_add_nat_add_one {γ : ℝ} (hγ : -1 < γ) (k : ℕ) :
    Real.Gamma ((k : ℝ) + γ + 1) = Real.Gamma (γ + 1) * (ascPochhammer ℝ k).eval (γ + 1) := by
  have hne : ∀ t : ℕ, γ + 1 ≠ -(t : ℝ) := fun t ht ↦ by linarith [Nat.cast_nonneg (α := ℝ) t]
  have h := Real.Gamma_add_nat_div_Gamma_eq (n := k) (γ + 1) hne
  rw [div_eq_iff (Real.Gamma_pos_of_pos (by linarith)).ne'] at h
  rw [show (k : ℝ) + γ + 1 = (γ + 1) + k by ring, h, mul_comm]

end Helpers

/-! ### Type I Multiple Laguerre Polynomials of the First Kind -/

section TypeIMultipleLaguerre

/-- Normalizing constant
`Z_{n, m} = (-1)^{n + m} (α - β) (α - β + 1)_n (β - α + 1)_m` for type I multiple Laguerre
polynomials of the first kind. -/
def multiLaguerreINormConst (α β : ℝ) (n m : ℕ) : ℝ :=
  (-1 : ℝ) ^ (n + m) * (α - β) *
    (ascPochhammer ℝ n).eval (α - β + 1) * (ascPochhammer ℝ m).eval (β - α + 1)

/-- Definitional expansion of `multiLaguerreINormConst`. -/
theorem multiLaguerreINormConst_def (α β : ℝ) (n m : ℕ) :
    multiLaguerreINormConst α β n m = (-1 : ℝ) ^ (n + m) * (α - β) *
      (ascPochhammer ℝ n).eval (α - β + 1) * (ascPochhammer ℝ m).eval (β - α + 1) := by
  unfold multiLaguerreINormConst; rfl

private lemma multiLaguerreINormConst_swap (α β : ℝ) (n m : ℕ) :
    multiLaguerreINormConst β α m n = -multiLaguerreINormConst α β n m := by
  simp only [multiLaguerreINormConst_def, add_comm m n]; ring

private lemma multiLaguerreINormConst_ne_zero {α β : ℝ} (hαβ : ∀ k : ℤ, α - β ≠ k) (n m : ℕ) :
    multiLaguerreINormConst α β n m ≠ 0 := by
  rw [multiLaguerreINormConst_def]
  have h0 : α - β ≠ 0 := by simpa using hαβ 0
  have h1 : (ascPochhammer ℝ n).eval (α - β + 1) ≠ 0 := by
    simpa using ascPochhammer_eval_ne_zero_of_not_int hαβ 1 n
  have h2 : (ascPochhammer ℝ m).eval (β - α + 1) ≠ 0 := by
    simpa using ascPochhammer_eval_ne_zero_of_not_int (not_int_sub_symm hαβ) 1 m
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) h0) h1) h2

private lemma multiLaguerreINormConst_succ_left (α β : ℝ) (r s : ℕ) :
    multiLaguerreINormConst α β (r + 1) s =
      -((r : ℝ) + 1 + α - β) * multiLaguerreINormConst α β r s := by
  simp only [multiLaguerreINormConst_def, ascPochhammer_succ_eval]
  rw [show r + 1 + s = (r + s) + 1 by omega, pow_succ]; ring

private lemma multiLaguerreINormConst_succ_right (α β : ℝ) (r s : ℕ) :
    multiLaguerreINormConst α β r (s + 1) =
      -((s : ℝ) + 1 + β - α) * multiLaguerreINormConst α β r s := by
  simp only [multiLaguerreINormConst_def, ascPochhammer_succ_eval]
  rw [show r + (s + 1) = (r + s) + 1 by omega, pow_succ]; ring

/-- First component polynomial `C_{n, m}` of the type I multiple Laguerre function
`L_{n, m}^{(I | α, β)}(x) = C_{n, m}(x) x^α + D_{n, m}(x) x^β`. -/
def multiLaguerreIC (α β : ℝ) : ℕ → ℕ → ℝ[X]
  | 0, _ => 0
  | r + 1, 0 => C ((-1 : ℝ) ^ r / (r ! : ℝ)) * ∑ k ∈ range (r + 1),
      C ((-1 : ℝ) ^ k * (r.choose k : ℝ) / Real.Gamma ((k : ℝ) + α + 1)) * X ^ k
  | r + 1, s + 1 => C ((multiLaguerreINormConst α β r s)⁻¹) * ∑ k ∈ range (r + 1),
      C (Ring.choose ((r : ℝ) + α - β) (r - k) * Ring.choose ((s : ℝ) - α + β) k /
        Real.Gamma ((k : ℝ) + α + 1)) * X ^ k

/-- Zero-index value `C_{0, m} = 0`. -/
@[simp, grind =]
theorem multiLaguerreIC_zero_left (α β : ℝ) (m : ℕ) : multiLaguerreIC α β 0 m = 0 := by
  unfold multiLaguerreIC; rfl

/-- Boundary case `m = 0` for `C_{r + 1, 0}`. -/
theorem multiLaguerreIC_succ_zero (α β : ℝ) (r : ℕ) :
    multiLaguerreIC α β (r + 1) 0 = C ((-1 : ℝ) ^ r / (r ! : ℝ)) * ∑ k ∈ range (r + 1),
      C ((-1 : ℝ) ^ k * (r.choose k : ℝ) / Real.Gamma ((k : ℝ) + α + 1)) * X ^ k := by
  unfold multiLaguerreIC; rfl

/-- Explicit sum formula for `C_{r + 1, s + 1}`. -/
theorem multiLaguerreIC_succ_succ (α β : ℝ) (r s : ℕ) :
    multiLaguerreIC α β (r + 1) (s + 1) =
      C ((multiLaguerreINormConst α β r s)⁻¹) * ∑ k ∈ range (r + 1),
        C (Ring.choose ((r : ℝ) + α - β) (r - k) * Ring.choose ((s : ℝ) - α + β) k /
          Real.Gamma ((k : ℝ) + α + 1)) * X ^ k := by
  unfold multiLaguerreIC; rfl

/-- Second component polynomial `D_{n, m}` of the type I multiple Laguerre function
`L_{n, m}^{(I | α, β)}(x) = C_{n, m}(x) x^α + D_{n, m}(x) x^β`. -/
def multiLaguerreID (α β : ℝ) : ℕ → ℕ → ℝ[X]
  | _, 0 => 0
  | 0, s + 1 => C ((-1 : ℝ) ^ s / (s ! : ℝ)) * ∑ k ∈ range (s + 1),
      C ((-1 : ℝ) ^ k * (s.choose k : ℝ) / Real.Gamma ((k : ℝ) + β + 1)) * X ^ k
  | r + 1, s + 1 => C (-(multiLaguerreINormConst α β r s)⁻¹) * ∑ k ∈ range (s + 1),
      C (Ring.choose ((s : ℝ) - α + β) (s - k) * Ring.choose ((r : ℝ) + α - β) k /
        Real.Gamma ((k : ℝ) + β + 1)) * X ^ k

/-- Zero-index value `D_{n, 0} = 0`. -/
@[simp, grind =]
theorem multiLaguerreID_zero_right (α β : ℝ) (n : ℕ) : multiLaguerreID α β n 0 = 0 := by
  cases n <;> unfold multiLaguerreID <;> rfl

/-- Boundary case `n = 0` for `D_{0, s + 1}`. -/
theorem multiLaguerreID_zero_succ (α β : ℝ) (s : ℕ) :
    multiLaguerreID α β 0 (s + 1) = C ((-1 : ℝ) ^ s / (s ! : ℝ)) * ∑ k ∈ range (s + 1),
      C ((-1 : ℝ) ^ k * (s.choose k : ℝ) / Real.Gamma ((k : ℝ) + β + 1)) * X ^ k := by
  unfold multiLaguerreID; rfl

/-- Explicit sum formula for `D_{r + 1, s + 1}`. -/
theorem multiLaguerreID_succ_succ (α β : ℝ) (r s : ℕ) :
    multiLaguerreID α β (r + 1) (s + 1) =
      C (-(multiLaguerreINormConst α β r s)⁻¹) * ∑ k ∈ range (s + 1),
        C (Ring.choose ((s : ℝ) - α + β) (s - k) * Ring.choose ((r : ℝ) + α - β) k /
          Real.Gamma ((k : ℝ) + β + 1)) * X ^ k := by
  unfold multiLaguerreID; rfl

/-- Parameter-index swap symmetry `D_{n, m}^{α, β} = C_{m, n}^{β, α}`. -/
theorem multiLaguerreID_eq_swap (α β : ℝ) (n m : ℕ) :
    multiLaguerreID α β n m = multiLaguerreIC β α m n := by
  cases m with
  | zero => simp
  | succ s =>
    cases n with
    | zero => rw [multiLaguerreID_zero_succ, multiLaguerreIC_succ_zero]
    | succ r =>
      rw [multiLaguerreID_succ_succ, multiLaguerreIC_succ_succ, multiLaguerreINormConst_swap,
        inv_neg, neg_neg]
      have hsum : (∑ k ∈ range (s + 1), C (Ring.choose ((s : ℝ) - α + β) (s - k) *
          Ring.choose ((r : ℝ) + α - β) k / Real.Gamma ((k : ℝ) + β + 1)) * X ^ k) =
          ∑ k ∈ range (s + 1), C (Ring.choose ((s : ℝ) + β - α) (s - k) *
            Ring.choose ((r : ℝ) - β + α) k / Real.Gamma ((k : ℝ) + β + 1)) * X ^ k :=
        sum_congr rfl fun k _ ↦ by
          rw [show (s : ℝ) - α + β = (s : ℝ) + β - α by ring,
            show (r : ℝ) + α - β = (r : ℝ) - β + α by ring]
      rw [hsum]

/-- Type I multiple Laguerre function of the first kind
`L_{n, m}^{(I | α, β)}(x) = C_{n, m}(x) x^α + D_{n, m}(x) x^β`. -/
def multiLaguerreIFun (α β : ℝ) (n m : ℕ) (x : ℝ) : ℝ :=
  (multiLaguerreIC α β n m).eval x * x ^ α + (multiLaguerreID α β n m).eval x * x ^ β

/-- Definitional expansion of `multiLaguerreIFun`. -/
theorem multiLaguerreIFun_def (α β : ℝ) (n m : ℕ) (x : ℝ) :
    multiLaguerreIFun α β n m x =
      (multiLaguerreIC α β n m).eval x * x ^ α + (multiLaguerreID α β n m).eval x * x ^ β := by
  unfold multiLaguerreIFun; rfl

/-- Symmetry of `multiLaguerreIFun` under swapping `(α, n)` with `(β, m)`. -/
theorem multiLaguerreIFun_swap (α β : ℝ) (n m : ℕ) (x : ℝ) :
    multiLaguerreIFun α β n m x = multiLaguerreIFun β α m n x := by
  simp only [multiLaguerreIFun_def, multiLaguerreID_eq_swap, add_comm]

private lemma coeff_C_mul_sum_range (c : ℝ) (f : ℕ → ℝ) (r k : ℕ) :
    (C c * ∑ i ∈ range (r + 1), C (f i) * X ^ i).coeff k = if k ≤ r then c * f k else 0 := by
  rw [coeff_C_mul, finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow]
  by_cases hk : k ≤ r
  · rw [ite_eq_left hk, sum_eq_single k (fun j _ hjk ↦ by simp [hjk.symm])
      (fun hnot ↦ absurd (mem_range.mpr (Nat.lt_succ_of_le hk)) hnot), ite_eq_left rfl]
  · rw [ite_eq_right hk, sum_eq_zero (fun j hj ↦ by
      have : k ≠ j := by have := mem_range.mp hj; omega
      simp [this]), mul_zero]

private lemma coeff_multiLaguerreIC_succ_zero (α β : ℝ) (r k : ℕ) :
    (multiLaguerreIC α β (r + 1) 0).coeff k = if k ≤ r then ((-1 : ℝ) ^ r / (r ! : ℝ)) *
      ((-1 : ℝ) ^ k * (r.choose k : ℝ) / Real.Gamma ((k : ℝ) + α + 1)) else 0 := by
  rw [multiLaguerreIC_succ_zero, coeff_C_mul_sum_range]

private lemma coeff_multiLaguerreIC_succ_succ (α β : ℝ) (r s k : ℕ) :
    (multiLaguerreIC α β (r + 1) (s + 1)).coeff k =
      if k ≤ r then (multiLaguerreINormConst α β r s)⁻¹ *
        (Ring.choose ((r : ℝ) + α - β) (r - k) * Ring.choose ((s : ℝ) - α + β) k /
          Real.Gamma ((k : ℝ) + α + 1)) else 0 := by
  rw [multiLaguerreIC_succ_succ, coeff_C_mul_sum_range]

/-- Strict degree upper bound `(multiLaguerreIC α β n m).degree < n`. -/
theorem degree_multiLaguerreIC_lt (α β : ℝ) (n m : ℕ) :
    (multiLaguerreIC α β n m).degree < (n : WithBot ℕ) := by
  cases n with
  | zero => simp
  | succ r =>
    rw [degree_lt_iff_coeff_zero]; intro k hk; have hnot : ¬ k ≤ r := by omega
    cases m with
    | zero => simp [coeff_multiLaguerreIC_succ_zero, hnot]
    | succ s => simp [coeff_multiLaguerreIC_succ_succ, hnot]

/-- Strict degree upper bound `(multiLaguerreID α β n m).degree < m`. -/
theorem degree_multiLaguerreID_lt (α β : ℝ) (n m : ℕ) :
    (multiLaguerreID α β n m).degree < (m : WithBot ℕ) := by
  rw [multiLaguerreID_eq_swap]; exact degree_multiLaguerreIC_lt β α m n

/-- Exact degree `natDegree C_{n, m} = n - 1` when `1 ≤ n`, `-1 < α`, and `α - β ∉ ℤ`. -/
theorem natDegree_multiLaguerreIC {α β : ℝ} (hα : -1 < α) (hαβ : ∀ k : ℤ, α - β ≠ k)
    {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    (multiLaguerreIC α β n m).natDegree = n - 1 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [Nat.add_sub_cancel]
  have hle : (multiLaguerreIC α β (r + 1) m).natDegree ≤ r := by
    have hlt := degree_multiLaguerreIC_lt α β (r + 1) m
    rcases eq_or_ne (multiLaguerreIC α β (r + 1) m) 0 with h0 | hne
    · simp [h0]
    · rw [degree_eq_natDegree hne] at hlt
      exact_mod_cast Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hlt)
  refine le_antisymm hle (le_natDegree_of_ne_zero ?_)
  have hΓ : Real.Gamma ((r : ℝ) + α + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) r])).ne'
  cases m with
  | zero =>
    rw [coeff_multiLaguerreIC_succ_zero, ite_eq_left le_rfl, Nat.choose_self, Nat.cast_one,
      mul_one]
    exact mul_ne_zero (div_ne_zero (pow_ne_zero _ (by norm_num))
      (Nat.cast_ne_zero.mpr r.factorial_ne_zero)) (div_ne_zero (pow_ne_zero _ (by norm_num)) hΓ)
  | succ s =>
    rw [coeff_multiLaguerreIC_succ_succ, ite_eq_left le_rfl, Nat.sub_self,
      Ring.choose_zero_right, one_mul]
    have hch : Ring.choose ((s : ℝ) - α + β) r ≠ 0 := by
      intro hz; have hp := ascPochhammer_eval_neg_eq_choose ((s : ℝ) - α + β) r
      rw [hz, mul_zero] at hp
      have hne := ascPochhammer_eval_ne_zero_of_not_int hαβ (-(s : ℤ)) r
      rw [show -((s : ℝ) - α + β) = (α - β) + (-(s : ℤ) : ℤ) by push_cast; ring] at hp
      exact hne hp
    exact mul_ne_zero (inv_ne_zero (multiLaguerreINormConst_ne_zero hαβ r s)) (div_ne_zero hch hΓ)

/-- Exact degree `natDegree D_{n, m} = m - 1` when `1 ≤ m`, `-1 < β`, and `α - β ∉ ℤ`. -/
theorem natDegree_multiLaguerreID {α β : ℝ} (hβ : -1 < β) (hαβ : ∀ k : ℤ, α - β ≠ k)
    (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (multiLaguerreID α β n m).natDegree = m - 1 := by
  rw [multiLaguerreID_eq_swap]; exact natDegree_multiLaguerreIC hβ (not_int_sub_symm hαβ) hm n

/-! #### Euler–Lagrange Interpolation Engine for Type I Orthogonality and Uniqueness -/

section TypeIOrthogonality

private lemma eulerLagrange_sum_eq_coeff (S : Finset ℝ) (hS : S.Nonempty) (Q : ℝ[X])
    (hQ : Q.degree < (S.card : WithBot ℕ)) :
    ∑ z ∈ S, Q.eval z / ∏ y ∈ S.erase z, (z - y) = Q.coeff (S.card - 1) := by
  classical
  let N := S.card - 1
  let B : ℝ → ℝ[X] := fun z ↦ ∏ y ∈ S.erase z, (X - C y)
  let L : ℝ[X] := ∑ z ∈ S, C (Q.eval z / ∏ y ∈ S.erase z, (z - y)) * B z
  have hB_mon : ∀ z ∈ S, (B z).Monic := fun z _ ↦
    monic_prod_of_monic _ _ fun y _ ↦ monic_X_sub_C y
  have hB_deg : ∀ z ∈ S, (B z).natDegree = N := fun z hz ↦ by
    rw [natDegree_prod_of_monic _ _ fun y _ ↦ monic_X_sub_C y]; simp [N, card_erase_of_mem hz]
  have hL_deg : L.degree < (S.card : WithBot ℕ) := by
    refine lt_of_le_of_lt (degree_sum_le _ _)
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun z hz ↦ ?_)
    refine lt_of_le_of_lt ((degree_mul_le _ _).trans
      ((add_le_add_left (degree_C_le (a := _)) _).trans_eq (zero_add _))) ?_
    rw [degree_eq_natDegree (hB_mon z hz).ne_zero, hB_deg z hz]
    exact Nat.cast_lt.mpr (Nat.sub_lt hS.card_pos one_pos)
  have hQL : Q = L := by
    by_contra hne; have hsub : Q - L ≠ 0 := sub_ne_zero.mpr hne
    have hdeg_sub : (Q - L).natDegree < S.card := by
      have hlt := lt_of_le_of_lt (degree_sub_le Q L) (max_lt hQ hL_deg)
      exact WithBot.coe_lt_coe.mp (by rwa [degree_eq_natDegree hsub] at hlt)
    have hroots : S ⊆ (Q - L).roots.toFinset := fun z hz ↦ by
      rw [Multiset.mem_toFinset, mem_roots hsub, IsRoot.def, eval_sub, sub_eq_zero]
      have hLz : L.eval z = Q.eval z := by
        simp only [L, B, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
        rw [sum_eq_single z]
        · exact div_mul_cancel₀ _
            (prod_ne_zero_iff.mpr fun y hy ↦ sub_ne_zero.mpr (mem_erase.mp hy).1.symm)
        · intro x _ hxz; rw [prod_eq_zero (mem_erase.mpr ⟨hxz.symm, hz⟩) (sub_self z), mul_zero]
        · intro hnot; exact absurd hz hnot
      exact hLz.symm
    have hcard_le : S.card ≤ (Q - L).natDegree :=
      (card_le_card hroots).trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
    omega
  conv_rhs => rw [hQL]
  simp only [L, finsetSum_coeff, coeff_C_mul]
  refine sum_congr rfl fun z hz ↦ ?_
  have hcoeff : (B z).coeff N = 1 := by
    rw [← hB_deg z hz, ← leadingCoeff, (hB_mon z hz).leadingCoeff]
  rw [hcoeff, mul_one]

private lemma prod_erase_natCast_add (α : ℝ) (r k : ℕ) (hk : k ≤ r) :
    ∏ y ∈ (((range (r + 1)).image (fun i : ℕ ↦ (i : ℝ) + α)).erase ((k : ℝ) + α)),
        ((k : ℝ) + α - y) =
      (-1 : ℝ) ^ (r - k) * (k ! : ℝ) * ((r - k)! : ℝ) := by
  classical
  have her : (((range (r + 1)).image (fun i : ℕ ↦ (i : ℝ) + α)).erase ((k : ℝ) + α)) =
      ((range (r + 1)).erase k).image (fun i : ℕ ↦ (i : ℝ) + α) := by
    ext y; simp only [mem_erase, mem_image]; constructor
    · rintro ⟨hne, i, hi, rfl⟩; exact ⟨i, ⟨fun hik ↦ hne (by rw [hik]), hi⟩, rfl⟩
    · rintro ⟨i, ⟨hik, hi⟩, rfl⟩; exact ⟨fun h ↦ hik (natCast_add_injective α h), i, hi, rfl⟩
  rw [her, prod_image (fun a _ b _ h ↦ natCast_add_injective α h)]
  have hcongr : ∏ i ∈ (range (r + 1)).erase k, ((k : ℝ) + α - ((i : ℝ) + α)) =
      ∏ i ∈ (range (r + 1)).erase k, ((k : ℝ) - i) := prod_congr rfl fun i _ ↦ by ring
  rw [hcongr]
  have hsplit : (range (r + 1)).erase k =
      range k ∪ (range (r - k)).image (fun i ↦ k + 1 + i) := by
    ext j; simp only [mem_erase, mem_range, mem_union, mem_image]; constructor
    · rintro ⟨hjk, hjr⟩; rcases lt_or_gt_of_ne hjk with hlt | hgt
      · exact Or.inl hlt
      · exact Or.inr ⟨j - (k + 1), by omega, by omega⟩
    · rintro (hlt | ⟨i, hi, rfl⟩) <;> omega
  have hdisj : Disjoint (range k) ((range (r - k)).image (fun i ↦ k + 1 + i)) := by
    rw [disjoint_left]; intro j hj1 hj2; rw [mem_range] at hj1
    obtain ⟨i, -, rfl⟩ := mem_image.mp hj2; omega
  rw [hsplit, prod_union hdisj, prod_image (fun a _ b _ h ↦ by omega)]
  have hleft : ∏ j ∈ range k, ((k : ℝ) - j) = (k ! : ℝ) := by
    rw [← prod_range_reflect (fun j ↦ ((k : ℝ) - j)) k]
    have h1 : ∏ j ∈ range k, ((k : ℝ) - ((k - 1 - j : ℕ) : ℝ)) =
        ∏ j ∈ range k, (((j + 1 : ℕ) : ℝ)) := by
      refine prod_congr rfl fun j hj ↦ ?_; have hjk : j < k := mem_range.mp hj
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [h1, ← Nat.cast_prod, prod_range_add_one_eq_factorial]
  have hright : ∏ i ∈ range (r - k), ((k : ℝ) - ((k + 1 + i : ℕ) : ℝ)) =
      (-1 : ℝ) ^ (r - k) * ((r - k)! : ℝ) := by
    have h1 : ∏ i ∈ range (r - k), ((k : ℝ) - ((k + 1 + i : ℕ) : ℝ)) =
        ∏ i ∈ range (r - k), ((-1 : ℝ) * ((i + 1 : ℕ) : ℝ)) :=
      prod_congr rfl fun i _ ↦ by push_cast; ring
    rw [h1, prod_mul_distrib, prod_const, card_range, ← Nat.cast_prod,
      prod_range_add_one_eq_factorial]
  rw [hleft, hright]; ring

private lemma prod_range_sub_eq_ascPochhammer (u : ℝ) (s : ℕ) :
    ∏ l ∈ range (s + 1), (u - (l : ℝ)) = (ascPochhammer ℝ (s + 1)).eval (u - s) := by
  rw [← prod_range_reflect (fun l ↦ u - (l : ℝ)) (s + 1)]
  have h1 : ∏ l ∈ range (s + 1), (u - ((s + 1 - 1 - l : ℕ) : ℝ)) =
      ∏ l ∈ range (s + 1), ((u - s) + (l : ℝ)) := by
    refine prod_congr rfl fun l hl ↦ ?_; have hls : l ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hl)
    rw [show s + 1 - 1 - l = s - l by omega, Nat.cast_sub hls]; ring
  rw [h1]; clear h1
  induction s + 1 with
  | zero => simp
  | succ m ih => rw [prod_range_succ, ih, ascPochhammer_succ_eval]

private lemma prod_erase_single_block (α : ℝ) (r k : ℕ) (hk : k ≤ r) :
    let S₁ : Finset ℝ := (range (r + 1)).image (fun i : ℕ ↦ (i : ℝ) + α)
    (∏ y ∈ S₁.erase ((k : ℝ) + α), ((k : ℝ) + α - y))⁻¹ =
      ((-1 : ℝ) ^ r / (r ! : ℝ)) * ((-1 : ℝ) ^ k * (r.choose k : ℝ)) := by
  intro S₁
  rw [show ∏ y ∈ S₁.erase ((k : ℝ) + α), ((k : ℝ) + α - y) =
      (-1 : ℝ) ^ (r - k) * (k ! : ℝ) * ((r - k)! : ℝ) from prod_erase_natCast_add α r k hk]
  have hbin : (r.choose k : ℝ) * (k ! : ℝ) * ((r - k)! : ℝ) = (r ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hrf : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  have hne : (-1 : ℝ) ^ (r - k) * (k ! : ℝ) * ((r - k)! : ℝ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Nat.cast_ne_zero.mpr k.factorial_ne_zero)) (Nat.cast_ne_zero.mpr (r - k).factorial_ne_zero)
  field_simp [hrf, hne]
  rw [neg_one_pow_sub_eq hk, ← hbin]
  have hsq : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) = 1 := by
    rw [neg_one_pow_sq, neg_one_pow_sq, mul_one]
  calc (r.choose k : ℝ) * (k ! : ℝ) * ((r - k)! : ℝ)
      = (r.choose k : ℝ) * (k ! : ℝ) * ((r - k)! : ℝ) * 1 := (mul_one _).symm
    _ = (r.choose k : ℝ) * (k ! : ℝ) * ((r - k)! : ℝ) *
          ((-1 : ℝ) ^ r * (-1 : ℝ) ^ r * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k)) := by rw [hsq]
    _ = _ := by ring

private lemma prod_erase_typeI_weight_succ_succ {α β : ℝ} (hαβ : ∀ k : ℤ, α - β ≠ k)
    (r s k : ℕ) (hk : k ≤ r) :
    let S₁ : Finset ℝ := (range (r + 1)).image (fun i : ℕ ↦ (i : ℝ) + α)
    let S₂ : Finset ℝ := (range (s + 1)).image (fun l : ℕ ↦ (l : ℝ) + β)
    (∏ y ∈ (S₁ ∪ S₂).erase ((k : ℝ) + α), ((k : ℝ) + α - y))⁻¹ =
      (multiLaguerreINormConst α β r s)⁻¹ *
        (Ring.choose ((r : ℝ) + α - β) (r - k) * Ring.choose ((s : ℝ) - α + β) k) := by
  classical
  intro S₁ S₂
  have hdisj := disjoint_natCast_add_image hαβ (r + 1) (s + 1)
  have hnot2 : (k : ℝ) + α ∉ S₂ :=
    disjoint_left.mp hdisj (mem_image.mpr ⟨k, mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩)
  have herase : (S₁ ∪ S₂).erase ((k : ℝ) + α) = S₁.erase ((k : ℝ) + α) ∪ S₂ := by
    ext y; simp only [mem_erase, mem_union]
    exact ⟨fun ⟨hne, h⟩ ↦ h.elim (fun h1 ↦ Or.inl ⟨hne, h1⟩) Or.inr,
      fun h ↦ h.elim (fun ⟨hne, h1⟩ ↦ ⟨hne, Or.inl h1⟩)
        (fun h2 ↦ ⟨fun he ↦ hnot2 (he ▸ h2), Or.inr h2⟩)⟩
  have hprod2 : ∏ y ∈ S₂, ((k : ℝ) + α - y) =
      (ascPochhammer ℝ (s + 1)).eval ((α - β) - s + k) := by
    rw [prod_image (fun a _ b _ h ↦ natCast_add_injective β h)]
    have hcongr : ∏ l ∈ range (s + 1), ((k : ℝ) + α - ((l : ℝ) + β)) =
        ∏ l ∈ range (s + 1), (((k : ℝ) + (α - β)) - (l : ℝ)) :=
      prod_congr rfl fun l _ ↦ by ring
    rw [hcongr, prod_range_sub_eq_ascPochhammer]; congr 1; ring
  have hP : ∏ y ∈ (S₁ ∪ S₂).erase ((k : ℝ) + α), ((k : ℝ) + α - y) =
      (-1 : ℝ) ^ (r - k) * (k ! : ℝ) * ((r - k)! : ℝ) *
        (ascPochhammer ℝ (s + 1)).eval ((α - β) - s + k) := by
    rw [herase, prod_union (hdisj.mono_left (erase_subset _ _)),
      prod_erase_natCast_add α r k hk, hprod2]
  have hZ_ne := multiLaguerreINormConst_ne_zero hαβ r s
  have hkey : (∏ y ∈ (S₁ ∪ S₂).erase ((k : ℝ) + α), ((k : ℝ) + α - y)) *
      (Ring.choose ((r : ℝ) + α - β) (r - k) * Ring.choose ((s : ℝ) - α + β) k) =
      multiLaguerreINormConst α β r s := by
    rw [hP]
    have hch1 : ((r - k)! : ℝ) * Ring.choose ((r : ℝ) + α - β) (r - k) =
        (ascPochhammer ℝ (r - k)).eval ((α - β) + k + 1) := by
      have h := factorial_mul_choose_eq_ascPochhammer ((α - β) + k + 1) (r - k)
      rwa [show (α - β) + k + 1 + ((r - k : ℕ) : ℝ) - 1 = (r : ℝ) + α - β by
        rw [Nat.cast_sub hk]; ring] at h
    have hch2 : (-1 : ℝ) ^ k * (k ! : ℝ) * Ring.choose ((s : ℝ) - α + β) k =
        (ascPochhammer ℝ k).eval ((α - β) - s) := by
      rw [show (α - β) - s = -((s : ℝ) - α + β) by ring, ascPochhammer_eval_neg_eq_choose]
    have htel : (ascPochhammer ℝ k).eval ((α - β) - s) *
        (ascPochhammer ℝ (s + 1)).eval ((α - β) - s + k) *
        (ascPochhammer ℝ (r - k)).eval ((α - β) + k + 1) =
        (ascPochhammer ℝ (r + s + 1)).eval ((α - β) - s) := by
      rw [← ascPochhammer_eval_add ((α - β) - s) k (s + 1)]
      have harg : ((α - β) - s) + ((k + (s + 1) : ℕ) : ℝ) = (α - β) + k + 1 := by
        push_cast; ring
      rw [← harg, ← ascPochhammer_eval_add ((α - β) - s) (k + (s + 1)) (r - k),
        show k + (s + 1) + (r - k) = r + s + 1 by omega]
    have hsplitZ : (ascPochhammer ℝ (r + s + 1)).eval ((α - β) - s) =
        (-1 : ℝ) ^ s * (α - β) * (ascPochhammer ℝ r).eval (α - β + 1) *
          (ascPochhammer ℝ s).eval (β - α + 1) := by
      rw [show r + s + 1 = s + (1 + r) by omega, ascPochhammer_eval_add ((α - β) - s) s (1 + r),
        sub_add_cancel, ascPochhammer_eval_add (α - β) 1 r, ascPochhammer_one, eval_X,
        Nat.cast_one]
      have h1 := factorial_mul_choose_eq_ascPochhammer (β - α + 1) s
      have h2 := ascPochhammer_eval_neg_eq_choose ((β - α + 1) + s - 1) s
      rw [show -((β - α + 1) + (s : ℝ) - 1) = (α - β) - s by ring] at h2
      rw [h2, mul_assoc, ← h1]; ring
    calc (-1 : ℝ) ^ (r - k) * (k ! : ℝ) * ((r - k)! : ℝ) *
          (ascPochhammer ℝ (s + 1)).eval ((α - β) - s + k) *
          (Ring.choose ((r : ℝ) + α - β) (r - k) * Ring.choose ((s : ℝ) - α + β) k)
        = (-1 : ℝ) ^ r *
            (((-1 : ℝ) ^ k * (k ! : ℝ) * Ring.choose ((s : ℝ) - α + β) k) *
              (ascPochhammer ℝ (s + 1)).eval ((α - β) - s + k) *
              (((r - k)! : ℝ) * Ring.choose ((r : ℝ) + α - β) (r - k))) := by
          rw [neg_one_pow_sub_eq hk]; ring
      _ = multiLaguerreINormConst α β r s := by
          rw [hch1, hch2, htel, hsplitZ, multiLaguerreINormConst_def, pow_add]; ring
  have hPne : ∏ y ∈ (S₁ ∪ S₂).erase ((k : ℝ) + α), ((k : ℝ) + α - y) ≠ 0 := by
    intro hz; rw [hz, zero_mul] at hkey; exact hZ_ne hkey.symm
  field_simp [hPne, hZ_ne]; rw [mul_assoc, ← hkey]

private lemma integrableOn_poly_mul_rpow_pow_exp_neg {γ : ℝ} (hγ : -1 < γ) (P : ℝ[X]) (j : ℕ) :
    IntegrableOn (fun x : ℝ ↦ P.eval x * x ^ γ * x ^ j * Real.exp (-x)) (Set.Ioi 0) :=
  (integrableOn_poly_mul_exp_neg_rpow (P * X ^ j) (s := γ + 1) (by linarith)).congr_fun
    (fun _ _ ↦ by simp only [eval_mul, eval_pow, eval_X, add_sub_cancel_right]; ring)
    measurableSet_Ioi

private lemma integral_typeI_poly_pair {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {n m : ℕ} {C D : ℝ[X]} (hC : C.degree < (n : WithBot ℕ))
    (hD : D.degree < (m : WithBot ℕ)) (j : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), (C.eval x * x ^ α + D.eval x * x ^ β) * x ^ j * Real.exp (-x) =
      (∑ k ∈ range n, C.coeff k * Real.Gamma ((k : ℝ) + α + 1) *
          (ascPochhammer ℝ j).eval ((k : ℝ) + α + 1)) +
      (∑ l ∈ range m, D.coeff l * Real.Gamma ((l : ℝ) + β + 1) *
          (ascPochhammer ℝ j).eval ((l : ℝ) + β + 1)) := by
  have hsingle : ∀ {γ : ℝ}, -1 < γ → ∀ {N : ℕ} {P : ℝ[X]}, P.degree < (N : WithBot ℕ) →
      ∫ x in Set.Ioi (0 : ℝ), P.eval x * x ^ γ * x ^ j * Real.exp (-x) =
        ∑ k ∈ range N, P.coeff k * Real.Gamma ((k : ℝ) + γ + 1) *
          (ascPochhammer ℝ j).eval ((k : ℝ) + γ + 1) := by
    intro γ hγ N P hP
    have hPsum : ∀ x : ℝ, P.eval x = ∑ k ∈ range N, P.coeff k * x ^ k := fun x ↦ by
      rcases eq_or_ne P 0 with rfl | hPne
      · simp
      · have hlt : P.natDegree < N :=
          WithBot.coe_lt_coe.mp (by rwa [degree_eq_natDegree hPne] at hP)
        exact eval_eq_sum_range' hlt x
    have hterm_int : ∀ k ∈ range N, IntegrableOn
        (fun x : ℝ ↦ P.coeff k * (x ^ (k + j) * Real.exp (-x) * x ^ ((γ + 1) - 1)))
        (Set.Ioi 0) := fun k _ ↦
      (integrableOn_pow_mul_exp_neg_rpow (k + j) (by linarith)).const_mul _
    calc ∫ x in Set.Ioi (0 : ℝ), P.eval x * x ^ γ * x ^ j * Real.exp (-x)
        = ∫ x in Set.Ioi (0 : ℝ), ∑ k ∈ range N,
            P.coeff k * (x ^ (k + j) * Real.exp (-x) * x ^ ((γ + 1) - 1)) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
          rw [hPsum x, sum_mul, sum_mul, sum_mul]
          refine sum_congr rfl fun k _ ↦ ?_; rw [add_sub_cancel_right, pow_add]; ring
      _ = ∑ k ∈ range N, ∫ x in Set.Ioi (0 : ℝ),
            P.coeff k * (x ^ (k + j) * Real.exp (-x) * x ^ ((γ + 1) - 1)) :=
          integral_finsetSum _ hterm_int
      _ = ∑ k ∈ range N, P.coeff k * Real.Gamma ((γ + 1) + (k + j : ℕ)) := by
          refine sum_congr rfl fun k _ ↦ ?_
          rw [integral_const_mul, integral_pow_mul_exp_neg_rpow (k + j) (by linarith)]
      _ = _ := by
          refine sum_congr rfl fun k _ ↦ ?_
          have hΓ1 := Gamma_add_nat_add_one hγ (k + j)
          have hΓ2 := Gamma_add_nat_add_one hγ k
          have hadd := ascPochhammer_eval_add (γ + 1) k j
          rw [show (γ + 1) + ((k + j : ℕ) : ℝ) = ((k + j : ℕ) : ℝ) + γ + 1 by ring, hΓ1,
            hadd, show γ + 1 + (k : ℝ) = (k : ℝ) + γ + 1 by ring]
          linear_combination -P.coeff k * (ascPochhammer ℝ j).eval ((k : ℝ) + γ + 1) * hΓ2
  rw [← hsingle hα hC, ← hsingle hβ hD,
    ← integral_add (integrableOn_poly_mul_rpow_pow_exp_neg hα C j)
      (integrableOn_poly_mul_rpow_pow_exp_neg hβ D j)]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring

/-- Integrability of `L_{n, m}^{(I | α, β)}(x) x^j e^{-x}` on `(0, ∞)` for `-1 < α` and
`-1 < β`. -/
theorem integrableOn_multiLaguerreIFun_mul_pow_exp_neg {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n m j : ℕ) :
    IntegrableOn
      (fun x : ℝ ↦ multiLaguerreIFun α β n m x * x ^ j * Real.exp (-x)) (Set.Ioi 0) :=
  ((integrableOn_poly_mul_rpow_pow_exp_neg hα (multiLaguerreIC α β n m) j).add
    (integrableOn_poly_mul_rpow_pow_exp_neg hβ (multiLaguerreID α β n m) j)).congr_fun
    (fun _ _ ↦ by simp only [Pi.add_apply, multiLaguerreIFun_def]; ring) measurableSet_Ioi

private lemma coeff_multiLaguerreIC_mul_Gamma_eq_inv_prod {α β : ℝ} (hα : -1 < α)
    (hαβ : ∀ k : ℤ, α - β ≠ k) {n m k : ℕ} (hkn : k < n) :
    let S : Finset ℝ :=
      (range n).image (fun i : ℕ ↦ (i : ℝ) + α) ∪ (range m).image (fun l : ℕ ↦ (l : ℝ) + β)
    (multiLaguerreIC α β n m).coeff k * Real.Gamma ((k : ℝ) + α + 1) =
      (∏ y ∈ S.erase ((k : ℝ) + α), ((k : ℝ) + α - y))⁻¹ := by
  classical
  intro S
  have hΓ : Real.Gamma ((k : ℝ) + α + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])).ne'
  cases n with
  | zero => omega
  | succ r =>
    have hkr : k ≤ r := Nat.lt_succ_iff.mp hkn
    cases m with
    | zero =>
      rw [coeff_multiLaguerreIC_succ_zero, ite_eq_left hkr,
        show S = (range (r + 1)).image (fun i : ℕ ↦ (i : ℝ) + α) by simp [S],
        prod_erase_single_block α r k hkr]
      field_simp [hΓ]
    | succ s =>
      rw [coeff_multiLaguerreIC_succ_succ, ite_eq_left hkr,
        prod_erase_typeI_weight_succ_succ hαβ r s k hkr]
      field_simp [hΓ]

private lemma integral_multiLaguerreIFun_mul_pow_exp_neg {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hαβ : ∀ k : ℤ, α - β ≠ k) {n m : ℕ} (hnm : 1 ≤ n + m) {j : ℕ} (hj : j ≤ n + m - 1) :
    ∫ x in Set.Ioi (0 : ℝ), multiLaguerreIFun α β n m x * x ^ j * Real.exp (-x) =
      if j = n + m - 1 then 1 else 0 := by
  classical
  let S₁ : Finset ℝ := (range n).image (fun k : ℕ ↦ (k : ℝ) + α)
  let S₂ : Finset ℝ := (range m).image (fun l : ℕ ↦ (l : ℝ) + β)
  let S : Finset ℝ := S₁ ∪ S₂
  have hdisj : Disjoint S₁ S₂ := disjoint_natCast_add_image hαβ n m
  have hcard : S.card = n + m := card_natCast_add_image_union hαβ n m
  let Q : ℝ[X] := (ascPochhammer ℝ j).comp (X + 1)
  have hQ_monic : Q.Monic := monic_ascPochhammer_comp_X_add_one j
  have hQ_deg : Q.natDegree = j := natDegree_ascPochhammer_comp_X_add_one j
  have hQ_lt : Q.degree < (S.card : WithBot ℕ) := by
    rw [degree_eq_natDegree hQ_monic.ne_zero, hQ_deg, hcard]; exact Nat.cast_lt.mpr (by omega)
  have hQ_coeff : Q.coeff (S.card - 1) = if j = n + m - 1 then 1 else 0 := by
    rw [hcard]; by_cases hjeq : j = n + m - 1
    · rw [ite_eq_left hjeq, ← hjeq, ← hQ_deg, ← leadingCoeff, hQ_monic.leadingCoeff]
    · rw [ite_eq_right hjeq]; exact coeff_eq_zero_of_natDegree_lt (by rw [hQ_deg]; omega)
  have hEL := eulerLagrange_sum_eq_coeff S (card_pos.mp (by omega)) Q hQ_lt
  rw [hQ_coeff] at hEL; rw [← hEL, sum_union hdisj]
  have hLHS : ∫ x in Set.Ioi (0 : ℝ), multiLaguerreIFun α β n m x * x ^ j * Real.exp (-x) =
      (∑ k ∈ range n, (multiLaguerreIC α β n m).coeff k * Real.Gamma ((k : ℝ) + α + 1) *
          (ascPochhammer ℝ j).eval ((k : ℝ) + α + 1)) +
      (∑ l ∈ range m, (multiLaguerreID α β n m).coeff l * Real.Gamma ((l : ℝ) + β + 1) *
          (ascPochhammer ℝ j).eval ((l : ℝ) + β + 1)) := by
    simpa only [multiLaguerreIFun_def] using integral_typeI_poly_pair hα hβ
      (degree_multiLaguerreIC_lt α β n m) (degree_multiLaguerreID_lt α β n m) j
  rw [hLHS]; congr 1
  · rw [sum_image (fun a _ b _ h ↦ natCast_add_injective α h)]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [coeff_multiLaguerreIC_mul_Gamma_eq_inv_prod hα hαβ (mem_range.mp hk), div_eq_mul_inv,
      mul_comm]; simp [Q, eval_comp, S, S₁, S₂]
  · rw [multiLaguerreID_eq_swap, sum_image (fun a _ b _ h ↦ natCast_add_injective β h)]
    refine sum_congr rfl fun l hl ↦ ?_
    rw [show S = S₂ ∪ S₁ from union_comm S₁ S₂, coeff_multiLaguerreIC_mul_Gamma_eq_inv_prod hβ
      (not_int_sub_symm hαβ) (mem_range.mp hl), div_eq_mul_inv, mul_comm]
    simp [Q, eval_comp, S₁, S₂]

/-- **Type I orthogonality** for `L_{n, m}^{(I | α, β)}`: for `-1 < α`, `-1 < β`, `α - β ∉ ℤ`,
and `1 ≤ n + m`, `∫_0^∞ L_{n, m}^{(I | α, β)}(x) x^j e^{-x} dx = 0` for all `j < n + m - 1`. -/
theorem multiLaguerreIFun_orth {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hαβ : ∀ k : ℤ, α - β ≠ k) {n m : ℕ} (hnm : 1 ≤ n + m) :
    ∀ j < n + m - 1,
      ∫ x in Set.Ioi (0 : ℝ), multiLaguerreIFun α β n m x * x ^ j * Real.exp (-x) = 0 := by
  intro j hj
  rw [integral_multiLaguerreIFun_mul_pow_exp_neg hα hβ hαβ hnm hj.le, ite_eq_right hj.ne]

/-- **Type I normalization** for `L_{n, m}^{(I | α, β)}`: for `-1 < α`, `-1 < β`, `α - β ∉ ℤ`,
and `1 ≤ n + m`, `∫_0^∞ L_{n, m}^{(I | α, β)}(x) x^{n + m - 1} e^{-x} dx = 1`. -/
theorem multiLaguerreIFun_norm {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hαβ : ∀ k : ℤ, α - β ≠ k) {n m : ℕ} (hnm : 1 ≤ n + m) :
    ∫ x in Set.Ioi (0 : ℝ),
      multiLaguerreIFun α β n m x * x ^ (n + m - 1) * Real.exp (-x) = 1 := by
  rw [integral_multiLaguerreIFun_mul_pow_exp_neg hα hβ hαβ hnm le_rfl, ite_eq_left rfl]

private lemma functional_zero_of_pochhammer_zero (L : ℝ[X] → ℝ) (N : ℕ)
    (h0 : L 0 = 0) (hsub : ∀ P Q, L (P - Q) = L P - L Q) (hC : ∀ c P, L (C c * P) = c * L P)
    (hpoch : ∀ j < N, L ((ascPochhammer ℝ j).comp (X + 1)) = 0) :
    ∀ Q : ℝ[X], Q.degree < (N : WithBot ℕ) → L Q = 0 := by
  intro Q
  induction hd : Q.natDegree using Nat.strong_induction_on generalizing Q with
  | ind d ih =>
    intro hQlt; rcases eq_or_ne Q 0 with rfl | hQne
    · exact h0
    · have hdl : d < N := Nat.cast_lt.mp (by rwa [degree_eq_natDegree hQne, hd] at hQlt)
      let P : ℝ[X] := (ascPochhammer ℝ d).comp (X + 1)
      have hP_mon : P.Monic := monic_ascPochhammer_comp_X_add_one d
      have hP_deg : P.natDegree = d := natDegree_ascPochhammer_comp_X_add_one d
      let R : ℝ[X] := Q - C Q.leadingCoeff * P
      have hR_zero : L R = 0 := by
        rcases eq_or_ne R 0 with hR0 | hRne
        · rw [hR0, h0]
        · have hR_le : R.natDegree ≤ d :=
            natDegree_sub_le_iff_left ((natDegree_C_mul_le _ _).trans hP_deg.le) |>.mpr hd.le
          have hR_lt : R.natDegree < d := by
            refine lt_of_le_of_ne hR_le fun hRd ↦ ?_
            have hRc : R.coeff d = 0 := by
              simp only [R, coeff_sub, coeff_C_mul]
              rw [← hP_deg, ← leadingCoeff, hP_mon.leadingCoeff, mul_one, hP_deg, ← hd,
                ← leadingCoeff, sub_self]
            exact leadingCoeff_ne_zero.mpr hRne (by rw [leadingCoeff, hRd]; exact hRc)
          refine ih R.natDegree hR_lt R rfl ?_
          rw [degree_eq_natDegree hRne]; exact Nat.cast_lt.mpr (hR_lt.trans hdl)
      have hL_eq : L R = L Q - Q.leadingCoeff * L P := by rw [hsub, hC]
      rw [hR_zero, hpoch d hdl, mul_zero, sub_zero] at hL_eq; exact hL_eq.symm

private lemma poly_eq_zero_of_lagrange_sum_zero {α β : ℝ} (hα : -1 < α)
    (hαβ : ∀ k : ℤ, α - β ≠ k) {n m : ℕ} {P₁ P₂ : ℝ[X]} (hP₁ : P₁.degree < (n : WithBot ℕ))
    (hlag : ∀ x₀ ∈ (range n).image (fun i : ℕ ↦ (i : ℝ) + α) ∪
        (range m).image (fun l : ℕ ↦ (l : ℝ) + β),
      let Q : ℝ[X] := ∏ y ∈ (((range n).image (fun i : ℕ ↦ (i : ℝ) + α) ∪
        (range m).image (fun l : ℕ ↦ (l : ℝ) + β)).erase x₀), (X - Polynomial.C y)
      (∑ i ∈ range n, P₁.coeff i * Real.Gamma ((i : ℝ) + α + 1) * Q.eval ((i : ℝ) + α)) +
        (∑ l ∈ range m, P₂.coeff l * Real.Gamma ((l : ℝ) + β + 1) * Q.eval ((l : ℝ) + β)) = 0) :
    P₁ = 0 := by
  classical
  let S : Finset ℝ :=
    (range n).image (fun i : ℕ ↦ (i : ℝ) + α) ∪ (range m).image (fun l : ℕ ↦ (l : ℝ) + β)
  ext k; rw [coeff_zero]
  by_cases hk : k < n
  · have hx₀ : (k : ℝ) + α ∈ S := mem_union_left _ (mem_image.mpr ⟨k, mem_range.mpr hk, rfl⟩)
    let Q : ℝ[X] := ∏ y ∈ S.erase ((k : ℝ) + α), (X - Polynomial.C y)
    have hLQ := hlag _ hx₀; dsimp only at hLQ
    have hsum1 : ∑ i ∈ range n,
        P₁.coeff i * Real.Gamma ((i : ℝ) + α + 1) * Q.eval ((i : ℝ) + α) =
        P₁.coeff k * Real.Gamma ((k : ℝ) + α + 1) * Q.eval ((k : ℝ) + α) := by
      refine sum_eq_single k (fun i hi hik ↦ ?_) (fun hnot ↦ absurd (mem_range.mpr hk) hnot)
      have hmem : (i : ℝ) + α ∈ S.erase ((k : ℝ) + α) := mem_erase.mpr
        ⟨fun h ↦ hik (natCast_add_injective α h), mem_union_left _ (mem_image.mpr ⟨i, hi, rfl⟩)⟩
      simp only [Q, eval_prod, eval_sub, eval_X, eval_C]
      rw [prod_eq_zero hmem (sub_self _), mul_zero]
    have hsum2 : ∑ l ∈ range m,
        P₂.coeff l * Real.Gamma ((l : ℝ) + β + 1) * Q.eval ((l : ℝ) + β) = 0 := by
      refine sum_eq_zero fun l hl ↦ ?_
      have hmem : (l : ℝ) + β ∈ S.erase ((k : ℝ) + α) := mem_erase.mpr
        ⟨fun h ↦ hαβ ((l : ℤ) - (k : ℤ)) (by push_cast; linarith),
          mem_union_right _ (mem_image.mpr ⟨l, hl, rfl⟩)⟩
      simp only [Q, eval_prod, eval_sub, eval_X, eval_C]
      rw [prod_eq_zero hmem (sub_self _), mul_zero]
    rw [hsum1, hsum2, add_zero] at hLQ
    have hQne : Q.eval ((k : ℝ) + α) ≠ 0 := by
      simp only [Q, eval_prod, eval_sub, eval_X, eval_C]
      exact prod_ne_zero_iff.mpr fun y hy ↦ sub_ne_zero.mpr (mem_erase.mp hy).1.symm
    have hΓne : Real.Gamma ((k : ℝ) + α + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])).ne'
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hLQ).resolve_right hQne)).resolve_right hΓne
  · exact (degree_lt_iff_coeff_zero P₁ n).mp hP₁ k (by omega)

/-- **Uniqueness of normalized type I multiple Laguerre polynomials of the first kind**: any
polynomial pair `(C, D)` with `deg C < n`, `deg D < m` whose linear combination
`C(x) x^α + D(x) x^β` satisfies the `n + m - 1` orthogonality conditions and normalization `= 1`
coincides with `(multiLaguerreIC α β n m, multiLaguerreID α β n m)`. -/
theorem multiLaguerreIFun_unique {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hαβ : ∀ k : ℤ, α - β ≠ k) {n m : ℕ} (hnm : 1 ≤ n + m) {C D : ℝ[X]}
    (hC : C.degree < (n : WithBot ℕ)) (hD : D.degree < (m : WithBot ℕ))
    (horth : ∀ j < n + m - 1,
      ∫ x in Set.Ioi (0 : ℝ),
        (C.eval x * x ^ α + D.eval x * x ^ β) * x ^ j * Real.exp (-x) = 0)
    (hnorm : ∫ x in Set.Ioi (0 : ℝ),
      (C.eval x * x ^ α + D.eval x * x ^ β) * x ^ (n + m - 1) * Real.exp (-x) = 1) :
    C = multiLaguerreIC α β n m ∧ D = multiLaguerreID α β n m := by
  classical
  let ΔC : ℝ[X] := C - multiLaguerreIC α β n m
  let ΔD : ℝ[X] := D - multiLaguerreID α β n m
  have hΔC : ΔC.degree < (n : WithBot ℕ) :=
    lt_of_le_of_lt (degree_sub_le _ _) (max_lt hC (degree_multiLaguerreIC_lt α β n m))
  have hΔD : ΔD.degree < (m : WithBot ℕ) :=
    lt_of_le_of_lt (degree_sub_le _ _) (max_lt hD (degree_multiLaguerreID_lt α β n m))
  let L : ℝ[X] → ℝ := fun Q ↦
    (∑ k ∈ range n, ΔC.coeff k * Real.Gamma ((k : ℝ) + α + 1) * Q.eval ((k : ℝ) + α)) +
    (∑ l ∈ range m, ΔD.coeff l * Real.Gamma ((l : ℝ) + β + 1) * Q.eval ((l : ℝ) + β))
  have hL_deg : ∀ Q : ℝ[X], Q.degree < ((n + m : ℕ) : WithBot ℕ) → L Q = 0 := by
    refine functional_zero_of_pochhammer_zero L (n + m) (by simp [L])
      (fun P Q ↦ by simp only [L, eval_sub, mul_sub, sum_sub_distrib]; ring)
      (fun c P ↦ by
        simp only [L, eval_mul, eval_C]; rw [mul_add, mul_sum, mul_sum]
        congr 1 <;> refine sum_congr rfl fun _ _ ↦ by ring) ?_
    intro j hj
    have hint1 : IntegrableOn
        (fun x : ℝ ↦ (C.eval x * x ^ α + D.eval x * x ^ β) * x ^ j * Real.exp (-x))
        (Set.Ioi 0) :=
      ((integrableOn_poly_mul_rpow_pow_exp_neg hα C j).add
        (integrableOn_poly_mul_rpow_pow_exp_neg hβ D j)).congr_fun
        (fun _ _ ↦ by simp only [Pi.add_apply]; ring) measurableSet_Ioi
    have hdiff : ∫ x in Set.Ioi (0 : ℝ),
        (ΔC.eval x * x ^ α + ΔD.eval x * x ^ β) * x ^ j * Real.exp (-x) = 0 := by
      have hcongr : ∫ x in Set.Ioi (0 : ℝ),
          (ΔC.eval x * x ^ α + ΔD.eval x * x ^ β) * x ^ j * Real.exp (-x) =
          (∫ x in Set.Ioi (0 : ℝ),
              (C.eval x * x ^ α + D.eval x * x ^ β) * x ^ j * Real.exp (-x)) -
            ∫ x in Set.Ioi (0 : ℝ), multiLaguerreIFun α β n m x * x ^ j * Real.exp (-x) := by
        rw [← integral_sub hint1 (integrableOn_multiLaguerreIFun_mul_pow_exp_neg hα hβ n m j)]
        refine setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ ?_
        simp only [ΔC, ΔD, multiLaguerreIFun_def, eval_sub]; ring
      rw [hcongr]
      rcases lt_or_eq_of_le (show j ≤ n + m - 1 by omega) with hlt | rfl
      · rw [horth j hlt, multiLaguerreIFun_orth hα hβ hαβ hnm j hlt, sub_self]
      · rw [hnorm, multiLaguerreIFun_norm hα hβ hαβ hnm, sub_self]
    rw [integral_typeI_poly_pair hα hβ hΔC hΔD j] at hdiff
    simpa only [L, eval_comp, eval_add, eval_X, eval_one] using hdiff
  let S : Finset ℝ :=
    (range n).image (fun k : ℕ ↦ (k : ℝ) + α) ∪ (range m).image (fun l : ℕ ↦ (l : ℝ) + β)
  have hcard : S.card = n + m := card_natCast_add_image_union hαβ n m
  have hlag : ∀ x₀ ∈ S, L (∏ y ∈ S.erase x₀, (X - Polynomial.C y)) = 0 := fun x₀ hx₀ ↦ by
    refine hL_deg _ ?_
    have hmon := monic_prod_of_monic (S.erase x₀) _ fun y _ ↦ monic_X_sub_C y
    rw [degree_eq_natDegree hmon.ne_zero, natDegree_prod_of_monic _ _ fun y _ ↦ monic_X_sub_C y]
    simp only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one, card_erase_of_mem hx₀, hcard]
    exact Nat.cast_lt.mpr (Nat.sub_lt (by omega) one_pos)
  have hΔC_zero : ΔC = 0 := poly_eq_zero_of_lagrange_sum_zero hα hαβ hΔC hlag
  have hΔD_zero : ΔD = 0 := by
    refine poly_eq_zero_of_lagrange_sum_zero hβ (not_int_sub_symm hαβ) (n := m) (m := n)
      (P₂ := ΔC) hΔD fun x₀ hx₀ ↦ ?_
    have h := hlag x₀ (by simpa only [S, union_comm] using hx₀)
    dsimp only at h ⊢
    rw [show ((range m).image (fun i : ℕ ↦ (i : ℝ) + β) ∪
          (range n).image (fun l : ℕ ↦ (l : ℝ) + α)).erase x₀ = S.erase x₀ by
      simp only [S, union_comm]]
    linarith [h]
  exact ⟨sub_eq_zero.mp hΔC_zero, sub_eq_zero.mp hΔD_zero⟩

end TypeIOrthogonality

/-! #### Connection Formula and `${}_2F_2$` Representations -/

section TypeIConnectionAnd2F2

private lemma normConst_inv_choose_zero {α β : ℝ} (hαβ : ∀ k : ℤ, α - β ≠ k)
    (r k : ℕ) (hk : k ≤ r + 1) :
    (multiLaguerreINormConst α β r 0)⁻¹ *
        (Ring.choose ((r : ℝ) + α - β) (r + 1 - k) * Ring.choose (β - α) k) =
      -((-1 : ℝ) ^ (r + 1) / ((r + 1)! : ℝ)) * ((-1 : ℝ) ^ k * ((r + 1).choose k : ℝ)) := by
  have hZne := multiLaguerreINormConst_ne_zero hαβ r 0
  have hrf : ((r + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (r + 1).factorial_ne_zero
  have hbin : ((r + 1).choose k : ℝ) * (k ! : ℝ) * ((r + 1 - k)! : ℝ) = ((r + 1)! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have h1 : ((r + 1 - k)! : ℝ) * Ring.choose ((r : ℝ) + α - β) (r + 1 - k) =
      (ascPochhammer ℝ (r + 1 - k)).eval ((α - β) + k) := by
    have h := factorial_mul_choose_eq_ascPochhammer ((α - β) + k) (r + 1 - k)
    rwa [show (α - β) + k + ((r + 1 - k : ℕ) : ℝ) - 1 = (r : ℝ) + α - β by
      rw [Nat.cast_sub hk]; push_cast; ring] at h
  have h2 : (-1 : ℝ) ^ k * (k ! : ℝ) * Ring.choose (β - α) k =
      (ascPochhammer ℝ k).eval (α - β) := by
    simpa [neg_sub] using (ascPochhammer_eval_neg_eq_choose (β - α) k).symm
  have h3 : (ascPochhammer ℝ k).eval (α - β) *
      (ascPochhammer ℝ (r + 1 - k)).eval ((α - β) + k) =
      (α - β) * (ascPochhammer ℝ r).eval (α - β + 1) := by
    rw [← ascPochhammer_eval_add (α - β) k (r + 1 - k), Nat.add_sub_of_le hk,
      show r + 1 = 1 + r by omega, ascPochhammer_eval_add (α - β) 1 r,
      ascPochhammer_one, eval_X, Nat.cast_one]
  have hZ0 : multiLaguerreINormConst α β r 0 =
      (-1 : ℝ) ^ r * ((α - β) * (ascPochhammer ℝ r).eval (α - β + 1)) := by
    simp only [multiLaguerreINormConst_def, add_zero, ascPochhammer_zero, eval_one,
      mul_one, mul_assoc]
  have hprod : Ring.choose ((r : ℝ) + α - β) (r + 1 - k) * Ring.choose (β - α) k *
      ((k ! : ℝ) * ((r + 1 - k)! : ℝ)) =
      (-1 : ℝ) ^ k * ((α - β) * (ascPochhammer ℝ r).eval (α - β + 1)) := by
    rw [← h3, ← h1, ← h2]
    linear_combination Ring.choose ((r : ℝ) + α - β) (r + 1 - k) * Ring.choose (β - α) k *
      (k ! : ℝ) * ((r + 1 - k)! : ℝ) * (neg_one_pow_sq k).symm
  field_simp [hZne, hrf]; rw [← hbin, hZ0, pow_succ]
  linear_combination ((r + 1).choose k : ℝ) * hprod -
    ((α - β) * (ascPochhammer ℝ r).eval (α - β + 1) * (-1 : ℝ) ^ k *
      ((r + 1).choose k : ℝ)) * neg_one_pow_sq r

private lemma ring_choose_sub_mul_succ (a : ℝ) {r k : ℕ} (hkr : k ≤ r) :
    ((r : ℝ) + 1 + a) * Ring.choose ((r : ℝ) + a) (r - k) =
      ((r : ℝ) + 1 - k) * Ring.choose (((r + 1 : ℕ) : ℝ) + a) (r + 1 - k) := by
  have h := mul_ring_choose_eq_mul_pred ((r : ℝ) + a) (r - k)
  rw [show r - k + 1 = r + 1 - k by omega,
    show ((r - k : ℕ) : ℝ) + 1 = (r : ℝ) + 1 - k by rw [Nat.cast_sub hkr]; ring,
    show (r : ℝ) + a + 1 = ((r + 1 : ℕ) : ℝ) + a by push_cast; ring] at h
  rw [show (r : ℝ) + 1 + a = ((r + 1 : ℕ) : ℝ) + a by push_cast; ring]
  exact h.symm

/-- Connection formula for the first component polynomial `C_{n, m}`: for `1 ≤ n`, `1 ≤ m`, and
`α - β ∉ ℤ`, `(-n + m - α + β) C_{n, m} = C_{n - 1, m} - C_{n, m - 1}`. -/
theorem multiLaguerreIC_connection {α β : ℝ} (hαβ : ∀ k : ℤ, α - β ≠ k)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    C (-(n : ℝ) + (m : ℝ) - α + β) * multiLaguerreIC α β n m =
      multiLaguerreIC α β (n - 1) m - multiLaguerreIC α β n (m - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [Nat.add_sub_cancel]; ext k; rw [coeff_C_mul, coeff_sub]
  cases r with
  | zero =>
    cases s with
    | zero =>
      simp only [Nat.cast_one, zero_add, multiLaguerreIC_zero_left, coeff_zero, zero_sub]
      rw [coeff_multiLaguerreIC_succ_succ, coeff_multiLaguerreIC_succ_zero]
      by_cases hk : k ≤ 0
      · obtain rfl : k = 0 := Nat.le_zero.mp hk
        simp only [le_refl, ↓reduceIte, Nat.sub_zero, Ring.choose_zero_right, mul_one, pow_zero,
          Nat.factorial_zero, Nat.cast_one, div_one, Nat.choose_self, one_mul,
          multiLaguerreINormConst_def, add_zero, ascPochhammer_zero, eval_one]
        have hne : α - β ≠ 0 := by simpa using hαβ 0
        field_simp [hne]; ring
      · simp [hk]
    | succ s =>
      simp only [zero_add, multiLaguerreIC_zero_left, coeff_zero, zero_sub]
      rw [coeff_multiLaguerreIC_succ_succ, coeff_multiLaguerreIC_succ_succ]
      by_cases hk : k ≤ 0
      · obtain rfl : k = 0 := Nat.le_zero.mp hk
        simp only [le_refl, ↓reduceIte, Nat.sub_zero, Ring.choose_zero_right, mul_one]
        have hZstep := multiLaguerreINormConst_succ_right α β 0 s
        have hZne := multiLaguerreINormConst_ne_zero hαβ 0 s
        have hfac : (s : ℝ) + 1 + β - α ≠ 0 := fun h ↦ hαβ ((s : ℤ) + 1) (by push_cast; linarith)
        rw [hZstep]; push_cast; field_simp [hZne, hfac]; ring
      · simp [hk]
  | succ r =>
    cases s with
    | zero =>
      rw [coeff_multiLaguerreIC_succ_succ, coeff_multiLaguerreIC_succ_succ,
        coeff_multiLaguerreIC_succ_zero]
      by_cases hk : k ≤ r + 1
      · rw [ite_eq_left hk, ite_eq_left hk]
        have hZstep := multiLaguerreINormConst_succ_left α β r 0
        have hZne := multiLaguerreINormConst_ne_zero hαβ r 0
        have hfac : (r : ℝ) + 1 + α - β ≠ 0 := fun h ↦
          hαβ (-((r : ℤ) + 1)) (by push_cast; linarith)
        have hterm_eq := normConst_inv_choose_zero hαβ r k hk
        rw [show ((0 : ℕ) : ℝ) - α + β = β - α by ring]
        have hLHS : (-(((r + 1 + 1 : ℕ) : ℝ)) + ((0 + 1 : ℕ) : ℝ) - α + β) *
            ((multiLaguerreINormConst α β (r + 1) 0)⁻¹ *
              (Ring.choose (((r + 1 : ℕ) : ℝ) + α - β) (r + 1 - k) *
                Ring.choose (β - α) k / Real.Gamma ((k : ℝ) + α + 1))) =
            ((multiLaguerreINormConst α β r 0)⁻¹ *
              (Ring.choose (((r + 1 : ℕ) : ℝ) + α - β) (r + 1 - k) *
                Ring.choose (β - α) k)) / Real.Gamma ((k : ℝ) + α + 1) := by
          rw [hZstep]; push_cast; field_simp [hZne, hfac]; ring
        rw [hLHS]
        by_cases hkr : k ≤ r
        · rw [ite_eq_left hkr]
          have hpas : Ring.choose (((r + 1 : ℕ) : ℝ) + α - β) (r + 1 - k) =
              Ring.choose ((r : ℝ) + α - β) (r - k) +
                Ring.choose ((r : ℝ) + α - β) (r + 1 - k) := by
            rw [show r + 1 - k = (r - k) + 1 by omega,
              show ((r + 1 : ℕ) : ℝ) + α - β = ((r : ℝ) + α - β) + 1 by push_cast; ring,
              Ring.choose_succ_succ]
          rw [hpas, add_mul, mul_add, hterm_eq]; ring
        · rw [ite_eq_right hkr]; have hkeq : k = r + 1 := by omega
          subst hkeq; simp only [Nat.sub_self, Ring.choose_zero_right] at hterm_eq ⊢
          rw [hterm_eq]; ring
      · have hkr : ¬ k ≤ r := by omega
        simp [hk, hkr]
    | succ s =>
      rw [coeff_multiLaguerreIC_succ_succ, coeff_multiLaguerreIC_succ_succ,
        coeff_multiLaguerreIC_succ_succ]
      by_cases hk : k ≤ r + 1
      · rw [ite_eq_left hk, ite_eq_left hk]
        have hZ1 := multiLaguerreINormConst_succ_left α β r (s + 1)
        have hZ2 := multiLaguerreINormConst_succ_right α β (r + 1) s
        have hZrs := multiLaguerreINormConst_ne_zero hαβ (r + 1) (s + 1)
        have hZ1ne := multiLaguerreINormConst_ne_zero hαβ r (s + 1)
        have hZ2ne := multiLaguerreINormConst_ne_zero hαβ (r + 1) s
        have hstep2 : ((s : ℝ) + 1 - α + β) * Ring.choose ((s : ℝ) - α + β) k =
            ((s : ℝ) + 1 - α + β - k) * Ring.choose (((s + 1 : ℕ) : ℝ) - α + β) k := by
          have h := sub_mul_ring_choose_succ ((s : ℝ) - α + β) k
          rw [show (s : ℝ) - α + β + 1 = ((s + 1 : ℕ) : ℝ) - α + β by push_cast; ring] at h
          rw [show ((s + 1 : ℕ) : ℝ) - α + β = (s : ℝ) + 1 - α + β by push_cast; ring] at h ⊢
          exact h.symm
        by_cases hkr : k ≤ r
        · rw [ite_eq_left hkr]
          have hstep1 := ring_choose_sub_mul_succ (α - β) hkr
          rw [show (r : ℝ) + (α - β) = (r : ℝ) + α - β by ring,
            show ((r + 1 : ℕ) : ℝ) + (α - β) = ((r + 1 : ℕ) : ℝ) + α - β by ring,
            show (r : ℝ) + 1 + (α - β) = (r : ℝ) + 1 + α - β by ring] at hstep1
          have hf1 : -((r : ℝ) + 1 + α - β) ≠ 0 := fun h ↦ by
            rw [h, zero_mul] at hZ1; exact hZrs hZ1
          have hf2 : -((s : ℝ) + 1 + β - α) ≠ 0 := fun h ↦ by
            rw [h, zero_mul] at hZ2; exact hZrs hZ2
          have hZ1_inv : (multiLaguerreINormConst α β r (s + 1))⁻¹ =
              (multiLaguerreINormConst α β (r + 1) (s + 1))⁻¹ * (-((r : ℝ) + 1 + α - β)) := by
            rw [hZ1, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hf1, mul_one]
          have hZ2_inv : (multiLaguerreINormConst α β (r + 1) s)⁻¹ =
              (multiLaguerreINormConst α β (r + 1) (s + 1))⁻¹ * (-((s : ℝ) + 1 + β - α)) := by
            rw [hZ2, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hf2, mul_one]
          have h1' : -((r : ℝ) + 1 + α - β) * Ring.choose ((r : ℝ) + α - β) (r - k) =
              -((r : ℝ) + 1 - k) * Ring.choose (((r + 1 : ℕ) : ℝ) + α - β) (r + 1 - k) := by
            linear_combination -hstep1
          have h2' : -((s : ℝ) + 1 + β - α) * Ring.choose ((s : ℝ) - α + β) k =
              -((s : ℝ) + 1 - α + β - k) * Ring.choose (((s + 1 : ℕ) : ℝ) - α + β) k := by
            rw [show (s : ℝ) + 1 + β - α = (s : ℝ) + 1 - α + β by ring]
            linear_combination -hstep2
          rw [hZ1_inv, hZ2_inv]
          calc (-(((r + 1 + 1 : ℕ) : ℝ)) + ((s + 1 + 1 : ℕ) : ℝ) - α + β) *
                ((multiLaguerreINormConst α β (r + 1) (s + 1))⁻¹ *
                  (Ring.choose (((r + 1 : ℕ) : ℝ) + α - β) (r + 1 - k) *
                    Ring.choose (((s + 1 : ℕ) : ℝ) - α + β) k / Real.Gamma ((k : ℝ) + α + 1)))
              = (multiLaguerreINormConst α β (r + 1) (s + 1))⁻¹ *
                  (((-((r : ℝ) + 1 - k) * Ring.choose (((r + 1 : ℕ) : ℝ) + α - β) (r + 1 - k)) *
                    Ring.choose (((s + 1 : ℕ) : ℝ) - α + β) k -
                    Ring.choose (((r + 1 : ℕ) : ℝ) + α - β) (r + 1 - k) *
                    (-((s : ℝ) + 1 - α + β - k) *
                      Ring.choose (((s + 1 : ℕ) : ℝ) - α + β) k)) /
                    Real.Gamma ((k : ℝ) + α + 1)) := by
                push_cast; ring
            _ = (multiLaguerreINormConst α β (r + 1) (s + 1))⁻¹ *
                  ((-((r : ℝ) + 1 + α - β) * Ring.choose ((r : ℝ) + α - β) (r - k) *
                    Ring.choose (((s + 1 : ℕ) : ℝ) - α + β) k -
                    Ring.choose (((r + 1 : ℕ) : ℝ) + α - β) (r + 1 - k) *
                      (-((s : ℝ) + 1 + β - α) * Ring.choose ((s : ℝ) - α + β) k)) /
                    Real.Gamma ((k : ℝ) + α + 1)) := by
                rw [h1', h2']
            _ = _ := by ring
        · rw [ite_eq_right hkr, zero_sub]
          have hkeq : k = r + 1 := by omega
          subst hkeq
          simp only [Nat.sub_self, Ring.choose_zero_right, one_mul]
          have hf2 : -((s : ℝ) + 1 + β - α) ≠ 0 := fun h ↦ by
            rw [h, zero_mul] at hZ2; exact hZrs hZ2
          have hZ2_inv : (multiLaguerreINormConst α β (r + 1) s)⁻¹ =
              (multiLaguerreINormConst α β (r + 1) (s + 1))⁻¹ * (-((s : ℝ) + 1 + β - α)) := by
            rw [hZ2, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hf2, mul_one]
          rw [hZ2_inv]
          calc (-(((r + 1 + 1 : ℕ) : ℝ)) + ((s + 1 + 1 : ℕ) : ℝ) - α + β) *
                ((multiLaguerreINormConst α β (r + 1) (s + 1))⁻¹ *
                  (Ring.choose (((s + 1 : ℕ) : ℝ) - α + β) (r + 1) /
                    Real.Gamma (((r + 1 : ℕ) : ℝ) + α + 1)))
              = (multiLaguerreINormConst α β (r + 1) (s + 1))⁻¹ *
                  ((((s : ℝ) + 1 - α + β - ((r + 1 : ℕ) : ℝ)) *
                    Ring.choose (((s + 1 : ℕ) : ℝ) - α + β) (r + 1)) /
                    Real.Gamma (((r + 1 : ℕ) : ℝ) + α + 1)) := by
                push_cast; ring
            _ = (multiLaguerreINormConst α β (r + 1) (s + 1))⁻¹ *
                  ((((s : ℝ) + 1 - α + β) * Ring.choose ((s : ℝ) - α + β) (r + 1)) /
                    Real.Gamma (((r + 1 : ℕ) : ℝ) + α + 1)) := by
                rw [hstep2]
            _ = _ := by ring
      · have hkr : ¬ k ≤ r := by omega
        simp [hk, hkr]

/-- **Connection formula for type I multiple Laguerre functions of the first kind**: for
`1 ≤ n`, `1 ≤ m`, and `α - β ∉ ℤ`,
`(-n + m - α + β) L_{n,m}^{(I | α,β)}(x) = L_{n-1,m}^{(I | α,β)}(x) - L_{n,m-1}^{(I | α,β)}(x)`.
-/
theorem multiLaguerreIFun_connection {α β : ℝ} (hαβ : ∀ k : ℤ, α - β ≠ k)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (x : ℝ) :
    (-(n : ℝ) + (m : ℝ) - α + β) * multiLaguerreIFun α β n m x =
      multiLaguerreIFun α β (n - 1) m x - multiLaguerreIFun α β n (m - 1) x := by
  have hC := congrArg (eval x) (multiLaguerreIC_connection hαβ hn hm)
  have hD := congrArg (eval x) (multiLaguerreIC_connection (not_int_sub_symm hαβ) hm hn)
  simp only [eval_mul, eval_sub, eval_C] at hC hD
  simp only [multiLaguerreIFun_def, multiLaguerreID_eq_swap]
  linear_combination x ^ α * hC - x ^ β * hD

/-- Terminating `${}_2F_2$` hypergeometric representation of `C_{n, m}` for `1 ≤ n`, `-1 < α`,
and `α - β ∉ ℤ`. -/
theorem multiLaguerreIC_eq_2F2 {α β : ℝ} (hα : -1 < α) (hαβ : ∀ k : ℤ, α - β ≠ k)
    {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (x : ℝ) :
    (multiLaguerreIC α β n m).eval x =
      (-1 : ℝ) ^ (n + m + 1) /
        (Real.Gamma (α + 1) * (ascPochhammer ℝ m).eval (β - α) * ((n - 1)! : ℝ)) *
        Hypergeometric.terminatingGeneralized (n - 1)
          ![-(n : ℝ) + 1, -(m : ℝ) + α - β + 1] ![α + 1, α - β + 1] x := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, Hypergeometric.terminatingGeneralized_def, mul_sum]
  have hΓ0 : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hpoch_α : ∀ k : ℕ, (ascPochhammer ℝ k).eval (α + 1) ≠ 0 := fun k ↦
    ascPochhammer_eval_ne_zero_of_forall (fun t ↦ by linarith [Nat.cast_nonneg (α := ℝ) t]) k
  have hpoch_αβ : ∀ k : ℕ, (ascPochhammer ℝ k).eval (α - β + 1) ≠ 0 := fun k ↦ by
    simpa using ascPochhammer_eval_ne_zero_of_not_int hαβ 1 k
  have hrf : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  cases m with
  | zero =>
    rw [multiLaguerreIC_succ_zero, eval_mul, eval_C, eval_finsetSum, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hk)
    simp only [eval_mul, eval_C, eval_pow, eval_X, Hypergeometric.generalizedCoeff_def,
      Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ascPochhammer_zero, eval_one,
      Nat.cast_zero, neg_zero, zero_add, add_zero]
    rw [show -(((r + 1 : ℕ) : ℝ)) + 1 = -(r : ℝ) by push_cast; ring,
      ascPochhammer_eval_neg_natCast_of_le hkr, Gamma_add_nat_add_one hα k]
    have hbin : (r.choose k : ℝ) * (k ! : ℝ) * ((r - k)! : ℝ) = (r ! : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkr
    have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hrkf : ((r - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (r - k).factorial_ne_zero
    rw [show (-1 : ℝ) ^ (r + 1 + 1) = (-1 : ℝ) ^ r by
      rw [show r + 1 + 1 = r + 2 by omega, pow_add]; norm_num]
    field_simp [hΓ0, hrf, hkf, hrkf, hpoch_α k, hpoch_αβ k]; rw [← hbin]; ring
  | succ s =>
    rw [multiLaguerreIC_succ_succ, eval_mul, eval_C, eval_finsetSum, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hk)
    simp only [eval_mul, eval_C, eval_pow, eval_X, Hypergeometric.generalizedCoeff_def,
      Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show -(((r + 1 : ℕ) : ℝ)) + 1 = -(r : ℝ) by push_cast; ring,
      ascPochhammer_eval_neg_natCast_of_le hkr, Gamma_add_nat_add_one hα k]
    have hZ_eq : multiLaguerreINormConst α β r s =
        (-1 : ℝ) ^ (r + 1 + (s + 1) + 1) * (ascPochhammer ℝ r).eval (α - β + 1) *
          (ascPochhammer ℝ (s + 1)).eval (β - α) := by
      rw [multiLaguerreINormConst_def, show s + 1 = 1 + s by omega,
        ascPochhammer_eval_add (β - α) 1 s, ascPochhammer_one, eval_X, Nat.cast_one,
        show r + 1 + (1 + s) + 1 = (r + s) + 3 by omega, pow_add, pow_add,
        show (-1 : ℝ) ^ 3 = -1 by norm_num]
      ring
    have hch1 : Ring.choose ((r : ℝ) + α - β) (r - k) ≠ 0 := by
      intro hz; have hp := factorial_mul_choose_eq_ascPochhammer (α - β + 1 + k) (r - k)
      rw [show α - β + 1 + k + ((r - k : ℕ) : ℝ) - 1 = (r : ℝ) + α - β by
        rw [Nat.cast_sub hkr]; ring, hz, mul_zero] at hp
      have hne : (ascPochhammer ℝ (r - k)).eval (α - β + ((1 + k : ℕ) : ℝ)) ≠ 0 := by
        simpa using ascPochhammer_eval_ne_zero_of_not_int hαβ (1 + k : ℤ) (r - k)
      exact hne (by
        rw [show α - β + ((1 + k : ℕ) : ℝ) = α - β + 1 + k by push_cast; ring]
        exact hp.symm)
    have hch1' : ((r - k)! : ℝ) * Ring.choose ((r : ℝ) + α - β) (r - k) *
        (ascPochhammer ℝ k).eval (α - β + 1) = (ascPochhammer ℝ r).eval (α - β + 1) := by
      have h := factorial_mul_choose_eq_ascPochhammer (α - β + 1 + k) (r - k)
      rw [show α - β + 1 + k + ((r - k : ℕ) : ℝ) - 1 = (r : ℝ) + α - β by
        rw [Nat.cast_sub hkr]; ring] at h
      rw [h, mul_comm, ← ascPochhammer_eval_add (α - β + 1) k (r - k), Nat.add_sub_of_le hkr]
    have hch2 : (-1 : ℝ) ^ k * (k ! : ℝ) * Ring.choose ((s : ℝ) - α + β) k =
        (ascPochhammer ℝ k).eval (-(((s + 1 : ℕ) : ℝ)) + α - β + 1) := by
      have h := ascPochhammer_eval_neg_eq_choose ((s : ℝ) - α + β) k
      rw [show -((s : ℝ) - α + β) = -(((s + 1 : ℕ) : ℝ)) + α - β + 1 by push_cast; ring] at h
      exact h.symm
    have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hrkf : ((r - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (r - k).factorial_ne_zero
    have hp_s : (ascPochhammer ℝ (s + 1)).eval (β - α) ≠ 0 := by
      simpa using ascPochhammer_eval_ne_zero_of_not_int (not_int_sub_symm hαβ) 0 (s + 1)
    have hsne : (-1 : ℝ) ^ (r + 1 + (s + 1) + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hZ_eq, ← hch2, ← hch1']
    field_simp [hΓ0, hrf, hkf, hrkf, hpoch_α k, hpoch_αβ k, hpoch_αβ r, hp_s, hsne, hch1]
    rw [show ((-1 : ℝ) ^ (r + 1 + (s + 1) + 1)) ^ 2 = 1 by rw [sq, neg_one_pow_sq],
      show ((-1 : ℝ) ^ k) ^ 2 = 1 by rw [sq, neg_one_pow_sq]]
    ring

/-- Terminating `${}_2F_2$` hypergeometric representation of `D_{n, m}` for `1 ≤ m`, `-1 < β`,
and `α - β ∉ ℤ`. -/
theorem multiLaguerreID_eq_2F2 {α β : ℝ} (hβ : -1 < β) (hαβ : ∀ k : ℤ, α - β ≠ k)
    (n : ℕ) {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    (multiLaguerreID α β n m).eval x =
      (-1 : ℝ) ^ (n + m + 1) /
        (Real.Gamma (β + 1) * (ascPochhammer ℝ n).eval (α - β) * ((m - 1)! : ℝ)) *
        Hypergeometric.terminatingGeneralized (m - 1)
          ![-(m : ℝ) + 1, -(n : ℝ) - α + β + 1] ![β + 1, -α + β + 1] x := by
  rw [multiLaguerreID_eq_swap]
  have h := multiLaguerreIC_eq_2F2 hβ (not_int_sub_symm hαβ) hm n x
  rw [add_comm m n] at h; rw [h]; congr 1; congr 1
  · funext i; fin_cases i
    · simp
    · simp; ring
  · funext j; fin_cases j
    · simp
    · simp; ring

end TypeIConnectionAnd2F2

end TypeIMultipleLaguerre

/-! ### Canonical `MultipleOrthogonal` Bridges -/

section CanonicalMultipleOrthogonal

/-- Canonical Type-I linear form for `(C, D)` with weights
`(x ↦ x ^ α * Real.exp (-x), x ↦ x ^ β * Real.exp (-x))` equals
`(C(x) x^α + D(x) x^β) e^{-x}`. -/
theorem typeILinearForm_multiLaguerre_weights (α β : ℝ) (C D : ℝ[X]) (x : ℝ) :
    Polynomial.typeILinearForm
        ![fun t : ℝ ↦ t ^ α * Real.exp (-t), fun t : ℝ ↦ t ^ β * Real.exp (-t)] ![C, D] x =
      (C.eval x * x ^ α + D.eval x * x ^ β) * Real.exp (-x) := by
  rw [Polynomial.typeILinearForm_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Canonical Type-I linear form for `(multiLaguerreIC α β n m, multiLaguerreID α β n m)`
equals `multiLaguerreIFun α β n m x * Real.exp (-x)`. -/
theorem typeILinearForm_multiLaguerreI (α β : ℝ) (n m : ℕ) (x : ℝ) :
    Polynomial.typeILinearForm
        ![fun t : ℝ ↦ t ^ α * Real.exp (-t), fun t : ℝ ↦ t ^ β * Real.exp (-t)]
        ![multiLaguerreIC α β n m, multiLaguerreID α β n m] x =
      multiLaguerreIFun α β n m x * Real.exp (-x) := by
  rw [typeILinearForm_multiLaguerre_weights, multiLaguerreIFun_def]

/-- Canonical `Polynomial.IsNormalTypeIOn` bridge for the type I multiple Laguerre system
`![multiLaguerreIC α β n m, multiLaguerreID α β n m]` on `(0, ∞)` with weights
`![fun x ↦ x ^ α * Real.exp (-x), fun x ↦ x ^ β * Real.exp (-x)]`. -/
theorem isNormalTypeIOn_multiLaguerreI {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hαβ : ∀ k : ℤ, α - β ≠ k) {n m : ℕ} (hnm : 1 ≤ n + m) :
    Polynomial.IsNormalTypeIOn (Set.Ioi (0 : ℝ))
      ![fun x : ℝ ↦ x ^ α * Real.exp (-x), fun x : ℝ ↦ x ^ β * Real.exp (-x)]
      ![n, m] ![multiLaguerreIC α β n m, multiLaguerreID α β n m] where
  norm_pos := by simpa using hnm
  degree_bound := fun j hj ↦ by
    fin_cases j
    · change multiLaguerreIC α β n m ≠ 0 at hj
      change (multiLaguerreIC α β n m).natDegree + 1 ≤ n
      have hlt := degree_multiLaguerreIC_lt α β n m
      rw [Polynomial.degree_eq_natDegree hj] at hlt
      exact Nat.succ_le_of_lt (Nat.cast_lt.mp hlt)
    · change multiLaguerreID α β n m ≠ 0 at hj
      change (multiLaguerreID α β n m).natDegree + 1 ≤ m
      have hlt := degree_multiLaguerreID_lt α β n m
      rw [Polynomial.degree_eq_natDegree hj] at hlt
      exact Nat.succ_le_of_lt (Nat.cast_lt.mp hlt)
  ortho := fun k hk ↦ by
    simp only [Polynomial.multiIndexNorm_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hk
    have hfun : (fun x : ℝ ↦ x ^ k * Polynomial.typeILinearForm
        ![fun t : ℝ ↦ t ^ α * Real.exp (-t), fun t : ℝ ↦ t ^ β * Real.exp (-t)]
        ![multiLaguerreIC α β n m, multiLaguerreID α β n m] x) =
        fun x : ℝ ↦ multiLaguerreIFun α β n m x * x ^ k * Real.exp (-x) := by
      ext x
      rw [typeILinearForm_multiLaguerreI]
      ring
    rw [hfun]
    exact ⟨integrableOn_multiLaguerreIFun_mul_pow_exp_neg hα hβ n m k,
      multiLaguerreIFun_orth hα hβ hαβ hnm k (by omega)⟩
  top_moment := by
    simp only [Polynomial.multiIndexNorm_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hfun : (fun x : ℝ ↦ x ^ (n + m - 1) * Polynomial.typeILinearForm
        ![fun t : ℝ ↦ t ^ α * Real.exp (-t), fun t : ℝ ↦ t ^ β * Real.exp (-t)]
        ![multiLaguerreIC α β n m, multiLaguerreID α β n m] x) =
        fun x : ℝ ↦ multiLaguerreIFun α β n m x * x ^ (n + m - 1) * Real.exp (-x) := by
      ext x
      rw [typeILinearForm_multiLaguerreI]
      ring
    rw [hfun]
    exact ⟨integrableOn_multiLaguerreIFun_mul_pow_exp_neg hα hβ n m (n + m - 1),
      multiLaguerreIFun_norm hα hβ hαβ hnm⟩

/-- Canonical `Polynomial.IsTypeIMultipleOrthogonalOn` bridge for the type I multiple Laguerre
system `![multiLaguerreIC α β n m, multiLaguerreID α β n m]` on `(0, ∞)`. -/
theorem isTypeIMultipleOrthogonalOn_multiLaguerreI {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hαβ : ∀ k : ℤ, α - β ≠ k) {n m : ℕ} (hnm : 1 ≤ n + m) :
    Polynomial.IsTypeIMultipleOrthogonalOn (Set.Ioi (0 : ℝ))
      ![fun x : ℝ ↦ x ^ α * Real.exp (-x), fun x : ℝ ↦ x ^ β * Real.exp (-x)]
      ![n, m] ![multiLaguerreIC α β n m, multiLaguerreID α β n m] :=
  (isNormalTypeIOn_multiLaguerreI hα hβ hαβ hnm).isTypeIMultipleOrthogonalOn

/-- Characterization of `Polynomial.IsNormalTypeIOn` on `(0, ∞)` with weights
`![fun x ↦ x ^ α * Real.exp (-x), fun x ↦ x ^ β * Real.exp (-x)]` via
`multiLaguerreIC` and `multiLaguerreID`. -/
theorem isNormalTypeIOn_multiLaguerre_iff {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (hαβ : ∀ k : ℤ, α - β ≠ k) {n m : ℕ} (hnm : 1 ≤ n + m) (C D : ℝ[X]) :
    Polynomial.IsNormalTypeIOn (Set.Ioi (0 : ℝ))
        ![fun x : ℝ ↦ x ^ α * Real.exp (-x), fun x : ℝ ↦ x ^ β * Real.exp (-x)]
        ![n, m] ![C, D] ↔
      C = multiLaguerreIC α β n m ∧ D = multiLaguerreID α β n m := by
  constructor
  · intro h
    have hC : C.degree < (n : WithBot ℕ) := by
      rcases eq_or_ne C 0 with rfl | hCne
      · simp
      · rw [Polynomial.degree_eq_natDegree hCne]
        exact Nat.cast_lt.mpr (Nat.lt_of_succ_le (h.degree_bound 0 (by simpa using hCne)))
    have hD : D.degree < (m : WithBot ℕ) := by
      rcases eq_or_ne D 0 with rfl | hDne
      · simp
      · rw [Polynomial.degree_eq_natDegree hDne]
        exact Nat.cast_lt.mpr (Nat.lt_of_succ_le (h.degree_bound 1 (by simpa using hDne)))
    refine multiLaguerreIFun_unique hα hβ hαβ hnm hC hD (fun j hj ↦ ?_) ?_
    · have ho := (h.ortho j (by simp; omega)).2
      refine (setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_).symm.trans ho
      rw [typeILinearForm_multiLaguerre_weights]
      ring
    · have ht := h.top_moment.2
      simp only [Polynomial.multiIndexNorm_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one] at ht
      refine (setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_).symm.trans ht
      rw [typeILinearForm_multiLaguerre_weights]
      ring
  · rintro ⟨rfl, rfl⟩
    exact isNormalTypeIOn_multiLaguerreI hα hβ hαβ hnm

end CanonicalMultipleOrthogonal

end Papers.arxiv_2211_04858
